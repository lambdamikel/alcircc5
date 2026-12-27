import UndecidableStandalone

/- Source model from Dudenhefner, FSCD 2022, Definition 2 and Problem 5.
   We totalize the partial step by stuttering at every exit. The property of
   interest is reaching an exit. No undecidability assumption is introduced. -/
open RCC5Undec POFreeLift POFreeLift.PosetBridge

namespace CM2

inductive Op
  | inc (r : Bool)
  | dec (r : Bool) (target : Nat)

def tick (P : List Op) (x : Cfg) : Cfg :=
  match P[x.pc]? with
  | none => x
  | some (.inc false) => ⟨x.pc+1, x.a+1, x.b⟩
  | some (.inc true) => ⟨x.pc+1, x.a, x.b+1⟩
  | some (.dec false q) =>
    if x.a = 0 then ⟨x.pc+1,x.a,x.b⟩ else ⟨q,x.a-1,x.b⟩
  | some (.dec true q) =>
    if x.b = 0 then ⟨x.pc+1,x.a,x.b⟩ else ⟨q,x.a,x.b-1⟩

def run (P : List Op) (x : Cfg) : Nat → Cfg
  | 0 => x
  | k+1 => tick P (run P x k)

def Terminates (P : List Op) (x : Cfg) : Prop := ∃ k, P.length ≤ (run P x k).pc

def offset (x : Cfg) := x.a+x.b+2

def shift (d : Nat) (s : Cfg) : Cfg := ⟨d+s.pc,s.a,s.b⟩

/-- Load the two counters. A final increment followed by decrement gives
    a value-preserving jump, even if both input counters are zero. -/
def initOp (x : Cfg) (i : Nat) : Instr :=
  if i < x.a then .inc false (i+1)
  else if i < x.a+x.b then .inc true (i+1)
  else if i = x.a+x.b then .inc false (i+1)
  else .dec false (offset x + x.pc) (offset x + x.pc)

def relocate (d i : Nat) : Op → Instr
  | .inc r => .inc r (d + (i+1))
  | .dec r q => .dec r (d + (i+1)) (d+q)

def compile (P : List Op) (x : Cfg) : List Instr :=
  ((List.range (offset x)).map (initOp x)) ++ P.mapIdx (relocate (offset x))

theorem size (P : List Op) (x : Cfg) :
    (compile P x).length = offset x + P.length := by simp [compile]

theorem fetchInit (P : List Op) (x : Cfg) (i : Nat) (h : i < offset x) :
    (compile P x)[i]? = some (initOp x i) := by
  unfold compile
  rw [List.getElem?_append_left (by simpa using h), List.getElem?_map,
    List.getElem?_range h]
  rfl

theorem loading (P : List Op) (x : Cfg) (i : Nat) (h : i ≤ x.a+x.b) :
    conf (compile P x) i = ⟨i, min i x.a, i-x.a⟩ := by
  induction i with
  | zero => simp [conf]
  | succ i ih =>
    rw [conf, ih (by omega)]
    unfold step
    rw [fetchInit P x i (by unfold offset; omega)]
    by_cases hi : i < x.a
    · simp only [initOp, if_pos hi]
      congr 1 <;> omega
    · have hi' : i < x.a + x.b := by omega
      simp only [initOp, if_neg hi, if_pos hi']
      congr 1 <;> omega

theorem extra (P : List Op) (x : Cfg) :
    conf (compile P x) (x.a+x.b+1) = ⟨x.a+x.b+1,x.a+1,x.b⟩ := by
  rw [conf, loading P x _ (Nat.le_refl _)]
  unfold step
  rw [fetchInit P x (x.a+x.b) (by unfold offset; omega)]
  simp [initOp, Nat.min_eq_right (Nat.le_add_right _ _)]

theorem init (P : List Op) (x : Cfg) :
    conf (compile P x) (offset x) = shift (offset x) x := by
  change conf _ (x.a+x.b+1+1) = _
  rw [conf, extra]
  unfold step
  rw [fetchInit P x (x.a+x.b+1) (by unfold offset; omega)]
  simp [initOp, shift, show ¬ x.a+x.b+1 < x.a by omega,
    show ¬ x.a+x.b+1 < x.a+x.b by omega]

theorem simStep (P : List Op) (x s : Cfg) :
    step (compile P x) (shift (offset x) s) = shift (offset x) (tick P s) := by
  have fetch : (compile P x)[offset x + s.pc]? =
      P[s.pc]?.map (relocate (offset x) s.pc) := by
    unfold compile
    rw [List.getElem?_append_right (by simp)]
    simp [List.getElem?_mapIdx]
  simp only [step, shift, fetch, tick]
  cases he : P[s.pc]? with
  | none => rfl
  | some op =>
    cases op with
    | inc r => cases r <;> rfl
    | dec r q =>
      cases r
      · by_cases h : s.a = 0 <;> simp [relocate, h]
      · by_cases h : s.b = 0 <;> simp [relocate, h]

theorem simulation (P : List Op) (x : Cfg) (k : Nat) :
    conf (compile P x) (offset x + k) = shift (offset x) (run P x k) := by
  induction k with
  | zero => exact init P x
  | succ k ih => rw [Nat.add_succ, conf, ih, simStep, run]

theorem correct (P : List Op) (x : Cfg) : Halts (compile P x) ↔ Terminates P x := by
  constructor
  · rintro ⟨i, hi⟩
    rw [size] at hi
    have h : offset x ≤ i := by
      by_cases h0 : i ≤ x.a + x.b
      · rw [loading P x i h0] at hi
        simp only [offset] at hi
        omega
      by_cases h1 : i = x.a + x.b + 1
      · rw [h1, extra] at hi
        simp only [offset] at hi
        omega
      unfold offset
      omega
    rw [← Nat.add_sub_of_le h, simulation] at hi
    exact ⟨i-offset x, Nat.le_of_add_le_add_left hi⟩
  · rintro ⟨k, hk⟩
    refine ⟨offset x + k, ?_⟩
    rw [size, simulation]
    exact Nat.add_le_add_left hk _

theorem general (P : List Op) (x : Cfg) :
    Satisfiable (enc .bot (compile P x)) ↔ ¬ Terminates P x := by
  rw [enc_general, correct]

theorem finite (P : List Op) (x : Cfg) :
    FinSatisfiable (enc .top (compile P x)) ↔ Terminates P x :=
  (enc_finite _).trans (correct P x)

#check @correct
#check @general
#check @finite
#print axioms compile
#print axioms simulation
#print axioms correct
#print axioms general
#print axioms finite
end CM2
