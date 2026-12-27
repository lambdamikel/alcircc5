import UndecidableStandalone

/- A direct route to the two rank-two reductions, using the original clock.
   This route does not establish the additional three-witness restriction. -/
open POFreeLift POFreeLift.Atom POFreeLift.PosetBridge RCC5Undec
namespace FO2Rank

/-- The two variable names are false and true. -/
inductive F
  | yes | no
  | un (n : Nat) (x : Bool)
  | same (x y : Bool) | lt (x y : Bool) | d (x y : Bool)
  | neg (a : F)
  | conj (a b : F) | disj (a b : F)
  | someV (x : Bool) (a : F) | allV (x : Bool) (a : F)

def rank : F → Nat
  | .neg a => rank a
  | .conj a b | .disj a b => max (rank a) (rank b)
  | .someV _ a | .allV _ a => rank a + 1
  | _ => 0

def free (v : Bool) : F → Prop
  | .yes | .no => False
  | .un _ x => v = x
  | .same x y | .lt x y | .d x y => v = x ∨ v = y
  | .neg a => free v a
  | .conj a b | .disj a b => free v a ∨ free v b
  | .someV x a | .allV x a => v ≠ x ∧ free v a

variable {V : Type}

def setVar (s : Bool → V) (x : Bool) (z : V) : Bool → V :=
  fun v => if v = x then z else s v

def holds (O : ODStruct V) (U : Nat → V → Prop) : F → (Bool → V) → Prop
  | .yes, _ => True
  | .no, _ => False
  | .un n x, s => U n (s x)
  | .same x y, s => s x = s y
  | .lt x y, s => O.lt (s x) (s y)
  | .d x y, s => O.disj (s x) (s y)
  | .neg a, s => ¬ holds O U a s
  | .conj a b, s => holds O U a s ∧ holds O U b s
  | .disj a b, s => holds O U a s ∨ holds O U b s
  | .someV x a, s => ∃ z, holds O U a (setVar s x z)
  | .allV x a, s => ∀ z, holds O U a (setVar s x z)

def rel (x y : Bool) : Atom → F
  | .eq => .same x y
  | .pp => .lt x y
  | .ppi => .lt y x
  | .dr => .d x y
  | .po => .conj (.neg (.same x y)) (.conj (.neg (.lt x y))
    (.conj (.neg (.lt y x)) (.neg (.d x y))))

def tr : Concept → Bool → F
  | .top, _ => .yes
  | .bot, _ => .no
  | .atom n, x => .un n x
  | .natom n, x => .neg (.un n x)
  | .and c d, x => .conj (tr c x) (tr d x)
  | .or c d, x => .disj (tr c x) (tr d x)
  | .ex r c, x => .someV (!x) (.conj (rel x (!x) r) (tr c (!x)))
  | .all r c, x => .allV (!x) (.disj (.neg (rel x (!x) r)) (tr c (!x)))

/-- Split the initial condition and the global condition BEFORE translation. -/
def sentence (h : Concept) (M : List Instr) : F :=
  .conj (.someV false (tr (start h M) false)) (.allV false (tr (axioms h M) false))

theorem free_tr (v : Bool) (c : Concept) (x : Bool) (hf : free v (tr c x)) : v = x := by
  induction c generalizing x with
  | top | bot => contradiction
  | atom | natom => exact hf
  | and c d hc hd | or c d hc hd => exact Or.elim hf (hc x) (hd x)
  | ex r c ih | all r c ih =>
    have hv : v ≠ !x := hf.1
    cases x <;> cases v <;> simp_all

theorem closed (h : Concept) (M : List Instr) (v : Bool) : ¬ free v (sentence h M) := by
  rintro (⟨n,e⟩ | ⟨n,e⟩) <;> exact n (free_tr _ _ _ e)

def depth : Concept → Nat → Prop
  | .and c d, n | .or c d, n => depth c n ∧ depth d n
  | .ex _ c, n | .all _ c, n => 0 < n ∧ depth c (n-1)
  | _, _ => True

theorem rank_tr (c : Concept) (n : Nat) (hc : depth c n) (x : Bool) : rank (tr c x) ≤ n := by
  induction c generalizing x n with
  | top | bot | atom | natom => exact Nat.zero_le _
  | and c d hc' hd | or c d hc' hd => exact Nat.max_le.mpr ⟨hc' _ hc.1 x, hd _ hc.2 x⟩
  | ex r c ih | all r c ih =>
    have h := ih _ hc.2 (!x)
    have hn : 0 < n := hc.1
    have hr : rank (rel x (!x) r) = 0 := by cases r <;> rfl
    simp only [tr, rank, hr]
    omega

theorem all_depth : ∀ (n : Nat) (f : Nat → Concept),
    (∀ i, depth (f i) 1) → depth (allB n f) 1
  | 0, _, _ => trivial
  | n + 1, f, h => ⟨all_depth n f h, h n⟩

theorem branch (p : Prop) [Decidable p] (c d : Concept) (n : Nat)
    (hc : depth c n) (hd : depth d n) : depth (if p then c else d) n := by split <;> assumption

theorem next_depth (h : Concept) (hh : depth h 0) (M : List Instr) (q i j k : Nat) :
    depth (RCC5Undec.next h M q i j k) 1 :=
  ⟨by decide, branch _ _ _ _ trivial hh, trivial, trivial, trivial⟩

theorem rank_two (h : Concept) (hh : depth h 0 ∧ depth h 1) (M : List Instr) :
    rank (sentence h M) ≤ 2 := by
  have hax : depth (axioms h M) 1 := by
    refine ⟨all_depth _ _ fun a => ⟨⟨?_, ?_⟩, all_depth _ _ fun i => ⟨?_, ?_⟩⟩,
      all_depth _ _ fun q => all_depth _ _ fun i => all_depth _ _ fun j =>
        all_depth _ _ fun k => ⟨trivial, trivial, trivial, trivial, ?_⟩⟩
    · exact ⟨trivial, trivial, all_depth _ _ fun _ => ⟨by decide, trivial⟩, by decide, trivial⟩
    · exact ⟨trivial, trivial, all_depth _ _ fun _ => ⟨by decide, trivial⟩, by decide, trivial⟩
    · exact ⟨trivial, all_depth _ _ fun _ => ⟨by decide, trivial⟩,
        all_depth _ _ fun _ => branch _ _ _ _ trivial trivial,
        all_depth _ _ fun _ => branch _ _ _ _ trivial ⟨by decide, trivial⟩,
        trivial, by decide, trivial⟩
    · exact ⟨trivial, ⟨by decide, trivial⟩,
        all_depth _ _ fun _ => branch _ _ _ _ trivial ⟨by decide, trivial⟩,
        all_depth _ _ fun _ => ⟨by decide, trivial⟩, by decide, trivial⟩
    · unfold RCC5Undec.trans
      split
      · trivial
      · exact next_depth h hh.1 M _ _ _ _
      · exact next_depth h hh.1 M _ _ _ _
      · exact ⟨⟨⟨by decide, trivial⟩, next_depth h hh.1 M _ _ _ _⟩, next_depth h hh.1 M _ _ _ _⟩
      · exact ⟨⟨⟨by decide, trivial⟩, next_depth h hh.1 M _ _ _ _⟩, next_depth h hh.1 M _ _ _ _⟩
  have hi : depth (start h M) 1 :=
    ⟨branch _ _ _ _ trivial hh.2, all_depth _ _ fun _ => ⟨trivial, by decide, trivial⟩⟩
  exact Nat.max_le.mpr ⟨Nat.succ_le_succ (rank_tr _ _ hi false),
    Nat.succ_le_succ (rank_tr _ _ hax false)⟩

variable (O : ODStruct V) (U : Nat → V → Prop)
noncomputable def model : Interp V := ⟨fun _ => True, odNet O, U⟩

theorem rel_ok (s : Bool → V) (x y : Bool) (r : Atom) :
    holds O U (rel x y r) s ↔ odNet O (s x) (s y) = r := by
  cases r with
  | eq => exact ⟨fun e => e ▸ odNet_self O (s x), odNet_eq_inv O⟩
  | pp => exact ⟨odNet_lt O, odNet_pp_inv O⟩
  | ppi => exact ⟨odNet_gt O, odNet_ppi_inv O⟩
  | dr => exact ⟨odNet_dj O, odNet_dr_inv O⟩
  | po => exact ⟨fun e => odNet_po O e.1 e.2.1 e.2.2.1 e.2.2.2, odNet_po_inv O⟩

theorem tr_ok (c : Concept) (x : Bool) (s : Bool → V) :
    holds O U (tr c x) s ↔ sat (model O U) (s x) c := by
  induction c generalizing x s with
  | top | bot | atom | natom => exact Iff.rfl
  | and c d hc hd => exact and_congr (hc _ _) (hd _ _)
  | or c d hc hd => exact or_congr (hc _ _) (hd _ _)
  | ex r c ih =>
    simp only [tr, holds, rel_ok, ih, sat, model, true_and, setVar]
    cases x <;> simp
  | all r c ih =>
    simp only [tr, holds, rel_ok, ih, sat, model, true_implies, setVar]
    have impOr (a b : Prop) : (¬a ∨ b) ↔ (a → b) := by by_cases h : a <;> simp [h]
    cases x <;> simp [impOr]

theorem sentence_ok (h : Concept) (M : List Instr) (s : Bool → V) :
    holds O U (sentence h M) s ↔ ∃ x, sat (model O U) x (enc h M) := by
  have hr : RCC5Interp (model O U) := frame_rcc5 _ (odNet_frame O) U
  simp only [sentence, holds, tr_ok, setVar, if_true]
  constructor
  · rintro ⟨⟨x,hx⟩,ha⟩
    exact ⟨x, hx, (sat_ev hr x trivial _).mpr (fun y _ => ha y)⟩
  · rintro ⟨x,hx,ha⟩
    exact ⟨⟨x,hx⟩, fun y => (sat_ev hr x trivial _).mp ha y trivial⟩

/-- Nonempty because an assignment exists. A finite carrier is covered by a list. -/
def SatK (f : F) : Prop :=
  ∃ (V : Type) (O : ODStruct V) (U : Nat → V → Prop) (s : Bool → V), holds O U f s
def FinSatK (f : F) : Prop :=
  ∃ (V : Type) (O : ODStruct V) (U : Nat → V → Prop) (s : Bool → V),
    (∃ l : List V, ∀ x, x ∈ l) ∧ holds O U f s

theorem to_order {α : Type} {I : Interp α} (hI : RCC5Interp I)
    (h : Concept) (M : List Instr) {x : α} (hx : I.dom x) (he : sat I x (enc h M)) :
    holds (odOfModel hI) (fun n y => I.val n y.val) (sentence h M) (fun _ => ⟨x,hx⟩) := by
  apply (sentence_ok _ _ _ _ _).mpr
  refine ⟨⟨x,hx⟩, ?_⟩
  have hNet : odNet (odOfModel hI) = fun a b => I.rho a.val b.val :=
    funext fun a => funext fun b => odNet_odOfModel hI a b
  unfold model
  rw [hNet]
  exact (sat_subtype I _ _ hx).mp he

theorem general (M : List Instr) :
    (∀ v, ¬ free v (sentence .bot M)) ∧ rank (sentence .bot M) ≤ 2 ∧
    (SatK (sentence .bot M) ↔ ¬ Halts M) := by
  refine ⟨closed _ _, rank_two .bot ⟨trivial,trivial⟩ _, Iff.trans ?_ (enc_general M)⟩
  constructor
  · rintro ⟨V, O, U, s, h⟩
    obtain ⟨x, hx⟩ := (sentence_ok _ _ _ _ _).mp h
    exact ⟨V, model O U, frame_rcc5 _ (odNet_frame O) U, x, trivial, hx⟩
  · rintro ⟨α, I, hI, x, hx, he⟩
    exact ⟨_, _, _, _, to_order hI _ _ hx he⟩

theorem finite (M : List Instr) :
    (∀ v, ¬ free v (sentence .top M)) ∧ rank (sentence .top M) ≤ 2 ∧
    (FinSatK (sentence .top M) ↔ Halts M) := by
  refine ⟨closed _ _, rank_two .top ⟨trivial,trivial⟩ _, Iff.trans ?_ (enc_finite M)⟩
  constructor
  · rintro ⟨V, O, U, s, ⟨l,hl⟩, h⟩
    obtain ⟨x, hx⟩ := (sentence_ok _ _ _ _ _).mp h
    exact ⟨V, model O U, frame_rcc5 _ (odNet_frame O) U,
      ⟨l, fun y _ => hl y⟩, x, trivial, hx⟩
  · rintro ⟨α, I, hI, ⟨l,hl⟩, x, hx, he⟩
    obtain ⟨ls,hls⟩ := enum_sub I.dom l
    exact ⟨_, _, _, _, ⟨ls, fun y => hls _ y.2 (hl _ y.2)⟩, to_order hI _ _ hx he⟩

#print axioms closed
#print axioms rank_two
#print axioms tr_ok
#print axioms sentence_ok
#print axioms general
#print axioms finite
end FO2Rank
