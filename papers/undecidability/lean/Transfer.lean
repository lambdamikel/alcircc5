import UndecidableStandalone

/- A counterexample to extending the translation on p. 29 of Lutz &
   Wolter (2006) unchanged to arbitrary subfamilies. Lemma 27 itself
   assumes a stronger class. Its statement is not contradicted. -/
open POFreeLift POFreeLift.Atom POFreeLift.PosetBridge
namespace Transfer

/-- The source formula p ∧ ¬◇₁ p cannot hold in any S5³ product. -/
theorem source_impossible {A B C : Type} (p : A → B → C → Prop) (a : A) (b : B) (c : C) :
    ¬ (p a b c ∧ ¬ ∃ a', p a' b c) :=
  fun h => h.2 ⟨a, h.1⟩

-- Take three singletons and the three-element set. Omit all two-element sets.
inductive Region | one | two | three | whole
deriving DecidableEq
open Region

def rel : Region → Region → Atom
  | one, one | two, two | three, three | whole, whole => eq
  | _, whole => pp
  | whole, _ => ppi
  | _, _ => dr

-- 1,2,3 are a₁,a₂,a₃. 4,5,6,7,8 are d,d₁₂,d₁₃,d₂₃,p.
def label (n : Nat) : Region → Bool
  | one => n == 1
  | two => n == 2
  | three => n == 3
  | whole => 4 ≤ n && n ≤ 8

def model : Interp Region :=
  ⟨fun _ => True, rel, fun n r => label n r = true⟩

theorem frame : RCC5Interp model where
  refl_eq := by intro x _; cases x <;> rfl
  eq_id := by intro x y _ _; cases x <;> cases y <;> decide
  conv_ := by intro x y _ _; cases x <;> cases y <;> rfl
  comp_ := by
    intro x y z _ _ _
    cases x <;> cases y <;> cases z <;> decide

def worlds := [one,two,three,whole]

theorem covered (r : Region) : r ∈ worlds := by
  cases r <;> simp [worlds]

/-- A verified evaluator specific to these four worlds. -/
def eval (x : Region) : Concept → Bool
  | .top => true
  | .bot => false
  | .atom n => label n x
  | .natom n => !(label n x)
  | .and c d => eval x c && eval x d
  | .or c d => eval x c || eval x d
  | .ex r c => worlds.any (fun y => rel x y == r && eval y c)
  | .all r c => worlds.all (fun y => !(rel x y == r) || eval y c)

theorem eval_correct (c : Concept) (x : Region) : eval x c = true ↔ sat model x c := by
  induction c generalizing x with
  | top | bot | atom | natom => simp [sat, model, eval]
  | and a b ha hb | or a b ha hb => simp [sat, eval, ha, hb]
  | ex r c ih => simp [sat, eval, List.any_eq_true, covered, ih, model]
  | all r c ih =>
    simp only [eval, List.all_eq_true, covered, true_implies, Bool.or_eq_true,
      Bool.not_eq_true', beq_eq_false_iff_ne, ih, sat]
    change (∀ y, rel x y ≠ r ∨ sat model y c) ↔
      (∀ y, True → rel x y = r → sat model y c)
    constructor
    · intro h y _ hr
      exact (h y).resolve_left (fun hn => hn hr)
    · intro h y
      by_cases hr : rel x y = r
      · exact Or.inr (h y trivial hr)
      · exact Or.inl hr

def all3 (f : Nat → Concept) : Concept := .and (f 1) (.and (f 2) (f 3))

-- (8.1)–(8.3). The local atom in someWorld handles the identity case.
def disjointAxes : Concept := all3 fun i => .or (.natom i) (all3 fun j =>
  .and (.all pp (.natom j)) (.and (.all ppi (.natom j)) (.all po (.natom j))))

def separate : Concept := .and (.or (.natom 1) (.natom 2))
  (.and (.or (.natom 1) (.natom 3)) (.or (.natom 2) (.natom 3)))

def someWorld (i : Nat) : Concept :=
  .or (.atom i) (.or (.ex dr (.atom i)) (.or (.ex po (.atom i))
    (.or (.ex pp (.atom i)) (.ex ppi (.atom i)))))

-- (8.4)–(8.5). For cover C with Boolean complement N, expand
-- mark ↔ C ∧ ¬⟨PPI⟩C into negation normal form.
def minimal (mark : Nat) (C N : Concept) : Concept :=
  .and (.or (.natom mark) (.and C (.all ppi N)))
       (.or (.atom mark) (.or N (.ex ppi C)))

def hasAxis (i : Nat) : Concept := .ex ppi (.atom i)
def lacksAxis (i : Nat) : Concept := .all ppi (.natom i)

def triple : Concept := minimal 4 (all3 hasAxis)
  (.or (lacksAxis 1) (.or (lacksAxis 2) (lacksAxis 3)))

def pairMark (m i j : Nat) : Concept := minimal m
  (.and (hasAxis i) (hasAxis j)) (.or (lacksAxis i) (lacksAxis j))

def chi : Concept := .and disjointAxes (.and separate (.and (all3 someWorld)
  (.and triple (.and (pairMark 5 1 2) (.and (pairMark 6 1 3) (pairMark 7 2 3))))))

-- (◇₁ p)♯ = ⟨PPI⟩(d₂₃ ∧ ⟨PP⟩(d ∧ p)).
-- Its negation has translation d ∧ ¬(◇₁ p)♯.
def sharp : Concept := .and (.atom 8) (.and (.atom 4)
  (.all ppi (.or (.natom 7) (.all pp (.or (.natom 4) (.natom 8))))))

def translated : Concept := .and (RCC5Undec.ev chi) (.and (.atom 4) sharp)

theorem chi_everywhere (r : Region) : sat model r chi := by
  apply (eval_correct _ _).mp
  cases r <;> rfl

theorem translated_finite : FinSatisfiable translated := by
  refine ⟨Region, model, frame, ⟨worlds, fun r _ => covered r⟩, whole, trivial,
    (RCC5Undec.sat_ev frame whole trivial chi).mpr (fun y _ => chi_everywhere y),
    ?_, (eval_correct sharp whole).mp rfl⟩
  rfl

theorem translated_sets : SetSatisfiable translated :=
  (satisfiable_iff_set _).mp (by
    obtain ⟨A,I,hi,_,h⟩ := translated_finite
    exact ⟨A,I,hi,h⟩)

#check @source_impossible
#check @translated_finite
#check @translated_sets
#print axioms source_impossible
#print axioms frame
#print axioms eval_correct
#print axioms chi_everywhere
#print axioms translated_finite
#print axioms translated_sets
end Transfer
