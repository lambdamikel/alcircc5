import Undecidable
/-! The encoding lies OUTSIDE the two certified decidable fragments of `POFreeLift.lean`
    (it must: otherwise `decidableSat_cone` / `decidableSat_dfrag` would decide halting). -/
open POFreeLift
theorem not_pofree (h : Concept) (M) : ¬ POFree (RCC5Undec.enc h M) := by
  intro hp; exact hp.2.2.2.1.1 rfl
theorem not_dfrag (h : Concept) (M) : ¬ DFrag (RCC5Undec.enc h M) := by
  intro hp; exact hp.2.2.1.1 rfl
example : pofreeB (RCC5Undec.enc .bot [.inc false 0]) = false := by decide
example : dfragB (RCC5Undec.enc .bot [.inc false 0]) = false := by decide
#print axioms not_pofree
#print axioms not_dfrag
#check @decidableSat_cone
#check @decidableSat_dfrag
