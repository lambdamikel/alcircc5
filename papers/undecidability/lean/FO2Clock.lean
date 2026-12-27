import UndecidableStandalone

/- Supplement for §9 of Hereditary disjointness and two-variable logic over
   partial orders. Statements concern the original clocked RCC5 encoding.
   Adapted from the submitted enc_general and halts_of_finSat arguments. -/
open POFreeLift POFreeLift.Atom POFreeLift.PosetBridge RCC5Undec
namespace FO2Clock

/-- Even a halting program has a model with a configuration node at every time. -/
theorem infinite_witness (M : List Instr) :
    let I := J M (fun _ => True) (fun _ => True)
    RCC5Interp I ∧ (∀ k, I.dom (.z k)) ∧ sat I (.z 0) (enc .top M) := by
  have hB : Bounds M (fun _ => True) (fun _ => True) .top :=
    ⟨trivial, fun _ _ => trivial, fun _ _ h => absurd trivial h, fun _ _ _ => trivial,
      trivial, fun _ _ _ => trivial, fun _ _ _ => rfl⟩
  exact ⟨J_rcc5 M _ _, fun _ => trivial, enc_ok hB⟩

/-- The entire prefix survives in an arbitrary satisfying model. In particular,
    the H+1 points are distinct and their even subsequence is strictly ordered. -/
theorem clock_segment {α : Type} {I : Interp α} (hI : RCC5Interp I)
    (hd : ∀ x, I.dom x) {M : List Instr} {z : α} (hs : sat I z (enc .top M))
    (H : Nat) (live : ∀ k, k < H → (conf M k).pc < M.length) :
    ∃ c : Nat → α, (∀ i j, i < j → j ≤ H → c i ≠ c j) ∧
      (∀ i j, i + 2 ≤ j → j ≤ H → I.rho (c i) (c j) = pp) := by
  obtain ⟨hG, c, V, hS, h0, hst⟩ := enc_unpack hI hd hs
  have hV : ∀ k, k ≤ H → V 2 k := fun k hk => by
    obtain ⟨_, _, h2⟩ := run_sim hI hd hG hS hst h0 k (fun k' hk' => live k' (by omega))
    exact h2.h2.v
  have hW := hS.walk 2 (by omega)
  have hC := hG.chain 2 (by omega)
  have gap : ∀ i j, i + 2 ≤ j → j ≤ H → I.rho (c 2 i) (c 2 j) = pp :=
    fun _ j hij hj => walk_lt' hI hd hC hW hij (hV j hj)
  refine ⟨c 2, ?_, gap⟩
  intro i j hij hj he
  by_cases h : i + 2 ≤ j
  · have h1 := gap i j h hj
    rw [he, hI.refl_eq _ (hd _)] at h1
    exact Atom.noConfusion h1
  · have : j = i + 1 := by omega
    subst j
    have h1 := hW.nxt i (hV _ hj)
    rw [he, hI.refl_eq _ (hd _)] at h1
    exact Atom.noConfusion h1

/-- A point in a partial interpretation can be replaced by its domain subtype. -/
theorem prefix_in_domain {α : Type} {I : Interp α} (hI : RCC5Interp I)
    {M : List Instr} {z : α} (hz : I.dom z) (hs : sat I z (enc .top M))
    (H : Nat) (live : ∀ k, k < H → (conf M k).pc < M.length) :
    ∃ c : Nat → {x // I.dom x}, (∀ i j, i < j → j ≤ H → c i ≠ c j) ∧
      (∀ i j, i + 2 ≤ j → j ≤ H → I.rho (c i).val (c j).val = pp) := by
  let J' : Interp {v : α // I.dom v} :=
    ⟨fun _ => True, fun a b => I.rho a.val b.val, fun n a => I.val n a.val⟩
  have hJ : RCC5Interp J' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a _; exact hI.refl_eq _ a.2
    · intro a b _ _ h; exact Subtype.ext (hI.eq_id _ _ a.2 b.2 h)
    · intro a b _ _; exact hI.conv_ _ _ a.2 b.2
    · intro a b d _ _ _; exact hI.comp_ _ _ _ a.2 b.2 d.2
  exact clock_segment hJ (fun _ => trivial)
    ((sat_subtype I _ z hz).mp hs) H live

def nextTop (m : Nat) : Nat := 5 * (m / 5 + 1)

theorem top_spec (m : Nat) :
    m < nextTop m ∧ nextTop m % 5 = 0 ∧ nextTop m ≤ m + 5 ∧
    ∀ t, m < t → t % 5 = 0 → nextTop m ≤ t := by
  unfold nextTop
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro t ht h5
  omega

/-- The two peaks may occur at different times. In one step at most one
    running maximum can rise, and then by at most one. -/
theorem peak_budget (M : List Instr) (H : Nat) :
    ∃ a b : Nat, a + b ≤ H ∧ (∀ k, k ≤ H → (conf M k).a ≤ a ∧ (conf M k).b ≤ b) ∧
      (∃ i, i ≤ H ∧ (conf M i).a = a) ∧ (∃ j, j ≤ H ∧ (conf M j).b = b) := by
  induction H with
  | zero =>
    refine ⟨0, 0, by omega, ?_, ⟨0, by omega, rfl⟩, ⟨0, by omega, rfl⟩⟩
    intro k hk
    have : k = 0 := by omega
    subst k
    exact ⟨Nat.le_refl 0, Nat.le_refl 0⟩
  | succ H ih =>
    obtain ⟨a, b, budget, bounded, ⟨i, hi, ei⟩, ⟨j, hj, ej⟩⟩ := ih
    refine ⟨max a (conf M (H+1)).a, max b (conf M (H+1)).b, ?_, ?_, ?_, ?_⟩
    · obtain ⟨ha,hb⟩ := bounded H (by omega)
      rw [conf]
      unfold step
      split
      · omega
      · simp only []; omega
      · simp only []; omega
      · split <;> (simp only []; omega)
      · split <;> (simp only []; omega)
    · intro k hk
      by_cases he : k = H + 1
      · subst k; omega
      · have := bounded k (by omega); omega
    · by_cases h : (conf M (H+1)).a ≤ a
      · exact ⟨i, by omega, by omega⟩
      · exact ⟨H+1, by omega, by omega⟩
    · by_cases h : (conf M (H+1)).b ≤ b
      · exact ⟨j, by omega, by omega⟩
      · exact ⟨H+1, by omega, by omega⟩

/-- The arithmetic count for the three individual cutoffs in §9.
    This is not a formal verification of the new variable-cutoff model. -/
theorem size_budget (M : List Instr) (H : Nat) :
    ∃ a b : Nat, (∀ k, k ≤ H → (conf M k).a < nextTop a ∧
      (conf M k).b < nextTop b ∧ k < nextTop H) ∧
      (H+1) + (nextTop a + 1) + (nextTop b + 1) + (nextTop H + 1) ≤ 3*H+19 := by
  obtain ⟨a, b, hab, h, _⟩ := peak_budget M H
  have ta := top_spec a
  have tb := top_spec b
  have tH := top_spec H
  refine ⟨a, b, ?_, by omega⟩
  intro k hk
  have := h k hk
  omega

#print axioms infinite_witness
#print axioms clock_segment
#print axioms prefix_in_domain
#print axioms top_spec
#print axioms peak_budget
#print axioms size_budget
end FO2Clock
