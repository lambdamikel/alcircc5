import UndecidableStandalone

/- Supplemental checks. No modification of the submitted module.
   The two overlap lemmas below adapt the proofs at lines 1510–1595 of the
   original, retaining the edge in their conclusions. -/
open POFreeLift POFreeLift.Atom POFreeLift.PosetBridge RCC5Undec
namespace Certification

/-- Two position judgments on the same walk must refer to the same index.
    Only the initial segment property and U1/U2 are needed besides At. -/
theorem position_unique {α : Type} {I : Interp α} {Ch U : α → Nat → Prop}
    {B T : α → Prop} {c : Nat → α} {V : Nat → Prop} {z : α} {p q : Nat}
    (w : Walk I Ch B T c V) (u : Pos I Ch T U)
    (hp : At I T U c V z p) (hq : At I T U c V z q) : p = q := by
  obtain ⟨x, edge, colour⟩ := u.wit z _ (Nat.mod_lt p (by decide)) hp.u
  have same := u.only z x _ _ (Nat.mod_lt q (by decide)) (Nat.mod_lt p (by decide))
    hq.u colour edge
  have bound : ∀ {i j}, At I T U c V z i → At I T U c V z j → j ≤ i + 3 := by
    intro i j lo hi
    apply Classical.byContradiction
    intro far
    have above := lo.up (i+2) (w.le hi.v (by omega)) (by omega)
    have below := hi.dn (i+2) (by omega)
    rw [above] at below
    cases below
  have left := bound hp hq
  have right := bound hq hp
  omega

section Edges
variable {α : Type} {I : Interp α}
variable {h : Concept} {M : List Instr} (hI : RCC5Interp I) (hd : ∀ x, I.dom x) (hG : Good I h M)
  {c : Nat → Nat → α} {V : Nat → Nat → Prop} (hS : Setup I c V)
include hI hd hG hS

/-- the three counters move together, each by what its colour says -/
theorem next_with_edge {z : α} {m n t q i j k : Nat} (hz : Here I c V z m n t)
    (hn : sat I z (next h M q i j k)) :
    ∃ z' m' n' t', I.rho z z' = po ∧ sat I z' (stC h M q) ∧ Here I c V z' m' n' t' ∧
      (m' ≤ m + 3 ∧ m ≤ m' + 3 ∧ m' % 5 = i % 5) ∧ (n' ≤ n + 3 ∧ n ≤ n' + 3 ∧ n' % 5 = j % 5) ∧
      (t' ≤ t + 3 ∧ t ≤ t' + 3 ∧ t' % 5 = k % 5) := by
  obtain ⟨z', _, hr, h1, h2, h3, h4⟩ := hn
  obtain ⟨m', a1, a2, a3, a4⟩ := at_step hI hd (hG.chain 0 (by omega)) (hS.walk 0 (by omega))
    (hG.pos 0 (by omega)) hz.h0 hr (Nat.mod_lt i (by omega)) h2
  obtain ⟨n', b1, b2, b3, b4⟩ := at_step hI hd (hG.chain 1 (by omega)) (hS.walk 1 (by omega))
    (hG.pos 1 (by omega)) hz.h1 hr (Nat.mod_lt j (by omega)) h3
  obtain ⟨t', c1, c2, c3, c4⟩ := at_step hI hd (hG.chain 2 (by omega)) (hS.walk 2 (by omega))
    (hG.pos 2 (by omega)) hz.h2 hr (Nat.mod_lt k (by omega)) h4
  exact ⟨z', m', n', t', hr, h1, ⟨a1, b1, c1⟩, ⟨a2, a3, a4⟩, ⟨b2, b3, b4⟩, ⟨c2, c3, c4⟩⟩

/-- **ONE STEP.**  A region at the positions of a configuration has an overlapping region at the
    positions of the NEXT configuration of the machine. -/
theorem step_with_edge {z : α} {s : Cfg} {t : Nat} (hq : s.pc < M.length) (hzq : I.val (aQ s.pc) z)
    (hz : Here I c V z s.a s.b t) :
    ∃ z', I.rho z z' = po ∧ sat I z' (stC h M (step M s).pc) ∧
      Here I c V z' (step M s).a (step M s).b (t + 1) := by
  have ht := hG.state z s.pc (s.a % 5) (s.b % 5) (t % 5) hq (Nat.mod_lt _ (by omega))
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hzq hz.h0.u hz.h1.u hz.h2.u
  have hget : M[s.pc]? = some M[s.pc] := List.getElem?_eq_getElem hq
  unfold RCC5Undec.trans at ht
  unfold step
  rw [hget] at ht ⊢
  cases hins : M[s.pc] with
  | inc r q =>
      rw [hins] at ht
      cases r with
      | false =>
          obtain ⟨z', m', n', t', edge, e1, e2, e3, e4, e5⟩ := next_with_edge hI hd hG hS hz ht
          have : m' = s.a + 1 := by omega
          have : n' = s.b := by omega
          have : t' = t + 1 := by omega
          subst_vars
          exact ⟨z', edge, e1, e2⟩
      | true =>
          obtain ⟨z', m', n', t', edge, e1, e2, e3, e4, e5⟩ := next_with_edge hI hd hG hS hz ht
          have : m' = s.a := by omega
          have : n' = s.b + 1 := by omega
          have : t' = t + 1 := by omega
          subst_vars
          exact ⟨z', edge, e1, e2⟩
  | dec r qz qn =>
      rw [hins] at ht
      cases r with
      | false =>
          rcases ht with ⟨⟨b, _, hzb, hb⟩, ht⟩ | ht
          · have h0 := at_zero hI hd (hG.chain 0 (by omega)) (hS.walk 0 (by omega))
              (hG.pos 0 (by omega)) hz.h0 hb hzb
            obtain ⟨z', m', n', t', edge, e1, e2, e3, e4, e5⟩ := next_with_edge hI hd hG hS hz ht
            have : m' = s.a := by omega
            have : n' = s.b := by omega
            have : t' = t + 1 := by omega
            subst_vars
            simp only [h0, if_true]
            exact ⟨z', edge, e1, by rw [← h0]; exact e2⟩
          · obtain ⟨z', m', n', t', edge, e1, e2, e3, e4, e5⟩ := next_with_edge hI hd hG hS hz ht
            have hne : s.a ≠ 0 := by omega
            have : m' = s.a - 1 := by omega
            have : n' = s.b := by omega
            have : t' = t + 1 := by omega
            subst_vars
            simp only [hne, if_false]
            exact ⟨z', edge, e1, e2⟩
      | true =>
          rcases ht with ⟨⟨b, _, hzb, hb⟩, ht⟩ | ht
          · have h0 := at_zero hI hd (hG.chain 1 (by omega)) (hS.walk 1 (by omega))
              (hG.pos 1 (by omega)) hz.h1 hb hzb
            obtain ⟨z', m', n', t', edge, e1, e2, e3, e4, e5⟩ := next_with_edge hI hd hG hS hz ht
            have : m' = s.a := by omega
            have : n' = s.b := by omega
            have : t' = t + 1 := by omega
            subst_vars
            simp only [h0, if_true]
            exact ⟨z', edge, e1, by rw [← h0]; exact e2⟩
          · obtain ⟨z', m', n', t', edge, e1, e2, e3, e4, e5⟩ := next_with_edge hI hd hG hS hz ht
            have hne : s.b ≠ 0 := by omega
            have : m' = s.a := by omega
            have : n' = s.b - 1 := by omega
            have : t' = t + 1 := by omega
            subst_vars
            simp only [hne, if_false]
            exact ⟨z', edge, e1, e2⟩

end Edges

/-- Finite families of extensionally distinct nonempty sets over a finite
    point space. Both enumerations can contain duplicates. -/
def FinSetSat (C : Concept) : Prop :=
  ∃ (A P : Type) (reg : A → P → Prop) (val : Nat → A → Prop) (x : A),
    (∃ l : List A, ∀ y, y ∈ l) ∧ (∃ l : List P, ∀ p, p ∈ l) ∧
    (∀ y, ∃ p, reg y p) ∧ (∀ y z, (∀ p, reg y p ↔ reg z p) → y = z) ∧
    sat ⟨fun _ => True, setRel reg, val⟩ x C

theorem pairRelation {A : Type} (O : ODStruct A) : setRel O.eta = odNet O := by
  classical
  funext x y
  have he : (∀ p, O.eta x p ↔ O.eta y p) ↔ x = y :=
    ⟨O.eta_inj, by rintro rfl p; exact Iff.rfl⟩
  by_cases h : x = y
  · subst y
    simp [setRel, odNet]
  · simp only [setRel, odNet, he, ODStruct.eta_sub_iff, ← ODStruct.eta_disj_iff,
      ODStruct.le, h, Ne.symm h, false_or, if_false]

theorem finite_bridge (C : Concept) : FinSatisfiable C ↔ FinSetSat C := by
  constructor
  · rintro ⟨A, I, hI, ⟨l, hl⟩, x, hx, hs⟩
    let D := {v : A // I.dom v}
    let O := odOfModel hI
    obtain ⟨d, hd⟩ := enum_sub I.dom l
    have cover : ∀ y : D, y ∈ d := fun y => hd y.val y.property (hl _ y.property)
    refine ⟨D, D × D, O.eta, (fun n y => I.val n y.val), ⟨x, hx⟩,
      ⟨d, cover⟩, ⟨d.flatMap (fun y => d.map (Prod.mk y)), ?_⟩,
      (fun y => ⟨(y,y), O.eta_self y⟩), (fun _ _ h => O.eta_inj h), ?_⟩
    · rintro ⟨a,b⟩
      exact List.mem_flatMap.mpr ⟨a, cover a, List.mem_map.mpr ⟨b, cover b, rfl⟩⟩
    · have rel : setRel O.eta = (fun a b : D => I.rho a.val b.val) :=
        (pairRelation O).trans (funext (fun a => funext (fun b => odNet_odOfModel hI a b)))
      rw [rel]
      exact (sat_subtype I C x hx).mp hs
  · rintro ⟨A, P, reg, val, x, ⟨l, hl⟩, _, ne, inj, hs⟩
    refine ⟨A, ⟨fun _ => True, setRel reg, val⟩, ?_, ⟨l, fun y _ => hl y⟩, x, trivial, hs⟩
    have rel : setRel reg = odNet (setOD reg ne) :=
      funext (fun y => funext (fun z => setRel_odNet reg ne inj y z))
    rw [rel]
    exact frame_rcc5 _ (odNet_frame _) val

theorem finite_sets (M : List Instr) : FinSetSat (enc .top M) ↔ Halts M :=
  (finite_bridge _).symm.trans (enc_finite M)

#check @position_unique
#check @next_with_edge
#check @step_with_edge
#check @finite_bridge
#check @finite_sets
#print axioms position_unique
#print axioms next_with_edge
#print axioms step_with_edge
#print axioms pairRelation
#print axioms finite_bridge
#print axioms finite_sets
end Certification
