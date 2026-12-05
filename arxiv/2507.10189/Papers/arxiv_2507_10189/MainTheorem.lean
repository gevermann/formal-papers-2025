module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Cameron, "A new look at twin
   reduction", arXiv:2507.10189, https://arxiv.org/abs/2507.10189. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10189.Cographs

/-!
# Join of Sibling Partitions and Unique Maximal Sibling Partition

This module formalizes Section 3 of Peter J. Cameron, *"A new look at twin reduction"*
(`arXiv:2507.10189`), under standard Lean axioms:

1. **Partition refinement order, join graph, and join closure of sibling partitions**:
   - Equivalence between `P₁ ≤ P₂` in `Setoid V` and every `P₁`-part being contained in a
     `P₂`-part (`setoid_le_iff_subset_part`), together with the graph `joinPartGraph P₁ P₂` whose
     connected components are precisely the parts of `P₁ ⊔ P₂` (`joinPartGraph_reachable_iff_sup`).
   - Any four vertices forming an induced `P₄` in `G` lie in pairwise distinct parts of any sibling
     partition (`IsSiblingPartition.not_rel_of_p4`), yielding closure of `IsSiblingPartition` under
     arbitrary suprema (`isSiblingPartition_sSup`), binary joins (`IsSiblingPartition.sup`), and
     finite suprema (`isSiblingPartition_finsetSup`).
2. **Unique maximal sibling partition and complete twin reduction**:
   - The coarsest sibling partition `maxSiblingPartition G`, proof that it is the greatest sibling
     partition (`isGreatest_isSiblingPartition`), and twin-freeness of the quotient graph
     `quotientGraph G (maxSiblingPartition G)`
     (`not_hasTwinPair_quotientGraph_maxSiblingPartition`).
   - Exact coincidence on finite graphs between complete twin reduction and `maxSiblingPartition G`
     (`IsCompleteTwinReduction.eq_maxSiblingPartition`,
     `isCompleteTwinReduction_maxSiblingPartition`,
     `isCompleteTwinReduction_iff_eq_maxSiblingPartition`, `IsCompleteTwinReduction.unique`),
     together with the induced-subgraph isomorphism characterization for complete vertex-deletion
     twin reductions
     (`IsCompleteTwinDeleteReduction.nonempty_iso_quotientGraph_maxSiblingPartition`,
     `IsCompleteTwinDeleteReduction.nonempty_iso`).
3. **Extremal cases and symmetries**:
   - `maxSiblingPartition G = ⊥ ↔ ¬ G.HasTwinPair` (`maxSiblingPartition_eq_bot_iff`) and
     `maxSiblingPartition G = ⊤ ↔ G.IsCograph` (`maxSiblingPartition_eq_top_iff`).
   - Complement invariance (`maxSiblingPartition_compl`) and graph isomorphism / automorphism
     invariance (`Iso.maxSiblingPartition_comap`, `Iso.maxSiblingPartition_rel_iff`,
     `Iso.quotientGraphMaxSiblingPartition`).
4. **Concrete witnesses**:
   - `maxSiblingPartition pawGraph = ⊤`, `maxSiblingPartition (pathGraph 4) = ⊥`,
     `maxSiblingPartition (cycleGraph 5) = ⊥`, and a genuine intermediate graph satisfying
     `⊥ < maxSiblingPartition G < ⊤`.

## Main declarations

* `Papers.arxiv_2507_10189.setoid_le_iff_subset_part`,
  `Papers.arxiv_2507_10189.joinPartGraph`,
  `Papers.arxiv_2507_10189.joinPartGraph_reachable_iff_sup`
* `Papers.arxiv_2507_10189.IsSiblingPartition.not_rel_of_p4`,
  `Papers.arxiv_2507_10189.isSiblingPartition_sSup`,
  `Papers.arxiv_2507_10189.IsSiblingPartition.sup`,
  `Papers.arxiv_2507_10189.isSiblingPartition_finsetSup`
* `Papers.arxiv_2507_10189.maxSiblingPartition`,
  `Papers.arxiv_2507_10189.isSiblingPartition_maxSiblingPartition`,
  `Papers.arxiv_2507_10189.le_maxSiblingPartition`,
  `Papers.arxiv_2507_10189.isGreatest_isSiblingPartition`,
  `Papers.arxiv_2507_10189.not_hasTwinPair_quotientGraph_maxSiblingPartition`
* `Papers.arxiv_2507_10189.IsCompleteTwinReduction.eq_maxSiblingPartition`,
  `Papers.arxiv_2507_10189.isCompleteTwinReduction_maxSiblingPartition`,
  `Papers.arxiv_2507_10189.isCompleteTwinReduction_iff_eq_maxSiblingPartition`,
  `Papers.arxiv_2507_10189.IsCompleteTwinReduction.unique`,
  `Papers.arxiv_2507_10189.IsCompleteTwinDeleteReduction.nonempty_iso`
* `Papers.arxiv_2507_10189.maxSiblingPartition_eq_bot_iff`,
  `Papers.arxiv_2507_10189.maxSiblingPartition_eq_top_iff`,
  `Papers.arxiv_2507_10189.maxSiblingPartition_compl`,
  `Papers.arxiv_2507_10189.Iso.maxSiblingPartition_comap`,
  `Papers.arxiv_2507_10189.Iso.quotientGraphMaxSiblingPartition`

## Source correspondence

Corresponds to `twins.tex`, Section 3 ("The main theorem",
lines 136–224):
* Lines 138–145 (finer/coarser order and join of two partitions via connected components):
  `setoid_le_iff_subset_part`, `joinPartGraph`, `joinPartGraph_reachable_iff_sup`.
* Lines 147–150 and 156–199 (Theorem 3.1(i), join of sibling partitions):
  `IsSiblingPartition.not_rel_of_p4`, `isSiblingPartition_sSup`, `IsSiblingPartition.sup`.
* Lines 151–154 and 203–215 (Theorem 3.1(ii), unique maximal sibling partition and complete twin
  reduction): `maxSiblingPartition`, `isGreatest_isSiblingPartition`,
  `not_hasTwinPair_quotientGraph_of_isGreatest_sibling`,
  `not_hasTwinPair_quotientGraph_maxSiblingPartition`,
  `eq_maxSiblingPartition_of_isSiblingPartition_not_hasTwinPair`,
  `IsCompleteTwinReduction.eq_maxSiblingPartition`, `isCompleteTwinReduction_maxSiblingPartition`,
  `isCompleteTwinReduction_iff_eq_maxSiblingPartition`, `IsCompleteTwinReduction.unique`.
* Lines 217–224 (extremal twin-free and cograph cases):
  `maxSiblingPartition_eq_bot_iff`, `maxSiblingPartition_eq_top_iff`, and concrete witnesses.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_10189

/-! ### Partition refinement order, join graph, and join closure of sibling partitions -/

section PartitionOrderAndJoin

variable {V : Type*}

/-- A partition `P₁ : Setoid V` is finer than `P₂ : Setoid V` (`P₁ ≤ P₂`) if and only if every
equivalence class of `P₁` is contained in an equivalence class of `P₂`. -/
theorem setoid_le_iff_subset_part {P₁ P₂ : Setoid V} :
    P₁ ≤ P₂ ↔
      ∀ q₁ : Quotient P₁, ∃ q₂ : Quotient P₂,
        {v : V | (⟦v⟧ : Quotient P₁) = q₁} ⊆ {v : V | (⟦v⟧ : Quotient P₂) = q₂} := by
  refine ⟨fun hle q₁ ↦ ?_, fun hsub u v huv ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := Quotient.exists_rep q₁
    refine ⟨⟦u⟧, fun v hv ↦ Quotient.sound (hle (Quotient.exact hv))⟩
  · obtain ⟨q₂, hq₂⟩ := hsub ⟦u⟧
    have hu : (⟦u⟧ : Quotient P₂) = q₂ := hq₂ rfl
    have hv : (⟦v⟧ : Quotient P₂) = q₂ := hq₂ (Quotient.sound (P₁.symm huv))
    exact Quotient.exact (hu.trans hv.symm)

/-- The auxiliary graph on `V` whose edges join distinct vertices lying in a common part of `P₁`
or a common part of `P₂`; its connected components are the parts of `P₁ ⊔ P₂`. -/
def joinPartGraph (P₁ P₂ : Setoid V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (P₁ u v ∨ P₂ u v)
  symm.symm _ _ := fun ⟨hne, h⟩ ↦ ⟨hne.symm, h.imp P₁.symm P₂.symm⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional expansion of adjacency in `joinPartGraph`. -/
theorem joinPartGraph_def (P₁ P₂ : Setoid V) (u v : V) :
    (joinPartGraph P₁ P₂).Adj u v = (u ≠ v ∧ (P₁ u v ∨ P₂ u v)) := rfl

/-- Adjacency characterization in `joinPartGraph`. -/
@[simp, grind =]
theorem joinPartGraph_adj {P₁ P₂ : Setoid V} {u v : V} :
    (joinPartGraph P₁ P₂).Adj u v ↔ u ≠ v ∧ (P₁ u v ∨ P₂ u v) := Iff.rfl

/-- Two vertices are reachable in `joinPartGraph P₁ P₂` if and only if they belong to the same part
of the setoid join `P₁ ⊔ P₂`. -/
theorem joinPartGraph_reachable_iff_sup {P₁ P₂ : Setoid V} {u v : V} :
    (joinPartGraph P₁ P₂).Reachable u v ↔ (P₁ ⊔ P₂) u v := by
  refine ⟨fun hr ↦ ?_, fun hsup ↦ ?_⟩
  · obtain ⟨w⟩ := hr
    induction w with
    | nil => exact (P₁ ⊔ P₂).refl _
    | cons hadj _ ih =>
      have hadj' : (P₁ ⊔ P₂) _ _ :=
        hadj.2.elim (fun h ↦ Setoid.le_def.mp le_sup_left h)
          (fun h ↦ Setoid.le_def.mp le_sup_right h)
      exact (P₁ ⊔ P₂).trans hadj' ih
  · rw [Setoid.sup_eq_eqvGen] at hsup
    induction hsup with
    | rel x y hxy =>
      rcases eq_or_ne x y with rfl | hne
      · exact SimpleGraph.Reachable.rfl
      · exact SimpleGraph.Adj.reachable ⟨hne, hxy⟩
    | refl _ => exact SimpleGraph.Reachable.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Each connected component of `joinPartGraph P₁ P₂` equals the corresponding `P₁ ⊔ P₂`-class. -/
theorem joinPartGraph_connectedComponent_supp_eq (P₁ P₂ : Setoid V) (u : V) :
    ((joinPartGraph P₁ P₂).connectedComponentMk u).supp =
      {v : V | (⟦v⟧ : Quotient (P₁ ⊔ P₂)) = ⟦u⟧} := by
  ext v
  simp only [SimpleGraph.ConnectedComponent.mem_supp_iff,
    SimpleGraph.ConnectedComponent.eq, Set.mem_ofPred_eq, Quotient.eq]
  exact joinPartGraph_reachable_iff_sup

private lemma not_all_four_in_part {G : SimpleGraph V} {P : Setoid V}
    (hP : IsSiblingPartition G P) {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hnac : ¬ G.Adj a c) (hnad : ¬ G.Adj a d) (hnbd : ¬ G.Adj b d)
    (hpab : P a b) (hpac : P a c) (hpad : P a d) : False := by
  have hcog := (SimpleGraph.isCograph_iff_forall_four.mp (hP.induce_isCograph ⟦a⟧))
  exact hcog ⟨a, rfl⟩ ⟨b, Quotient.sound (P.symm hpab)⟩ ⟨c, Quotient.sound (P.symm hpac)⟩
    ⟨d, Quotient.sound (P.symm hpad)⟩ ⟨hab, hbc, hcd, hnac, hnad, hnbd⟩

private lemma mod_adj_iff_of_rel {G : SimpleGraph V} {P : Setoid V}
    (hP : IsSiblingPartition G P) {u v z : V} (huv : P u v) (hnuz : ¬ P u z) :
    G.Adj u z ↔ G.Adj v z :=
  (isModularSetoid_iff.mp hP.isModularSetoid ⟦u⟧).adj_iff_left
    (fun hz ↦ hnuz (P.symm (Quotient.exact hz))) rfl (Quotient.sound (P.symm huv))

/-- Any four vertices forming an induced `P₄` in `G` lie in pairwise distinct parts of any sibling
partition `P` of `G`. -/
theorem IsSiblingPartition.not_rel_of_p4 {G : SimpleGraph V} {P : Setoid V}
    (hP : IsSiblingPartition G P) {a b c d : V}
    (hp4 : G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d) :
    ¬ P a b ∧ ¬ P a c ∧ ¬ P a d ∧ ¬ P b c ∧ ¬ P b d ∧ ¬ P c d := by
  obtain ⟨hab, hbc, hcd, hnac, hnad, hnbd⟩ := hp4
  have hnot_ab : ¬ P a b := fun hpab ↦ by
    by_cases hpac : P a c
    · by_cases hpad : P a d
      · exact not_all_four_in_part hP hab hbc hcd hnac hnad hnbd hpab hpac hpad
      · exact hnad ((mod_adj_iff_of_rel hP hpac hpad).mpr hcd)
    · exact hnac ((mod_adj_iff_of_rel hP hpab hpac).mpr hbc)
  have hnot_ac : ¬ P a c := fun hpac ↦ by
    by_cases hpad : P a d
    · by_cases hpab : P a b
      · exact not_all_four_in_part hP hab hbc hcd hnac hnad hnbd hpab hpac hpad
      · exact hnbd ((mod_adj_iff_of_rel hP hpad hpab).mp hab).symm
    · exact hnad ((mod_adj_iff_of_rel hP hpac hpad).mpr hcd)
  have hnot_ad : ¬ P a d := fun hpad ↦ by
    by_cases hpab : P a b
    · exact hnot_ab hpab
    · exact hnbd ((mod_adj_iff_of_rel hP hpad hpab).mp hab).symm
  have hnot_bc : ¬ P b c := fun hpbc ↦ by
    by_cases hpba : P b a
    · exact hnot_ab (P.symm hpba)
    · exact hnac ((mod_adj_iff_of_rel hP hpbc hpba).mp hab.symm).symm
  have hnot_bd : ¬ P b d := fun hpbd ↦ by
    by_cases hpba : P b a
    · exact hnot_ab (P.symm hpba)
    · exact hnad ((mod_adj_iff_of_rel hP hpbd hpba).mp hab.symm).symm
  have hnot_cd : ¬ P c d := fun hpcd ↦ by
    by_cases hpcb : P c b
    · exact hnot_bc (P.symm hpcb)
    · exact hnbd ((mod_adj_iff_of_rel hP hpcd hpcb).mp hbc.symm).symm
  exact ⟨hnot_ab, hnot_ac, hnot_ad, hnot_bc, hnot_bd, hnot_cd⟩

private def JoinChain (R : V → V → Prop) : ℕ → V → V → Prop
  | 0, x, y => x = y
  | n + 1, x, y => ∃ z : V, R x z ∧ JoinChain R n z y

private lemma joinChain_trans {R : V → V → Prop} {n m : ℕ} {x y z : V}
    (h₁ : JoinChain R n x y) (h₂ : JoinChain R m y z) : JoinChain R (n + m) x z := by
  induction n generalizing x with
  | zero =>
    subst h₁
    simpa [Nat.zero_add] using h₂
  | succ n ih =>
    obtain ⟨w, hxw, hwy⟩ := h₁
    rw [Nat.succ_add]
    exact ⟨w, hxw, ih hwy⟩

private lemma joinChain_symm {R : V → V → Prop} (hR : ∀ x y, R x y → R y x) {n : ℕ} {x y : V}
    (h : JoinChain R n x y) : JoinChain R n y x := by
  induction n generalizing x y with
  | zero => exact h.symm
  | succ n ih =>
    obtain ⟨z, hxz, hzy⟩ := h
    have h1 : JoinChain R 1 z x := ⟨x, hR x z hxz, rfl⟩
    simpa [Nat.add_comm] using joinChain_trans (ih hzy) h1

private lemma exists_joinChain_of_eqvGen {R : V → V → Prop} (hR : ∀ x y, R x y → R y x)
    {x y : V} (h : Relation.EqvGen R x y) : ∃ n : ℕ, JoinChain R n x y := by
  induction h with
  | rel _ _ hr => exact ⟨1, _, hr, rfl⟩
  | refl _ => exact ⟨0, rfl⟩
  | symm _ _ _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n, joinChain_symm hR hn⟩
  | trans _ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨n, hn⟩ := ih₁
    obtain ⟨m, hm⟩ := ih₂
    exact ⟨n + m, joinChain_trans hn hm⟩

private lemma not_p4_joinChain {G : SimpleGraph V} {S : Set (Setoid V)}
    (hS : ∀ P ∈ S, IsSiblingPartition G P) :
    ∀ (n : ℕ) (a b c d : V),
      ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d ∧
        JoinChain (fun x y ↦ ∃ P ∈ S, P x y) n a d) := by
  intro n
  induction n with
  | zero =>
    rintro a b c d ⟨_, _, hcd, hnac, _, _, h0⟩
    change a = d at h0
    subst h0
    exact hnac hcd.symm
  | succ n ih =>
    rintro a b c d ⟨hab, hbc, hcd, hnac, hnad, hnbd, x₂, ⟨P, hPS, hPax⟩, hchain⟩
    have hP : IsSiblingPartition G P := hS P hPS
    obtain ⟨_, hnot_ac, hnot_ad, _, _, _⟩ :=
      hP.not_rel_of_p4 ⟨hab, hbc, hcd, hnac, hnad, hnbd⟩
    have hnot_ab : ¬ P a b :=
      (hP.not_rel_of_p4 ⟨hab, hbc, hcd, hnac, hnad, hnbd⟩).1
    have hx₂b : G.Adj x₂ b := (mod_adj_iff_of_rel hP hPax hnot_ab).mp hab
    have hx₂c : ¬ G.Adj x₂ c := mt (mod_adj_iff_of_rel hP hPax hnot_ac).mpr hnac
    have hx₂d : ¬ G.Adj x₂ d := mt (mod_adj_iff_of_rel hP hPax hnot_ad).mpr hnad
    exact ih x₂ b c d ⟨hx₂b, hbc, hcd, hx₂c, hx₂d, hnbd, hchain⟩

/-- The supremum `sSup S` of any family `S : Set (Setoid V)` of modular setoids of `G` is again a
modular setoid of `G`. -/
theorem isModularSetoid_sSup {G : SimpleGraph V} {S : Set (Setoid V)}
    (hS : ∀ P ∈ S, IsModularSetoid G P) : IsModularSetoid G (sSup S) := by
  rw [isModularSetoid_iff]
  intro q x hx u v hu hv
  change (⟦x⟧ : Quotient (sSup S)) ≠ q at hx
  have huv : (sSup S) u v := Quotient.exact (hu.trans hv.symm)
  have hx_not : ∀ w : V, (sSup S) u w → ¬ (sSup S) x w := fun w huw hxw ↦
    hx ((Quotient.sound ((sSup S).trans hxw ((sSup S).symm huw))).trans hu)
  rw [Setoid.sSup_eq_eqvGen] at huv
  suffices ∀ a b : V, Relation.EqvGen (fun y z ↦ ∃ P : Setoid V, P ∈ S ∧ P y z) a b →
      ((sSup S) u a → (G.Adj x a ↔ G.Adj x b) ∧ (sSup S) u b) from
    (this u v huv ((sSup S).refl u)).1
  intro a b hab
  induction hab with
  | rel y z hyz =>
    intro huy
    obtain ⟨P, hPS, hPyz⟩ := hyz
    have hyz_sup : (sSup S) y z := Setoid.le_def.mp (le_sSup hPS) hPyz
    have huz : (sSup S) u z := (sSup S).trans huy hyz_sup
    have hxy : ¬ (sSup S) x y := hx_not y huy
    refine ⟨?_, huz⟩
    have hxP : (⟦x⟧ : Quotient P) ≠ ⟦y⟧ :=
      fun heq ↦ hxy (Setoid.le_def.mp (le_sSup hPS) (Quotient.exact heq))
    exact (isModularSetoid_iff.mp (hS P hPS)) ⟦y⟧ hxP rfl (Quotient.sound (P.symm hPyz))
  | refl y => exact fun huy ↦ ⟨Iff.rfl, huy⟩
  | symm y z hyz ih =>
    intro huz
    have hyz_sup : (sSup S) y z := by
      rw [Setoid.sSup_eq_eqvGen]; exact hyz
    have huy : (sSup S) u y := (sSup S).trans huz ((sSup S).symm hyz_sup)
    exact ⟨(ih huy).1.symm, huy⟩
  | trans y z w _ _ ihyz ihzw =>
    intro huy
    obtain ⟨h1, huz⟩ := ihyz huy
    obtain ⟨h2, huw⟩ := ihzw huz
    exact ⟨h1.trans h2, huw⟩

/-- The supremum `sSup S` of any family `S : Set (Setoid V)` of sibling partitions of `G` is again
a sibling partition of `G`. -/
theorem isSiblingPartition_sSup {G : SimpleGraph V} {S : Set (Setoid V)}
    (hS : ∀ P ∈ S, IsSiblingPartition G P) : IsSiblingPartition G (sSup S) := by
  rw [isSiblingPartition_iff]
  refine ⟨fun q ↦ ?_, isModularSetoid_sSup fun P hP ↦ (hS P hP).isModularSetoid⟩
  rw [SimpleGraph.isCograph_iff_forall_four]
  rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ ⟨hab, hbc, hcd, hnac, hnad, hnbd⟩
  have had : (sSup S) a d := Quotient.exact (ha.trans hd.symm)
  rw [Setoid.sSup_eq_eqvGen] at had
  obtain ⟨n, hn⟩ := exists_joinChain_of_eqvGen (fun _ _ ⟨P, hPS, hP⟩ ↦ ⟨P, hPS, P.symm hP⟩) had
  exact not_p4_joinChain hS n a b c d ⟨hab, hbc, hcd, hnac, hnad, hnbd, hn⟩

/-- The join `P₁ ⊔ P₂` of two sibling partitions of `G` is a sibling partition of `G`. -/
theorem IsSiblingPartition.sup {G : SimpleGraph V} {P₁ P₂ : Setoid V}
    (h₁ : IsSiblingPartition G P₁) (h₂ : IsSiblingPartition G P₂) :
    IsSiblingPartition G (P₁ ⊔ P₂) := by
  rw [← sSup_pair]
  refine isSiblingPartition_sSup ?_
  rintro P (rfl | rfl)
  · exact h₁
  · exact h₂

/-- The finite supremum `s.sup f` of any finite family of sibling partitions of `G` is again a
sibling partition of `G`. -/
theorem isSiblingPartition_finsetSup {ι : Type*} {G : SimpleGraph V} (s : Finset ι)
    (f : ι → Setoid V) (hf : ∀ i ∈ s, IsSiblingPartition G (f i)) :
    IsSiblingPartition G (s.sup f) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert i s his ih =>
    rw [Finset.sup_insert]
    exact (hf i (Finset.mem_insert_self i s)).sup
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

end PartitionOrderAndJoin

/-! ### Unique maximal sibling partition and complete twin reduction -/

section MaximalSiblingPartition

variable {V : Type*}

/-- The coarsest (maximal) sibling partition `maxSiblingPartition G : Setoid V` of `G`, defined as
the supremum in `Setoid V` of all sibling partitions of `G`. -/
def maxSiblingPartition (G : SimpleGraph V) : Setoid V :=
  sSup {P : Setoid V | IsSiblingPartition G P}

/-- Definitional expansion of `maxSiblingPartition`. -/
theorem maxSiblingPartition_def (G : SimpleGraph V) :
    maxSiblingPartition G = sSup {P : Setoid V | IsSiblingPartition G P} := rfl

/-- `maxSiblingPartition G` is itself a sibling partition of `G`. -/
theorem isSiblingPartition_maxSiblingPartition (G : SimpleGraph V) :
    IsSiblingPartition G (maxSiblingPartition G) :=
  isSiblingPartition_sSup fun _ hP ↦ hP

/-- Every sibling partition of `G` refines `maxSiblingPartition G`. -/
theorem le_maxSiblingPartition {G : SimpleGraph V} {P : Setoid V}
    (hP : IsSiblingPartition G P) : P ≤ maxSiblingPartition G :=
  le_sSup hP

/-- `maxSiblingPartition G ≤ Q` if and only if every sibling partition of `G` refines `Q`. -/
theorem maxSiblingPartition_le_iff {G : SimpleGraph V} {Q : Setoid V} :
    maxSiblingPartition G ≤ Q ↔ ∀ P : Setoid V, IsSiblingPartition G P → P ≤ Q :=
  sSup_le_iff

/-- Two vertices are related by `maxSiblingPartition G` if and only if they lie in the same part
of some sibling partition of `G`. -/
theorem maxSiblingPartition_rel_iff {G : SimpleGraph V} {u v : V} :
    maxSiblingPartition G u v ↔ ∃ P : Setoid V, IsSiblingPartition G P ∧ P u v :=
  ⟨fun h ↦ ⟨maxSiblingPartition G, isSiblingPartition_maxSiblingPartition G, h⟩,
    fun ⟨_, hP, huv⟩ ↦ le_maxSiblingPartition hP huv⟩

/-- `maxSiblingPartition G` is the greatest element in the poset of all sibling partitions of
`G`. -/
theorem isGreatest_isSiblingPartition (G : SimpleGraph V) :
    IsGreatest {P : Setoid V | IsSiblingPartition G P} (maxSiblingPartition G) :=
  ⟨isSiblingPartition_maxSiblingPartition G, fun _ hP ↦ le_maxSiblingPartition hP⟩

/-- The quotient of `G` by a greatest sibling partition `P` has no pair of twins, since merging a
twin pair would produce a strictly coarser sibling partition. -/
theorem not_hasTwinPair_quotientGraph_of_isGreatest_sibling {G : SimpleGraph V} {P : Setoid V}
    (hP : IsGreatest {Q : Setoid V | IsSiblingPartition G Q} P) :
    ¬ (quotientGraph G P).HasTwinPair := by
  rintro ⟨a, b, hab⟩
  have hmerged : IsSiblingPartition G (mergeParts P a b) :=
    mergeParts_preserves_isSiblingPartition hP.1 hab
  have hle : mergeParts P a b ≤ P := hP.2 hmerged
  exact (lt_mergeParts_of_ne hab.ne).not_ge hle

/-- The quotient graph `quotientGraph G (maxSiblingPartition G)` is twin-free. -/
theorem not_hasTwinPair_quotientGraph_maxSiblingPartition (G : SimpleGraph V) :
    ¬ (quotientGraph G (maxSiblingPartition G)).HasTwinPair :=
  not_hasTwinPair_quotientGraph_of_isGreatest_sibling (isGreatest_isSiblingPartition G)

/-- On a finite graph `G`, every sibling partition `P` whose quotient `quotientGraph G P` is
twin-free coincides with `maxSiblingPartition G`. -/
theorem eq_maxSiblingPartition_of_isSiblingPartition_not_hasTwinPair [Finite V]
    {G : SimpleGraph V} {P : Setoid V} (hP : IsSiblingPartition G P)
    (htf : ¬ (quotientGraph G P).HasTwinPair) :
    P = maxSiblingPartition G := by
  have hle : P ≤ maxSiblingPartition G := le_maxSiblingPartition hP
  refine le_antisymm hle fun u₀ v₀ huv₀ ↦ ?_
  by_contra hne_P
  let P_star : Setoid V := maxSiblingPartition G
  have hP_star : IsSiblingPartition G P_star := isSiblingPartition_maxSiblingPartition G
  let f : Quotient P → Quotient P_star := Setoid.map_of_le hle
  let q_star : Quotient P_star := ⟦u₀⟧
  let M : Set (Quotient P) := {q : Quotient P | f q = q_star}
  have hM_ntriv : M.Nontrivial := by
    refine ⟨⟦u₀⟧, rfl, ⟦v₀⟧, ?_, fun heq ↦ hne_P (Quotient.exact heq)⟩
    exact Quotient.sound (P_star.symm huv₀)
  have hM_mod : (quotientGraph G P).IsModule M := by
    intro x hx a b ha hb
    obtain ⟨vx, rfl⟩ := Quotient.exists_rep x
    obtain ⟨va, rfl⟩ := Quotient.exists_rep a
    obtain ⟨vb, rfl⟩ := Quotient.exists_rep b
    have hx_star : (⟦vx⟧ : Quotient P_star) ≠ q_star := hx
    have ha_star : (⟦va⟧ : Quotient P_star) = q_star := ha
    have hb_star : (⟦vb⟧ : Quotient P_star) = q_star := hb
    have hP_star_xa : ¬ P_star vx va := fun hrel ↦ hx_star ((Quotient.sound hrel).trans ha_star)
    have hP_star_xb : ¬ P_star vx vb := fun hrel ↦ hx_star ((Quotient.sound hrel).trans hb_star)
    have hP_xa : ¬ P vx va := fun hrel ↦ hP_star_xa (hle hrel)
    have hP_xb : ¬ P vx vb := fun hrel ↦ hP_star_xb (hle hrel)
    rw [hP.isModularSetoid.quotientGraph_adj_mk, hP.isModularSetoid.quotientGraph_adj_mk]
    have hadj_iff : G.Adj vx va ↔ G.Adj vx vb :=
      hP_star.isModularSetoid q_star hx_star ha_star hb_star
    exact ⟨fun ⟨_, h⟩ ↦ ⟨hP_xb, hadj_iff.mp h⟩, fun ⟨_, h⟩ ↦ ⟨hP_xa, hadj_iff.mpr h⟩⟩
  have hM_cog : ((quotientGraph G P).induce M).IsCograph := by
    let S : Set V := {v : V | (⟦v⟧ : Quotient P_star) = q_star}
    let emb : (quotientGraph G P).induce M ↪g G.induce S :=
      { toFun := fun ⟨q, hq⟩ ↦ ⟨q.out, by
          have hf_eq : f ⟦q.out⟧ = f q := by rw [Quotient.out_eq]
          exact hf_eq.trans hq⟩
        inj' := fun ⟨q₁, _⟩ ⟨q₂, _⟩ h ↦ Subtype.ext <| by
          have hout : q₁.out = q₂.out := congrArg Subtype.val h
          exact (Quotient.out_eq q₁).symm.trans
            ((congrArg (Quotient.mk P) hout).trans (Quotient.out_eq q₂))
        map_rel_iff' := fun {q₁ q₂} ↦ by
          change G.Adj q₁.1.out q₂.1.out ↔ (quotientGraph G P).Adj q₁.1 q₂.1
          conv_rhs => rw [← Quotient.out_eq q₁.1, ← Quotient.out_eq q₂.1]
          rw [hP.isModularSetoid.quotientGraph_adj_mk]
          refine ⟨fun hadj ↦ ⟨fun hrel ↦ ?_, hadj⟩, fun ⟨_, hadj⟩ ↦ hadj⟩
          have hq_eq : q₁.1 = q₂.1 := by
            rw [← Quotient.out_eq q₁.1, ← Quotient.out_eq q₂.1]
            exact Quotient.sound hrel
          have hout_eq : q₁.1.out = q₂.1.out := congrArg Quotient.out hq_eq
          exact G.loopless.irrefl _ (hout_eq ▸ hadj) }
    exact emb.isCograph (hP_star.induce_isCograph q_star)
  have _ : Finite M := inferInstance
  have _ : Nontrivial M := Set.nontrivial_coe_sort.mpr hM_ntriv
  exact htf (hM_mod.hasTwinPair_of_induce hM_cog.hasTwinPair)

/-- Every complete partition-level twin reduction of a finite graph `G` equals
`maxSiblingPartition G`. -/
theorem IsCompleteTwinReduction.eq_maxSiblingPartition [Finite V] {G : SimpleGraph V}
    {P : Setoid V} (hP : IsCompleteTwinReduction G P) : P = maxSiblingPartition G :=
  eq_maxSiblingPartition_of_isSiblingPartition_not_hasTwinPair hP.isSiblingPartition hP.2

/-- On a finite graph `G`, `maxSiblingPartition G` is reachable by complete twin reduction. -/
theorem isCompleteTwinReduction_maxSiblingPartition [Finite V] (G : SimpleGraph V) :
    IsCompleteTwinReduction G (maxSiblingPartition G) := by
  obtain ⟨P, hP⟩ := exists_isCompleteTwinReduction G
  exact hP.eq_maxSiblingPartition ▸ hP

/-- On a finite graph `G`, `maxSiblingPartition G` is reachable by twin-reduction steps from
`⊥`. -/
theorem twinReductionReachable_maxSiblingPartition [Finite V] (G : SimpleGraph V) :
    TwinReductionReachable G (maxSiblingPartition G) :=
  (isCompleteTwinReduction_maxSiblingPartition G).1

/-- On a finite graph `G`, a partition `P` is produced by complete twin reduction if and only if
`P = maxSiblingPartition G`. -/
theorem isCompleteTwinReduction_iff_eq_maxSiblingPartition [Finite V] {G : SimpleGraph V}
    {P : Setoid V} : IsCompleteTwinReduction G P ↔ P = maxSiblingPartition G :=
  ⟨IsCompleteTwinReduction.eq_maxSiblingPartition,
    fun h ↦ h ▸ isCompleteTwinReduction_maxSiblingPartition G⟩

/-- Any two complete partition-level twin reductions of a finite graph `G` are equal. -/
theorem IsCompleteTwinReduction.unique [Finite V] {G : SimpleGraph V} {P₁ P₂ : Setoid V}
    (h₁ : IsCompleteTwinReduction G P₁) (h₂ : IsCompleteTwinReduction G P₂) : P₁ = P₂ :=
  h₁.eq_maxSiblingPartition.trans h₂.eq_maxSiblingPartition.symm

/-- On a finite graph `G`, every complete partition-level twin reduction is the unique greatest
sibling partition of `G`. -/
theorem IsCompleteTwinReduction.isGreatest_isSiblingPartition [Finite V] {G : SimpleGraph V}
    {P : Setoid V} (hP : IsCompleteTwinReduction G P) :
    IsGreatest {Q : Setoid V | IsSiblingPartition G Q} P :=
  hP.eq_maxSiblingPartition ▸ Papers.arxiv_2507_10189.isGreatest_isSiblingPartition G

/-- On a finite graph `G`, the subgraph induced on any complete vertex-deletion twin reduction `S`
is isomorphic to `quotientGraph G (maxSiblingPartition G)`. -/
theorem IsCompleteTwinDeleteReduction.nonempty_iso_quotientGraph_maxSiblingPartition [Finite V]
    {G : SimpleGraph V} {S : Set V} (hS : IsCompleteTwinDeleteReduction G S) :
    Nonempty (G.induce S ≃g quotientGraph G (maxSiblingPartition G)) := by
  obtain ⟨P, hP, ⟨iso⟩⟩ := exists_isCompleteTwinReduction_of_delete hS
  rw [hP.eq_maxSiblingPartition] at iso
  exact ⟨iso.symm⟩

/-- Every finite graph `G` admits a complete vertex-deletion twin reduction `S` whose induced
subgraph is isomorphic to `quotientGraph G (maxSiblingPartition G)`. -/
theorem exists_isCompleteTwinDeleteReduction_iso_maxSiblingPartition [Finite V]
    (G : SimpleGraph V) :
    ∃ S : Set V, IsCompleteTwinDeleteReduction G S ∧
      Nonempty (quotientGraph G (maxSiblingPartition G) ≃g G.induce S) :=
  exists_isCompleteTwinDeleteReduction_of_quotient (isCompleteTwinReduction_maxSiblingPartition G)

/-- Any two complete vertex-deletion twin reductions of a finite graph `G` induce isomorphic
subgraphs. -/
theorem IsCompleteTwinDeleteReduction.nonempty_iso [Finite V] {G : SimpleGraph V} {S₁ S₂ : Set V}
    (h₁ : IsCompleteTwinDeleteReduction G S₁) (h₂ : IsCompleteTwinDeleteReduction G S₂) :
    Nonempty (G.induce S₁ ≃g G.induce S₂) := by
  obtain ⟨iso₁⟩ := h₁.nonempty_iso_quotientGraph_maxSiblingPartition
  obtain ⟨iso₂⟩ := h₂.nonempty_iso_quotientGraph_maxSiblingPartition
  exact ⟨iso₁.trans iso₂.symm⟩

end MaximalSiblingPartition

/-! ### Extremal cases, complement invariance, and isomorphism invariance -/

section ExtremalCasesAndInvariance

variable {V W : Type*}

/-- `maxSiblingPartition G = ⊤` if and only if `G` is a cograph. -/
theorem maxSiblingPartition_eq_top_iff {G : SimpleGraph V} :
    maxSiblingPartition G = ⊤ ↔ G.IsCograph :=
  ⟨fun h ↦ (isSiblingPartition_top_iff G).mp (h ▸ isSiblingPartition_maxSiblingPartition G),
    fun h ↦ top_le_iff.mp (le_maxSiblingPartition ((isSiblingPartition_top_iff G).mpr h))⟩

/-- If `maxSiblingPartition G = ⊥`, then `G` has no pair of twins. -/
theorem not_hasTwinPair_of_maxSiblingPartition_eq_bot {G : SimpleGraph V}
    (h : maxSiblingPartition G = ⊥) : ¬ G.HasTwinPair := by
  have htf : ¬ (quotientGraph G ⊥).HasTwinPair :=
    h ▸ not_hasTwinPair_quotientGraph_maxSiblingPartition G
  exact mt (quotientGraphBotIso G).hasTwinPair_iff.mp htf

/-- On a finite graph `G`, `maxSiblingPartition G = ⊥` if and only if `G` is twin-free. -/
theorem maxSiblingPartition_eq_bot_iff [Finite V] {G : SimpleGraph V} :
    maxSiblingPartition G = ⊥ ↔ ¬ G.HasTwinPair :=
  (eq_comm.trans isCompleteTwinReduction_iff_eq_maxSiblingPartition.symm).trans
    (isCompleteTwinReduction_bot_iff G)

/-- `maxSiblingPartition` is invariant under graph complementation. -/
@[simp]
theorem maxSiblingPartition_compl (G : SimpleGraph V) :
    maxSiblingPartition Gᶜ = maxSiblingPartition G :=
  congrArg sSup (Set.ext fun _ ↦ isSiblingPartition_compl)

/-- Graph isomorphisms preserve and reflect `IsModularSetoid` under `Setoid.comap`. -/
theorem Iso.isModularSetoid_comap_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {P : Setoid W} : IsModularSetoid G (P.comap e) ↔ IsModularSetoid H P := by
  rw [isModularSetoid_iff, isModularSetoid_iff]
  refine ⟨fun h q ↦ ?_, fun h q ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := Quotient.exists_rep q
    obtain ⟨u, rfl⟩ := e.surjective w
    intro y hy a b ha hb
    obtain ⟨x, rfl⟩ := e.surjective y
    obtain ⟨ua, rfl⟩ := e.surjective a
    obtain ⟨ub, rfl⟩ := e.surjective b
    have hx' : (⟦x⟧ : Quotient (P.comap e)) ≠ ⟦u⟧ := fun heq ↦
      hy (@Quotient.sound _ P _ _ (@Quotient.exact _ (P.comap e) _ _ heq))
    have ha' : (⟦ua⟧ : Quotient (P.comap e)) = ⟦u⟧ :=
      @Quotient.sound _ (P.comap e) _ _ (@Quotient.exact _ P _ _ ha)
    have hb' : (⟦ub⟧ : Quotient (P.comap e)) = ⟦u⟧ :=
      @Quotient.sound _ (P.comap e) _ _ (@Quotient.exact _ P _ _ hb)
    simpa only [e.map_adj_iff] using h ⟦u⟧ hx' ha' hb'
  · obtain ⟨u, rfl⟩ := Quotient.exists_rep q
    intro x hx a b ha hb
    have hy' : (⟦e x⟧ : Quotient P) ≠ ⟦e u⟧ := fun heq ↦
      hx (@Quotient.sound _ (P.comap e) _ _ (@Quotient.exact _ P _ _ heq))
    have ha' : (⟦e a⟧ : Quotient P) = ⟦e u⟧ :=
      @Quotient.sound _ P _ _ (@Quotient.exact _ (P.comap e) _ _ ha)
    have hb' : (⟦e b⟧ : Quotient P) = ⟦e u⟧ :=
      @Quotient.sound _ P _ _ (@Quotient.exact _ (P.comap e) _ _ hb)
    simpa only [← e.map_adj_iff] using h ⟦e u⟧ hy' ha' hb'

private def isoPartOfComap {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (P : Setoid W) (u : V) :
    G.induce {v : V | (⟦v⟧ : Quotient (P.comap e)) = ⟦u⟧} ≃g
      H.induce {y : W | (⟦y⟧ : Quotient P) = ⟦e u⟧} where
  toFun := fun ⟨v, hv⟩ ↦ ⟨e v, @Quotient.sound _ P _ _ (@Quotient.exact _ (P.comap e) _ _ hv)⟩
  invFun := fun ⟨y, hy⟩ ↦ ⟨e.symm y, @Quotient.sound _ (P.comap e) _ _ (by
    change P (e (e.symm y)) (e u)
    simpa only [e.apply_symm_apply] using @Quotient.exact _ P _ _ hy)⟩
  left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (e.symm_apply_apply v)
  right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.apply_symm_apply y)
  map_rel_iff' := fun {x y} ↦ e.map_adj_iff

/-- Graph isomorphisms preserve and reflect `IsSiblingPartition` under `Setoid.comap`. -/
theorem Iso.isSiblingPartition_comap_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {P : Setoid W} : IsSiblingPartition G (P.comap e) ↔ IsSiblingPartition H P := by
  rw [isSiblingPartition_iff, isSiblingPartition_iff, Iso.isModularSetoid_comap_iff e,
    and_congr_left_iff]
  intro _
  refine ⟨fun h q ↦ ?_, fun h q ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := Quotient.exists_rep q
    obtain ⟨u, rfl⟩ := e.surjective w
    exact (isoPartOfComap e P u).isCograph_iff.mp (h ⟦u⟧)
  · obtain ⟨u, rfl⟩ := Quotient.exists_rep q
    exact (isoPartOfComap e P u).isCograph_iff.mpr (h ⟦e u⟧)

/-- Pulling back `maxSiblingPartition H` along a graph isomorphism `e : G ≃g H` yields
`maxSiblingPartition G`. -/
theorem Iso.maxSiblingPartition_comap {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (maxSiblingPartition H).comap e = maxSiblingPartition G := by
  refine le_antisymm ?_ ?_
  · exact le_maxSiblingPartition
      ((Iso.isSiblingPartition_comap_iff e).mpr (isSiblingPartition_maxSiblingPartition H))
  · have hcomap : IsSiblingPartition H ((maxSiblingPartition G).comap e.symm) :=
      (Iso.isSiblingPartition_comap_iff e.symm).mpr (isSiblingPartition_maxSiblingPartition G)
    intro u v huv
    have hle := le_maxSiblingPartition hcomap
    have huv' : ((maxSiblingPartition G).comap e.symm) (e u) (e v) := by
      simpa only [Setoid.comap_rel, e.symm_apply_apply] using huv
    exact hle huv'

/-- Graph isomorphisms preserve and reflect equivalence modulo `maxSiblingPartition`. -/
theorem Iso.maxSiblingPartition_rel_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {u v : V} : maxSiblingPartition H (e u) (e v) ↔ maxSiblingPartition G u v := by
  rw [← Setoid.comap_rel (f := e), Iso.maxSiblingPartition_comap e]

/-- Graph isomorphism `quotientGraph G P ≃g quotientGraph H Q` induced by `e : G ≃g H` whenever
`P = Q.comap e`. -/
def Iso.quotientGraphOfComap {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {P : Setoid V} {Q : Setoid W} (hPQ : P = Q.comap e) :
    quotientGraph G P ≃g quotientGraph H Q where
  toFun := Quotient.lift (fun u ↦ (⟦e u⟧ : Quotient Q)) fun u v huv ↦
    Quotient.sound ((Setoid.ext_iff.mp hPQ u v).mp huv)
  invFun := Quotient.lift (fun w ↦ (⟦e.symm w⟧ : Quotient P)) fun w₁ w₂ hw ↦
    Quotient.sound ((Setoid.ext_iff.mp hPQ (e.symm w₁) (e.symm w₂)).mpr (by
      simpa only [Setoid.comap_rel, e.apply_symm_apply] using hw))
  left_inv q := by
    induction q using Quotient.inductionOn' with | _ u =>
    exact Quotient.sound (P.symm (by simp [e.symm_apply_apply]))
  right_inv q := by
    induction q using Quotient.inductionOn' with | _ w =>
    exact Quotient.sound (Q.symm (by simp [e.apply_symm_apply]))
  map_rel_iff' {p q} := by
    induction p using Quotient.inductionOn' with | _ u =>
    induction q using Quotient.inductionOn' with | _ v =>
    change (quotientGraph H Q).Adj ⟦e u⟧ ⟦e v⟧ ↔ (quotientGraph G P).Adj ⟦u⟧ ⟦v⟧
    rw [quotientGraph_adj_mk, quotientGraph_adj_mk]
    have hP_rel : ∀ x y : V, P x y ↔ Q (e x) (e y) := fun x y ↦ by
      rw [hPQ, Setoid.comap_rel]
    refine ⟨fun ⟨hne, x, hxu, y, hyv, hxy⟩ ↦ ?_, fun ⟨hne, u', hu', v', hv', huv'⟩ ↦ ?_⟩
    · refine ⟨(hP_rel u v).not.mpr hne, e.symm x, ?_, e.symm y, ?_, ?_⟩
      · exact (hP_rel (e.symm x) u).mpr (by simpa only [e.apply_symm_apply] using hxu)
      · exact (hP_rel (e.symm y) v).mpr (by simpa only [e.apply_symm_apply] using hyv)
      · have hxy' : H.Adj (e (e.symm x)) (e (e.symm y)) := by
          simpa only [e.apply_symm_apply] using hxy
        exact e.map_adj_iff.mp hxy'
    · exact ⟨(hP_rel u v).not.mp hne, e u', (hP_rel u' u).mp hu', e v', (hP_rel v' v).mp hv',
        e.map_adj_iff.mpr huv'⟩

/-- Action of `Iso.quotientGraphOfComap` on equivalence classes `⟦u⟧`. -/
@[simp]
theorem Iso.quotientGraphOfComap_apply_mk {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {P : Setoid V} {Q : Setoid W} (hPQ : P = Q.comap e) (u : V) :
    Iso.quotientGraphOfComap e hPQ ⟦u⟧ = ⟦e u⟧ := rfl

/-- Action of `(Iso.quotientGraphOfComap).symm` on equivalence classes `⟦w⟧`. -/
@[simp]
theorem Iso.quotientGraphOfComap_symm_apply_mk {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {P : Setoid V} {Q : Setoid W} (hPQ : P = Q.comap e) (w : W) :
    (Iso.quotientGraphOfComap e hPQ).symm ⟦w⟧ = ⟦e.symm w⟧ := rfl

/-- Graph isomorphism between the maximal sibling-partition quotients induced by a graph
isomorphism `e : G ≃g H`. -/
def Iso.quotientGraphMaxSiblingPartition {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    quotientGraph G (maxSiblingPartition G) ≃g quotientGraph H (maxSiblingPartition H) :=
  Iso.quotientGraphOfComap e (Iso.maxSiblingPartition_comap e).symm

/-- Action of `Iso.quotientGraphMaxSiblingPartition` on equivalence classes `⟦u⟧`. -/
@[simp]
theorem Iso.quotientGraphMaxSiblingPartition_apply_mk {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u : V) : Iso.quotientGraphMaxSiblingPartition e ⟦u⟧ = ⟦e u⟧ := rfl

/-- Action of `(Iso.quotientGraphMaxSiblingPartition).symm` on equivalence classes `⟦w⟧`. -/
@[simp]
theorem Iso.quotientGraphMaxSiblingPartition_symm_apply_mk {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (w : W) :
    (Iso.quotientGraphMaxSiblingPartition e).symm ⟦w⟧ = ⟦e.symm w⟧ := rfl

end ExtremalCasesAndInvariance

/-! ### Concrete witnesses -/

section Witnesses

/-- The maximal sibling partition of `pawGraph` is `⊤`, since `pawGraph` is a cograph. -/
theorem maxSiblingPartition_pawGraph : maxSiblingPartition pawGraph = ⊤ :=
  maxSiblingPartition_eq_top_iff.mpr pawGraph_isCograph

/-- The maximal sibling partition of `pathGraph 4` is `⊥`, since `pathGraph 4` is twin-free. -/
theorem maxSiblingPartition_pathGraph_four :
    maxSiblingPartition (SimpleGraph.pathGraph 4) = ⊥ :=
  maxSiblingPartition_eq_bot_iff.mpr SimpleGraph.not_hasTwinPair_pathGraph_four

/-- The maximal sibling partition of `cycleGraph 5` is `⊥`, since `cycleGraph 5` is twin-free. -/
theorem maxSiblingPartition_cycleGraph_five :
    maxSiblingPartition (SimpleGraph.cycleGraph 5) = ⊥ :=
  maxSiblingPartition_eq_bot_iff.mpr SimpleGraph.not_hasTwinPair_cycleGraph_five

/-- Intermediate witness: on `pathGraph 4 ⊕g (⊤ : SimpleGraph (Fin 2))` (a non-cograph possessing
a twin pair), `maxSiblingPartition` lies strictly between `⊥` and `⊤`. -/
theorem bot_lt_maxSiblingPartition_and_lt_top_witness :
    ⊥ < maxSiblingPartition (SimpleGraph.pathGraph 4 ⊕g (⊤ : SimpleGraph (Fin 2))) ∧
      maxSiblingPartition (SimpleGraph.pathGraph 4 ⊕g (⊤ : SimpleGraph (Fin 2))) < ⊤ := by
  let G := SimpleGraph.pathGraph 4 ⊕g (⊤ : SimpleGraph (Fin 2))
  have htw : G.HasTwinPair :=
    ⟨.inr 0, .inr 1, (SimpleGraph.areTwins_top_iff.mpr (by decide)).sum_inr⟩
  have hncog : ¬ G.IsCograph := fun hc ↦
    SimpleGraph.not_isCograph_pathGraph_four (SimpleGraph.isCograph_sum_iff.mp hc).1
  refine ⟨bot_lt_iff_ne_bot.mpr ?_, lt_top_iff_ne_top.mpr ?_⟩
  · exact mt maxSiblingPartition_eq_bot_iff.mp (not_not.mpr htw)
  · exact mt maxSiblingPartition_eq_top_iff.mp hncog

end Witnesses

end Papers.arxiv_2507_10189
