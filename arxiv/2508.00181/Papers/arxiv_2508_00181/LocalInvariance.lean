module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramón Flores, Elisenda Molina, Juan
   Tejada, "Measuring leadership and productivity in an organisational structure",
   arXiv:2508.00181, https://arxiv.org/abs/2508.00181v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00181.ForestEnumeration
public import Papers.arxiv_2508_00181.LocalDigraph
public import Papers.arxiv_2508_00181.SubsetSplitting

/-!
# Inessential Arc Failure, Local Digraph Invariance, and Successor Equivalence

This module establishes the invariance results and failure of the inessential arc property for the
Average Forest (`averageForest`) leadership measure under arc deletion:

1. **Failure of the inessential arc property**:
   `averageForest_tri_attachment`, `not_hasInessentialArcProperty_averageForest_of_three_le_card`,
   and `not_hasInessentialArcProperty_averageForest_finThree` exhibit an acyclic digraph with an
   inessential arc whose deletion strictly changes `averageForest` under the convex attachment
   game `TuGame.attachment`.
2. **Local digraph invariance and successor equivalence**:
   `averageForest_eq_deleteArc_of_localDigraph_eq`,
   `OrgSituation.averageForest_eq_deleteArc_of_localDigraph_eq`, general locality
   `averageForest_eq_of_localDigraph_eq`, and `isSuccessorEquivalent_averageForest`.

## Main declarations

- `Papers.arxiv_2508_00181.marginalContribVec_sup_singleton_eq_of_notMem`
- `Papers.arxiv_2508_00181.averageForest_tri_attachment`,
  `Papers.arxiv_2508_00181.not_hasInessentialArcProperty_averageForest_of_three_le_card`,
  `Papers.arxiv_2508_00181.not_hasInessentialArcProperty_averageForest_finThree`
- `Papers.arxiv_2508_00181.averageForest_eq_deleteArc_of_localDigraph_eq`,
  `Papers.arxiv_2508_00181.OrgSituation.averageForest_eq_deleteArc_of_localDigraph_eq`,
  `Papers.arxiv_2508_00181.averageForest_eq_of_localDigraph_eq`,
  `Papers.arxiv_2508_00181.isSuccessorEquivalent_averageForest`

## Source correspondence

Anchored to `Productivity.tex` (`arXiv:2508.00181`, Section 5):

- Failure of inessential arc property (L681–683):
  `not_hasInessentialArcProperty_averageForest_of_three_le_card`,
  `not_hasInessentialArcProperty_averageForest_finThree`.
- `\label{SPE-proposition}` & `\label{SE-proposition}` (L875–925):
  `averageForest_eq_deleteArc_of_localDigraph_eq`,
  `OrgSituation.averageForest_eq_deleteArc_of_localDigraph_eq`,
  `averageForest_eq_of_localDigraph_eq`,
  `isSuccessorEquivalent_averageForest`.

## Formalization Notes

1. **Local digraph arc set (L870)**: `localDigraph` enforces `D.Adj u v` in the second disjunct
   (unlike `rawLocalDigraph`) so invariance of `localDigraph` under arc deletion matches
   `j₀ ∉ D.strictSuccessorsFinset k` (`localDigraph_eq_deleteArc_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2508_00181

open Digraph Finset Relation GameTheory

section Helpers

private lemma mem_nonSourceFinset_of_adj' {N : Type*} [Fintype N] {D : Digraph N}
    {u v : N} (huv : D.Adj u v) : v ∈ D.nonSourceFinset :=
  mem_nonSourceFinset.mpr fun hs ↦ hs u huv

/-- Grafting `(p, j₀)` onto `ofParentChoiceFinRest g` does not change `marginalContribVec` at `k`
when `p` is outside the closed successors of `k` in `ofParentChoiceFinRest g`. -/
theorem marginalContribVec_sup_singleton_eq_of_notMem {N : Type*} [Fintype N] [DecidableEq N]
    {D : Digraph N} {j₀ p k : N} (g : ParentChoiceFinRest D j₀) (v : TuGame N ℝ)
    (hnot : p ∉ (ofParentChoiceFinRest g).closedSuccessorsFinset k) :
    marginalContribVec (ofParentChoiceFinRest g ⊔ ofArcSet {(p, j₀)}) v k =
      marginalContribVec (ofParentChoiceFinRest g) v k := by
  symm
  refine marginalContribVec_eq_of_eq_adj_on_closedSuccessors v fun x y hkx ↦ ?_
  rw [sup_adj, ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · exact .inl
  · rintro (h | ⟨rfl, rfl⟩)
    · exact h
    · exact absurd (mem_closedSuccessorsFinset.mpr hkx) hnot

end Helpers

section FailureInessentialArc

/-- Explicit evaluation on the transitive triangle `{(a, b), (b, c), (a, c)}` under
`TuGame.attachment`: `(a, c)` is inessential, yet deleting `(a, c)` changes `averageForest` at `a`
from `3 / 2` to `1`. -/
theorem averageForest_tri_attachment {N : Type*} [Fintype N]
    {a b c : N} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    let D : Digraph N := ofArcSet {(a, b), (b, c), (a, c)}
    let Fa : Digraph N := ofArcSet {(a, b)} ⊔ ofArcSet {(a, c)}
    let Fb : Digraph N := ofArcSet {(a, b)} ⊔ ofArcSet {(b, c)}
    D.IsAcyclic ∧ IsInessentialArc D a c ∧
      Fa.IsOutForest ∧ marginalContribVec Fa TuGame.attachment a = 2 ∧
      Fb.IsOutForest ∧ marginalContribVec Fb TuGame.attachment a = 1 ∧
      averageForest D TuGame.attachment a = 3 / 2 ∧
      averageForest (D.deleteArc a c) TuGame.attachment a = 1 := by
  classical
  intro D Fa Fb
  have hD_adj : ∀ x y : N, D.Adj x y ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = c) ∨ (x = a ∧ y = c) := by
    intro x y
    simp only [D, ofArcSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  let rk : N → ℕ := fun x ↦ if x = a then 0 else if x = b then 1 else 2
  have hD_rk : ∀ {x y : N}, D.Adj x y → rk x < rk y := by
    intro x y hxy
    rcases (hD_adj x y).mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · dsimp only [rk]
      rw [ite_eq_left rfl, ite_eq_right hab.symm, ite_eq_left rfl]
      norm_num
    · dsimp only [rk]
      rw [ite_eq_right hab.symm, ite_eq_left rfl, ite_eq_right hac.symm, ite_eq_right hbc.symm]
      norm_num
    · dsimp only [rk]
      rw [ite_eq_left rfl, ite_eq_right hac.symm, ite_eq_right hbc.symm]
      norm_num
  have hD_tr_rk : ∀ {x y : N}, TransGen D.Adj x y → rk x < rk y := by
    intro x y hxy
    induction hxy with
    | single h => exact hD_rk h
    | tail _ h ih => exact lt_trans ih (hD_rk h)
  have hD : D.IsAcyclic := fun x hx ↦ Nat.lt_irrefl (rk x) (hD_tr_rk hx)
  have hiness : IsInessentialArc D a c :=
    (IsAcyclic.isInessentialArc_iff hD).mpr
      ⟨(hD_adj a c).mpr (.inr (.inr ⟨rfl, rfl⟩)), b, (hD_adj a b).mpr (.inl ⟨rfl, rfl⟩),
        mem_strictSuccessorsFinset.mpr (.single ((hD_adj b c).mpr (.inr (.inl ⟨rfl, rfl⟩))))⟩
  have h_in_b : D.inNeighborsFinset b = {a} := by
    ext u
    simp only [mem_inNeighborsFinset, hD_adj, Finset.mem_singleton]
    exact ⟨fun h ↦ h.elim And.left fun h' ↦
      h'.elim (fun ⟨_, hbc'⟩ ↦ absurd hbc' hbc) (fun ⟨_, hbc'⟩ ↦ absurd hbc' hbc),
      fun hu ↦ .inl ⟨hu, trivial⟩⟩
  have h_in_c : D.inNeighborsFinset c = {a, b} := by
    ext u
    simp only [mem_inNeighborsFinset, hD_adj, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h ↦ h.elim (fun ⟨_, hcb⟩ ↦ absurd hcb.symm hbc)
      fun h' ↦ h'.elim (fun ⟨hub, _⟩ ↦ .inr hub) (fun ⟨hua, _⟩ ↦ .inl hua),
      fun h ↦ h.elim (fun hua ↦ .inr (.inr ⟨hua, trivial⟩))
        (fun hub ↦ .inr (.inl ⟨hub, trivial⟩))⟩
  have h_ns : D.nonSourceFinset = {b, c} := by
    ext v
    simp only [mem_nonSourceFinset, isSource_iff, not_forall, not_not, hD_adj,
      Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun ⟨_, hvb⟩ ↦ .inl hvb) fun h' ↦ h'.elim
      (fun ⟨_, hvc⟩ ↦ .inr hvc) (fun ⟨_, hvc⟩ ↦ .inr hvc),
      fun h ↦ h.elim (fun hvb ↦ ⟨a, .inl ⟨rfl, hvb⟩⟩) (fun hvc ↦ ⟨a, .inr (.inr ⟨rfl, hvc⟩)⟩)⟩
  have h_erase_c : D.nonSourceFinset.erase c = {b} := by
    rw [h_ns]
    ext v
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hvc, hv⟩ ↦ hv.resolve_right hvc, fun hvb ↦ ⟨hvb ▸ hbc, .inl hvb⟩⟩
  have hg_eq : ∀ g : ParentChoiceFinRest D c, ofParentChoiceFinRest g = ofArcSet {(a, b)} := by
    intro g
    ext u v
    rw [ofParentChoiceFinRest_adj, ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hv, rfl⟩
      have hvb : v = b := by
        rw [h_erase_c, Finset.mem_singleton] at hv
        exact hv
      have hmem : (g ⟨v, hv⟩).1 ∈ D.inNeighborsFinset b := hvb ▸ (g ⟨v, hv⟩).2
      rw [h_in_b, Finset.mem_singleton] at hmem
      exact ⟨hmem, hvb⟩
    · rintro ⟨hua, hvb⟩
      rw [hua, hvb]
      have hvb_mem : b ∈ D.nonSourceFinset.erase c := by rw [h_erase_c]; simp
      have hmem : (g ⟨b, hvb_mem⟩).1 ∈ ({a} : Finset N) := h_in_b ▸ (g ⟨b, hvb_mem⟩).2
      exact ⟨hvb_mem, Finset.mem_singleton.mp hmem⟩
  have hFa_outforest : Fa.IsOutForest := by
    rw [isOutForest_iff]
    have hFa_le : Fa ≤ D := by
      intro x y hxy
      rcases hxy with h | h <;>
        simp only [ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq] at h
      · exact (hD_adj x y).mpr (.inl h)
      · exact (hD_adj x y).mpr (.inr (.inr h))
    refine ⟨hD.anti hFa_le, fun u₁ u₂ v h₁ h₂ ↦ ?_⟩
    rcases h₁ with h1 | h1 <;> rcases h₂ with h2 | h2 <;>
      simp only [ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq] at h1 h2
    · exact h1.1.trans h2.1.symm
    · exact absurd (h1.2.symm.trans h2.2) hbc
    · exact absurd (h2.2.symm.trans h1.2) hbc
    · exact h1.1.trans h2.1.symm
  have hFa_out : Fa.outNeighborsFinset a = {b, c} := by
    ext w
    simp only [Fa, mem_outNeighborsFinset, sup_adj, ofArcSet_adj, Set.mem_singleton_iff,
      Prod.mk.injEq, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hFa_cl_a : Fa.closedSuccessorsFinset a = {a, b, c} := by
    ext w
    simp only [mem_closedSuccessorsFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      induction h with
      | refl => exact .inl rfl
      | @tail x y _ hxy _ =>
        rcases hxy with h1 | h2
        · simp only [ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq] at h1
          exact .inr (.inl h1.2)
        · simp only [ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq] at h2
          exact .inr (.inr h2.2)
    · rintro (rfl | rfl | rfl)
      · exact .refl
      · exact .single (.inl (by simp))
      · exact .single (.inr (by simp))
  have hFa_cl_b : Fa.closedSuccessorsFinset b = {b} := by
    ext w
    simp only [mem_closedSuccessorsFinset, Finset.mem_singleton]
    constructor
    · intro h
      cases reflTransGen_iff_eq_or_transGen.mp h with
      | inl heq => exact heq
      | inr htr =>
        obtain ⟨y, hby, -⟩ := TransGen.head'_iff.mp htr
        rcases hby with h | h <;>
          simp only [ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq] at h
        · exact absurd h.1 hab.symm
        · exact absurd h.1 hab.symm
    · rintro rfl; exact .refl
  have hFa_cl_c : Fa.closedSuccessorsFinset c = {c} := by
    ext w
    simp only [mem_closedSuccessorsFinset, Finset.mem_singleton]
    constructor
    · intro h
      cases reflTransGen_iff_eq_or_transGen.mp h with
      | inl heq => exact heq
      | inr htr =>
        obtain ⟨y, hcy, -⟩ := TransGen.head'_iff.mp htr
        rcases hcy with h | h <;>
          simp only [ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq] at h
        · exact absurd h.1 hac.symm
        · exact absurd h.1 hac.symm
    · rintro rfl; exact .refl
  have hFa_mc : marginalContribVec Fa TuGame.attachment a = 2 := by
    have hcard_abc : ({a, b, c} : Finset N).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
      simp [hab, hac]
    rw [marginalContribVec_def, hFa_cl_a, hFa_out, Finset.sum_pair hbc, hFa_cl_b, hFa_cl_c]
    simp only [TuGame.attachment_apply, Finset.insert_nonempty, Finset.singleton_nonempty,
      ↓reduceIte, hcard_abc, Finset.card_singleton]
    norm_num
  have hFb_out : Fb.outNeighborsFinset a = {b} := by
    ext w
    simp only [Fb, mem_outNeighborsFinset, sup_adj, ofArcSet_adj, Set.mem_singleton_iff,
      Prod.mk.injEq, Finset.mem_singleton]
    exact ⟨fun h ↦ h.elim And.right fun ⟨hab', _⟩ ↦ absurd hab' hab, fun h ↦ .inl ⟨trivial, h⟩⟩
  have hFb_cl_a : Fb.closedSuccessorsFinset a = {a, b, c} := by
    ext w
    simp only [mem_closedSuccessorsFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      induction h with
      | refl => exact .inl rfl
      | @tail x y _ hxy _ =>
        rcases hxy with h1 | h2
        · simp only [ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq] at h1
          exact .inr (.inl h1.2)
        · simp only [ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq] at h2
          exact .inr (.inr h2.2)
    · rintro (rfl | rfl | rfl)
      · exact .refl
      · exact .single (.inl (by simp))
      · exact (ReflTransGen.single (b := b) (.inl (by simp))).tail (.inr (by simp))
  have hFb_cl_b : Fb.closedSuccessorsFinset b = {b, c} := by
    ext w
    simp only [mem_closedSuccessorsFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      induction h with
      | refl => exact .inl rfl
      | @tail x y _ hxy _ =>
        rcases hxy with h1 | h2
        · simp only [ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq] at h1
          exact .inl h1.2
        · simp only [ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq] at h2
          exact .inr h2.2
    · rintro (rfl | rfl)
      · exact .refl
      · exact .single (.inr (by simp))
  have hFb_mc : marginalContribVec Fb TuGame.attachment a = 1 := by
    have hcard_abc : ({a, b, c} : Finset N).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
      simp [hab, hac]
    have hcard_bc : ({b, c} : Finset N).card = 2 := Finset.card_pair hbc
    rw [marginalContribVec_def, hFb_cl_a, hFb_out, Finset.sum_singleton, hFb_cl_b]
    simp only [TuGame.attachment_apply, Finset.insert_nonempty, ↓reduceIte, hcard_abc, hcard_bc]
    norm_num
  have hAF_D : averageForest D TuGame.attachment a = 3 / 2 := by
    have hc_ns : c ∈ D.nonSourceFinset := by rw [h_ns]; simp
    rw [averageForest_def, avg_maximalSpanningOutForestFinset_split_at hD hc_ns, h_in_c]
    have hsum_in : ∀ g : ParentChoiceFinRest D c,
        ((({a, b} : Finset N).card : ℝ)⁻¹ *
          ∑ p ∈ ({a, b} : Finset N),
            marginalContribVec (ofParentChoiceFinRest g ⊔ ofArcSet {(p, c)})
              TuGame.attachment a) = 3 / 2 := by
      intro g
      rw [hg_eq g, Finset.card_pair hab, Finset.sum_pair hab]
      change (2 : ℝ)⁻¹ * (marginalContribVec Fa TuGame.attachment a +
        marginalContribVec Fb TuGame.attachment a) = 3 / 2
      rw [hFa_mc, hFb_mc]
      norm_num
    simp_rw [hsum_in, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpos : (Fintype.card (ParentChoiceFinRest D c) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (card_parentChoiceFinRest_pos D c).ne'
    rw [← mul_assoc, inv_mul_cancel₀ hpos, one_mul]
  have hFb_adj : ∀ x y : N, Fb.Adj x y ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = c) := by
    intro x y
    simp only [Fb, sup_adj, ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq]
  have hdel_eq : D.deleteArc a c = Fb := by
    ext x y
    rw [deleteArc_adj, hD_adj, hFb_adj]
    constructor
    · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h, hne⟩
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨rfl, rfl⟩
      · exact absurd h hne
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨.inl ⟨rfl, rfl⟩, fun h ↦ hbc h.2⟩
      · exact ⟨.inr (.inl ⟨rfl, rfl⟩), fun h ↦ hab h.1.symm⟩
  have hFb_outforest : Fb.IsOutForest := by
    rw [isOutForest_iff]
    refine ⟨hD.anti (hdel_eq ▸ D.deleteArc_le a c), fun u₁ u₂ v h₁ h₂ ↦ ?_⟩
    rcases h₁ with h1 | h1 <;> rcases h₂ with h2 | h2 <;>
      simp only [ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq] at h1 h2
    · exact h1.1.trans h2.1.symm
    · exact absurd (h1.2.symm.trans h2.2) hbc
    · exact absurd (h2.2.symm.trans h1.2) hbc
    · exact h1.1.trans h2.1.symm
  have hAF_del : averageForest (D.deleteArc a c) TuGame.attachment a = 1 := by
    rw [hdel_eq, averageForest_of_isOutForest hFb_outforest, hFb_mc]
  exact ⟨hD, hiness, hFa_outforest, hFa_mc, hFb_outforest, hFb_mc, hAF_D, hAF_del⟩

/-- On any finite agent type with at least `3` agents, `averageForest` fails the inessential arc
property. -/
theorem not_hasInessentialArcProperty_averageForest_of_three_le_card {N : Type*} [Fintype N]
    (hN : 3 ≤ Fintype.card N) :
    ¬ HasInessentialArcProperty (averageForest (N := N)) := by
  classical
  intro hprop
  let e := (Fintype.equivFin N).symm
  let a := e ⟨0, by omega⟩
  let b := e ⟨1, by omega⟩
  let c := e ⟨2, by omega⟩
  have hab : a ≠ b := fun h ↦ by
    have hval := congrArg Fin.val (e.injective h)
    norm_num at hval
  have hac : a ≠ c := fun h ↦ by
    have hval := congrArg Fin.val (e.injective h)
    norm_num at hval
  have hbc : b ≠ c := fun h ↦ by
    have hval := congrArg Fin.val (e.injective h)
    norm_num at hval
  obtain ⟨hD, hiness, -, -, -, -, hAF_D, hAF_del⟩ := averageForest_tri_attachment hab hac hbc
  let D : Digraph N := ofArcSet {(a, b), (b, c), (a, c)}
  let S : OrgSituation N := OrgSituation.ofDecidable D TuGame.attachment hD
    TuGame.isSuperadditive_attachment
  have heq := (hasInessentialArcProperty_iff.mp hprop) S a c hiness a
  change averageForest D TuGame.attachment a =
    averageForest (D.deleteArc a c) TuGame.attachment a at heq
  rw [hAF_D, hAF_del] at heq
  norm_num at heq

/-- On `Fin 3`, `averageForest` fails the inessential arc property. -/
theorem not_hasInessentialArcProperty_averageForest_finThree :
    ¬ HasInessentialArcProperty (averageForest (N := Fin 3)) :=
  not_hasInessentialArcProperty_averageForest_of_three_le_card (by decide)

end FailureInessentialArc

section SuccessorEquivalence

/-- Deleting an arc `(i₀, j₀)` from an acyclic digraph `D` leaves `averageForest D v k`
unchanged whenever `localDigraph D k = localDigraph (D.deleteArc i₀ j₀) k`. -/
theorem averageForest_eq_deleteArc_of_localDigraph_eq {N : Type*} [Fintype N]
    {D : Digraph N} (hD : D.IsAcyclic) (v : TuGame N ℝ) {i₀ j₀ k : N}
    (hadj : D.Adj i₀ j₀) (hloc : localDigraph D k = localDigraph (D.deleteArc i₀ j₀) k) :
    averageForest D v k = averageForest (D.deleteArc i₀ j₀) v k := by
  classical
  have hj₀_not : j₀ ∉ D.strictSuccessorsFinset k :=
    (localDigraph_eq_deleteArc_iff hadj k).mp hloc
  have hnot_closed : ∀ (g : ParentChoiceFinRest D j₀) {p : N},
      p ∈ D.inNeighborsFinset j₀ → p ∉ (ofParentChoiceFinRest g).closedSuccessorsFinset k := by
    intro g p hp hkp
    rw [mem_closedSuccessorsFinset] at hkp
    have hkpD : ReflTransGen D.Adj k p := ReflTransGen.mono (ofParentChoiceFinRest_le g) _ _ hkp
    exact hj₀_not
      (mem_strictSuccessorsFinset.mpr (TransGen.tail' hkpD (mem_inNeighborsFinset.mp hp)))
  have hmc_eq : ∀ (g : ParentChoiceFinRest D j₀) {p : N}, p ∈ D.inNeighborsFinset j₀ →
      marginalContribVec (ofParentChoiceFinRest g ⊔ ofArcSet {(p, j₀)}) v k =
        marginalContribVec (ofParentChoiceFinRest g) v k := fun g p hp ↦
    marginalContribVec_sup_singleton_eq_of_notMem g v (hnot_closed g hp)
  have hj₀_pos : 1 ≤ D.inDegree j₀ := by
    rw [← card_inNeighborsFinset]
    exact Finset.card_pos.mpr ⟨i₀, mem_inNeighborsFinset.mpr hadj⟩
  rcases eq_or_lt_of_le hj₀_pos with h1 | hgt1
  · have hdeg : D.inDegree j₀ = 1 := h1.symm
    rw [averageForest_def, averageForest_def,
      avg_maximalSpanningOutForestFinset_of_inDegree_eq_one hD hadj hdeg,
      avg_maximalSpanningOutForestFinset_deleteArc_of_inDegree_eq_one hD hadj hdeg]
    congr 1
    exact Finset.sum_congr rfl fun g _ ↦ hmc_eq g (mem_inNeighborsFinset.mpr hadj)
  · have hdeg : 2 ≤ D.inDegree j₀ := hgt1
    have hj₀ : j₀ ∈ D.nonSourceFinset := mem_nonSourceFinset_of_adj' hadj
    rw [averageForest_def, averageForest_def,
      avg_maximalSpanningOutForestFinset_split_at hD hj₀,
      avg_maximalSpanningOutForestFinset_deleteArc_split_at hD hadj hdeg]
    congr 1
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hconst₁ : ∑ p ∈ D.inNeighborsFinset j₀,
          marginalContribVec (ofParentChoiceFinRest g ⊔ ofArcSet {(p, j₀)}) v k =
        ((D.inNeighborsFinset j₀).card : ℝ) *
          marginalContribVec (ofParentChoiceFinRest g) v k := by
      calc
        ∑ p ∈ D.inNeighborsFinset j₀,
            marginalContribVec (ofParentChoiceFinRest g ⊔ ofArcSet {(p, j₀)}) v k
            = ∑ _p ∈ D.inNeighborsFinset j₀, marginalContribVec (ofParentChoiceFinRest g) v k :=
              Finset.sum_congr rfl fun p hp ↦ hmc_eq g hp
        _ = ((D.inNeighborsFinset j₀).card : ℝ) *
              marginalContribVec (ofParentChoiceFinRest g) v k := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hconst₂ : ∑ p ∈ (D.inNeighborsFinset j₀).erase i₀,
          marginalContribVec (ofParentChoiceFinRest g ⊔ ofArcSet {(p, j₀)}) v k =
        (((D.inNeighborsFinset j₀).erase i₀).card : ℝ) *
          marginalContribVec (ofParentChoiceFinRest g) v k := by
      calc
        ∑ p ∈ (D.inNeighborsFinset j₀).erase i₀,
            marginalContribVec (ofParentChoiceFinRest g ⊔ ofArcSet {(p, j₀)}) v k
            = ∑ _p ∈ (D.inNeighborsFinset j₀).erase i₀,
                marginalContribVec (ofParentChoiceFinRest g) v k :=
              Finset.sum_congr rfl fun p hp ↦ hmc_eq g (Finset.mem_of_mem_erase hp)
        _ = (((D.inNeighborsFinset j₀).erase i₀).card : ℝ) *
              marginalContribVec (ofParentChoiceFinRest g) v k := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hc₁ : ((D.inNeighborsFinset j₀).card : ℝ) ≠ 0 := by
      rw [card_inNeighborsFinset]
      exact Nat.cast_ne_zero.mpr (by omega)
    have hc₂ : (((D.inNeighborsFinset j₀).erase i₀).card : ℝ) ≠ 0 := by
      have hcard_er : ((D.inNeighborsFinset j₀).erase i₀).card + 1 =
          (D.inNeighborsFinset j₀).card :=
        Finset.card_erase_add_one (mem_inNeighborsFinset.mpr hadj)
      rw [card_inNeighborsFinset] at hcard_er
      exact Nat.cast_ne_zero.mpr (by omega)
    rw [hconst₁, hconst₂, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hc₁, inv_mul_cancel₀ hc₂]

/-- Organisational-situation wrapper for `averageForest_eq_deleteArc_of_localDigraph_eq`. -/
theorem OrgSituation.averageForest_eq_deleteArc_of_localDigraph_eq {N : Type*} [Fintype N]
    (S : OrgSituation N) {i₀ j₀ k : N} (hadj : S.digraph.Adj i₀ j₀)
    (hloc : localDigraph S.digraph k = localDigraph (S.digraph.deleteArc i₀ j₀) k) :
    S.averageForest k =
      Papers.arxiv_2508_00181.averageForest (S.digraph.deleteArc i₀ j₀) S.game k :=
  Papers.arxiv_2508_00181.averageForest_eq_deleteArc_of_localDigraph_eq
    S.acyclic S.game hadj hloc

private lemma strictSuccessorsFinset_eq_of_localDigraph_eq {N : Type*} [Fintype N]
    {D₁ D₂ : Digraph N} {k : N} (hloc : localDigraph D₁ k = localDigraph D₂ k) :
    D₁.strictSuccessorsFinset k = D₂.strictSuccessorsFinset k := by
  have hadj_loc : ∀ u w : N, (localDigraph D₁ k).Adj u w ↔ (localDigraph D₂ k).Adj u w := by
    intro u w
    rw [hloc]
  have hsub : ∀ {A B : Digraph N}
      (h : ∀ u w : N, (localDigraph A k).Adj u w ↔ (localDigraph B k).Adj u w),
      A.strictSuccessorsFinset k ⊆ B.strictSuccessorsFinset k := by
    intro A B h w hw
    rw [mem_strictSuccessorsFinset] at hw ⊢
    induction hw with
    | @single y hky =>
      have hloc_ky : (localDigraph A k).Adj k y :=
        (localDigraph_adj_iff A k k y).mpr
          ⟨hky, mem_strictSuccessorsFinset.mpr (.single hky)⟩
      exact .single ((localDigraph_adj_iff B k k y).mp ((h k y).mp hloc_ky)).1
    | @tail a b hka hab ih =>
      have hloc_ab : (localDigraph A k).Adj a b :=
        (localDigraph_adj_iff A k a b).mpr
          ⟨hab, mem_strictSuccessorsFinset.mpr (hka.tail hab)⟩
      exact ih.tail ((localDigraph_adj_iff B k a b).mp ((h a b).mp hloc_ab)).1
  exact Finset.Subset.antisymm (hsub hadj_loc)
    (hsub fun u w ↦ (hadj_loc u w).symm)

/-- **General locality of `averageForest`**: if two acyclic digraphs `D₁` and `D₂` have the same
local digraph at `k`, then `averageForest D₁ v k = averageForest D₂ v k`. -/
theorem averageForest_eq_of_localDigraph_eq {N : Type*} [Fintype N]
    {D₁ D₂ : Digraph N} (hD₁ : D₁.IsAcyclic) (hD₂ : D₂.IsAcyclic) (v : TuGame N ℝ)
    {k : N} (hloc : localDigraph D₁ k = localDigraph D₂ k) :
    averageForest D₁ v k = averageForest D₂ v k := by
  classical
  let S := D₁.strictSuccessorsFinset k
  have hS_eq : D₂.strictSuccessorsFinset k = S :=
    (strictSuccessorsFinset_eq_of_localDigraph_eq hloc).symm
  have hS₁ : S ⊆ D₁.nonSourceFinset := by
    intro w hw
    obtain ⟨u, _, huw⟩ := TransGen.tail'_iff.mp (mem_strictSuccessorsFinset.mp hw)
    exact mem_nonSourceFinset_of_adj' huw
  have hS₂ : S ⊆ D₂.nonSourceFinset := by
    intro w hw
    have hw₂ : w ∈ D₂.strictSuccessorsFinset k := hS_eq ▸ hw
    obtain ⟨u, _, huw⟩ := TransGen.tail'_iff.mp (mem_strictSuccessorsFinset.mp hw₂)
    exact mem_nonSourceFinset_of_adj' huw
  have hin_eq : ∀ w ∈ S, D₁.inNeighborsFinset w = D₂.inNeighborsFinset w := by
    intro w hw
    ext u
    simp only [mem_inNeighborsFinset]
    have hiff : (localDigraph D₁ k).Adj u w ↔ (localDigraph D₂ k).Adj u w := by rw [hloc]
    rw [localDigraph_adj_iff D₁ k u w, localDigraph_adj_iff D₂ k u w] at hiff
    have hw₁ : w ∈ D₁.strictSuccessorsFinset k := hw
    have hw₂ : w ∈ D₂.strictSuccessorsFinset k := hS_eq ▸ hw
    simpa [hw₁, hw₂] using hiff
  let e : ParentChoiceFinOn D₁ S ≃ ParentChoiceFinOn D₂ S :=
    { toFun := fun f w ↦ ⟨(f w).1, (hin_eq w.1 w.2) ▸ (f w).2⟩
      invFun := fun f w ↦ ⟨(f w).1, (hin_eq w.1 w.2).symm ▸ (f w).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hmc_eq : ∀ (f : ParentChoiceFinOn D₁ S) (g₁ : ParentChoiceFinOff D₁ S)
      (g₂ : ParentChoiceFinOff D₂ S),
      marginalContribVec (ofParentChoiceFinPair f g₁) v k =
        marginalContribVec (ofParentChoiceFinPair (e f) g₂) v k := by
    intro f g₁ g₂
    refine marginalContribVec_eq_of_eq_adj_on_closedSuccessors v fun x y hkx ↦ ?_
    have hkxD₁ : ReflTransGen D₁.Adj k x :=
      ReflTransGen.mono (ofParentChoiceFinPair_le f g₁) _ _ hkx
    have hy_mem_of_F₁ : (ofParentChoiceFinPair f g₁).Adj x y → y ∈ S := fun hxy ↦
      mem_strictSuccessorsFinset.mpr
        (TransGen.tail' hkxD₁ (ofParentChoiceFinPair_le f g₁ hxy))
    have hy_mem_of_F₂ : (ofParentChoiceFinPair (e f) g₂).Adj x y → y ∈ S := by
      intro hxy
      have hxyD₂ : D₂.Adj x y := ofParentChoiceFinPair_le (e f) g₂ hxy
      have hkxD₂ : ReflTransGen D₂.Adj k x := by
        rcases reflTransGen_iff_eq_or_transGen.mp hkxD₁ with rfl | htr
        · exact .refl
        · have hxS : x ∈ D₂.strictSuccessorsFinset k := hS_eq ▸ mem_strictSuccessorsFinset.mpr htr
          exact (mem_strictSuccessorsFinset.mp hxS).to_reflTransGen
      exact hS_eq ▸ mem_strictSuccessorsFinset.mpr (TransGen.tail' hkxD₂ hxyD₂)
    by_cases hy : y ∈ S
    · rw [ofParentChoiceFinPair_adj_of_mem f g₁ hy, ofParentChoiceFinPair_adj_of_mem (e f) g₂ hy]
      rfl
    · exact ⟨fun h ↦ absurd (hy_mem_of_F₁ h) hy, fun h ↦ absurd (hy_mem_of_F₂ h) hy⟩
  obtain ⟨g₁₀⟩ := nonempty_parentChoiceFinOff D₁ S
  obtain ⟨g₂₀⟩ := nonempty_parentChoiceFinOff D₂ S
  have havg₁ : averageForest D₁ v k =
      (Fintype.card (ParentChoiceFinOn D₁ S) : ℝ)⁻¹ *
        ∑ f : ParentChoiceFinOn D₁ S, marginalContribVec (ofParentChoiceFinPair f g₁₀) v k := by
    rw [averageForest_def, avg_maximalSpanningOutForestFinset_split_subset hD₁ hS₁]
    congr 1
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hconst : ∑ g₁ : ParentChoiceFinOff D₁ S,
          marginalContribVec (ofParentChoiceFinPair f g₁) v k =
        (Fintype.card (ParentChoiceFinOff D₁ S) : ℝ) *
          marginalContribVec (ofParentChoiceFinPair f g₁₀) v k := by
      calc
        ∑ g₁ : ParentChoiceFinOff D₁ S, marginalContribVec (ofParentChoiceFinPair f g₁) v k
            = ∑ _g₁ : ParentChoiceFinOff D₁ S,
                marginalContribVec (ofParentChoiceFinPair f g₁₀) v k :=
              Finset.sum_congr rfl fun g₁ _ ↦ by
                have h1 := hmc_eq f g₁ g₂₀
                have h2 := hmc_eq f g₁₀ g₂₀
                exact h1.trans h2.symm
        _ = (Fintype.card (ParentChoiceFinOff D₁ S) : ℝ) *
              marginalContribVec (ofParentChoiceFinPair f g₁₀) v k := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpos : (Fintype.card (ParentChoiceFinOff D₁ S) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (card_parentChoiceFinOff_pos D₁ S).ne'
    rw [hconst, ← mul_assoc, inv_mul_cancel₀ hpos, one_mul]
  have havg₂ : averageForest D₂ v k =
      (Fintype.card (ParentChoiceFinOn D₂ S) : ℝ)⁻¹ *
        ∑ f : ParentChoiceFinOn D₂ S, marginalContribVec (ofParentChoiceFinPair f g₂₀) v k := by
    rw [averageForest_def, avg_maximalSpanningOutForestFinset_split_subset hD₂ hS₂]
    congr 1
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hconst : ∑ g₂ : ParentChoiceFinOff D₂ S,
          marginalContribVec (ofParentChoiceFinPair f g₂) v k =
        (Fintype.card (ParentChoiceFinOff D₂ S) : ℝ) *
          marginalContribVec (ofParentChoiceFinPair f g₂₀) v k := by
      calc
        ∑ g₂ : ParentChoiceFinOff D₂ S, marginalContribVec (ofParentChoiceFinPair f g₂) v k
            = ∑ _g₂ : ParentChoiceFinOff D₂ S,
                marginalContribVec (ofParentChoiceFinPair f g₂₀) v k :=
              Finset.sum_congr rfl fun g₂ _ ↦ by
                have h1 := hmc_eq (e.symm f) g₁₀ g₂
                have h2 := hmc_eq (e.symm f) g₁₀ g₂₀
                simp only [Equiv.apply_symm_apply] at h1 h2
                exact h1.symm.trans h2
        _ = (Fintype.card (ParentChoiceFinOff D₂ S) : ℝ) *
              marginalContribVec (ofParentChoiceFinPair f g₂₀) v k := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpos : (Fintype.card (ParentChoiceFinOff D₂ S) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (card_parentChoiceFinOff_pos D₂ S).ne'
    rw [hconst, ← mul_assoc, inv_mul_cancel₀ hpos, one_mul]
  rw [havg₁, havg₂, Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e
    (fun f ↦ marginalContribVec (ofParentChoiceFinPair f g₁₀) v k)
    (fun f ↦ marginalContribVec (ofParentChoiceFinPair f g₂₀) v k)
    fun f ↦ hmc_eq f g₁₀ g₂₀

/-- The Average Forest leadership measure satisfies successor equivalence (`IsSuccessorEquivalent`).
-/
theorem isSuccessorEquivalent_averageForest {N : Type*} [Fintype N] :
    IsSuccessorEquivalent (averageForest (N := N)) := by
  rw [isSuccessorEquivalent_iff]
  intro S i₀ j₀ hadj k hk
  have hj₀_not : j₀ ∉ S.digraph.strictSuccessorsFinset k := by
    intro hkj
    rw [mem_closedSuccessorsFinset] at hk
    rw [mem_strictSuccessorsFinset] at hkj
    rcases reflTransGen_iff_eq_or_transGen.mp hk with hjk | hjk
    · exact S.acyclic j₀ (hjk ▸ hkj)
    · exact S.acyclic j₀ (hjk.trans hkj)
  exact averageForest_eq_deleteArc_of_localDigraph_eq S.acyclic S.game hadj
    ((localDigraph_eq_deleteArc_iff hadj k).mpr hj₀_not)

end SuccessorEquivalence

end Papers.arxiv_2508_00181
