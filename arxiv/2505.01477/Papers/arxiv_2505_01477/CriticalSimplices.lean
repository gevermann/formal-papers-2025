module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anupam Mondal, Sajal Mukherjee, Kuldeep
   Saha, "Corrigendum to "Topology of matching complexes of complete graphs via discrete Morse
   theory'' [arXiv:2305.02973, Discrete Math. Theor. Comput. Sci. 26:3#13 (2024)]",
   arXiv:2505.01477 (v1), https://arxiv.org/abs/2505.01477. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01477.BaseField
import PaperLib.AlgebraicTopology.SimplicialComplex.DiscreteMorseInequalities
import Mathlib.Tactic.FinCases

/-!
# Classification of Critical Simplices of $\mathcal{M}^*$ on $M_7$

This module establishes the complete dimension-by-dimension classification of critical simplices
of the gradient vector field $\mathcal{M}^*$ (`mStar`) on the matching complex $M_7$ (`M7`) of
$K_7$ under standard Lean axioms, together with the face counts and Euler characteristic of $M_7$.

## Main declarations

- `e12_13_mem_M7`, `sigma1_mem_M7`..`sigma4_mem_M7`, `eta1_mem_M7`..`eta3_mem_M7`,
  `sigma1_card`..`sigma4_card`, `eta1_card`..`eta3_card`, `sigma1_ne_sigma2`..`sigma3_ne_sigma4`,
  `eta1_ne_eta2`..`eta2_ne_eta3`.
- `mStar_isCritical_e12_13`, `mStar_isCritical_sigma1`..`mStar_isCritical_sigma4`,
  `mStar_isCritical_eta1`..`mStar_isCritical_eta3`.
- `isCritical_mStar_iff_zero`, `criticalSimplices_mStar_zero`, `criticalCount_mStar_zero`:
  exact classification of the unique critical `0`-simplex `{e12_13}`.
- `isCritical_mStar_iff_one`, `criticalSimplices_mStar_one`, `criticalCount_mStar_one`:
  exact classification of the four critical `1`-simplices `sigma1`, `sigma2`, `sigma3`, `sigma4`.
- `card_le_three_of_mem_M7`, `criticalSimplices_mStar_ge_three`, `criticalCount_mStar_ge_three`,
  `faceCount_M7_zero`, `faceCount_M7_one`, `faceCount_M7_two`, `eulerChar_M7`,
  `criticalCount_mStar_two`, `eta1_mem_criticalSimplices_mStar_two`,
  `eta2_mem_criticalSimplices_mStar_two`, `eta3_mem_criticalSimplices_mStar_two`:
  vanishing in dimensions `p ≥ 3`, exact face counts and Euler characteristic `χ(M_7) = 21`, and
  the critical `2`-simplex count `c_2(mStar) = 24`.

## Source correspondence

- `matching-complex-corrigendum.tex` (`arXiv:2505.01477v1`):
  - Section 1 (L53–L58): `mStar_isCritical_eta3`, `mStar_isCritical_sigma1`..`sigma4`,
    `criticalCount_mStar_zero`, `criticalCount_mStar_one`.
  - Section 2 (L597–L664, L1326): `mStar_isCritical_eta1`, `mStar_isCritical_eta2`,
    `mStar_isCritical_eta3`, `criticalCount_mStar_two` (`24` critical `2`-simplices).

## Formalization Notes

None in this module.
-/

namespace Papers.arxiv_2505_01477

public section

open Finset AbstractSimplicialComplex SimpleGraph

/-! ### 1. Basic membership, cardinality, and distinctness of named simplices -/

section NamedSimplices

/-- The singleton `{e12_13}` is a `0`-simplex of `M7`. -/
theorem e12_13_mem_M7 : ({e12_13} : Finset K7.edgeSet) ∈ M7 :=
  K7.singleton_mem_matchingComplex e12_13

/-- `sigma1` belongs to `M7`. -/
theorem sigma1_mem_M7 : sigma1 ∈ M7 := isMatching7_eq_true_iff.mp (by decide)
/-- `sigma2` belongs to `M7`. -/
theorem sigma2_mem_M7 : sigma2 ∈ M7 := isMatching7_eq_true_iff.mp (by decide)
/-- `sigma3` belongs to `M7`. -/
theorem sigma3_mem_M7 : sigma3 ∈ M7 := isMatching7_eq_true_iff.mp (by decide)
/-- `sigma4` belongs to `M7`. -/
theorem sigma4_mem_M7 : sigma4 ∈ M7 := isMatching7_eq_true_iff.mp (by decide)

/-- `eta1` belongs to `M7`. -/
theorem eta1_mem_M7 : eta1 ∈ M7 := isMatching7_eq_true_iff.mp (by decide)
/-- `eta2` belongs to `M7`. -/
theorem eta2_mem_M7 : eta2 ∈ M7 := isMatching7_eq_true_iff.mp (by decide)
/-- `eta3` belongs to `M7`. -/
theorem eta3_mem_M7 : eta3 ∈ M7 := isMatching7_eq_true_iff.mp (by decide)

/-- `sigma1` is a `1`-simplex (`card = 2`). -/
theorem sigma1_card : sigma1.card = 2 := by decide
/-- `sigma2` is a `1`-simplex (`card = 2`). -/
theorem sigma2_card : sigma2.card = 2 := by decide
/-- `sigma3` is a `1`-simplex (`card = 2`). -/
theorem sigma3_card : sigma3.card = 2 := by decide
/-- `sigma4` is a `1`-simplex (`card = 2`). -/
theorem sigma4_card : sigma4.card = 2 := by decide

/-- `eta1` is a `2`-simplex (`card = 3`). -/
theorem eta1_card : eta1.card = 3 := by decide
/-- `eta2` is a `2`-simplex (`card = 3`). -/
theorem eta2_card : eta2.card = 3 := by decide
/-- `eta3` is a `2`-simplex (`card = 3`). -/
theorem eta3_card : eta3.card = 3 := by decide

/-- `sigma1 ≠ sigma2`. -/
theorem sigma1_ne_sigma2 : sigma1 ≠ sigma2 := by decide
/-- `sigma1 ≠ sigma3`. -/
theorem sigma1_ne_sigma3 : sigma1 ≠ sigma3 := by decide
/-- `sigma1 ≠ sigma4`. -/
theorem sigma1_ne_sigma4 : sigma1 ≠ sigma4 := by decide
/-- `sigma2 ≠ sigma3`. -/
theorem sigma2_ne_sigma3 : sigma2 ≠ sigma3 := by decide
/-- `sigma2 ≠ sigma4`. -/
theorem sigma2_ne_sigma4 : sigma2 ≠ sigma4 := by decide
/-- `sigma3 ≠ sigma4`. -/
theorem sigma3_ne_sigma4 : sigma3 ≠ sigma4 := by decide

/-- `eta1 ≠ eta2`. -/
theorem eta1_ne_eta2 : eta1 ≠ eta2 := by decide
/-- `eta1 ≠ eta3`. -/
theorem eta1_ne_eta3 : eta1 ≠ eta3 := by decide
/-- `eta2 ≠ eta3`. -/
theorem eta2_ne_eta3 : eta2 ≠ eta3 := by decide

end NamedSimplices

/-! ### 2. Algebraic characterization of the `mStarSeq` cascade -/

section CascadeAnalysis

private abbrev e0 : K7.edgeSet := mkEdge v12 v13
private abbrev e1 : K7.edgeSet := mkEdge v11 v12
private abbrev e2 : K7.edgeSet := mkEdge v11 v13
private abbrev e3 : K7.edgeSet := mkEdge v22 v23
private abbrev e4 : K7.edgeSet := mkEdge v21 v22
private abbrev e5 : K7.edgeSet := mkEdge v21 v23
private abbrev e6 : K7.edgeSet := mkEdge v13 v31
private abbrev e7 : K7.edgeSet := mkEdge v12 v31
private abbrev e8 : K7.edgeSet := mkEdge v11 v31

private def covers (σ : Finset K7.edgeSet) (v : Fin 7) : Prop := ∃ e ∈ σ, v ∈ e.1

private def hasTwo1 (σ : Finset K7.edgeSet) : Prop :=
  (covers σ v11 ∧ covers σ v12) ∨ (covers σ v11 ∧ covers σ v13) ∨
    (covers σ v12 ∧ covers σ v13)

private def hasTwo2 (σ : Finset K7.edgeSet) : Prop :=
  (covers σ v21 ∧ covers σ v22) ∨ (covers σ v21 ∧ covers σ v23) ∨
    (covers σ v22 ∧ covers σ v23)

private def r3Spec (σ : Finset K7.edgeSet) : Prop :=
  σ ∈ M7 ∧ (e0 ∈ σ → σ = {e0}) ∧ (e1 ∈ σ → ¬ covers σ v13) ∧
    (e2 ∈ σ → ¬ covers σ v12) ∧ hasTwo1 σ

private def r6Spec (σ : Finset K7.edgeSet) : Prop :=
  σ = {e0} ∨ (r3Spec σ ∧ e0 ∉ σ ∧ e3 ∉ σ ∧ (e4 ∈ σ → ¬ covers σ v23) ∧
    (e5 ∈ σ → ¬ covers σ v22) ∧ hasTwo2 σ)

private lemma empty_notMem_M7 : (∅ : Finset K7.edgeSet) ∉ M7 :=
  fun h ↦ Finset.not_nonempty_empty (SimpleGraph.mem_matchingComplex_iff.mp h).1

private lemma covers_erase_of_notMem (σ : Finset K7.edgeSet) (a : K7.edgeSet) {v : Fin 7}
    (hv : v ∉ a.1) : covers (σ.erase a) v ↔ covers σ v :=
  ⟨fun ⟨e, he, hve⟩ ↦ ⟨e, Finset.erase_subset a σ he, hve⟩,
   fun ⟨e, he, hve⟩ ↦ ⟨e, Finset.mem_erase.mpr ⟨fun h ↦ hv (h ▸ hve), he⟩, hve⟩⟩

private lemma not_covers_erase {σ : Finset K7.edgeSet} (hσ : σ ∈ M7)
    {a : K7.edgeSet} (ha : a ∈ σ) {v : Fin 7} (hv : v ∈ a.1) : ¬ covers (σ.erase a) v := by
  rintro ⟨e, he, hve⟩; obtain ⟨hne, heσ⟩ := Finset.mem_erase.mp he
  exact Set.disjoint_left.mp
    ((SimpleGraph.mem_matchingComplex_iff_pairwiseDisjoint.mp hσ).2 heσ ha hne) hve hv

private lemma notMem_share {σ : Finset K7.edgeSet} (hσ : σ ∈ M7)
    {a b : K7.edgeSet} (ha : a ∈ σ) (hne : b ≠ a) (v : Fin 7)
    (hva : v ∈ a.1) (hvb : v ∈ b.1) : b ∉ σ := fun hb ↦
  Set.disjoint_left.mp
    ((SimpleGraph.mem_matchingComplex_iff_pairwiseDisjoint.mp hσ).2 hb ha hne) hvb hva

private lemma notMem_insert_of {a b : K7.edgeSet} {σ : Finset K7.edgeSet}
    (hab : b ≠ a) (hb : b ∉ σ) : b ∉ insert a σ := by
  simp [Finset.mem_insert, hab, hb]

private lemma insert_mkEdge_mem_M7_iff {σ : Finset K7.edgeSet} (hσ : σ ∈ M7)
    {u v : Fin 7} (huv : u ≠ v) (ha : mkEdge u v huv ∉ σ) :
    insert (mkEdge u v huv) σ ∈ M7 ↔ ¬ covers σ u ∧ ¬ covers σ v := by
  rw [SimpleGraph.mem_matchingComplex_iff_pairwiseDisjoint]
  have hσd := (SimpleGraph.mem_matchingComplex_iff_pairwiseDisjoint.mp hσ).2
  constructor
  · rintro ⟨_, hd⟩
    refine ⟨fun ⟨e, he, hve⟩ ↦ ?_, fun ⟨e, he, hve⟩ ↦ ?_⟩ <;>
      have hne : mkEdge u v huv ≠ e := fun h ↦ ha (h ▸ he)
    · exact Set.disjoint_left.mp
        (hd (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem he) hne)
        (Sym2.mem_mk_left u v) hve
    · exact Set.disjoint_left.mp
        (hd (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem he) hne)
        (Sym2.mem_mk_right u v) hve
  · rintro ⟨hnu, hnv⟩
    refine ⟨Finset.insert_nonempty _ _, fun x hx y hy hxy ↦ ?_⟩
    have hcov : ∀ w ∈ (mkEdge u v huv).1, ¬ covers σ w := fun w hw ↦ by
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
    rcases Finset.mem_insert.mp hx with rfl | hx' <;>
      rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact (hxy rfl).elim
    · exact Set.disjoint_left.mpr fun w hw1 hw2 ↦ hcov w hw1 ⟨y, hy', hw2⟩
    · exact Set.disjoint_left.mpr fun w hw1 hw2 ↦ hcov w hw2 ⟨x, hx', hw1⟩
    · exact hσd hx' hy' hxy

private lemma erase_mem_M7_of_ne {σ : Finset K7.edgeSet} (hσ : σ ∈ M7) {a : K7.edgeSet}
    (ha : a ∈ σ) (hne : σ ≠ {a}) : σ.erase a ∈ M7 :=
  (M7.isRelLowerSet_faces hσ).2 (Finset.erase_subset a σ) <| by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    refine hne (Finset.ext fun x ↦ ⟨fun hx ↦ Finset.mem_singleton.mpr ?_,
      fun hx ↦ Finset.mem_singleton.mp hx ▸ ha⟩)
    by_contra hxa; have hm := Finset.mem_erase.mpr ⟨hxa, hx⟩
    rw [hemp] at hm; exact Finset.notMem_empty x hm

private lemma rem_succ_iff {k : ℕ} {e : K7.edgeSet} (hk : mStarSeq[k]? = some e)
    (σ : Finset K7.edgeSet) :
    cascadeRemAt isMatching7 mStarSeq (k + 1) σ = true ↔
      cascadeRemAt isMatching7 mStarSeq k σ = true ∧
        (e ∈ σ → ¬ (cascadeRemAt isMatching7 mStarSeq k (σ.erase e) = true)) ∧
        (e ∉ σ → ¬ (cascadeRemAt isMatching7 mStarSeq k (insert e σ) = true)) := by
  have hstep : cascadeStepU e (cascadeRemAt isMatching7 mStarSeq k) σ =
      if cascadeRemAt isMatching7 mStarSeq k σ then
        if e ∈ σ then !cascadeRemAt isMatching7 mStarSeq k (σ.erase e)
        else !cascadeRemAt isMatching7 mStarSeq k (insert e σ)
      else false := cascadeStepU_def _ _ _
  rw [cascadeRemAt_succ, hk]
  dsimp only
  rw [hstep]
  cases cascadeRemAt isMatching7 mStarSeq k σ
  · simp
  · by_cases he : e ∈ σ <;> simp [he]

private lemma rem_le {m n : ℕ} (hmn : m ≤ n) {σ : Finset K7.edgeSet}
    (hn : cascadeRemAt isMatching7 mStarSeq n σ = true) :
    cascadeRemAt isMatching7 mStarSeq m σ = true := by
  induction hmn with
  | refl => exact hn
  | @step n' _ ih =>
    apply ih
    cases hget : mStarSeq[n']? with
    | none => rw [cascadeRemAt_succ, hget] at hn; exact hn
    | some e => exact ((rem_succ_iff hget σ).mp hn).1

private lemma rem_mem_M7 {k : ℕ} {σ : Finset K7.edgeSet}
    (h : cascadeRemAt isMatching7 mStarSeq k σ = true) : σ ∈ M7 :=
  isMatching7_eq_true_iff.mp (rem_le (Nat.zero_le k) h)

private lemma rem1_iff (σ : Finset K7.edgeSet) :
    cascadeRemAt isMatching7 mStarSeq 1 σ = true ↔
      σ ∈ M7 ∧ (e0 ∈ σ → σ = {e0}) ∧ (covers σ v12 ∨ covers σ v13) := by
  rw [rem_succ_iff (k := 0) (e := e0) rfl]
  have h0 : ∀ τ, cascadeRemAt isMatching7 mStarSeq 0 τ = true ↔ τ ∈ M7 :=
    fun _ ↦ isMatching7_eq_true_iff
  simp only [h0]
  refine ⟨fun ⟨hσ, her, hin⟩ ↦ ⟨hσ, fun he0 ↦ ?_, ?_⟩, fun ⟨hσ, hsing, hcov⟩ ↦ ⟨hσ, ?_, ?_⟩⟩
  · by_contra hne; exact her he0 (erase_mem_M7_of_ne hσ he0 hne)
  · by_cases he0 : e0 ∈ σ
    · exact Or.inl ⟨e0, he0, by decide⟩
    · have hni := hin he0
      rwa [insert_mkEdge_mem_M7_iff hσ (by decide) he0, not_and_or, not_not, not_not] at hni
  · intro he0; rw [hsing he0, Finset.erase_singleton]; exact empty_notMem_M7
  · intro he0; rwa [insert_mkEdge_mem_M7_iff hσ (by decide) he0, not_and_or, not_not, not_not]

private lemma rem2_iff (σ : Finset K7.edgeSet) :
    cascadeRemAt isMatching7 mStarSeq 2 σ = true ↔
      σ ∈ M7 ∧ (e0 ∈ σ → σ = {e0}) ∧ (e1 ∈ σ → ¬ covers σ v13) ∧
        (covers σ v12 ∨ (covers σ v11 ∧ covers σ v13)) := by
  rw [rem_succ_iff (k := 1) (e := e1) rfl]; simp only [rem1_iff]
  refine ⟨fun ⟨⟨hσ, he0, hcov0⟩, her, hin⟩ ↦ ⟨hσ, he0, fun he1 hc13 ↦ ?_, ?_⟩,
    fun ⟨hσ, he0, h13, hcov⟩ ↦ ?_⟩
  · have he0_not : e0 ∉ σ := notMem_share hσ he1 (by decide) v12 (by decide) (by decide)
    have hne : σ ≠ {e1} := by
      rintro rfl; obtain ⟨e, he, hv⟩ := hc13
      rw [Finset.mem_singleton] at he; subst he; exact absurd hv (by decide)
    exact her he1 ⟨erase_mem_M7_of_ne hσ he1 hne,
      fun h ↦ (he0_not (Finset.erase_subset _ _ h)).elim,
      Or.inr ((covers_erase_of_notMem σ e1 (by decide)).mpr hc13)⟩
  · by_cases he1 : e1 ∈ σ
    · exact Or.inl ⟨e1, he1, by decide⟩
    · by_cases hc12 : covers σ v12
      · exact Or.inl hc12
      · refine Or.inr ⟨?_, hcov0.resolve_left hc12⟩
        by_contra hc11
        have he0_not : e0 ∉ σ := fun h ↦ hc12 ⟨e0, h, by decide⟩
        exact hin he1 ⟨(insert_mkEdge_mem_M7_iff hσ (by decide) he1).mpr ⟨hc11, hc12⟩,
          fun h ↦ (notMem_insert_of (by decide) he0_not h).elim,
          Or.inl ⟨e1, Finset.mem_insert_self e1 σ, by decide⟩⟩
  · refine ⟨⟨hσ, he0, hcov.elim Or.inl fun h ↦ Or.inr h.2⟩, fun he1 h ↦ ?_, fun he1 h ↦ ?_⟩
    · rcases h with ⟨_, _, hc12 | hc13⟩
      · exact not_covers_erase hσ he1 (by decide) hc12
      · exact h13 he1 ((covers_erase_of_notMem σ e1 (by decide)).mp hc13)
    · by_cases he0σ : e0 ∈ σ
      · exact absurd (h.2.1 (Finset.mem_insert_of_mem he0σ) ▸ Finset.mem_insert_self e1 σ)
          (by decide)
      · have hnot := (insert_mkEdge_mem_M7_iff hσ (by decide) he1).mp h.1
        exact hcov.elim hnot.2 fun h' ↦ hnot.1 h'.1

private lemma rem3_iff (σ : Finset K7.edgeSet) :
    cascadeRemAt isMatching7 mStarSeq 3 σ = true ↔ r3Spec σ := by
  rw [rem_succ_iff (k := 2) (e := e2) rfl]; simp only [rem2_iff, r3Spec, hasTwo1]
  refine ⟨fun ⟨⟨hσ, he0, he1, hcov⟩, her, hin⟩ ↦ ⟨hσ, he0, he1, fun he2 hc12 ↦ ?_, ?_⟩,
    fun ⟨hσ, he0, he1, h12, htwo⟩ ↦ ?_⟩
  · have he0_not : e0 ∉ σ := notMem_share hσ he2 (by decide) v13 (by decide) (by decide)
    have he1_not : e1 ∉ σ := notMem_share hσ he2 (by decide) v11 (by decide) (by decide)
    have hne : σ ≠ {e2} := by
      rintro rfl; obtain ⟨e, he, hv⟩ := hc12
      rw [Finset.mem_singleton] at he; subst he; exact absurd hv (by decide)
    exact her he2 ⟨erase_mem_M7_of_ne hσ he2 hne,
      fun h ↦ (he0_not (Finset.erase_subset _ _ h)).elim,
      fun h ↦ (he1_not (Finset.erase_subset _ _ h)).elim,
      Or.inl ((covers_erase_of_notMem σ e2 (by decide)).mpr hc12)⟩
  · by_cases he2 : e2 ∈ σ
    · exact Or.inr (Or.inl ⟨⟨e2, he2, by decide⟩, ⟨e2, he2, by decide⟩⟩)
    · by_cases he0σ : e0 ∈ σ
      · exact Or.inr (Or.inr ⟨⟨e0, he0σ, by decide⟩, ⟨e0, he0σ, by decide⟩⟩)
      · by_cases he1σ : e1 ∈ σ
        · exact Or.inl ⟨⟨e1, he1σ, by decide⟩, ⟨e1, he1σ, by decide⟩⟩
        · have hc11_13 : covers σ v11 ∨ covers σ v13 := by
            by_contra hno; rw [not_or] at hno
            exact hin he2 ⟨(insert_mkEdge_mem_M7_iff hσ (by decide) he2).mpr hno,
              fun h ↦ (notMem_insert_of (by decide) he0σ h).elim,
              fun h ↦ (notMem_insert_of (by decide) he1σ h).elim,
              Or.inr ⟨⟨e2, Finset.mem_insert_self e2 σ, by decide⟩,
                ⟨e2, Finset.mem_insert_self e2 σ, by decide⟩⟩⟩
          rcases hcov with h12 | ⟨h11, h13⟩
          · exact hc11_13.elim (fun h11 ↦ Or.inl ⟨h11, h12⟩)
              (fun h13 ↦ Or.inr (Or.inr ⟨h12, h13⟩))
          · exact Or.inr (Or.inl ⟨h11, h13⟩)
  · have hcov : covers σ v12 ∨ (covers σ v11 ∧ covers σ v13) := by
      rcases htwo with ⟨_, h12⟩ | ⟨h11, h13⟩ | ⟨h12, _⟩ <;> [exact Or.inl h12;
        exact Or.inr ⟨h11, h13⟩; exact Or.inl h12]
    refine ⟨⟨hσ, he0, he1, hcov⟩, fun he2 h ↦ ?_, fun he2 h ↦ ?_⟩
    · rcases h with ⟨_, _, _, hc12 | ⟨hc11, _⟩⟩
      · exact h12 he2 ((covers_erase_of_notMem σ e2 (by decide)).mp hc12)
      · exact not_covers_erase hσ he2 (by decide) hc11
    · by_cases he0σ : e0 ∈ σ
      · exact absurd (h.2.1 (Finset.mem_insert_of_mem he0σ) ▸ Finset.mem_insert_self e2 σ)
          (by decide)
      · by_cases he1σ : e1 ∈ σ
        · exact h.2.2.1 (Finset.mem_insert_of_mem he1σ)
            ⟨e2, Finset.mem_insert_self e2 σ, by decide⟩
        · have hnot := (insert_mkEdge_mem_M7_iff hσ (by decide) he2).mp h.1
          rcases htwo with ⟨h11, _⟩ | ⟨h11, _⟩ | ⟨_, h13⟩ <;> [exact hnot.1 h11;
            exact hnot.1 h11; exact hnot.2 h13]

private lemma r3Spec_erase_of_disj1 {σ : Finset K7.edgeSet} {a : K7.edgeSet} (hσ : r3Spec σ)
    (he0 : e0 ∉ σ) (ha : a ∈ σ) (h11 : v11 ∉ a.1) (h12 : v12 ∉ a.1) (h13 : v13 ∉ a.1) :
    r3Spec (σ.erase a) := by
  rcases hσ with ⟨hM, _, he1, he2, htwo⟩
  have hne : σ ≠ {a} := by
    rintro rfl
    rcases htwo with ⟨⟨e, he, _⟩, _⟩ | ⟨⟨e, he, _⟩, _⟩ | ⟨⟨e, he, _⟩, _⟩ <;>
      rw [Finset.mem_singleton] at he <;> subst he <;> contradiction
  refine ⟨erase_mem_M7_of_ne hM ha hne, fun h ↦ (he0 (Finset.erase_subset a σ h)).elim,
    fun h ↦ ?_, fun h ↦ ?_, ?_⟩
  · rw [covers_erase_of_notMem σ a h13]; exact he1 (Finset.erase_subset a σ h)
  · rw [covers_erase_of_notMem σ a h12]; exact he2 (Finset.erase_subset a σ h)
  · rwa [hasTwo1, covers_erase_of_notMem σ a h11, covers_erase_of_notMem σ a h12,
      covers_erase_of_notMem σ a h13]

private lemma r3Spec_insert_of_disj1 {σ : Finset K7.edgeSet} {a : K7.edgeSet} (hσ : r3Spec σ)
    (he0 : e0 ∉ σ) (ha : a ≠ e0) (ha1 : a ≠ e1) (ha2 : a ≠ e2)
    (h11 : v11 ∉ a.1) (h12 : v12 ∉ a.1) (h13 : v13 ∉ a.1) (hins : insert a σ ∈ M7) :
    r3Spec (insert a σ) := by
  rcases hσ with ⟨_, _, he1, he2, htwo⟩
  refine ⟨hins, fun h ↦ (notMem_insert_of ha.symm he0 h).elim, fun h ⟨e, he, hv⟩ ↦ ?_,
    fun h ⟨e, he, hv⟩ ↦ ?_, ?_⟩
  · have h1σ : e1 ∈ σ := (Finset.mem_insert.mp h).resolve_left ha1.symm
    rcases Finset.mem_insert.mp he with rfl | heσ
    · exact h13 hv
    · exact he1 h1σ ⟨e, heσ, hv⟩
  · have h2σ : e2 ∈ σ := (Finset.mem_insert.mp h).resolve_left ha2.symm
    rcases Finset.mem_insert.mp he with rfl | heσ
    · exact h12 hv
    · exact he2 h2σ ⟨e, heσ, hv⟩
  · have hcov : ∀ {v}, covers σ v → covers (insert a σ) v :=
      fun ⟨x, hx, hv⟩ ↦ ⟨x, Finset.mem_insert_of_mem hx, hv⟩
    rcases htwo with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hcov h1, hcov h2⟩
    · exact Or.inr (Or.inl ⟨hcov h1, hcov h2⟩)
    · exact Or.inr (Or.inr ⟨hcov h1, hcov h2⟩)

private lemma r3Spec_e0 : r3Spec {e0} :=
  ⟨e12_13_mem_M7, fun _ ↦ rfl, fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
    Or.inr (Or.inr ⟨⟨e0, Finset.mem_singleton_self e0, by decide⟩,
      ⟨e0, Finset.mem_singleton_self e0, by decide⟩⟩)⟩

private lemma not_rem3_insert_e0 {e : K7.edgeSet} (he : e ≠ e0) :
    cascadeRemAt isMatching7 mStarSeq 3 (insert e {e0}) = false := by
  rw [Bool.eq_false_iff, Ne, rem3_iff]
  intro hr
  exact he (Finset.mem_singleton.mp
    (hr.2.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self e0)) ▸
      Finset.mem_insert_self e {e0}))

private lemma rem_e0_le_six {k : ℕ} (hk : k ≤ 6) :
    cascadeRemAt isMatching7 mStarSeq k {e0} = true := by
  refine rem_le hk ?_
  rw [rem_succ_iff (k := 5) (e := e5) rfl, rem_succ_iff (k := 4) (e := e4) rfl,
    rem_succ_iff (k := 3) (e := e3) rfl, rem3_iff]
  refine ⟨⟨⟨r3Spec_e0, fun h ↦ absurd h (by decide), fun _ h ↦ ?_⟩,
    fun h ↦ absurd h (by decide), fun _ h ↦ ?_⟩,
    fun h ↦ absurd h (by decide), fun _ h ↦ ?_⟩
  · exact Bool.false_ne_true ((not_rem3_insert_e0 (e := e3) (by decide)).symm.trans h)
  · exact Bool.false_ne_true ((not_rem3_insert_e0 (e := e4) (by decide)).symm.trans
      (rem_le (by decide : 3 ≤ 4) h))
  · exact Bool.false_ne_true ((not_rem3_insert_e0 (e := e5) (by decide)).symm.trans
      (rem_le (by decide : 3 ≤ 5) h))

private lemma rem4_iff (σ : Finset K7.edgeSet) :
    cascadeRemAt isMatching7 mStarSeq 4 σ = true ↔
      σ = {e0} ∨ (r3Spec σ ∧ e0 ∉ σ ∧ e3 ∉ σ ∧ (covers σ v22 ∨ covers σ v23)) := by
  by_cases hs0 : σ = {e0}
  · subst hs0; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ rem_e0_le_six (by decide)⟩
  · rw [rem_succ_iff (k := 3) (e := e3) rfl]; simp only [rem3_iff]
    refine ⟨fun ⟨hr, her, hin⟩ ↦ ?_, ?_⟩
    · have he0 : e0 ∉ σ := fun h ↦ hs0 (hr.2.1 h)
      have he3 : e3 ∉ σ := fun h ↦
        her h (r3Spec_erase_of_disj1 hr he0 h (by decide) (by decide) (by decide))
      refine Or.inr ⟨hr, he0, he3, ?_⟩
      by_contra hcov; rw [not_or] at hcov
      exact hin he3 (r3Spec_insert_of_disj1 hr he0 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        ((insert_mkEdge_mem_M7_iff hr.1 (by decide) he3).mpr hcov))
    · rintro (rfl | ⟨hr, he0, he3, hcov⟩)
      · exact (hs0 rfl).elim
      · refine ⟨hr, fun h ↦ (he3 h).elim, fun _ hr' ↦ ?_⟩
        have hnot := (insert_mkEdge_mem_M7_iff hr.1 (by decide) he3).mp hr'.1
        exact hcov.elim hnot.1 hnot.2

private lemma rem5_iff (σ : Finset K7.edgeSet) :
    cascadeRemAt isMatching7 mStarSeq 5 σ = true ↔
      σ = {e0} ∨
        (r3Spec σ ∧ e0 ∉ σ ∧ e3 ∉ σ ∧ (e4 ∈ σ → ¬ covers σ v23) ∧
          (covers σ v22 ∨ (covers σ v21 ∧ covers σ v23))) := by
  by_cases hs0 : σ = {e0}
  · subst hs0; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ rem_e0_le_six (by decide)⟩
  · rw [rem_succ_iff (k := 4) (e := e4) rfl]; simp only [rem4_iff]
    refine ⟨fun ⟨hr4, her, hin⟩ ↦ ?_, ?_⟩
    · rcases hr4 with rfl | ⟨hr, he0, he3, hcov⟩
      · exact (hs0 rfl).elim
      · refine Or.inr ⟨hr, he0, he3, fun he4 hc23 ↦ her he4 (Or.inr
            ⟨r3Spec_erase_of_disj1 hr he0 he4 (by decide) (by decide) (by decide),
            fun h ↦ he0 (Finset.erase_subset _ _ h), fun h ↦ he3 (Finset.erase_subset _ _ h),
            Or.inr ((covers_erase_of_notMem σ e4 (by decide)).mpr hc23)⟩), ?_⟩
        by_cases he4 : e4 ∈ σ
        · exact Or.inl ⟨e4, he4, by decide⟩
        · by_cases hc22 : covers σ v22
          · exact Or.inl hc22
          · refine Or.inr ⟨?_, hcov.resolve_left hc22⟩
            by_contra hc21
            have hins := (insert_mkEdge_mem_M7_iff hr.1 (by decide) he4).mpr ⟨hc21, hc22⟩
            exact hin he4 (Or.inr ⟨r3Spec_insert_of_disj1 hr he0 (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) hins,
              notMem_insert_of (by decide) he0, notMem_insert_of (by decide) he3,
              Or.inl ⟨e4, Finset.mem_insert_self e4 σ, by decide⟩⟩)
    · rintro (rfl | ⟨hr, he0, he3, h23, hcov⟩)
      · exact (hs0 rfl).elim
      · refine ⟨Or.inr ⟨hr, he0, he3, hcov.elim Or.inl fun h ↦ Or.inr h.2⟩,
          fun he4 hcase ↦ ?_, fun he4 h ↦ ?_⟩
        · rcases hcase with heq | ⟨_, _, _, hc22 | hc23⟩
          · exact he0 (Finset.erase_subset _ _ (heq ▸ Finset.mem_singleton_self e0))
          · exact not_covers_erase hr.1 he4 (by decide) hc22
          · exact h23 he4 ((covers_erase_of_notMem σ e4 (by decide)).mp hc23)
        · rcases h with heq | ⟨hr', _, _, _⟩
          · exact absurd (heq ▸ Finset.mem_insert_self e4 σ) (by decide)
          · have hnot := (insert_mkEdge_mem_M7_iff hr.1 (by decide) he4).mp hr'.1
            exact hcov.elim hnot.2 fun h ↦ hnot.1 h.1

private lemma rem6_iff (σ : Finset K7.edgeSet) :
    cascadeRemAt isMatching7 mStarSeq 6 σ = true ↔ r6Spec σ := by
  by_cases hs0 : σ = {e0}
  · subst hs0; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ rem_e0_le_six (by decide)⟩
  · rw [rem_succ_iff (k := 5) (e := e5) rfl]; simp only [rem5_iff, r6Spec, hasTwo2]
    refine ⟨fun ⟨hr5, her, hin⟩ ↦ ?_, ?_⟩
    · rcases hr5 with rfl | ⟨hr, he0, he3, he4, hcov⟩
      · exact (hs0 rfl).elim
      · have he5_cov : e5 ∈ σ → ¬ covers σ v22 := fun he5 hc22 ↦ by
          have he4_not : e4 ∉ σ := notMem_share hr.1 he5 (by decide) v21 (by decide) (by decide)
          exact her he5 (Or.inr
            ⟨r3Spec_erase_of_disj1 hr he0 he5 (by decide) (by decide) (by decide),
            fun h ↦ he0 (Finset.erase_subset _ _ h), fun h ↦ he3 (Finset.erase_subset _ _ h),
            fun h ↦ (he4_not (Finset.erase_subset _ _ h)).elim,
            Or.inl ((covers_erase_of_notMem σ e5 (by decide)).mpr hc22)⟩)
        refine Or.inr ⟨hr, he0, he3, he4, he5_cov, ?_⟩
        by_cases he5 : e5 ∈ σ
        · exact Or.inr (Or.inl ⟨⟨e5, he5, by decide⟩, ⟨e5, he5, by decide⟩⟩)
        · have hc21_23 : covers σ v21 ∨ covers σ v23 := by
            by_contra hno; rw [not_or] at hno
            have hins := (insert_mkEdge_mem_M7_iff hr.1 (by decide) he5).mpr hno
            have he4_not : e4 ∉ σ := fun h ↦ hno.1 ⟨e4, h, by decide⟩
            exact hin he5 (Or.inr ⟨r3Spec_insert_of_disj1 hr he0 (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) hins,
              notMem_insert_of (by decide) he0, notMem_insert_of (by decide) he3,
              fun h ↦ (notMem_insert_of (by decide) he4_not h).elim,
              Or.inr ⟨⟨e5, Finset.mem_insert_self e5 σ, by decide⟩,
                ⟨e5, Finset.mem_insert_self e5 σ, by decide⟩⟩⟩)
          rcases hcov with h22 | ⟨h21, h23⟩
          · exact hc21_23.elim (fun h21 ↦ Or.inl ⟨h21, h22⟩)
              (fun h23 ↦ Or.inr (Or.inr ⟨h22, h23⟩))
          · exact Or.inr (Or.inl ⟨h21, h23⟩)
    · rintro (rfl | ⟨hr, he0, he3, he4, h22, htwo⟩)
      · exact (hs0 rfl).elim
      · have hcov : covers σ v22 ∨ (covers σ v21 ∧ covers σ v23) := by
          rcases htwo with ⟨_, h22⟩ | ⟨h21, h23⟩ | ⟨h22, _⟩ <;> [exact Or.inl h22;
            exact Or.inr ⟨h21, h23⟩; exact Or.inl h22]
        refine ⟨Or.inr ⟨hr, he0, he3, he4, hcov⟩, fun he5 hcase ↦ ?_, fun he5 h ↦ ?_⟩
        · rcases hcase with heq | ⟨_, _, _, _, hc22 | ⟨hc21, _⟩⟩
          · exact he0 (Finset.erase_subset _ _ (heq ▸ Finset.mem_singleton_self e0))
          · exact h22 he5 ((covers_erase_of_notMem σ e5 (by decide)).mp hc22)
          · exact not_covers_erase hr.1 he5 (by decide) hc21
        · rcases h with heq | ⟨hr', _, _, _, _⟩
          · exact absurd (heq ▸ Finset.mem_insert_self e5 σ) (by decide)
          · have hnot := (insert_mkEdge_mem_M7_iff hr.1 (by decide) he5).mp hr'.1
            rcases htwo with ⟨h21, _⟩ | ⟨h21, _⟩ | ⟨_, h23⟩ <;> [exact hnot.1 h21;
              exact hnot.1 h21; exact hnot.2 h23]

private lemma r6Spec_mem_M7 {τ : Finset K7.edgeSet} (h : r6Spec τ) : τ ∈ M7 := by
  rcases h with rfl | ⟨hr, _⟩
  · exact e12_13_mem_M7
  · exact hr.1

private lemma rem9_of_rem6 {σ : Finset K7.edgeSet}
    (h6 : cascadeRemAt isMatching7 mStarSeq 6 σ = true)
    (h7 : e6 ∉ σ ∧ cascadeRemAt isMatching7 mStarSeq 6 (insert e6 σ) = false)
    (h8 : e7 ∉ σ ∧ cascadeRemAt isMatching7 mStarSeq 7 (insert e7 σ) = false)
    (h9 : e8 ∉ σ ∧ cascadeRemAt isMatching7 mStarSeq 8 (insert e8 σ) = false) :
    mStar.IsCritical σ := by
  rw [isCritical_mStar_iff_remAt]
  have h6' : cascadeRemAt isMatching7 mStarSeq 7 σ = true := by
    rw [rem_succ_iff (k := 6) (e := e6) rfl]
    exact ⟨h6, fun h ↦ (h7.1 h).elim, fun _ ht ↦ Bool.false_ne_true (h7.2.symm.trans ht)⟩
  have h7' : cascadeRemAt isMatching7 mStarSeq 8 σ = true := by
    rw [rem_succ_iff (k := 7) (e := e7) rfl]
    exact ⟨h6', fun h ↦ (h8.1 h).elim, fun _ ht ↦ Bool.false_ne_true (h8.2.symm.trans ht)⟩
  rw [rem_succ_iff (k := 8) (e := e8) rfl]
  exact ⟨h7', fun h ↦ (h9.1 h).elim, fun _ ht ↦ Bool.false_ne_true (h9.2.symm.trans ht)⟩

private lemma rem_false_of_notMem_M7 {k : ℕ} {τ : Finset K7.edgeSet} (h : τ ∉ M7) :
    cascadeRemAt isMatching7 mStarSeq k τ = false :=
  Bool.eq_false_iff.mpr fun ht ↦ h (rem_mem_M7 ht)

private lemma rem_false_of_not_r6Spec {k : ℕ} (hk : 6 ≤ k) {τ : Finset K7.edgeSet}
    (h : ¬ r6Spec τ) : cascadeRemAt isMatching7 mStarSeq k τ = false :=
  Bool.eq_false_iff.mpr fun ht ↦ h ((rem6_iff τ).mp (rem_le hk ht))

end CascadeAnalysis

/-! ### 3. Criticality of named simplices and classification in dimensions `0` and `1` -/

section ClassificationZeroOne

private lemma not_covers_of_forall {σ : Finset K7.edgeSet} {v : Fin 7}
    (h : ∀ e ∈ σ, v ∉ e.1) : ¬ covers σ v :=
  fun ⟨e, he, hv⟩ ↦ h e he hv

private lemma r6Spec_sigma {σ : Finset K7.edgeSet} (hM : σ ∈ M7) (he0 : e0 ∉ σ)
    (he3 : e3 ∉ σ) (hc1 : e1 ∈ σ → ¬ covers σ v13) (hc2 : e2 ∈ σ → ¬ covers σ v12)
    (ht1 : hasTwo1 σ) (hc4 : e4 ∈ σ → ¬ covers σ v23) (hc5 : e5 ∈ σ → ¬ covers σ v22)
    (ht2 : hasTwo2 σ) : r6Spec σ :=
  Or.inr ⟨⟨hM, fun h ↦ (he0 h).elim, hc1, hc2, ht1⟩, he0, he3, hc4, hc5, ht2⟩

/-- `{e12_13}` is critical with respect to `mStar`. -/
theorem mStar_isCritical_e12_13 : mStar.IsCritical {e12_13} := by
  refine rem9_of_rem6 (rem_e0_le_six (by decide)) ?_ ?_ ?_
  · exact ⟨by decide, rem_false_of_notMem_M7 (isMatching7_eq_true_iff.not.mp (by decide))⟩
  · exact ⟨by decide, rem_false_of_notMem_M7 (isMatching7_eq_true_iff.not.mp (by decide))⟩
  · refine ⟨by decide, rem_false_of_not_r6Spec (by decide) ?_⟩
    rintro (heq | ⟨_, he0, _⟩)
    · exact absurd (heq ▸ Finset.mem_insert_self e8 {e0}) (by decide)
    · exact he0 (Finset.mem_insert_of_mem (Finset.mem_singleton_self e0))

/-- `sigma1` is critical with respect to `mStar`. -/
theorem mStar_isCritical_sigma1 : mStar.IsCritical sigma1 := by
  refine rem9_of_rem6 ((rem6_iff sigma1).mpr ?_) ?_ ?_ ?_
  · exact r6Spec_sigma sigma1_mem_M7 (by decide) (by decide)
      (fun _ ↦ not_covers_of_forall (by decide)) (fun h ↦ absurd h (by decide))
      (Or.inl ⟨⟨e1, by decide, by decide⟩, ⟨e1, by decide, by decide⟩⟩)
      (fun _ ↦ not_covers_of_forall (by decide)) (fun h ↦ absurd h (by decide))
      (Or.inl ⟨⟨e4, by decide, by decide⟩, ⟨e4, by decide, by decide⟩⟩)
  · refine ⟨by decide, rem_false_of_not_r6Spec (by decide) ?_⟩
    rintro (heq | ⟨hr, _⟩)
    · exact absurd (heq ▸ Finset.mem_insert_self e6 sigma1) (by decide)
    · exact hr.2.2.1 (by decide) ⟨e6, Finset.mem_insert_self e6 sigma1, by decide⟩
  · exact ⟨by decide, rem_false_of_notMem_M7 (isMatching7_eq_true_iff.not.mp (by decide))⟩
  · exact ⟨by decide, rem_false_of_notMem_M7 (isMatching7_eq_true_iff.not.mp (by decide))⟩

/-- `sigma2` is critical with respect to `mStar`. -/
theorem mStar_isCritical_sigma2 : mStar.IsCritical sigma2 := by
  refine rem9_of_rem6 ((rem6_iff sigma2).mpr ?_) ?_ ?_ ?_
  · exact r6Spec_sigma sigma2_mem_M7 (by decide) (by decide)
      (fun _ ↦ not_covers_of_forall (by decide)) (fun h ↦ absurd h (by decide))
      (Or.inl ⟨⟨e1, by decide, by decide⟩, ⟨e1, by decide, by decide⟩⟩)
      (fun h ↦ absurd h (by decide)) (fun _ ↦ not_covers_of_forall (by decide))
      (Or.inr (Or.inl ⟨⟨e5, by decide, by decide⟩, ⟨e5, by decide, by decide⟩⟩))
  · refine ⟨by decide, rem_false_of_not_r6Spec (by decide) ?_⟩
    rintro (heq | ⟨hr, _⟩)
    · exact absurd (heq ▸ Finset.mem_insert_self e6 sigma2) (by decide)
    · exact hr.2.2.1 (by decide) ⟨e6, Finset.mem_insert_self e6 sigma2, by decide⟩
  · exact ⟨by decide, rem_false_of_notMem_M7 (isMatching7_eq_true_iff.not.mp (by decide))⟩
  · exact ⟨by decide, rem_false_of_notMem_M7 (isMatching7_eq_true_iff.not.mp (by decide))⟩

/-- `sigma3` is critical with respect to `mStar`. -/
theorem mStar_isCritical_sigma3 : mStar.IsCritical sigma3 := by
  refine rem9_of_rem6 ((rem6_iff sigma3).mpr ?_) ?_ ?_ ?_
  · exact r6Spec_sigma sigma3_mem_M7 (by decide) (by decide)
      (fun h ↦ absurd h (by decide)) (fun _ ↦ not_covers_of_forall (by decide))
      (Or.inr (Or.inl ⟨⟨e2, by decide, by decide⟩, ⟨e2, by decide, by decide⟩⟩))
      (fun _ ↦ not_covers_of_forall (by decide)) (fun h ↦ absurd h (by decide))
      (Or.inl ⟨⟨e4, by decide, by decide⟩, ⟨e4, by decide, by decide⟩⟩)
  · exact ⟨by decide, rem_false_of_notMem_M7 (isMatching7_eq_true_iff.not.mp (by decide))⟩
  · refine ⟨by decide, rem_false_of_not_r6Spec (by decide) ?_⟩
    rintro (heq | ⟨hr, _⟩)
    · exact absurd (heq ▸ Finset.mem_insert_self e7 sigma3) (by decide)
    · exact hr.2.2.2.1 (by decide) ⟨e7, Finset.mem_insert_self e7 sigma3, by decide⟩
  · exact ⟨by decide, rem_false_of_notMem_M7 (isMatching7_eq_true_iff.not.mp (by decide))⟩

/-- `sigma4` is critical with respect to `mStar`. -/
theorem mStar_isCritical_sigma4 : mStar.IsCritical sigma4 := by
  refine rem9_of_rem6 ((rem6_iff sigma4).mpr ?_) ?_ ?_ ?_
  · exact r6Spec_sigma sigma4_mem_M7 (by decide) (by decide)
      (fun h ↦ absurd h (by decide)) (fun _ ↦ not_covers_of_forall (by decide))
      (Or.inr (Or.inl ⟨⟨e2, by decide, by decide⟩, ⟨e2, by decide, by decide⟩⟩))
      (fun h ↦ absurd h (by decide)) (fun _ ↦ not_covers_of_forall (by decide))
      (Or.inr (Or.inl ⟨⟨e5, by decide, by decide⟩, ⟨e5, by decide, by decide⟩⟩))
  · exact ⟨by decide, rem_false_of_notMem_M7 (isMatching7_eq_true_iff.not.mp (by decide))⟩
  · refine ⟨by decide, rem_false_of_not_r6Spec (by decide) ?_⟩
    rintro (heq | ⟨hr, _⟩)
    · exact absurd (heq ▸ Finset.mem_insert_self e7 sigma4) (by decide)
    · exact hr.2.2.2.1 (by decide) ⟨e7, Finset.mem_insert_self e7 sigma4, by decide⟩
  · exact ⟨by decide, rem_false_of_notMem_M7 (isMatching7_eq_true_iff.not.mp (by decide))⟩

private lemma mStar_isCritical_of_eta {η : Finset K7.edgeSet} (hM : η ∈ M7)
    (h0 : e0 ∉ η) (h1 : e1 ∉ η) (h2 : e2 ∉ η) (h3 : e3 ∉ η) (h4 : e4 ∉ η) (h5 : e5 ∉ η)
    (h6 : e6 ∉ η) (h7 : e7 ∉ η) (h8 : e8 ∉ η) (ht1 : hasTwo1 η) (ht2 : hasTwo2 η)
    (hc31 : covers η v31) : mStar.IsCritical η := by
  refine rem9_of_rem6 ((rem6_iff η).mpr (r6Spec_sigma hM h0 h3 (fun h ↦ absurd h h1)
    (fun h ↦ absurd h h2) ht1 (fun h ↦ absurd h h4) (fun h ↦ absurd h h5) ht2)) ?_ ?_ ?_
  · exact ⟨h6, rem_false_of_notMem_M7 fun hm ↦
      ((insert_mkEdge_mem_M7_iff hM (by decide) h6).mp hm).2 hc31⟩
  · exact ⟨h7, rem_false_of_notMem_M7 fun hm ↦
      ((insert_mkEdge_mem_M7_iff hM (by decide) h7).mp hm).2 hc31⟩
  · exact ⟨h8, rem_false_of_notMem_M7 fun hm ↦
      ((insert_mkEdge_mem_M7_iff hM (by decide) h8).mp hm).2 hc31⟩

/-- `eta1` is critical with respect to `mStar`. -/
theorem mStar_isCritical_eta1 : mStar.IsCritical eta1 :=
  mStar_isCritical_of_eta eta1_mem_M7 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (Or.inr (Or.inr ⟨⟨mkEdge v12 v22, by decide, by decide⟩,
      ⟨mkEdge v13 v23, by decide, by decide⟩⟩))
    (Or.inl ⟨⟨mkEdge v21 v31, by decide, by decide⟩,
      ⟨mkEdge v12 v22, by decide, by decide⟩⟩)
    ⟨mkEdge v21 v31, by decide, by decide⟩

/-- `eta2` is critical with respect to `mStar`. -/
theorem mStar_isCritical_eta2 : mStar.IsCritical eta2 :=
  mStar_isCritical_of_eta eta2_mem_M7 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (Or.inl ⟨⟨mkEdge v11 v22, by decide, by decide⟩,
      ⟨mkEdge v12 v21, by decide, by decide⟩⟩)
    (Or.inl ⟨⟨mkEdge v12 v21, by decide, by decide⟩,
      ⟨mkEdge v11 v22, by decide, by decide⟩⟩)
    ⟨mkEdge v23 v31, by decide, by decide⟩

/-- `eta3` is critical with respect to `mStar`. -/
theorem mStar_isCritical_eta3 : mStar.IsCritical eta3 :=
  mStar_isCritical_of_eta eta3_mem_M7 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (Or.inl ⟨⟨mkEdge v11 v22, by decide, by decide⟩,
      ⟨mkEdge v12 v23, by decide, by decide⟩⟩)
    (Or.inl ⟨⟨mkEdge v21 v31, by decide, by decide⟩,
      ⟨mkEdge v11 v22, by decide, by decide⟩⟩)
    ⟨mkEdge v21 v31, by decide, by decide⟩

/-- Exact classification of critical `0`-simplices of `mStar`: `{e12_13}` is unique. -/
theorem isCritical_mStar_iff_zero {σ : Finset K7.edgeSet} (hc : σ.card = 1) :
    mStar.IsCritical σ ↔ σ = {e12_13} := by
  refine ⟨fun hcrit ↦ ?_, fun h ↦ h ▸ mStar_isCritical_e12_13⟩
  have h6 := (rem6_iff σ).mp (rem_le (by decide : 6 ≤ 9) (isCritical_mStar_iff_remAt σ |>.mp hcrit))
  rcases h6 with rfl | ⟨⟨_, _, _, _, ht1⟩, _, _, _, _, ht2⟩
  · rfl
  · exfalso
    obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hc
    rcases e with ⟨ee, _⟩
    induction ee using Sym2.ind with
    | _ u v =>
      have hbad : ∀ x y : Fin 7,
          ¬ (((v11 = x ∨ v11 = y) ∧ (v12 = x ∨ v12 = y) ∨
              (v11 = x ∨ v11 = y) ∧ (v13 = x ∨ v13 = y) ∨
              (v12 = x ∨ v12 = y) ∧ (v13 = x ∨ v13 = y)) ∧
             ((v21 = x ∨ v21 = y) ∧ (v22 = x ∨ v22 = y) ∨
              (v21 = x ∨ v21 = y) ∧ (v23 = x ∨ v23 = y) ∨
              (v22 = x ∨ v22 = y) ∧ (v23 = x ∨ v23 = y))) := by decide
      apply hbad u v
      simp only [hasTwo1, hasTwo2, covers, Finset.mem_singleton, exists_eq_left, Sym2.mem_iff]
        at ht1 ht2
      exact ⟨ht1, ht2⟩

/-- The set of critical `0`-simplices of `mStar` is `{{e12_13}}`. -/
theorem criticalSimplices_mStar_zero : mStar.criticalSimplices 0 = {{e12_13}} := by
  ext σ
  simp only [DiscreteVectorField.mem_criticalSimplices_iff, Finset.mem_singleton]
  exact ⟨fun ⟨hc, hcrit⟩ ↦ (isCritical_mStar_iff_zero hc).mp hcrit,
    fun h ↦ h ▸ ⟨Finset.card_singleton e12_13, mStar_isCritical_e12_13⟩⟩

/-- `mStar` has exactly `1` critical `0`-simplex. -/
theorem criticalCount_mStar_zero : mStar.criticalCount 0 = 1 := by
  rw [DiscreteVectorField.criticalCount_def, criticalSimplices_mStar_zero, Finset.card_singleton]

private def verts (σ : Finset K7.edgeSet) : Finset (Fin 7) :=
  σ.biUnion fun e ↦ e.1.toFinset

private lemma mem_verts_iff {σ : Finset K7.edgeSet} {v : Fin 7} :
    v ∈ verts σ ↔ covers σ v := by
  simp [verts, covers, Sym2.mem_toFinset]

private lemma card_toFinset_edge_le_two (e : K7.edgeSet) : e.1.toFinset.card ≤ 2 := by
  rcases e with ⟨ee, _⟩
  induction ee using Sym2.ind with
  | _ u v =>
    have hsub : (s(u, v) : Sym2 (Fin 7)).toFinset ⊆ {u, v} := fun x hx ↦ by
      simpa [Sym2.mem_toFinset] using hx
    exact (Finset.card_le_card hsub).trans Finset.card_le_two

private lemma card_verts_le_four {a b : K7.edgeSet} : (verts {a, b}).card ≤ 4 := by
  have hsub : verts {a, b} ⊆ a.1.toFinset ∪ b.1.toFinset := fun v hv ↦ by
    simp only [verts, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_union, Sym2.mem_toFinset] at hv ⊢
    rcases hv with ⟨e, rfl | rfl, hve⟩ <;> [exact Or.inl hve; exact Or.inr hve]
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by
    have := card_toFinset_edge_le_two a; have := card_toFinset_edge_le_two b; omega))

private lemma two_le_inter_of_covers {σ : Finset K7.edgeSet} {x y z : Fin 7}
    (S : Finset (Fin 7)) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : (covers σ x ∧ covers σ y) ∨ (covers σ x ∧ covers σ z) ∨ (covers σ y ∧ covers σ z)) :
    2 ≤ (verts σ ∩ S).card := by
  have sub2 : ∀ p q, p ∈ S → q ∈ S → p ≠ q → covers σ p → covers σ q →
      2 ≤ (verts σ ∩ S).card := fun p q hpS hqS hpq hp hq ↦ by
    have hsub : ({p, q} : Finset (Fin 7)) ⊆ verts σ ∩ S := fun w hw ↦ by
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact Finset.mem_inter.mpr ⟨mem_verts_iff.mpr hp, hpS⟩
      · rw [Finset.mem_singleton.mp hw']
        exact Finset.mem_inter.mpr ⟨mem_verts_iff.mpr hq, hqS⟩
    exact (Finset.card_pair hpq ▸ Finset.card_le_card hsub)
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact sub2 x y hx hy hxy h1 h2
  · exact sub2 x z hx hz hxz h1 h2
  · exact sub2 y z hy hz hyz h1 h2

private lemma pair_verts_structure {a b : K7.edgeSet} (ht1 : hasTwo1 {a, b})
    (ht2 : hasTwo2 {a, b}) :
    (verts {a, b} ∩ ({v11, v12, v13} : Finset (Fin 7))).card = 2 ∧
    (verts {a, b} ∩ ({v21, v22, v23} : Finset (Fin 7))).card = 2 ∧
    ¬ covers {a, b} v31 := by
  have hA := two_le_inter_of_covers {v11, v12, v13} (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ht1
  have hB := two_le_inter_of_covers {v21, v22, v23} (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ht2
  have hdisjAB : ∀ x : Fin 7,
      ¬ (x ∈ ({v11, v12, v13} : Finset (Fin 7)) ∧ x ∈ ({v21, v22, v23} : Finset (Fin 7))) :=
    by decide
  have hdisj : Disjoint (verts {a, b} ∩ ({v11, v12, v13} : Finset (Fin 7)))
      (verts {a, b} ∩ ({v21, v22, v23} : Finset (Fin 7))) :=
    Finset.disjoint_left.mpr fun x hxA hxB ↦
      hdisjAB x ⟨(Finset.mem_inter.mp hxA).2, (Finset.mem_inter.mp hxB).2⟩
  have hsub : (verts {a, b} ∩ ({v11, v12, v13} : Finset (Fin 7))) ∪
      (verts {a, b} ∩ ({v21, v22, v23} : Finset (Fin 7))) ⊆ verts {a, b} :=
    Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
  have hsum : (verts {a, b} ∩ ({v11, v12, v13} : Finset (Fin 7))).card +
      (verts {a, b} ∩ ({v21, v22, v23} : Finset (Fin 7))).card ≤ (verts {a, b}).card := by
    rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_card hsub
  have hV4 : (verts {a, b}).card ≤ 4 := card_verts_le_four
  have hVA2 : (verts {a, b} ∩ ({v11, v12, v13} : Finset (Fin 7))).card = 2 := by omega
  have hVB2 : (verts {a, b} ∩ ({v21, v22, v23} : Finset (Fin 7))).card = 2 := by omega
  have heq : (verts {a, b} ∩ ({v11, v12, v13} : Finset (Fin 7))) ∪
      (verts {a, b} ∩ ({v21, v22, v23} : Finset (Fin 7))) = verts {a, b} :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_union_of_disjoint hdisj]; omega)
  refine ⟨hVA2, hVB2, fun hc31 ↦ ?_⟩
  have h31V : v31 ∈ verts {a, b} := mem_verts_iff.mpr hc31
  rw [← heq, Finset.mem_union] at h31V
  rcases h31V with h | h <;> exact absurd (Finset.mem_inter.mp h).2 (by decide)

private lemma edge_subset_B_cases {c : K7.edgeSet}
    (hc : c.1.toFinset ⊆ ({v21, v22, v23} : Finset (Fin 7))) :
    c = e3 ∨ c = e4 ∨ c = e5 := by
  rcases c with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hu : u = v21 ∨ u = v22 ∨ u = v23 := by
      simpa using hc (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v))
    have hv : v = v21 ∨ v = v22 ∨ v = v23 := by
      simpa using hc (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right u v))
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact (he rfl).elim
    · exact Or.inr (Or.inl (Subtype.ext rfl))
    · exact Or.inr (Or.inr (Subtype.ext rfl))
    · exact Or.inr (Or.inl (Subtype.ext Sym2.eq_swap))
    · exact (he rfl).elim
    · exact Or.inl (Subtype.ext rfl)
    · exact Or.inr (Or.inr (Subtype.ext Sym2.eq_swap))
    · exact Or.inl (Subtype.ext Sym2.eq_swap)
    · exact (he rfl).elim

private lemma r6Spec_insert_v31 {σ : Finset K7.edgeSet} {x : K7.edgeSet}
    (hr : r3Spec σ) (he0 : e0 ∉ σ) (he3 : e3 ∉ σ)
    (he4 : e4 ∈ σ → ¬ covers σ v23) (he5 : e5 ∈ σ → ¬ covers σ v22) (ht2 : hasTwo2 σ)
    (hx0 : x ≠ e0) (hx1 : x ≠ e1) (hx2 : x ≠ e2) (hx3 : x ≠ e3)
    (hx4 : x ≠ e4) (hx5 : x ≠ e5) (hx22 : v22 ∉ x.1) (hx23 : v23 ∉ x.1)
    (hm : insert x σ ∈ M7)
    (hc1 : e1 ∈ σ → ¬ covers (insert x σ) v13)
    (hc2 : e2 ∈ σ → ¬ covers (insert x σ) v12) : r6Spec (insert x σ) := by
  have hcov_ins : ∀ {v}, covers σ v → covers (insert x σ) v :=
    fun ⟨y, hy, hv⟩ ↦ ⟨y, Finset.mem_insert_of_mem hy, hv⟩
  have ht1' : hasTwo1 (insert x σ) := by
    rcases hr.2.2.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hcov_ins h1, hcov_ins h2⟩
    · exact Or.inr (Or.inl ⟨hcov_ins h1, hcov_ins h2⟩)
    · exact Or.inr (Or.inr ⟨hcov_ins h1, hcov_ins h2⟩)
  refine Or.inr ⟨⟨hm, fun h ↦ (notMem_insert_of hx0.symm he0 h).elim,
      fun h ↦ hc1 ((Finset.mem_insert.mp h).resolve_left hx1.symm),
      fun h ↦ hc2 ((Finset.mem_insert.mp h).resolve_left hx2.symm), ht1'⟩,
    notMem_insert_of hx0.symm he0, notMem_insert_of hx3.symm he3, fun h ⟨e, he, hv⟩ ↦ ?_,
    fun h ⟨e, he, hv⟩ ↦ ?_, ?_⟩
  · have h4σ : e4 ∈ σ := (Finset.mem_insert.mp h).resolve_left hx4.symm
    rcases Finset.mem_insert.mp he with rfl | heσ
    · exact hx23 hv
    · exact he4 h4σ ⟨e, heσ, hv⟩
  · have h5σ : e5 ∈ σ := (Finset.mem_insert.mp h).resolve_left hx5.symm
    rcases Finset.mem_insert.mp he with rfl | heσ
    · exact hx22 hv
    · exact he5 h5σ ⟨e, heσ, hv⟩
  · rcases ht2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hcov_ins h1, hcov_ins h2⟩
    · exact Or.inr (Or.inl ⟨hcov_ins h1, hcov_ins h2⟩)
    · exact Or.inr (Or.inr ⟨hcov_ins h1, hcov_ins h2⟩)

private lemma exists_mem_e1_or_e2 {σ : Finset K7.edgeSet} (hc : σ.card = 2)
    (hcrit : mStar.IsCritical σ) :
    (e1 ∈ σ ∨ e2 ∈ σ) ∧ e3 ∉ σ ∧ hasTwo1 σ ∧ hasTwo2 σ := by
  have h9 := (isCritical_mStar_iff_remAt σ).mp hcrit
  have h8 := rem_le (by decide : 8 ≤ 9) h9
  have h7 := rem_le (by decide : 7 ≤ 9) h9
  have h6 := (rem6_iff σ).mp (rem_le (by decide : 6 ≤ 9) h9)
  have hs0 : σ ≠ {e0} := fun h ↦ by rw [h, Finset.card_singleton] at hc; omega
  rcases h6 with rfl | ⟨hr, he0, he3, he4, he5, ht2⟩
  · exact (hs0 rfl).elim
  obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp hc
  obtain ⟨hVA2, _, hn31⟩ := pair_verts_structure hr.2.2.2.2 ht2
  have hn11_12_13 : ¬ covers {a, b} v11 ∨ ¬ covers {a, b} v12 ∨ ¬ covers {a, b} v13 := by
    by_contra h; simp only [not_or, not_not, ← mem_verts_iff] at h
    have hsub : ({v11, v12, v13} : Finset (Fin 7)) ⊆ verts {a, b} ∩ {v11, v12, v13} :=
      fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by tauto, by decide⟩
    have hle := Finset.card_le_card hsub; rw [hVA2] at hle; exact absurd hle (by decide)
  have hstep7 : ∀ {x : K7.edgeSet} (hm : insert x {a, b} ∈ M7) (hx6 : x ≠ e6)
      (hc13 : covers {a, b} v13) (hr6 : r6Spec (insert x {a, b})),
      cascadeRemAt isMatching7 mStarSeq 7 (insert x {a, b}) = true := by
    intro x hm hx6 ⟨ec, hec, hvc⟩ hr6
    rw [rem_succ_iff (k := 6) (e := e6) rfl]; simp only [rem6_iff]
    refine ⟨hr6, fun h ↦ ?_, fun he6 hm' ↦ ((insert_mkEdge_mem_M7_iff hm (by decide) he6).mp
        (r6Spec_mem_M7 hm')).1 ⟨ec, Finset.mem_insert_of_mem hec, hvc⟩⟩
    exact (notMem_insert_of hx6.symm (fun h' ↦ hn31 ⟨e6, h', by decide⟩) h).elim
  refine ⟨?_, he3, hr.2.2.2.2, ht2⟩
  rcases hn11_12_13 with hn11 | hn12 | hn13
  · exfalso
    have hc12 : covers {a, b} v12 := by
      rcases hr.2.2.2.2 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact (hn11 h1).elim;
        exact (hn11 h1).elim; exact h1]
    have hc13 : covers {a, b} v13 := by
      rcases hr.2.2.2.2 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact (hn11 h1).elim;
        exact (hn11 h1).elim; exact h2]
    have he8 : e8 ∉ ({a, b} : Finset K7.edgeSet) := fun h ↦ hn31 ⟨e8, h, by decide⟩
    have hins8 := (insert_mkEdge_mem_M7_iff hr.1 (by decide) he8).mpr ⟨hn11, hn31⟩
    have hr6_8 : r6Spec (insert e8 {a, b}) := r6Spec_insert_v31 hr he0 he3 he4 he5 ht2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hins8 (fun h1 ↦ (hn11 ⟨e1, h1, by decide⟩).elim)
      (fun h2 ↦ (hn11 ⟨e2, h2, by decide⟩).elim)
    have hr7_8 := hstep7 hins8 (by decide) hc13 hr6_8
    obtain ⟨ec12, hec12, hvc12⟩ := hc12
    have hr8_8 : cascadeRemAt isMatching7 mStarSeq 8 (insert e8 {a, b}) = true := by
      rw [rem_succ_iff (k := 7) (e := e7) rfl]
      exact ⟨hr7_8,
        fun h ↦ (notMem_insert_of (by decide) (fun h' ↦ hn31 ⟨e7, h', by decide⟩) h).elim,
        fun he7 hm ↦ ((insert_mkEdge_mem_M7_iff hins8 (by decide) he7).mp
          (rem_mem_M7 hm)).1 ⟨ec12, Finset.mem_insert_of_mem hec12, hvc12⟩⟩
    rw [rem_succ_iff (k := 8) (e := e8) rfl] at h9; exact h9.2.2 he8 hr8_8
  · refine Or.inr ?_; by_contra he2
    have hc13 : covers {a, b} v13 := by
      rcases hr.2.2.2.2 with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h2, _⟩ <;> [exact (hn12 h2).elim;
        exact h2; exact (hn12 h2).elim]
    have he7 : e7 ∉ ({a, b} : Finset K7.edgeSet) := fun h ↦ hn31 ⟨e7, h, by decide⟩
    have hins7 := (insert_mkEdge_mem_M7_iff hr.1 (by decide) he7).mpr ⟨hn12, hn31⟩
    have hr6_7 : r6Spec (insert e7 {a, b}) := r6Spec_insert_v31 hr he0 he3 he4 he5 ht2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hins7 (fun h1 ↦ (hn12 ⟨e1, h1, by decide⟩).elim) (fun h2 ↦ (he2 h2).elim)
    rw [rem_succ_iff (k := 7) (e := e7) rfl] at h8
    exact h8.2.2 he7 (hstep7 hins7 (by decide) hc13 hr6_7)
  · refine Or.inl ?_; by_contra he1
    have he6 : e6 ∉ ({a, b} : Finset K7.edgeSet) := fun h ↦ hn31 ⟨e6, h, by decide⟩
    have hins6 := (insert_mkEdge_mem_M7_iff hr.1 (by decide) he6).mpr ⟨hn13, hn31⟩
    have hr6_6 : r6Spec (insert e6 {a, b}) := r6Spec_insert_v31 hr he0 he3 he4 he5 ht2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hins6 (fun h1 ↦ (he1 h1).elim) (fun h2 ↦ (hn13 ⟨e2, h2, by decide⟩).elim)
    rw [rem_succ_iff (k := 6) (e := e6) rfl] at h7; simp only [rem6_iff] at h7
    exact h7.2.2 he6 hr6_6

/-- Exact classification of critical `1`-simplices of `mStar`: `sigma1`, `sigma2`, `sigma3`,
and `sigma4`. -/
theorem isCritical_mStar_iff_one {σ : Finset K7.edgeSet} (hc : σ.card = 2) :
    mStar.IsCritical σ ↔ σ = sigma1 ∨ σ = sigma2 ∨ σ = sigma3 ∨ σ = sigma4 := by
  constructor
  · intro hcrit
    obtain ⟨h12, he3, ht1, ht2⟩ := exists_mem_e1_or_e2 hc hcrit
    obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp hc
    have hVB2 := (pair_verts_structure ht1 ht2).2.1
    have hc_cases : ∀ (e : K7.edgeSet), e ∈ ({a, b} : Finset K7.edgeSet) →
        Disjoint e.1.toFinset ({v21, v22, v23} : Finset (Fin 7)) →
        ∃ c : K7.edgeSet, ({a, b} : Finset K7.edgeSet) = {e, c} ∧ (c = e4 ∨ c = e5) := by
      intro e he hdisj
      have hex : ∃ c : K7.edgeSet, ({a, b} : Finset K7.edgeSet) = {e, c} := by
        rcases Finset.mem_insert.mp he with rfl | hb
        · exact ⟨b, rfl⟩
        · rw [Finset.mem_singleton] at hb; subst hb; exact ⟨a, Finset.pair_comm _ _⟩
      obtain ⟨c, heq⟩ := hex
      rw [heq] at hVB2 he3
      have hsub : verts {e, c} ∩ ({v21, v22, v23} : Finset (Fin 7)) ⊆
          c.1.toFinset ∩ {v21, v22, v23} := fun x hx ↦ by
        obtain ⟨hxV, hxB⟩ := Finset.mem_inter.mp hx
        simp only [verts, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
          Sym2.mem_toFinset] at hxV
        rcases hxV with ⟨y, hy | hy, hxy⟩
        · exact (Finset.disjoint_left.mp hdisj (Sym2.mem_toFinset.mpr (hy ▸ hxy)) hxB).elim
        · exact Finset.mem_inter.mpr ⟨Sym2.mem_toFinset.mpr (hy ▸ hxy), hxB⟩
      have h2le : 2 ≤ (c.1.toFinset ∩ ({v21, v22, v23} : Finset (Fin 7))).card :=
        hVB2 ▸ Finset.card_le_card hsub
      have hc2 : c.1.toFinset.card ≤ 2 := card_toFinset_edge_le_two c
      have hinter_eq : c.1.toFinset ∩ ({v21, v22, v23} : Finset (Fin 7)) = c.1.toFinset :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have hcB : c.1.toFinset ⊆ {v21, v22, v23} := by
        rw [← hinter_eq]; exact Finset.inter_subset_right
      rcases edge_subset_B_cases hcB with rfl | rfl | rfl
      · exact (he3 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).elim
      · exact ⟨e4, heq, Or.inl rfl⟩
      · exact ⟨e5, heq, Or.inr rfl⟩
    rcases h12 with he1 | he2
    · obtain ⟨c, heq, rfl | rfl⟩ := hc_cases e1 he1 (by decide)
      · exact Or.inl heq
      · exact Or.inr (Or.inl heq)
    · obtain ⟨c, heq, rfl | rfl⟩ := hc_cases e2 he2 (by decide)
      · exact Or.inr (Or.inr (Or.inl (heq.trans (Finset.pair_comm e2 e4))))
      · exact Or.inr (Or.inr (Or.inr heq))
  · rintro (rfl | rfl | rfl | rfl)
    · exact mStar_isCritical_sigma1
    · exact mStar_isCritical_sigma2
    · exact mStar_isCritical_sigma3
    · exact mStar_isCritical_sigma4

/-- The set of critical `1`-simplices of `mStar` is `{sigma1, sigma2, sigma3, sigma4}`. -/
theorem criticalSimplices_mStar_one :
    mStar.criticalSimplices 1 = {sigma1, sigma2, sigma3, sigma4} := by
  ext σ
  simp only [DiscreteVectorField.mem_criticalSimplices_iff, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun ⟨hc, hcrit⟩ ↦ (isCritical_mStar_iff_one hc).mp hcrit, fun h ↦ ?_⟩
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨sigma1_card, mStar_isCritical_sigma1⟩
  · exact ⟨sigma2_card, mStar_isCritical_sigma2⟩
  · exact ⟨sigma3_card, mStar_isCritical_sigma3⟩
  · exact ⟨sigma4_card, mStar_isCritical_sigma4⟩

/-- `mStar` has exactly `4` critical `1`-simplices. -/
theorem criticalCount_mStar_one : mStar.criticalCount 1 = 4 := by
  rw [DiscreteVectorField.criticalCount_def, criticalSimplices_mStar_one]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [sigma3_ne_sigma4]
  · simp [sigma2_ne_sigma3, sigma2_ne_sigma4]
  · simp [sigma1_ne_sigma2, sigma1_ne_sigma3, sigma1_ne_sigma4]

end ClassificationZeroOne

/-! ### 4. Vanishing in dimension `≥ 3`, Euler characteristic, and `c_2(mStar) = 24` -/

section EulerAndTwoSimplices

/-- Every simplex of `M7` has cardinality at most `3`. -/
theorem card_le_three_of_mem_M7 {σ : Finset K7.edgeSet} (hσ : σ ∈ M7) : σ.card ≤ 3 := by
  have h := SimpleGraph.card_le_div_two_of_mem_matchingComplex hσ
  simpa using h

/-- `mStar` has no critical `p`-simplices for `p ≥ 3`. -/
theorem criticalSimplices_mStar_ge_three {p : ℕ} (hp : 3 ≤ p) :
    mStar.criticalSimplices p = ∅ := by
  ext σ
  simp only [DiscreteVectorField.mem_criticalSimplices_iff, Finset.notMem_empty, iff_false]
  rintro ⟨hcard, hcrit⟩
  have hle := card_le_three_of_mem_M7 hcrit.mem
  omega

/-- `mStar` has `0` critical `p`-simplices for all `p ≥ 3`. -/
theorem criticalCount_mStar_ge_three {p : ℕ} (hp : 3 ≤ p) : mStar.criticalCount p = 0 := by
  rw [DiscreteVectorField.criticalCount_def, criticalSimplices_mStar_ge_three hp, Finset.card_empty]

/-- `M7` has `21` `0`-simplices (edges of `K7`). -/
theorem faceCount_M7_zero : M7.faceCount 0 = 21 := by
  rw [SimpleGraph.faceCount_zero_matchingComplex_top, Fintype.card_fin]
  decide

/-- `M7` has `105` `1`-simplices (`2`-edge matchings of `K7`). -/
theorem faceCount_M7_one : M7.faceCount 1 = 105 := by
  rw [SimpleGraph.faceCount_one_matchingComplex_top, Fintype.card_fin]
  decide

/-- `M7` has `105` `2`-simplices (`3`-edge matchings of `K7`). -/
theorem faceCount_M7_two : M7.faceCount 2 = 105 := by
  rw [SimpleGraph.faceCount_matchingComplex_top, Fintype.card_fin]
  decide

/-- The Euler characteristic of `M7` is `21`. -/
theorem eulerChar_M7 : M7.eulerChar = 21 := by
  rw [SimpleGraph.eulerChar_matchingComplex, Fintype.card_fin, show 7 / 2 = 3 by decide]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [← SimpleGraph.faceCount_matchingComplex]
  rw [faceCount_M7_zero, faceCount_M7_one, faceCount_M7_two]
  norm_num

/-- `mStar` has exactly `24` critical `2`-simplices. -/
theorem criticalCount_mStar_two : mStar.criticalCount 2 = 24 := by
  have h := DiscreteVectorField.eulerChar_eq_altSum_criticalCount mStar (d := 3)
    (fun _ hσ ↦ card_le_three_of_mem_M7 hσ)
  rw [eulerChar_M7, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    criticalCount_mStar_zero, criticalCount_mStar_one] at h
  omega

/-- `eta1` belongs to `mStar.criticalSimplices 2`. -/
theorem eta1_mem_criticalSimplices_mStar_two : eta1 ∈ mStar.criticalSimplices 2 :=
  DiscreteVectorField.mem_criticalSimplices_iff.mpr ⟨eta1_card, mStar_isCritical_eta1⟩

/-- `eta2` belongs to `mStar.criticalSimplices 2`. -/
theorem eta2_mem_criticalSimplices_mStar_two : eta2 ∈ mStar.criticalSimplices 2 :=
  DiscreteVectorField.mem_criticalSimplices_iff.mpr ⟨eta2_card, mStar_isCritical_eta2⟩

/-- `eta3` belongs to `mStar.criticalSimplices 2`. -/
theorem eta3_mem_criticalSimplices_mStar_two : eta3 ∈ mStar.criticalSimplices 2 :=
  DiscreteVectorField.mem_criticalSimplices_iff.mpr ⟨eta3_card, mStar_isCritical_eta3⟩

end EulerAndTwoSimplices

end

end Papers.arxiv_2505_01477
