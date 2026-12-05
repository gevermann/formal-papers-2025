module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shankhadeep Mondal, Deguang Han, R. N.
   Mohapatra, "Optimal K dual frames and pairs in the presence of erasures", arXiv:2508.01964
   (v1), https://arxiv.org/abs/2508.01964. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_01964.OptimalityDefs

/-!
# Fixed-Frame `1`-Erasure Operator-Norm Optimal `K`-Duals

Sufficient, cardinal, uniqueness, and non-optimality criteria for `1`-erasure operator-norm
optimal `K`-duals of a fixed Parseval `K`-frame on a finite-dimensional Hilbert space, together
with commuting unitary invariance, for Mondal, Han, and Mohapatra (`arXiv:2508.01964v1`,
Subsection 4.1 and duplicate Corollary at l. 927).

## Main declarations

* Proposition 4.1 (`prop4point1`): `isOpNormOptimalDualOne_canonicalKDual_of_disjoint`.
* Theorem 4.2 (`theorem4point3op`): `uncountable_isOpNormOptimalDualOne_of_disjoint`,
  `isOpNormOptimalDualOne_and_uncountable_of_disjoint`.
* Repaired Remark 4.3 (ll. 507–509): `eq_canonicalKDual_of_isDual_of_linearIndependent`,
  `unique_isOpNormOptimalDualOne_of_linearIndependent`,
  `unique_isOpNormOptimalDualOne_of_card_eq_finrank_of_range_eq_top`.
* Lemma 4.4 (`lem3point6`): `exists_inner_eq_of_linearIndependent`,
  `exists_inner_eq_const_of_linearIndependent`.
* Theorem 4.5 (ll. 526–532) & Corollaries 4.6 / 4.16 (ll. 576–578, 927–929):
  `unique_isOpNormOptimalDualOne_canonicalKDual_iff`,
  `unique_isOpNormOptimalDualOne_of_norm_mul_norm_const`.
* Proposition 4.7 (ll. 583–585): `not_isOpNormOptimalDualOne_canonicalKDual_of_sum_smul_eq_zero`.
* Remark 4.8 (`thm4point3`, ll. 643–645): `isOpNormOptimalDualOne_comp_unitary_iff`.
* Joint-hypothesis witnesses on `EuclideanSpace ℝ (Fin 2)`: `opNormUncountable_witness`,
  `opNormUniqueCardEqFinrank_witness`, `opNormNotOptimalDep_witness`,
  `opNormUniqueDisjoint_witness`.

## Source correspondence and formalization notes

Corresponds to `arxiv_new_Optimal_dual_k-frame_for_erasures___2_.tex`
(`arXiv:2508.01964v1`), Subsection 4.1 (ll. 453–646) and duplicate Corollary 4.16 at ll. 927–929.
At Remark 4.3 (ll. 507–509), `N = n` alone does not make `K^\dag F` the unique `K`-dual or
`1`-erasure operator-norm optimal when `K.range ≠ ⊤` (`F` linearly dependent); here we prove
uniqueness under `LinearIndependent 𝕜 F` and specialize to `N = n` with `K.range = ⊤` (see
`Papers/arxiv_2508_01964/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2508_01964/Errata.lean`).
-/

public section
noncomputable section

namespace Papers.arxiv_2508_01964

open Module (finrank)
open scoped InnerProductSpace InnerProduct ComplexConjugate

/-! ### Prescribing Inner Products on a Linearly Independent Family -/

section LinearIndependentInner

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [FiniteDimensional 𝕜 E]

/-- For any linearly independent family `v : κ → E` and scalar family `α : κ → 𝕜` in a
finite-dimensional inner product space, there exists `h : E` with `⟪h, v i⟫_𝕜 = α i` for all
`i`. -/
theorem exists_inner_eq_of_linearIndependent {κ : Type*} {v : κ → E} (hv : LinearIndependent 𝕜 v)
    (α : κ → 𝕜) : ∃ h : E, ∀ i : κ, ⟪h, v i⟫_𝕜 = α i := by
  let S : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range v)
  let b : Module.Basis κ 𝕜 S := Module.Basis.span hv
  obtain ⟨T, hST⟩ := S.exists_isCompl
  let f : E →ₗ[𝕜] 𝕜 :=
    ((b.constr 𝕜 α).coprod (0 : T →ₗ[𝕜] 𝕜)).comp (S.prodEquivOfIsCompl T hST).symm.toLinearMap
  refine ⟨(InnerProductSpace.toDual 𝕜 E).symm f.toContinuousLinearMap, fun i ↦ ?_⟩
  have hv_eq : v i = (b i : E) := (congrArg Subtype.val (Module.Basis.span_apply hv i)).symm
  have hbi : (S.prodEquivOfIsCompl T hST).symm (b i : E) = (b i, 0) :=
    (S.prodEquivOfIsCompl T hST).injective (by simp)
  rw [InnerProductSpace.toDual_symm_apply, LinearMap.coe_toContinuousLinearMap', hv_eq,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hbi, LinearMap.coprod_apply, map_zero,
    add_zero, Module.Basis.constr_basis]

/-- For a linearly independent family `v : κ → E` and scalar `α : 𝕜` in a finite-dimensional
inner product space, there exists `h : E` with `⟪v i, h⟫_𝕜 = α` and `⟪h, v i⟫_𝕜 = star α` for
every `i`. -/
theorem exists_inner_eq_const_of_linearIndependent {κ : Type*} {v : κ → E}
    (hv : LinearIndependent 𝕜 v) (α : 𝕜) :
    ∃ h : E, (∀ i : κ, ⟪v i, h⟫_𝕜 = α) ∧ ∀ i : κ, ⟪h, v i⟫_𝕜 = star α := by
  obtain ⟨h, hh⟩ := exists_inner_eq_of_linearIndependent hv (fun _ : κ ↦ star α)
  exact ⟨h, fun i ↦ by rw [← inner_conj_symm, hh i, starRingEnd_apply, star_star], hh⟩

end LinearIndependentInner

/-! ### Perturbation and Minimal-Support Helpers -/

section PerturbationHelpers

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

private lemma exists_pos_perturbation_lt_on_finset (F g₀ U : ι → E) {L : ℝ} {s : Finset ι}
    (hs : ∀ i ∈ s, ‖F i‖ * ‖g₀ i‖ < L) :
    ∃ δ > 0, ∀ t : ℝ, |t| ≤ δ → ∀ i ∈ s, ‖F i‖ * ‖g₀ i + (t : 𝕜) • U i‖ < L := by
  by_cases hne : s.Nonempty
  · let step : ι → ℝ := fun i ↦ (L - ‖F i‖ * ‖g₀ i‖) / (‖F i‖ * ‖U i‖ + 1)
    have hstep_pos : ∀ i ∈ s, 0 < step i := fun i hi ↦
      div_pos (sub_pos.mpr (hs i hi)) (by positivity)
    refine ⟨s.inf' hne step, (Finset.lt_inf'_iff hne).mpr hstep_pos, fun t ht i hi ↦ ?_⟩
    have hmul : |t| * (‖F i‖ * ‖U i‖ + 1) ≤ L - ‖F i‖ * ‖g₀ i‖ :=
      (le_div_iff₀ (by positivity)).mp (ht.trans (Finset.inf'_le step hi))
    have htri : ‖F i‖ * ‖g₀ i + (t : 𝕜) • U i‖ ≤ ‖F i‖ * ‖g₀ i‖ + |t| * (‖F i‖ * ‖U i‖) := by
      calc ‖F i‖ * ‖g₀ i + (t : 𝕜) • U i‖
          ≤ ‖F i‖ * (‖g₀ i‖ + ‖(t : 𝕜) • U i‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
        _ = ‖F i‖ * ‖g₀ i‖ + |t| * (‖F i‖ * ‖U i‖) := by rw [norm_smul, RCLike.norm_ofReal]; ring
    by_cases ht0 : t = 0
    · subst ht0; simpa using hs i hi
    · linarith [abs_pos.mpr ht0]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
    exact ⟨1, zero_lt_one, fun _ _ _ hi ↦ False.elim (Finset.notMem_empty _ hi)⟩

private lemma sum_inner_smul_conj_smul (s : Finset ι) (F : ι → E) (c : ι → 𝕜) (v x : E) :
    (∑ i ∈ s, ⟪F i, x⟫_𝕜 • (star (c i) • v)) = ⟪∑ i ∈ s, c i • F i, x⟫_𝕜 • v := by
  rw [sum_inner, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, inner_smul_left, mul_comm]; rfl

private lemma span_image_finset_eq_span_range (F : ι → E) (s : Finset ι) :
    Submodule.span 𝕜 (F '' (s : Set ι)) = Submodule.span 𝕜 (Set.range fun i : s ↦ F i.1) := by
  congr 1; ext y
  simp only [Set.mem_image, Finset.mem_coe, Set.mem_range, Subtype.exists]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, hxy⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, hxy⟩⟩

private lemma exists_minimal_support_in_finset (F : ι → E) {I₁ : Finset ι} {w : E}
    (hw₁ : w ∈ Submodule.span 𝕜 (F '' (I₁ : Set ι))) (hw0 : w ≠ 0) :
    ∃ I₁' : Finset ι, I₁' ⊆ I₁ ∧ I₁'.Nonempty ∧
      LinearIndependent 𝕜 (fun i : I₁' ↦ F i.1) ∧
      ∃ c : ι → 𝕜, (∀ i ∈ I₁', c i ≠ 0) ∧ ∑ i ∈ I₁', c i • F i = w := by
  classical
  have hEx : ∃ n, ∃ s : Finset ι, s.card = n ∧ s ⊆ I₁ ∧ w ∈ Submodule.span 𝕜 (F '' (s : Set ι)) :=
    ⟨I₁.card, I₁, rfl, Finset.Subset.refl _, hw₁⟩
  obtain ⟨I₁', hcard, hsub, hw_mem⟩ := Nat.find_spec hEx
  have hmin : ∀ s : Finset ι, s ⊆ I₁ → w ∈ Submodule.span 𝕜 (F '' (s : Set ι)) →
      I₁'.card ≤ s.card := fun s hs hws ↦ hcard ▸ Nat.find_min' hEx ⟨s, rfl, hs, hws⟩
  have hne : I₁'.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.coe_empty, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hw_mem
    exact hw0 hw_mem
  rw [span_image_finset_eq_span_range, Submodule.mem_span_range_iff_exists_fun 𝕜] at hw_mem
  obtain ⟨c₀, hc₀⟩ := hw_mem
  have hcoeff_ne : ∀ c' : I₁' → 𝕜, ∑ j : I₁', c' j • F j.1 = w → ∀ j : I₁', c' j ≠ 0 := by
    intro c' hc' j hcj
    have hs'_sub : I₁'.erase j.1 ⊆ I₁ := (Finset.erase_subset j.1 I₁').trans hsub
    have hws' : w ∈ Submodule.span 𝕜 (F '' ((I₁'.erase j.1) : Set ι)) := by
      rw [← hc', ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hcj, zero_smul, zero_add]
      refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨i.1, Finset.mem_erase.mpr
        ⟨fun hval ↦ (Finset.ne_of_mem_erase hi) (Subtype.ext hval), i.2⟩, rfl⟩
    exact (Finset.card_erase_lt_of_mem j.2).not_ge (hmin _ hs'_sub hws')
  have hlin : LinearIndependent 𝕜 (fun j : I₁' ↦ F j.1) := by
    by_contra hdep; rw [Fintype.not_linearIndependent_iff] at hdep
    obtain ⟨b, hb_sum, j₀, hbj₀⟩ := hdep
    let c' : I₁' → 𝕜 := fun j ↦ c₀ j - (c₀ j₀ / b j₀) * b j
    have hc'_sum : ∑ j : I₁', c' j • F j.1 = w := by
      have h1 : (∑ j : I₁', c' j • F j.1) =
          (∑ j : I₁', c₀ j • F j.1) - (c₀ j₀ / b j₀) • ∑ j : I₁', b j • F j.1 := by
        rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [sub_smul, mul_smul]
      rw [h1, hc₀, hb_sum, smul_zero, sub_zero]
    exact hcoeff_ne c' hc'_sum j₀ (by simp only [c', div_mul_cancel₀ _ hbj₀, sub_self])
  let c : ι → 𝕜 := fun i ↦ if hi : i ∈ I₁' then c₀ ⟨i, hi⟩ else 0
  refine ⟨I₁', hsub, hne, hlin, c, fun i hi ↦ ?_, ?_⟩
  · simp only [c, dite_eq_left hi]; exact hcoeff_ne c₀ hc₀ ⟨i, hi⟩
  · rw [← Finset.sum_coe_sort I₁' (fun i ↦ c i • F i)]
    exact Eq.trans (Finset.sum_congr rfl fun j _ ↦ by simp only [c, dite_eq_left j.2]) hc₀

end PerturbationHelpers

/-! ### Subsection 4.1: Operator-Norm Optimality, Cardinality, and Uniqueness -/

section FixedFrameOpNorm

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [FiniteDimensional 𝕜 E] [Fintype ι]

private lemma mem_subIndices_iff_not_mem_maxIndices {K : E →L[𝕜] E} {F : ι → E} {i : ι} :
    i ∈ canonicalOpNormSubIndices 𝕜 K F ↔ i ∉ canonicalOpNormMaxIndices 𝕜 K F := by
  rw [mem_canonicalOpNormSubIndices_iff, mem_canonicalOpNormMaxIndices_iff]
  exact ⟨ne_of_lt, lt_of_le_of_ne (canonicalOpNormMax_def 𝕜 K F ▸ le_opNormErrorOne 𝕜 F _ i)⟩

private lemma disjoint_maxIndices_subIndices (K : E →L[𝕜] E) (F : ι → E) :
    Disjoint (canonicalOpNormMaxIndices 𝕜 K F) (canonicalOpNormSubIndices 𝕜 K F) :=
  Finset.disjoint_left.mpr fun _ hi₁ hi₂ ↦ (mem_subIndices_iff_not_mem_maxIndices.mp hi₂) hi₁

private lemma maxIndices_union_subIndices [DecidableEq ι] (K : E →L[𝕜] E) (F : ι → E) :
    canonicalOpNormMaxIndices 𝕜 K F ∪ canonicalOpNormSubIndices 𝕜 K F = Finset.univ := by
  ext i
  simp only [Finset.mem_union, Finset.mem_univ, iff_true, mem_subIndices_iff_not_mem_maxIndices]
  exact em _

private lemma sum_univ_eq_sum_maxIndices_add_subIndices {M : Type*} [AddCommMonoid M]
    (K : E →L[𝕜] E) (F : ι → E) (g : ι → M) :
    (∑ i : ι, g i) = (∑ i ∈ canonicalOpNormMaxIndices 𝕜 K F, g i) +
      ∑ i ∈ canonicalOpNormSubIndices 𝕜 K F, g i := by
  classical
  rw [← Finset.sum_union (disjoint_maxIndices_subIndices K F), maxIndices_union_subIndices K F]

private lemma sum_maxIndices_and_subIndices_eq_zero_of_disjoint {K : E →L[𝕜] E} {F : ι → E}
    (hdisj : Disjoint (canonicalOpNormMaxSubspace 𝕜 K F) (canonicalOpNormSubSubspace 𝕜 K F))
    {a : ι → 𝕜} (hsum : ∑ i : ι, a i • F i = 0) :
    (∑ i ∈ canonicalOpNormMaxIndices 𝕜 K F, a i • F i = 0) ∧
      ∑ i ∈ canonicalOpNormSubIndices 𝕜 K F, a i • F i = 0 := by
  rw [sum_univ_eq_sum_maxIndices_add_subIndices K F] at hsum
  have hmem₁ : (∑ i ∈ canonicalOpNormMaxIndices 𝕜 K F, a i • F i) ∈
      canonicalOpNormMaxSubspace 𝕜 K F := by
    rw [canonicalOpNormMaxSubspace_def]
    exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  have hmem₂ : (∑ i ∈ canonicalOpNormMaxIndices 𝕜 K F, a i • F i) ∈
      canonicalOpNormSubSubspace 𝕜 K F := by
    rw [eq_neg_of_add_eq_zero_left hsum, canonicalOpNormSubSubspace_def]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩))
  have hinf := Submodule.mem_inf.mpr ⟨hmem₁, hmem₂⟩
  rw [hdisj.eq_bot, Submodule.mem_bot] at hinf
  exact ⟨hinf, by simpa [hinf] using hsum⟩

private lemma canonicalOpNormMax_pos_of_ne_zero {K : E →L[𝕜] E} {F : ι → E}
    (hF : KFrame.IsParseval 𝕜 K F) {i : ι} (hFi : F i ≠ 0) :
    0 < canonicalOpNormMax 𝕜 K F := by
  have hdi := (canonicalKDual_eq_zero_iff_of_isParseval hF i).not.mpr hFi
  exact (mul_pos (norm_pos_iff.mpr hFi) (norm_pos_iff.mpr hdi)).trans_le
    (canonicalOpNormMax_def 𝕜 K F ▸ le_opNormErrorOne 𝕜 F _ i)

private lemma exists_ne_zero_of_isParseval_of_ne_zero {K : E →L[𝕜] E} (hK0 : K ≠ 0)
    {F : ι → E} (hF : KFrame.IsParseval 𝕜 K F) : ∃ i : ι, F i ≠ 0 := by
  by_contra hall; push Not at hall; apply hK0; ext x
  have hdual := isDual_canonicalKDual hF x
  simp only [hall, smul_zero, Finset.sum_const_zero] at hdual
  exact hdual.symm

private lemma isDual_add_ofReal_smul {K : E →L[𝕜] E} {F U : ι → E}
    (hF : KFrame.IsParseval 𝕜 K F) (hU : ∀ x : E, ∑ i : ι, ⟪F i, x⟫_𝕜 • U i = 0) (t : ℝ) :
    KFrame.IsDual 𝕜 K F (fun i ↦ canonicalKDual 𝕜 K F i + (t : 𝕜) • U i) := by
  rw [isDual_iff_exists_biorthogonal_add_canonicalKDual hF]
  refine ⟨fun i ↦ (t : 𝕜) • U i, fun x ↦ ?_, fun _ ↦ rfl⟩
  have hcomm : (∑ i : ι, ⟪F i, x⟫_𝕜 • ((t : 𝕜) • U i)) =
      (t : 𝕜) • ∑ i : ι, ⟪F i, x⟫_𝕜 • U i := by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
  rw [hcomm, hU x, smul_zero]

private lemma exists_subIndices_optimal_perturbation [Nonempty ι] {K : E →L[𝕜] E} {F : ι → E}
    (hF : KFrame.IsParseval 𝕜 K F) (hopt : IsOpNormOptimalDualOne 𝕜 K F (canonicalKDual 𝕜 K F))
    {v₀ : E} (hv₀ : v₀ ≠ 0)
    (hdep₂ : ¬ LinearIndependent 𝕜 (fun i : canonicalOpNormSubIndices 𝕜 K F ↦ F i.1)) :
    ∃ (U : ι → E) (j₀ : ι) (δ : ℝ), 0 < δ ∧ U j₀ ≠ 0 ∧
      ∀ t : ℝ, |t| ≤ δ →
        IsOpNormOptimalDualOne 𝕜 K F (fun i ↦ canonicalKDual 𝕜 K F i + (t : 𝕜) • U i) := by
  classical
  rw [Fintype.not_linearIndependent_iff] at hdep₂
  obtain ⟨c₀, hc_sum, j₀, hcj₀⟩ := hdep₂
  let c : ι → 𝕜 := fun i ↦ if hi : i ∈ canonicalOpNormSubIndices 𝕜 K F then c₀ ⟨i, hi⟩ else 0
  let U : ι → E := fun i ↦ if i ∈ canonicalOpNormSubIndices 𝕜 K F then star (c i) • v₀ else 0
  have hU_max : ∀ i ∈ canonicalOpNormMaxIndices 𝕜 K F, U i = 0 := fun i hi ↦ by
    simp only [U, ite_eq_right (Finset.disjoint_left.mp (disjoint_maxIndices_subIndices K F) hi)]
  have hU_sub : ∀ i ∈ canonicalOpNormSubIndices 𝕜 K F, U i = star (c i) • v₀ := fun i hi ↦ by
    simp only [U, ite_eq_left hi]
  have hsum_I₂ : ∑ i ∈ canonicalOpNormSubIndices 𝕜 K F, c i • F i = 0 := by
    rw [← Finset.sum_coe_sort (canonicalOpNormSubIndices 𝕜 K F) (fun i ↦ c i • F i)]
    exact Eq.trans (Finset.sum_congr rfl fun j _ ↦ by simp only [c, dite_eq_left j.2]) hc_sum
  have hU_ortho : ∀ x : E, ∑ i : ι, ⟪F i, x⟫_𝕜 • U i = 0 := fun x ↦ by
    rw [sum_univ_eq_sum_maxIndices_add_subIndices K F,
      Finset.sum_eq_zero fun i hi ↦ by rw [hU_max i hi, smul_zero], zero_add,
      Finset.sum_congr rfl fun i hi ↦ by rw [hU_sub i hi],
      sum_inner_smul_conj_smul, hsum_I₂, inner_zero_left, zero_smul]
  have hUj₀ : U j₀.1 ≠ 0 := by
    rw [hU_sub j₀.1 j₀.2]; simp only [c, dite_eq_left j₀.2]
    exact smul_ne_zero (star_ne_zero.mpr hcj₀) hv₀
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_perturbation_lt_on_finset (𝕜 := 𝕜) F
    (canonicalKDual 𝕜 K F) U (s := canonicalOpNormSubIndices 𝕜 K F)
    (fun _ hi ↦ mem_canonicalOpNormSubIndices_iff.mp hi)
  refine ⟨U, j₀.1, δ, hδ_pos, hUj₀, fun t ht ↦ ?_⟩
  let G : ι → E := fun i ↦ canonicalKDual 𝕜 K F i + (t : 𝕜) • U i
  have hdual : KFrame.IsDual 𝕜 K F G := isDual_add_ofReal_smul hF hU_ortho t
  have hle : opNormErrorOne 𝕜 F G ≤ canonicalOpNormMax 𝕜 K F := by
    rw [opNormErrorOne_le_iff]; intro i
    by_cases hi : i ∈ canonicalOpNormMaxIndices 𝕜 K F
    · have hGi : G i = canonicalKDual 𝕜 K F i := by
        dsimp only [G]; rw [hU_max i hi, smul_zero, add_zero]
      rw [hGi, mem_canonicalOpNormMaxIndices_iff.mp hi]
    · exact (hδ t ht i (mem_subIndices_iff_not_mem_maxIndices.mpr hi)).le
  have hge : canonicalOpNormMax 𝕜 K F ≤ opNormErrorOne 𝕜 F G :=
    canonicalOpNormMax_def 𝕜 K F ▸ (isOpNormOptimalDualOne_iff_le.mp hopt).2 G hdual
  exact isOpNormOptimalDualOne_iff.mpr
    ⟨hdual, by rw [le_antisymm hle hge, canonicalOpNormMax_def,
      (isOpNormOptimalDualOne_iff.mp hopt).2]⟩

private lemma exists_dual_perturbation_on_maxSubset {K : E →L[𝕜] E} {F : ι → E}
    (hF : KFrame.IsParseval 𝕜 K F) (hL : 0 < canonicalOpNormMax 𝕜 K F)
    {I₁' : Finset ι} (hI₁'_sub : I₁' ⊆ canonicalOpNormMaxIndices 𝕜 K F)
    (hlin_I₁' : LinearIndependent 𝕜 (fun i : I₁' ↦ F i.1))
    {c d : ι → 𝕜} (hc_ne : ∀ i ∈ I₁', c i ≠ 0)
    (hcd : ∑ i ∈ I₁', c i • F i = ∑ i ∈ canonicalOpNormSubIndices 𝕜 K F, d i • F i) :
    ∃ G : ι → E, KFrame.IsDual 𝕜 K F G ∧
      (∀ i ∈ I₁', ‖F i‖ * ‖G i‖ < canonicalOpNormMax 𝕜 K F) ∧
      (∀ i ∈ canonicalOpNormSubIndices 𝕜 K F, ‖F i‖ * ‖G i‖ < canonicalOpNormMax 𝕜 K F) ∧
      (∀ i ∈ canonicalOpNormMaxIndices 𝕜 K F, i ∉ I₁' → G i = canonicalKDual 𝕜 K F i) := by
  classical
  have hlin_dual : LinearIndependent 𝕜 (fun j : I₁' ↦ c j.1 • canonicalKDual 𝕜 K F j.1) :=
    linearIndependent_smul_canonicalKDual_of_isParseval hF hlin_I₁' hc_ne
  obtain ⟨h, hh_left, _⟩ := exists_inner_eq_const_of_linearIndependent hlin_dual (-1 : 𝕜)
  let U : ι → E := fun i ↦
    if i ∈ I₁' then star (c i) • h
    else if i ∈ canonicalOpNormSubIndices 𝕜 K F then -(star (d i) • h)
    else 0
  have hdisj_I₁'_I₂ : Disjoint I₁' (canonicalOpNormSubIndices 𝕜 K F) :=
    Disjoint.mono_left hI₁'_sub (disjoint_maxIndices_subIndices K F)
  have hU_I₁' : ∀ i ∈ I₁', U i = star (c i) • h := fun i hi ↦ by simp only [U, ite_eq_left hi]
  have hU_sdiff : ∀ i ∈ canonicalOpNormMaxIndices 𝕜 K F, i ∉ I₁' → U i = 0 := fun i hi₁ hi₁' ↦ by
    simp only [U, ite_eq_right hi₁',
      ite_eq_right (Finset.disjoint_left.mp (disjoint_maxIndices_subIndices K F) hi₁)]
  have hU_I₂ : ∀ i ∈ canonicalOpNormSubIndices 𝕜 K F, U i = -(star (d i) • h) := fun i hi ↦ by
    simp only [U, ite_eq_right (Finset.disjoint_right.mp hdisj_I₁'_I₂ hi), ite_eq_left hi]
  have hU_ortho : ∀ x : E, ∑ i : ι, ⟪F i, x⟫_𝕜 • U i = 0 := fun x ↦ by
    rw [sum_univ_eq_sum_maxIndices_add_subIndices K F, ← Finset.sum_sdiff hI₁'_sub,
      Finset.sum_eq_zero fun i hi ↦ by
        rw [hU_sdiff i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2, smul_zero], zero_add,
      Finset.sum_congr rfl fun i hi ↦ by rw [hU_I₁' i hi], sum_inner_smul_conj_smul]
    have heq : (∑ i ∈ canonicalOpNormSubIndices 𝕜 K F, ⟪F i, x⟫_𝕜 • U i) =
        -(∑ i ∈ canonicalOpNormSubIndices 𝕜 K F, ⟪F i, x⟫_𝕜 • (star (d i) • h)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hU_I₂ i hi, smul_neg]
    rw [heq, sum_inner_smul_conj_smul, ← hcd, add_neg_cancel]
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := exists_pos_perturbation_lt_on_finset (𝕜 := 𝕜) F
    (canonicalKDual 𝕜 K F) U (s := canonicalOpNormSubIndices 𝕜 K F)
    (fun _ hi ↦ mem_canonicalOpNormSubIndices_iff.mp hi)
  let δ₁ : ℝ := 1 / ((∑ j ∈ I₁', ‖U j‖ ^ 2) + 1)
  have hsum_nn : 0 ≤ ∑ j ∈ I₁', ‖U j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have ht_pos : 0 < min δ₁ δ₂ := lt_min (div_pos zero_lt_one (by positivity)) hδ₂_pos
  let t : ℝ := min δ₁ δ₂
  refine ⟨fun i ↦ canonicalKDual 𝕜 K F i + (t : 𝕜) • U i, isDual_add_ofReal_smul hF hU_ortho t,
    fun i hi ↦ ?_, fun i hi ↦ hδ₂ t ((abs_of_pos ht_pos).trans_le (min_le_right _ _)) i hi,
    fun i hi₁ hi₁' ↦ by dsimp only; rw [hU_sdiff i hi₁ hi₁', smul_zero, add_zero]⟩
  have hinner : RCLike.re ⟪canonicalKDual 𝕜 K F i, U i⟫_𝕜 = -1 := by
    have h1 : ⟪canonicalKDual 𝕜 K F i, U i⟫_𝕜 = (-1 : 𝕜) := by
      rw [hU_I₁' i hi, inner_smul_right, ← starRingEnd_apply, ← inner_smul_left]
      exact hh_left ⟨i, hi⟩
    rw [h1, map_neg, RCLike.one_re]
  have hle_sum : ‖U i‖ ^ 2 ≤ ∑ j ∈ I₁', ‖U j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j ↦ ‖U j‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hi
  have hmul : t * ((∑ j ∈ I₁', ‖U j‖ ^ 2) + 1) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have hsq_lt : ‖canonicalKDual 𝕜 K F i + (t : 𝕜) • U i‖ ^ 2 < ‖canonicalKDual 𝕜 K F i‖ ^ 2 := by
    rw [@norm_add_sq 𝕜, inner_smul_right, RCLike.re_ofReal_mul, hinner, norm_smul,
      RCLike.norm_ofReal, mul_pow, sq_abs]
    nlinarith
  have hnorm_lt : ‖canonicalKDual 𝕜 K F i + (t : 𝕜) • U i‖ < ‖canonicalKDual 𝕜 K F i‖ := by
    by_contra hge; push Not at hge
    exact hsq_lt.not_ge (pow_le_pow_left₀ (norm_nonneg _) hge 2)
  have hi_eq := mem_canonicalOpNormMaxIndices_iff.mp (hI₁'_sub hi)
  have hFi_pos : 0 < ‖F i‖ := by
    by_contra hnp
    rw [le_antisymm (not_lt.mp hnp) (norm_nonneg _), zero_mul] at hi_eq
    exact hL.ne hi_eq
  exact hi_eq ▸ mul_lt_mul_of_pos_left hnorm_lt hFi_pos

private lemma eq_on_maxIndices_of_disjoint {K : E →L[𝕜] E} {F G : ι → E}
    (hF : KFrame.IsParseval 𝕜 K F)
    (hdisj : Disjoint (canonicalOpNormMaxSubspace 𝕜 K F) (canonicalOpNormSubSubspace 𝕜 K F))
    (hL : 0 < canonicalOpNormMax 𝕜 K F) (hG : KFrame.IsDual 𝕜 K F G)
    (hle : opNormErrorOne 𝕜 F G ≤ canonicalOpNormMax 𝕜 K F) :
    ∀ i ∈ canonicalOpNormMaxIndices 𝕜 K F, G i = canonicalKDual 𝕜 K F i := by
  let U : ι → E := fun i ↦ G i - canonicalKDual 𝕜 K F i
  have hU := (KFrame.isDual_iff_sub_inner_smul_eq_zero (isDual_canonicalKDual hF)).mp hG
  have hU₁ : ∀ x : E, ∑ i ∈ canonicalOpNormMaxIndices 𝕜 K F, ⟪U i, x⟫_𝕜 • F i = 0 :=
    fun x ↦ (sum_maxIndices_and_subIndices_eq_zero_of_disjoint hdisj (hU x)).1
  have htr : ∑ i ∈ canonicalOpNormMaxIndices 𝕜 K F, ⟪canonicalKDual 𝕜 K F i, U i⟫_𝕜 = 0 := by
    simpa only [canonicalKDual_apply] using
      KFrame.sum_apply_inner_eq_zero_of_sum_inner_smul_eq_zero hU₁
        (K.moorePenrose (Submodule.isClosed_of_finiteDimensional K.range))
  have hpw : ∀ i ∈ canonicalOpNormMaxIndices 𝕜 K F,
      ‖U i‖ ^ 2 + 2 * RCLike.re ⟪canonicalKDual 𝕜 K F i, U i⟫_𝕜 ≤ 0 := fun i hi ↦ by
    have hi_eq := mem_canonicalOpNormMaxIndices_iff.mp hi
    have hFi_pos : 0 < ‖F i‖ := by
      by_contra hnp
      rw [le_antisymm (not_lt.mp hnp) (norm_nonneg _), zero_mul] at hi_eq
      exact hL.ne hi_eq
    have hGi : ‖F i‖ * ‖canonicalKDual 𝕜 K F i + U i‖ ≤ ‖F i‖ * ‖canonicalKDual 𝕜 K F i‖ := by
      rw [add_sub_cancel, hi_eq]; exact (le_opNormErrorOne 𝕜 F G i).trans hle
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (le_of_mul_le_mul_left hGi hFi_pos) 2
    rw [@norm_add_sq 𝕜] at hsq; linarith
  have hsum_le : (∑ i ∈ canonicalOpNormMaxIndices 𝕜 K F, ‖U i‖ ^ 2) ≤ 0 := by
    have h1 := Finset.sum_le_sum hpw
    rwa [Finset.sum_add_distrib, Finset.sum_const_zero, ← Finset.mul_sum, ← map_sum, htr,
      map_zero, mul_zero, add_zero] at h1
  have hsum_zero := le_antisymm hsum_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  intro i hi
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_zero i hi)))

/-- If `F` is a Parseval `K`-frame and `Disjoint V_1 V_2`, then `canonicalKDual 𝕜 K F` is a
`1`-erasure operator-norm optimal `K`-dual of `F`. -/
theorem isOpNormOptimalDualOne_canonicalKDual_of_disjoint {K : E →L[𝕜] E} {F : ι → E}
    (hF : KFrame.IsParseval 𝕜 K F)
    (hdisj : Disjoint (canonicalOpNormMaxSubspace 𝕜 K F) (canonicalOpNormSubSubspace 𝕜 K F)) :
    IsOpNormOptimalDualOne 𝕜 K F (canonicalKDual 𝕜 K F) := by
  rw [isOpNormOptimalDualOne_iff_le]
  refine ⟨isDual_canonicalKDual hF, fun G hG ↦ ?_⟩
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [Subsingleton.elim G (canonicalKDual 𝕜 K F)]
  · rw [← canonicalOpNormMax_def]
    by_cases hL : 0 < canonicalOpNormMax 𝕜 K F
    · by_contra hlt; push Not at hlt
      obtain ⟨i₀, hi₀⟩ := canonicalOpNormMaxIndices_nonempty K F
      have hGi₀ := eq_on_maxIndices_of_disjoint hF hdisj hL hG hlt.le i₀ hi₀
      exact hlt.not_ge (by
        rw [← mem_canonicalOpNormMaxIndices_iff.mp hi₀, ← hGi₀]
        exact le_opNormErrorOne 𝕜 F G i₀)
    · rw [le_antisymm (not_lt.mp hL) (canonicalOpNormMax_def 𝕜 K F ▸ opNormErrorOne_nonneg F _)]
      exact opNormErrorOne_nonneg F G

/-- If `F` is a Parseval `K`-frame with `Disjoint V_1 V_2`, `{F i : i ∈ I_1}` linearly
independent, and `finrank 𝕜 E < Fintype.card ι`, then the set of `1`-erasure operator-norm
optimal `K`-duals of `F` is uncountable. -/
theorem uncountable_isOpNormOptimalDualOne_of_disjoint {K : E →L[𝕜] E} {F : ι → E}
    (hF : KFrame.IsParseval 𝕜 K F)
    (hdisj : Disjoint (canonicalOpNormMaxSubspace 𝕜 K F) (canonicalOpNormSubSubspace 𝕜 K F))
    (hlin : LinearIndependent 𝕜 (fun i : canonicalOpNormMaxIndices 𝕜 K F ↦ F i.1))
    (hN : finrank 𝕜 E < Fintype.card ι) :
    ¬ Set.Countable {G : ι → E | IsOpNormOptimalDualOne 𝕜 K F G} := by
  classical
  have hopt₀ := isOpNormOptimalDualOne_canonicalKDual_of_disjoint hF hdisj
  have : Nonempty ι := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hN)
  obtain ⟨i₀, hi₀⟩ := canonicalOpNormMaxIndices_nonempty K F
  have hV₁ : finrank 𝕜 (canonicalOpNormMaxSubspace 𝕜 K F) =
      (canonicalOpNormMaxIndices 𝕜 K F).card := by
    rw [canonicalOpNormMaxSubspace_def, span_image_finset_eq_span_range,
      finrank_span_eq_card hlin, Fintype.card_coe]
  have hsum_dim : (canonicalOpNormMaxIndices 𝕜 K F).card +
      finrank 𝕜 (canonicalOpNormSubSubspace 𝕜 K F) ≤ finrank 𝕜 E := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      (canonicalOpNormMaxSubspace 𝕜 K F) (canonicalOpNormSubSubspace 𝕜 K F)
    rw [hdisj.eq_bot, finrank_bot, add_zero, hV₁] at hsup
    exact hsup ▸ Submodule.finrank_le _
  have hcard_split : (canonicalOpNormMaxIndices 𝕜 K F).card +
      (canonicalOpNormSubIndices 𝕜 K F).card = Fintype.card ι := by
    rw [← Finset.card_union_of_disjoint (disjoint_maxIndices_subIndices K F),
      maxIndices_union_subIndices K F, Finset.card_univ]
  have hdep₂ : ¬ LinearIndependent 𝕜 (fun i : canonicalOpNormSubIndices 𝕜 K F ↦ F i.1) := by
    intro hlin₂
    have hV₂ : finrank 𝕜 (canonicalOpNormSubSubspace 𝕜 K F) =
        (canonicalOpNormSubIndices 𝕜 K F).card := by
      rw [canonicalOpNormSubSubspace_def, span_image_finset_eq_span_range,
        finrank_span_eq_card hlin₂, Fintype.card_coe]
    omega
  obtain ⟨U, j₀, δ, hδ_pos, hUj₀, hG_opt⟩ :=
    exists_subIndices_optimal_perturbation hF hopt₀ (hlin.ne_zero ⟨i₀, hi₀⟩) hdep₂
  let G_of : ℝ → ι → E := fun t i ↦ canonicalKDual 𝕜 K F i + (t : 𝕜) • U i
  have hG_inj : Function.Injective G_of := fun t₁ t₂ h ↦
    RCLike.ofReal_injective (smul_left_injective 𝕜 hUj₀ (add_left_cancel (congrFun h j₀)))
  intro hcnt
  have hIoo : (Set.Ioo (-δ) δ).Countable :=
    (hcnt.preimage hG_inj).mono fun _ ht ↦ hG_opt _ (abs_lt.mpr ht).le
  have hle := Cardinal.le_aleph0_iff_set_countable.mpr hIoo
  rw [Cardinal.mk_Ioo_real (neg_lt_self hδ_pos)] at hle
  exact Cardinal.aleph0_lt_continuum.not_ge hle

/-- Combined optimality and uncountability for `canonicalKDual 𝕜 K F` under `Disjoint V_1 V_2`
and linear independence of `{F i : i ∈ I_1}`. -/
theorem isOpNormOptimalDualOne_and_uncountable_of_disjoint {K : E →L[𝕜] E} {F : ι → E}
    (hF : KFrame.IsParseval 𝕜 K F)
    (hdisj : Disjoint (canonicalOpNormMaxSubspace 𝕜 K F) (canonicalOpNormSubSubspace 𝕜 K F))
    (hlin : LinearIndependent 𝕜 (fun i : canonicalOpNormMaxIndices 𝕜 K F ↦ F i.1)) :
    IsOpNormOptimalDualOne 𝕜 K F (canonicalKDual 𝕜 K F) ∧
      (finrank 𝕜 E < Fintype.card ι →
        ¬ Set.Countable {G : ι → E | IsOpNormOptimalDualOne 𝕜 K F G}) :=
  ⟨isOpNormOptimalDualOne_canonicalKDual_of_disjoint hF hdisj,
    uncountable_isOpNormOptimalDualOne_of_disjoint hF hdisj hlin⟩

/-- If `F` is a linearly independent Parseval `K`-frame, then `canonicalKDual 𝕜 K F` is the
unique `K`-dual of `F`. -/
theorem eq_canonicalKDual_of_isDual_of_linearIndependent {K : E →L[𝕜] E} {F G : ι → E}
    (hF : KFrame.IsParseval 𝕜 K F) (hlin : LinearIndependent 𝕜 F)
    (hG : KFrame.IsDual 𝕜 K F G) : G = canonicalKDual 𝕜 K F := by
  have hsub := (KFrame.isDual_iff_sub_inner_smul_eq_zero (isDual_canonicalKDual hF)).mp hG
  funext i
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (Fintype.linearIndependent_iff.mp hlin
    (fun j ↦ ⟪G j - canonicalKDual 𝕜 K F j, G i - canonicalKDual 𝕜 K F i⟫_𝕜)
    (hsub (G i - canonicalKDual 𝕜 K F i)) i))

/-- If `F` is a linearly independent Parseval `K`-frame, then `canonicalKDual 𝕜 K F` is the
unique `1`-erasure operator-norm optimal `K`-dual of `F`. -/
theorem unique_isOpNormOptimalDualOne_of_linearIndependent {K : E →L[𝕜] E} {F : ι → E}
    (hF : KFrame.IsParseval 𝕜 K F) (hlin : LinearIndependent 𝕜 F) :
    IsOpNormOptimalDualOne 𝕜 K F (canonicalKDual 𝕜 K F) ∧
      ∀ G : ι → E, IsOpNormOptimalDualOne 𝕜 K F G → G = canonicalKDual 𝕜 K F :=
  ⟨isOpNormOptimalDualOne_iff_le.mpr ⟨isDual_canonicalKDual hF, fun G hG ↦ by
      rw [eq_canonicalKDual_of_isDual_of_linearIndependent hF hlin hG]⟩,
    fun _ hG ↦ eq_canonicalKDual_of_isDual_of_linearIndependent hF hlin
      (isOpNormOptimalDualOne_iff.mp hG).1⟩

/-- If `F` is a Parseval `K`-frame with `Fintype.card ι = finrank 𝕜 E` and `K.range = ⊤`, then
`canonicalKDual 𝕜 K F` is the unique `K`-dual and unique `1`-erasure operator-norm optimal
`K`-dual of `F`. -/
theorem unique_isOpNormOptimalDualOne_of_card_eq_finrank_of_range_eq_top {K : E →L[𝕜] E}
    {F : ι → E} (hF : KFrame.IsParseval 𝕜 K F) (hcard : Fintype.card ι = finrank 𝕜 E)
    (hrange : K.range = ⊤) :
    (∀ G : ι → E, KFrame.IsDual 𝕜 K F G → G = canonicalKDual 𝕜 K F) ∧
      IsOpNormOptimalDualOne 𝕜 K F (canonicalKDual 𝕜 K F) ∧
        ∀ G : ι → E, IsOpNormOptimalDualOne 𝕜 K F G → G = canonicalKDual 𝕜 K F := by
  have htop : ⊤ ≤ Submodule.span 𝕜 (Set.range F) :=
    hrange ▸ KFrame.isFrame_iff_range_le_span.mp hF.isFrame
  let T : (ι → 𝕜) →ₗ[𝕜] E := ∑ i : ι, (LinearMap.proj i : (ι → 𝕜) →ₗ[𝕜] 𝕜).smulRight (F i)
  have hT_apply : ∀ c : ι → 𝕜, T c = ∑ i : ι, c i • F i := fun c ↦ by simp [T]
  have hsurj : Function.Surjective T := fun x ↦
    let ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp (htop Submodule.mem_top)
    ⟨c, (hT_apply c).trans hc⟩
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((Module.finrank_fintype_fun_eq_card 𝕜).trans hcard)).mpr hsurj
  have hlin : LinearIndependent 𝕜 F := Fintype.linearIndependent_iff.mpr fun c hc ↦
    congrFun (hinj ((hT_apply c).trans (hc.trans T.map_zero.symm)))
  exact ⟨fun _ ↦ eq_canonicalKDual_of_isDual_of_linearIndependent hF hlin,
    unique_isOpNormOptimalDualOne_of_linearIndependent hF hlin⟩

/-- For a Parseval `K`-frame `F` with `K ≠ 0`, `canonicalKDual 𝕜 K F` is the unique `1`-erasure
operator-norm optimal `K`-dual of `F` if and only if `Disjoint V_1 V_2` and `{F i : i ∈ I_2}` is
linearly independent. -/
theorem unique_isOpNormOptimalDualOne_canonicalKDual_iff {K : E →L[𝕜] E} (hK0 : K ≠ 0)
    {F : ι → E} (hF : KFrame.IsParseval 𝕜 K F) :
    (IsOpNormOptimalDualOne 𝕜 K F (canonicalKDual 𝕜 K F) ∧
      ∀ G : ι → E, IsOpNormOptimalDualOne 𝕜 K F G → G = canonicalKDual 𝕜 K F) ↔
      Disjoint (canonicalOpNormMaxSubspace 𝕜 K F) (canonicalOpNormSubSubspace 𝕜 K F) ∧
        LinearIndependent 𝕜 (fun i : canonicalOpNormSubIndices 𝕜 K F ↦ F i.1) := by
  classical
  obtain ⟨i_nz, hFi_nz⟩ := exists_ne_zero_of_isParseval_of_ne_zero hK0 hF
  have : Nonempty ι := ⟨i_nz⟩
  have hL : 0 < canonicalOpNormMax 𝕜 K F := canonicalOpNormMax_pos_of_ne_zero hF hFi_nz
  refine ⟨fun ⟨hopt, huniq⟩ ↦ ?_, fun ⟨hdisj, hlin₂⟩ ↦ ?_⟩
  · have hopt_eq := (isOpNormOptimalDualOne_iff.mp hopt).2
    have hlin₂ : LinearIndependent 𝕜 (fun i : canonicalOpNormSubIndices 𝕜 K F ↦ F i.1) := by
      by_contra hdep₂
      obtain ⟨U, j₀, δ, hδ_pos, hUj₀, hG_opt⟩ :=
        exists_subIndices_optimal_perturbation hF hopt hFi_nz hdep₂
      have heqG := congrFun (huniq _ (hG_opt δ (abs_of_pos hδ_pos).le)) j₀
      have hsmul0 : (δ : 𝕜) • U j₀ = 0 := add_left_cancel (heqG.trans (add_zero _).symm)
      exact (smul_eq_zero.mp hsmul0).elim (RCLike.ofReal_ne_zero.mpr hδ_pos.ne') hUj₀
    refine ⟨?_, hlin₂⟩
    by_contra hndisj
    rw [disjoint_iff, Submodule.eq_bot_iff] at hndisj; push Not at hndisj
    obtain ⟨w, hw_inf, hw0⟩ := hndisj
    obtain ⟨hw₁, hw₂⟩ := Submodule.mem_inf.mp hw_inf
    rw [canonicalOpNormMaxSubspace_def] at hw₁
    obtain ⟨I₁', hI₁'_sub, ⟨i₀, hi₀⟩, hlin_I₁', c, hc_ne, hc_sum⟩ :=
      exists_minimal_support_in_finset F hw₁ hw0
    rw [canonicalOpNormSubSubspace_def, span_image_finset_eq_span_range,
      Submodule.mem_span_range_iff_exists_fun 𝕜] at hw₂
    obtain ⟨d₀, hd₀⟩ := hw₂
    let d : ι → 𝕜 := fun i ↦ if hi : i ∈ canonicalOpNormSubIndices 𝕜 K F then d₀ ⟨i, hi⟩ else 0
    have hd_sum : ∑ i ∈ canonicalOpNormSubIndices 𝕜 K F, d i • F i = w := by
      rw [← Finset.sum_coe_sort (canonicalOpNormSubIndices 𝕜 K F) (fun i ↦ d i • F i)]
      exact Eq.trans (Finset.sum_congr rfl fun j _ ↦ by simp only [d, dite_eq_left j.2]) hd₀
    obtain ⟨G, hdual, hlt_I₁', hlt_I₂, heq_sdiff⟩ := exists_dual_perturbation_on_maxSubset hF hL
      hI₁'_sub hlin_I₁' hc_ne (hc_sum.trans hd_sum.symm)
    have hle : opNormErrorOne 𝕜 F G ≤ canonicalOpNormMax 𝕜 K F := by
      rw [opNormErrorOne_le_iff]; intro i
      by_cases hi₁ : i ∈ canonicalOpNormMaxIndices 𝕜 K F
      · by_cases hi₁' : i ∈ I₁'
        · exact (hlt_I₁' i hi₁').le
        · rw [heq_sdiff i hi₁ hi₁', mem_canonicalOpNormMaxIndices_iff.mp hi₁]
      · exact (hlt_I₂ i (mem_subIndices_iff_not_mem_maxIndices.mpr hi₁)).le
    have hge : canonicalOpNormMax 𝕜 K F ≤ opNormErrorOne 𝕜 F G :=
      canonicalOpNormMax_def 𝕜 K F ▸ (isOpNormOptimalDualOne_iff_le.mp hopt).2 G hdual
    have hG_opt := isOpNormOptimalDualOne_iff.mpr
      ⟨hdual, by rw [le_antisymm hle hge, canonicalOpNormMax_def, hopt_eq]⟩
    have hlt_i₀ := hlt_I₁' i₀ hi₀
    rw [congrFun (huniq G hG_opt) i₀,
      mem_canonicalOpNormMaxIndices_iff.mp (hI₁'_sub hi₀)] at hlt_i₀
    exact lt_irrefl _ hlt_i₀
  · have hopt := isOpNormOptimalDualOne_canonicalKDual_of_disjoint hF hdisj
    refine ⟨hopt, fun G hG ↦ ?_⟩
    obtain ⟨hG_dual, hG_err⟩ := isOpNormOptimalDualOne_iff.mp hG
    have hle : opNormErrorOne 𝕜 F G ≤ canonicalOpNormMax 𝕜 K F := by
      rw [hG_err, ← (isOpNormOptimalDualOne_iff.mp hopt).2, ← canonicalOpNormMax_def]
    have hmax_eq := eq_on_maxIndices_of_disjoint hF hdisj hL hG_dual hle
    let U : ι → E := fun i ↦ G i - canonicalKDual 𝕜 K F i
    have hU := (KFrame.isDual_iff_sub_inner_smul_eq_zero (isDual_canonicalKDual hF)).mp hG_dual
    have hU₂ : ∀ x : E, ∑ i ∈ canonicalOpNormSubIndices 𝕜 K F, ⟪U i, x⟫_𝕜 • F i = 0 :=
      fun x ↦ (sum_maxIndices_and_subIndices_eq_zero_of_disjoint hdisj (hU x)).2
    funext i
    by_cases hi : i ∈ canonicalOpNormMaxIndices 𝕜 K F
    · exact hmax_eq i hi
    · have hi₂ := mem_subIndices_iff_not_mem_maxIndices.mpr hi
      have hcoe : ∑ j : canonicalOpNormSubIndices 𝕜 K F, ⟪U j.1, U i⟫_𝕜 • F j.1 = 0 := by
        rw [Finset.sum_coe_sort (canonicalOpNormSubIndices 𝕜 K F) (fun k ↦ ⟪U k, U i⟫_𝕜 • F k)]
        exact hU₂ (U i)
      exact sub_eq_zero.mp (inner_self_eq_zero.mp
        (Fintype.linearIndependent_iff.mp hlin₂ (fun j ↦ ⟪U j.1, U i⟫_𝕜) hcoe ⟨i, hi₂⟩))

/-- If `F` is a Parseval `K`-frame with `K ≠ 0` and `‖F i‖ * ‖K^\dag (F i)‖` is constant across
`i`, then `canonicalKDual 𝕜 K F` is the unique `1`-erasure operator-norm optimal `K`-dual of `F`.
-/
theorem unique_isOpNormOptimalDualOne_of_norm_mul_norm_const {K : E →L[𝕜] E} (hK0 : K ≠ 0)
    {F : ι → E} (hF : KFrame.IsParseval 𝕜 K F)
    (hconst : ∃ c : ℝ, ∀ i : ι, ‖F i‖ * ‖canonicalKDual 𝕜 K F i‖ = c) :
    IsOpNormOptimalDualOne 𝕜 K F (canonicalKDual 𝕜 K F) ∧
      ∀ G : ι → E, IsOpNormOptimalDualOne 𝕜 K F G → G = canonicalKDual 𝕜 K F := by
  obtain ⟨i₀, _⟩ := exists_ne_zero_of_isParseval_of_ne_zero hK0 hF
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨c, hc⟩ := hconst
  have hmax : canonicalOpNormMax 𝕜 K F = c := by
    rw [canonicalOpNormMax_def, opNormErrorOne_eq_sup']
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (hc i).le) ?_
    rw [← hc i₀]
    exact Finset.le_sup' (fun j : ι ↦ ‖F j‖ * ‖canonicalKDual 𝕜 K F j‖) (Finset.mem_univ i₀)
  have hemp : canonicalOpNormSubIndices 𝕜 K F = ∅ := by
    ext i
    simp only [mem_canonicalOpNormSubIndices_iff, Finset.notMem_empty, iff_false, not_lt,
      hc i, hmax, le_refl]
  have hdisj : Disjoint (canonicalOpNormMaxSubspace 𝕜 K F) (canonicalOpNormSubSubspace 𝕜 K F) := by
    rw [canonicalOpNormSubSubspace_def, hemp, Finset.coe_empty, Set.image_empty,
      Submodule.span_empty]
    exact disjoint_bot_right
  have : IsEmpty (canonicalOpNormSubIndices 𝕜 K F) := by rw [hemp]; infer_instance
  exact (unique_isOpNormOptimalDualOne_canonicalKDual_iff hK0 hF).mpr
    ⟨hdisj, linearIndependent_empty_type⟩

/-- If `F` is a Parseval `K`-frame on a nonempty index set, `{F i : i ∈ I_1}` is linearly
independent, and `∑ i, c i • F i = 0` with `c i ≠ 0` on `I_1`, then `canonicalKDual 𝕜 K F` is
not `1`-erasure operator-norm optimal. -/
theorem not_isOpNormOptimalDualOne_canonicalKDual_of_sum_smul_eq_zero [Nonempty ι]
    {K : E →L[𝕜] E} {F : ι → E} (hF : KFrame.IsParseval 𝕜 K F)
    (hlin : LinearIndependent 𝕜 (fun i : canonicalOpNormMaxIndices 𝕜 K F ↦ F i.1))
    (hdep : ∃ c : ι → 𝕜,
      (∀ i ∈ canonicalOpNormMaxIndices 𝕜 K F, c i ≠ 0) ∧ ∑ i : ι, c i • F i = 0) :
    ¬ IsOpNormOptimalDualOne 𝕜 K F (canonicalKDual 𝕜 K F) := by
  obtain ⟨i₀, hi₀⟩ := canonicalOpNormMaxIndices_nonempty K F
  have hL := canonicalOpNormMax_pos_of_ne_zero hF (hlin.ne_zero ⟨i₀, hi₀⟩)
  obtain ⟨c, hc_ne, hc_sum⟩ := hdep
  rw [sum_univ_eq_sum_maxIndices_add_subIndices K F] at hc_sum
  have hcd : (∑ i ∈ canonicalOpNormMaxIndices 𝕜 K F, c i • F i) =
      ∑ i ∈ canonicalOpNormSubIndices 𝕜 K F, (-c i) • F i := by
    rw [eq_neg_of_add_eq_zero_left hc_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ (neg_smul _ _).symm
  obtain ⟨G, hdual, hlt_I₁, hlt_I₂, _⟩ := exists_dual_perturbation_on_maxSubset hF hL
    (Finset.Subset.refl _) hlin hc_ne hcd
  have herr_lt : opNormErrorOne 𝕜 F G < opNormErrorOne 𝕜 F (canonicalKDual 𝕜 K F) := by
    rw [← canonicalOpNormMax_def, opNormErrorOne_eq_sup',
      Finset.sup'_lt_iff Finset.univ_nonempty]
    intro i _
    by_cases hi₁ : i ∈ canonicalOpNormMaxIndices 𝕜 K F
    · exact hlt_I₁ i hi₁
    · exact hlt_I₂ i (mem_subIndices_iff_not_mem_maxIndices.mpr hi₁)
  exact fun hopt ↦ herr_lt.not_ge ((isOpNormOptimalDualOne_iff_le.mp hopt).2 G hdual)

end FixedFrameOpNorm

/-! ### Commuting Unitary Invariance of Operator-Norm Optimality -/

section UnitaryInvariance

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [Fintype ι]

omit [Fintype ι] in
private lemma commute_star_unitary {U : unitary (E →L[𝕜] E)} {K : E →L[𝕜] E}
    (hcomm : Commute (U : E →L[𝕜] E) K) :
    Commute ((star U : unitary (E →L[𝕜] E)) : E →L[𝕜] E) K := by
  change (star (U : E →L[𝕜] E)) * K = K * star (U : E →L[𝕜] E)
  calc (star (U : E →L[𝕜] E)) * K
      = (star (U : E →L[𝕜] E)) * K * ((U : E →L[𝕜] E) * star (U : E →L[𝕜] E)) := by
          rw [Unitary.mul_star_self_of_mem U.property, mul_one]
    _ = (star (U : E →L[𝕜] E)) * (K * (U : E →L[𝕜] E)) * star (U : E →L[𝕜] E) := by
          simp only [mul_assoc]
    _ = (star (U : E →L[𝕜] E)) * ((U : E →L[𝕜] E) * K) * star (U : E →L[𝕜] E) := by
          rw [hcomm.eq]
    _ = ((star (U : E →L[𝕜] E)) * (U : E →L[𝕜] E)) * K * star (U : E →L[𝕜] E) := by
          simp only [mul_assoc]
    _ = K * star (U : E →L[𝕜] E) := by rw [Unitary.star_mul_self_of_mem U.property, one_mul]

omit [Fintype ι] in
private lemma star_unitary_apply_unitary (U : unitary (E →L[𝕜] E)) (x : E) :
    ((star U : unitary (E →L[𝕜] E)) : E →L[𝕜] E) ((U : E →L[𝕜] E) x) = x := by
  change (star (U : E →L[𝕜] E)) ((U : E →L[𝕜] E) x) = x
  simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, one_apply_eq_self] using
    DFunLike.congr_fun (Unitary.star_mul_self_of_mem U.property) x

private lemma isOpNormOptimalDualOne_comp_unitary_of_commute {U : unitary (E →L[𝕜] E)}
    {K : E →L[𝕜] E} (hcomm : Commute (U : E →L[𝕜] E) K) {F G : ι → E}
    (h : IsOpNormOptimalDualOne 𝕜 K F G) :
    IsOpNormOptimalDualOne 𝕜 K (fun i ↦ (U : E →L[𝕜] E) (F i))
      (fun i ↦ (U : E →L[𝕜] E) (G i)) := by
  rw [isOpNormOptimalDualOne_iff_le] at h ⊢
  refine ⟨(KFrame.isDual_comp_unitary_iff U hcomm F G).mpr h.1, fun G' hG' ↦ ?_⟩
  let G₀ : ι → E := fun i ↦ star (U : E →L[𝕜] E) (G' i)
  have hUG₀ : (fun i ↦ (U : E →L[𝕜] E) (G₀ i)) = G' := funext fun i ↦ by
    simpa only [G₀, mul_apply_eq_comp, ContinuousLinearMap.comp_apply, one_apply_eq_self] using
      DFunLike.congr_fun (Unitary.mul_star_self_of_mem U.property) (G' i)
  have hG₀_dual : KFrame.IsDual 𝕜 K F G₀ :=
    (KFrame.isDual_comp_unitary_iff U hcomm F G₀).mp (hUG₀.symm ▸ hG')
  rw [opNormErrorOne_map_unitary U F G, ← hUG₀, opNormErrorOne_map_unitary U F G₀]
  exact h.2 G₀ hG₀_dual

/-- For any unitary operator `U` commuting with `K`, `U G` is a `1`-erasure operator-norm optimal
`K`-dual of `U F` if and only if `G` is a `1`-erasure operator-norm optimal `K`-dual of `F`. -/
theorem isOpNormOptimalDualOne_comp_unitary_iff (U : unitary (E →L[𝕜] E)) {K : E →L[𝕜] E}
    (hcomm : Commute (U : E →L[𝕜] E) K) (F G : ι → E) :
    IsOpNormOptimalDualOne 𝕜 K (fun i ↦ (U : E →L[𝕜] E) (F i))
      (fun i ↦ (U : E →L[𝕜] E) (G i)) ↔ IsOpNormOptimalDualOne 𝕜 K F G := by
  refine ⟨fun h ↦ ?_, isOpNormOptimalDualOne_comp_unitary_of_commute hcomm⟩
  have h' := isOpNormOptimalDualOne_comp_unitary_of_commute (commute_star_unitary hcomm) h
  simp_rw [star_unitary_apply_unitary] at h'
  exact h'

end UnitaryInvariance

/-! ### Joint-Hypothesis Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section JointWitnesses

private lemma isSelfAdjoint_diagFinTwo (d₀ d₁ : ℝ) :
    IsSelfAdjoint (ContinuousLinearMap.diagFinTwo d₀ d₁) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.diagFinTwo_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma adjoint_diagFinTwo (d₀ d₁ : ℝ) :
    (ContinuousLinearMap.diagFinTwo d₀ d₁).adjoint = ContinuousLinearMap.diagFinTwo d₀ d₁ :=
  (isSelfAdjoint_diagFinTwo d₀ d₁).adjoint_eq

private lemma diagFinTwo_nonneg {d₀ d₁ : ℝ} (h₀ : 0 ≤ d₀) (h₁ : 0 ≤ d₁) :
    0 ≤ ContinuousLinearMap.diagFinTwo d₀ d₁ := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  refine ⟨(isSelfAdjoint_diagFinTwo d₀ d₁).isSymmetric, fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply]
  simp only [ContinuousLinearMap.diagFinTwo_apply, RCLike.re_to_real,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hx0 : 0 ≤ d₀ * (x 0 * x 0) := mul_nonneg h₀ (mul_self_nonneg (x 0))
  have hx1 : 0 ≤ d₁ * (x 1 * x 1) := mul_nonneg h₁ (mul_self_nonneg (x 1))
  linarith

private lemma injective_diagFinTwo {d₀ d₁ : ℝ} (h₀ : d₀ ≠ 0) (h₁ : d₁ ≠ 0) :
    Function.Injective (ContinuousLinearMap.diagFinTwo d₀ d₁) := by
  intro x y hxy
  have hx0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hxy
  have hx1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hxy
  simp only [ContinuousLinearMap.diagFinTwo_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hx0 hx1
  ext i
  fin_cases i
  · exact mul_left_cancel₀ h₀ hx0
  · exact mul_left_cancel₀ h₁ hx1

private lemma range_diagFinTwo_eq_top {d₀ d₁ : ℝ} (h₀ : d₀ ≠ 0) (h₁ : d₁ ≠ 0) :
    (ContinuousLinearMap.diagFinTwo d₀ d₁).range = ⊤ := by
  rw [LinearMap.range_eq_top]
  intro y
  refine ⟨WithLp.toLp 2 ![d₀⁻¹ * y 0, d₁⁻¹ * y 1], ?_⟩
  ext i
  fin_cases i <;> simp [ContinuousLinearMap.diagFinTwo_apply,
    mul_inv_cancel_left₀ h₀, mul_inv_cancel_left₀ h₁]

private lemma canonicalKDual_diagFinTwo_apply {ι : Type*} [Fintype ι]
    {d₀ d₁ : ℝ} (hd₀ : d₀ ≠ 0) (hd₁ : d₁ ≠ 0)
    {F : ι → EuclideanSpace ℝ (Fin 2)}
    (hF : KFrame.IsParseval ℝ (ContinuousLinearMap.diagFinTwo d₀ d₁) F) (i : ι) :
    canonicalKDual ℝ (ContinuousLinearMap.diagFinTwo d₀ d₁) F i =
      WithLp.toLp 2 ![d₀⁻¹ * F i 0, d₁⁻¹ * F i 1] := by
  apply injective_diagFinTwo hd₀ hd₁
  rw [apply_canonicalKDual_of_isParseval hF i]
  ext k
  fin_cases k <;> simp [ContinuousLinearMap.diagFinTwo_apply,
    mul_inv_cancel_left₀ hd₀, mul_inv_cancel_left₀ hd₁]

private lemma norm_sq_finTwo (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma norm_finTwo_first {a : ℝ} (ha : 0 ≤ a) :
    ‖(WithLp.toLp 2 ![a, 0] : EuclideanSpace ℝ (Fin 2))‖ = a := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_finTwo]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring_nf
  exact Real.sqrt_sq ha

private lemma norm_finTwo_second {b : ℝ} (hb : 0 ≤ b) :
    ‖(WithLp.toLp 2 ![0, b] : EuclideanSpace ℝ (Fin 2))‖ = b := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_finTwo]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring_nf
  exact Real.sqrt_sq hb

private lemma forall_fin_three {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i := fun i ↦ by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma forall_fin_four {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := fun i ↦ by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma linearIndependent_of_maxIndices_eq_singleton_zero {n : ℕ}
    {K : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    {F : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)}
    (hs : canonicalOpNormMaxIndices ℝ K F = {0}) (hF0 : F 0 ≠ 0) :
    LinearIndependent ℝ (fun i : canonicalOpNormMaxIndices ℝ K F ↦ F i.1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hj0 : j.1 = 0 := Finset.mem_singleton.mp
    ((congrArg (fun s : Finset (Fin (n + 1)) ↦ j.1 ∈ s) hs).mp j.2)
  have hsum : ∑ i : canonicalOpNormMaxIndices ℝ K F, c i • F i.1 = c j • F 0 := by
    rw [Finset.sum_eq_single j]
    · rw [hj0]
    · intro k _ hkj
      exfalso
      apply hkj
      apply Subtype.ext
      exact (Finset.mem_singleton.mp
        ((congrArg (fun s : Finset (Fin (n + 1)) ↦ k.1 ∈ s) hs).mp k.2)).trans hj0.symm
    · intro hj_mem
      exact False.elim (hj_mem (Finset.mem_univ j))
  rw [hsum, smul_eq_zero] at hc
  exact hc.resolve_right hF0

/-- Joint-hypothesis non-vacuity witness for
`uncountable_isOpNormOptimalDualOne_of_disjoint` and
`isOpNormOptimalDualOne_and_uncountable_of_disjoint` on `EuclideanSpace ℝ (Fin 2)` with
`ι = Fin 3` (`N = 3 > n = 2`) and `K = \mathrm{diag}(4, 1)`. -/
theorem opNormUncountable_witness :
    ∃ (K : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (F : Fin 3 → EuclideanSpace ℝ (Fin 2)),
      0 ≤ K ∧
      KFrame.IsParseval ℝ K F ∧
      Disjoint (canonicalOpNormMaxSubspace ℝ K F) (canonicalOpNormSubSubspace ℝ K F) ∧
      LinearIndependent ℝ (fun i : canonicalOpNormMaxIndices ℝ K F ↦ F i.1) ∧
      finrank ℝ (EuclideanSpace ℝ (Fin 2)) < Fintype.card (Fin 3) ∧
      IsOpNormOptimalDualOne ℝ K F (canonicalKDual ℝ K F) ∧
      ¬ Set.Countable {G : Fin 3 → EuclideanSpace ℝ (Fin 2) | IsOpNormOptimalDualOne ℝ K F G} := by
  let K : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.diagFinTwo 4 1
  let F : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![4, 0], WithLp.toLp 2 ![0, (Real.sqrt 2)⁻¹],
      WithLp.toLp 2 ![0, (Real.sqrt 2)⁻¹]]
  have hK : 0 ≤ K := diagFinTwo_nonneg (by norm_num) (by norm_num)
  have hs2_inv : ((Real.sqrt 2)⁻¹) ^ 2 = 2⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
  have hF : KFrame.IsParseval ℝ K F := by
    rw [KFrame.isParseval_iff]
    intro x
    rw [Fin.sum_univ_three, adjoint_diagFinTwo, norm_sq_finTwo]
    simp only [F, ContinuousLinearMap.diagFinTwo_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
    linear_combination (2 * x 1 ^ 2) * hs2_inv
  have hF0 : F 0 = WithLp.toLp 2 ![4, 0] := rfl
  have hF1 : F 1 = WithLp.toLp 2 ![0, (Real.sqrt 2)⁻¹] := rfl
  have hF2 : F 2 = WithLp.toLp 2 ![0, (Real.sqrt 2)⁻¹] := rfl
  have hd0 : canonicalKDual ℝ K F 0 = WithLp.toLp 2 ![1, 0] := by
    rw [canonicalKDual_diagFinTwo_apply (by norm_num) (by norm_num) hF 0, hF0]
    ext k; fin_cases k <;> simp
  have hd1 : canonicalKDual ℝ K F 1 = WithLp.toLp 2 ![0, (Real.sqrt 2)⁻¹] := by
    rw [canonicalKDual_diagFinTwo_apply (by norm_num) (by norm_num) hF 1, hF1]
    ext k; fin_cases k <;> simp
  have hd2 : canonicalKDual ℝ K F 2 = WithLp.toLp 2 ![0, (Real.sqrt 2)⁻¹] := by
    rw [canonicalKDual_diagFinTwo_apply (by norm_num) (by norm_num) hF 2, hF2]
    ext k; fin_cases k <;> simp
  have hp0 : ‖F 0‖ * ‖canonicalKDual ℝ K F 0‖ = 4 := by
    rw [hF0, hd0, norm_finTwo_first (by norm_num), norm_finTwo_first (by norm_num)]
    norm_num
  have hp1 : ‖F 1‖ * ‖canonicalKDual ℝ K F 1‖ = 2⁻¹ := by
    rw [hF1, hd1, norm_finTwo_second (by positivity), ← sq, hs2_inv]
  have hp2 : ‖F 2‖ * ‖canonicalKDual ℝ K F 2‖ = 2⁻¹ := by
    rw [hF2, hd2, norm_finTwo_second (by positivity), ← sq, hs2_inv]
  have hmax : canonicalOpNormMax ℝ K F = 4 := by
    rw [canonicalOpNormMax_def, opNormErrorOne_eq_sup']
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · revert i; refine forall_fin_three ?_ ?_ ?_
      · intro _; exact hp0.le
      · intro _; rw [hp1]; norm_num
      · intro _; rw [hp2]; norm_num
    · exact hp0 ▸ Finset.le_sup' (fun j : Fin 3 ↦ ‖F j‖ * ‖canonicalKDual ℝ K F j‖)
        (Finset.mem_univ (0 : Fin 3))
  have hmax_idx : canonicalOpNormMaxIndices ℝ K F = {0} := by
    ext i
    rw [mem_canonicalOpNormMaxIndices_iff, hmax, Finset.mem_singleton]
    revert i; refine forall_fin_three ?_ ?_ ?_
    · rw [hp0]; simp
    · rw [hp1]; norm_num
    · rw [hp2]; norm_num
  have hdisj : Disjoint (canonicalOpNormMaxSubspace ℝ K F) (canonicalOpNormSubSubspace ℝ K F) := by
    rw [Submodule.disjoint_def]
    intro v hv₁ hv₂
    have hv₁_coord : v 1 = 0 := by
      rw [canonicalOpNormMaxSubspace_def] at hv₁
      refine Submodule.span_induction (p := fun w _ ↦ w 1 = 0) ?_ ?_ ?_ ?_ hv₁
      · rintro x ⟨i, hi, rfl⟩
        rw [Finset.mem_coe, hmax_idx, Finset.mem_singleton] at hi
        subst hi
        rw [hF0]
        simp
      · simp
      · intro x y _ _ hx hy
        simp [hx, hy]
      · intro a x _ hx
        simp [hx]
    have hv₂_coord : v 0 = 0 := by
      rw [canonicalOpNormSubSubspace_def] at hv₂
      refine Submodule.span_induction (p := fun w _ ↦ w 0 = 0) ?_ ?_ ?_ ?_ hv₂
      · rintro x ⟨i, hi, rfl⟩
        rw [Finset.mem_coe, mem_canonicalOpNormSubIndices_iff, hmax] at hi
        revert hi; revert i; refine forall_fin_three ?_ ?_ ?_
        · intro hlt; linarith [hp0]
        · intro _; rw [hF1]; simp
        · intro _; rw [hF2]; simp
      · simp
      · intro x y _ _ hx hy
        simp [hx, hy]
      · intro a x _ hx
        simp [hx]
    ext k
    fin_cases k
    · exact hv₂_coord
    · exact hv₁_coord
  have hF0_ne : F 0 ≠ 0 := by
    intro h0
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    rw [hF0] at h
    simp at h
  have hlin : LinearIndependent ℝ (fun i : canonicalOpNormMaxIndices ℝ K F ↦ F i.1) :=
    linearIndependent_of_maxIndices_eq_singleton_zero hmax_idx hF0_ne
  have hcard : finrank ℝ (EuclideanSpace ℝ (Fin 2)) < Fintype.card (Fin 3) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
    decide
  exact ⟨K, F, hK, hF, hdisj, hlin, hcard,
    isOpNormOptimalDualOne_canonicalKDual_of_disjoint hF hdisj,
    uncountable_isOpNormOptimalDualOne_of_disjoint hF hdisj hlin hcard⟩

/-- Joint-hypothesis non-vacuity witness for
`unique_isOpNormOptimalDualOne_of_card_eq_finrank_of_range_eq_top` on `EuclideanSpace ℝ (Fin 2)`
with `ι = Fin 2` (`N = n = 2`) and `K = \mathrm{diag}(2, 1)`. -/
theorem opNormUniqueCardEqFinrank_witness :
    ∃ (K : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (F : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      0 ≤ K ∧
      KFrame.IsParseval ℝ K F ∧
      Fintype.card (Fin 2) = finrank ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      K.range = ⊤ ∧
      IsOpNormOptimalDualOne ℝ K F (canonicalKDual ℝ K F) ∧
      ∀ G, IsOpNormOptimalDualOne ℝ K F G → G = canonicalKDual ℝ K F := by
  let K : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.diagFinTwo 2 1
  let F : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![0, 1]]
  have hK : 0 ≤ K := diagFinTwo_nonneg (by norm_num) (by norm_num)
  have hF : KFrame.IsParseval ℝ K F := by
    rw [KFrame.isParseval_iff]
    intro x
    rw [Fin.sum_univ_two, adjoint_diagFinTwo, norm_sq_finTwo]
    simp only [F, ContinuousLinearMap.diagFinTwo_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    ring
  have hcard : Fintype.card (Fin 2) = finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [Fintype.card_fin, finrank_euclideanSpace_fin]
  have hrange : K.range = ⊤ := range_diagFinTwo_eq_top (by norm_num) (by norm_num)
  have huniq := (unique_isOpNormOptimalDualOne_of_card_eq_finrank_of_range_eq_top
    hF hcard hrange).2
  exact ⟨K, F, hK, hF, hcard, hrange, huniq.1, huniq.2⟩

/-- Joint-hypothesis non-vacuity witness for
`not_isOpNormOptimalDualOne_canonicalKDual_of_sum_smul_eq_zero` on `EuclideanSpace ℝ (Fin 2)`
with `ι = Fin 4` (`N = 4 > n = 2`) and `K = \mathrm{diag}(4, 1)`. -/
theorem opNormNotOptimalDep_witness :
    ∃ (K : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (F : Fin 4 → EuclideanSpace ℝ (Fin 2)),
      0 ≤ K ∧
      KFrame.IsParseval ℝ K F ∧
      LinearIndependent ℝ (fun i : canonicalOpNormMaxIndices ℝ K F ↦ F i.1) ∧
      (∃ c : Fin 4 → ℝ, (∀ i ∈ canonicalOpNormMaxIndices ℝ K F, c i ≠ 0) ∧
        ∑ i : Fin 4, c i • F i = 0) ∧
      ¬ IsOpNormOptimalDualOne ℝ K F (canonicalKDual ℝ K F) := by
  let K : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.diagFinTwo 4 1
  let F : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![2 * Real.sqrt 2, 0], WithLp.toLp 2 ![2, 0],
      WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![0, 1]]
  have hK : 0 ≤ K := diagFinTwo_nonneg (by norm_num) (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hF : KFrame.IsParseval ℝ K F := by
    rw [KFrame.isParseval_iff]
    intro x
    rw [Fin.sum_univ_four, adjoint_diagFinTwo, norm_sq_finTwo]
    simp only [F, ContinuousLinearMap.diagFinTwo_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
    linear_combination (4 * x 0 ^ 2) * hs2_sq
  have hF0 : F 0 = WithLp.toLp 2 ![2 * Real.sqrt 2, 0] := rfl
  have hF1 : F 1 = WithLp.toLp 2 ![2, 0] := rfl
  have hF2 : F 2 = WithLp.toLp 2 ![2, 0] := rfl
  have hF3 : F 3 = WithLp.toLp 2 ![0, 1] := rfl
  have hd0 : canonicalKDual ℝ K F 0 = WithLp.toLp 2 ![Real.sqrt 2 / 2, 0] := by
    rw [canonicalKDual_diagFinTwo_apply (by norm_num) (by norm_num) hF 0, hF0]
    ext k; fin_cases k <;> simp; ring
  have hd1 : canonicalKDual ℝ K F 1 = WithLp.toLp 2 ![1 / 2, 0] := by
    rw [canonicalKDual_diagFinTwo_apply (by norm_num) (by norm_num) hF 1, hF1]
    ext k; fin_cases k <;> simp; norm_num
  have hd2 : canonicalKDual ℝ K F 2 = WithLp.toLp 2 ![1 / 2, 0] := by
    rw [canonicalKDual_diagFinTwo_apply (by norm_num) (by norm_num) hF 2, hF2]
    ext k; fin_cases k <;> simp; norm_num
  have hd3 : canonicalKDual ℝ K F 3 = WithLp.toLp 2 ![0, 1] := by
    rw [canonicalKDual_diagFinTwo_apply (by norm_num) (by norm_num) hF 3, hF3]
    ext k; fin_cases k <;> simp
  have hp0 : ‖F 0‖ * ‖canonicalKDual ℝ K F 0‖ = 2 := by
    rw [hF0, hd0, norm_finTwo_first (by positivity), norm_finTwo_first (by positivity)]
    linear_combination hs2_sq
  have hp1 : ‖F 1‖ * ‖canonicalKDual ℝ K F 1‖ = 1 := by
    rw [hF1, hd1, norm_finTwo_first (by norm_num), norm_finTwo_first (by norm_num)]
    norm_num
  have hp2 : ‖F 2‖ * ‖canonicalKDual ℝ K F 2‖ = 1 := by
    rw [hF2, hd2, norm_finTwo_first (by norm_num), norm_finTwo_first (by norm_num)]
    norm_num
  have hp3 : ‖F 3‖ * ‖canonicalKDual ℝ K F 3‖ = 1 := by
    rw [hF3, hd3, norm_finTwo_second (by norm_num)]
    norm_num
  have hmax : canonicalOpNormMax ℝ K F = 2 := by
    rw [canonicalOpNormMax_def, opNormErrorOne_eq_sup']
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · revert i; refine forall_fin_four ?_ ?_ ?_ ?_
      · intro _; exact hp0.le
      · intro _; rw [hp1]; norm_num
      · intro _; rw [hp2]; norm_num
      · intro _; rw [hp3]; norm_num
    · exact hp0 ▸ Finset.le_sup' (fun j : Fin 4 ↦ ‖F j‖ * ‖canonicalKDual ℝ K F j‖)
        (Finset.mem_univ (0 : Fin 4))
  have hmax_idx : canonicalOpNormMaxIndices ℝ K F = {0} := by
    ext i
    rw [mem_canonicalOpNormMaxIndices_iff, hmax, Finset.mem_singleton]
    revert i; refine forall_fin_four ?_ ?_ ?_ ?_
    · rw [hp0]; simp
    · rw [hp1]; norm_num
    · rw [hp2]; norm_num
    · rw [hp3]; norm_num
  have hF0_ne : F 0 ≠ 0 := by
    intro h0
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    rw [hF0] at h
    simp at h
  have hlin : LinearIndependent ℝ (fun i : canonicalOpNormMaxIndices ℝ K F ↦ F i.1) :=
    linearIndependent_of_maxIndices_eq_singleton_zero hmax_idx hF0_ne
  have hdep : ∃ c : Fin 4 → ℝ,
      (∀ i ∈ canonicalOpNormMaxIndices ℝ K F, c i ≠ 0) ∧ ∑ i : Fin 4, c i • F i = 0 := by
    refine ⟨![1, -(Real.sqrt 2 / 2), -(Real.sqrt 2 / 2), 0], fun i hi ↦ ?_, ?_⟩
    · rw [hmax_idx, Finset.mem_singleton] at hi
      subst hi
      norm_num
    · rw [Fin.sum_univ_four]
      ext k
      fin_cases k <;> simp [F]; ring
  exact ⟨K, F, hK, hF, hlin, hdep,
    not_isOpNormOptimalDualOne_canonicalKDual_of_sum_smul_eq_zero hF hlin hdep⟩

/-- Joint-hypothesis non-vacuity witness for
`unique_isOpNormOptimalDualOne_canonicalKDual_iff` on `EuclideanSpace ℝ (Fin 2)` with
`ι = Fin 3` (`N = 3 > n = 2`) and `K = \mathrm{diag}(4, 1)`, where both `I_1` and `I_2` are
nonempty. -/
theorem opNormUniqueDisjoint_witness :
    ∃ (K : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (F : Fin 3 → EuclideanSpace ℝ (Fin 2)),
      K ≠ 0 ∧
      KFrame.IsParseval ℝ K F ∧
      (canonicalOpNormMaxIndices ℝ K F).Nonempty ∧
      (canonicalOpNormSubIndices ℝ K F).Nonempty ∧
      Disjoint (canonicalOpNormMaxSubspace ℝ K F) (canonicalOpNormSubSubspace ℝ K F) ∧
      LinearIndependent ℝ (fun i : canonicalOpNormSubIndices ℝ K F ↦ F i.1) ∧
      IsOpNormOptimalDualOne ℝ K F (canonicalKDual ℝ K F) ∧
      ∀ G, IsOpNormOptimalDualOne ℝ K F G → G = canonicalKDual ℝ K F := by
  let K : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.diagFinTwo 4 1
  let F : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![2 * Real.sqrt 2, 0], WithLp.toLp 2 ![2 * Real.sqrt 2, 0],
      WithLp.toLp 2 ![0, 1]]
  have hK0 : K ≠ 0 := by
    intro h0
    have h := congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      T (WithLp.toLp 2 ![0, 1]) 1) h0
    simp [K, ContinuousLinearMap.diagFinTwo_apply] at h
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hF : KFrame.IsParseval ℝ K F := by
    rw [KFrame.isParseval_iff]
    intro x
    rw [Fin.sum_univ_three, adjoint_diagFinTwo, norm_sq_finTwo]
    simp only [F, ContinuousLinearMap.diagFinTwo_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
    linear_combination (8 * x 0 ^ 2) * hs2_sq
  have hF0 : F 0 = WithLp.toLp 2 ![2 * Real.sqrt 2, 0] := rfl
  have hF1 : F 1 = WithLp.toLp 2 ![2 * Real.sqrt 2, 0] := rfl
  have hF2 : F 2 = WithLp.toLp 2 ![0, 1] := rfl
  have hd0 : canonicalKDual ℝ K F 0 = WithLp.toLp 2 ![Real.sqrt 2 / 2, 0] := by
    rw [canonicalKDual_diagFinTwo_apply (by norm_num) (by norm_num) hF 0, hF0]
    ext k; fin_cases k <;> simp; ring
  have hd1 : canonicalKDual ℝ K F 1 = WithLp.toLp 2 ![Real.sqrt 2 / 2, 0] := by
    rw [canonicalKDual_diagFinTwo_apply (by norm_num) (by norm_num) hF 1, hF1]
    ext k; fin_cases k <;> simp; ring
  have hd2 : canonicalKDual ℝ K F 2 = WithLp.toLp 2 ![0, 1] := by
    rw [canonicalKDual_diagFinTwo_apply (by norm_num) (by norm_num) hF 2, hF2]
    ext k; fin_cases k <;> simp
  have hp0 : ‖F 0‖ * ‖canonicalKDual ℝ K F 0‖ = 2 := by
    rw [hF0, hd0, norm_finTwo_first (by positivity), norm_finTwo_first (by positivity)]
    linear_combination hs2_sq
  have hp1 : ‖F 1‖ * ‖canonicalKDual ℝ K F 1‖ = 2 := by
    rw [hF1, hd1, norm_finTwo_first (by positivity), norm_finTwo_first (by positivity)]
    linear_combination hs2_sq
  have hp2 : ‖F 2‖ * ‖canonicalKDual ℝ K F 2‖ = 1 := by
    rw [hF2, hd2, norm_finTwo_second (by norm_num)]
    norm_num
  have hmax : canonicalOpNormMax ℝ K F = 2 := by
    rw [canonicalOpNormMax_def, opNormErrorOne_eq_sup']
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · revert i; refine forall_fin_three ?_ ?_ ?_
      · intro _; exact hp0.le
      · intro _; exact hp1.le
      · intro _; rw [hp2]; norm_num
    · exact hp0 ▸ Finset.le_sup' (fun j : Fin 3 ↦ ‖F j‖ * ‖canonicalKDual ℝ K F j‖)
        (Finset.mem_univ (0 : Fin 3))
  have hmax_ne : (canonicalOpNormMaxIndices ℝ K F).Nonempty :=
    ⟨0, mem_canonicalOpNormMaxIndices_iff.mpr (hp0.trans hmax.symm)⟩
  have hsub_idx : canonicalOpNormSubIndices ℝ K F = {2} := by
    ext i
    rw [mem_canonicalOpNormSubIndices_iff, hmax, Finset.mem_singleton]
    revert i; refine forall_fin_three ?_ ?_ ?_
    · rw [hp0]; simp
    · rw [hp1]; simp
    · rw [hp2]; simp
  have hsub_ne : (canonicalOpNormSubIndices ℝ K F).Nonempty := by
    rw [hsub_idx]
    exact Finset.singleton_nonempty 2
  have hdisj :
      Disjoint (canonicalOpNormMaxSubspace ℝ K F) (canonicalOpNormSubSubspace ℝ K F) := by
    rw [Submodule.disjoint_def]
    intro v hv₁ hv₂
    have hv₁_coord : v 1 = 0 := by
      rw [canonicalOpNormMaxSubspace_def] at hv₁
      refine Submodule.span_induction (p := fun w _ ↦ w 1 = 0) ?_ ?_ ?_ ?_ hv₁
      · rintro x ⟨i, hi, rfl⟩
        rw [Finset.mem_coe, mem_canonicalOpNormMaxIndices_iff, hmax] at hi
        revert hi; revert i; refine forall_fin_three ?_ ?_ ?_
        · intro _; rw [hF0]; simp
        · intro _; rw [hF1]; simp
        · intro heq; rw [hp2] at heq; norm_num at heq
      · simp
      · intro x y _ _ hx hy
        simp [hx, hy]
      · intro a x _ hx
        simp [hx]
    have hv₂_coord : v 0 = 0 := by
      rw [canonicalOpNormSubSubspace_def] at hv₂
      refine Submodule.span_induction (p := fun w _ ↦ w 0 = 0) ?_ ?_ ?_ ?_ hv₂
      · rintro x ⟨i, hi, rfl⟩
        rw [Finset.mem_coe, hsub_idx, Finset.mem_singleton] at hi
        subst hi
        rw [hF2]
        simp
      · simp
      · intro x y _ _ hx hy
        simp [hx, hy]
      · intro a x _ hx
        simp [hx]
    ext k
    fin_cases k
    · exact hv₂_coord
    · exact hv₁_coord
  have hF2_ne : F 2 ≠ 0 := by
    intro h0
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    rw [hF2] at h
    simp at h
  have hlin₂ : LinearIndependent ℝ (fun i : canonicalOpNormSubIndices ℝ K F ↦ F i.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hj2 : j.1 = 2 := Finset.mem_singleton.mp
      ((congrArg (fun s : Finset (Fin 3) ↦ j.1 ∈ s) hsub_idx).mp j.2)
    have hsum : ∑ i : canonicalOpNormSubIndices ℝ K F, c i • F i.1 = c j • F 2 := by
      rw [Finset.sum_eq_single j]
      · rw [hj2]
      · intro k _ hkj
        exfalso
        exact hkj (Subtype.ext ((Finset.mem_singleton.mp
          ((congrArg (fun s : Finset (Fin 3) ↦ k.1 ∈ s) hsub_idx).mp k.2)).trans hj2.symm))
      · intro hj_mem
        exact False.elim (hj_mem (Finset.mem_univ j))
    rw [hsum, smul_eq_zero] at hc
    exact hc.resolve_right hF2_ne
  have huniq := (unique_isOpNormOptimalDualOne_canonicalKDual_iff hK0 hF).mpr ⟨hdisj, hlin₂⟩
  exact ⟨K, F, hK0, hF, hmax_ne, hsub_ne, hdisj, hlin₂, huniq.1, huniq.2⟩

end JointWitnesses

end Papers.arxiv_2508_01964

end
