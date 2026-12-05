module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Hanke and Otmar Scherzer,
   "Addendum on data driven regularization by projection", arXiv:2508.07709 (v1),
   https://arxiv.org/abs/2508.07709. Original paper copyright (c) 2025 Martin Hanke and
   Otmar Scherzer, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0, see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2508_07709.Defs

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Module

/-!
# Sample Covariance Operator, Cameron–Martin Subspace, and Rank Dichotomy

Formalization of sample statistics, sample covariance operator `Γ_n`, quadratic form, kernel,
range, operator square root, discrete Cameron–Martin subspace identification, sharp rank bounds,
and empirical affine-subspace dichotomy for Martin Hanke and Otmar Scherzer, *Addendum on data
driven regularization by projection* (`arXiv:2508.07709v1`), over an arbitrary real inner product /
Hilbert space `X`:

1. **Sample mean, centered sample, and covariance identities**: linearity of `sampleMean` and
   `centeredSample`, zero-sum identity `∑ k, centeredSample x k = 0`,
   `centeredSubspace x ≤ colSpan x`, `TauCeti.centeredScatter` and quasimatrix factorizations,
   positivity, and symmetry.
2. **Quadratic form, kernel, and range**:
   `⟪u, sampleCovariance x u⟫_ℝ = (n : ℝ)⁻¹ * ∑ k, |⟪centeredSample x k, u⟫_ℝ| ^ 2`,
   `ker (sampleCovariance x) = (centeredSubspace x)ᗮ`, and
   `range (sampleCovariance x) = centeredSubspace x`.
3. **Sharp rank bounds and affine-subspace dichotomy**: for `1 ≤ n`,
   `sampleRank x - 1 ≤ covarianceRank x ≤ min (sampleRank x) (n - 1)`, characterizations of
   `covarianceRank x = sampleRank x` and `covarianceRank x + 1 = sampleRank x`, dichotomy for
   `empiricalAffineSubspace x = sampleMean x +ᵥ centeredSubspace x`, and two-sample specialization.
4. **Operator square root and Cameron–Martin subspace**: on a complete real Hilbert space (`1 ≤ n`),
   `ker (CFC.sqrt (sampleCovariance x)) = (centeredSubspace x)ᗮ`,
   `range (CFC.sqrt (sampleCovariance x)) = centeredSubspace x`, and
   `centeredSubspace x = (sampleCovariance x).cameronMartinSpace`.

## Source correspondence (`HanSch25.tex`, `arXiv:2508.07709v1`)

- Section 3 (`\label{Sec:Bayes}`): `\label{eq:cov}` (`map_sampleMean`, `sum_centeredSample_eq_zero`,
  `range_sqrt_sampleCovariance`, `centeredSubspace_eq_cameronMartinSpace`), `\label{eq:rankGamma}`
  (`rank_sampleCovariance_bounds`, `covarianceRank_eq_sampleRank_iff`,
  `covarianceRank_add_one_eq_sampleRank_iff`, `empiricalAffineSubspace_dichotomy`), and
  `\label{Fig1}` (`two_independent_samples_dichotomy`).
- Appendix A (`\label{Sec:Appendix}`, lines 827–852, 871): `inner_sampleCovariance_self`,
  `inner_sampleCovariance_self_eq_zero_iff`, `ker_sampleCovariance`, `range_sampleCovariance`,
  `covarianceRank_eq_finrank_centeredSubspace`, `not_linearIndependent_centeredSample`,
  `centeredSubspace_sup_span_sampleMean`, `rank_sampleCovariance_bounds`,
  `covarianceRank_eq_sub_one_of_sampleRank_eq`,
  `covarianceRank_eq_sampleRank_of_sampleMean_eq_zero`.
-/

public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2508_07709

/-! ### 1. Sample Mean, Centered Sample, and Sample Covariance Operator -/

section SampleCovariance

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The empirical mean `sampleMean x` agrees with `TauCeti.finiteMean ℝ x`. -/
theorem sampleMean_eq_finiteMean {n : ℕ} (x : Fin n → X) :
    sampleMean x = TauCeti.finiteMean ℝ x := by
  rw [sampleMean_def, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin]

/-- The sum of the sample vectors equals `n` times `sampleMean x`. -/
theorem sum_eq_smul_sampleMean {n : ℕ} (x : Fin n → X) :
    ∑ k, x k = (n : ℝ) • sampleMean x := by
  simpa only [sampleMean_eq_finiteMean, Fintype.card_fin] using
    TauCeti.sum_eq_card_smul_finiteMean (R := ℝ) x

/-- Every `ℝ`-linear (in particular continuous linear) map commutes with `sampleMean`. -/
theorem map_sampleMean {Y F : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FunLike F X Y] [LinearMapClass F ℝ X Y] (K : F) {n : ℕ} (x : Fin n → X) :
    K (sampleMean x) = sampleMean (K ∘ x) := by
  simp only [sampleMean_def, map_smul, map_sum, Function.comp_apply]

/-- The centered sample vectors always sum to zero (`∑ k, (x k - sampleMean x) = 0`). -/
theorem sum_centeredSample_eq_zero {n : ℕ} (x : Fin n → X) :
    ∑ k, centeredSample x k = 0 := by
  simpa only [centeredSample_apply, sampleMean_eq_finiteMean] using
    TauCeti.sum_sub_finiteMean (R := ℝ) x

/-- When the sample mean vanishes, centering leaves the sample unchanged. -/
theorem centeredSample_eq_self_of_sampleMean_eq_zero {n : ℕ} {x : Fin n → X}
    (h0 : sampleMean x = 0) : centeredSample x = x := by
  ext k; simp [h0]

/-- Every `ℝ`-linear map commutes with sample centering. -/
theorem map_centeredSample {Y F : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FunLike F X Y] [LinearMapClass F ℝ X Y] (K : F) {n : ℕ} (x : Fin n → X) :
    K ∘ centeredSample x = centeredSample (K ∘ x) := by
  ext k; simp [map_sub, map_sampleMean]

/-- The sample mean `sampleMean x` belongs to the uncentered sample span `colSpan x`. -/
theorem sampleMean_mem_colSpan {n : ℕ} (x : Fin n → X) :
    sampleMean x ∈ HilbertQuasimatrix.colSpan x := by
  rw [sampleMean_def]
  exact Submodule.smul_mem _ _
    (Submodule.sum_mem _ fun k _ ↦ HilbertQuasimatrix.mem_colSpan_self x k)

/-- The centered subspace `centeredSubspace x` is contained in the sample span `colSpan x`. -/
theorem centeredSubspace_le_colSpan {n : ℕ} (x : Fin n → X) :
    centeredSubspace x ≤ HilbertQuasimatrix.colSpan x := by
  rw [centeredSubspace_eq_span, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  rw [centeredSample_apply]
  exact Submodule.sub_mem _ (HilbertQuasimatrix.mem_colSpan_self x k) (sampleMean_mem_colSpan x)

/-- When the sample mean vanishes, `centeredSubspace x` coincides with `colSpan x`. -/
theorem centeredSubspace_eq_colSpan_of_sampleMean_eq_zero {n : ℕ} {x : Fin n → X}
    (h0 : sampleMean x = 0) : centeredSubspace x = HilbertQuasimatrix.colSpan x := by
  rw [centeredSubspace_def, centeredSample_eq_self_of_sampleMean_eq_zero h0]

/-- `sampleCovariance x` is `(n : ℝ)⁻¹` times `TauCeti.centeredScatter ℝ x`. -/
theorem sampleCovariance_eq_smul_centeredScatter {n : ℕ} (x : Fin n → X) :
    sampleCovariance x = (n : ℝ)⁻¹ • TauCeti.centeredScatter ℝ x := by
  rw [sampleCovariance_def, TauCeti.centeredScatter_def]
  simp only [centeredSample_apply, sampleMean_eq_finiteMean]

/-- Factorization of `sampleCovariance x` through the quasimatrix synthesis and analysis operators
of `centeredSample x`. -/
theorem sampleCovariance_eq_smul_synthesisCLM_comp_analysisCLM {n : ℕ} (x : Fin n → X) :
    sampleCovariance x =
      (n : ℝ)⁻¹ • (HilbertQuasimatrix.synthesisCLM (centeredSample x) ∘L
        HilbertQuasimatrix.analysisCLM (centeredSample x)) := by
  ext u; simp

/-- The sample covariance operator is positive semidefinite. -/
theorem isPositive_sampleCovariance {n : ℕ} (x : Fin n → X) :
    (sampleCovariance x).IsPositive := by
  rw [sampleCovariance_eq_smul_centeredScatter]
  exact (TauCeti.isPositive_centeredScatter x).smul_of_nonneg (by positivity)

/-- The sample covariance operator is symmetric. -/
theorem isSymmetric_sampleCovariance {n : ℕ} (x : Fin n → X) :
    (sampleCovariance x : X →ₗ[ℝ] X).IsSymmetric :=
  (isPositive_sampleCovariance x).isSymmetric

/-! ### 2. Quadratic Form, Kernel, and Range of the Sample Covariance Operator -/

/-- Quadratic form of the sample covariance operator:
`⟪u, sampleCovariance x u⟫_ℝ = (n : ℝ)⁻¹ * ∑ k, |⟪centeredSample x k, u⟫_ℝ| ^ 2`. -/
theorem inner_sampleCovariance_self {n : ℕ} (x : Fin n → X) (u : X) :
    ⟪u, sampleCovariance x u⟫_ℝ = (n : ℝ)⁻¹ * ∑ k, |⟪centeredSample x k, u⟫_ℝ| ^ 2 := by
  rw [real_inner_comm, sampleCovariance_eq_smul_centeredScatter, smul_apply,
    real_inner_smul_left]
  have hre := TauCeti.re_inner_centeredScatter_apply_self (𝕜 := ℝ) x u
  simp only [RCLike.re_to_real, Real.norm_eq_abs, ← sampleMean_eq_finiteMean,
    ← centeredSample_apply] at hre
  rw [hre]

/-- Nonnegativity of the quadratic form `0 ≤ ⟪u, sampleCovariance x u⟫_ℝ`. -/
theorem inner_sampleCovariance_self_nonneg {n : ℕ} (x : Fin n → X) (u : X) :
    0 ≤ ⟪u, sampleCovariance x u⟫_ℝ :=
  (isPositive_sampleCovariance x).inner_nonneg_right u

/-- For `1 ≤ n`, the quadratic form `⟪u, sampleCovariance x u⟫_ℝ` vanishes if and only if `u` is
orthogonal to `centeredSubspace x`. -/
theorem inner_sampleCovariance_self_eq_zero_iff {n : ℕ} {x : Fin n → X}
    (hn : 1 ≤ n) (u : X) :
    ⟪u, sampleCovariance x u⟫_ℝ = 0 ↔ u ∈ (centeredSubspace x)ᗮ := by
  have hn_ne : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  rw [inner_sampleCovariance_self, mul_eq_zero, or_iff_right hn_ne,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  constructor
  · intro h
    rw [centeredSubspace_eq_span, Submodule.mem_orthogonal]
    intro v hv
    induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨k, rfl⟩ := hw
      exact abs_eq_zero.mp (sq_eq_zero_iff.mp (h k (Finset.mem_univ k)))
    | zero => exact inner_zero_left u
    | add y z _ _ hy hz => rw [inner_add_left, hy, hz, add_zero]
    | smul c y _ hy => rw [inner_smul_left, hy, mul_zero]
  · intro hu k _
    have hk : ⟪centeredSample x k, u⟫_ℝ = 0 :=
      ((centeredSubspace x).mem_orthogonal u).mp hu (centeredSample x k)
        (mem_centeredSubspace_centeredSample x k)
    rw [hk]
    simp

/-- For `1 ≤ n`, the kernel of `sampleCovariance x` is `(centeredSubspace x)ᗮ`. -/
theorem ker_sampleCovariance {n : ℕ} {x : Fin n → X} (hn : 1 ≤ n) :
    LinearMap.ker (sampleCovariance x : X →ₗ[ℝ] X) = (centeredSubspace x)ᗮ := by
  ext u
  constructor
  · intro hu
    have hu0 : sampleCovariance x u = 0 := LinearMap.mem_ker.mp hu
    rw [← inner_sampleCovariance_self_eq_zero_iff hn u, hu0, inner_zero_right]
  · intro hu
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sampleCovariance_apply]
    have hzero : ∀ k : Fin n, ⟪x k - sampleMean x, u⟫_ℝ = 0 := fun k ↦ by
      rw [← centeredSample_apply]
      exact ((centeredSubspace x).mem_orthogonal u).mp hu (centeredSample x k)
        (mem_centeredSubspace_centeredSample x k)
    simp [hzero]

/-- For `1 ≤ n`, the range of `sampleCovariance x` equals `centeredSubspace x`. -/
theorem range_sampleCovariance {n : ℕ} {x : Fin n → X} (hn : 1 ≤ n) :
    LinearMap.range (sampleCovariance x : X →ₗ[ℝ] X) = centeredSubspace x := by
  refine le_antisymm (range_sampleCovariance_le x) ?_
  let E := centeredSubspace x
  let f : E →ₗ[ℝ] E :=
    ((sampleCovariance x : X →ₗ[ℝ] X).comp E.subtype).codRestrict E fun u ↦
      range_sampleCovariance_le x ⟨u.1, rfl⟩
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    have hu_ker : u.1 ∈ LinearMap.ker (sampleCovariance x : X →ₗ[ℝ] X) := by
      rw [LinearMap.mem_ker]
      exact congrArg Subtype.val (LinearMap.mem_ker.mp hu)
    rw [ker_sampleCovariance hn] at hu_ker
    exact Subtype.ext (inner_self_eq_zero.mp ((E.mem_orthogonal u.1).mp hu_ker u.1 u.2))
  intro w hw
  obtain ⟨u, hu⟩ := LinearMap.surjective_of_injective hinj ⟨w, hw⟩
  exact ⟨u.1, congrArg Subtype.val hu⟩

/-! ### 3. Sharp Rank Bounds and Empirical Affine-Subspace Dichotomy -/

/-- For `1 ≤ n`, `covarianceRank x` equals `finrank ℝ (centeredSubspace x)`. -/
theorem covarianceRank_eq_finrank_centeredSubspace {n : ℕ} {x : Fin n → X} (hn : 1 ≤ n) :
    covarianceRank x = Module.finrank ℝ (centeredSubspace x) := by
  rw [covarianceRank_def, range_sampleCovariance hn]

/-- The uncentered sample span `colSpan x` decomposes as the join of `centeredSubspace x` and the
one-vector span `Submodule.span ℝ {sampleMean x}`. -/
theorem centeredSubspace_sup_span_sampleMean {n : ℕ} (x : Fin n → X) :
    centeredSubspace x ⊔ Submodule.span ℝ {sampleMean x} = HilbertQuasimatrix.colSpan x := by
  refine le_antisymm
    (sup_le (centeredSubspace_le_colSpan x)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (sampleMean_mem_colSpan x))) ?_
  rw [HilbertQuasimatrix.colSpan_def, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  have hk : x k = centeredSample x k + sampleMean x := by rw [centeredSample_apply, sub_add_cancel]
  rw [hk]
  exact Submodule.add_mem_sup (mem_centeredSubspace_centeredSample x k)
    (Submodule.mem_span_singleton_self (sampleMean x))

/-- The centered subspace equals `colSpan x` if and only if `sampleMean x ∈ centeredSubspace x`. -/
theorem centeredSubspace_eq_colSpan_iff {n : ℕ} (x : Fin n → X) :
    centeredSubspace x = HilbertQuasimatrix.colSpan x ↔ sampleMean x ∈ centeredSubspace x := by
  constructor
  · intro h; rw [h]; exact sampleMean_mem_colSpan x
  · intro hmem
    rw [← centeredSubspace_sup_span_sampleMean x]
    exact (sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hmem)).symm

/-- For `1 ≤ n`, the centered sample family `centeredSample x` is linearly dependent because its
elements sum to zero. -/
theorem not_linearIndependent_centeredSample {n : ℕ} {x : Fin n → X} (hn : 1 ≤ n) :
    ¬ LinearIndependent ℝ (centeredSample x) := by
  intro hli
  exact one_ne_zero (Fintype.linearIndependent_iff.mp hli (fun _ ↦ (1 : ℝ))
    (by simpa only [one_smul] using sum_centeredSample_eq_zero x) ⟨0, hn⟩)

/-- For `1 ≤ n`, the dimension of `centeredSubspace x` is at most `n - 1`. -/
theorem finrank_centeredSubspace_le_sub_one {n : ℕ} {x : Fin n → X} (hn : 1 ≤ n) :
    Module.finrank ℝ (centeredSubspace x) ≤ n - 1 := by
  let k₀ : Fin n := ⟨0, hn⟩
  let s : Finset (Fin n) := Finset.univ.erase k₀
  let y : {j : Fin n // j ∈ s} → X := fun j ↦ centeredSample x j.1
  have hle : centeredSubspace x ≤ Submodule.span ℝ (Set.range y) := by
    rw [centeredSubspace_eq_span, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    by_cases hk : k = k₀
    · subst hk
      have hsum : centeredSample x k₀ + ∑ j ∈ s, centeredSample x j = 0 :=
        (Finset.add_sum_erase Finset.univ (centeredSample x) (Finset.mem_univ k₀)).trans
          (sum_centeredSample_eq_zero x)
      rw [eq_neg_of_add_eq_zero_left hsum]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj ↦ Submodule.subset_span ⟨⟨j, hj⟩,
        rfl⟩)
    · exact Submodule.subset_span ⟨⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩, rfl⟩
  have hdim_y : Module.finrank ℝ (Submodule.span ℝ (Set.range y)) ≤ n - 1 := by
    refine (finrank_range_le_card (R := ℝ) y).trans ?_
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_fin]
  have := FiniteDimensional.span_of_finite ℝ (Set.finite_range y)
  exact (Submodule.finrank_mono hle).trans hdim_y

/-- The dimension of `centeredSubspace x` never exceeds `sampleRank x`. -/
theorem finrank_centeredSubspace_le_sampleRank {n : ℕ} (x : Fin n → X) :
    Module.finrank ℝ (centeredSubspace x) ≤ sampleRank x := by
  rw [sampleRank_def]
  exact Submodule.finrank_mono (centeredSubspace_le_colSpan x)

private lemma finrank_centeredSubspace_add_one_of_notMem {n : ℕ} {x : Fin n → X}
    (hnot : sampleMean x ∉ centeredSubspace x) :
    Module.finrank ℝ (centeredSubspace x) + 1 = sampleRank x := by
  have hm_ne : sampleMean x ≠ 0 := fun h0 ↦ hnot (h0 ▸ Submodule.zero_mem _)
  let M : Submodule ℝ X := Submodule.span ℝ {sampleMean x}
  have := FiniteDimensional.span_of_finite ℝ (Set.finite_singleton (sampleMean x))
  have hM_dim : Module.finrank ℝ M = 1 := finrank_span_singleton hm_ne
  have hinf : (centeredSubspace x ⊓ M : Submodule ℝ X) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    obtain ⟨hwE, c, rfl⟩ := (Submodule.mem_inf.mp hw).imp id Submodule.mem_span_singleton.mp
    obtain rfl | hc := eq_or_ne c 0
    · simp
    · exact False.elim (hnot ((Submodule.smul_mem_iff _ hc).mp hwE))
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (centeredSubspace x) M
  rw [centeredSubspace_sup_span_sampleMean x, hinf, finrank_bot, add_zero, hM_dim,
    ← sampleRank_def] at hsup
  exact hsup.symm

/-- For `1 ≤ n`, either `covarianceRank x = sampleRank x` (when `sampleMean x ∈ centeredSubspace x`)
or `covarianceRank x + 1 = sampleRank x` (when `sampleMean x ∉ centeredSubspace x`). -/
theorem covarianceRank_eq_or_add_one_eq_sampleRank {n : ℕ} {x : Fin n → X} (hn : 1 ≤ n) :
    covarianceRank x = sampleRank x ∨ covarianceRank x + 1 = sampleRank x := by
  rw [covarianceRank_eq_finrank_centeredSubspace hn]
  by_cases hmem : sampleMean x ∈ centeredSubspace x
  · exact Or.inl (by rw [(centeredSubspace_eq_colSpan_iff x).mpr hmem, sampleRank_def])
  · exact Or.inr (finrank_centeredSubspace_add_one_of_notMem hmem)

/-- Sharp integer rank bounds for the sample covariance operator (`1 ≤ n`):
`sampleRank x - 1 ≤ covarianceRank x ≤ min (sampleRank x) (n - 1)` in `ℤ`. -/
theorem rank_sampleCovariance_bounds {n : ℕ} {x : Fin n → X} (hn : 1 ≤ n) :
    (sampleRank x : ℤ) - 1 ≤ (covarianceRank x : ℤ) ∧
      (covarianceRank x : ℤ) ≤ min (sampleRank x : ℤ) ((n : ℤ) - 1) := by
  have hdic := covarianceRank_eq_or_add_one_eq_sampleRank (x := x) hn
  have hle_n : covarianceRank x ≤ n - 1 := by
    rw [covarianceRank_eq_finrank_centeredSubspace hn]
    exact finrank_centeredSubspace_le_sub_one hn
  omega

/-- Natural-number corollary of `rank_sampleCovariance_bounds` for `1 ≤ n`. -/
theorem rank_sampleCovariance_bounds_nat {n : ℕ} {x : Fin n → X} (hn : 1 ≤ n) :
    sampleRank x - 1 ≤ covarianceRank x ∧ covarianceRank x ≤ min (sampleRank x) (n - 1) := by
  have hb := rank_sampleCovariance_bounds (x := x) hn; omega

/-- Full-rank sample specialization: if `1 ≤ n` and `sampleRank x = n`, then
`covarianceRank x = n - 1`. -/
theorem covarianceRank_eq_sub_one_of_sampleRank_eq {n : ℕ} {x : Fin n → X}
    (hn : 1 ≤ n) (hfull : sampleRank x = n) : covarianceRank x = n - 1 := by
  have hb := rank_sampleCovariance_bounds (x := x) hn; omega

/-- A linearly independent sample `x : Fin n → X` has full sample rank `sampleRank x = n`. -/
theorem sampleRank_eq_of_linearIndependent {n : ℕ} {x : Fin n → X}
    (hx : LinearIndependent ℝ x) : sampleRank x = n := by
  rw [sampleRank_def, HilbertQuasimatrix.colSpan_def, finrank_span_eq_card hx, Fintype.card_fin]

/-- For a linearly independent sample `x : Fin n → X` with `1 ≤ n`, `covarianceRank x = n - 1`. -/
theorem covarianceRank_eq_sub_one_of_linearIndependent {n : ℕ} {x : Fin n → X}
    (hn : 1 ≤ n) (hx : LinearIndependent ℝ x) : covarianceRank x = n - 1 :=
  covarianceRank_eq_sub_one_of_sampleRank_eq hn (sampleRank_eq_of_linearIndependent hx)

/-- Zero-mean specialization: if `1 ≤ n` and `sampleMean x = 0`, then
`covarianceRank x = sampleRank x`. -/
theorem covarianceRank_eq_sampleRank_of_sampleMean_eq_zero {n : ℕ} {x : Fin n → X}
    (hn : 1 ≤ n) (h0 : sampleMean x = 0) : covarianceRank x = sampleRank x := by
  rw [covarianceRank_eq_finrank_centeredSubspace hn,
    centeredSubspace_eq_colSpan_of_sampleMean_eq_zero h0, sampleRank_def]

/-- Exact characterization of `p' = p` (`1 ≤ n`): `covarianceRank x = sampleRank x` if and only if
`sampleMean x ∈ centeredSubspace x`. -/
theorem covarianceRank_eq_sampleRank_iff {n : ℕ} {x : Fin n → X} (hn : 1 ≤ n) :
    covarianceRank x = sampleRank x ↔ sampleMean x ∈ centeredSubspace x := by
  rw [covarianceRank_eq_finrank_centeredSubspace hn]
  constructor
  · intro heq; by_contra hnot; have hadd := finrank_centeredSubspace_add_one_of_notMem hnot; omega
  · intro hmem; rw [(centeredSubspace_eq_colSpan_iff x).mpr hmem, sampleRank_def]

/-- For `1 ≤ n`, `covarianceRank x = sampleRank x` if and only if
`centeredSubspace x = HilbertQuasimatrix.colSpan x`. -/
theorem covarianceRank_eq_sampleRank_iff_centeredSubspace_eq_colSpan {n : ℕ} {x : Fin n → X}
    (hn : 1 ≤ n) :
    covarianceRank x = sampleRank x ↔ centeredSubspace x = HilbertQuasimatrix.colSpan x := by
  rw [covarianceRank_eq_sampleRank_iff hn, centeredSubspace_eq_colSpan_iff]

/-- Exact characterization of `p' = p - 1` (`1 ≤ n`): `covarianceRank x + 1 = sampleRank x` if and
only if `sampleMean x ∉ centeredSubspace x`. -/
theorem covarianceRank_add_one_eq_sampleRank_iff {n : ℕ} {x : Fin n → X} (hn : 1 ≤ n) :
    covarianceRank x + 1 = sampleRank x ↔ sampleMean x ∉ centeredSubspace x := by
  constructor
  · intro hadd hmem; have heq := (covarianceRank_eq_sampleRank_iff hn).mpr hmem; omega
  · intro hnot
    rw [covarianceRank_eq_finrank_centeredSubspace hn]
    exact finrank_centeredSubspace_add_one_of_notMem hnot

/-- For `1 ≤ n`, the direction of `empiricalAffineSubspace x` has dimension `covarianceRank x`. -/
theorem finrank_direction_empiricalAffineSubspace {n : ℕ} {x : Fin n → X} (hn : 1 ≤ n) :
    Module.finrank ℝ (empiricalAffineSubspace x).direction = covarianceRank x := by
  rw [direction_empiricalAffineSubspace, covarianceRank_eq_finrank_centeredSubspace hn]

/-- The sample mean belongs to `empiricalAffineSubspace x`. -/
theorem sampleMean_mem_empiricalAffineSubspace {n : ℕ} (x : Fin n → X) :
    sampleMean x ∈ empiricalAffineSubspace x := by
  rw [empiricalAffineSubspace_def]; exact AffineSubspace.self_mem_mk' _ _

/-- Every sample point `x k` belongs to `empiricalAffineSubspace x`. -/
theorem mem_empiricalAffineSubspace_self {n : ℕ} {x : Fin n → X} (k : Fin n) :
    x k ∈ empiricalAffineSubspace x := by
  rw [mem_empiricalAffineSubspace_iff, ← centeredSample_apply]
  exact mem_centeredSubspace_centeredSample x k

/-- As a set, `empiricalAffineSubspace x` is always contained in the sample subspace `colSpan x`. -/
theorem empiricalAffineSubspace_subset_colSpan {n : ℕ} (x : Fin n → X) :
    (empiricalAffineSubspace x : Set X) ⊆ (HilbertQuasimatrix.colSpan x : Set X) := by
  intro u hu
  have huX := centeredSubspace_le_colSpan x ((mem_empiricalAffineSubspace_iff x u).mp hu)
  have hadd := Submodule.add_mem _ huX (sampleMean_mem_colSpan x)
  rwa [sub_add_cancel] at hadd

/-- The empirical affine subspace `empiricalAffineSubspace x` coincides with `colSpan x` if and
only if `sampleMean x ∈ centeredSubspace x`. -/
theorem empiricalAffineSubspace_eq_colSpan_iff {n : ℕ} (x : Fin n → X) :
    (empiricalAffineSubspace x : Set X) = (HilbertQuasimatrix.colSpan x : Set X) ↔
      sampleMean x ∈ centeredSubspace x := by
  constructor
  · intro heq
    have h0 : (0 : X) ∈ (empiricalAffineSubspace x : Set X) := heq ▸ Submodule.zero_mem _
    exact (Submodule.neg_mem_iff _).mp
      (by simpa only [zero_sub] using (mem_empiricalAffineSubspace_iff x 0).mp h0)
  · intro hmem
    refine Set.Subset.antisymm (empiricalAffineSubspace_subset_colSpan x) fun u hu ↦ ?_
    change u ∈ empiricalAffineSubspace x
    rw [mem_empiricalAffineSubspace_iff, (centeredSubspace_eq_colSpan_iff x).mpr hmem]
    exact Submodule.sub_mem _ hu (sampleMean_mem_colSpan x)

/-- The empirical affine subspace is a strict subset of `colSpan x` if and only if
`sampleMean x ∉ centeredSubspace x`. -/
theorem empiricalAffineSubspace_ssubset_colSpan_iff {n : ℕ} (x : Fin n → X) :
    (empiricalAffineSubspace x : Set X) ⊂ (HilbertQuasimatrix.colSpan x : Set X) ↔
      sampleMean x ∉ centeredSubspace x := by
  rw [Set.ssubset_iff_subset_ne, and_iff_right (empiricalAffineSubspace_subset_colSpan x),
    ne_eq, empiricalAffineSubspace_eq_colSpan_iff]

/-- For `1 ≤ n`, `covarianceRank x = sampleRank x` if and only if `empiricalAffineSubspace x`
coincides with `colSpan x`. -/
theorem covarianceRank_eq_sampleRank_iff_empiricalAffineSubspace_eq_colSpan
    {n : ℕ} {x : Fin n → X} (hn : 1 ≤ n) :
    covarianceRank x = sampleRank x ↔
      (empiricalAffineSubspace x : Set X) = (HilbertQuasimatrix.colSpan x : Set X) := by
  rw [covarianceRank_eq_sampleRank_iff hn, empiricalAffineSubspace_eq_colSpan_iff]

/-- For `1 ≤ n`, `covarianceRank x + 1 = sampleRank x` if and only if `empiricalAffineSubspace x`
is a proper affine subset of `colSpan x`. -/
theorem covarianceRank_add_one_eq_sampleRank_iff_empiricalAffineSubspace_ssubset_colSpan
    {n : ℕ} {x : Fin n → X} (hn : 1 ≤ n) :
    covarianceRank x + 1 = sampleRank x ↔
      (empiricalAffineSubspace x : Set X) ⊂ (HilbertQuasimatrix.colSpan x : Set X) := by
  rw [covarianceRank_add_one_eq_sampleRank_iff hn, empiricalAffineSubspace_ssubset_colSpan_iff]

/-- Affine-subspace dichotomy (`1 ≤ n`): `empiricalAffineSubspace x` either equals `colSpan x`
(with `covarianceRank x = sampleRank x`) or is a proper affine subspace of `colSpan x` of
codimension one (with `finrank ℝ (empiricalAffineSubspace x).direction + 1 = sampleRank x`). -/
theorem empiricalAffineSubspace_dichotomy {n : ℕ} {x : Fin n → X} (hn : 1 ≤ n) :
    ((empiricalAffineSubspace x : Set X) = (HilbertQuasimatrix.colSpan x : Set X) ∧
        covarianceRank x = sampleRank x) ∨
      ((empiricalAffineSubspace x : Set X) ⊂ (HilbertQuasimatrix.colSpan x : Set X) ∧
        covarianceRank x + 1 = sampleRank x ∧
        Module.finrank ℝ (empiricalAffineSubspace x).direction + 1 = sampleRank x) := by
  by_cases hmem : sampleMean x ∈ centeredSubspace x
  · exact Or.inl ⟨(empiricalAffineSubspace_eq_colSpan_iff x).mpr hmem,
      (covarianceRank_eq_sampleRank_iff hn).mpr hmem⟩
  · refine Or.inr ⟨(empiricalAffineSubspace_ssubset_colSpan_iff x).mpr hmem,
      (covarianceRank_add_one_eq_sampleRank_iff hn).mpr hmem, ?_⟩
    rw [finrank_direction_empiricalAffineSubspace hn]
    exact (covarianceRank_add_one_eq_sampleRank_iff hn).mpr hmem

/-- Two linearly independent samples `x : Fin 2 → X` span a two-dimensional subspace
(`sampleRank x = 2`) while `covarianceRank x = 1`, `sampleMean x ∉ centeredSubspace x`, and
`empiricalAffineSubspace x` is a proper one-dimensional affine subspace of `colSpan x`. -/
theorem two_independent_samples_dichotomy {x : Fin 2 → X} (hx : LinearIndependent ℝ x) :
    sampleRank x = 2 ∧
      covarianceRank x = 1 ∧
      sampleMean x ∉ centeredSubspace x ∧
      (empiricalAffineSubspace x : Set X) ⊂ (HilbertQuasimatrix.colSpan x : Set X) := by
  have hn : 1 ≤ 2 := by decide
  have hnot : sampleMean x ∉ centeredSubspace x :=
    (covarianceRank_add_one_eq_sampleRank_iff hn).mp
      (by rw [covarianceRank_eq_sub_one_of_linearIndependent hn hx,
        sampleRank_eq_of_linearIndependent hx])
  exact ⟨sampleRank_eq_of_linearIndependent hx,
    covarianceRank_eq_sub_one_of_linearIndependent hn hx,
    hnot, (empiricalAffineSubspace_ssubset_colSpan_iff x).mpr hnot⟩

end SampleCovariance

/-! ### 4. Operator Square Root and Cameron–Martin Subspace -/

section CompleteHilbertSpace

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- On a complete real Hilbert space, `sampleCovariance x` is self-adjoint. -/
theorem isSelfAdjoint_sampleCovariance {n : ℕ} (x : Fin n → X) :
    IsSelfAdjoint (sampleCovariance x) :=
  (isPositive_sampleCovariance x).isSelfAdjoint

/-- For `1 ≤ n` on a complete real Hilbert space, the kernel of `CFC.sqrt (sampleCovariance x)`
equals `(centeredSubspace x)ᗮ`. -/
theorem ker_sqrt_sampleCovariance {n : ℕ} {x : Fin n → X} (hn : 1 ≤ n) :
    LinearMap.ker ((CFC.sqrt (sampleCovariance x) : X →L[ℝ] X) : X →ₗ[ℝ] X) =
      (centeredSubspace x)ᗮ := by
  have hnonneg : 0 ≤ sampleCovariance x :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_sampleCovariance x)
  ext u
  rw [LinearMap.mem_ker, ← inner_self_eq_zero (𝕜 := ℝ), ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.inner_sqrt_apply_sqrt_apply_eq_inner hnonneg,
    real_inner_comm, inner_sampleCovariance_self_eq_zero_iff hn]

/-- On a complete real Hilbert space (`1 ≤ n`), the range of `CFC.sqrt (sampleCovariance x)`
coincides with `centeredSubspace x`. -/
theorem range_sqrt_sampleCovariance {n : ℕ} {x : Fin n → X} (hn : 1 ≤ n) :
    LinearMap.range ((CFC.sqrt (sampleCovariance x) : X →L[ℝ] X) : X →ₗ[ℝ] X) =
      centeredSubspace x := by
  let T := sampleCovariance x
  let S := CFC.sqrt T
  have hT_nonneg : 0 ≤ T :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_sampleCovariance x)
  have hS_pos : S.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg T)
  have hSS : S * S = T := CFC.sqrt_mul_sqrt_self T hT_nonneg
  refine le_antisymm ?_ ?_
  · rw [← (centeredSubspace x).orthogonal_orthogonal]
    rintro _ ⟨u, rfl⟩
    rw [Submodule.mem_orthogonal]
    intro z hz
    have hzS : S z = 0 := LinearMap.mem_ker.mp ((ker_sqrt_sampleCovariance (x := x) hn).symm ▸ hz)
    change ⟪z, S u⟫_ℝ = 0
    rw [← hS_pos.inner_left_eq_inner_right z u, hzS, inner_zero_left]
  · rw [← range_sampleCovariance hn]
    rintro _ ⟨u, rfl⟩
    exact ⟨S u, congrArg (fun A : X →L[ℝ] X ↦ A u) hSS⟩

/-- On a complete real Hilbert space (`1 ≤ n`), `centeredSubspace x` coincides with the
operator-induced Cameron–Martin space `(sampleCovariance x).cameronMartinSpace`. -/
theorem centeredSubspace_eq_cameronMartinSpace {n : ℕ} {x : Fin n → X} (hn : 1 ≤ n) :
    centeredSubspace x = (sampleCovariance x).cameronMartinSpace := by
  rw [ContinuousLinearMap.cameronMartinSpace_def, range_sqrt_sampleCovariance hn]

end CompleteHilbertSpace

end Papers.arxiv_2508_07709
