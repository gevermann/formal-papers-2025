module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalmali Bandyopadhyay, F. Ayça Çetinkaya,
   Tom Cuchta, "Prüfer Transformation and Spectral Analysis for a Sturm--Liouville-Type Equation",
   arXiv:2508.12369, https://arxiv.org/abs/2508.12369. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12369.SelfAdjointForm

import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum
import TauCeti.Analysis.Sobolev.RellichKondrachov

/-!
# Weighted `L^2` Spectral Expansion for Self-Adjoint Sturm--Liouville Problems

This module establishes in Lean with standard axioms the `ω`-weighted `L^2` Parseval identity and
Bessel inequality (`exists_quasiSL_spectral_expansion_on`) for self-adjoint Sturm--Liouville
problems `-(p y')' + Q y = λ ω y` arising from Section 3.2 of `arXiv:2508.12369v2`.

## Main declarations

- `Papers.arxiv_2508_12369.exists_quasiSL_spectral_expansion_on`: orthonormal eigenfunction
  sequence in `H_0^1(a, b)` with Parseval identity and Bessel inequality.

## Source correspondence

- Source paper: `arXiv:2508.12369v2` (`PruferCTSarXiv.tex`),
  Section 3.2 (`(3.3)`–`(3.6)`) and Remark 3.3.

## Formalization notes

- None.
-/

public section

open Filter Function intervalIntegral MeasureTheory Real Set TauCeti TauCeti.PDE TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2508_12369

/-! ### 1. Square-Root Weight Multiplication Operator on `L^2(Ω)` -/

private lemma seExists_norm_bound_Icc {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc a b, ‖f x‖ ≤ C := by
  obtain ⟨xmax, _, hxmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩ hf.norm
  exact ⟨‖f xmax‖, norm_nonneg _, hxmax⟩

private lemma seAestronglyMeasurable_on {a b : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin 1))}
    (hΩ : ∀ x ∈ Ω, x 0 ∈ Ioo a b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ f (x 0))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) :=
  ((hf.mono Ioo_subset_Icc_self).comp
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0).continuousOn
    hΩ).aestronglyMeasurable Ω.isOpen.measurableSet

private lemma vsMemLp_weight_mul {μ : Measure (EuclideanSpace ℝ (Fin 1))} {C : ℝ} {ω : ℝ → ℝ}
    (hω : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ ω (x 0)) μ)
    (hω_bdd : ∀ᵐ x ∂μ, ‖ω (x 0)‖ ≤ C)
    (f : Lp ℝ 2 μ) :
    MemLp (fun x : EuclideanSpace ℝ (Fin 1) ↦ ω (x 0) * f x) 2 μ := by
  have hC0 : 0 ≤ max C 0 := le_max_right C 0
  have hasm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ ω (x 0) * f x) μ :=
    hω.mul (Lp.aestronglyMeasurable f)
  have hle : eLpNorm (fun x : EuclideanSpace ℝ (Fin 1) ↦ ω (x 0) * f x) 2 μ ≤
      ‖max C 0‖ₑ * eLpNorm f 2 μ := by
    calc eLpNorm (fun x : EuclideanSpace ℝ (Fin 1) ↦ ω (x 0) * f x) 2 μ
        ≤ eLpNorm (fun x : EuclideanSpace ℝ (Fin 1) ↦ max C 0 • f x) 2 μ := by
          refine eLpNorm_mono_ae hasm ?_
          filter_upwards [hω_bdd] with x hx
          rw [smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_nonneg hC0]
          exact mul_le_mul_of_nonneg_right
            ((by simpa [Real.norm_eq_abs] using hx : |ω (x 0)| ≤ C).trans (le_max_left C 0))
            (abs_nonneg _)
      _ ≤ ‖max C 0‖ₑ * eLpNorm f 2 μ :=
          eLpNorm_const_smul_le (c := max C 0) (f := (f : EuclideanSpace ℝ (Fin 1) → ℝ))
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.coe_lt_top (Lp.memLp f))

private noncomputable def vsWeightCLM {μ : Measure (EuclideanSpace ℝ (Fin 1))} {C : ℝ} (ω : ℝ → ℝ)
    (hω : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ ω (x 0)) μ)
    (hω_bdd : ∀ᵐ x ∂μ, ‖ω (x 0)‖ ≤ C) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (vsMemLp_weight_mul hω hω_bdd f).toLp _
      map_add' := fun f g ↦ Lp.ext (by
        filter_upwards [MemLp.coeFn_toLp (vsMemLp_weight_mul hω hω_bdd (f + g)),
          MemLp.coeFn_toLp (vsMemLp_weight_mul hω hω_bdd f),
          MemLp.coeFn_toLp (vsMemLp_weight_mul hω hω_bdd g),
          Lp.coeFn_add f g,
          Lp.coeFn_add ((vsMemLp_weight_mul hω hω_bdd f).toLp _)
            ((vsMemLp_weight_mul hω hω_bdd g).toLp _)] with x h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply]; ring)
      map_smul' := fun c f ↦ Lp.ext (by
        filter_upwards [MemLp.coeFn_toLp (vsMemLp_weight_mul hω hω_bdd (c • f)),
          MemLp.coeFn_toLp (vsMemLp_weight_mul hω hω_bdd f),
          Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((vsMemLp_weight_mul hω hω_bdd f).toLp _)] with x h1 h2 h3 h4
        simp only [RingHom.id_apply] at h4 ⊢
        rw [h1, h4, Pi.smul_apply, smul_eq_mul, h2, h3, Pi.smul_apply, smul_eq_mul]; ring) }
    (max C 0) fun f ↦ by
      have hC0 : 0 ≤ max C 0 := le_max_right C 0
      have hasm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ ω (x 0) * f x) μ :=
        hω.mul (Lp.aestronglyMeasurable f)
      have hle : eLpNorm (fun x ↦ ω (x 0) * f x) 2 μ ≤
          ENNReal.ofReal (max C 0) * eLpNorm f 2 μ := by
        calc eLpNorm (fun x ↦ ω (x 0) * f x) 2 μ
            ≤ eLpNorm (fun x : EuclideanSpace ℝ (Fin 1) ↦ max C 0 • f x) 2 μ := by
              refine eLpNorm_mono_ae hasm ?_
              filter_upwards [hω_bdd] with x hx
              rw [smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
                abs_of_nonneg hC0]
              exact mul_le_mul_of_nonneg_right
                ((by simpa [Real.norm_eq_abs] using hx : |ω (x 0)| ≤ C).trans (le_max_left C 0))
                (abs_nonneg _)
          _ ≤ ‖max C 0‖ₑ * eLpNorm f 2 μ :=
              eLpNorm_const_smul_le (c := max C 0) (f := (f : EuclideanSpace ℝ (Fin 1) → ℝ))
          _ = ENNReal.ofReal (max C 0) * eLpNorm f 2 μ := by
              rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hC0]
      have htr := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) hle
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0] at htr
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_def,
        eLpNorm_congr_ae (MemLp.coeFn_toLp (vsMemLp_weight_mul hω hω_bdd f))] using htr

private lemma vsWeightCLM_apply_ae {μ : Measure (EuclideanSpace ℝ (Fin 1))} {C : ℝ} (ω : ℝ → ℝ)
    (hω : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ ω (x 0)) μ)
    (hω_bdd : ∀ᵐ x ∂μ, ‖ω (x 0)‖ ≤ C)
    (f : Lp ℝ 2 μ) :
    (vsWeightCLM ω hω hω_bdd f : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[μ] fun x ↦ ω (x 0) * f x :=
  MemLp.coeFn_toLp (vsMemLp_weight_mul hω hω_bdd f)

private lemma vsSurjective_of_sqrt_inv {ω : ℝ → ℝ} {a b : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 1))} (hΩ : ∀ x ∈ Ω, x 0 ∈ Ioo a b)
    (hω_pos : ∀ x ∈ Icc a b, 0 < ω x)
    (T Tinv : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))))
    (hT_ae : ∀ f, (T f : EuclideanSpace ℝ (Fin 1) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ Real.sqrt (ω (x 0)) * f x)
    (hTinv_ae : ∀ f, (Tinv f : EuclideanSpace ℝ (Fin 1) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ (Real.sqrt (ω (x 0)))⁻¹ * f x) :
    Function.Surjective T := fun f ↦ ⟨Tinv f, Lp.ext (by
  filter_upwards [hT_ae (Tinv f), hTinv_ae f,
    ae_restrict_mem Ω.isOpen.measurableSet] with x h1 h2 hx
  have hpos : 0 < ω (x 0) := hω_pos _ (Ioo_subset_Icc_self (hΩ x hx))
  rw [h1, h2, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne', one_mul])⟩

private lemma vsReal_sqrt_mul_eq {w uv vv : ℝ} :
    (w * w) * uv * vv = (w * vv) * (w * uv) := by
  ring

private lemma vsInnerOn_eq_inner_sqrt {ω : ℝ → ℝ} {a b : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 1))} (hΩ : ∀ x ∈ Ω, x 0 ∈ Ioo a b)
    (hω_pos : ∀ x ∈ Icc a b, 0 < ω x)
    (T : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))))
    (hT_ae : ∀ f, (T f : EuclideanSpace ℝ (Fin 1) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ Real.sqrt (ω (x 0)) * f x)
    (u v : W1p0 volume Ω 2) :
    vsInnerOn ω Ω u v =
      ⟪T (W1p.value (u : W1p volume Ω 2)), T (W1p.value (v : W1p volume Ω 2))⟫_ℝ := by
  rw [vsInnerOn_apply, MeasureTheory.L2.inner_def (E := ℝ)]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hT_ae (W1p.value (u : W1p volume Ω 2)), hT_ae (W1p.value (v : W1p volume Ω 2)),
    ae_restrict_mem Ω.isOpen.measurableSet] with x h1 h2 hx
  have hnn : 0 ≤ ω (x 0) := (hω_pos _ (Ioo_subset_Icc_self (hΩ x hx))).le
  rw [h1, h2, RCLike.inner_apply, conj_trivial]
  calc ω (x 0) * W1p.value (u : W1p volume Ω 2) x * W1p.value (v : W1p volume Ω 2) x
      = (Real.sqrt (ω (x 0)) * Real.sqrt (ω (x 0))) *
          W1p.value (u : W1p volume Ω 2) x * W1p.value (v : W1p volume Ω 2) x := by
        congr 2; exact (Real.mul_self_sqrt hnn).symm
    _ = (Real.sqrt (ω (x 0)) * W1p.value (v : W1p volume Ω 2) x) *
          (Real.sqrt (ω (x 0)) * W1p.value (u : W1p volume Ω 2) x) :=
        vsReal_sqrt_mul_eq

private lemma exists_sqrt_weight_clm_on {ω : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    {Ω : Opens (EuclideanSpace ℝ (Fin 1))} (hΩ : ∀ x ∈ Ω, x 0 ∈ Ioo a b)
    (hω : ContinuousOn ω (Icc a b)) (hω_pos : ∀ x ∈ Icc a b, 0 < ω x) :
    ∃ T : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) →L[ℝ]
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))),
      Function.Surjective T ∧
      (∀ f, (T f : EuclideanSpace ℝ (Fin 1) → ℝ)
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x ↦ Real.sqrt (ω (x 0)) * f x) ∧
      ∀ u v : W1p0 volume Ω 2,
        vsInnerOn ω Ω u v =
          ⟪T (W1p.value (u : W1p volume Ω 2)), T (W1p.value (v : W1p volume Ω 2))⟫_ℝ := by
  have hsq_cont : ContinuousOn (fun x ↦ Real.sqrt (ω x)) (Icc a b) := hω.sqrt
  have hinv_cont : ContinuousOn (fun x ↦ (Real.sqrt (ω x))⁻¹) (Icc a b) :=
    hsq_cont.inv₀ fun x hx ↦ (Real.sqrt_pos.mpr (hω_pos x hx)).ne'
  obtain ⟨Csq, _, hCsq⟩ := seExists_norm_bound_Icc hab.le hsq_cont
  obtain ⟨Cinv, _, hCinv⟩ := seExists_norm_bound_Icc hab.le hinv_cont
  have hsq_asm := seAestronglyMeasurable_on hΩ hsq_cont
  have hinv_asm := seAestronglyMeasurable_on hΩ hinv_cont
  have hsq_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1))),
      ‖Real.sqrt (ω (x 0))‖ ≤ Csq := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact hCsq _ (Ioo_subset_Icc_self (hΩ x hx))
  have hinv_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1))),
      ‖(Real.sqrt (ω (x 0)))⁻¹‖ ≤ Cinv := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact hCinv _ (Ioo_subset_Icc_self (hΩ x hx))
  refine ⟨vsWeightCLM (fun x ↦ Real.sqrt (ω x)) hsq_asm hsq_bdd,
    vsSurjective_of_sqrt_inv hΩ hω_pos
      (vsWeightCLM (fun x ↦ Real.sqrt (ω x)) hsq_asm hsq_bdd)
      (vsWeightCLM (fun x ↦ (Real.sqrt (ω x))⁻¹) hinv_asm hinv_bdd)
      (vsWeightCLM_apply_ae (fun x ↦ Real.sqrt (ω x)) hsq_asm hsq_bdd)
      (vsWeightCLM_apply_ae (fun x ↦ (Real.sqrt (ω x))⁻¹) hinv_asm hinv_bdd),
    vsWeightCLM_apply_ae (fun x ↦ Real.sqrt (ω x)) hsq_asm hsq_bdd,
    vsInnerOn_eq_inner_sqrt hΩ hω_pos
      (vsWeightCLM (fun x ↦ Real.sqrt (ω x)) hsq_asm hsq_bdd)
      (vsWeightCLM_apply_ae (fun x ↦ Real.sqrt (ω x)) hsq_asm hsq_bdd)⟩

/-! ### 2. Abstract Coercive Spectral Expansion -/

private noncomputable def partialSum {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (c : ℕ → ℝ) (ψ : ℕ → E) : ℕ → E
  | 0 => 0
  | n + 1 => partialSum c ψ n + c n • ψ (n + 1)

private lemma bilin_partialSum_left {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (c : ℕ → ℝ) (ψ : ℕ → E) (N : ℕ) (w : E) :
    B (partialSum c ψ N) w = ∑ m ∈ Finset.range N, c m * B (ψ (m + 1)) w := by
  induction N with
  | zero => simp [partialSum]
  | succ n ih =>
      rw [partialSum, map_add, LinearMap.add_apply, ih, map_smul, LinearMap.smul_apply,
        smul_eq_mul, Finset.sum_range_succ]

private lemma bilin_partialSum_right {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (u : E) (c : ℕ → ℝ) (ψ : ℕ → E) (N : ℕ) :
    B u (partialSum c ψ N) = ∑ m ∈ Finset.range N, c m * B u (ψ (m + 1)) := by
  induction N with
  | zero => simp [partialSum]
  | succ n ih =>
      rw [partialSum, map_add, ih, map_smul, smul_eq_mul, Finset.sum_range_succ]

private lemma bessel_nonneg_bilin {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hB_nonneg : ∀ w, 0 ≤ B w w) (hB_symm : ∀ u w, B u w = B w u)
    (ψ : ℕ → E) (μ : ℕ → ℝ) (I : E → E → ℝ) (hI_symm : ∀ u w, I u w = I w u)
    (hψ_eig : ∀ m w, B (ψ (m + 1)) w = μ m * I (ψ (m + 1)) w)
    (hψ_orth : ∀ j k, j ≠ k → I (ψ (j + 1)) (ψ (k + 1)) = 0)
    (hψ_norm : ∀ j, I (ψ (j + 1)) (ψ (j + 1)) = 1) (v : E) (N : ℕ) :
    ∑ m ∈ Finset.range N, μ m * (I (ψ (m + 1)) v) ^ 2 ≤ B v v := by
  let c : ℕ → ℝ := fun m ↦ I (ψ (m + 1)) v
  let S_N : E := partialSum c ψ N
  have hB_S : B S_N v = ∑ m ∈ Finset.range N, μ m * c m ^ 2 := by
    rw [bilin_partialSum_left]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hψ_eig]; dsimp only [c]; ring
  have hB_vS : B v S_N = ∑ m ∈ Finset.range N, μ m * c m ^ 2 := (hB_symm v S_N).trans hB_S
  have hB_SS : B S_N S_N = ∑ m ∈ Finset.range N, μ m * c m ^ 2 := by
    rw [bilin_partialSum_left]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [bilin_partialSum_right, Finset.sum_eq_single j]
    · rw [hψ_eig, hψ_norm]; dsimp only [c]; ring
    · intro k _ hkj; rw [hψ_eig, hI_symm, hψ_orth k j hkj, mul_zero, mul_zero]
    · intro hj'; exact False.elim (hj' hj)
  have hnonneg : 0 ≤ B (v - S_N) (v - S_N) := hB_nonneg (v - S_N)
  have hexp : B (v - S_N) (v - S_N) = B v v - ∑ m ∈ Finset.range N, μ m * c m ^ 2 := by
    rw [map_sub (B (v - S_N)), map_sub B, LinearMap.sub_apply, LinearMap.sub_apply,
      hB_S, hB_vS, hB_SS]; ring
  linarith only [hnonneg, hexp]

private lemma hilbertBasis_of_orthonormal_span_dense {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : ℕ → H) (hf : Orthonormal ℝ f)
    (hdense : (Submodule.span ℝ (Set.range f))ᗮ = ⊥) (v : H) :
    HasSum (fun m : ℕ ↦ ⟪f m, v⟫_ℝ ^ 2) (⟪v, v⟫_ℝ) := by
  let e := HilbertBasis.mkOfOrthogonalEqBot hf hdense
  have he : ∀ m : ℕ, e m = f m :=
    fun m ↦ congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hf hdense) m
  have hsum := (innerSL ℝ v).hasSum (e.hasSum_repr v)
  have hdiag : (fun m : ℕ ↦ (innerSL ℝ v) ((e.repr v m) • e m)) = fun m : ℕ ↦ ⟪f m, v⟫_ℝ ^ 2 := by
    ext m
    rw [innerSL_apply_apply, inner_smul_right, e.repr_apply_apply v m, he,
      real_inner_comm (f m) v, sq]
  rwa [hdiag, innerSL_apply_apply] at hsum

private lemma coercive_spectral_expansion {V H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) (hB_symm : ∀ u v, B u v = B v u)
    {J : V →L[ℝ] H} (hJ_comp : IsCompactOperator J) (hJ_dense : DenseRange J)
    {ψ : ℕ → V} (horth : Orthonormal ℝ (fun m : ℕ ↦ J (ψ (m + 1))))
    (hchar : ∀ (kappa : ℝ) (u : V), u ≠ 0 → (∀ v : V, B u v = kappa * ⟪J u, J v⟫_ℝ) →
      ∃ (m : ℕ) (γ : ℝ), J u = γ • J (ψ (m + 1))) (w : H) :
    HasSum (fun m : ℕ ↦ ⟪J (ψ (m + 1)), w⟫_ℝ ^ 2) (⟪w, w⟫_ℝ) := by
  obtain ⟨s, bH, kappa, u_eig, hbH, _, _, hJu, heig_eq, _⟩ :=
    hB.exists_hilbertBasis_forall_apply_eq_smul_inner hJ_comp hJ_dense hB_symm
  have hspan_orth :
      (Submodule.span ℝ (Set.range (fun m : ℕ ↦ J (ψ (m + 1)))))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro z hz
    rw [Submodule.mem_orthogonal] at hz
    refine bH.repr.injective ?_; ext x
    rw [map_zero, HilbertBasis.repr_apply_apply, hbH]
    have hu_ne : u_eig x ≠ 0 := fun h0 ↦ by
      have h1 : ‖(x : H)‖ = 1 := by rw [← hbH]; exact bH.orthonormal.1 x
      have hJu' : J (u_eig x) = (x : H) := hJu x
      rw [h0, map_zero] at hJu'; rw [← hJu', norm_zero] at h1; exact zero_ne_one h1
    obtain ⟨m, γ, hJu_eq⟩ := hchar (kappa x) (u_eig x) hu_ne (heig_eq x)
    have hz_m : ⟪J (ψ (m + 1)), z⟫_ℝ = 0 :=
      hz (J (ψ (m + 1))) (Submodule.subset_span ⟨m, rfl⟩)
    calc ⟪(x : H), z⟫_ℝ
        = ⟪J (u_eig x), z⟫_ℝ := by rw [hJu x]
      _ = ⟪γ • J (ψ (m + 1)), z⟫_ℝ := by rw [hJu_eq]
      _ = γ * ⟪J (ψ (m + 1)), z⟫_ℝ := real_inner_smul_left _ _ _
      _ = 0 := by rw [hz_m, mul_zero]
  exact hilbertBasis_of_orthonormal_span_dense (fun m : ℕ ↦ J (ψ (m + 1))) horth hspan_orth w

private noncomputable def shiftedBilinLM {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b i_ω : V → V → ℝ) (C₀ : ℝ)
    (hb_symm : ∀ u v, b u v = b v u)
    (hb_add_left : ∀ u₁ u₂ v, b (u₁ + u₂) v = b u₁ v + b u₂ v)
    (hb_smul_left : ∀ c u v, b (c • u) v = c * b u v)
    (hi_symm : ∀ u v, i_ω u v = i_ω v u)
    (hi_add_left : ∀ u₁ u₂ v, i_ω (u₁ + u₂) v = i_ω u₁ v + i_ω u₂ v)
    (hi_smul_left : ∀ c u v, i_ω (c • u) v = c * i_ω u v) :
    V →ₗ[ℝ] V →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ b u v + C₀ * i_ω u v
      map_add' := fun v₁ v₂ ↦ by
        rw [hb_symm u (v₁ + v₂), hb_add_left, hb_symm v₁ u, hb_symm v₂ u,
          hi_symm u (v₁ + v₂), hi_add_left, hi_symm v₁ u, hi_symm v₂ u]; ring
      map_smul' := fun c v ↦ by
        rw [RingHom.id_apply, smul_eq_mul, hb_symm u (c • v), hb_smul_left, hb_symm v u,
          hi_symm u (c • v), hi_smul_left, hi_symm v u]; ring }
  map_add' u₁ u₂ := by
    ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [hb_add_left, hi_add_left]; ring
  map_smul' c u := by
    ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
      LinearMap.smul_apply, smul_eq_mul]
    rw [hb_smul_left, hi_smul_left]; ring

private lemma shiftedBilinLM_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b i_ω : V → V → ℝ) (C₀ : ℝ)
    (hb_symm : ∀ u v, b u v = b v u)
    (hb_add_left : ∀ u₁ u₂ v, b (u₁ + u₂) v = b u₁ v + b u₂ v)
    (hb_smul_left : ∀ c u v, b (c • u) v = c * b u v)
    (hi_symm : ∀ u v, i_ω u v = i_ω v u)
    (hi_add_left : ∀ u₁ u₂ v, i_ω (u₁ + u₂) v = i_ω u₁ v + i_ω u₂ v)
    (hi_smul_left : ∀ c u v, i_ω (c • u) v = c * i_ω u v) (u v : V) :
    shiftedBilinLM b i_ω C₀ hb_symm hb_add_left hb_smul_left
      hi_symm hi_add_left hi_smul_left u v = b u v + C₀ * i_ω u v :=
  rfl

private lemma exists_spectral_bessel_abstract {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b i_ω : V → V → ℝ) (hb_symm : ∀ u v, b u v = b v u)
    (hb_add_left : ∀ u₁ u₂ v, b (u₁ + u₂) v = b u₁ v + b u₂ v)
    (hb_smul_left : ∀ c u v, b (c • u) v = c * b u v)
    (hi_symm : ∀ u v, i_ω u v = i_ω v u)
    (hi_add_left : ∀ u₁ u₂ v, i_ω (u₁ + u₂) v = i_ω u₁ v + i_ω u₂ v)
    (hi_smul_left : ∀ c u v, i_ω (c • u) v = c * i_ω u v)
    {C₀ : ℝ} (hb_nonneg : ∀ w, 0 ≤ b w w + C₀ * i_ω w w)
    {lam : ℕ → ℝ} {ψ : ℕ → V}
    (hψ_norm : ∀ k : ℕ, 1 ≤ k → i_ω (ψ k) (ψ k) = 1)
    (hψ_orth : ∀ j k : ℕ, 1 ≤ j → 1 ≤ k → j ≠ k → i_ω (ψ j) (ψ k) = 0)
    (hψ_eig : ∀ (k : ℕ) (v : V), 1 ≤ k → b (ψ k) v = lam k * i_ω (ψ k) v)
    (v : V) (N : ℕ) :
    ∑ m ∈ Finset.range N, (lam (m + 1) + C₀) * (i_ω (ψ (m + 1)) v) ^ 2 ≤
      b v v + C₀ * i_ω v v := by
  let B₀ :=
    shiftedBilinLM b i_ω C₀ hb_symm hb_add_left hb_smul_left hi_symm hi_add_left hi_smul_left
  have hB₀ : ∀ u w, B₀ u w = b u w + C₀ * i_ω u w := fun _ _ ↦ rfl
  have hB_symm : ∀ u w : V, B₀ u w = B₀ w u := fun u w ↦ by
    rw [hB₀, hB₀, hb_symm, hi_symm]
  have hb := bessel_nonneg_bilin B₀ hb_nonneg hB_symm ψ (fun m ↦ lam (m + 1) + C₀)
    (fun u w ↦ i_ω u w) hi_symm
    (fun m w ↦ by rw [hB₀, hψ_eig (m + 1) w (by omega)]; ring)
    (fun j k hjk ↦ hψ_orth (j + 1) (k + 1) (by omega) (by omega) (by omega))
    (fun j ↦ hψ_norm (j + 1) (by omega)) v N
  rwa [hB₀] at hb

private lemma exists_spectral_parseval_abstract {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {μ : Measure (EuclideanSpace ℝ (Fin 1))}
    (val : V →L[ℝ] Lp ℝ 2 μ) (hval_comp : IsCompactOperator val) (hval_dense : DenseRange val)
    (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (hT_surj : Function.Surjective T)
    (b i_ω : V → V → ℝ) (hb_symm : ∀ u v, b u v = b v u)
    (hb_add_left : ∀ u₁ u₂ v, b (u₁ + u₂) v = b u₁ v + b u₂ v)
    (hb_smul_left : ∀ c u v, b (c • u) v = c * b u v)
    (hi_symm : ∀ u v, i_ω u v = i_ω v u)
    (hi_add_left : ∀ u₁ u₂ v, i_ω (u₁ + u₂) v = i_ω u₁ v + i_ω u₂ v)
    (hi_smul_left : ∀ c u v, i_ω (c • u) v = c * i_ω u v)
    (hi_eq : ∀ u v, i_ω u v = ⟪T (val u), T (val v)⟫_ℝ)
    {C₀ c₀ Chi : ℝ} (hc₀_pos : 0 < c₀)
    (hb_bound : ∀ u v, ‖b u v + C₀ * i_ω u v‖ ≤ Chi * ‖u‖ * ‖v‖)
    (hb_coerc : ∀ w, c₀ * ‖w‖ * ‖w‖ ≤ b w w + C₀ * i_ω w w)
    {ψ : ℕ → V}
    (hψ_norm : ∀ k : ℕ, 1 ≤ k → i_ω (ψ k) (ψ k) = 1)
    (hψ_orth : ∀ j k : ℕ, 1 ≤ j → 1 ≤ k → j ≠ k → i_ω (ψ j) (ψ k) = 0)
    (hchar : ∀ (kappa : ℝ) (u : V), u ≠ 0 → (∀ v, b u v + C₀ * i_ω u v = kappa * i_ω u v) →
      ∃ (m : ℕ) (γ : ℝ), T (val u) = γ • T (val (ψ (m + 1)))) (v : V) :
    HasSum (fun m : ℕ ↦ (i_ω (ψ (m + 1)) v) ^ 2) (i_ω v v) := by
  let B₀ :=
    shiftedBilinLM b i_ω C₀ hb_symm hb_add_left hb_smul_left hi_symm hi_add_left hi_smul_left
  have hB₀_apply : ∀ u w, B₀ u w = b u w + C₀ * i_ω u w := fun _ _ ↦ rfl
  let B_clm : V →L[ℝ] V →L[ℝ] ℝ := LinearMap.mkContinuous₂ B₀ Chi fun u w ↦ by
    rw [hB₀_apply]; exact hb_bound u w
  have hB_symm : ∀ u w : V, B_clm u w = B_clm w u := fun u w ↦ by
    change B₀ u w = B₀ w u; rw [hB₀_apply, hB₀_apply, hb_symm, hi_symm]
  have hcoercive : IsCoercive B_clm := ⟨c₀, hc₀_pos, fun w ↦ by
    change c₀ * ‖w‖ * ‖w‖ ≤ B₀ w w; rw [hB₀_apply]; exact hb_coerc w⟩
  let J : V →L[ℝ] Lp ℝ 2 μ := T.comp val
  have hJ_comp : IsCompactOperator J := hval_comp.clm_comp T
  have hJ_dense : DenseRange J := by
    simpa only [J, ContinuousLinearMap.coe_comp] using
      hT_surj.denseRange.comp hval_dense T.continuous
  have hinner_J : ∀ u w : V, i_ω u w = ⟪J u, J w⟫_ℝ := fun u w ↦ hi_eq u w
  have horth_J : Orthonormal ℝ (fun m : ℕ ↦ J (ψ (m + 1))) := by
    rw [orthonormal_iff_ite]; intro j k; rw [← hinner_J]
    by_cases hjk : j = k
    · subst hjk; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hψ_norm (j + 1) (by omega)]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk]
      exact hψ_orth (j + 1) (k + 1) (by omega) (by omega) (by omega)
  have hsum := coercive_spectral_expansion hcoercive hB_symm hJ_comp hJ_dense horth_J
    (fun kappa u hu heig ↦ hchar kappa u hu fun w ↦ by
      have h1 := heig w; change B₀ u w = _ at h1; rw [hB₀_apply, ← hinner_J] at h1; exact h1)
    (J v)
  have heq1 : (fun m : ℕ ↦ ⟪J (ψ (m + 1)), J v⟫_ℝ ^ 2) =
      fun m : ℕ ↦ (i_ω (ψ (m + 1)) v) ^ 2 := funext fun m ↦ by rw [hinner_J]
  rw [heq1, ← hinner_J] at hsum; exact hsum

/-! ### 3. Weighted `L^2` Spectral Expansion on `H_0^1(a, b)` -/

private noncomputable def vsTransportVec {a b : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin 1))}
    (hΩ_eq : Ω = intervalDomain a b) (u : W1p0 volume (intervalDomain a b) 2) :
    W1p0 volume Ω 2 :=
  hΩ_eq ▸ u

private lemma vsTransport_norm {p Q ω : ℝ → ℝ} {a b : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 1))} (hΩ_eq : Ω = intervalDomain a b) {lam : ℕ → ℝ}
    {ψ₀ : ℕ → W1p0 volume (intervalDomain a b) 2} {y : ℕ → ℝ → ℝ} {α : ℕ → ℝ}
    (hψ_spec : ∀ k : ℕ, 1 ≤ k → IsNormalizedEigenpair p Q ω a b (lam k) (ψ₀ k) (y k) (α k))
    (k : ℕ) (hk : 1 ≤ k) :
    vsInnerOn ω Ω (vsTransportVec hΩ_eq (ψ₀ k)) (vsTransportVec hΩ_eq (ψ₀ k)) = 1 := by
  unfold vsTransportVec; subst hΩ_eq
  rw [vsInnerOn_intervalDomain, quasiSLInner_self]
  exact (hψ_spec k hk).denom_eq

private lemma vsTransport_orth {p Q ω : ℝ → ℝ} {a b : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 1))} (hΩ_eq : Ω = intervalDomain a b) {lam : ℕ → ℝ}
    (hlam_mono : StrictMonoOn lam (Ici 1))
    {ψ₀ : ℕ → W1p0 volume (intervalDomain a b) 2} {y : ℕ → ℝ → ℝ} {α : ℕ → ℝ}
    (hψ_spec : ∀ k : ℕ, 1 ≤ k → IsNormalizedEigenpair p Q ω a b (lam k) (ψ₀ k) (y k) (α k))
    (j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k) (hne : j ≠ k) :
    vsInnerOn ω Ω (vsTransportVec hΩ_eq (ψ₀ j)) (vsTransportVec hΩ_eq (ψ₀ k)) = 0 := by
  unfold vsTransportVec; subst hΩ_eq
  rw [vsInnerOn_intervalDomain]
  exact quasiSL_eigensequence_orthogonal hlam_mono hψ_spec hj hk hne

private lemma vsTransport_eig {p Q ω : ℝ → ℝ} {a b : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 1))} (hΩ_eq : Ω = intervalDomain a b) {lam : ℕ → ℝ}
    {ψ₀ : ℕ → W1p0 volume (intervalDomain a b) 2} {y : ℕ → ℝ → ℝ} {α : ℕ → ℝ}
    (hψ_spec : ∀ k : ℕ, 1 ≤ k → IsNormalizedEigenpair p Q ω a b (lam k) (ψ₀ k) (y k) (α k))
    (k : ℕ) (v : W1p0 volume Ω 2) (hk : 1 ≤ k) :
    vsBilinOn p Q Ω (vsTransportVec hΩ_eq (ψ₀ k)) v =
      lam k * vsInnerOn ω Ω (vsTransportVec hΩ_eq (ψ₀ k)) v := by
  unfold vsTransportVec; subst hΩ_eq
  rw [vsBilinOn_intervalDomain, vsInnerOn_intervalDomain]
  exact (hψ_spec k hk).weak_eq v

private lemma vsTransport_char {p Q ω : ℝ → ℝ} {a b C₀ : ℝ} (hab : a < b)
    {Ω : Opens (EuclideanSpace ℝ (Fin 1))} (hΩ_eq : Ω = intervalDomain a b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hQ : ContinuousOn Q (Icc a b)) (hω : ContinuousOn ω (Icc a b))
    {lam : ℕ → ℝ}
    (hlam_surj : ∀ μ : ℝ, IsQuasiSLDirichletEigenvalue p 0 Q ω a b μ → ∃ k : ℕ, 1 ≤ k ∧ μ = lam k)
    {ψ₀ : ℕ → W1p0 volume (intervalDomain a b) 2} {y : ℕ → ℝ → ℝ} {α : ℕ → ℝ}
    (hψ_spec : ∀ k : ℕ, 1 ≤ k → IsNormalizedEigenpair p Q ω a b (lam k) (ψ₀ k) (y k) (α k))
    (T : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))))
    (hT_ae : ∀ f, (T f : EuclideanSpace ℝ (Fin 1) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ Real.sqrt (ω (x 0)) * f x)
    (kappa : ℝ) (u : W1p0 volume Ω 2) (hu : u ≠ 0)
    (hweak : ∀ v, vsBilinOn p Q Ω u v + C₀ * vsInnerOn ω Ω u v = kappa * vsInnerOn ω Ω u v) :
    ∃ (m : ℕ) (γ : ℝ),
      T (W1p.value (u : W1p volume Ω 2)) =
        γ • T (W1p.value ((vsTransportVec hΩ_eq (ψ₀ (m + 1))) : W1p volume Ω 2)) := by
  unfold vsTransportVec; subst hΩ_eq
  exact quasiSL_weakEigen_collinear_eigensequence hab hp hp_pos hQ hω hlam_surj hψ_spec T hT_ae
    kappa u hu hweak

private lemma vsBound_of_vsW1p0Norm {p Q ω : ℝ → ℝ} {C₀ Chi : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 1))}
    (hb : ∀ u v : W1p0 volume Ω 2,
      ‖vsBilinOn p Q Ω u v + C₀ * vsInnerOn ω Ω u v‖ ≤ Chi * vsW1p0Norm u * vsW1p0Norm v)
    (u v : W1p0 volume Ω 2) :
    ‖vsBilinOn p Q Ω u v + C₀ * vsInnerOn ω Ω u v‖ ≤ Chi * ‖u‖ * ‖v‖ := by
  have h1 := hb u v
  rw [vsW1p0Norm_eq u, vsW1p0Norm_eq v] at h1
  exact h1

private lemma vsCoerc_of_vsW1p0Norm {p Q ω : ℝ → ℝ} {C₀ c₀ : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 1))}
    (hc : ∀ w : W1p0 volume Ω 2,
      c₀ * vsW1p0Norm w * vsW1p0Norm w ≤ vsBilinOn p Q Ω w w + C₀ * vsInnerOn ω Ω w w)
    (w : W1p0 volume Ω 2) :
    c₀ * ‖w‖ * ‖w‖ ≤ vsBilinOn p Q Ω w w + C₀ * vsInnerOn ω Ω w w := by
  have h1 := hc w
  rw [vsW1p0Norm_eq w] at h1
  exact h1

private noncomputable def vsValCLM (Ω : Opens (EuclideanSpace ℝ (Fin 1))) :
    W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) :=
  W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)

private lemma vsValCLM_apply {Ω : Opens (EuclideanSpace ℝ (Fin 1))} (u : W1p0 volume Ω 2) :
    vsValCLM Ω u = W1p.value (u : W1p volume Ω 2) :=
  W1p0.valueL_apply (mu := volume) (Omega := Ω) (p := 2) u

private lemma vsValCLM_dense {Ω : Opens (EuclideanSpace ℝ (Fin 1))} :
    DenseRange (vsValCLM Ω) :=
  W1p0.denseRange_valueL_two

private lemma vsValCLM_isCompact {a b : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin 1))}
    (hΩ_eq : Ω = intervalDomain a b) :
    IsCompactOperator (vsValCLM Ω) := by
  have hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [hΩ_eq]; exact isBounded_intervalDomain
  exact W1p0.isCompactOperator_valueL ENNReal.ofNat_ne_top hΩ_bdd

private lemma vsChar_with_valueL {p Q ω : ℝ → ℝ} {a b C₀ : ℝ} (hab : a < b)
    {Ω : Opens (EuclideanSpace ℝ (Fin 1))} (hΩ_eq : Ω = intervalDomain a b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hQ : ContinuousOn Q (Icc a b)) (hω : ContinuousOn ω (Icc a b))
    {lam : ℕ → ℝ}
    (hlam_surj : ∀ μ : ℝ, IsQuasiSLDirichletEigenvalue p 0 Q ω a b μ → ∃ k : ℕ, 1 ≤ k ∧ μ = lam k)
    {ψ₀ : ℕ → W1p0 volume (intervalDomain a b) 2} {y : ℕ → ℝ → ℝ} {α : ℕ → ℝ}
    (hψ_spec : ∀ k : ℕ, 1 ≤ k → IsNormalizedEigenpair p Q ω a b (lam k) (ψ₀ k) (y k) (α k))
    (T : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))))
    (hT_ae : ∀ f, (T f : EuclideanSpace ℝ (Fin 1) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ Real.sqrt (ω (x 0)) * f x)
    (kappa : ℝ) (u : W1p0 volume Ω 2) (hu : u ≠ 0)
    (hweak : ∀ v, vsBilinOn p Q Ω u v + C₀ * vsInnerOn ω Ω u v = kappa * vsInnerOn ω Ω u v) :
    ∃ (m : ℕ) (γ : ℝ),
      T (vsValCLM Ω u) = γ • T (vsValCLM Ω (vsTransportVec hΩ_eq (ψ₀ (m + 1)))) := by
  obtain ⟨m, γ, hγ⟩ :=
    vsTransport_char hab hΩ_eq hp hp_pos hQ hω hlam_surj hψ_spec T hT_ae kappa u hu hweak
  refine ⟨m, γ, ?_⟩
  exact (congrArg T (vsValCLM_apply u)).trans
    (hγ.trans (congrArg (fun f ↦ γ • T f)
      (vsValCLM_apply (vsTransportVec hΩ_eq (ψ₀ (m + 1)))).symm))

private lemma vsInner_with_valueL {ω : ℝ → ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 1))}
    (T : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))))
    (hinner_T : ∀ u v : W1p0 volume Ω 2,
      vsInnerOn ω Ω u v =
        ⟪T (W1p.value (u : W1p volume Ω 2)), T (W1p.value (v : W1p volume Ω 2))⟫_ℝ)
    (u v : W1p0 volume Ω 2) :
    vsInnerOn ω Ω u v = ⟪T (vsValCLM Ω u), T (vsValCLM Ω v)⟫_ℝ :=
  (hinner_T u v).trans
    (congrArg₂ (⟪·, ·⟫_ℝ) (congrArg T (vsValCLM_apply u).symm)
      (congrArg T (vsValCLM_apply v).symm))

private lemma vsExists_spectral_parseval_core {p Q ω : ℝ → ℝ} {a b C₀ c₀ Chi : ℝ} (hab : a < b)
    {Ω : Opens (EuclideanSpace ℝ (Fin 1))} (hΩ : ∀ x ∈ Ω, x 0 ∈ Ioo a b)
    (hΩ_eq : Ω = intervalDomain a b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hQ : ContinuousOn Q (Icc a b)) (hω : ContinuousOn ω (Icc a b))
    {lam : ℕ → ℝ} (hlam_mono : StrictMonoOn lam (Ici 1))
    (hlam_surj : ∀ μ : ℝ, IsQuasiSLDirichletEigenvalue p 0 Q ω a b μ → ∃ k : ℕ, 1 ≤ k ∧ μ = lam k)
    {ψ₀ : ℕ → W1p0 volume (intervalDomain a b) 2} {y : ℕ → ℝ → ℝ} {α : ℕ → ℝ}
    (hψ_spec : ∀ k : ℕ, 1 ≤ k → IsNormalizedEigenpair p Q ω a b (lam k) (ψ₀ k) (y k) (α k))
    (T : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))))
    (hT_surj : Function.Surjective T)
    (hT_ae : ∀ f, (T f : EuclideanSpace ℝ (Fin 1) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ Real.sqrt (ω (x 0)) * f x)
    (hinner_T : ∀ u v : W1p0 volume Ω 2,
      vsInnerOn ω Ω u v =
        ⟪T (W1p.value (u : W1p volume Ω 2)), T (W1p.value (v : W1p volume Ω 2))⟫_ℝ)
    (hc₀_pos : 0 < c₀)
    (hb_bound : ∀ u v : W1p0 volume Ω 2,
      ‖vsBilinOn p Q Ω u v + C₀ * vsInnerOn ω Ω u v‖ ≤ Chi * ‖u‖ * ‖v‖)
    (hb_coerc : ∀ w : W1p0 volume Ω 2,
      c₀ * ‖w‖ * ‖w‖ ≤ vsBilinOn p Q Ω w w + C₀ * vsInnerOn ω Ω w w)
    (v : W1p0 volume Ω 2) :
    HasSum (fun m : ℕ ↦ (vsInnerOn ω Ω (vsTransportVec hΩ_eq (ψ₀ (m + 1))) v) ^ 2)
      (vsInnerOn ω Ω v v) :=
  exists_spectral_parseval_abstract
    (vsValCLM Ω)
    (vsValCLM_isCompact hΩ_eq)
    vsValCLM_dense
    T hT_surj (vsBilinOn p Q Ω) (vsInnerOn ω Ω)
    (vsBilinOn_comm p Q Ω) (vsBilinOn_add_left hab hΩ hp hQ)
    (vsBilinOn_smul_left p Q)
    (vsInnerOn_comm ω Ω) (vsInnerOn_add_left hab hΩ hω)
    (vsInnerOn_smul_left ω)
    (vsInner_with_valueL T hinner_T)
    hc₀_pos hb_bound hb_coerc
    (vsTransport_norm hΩ_eq hψ_spec)
    (vsTransport_orth hΩ_eq hlam_mono hψ_spec)
    (vsChar_with_valueL hab hΩ_eq hp hp_pos hQ hω hlam_surj hψ_spec T hT_ae) v

private lemma vsExists_spectral_bessel_core {p Q ω : ℝ → ℝ} {a b C₀ c₀ : ℝ} (hab : a < b)
    {Ω : Opens (EuclideanSpace ℝ (Fin 1))} (hΩ : ∀ x ∈ Ω, x 0 ∈ Ioo a b)
    (hΩ_eq : Ω = intervalDomain a b)
    (hp : ContinuousOn p (Icc a b)) (hQ : ContinuousOn Q (Icc a b)) (hω : ContinuousOn ω (Icc a b))
    {lam : ℕ → ℝ} (hlam_mono : StrictMonoOn lam (Ici 1))
    {ψ₀ : ℕ → W1p0 volume (intervalDomain a b) 2} {y : ℕ → ℝ → ℝ} {α : ℕ → ℝ}
    (hψ_spec : ∀ k : ℕ, 1 ≤ k → IsNormalizedEigenpair p Q ω a b (lam k) (ψ₀ k) (y k) (α k))
    (hc₀_pos : 0 < c₀)
    (hb_coerc : ∀ w : W1p0 volume Ω 2,
      c₀ * ‖w‖ * ‖w‖ ≤ vsBilinOn p Q Ω w w + C₀ * vsInnerOn ω Ω w w)
    (v : W1p0 volume Ω 2) (N : ℕ) :
    ∑ m ∈ Finset.range N,
      (lam (m + 1) + C₀) * (vsInnerOn ω Ω (vsTransportVec hΩ_eq (ψ₀ (m + 1))) v) ^ 2 ≤
        vsBilinOn p Q Ω v v + C₀ * vsInnerOn ω Ω v v :=
  exists_spectral_bessel_abstract
    (vsBilinOn p Q Ω) (vsInnerOn ω Ω)
    (vsBilinOn_comm p Q Ω) (vsBilinOn_add_left hab hΩ hp hQ)
    (vsBilinOn_smul_left p Q)
    (vsInnerOn_comm ω Ω) (vsInnerOn_add_left hab hΩ hω)
    (vsInnerOn_smul_left ω)
    (fun w ↦ le_trans (by positivity) (hb_coerc w))
    (vsTransport_norm hΩ_eq hψ_spec)
    (vsTransport_orth hΩ_eq hlam_mono hψ_spec)
    (vsTransport_eig hΩ_eq hψ_spec) v N

private lemma vsExists_spectral_expansion_from_eigensequence {p Q ω : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    {Ω : Opens (EuclideanSpace ℝ (Fin 1))} (hΩ : ∀ x ∈ Ω, x 0 ∈ Ioo a b)
    (hΩ_eq : Ω = intervalDomain a b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hQ : ContinuousOn Q (Icc a b)) (hω : ContinuousOn ω (Icc a b))
    (hω_pos : ∀ x ∈ Icc a b, 0 < ω x) {lam : ℕ → ℝ}
    (hlam_mono : StrictMonoOn lam (Ici 1))
    (hlam_surj : ∀ μ : ℝ, IsQuasiSLDirichletEigenvalue p 0 Q ω a b μ → ∃ k : ℕ, 1 ≤ k ∧ μ = lam k)
    {ψ₀ : ℕ → W1p0 volume (intervalDomain a b) 2} {y : ℕ → ℝ → ℝ} {α : ℕ → ℝ}
    (hψ_spec : ∀ k : ℕ, 1 ≤ k → IsNormalizedEigenpair p Q ω a b (lam k) (ψ₀ k) (y k) (α k)) :
    ∃ (ψ : ℕ → W1p0 volume Ω 2) (C₀ : ℝ),
      0 < C₀ ∧
      (∀ k : ℕ, 1 ≤ k → vsInnerOn ω Ω (ψ k) (ψ k) = 1) ∧
      (∀ j k : ℕ, 1 ≤ j → 1 ≤ k → j ≠ k → vsInnerOn ω Ω (ψ j) (ψ k) = 0) ∧
      (∀ (k : ℕ) (v : W1p0 volume Ω 2), 1 ≤ k →
        vsBilinOn p Q Ω (ψ k) v = lam k * vsInnerOn ω Ω (ψ k) v) ∧
      (∀ v : W1p0 volume Ω 2,
        HasSum (fun m : ℕ ↦ (vsInnerOn ω Ω (ψ (m + 1)) v) ^ 2) (vsInnerOn ω Ω v v)) ∧
      ∀ (v : W1p0 volume Ω 2) (N : ℕ),
        ∑ m ∈ Finset.range N, (lam (m + 1) + C₀) * (vsInnerOn ω Ω (ψ (m + 1)) v) ^ 2 ≤
          vsBilinOn p Q Ω v v + C₀ * vsInnerOn ω Ω v v := by
  obtain ⟨T, hT_surj, hT_ae, hinner_T⟩ := exists_sqrt_weight_clm_on hab hΩ hω hω_pos
  obtain ⟨C₀, c₀, Chi, hC₀_pos, hc₀_pos, hb_bound, hb_coerc⟩ :=
    exists_shift_bounds_on hab hΩ hp hp_pos hQ hω hω_pos
  exact ⟨fun k ↦ vsTransportVec hΩ_eq (ψ₀ k), C₀, hC₀_pos,
    vsTransport_norm hΩ_eq hψ_spec,
    vsTransport_orth hΩ_eq hlam_mono hψ_spec,
    vsTransport_eig hΩ_eq hψ_spec,
    vsExists_spectral_parseval_core hab hΩ hΩ_eq
      hp hp_pos hQ hω hlam_mono hlam_surj hψ_spec T hT_surj hT_ae hinner_T
      hc₀_pos (vsBound_of_vsW1p0Norm hb_bound) (vsCoerc_of_vsW1p0Norm hb_coerc),
    vsExists_spectral_bessel_core hab hΩ hΩ_eq
      hp hQ hω hlam_mono hψ_spec hc₀_pos (vsCoerc_of_vsW1p0Norm hb_coerc)⟩

/-- `ω`-weighted `L^2` Parseval identity and Bessel inequality for the Dirichlet eigenfunctions
of the self-adjoint problem `-(p y')' + Q y = λ ω y`. -/
theorem exists_quasiSL_spectral_expansion_on {p Q ω : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    {Ω : Opens (EuclideanSpace ℝ (Fin 1))} (hΩ_eq : Ω = intervalDomain a b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hQ : ContinuousOn Q (Icc a b)) (hω : ContinuousOn ω (Icc a b))
    (hω_pos : ∀ x ∈ Icc a b, 0 < ω x) {lam : ℕ → ℝ}
    (hlam_mono : StrictMonoOn lam (Ici 1))
    (hlam_eig : ∀ k : ℕ, 1 ≤ k → IsQuasiSLDirichletEigenvalue p 0 Q ω a b (lam k))
    (hlam_surj : ∀ μ : ℝ, IsQuasiSLDirichletEigenvalue p 0 Q ω a b μ → ∃ k : ℕ, 1 ≤ k ∧ μ = lam k) :
    ∃ (ψ : ℕ → W1p0 volume Ω 2) (C₀ : ℝ),
      0 < C₀ ∧
      (∀ k : ℕ, 1 ≤ k → vsInnerOn ω Ω (ψ k) (ψ k) = 1) ∧
      (∀ j k : ℕ, 1 ≤ j → 1 ≤ k → j ≠ k → vsInnerOn ω Ω (ψ j) (ψ k) = 0) ∧
      (∀ (k : ℕ) (v : W1p0 volume Ω 2), 1 ≤ k →
        vsBilinOn p Q Ω (ψ k) v = lam k * vsInnerOn ω Ω (ψ k) v) ∧
      (∀ v : W1p0 volume Ω 2,
        HasSum (fun m : ℕ ↦ (vsInnerOn ω Ω (ψ (m + 1)) v) ^ 2) (vsInnerOn ω Ω v v)) ∧
      ∀ (v : W1p0 volume Ω 2) (N : ℕ),
        ∑ m ∈ Finset.range N, (lam (m + 1) + C₀) * (vsInnerOn ω Ω (ψ (m + 1)) v) ^ 2 ≤
          vsBilinOn p Q Ω v v + C₀ * vsInnerOn ω Ω v v := by
  have hΩ : ∀ x ∈ Ω, x 0 ∈ Ioo a b := fun x hx ↦ by
    rw [hΩ_eq] at hx; exact mem_intervalDomain.1 hx
  obtain ⟨ψ₀, y, α, hψ_spec⟩ :=
    exists_normalized_eigensequence hab hp hp_pos hQ hω hω_pos hlam_eig
  exact vsExists_spectral_expansion_from_eigensequence hab hΩ hΩ_eq
    hp hp_pos hQ hω hω_pos hlam_mono hlam_surj hψ_spec

end Papers.arxiv_2508_12369
