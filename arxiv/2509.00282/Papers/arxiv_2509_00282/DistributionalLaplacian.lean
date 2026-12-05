
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Hnizdo, G. Vaman, "Novel distributional
   Laplacians and a Coulomb-gauge problem", arXiv:2509.00282, https://arxiv.org/abs/2509.00282v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00282.Defs
import Papers.arxiv_2509_00282.ClassicalLaplacian
import Papers.arxiv_2509_00282.EpsilonRegularization
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Distributional Laplacians of Cylindrical Kernels

This module establishes the three-dimensional distributional Laplacian identities of V. Hnizdo and
G. Vaman (`arXiv:2509.00282v1`, Section 2), verified under standard Lean axioms:

* `distLaplacian_logCylRadius`: `Δ̄ ln(s) = 2π δ(s)/s` (`\label{ln(s)}`, Eq. (4)).
* `tendsto_distLaplacian_logArsinhKernelReg` and `distLaplacian_logArsinhKernel`: weak limit as
  `ε → 0⁺` and distributional Laplacian
  `Δ̄ ln[a(z - b) + √(s² + a²(z - b)²)] = a(1 - a²)(z - b) / [s² + a²(z - b)²]^{3/2} +`
  `[1 - sgn(a(z - b))] δ(s)/s` for `a ≠ 0` (`\label{LapLn}`, Eqs. (17)–(18)).
* `distLaplacian_arsinhCyl` and `distLaplacian_arsinhCyl_one_zero`: main theorem
  `Δ̄ arsinh(a(z - b)/s) = a(1 - a²)(z - b) / [s² + a²(z - b)²]^{3/2} - sgn(a(z - b)) δ(s)/s`
  and its specialization `Δ̄ arsinh(z/s) = -sgn(z) δ(s)/s` (`\label{distrL}`,
  Eqs. (2)–(3)).

## Source correspondence

* `DistributionalLaplacians.tex`: Section 2, Eqs. `(2)`–`(4)` and
  `(17)`–`(19)`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_00282

open Complex Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology TopologicalSpace
open scoped Distributions Interval Real

/-! ### Null-set and local integrability helpers -/

private def axisSubmodule : Submodule ℝ Euclid3 where
  carrier := {r : Euclid3 | r 0 = 0 ∧ r 1 = 0}
  add_mem' {x y} hx hy := ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' c {x} hx := ⟨by simp [hx.1], by simp [hx.2]⟩

private lemma axisSubmodule_ne_top : axisSubmodule ≠ ⊤ := by
  intro h
  have hmem : cylPoint 1 0 0 ∈ axisSubmodule := by rw [h]; trivial
  have h0 : cylPoint 1 0 0 0 = 0 := hmem.1
  simp at h0

private lemma ae_cylRadius_pos : ∀ᵐ r : Euclid3 ∂volume, 0 < cylRadius r := by
  have hzero : volume (axisSubmodule : Set Euclid3) = 0 :=
    Measure.addHaar_submodule volume axisSubmodule axisSubmodule_ne_top
  rw [ae_iff]
  refine measure_mono_null (fun r hr ↦ ?_) hzero
  simp only [mem_ofPred_eq, not_lt] at hr
  have hsq : cylRadius r ^ 2 = 0 := by nlinarith [cylRadius_nonneg r]
  rw [cylRadius_sq] at hsq
  have h0 : r 0 ^ 2 ≤ 0 := by linarith [sq_nonneg (r 1)]
  have h1 : r 1 ^ 2 ≤ 0 := by linarith [sq_nonneg (r 0)]
  exact ⟨sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _)),
    sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))⟩

private lemma measurable_sign : Measurable Real.sign := by
  have hdef : Real.sign = fun x : ℝ ↦ if 0 < x then 1 else if x < 0 then -1 else 0 := by
    ext x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [Real.sign_of_neg hx]
      split_ifs with h1
      · linarith
      · rfl
    · simp
    · rw [Real.sign_of_pos hx]
      split_ifs with h1
      · rfl
      · exfalso; exact h1 hx
  rw [hdef]
  exact Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

private lemma locallyIntegrable_sign_linear (a b : ℝ) :
    LocallyIntegrable (fun z : ℝ ↦ Real.sign (a * (z - b))) volume := by
  have hmeas : AEStronglyMeasurable (fun z : ℝ ↦ Real.sign (a * (z - b))) volume :=
    (measurable_sign.comp
      (measurable_const.mul (measurable_id.sub measurable_const))).aestronglyMeasurable
  refine (locallyIntegrable_const (1 : ℝ)).mono hmeas (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg zero_le_one]
  rcases Real.sign_apply_eq (a * (z - b)) with h | h | h <;> simp [h]

private lemma locallyIntegrable_one_sub_sign_linear (a b : ℝ) :
    LocallyIntegrable (fun z : ℝ ↦ 1 - Real.sign (a * (z - b))) volume :=
  (locallyIntegrable_const (1 : ℝ)).sub (locallyIntegrable_sign_linear a b)

/-! ### Cylindrical Fubini and polar coordinates on `Euclid3` -/

private lemma continuous_cylPoint_of_continuous {X : Type*} [TopologicalSpace X]
    {fx fy fz : X → ℝ} (hx : Continuous fx) (hy : Continuous fy) (hz : Continuous fz) :
    Continuous (fun p : X ↦ cylPoint (fx p) (fy p) (fz p)) := by
  have hlin : (fun p : X ↦ cylPoint (fx p) (fy p) (fz p)) =
      fun p : X ↦ fx p • cylPoint 1 0 0 + fy p • cylPoint 0 1 0 + fz p • cylPoint 0 0 1 := by
    ext p i
    fin_cases i <;> simp
  rw [hlin]
  exact ((hx.smul continuous_const).add (hy.smul continuous_const)).add (hz.smul continuous_const)

private def cylEquiv : Euclid3 ≃ᵐ (ℝ × ℝ) × ℝ where
  toEquiv :=
    { toFun := fun r ↦ ((r 0, r 1), r 2)
      invFun := fun q ↦ cylPoint q.1.1 q.1.2 q.2
      left_inv := fun r ↦ by
        ext i
        fin_cases i <;> simp [cylPoint_def]
      right_inv := fun q ↦ by
        ext <;> simp [cylPoint_def] }
  measurable_toFun := by
    refine Measurable.prodMk (Measurable.prodMk ?_ ?_) ?_
    · exact (PiLp.continuous_apply 2 _ 0).measurable
    · exact (PiLp.continuous_apply 2 _ 1).measurable
    · exact (PiLp.continuous_apply 2 _ 2).measurable
  measurable_invFun :=
    (continuous_cylPoint_of_continuous
      (continuous_fst.comp continuous_fst)
      (continuous_snd.comp continuous_fst)
      continuous_snd).measurable

private abbrev Euclid2 : Type := EuclideanSpace ℝ (Fin 2)

private def splitCylLIE : Euclid3 ≃ₗᵢ[ℝ] WithLp 2 (Euclid2 × ℝ) where
  toFun r := WithLp.toLp 2 (WithLp.toLp 2 ![r 0, r 1], r 2)
  invFun u := cylPoint (u.ofLp.1 0) (u.ofLp.1 1) u.ofLp.2
  left_inv r := by
    ext i
    fin_cases i <;> simp [cylPoint_def]
  right_inv u := by
    apply WithLp.ofLp_injective
    ext i
    · fin_cases i <;> simp [cylPoint_def]
    · simp [cylPoint_def]
  map_add' r₁ r₂ := by
    apply WithLp.ofLp_injective
    ext i
    · fin_cases i <;> simp
    · simp
  map_smul' c r := by
    apply WithLp.ofLp_injective
    ext i
    · fin_cases i <;> simp
    · simp
  norm_map' r := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]

private lemma measurePreserving_cylEquiv : MeasurePreserving cylEquiv volume volume := by
  have h1 : MeasurePreserving (fun r : Euclid3 ↦ (splitCylLIE r).ofLp) volume volume :=
    MeasurePreserving.comp (WithLp.volume_preserving_ofLp Euclid2 ℝ) splitCylLIE.measurePreserving
  have h2 : MeasurePreserving (fun x : Euclid2 ↦ (x 0, x 1)) volume volume :=
    MeasurePreserving.comp (volume_preserving_finTwoArrow ℝ) (PiLp.volume_preserving_ofLp (Fin 2))
  have h3 : MeasurePreserving (fun p : Euclid2 × ℝ ↦ ((p.1 0, p.1 1), p.2)) volume volume :=
    h2.prod (MeasurePreserving.id volume)
  have hcomp : ((fun p : Euclid2 × ℝ ↦ ((p.1 0, p.1 1), p.2)) ∘
      fun r : Euclid3 ↦ (splitCylLIE r).ofLp) = cylEquiv := by
    ext r <;> rfl
  rw [← hcomp]
  exact MeasurePreserving.comp h3 h1

private lemma integral_xy_eq_polar {h : ℝ × ℝ → ℝ} (hh : Integrable h volume) :
    ∫ xy : ℝ × ℝ, h xy =
      ∫ s in Ioi (0 : ℝ), s * ∫ θ in (-Real.pi)..Real.pi, h (s * Real.cos θ, s * Real.sin θ) := by
  let hℂ : ℂ → ℝ := fun w ↦ h (Complex.measurableEquivRealProd w)
  have hhℂ : Integrable hℂ volume :=
    (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
      Complex.measurableEquivRealProd.measurableEmbedding).mpr hh
  have hcomp : ∫ w : ℂ, hℂ w = ∫ xy : ℝ × ℝ, h xy :=
    Complex.volume_preserving_equiv_real_prod.integral_comp' h
  rw [← hcomp, hhℂ.integral_eq_integral_circleMap 0]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  simp only [smul_eq_mul]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp [hℂ, circleMap, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

private lemma integral_euclid3_eq_cylPolar {g : Euclid3 → ℝ} (hg : Integrable g volume) :
    ∫ r : Euclid3, g r =
      ∫ z : ℝ, ∫ s in Ioi (0 : ℝ),
        s * ∫ θ in (-Real.pi)..Real.pi, g (cylPoint (s * Real.cos θ) (s * Real.sin θ) z) := by
  have hcomp : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ g (cylEquiv.symm q)) volume :=
    (measurePreserving_cylEquiv.symm.integrable_comp_emb
      cylEquiv.symm.measurableEmbedding).mpr hg
  rw [← measurePreserving_cylEquiv.symm.integral_comp' g]
  rw [Measure.volume_eq_prod] at hcomp ⊢
  rw [MeasureTheory.integral_prod_symm _ hcomp]
  refine integral_congr_ae ?_
  filter_upwards [hcomp.swap.prod_right_ae] with z hz
  have hz' : Integrable (fun xy : ℝ × ℝ ↦ g (cylEquiv.symm (xy, z))) volume := hz
  exact integral_xy_eq_polar hz'

/-! ### Azimuthal average of a test function -/

private def radialAvg (φ : 𝓓((⊤ : Opens Euclid3), ℝ)) (z s : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    ∫ θ in (-Real.pi)..Real.pi, (φ : Euclid3 → ℝ) (cylPoint (s * Real.cos θ) (s * Real.sin θ) z)

private lemma radialAvg_zero (φ : 𝓓((⊤ : Opens Euclid3), ℝ)) (z : ℝ) :
    radialAvg φ z 0 = φ (axisPoint z) := by
  simp only [radialAvg, zero_mul, cylPoint_def, axisPoint_def, intervalIntegral.integral_const,
    sub_neg_eq_add, two_mul, smul_eq_mul]
  have hpi : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  field_simp [hpi]

private lemma exists_support_bound (φ : 𝓓((⊤ : Opens Euclid3), ℝ)) :
    ∃ S : ℝ, 0 < S ∧ ∀ r : Euclid3, S < ‖r‖ → φ r = 0 := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp φ.hasCompactSupport.isCompact.isBounded
  refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right R 1), fun r hr ↦ ?_⟩
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  have hle := hR r hmem
  linarith [le_max_left R 1]

private lemma norm_cylPoint_polar (s θ z : ℝ) :
    ‖cylPoint (s * Real.cos θ) (s * Real.sin θ) z‖ ^ 2 = s ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [cylPoint_zero, cylPoint_one, cylPoint_two, Real.norm_eq_abs, sq_abs]
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  calc (s * Real.cos θ) ^ 2 + (s * Real.sin θ) ^ 2 + z ^ 2
      = s ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) + z ^ 2 := by ring
    _ = s ^ 2 * 1 + z ^ 2 := by rw [htrig]
    _ = s ^ 2 + z ^ 2 := by ring

private lemma cylRadius_cylPoint_polar {s : ℝ} (hs : 0 ≤ s) (θ z : ℝ) :
    cylRadius (cylPoint (s * Real.cos θ) (s * Real.sin θ) z) = s := by
  rw [cylRadius_cylPoint]
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have heq : (s * Real.cos θ) ^ 2 + (s * Real.sin θ) ^ 2 = s ^ 2 := by
    calc (s * Real.cos θ) ^ 2 + (s * Real.sin θ) ^ 2
        = s ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = s ^ 2 * 1 := by rw [htrig]
      _ = s ^ 2 := by ring
  rw [heq, Real.sqrt_sq hs]

private lemma exists_radialAvg_bounds (φ : 𝓓((⊤ : Opens Euclid3), ℝ)) :
    ∃ (S M : ℝ), 0 < S ∧ 0 ≤ M ∧
      (∀ z s : ℝ, S < |s| → radialAvg φ z s = 0) ∧
      (∀ z s : ℝ, S < |z| → radialAvg φ z s = 0) ∧
      (∀ z s : ℝ, |radialAvg φ z s| ≤ M) := by
  obtain ⟨S, hS, hsupp⟩ := exists_support_bound φ
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : Euclid3) S).exists_bound_of_continuousOn
    φ.continuous.continuousOn
  set M := max M₁ 0
  have hM : 0 ≤ M := le_max_right M₁ 0
  have hphi_bound : ∀ r : Euclid3, |φ r| ≤ M := by
    intro r
    by_cases hr : ‖r‖ ≤ S
    · have hmem : r ∈ closedBall (0 : Euclid3) S := by simpa [dist_zero_right] using hr
      have hle := hM₁ r hmem
      rw [Real.norm_eq_abs] at hle
      exact hle.trans (le_max_left M₁ 0)
    · push Not at hr
      rw [hsupp r hr, abs_zero]
      exact hM
  refine ⟨S, M, hS, hM, ?_, ?_, ?_⟩
  · intro z s hs
    unfold radialAvg
    have hzero : ∀ θ : ℝ,
        (φ : Euclid3 → ℝ) (cylPoint (s * Real.cos θ) (s * Real.sin θ) z) = 0 := by
      intro θ
      apply hsupp
      have hsq : S ^ 2 < ‖cylPoint (s * Real.cos θ) (s * Real.sin θ) z‖ ^ 2 := by
        rw [norm_cylPoint_polar]
        have hs2 : S ^ 2 < s ^ 2 := by
          rw [← sq_abs s]
          exact pow_lt_pow_left₀ hs hS.le two_ne_zero
        linarith [sq_nonneg z]
      rw [← Real.sqrt_sq hS.le, ← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_lt_sqrt (sq_nonneg S) hsq
    simp [hzero]
  · intro z s hz
    unfold radialAvg
    have hzero : ∀ θ : ℝ,
        (φ : Euclid3 → ℝ) (cylPoint (s * Real.cos θ) (s * Real.sin θ) z) = 0 := by
      intro θ
      apply hsupp
      have hsq : S ^ 2 < ‖cylPoint (s * Real.cos θ) (s * Real.sin θ) z‖ ^ 2 := by
        rw [norm_cylPoint_polar]
        have hz2 : S ^ 2 < z ^ 2 := by
          rw [← sq_abs z]
          exact pow_lt_pow_left₀ hz hS.le two_ne_zero
        linarith [sq_nonneg s]
      rw [← Real.sqrt_sq hS.le, ← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_lt_sqrt (sq_nonneg S) hsq
    simp [hzero]
  · intro z s
    unfold radialAvg
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (by positivity))]
    have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
      (a := -Real.pi) (b := Real.pi)
      (f := fun θ ↦ (φ : Euclid3 → ℝ) (cylPoint (s * Real.cos θ) (s * Real.sin θ) z))
      (fun θ _ ↦ by
        rw [Real.norm_eq_abs]
        exact hphi_bound _)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hpi_le)] at hint
    have hsub : Real.pi - -Real.pi = 2 * Real.pi := by ring
    rw [hsub] at hint
    calc (2 * Real.pi)⁻¹ *
          |∫ θ in (-Real.pi)..Real.pi,
            (φ : Euclid3 → ℝ) (cylPoint (s * Real.cos θ) (s * Real.sin θ) z)|
        ≤ (2 * Real.pi)⁻¹ * (M * (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr (by positivity))
      _ = M := by
          have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
          field_simp [hpi]

private lemma hasCompactSupport_radialAvg (φ : 𝓓((⊤ : Opens Euclid3), ℝ)) (z : ℝ) :
    HasCompactSupport (radialAvg φ z) := by
  obtain ⟨S, _, hS, _, hs_zero, _, _⟩ := exists_radialAvg_bounds φ
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -S) (b := S)) ?_
  intro s hs
  rw [Function.mem_support] at hs
  by_contra hnot
  rw [mem_Icc, not_and_or, not_le, not_le] at hnot
  apply hs
  apply hs_zero
  rcases hnot with hlt | hgt
  · rw [abs_of_neg (by linarith)]
    linarith
  · rw [abs_of_pos (lt_trans hS hgt)]
    exact hgt

private lemma hasDerivAt_cylPoint_radial (θ z s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ cylPoint (t * Real.cos θ) (t * Real.sin θ) z)
      (cylPoint (Real.cos θ) (Real.sin θ) 0) s := by
  have hlin : ∀ t : ℝ, cylPoint (t * Real.cos θ) (t * Real.sin θ) z =
      t • cylPoint (Real.cos θ) (Real.sin θ) 0 + cylPoint 0 0 z := by
    intro t
    ext i
    fin_cases i <;> simp
  simp_rw [hlin]
  simpa using ((hasDerivAt_id s).smul_const (cylPoint (Real.cos θ) (Real.sin θ) 0)).add_const
    (cylPoint 0 0 z)

private lemma contDiff_radialAvg (φ : 𝓓((⊤ : Opens Euclid3), ℝ)) (z : ℝ) :
    ContDiff ℝ 1 (radialAvg φ z) := by
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let μ : Measure ℝ := volume.restrict (Ioc (-Real.pi) Real.pi)
  have hμ_fin : IsFiniteMeasure μ := by
    rw [isFiniteMeasure_iff, Measure.restrict_apply_univ]
    exact measure_Ioc_lt_top
  have htop_ne : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have hfderiv_cont : Continuous (fderiv ℝ (φ : Euclid3 → ℝ)) :=
    φ.contDiff.continuous_fderiv htop_ne
  obtain ⟨K, hK_compact, hK_zero⟩ :
      ∃ K : Set Euclid3, IsCompact K ∧ ∀ r ∉ K, fderiv ℝ (φ : Euclid3 → ℝ) r = 0 :=
    ⟨tsupport (fderiv ℝ (φ : Euclid3 → ℝ)), φ.hasCompactSupport.fderiv ℝ,
      fun _ hr ↦ image_eq_zero_of_notMem_tsupport hr⟩
  obtain ⟨M', hM'⟩ := hK_compact.exists_bound_of_continuousOn hfderiv_cont.continuousOn
  set M := max M' 0
  have hM : 0 ≤ M := le_max_right M' 0
  have hM'_bound : ∀ r : Euclid3, ‖fderiv ℝ (φ : Euclid3 → ℝ) r‖ ≤ M := by
    intro r
    by_cases hr : r ∈ K
    · exact (hM' r hr).trans (le_max_left M' 0)
    · rw [hK_zero r hr, norm_zero]
      exact hM
  have hdir_bound : ∀ θ : ℝ, ‖cylPoint (Real.cos θ) (Real.sin θ) 0‖ ≤ 1 := by
    intro θ
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one,
      show cylPoint (Real.cos θ) (Real.sin θ) 0 = cylPoint (1 * Real.cos θ) (1 * Real.sin θ) 0 by
        simp,
      norm_cylPoint_polar]
    simp
  let F : ℝ → ℝ → ℝ := fun s θ ↦
    (φ : Euclid3 → ℝ) (cylPoint (s * Real.cos θ) (s * Real.sin θ) z)
  let F' : ℝ → ℝ → ℝ := fun s θ ↦
    fderiv ℝ (φ : Euclid3 → ℝ) (cylPoint (s * Real.cos θ) (s * Real.sin θ) z)
      (cylPoint (Real.cos θ) (Real.sin θ) 0)
  have hF_cont : ∀ s : ℝ, Continuous (F s) := fun s ↦
    φ.continuous.comp (continuous_cylPoint_of_continuous
      (continuous_const.mul Real.continuous_cos)
      (continuous_const.mul Real.continuous_sin)
      continuous_const)
  have hF'_cont : ∀ s : ℝ, Continuous (F' s) := fun s ↦ by
    have hpt : Continuous fun θ : ℝ ↦ cylPoint (s * Real.cos θ) (s * Real.sin θ) z :=
      continuous_cylPoint_of_continuous
        (continuous_const.mul Real.continuous_cos)
        (continuous_const.mul Real.continuous_sin)
        continuous_const
    have hvec : Continuous fun θ : ℝ ↦ cylPoint (Real.cos θ) (Real.sin θ) 0 :=
      continuous_cylPoint_of_continuous
        Real.continuous_cos Real.continuous_sin continuous_const
    exact (hfderiv_cont.comp hpt).clm_apply hvec
  have hF'_le : ∀ s θ : ℝ, ‖F' s θ‖ ≤ M := fun s θ ↦ by
    calc ‖F' s θ‖
        ≤ ‖fderiv ℝ (φ : Euclid3 → ℝ) (cylPoint (s * Real.cos θ) (s * Real.sin θ) z)‖ *
            ‖cylPoint (Real.cos θ) (Real.sin θ) 0‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * 1 := mul_le_mul (hM'_bound _) (hdir_bound θ) (norm_nonneg _) hM
      _ = M := mul_one M
  have hderiv : ∀ s : ℝ, HasDerivAt (radialAvg φ z) ((2 * Real.pi)⁻¹ * ∫ θ, F' s θ ∂μ) s := by
    intro s
    have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (μ := μ) (s := univ) (x₀ := s) (bound := fun _ ↦ M)
      univ_mem
      (Filter.Eventually.of_forall fun t ↦ (hF_cont t).aestronglyMeasurable)
      ((hF_cont s).integrableOn_Ioc)
      ((hF'_cont s).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun θ t _ ↦ hF'_le t θ)
      (integrable_const M)
      (Filter.Eventually.of_forall fun θ t _ ↦ by
        have hφ := ((φ.contDiff.differentiable htop_ne)
          (cylPoint (t * Real.cos θ) (t * Real.sin θ) z)).hasFDerivAt
        exact hφ.comp_hasDerivAt t (hasDerivAt_cylPoint_radial θ z t))
    have hrew : radialAvg φ z = fun t : ℝ ↦ (2 * Real.pi)⁻¹ * ∫ θ, F t θ ∂μ := by
      ext t
      simp [radialAvg, F, μ, intervalIntegral.integral_of_le hpi_le]
    rw [hrew]
    exact hmain.2.const_mul (2 * Real.pi)⁻¹
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hderiv s).differentiableAt, ?_⟩
  have hderiv_eq : deriv (radialAvg φ z) = fun s : ℝ ↦ (2 * Real.pi)⁻¹ * ∫ θ, F' s θ ∂μ :=
    funext fun s ↦ (hderiv s).deriv
  rw [hderiv_eq]
  refine continuous_const.mul (continuous_of_dominated (μ := μ) (bound := fun _ ↦ M)
    (fun s ↦ (hF'_cont s).aestronglyMeasurable)
    (fun s ↦ Filter.Eventually.of_forall fun θ ↦ hF'_le s θ)
    (integrable_const M)
    (Filter.Eventually.of_forall fun θ ↦ ?_))
  have hpt_s : Continuous fun s : ℝ ↦ cylPoint (s * Real.cos θ) (s * Real.sin θ) z :=
    continuous_cylPoint_of_continuous
      (continuous_id.mul continuous_const)
      (continuous_id.mul continuous_const)
      continuous_const
  exact (hfderiv_cont.comp hpt_s).clm_apply continuous_const

/-! ### Left-hand side `ε → 0⁺` limit by Dominated Convergence -/

private lemma distLaplacian_logArsinhKernelReg_eq_rhs (a b : ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (φ : 𝓓((⊤ : Opens Euclid3), ℝ)) :
    distLaplacian (Distribution.ofFun (⊤ : Opens Euclid3)
      (logArsinhKernelReg a b ε) volume ⊤) φ =
      ∫ r : Euclid3, (φ : Euclid3 → ℝ) r * Δ (logArsinhKernelReg a b ε) r := by
  rw [distLaplacian_ofFun_apply (locallyIntegrable_logArsinhKernelReg a b ε hε)]
  have hgreen :=
    (contDiff_logArsinhKernelReg a b ε hε).contDiffOn
      |>.integral_laplacian_smul_eq_integral_smul_laplacian
        (Ω := (⊤ : Opens Euclid3)) (μ := volume) φ
  simpa only [smul_eq_mul] using hgreen

private lemma tendsto_distLaplacian_logArsinhKernelReg_lhs (a b : ℝ)
    (φ : 𝓓((⊤ : Opens Euclid3), ℝ)) :
    Tendsto
      (fun ε : ℝ ↦
        distLaplacian (Distribution.ofFun (⊤ : Opens Euclid3)
          (logArsinhKernelReg a b ε) volume ⊤) φ)
      (𝓝[>] 0)
      (𝓝 (distLaplacian (Distribution.ofFun (⊤ : Opens Euclid3)
        (logArsinhKernel a b) volume ⊤) φ)) := by
  rw [distLaplacian_ofFun_apply (locallyIntegrable_logArsinhKernel a b)]
  have heq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      distLaplacian (Distribution.ofFun (⊤ : Opens Euclid3)
        (logArsinhKernelReg a b ε) volume ⊤) φ =
      ∫ r : Euclid3, Δ (φ : Euclid3 → ℝ) r * logArsinhKernelReg a b ε r := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [distLaplacian_ofFun_apply (locallyIntegrable_logArsinhKernelReg a b ε hε.ne')]
  rw [tendsto_congr' heq]
  let ψ : 𝓓((⊤ : Opens Euclid3), ℝ) :=
    LineDeriv.laplacianCLM ℝ Euclid3 𝓓((⊤ : Opens Euclid3), ℝ) φ
  have hψ_coe : ∀ r : Euclid3, (ψ : Euclid3 → ℝ) r = Δ (φ : Euclid3 → ℝ) r :=
    TestFunction.laplacianCLM_apply φ
  have hcont_cyl : Continuous cylRadius := by
    rw [show cylRadius = fun r : Euclid3 ↦ Real.sqrt (r 0 ^ 2 + r 1 ^ 2) from
      funext cylRadius_def]
    exact (((PiLp.continuous_apply 2 _ 0).pow 2).add ((PiLp.continuous_apply 2 _ 1).pow 2)).sqrt
  have hcont_log : Continuous
      (fun r : Euclid3 ↦ Real.log (cylRadius r + 2 * |a * (r 2 - b)| + 1)) := by
    refine Continuous.log ?_ fun r ↦ ?_
    · exact (hcont_cyl.add (continuous_const.mul
        (continuous_const.mul ((PiLp.continuous_apply 2 _ 2).sub continuous_const)).abs)).add
        continuous_const
    · have h1 : 0 ≤ cylRadius r := cylRadius_nonneg r
      have h2 : 0 ≤ 2 * |a * (r 2 - b)| := by positivity
      linarith
  let domFun : Euclid3 → ℝ := fun r ↦
    |Δ (φ : Euclid3 → ℝ) r| *
      (|logArsinhKernel a b r| + Real.log (cylRadius r + 2 * |a * (r 2 - b)| + 1))
  have hdom_int : Integrable domFun volume := by
    have hnorm_loc : LocallyIntegrable (fun r : Euclid3 ↦ |logArsinhKernel a b r|) volume := by
      have h1 := (locallyIntegrableOn_univ.mpr (locallyIntegrable_logArsinhKernel a b)).norm
      simpa only [Real.norm_eq_abs] using locallyIntegrableOn_univ.mp h1
    have hloc : LocallyIntegrable
        (fun r : Euclid3 ↦
          |logArsinhKernel a b r| + Real.log (cylRadius r + 2 * |a * (r 2 - b)| + 1)) volume :=
      hnorm_loc.add hcont_log.locallyIntegrable
    have hint := ψ.integrable_smul (hloc.locallyIntegrableOn (⊤ : Opens Euclid3))
    refine hint.norm.congr (Filter.Eventually.of_forall fun r ↦ ?_)
    have hnonneg : 0 ≤ |logArsinhKernel a b r| +
        Real.log (cylRadius r + 2 * |a * (r 2 - b)| + 1) := by
      have h1 : 0 ≤ |logArsinhKernel a b r| := abs_nonneg _
      have h2 : 0 ≤ Real.log (cylRadius r + 2 * |a * (r 2 - b)| + 1) :=
        Real.log_nonneg (by linarith [cylRadius_nonneg r, abs_nonneg (a * (r 2 - b))])
      linarith
    dsimp only [domFun]
    rw [hψ_coe, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hnonneg]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence domFun ?_ ?_ hdom_int ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hloc := locallyIntegrable_logArsinhKernelReg a b ε hε.ne'
    have hint := ψ.integrable_smul (hloc.locallyIntegrableOn (⊤ : Opens Euclid3))
    exact (hint.congr (Filter.Eventually.of_forall fun r ↦ by
      simp [hψ_coe, smul_eq_mul])).aestronglyMeasurable
  · have hnhds : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT zero_lt_one
    filter_upwards [hnhds] with ε hε
    filter_upwards [ae_cylRadius_pos] with r hs
    set s := cylRadius r
    set A := a * (r 2 - b)
    set R0 := Real.sqrt (s ^ 2 + A ^ 2)
    set Rε := Real.sqrt (s ^ 2 + A ^ 2 + ε ^ 2)
    have hA2 : a ^ 2 * (r 2 - b) ^ 2 = A ^ 2 := by dsimp [A]; ring
    have hR0_pos : 0 < R0 := Real.sqrt_pos.mpr (by positivity)
    have hRε_le : Rε ≤ s + |A| + 1 := by
      have hle : s ^ 2 + A ^ 2 + ε ^ 2 ≤ (s + |A| + 1) ^ 2 := by
        have h1 : ε ^ 2 ≤ 1 := by nlinarith [hε.1, hε.2]
        have h2 : 0 ≤ 2 * s * |A| + 2 * s + 2 * |A| := by positivity
        nlinarith [sq_abs A]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hle⟩
    have hu0_pos : 0 < A + R0 := by
      have hlt : |A| < R0 := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg A) (by nlinarith [sq_pos_of_pos hs])
      linarith [neg_abs_le A]
    have hu0_le_uε : A + R0 ≤ A + Rε := by
      have hR_le : R0 ≤ Rε := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
      linarith
    have huε_le : A + Rε ≤ s + 2 * |A| + 1 := by
      linarith [le_abs_self A]
    have hlog_ge : Real.log (A + R0) ≤ Real.log (A + Rε) :=
      Real.log_le_log hu0_pos hu0_le_uε
    have hlog_le : Real.log (A + Rε) ≤ Real.log (s + 2 * |A| + 1) :=
      Real.log_le_log (lt_of_lt_of_le hu0_pos hu0_le_uε) huε_le
    have habs_le : |Real.log (A + Rε)| ≤ |Real.log (A + R0)| + Real.log (s + 2 * |A| + 1) := by
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (Real.log (A + R0)),
          Real.log_nonneg (by linarith [hs.le, abs_nonneg A] : 1 ≤ s + 2 * |A| + 1)]
      · linarith [abs_nonneg (Real.log (A + R0))]
    rw [Real.norm_eq_abs, abs_mul]
    dsimp only [domFun]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [logArsinhKernelReg_def, logArsinhKernel_def, hA2]
    exact habs_le
  · filter_upwards [ae_cylRadius_pos] with r hs
    set s := cylRadius r
    set A := a * (r 2 - b)
    have hA2 : a ^ 2 * (r 2 - b) ^ 2 = A ^ 2 := by dsimp [A]; ring
    have hu0_pos : 0 < A + Real.sqrt (s ^ 2 + A ^ 2) := by
      have hlt : |A| < Real.sqrt (s ^ 2 + A ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg A) (by nlinarith [sq_pos_of_pos hs])
      linarith [neg_abs_le A]
    have hcont : Continuous fun ε : ℝ ↦
        Δ (φ : Euclid3 → ℝ) r *
          Real.log (A + Real.sqrt (s ^ 2 + A ^ 2 + ε ^ 2)) := by
      refine continuous_const.mul (Continuous.log ?_ fun ε ↦ ?_)
      · exact continuous_const.add ((continuous_const.add (continuous_pow 2)).sqrt)
      · have hle : Real.sqrt (s ^ 2 + A ^ 2) ≤ Real.sqrt (s ^ 2 + A ^ 2 + ε ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
        linarith
    have h0 := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h0
    rw [logArsinhKernel_def, hA2]
    refine h0.congr (fun ε ↦ ?_)
    rw [logArsinhKernelReg_def, hA2]

/-! ### Cylindrical radial reduction of `⟨Δ̄ w_ε, φ⟩` -/

private lemma integrable_test_mul_laplacianReg (a b : ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (φ : 𝓓((⊤ : Opens Euclid3), ℝ)) :
    Integrable (fun r : Euclid3 ↦ (φ : Euclid3 → ℝ) r * Δ (logArsinhKernelReg a b ε) r) volume := by
  have hcdo : ContDiffOn ℝ 2 (logArsinhKernelReg a b ε) (univ : Set Euclid3) :=
    (contDiff_logArsinhKernelReg a b ε hε).contDiffOn
  have hcont : Continuous (Δ (logArsinhKernelReg a b ε)) :=
    continuousOn_univ.mp (hcdo.continuousOn_laplacian isOpen_univ)
  simpa [smul_eq_mul] using φ.integrable_smul (hcont.locallyIntegrable.locallyIntegrableOn _)

private lemma distLaplacian_logArsinhKernelReg_eq_cylIntegral (a b : ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (φ : 𝓓((⊤ : Opens Euclid3), ℝ)) :
    distLaplacian (Distribution.ofFun (⊤ : Opens Euclid3)
      (logArsinhKernelReg a b ε) volume ⊤) φ =
      ∫ z : ℝ, (2 * Real.pi) *
        ∫ s in Ioi (0 : ℝ), s * radialAvg φ z s * radialLaplacianLogReg a b ε z s := by
  rw [distLaplacian_logArsinhKernelReg_eq_rhs a b hε φ,
    integral_euclid3_eq_cylPolar (integrable_test_mul_laplacianReg a b hε φ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  beta_reduce
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  have hlap : ∀ θ : ℝ,
      Δ (logArsinhKernelReg a b ε) (cylPoint (s * Real.cos θ) (s * Real.sin θ) z) =
        radialLaplacianLogReg a b ε z s := by
    intro θ
    rw [laplacian_logArsinhKernelReg a b ε hε, radialLaplacianLogReg_def]
    dsimp only
    rw [regRemainderB_def, regRemainderC_def, radialRegB_def, radialRegC_def,
      cylRadius_cylPoint_polar hs.le, cylPoint_two]
  simp_rw [hlap, intervalIntegral.integral_mul_const]
  unfold radialAvg
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  field_simp [hpi]

private lemma aestronglyMeasurable_cylRadialIntegral (a b : ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (φ : 𝓓((⊤ : Opens Euclid3), ℝ)) :
    AEStronglyMeasurable
      (fun z : ℝ ↦ (2 * Real.pi) *
        ∫ s in Ioi (0 : ℝ), s * radialAvg φ z s * radialLaplacianLogReg a b ε z s) volume := by
  have hint0 := integrable_test_mul_laplacianReg a b hε φ
  have hcomp : Integrable
      (fun q : (ℝ × ℝ) × ℝ ↦
        (φ : Euclid3 → ℝ) (cylEquiv.symm q) *
          Δ (logArsinhKernelReg a b ε) (cylEquiv.symm q)) volume :=
    (measurePreserving_cylEquiv.symm.integrable_comp_emb
      cylEquiv.symm.measurableEmbedding).mpr hint0
  rw [Measure.volume_eq_prod] at hcomp
  refine (hcomp.integral_prod_right).aestronglyMeasurable.congr ?_
  filter_upwards [hcomp.swap.prod_right_ae] with z hz
  have hz' : Integrable
      (fun xy : ℝ × ℝ ↦
        (φ : Euclid3 → ℝ) (cylEquiv.symm (xy, z)) *
          Δ (logArsinhKernelReg a b ε) (cylEquiv.symm (xy, z))) volume := hz
  rw [integral_xy_eq_polar hz', ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  have hlap : ∀ θ : ℝ,
      Δ (logArsinhKernelReg a b ε) (cylPoint (s * Real.cos θ) (s * Real.sin θ) z) =
        radialLaplacianLogReg a b ε z s := by
    intro θ
    rw [laplacian_logArsinhKernelReg a b ε hε, radialLaplacianLogReg_def]
    dsimp only
    rw [regRemainderB_def, regRemainderC_def, radialRegB_def, radialRegC_def,
      cylRadius_cylPoint_polar hs.le, cylPoint_two]
  change s * ∫ θ in (-Real.pi)..Real.pi,
      (φ : Euclid3 → ℝ) (cylPoint (s * Real.cos θ) (s * Real.sin θ) z) *
        Δ (logArsinhKernelReg a b ε) (cylPoint (s * Real.cos θ) (s * Real.sin θ) z) =
    2 * Real.pi * (s * radialAvg φ z s * radialLaplacianLogReg a b ε z s)
  simp_rw [hlap, intervalIntegral.integral_mul_const]
  unfold radialAvg
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  field_simp [hpi]

/-! ### Distributional Laplacian of `ln(s)` (Eq. 4) -/

private lemma integral_Ioi_two_mul_div_sq_add_one_sq :
    ∫ t in Ioi (0 : ℝ), 2 * t / (t ^ 2 + 1) ^ 2 = 1 := by
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ -(x ^ 2 + 1)⁻¹) (2 * t / (t ^ 2 + 1) ^ 2) t := by
    intro t _
    have hpos : t ^ 2 + 1 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 1) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).add_const (1 : ℝ)
    convert (h1.inv hpos).neg using 1
    field_simp
  have htend : Tendsto (fun x : ℝ ↦ -(x ^ 2 + 1)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ 2 + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 (tendsto_pow_atTop two_ne_zero)
    simpa using (tendsto_inv_atTop_zero.comp h1).neg
  have hres := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun t (ht : 0 < t) ↦ by positivity) htend
  simpa using hres

private lemma integrableOn_Ioi_two_mul_div_sq_add_one_sq :
    IntegrableOn (fun t : ℝ ↦ 2 * t / (t ^ 2 + 1) ^ 2) (Ioi 0) volume := by
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ -(x ^ 2 + 1)⁻¹) (2 * t / (t ^ 2 + 1) ^ 2) t := by
    intro t _
    have hpos : t ^ 2 + 1 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 1) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).add_const (1 : ℝ)
    convert (h1.inv hpos).neg using 1
    field_simp
  have htend : Tendsto (fun x : ℝ ↦ -(x ^ 2 + 1)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ 2 + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 (tendsto_pow_atTop two_ne_zero)
    simpa using (tendsto_inv_atTop_zero.comp h1).neg
  exact integrableOn_Ioi_deriv_of_nonneg' hderiv (fun t (ht : 0 < t) ↦ by positivity) htend

private lemma radialLaplacianLogReg_zero_zero {ε : ℝ} (hε : ε ≠ 0) (z s : ℝ) :
    radialLaplacianLogReg 0 0 ε z s = 2 * ε ^ 2 / (s ^ 2 + ε ^ 2) ^ 2 := by
  rw [radialLaplacianLogReg_def]
  dsimp only
  rw [radialRegB_def, radialRegC_def]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div, add_zero,
    zero_add]
  have hrad_pos : 0 < s ^ 2 + ε ^ 2 := by linarith [sq_nonneg s, sq_pos_of_ne_zero hε]
  rw [Real.sq_sqrt hrad_pos.le]
  ring

private lemma tendsto_radial_integral_logCylKernel (φ : 𝓓((⊤ : Opens Euclid3), ℝ)) (z : ℝ) :
    Tendsto
      (fun ε : ℝ ↦ ∫ s in Ioi (0 : ℝ), s * radialAvg φ z s * radialLaplacianLogReg 0 0 ε z s)
      (𝓝[>] 0)
      (𝓝 (φ (axisPoint z))) := by
  obtain ⟨_, M, _, _, _, _, havg_le⟩ := exists_radialAvg_bounds φ
  have hscale : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∫ s in Ioi (0 : ℝ), s * radialAvg φ z s * radialLaplacianLogReg 0 0 ε z s =
        ∫ t in Ioi (0 : ℝ), radialAvg φ z (ε * t) * (2 * t / (t ^ 2 + 1) ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi'
      (fun s : ℝ ↦ s * radialAvg φ z s * radialLaplacianLogReg 0 0 ε z s) 0 hε
    rw [mul_zero] at hcomp
    rw [← hcomp, smul_eq_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [radialLaplacianLogReg_zero_zero hε.ne']
    have hden : ((ε * t) ^ 2 + ε ^ 2) ^ 2 = ε ^ 4 * (t ^ 2 + 1) ^ 2 := by ring
    rw [hden]
    have hε0 : ε ≠ 0 := hε.ne'
    field_simp [hε0]
  rw [tendsto_congr' hscale]
  have hdom : Tendsto
      (fun ε : ℝ ↦ ∫ t in Ioi (0 : ℝ), radialAvg φ z (ε * t) * (2 * t / (t ^ 2 + 1) ^ 2))
      (𝓝[>] 0)
      (𝓝 (∫ t in Ioi (0 : ℝ), φ (axisPoint z) * (2 * t / (t ^ 2 + 1) ^ 2))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ ↦ M * (2 * t / (t ^ 2 + 1) ^ 2)) ?_ ?_
      (integrableOn_Ioi_two_mul_div_sq_add_one_sq.const_mul M) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      have hcont : Continuous fun t : ℝ ↦ radialAvg φ z (ε * t) * (2 * t / (t ^ 2 + 1) ^ 2) := by
        refine ((contDiff_radialAvg φ z).continuous.comp
          (continuous_const.mul continuous_id)).mul ?_
        exact (continuous_const.mul continuous_id).div
          (((continuous_pow 2).add continuous_const).pow 2) (fun t ↦ by positivity)
      exact hcont.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε _
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [Real.norm_eq_abs, abs_mul]
      have hpos : 0 ≤ 2 * t / (t ^ 2 + 1) ^ 2 := div_nonneg (by linarith) (by positivity)
      rw [abs_of_nonneg hpos]
      exact mul_le_mul_of_nonneg_right (havg_le z (ε * t)) hpos
    · refine ae_of_all _ fun t ↦ ?_
      have hcont : Continuous fun ε : ℝ ↦ radialAvg φ z (ε * t) * (2 * t / (t ^ 2 + 1) ^ 2) :=
        ((contDiff_radialAvg φ z).continuous.comp (continuous_id.mul continuous_const)).mul
          continuous_const
      have h0 := hcont.continuousAt (x := (0 : ℝ))
      simpa [radialAvg_zero] using h0.tendsto.mono_left nhdsWithin_le_nhds
  rw [integral_const_mul, integral_Ioi_two_mul_div_sq_add_one_sq, mul_one] at hdom
  exact hdom

/-- Distributional Laplacian of `ln(s)` in three dimensions: `Δ̄ ln(s) = 2π δ(s)/s`,
corresponding to Section 2 Eq. `(4)`. -/
theorem distLaplacian_logCylRadius :
    distLaplacian (Distribution.ofFun (⊤ : Opens Euclid3) logCylRadius volume ⊤) =
      cylAxisDelta 1 := by
  have hlog_eq : logArsinhKernel 0 0 = logCylRadius := by
    ext r
    rw [logArsinhKernel_def, logCylRadius_def]
    simp only [zero_mul, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, Real.sqrt_sq (cylRadius_nonneg r)]
  ext φ
  have hlhs := tendsto_distLaplacian_logArsinhKernelReg_lhs 0 0 φ
  rw [hlog_eq] at hlhs
  obtain ⟨S, M, hS, _, _, hz_zero, havg_le⟩ := exists_radialAvg_bounds φ
  let domZ : ℝ → ℝ := (Icc (-S) S).indicator (fun _ ↦ 2 * Real.pi * M)
  have hdomZ_int : Integrable domZ volume :=
    (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  have hrhs : Tendsto
      (fun ε : ℝ ↦
        distLaplacian (Distribution.ofFun (⊤ : Opens Euclid3)
          (logArsinhKernelReg 0 0 ε) volume ⊤) φ)
      (𝓝[>] 0)
      (𝓝 (cylAxisDelta 1 φ)) := by
    have heq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        distLaplacian (Distribution.ofFun (⊤ : Opens Euclid3)
          (logArsinhKernelReg 0 0 ε) volume ⊤) φ =
        ∫ z : ℝ, (2 * Real.pi) *
          ∫ s in Ioi (0 : ℝ), s * radialAvg φ z s * radialLaplacianLogReg 0 0 ε z s := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact distLaplacian_logArsinhKernelReg_eq_cylIntegral 0 0 hε.ne' φ
    rw [tendsto_congr' heq]
    have hdom : Tendsto
        (fun ε : ℝ ↦
          ∫ z : ℝ, (2 * Real.pi) *
            ∫ s in Ioi (0 : ℝ), s * radialAvg φ z s * radialLaplacianLogReg 0 0 ε z s)
        (𝓝[>] 0)
        (𝓝 (∫ z : ℝ, (2 * Real.pi) * φ (axisPoint z))) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence domZ ?_ ?_ hdomZ_int ?_
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        exact aestronglyMeasurable_cylRadialIntegral 0 0 hε.ne' φ
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        refine ae_of_all _ fun z ↦ ?_
        by_cases hz : z ∈ Icc (-S) S
        · simp only [domZ, indicator_of_mem hz, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hscale := MeasureTheory.integral_comp_mul_left_Ioi'
            (fun s : ℝ ↦ s * radialAvg φ z s * radialLaplacianLogReg 0 0 ε z s) 0 hε
          rw [mul_zero] at hscale
          rw [← hscale, smul_eq_mul, ← integral_const_mul, ← Real.norm_eq_abs]
          have hpt_le : ∀ t ∈ Ioi (0 : ℝ),
              ‖ε * ((ε * t) * radialAvg φ z (ε * t) * radialLaplacianLogReg 0 0 ε z (ε * t))‖ ≤
                M * (2 * t / (t ^ 2 + 1) ^ 2) := by
            intro t (ht : 0 < t)
            rw [radialLaplacianLogReg_zero_zero hε.ne']
            have hden : ((ε * t) ^ 2 + ε ^ 2) ^ 2 = ε ^ 4 * (t ^ 2 + 1) ^ 2 := by ring
            have hε0 : ε ≠ 0 := hε.ne'
            have heq_t : ε * ((ε * t) * radialAvg φ z (ε * t) *
                (2 * ε ^ 2 / ((ε * t) ^ 2 + ε ^ 2) ^ 2)) =
                radialAvg φ z (ε * t) * (2 * t / (t ^ 2 + 1) ^ 2) := by
              rw [hden]
              field_simp [hε0]
            rw [heq_t, Real.norm_eq_abs, abs_mul]
            have hpos : 0 ≤ 2 * t / (t ^ 2 + 1) ^ 2 := div_nonneg (by linarith) (by positivity)
            rw [abs_of_nonneg hpos]
            exact mul_le_mul_of_nonneg_right (havg_le z (ε * t)) hpos
          calc ‖∫ t in Ioi (0 : ℝ),
                ε * ((ε * t) * radialAvg φ z (ε * t) * radialLaplacianLogReg 0 0 ε z (ε * t))‖
              ≤ ∫ t in Ioi (0 : ℝ), M * (2 * t / (t ^ 2 + 1) ^ 2) :=
                norm_integral_le_of_norm_le
                  (integrableOn_Ioi_two_mul_div_sq_add_one_sq.const_mul M)
                  (ae_restrict_of_forall_mem measurableSet_Ioi hpt_le)
            _ = M := by
                rw [integral_const_mul, integral_Ioi_two_mul_div_sq_add_one_sq, mul_one]
        · have hz_abs : S < |z| := by
            rw [mem_Icc, not_and_or, not_le, not_le] at hz
            rcases hz with hlt | hgt
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (lt_trans hS hgt)]; exact hgt
          have h0 : ∫ s in Ioi (0 : ℝ), s * radialAvg φ z s * radialLaplacianLogReg 0 0 ε z s = 0 :=
            setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦ by simp [hz_zero z s hz_abs]
          simp [domZ, indicator_of_notMem hz, h0]
      · refine ae_of_all _ fun z ↦
          (tendsto_radial_integral_logCylKernel φ z).const_mul (2 * Real.pi)
    have h1_def : (1 : ℝ → ℝ) = fun _ ↦ 1 := rfl
    rw [h1_def, cylAxisDelta_apply (locallyIntegrable_const 1)]
    simpa [integral_const_mul] using hdom
  exact tendsto_nhds_unique hlhs hrhs

/-! ### Uniform-in-`z` radial bounds and weak limit of `Δ̄ w_ε` (Eqs. 17–18) -/

private lemma integral_mul_abs_div_rpow_le_one {A S : ℝ} (hA : A ≠ 0) :
    ∫ s in (0 : ℝ)..S, s * |A| / (s ^ 2 + A ^ 2) ^ ((3 : ℝ) / 2) ≤ 1 := by
  have hA2 : 0 < A ^ 2 := sq_pos_of_ne_zero hA
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) S,
      HasDerivAt (fun x : ℝ ↦ -|A| / Real.sqrt (x ^ 2 + A ^ 2))
        (s * |A| / (s ^ 2 + A ^ 2) ^ ((3 : ℝ) / 2)) s := by
    intro s _
    have hrad : 0 < s ^ 2 + A ^ 2 := by positivity
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 + A ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s).add_const (A ^ 2)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.sqrt (x ^ 2 + A ^ 2))
        ((2 * s) / (2 * Real.sqrt (s ^ 2 + A ^ 2))) s :=
      HasDerivAt.sqrt h1 hrad.ne'
    have h3 := (hasDerivAt_const s (-|A|)).div h2 (Real.sqrt_pos.mpr hrad).ne'
    convert h3 using 1
    have hpow : (s ^ 2 + A ^ 2) ^ ((3 : ℝ) / 2) = (Real.sqrt (s ^ 2 + A ^ 2)) ^ 3 := by
      have hexp : ((3 : ℝ) / 2) = (1 / 2 : ℝ) * (3 : ℕ) := by norm_num
      rw [hexp, Real.rpow_mul hrad.le, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    rw [hpow]
    have hsq_ne : Real.sqrt (s ^ 2 + A ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
    field_simp
    ring
  have hint : IntervalIntegrable (fun s : ℝ ↦ s * |A| / (s ^ 2 + A ^ 2) ^ ((3 : ℝ) / 2))
      volume 0 S := by
    refine Continuous.intervalIntegrable ?_ 0 S
    refine (continuous_id.mul continuous_const).div ?_ (fun s ↦ ?_)
    · exact ((by fun_prop : Continuous fun s : ℝ ↦ s ^ 2 + A ^ 2).rpow_const
        (fun s ↦ Or.inl (by positivity))).congr (fun _ ↦ rfl)
    · exact (Real.rpow_pos_of_pos (by positivity) _).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
    Real.sqrt_sq_eq_abs]
  have hAbs_ne : |A| ≠ 0 := abs_ne_zero.mpr hA
  have h0 : -|A| / |A| = -1 := by field_simp [hAbs_ne]
  have hnonpos : -|A| / Real.sqrt (S ^ 2 + A ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg A)) (Real.sqrt_nonneg _)
  linarith

private lemma rad_pos_local {A ε : ℝ} (hε : ε ≠ 0) (s : ℝ) :
    0 < s ^ 2 + A ^ 2 + ε ^ 2 := by
  linarith [sq_nonneg s, sq_nonneg A, sq_pos_of_ne_zero hε]

private lemma abs_lt_sqrt_rad_local {A ε : ℝ} (hε : ε ≠ 0) (s : ℝ) :
    |A| < Real.sqrt (s ^ 2 + A ^ 2 + ε ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg A) (by linarith [sq_nonneg s, sq_pos_of_ne_zero hε])

private lemma continuous_radialRegB_local {A ε : ℝ} (hε : ε ≠ 0) :
    Continuous (radialRegB A ε) := by
  have hfun : radialRegB A ε =
      fun s : ℝ ↦ 2 / ((s ^ 2 + A ^ 2 + ε ^ 2) * (A + Real.sqrt (s ^ 2 + A ^ 2 + ε ^ 2)) ^ 2) :=
    funext (radialRegB_def A ε)
  rw [hfun]
  refine continuous_const.div (Continuous.mul (by fun_prop) ?_) (fun s ↦ ?_)
  · exact (continuous_const.add
      ((by fun_prop : Continuous fun s : ℝ ↦ s ^ 2 + A ^ 2 + ε ^ 2).sqrt)).pow 2
  · have hlt := abs_lt_sqrt_rad_local (A := A) hε s
    exact mul_ne_zero (rad_pos_local hε s).ne' (sq_pos_of_pos (by linarith [neg_abs_le A])).ne'

private lemma continuous_radialRegC_local {A ε : ℝ} (hε : ε ≠ 0) :
    Continuous (radialRegC A ε) := by
  have hfun : radialRegC A ε =
      fun s : ℝ ↦ A / ((s ^ 2 + A ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) *
        (A + Real.sqrt (s ^ 2 + A ^ 2 + ε ^ 2)) ^ 2) :=
    funext (radialRegC_def A ε)
  rw [hfun]
  refine continuous_const.div (Continuous.mul ?_ ?_) (fun s ↦ ?_)
  · exact ((by fun_prop : Continuous fun s : ℝ ↦ s ^ 2 + A ^ 2 + ε ^ 2).rpow_const
      (fun s ↦ Or.inl (rad_pos_local hε s).ne')).congr (fun _ ↦ rfl)
  · exact (continuous_const.add
      ((by fun_prop : Continuous fun s : ℝ ↦ s ^ 2 + A ^ 2 + ε ^ 2).sqrt)).pow 2
  · have hlt := abs_lt_sqrt_rad_local (A := A) hε s
    exact mul_ne_zero (Real.rpow_pos_of_pos (rad_pos_local hε s) _).ne'
      (sq_pos_of_pos (by linarith [neg_abs_le A])).ne'

private lemma radialRegB_le_eight_div_sq {A ε : ℝ} (hε : ε ≠ 0) (s : ℝ) :
    radialRegB A ε s ≤ 8 / (s ^ 2 + ε ^ 2) ^ 2 := by
  rw [radialRegB_def]
  set u := Real.sqrt (s ^ 2 + A ^ 2 + ε ^ 2)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (rad_pos_local hε s)
  have hu_sq : u ^ 2 = s ^ 2 + A ^ 2 + ε ^ 2 := Real.sq_sqrt (rad_pos_local hε s).le
  have hAbs_lt : |A| < u := abs_lt_sqrt_rad_local hε s
  have huA_pos : 0 < u + A := by linarith [neg_abs_le A]
  have humA_le : u - A ≤ 2 * u := by linarith [neg_abs_le A]
  have hprod : (u + A) * (u - A) = s ^ 2 + ε ^ 2 := by
    linarith [show (u + A) * (u - A) = u ^ 2 - A ^ 2 by ring]
  have hse_pos : 0 < s ^ 2 + ε ^ 2 := by linarith [sq_nonneg s, sq_pos_of_ne_zero hε]
  have huA_ge : (s ^ 2 + ε ^ 2) / (2 * u) ≤ u + A := by
    rw [div_le_iff₀ (by positivity)]
    calc s ^ 2 + ε ^ 2 = (u + A) * (u - A) := hprod.symm
      _ ≤ (u + A) * (2 * u) := mul_le_mul_of_nonneg_left humA_le huA_pos.le
  have hsq_ge : ((s ^ 2 + ε ^ 2) / (2 * u)) ^ 2 ≤ (A + u) ^ 2 := by
    have heq : A + u = u + A := add_comm A u
    rw [heq]
    exact pow_le_pow_left₀ (by positivity) huA_ge 2
  have hden_ge : (s ^ 2 + ε ^ 2) ^ 2 / 4 ≤ (s ^ 2 + A ^ 2 + ε ^ 2) * (A + u) ^ 2 := by
    rw [← hu_sq]
    have hmul := mul_le_mul_of_nonneg_left hsq_ge (sq_nonneg u)
    have hid : u ^ 2 * ((s ^ 2 + ε ^ 2) / (2 * u)) ^ 2 = (s ^ 2 + ε ^ 2) ^ 2 / 4 := by
      have hu_ne : u ≠ 0 := hu_pos.ne'
      field_simp [hu_ne]
      ring
    linarith
  have hdiv_eq : 2 / ((s ^ 2 + ε ^ 2) ^ 2 / 4) = 8 / (s ^ 2 + ε ^ 2) ^ 2 := by
    field_simp [hse_pos.ne']
    norm_num
  calc 2 / ((s ^ 2 + A ^ 2 + ε ^ 2) * (A + u) ^ 2)
      ≤ 2 / ((s ^ 2 + ε ^ 2) ^ 2 / 4) :=
        div_le_div_of_nonneg_left zero_le_two (by positivity) hden_ge
    _ = 8 / (s ^ 2 + ε ^ 2) ^ 2 := hdiv_eq

private lemma eps_sq_integral_abs_radialRegB_add_C_le_six {A ε S : ℝ} (hε : ε ≠ 0) (hS : 0 < S) :
    ε ^ 2 * ∫ s in (0 : ℝ)..S, s * |radialRegB A ε s + radialRegC A ε s| ≤ 6 := by
  have hB_nonneg : ∀ s : ℝ, 0 ≤ radialRegB A ε s := by
    intro s
    rw [radialRegB_def]
    have h1 := rad_pos_local (A := A) hε s
    have h2 : 0 ≤ (A + Real.sqrt (s ^ 2 + A ^ 2 + ε ^ 2)) ^ 2 := sq_nonneg _
    positivity
  have hC_le : ∀ s : ℝ, |radialRegC A ε s| ≤ (1 / 2) * radialRegB A ε s := by
    intro s
    rw [radialRegC_def, radialRegB_def, abs_div]
    set u := Real.sqrt (s ^ 2 + A ^ 2 + ε ^ 2)
    have hrad := rad_pos_local (A := A) hε s
    have hu : 0 < u := Real.sqrt_pos.mpr hrad
    have hu2 : s ^ 2 + A ^ 2 + ε ^ 2 = u ^ 2 := (Real.sq_sqrt hrad.le).symm
    have hpow : (s ^ 2 + A ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) = u ^ 3 := by
      have hexp : ((3 : ℝ) / 2) = (1 / 2 : ℝ) * (3 : ℕ) := by norm_num
      rw [hexp, Real.rpow_mul hrad.le, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    have hAu : |A| ≤ u := (abs_lt_sqrt_rad_local hε s).le
    have hden_pos : 0 < (s ^ 2 + A ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) * (A + u) ^ 2 := by
      have h1 : 0 < (s ^ 2 + A ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hrad _
      have hlt : |A| < u := abs_lt_sqrt_rad_local hε s
      have h2 : 0 < (A + u) ^ 2 := sq_pos_of_pos (by linarith [neg_abs_le A])
      positivity
    rw [abs_of_pos hden_pos, hpow, hu2]
    have hle : |A| / (u ^ 3 * (A + u) ^ 2) ≤ u / (u ^ 3 * (A + u) ^ 2) :=
      div_le_div_of_nonneg_right hAu (by positivity)
    have heq : u / (u ^ 3 * (A + u) ^ 2) = (1 / 2) * (2 / (u ^ 2 * (A + u) ^ 2)) := by
      field_simp
    linarith
  have hpt : ∀ s ∈ Icc (0 : ℝ) S,
      s * |radialRegB A ε s + radialRegC A ε s| ≤ 6 * (2 * s / (s ^ 2 + ε ^ 2) ^ 2) := by
    intro s hs
    have htri : |radialRegB A ε s + radialRegC A ε s| ≤ (3 / 2) * radialRegB A ε s := by
      calc |radialRegB A ε s + radialRegC A ε s|
          ≤ |radialRegB A ε s| + |radialRegC A ε s| := abs_add_le _ _
        _ = radialRegB A ε s + |radialRegC A ε s| := by rw [abs_of_nonneg (hB_nonneg s)]
        _ ≤ radialRegB A ε s + (1 / 2) * radialRegB A ε s := by linarith [hC_le s]
        _ = (3 / 2) * radialRegB A ε s := by ring
    calc s * |radialRegB A ε s + radialRegC A ε s|
        ≤ s * ((3 / 2) * radialRegB A ε s) := mul_le_mul_of_nonneg_left htri hs.1
      _ ≤ s * ((3 / 2) * (8 / (s ^ 2 + ε ^ 2) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (radialRegB_le_eight_div_sq hε s) (by norm_num)) hs.1
      _ = 6 * (2 * s / (s ^ 2 + ε ^ 2) ^ 2) := by ring
  have hint1 : IntervalIntegrable (fun s : ℝ ↦ s * |radialRegB A ε s + radialRegC A ε s|)
      volume 0 S :=
    (continuous_id.mul ((continuous_radialRegB_local hε).add
      (continuous_radialRegC_local hε)).abs).intervalIntegrable 0 S
  have hse_pow_ne : ∀ s : ℝ, (s ^ 2 + ε ^ 2) ^ 2 ≠ 0 := fun s ↦
    pow_ne_zero 2 (by linarith [sq_nonneg s, sq_pos_of_ne_zero hε])
  have hint2 : IntervalIntegrable (fun s : ℝ ↦ 6 * (2 * s / (s ^ 2 + ε ^ 2) ^ 2)) volume 0 S := by
    refine Continuous.intervalIntegrable ?_ 0 S
    exact continuous_const.mul ((continuous_const.mul continuous_id).div
      (((continuous_pow 2).add continuous_const).pow 2) hse_pow_ne)
  have hmono := intervalIntegral.integral_mono_on hS.le hint1 hint2 hpt
  rw [intervalIntegral.integral_const_mul] at hmono
  have hftc : ∫ s in (0 : ℝ)..S, 2 * s / (s ^ 2 + ε ^ 2) ^ 2 =
      1 / ε ^ 2 - 1 / (S ^ 2 + ε ^ 2) := by
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) S,
        HasDerivAt (fun x : ℝ ↦ -(x ^ 2 + ε ^ 2)⁻¹) (2 * s / (s ^ 2 + ε ^ 2) ^ 2) s := by
      intro s _
      have hpos : s ^ 2 + ε ^ 2 ≠ 0 := by linarith [sq_nonneg s, sq_pos_of_ne_zero hε]
      have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 + ε ^ 2) (2 * s) s := by
        simpa using (hasDerivAt_pow 2 s).add_const (ε ^ 2)
      convert (h1.inv hpos).neg using 1
      field_simp
    have hint3 : IntervalIntegrable (fun s : ℝ ↦ 2 * s / (s ^ 2 + ε ^ 2) ^ 2) volume 0 S := by
      refine Continuous.intervalIntegrable ?_ 0 S
      exact (continuous_const.mul continuous_id).div
        (((continuous_pow 2).add continuous_const).pow 2) hse_pow_ne
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint3]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    ring
  rw [hftc] at hmono
  have hle1 : ε ^ 2 * (1 / ε ^ 2 - 1 / (S ^ 2 + ε ^ 2)) ≤ 1 := by
    have hse_ne : S ^ 2 + ε ^ 2 ≠ 0 := by positivity
    have heq : ε ^ 2 * (1 / ε ^ 2 - 1 / (S ^ 2 + ε ^ 2)) = 1 - ε ^ 2 / (S ^ 2 + ε ^ 2) := by
      field_simp [hε, hse_ne]
    rw [heq]
    have hnonneg : 0 ≤ ε ^ 2 / (S ^ 2 + ε ^ 2) := by positivity
    linarith
  calc ε ^ 2 * ∫ s in (0 : ℝ)..S, s * |radialRegB A ε s + radialRegC A ε s|
      ≤ ε ^ 2 * (6 * (1 / ε ^ 2 - 1 / (S ^ 2 + ε ^ 2))) :=
        mul_le_mul_of_nonneg_left hmono (sq_nonneg ε)
    _ = 6 * (ε ^ 2 * (1 / ε ^ 2 - 1 / (S ^ 2 + ε ^ 2))) := by ring
    _ ≤ 6 * 1 := mul_le_mul_of_nonneg_left hle1 (by norm_num)
    _ = 6 := mul_one 6

private lemma norm_radialLaplacianLogReg_integral_le {a b ε S M : ℝ} (ha : a ≠ 0) (hε : ε ≠ 0)
    (hS : 0 < S) (hM : 0 ≤ M) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_zero : ∀ s : ℝ, S < s → f s = 0) (hf_bound : ∀ s : ℝ, |f s| ≤ M)
    {z : ℝ} (hz : z ≠ b) :
    ‖∫ s in Ioi (0 : ℝ), s * f s * radialLaplacianLogReg a b ε z s‖ ≤
      M * (|1 - a ^ 2| + 6) := by
  set A := a * (z - b)
  have hA : A ≠ 0 := mul_ne_zero ha (sub_ne_zero.mpr hz)
  have hlap_cont : Continuous (radialLaplacianLogReg a b ε z) := by
    have hfun : radialLaplacianLogReg a b ε z =
        fun s : ℝ ↦ (1 - a ^ 2) * A / (s ^ 2 + A ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) +
          ε ^ 2 * (radialRegB A ε s + radialRegC A ε s) :=
      funext (radialLaplacianLogReg_def a b ε z)
    rw [hfun]
    refine Continuous.add ?_ (continuous_const.mul
      ((continuous_radialRegB_local hε).add (continuous_radialRegC_local hε)))
    refine continuous_const.div ?_ (fun s ↦ (Real.rpow_pos_of_pos (rad_pos_local hε s) _).ne')
    exact ((by fun_prop : Continuous fun s : ℝ ↦ s ^ 2 + A ^ 2 + ε ^ 2).rpow_const
      (fun s ↦ Or.inl (rad_pos_local hε s).ne')).congr (fun _ ↦ rfl)
  have hprod_cont : Continuous fun s : ℝ ↦ s * f s * radialLaplacianLogReg a b ε z s :=
    (continuous_id.mul hf_cont).mul hlap_cont
  have hIoc : IntegrableOn (fun s : ℝ ↦ s * f s * radialLaplacianLogReg a b ε z s)
      (Ioc 0 S) volume := hprod_cont.integrableOn_Ioc
  have hIoi : IntegrableOn (fun s : ℝ ↦ s * f s * radialLaplacianLogReg a b ε z s)
      (Ioi S) volume :=
    integrableOn_zero.congr_fun (fun s (hs : S < s) ↦ by simp [hf_zero s hs]) measurableSet_Ioi
  have hzero_Ioi : ∫ s in Ioi S, s * f s * radialLaplacianLogReg a b ε z s = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun s (hs : S < s) ↦ by simp [hf_zero s hs]
  rw [← Set.Ioc_union_Ioi_eq_Ioi hS.le,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hIoc hIoi,
    hzero_Ioi, add_zero, ← intervalIntegral.integral_of_le hS.le]
  have hA2_pos : 0 < A ^ 2 := sq_pos_of_ne_zero hA
  let g1 : ℝ → ℝ := fun s ↦ M * |1 - a ^ 2| * (s * |A| / (s ^ 2 + A ^ 2) ^ ((3 : ℝ) / 2))
  let g2 : ℝ → ℝ := fun s ↦ M * (ε ^ 2 * (s * |radialRegB A ε s + radialRegC A ε s|))
  have hg1_int : IntervalIntegrable g1 volume 0 S := by
    refine Continuous.intervalIntegrable ?_ 0 S
    refine continuous_const.mul ((continuous_id.mul continuous_const).div ?_
      (fun _ ↦ (Real.rpow_pos_of_pos (by positivity) _).ne'))
    exact ((by fun_prop : Continuous fun s : ℝ ↦ s ^ 2 + A ^ 2).rpow_const
      (fun _ ↦ Or.inl (by positivity))).congr (fun _ ↦ rfl)
  have hg2_int : IntervalIntegrable g2 volume 0 S :=
    (continuous_const.mul (continuous_const.mul (continuous_id.mul
      ((continuous_radialRegB_local hε).add
        (continuous_radialRegC_local hε)).abs))).intervalIntegrable 0 S
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (f := fun s : ℝ ↦ s * f s * radialLaplacianLogReg a b ε z s) hS.le
    (ae_of_all volume fun s hs ↦ ?_) (hg1_int.add hg2_int)
  · rw [intervalIntegral.integral_add hg1_int hg2_int,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hnorm
    have h1 := integral_mul_abs_div_rpow_le_one (S := S) hA
    have h2 := eps_sq_integral_abs_radialRegB_add_C_le_six (A := A) (S := S) hε hS
    have hmul1 : M * |1 - a ^ 2| * ∫ s in (0 : ℝ)..S, s * |A| / (s ^ 2 + A ^ 2) ^ ((3 : ℝ) / 2) ≤
        M * |1 - a ^ 2| * 1 :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg hM (abs_nonneg _))
    have hmul2 : M * (ε ^ 2 * ∫ s in (0 : ℝ)..S, s * |radialRegB A ε s + radialRegC A ε s|) ≤
        M * 6 :=
      mul_le_mul_of_nonneg_left h2 hM
    linarith
  · have hs0 : 0 ≤ s := hs.1.le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hs0, radialLaplacianLogReg_def]
    dsimp only [A, g1, g2]
    have hrad := rad_pos_local (A := A) hε s
    have htri : |(1 - a ^ 2) * A / (s ^ 2 + A ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) +
          ε ^ 2 * (radialRegB A ε s + radialRegC A ε s)| ≤
        |1 - a ^ 2| * |A| / (s ^ 2 + A ^ 2) ^ ((3 : ℝ) / 2) +
          ε ^ 2 * |radialRegB A ε s + radialRegC A ε s| := by
      calc |(1 - a ^ 2) * A / (s ^ 2 + A ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) +
              ε ^ 2 * (radialRegB A ε s + radialRegC A ε s)|
          ≤ |(1 - a ^ 2) * A / (s ^ 2 + A ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2)| +
              |ε ^ 2 * (radialRegB A ε s + radialRegC A ε s)| := abs_add_le _ _
        _ ≤ |1 - a ^ 2| * |A| / (s ^ 2 + A ^ 2) ^ ((3 : ℝ) / 2) +
              ε ^ 2 * |radialRegB A ε s + radialRegC A ε s| := by
            gcongr
            · rw [abs_div, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hrad _)]
              refine div_le_div_of_nonneg_left (by positivity)
                (Real.rpow_pos_of_pos (by positivity) _) ?_
              exact Real.rpow_le_rpow (by positivity) (by linarith [sq_nonneg ε]) (by norm_num)
            · rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
    calc s * |f s| *
          |(1 - a ^ 2) * A / (s ^ 2 + A ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) +
            ε ^ 2 * (radialRegB A ε s + radialRegC A ε s)|
        ≤ s * M *
            (|1 - a ^ 2| * |A| / (s ^ 2 + A ^ 2) ^ ((3 : ℝ) / 2) +
              ε ^ 2 * |radialRegB A ε s + radialRegC A ε s|) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hf_bound s) hs0) htri
            (abs_nonneg _) (mul_nonneg hs0 hM)
      _ = M * |1 - a ^ 2| * (s * |A| / (s ^ 2 + A ^ 2) ^ ((3 : ℝ) / 2)) +
            M * (ε ^ 2 * (s * |radialRegB A ε s + radialRegC A ε s|)) := by ring

/-- Weak limit as `ε → 0⁺` of the distributional Laplacian of
`ln[a(z - b) + √(s² + a²(z - b)² + ε²)]` for `a ≠ 0`, corresponding to Section 2
Eqs. `(17)`–`(18)`. -/
theorem tendsto_distLaplacian_logArsinhKernelReg {a : ℝ} (ha : a ≠ 0) (b : ℝ)
    (φ : 𝓓((⊤ : Opens Euclid3), ℝ)) :
    Tendsto
      (fun ε : ℝ ↦
        distLaplacian (Distribution.ofFun (⊤ : Opens Euclid3)
          (logArsinhKernelReg a b ε) volume ⊤) φ)
      (𝓝[>] 0)
      (𝓝 ((Distribution.ofFun (⊤ : Opens Euclid3) (arsinhCylSource a b) volume ⊤ +
        cylAxisDelta (fun z ↦ 1 - Real.sign (a * (z - b)))) φ)) := by
  obtain ⟨S, M, hS, hM, hs_zero, hz_zero, havg_le⟩ := exists_radialAvg_bounds φ
  let domZ : ℝ → ℝ := (Icc (-S) S).indicator (fun _ ↦ 2 * Real.pi * (M * (|1 - a ^ 2| + 6)))
  have hdomZ_int : Integrable domZ volume :=
    (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  have heq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      distLaplacian (Distribution.ofFun (⊤ : Opens Euclid3)
        (logArsinhKernelReg a b ε) volume ⊤) φ =
      ∫ z : ℝ, (2 * Real.pi) *
        ∫ s in Ioi (0 : ℝ), s * radialAvg φ z s * radialLaplacianLogReg a b ε z s := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact distLaplacian_logArsinhKernelReg_eq_cylIntegral a b hε.ne' φ
  rw [tendsto_congr' heq]
  let limZ : ℝ → ℝ := fun z : ℝ ↦
    (2 * Real.pi) *
      ((a * (1 - a ^ 2) * (z - b) *
          ∫ s in Ioi (0 : ℝ), s * radialAvg φ z s / (s ^ 2 + a ^ 2 * (z - b) ^ 2) ^ ((3 : ℝ) / 2)) +
        (1 - Real.sign (a * (z - b))) * φ (axisPoint z))
  have hae_ne : ∀ᵐ z : ℝ ∂volume, z ≠ b := by
    rw [ae_iff]
    simp
  have hdom : Tendsto
      (fun ε : ℝ ↦
        ∫ z : ℝ, (2 * Real.pi) *
          ∫ s in Ioi (0 : ℝ), s * radialAvg φ z s * radialLaplacianLogReg a b ε z s)
      (𝓝[>] 0)
      (𝓝 (∫ z : ℝ, limZ z)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence domZ ?_ ?_ hdomZ_int ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact aestronglyMeasurable_cylRadialIntegral a b hε.ne' φ
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      filter_upwards [hae_ne] with z hz
      by_cases hz_mem : z ∈ Icc (-S) S
      · simp only [domZ, indicator_of_mem hz_mem, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Real.norm_eq_abs]
        exact norm_radialLaplacianLogReg_integral_le ha hε.ne' hS hM
          (contDiff_radialAvg φ z).continuous
          (fun s hs ↦ hs_zero z s (by rw [abs_of_pos (lt_trans hS hs)]; exact hs))
          (havg_le z) hz
      · have hz_abs : S < |z| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hz_mem
          rcases hz_mem with hlt | hgt
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (lt_trans hS hgt)]; exact hgt
        have h0 : ∫ s in Ioi (0 : ℝ), s * radialAvg φ z s * radialLaplacianLogReg a b ε z s = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦ by simp [hz_zero z s hz_abs]
        simp [domZ, indicator_of_notMem hz_mem, h0]
    · filter_upwards [hae_ne] with z hz
      have hA : a * (z - b) ≠ 0 := mul_ne_zero ha (sub_ne_zero.mpr hz)
      have hrad := tendsto_radial_integral_laplacian_logArsinhKernelReg hA
        (contDiff_radialAvg φ z) (hasCompactSupport_radialAvg φ z)
      rw [radialAvg_zero] at hrad
      exact hrad.const_mul (2 * Real.pi)
  have hsrc_int :
      Integrable (fun r : Euclid3 ↦ (φ : Euclid3 → ℝ) r * arsinhCylSource a b r) volume := by
    simpa [smul_eq_mul] using
      φ.integrable_smul ((locallyIntegrable_arsinhCylSource a b).locallyIntegrableOn _)
  have hsrc_comp : Integrable
      (fun q : (ℝ × ℝ) × ℝ ↦
        (φ : Euclid3 → ℝ) (cylEquiv.symm q) *
          arsinhCylSource a b (cylEquiv.symm q)) volume :=
    (measurePreserving_cylEquiv.symm.integrable_comp_emb
      cylEquiv.symm.measurableEmbedding).mpr hsrc_int
  have hsrc_eq : Distribution.ofFun (⊤ : Opens Euclid3) (arsinhCylSource a b) volume ⊤ φ =
      ∫ z : ℝ, (2 * Real.pi) *
        (a * (1 - a ^ 2) * (z - b) *
          ∫ s in Ioi (0 : ℝ),
            s * radialAvg φ z s / (s ^ 2 + a ^ 2 * (z - b) ^ 2) ^ ((3 : ℝ) / 2)) := by
    rw [Distribution.ofFun_apply ((locallyIntegrable_arsinhCylSource a b).locallyIntegrableOn _)]
    simp_rw [smul_eq_mul]
    rw [integral_euclid3_eq_cylPolar hsrc_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    have hsrc_pt : ∀ θ : ℝ,
        arsinhCylSource a b (cylPoint (s * Real.cos θ) (s * Real.sin θ) z) =
          a * (1 - a ^ 2) * (z - b) / (s ^ 2 + a ^ 2 * (z - b) ^ 2) ^ ((3 : ℝ) / 2) := by
      intro θ
      rw [arsinhCylSource_def, cylRadius_cylPoint_polar hs.le, cylPoint_two]
    simp_rw [hsrc_pt, intervalIntegral.integral_mul_const]
    unfold radialAvg
    have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    field_simp [hpi]
  have hfirst_int : Integrable
      (fun z : ℝ ↦ (2 * Real.pi) *
        (a * (1 - a ^ 2) * (z - b) *
          ∫ s in Ioi (0 : ℝ),
            s * radialAvg φ z s / (s ^ 2 + a ^ 2 * (z - b) ^ 2) ^ ((3 : ℝ) / 2))) volume := by
    rw [Measure.volume_eq_prod] at hsrc_comp
    refine hsrc_comp.integral_prod_right.congr ?_
    filter_upwards [hsrc_comp.swap.prod_right_ae] with z hz
    have hz' : Integrable
        (fun xy : ℝ × ℝ ↦
          (φ : Euclid3 → ℝ) (cylEquiv.symm (xy, z)) *
            arsinhCylSource a b (cylEquiv.symm (xy, z))) volume := hz
    rw [integral_xy_eq_polar hz', ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    have hsrc_pt : ∀ θ : ℝ,
        arsinhCylSource a b (cylPoint (s * Real.cos θ) (s * Real.sin θ) z) =
          a * (1 - a ^ 2) * (z - b) / (s ^ 2 + a ^ 2 * (z - b) ^ 2) ^ ((3 : ℝ) / 2) := by
      intro θ
      rw [arsinhCylSource_def, cylRadius_cylPoint_polar hs.le, cylPoint_two]
    change s * ∫ θ in (-Real.pi)..Real.pi,
        (φ : Euclid3 → ℝ) (cylPoint (s * Real.cos θ) (s * Real.sin θ) z) *
          arsinhCylSource a b (cylPoint (s * Real.cos θ) (s * Real.sin θ) z) =
      2 * Real.pi * (a * (1 - a ^ 2) * (z - b) *
        (s * radialAvg φ z s / (s ^ 2 + a ^ 2 * (z - b) ^ 2) ^ ((3 : ℝ) / 2)))
    simp_rw [hsrc_pt, intervalIntegral.integral_mul_const]
    unfold radialAvg
    have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    field_simp [hpi]
  have hdelta_eq : cylAxisDelta (fun z ↦ 1 - Real.sign (a * (z - b))) φ =
      ∫ z : ℝ, (2 * Real.pi) * ((1 - Real.sign (a * (z - b))) * φ (axisPoint z)) := by
    rw [cylAxisDelta_apply (locallyIntegrable_one_sub_sign_linear a b), ← integral_const_mul]
  have hdelta_int : Integrable
      (fun z : ℝ ↦ (2 * Real.pi) * ((1 - Real.sign (a * (z - b))) * φ (axisPoint z))) volume := by
    have hloc := locallyIntegrable_one_sub_sign_linear a b
    have hcomp : HasCompactSupport (fun z : ℝ ↦ φ (axisPoint z)) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -S) (b := S)) ?_
      intro z hz
      rw [Function.mem_support] at hz
      by_contra hnot
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      apply hz
      have hz_abs : S < |z| := by
        rcases hnot with hlt | hgt
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (lt_trans hS hgt)]; exact hgt
      have h0 := hz_zero z 0 hz_abs
      rwa [radialAvg_zero] at h0
    have hcont : Continuous (fun z : ℝ ↦ φ (axisPoint z)) := by
      have hax : axisPoint = fun z : ℝ ↦ cylPoint 0 0 z := funext axisPoint_def
      rw [hax]
      exact φ.continuous.comp
        (continuous_cylPoint_of_continuous continuous_const continuous_const continuous_id)
    have hint1 :
        Integrable (fun z : ℝ ↦ (1 - Real.sign (a * (z - b))) * φ (axisPoint z)) volume := by
      simpa [mul_comm] using hloc.integrable_smul_right_of_hasCompactSupport hcont hcomp
    exact hint1.const_mul (2 * Real.pi)
  have hsplit : ∫ z : ℝ, limZ z =
      (∫ z : ℝ, (2 * Real.pi) *
        (a * (1 - a ^ 2) * (z - b) *
          ∫ s in Ioi (0 : ℝ),
            s * radialAvg φ z s / (s ^ 2 + a ^ 2 * (z - b) ^ 2) ^ ((3 : ℝ) / 2))) +
      (∫ z : ℝ, (2 * Real.pi) * ((1 - Real.sign (a * (z - b))) * φ (axisPoint z))) := by
    rw [← integral_add hfirst_int hdelta_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [limZ]
    ring
  rw [add_apply, hsrc_eq, hdelta_eq, ← hsplit]
  exact hdom

/-- Distributional Laplacian of `ln[a(z - b) + √(s² + a²(z - b)²)]` for `a ≠ 0`,
corresponding to Section 2 Eqs. `(17)`–`(18)`. -/
theorem distLaplacian_logArsinhKernel {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    distLaplacian (Distribution.ofFun (⊤ : Opens Euclid3) (logArsinhKernel a b) volume ⊤) =
      Distribution.ofFun (⊤ : Opens Euclid3) (arsinhCylSource a b) volume ⊤ +
        cylAxisDelta (fun z ↦ 1 - Real.sign (a * (z - b))) := by
  ext φ
  exact tendsto_nhds_unique (tendsto_distLaplacian_logArsinhKernelReg_lhs a b φ)
    (tendsto_distLaplacian_logArsinhKernelReg ha b φ)

/-! ### Main Theorem: Distributional Laplacian of `arsinh(a(z - b)/s)` (Eqs. 2–3) -/

private lemma arsinhCyl_eq_sub_of_cylRadius_pos (a b : ℝ) {r : Euclid3} (hs : 0 < cylRadius r) :
    arsinhCyl a b r = logArsinhKernel a b r - logCylRadius r := by
  simp only [arsinhCyl_def, logArsinhKernel_def, logCylRadius_def, Real.arsinh]
  set s := cylRadius r
  set A := a * (r 2 - b)
  set R := Real.sqrt (s ^ 2 + A ^ 2)
  have hA2 : a ^ 2 * (r 2 - b) ^ 2 = A ^ 2 := by dsimp [A]; ring
  rw [hA2]
  have hrad : 1 + (A / s) ^ 2 = (s ^ 2 + A ^ 2) / s ^ 2 := by field_simp [hs.ne']
  rw [hrad, Real.sqrt_div (by positivity), Real.sqrt_sq hs.le]
  have hsum : A / s + R / s = (A + R) / s := by ring
  have hAR : 0 < A + R := by
    have hlt : |A| < R := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg A) (by nlinarith [sq_pos_of_pos hs])
    linarith [neg_abs_le A]
  change Real.log (A / s + R / s) = Real.log (A + R) - Real.log s
  rw [hsum, Real.log_div hAR.ne' hs.ne']

/-- Main theorem: distributional Laplacian of `arsinh(a(z - b)/s)` in three dimensions,
`Δ̄ arsinh(a(z - b)/s) = a(1 - a²)(z - b) / [s² + a²(z - b)²]^{3/2} - sgn(a(z - b)) δ(s)/s`,
corresponding to Section 2 Eq. `(2)`. -/
theorem distLaplacian_arsinhCyl (a b : ℝ) :
    distLaplacian (Distribution.ofFun (⊤ : Opens Euclid3) (arsinhCyl a b) volume ⊤) =
      Distribution.ofFun (⊤ : Opens Euclid3) (arsinhCylSource a b) volume ⊤ -
        cylAxisDelta (fun z ↦ Real.sign (a * (z - b))) := by
  by_cases ha : a = 0
  · subst ha
    have h0 : arsinhCyl 0 b = 0 := by
      ext r
      simp [arsinhCyl_def]
    have hs0 : arsinhCylSource 0 b = 0 := by
      ext r
      simp [arsinhCylSource_def]
    have hsign0 : (fun z : ℝ ↦ Real.sign ((0 : ℝ) * (z - b))) = 0 := by
      ext z
      simp
    rw [h0, hs0, hsign0, Distribution.ofFun_zero, cylAxisDelta_zero, map_zero, sub_zero]
  · have hae : arsinhCyl a b =ᵐ[volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)]
        (logArsinhKernel a b + -logCylRadius) := by
      rw [Opens.coe_top, Measure.restrict_univ]
      filter_upwards [ae_cylRadius_pos] with r hs
      simp only [Pi.add_apply, Pi.neg_apply, ← sub_eq_add_neg]
      exact arsinhCyl_eq_sub_of_cylRadius_pos a b hs
    rw [Distribution.ofFun_congr_ae hae,
      Distribution.ofFun_add ((locallyIntegrable_logArsinhKernel a b).locallyIntegrableOn _)
        (locallyIntegrable_logCylRadius.neg.locallyIntegrableOn _),
      Distribution.ofFun_neg, map_add, map_neg,
      distLaplacian_logArsinhKernel ha b, distLaplacian_logCylRadius]
    have hsub_eq : cylAxisDelta (fun z : ℝ ↦ 1 - Real.sign (a * (z - b))) =
        cylAxisDelta 1 - cylAxisDelta (fun z : ℝ ↦ Real.sign (a * (z - b))) := by
      have h1_def : (1 : ℝ → ℝ) = fun _ : ℝ ↦ (1 : ℝ) := rfl
      rw [h1_def]
      exact cylAxisDelta_sub (locallyIntegrable_const 1) (locallyIntegrable_sign_linear a b)
    rw [hsub_eq]
    abel

/-- Specialization of `distLaplacian_arsinhCyl` to `a = 1, b = 0`:
`Δ̄ arsinh(z/s) = -sgn(z) δ(s)/s`, corresponding to Section 2 Eq. `(3)`. -/
theorem distLaplacian_arsinhCyl_one_zero :
    distLaplacian (Distribution.ofFun (⊤ : Opens Euclid3) (arsinhCyl 1 0) volume ⊤) =
      -cylAxisDelta Real.sign := by
  rw [distLaplacian_arsinhCyl 1 0]
  have hs0 : arsinhCylSource 1 0 = 0 := by
    ext r
    simp [arsinhCylSource_def]
  have hsign : (fun z : ℝ ↦ Real.sign ((1 : ℝ) * (z - 0))) = Real.sign := by
    ext z
    simp
  rw [hs0, hsign, Distribution.ofFun_zero, zero_sub]

end Papers.arxiv_2509_00282

end
