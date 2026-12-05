module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav V. Kravchenko, L. Estefania
   Murcia-Lozano, Nikolaos Pallikarakis, "Neumann series of Bessel functions in direct and
   inverse spherically symmetric transmission eigenvalue problems", arXiv:2507.16554 (v1),
   https://arxiv.org/abs/2507.16554v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2507_16554.CharacteristicConvergence
public import Papers.arxiv_2507_16554.Defs

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2507_16554.DirectProblem
import Papers.arxiv_2507_16554.InverseProblem
import Papers.arxiv_2507_16554.LiouvilleTransform
import Papers.arxiv_2507_16554.NsbfConvergence
import Papers.arxiv_2507_16554.SturmLiouvilleBasis
import TauCeti.Analysis.Analytic.ZeroCount
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Analytical Examples and Closed-Form Verifications (Section 5)

This module proves the exact analytical identities for the constant refractive index family and
the four explicit refractive-index examples studied in Section 5 of `arXiv:2507.16554v1`, under
standard Lean axioms:

1. Exact closed-form Sturm–Liouville fundamental solutions `φ` and `S` for constant potentials
   `q(x) ≡ c` on `[0, L]`.
2. Uniform refractive indices `n(r) ≡ c > 0`: exact `ζ(r)`, `δ = √c`, `r(ζ)`, vanishing Liouville
   potential `p ≡ 0`, zero NSBF coefficients, closed-form `D₀(k)`, specialization `n ≡ 4`
   (`D₀(k) = -sinc(k) sin²(k)`, eigenvalue `k = π`, concrete Rouché witnesses on `B(π, 1/2)` and
   `Rectangle (2 - i/2) (4 + i/2)`).
3. Example 1 (`n(r) = 16 / ((r + 1)(3 - r))²`): admissibility, `ζ(r) = log(3 - r) - log(r + 1)`,
   `δ = log 3`, inverse `r(ζ)`, constant transformed potential `p ≡ 1/4`, and closed-form `D₀(k)`.
4. Example 2 (`n₁(r) = 1 / (1 + (1 - r)²)²`, `n₂(r) ≡ (π/4)²`, affine family `(a r + b)²`, and
   `n₃(r) = (1 + 0.4292(r - 1))²`): admissibility, `δ`, exact transformed potentials `p₁ ≡ -1`,
   `p₂ ≡ 0`, `p₃`, and verification of the 4-digit decimal parameters in Example 2.
5. Example 3 (`n(r) = 6/5 + (1 - r) sin(2π r)`): admissibility, exact algebraic match to the
   transformed potential `p_r(r)`, and rigorous travel-time bounds `1 < δ < 1.18`.
6. Example 4 (`n(r) = (r + 1/2)²`): admissibility, exact `δ = 1`, `p_r(r) = -12 / (1 + 2 r)⁴`,
   exact inverse `r(ζ)`, and transformed potential `p(ζ)`.

## Source correspondence

* `TransmissionEigenvalueProblemWithNsbf_arxiv.tex`
  (`arXiv:2507.16554v1`): Section 5.1 (`exam1`–`ExampleDelta1`, lines 668–761) and Section 5.2
  (`exam5`–`exam13`, lines 771–1131).

## Formalization Notes

* In Example 2 (`exam2`, lines 700–705), `n₃(r) = (1 + 0.4292(r - 1))²` uses a 4-decimal rounding of
  `2 (1 - π / 4) ≈ 0.42920367...`, so its exact travel time is `δ = 0.7854` rather than `π / 4`
  (within `2 × 10⁻⁶`); both the rounded and exact `π / 4` parameterizations are proved here.
-/

open Complex Filter MeasureTheory Set Topology

namespace Papers.arxiv_2507_16554

public section

/-! ### Exact Second-Order Derivatives and Constant-Potential Fundamental Solutions -/

private lemma hasDerivAt_ofReal_mul_const (w : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ w * (s : ℂ)) w t := by
  have hid : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  simpa using hid.const_mul w

private lemma derivWithin_Icc01_eq {f f' : ℝ → ℝ}
    (hf : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' r) r) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    derivWithin f (Icc (0 : ℝ) 1) r = f' r :=
  (hf r hr).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one r hr)

private lemma secondDerivWithin_Icc01_eq {f f' f'' : ℝ → ℝ}
    (hf : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' r) r)
    (hf' : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt f' (f'' r) r) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    derivWithin (derivWithin f (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) r = f'' r := by
  have hd : HasDerivWithinAt (derivWithin f (Icc (0 : ℝ) 1)) (f'' r) (Icc (0 : ℝ) 1) r :=
    ((hf' r hr).hasDerivWithinAt).congr (fun t ht ↦ derivWithin_Icc01_eq hf ht)
      (derivWithin_Icc01_eq hf hr)
  exact hd.derivWithin (uniqueDiffOn_Icc zero_lt_one r hr)

private lemma slPrimitive_eq_on_Icc_of_ae_eq {L : ℝ} {q₁ q₂ : ℝ → ℝ}
    (hq : q₁ =ᵐ[volume.restrict (Ioc 0 L)] q₂) :
    EqOn (slPrimitive q₁) (slPrimitive q₂) (Icc 0 L) := fun x hx ↦ by
  rw [slPrimitive_def, slPrimitive_def]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hq] with t ht htx
  exact ht (Ioc_subset_Ioc_right hx.2 (uIoc_of_le hx.1 ▸ htx))

private lemma slPrimitive_ae_eq_of_ae_eq {L : ℝ} {q₁ q₂ : ℝ → ℝ}
    (hq : q₁ =ᵐ[volume.restrict (Ioc 0 L)] q₂) :
    slPrimitive q₁ =ᵐ[volume.restrict (Ioc 0 L)] slPrimitive q₂ :=
  (ae_restrict_iff' measurableSet_Ioc).mpr
    (Eventually.of_forall fun _ hx ↦ slPrimitive_eq_on_Icc_of_ae_eq hq (Ioc_subset_Icc_self hx))

private lemma slPhi_eq_of_ae_eq {L : ℝ} {q₁ q₂ : ℝ → ℝ}
    (hq : q₁ =ᵐ[volume.restrict (Ioc 0 L)] q₂) (ρ : ℂ) (x : ℝ) :
    slPhi L q₁ ρ x = slPhi L q₂ ρ x := by
  rw [slPhi_apply, slPhi_apply]
  exact SingularSturmLiouville.fundC_eq_of_ae_eq (slPrimitive_ae_eq_of_ae_eq hq) x (ρ ^ 2)

private lemma slS_eq_of_ae_eq {L : ℝ} {q₁ q₂ : ℝ → ℝ}
    (hq : q₁ =ᵐ[volume.restrict (Ioc 0 L)] q₂) (ρ : ℂ) (x : ℝ) :
    slS L q₁ ρ x = slS L q₂ ρ x := by
  rw [slS_apply, slS_apply]
  exact SingularSturmLiouville.fundS_eq_of_ae_eq (slPrimitive_ae_eq_of_ae_eq hq) x (ρ ^ 2)

/-- Exact fundamental solutions for constant Sturm–Liouville potential `q(x) ≡ c` on `[0, L]`:
`φ(ρ, x) = cos(w x)` and `S(ρ, x) = x sinc(w x)` whenever `w² = ρ² - c`. -/
theorem slPhi_const_potential {c L : ℝ} (hL : 0 ≤ L) {ρ w : ℂ} (hw : w ^ 2 = ρ ^ 2 - (c : ℂ))
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    slPhi L (fun _ ↦ c) ρ x = Complex.cos (w * (x : ℂ)) := by
  rcases hL.eq_or_lt with rfl | hLpos
  · have hx0 : x = 0 := le_antisymm hx.2 hx.1
    subst hx0; simp
  · let y : ℝ → ℂ := fun t ↦ Complex.cos (w * (t : ℂ))
    let dy : ℝ → ℂ := fun t ↦ -w * Complex.sin (w * (t : ℂ))
    have hy_d : ∀ t : ℝ, HasDerivAt y (dy t) t := fun t ↦ by
      have hc := (Complex.hasDerivAt_cos (w * (t : ℂ))).comp t (hasDerivAt_ofReal_mul_const w t)
      refine hc.congr_deriv ?_
      dsimp only [dy]; ring
    have hdy_d : ∀ t : ℝ, HasDerivAt dy (((c : ℂ) - ρ ^ 2) * y t) t := fun t ↦ by
      have hs := ((Complex.hasDerivAt_sin (w * (t : ℂ))).comp t
        (hasDerivAt_ofReal_mul_const w t)).const_mul (-w)
      refine hs.congr_deriv ?_
      dsimp only [y]
      calc -w * (Complex.cos (w * (t : ℂ)) * w) = -w ^ 2 * Complex.cos (w * (t : ℂ)) := by ring
        _ = ((c : ℂ) - ρ ^ 2) * Complex.cos (w * (t : ℂ)) := by rw [hw]; ring
    have hdw : ∀ t ∈ Icc 0 L, derivWithin y (Icc 0 L) t = dy t := fun t ht ↦
      (hy_d t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hLpos t ht)
    have hsol : IsClassicalSLSol L (fun _ ↦ c) (ρ ^ 2) y :=
      isClassicalSLSol_iff.mpr ⟨hLpos, continuousOn_const,
        fun t ht ↦ (hdw t ht).symm ▸ (hy_d t).hasDerivWithinAt,
        fun t ht ↦ ((hdy_d t).hasDerivWithinAt).congr hdw (hdw t ht)⟩
    have hlin := eq_linear_comb_of_isClassicalSLSol hsol hx
    have h0 : y 0 = 1 := by simp [y]
    have hd0 : derivWithin y (Icc 0 L) 0 = 0 := by
      rw [hdw 0 ⟨le_rfl, hLpos.le⟩]; simp [dy]
    rw [h0, one_mul, hd0, zero_mul, add_zero] at hlin
    exact hlin.symm

/-- Exact sine-type fundamental solution for constant Sturm–Liouville potential `q(x) ≡ c` on
`[0, L]`: `S(ρ, x) = x sinc(w x)` whenever `w² = ρ² - c`. -/
theorem slS_const_potential {c L : ℝ} (hL : 0 ≤ L) {ρ w : ℂ} (hw : w ^ 2 = ρ ^ 2 - (c : ℂ))
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    slS L (fun _ ↦ c) ρ x = (x : ℂ) * complexSinc (w * (x : ℂ)) := by
  rcases hL.eq_or_lt with rfl | hLpos
  · have hx0 : x = 0 := le_antisymm hx.2 hx.1
    subst hx0; simp
  · by_cases hw0 : w = 0
    · subst hw0
      let y : ℝ → ℂ := fun t ↦ (t : ℂ)
      have hy_d : ∀ t : ℝ, HasDerivAt y 1 t := fun t ↦ by
        simpa using (hasDerivAt_id t).ofReal_comp
      have hdw : ∀ t ∈ Icc 0 L, derivWithin y (Icc 0 L) t = 1 := fun t ht ↦
        (hy_d t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hLpos t ht)
      have hsol : IsClassicalSLSol L (fun _ ↦ c) (ρ ^ 2) y := by
        refine isClassicalSLSol_iff.mpr ⟨hLpos, continuousOn_const,
          fun t ht ↦ (hdw t ht).symm ▸ (hy_d t).hasDerivWithinAt, fun t ht ↦ ?_⟩
        have hcr : ((c : ℂ) - ρ ^ 2) * y t = 0 := by
          have hzero : (c : ℂ) - ρ ^ 2 = 0 := by
            have hw' := hw
            rw [zero_pow two_ne_zero] at hw'
            linear_combination hw'
          rw [hzero, zero_mul]
        rw [hcr]
        exact (hasDerivWithinAt_const t (Icc 0 L) (1 : ℂ)).congr hdw (hdw t ht)
      have hlin := eq_linear_comb_of_isClassicalSLSol hsol hx
      have h0 : y 0 = 0 := by simp [y]
      have hd0 : derivWithin y (Icc 0 L) 0 = 1 := hdw 0 ⟨le_rfl, hLpos.le⟩
      rw [h0, zero_mul, hd0, one_mul, zero_add] at hlin
      simpa [y] using hlin.symm
    · let y : ℝ → ℂ := fun t ↦ Complex.sin (w * (t : ℂ)) / w
      let dy : ℝ → ℂ := fun t ↦ Complex.cos (w * (t : ℂ))
      have hy_eq : ∀ t : ℝ, y t = (t : ℂ) * complexSinc (w * (t : ℂ)) := fun t ↦ by
        dsimp only [y]
        rw [← mul_complexSinc (w * (t : ℂ))]
        field_simp
      have hy_d : ∀ t : ℝ, HasDerivAt y (dy t) t := fun t ↦ by
        have hs := ((Complex.hasDerivAt_sin (w * (t : ℂ))).comp t
          (hasDerivAt_ofReal_mul_const w t)).div_const w
        refine hs.congr_deriv ?_
        dsimp only [dy]; field_simp
      have hdy_d : ∀ t : ℝ, HasDerivAt dy (((c : ℂ) - ρ ^ 2) * y t) t := fun t ↦ by
        have hc := (Complex.hasDerivAt_cos (w * (t : ℂ))).comp t (hasDerivAt_ofReal_mul_const w t)
        refine hc.congr_deriv ?_
        dsimp only [y]
        calc -Complex.sin (w * (t : ℂ)) * w
            = -w ^ 2 * (Complex.sin (w * (t : ℂ)) / w) := by field_simp
          _ = ((c : ℂ) - ρ ^ 2) * (Complex.sin (w * (t : ℂ)) / w) := by rw [hw]; ring
      have hdw : ∀ t ∈ Icc 0 L, derivWithin y (Icc 0 L) t = dy t := fun t ht ↦
        (hy_d t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hLpos t ht)
      have hsol : IsClassicalSLSol L (fun _ ↦ c) (ρ ^ 2) y :=
        isClassicalSLSol_iff.mpr ⟨hLpos, continuousOn_const,
          fun t ht ↦ (hdw t ht).symm ▸ (hy_d t).hasDerivWithinAt,
          fun t ht ↦ ((hdy_d t).hasDerivWithinAt).congr hdw (hdw t ht)⟩
      have hlin := eq_linear_comb_of_isClassicalSLSol hsol hx
      have h0 : y 0 = 0 := by simp [y]
      have hd0 : derivWithin y (Icc 0 L) 0 = 1 := by
        rw [hdw 0 ⟨le_rfl, hLpos.le⟩]; simp [dy]
      rw [h0, zero_mul, hd0, one_mul, zero_add, hy_eq x] at hlin
      exact hlin.symm

/-! ### Uniform Refractive Indices `n(r) ≡ c > 0` and Constant `n ≡ 4` Rouché Witness -/

theorem liouvilleZeta_const (c r : ℝ) :
    liouvilleZeta (fun _ ↦ c) r = (1 - r) * Real.sqrt c := by
  rw [liouvilleZeta_def, intervalIntegral.integral_const, smul_eq_mul]

theorem liouvilleRadius_const {c : ℝ} (hc : 0 < c) {ζ : ℝ} (hζ : ζ ∈ Icc 0 (Real.sqrt c)) :
    liouvilleRadius (fun _ ↦ c) ζ = 1 - ζ / Real.sqrt c := by
  have hn := isAdmissibleRefractiveIndex_const hc
  have hsqrt : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  let r' : ℝ := 1 - ζ / Real.sqrt c
  have hr' : r' ∈ Icc (0 : ℝ) 1 := by
    constructor
    · rw [sub_nonneg, div_le_one (Real.sqrt_pos.mpr hc)]; exact hζ.2
    · linarith [div_nonneg hζ.1 (Real.sqrt_nonneg c)]
  have hzeta : liouvilleZeta (fun _ ↦ c) r' = ζ := by
    rw [liouvilleZeta_const]; dsimp only [r']; field_simp; ring
  calc liouvilleRadius (fun _ ↦ c) ζ
      = liouvilleRadius (fun _ ↦ c) (liouvilleZeta (fun _ ↦ c) r') := by rw [hzeta]
    _ = r' := liouvilleRadius_leftInv hn hr'

theorem liouvillePotentialOfRadius_const (c : ℝ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    liouvillePotentialOfRadius (fun _ ↦ c) r = 0 := by
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (fun _ : ℝ ↦ c) (Icc 0 1) t = 0 := fun t ht ↦
    (hasDerivWithinAt_const t (Icc 0 1) c).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
  have h2 : derivWithin (derivWithin (fun _ : ℝ ↦ c) (Icc 0 1)) (Icc 0 1) r = 0 := by
    rw [derivWithin_congr h1 (h1 r hr)]
    exact (hasDerivWithinAt_const r (Icc 0 1) (0 : ℝ)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one r hr)
  rw [liouvillePotentialOfRadius_apply, h1 r hr, h2]
  simp

theorem liouvillePotential_const {c : ℝ} (hc : 0 < c) {ζ : ℝ} (hζ : ζ ∈ Icc 0 (Real.sqrt c)) :
    liouvillePotential (fun _ ↦ c) ζ = 0 := by
  rw [liouvillePotential_apply]
  exact liouvillePotentialOfRadius_const c
    (liouvilleRadius_mem_Icc (isAdmissibleRefractiveIndex_const hc) (liouvilleDelta_const c ▸ hζ))

theorem tepCosCoeff_const {c : ℝ} (hc : 0 < c) (m : ℕ) :
    tepCosCoeff (fun _ ↦ c) m = 0 := by
  have hn := isAdmissibleRefractiveIndex_const hc
  have hδ := liouvilleDelta_pos hn
  have hp : liouvillePotential (fun _ ↦ c) =ᵐ[volume.restrict (Ioc 0 (liouvilleDelta (fun _ ↦ c)))]
      fun _ ↦ (0 : ℝ) := by
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun _ hζ ↦ ?_)
    exact liouvillePotential_const hc (liouvilleDelta_const c ▸ Ioc_subset_Icc_self hζ)
  have hae : (fun t ↦ ((liouvillePotential (fun _ ↦ c) t : ℝ) : ℂ))
      =ᵐ[volume.restrict (Ioc 0 (liouvilleDelta (fun _ ↦ c)))] fun _ ↦ (0 : ℂ) :=
    hp.mono fun t ht ↦ by simp [ht]
  have hmom :
      SingularSturmLiouville.nsbfMomentEven (liouvilleDelta (fun _ ↦ c))
          (fun t ↦ (liouvillePotential (fun _ ↦ c) t : ℂ)) (liouvilleDelta (fun _ ↦ c)) m =
        SingularSturmLiouville.nsbfMomentEven (liouvilleDelta (fun _ ↦ c))
          (fun _ ↦ (0 : ℂ)) (liouvilleDelta (fun _ ↦ c)) m := by
    rw [SingularSturmLiouville.nsbfMomentEven_eq_integral_div _ _ hδ.ne',
      SingularSturmLiouville.nsbfMomentEven_eq_integral_div _ _ hδ.ne']
    congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [SingularSturmLiouville.transmutationKernel_congr_ae hae]
  rw [tepCosCoeff_apply, slNsbfCosCoeff_apply, ← slNsbfCosCoeff_zero_potential
    (liouvilleDelta (fun _ ↦ c)) (liouvilleDelta (fun _ ↦ c)) m, slNsbfCosCoeff_apply,
    SingularSturmLiouville.nsbfCosCoeff_def, SingularSturmLiouville.nsbfCosCoeff_def, hmom]
  simp only [Complex.ofReal_zero]

theorem tepSinCoeff_const {c : ℝ} (hc : 0 < c) (m : ℕ) :
    tepSinCoeff (fun _ ↦ c) m = 0 := by
  have hn := isAdmissibleRefractiveIndex_const hc
  have hδ := liouvilleDelta_pos hn
  have hp : liouvillePotential (fun _ ↦ c) =ᵐ[volume.restrict (Ioc 0 (liouvilleDelta (fun _ ↦ c)))]
      fun _ ↦ (0 : ℝ) := by
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun _ hζ ↦ ?_)
    exact liouvillePotential_const hc (liouvilleDelta_const c ▸ Ioc_subset_Icc_self hζ)
  have hae : (fun t ↦ ((liouvillePotential (fun _ ↦ c) t : ℝ) : ℂ))
      =ᵐ[volume.restrict (Ioc 0 (liouvilleDelta (fun _ ↦ c)))] fun _ ↦ (0 : ℂ) :=
    hp.mono fun t ht ↦ by simp [ht]
  have hmom :
      SingularSturmLiouville.nsbfMomentOdd (liouvilleDelta (fun _ ↦ c))
          (fun t ↦ (liouvillePotential (fun _ ↦ c) t : ℂ)) (liouvilleDelta (fun _ ↦ c)) m =
        SingularSturmLiouville.nsbfMomentOdd (liouvilleDelta (fun _ ↦ c))
          (fun _ ↦ (0 : ℂ)) (liouvilleDelta (fun _ ↦ c)) m := by
    rw [SingularSturmLiouville.nsbfMomentOdd_eq_integral_div _ _ hδ.ne',
      SingularSturmLiouville.nsbfMomentOdd_eq_integral_div _ _ hδ.ne']
    congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [SingularSturmLiouville.transmutationKernel_congr_ae hae]
  rw [tepSinCoeff_apply, slNsbfSinCoeff_apply, ← slNsbfSinCoeff_zero_potential
    (liouvilleDelta (fun _ ↦ c)) (liouvilleDelta (fun _ ↦ c)) m, slNsbfSinCoeff_apply,
    SingularSturmLiouville.nsbfSinCoeff_def, SingularSturmLiouville.nsbfSinCoeff_def, hmom]
  simp only [Complex.ofReal_zero]

/-- Closed-form characteristic function for uniform refractive indices `n(r) ≡ c > 0`:
`D₀(k) = sinc(k) cos(k √c) - sinc(k √c) cos(k)`. -/
theorem charFuncD0_const {c : ℝ} (hc : 0 < c) (k : ℂ) :
    charFuncD0 (fun _ ↦ c) k =
      complexSinc k * Complex.cos (k * (Real.sqrt c : ℂ)) -
        complexSinc (k * (Real.sqrt c : ℂ)) * Complex.cos k := by
  have hn := isAdmissibleRefractiveIndex_const hc
  have hδ := liouvilleDelta_pos hn
  have hδ_eq : liouvilleDelta (fun _ ↦ c) = Real.sqrt c := liouvilleDelta_const c
  have hLmem : liouvilleDelta (fun _ ↦ c) ∈ Icc 0 (liouvilleDelta (fun _ ↦ c)) := ⟨hδ.le, le_rfl⟩
  have hphi_eq : slPhi (liouvilleDelta (fun _ ↦ c)) (liouvillePotential (fun _ ↦ c)) k
      (liouvilleDelta (fun _ ↦ c)) = Complex.cos (k * (Real.sqrt c : ℂ)) := by
    have hsum := hasSum_slPhi_sphericalBesselJ hδ.le (memLp_liouvillePotential hn) k hLmem
    have hzero : ∀ m, slNsbfCosCoeff (liouvilleDelta (fun _ ↦ c))
        (liouvillePotential (fun _ ↦ c)) (liouvilleDelta (fun _ ↦ c)) m = 0 := fun m ↦ by
      rw [← tepCosCoeff_apply]; exact tepCosCoeff_const hc m
    simp_rw [hzero, zero_mul] at hsum
    have h0 := hsum.unique hasSum_zero
    rw [hδ_eq] at h0 ⊢
    linear_combination h0
  have hS_eq : slS (liouvilleDelta (fun _ ↦ c)) (liouvillePotential (fun _ ↦ c)) k
      (liouvilleDelta (fun _ ↦ c)) =
      ((Real.sqrt c : ℝ) : ℂ) * complexSinc (k * (Real.sqrt c : ℂ)) := by
    have hsum := hasSum_slS_dslope hδ.le (memLp_liouvillePotential hn) k hLmem
    have hzero : ∀ m, slNsbfSinCoeff (liouvilleDelta (fun _ ↦ c))
        (liouvillePotential (fun _ ↦ c)) (liouvilleDelta (fun _ ↦ c)) m = 0 := fun m ↦ by
      rw [← tepSinCoeff_apply]; exact tepSinCoeff_const hc m
    simp_rw [hzero, zero_mul] at hsum
    have h0 := hsum.unique hasSum_zero
    rw [hδ_eq] at h0 ⊢
    linear_combination h0
  have hdn : derivWithin (fun _ : ℝ ↦ c) (Icc (0 : ℝ) 1) 1 = 0 :=
    (hasDerivWithinAt_const 1 (Icc 0 1) c).derivWithin
      (uniqueDiffOn_Icc zero_lt_one 1 ⟨zero_le_one, le_rfl⟩)
  have hc4_ne : ((Real.rpow c (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hc _).ne'
  have hsqrt_ne : (Real.sqrt c : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc).ne'
  have hneg_rpow : ((Real.rpow c (-(1 / 4 : ℝ)) : ℝ) : ℂ) =
      ((Real.rpow c (1 / 4 : ℝ) : ℝ) : ℂ)⁻¹ := by
    exact_mod_cast (by rw [Real.rpow_eq_pow, Real.rpow_neg hc.le]; rfl :
      Real.rpow c (-(1 / 4 : ℝ)) = (Real.rpow c (1 / 4 : ℝ))⁻¹)
  have hsq_rpow : ((Real.rpow c (1 / 4 : ℝ) : ℝ) : ℂ) ^ 2 = (Real.sqrt c : ℂ) := by
    exact_mod_cast (by
      rw [Real.sqrt_eq_rpow, Real.rpow_eq_pow, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]
      norm_num : Real.rpow c (1 / 4 : ℝ) ^ 2 = Real.sqrt c)
  rw [charFuncD0_eq_fundamental hn k, charCoeffA_apply, charCoeffB_apply, hdn, Complex.ofReal_zero,
    zero_mul, zero_div, add_zero, hphi_eq, hS_eq, hneg_rpow]
  field_simp [hc4_ne, hsqrt_ne]
  rw [hsq_rpow]
  ring

/-- Exact characteristic function for `n(r) ≡ 4`: `D₀(k) = -sinc(k) sin²(k)`. -/
theorem charFuncD0_const_four (k : ℂ) :
    charFuncD0 (fun _ ↦ 4) k = -complexSinc k * Complex.sin k ^ 2 := by
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [charFuncD0_const (by norm_num : (0 : ℝ) < 4) k, hsqrt4, Complex.ofReal_ofNat]
  by_cases hk : k = 0
  · subst hk; simp
  · have h2k : k * 2 ≠ 0 := mul_ne_zero hk two_ne_zero
    rw [complexSinc_of_ne_zero hk, complexSinc_of_ne_zero h2k,
      show k * 2 = 2 * k by ring, Complex.cos_two_mul', Complex.sin_two_mul]
    have hpy : Complex.cos k ^ 2 = 1 - Complex.sin k ^ 2 := by
      linear_combination Complex.sin_sq_add_cos_sq k
    field_simp
    rw [hpy]
    ring

/-- `k = π` is an exact nonzero transmission eigenvalue for `n(r) ≡ 4`. -/
theorem isTransmissionEigenvalue_const_four_pi :
    IsTransmissionEigenvalue (fun _ ↦ 4) (Real.pi : ℂ) := by
  rw [isTransmissionEigenvalue_iff, charFuncD0_const_four]
  simp

/-- Exact nonzero evaluation `D₀(π / 2) = -2 / π` for `n(r) ≡ 4`. -/
theorem charFuncD0_const_four_pi_div_two :
    charFuncD0 (fun _ ↦ 4) ((Real.pi / 2 : ℝ) : ℂ) = -(2 / (Real.pi : ℂ)) := by
  have hne : ((Real.pi / 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity [Real.pi_pos])
  rw [charFuncD0_const_four, complexSinc_of_ne_zero hne]
  have hsin : Complex.sin ((Real.pi / 2 : ℝ) : ℂ) = 1 := by
    exact_mod_cast Real.sin_pi_div_two
  rw [hsin]
  push_cast
  field_simp

/-- `D₀(k)` has no zeros on the circle `Metric.sphere (π : ℂ) (1 / 2)` for `n(r) ≡ 4`. -/
theorem charFuncD0_const_four_ne_zero_sphere :
    ∀ k ∈ Metric.sphere (Real.pi : ℂ) (1 / 2), charFuncD0 (fun _ ↦ 4) k ≠ 0 := by
  intro k hk hzero
  have hdist : ‖k - (Real.pi : ℂ)‖ = 1 / 2 := by simpa [Metric.mem_sphere, dist_eq_norm] using hk
  have hkpi : k ≠ (Real.pi : ℂ) := by
    intro heq; rw [heq, sub_self, norm_zero] at hdist; norm_num at hdist
  have hsin_ne : Complex.sin k ≠ 0 := by
    intro hsin0
    rw [Complex.sin_eq_zero_iff] at hsin0
    obtain ⟨m, hm⟩ := hsin0
    have hdiff : k - (Real.pi : ℂ) = ((m - 1 : ℤ) : ℂ) * (Real.pi : ℂ) := by
      rw [hm]; push_cast; ring
    have hm1 : m ≠ 1 := by
      intro heq; apply hkpi; rw [hm, heq]; simp
    have h1 : (1 : ℝ) ≤ (|(m - 1 : ℤ)| : ℝ) := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hm1)
    have hnorm : ‖k - (Real.pi : ℂ)‖ = (|(m - 1 : ℤ)| : ℝ) * Real.pi := by
      rw [hdiff, norm_mul, Complex.norm_intCast, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
    have hle : (3 : ℝ) ≤ ‖k - (Real.pi : ℂ)‖ := by
      rw [hnorm]
      nlinarith [Real.pi_gt_three]
    linarith [hdist]
  have hk_ne : k ≠ 0 := by
    intro hk0
    rw [hk0, zero_sub, norm_neg, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le] at hdist
    linarith [Real.pi_gt_three]
  have hsinc_ne : complexSinc k ≠ 0 := by
    rw [complexSinc_of_ne_zero hk_ne]
    exact div_ne_zero hsin_ne hk_ne
  rw [charFuncD0_const_four] at hzero
  exact (mul_ne_zero (neg_ne_zero.mpr hsinc_ne) (pow_ne_zero 2 hsin_ne)) hzero

/-- Concrete Rouché zero-counting witness for `n(r) ≡ 4` on `Metric.ball π (1 / 2)`:
for all large `N`, `D₀` and `D_{0,N}` have the same strictly positive zero count inside
`Metric.ball π (1 / 2)`. -/
theorem approxProp_const_four_pi_ball :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      0 < (∑ᶠ k ∈ Metric.ball (Real.pi : ℂ) (1 / 2),
        analyticOrderNatAt (charFuncD0 (fun _ ↦ 4)) k) ∧
      (∑ᶠ k ∈ Metric.ball (Real.pi : ℂ) (1 / 2),
          analyticOrderNatAt (charFuncD0 (fun _ ↦ 4)) k) =
        ∑ᶠ k ∈ Metric.ball (Real.pi : ℂ) (1 / 2),
          analyticOrderNatAt (tepApproxScaledD0 (fun _ ↦ 4) N) k := by
  have hn := isAdmissibleRefractiveIndex_const (by norm_num : (0 : ℝ) < 4)
  obtain ⟨N₀, hN₀⟩ := approxProp_ball_eventually_of_admissible hn (by norm_num : (0 : ℝ) ≤ 1 / 2)
    charFuncD0_const_four_ne_zero_sphere
  have han : AnalyticOnNhd ℂ (charFuncD0 (fun _ ↦ 4)) (Metric.closedBall (Real.pi : ℂ) (1 / 2)) :=
    (analyticOnNhd_charFuncD0 hn).mono (subset_univ _)
  have hs_mem : (Real.pi : ℂ) + 1 / 2 ∈ Metric.sphere (Real.pi : ℂ) (1 / 2) := by
    simp
  have hne : ∃ z ∈ Metric.closedBall (Real.pi : ℂ) (1 / 2), charFuncD0 (fun _ ↦ 4) z ≠ 0 :=
    ⟨(Real.pi : ℂ) + 1 / 2, Metric.sphere_subset_closedBall hs_mem,
      charFuncD0_const_four_ne_zero_sphere _ hs_mem⟩
  have hsum_ne : (∑ᶠ k ∈ Metric.ball (Real.pi : ℂ) (1 / 2),
      analyticOrderNatAt (charFuncD0 (fun _ ↦ 4)) k) ≠ 0 := by
    intro h0
    have hnone := (han.finsum_analyticOrderNatAt_ball_eq_zero_iff hne).mp h0
    exact hnone (Real.pi : ℂ) (by simp [Metric.mem_ball])
      (isTransmissionEigenvalue_iff.mp isTransmissionEigenvalue_const_four_pi)
  exact ⟨N₀, fun N hN ↦ ⟨Nat.pos_of_ne_zero hsum_ne, hN₀ N hN⟩⟩

private lemma charFuncD0_const_four_eq_zero_of_mem_rect {k : ℂ}
    (hk : k ∈ Complex.Rectangle (2 - (1 / 2 : ℂ) * I) (4 + (1 / 2 : ℂ) * I))
    (hk0 : charFuncD0 (fun _ ↦ 4) k = 0) : k = (Real.pi : ℂ) := by
  have hre : 2 ≤ k.re ∧ k.re ≤ 4 := by
    have h := hk.1
    rw [show (2 - (1 / 2 : ℂ) * I).re = 2 by simp,
      show (4 + (1 / 2 : ℂ) * I).re = 4 by simp,
      uIcc_of_le (by norm_num : (2 : ℝ) ≤ 4)] at h
    exact h
  have hk_ne : k ≠ 0 := fun h ↦ by simp [h] at hre; norm_num at hre
  have hsin0 : Complex.sin k = 0 := by
    rw [charFuncD0_const_four, complexSinc_of_ne_zero hk_ne] at hk0
    by_contra hsin
    have hpow : Complex.sin k ^ 2 ≠ 0 := pow_ne_zero 2 hsin
    exact (mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hsin hk_ne)) hpow) hk0
  obtain ⟨m, hm⟩ := Complex.sin_eq_zero_iff.mp hsin0
  have hmre : k.re = (m : ℝ) * Real.pi := by
    rw [hm]; simp
  have hm1 : m = 1 := by
    by_contra hne
    rcases Int.lt_or_gt_of_ne hne with hm0 | hm2
    · have hmle : (m : ℝ) ≤ 0 := by exact_mod_cast Int.le_of_lt_add_one (by omega)
      have hnonpos : (m : ℝ) * Real.pi ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hmle Real.pi_pos.le
      linarith [hre.1, hmre]
    · have hmge : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : (2 : ℤ) ≤ m)
      have hge6 : 6 < (m : ℝ) * Real.pi := by nlinarith [Real.pi_gt_three]
      linarith [hre.2, hmre]
  rw [hm, hm1]; simp

private lemma analyticOrderNatAt_charFuncD0_const_four_pi_pos :
    0 < analyticOrderNatAt (charFuncD0 (fun _ ↦ 4)) (Real.pi : ℂ) := by
  by_contra h0
  have hord0 : analyticOrderNatAt (charFuncD0 (fun _ ↦ 4)) (Real.pi : ℂ) = 0 := by omega
  obtain ⟨N₀, hN₀⟩ := approxProp_const_four_pi_ball
  have hpos := (hN₀ N₀ le_rfl).1
  have hzero : ∀ k ∈ Metric.ball (Real.pi : ℂ) (1 / 2),
      analyticOrderNatAt (charFuncD0 (fun _ ↦ 4)) k = 0 := fun k hk ↦ by
    by_cases hkpi : k = (Real.pi : ℂ)
    · exact hkpi ▸ hord0
    · have hrect : k ∈ Complex.Rectangle (2 - (1 / 2 : ℂ) * I) (4 + (1 / 2 : ℂ) * I) := by
        have hdist : ‖k - (Real.pi : ℂ)‖ < 1 / 2 := by
          simpa [Metric.mem_ball, dist_eq_norm] using hk
        have hre_sub : |k.re - Real.pi| < 1 / 2 :=
          (Complex.abs_re_le_norm (k - (Real.pi : ℂ))).trans_lt hdist |>.trans_eq' (by simp)
        have him_sub : |k.im| < 1 / 2 :=
          (Complex.abs_im_le_norm (k - (Real.pi : ℂ))).trans_lt hdist |>.trans_eq' (by simp)
        have hx := abs_lt.mp hre_sub
        have hy := abs_lt.mp him_sub
        constructor
        · rw [show (2 - (1 / 2 : ℂ) * I).re = 2 by simp,
            show (4 + (1 / 2 : ℂ) * I).re = 4 by simp,
            uIcc_of_le (by norm_num : (2 : ℝ) ≤ 4)]
          exact ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_lt_d2]⟩
        · rw [show (2 - (1 / 2 : ℂ) * I).im = -(1 / 2) by simp,
            show (4 + (1 / 2 : ℂ) * I).im = 1 / 2 by simp,
            uIcc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)]
          exact ⟨hy.1.le, hy.2.le⟩
      have hkne : charFuncD0 (fun _ ↦ 4) k ≠ 0 :=
        fun hk0 ↦ hkpi (charFuncD0_const_four_eq_zero_of_mem_rect hrect hk0)
      have hn4 := isAdmissibleRefractiveIndex_const (by norm_num : (0 : ℝ) < 4)
      rw [analyticOrderNatAt,
        ((differentiable_charFuncD0 hn4).analyticAt k).analyticOrderAt_eq_zero.mpr hkne,
        ENat.toNat_zero]
  have hsum0 : (∑ᶠ k ∈ Metric.ball (Real.pi : ℂ) (1 / 2),
      analyticOrderNatAt (charFuncD0 (fun _ ↦ 4)) k) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun k ↦ ?_
    simp only [Metric.mem_ball, one_div]
    by_cases hk : dist k (Real.pi : ℂ) < 2⁻¹
    · have hzm := hzero k (by simpa [Metric.mem_ball] using hk)
      simp [hk, hzm]
    · simp [hk]
  omega

/-- Concrete Rouché zero-counting witness for `n(r) ≡ 4` on `Rectangle (2 - i/2) (4 + i/2)`
enclosing `k = π`: proves eventual equality of winding-weighted zero counts via
`approxProp_rect_eventually_of_admissible` and strict positivity. -/
theorem approxProp_const_four_pi_rect :
    let z : ℂ := 2 - (1 / 2 : ℂ) * I
    let w : ℂ := 4 + (1 / 2 : ℂ) * I
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      0 < (∑ᶠ k : ℂ, TauCeti.Contour.windingNumber (Complex.rectBoundary z w) 0 4 k *
          (analyticOrderNatAt (charFuncD0 (fun _ ↦ 4)) k : ℂ)).re ∧
      (∑ᶠ k : ℂ, TauCeti.Contour.windingNumber (Complex.rectBoundary z w) 0 4 k *
          (analyticOrderNatAt (charFuncD0 (fun _ ↦ 4)) k : ℂ)) =
        ∑ᶠ k : ℂ, TauCeti.Contour.windingNumber (Complex.rectBoundary z w) 0 4 k *
          (analyticOrderNatAt (tepApproxScaledD0 (fun _ ↦ 4) N) k : ℂ) := by
  let z : ℂ := 2 - (1 / 2 : ℂ) * I
  let w : ℂ := 4 + (1 / 2 : ℂ) * I
  have hn := isAdmissibleRefractiveIndex_const (by norm_num : (0 : ℝ) < 4)
  have hpi_int : (Real.pi : ℂ) ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im := by
    simp only [mem_reProdIm, z, w, Complex.sub_re, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.sub_im, Complex.add_im, Complex.mul_im]
    norm_num
    exact ⟨by linarith [Real.pi_gt_three], Real.pi_lt_four⟩
  have hpi_not_fr : (Real.pi : ℂ) ∉ frontier (Complex.Rectangle z w) := by
    have hint := hpi_int
    rw [← Complex.interior_rectangle (by simp [z, w]; norm_num) (by simp [z, w])] at hint
    exact disjoint_left.1 disjoint_interior_frontier hint
  have hfr_nz : ∀ k ∈ frontier (Complex.Rectangle z w), charFuncD0 (fun _ ↦ 4) k ≠ 0 := by
    intro k hk hk0
    have hkR : k ∈ Complex.Rectangle z w := (Complex.isClosed_rectangle z w).frontier_subset hk
    exact hpi_not_fr (charFuncD0_const_four_eq_zero_of_mem_rect hkR hk0 ▸ hk)
  obtain ⟨N₀, hN₀⟩ := approxProp_rect_eventually_of_admissible hn hfr_nz
  have hsingle : (∑ᶠ k : ℂ, TauCeti.Contour.windingNumber (Complex.rectBoundary z w) 0 4 k *
      (analyticOrderNatAt (charFuncD0 (fun _ ↦ 4)) k : ℂ)) =
      (analyticOrderNatAt (charFuncD0 (fun _ ↦ 4)) (Real.pi : ℂ) : ℂ) := by
    have hother : ∀ k : ℂ, k ≠ (Real.pi : ℂ) →
        TauCeti.Contour.windingNumber (Complex.rectBoundary z w) 0 4 k *
          (analyticOrderNatAt (charFuncD0 (fun _ ↦ 4)) k : ℂ) = 0 := fun k hne ↦ by
      by_cases hkR : k ∈ Complex.Rectangle z w
      · have hkne : charFuncD0 (fun _ ↦ 4) k ≠ 0 :=
          fun hk0 ↦ hne (charFuncD0_const_four_eq_zero_of_mem_rect hkR hk0)
        have han : analyticOrderNatAt (charFuncD0 (fun _ ↦ 4)) k = 0 := by
          rw [analyticOrderNatAt,
            ((differentiable_charFuncD0 hn).analyticAt k).analyticOrderAt_eq_zero.mpr hkne,
            ENat.toNat_zero]
        simp [han]
      · simp [TauCeti.Contour.windingNumber_rectBoundary_eq_zero hkR]
    rw [finsum_eq_single _ (Real.pi : ℂ) hother,
      TauCeti.Contour.windingNumber_rectBoundary_eq_one hpi_int, one_mul]
  have hpos : 0 < (∑ᶠ k : ℂ, TauCeti.Contour.windingNumber (Complex.rectBoundary z w) 0 4 k *
      (analyticOrderNatAt (charFuncD0 (fun _ ↦ 4)) k : ℂ)).re := by
    rw [hsingle, Complex.natCast_re]
    exact_mod_cast analyticOrderNatAt_charFuncD0_const_four_pi_pos
  exact ⟨N₀, fun N hN ↦ ⟨hpos, hN₀ N hN⟩⟩

/-- Direct bounded-convex-domain witness instantiating `approxProp_contour_eventually_of_admissible`
for `n(r) ≡ 4` along the boundary of `Rectangle (2 - (1 / 2) * I) (4 + (1 / 2) * I)` inside
`U = Ioo 1 5 ×ℂ Ioo (-1) 1`. -/
theorem approxProp_const_four_pi_contour :
    let z : ℂ := 2 - (1 / 2 : ℂ) * I
    let w : ℂ := 4 + (1 / 2 : ℂ) * I
    let U : Set ℂ := Ioo 1 5 ×ℂ Ioo (-1) 1
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ S : Finset ℂ,
      (∀ k ∈ U, charFuncD0 (fun _ ↦ 4) k = 0 → k ∈ S) →
      (∀ k ∈ U, tepApproxScaledD0 (fun _ ↦ 4) N k = 0 → k ∈ S) →
      0 < (∑ k ∈ S, TauCeti.Contour.windingNumber (Complex.rectBoundary z w) 0 4 k *
          (analyticOrderNatAt (charFuncD0 (fun _ ↦ 4)) k : ℂ)).re ∧
      (∑ k ∈ S, TauCeti.Contour.windingNumber (Complex.rectBoundary z w) 0 4 k *
          (analyticOrderNatAt (charFuncD0 (fun _ ↦ 4)) k : ℂ)) =
        ∑ k ∈ S, TauCeti.Contour.windingNumber (Complex.rectBoundary z w) 0 4 k *
          (analyticOrderNatAt (tepApproxScaledD0 (fun _ ↦ 4) N) k : ℂ) := by
  let z : ℂ := 2 - (1 / 2 : ℂ) * I
  let w : ℂ := 4 + (1 / 2 : ℂ) * I
  let U : Set ℂ := Ioo 1 5 ×ℂ Ioo (-1) 1
  have hn := isAdmissibleRefractiveIndex_const (by norm_num : (0 : ℝ) < 4)
  have hU : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have hconv : Convex ℝ U := by
    intro a ha b hb s t hs ht hst
    simp only [U, mem_reProdIm, Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im] at ha hb ⊢
    exact ⟨convex_Ioo 1 5 ha.1 hb.1 hs ht hst, convex_Ioo (-1) 1 ha.2 hb.2 hs ht hst⟩
  have hUC : U ⊆ {k : ℂ | |k.im| < 2} := fun k hk ↦ by
    have him : k.im ∈ Ioo (-1 : ℝ) 1 := hk.2
    change |k.im| < 2
    exact abs_lt.mpr ⟨by linarith [him.1], by linarith [him.2]⟩
  have hRectU : Complex.Rectangle z w ⊆ U := fun k hk ↦ by
    have hrx := hk.1
    have hry := hk.2
    rw [show z.re = 2 by simp [z], show w.re = 4 by simp [w],
      uIcc_of_le (by norm_num : (2 : ℝ) ≤ 4)] at hrx
    rw [show z.im = -(1 / 2) by simp [z], show w.im = 1 / 2 by simp [w],
      uIcc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)] at hry
    exact ⟨⟨by linarith [hrx.1], by linarith [hrx.2]⟩,
      ⟨by linarith [hry.1], by linarith [hry.2]⟩⟩
  have hγU : ∀ t ∈ uIcc (0 : ℝ) 4, Complex.rectBoundary z w t ∈ U :=
    fun t _ ↦ hRectU (Complex.rectBoundary_mem_rectangle t)
  have hclosed : Complex.rectBoundary z w 0 = Complex.rectBoundary z w 4 := by
    rw [Complex.rectBoundary_zero, Complex.rectBoundary_four]
  have hpi_int : (Real.pi : ℂ) ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im := by
    simp only [mem_reProdIm, z, w, Complex.sub_re, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.sub_im, Complex.add_im, Complex.mul_im]
    norm_num
    exact ⟨by linarith [Real.pi_gt_three], Real.pi_lt_four⟩
  have hpi_not_fr : (Real.pi : ℂ) ∉ frontier (Complex.Rectangle z w) := by
    have hint := hpi_int
    rw [← Complex.interior_rectangle (by simp [z, w]; norm_num) (by simp [z, w])] at hint
    exact disjoint_left.1 disjoint_interior_frontier hint
  have hγ_nz : ∀ t ∈ uIcc (0 : ℝ) 4, charFuncD0 (fun _ ↦ 4) (Complex.rectBoundary z w t) ≠ 0 := by
    intro t _ ht0
    have hmfr := Complex.rectBoundary_mem_frontier (z := z) (w := w) t
    have hmrect := Complex.rectBoundary_mem_rectangle (z := z) (w := w) t
    exact hpi_not_fr (charFuncD0_const_four_eq_zero_of_mem_rect hmrect ht0 ▸ hmfr)
  obtain ⟨N₀, hN₀⟩ := approxProp_contour_eventually_of_admissible hn (by norm_num : (0 : ℝ) < 2)
    hU hconv hUC (Complex.isPiecewiseC1On_rectBoundary z w) hγU hclosed hγ_nz
  refine ⟨N₀, fun N hN S hS0 hSN ↦ ⟨?_, hN₀ N hN S hS0 hSN⟩⟩
  have hpiU : (Real.pi : ℂ) ∈ U := by
    simp only [U, mem_reProdIm, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_lt_four]⟩,
      ⟨by norm_num, by norm_num⟩⟩
  have hpiS : (Real.pi : ℂ) ∈ S :=
    hS0 (Real.pi : ℂ) hpiU (isTransmissionEigenvalue_iff.mp isTransmissionEigenvalue_const_four_pi)
  have hsingle : (∑ k ∈ S, TauCeti.Contour.windingNumber (Complex.rectBoundary z w) 0 4 k *
      (analyticOrderNatAt (charFuncD0 (fun _ ↦ 4)) k : ℂ)) =
      (analyticOrderNatAt (charFuncD0 (fun _ ↦ 4)) (Real.pi : ℂ) : ℂ) := by
    rw [Finset.sum_eq_single (Real.pi : ℂ)]
    · rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one hpi_int, one_mul]
    · intro k _ hne
      by_cases hkR : k ∈ Complex.Rectangle z w
      · have hkne : charFuncD0 (fun _ ↦ 4) k ≠ 0 :=
          fun hk0 ↦ hne (charFuncD0_const_four_eq_zero_of_mem_rect hkR hk0)
        have han : analyticOrderNatAt (charFuncD0 (fun _ ↦ 4)) k = 0 := by
          rw [analyticOrderNatAt,
            ((differentiable_charFuncD0 hn).analyticAt k).analyticOrderAt_eq_zero.mpr hkne,
            ENat.toNat_zero]
        simp [han]
      · simp [TauCeti.Contour.windingNumber_rectBoundary_eq_zero hkR]
    · intro hnotin; exact False.elim (hnotin hpiS)
  rw [hsingle, Complex.natCast_re]
  exact_mod_cast analyticOrderNatAt_charFuncD0_const_four_pi_pos

/-! ### Example 1: `n(r) = 16 / ((r + 1)(3 - r))²` -/

/-- Example 1 refractive index `n(r) = 16 / ((r + 1)(3 - r))²`. -/
noncomputable def ex1Index (r : ℝ) : ℝ :=
  16 / ((r + 1) * (3 - r)) ^ 2

theorem ex1Index_apply (r : ℝ) : ex1Index r = 16 / ((r + 1) * (3 - r)) ^ 2 := by
  simp [ex1Index]

private lemma ex1_denom_pos {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : 0 < (r + 1) * (3 - r) :=
  mul_pos (by linarith [hr.1]) (by linarith [hr.2])

/-- Admissibility of the Example 1 refractive index on `[0, 1]`. -/
theorem isAdmissibleRefractiveIndex_ex1Index : IsAdmissibleRefractiveIndex ex1Index := by
  refine isAdmissibleRefractiveIndex_of_contDiffOn
    (fun r hr ↦ div_pos (by norm_num) (pow_pos (ex1_denom_pos hr) 2)) ?_
  have hfun : EqOn ex1Index (fun r ↦ 16 / ((r + 1) * (3 - r)) ^ 2) (Icc 0 1) := fun _ _ ↦ rfl
  refine (contDiffOn_const.div
    ((((contDiffOn_id.add contDiffOn_const).mul
      (contDiffOn_const.sub contDiffOn_id)).pow 2))
    fun r hr ↦ pow_ne_zero 2 (ex1_denom_pos hr).ne').congr hfun

/-- Exact Liouville coordinate `ζ(r) = log(3 - r) - log(r + 1)` for Example 1 (`exam1`). -/
theorem liouvilleZeta_ex1Index {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    liouvilleZeta ex1Index r = Real.log (3 - r) - Real.log (r + 1) := by
  let F : ℝ → ℝ := fun t ↦ Real.log (3 - t) - Real.log (t + 1)
  have hF_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (-Real.sqrt (ex1Index t)) t := fun t ht ↦ by
    have ht1 : t + 1 ≠ 0 := by linarith [ht.1]
    have ht3 : 3 - t ≠ 0 := by linarith [ht.2]
    have hd1 : HasDerivAt (fun s : ℝ ↦ Real.log (3 - s)) (-1 / (3 - t)) t := by
      have hc := (Real.hasDerivAt_log ht3).comp t
        ((hasDerivAt_const t (3 : ℝ)).fun_sub (hasDerivAt_id t))
      refine hc.congr_deriv ?_; ring
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.log (s + 1)) (1 / (t + 1)) t := by
      have hc := (Real.hasDerivAt_log ht1).comp t
        ((hasDerivAt_id t).fun_add (hasDerivAt_const t (1 : ℝ)))
      refine hc.congr_deriv ?_; ring
    refine (hd1.fun_sub hd2).congr_deriv ?_
    have hsqrt : Real.sqrt (ex1Index t) = 4 / ((t + 1) * (3 - t)) := by
      rw [ex1Index_apply, show (16 : ℝ) = 4 ^ 2 by norm_num, ← div_pow,
        Real.sqrt_sq (div_pos (by norm_num) (ex1_denom_pos ht)).le]
    rw [hsqrt]
    field_simp
    ring
  have hint : IntervalIntegrable (fun t ↦ -Real.sqrt (ex1Index t)) volume r 1 :=
    (isAdmissibleRefractiveIndex_ex1Index.continuousOn.sqrt.neg.mono
      (Icc_subset_Icc_left hr.1)).intervalIntegrable_of_Icc hr.2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.2
    (fun t ht ↦ (hF_d t ⟨hr.1.trans ht.1, ht.2⟩).continuousAt.continuousWithinAt)
    (fun t ht ↦ hF_d t ⟨hr.1.trans ht.1.le, ht.2.le⟩) hint
  rw [intervalIntegral.integral_neg, ← liouvilleZeta_def] at hftc
  have hF1 : F 1 = 0 := by dsimp only [F]; norm_num
  rw [hF1, zero_sub] at hftc
  dsimp only [F] at hftc
  linarith

/-- Exact Liouville interval length `δ = log 3` for Example 1 (`exam1`). -/
theorem liouvilleDelta_ex1Index : liouvilleDelta ex1Index = Real.log 3 := by
  rw [show liouvilleDelta ex1Index = liouvilleZeta ex1Index 0 by
      rw [liouvilleDelta_def, liouvilleZeta_def],
    liouvilleZeta_ex1Index ⟨le_rfl, zero_le_one⟩]
  norm_num

/-- Exact inverse coordinate `r(ζ) = (3 - exp ζ) / (exp ζ + 1)` on `[0, log 3]` for Example 1. -/
theorem liouvilleRadius_ex1Index {ζ : ℝ} (hζ : ζ ∈ Icc 0 (Real.log 3)) :
    liouvilleRadius ex1Index ζ = (3 - Real.exp ζ) / (Real.exp ζ + 1) := by
  let r' : ℝ := (3 - Real.exp ζ) / (Real.exp ζ + 1)
  have hexp_ge : 1 ≤ Real.exp ζ := Real.one_le_exp hζ.1
  have hexp_le : Real.exp ζ ≤ 3 := by
    calc Real.exp ζ ≤ Real.exp (Real.log 3) := Real.exp_le_exp.mpr hζ.2
      _ = 3 := Real.exp_log (by norm_num)
  have hr' : r' ∈ Icc (0 : ℝ) 1 := by
    have hden : 0 < Real.exp ζ + 1 := by positivity
    constructor
    · exact div_nonneg (by linarith) hden.le
    · rw [div_le_one hden]; linarith
  have hzeta : liouvilleZeta ex1Index r' = ζ := by
    rw [liouvilleZeta_ex1Index hr']
    have hden : Real.exp ζ + 1 ≠ 0 := by positivity
    have h3 : 3 - r' = 4 * Real.exp ζ / (Real.exp ζ + 1) := by
      dsimp only [r']; field_simp; ring
    have h1 : r' + 1 = 4 / (Real.exp ζ + 1) := by
      dsimp only [r']; field_simp; ring
    rw [h3, h1, Real.log_div (by positivity) hden, Real.log_div (by norm_num) hden,
      Real.log_mul (by norm_num) (Real.exp_pos ζ).ne', Real.log_exp]
    ring
  calc liouvilleRadius ex1Index ζ
      = liouvilleRadius ex1Index (liouvilleZeta ex1Index r') := by rw [hzeta]
    _ = r' := liouvilleRadius_leftInv isAdmissibleRefractiveIndex_ex1Index hr'

/-- Exact transformed potential `p_r(r) = 1 / 4` on `[0, 1]` for Example 1 (`exam1`). -/
theorem liouvillePotentialOfRadius_ex1Index {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    liouvillePotentialOfRadius ex1Index r = 1 / 4 := by
  let u : ℝ → ℝ := fun t ↦ (t + 1) * (3 - t)
  let f1 : ℝ → ℝ := fun t ↦ -32 * (2 - 2 * t) / u t ^ 3
  let f2 : ℝ → ℝ := fun t ↦ (96 * (2 - 2 * t) ^ 2 + 64 * u t) / u t ^ 4
  have hu_ne : ∀ t ∈ Icc (0 : ℝ) 1, u t ≠ 0 := fun t ht ↦ (ex1_denom_pos ht).ne'
  have hu_d : ∀ t : ℝ, HasDerivAt u (2 - 2 * t) t := fun t ↦ by
    have hd := ((hasDerivAt_id' t).fun_add (hasDerivAt_const t (1 : ℝ))).fun_mul
      ((hasDerivAt_const t (3 : ℝ)).fun_sub (hasDerivAt_id' t))
    refine hd.congr_deriv ?_; ring
  have hf_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ex1Index (f1 t) t := fun t ht ↦ by
    have hd := (hasDerivAt_const t (16 : ℝ)).fun_div ((hu_d t).fun_pow 2)
      (pow_ne_zero 2 (hu_ne t ht))
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ex1Index_apply s)).congr_deriv ?_
    dsimp only [f1]; field_simp [hu_ne t ht]; ring
  have hf1_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f1 (f2 t) t := fun t ht ↦ by
    have hnum : HasDerivAt (fun s : ℝ ↦ -32 * (2 - 2 * s)) 64 t := by
      have hd := ((hasDerivAt_const t (2 : ℝ)).fun_sub ((hasDerivAt_id' t).const_mul 2)).const_mul
        (-32)
      refine hd.congr_deriv ?_; ring
    have hd := hnum.fun_div ((hu_d t).fun_pow 3) (pow_ne_zero 3 (hu_ne t ht))
    refine hd.congr_deriv ?_
    dsimp only [f2]; field_simp [hu_ne t ht]; ring
  rw [liouvillePotentialOfRadius_apply, derivWithin_Icc01_eq hf_d hr,
    secondDerivWithin_Icc01_eq hf_d hf1_d hr, ex1Index_apply]
  dsimp only [f1, f2]
  have hun : u r ≠ 0 := hu_ne r hr
  have hu_def : u r = 3 + 2 * r - r ^ 2 := by dsimp only [u]; ring
  change ((96 * (2 - 2 * r) ^ 2 + 64 * u r) / u r ^ 4) / (4 * (16 / u r ^ 2) ^ 2) -
      5 * (-32 * (2 - 2 * r) / u r ^ 3) ^ 2 / (16 * (16 / u r ^ 2) ^ 3) = 1 / 4
  field_simp [hun]
  linear_combination 128 * hu_def

/-- Exact constant transformed potential `p(ζ) = 1 / 4` on `[0, log 3]` for Example 1 (`exam1`). -/
theorem liouvillePotential_ex1Index {ζ : ℝ} (hζ : ζ ∈ Icc 0 (Real.log 3)) :
    liouvillePotential ex1Index ζ = 1 / 4 := by
  rw [liouvillePotential_apply]
  exact liouvillePotentialOfRadius_ex1Index
    (liouvilleRadius_mem_Icc isAdmissibleRefractiveIndex_ex1Index (liouvilleDelta_ex1Index ▸ hζ))

/-- Closed-form characteristic function `D₀(k)` for Example 1 (`exam1`), where `w² = k² - 1/4`. -/
theorem charFuncD0_ex1Index {k w : ℂ} (hw : w ^ 2 = k ^ 2 - ((1 / 4 : ℝ) : ℂ)) :
    let δ : ℝ := Real.log 3
    charFuncD0 ex1Index k =
      ((Real.sqrt 3 / 2 : ℝ) : ℂ) *
        (complexSinc k * Complex.cos (w * (δ : ℂ)) -
          Complex.cos k * ((δ : ℂ) * complexSinc (w * (δ : ℂ)))) := by
  have hn := isAdmissibleRefractiveIndex_ex1Index
  have hδ : (0 : ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hδ_eq : liouvilleDelta ex1Index = Real.log 3 := liouvilleDelta_ex1Index
  have hp : liouvillePotential ex1Index =ᵐ[volume.restrict (Ioc 0 (liouvilleDelta ex1Index))]
      fun _ ↦ (1 / 4 : ℝ) :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun ζ hζ ↦
      liouvillePotential_ex1Index (hδ_eq ▸ Ioc_subset_Icc_self hζ))
  have hphi_eq : slPhi (liouvilleDelta ex1Index) (liouvillePotential ex1Index) k
      (liouvilleDelta ex1Index) = Complex.cos (w * ((Real.log 3 : ℝ) : ℂ)) := by
    rw [slPhi_eq_of_ae_eq hp, hδ_eq]
    exact slPhi_const_potential hδ hw ⟨hδ, le_rfl⟩
  have hS_eq : slS (liouvilleDelta ex1Index) (liouvillePotential ex1Index) k
      (liouvilleDelta ex1Index) =
      ((Real.log 3 : ℝ) : ℂ) * complexSinc (w * ((Real.log 3 : ℝ) : ℂ)) := by
    rw [slS_eq_of_ae_eq hp, hδ_eq]
    exact slS_const_potential hδ hw ⟨hδ, le_rfl⟩
  have hn0 : Real.rpow (ex1Index 0) (-(1 / 4 : ℝ)) = Real.sqrt 3 / 2 := by
    have hex0 : ex1Index 0 = (2 / Real.sqrt 3) ^ (4 : ℕ) := by
      rw [ex1Index_apply, div_pow, show Real.sqrt 3 ^ (4 : ℕ) = (Real.sqrt 3 ^ 2) ^ 2 by ring,
        Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hex0, Real.rpow_eq_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
    rw [Real.rpow_neg_one, inv_div]
  have hn1 : ex1Index 1 = 1 := by rw [ex1Index_apply]; norm_num
  have hd1 : derivWithin ex1Index (Icc (0 : ℝ) 1) 1 = 0 := by
    let u : ℝ → ℝ := fun t ↦ (t + 1) * (3 - t)
    have hu_d : ∀ t : ℝ, HasDerivAt u (2 - 2 * t) t := fun t ↦ by
      have hd := ((hasDerivAt_id' t).fun_add (hasDerivAt_const t (1 : ℝ))).fun_mul
        ((hasDerivAt_const t (3 : ℝ)).fun_sub (hasDerivAt_id' t))
      refine hd.congr_deriv ?_; ring
    have hu1 : u 1 = 4 := by simp [u]; norm_num
    have hd := (hasDerivAt_const (1 : ℝ) (16 : ℝ)).fun_div ((hu_d 1).fun_pow 2) (by simp [hu1])
    have hd' : HasDerivAt ex1Index 0 1 := by
      refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ex1Index_apply s)).congr_deriv
        ?_
      simp [hu1]
    exact hd'.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one 1 ⟨zero_le_one, le_rfl⟩)
  rw [charFuncD0_eq_fundamental hn k, charCoeffA_apply, charCoeffB_apply, hn0, hn1, hd1, hphi_eq,
    hS_eq]
  simp only [Real.rpow_eq_pow, Real.one_rpow, Complex.ofReal_one, one_mul, div_one,
    Complex.ofReal_zero, zero_mul, zero_div, add_zero]
  ring

/-! ### Example 2: `n₁`, `n₂`, `n₃`, and General Affine-Square Family `(a r + b)²` -/

/-- First refractive index in Example 2: `n₁(r) = 1 / (1 + (1 - r)²)²`. -/
noncomputable def ex2Index1 (r : ℝ) : ℝ :=
  1 / (1 + (1 - r) ^ 2) ^ 2

theorem ex2Index1_apply (r : ℝ) : ex2Index1 r = 1 / (1 + (1 - r) ^ 2) ^ 2 := by
  simp [ex2Index1]

/-- Second refractive index in Example 2: `n₂(r) ≡ (π / 4)²`. -/
noncomputable def ex2Index2 (_ : ℝ) : ℝ :=
  (Real.pi / 4) ^ 2

theorem ex2Index2_apply (r : ℝ) : ex2Index2 r = (Real.pi / 4) ^ 2 := by
  simp [ex2Index2]

/-- General affine-square refractive index `n(r) = (a r + b)²`. -/
noncomputable def affineSqIndex (a b r : ℝ) : ℝ :=
  (a * r + b) ^ 2

theorem affineSqIndex_apply (a b r : ℝ) : affineSqIndex a b r = (a * r + b) ^ 2 := by
  simp [affineSqIndex]

/-- Third refractive index in Example 2: `n₃(r) = (1 + 0.4292 (r - 1))²`. -/
noncomputable def ex2Index3 (r : ℝ) : ℝ :=
  affineSqIndex (4292 / 10000) (1 - 4292 / 10000) r

theorem ex2Index3_apply (r : ℝ) :
    ex2Index3 r = affineSqIndex (4292 / 10000) (1 - 4292 / 10000) r := by
  simp [ex2Index3]

theorem isAdmissibleRefractiveIndex_ex2Index1 : IsAdmissibleRefractiveIndex ex2Index1 := by
  refine isAdmissibleRefractiveIndex_of_contDiffOn
    (fun r _ ↦ div_pos one_pos (pow_pos (by positivity) 2)) ?_
  have hfun : EqOn ex2Index1 (fun r ↦ 1 / (1 + (1 - r) ^ 2) ^ 2) (Icc 0 1) := fun _ _ ↦ rfl
  exact (contDiffOn_const.div
    ((contDiffOn_const.add ((contDiffOn_const.sub contDiffOn_id).pow 2)).pow 2)
    fun r _ ↦ by positivity).congr hfun

theorem liouvilleZeta_ex2Index1 (r : ℝ) :
    liouvilleZeta ex2Index1 r = Real.arctan (1 - r) := by
  let F : ℝ → ℝ := fun t ↦ Real.arctan (1 - t)
  have hF_d : ∀ t : ℝ, HasDerivAt F (-Real.sqrt (ex2Index1 t)) t := fun t ↦ by
    have hd := (Real.hasDerivAt_arctan (1 - t)).comp t
      ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t))
    refine hd.congr_deriv ?_
    have hsqrt : Real.sqrt (ex2Index1 t) = 1 / (1 + (1 - t) ^ 2) := by
      rw [ex2Index1_apply, show (1 : ℝ) / (1 + (1 - t) ^ 2) ^ 2 = (1 / (1 + (1 - t) ^ 2)) ^ 2 by
          rw [div_pow, one_pow],
        Real.sqrt_sq (by positivity)]
    rw [hsqrt]; ring
  have hc : Continuous (fun t : ℝ ↦ -Real.sqrt (ex2Index1 t)) := by
    have hfun : (fun t : ℝ ↦ -Real.sqrt (ex2Index1 t)) =
        fun t ↦ -(1 / (1 + (1 - t) ^ 2)) := by
      ext t
      rw [ex2Index1_apply, show (1 : ℝ) / (1 + (1 - t) ^ 2) ^ 2 = (1 / (1 + (1 - t) ^ 2)) ^ 2 by
          rw [div_pow, one_pow],
        Real.sqrt_sq (by positivity)]
    rw [hfun]
    exact Continuous.neg (continuous_const.div (by fun_prop) fun t ↦ by positivity)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := r) (b := 1)
    (fun t _ ↦ hF_d t) (hc.intervalIntegrable r 1)
  rw [intervalIntegral.integral_neg, ← liouvilleZeta_def] at hftc
  have hF1 : F 1 = 0 := by simp [F]
  rw [hF1, zero_sub] at hftc
  dsimp only [F] at hftc
  linarith

theorem liouvilleDelta_ex2Index1 : liouvilleDelta ex2Index1 = Real.pi / 4 := by
  rw [show liouvilleDelta ex2Index1 = liouvilleZeta ex2Index1 0 by
      rw [liouvilleDelta_def, liouvilleZeta_def],
    liouvilleZeta_ex2Index1 0, sub_zero, Real.arctan_one]

/-- Exact inverse coordinate `r(ζ) = 1 - tan ζ` on `[0, π / 4]` for Example 2 (`n₁`). -/
theorem liouvilleRadius_ex2Index1 {ζ : ℝ} (hζ : ζ ∈ Icc 0 (Real.pi / 4)) :
    liouvilleRadius ex2Index1 ζ = 1 - Real.tan ζ := by
  let r' : ℝ := 1 - Real.tan ζ
  have hr' : r' ∈ Icc (0 : ℝ) 1 := by
    have htan_nn : 0 ≤ Real.tan ζ := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hζ.1
      (by linarith [Real.pi_pos, hζ.2])
    have htan_le : Real.tan ζ ≤ 1 := by
      rw [← Real.tan_pi_div_four]
      exact Real.strictMonoOn_tan.monotoneOn
        ⟨by linarith [Real.pi_pos, hζ.1], by linarith [Real.pi_pos, hζ.2]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hζ.2
    dsimp only [r']
    exact ⟨by linarith, by linarith⟩
  have hzeta : liouvilleZeta ex2Index1 r' = ζ := by
    rw [liouvilleZeta_ex2Index1 r']
    dsimp only [r']
    rw [sub_sub_cancel]
    exact Real.arctan_tan (by linarith [Real.pi_pos, hζ.1]) (by linarith [Real.pi_pos, hζ.2])
  calc liouvilleRadius ex2Index1 ζ
      = liouvilleRadius ex2Index1 (liouvilleZeta ex2Index1 r') := by rw [hzeta]
    _ = r' := liouvilleRadius_leftInv isAdmissibleRefractiveIndex_ex2Index1 hr'

theorem liouvillePotentialOfRadius_ex2Index1 {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    liouvillePotentialOfRadius ex2Index1 r = -1 := by
  let u : ℝ → ℝ := fun t ↦ 1 + (1 - t) ^ 2
  let f1 : ℝ → ℝ := fun t ↦ -4 * (t - 1) / u t ^ 3
  let f2 : ℝ → ℝ := fun t ↦ (24 * (t - 1) ^ 2 - 4 * u t) / u t ^ 4
  have hu_pos : ∀ t : ℝ, 0 < u t := fun t ↦ by dsimp only [u]; positivity
  have hu_d : ∀ t : ℝ, HasDerivAt u (2 * (t - 1)) t := fun t ↦ by
    have hd := (hasDerivAt_const t (1 : ℝ)).fun_add
      (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).fun_pow 2)
    refine hd.congr_deriv ?_; ring
  have hf_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ex2Index1 (f1 t) t := fun t _ ↦ by
    have hd := (hasDerivAt_const t (1 : ℝ)).fun_div ((hu_d t).fun_pow 2)
      (pow_ne_zero 2 (hu_pos t).ne')
    refine (hd.congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ ex2Index1_apply s)).congr_deriv ?_
    dsimp only [f1]; field_simp [(hu_pos t).ne']; ring
  have hf1_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f1 (f2 t) t := fun t _ ↦ by
    have hnum : HasDerivAt (fun s : ℝ ↦ -4 * (s - 1)) (-4) t := by
      have hd := ((hasDerivAt_id' t).fun_sub (hasDerivAt_const t (1 : ℝ))).const_mul (-4)
      refine hd.congr_deriv ?_; ring
    have hd := hnum.fun_div ((hu_d t).fun_pow 3) (pow_ne_zero 3 (hu_pos t).ne')
    refine hd.congr_deriv ?_
    dsimp only [f2]; field_simp [(hu_pos t).ne']; ring
  rw [liouvillePotentialOfRadius_apply, derivWithin_Icc01_eq hf_d hr,
    secondDerivWithin_Icc01_eq hf_d hf1_d hr, ex2Index1_apply]
  dsimp only [f1, f2]
  have hun : u r ≠ 0 := (hu_pos r).ne'
  have hu_def : u r = 1 + (1 - r) ^ 2 := rfl
  change ((24 * (r - 1) ^ 2 - 4 * u r) / u r ^ 4) / (4 * (1 / u r ^ 2) ^ 2) -
      5 * (-4 * (r - 1) / u r ^ 3) ^ 2 / (16 * (1 / u r ^ 2) ^ 3) = -1
  field_simp [hun]
  linear_combination 4 * hu_def

theorem liouvillePotential_ex2Index1 {ζ : ℝ} (hζ : ζ ∈ Icc 0 (Real.pi / 4)) :
    liouvillePotential ex2Index1 ζ = -1 := by
  rw [liouvillePotential_apply]
  exact liouvillePotentialOfRadius_ex2Index1
    (liouvilleRadius_mem_Icc isAdmissibleRefractiveIndex_ex2Index1
      (liouvilleDelta_ex2Index1 ▸ hζ))

/-- Closed-form characteristic function `D₀(k)` for Example 2 (`n₁`), where `w² = k² + 1`. -/
theorem charFuncD0_ex2Index1 {k w : ℂ} (hw : w ^ 2 = k ^ 2 - ((-1 : ℝ) : ℂ)) :
    let δ : ℝ := Real.pi / 4
    charFuncD0 ex2Index1 k =
      (Real.sqrt 2 : ℂ) *
        (complexSinc k * Complex.cos (w * (δ : ℂ)) -
          Complex.cos k * ((δ : ℂ) * complexSinc (w * (δ : ℂ)))) := by
  have hn := isAdmissibleRefractiveIndex_ex2Index1
  have hδ : (0 : ℝ) ≤ Real.pi / 4 := by positivity
  have hδ_eq : liouvilleDelta ex2Index1 = Real.pi / 4 := liouvilleDelta_ex2Index1
  have hp : liouvillePotential ex2Index1 =ᵐ[volume.restrict (Ioc 0 (liouvilleDelta ex2Index1))]
      fun _ ↦ (-1 : ℝ) :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun ζ hζ ↦
      liouvillePotential_ex2Index1 (hδ_eq ▸ Ioc_subset_Icc_self hζ))
  have hphi_eq : slPhi (liouvilleDelta ex2Index1) (liouvillePotential ex2Index1) k
      (liouvilleDelta ex2Index1) = Complex.cos (w * ((Real.pi / 4 : ℝ) : ℂ)) := by
    rw [slPhi_eq_of_ae_eq hp, hδ_eq]
    exact slPhi_const_potential hδ hw ⟨hδ, le_rfl⟩
  have hS_eq : slS (liouvilleDelta ex2Index1) (liouvillePotential ex2Index1) k
      (liouvilleDelta ex2Index1) =
      ((Real.pi / 4 : ℝ) : ℂ) * complexSinc (w * ((Real.pi / 4 : ℝ) : ℂ)) := by
    rw [slS_eq_of_ae_eq hp, hδ_eq]
    exact slS_const_potential hδ hw ⟨hδ, le_rfl⟩
  have hn0 : Real.rpow (ex2Index1 0) (-(1 / 4 : ℝ)) = Real.sqrt 2 := by
    have hex0 : ex2Index1 0 = ((Real.sqrt 2)⁻¹) ^ (4 : ℕ) := by
      rw [ex2Index1_apply, inv_pow, show Real.sqrt 2 ^ (4 : ℕ) = (Real.sqrt 2 ^ 2) ^ 2 by ring,
        Real.sq_sqrt zero_le_two]
      norm_num
    rw [hex0, Real.rpow_eq_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
    rw [Real.rpow_neg_one, inv_inv]
  have hn1 : ex2Index1 1 = 1 := by rw [ex2Index1_apply]; norm_num
  have hd1 : derivWithin ex2Index1 (Icc (0 : ℝ) 1) 1 = 0 := by
    let u : ℝ → ℝ := fun t ↦ 1 + (1 - t) ^ 2
    have hu_d : ∀ t : ℝ, HasDerivAt u (2 * (t - 1)) t := fun t ↦ by
      have hd := (hasDerivAt_const t (1 : ℝ)).fun_add
        (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).fun_pow 2)
      refine hd.congr_deriv ?_; ring
    have hu1 : u 1 = 1 := by simp [u]
    have hd := (hasDerivAt_const (1 : ℝ) (1 : ℝ)).fun_div ((hu_d 1).fun_pow 2) (by simp [hu1])
    have hd' : HasDerivAt ex2Index1 0 1 := by
      refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ex2Index1_apply s)).congr_deriv
        ?_
      simp [hu1]
    exact hd'.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one 1 ⟨zero_le_one, le_rfl⟩)
  rw [charFuncD0_eq_fundamental hn k, charCoeffA_apply, charCoeffB_apply, hn0, hn1, hd1, hphi_eq,
    hS_eq]
  simp only [Real.rpow_eq_pow, Real.one_rpow, Complex.ofReal_one, one_mul, div_one,
    Complex.ofReal_zero, zero_mul, zero_div, add_zero]
  ring

/-- Closed-form characteristic function `D₀(k)` for Example 2 (`n₂ ≡ (π / 4)²`). -/
theorem charFuncD0_ex2Index2 (k : ℂ) :
    let δ : ℝ := Real.pi / 4
    charFuncD0 ex2Index2 k =
      complexSinc k * Complex.cos (k * (δ : ℂ)) -
        complexSinc (k * (δ : ℂ)) * Complex.cos k := by
  have heq : ex2Index2 = fun _ ↦ (Real.pi / 4) ^ 2 := funext ex2Index2_apply
  rw [heq, charFuncD0_const (pow_pos (div_pos Real.pi_pos (by norm_num)) 2) k,
    Real.sqrt_sq (div_pos Real.pi_pos (by norm_num)).le]

theorem isAdmissibleRefractiveIndex_ex2Index2 : IsAdmissibleRefractiveIndex ex2Index2 :=
  isAdmissibleRefractiveIndex_const (pow_pos (div_pos Real.pi_pos (by norm_num)) 2)

theorem liouvilleDelta_ex2Index2 : liouvilleDelta ex2Index2 = Real.pi / 4 := by
  have heq : ex2Index2 = fun _ ↦ (Real.pi / 4) ^ 2 := funext ex2Index2_apply
  rw [heq, liouvilleDelta_const, Real.sqrt_sq (div_pos Real.pi_pos (by norm_num)).le]

theorem liouvillePotential_ex2Index2 {ζ : ℝ} (hζ : ζ ∈ Icc 0 (Real.pi / 4)) :
    liouvillePotential ex2Index2 ζ = 0 := by
  have heq : ex2Index2 = fun _ ↦ (Real.pi / 4) ^ 2 := funext ex2Index2_apply
  rw [heq]
  exact liouvillePotential_const (pow_pos (div_pos Real.pi_pos (by norm_num)) 2)
    (by rwa [Real.sqrt_sq (div_pos Real.pi_pos (by norm_num)).le])

theorem tepCosCoeff_ex2Index2 (m : ℕ) : tepCosCoeff ex2Index2 m = 0 := by
  have heq : ex2Index2 = fun _ ↦ (Real.pi / 4) ^ 2 := funext ex2Index2_apply
  rw [heq]
  exact tepCosCoeff_const (pow_pos (div_pos Real.pi_pos (by norm_num)) 2) m

theorem tepSinCoeff_ex2Index2 (m : ℕ) : tepSinCoeff ex2Index2 m = 0 := by
  have heq : ex2Index2 = fun _ ↦ (Real.pi / 4) ^ 2 := funext ex2Index2_apply
  rw [heq]
  exact tepSinCoeff_const (pow_pos (div_pos Real.pi_pos (by norm_num)) 2) m

theorem isAdmissibleRefractiveIndex_affineSqIndex {a b : ℝ} (hb : 0 < b) (hab : 0 < a + b) :
    IsAdmissibleRefractiveIndex (affineSqIndex a b) := by
  have hpos : ∀ r ∈ Icc (0 : ℝ) 1, 0 < a * r + b := fun r hr ↦ by
    have hlin : a * r + b = (1 - r) * b + r * (a + b) := by ring
    rw [hlin]
    rcases eq_or_lt_of_le hr.1 with rfl | hr0
    · simpa using hb
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hr.2) hb.le) (mul_pos hr0 hab)
  refine isAdmissibleRefractiveIndex_of_contDiffOn
    (fun r hr ↦ by rw [affineSqIndex_apply]; exact pow_pos (hpos r hr) 2) ?_
  have hfun : EqOn (affineSqIndex a b) (fun r ↦ (a * r + b) ^ 2) (Icc 0 1) := fun _ _ ↦ rfl
  exact (((contDiffOn_const.mul contDiffOn_id).add contDiffOn_const).pow 2).congr hfun

theorem liouvilleDelta_affineSqIndex {a b : ℝ} (hb : 0 < b) (hab : 0 < a + b) :
    liouvilleDelta (affineSqIndex a b) = a / 2 + b := by
  have hlin : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ a * t + b := fun t ht ↦ by
    have h : a * t + b = (1 - t) * b + t * (a + b) := by ring
    rw [h]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hb.le) (mul_nonneg ht.1 hab.le)
  have hcongr : EqOn (fun t ↦ Real.sqrt (affineSqIndex a b t)) (fun t ↦ a * t + b) (uIcc 0 1) :=
    fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      simp only [affineSqIndex_apply, Real.sqrt_sq (hlin t ht)]
  rw [liouvilleDelta_def, intervalIntegral.integral_congr hcongr]
  let F : ℝ → ℝ := fun t ↦ (a / 2) * t ^ 2 + b * t
  have hF_d : ∀ t : ℝ, HasDerivAt F (a * t + b) t := fun t ↦ by
    have hd := (((hasDerivAt_id' t).fun_pow 2).const_mul (a / 2)).fun_add
      ((hasDerivAt_id' t).const_mul b)
    refine hd.congr_deriv ?_; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun t _ ↦ hF_d t)
    (((continuous_const.mul continuous_id).add continuous_const).intervalIntegrable 0 1)
  rw [hftc]
  dsimp only [F]
  ring

theorem liouvillePotentialOfRadius_affineSqIndex {a b r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hlin : a * r + b ≠ 0) :
    liouvillePotentialOfRadius (affineSqIndex a b) r = -3 * a ^ 2 / (4 * (a * r + b) ^ 4) := by
  let f1 : ℝ → ℝ := fun t ↦ 2 * a * (a * t + b)
  let f2 : ℝ → ℝ := fun _ ↦ 2 * a ^ 2
  have hf_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (affineSqIndex a b) (f1 t) t := fun t _ ↦ by
    have hd := (((hasDerivAt_id' t).const_mul a).fun_add (hasDerivAt_const t b)).fun_pow 2
    refine (hd.congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ affineSqIndex_apply a b s)).congr_deriv ?_
    dsimp only [f1]; ring
  have hf1_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f1 (f2 t) t := fun t _ ↦ by
    have hd := (((hasDerivAt_id' t).const_mul a).fun_add (hasDerivAt_const t b)).const_mul (2 * a)
    refine hd.congr_deriv ?_; dsimp only [f2]; ring
  rw [liouvillePotentialOfRadius_apply, derivWithin_Icc01_eq hf_d hr,
    secondDerivWithin_Icc01_eq hf_d hf1_d hr, affineSqIndex_apply]
  dsimp only [f1, f2]
  field_simp [hlin]
  ring

theorem isAdmissibleRefractiveIndex_ex2Index3 : IsAdmissibleRefractiveIndex ex2Index3 := by
  have heq : ex2Index3 = affineSqIndex (4292 / 10000) (1 - 4292 / 10000) :=
    funext ex2Index3_apply
  rw [heq]
  exact isAdmissibleRefractiveIndex_affineSqIndex (by norm_num) (by norm_num)

theorem liouvilleDelta_ex2Index3 : liouvilleDelta ex2Index3 = 3927 / 5000 := by
  have heq : ex2Index3 = affineSqIndex (4292 / 10000) (1 - 4292 / 10000) :=
    funext ex2Index3_apply
  rw [heq, liouvilleDelta_affineSqIndex (by norm_num) (by norm_num)]
  norm_num

theorem liouvilleDelta_ex2Index3_approx :
    |liouvilleDelta ex2Index3 - Real.pi / 4| < 1 / 100000 := by
  rw [liouvilleDelta_ex2Index3, abs_sub_lt_iff]
  constructor <;> linarith [Real.pi_gt_d6, Real.pi_lt_d6]

theorem liouvillePotentialOfRadius_ex2Index3 {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    liouvillePotentialOfRadius ex2Index3 r =
      -(3 / (4 * (4292 / 10000 : ℝ) ^ 2)) / (r + 5708 / 4292) ^ 4 := by
  have heq : ex2Index3 = affineSqIndex (4292 / 10000) (1 - 4292 / 10000) :=
    funext ex2Index3_apply
  have hlin : (4292 / 10000 : ℝ) * r + (1 - 4292 / 10000) ≠ 0 := by linarith [hr.1]
  rw [heq, liouvillePotentialOfRadius_affineSqIndex hr hlin]
  field_simp [hlin]
  ring

theorem ex2Index3_decimal_params_approx :
    |(3 / (4 * (4292 / 10000 : ℝ) ^ 2)) - 40714 / 10000| < 1 / 10000 ∧
      |((5708 : ℝ) / 4292) - 13299 / 10000| < 1 / 10000 := by
  constructor <;> norm_num

/-- Exact `δ = π / 4` affine-square index in Example 2. -/
noncomputable def ex2Index3ExactPi (r : ℝ) : ℝ :=
  affineSqIndex (2 * (1 - Real.pi / 4)) (1 - 2 * (1 - Real.pi / 4)) r

theorem ex2Index3ExactPi_apply (r : ℝ) :
    ex2Index3ExactPi r = affineSqIndex (2 * (1 - Real.pi / 4)) (1 - 2 * (1 - Real.pi / 4)) r := by
  simp [ex2Index3ExactPi]

theorem isAdmissibleRefractiveIndex_ex2Index3ExactPi :
    IsAdmissibleRefractiveIndex ex2Index3ExactPi := by
  have heq : ex2Index3ExactPi =
      affineSqIndex (2 * (1 - Real.pi / 4)) (1 - 2 * (1 - Real.pi / 4)) :=
    funext ex2Index3ExactPi_apply
  rw [heq]
  exact isAdmissibleRefractiveIndex_affineSqIndex (by linarith [Real.pi_gt_three]) (by norm_num)

theorem liouvilleDelta_ex2Index3ExactPi : liouvilleDelta ex2Index3ExactPi = Real.pi / 4 := by
  have heq : ex2Index3ExactPi =
      affineSqIndex (2 * (1 - Real.pi / 4)) (1 - 2 * (1 - Real.pi / 4)) :=
    funext ex2Index3ExactPi_apply
  rw [heq, liouvilleDelta_affineSqIndex (by linarith [Real.pi_gt_three]) (by norm_num)]
  ring

/-! ### Example 3: Oscillatory Refractive Index `n(r) = 6 / 5 + (1 - r) sin(2π r)` -/

/-- Example 3 oscillatory refractive index `n(r) = 6 / 5 + (1 - r) sin(2π r)`. -/
noncomputable def ex3Index (r : ℝ) : ℝ :=
  6 / 5 + (1 - r) * Real.sin (2 * Real.pi * r)

theorem ex3Index_apply (r : ℝ) :
    ex3Index r = 6 / 5 + (1 - r) * Real.sin (2 * Real.pi * r) := by
  simp [ex3Index]

theorem isAdmissibleRefractiveIndex_ex3Index : IsAdmissibleRefractiveIndex ex3Index := by
  have hpos : ∀ r ∈ Icc (0 : ℝ) 1, 0 < ex3Index r := fun r hr ↦ by
    have hbd : |(1 - r) * Real.sin (2 * Real.pi * r)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hr.2)]
      calc (1 - r) * |Real.sin (2 * Real.pi * r)| ≤ 1 * 1 :=
            mul_le_mul (by linarith [hr.1]) (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    rw [ex3Index_apply]
    linarith [(abs_le.mp hbd).1]
  refine isAdmissibleRefractiveIndex_of_contDiffOn hpos ?_
  have hfun : EqOn ex3Index (fun r ↦ 6 / 5 + (1 - r) * Real.sin (2 * Real.pi * r)) (Icc 0 1) :=
    fun _ _ ↦ rfl
  refine (contDiffOn_const.add ((contDiffOn_const.sub contDiffOn_id).mul ?_)).congr hfun
  exact Real.contDiff_sin.contDiffOn.comp (contDiffOn_const.mul contDiffOn_id)
    fun _ _ ↦ mem_univ _

/-- Exact transformed potential `p_r(r)` matching Example 3 (`exam3`, TeX lines 733–734). -/
theorem liouvillePotentialOfRadius_ex3Index {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    liouvillePotentialOfRadius ex3Index r =
      -(5 * (Real.sin (2 * Real.pi * r) + 2 * Real.pi * (r - 1) * Real.cos (2 * Real.pi * r)) ^ 2 /
          (16 * (6 / 5 - (r - 1) * Real.sin (2 * Real.pi * r)) ^ 3)) -
        Real.pi * (5 * (r - 1) * Real.sin (2 * Real.pi * r) - 6) *
            (Real.pi * (r - 1) * Real.sin (2 * Real.pi * r) - Real.cos (2 * Real.pi * r)) /
          (5 * (6 / 5 - (r - 1) * Real.sin (2 * Real.pi * r)) ^ 3) := by
  let f1 : ℝ → ℝ := fun t ↦
    -(Real.sin (2 * Real.pi * t) + 2 * Real.pi * (t - 1) * Real.cos (2 * Real.pi * t))
  let f2 : ℝ → ℝ := fun t ↦
    4 * Real.pi * (Real.pi * (t - 1) * Real.sin (2 * Real.pi * t) - Real.cos (2 * Real.pi * t))
  have hf_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ex3Index (f1 t) t := fun t _ ↦ by
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * s))
        (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) t :=
      (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t
        (by simpa using (hasDerivAt_id' t).const_mul (2 * Real.pi))
    have hmul := ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).fun_mul hsin
    have hd := (hasDerivAt_const t (6 / 5 : ℝ)).fun_add hmul
    refine (hd.congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ ex3Index_apply s)).congr_deriv ?_
    dsimp only [f1]; ring
  have hf1_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f1 (f2 t) t := fun t _ ↦ by
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * s))
        (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) t :=
      (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t
        (by simpa using (hasDerivAt_id' t).const_mul (2 * Real.pi))
    have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (2 * Real.pi * s))
        (-Real.sin (2 * Real.pi * t) * (2 * Real.pi)) t :=
      (Real.hasDerivAt_cos (2 * Real.pi * t)).comp t
        (by simpa using (hasDerivAt_id' t).const_mul (2 * Real.pi))
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * (s - 1)) (2 * Real.pi) t := by
      have hd := ((hasDerivAt_id' t).fun_sub (hasDerivAt_const t (1 : ℝ))).const_mul (2 * Real.pi)
      refine hd.congr_deriv ?_; ring
    have hd := (hsin.fun_add (hlin.fun_mul hcos)).fun_neg
    refine hd.congr_deriv ?_
    dsimp only [f2]; ring
  rw [liouvillePotentialOfRadius_apply, derivWithin_Icc01_eq hf_d hr,
    secondDerivWithin_Icc01_eq hf_d hf1_d hr, ex3Index_apply]
  have hne : 6 / 5 + (1 - r) * Real.sin (2 * Real.pi * r) ≠ 0 := by
    have hpos := isAdmissibleRefractiveIndex_ex3Index.pos hr
    rw [ex3Index_apply] at hpos
    exact hpos.ne'
  have hne' : 6 / 5 - (r - 1) * Real.sin (2 * Real.pi * r) ≠ 0 := by
    convert hne using 1; ring
  dsimp only [f1, f2]
  rw [show 6 / 5 + (1 - r) * Real.sin (2 * Real.pi * r) =
      6 / 5 - (r - 1) * Real.sin (2 * Real.pi * r) by ring]
  field_simp [hne']
  ring

/-- Rigorous lower bound `1 < δ` for Example 3 (`exam3`), establishing `δ ≠ 1`. -/
theorem liouvilleDelta_ex3Index_gt_one : 1 < liouvilleDelta ex3Index := by
  have hint : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      IntervalIntegrable (fun t ↦ Real.sqrt (ex3Index t)) volume a b := fun a b ha hab hb ↦
    (isAdmissibleRefractiveIndex_ex3Index.continuousOn.sqrt.mono
      (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  have hlow1 : ∀ t ∈ Icc (0 : ℝ) (1 / 2), (27 / 25 : ℝ) ≤ Real.sqrt (ex3Index t) := fun t ht ↦ by
    have hsin : 0 ≤ Real.sin (2 * Real.pi * t) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by positivity) ht.1)
        (by nlinarith [ht.2, Real.pi_pos])
    have hn : (27 / 25 : ℝ) ^ 2 ≤ ex3Index t := by
      rw [ex3Index_apply]
      nlinarith [mul_nonneg (by linarith [ht.2] : 0 ≤ 1 - t) hsin]
    exact Real.le_sqrt_of_sq_le hn
  have hlow2 : ∀ t ∈ Icc (1 / 6 : ℝ) (1 / 3), (13 / 10 : ℝ) ≤ Real.sqrt (ex3Index t) :=
    fun t ht ↦ by
      have harg : 2 * Real.pi * t - Real.pi / 2 ∈ Icc (-(Real.pi / 6)) (Real.pi / 6) :=
        ⟨by nlinarith [ht.1, Real.pi_pos], by nlinarith [ht.2, Real.pi_pos]⟩
      have hsin_eq : Real.sin (2 * Real.pi * t) = Real.cos (|2 * Real.pi * t - Real.pi / 2|) := by
        rw [Real.cos_abs, ← Real.sin_add_pi_div_two]
        ring_nf
      have hcos_ge : Real.cos (Real.pi / 6) ≤ Real.sin (2 * Real.pi * t) := by
        rw [hsin_eq]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨abs_nonneg _, (abs_le.mpr harg).trans (by linarith [Real.pi_pos])⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (abs_le.mpr harg)
      have hsin_ge : (4 / 5 : ℝ) ≤ Real.sin (2 * Real.pi * t) := by
        rw [Real.cos_pi_div_six] at hcos_ge
        have hsqrt3 : (8 / 5 : ℝ) ≤ Real.sqrt 3 := by
          refine Real.le_sqrt_of_sq_le (by norm_num)
        linarith
      have hn : (13 / 10 : ℝ) ^ 2 ≤ ex3Index t := by
        rw [ex3Index_apply]
        have h1t : (2 / 3 : ℝ) ≤ 1 - t := by linarith [ht.2]
        nlinarith
      exact Real.le_sqrt_of_sq_le hn
  have hlow3 : ∀ t ∈ Icc (1 / 2 : ℝ) (3 / 4), (83 / 100 : ℝ) ≤ Real.sqrt (ex3Index t) :=
    fun t ht ↦ by
      have hn : (83 / 100 : ℝ) ^ 2 ≤ ex3Index t := by
        rw [ex3Index_apply]
        have h1t : 0 ≤ 1 - t := by linarith [ht.2]
        have h1t' : 1 - t ≤ 1 / 2 := by linarith [ht.1]
        nlinarith [Real.neg_one_le_sin (2 * Real.pi * t)]
      exact Real.le_sqrt_of_sq_le hn
  have hlow4 : ∀ t ∈ Icc (3 / 4 : ℝ) 1, (97 / 100 : ℝ) ≤ Real.sqrt (ex3Index t) :=
    fun t ht ↦ by
      have hn : (97 / 100 : ℝ) ^ 2 ≤ ex3Index t := by
        rw [ex3Index_apply]
        have h1t : 0 ≤ 1 - t := by linarith [ht.2]
        have h1t' : 1 - t ≤ 1 / 4 := by linarith [ht.1]
        nlinarith [Real.neg_one_le_sin (2 * Real.pi * t)]
      exact Real.le_sqrt_of_sq_le hn
  have hm := fun (a b c : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
      (hbd : ∀ t ∈ Icc a b, c ≤ Real.sqrt (ex3Index t)) ↦ by
    have hi := intervalIntegral.integral_mono_on hab (intervalIntegrable_const) (hint a b ha hab hb)
      hbd
    rwa [intervalIntegral.integral_const, smul_eq_mul] at hi
  have i1 := hm 0 (1 / 6) (27 / 25) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ hlow1 t ⟨ht.1, ht.2.trans (by norm_num)⟩)
  have i2 := hm (1 / 6) (1 / 3) (13 / 10) (by norm_num) (by norm_num) (by norm_num) hlow2
  have i3 := hm (1 / 3) (1 / 2) (27 / 25) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ hlow1 t ⟨(by norm_num : (0 : ℝ) ≤ 1 / 3).trans ht.1, ht.2⟩)
  have i4 := hm (1 / 2) (3 / 4) (83 / 100) (by norm_num) (by norm_num) (by norm_num) hlow3
  have i5 := hm (3 / 4) 1 (97 / 100) (by norm_num) (by norm_num) (by norm_num) hlow4
  have s1 := intervalIntegral.integral_add_adjacent_intervals
    (hint 0 (1 / 6) (by norm_num) (by norm_num) (by norm_num))
    (hint (1 / 6) (1 / 3) (by norm_num) (by norm_num) (by norm_num))
  have s2 := intervalIntegral.integral_add_adjacent_intervals
    (hint 0 (1 / 3) (by norm_num) (by norm_num) (by norm_num))
    (hint (1 / 3) (1 / 2) (by norm_num) (by norm_num) (by norm_num))
  have s3 := intervalIntegral.integral_add_adjacent_intervals
    (hint 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num))
    (hint (1 / 2) (3 / 4) (by norm_num) (by norm_num) (by norm_num))
  have s4 := intervalIntegral.integral_add_adjacent_intervals
    (hint 0 (3 / 4) (by norm_num) (by norm_num) (by norm_num))
    (hint (3 / 4) 1 (by norm_num) (by norm_num) (by norm_num))
  rw [liouvilleDelta_def]
  linarith

/-- Rigorous upper bound `δ < 1.18` for Example 3 (`exam3`) via `√n ≤ (n + c²) / (2 c)`. -/
theorem liouvilleDelta_ex3Index_lt : liouvilleDelta ex3Index < 118 / 100 := by
  let c : ℝ := 116 / 100
  let F : ℝ → ℝ := fun r ↦
    (6 / 5) * r - (1 - r) * (Real.cos (2 * Real.pi * r) / (2 * Real.pi)) -
      Real.sin (2 * Real.pi * r) / (4 * Real.pi ^ 2)
  have hF_d : ∀ r : ℝ, HasDerivAt F (ex3Index r) r := fun r ↦ by
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * s))
        (Real.cos (2 * Real.pi * r) * (2 * Real.pi)) r :=
      (Real.hasDerivAt_sin (2 * Real.pi * r)).comp r
        (by simpa using (hasDerivAt_id' r).const_mul (2 * Real.pi))
    have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (2 * Real.pi * s))
        (-Real.sin (2 * Real.pi * r) * (2 * Real.pi)) r :=
      (Real.hasDerivAt_cos (2 * Real.pi * r)).comp r
        (by simpa using (hasDerivAt_id' r).const_mul (2 * Real.pi))
    have hmul := ((hasDerivAt_const r (1 : ℝ)).fun_sub (hasDerivAt_id' r)).fun_mul
      (hcos.div_const (2 * Real.pi))
    have hd := (((hasDerivAt_id' r).const_mul (6 / 5 : ℝ)).fun_sub hmul).fun_sub
      (hsin.div_const (4 * Real.pi ^ 2))
    refine hd.congr_deriv ?_
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    rw [ex3Index_apply]
    field_simp [hpi]
    ring
  have hint_n : IntervalIntegrable ex3Index volume 0 1 :=
    isAdmissibleRefractiveIndex_ex3Index.continuousOn.intervalIntegrable_of_Icc zero_le_one
  have hint_sqrt : IntervalIntegrable (fun r ↦ Real.sqrt (ex3Index r)) volume 0 1 :=
    isAdmissibleRefractiveIndex_ex3Index.continuousOn.sqrt.intervalIntegrable_of_Icc zero_le_one
  have hmono : ∫ r in (0 : ℝ)..1, Real.sqrt (ex3Index r) ≤
      ∫ r in (0 : ℝ)..1, (ex3Index r + c ^ 2) / (2 * c) :=
    intervalIntegral.integral_mono_on zero_le_one hint_sqrt
      ((hint_n.add intervalIntegrable_const).div_const _) fun r hr ↦ by
        have hsq : 0 ≤ (Real.sqrt (ex3Index r) - c) ^ 2 := sq_nonneg _
        have hs : Real.sqrt (ex3Index r) ^ 2 = ex3Index r :=
          Real.sq_sqrt (isAdmissibleRefractiveIndex_ex3Index.pos hr).le
        exact (le_div_iff₀ (by dsimp only [c]; positivity)).mpr (by nlinarith)
  have hint_rhs : ∫ r in (0 : ℝ)..1, (ex3Index r + c ^ 2) / (2 * c) =
      ((6 / 5 + 1 / (2 * Real.pi)) + c ^ 2) / (2 * c) := by
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_add hint_n intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hF_d r) hint_n]
    dsimp only [F]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    simp only [sub_self, zero_mul, zero_div, sub_zero, Real.sin_zero, Real.cos_zero, mul_zero,
      mul_one, show 2 * Real.pi * 1 = 2 * Real.pi by ring, Real.sin_two_pi]
    field_simp [hpi]
    ring
  rw [liouvilleDelta_def]
  have hlt : ((6 / 5 + 1 / (2 * Real.pi)) + c ^ 2) / (2 * c) < 118 / 100 := by
    have hpi : 1 / (2 * Real.pi) < 1 / 6 :=
      one_div_lt_one_div_of_lt (by norm_num) (by linarith [Real.pi_gt_three])
    dsimp only [c]
    rw [div_lt_iff₀ (by norm_num)]
    linarith
  exact hmono.trans_lt (hint_rhs ▸ hlt)

/-! ### Example 4: Boundary-Matched Travel Time `n(r) = (r + 1 / 2)²` (`δ = 1`) -/

/-- Example 4 refractive index `n(r) = (r + 1 / 2)²` (`δ = 1`). -/
noncomputable def ex4Index (r : ℝ) : ℝ :=
  affineSqIndex 1 (1 / 2) r

theorem ex4Index_apply (r : ℝ) : ex4Index r = affineSqIndex 1 (1 / 2) r := by
  simp [ex4Index]

theorem isAdmissibleRefractiveIndex_ex4Index : IsAdmissibleRefractiveIndex ex4Index := by
  have heq : ex4Index = affineSqIndex 1 (1 / 2) := funext ex4Index_apply
  rw [heq]
  exact isAdmissibleRefractiveIndex_affineSqIndex (by norm_num) (by norm_num)

/-- Exact travel time `δ = 1` for Example 4 (`ExampleDelta1`), outside `aformula`/`aformula2`. -/
theorem liouvilleDelta_ex4Index : liouvilleDelta ex4Index = 1 := by
  have heq : ex4Index = affineSqIndex 1 (1 / 2) := funext ex4Index_apply
  rw [heq, liouvilleDelta_affineSqIndex (by norm_num) (by norm_num)]
  norm_num

/-- Exact transformed potential `p_r(r) = -12 / (1 + 2 r)⁴` for Example 4 (`ExampleDelta1`). -/
theorem liouvillePotentialOfRadius_ex4Index {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    liouvillePotentialOfRadius ex4Index r = -12 / (1 + 2 * r) ^ 4 := by
  have heq : ex4Index = affineSqIndex 1 (1 / 2) := funext ex4Index_apply
  have hlin : (1 : ℝ) * r + 1 / 2 ≠ 0 := by linarith [hr.1]
  rw [heq, liouvillePotentialOfRadius_affineSqIndex hr hlin]
  field_simp [hlin]
  ring

/-- Exact inverse coordinate `r(ζ) = √(9 / 4 - 2 ζ) - 1 / 2` on `[0, 1]` for Example 4. -/
theorem liouvilleRadius_ex4Index {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) :
    liouvilleRadius ex4Index ζ = Real.sqrt (9 / 4 - 2 * ζ) - 1 / 2 := by
  let r' : ℝ := Real.sqrt (9 / 4 - 2 * ζ) - 1 / 2
  have hpos_arg : 1 / 4 ≤ 9 / 4 - 2 * ζ := by linarith [hζ.2]
  have hr' : r' ∈ Icc (0 : ℝ) 1 := by
    have hge : 1 / 2 ≤ Real.sqrt (9 / 4 - 2 * ζ) := Real.le_sqrt_of_sq_le (by linarith)
    have hle : Real.sqrt (9 / 4 - 2 * ζ) ≤ 3 / 2 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [hζ.1]⟩
    dsimp only [r']
    exact ⟨by linarith, by linarith⟩
  have hzeta : liouvilleZeta ex4Index r' = ζ := by
    have hcongr : EqOn (fun t ↦ Real.sqrt (ex4Index t)) (fun t ↦ t + 1 / 2) (uIcc r' 1) :=
      fun t ht ↦ by
        rw [uIcc_of_le hr'.2] at ht
        simp only [ex4Index_apply, affineSqIndex_apply, one_mul]
        exact Real.sqrt_sq (by linarith [ht.1, hr'.1])
    rw [liouvilleZeta_def, intervalIntegral.integral_congr hcongr]
    let F : ℝ → ℝ := fun t ↦ (t + 1 / 2) ^ 2 / 2
    have hF_d : ∀ t : ℝ, HasDerivAt F (t + 1 / 2) t := fun t ↦ by
      have hd :=
        (((hasDerivAt_id' t).fun_add (hasDerivAt_const t (1 / 2 : ℝ))).fun_pow 2).div_const 2
      refine hd.congr_deriv ?_; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF_d t)
      ((continuous_id.add continuous_const).intervalIntegrable _ _)]
    dsimp only [F, r']
    rw [sub_add_cancel, Real.sq_sqrt (by linarith)]
    ring
  calc liouvilleRadius ex4Index ζ
      = liouvilleRadius ex4Index (liouvilleZeta ex4Index r') := by rw [hzeta]
    _ = r' := liouvilleRadius_leftInv isAdmissibleRefractiveIndex_ex4Index hr'

/-- Exact transformed potential `p(ζ) = -3 / (4 (9 / 4 - 2 ζ)²)` on `[0, 1]` for Example 4. -/
theorem liouvillePotential_ex4Index {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) :
    liouvillePotential ex4Index ζ = -3 / (4 * (9 / 4 - 2 * ζ) ^ 2) := by
  have hr := liouvilleRadius_mem_Icc isAdmissibleRefractiveIndex_ex4Index
    (liouvilleDelta_ex4Index ▸ hζ)
  rw [liouvillePotential_apply, liouvillePotentialOfRadius_ex4Index hr, liouvilleRadius_ex4Index hζ]
  have hsq : (1 + 2 * (Real.sqrt (9 / 4 - 2 * ζ) - 1 / 2)) ^ 4 = (9 / 4 - 2 * ζ) ^ 2 * 16 := by
    rw [show 1 + 2 * (Real.sqrt (9 / 4 - 2 * ζ) - 1 / 2) = 2 * Real.sqrt (9 / 4 - 2 * ζ) by ring,
      mul_pow, show Real.sqrt (9 / 4 - 2 * ζ) ^ 4 = (Real.sqrt (9 / 4 - 2 * ζ) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (by linarith [hζ.2])]
    ring
  have hnz : 9 / 4 - 2 * ζ ≠ 0 := by linarith [hζ.2]
  rw [hsq]
  field_simp [hnz]
  ring

end

end Papers.arxiv_2507_16554
