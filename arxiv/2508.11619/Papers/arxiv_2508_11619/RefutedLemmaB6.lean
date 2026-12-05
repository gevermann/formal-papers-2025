module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialing Han, Yu-Ning Li, "Approximate
   Factor Model with S-vine Copula Structure", arXiv:2508.11619 (v1),
   https://arxiv.org/abs/2508.11619v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_11619.UniformConsistency
public import Papers.arxiv_2508_11619.NonVacuityHelpers
public import Papers.arxiv_2508_11619.NonVacuityProcess

import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Affine
import Mathlib.Probability.CDF
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Probability.Independence.InfinitePi

/-!
# Refutation of Literal `Lemma B.6(i)` First Display (`arxiv-2508.11619`)

Constructs a `K = 7` uniform-sphere ($S^6 \subset \mathbb{R}^7$) factor model with Rademacher
errors satisfying `Assumption1`, `Assumption2`, `Assumption3`, distinct eigenvalues,
`sphericalRotMatrix 7 thetaStar.1 = 1`, and $T^{4/\delta_\varepsilon+1} \ll N \ll \exp(T^{1/5})$,
with $C^1$ projection density $g(x) = \frac{15}{16}(1 - x^2)^2 \mathbf{1}_{|x| \le 1}$. Because
`ThetaH` surjects onto $S^6$, both unrotated and rotated suprema in `Lemma B.6(i)` eq. `(1)`
(`MainScript-July.tex` L1638–1642) are identically $+\infty$, refuting $o_P(1)$ without uniform
log-density equicontinuity (`hEqui`). Uses only standard Lean axioms.
-/

public section
noncomputable section
open scoped BigOperators Topology Matrix Interval ENNReal RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory
namespace Papers.arxiv_2508_11619

/-! ### 1. Spherical Unit-Vector Norm Identity, Surjectivity, and Orthogonal Directions -/
private lemma sphericalUnitVec_succ_zero (n : ℕ) (θ : Fin (n + 1) → ℝ) :
    sphericalUnitVec (n + 2) θ 0 = Real.sin (θ 0) := by
  rw [sphericalUnitVec_def]; simp only [Fin.val_zero, show 0 < n + 2 - 1 by omega, ↓reduceDIte]
  rw [Finset.prod_eq_one fun s _ ↦ (Nat.not_lt_zero s.1 s.2).elim, one_mul]; rfl
private lemma sphericalUnitVec_succ_succ (n : ℕ) (θ : Fin (n + 1) → ℝ) (r : Fin (n + 1)) :
    sphericalUnitVec (n + 2) θ r.succ =
      Real.cos (θ 0) * sphericalUnitVec (n + 1) (fun s : Fin n ↦ θ s.succ) r := by
  rw [sphericalUnitVec_def, sphericalUnitVec_def]; by_cases hr : r.1 < n
  · have hr1 : r.succ.1 < n + 2 - 1 := by simp [hr]
    have hr2 : r.1 < n + 1 - 1 := by omega
    simp only [hr1, hr2, ↓reduceDIte]
    have hp : (∏ s : Fin r.succ.1, Real.cos (θ ⟨s.1, lt_trans s.2 hr1⟩)) =
        Real.cos (θ 0) * ∏ s : Fin r.1, Real.cos (θ (⟨s.1, lt_trans s.2 hr2⟩ : Fin n).succ) :=
      Fin.prod_univ_succ (fun s : Fin (r.1 + 1) ↦ Real.cos (θ ⟨s.1, lt_trans s.2 hr1⟩))
    rw [hp, mul_assoc]; rfl
  · simp only [show ¬ r.succ.1 < n + 2 - 1 by simp; omega, show ¬ r.1 < n + 1 - 1 by omega,
      ↓reduceDIte]; exact Fin.prod_univ_succ (fun s : Fin (n + 1) ↦ Real.cos (θ s))
private lemma vecSqNorm_sphericalUnitVec :
    ∀ (n : ℕ) (θ : Fin n → ℝ), vecSqNorm (sphericalUnitVec (n + 1) θ) = 1
  | 0, θ => by rw [vecSqNorm_apply, Fin.sum_univ_one, sphericalUnitVec_def]; simp
  | n + 1, θ => by
    rw [vecSqNorm_apply, Fin.sum_univ_succ, sphericalUnitVec_succ_zero]
    have hsum : ∑ i : Fin (n + 1), (sphericalUnitVec (n + 2) θ i.succ) ^ 2 =
        (Real.cos (θ 0)) ^ 2 * vecSqNorm (sphericalUnitVec (n + 1) (fun s : Fin n ↦ θ s.succ)) := by
      rw [vecSqNorm_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [sphericalUnitVec_succ_succ, mul_pow]
    rw [hsum, vecSqNorm_sphericalUnitVec n _, mul_one, Real.sin_sq_add_cos_sq]
private lemma exists_sphericalUnitVec_eq :
    ∀ (n : ℕ) (w : Fin (n + 2) → ℝ), vecSqNorm w = 1 →
      ∃ θ : Fin (n + 1) → ℝ,
        (∀ s : Fin (n + 1), θ s ∈ Set.Icc (-Real.pi) Real.pi) ∧ sphericalUnitVec (n + 2) θ = w
  | 0, w, hw => by
    rw [vecSqNorm_apply, Fin.sum_univ_two] at hw; let z : ℂ := ⟨w 1, w 0⟩
    have hzn : ‖z‖ = 1 := by
      have : ‖z‖ ^ 2 = 1 := by rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [z]; linarith
      nlinarith [norm_nonneg z]
    refine ⟨fun _ ↦ z.arg, fun _ ↦ ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩,
      funext (Fin.cases (by rw [sphericalUnitVec_succ_zero, Complex.sin_arg, hzn, div_one])
        fun r' ↦ by obtain rfl : r' = 0 := Subsingleton.elim r' 0
                    rw [sphericalUnitVec_succ_succ, sphericalUnitVec_def]
                    simp [Complex.cos_arg (fun h ↦ by simp [h] at hzn : z ≠ 0), hzn, z])⟩
  | n + 1, w, hw => by
    rw [vecSqNorm_apply, Fin.sum_univ_succ] at hw
    let tail : Fin (n + 2) → ℝ := fun r ↦ w r.succ; let R : ℝ := Real.sqrt (vecSqNorm tail)
    have htnn : 0 ≤ vecSqNorm tail := by
      rw [vecSqNorm_apply]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hR2 : (w 0) ^ 2 + R ^ 2 = 1 := by
      dsimp [R, tail]; rw [Real.sq_sqrt htnn, vecSqNorm_apply]; exact hw
    have hw0 : |w 0| ≤ 1 := (sq_le_one_iff_abs_le_one _).mp (by nlinarith [sq_nonneg R])
    let φ : ℝ := Real.arcsin (w 0)
    have hφ : φ ∈ Set.Icc (-Real.pi) Real.pi :=
      ⟨by linarith [Real.neg_pi_div_two_le_arcsin (w 0), Real.pi_pos],
       by linarith [Real.arcsin_le_pi_div_two (w 0), Real.pi_pos]⟩
    have hsin : Real.sin φ = w 0 := Real.sin_arcsin (abs_le.mp hw0).1 (abs_le.mp hw0).2
    have hcos : Real.cos φ = R := by
      rw [Real.cos_arcsin, show 1 - (w 0) ^ 2 = vecSqNorm tail by
        rw [vecSqNorm_apply]; dsimp [tail]; linarith]
    let u : Fin (n + 2) → ℝ :=
      if R = 0 then Pi.single (M := fun _ : Fin (n + 2) ↦ ℝ) 0 1 else fun r ↦ R⁻¹ * tail r
    have hu : vecSqNorm u = 1 := by
      dsimp only [u]; split_ifs with hR0
      · rw [vecSqNorm_apply, Finset.sum_eq_single (0 : Fin (n + 2))
          (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk]) (by simp)]; simp
      · rw [vecSqNorm_apply]; simp_rw [mul_pow, ← Finset.mul_sum, ← vecSqNorm_apply]
        rw [← Real.sq_sqrt htnn, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hR0)]
    obtain ⟨θ', hθ'm, hθ'e⟩ := exists_sphericalUnitVec_eq n u hu
    refine ⟨Fin.cons φ θ', fun s ↦ Fin.cases (by simpa using hφ) (fun s' ↦ by
      simpa using hθ'm s') s,
      funext (Fin.cases (by rw [sphericalUnitVec_succ_zero, Fin.cons_zero, hsin]) fun r' ↦ ?_)⟩
    rw [sphericalUnitVec_succ_succ, Fin.cons_zero, hcos]; simp_rw [Fin.cons_succ]; rw [hθ'e]
    dsimp only [u]; split_ifs with hR0
    · rw [hR0, zero_mul]
      have hs0 : vecSqNorm tail = 0 := by rw [← Real.sq_sqrt htnn]; dsimp [R] at hR0; rw [hR0]; simp
      have hle := Finset.single_le_sum (f := fun i : Fin (n + 2) ↦ (tail i) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r')
      exact (sq_eq_zero_iff.mp (le_antisymm (by rwa [← vecSqNorm_apply, hs0] at hle)
        (sq_nonneg _))).symm
    · rw [← mul_assoc, mul_inv_cancel₀ hR0, one_mul]
private lemma exists_orth_unit_vec7 (u : Fin 7 → ℝ) :
    ∃ v : Fin 7 → ℝ, vecSqNorm v = 1 ∧ ∑ k : Fin 7, v k * u k = 0 := by
  by_cases h01 : u 0 = 0 ∧ u 1 = 0
  · exact ⟨Pi.single (M := fun _ : Fin 7 ↦ ℝ) 0 1,
      by rw [vecSqNorm_apply, Fin.sum_univ_seven]; simp, by rw [Fin.sum_univ_seven]; simp [h01.1]⟩
  · let v₀ : Fin 7 → ℝ := fun k ↦ if k = 0 then -u 1 else if k = 1 then u 0 else 0
    have hsq : vecSqNorm v₀ = (u 0) ^ 2 + (u 1) ^ 2 := by
      rw [vecSqNorm_apply, Fin.sum_univ_seven]; simp [v₀]; ring
    have hp : 0 < vecSqNorm v₀ := by
      rw [hsq]; by_contra hle; push Not at hle
      exact h01 ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]),
        sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)])⟩
    refine ⟨fun k ↦ (Real.sqrt (vecSqNorm v₀))⁻¹ * v₀ k, ?_, ?_⟩
    · rw [vecSqNorm_apply]; simp_rw [mul_pow, ← Finset.mul_sum, ← vecSqNorm_apply]
      rw [inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
    · simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [show ∑ k : Fin 7, v₀ k * u k = 0 by rw [Fin.sum_univ_seven]; simp [v₀]; ring, mul_zero]
/-! ### 2. `K = 7` Uniform-Sphere Factor Model and Projection Density -/
private abbrev E7 : Type := EuclideanSpace ℝ (Fin 7)
private abbrev omegaSphere7 : Type := ℤ → (Metric.sphere (0 : E7) 1 × (ℕ → Bool))
private def sphereMeasure7 : Measure (Metric.sphere (0 : E7) 1) :=
  TauCeti.Probability.uniformSphereMeasure E7
private def muSphere7 : Measure omegaSphere7 := omegaProdMeasure sphereMeasure7
private lemma isProb_sphere7 : IsProbabilityMeasure sphereMeasure7 := by
  dsimp [sphereMeasure7]; infer_instance
private lemma isProb_mu7 : IsProbabilityMeasure muSphere7 := by
  have := isProb_sphere7; exact isProbabilityMeasure_omegaProdMeasure _
private def M7 : ApproxFactorProcess omegaSphere7 7 where
  F t ω k := ((ω t).1 : E7) k
  loadings i k := if i % 7 = k.1 then Real.sqrt (7 * (7 - (k.1 : ℝ))) else 0
  eps t i ω := boolRad ((ω t).2 i)
private def SigmaL7 : Matrix (Fin 7) (Fin 7) ℝ := Matrix.diagonal fun k : Fin 7 ↦ 7 - (k.1 : ℝ)
private def SigmaF7 : Matrix (Fin 7) (Fin 7) ℝ := (1 / 7 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℝ)
private def v07 : Fin 7 → ℝ := fun k ↦ (7 - (k.1 : ℝ)) / 7
private def gSphere7 (_ : Fin 7 → ℝ) (x : ℝ) : ℝ :=
  if |x| ≤ 1 then (15 / 16 : ℝ) * (1 - x ^ 2) ^ 2 else 0
private lemma gSphere7_bounds (h : Fin 7 → ℝ) (x : ℝ) :
    0 ≤ gSphere7 h x ∧ gSphere7 h x ≤ 15 / 16 ∧ (1 < |x| → gSphere7 h x = 0) := by
  dsimp [gSphere7]; split_ifs with hx
  · exact ⟨by positivity, by nlinarith [pow_le_one₀ (sub_nonneg.mpr
      ((sq_le_one_iff_abs_le_one x).mpr hx)) (sub_le_self 1 (sq_nonneg x)) (n := 2)],
      fun hgt ↦ (not_le_of_gt hgt hx).elim⟩
  · exact ⟨le_rfl, by norm_num, fun _ ↦ rfl⟩
private lemma gSphere7_contDiff_and_deriv (h : Fin 7 → ℝ) :
    ContDiff ℝ 1 (gSphere7 h) ∧ ∀ x : ℝ, |deriv (gSphere7 h) x| ≤ 15 / 4 := by
  let P : ℝ → ℝ := fun t ↦ (15 / 16 : ℝ) * (1 - t ^ 2) ^ 2
  let Q : ℝ → ℝ := fun t ↦ -(15 / 4 : ℝ) * t * (1 - t ^ 2)
  have hPQ (t : ℝ) : HasDerivAt P (Q t) t :=
    ((((hasDerivAt_id' t).fun_pow 2 |>.const_sub 1).fun_pow 2).const_mul (15 / 16 : ℝ)).congr_deriv
      (by simp [Q]; ring)
  have hd_nn {x : ℝ} (hx0 : 0 ≤ x) : HasDerivAt (gSphere7 h) (if |x| ≤ 1 then Q x else 0) x := by
    rcases lt_trichotomy |x| 1 with hx | hx | hx
    · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hx.le).elim]
      exact (hPQ x).congr_of_eventuallyEq <| Filter.Eventually.mono
        ((isOpen_lt continuous_abs continuous_const).mem_nhds hx)
        fun _ ht ↦ ite_eq_left_iff.mpr fun hn ↦ (hn ht.le).elim
    · rw [abs_of_nonneg hx0] at hx; subst hx; have hQ1 : Q 1 = 0 := by norm_num [Q]
      rw [ite_eq_left_iff.mpr fun hn ↦ (hn (by norm_num)).elim, hQ1]
      refine hasDerivAt_iff_tendsto_slope_left_right.mpr ⟨?_, ?_⟩
      · have hs := (hPQ 1).tendsto_slope; rw [hQ1] at hs
        exact (hs.mono_left (nhdsLT_le_nhdsNE 1)).congr'
          (Filter.Eventually.mono (Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)) fun _ ht ↦ by
            simp [slope, gSphere7, P, abs_le.mpr ⟨ht.1.le, ht.2.le⟩])
      · exact tendsto_const_nhds.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun t ht ↦ by
          have hn : ¬ |t| ≤ 1 := fun hle ↦ by linarith [(abs_le.mp hle).2, Set.mem_Ioi.mp ht]
          simp [slope, gSphere7, hn])
    · rw [ite_eq_right_iff.mpr fun hle ↦ (not_le_of_gt hx hle).elim]
      exact (hasDerivAt_const x 0).congr_of_eventuallyEq <| Filter.Eventually.mono
        ((isOpen_lt continuous_const continuous_abs).mem_nhds hx)
        fun _ ht ↦ ite_eq_right_iff.mpr fun hle ↦ (not_le_of_gt ht hle).elim
  have hd (x : ℝ) : HasDerivAt (gSphere7 h) (if |x| ≤ 1 then Q x else 0) x := by
    rcases le_total 0 x with hx | hx; · exact hd_nn hx
    have hc := (hd_nn (neg_nonneg.mpr hx)).comp x (hasDerivAt_neg x)
    have hev : gSphere7 h ∘ Neg.neg = gSphere7 h := funext fun t ↦ by simp [gSphere7]
    rw [hev] at hc; exact hc.congr_deriv (by simp only [abs_neg, Q]; split_ifs <;> ring)
  have hderiv : deriv (gSphere7 h) = fun x ↦ if |x| ≤ 1 then Q x else 0 :=
    funext fun x ↦ (hd x).deriv
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hd x).differentiableAt, ?_⟩, fun x ↦ ?_⟩
  · rw [hderiv]; refine Continuous.if_le (by dsimp [Q]; fun_prop) continuous_const continuous_abs
      continuous_const fun x hx ↦ ?_
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hx with rfl | rfl <;> norm_num [Q]
  · rw [hderiv]; dsimp only [Q]; split_ifs with hx
    · have h0 : 0 ≤ 1 - x ^ 2 := sub_nonneg.mpr ((sq_le_one_iff_abs_le_one x).mpr hx)
      rw [abs_mul, abs_mul, abs_of_nonneg h0, show |-(15 / 4 : ℝ)| = 15 / 4 by norm_num]
      nlinarith [abs_nonneg x, sub_le_self (1 : ℝ) (sq_nonneg x)]
    · norm_num
private lemma M7_hasLaw_sphere (t : ℤ) :
    HasLaw (fun ω : omegaSphere7 ↦ (ω t).1) sphereMeasure7 muSphere7 := by
  have := isProb_sphere7; have := isProbabilityMeasure_nuBoolSeq
  refine ⟨(measurable_fst.comp (measurable_pi_apply t)).aemeasurable, ?_⟩
  dsimp only [muSphere7]; rw [omegaProdMeasure_def]
  change (Measure.infinitePi (fun _ : ℤ ↦ sphereMeasure7.prod nuBoolSeq)).map
    (Prod.fst ∘ fun ω ↦ ω t) = sphereMeasure7
  rw [← Measure.map_map measurable_fst (measurable_pi_apply t), Measure.infinitePi_map_eval]; simp
private lemma M7_F_meas (t : ℤ) : Measurable (M7.F t) :=
  measurable_pi_iff.mpr fun k ↦ ((EuclideanSpace.proj k).continuous.measurable.comp
    continuous_subtype_val.measurable).comp (measurable_fst.comp (measurable_pi_apply t))
private lemma M7_proj_map (h : Fin 7 → ℝ) (hh : vecNorm h = 1) :
    muSphere7.map (fun ω ↦ ∑ k : Fin 7, h k * M7.F 1 ω k) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (gSphere7 h x)) := by
  let v : E7 := WithLp.toLp 2 h
  have hcomp : (fun ω : omegaSphere7 ↦ ∑ k : Fin 7, h k * M7.F 1 ω k) =
      (fun u : Metric.sphere (0 : E7) 1 ↦ ⟪v, (u : E7)⟫) ∘ (fun ω ↦ (ω 1).1) := funext fun ω ↦ by
    rw [Function.comp_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [v, M7, mul_comm]
  have hfin : Module.finrank ℝ E7 = 7 := by simp [E7]
  have hbeta : beta (3 : ℝ) 3 = 1 / 30 := by
    rw [beta, show (3 : ℝ) + 3 = ((5 : ℕ) : ℝ) + 1 by norm_num,
      show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial,
      Real.Gamma_nat_eq_factorial]; norm_num [Nat.factorial]
  have hfu : Measurable (fun ω : omegaSphere7 ↦ (ω 1).1) :=
    measurable_fst.comp (measurable_pi_apply 1)
  rw [hcomp, ← Measure.map_map (continuous_const.inner continuous_subtype_val).measurable hfu,
    (M7_hasLaw_sphere 1).map_eq]; dsimp only [sphereMeasure7]
  rw [TauCeti.Probability.map_inner_uniformSphereMeasure (by rw [hfin]; norm_num) v, hfin,
    show ‖v‖ = 1 by rw [← vecNorm_eq_euclideanNorm h]; exact hh,
    show (((7 : ℕ) : ℝ) - 1) / 2 = 3 by norm_num]
  simp_rw [one_mul]; rw [TauCeti.Probability.betaMeasure_eq_withDensity_ofReal,
    TauCeti.Probability.map_affine_withDensity_volume _ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1; ext x; rw [TauCeti.Probability.affineDensity_apply,
    show |(2 : ℝ)|⁻¹ = 1 / 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 1; dsimp [betaPDFReal, gSphere7]; rw [hbeta]; by_cases hx : |x| < 1
  · have hx1 : 0 < (x - -1) / 2 ∧ (x - -1) / 2 < 1 :=
      ⟨by linarith [(abs_lt.mp hx).1], by linarith [(abs_lt.mp hx).2]⟩
    rw [ite_eq_left_iff.mpr fun hn ↦ (hn hx1).elim, ite_eq_left_iff.mpr fun hn ↦ (hn hx.le).elim,
      show (1 : ℝ) / (1 / 30) = 30 by norm_num, show (3 : ℝ) - 1 = (2 : ℕ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast]; ring
  · have hnot : ¬ (0 < (x - -1) / 2 ∧ (x - -1) / 2 < 1) := fun ⟨h1, h2⟩ ↦
      hx (abs_lt.mpr ⟨by linarith, by linarith⟩)
    rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, mul_zero]; split_ifs with hle
    · rw [show x ^ 2 = 1 by rw [← sq_abs, le_antisymm hle (not_lt.mp hx)]; norm_num]; ring
    · rfl
/-! ### 3. Verification of `Assumption1` and Spectral / Rotation Identities for `M7` -/
private lemma M7_covSqrt :
    Matrix.covSqrt SigmaL7 = Matrix.diagonal (fun k : Fin 7 ↦ Real.sqrt (7 - (k.1 : ℝ))) := by
  have hk (k : Fin 7) : (0 : ℝ) < 7 - (k.1 : ℝ) := by
    have : (k.1 : ℝ) < 7 := Nat.cast_lt.mpr k.2; linarith
  refine (((Matrix.posDef_diagonal_iff.mpr hk).posSemidef.eq_covSqrt_iff
    (Matrix.posDef_diagonal_iff.mpr fun k ↦ Real.sqrt_pos.mpr (hk k)).posSemidef).mpr ?_).symm
  ext i j; rw [Matrix.diagonal_mul_diagonal]; by_cases hij : i = j
  · subst hij; simp only [Matrix.diagonal_apply_eq]; exact Real.mul_self_sqrt (hk i).le
  · simp [hij]
private lemma M7_popGramMat : popGramMat SigmaL7 SigmaF7 = limitEigMat v07 := by
  rw [popGramMat_def, M7_covSqrt, limitEigMat_def, SigmaF7, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j
  · subst hij; have hi : (0 : ℝ) ≤ 7 - (i.1 : ℝ) := by
      have : (i.1 : ℝ) < 7 := Nat.cast_lt.mpr i.2; linarith
    simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul, Real.mul_self_sqrt hi, v07]
    ring
  · simp [hij]
private lemma M7_rotMatrix0 :
    rotMatrix0 SigmaL7 v07 1 = Real.sqrt 7 • (1 : Matrix (Fin 7) (Fin 7) ℝ) := by
  rw [rotMatrix0_def, M7_covSqrt, Matrix.transpose_one, Matrix.mul_one,
    Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
  · subst hij; have hi : (0 : ℝ) < 7 - (i.1 : ℝ) := by
      have : (i.1 : ℝ) < 7 := Nat.cast_lt.mpr i.2; linarith
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, v07]; rw [Real.sqrt_div hi.le, inv_div, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hi).ne']
  · simp [hij]
open scoped Matrix.Norms.Frobenius in
private lemma M7_lam_rate :
    ∃ lamConst : ℝ, 0 ≤ lamConst ∧ ∀ N : ℕ, 1 ≤ N →
      Matrix.spectralNorm (sampleLoadingsCov M7.loadings N - SigmaL7) ≤
        lamConst * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hmod (N : ℕ) (k : Fin 7) : (∑ i : Fin N, if i.1 % 7 = k.1 then (1 : ℝ) else 0) =
      ((N / 7 : ℕ) : ℝ) + if k.1 < N % 7 then 1 else 0 := by
    induction N with | zero => simp | succ r ihr =>
    rw [Fin.sum_univ_castSucc, Fin.val_last]; simp_rw [Fin.val_castSucc]; rw [ihr]
    have hn : (r + 1) / 7 + (if k.1 < (r + 1) % 7 then 1 else 0) =
        r / 7 + (if k.1 < r % 7 then 1 else 0) + if r % 7 = k.1 then 1 else 0 := by
      split_ifs <;> omega
    have hr : (((r + 1) / 7 : ℕ) : ℝ) + (if k.1 < (r + 1) % 7 then (1 : ℝ) else 0) =
        ((r / 7 : ℕ) : ℝ) + (if k.1 < r % 7 then 1 else 0) + if r % 7 = k.1 then 1 else 0 := by
      split_ifs at hn ⊢ <;> exact_mod_cast hn
    linarith
  refine ⟨343, by norm_num, fun N hN ↦ ?_⟩
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let c : Fin 7 → ℝ := fun k ↦ ((N / 7 : ℕ) : ℝ) + if k.1 < N % 7 then 1 else 0
  let d : Fin 7 → ℝ := fun k ↦ (N : ℝ)⁻¹ * (c k * (7 * (7 - (k.1 : ℝ)))) - (7 - (k.1 : ℝ))
  have hdiff : sampleLoadingsCov M7.loadings N - SigmaL7 = Matrix.diagonal d := by
    rw [sampleLoadingsCov_def]; ext j k
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, outerProd_apply, M7]
    by_cases hjk : j = k
    · subst hjk
      have hj : 0 ≤ 7 * (7 - (j.1 : ℝ)) := by have : (j.1 : ℝ) < 7 := Nat.cast_lt.mpr j.2; linarith
      have ht (i : Fin N) : (if i.1 % 7 = j.1 then Real.sqrt (7 * (7 - (j.1 : ℝ))) else 0) ^ 2 =
          (if i.1 % 7 = j.1 then (1 : ℝ) else 0) * (7 * (7 - (j.1 : ℝ))) := by
        split_ifs
        · rw [one_mul, Real.sq_sqrt hj]
        · ring
      simp_rw [← sq, ht, ← Finset.sum_mul, hmod, smul_eq_mul, SigmaL7, Matrix.diagonal_apply_eq,
        d, c]
    · simp only [SigmaL7, Matrix.diagonal_apply_ne _ hjk, sub_zero]
      rw [Finset.sum_eq_zero fun i _ ↦ by
        split_ifs with h1 h2
        · exact absurd (Fin.ext (h1.symm.trans h2)) hjk
        all_goals ring, smul_zero]
  have hd_le (k : Fin 7) : |d k| ≤ 49 / (N : ℝ) := by
    have h7c : |7 * c k - (N : ℝ)| ≤ 7 := by
      have h1 : 7 * ((N / 7 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.mul_div_le N 7
      have h2 : (N : ℝ) ≤ 7 * ((N / 7 : ℕ) : ℝ) + 6 := by
        exact_mod_cast (by omega : N ≤ 7 * (N / 7) + 6)
      dsimp [c]; split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hk : 0 ≤ 7 - (k.1 : ℝ) := by have : (k.1 : ℝ) < 7 := Nat.cast_lt.mpr k.2; linarith
    rw [show d k = (7 - (k.1 : ℝ)) * ((7 * c k - (N : ℝ)) / (N : ℝ)) by
        dsimp [d]; field_simp [hNr.ne'], abs_mul, abs_of_nonneg hk, abs_div, abs_of_pos hNr]
    exact (mul_le_mul (show 7 - (k.1 : ℝ) ≤ 7 by linarith [Nat.cast_nonneg (α := ℝ) k.1])
      (div_le_div_of_nonneg_right h7c hNr.le) (by positivity) (by norm_num)).trans_eq (by ring)
  rw [hdiff]; have hfrob : Matrix.spectralNorm (Matrix.diagonal d) ≤ 343 * (N : ℝ)⁻¹ := by
    refine (Matrix.spectralNorm_le_frobenius_norm _).trans ?_
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩; simp_rw [Real.rpow_two]
    calc ∑ i : Fin 7, ∑ j : Fin 7, ‖(Matrix.diagonal d) i j‖ ^ 2
        = ∑ i : Fin 7, |d i| ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Matrix.diagonal_apply_ne _ hji.symm])
            (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp [Real.norm_eq_abs]
      _ ≤ ∑ _ : Fin 7, (49 / (N : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ ↦ by gcongr; exact hd_le i
      _ ≤ (343 * (N : ℝ)⁻¹) ^ 2 := by simp [div_eq_mul_inv]; nlinarith [sq_nonneg (N : ℝ)⁻¹]
  exact hfrob.trans (mul_le_mul_of_nonneg_left (by
    rw [← Real.rpow_neg_one (N : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num)) (by norm_num))
private lemma M7_vecSqNorm_F (t : ℤ) (ω : omegaSphere7) : vecSqNorm (M7.F t ω) = 1 := by
  have hn : vecNorm (M7.F t ω) = 1 := by rw [vecNorm_eq_euclideanNorm]; simp [M7]
  have hnn : 0 ≤ vecSqNorm (M7.F t ω) := by
    rw [vecSqNorm_apply]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [vecNorm_apply] at hn; rw [← Real.sq_sqrt hnn, hn]; norm_num
private lemma M7_log_moment (h : Fin 7 → ℝ) (hh : vecNorm h = 1) :
    Integrable (fun ω ↦ |Real.log (gSphere7 h (∑ k : Fin 7, h k * M7.F 1 ω k))| ^ (1 + (1 : ℝ)))
      muSphere7 ∧ ∫ ω, |Real.log (gSphere7 h (∑ k : Fin 7, h k * M7.F 1 ω k))| ^ (1 + (1 : ℝ))
      ∂muSphere7 ≤ 32 :=
  let hm := proj_log_moment_of_density (Finset.measurable_sum _ fun k _ ↦ measurable_const.mul
    ((measurable_pi_apply k).comp (M7_F_meas 1)))
    (gSphere7_contDiff_and_deriv h).1.continuous.measurable (fun x ↦ (gSphere7_bounds h x).1)
    (fun x ↦ (gSphere7_bounds h x).2.1.trans (by norm_num)) (by norm_num : (0 : ℝ) ≤ 1)
    (fun x hx ↦ (gSphere7_bounds h x).2.2 hx) (M7_proj_map h hh)
  ⟨hm.1, hm.2.trans (by norm_num)⟩

private lemma M7_assumption1 : Assumption1 muSphere7 M7 SigmaL7 SigmaF7 gSphere7 4 := by
  have := isProb_mu7; have := isProb_sphere7; have := isProbabilityMeasure_nuBoolSeq
  have hmu : muSphere7 = Measure.infinitePi (fun _ : ℤ ↦ sphereMeasure7.prod nuBoolSeq) :=
    omegaProdMeasure_def sphereMeasure7
  have hstat := stationary_and_betaMixing_of_infinitePi (sphereMeasure7.prod nuBoolSeq)
    (fun (p : Metric.sphere (0 : E7) 1 × (ℕ → Bool)) ↦
      (fun k : Fin 7 ↦ (p.1 : E7) k, fun i : ℕ ↦ boolRad (p.2 i)))
    (Measurable.prodMk (measurable_pi_iff.mpr fun k ↦ ((EuclideanSpace.proj k).continuous.measurable
      |>.comp continuous_subtype_val.measurable).comp measurable_fst)
      (measurable_pi_iff.mpr fun i ↦ measurable_boolRad.comp ((measurable_pi_apply i).comp
        measurable_snd)))
  have hSFdiag : SigmaF7 = Matrix.diagonal (fun _ : Fin 7 ↦ (1 / 7 : ℝ)) := by
    ext j k; by_cases hjk : j = k <;> simp [SigmaF7, hjk]
  have hFexp : (fun ω : omegaSphere7 ↦ Real.exp (1 * vecSqNorm (M7.F 1 ω))) = fun _ ↦ Real.exp 1 :=
    funext fun ω ↦ by rw [M7_vecSqNorm_F, mul_one]
  have heExp (t : ℤ) (i : ℕ) : (fun ω : omegaSphere7 ↦ Real.exp (1 * (M7.eps t i ω) ^ 2)) =
      fun _ ↦ Real.exp 1 := funext fun ω ↦ by dsimp [M7]; cases (ω t).2 i <;> simp [boolRad_apply]
  refine
    { F_meas := M7_F_meas, eps_meas := fun t i ↦ measurable_boolRad_coord t i
      stationary := hmu ▸ hstat.1, beta_mixing := hmu ▸ hstat.2
      sigmaL_posDef := Matrix.posDef_diagonal_iff.mpr fun k ↦ by
        have : (k.1 : ℝ) < 7 := Nat.cast_lt.mpr k.2; linarith
      lam_rate := M7_lam_rate, lam_unif_bound := ⟨7, by norm_num, fun i ↦ ?_⟩
      sigmaF_posDef := hSFdiag ▸ Matrix.posDef_diagonal_iff.mpr fun _ ↦ by norm_num
      sigmaF_eq := fun j k ↦ ?_, eps_mean_zero := fun t i ↦ boolRad_mean_zero sphereMeasure7 t i
      eps_F_uncorr := fun t i k ↦
        let hm_k : Measurable (fun u : Metric.sphere (0 : E7) 1 ↦ (u : E7) k) :=
          (EuclideanSpace.proj k).continuous.measurable.comp continuous_subtype_val.measurable
        boolRad_F_uncorr sphereMeasure7 (fun u : Metric.sphere (0 : E7) 1 ↦ (u : E7) k) hm_k
          ((integrable_const (1 : ℝ)).mono' hm_k.aestronglyMeasurable
            (Filter.Eventually.of_forall fun u ↦
              (PiLp.norm_apply_le (u : E7) k).trans_eq (mem_sphere_zero_iff_norm.mp u.2)))
          t i
      subgauss_moments := ⟨1, Real.exp 1, by norm_num, hFexp ▸ integrable_const _,
        fun t i ↦ by rw [heExp]; exact ⟨integrable_const _, by simp⟩⟩
      deltaEps_gt_two := by norm_num
      lam_eps_moment := boolRad_lam_eps_moment sphereMeasure7 M7.loadings (B := 7) (by norm_num)
        fun i k ↦ by
          dsimp [M7]; split_ifs
          · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
            exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Nat.cast_nonneg (α := ℝ) k.1]⟩
          · norm_num
      eps_quad_moment := boolRad_quad_moment sphereMeasure7, pop_eigs_distinct := fun hHerm ↦ ?_
      proj_density_nonneg := fun h _ x ↦ (gSphere7_bounds h x).1, proj_density_eq := M7_proj_map
      proj_supp_bounded := ⟨1, fun h _ ↦ closure_minimal (fun x hx ↦ by
        by_contra hnot; rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
        exact hx ((gSphere7_bounds h x).2.2
          (lt_abs.mpr (hnot.elim (fun hlt ↦ Or.inr (by linarith)) Or.inl)))) isClosed_Icc⟩
      proj_sup_pos := ⟨15 / 16, by norm_num, fun h _ ↦
        ⟨0, subset_closure (by norm_num [gSphere7]), by norm_num [gSphere7]⟩⟩
      proj_deriv_bounded := ⟨15 / 4, fun h _ ↦
        ⟨(gSphere7_contDiff_and_deriv h).1, fun x _ ↦ (gSphere7_contDiff_and_deriv h).2 x⟩⟩
      proj_log_moment := ⟨1, 32, by norm_num, M7_log_moment⟩ }
  · rw [vecNorm_apply, vecSqNorm_apply]; refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    let r : Fin 7 := ⟨i % 7, Nat.mod_lt i (by omega)⟩
    rw [Finset.sum_eq_single r (fun k _ hkr ↦ by
      simp [M7, show i % 7 ≠ k.1 from fun heq ↦ hkr (Fin.ext heq.symm)])
      (fun hr ↦ absurd (Finset.mem_univ r) hr)]
    have hr_nn : 0 ≤ 7 * (7 - (r.1 : ℝ)) := by have : (r.1 : ℝ) < 7 := Nat.cast_lt.mpr r.2; linarith
    simp only [M7, r, ↓reduceIte, Real.sq_sqrt hr_nn]; linarith [Nat.cast_nonneg (α := ℝ) (i % 7)]
  · have hcov := (M7_hasLaw_sphere 1).covariance_inner_uniformSphereMeasure
      (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single k (1 : ℝ))
    have hcoord (l : Fin 7) :
        (fun ω : omegaSphere7 ↦ ⟪EuclideanSpace.single l (1 : ℝ), ((ω 1).1 : E7)⟫) =
          fun ω ↦ M7.F 1 ω l := funext fun ω ↦ by rw [EuclideanSpace.inner_single_left]; simp [M7]
    rw [hcoord j, hcoord k, show Module.finrank ℝ E7 = 7 by simp [E7],
      EuclideanSpace.inner_single_left] at hcov
    rw [hcov]; by_cases hjk : j = k
    · subst hjk; simp [SigmaF7]
    · simp [SigmaF7, hjk]
  · have hnodup_v : (Multiset.map v07 (Finset.univ : Finset (Fin 7)).val).Nodup :=
      Finset.univ.nodup.map fun a b hab ↦
        Fin.ext (Nat.cast_injective (by dsimp [v07] at hab; linarith : (a.1 : ℝ) = (b.1 : ℝ)))
    have hroots := hHerm.roots_charpoly_eq_eigenvalues₀
    have hchar : (popGramMat SigmaL7 SigmaF7).charpoly =
        ∏ i : Fin 7, (Polynomial.X - Polynomial.C (v07 i)) := by
      rw [M7_popGramMat, limitEigMat_def, Matrix.charpoly_diagonal]
    rw [hchar, Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)] at hroots
    have hnodup_e : (Multiset.map hHerm.eigenvalues₀ (Finset.univ : Finset (Fin _)).val).Nodup :=
      (by simpa [Function.comp_def, Polynomial.roots_X_sub_C] using hroots.symm :
        Multiset.map hHerm.eigenvalues₀ Finset.univ.val =
          Multiset.map v07 Finset.univ.val) ▸ hnodup_v
    exact fun a b hab ↦ hHerm.eigenvalues₀_antitone.strictAnti_of_injective (fun x y hxy ↦
      ((Multiset.nodup_map_iff_inj_on Finset.univ.nodup).mp hnodup_e) x (Finset.mem_univ x) y
        (Finset.mem_univ y) hxy) (Fin.mk_lt_mk.mpr hab)
/-! ### 4. Compact `ThetaH7` and `Assumption3` Witness -/
private def ThetaH7 : Set (Fin 7 → Fin 6 → ℝ) :=
  Set.pi Set.univ fun _ : Fin 7 ↦ Set.pi Set.univ fun _ : Fin 6 ↦
    Set.Icc (-2 * Real.pi) (2 * Real.pi)
private def thetaStarH7 (i : Fin 7) (s : Fin 6) : ℝ := if s.1 = i.1 then Real.pi / 2 else 0
private def G7 : (Fin 7 → Fin 6 → ℝ) → Fin 7 → ℝ → ℝ :=
  fun θH j x ↦ projCdf muSphere7 M7 (rotMatrix0 SigmaL7 v07 1)
    (fun r ↦ sphericalRotMatrix 7 θH r j) x
private def thetaDiff7 (θ : (Fin 7 → Fin 6 → ℝ) × ℝ) (j : Fin 43) : ℝ :=
  if h : j.1 < 42 then θ.1 ⟨j.1 / 6, by omega⟩ ⟨j.1 % 6, by omega⟩ -
    thetaStarH7 ⟨j.1 / 6, by omega⟩ ⟨j.1 % 6, by omega⟩ else θ.2
private def phi7 : ((Fin 7 → Fin 6 → ℝ) × ℝ) → ((Fin 7 → Fin 6 → ℝ) → Fin 7 → ℝ → ℝ) →
    (Fin 2 → Fin 7 → ℝ) → Fin 43 → ℝ :=
  fun θ ν _ j ↦ thetaDiff7 θ j + if j.1 = 42 then ν θ.1 0 0 - G7 θ.1 0 0 else 0
private def psi7 : (Fin 7 → Fin 6 → ℝ) → Fin 43 → ℝ := fun _ _ ↦ 0
private lemma sphericalRotMatrix_thetaStarH7 : sphericalRotMatrix 7 thetaStarH7 = 1 := by
  ext r i; rw [sphericalRotMatrix_apply, sphericalUnitVec_def]; by_cases hri : r = i
  · subst hri; rw [Matrix.one_apply_eq]; split_ifs with hr
    · rw [Finset.prod_eq_one fun s _ ↦ by simp [thetaStarH7, ne_of_lt s.2], one_mul]
      simp [thetaStarH7]
    · exact Finset.prod_eq_one fun s _ ↦ by simp [thetaStarH7, show s.1 ≠ r.1 by omega]
  · rw [Matrix.one_apply_ne hri]; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hri) with hlt | hgt
    · simp only [show r.1 < 7 - 1 by omega, ↓reduceDIte, thetaStarH7, ne_of_lt hlt, ↓reduceIte,
        Real.sin_zero, mul_zero]
    · split_ifs with hr
      · exact mul_eq_zero_of_left
          (Finset.prod_eq_zero (Finset.mem_univ (⟨i.1, hgt⟩ : Fin r.1)) (by simp [thetaStarH7])) _
      · exact Finset.prod_eq_zero (Finset.mem_univ (⟨i.1, by omega⟩ : Fin (7 - 1)))
          (by simp [thetaStarH7])
private lemma G7_zero_zero_const (θH : Fin 7 → Fin 6 → ℝ) :
    G7 θH 0 0 =
      (volume.withDensity (fun x ↦ ENNReal.ofReal (gSphere7 (fun _ ↦ 0) x))).real (Set.Iic 0) := by
  let h : Fin 7 → ℝ := fun r ↦ sphericalRotMatrix 7 θH r 0
  have hh : vecNorm h = 1 := by
    rw [vecNorm_apply, show h = sphericalUnitVec 7 (θH 0) from
      funext fun r ↦ sphericalRotMatrix_apply 7 θH r 0,
      vecSqNorm_sphericalUnitVec 6 (θH 0), Real.sqrt_one]
  have h7p : (0 : ℝ) < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  let Z : omegaSphere7 → ℝ := fun ω ↦ ∑ k : Fin 7, h k * M7.F 1 ω k
  have hZ : Measurable Z := Finset.measurable_sum _ fun k _ ↦
    measurable_const.mul ((measurable_pi_apply k).comp (M7_F_meas 1))
  have hset : {ω : omegaSphere7 |
      (∑ k : Fin 7, h k * ∑ l : Fin 7, rotMatrix0 SigmaL7 v07 1 k l * M7.F 1 ω l) ≤ 0} =
      Z ⁻¹' Set.Iic 0 := by
    ext ω; rw [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic]
    have hsum : (∑ k : Fin 7, h k * ∑ l : Fin 7, rotMatrix0 SigmaL7 v07 1 k l * M7.F 1 ω l) =
        Real.sqrt 7 * Z ω := by
      rw [M7_rotMatrix0]
      have hin (k : Fin 7) :
          (∑ l : Fin 7, (Real.sqrt 7 • (1 : Matrix (Fin 7) (Fin 7) ℝ)) k l * M7.F 1 ω l) =
            Real.sqrt 7 * M7.F 1 ω k := by
        rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [hlk.symm])
          (fun hk ↦ absurd (Finset.mem_univ k) hk)]
        simp
      simp_rw [hin, ← mul_assoc, mul_comm (h _) (Real.sqrt 7), mul_assoc, ← Finset.mul_sum]; rfl
    rw [hsum]
    exact ⟨fun hle ↦ not_lt.mp fun hgt ↦ (mul_pos h7p hgt).not_ge hle,
      fun hle ↦ mul_nonpos_of_nonneg_of_nonpos h7p.le hle⟩
  dsimp only [G7]; rw [projCdf_def]
  change muSphere7.real {ω : omegaSphere7 |
      (∑ k : Fin 7, h k * ∑ l : Fin 7, rotMatrix0 SigmaL7 v07 1 k l * M7.F 1 ω l) ≤ 0} = _
  rw [hset, Measure.real_def, Measure.real_def, ← Measure.map_apply hZ measurableSet_Iic,
    M7_proj_map h hh]
  rfl
private lemma M7_assumption3 :
    Assumption3 muSphere7 M7.F (rotMatrix0 SigmaL7 v07 1) ThetaH7 (Set.Icc (-1) 1)
      (thetaStarH7, 0) G7 phi7 psi7 := by
  have := isProb_mu7
  have hscore (θ : (Fin 7 → Fin 6 → ℝ) × ℝ) (j : Fin 43) :
      ∫ ω, (phi7 θ G7 (fun s k ↦ ∑ l : Fin 7, rotMatrix0 SigmaL7 v07 1 k l *
          M7.F ((s.1 : ℤ) + 1) ω l) j + psi7 θ.1 j) ∂muSphere7 = thetaDiff7 θ j := by
    simp [phi7, psi7]
  let c0 : ℝ :=
    (volume.withDensity (fun x ↦ ENNReal.ofReal (gSphere7 (fun _ ↦ 0) x))).real (Set.Iic 0)
  let Lθ : ((Fin 7 → Fin 6 → ℝ) × ℝ) →L[ℝ] (Fin 43 → ℝ) :=
    ContinuousLinearMap.pi fun j : Fin 43 ↦
      if h : j.1 < 42 then
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ)
          ⟨j.1 % 6, by omega⟩).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ Fin 6 → ℝ)
            ⟨j.1 / 6, by omega⟩)).comp
          (ContinuousLinearMap.fst ℝ (Fin 7 → Fin 6 → ℝ) ℝ)
      else ContinuousLinearMap.snd ℝ (Fin 7 → Fin 6 → ℝ) ℝ
  let L42 : ℝ →L[ℝ] (Fin 43 → ℝ) :=
    ContinuousLinearMap.pi fun j : Fin 43 ↦
      if j.1 = 42 then ContinuousLinearMap.id ℝ ℝ else 0
  let fstθ : ((Fin 7 → Fin 6 → ℝ) × ℝ) →L[ℝ] (Fin 7 → Fin 6 → ℝ) :=
    ContinuousLinearMap.fst ℝ (Fin 7 → Fin 6 → ℝ) ℝ
  let Lz : (((Fin 7 → Fin 6 → ℝ) × ℝ) × (Fin 2 → Fin 7 → ℝ)) →L[ℝ] (Fin 43 → ℝ) :=
    Lθ.comp (ContinuousLinearMap.fst ℝ ((Fin 7 → Fin 6 → ℝ) × ℝ) (Fin 2 → Fin 7 → ℝ))
  let cTheta : Fin 43 → ℝ := fun j ↦
    if h : j.1 < 42 then -thetaStarH7 ⟨j.1 / 6, by omega⟩ ⟨j.1 % 6, by omega⟩ else 0
  let cStar : Fin 43 → ℝ := cTheta - L42 c0
  have hLθ (θ : (Fin 7 → Fin 6 → ℝ) × ℝ) (j : Fin 43) :
      Lθ θ j = if h : j.1 < 42 then θ.1 ⟨j.1 / 6, by omega⟩ ⟨j.1 % 6, by omega⟩ else θ.2 := by
    dsimp only [Lθ]; rw [ContinuousLinearMap.pi_apply]
    by_cases h : j.1 < 42
    · simp only [h, ↓reduceDIte, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.coe_fst']
    · simp only [h, ↓reduceDIte, ContinuousLinearMap.coe_snd']
  have hL42 (t : ℝ) (j : Fin 43) : L42 t j = if j.1 = 42 then t else 0 := by
    dsimp only [L42]; rw [ContinuousLinearMap.pi_apply]; split_ifs <;> simp
  have hL42_norm : ‖L42‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound L42 zero_le_one fun t ↦ by
    rw [one_mul]; refine (pi_norm_le_iff_of_nonneg (norm_nonneg t)).mpr fun j ↦ ?_
    rw [hL42 t j]; split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg t
  have hfstθ_norm : ‖fstθ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound fstθ zero_le_one fun p ↦ by
    rw [one_mul, ContinuousLinearMap.coe_fst', Prod.norm_def]; exact le_max_left _ _
  have hphi7_G7 (θ : (Fin 7 → Fin 6 → ℝ) × ℝ) (x : Fin 2 → Fin 7 → ℝ) :
      phi7 θ G7 x = Lθ θ + cTheta := by
    ext j
    simp only [phi7, sub_self, ite_self, add_zero, Pi.add_apply, hLθ]
    dsimp only [thetaDiff7, cTheta]; by_cases h : j.1 < 42
    · simp only [h, ↓reduceDIte]; ring
    · simp only [h, ↓reduceDIte, add_zero]
  have hphi7_eq (ν : (Fin 7 → Fin 6 → ℝ) → Fin 7 → ℝ → ℝ) (x : Fin 2 → Fin 7 → ℝ) :
      (fun θ' : (Fin 7 → Fin 6 → ℝ) × ℝ ↦ phi7 θ' ν x) =
        fun θ' ↦ Lθ θ' + L42 (ν (fstθ θ') 0 0) + cStar := by
    ext θ' j
    have hc0 : G7 θ'.1 0 0 = c0 := G7_zero_zero_const θ'.1
    simp only [phi7, thetaDiff7, Pi.add_apply, Pi.sub_apply, hLθ, hL42, cStar, cTheta, fstθ,
      ContinuousLinearMap.coe_fst', hc0]
    by_cases h : j.1 < 42
    · have hne : j.1 ≠ 42 := by omega
      simp only [h, hne, ↓reduceDIte, ↓reduceIte]; ring
    · have heq : j.1 = 42 := by have := j.2; omega
      simp only [h, ↓reduceDIte]
      simp only [heq, ↓reduceIte]
      ring
  have hphi7_hasFDeriv (ν : (Fin 7 → Fin 6 → ℝ) → Fin 7 → ℝ → ℝ)
      (hν : Differentiable ℝ (fun θH ↦ ν θH 0 0)) (x : Fin 2 → Fin 7 → ℝ)
      (θ : (Fin 7 → Fin 6 → ℝ) × ℝ) :
      HasFDerivAt (fun θ' ↦ phi7 θ' ν x)
        (Lθ + L42.comp ((fderiv ℝ (fun θH ↦ ν θH 0 0) θ.1).comp fstθ)) θ := by
    rw [hphi7_eq ν x]
    have h1 : HasFDerivAt (fun θ' ↦ ν (fstθ θ') 0 0)
        ((fderiv ℝ (fun θH ↦ ν θH 0 0) θ.1).comp fstθ) θ :=
      HasFDerivAt.comp_continuousLinearMap fstθ θ (hν θ.1).hasFDerivAt
    have h2 : HasFDerivAt (fun θ' ↦ L42 (ν (fstθ θ') 0 0))
        (L42.comp ((fderiv ℝ (fun θH ↦ ν θH 0 0) θ.1).comp fstθ)) θ :=
      L42.comp_hasFDerivAt h1
    exact (Lθ.hasFDerivAt.fun_add h2).add_const cStar
  refine
    { thetaH_compact := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
      thetaC_compact := isCompact_Icc
      thetaStar_interior := by
        rw [interior_prod_eq, interior_Icc]; refine ⟨?_, by norm_num⟩
        simp only [ThetaH7, interior_pi_set Set.finite_univ, Set.mem_pi, Set.mem_univ,
          interior_Icc, Set.mem_Ioo, forall_const]
        intro i s; dsimp [thetaStarH7]; split_ifs <;> constructor <;> linarith [Real.pi_pos]
      score_zero_at_star := fun j ↦ by rw [hscore]; dsimp [thetaDiff7]; split_ifs <;> simp
      identifiable := fun ε hε ↦ ⟨ε, hε, fun θ _ hnorm ↦ ?_⟩
      phi_contDiff := by
        have heq : (fun z : ((Fin 7 → Fin 6 → ℝ) × ℝ) × (Fin 2 → Fin 7 → ℝ) ↦ phi7 z.1 G7 z.2) =
            fun z ↦ Lz z + cTheta :=
          funext fun z ↦ by
            rw [hphi7_G7 z.1 z.2]
            simp only [Lz, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst']
        rw [heq, contDiff_one_iff_fderiv]
        refine ⟨Lz.differentiable.add_const _, ?_⟩
        rw [show fderiv ℝ (fun z ↦ Lz z + cTheta) = fun _ ↦ Lz from
          funext fun z ↦ by rw [fderiv_add_const]; exact Lz.fderiv]
        exact continuous_const
      phi_envelope := ⟨fun _ ↦ 43 * (4 * Real.pi + 1), integrable_const _, fun θ hθ _ ↦ ?_⟩
      phi_theta_deriv_envelope := ⟨fun _ ↦ ‖Lθ‖, integrable_const _, fun θ _ ω ↦ by
        have heq : (fun θ' : (Fin 7 → Fin 6 → ℝ) × ℝ ↦
            phi7 θ' G7 (fun s k ↦ ∑ l : Fin 7, rotMatrix0 SigmaL7 v07 1 k l *
              M7.F ((s.1 : ℤ) + 1) ω l)) = fun θ' ↦ Lθ θ' + cTheta :=
          funext fun θ' ↦ hphi7_G7 θ' _
        exact (congrArg norm (by rw [heq, fderiv_add_const]; exact Lθ.fderiv)).le⟩
      phi_nuisance_lip :=
        ⟨1, by norm_num, fun _ ↦ 1, integrable_const _, fun θ _ ν₁ ν₂ _ _ _ hs _ ↦ by
        rw [vecNorm_apply, vecSqNorm_apply, one_mul, Finset.sum_eq_single (⟨42, by omega⟩ : Fin 43)
          (fun j _ hj ↦ by simp [phi7, show j.1 ≠ 42 from fun h ↦ hj (Fin.ext h)])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simpa [phi7, Real.sqrt_sq_eq_abs] using hs θ.1 0 0⟩
      phi_mixed_deriv_differentiable := fun x ↦ by
        have hconst : (fun θ : (Fin 7 → Fin 6 → ℝ) × ℝ ↦
            fderiv ℝ (fun x' ↦ phi7 θ G7 x') x) = fun _ ↦ 0 := funext fun θ ↦ by
          rw [show (fun x' : Fin 2 → Fin 7 → ℝ ↦ phi7 θ G7 x') = fun _ ↦ thetaDiff7 θ from
            funext fun _ ↦ funext fun j ↦ by simp [phi7], fderiv_const_apply]
        rw [hconst]; exact differentiable_const 0
      phi_mixed_deriv_continuous := fun θ _ ↦ by
        have hconst : (fun x : Fin 2 → Fin 7 → ℝ ↦
            fderiv ℝ (fun θ' : (Fin 7 → Fin 6 → ℝ) × ℝ ↦
              fderiv ℝ (fun x' ↦ phi7 θ' G7 x') x) θ) = fun _ ↦ 0 := funext fun x ↦ by
          have h0 : (fun θ' : (Fin 7 → Fin 6 → ℝ) × ℝ ↦
              fderiv ℝ (fun x' ↦ phi7 θ' G7 x') x) = fun _ ↦ 0 := funext fun θ' ↦ by
            rw [show (fun x' : Fin 2 → Fin 7 → ℝ ↦ phi7 θ' G7 x') = fun _ ↦ thetaDiff7 θ' from
              funext fun _ ↦ funext fun j ↦ by simp [phi7], fderiv_const_apply]
          rw [h0, fderiv_const_apply]
        rw [hconst]; exact continuous_const
      phi_spatial_lip := ⟨1, by norm_num, 1, by norm_num, fun _ _ _ _ _ _ ↦ by
        rw [vecNorm_apply, vecSqNorm_apply]; simp [phi7]⟩
      phi_theta_deriv_nuisance_lip := ⟨1, by norm_num, fun _ ↦ 1, integrable_const _,
        fun θ _ ν₁ ν₂ _ _ hν₁ hν₂ supDiff derivDiff hs hd ω ↦ by
        let xω : Fin 2 → Fin 7 → ℝ := fun s k ↦
          ∑ l : Fin 7, rotMatrix0 SigmaL7 v07 1 k l * M7.F ((s.1 : ℤ) + 1) ω l
        have hd₁ := hphi7_hasFDeriv ν₁ (hν₁ 0 0) xω θ
        have hd₂ := hphi7_hasFDeriv ν₂ (hν₂ 0 0) xω θ
        refine ⟨hd₁.differentiableAt, hd₂.differentiableAt, ?_⟩
        rw [hd₁.fderiv, hd₂.fderiv, add_sub_add_left_eq_sub,
          ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp]
        have hsup0 : 0 ≤ supDiff := (abs_nonneg _).trans (hs θ.1 0 0)
        have hder0 : 0 ≤ derivDiff := (norm_nonneg _).trans (hd θ.1 0 0)
        calc ‖L42.comp ((fderiv ℝ (fun θH ↦ ν₁ θH 0 0) θ.1 -
                fderiv ℝ (fun θH ↦ ν₂ θH 0 0) θ.1).comp fstθ)‖
            ≤ ‖L42‖ * ‖(fderiv ℝ (fun θH ↦ ν₁ θH 0 0) θ.1 -
                fderiv ℝ (fun θH ↦ ν₂ θH 0 0) θ.1).comp fstθ‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ 1 * (‖fderiv ℝ (fun θH ↦ ν₁ θH 0 0) θ.1 -
                fderiv ℝ (fun θH ↦ ν₂ θH 0 0) θ.1‖ * ‖fstθ‖) :=
              mul_le_mul hL42_norm (ContinuousLinearMap.opNorm_comp_le _ _)
                (norm_nonneg _) zero_le_one
          _ ≤ 1 * (derivDiff * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (hd θ.1 0 0) hfstθ_norm
                (norm_nonneg _) hder0) zero_le_one
          _ ≤ 1 * (supDiff + derivDiff) := by linarith⟩ }
  · simp_rw [hscore]
    have hw (j : Fin 43) : |thetaDiff7 θ j| ≤ vecNorm (thetaDiff7 θ) := by
      rw [vecNorm_apply, vecSqNorm_apply, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun k : Fin 43 ↦ (thetaDiff7 θ k) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
    refine hnorm.le.trans ?_; rw [Prod.norm_def, max_le_iff]
    refine ⟨(pi_norm_le_iff_of_nonneg (vecNorm_nonneg _)).mpr fun a ↦
      (pi_norm_le_iff_of_nonneg (vecNorm_nonneg _)).mpr fun b ↦ ?_,
      by simpa [thetaDiff7, Real.norm_eq_abs] using hw ⟨42, by omega⟩⟩
    let j : Fin 43 := ⟨a.1 * 6 + b.1, by omega⟩
    have hj : j.1 < 42 := by dsimp [j]; omega
    have ha : (⟨j.1 / 6, by omega⟩ : Fin 7) = a := Fin.ext (by dsimp [j]; omega)
    have hb : (⟨j.1 % 6, by omega⟩ : Fin 6) = b := Fin.ext (by dsimp [j]; omega)
    have hle := hw j; rwa [show thetaDiff7 θ j = θ.1 a b - thetaStarH7 a b by
      simp [thetaDiff7, hj, ha, hb] ] at hle
  · have hd (j : Fin 43) : |thetaDiff7 θ j| ≤ 4 * Real.pi + 1 := by
      dsimp [thetaDiff7]; split_ifs with h
      · have hm := hθ.1 ⟨j.1 / 6, by omega⟩ (Set.mem_univ _) ⟨j.1 % 6, by omega⟩ (Set.mem_univ _)
        have hS : |thetaStarH7 ⟨j.1 / 6, by omega⟩ ⟨j.1 % 6, by omega⟩| ≤ 2 * Real.pi := by
          dsimp [thetaStarH7]; split_ifs <;> simp [abs_of_pos,
            Real.pi_pos] <;> linarith [Real.pi_pos]
        linarith [abs_le.mpr ⟨by linarith [hm.1], hm.2⟩,
          abs_sub (θ.1 ⟨j.1 / 6, by omega⟩ ⟨j.1 % 6, by omega⟩)
            (thetaStarH7 ⟨j.1 / 6, by omega⟩ ⟨j.1 % 6, by omega⟩)]
      · linarith [(abs_le.mpr hθ.2 : |θ.2| ≤ 1), Real.pi_pos]
    rw [vecNorm_apply, vecSqNorm_apply]; refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    simp only [phi7, sub_self, ite_self, add_zero]
    calc ∑ j : Fin 43, (thetaDiff7 θ j) ^ 2
        ≤ ∑ _ : Fin 43, (4 * Real.pi + 1) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          rw [← sq_abs]; gcongr; exact hd j
      _ ≤ (43 * (4 * Real.pi + 1)) ^ 2 := by simp; nlinarith [sq_nonneg (4 * Real.pi + 1)]
/-! ### 5. Unboundedness and Refutation of Literal `Lemma B.6(i)` First Display -/
private lemma M7_rotProjDensity_eval (h : Fin 7 → ℝ) (hh : vecNorm h = 1) (t : ℤ)
    (ω : omegaSphere7) :
    rotProjDensity gSphere7 (rotMatrix0 SigmaL7 v07 1) h
      (∑ k : Fin 7, h k * ∑ j : Fin 7, rotMatrix0 SigmaL7 v07 1 k j * M7.F t ω j) =
      (Real.sqrt 7)⁻¹ * gSphere7 h (∑ k : Fin 7, h k * M7.F t ω k) := by
  have h7p : (0 : ℝ) < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  let R : Matrix (Fin 7) (Fin 7) ℝ := Real.sqrt 7 • (1 : Matrix (Fin 7) (Fin 7) ℝ)
  rw [rotProjDensity_def, M7_rotMatrix0]
  have hv : Rᵀ *ᵥ h = Real.sqrt 7 • h := by ext k; simp [R, Matrix.smul_mulVec]
  have hr : vecNorm (Real.sqrt 7 • h) = Real.sqrt 7 := by
    rw [vecNorm_apply, vecSqNorm_apply]
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, ← vecSqNorm_apply]
    have hnn : 0 ≤ vecSqNorm h := by
      rw [vecSqNorm_apply]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [show vecSqNorm h = 1 by rw [← Real.sq_sqrt hnn, ← vecNorm_apply, hh]; norm_num, mul_one,
      Real.sqrt_sq h7p.le]
  have harg : (Real.sqrt 7)⁻¹ * (∑ k : Fin 7, h k * ∑ j : Fin 7, R k j * M7.F t ω j) =
      ∑ k : Fin 7, h k * M7.F t ω k := by
    have hin (k : Fin 7) : ∑ j : Fin 7, R k j * M7.F t ω j = Real.sqrt 7 * M7.F t ω k := by
      rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [R, hjk.symm])
        (fun hk ↦ absurd (Finset.mem_univ k) hk)]; simp [R]
    simp_rw [hin, ← mul_assoc, mul_comm (h _) (Real.sqrt 7), mul_assoc, ← Finset.mul_sum,
      inv_mul_cancel_left₀ h7p.ne']
  change (vecNorm (Rᵀ *ᵥ h))⁻¹ * gSphere7 _ ((vecNorm (Rᵀ *ᵥ h))⁻¹ * _) = _; rw [hv, hr, harg]; rfl
private lemma M7_expect_logs_ge (h : Fin 7 → ℝ) (hh : vecNorm h = 1) :
    (-33 ≤ ∫ ω', Real.log (gSphere7 h (∑ k : Fin 7, h k * M7.F 1 ω' k)) ∂muSphere7) ∧
    (-36 ≤ ∫ ω', Real.log (rotProjDensity gSphere7 (rotMatrix0 SigmaL7 v07 1) h
      (∑ k : Fin 7, h k * ∑ j : Fin 7, rotMatrix0 SigmaL7 v07 1 k j * M7.F 1 ω' j))
      ∂muSphere7) := by
  have := isProb_mu7
  let Z : omegaSphere7 → ℝ := fun ω ↦ ∑ k : Fin 7, h k * M7.F 1 ω k
  let f : omegaSphere7 → ℝ := fun ω ↦ Real.log (gSphere7 h (Z ω))
  have hZ : Measurable Z := Finset.measurable_sum _ fun k _ ↦
    measurable_const.mul ((measurable_pi_apply k).comp (M7_F_meas 1))
  have hg : Measurable (gSphere7 h) := (gSphere7_contDiff_and_deriv h).1.continuous.measurable
  have hsq : Integrable (fun ω ↦ |f ω| ^ 2) muSphere7 ∧ ∫ ω, |f ω| ^ 2 ∂muSphere7 ≤ 32 := by
    simpa [f, Z, show 1 + (1 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] using M7_log_moment h hh
  have hint_g : Integrable f muSphere7 := ((integrable_const 1).add hsq.1).mono'
    (Real.measurable_log.comp (hg.comp hZ)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]; nlinarith [sq_nonneg (|f ω| - 1)])
  have habs : ∫ ω, |f ω| ∂muSphere7 ≤ 33 := by
    have h1 : ∫ ω, |f ω| ∂muSphere7 ≤ ∫ ω, (1 + |f ω| ^ 2) ∂muSphere7 :=
      integral_mono hint_g.abs ((integrable_const 1).add hsq.1) fun ω ↦ by
        nlinarith [sq_nonneg (|f ω| - 1)]
    rw [integral_add (integrable_const 1) hsq.1, integral_const] at h1
    simp only [probReal_univ, one_smul] at h1; linarith [hsq.2]
  have hnorm := norm_integral_le_integral_norm f (μ := muSphere7)
  simp only [Real.norm_eq_abs] at hnorm
  have hu : -33 ≤ ∫ ω', f ω' ∂muSphere7 := by linarith [(abs_le.mp (hnorm.trans habs)).1]
  refine ⟨hu, ?_⟩
  have hS0 : MeasurableSet {x : ℝ | gSphere7 h x = 0} := hg (measurableSet_singleton 0)
  have hae_ne : ∀ᵐ ω' ∂muSphere7, gSphere7 h (Z ω') ≠ 0 := by
    rw [ae_iff, show {ω' | ¬ gSphere7 h (Z ω') ≠ 0} = Z ⁻¹' {x : ℝ | gSphere7 h x = 0} from by
      ext ω'; simp, ← Measure.map_apply hZ hS0, M7_proj_map h hh, withDensity_apply _ hS0]
    exact setLIntegral_eq_zero hS0 fun x hx ↦ ENNReal.ofReal_eq_zero.mpr (le_of_eq hx)
  rw [integral_congr_ae (hae_ne.mono fun ω' hne ↦ by
      rw [M7_rotProjDensity_eval h hh 1 ω',
        Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne') hne]),
    integral_add (integrable_const _) hint_g, integral_const, probReal_univ, one_smul,
    Real.log_inv, Real.log_sqrt (by norm_num)]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 7)]
private def Dunrot7 (m : ℕ) (ω : omegaSphere7) (h : Fin 7 → ℝ) : ℝ :=
  |(TSeq m : ℝ)⁻¹ * ∑ t : Fin (TSeq m), Real.log (gSphere7 h (∑ k, h k * M7.F ((t.1 : ℤ) + 1) ω k))
    - ∫ ω', Real.log (gSphere7 h (∑ k, h k * M7.F 1 ω' k)) ∂muSphere7|
private def Drot7 (m : ℕ) (ω : omegaSphere7) (h : Fin 7 → ℝ) : ℝ :=
  |(TSeq m : ℝ)⁻¹ * ∑ t : Fin (TSeq m), Real.log (rotProjDensity gSphere7 (rotMatrix0 SigmaL7 v07 1)
      h (∑ k, h k * ∑ j, rotMatrix0 SigmaL7 v07 1 k j * M7.F ((t.1 : ℤ) + 1) ω j)) -
    ∫ ω', Real.log (rotProjDensity gSphere7 (rotMatrix0 SigmaL7 v07 1) h
      (∑ k, h k * ∑ j, rotMatrix0 SigmaL7 v07 1 k j * M7.F 1 ω' j)) ∂muSphere7|
private lemma M7_exists_theta_large (m : ℕ) (ω : omegaSphere7) (B : ℝ) :
    ∃ θ ∈ ThetaH7,
      let h : Fin 7 → ℝ := fun r ↦ sphericalRotMatrix 7 θ r 0
      0 < gSphere7 h (∑ k : Fin 7, h k * M7.F 1 ω k) ∧
      0 < rotProjDensity gSphere7 (rotMatrix0 SigmaL7 v07 1) h
        (∑ k : Fin 7, h k * ∑ j : Fin 7, rotMatrix0 SigmaL7 v07 1 k j * M7.F 1 ω j) ∧
      B ≤ Dunrot7 m ω h ∧ B ≤ Drot7 m ω h := by
  obtain ⟨v, hv_sq, hv_orth⟩ := exists_orth_unit_vec7 (M7.F 1 ω)
  let α : ℝ := Real.exp (-(TSeq m : ℝ) * (max B 0 + 40))
  let w : Fin 7 → ℝ := fun k ↦ Real.cos α * M7.F 1 ω k + Real.sin α * v k
  have hu_sq : vecSqNorm (M7.F 1 ω) = 1 := M7_vecSqNorm_F 1 ω
  have hT1 : 1 ≤ TSeq m := by rw [TSeq_def]; exact Nat.one_le_pow 5 (m + 2) (by omega)
  have hTp : (0 : ℝ) < (TSeq m : ℝ) := Nat.cast_pos.mpr hT1
  have hw_sq : vecSqNorm w = 1 := by
    rw [vecSqNorm_apply]; simp_rw [show ∀ k : Fin 7, (w k) ^ 2 = (Real.cos α) ^ 2 *
      (M7.F 1 ω k) ^ 2 + (2 * Real.cos α * Real.sin α) * (v k * M7.F 1 ω k) +
      (Real.sin α) ^ 2 * (v k) ^ 2 from fun _ ↦ by dsimp [w]; ring, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← vecSqNorm_apply]
    rw [hu_sq, hv_sq, hv_orth]; nlinarith [Real.sin_sq_add_cos_sq α]
  have hw_n : vecNorm w = 1 := by rw [vecNorm_apply, hw_sq, Real.sqrt_one]
  have hdot1 : ∑ k : Fin 7, w k * M7.F 1 ω k = Real.cos α := by
    simp_rw [show ∀ k : Fin 7, w k * M7.F 1 ω k = Real.cos α * (M7.F 1 ω k) ^ 2 +
      Real.sin α * (v k * M7.F 1 ω k) from fun _ ↦ by dsimp [w]; ring, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← vecSqNorm_apply]; rw [hu_sq, hv_orth]; ring
  have hsp : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi (Real.exp_pos _) (by
    linarith [Real.exp_le_one_iff.mpr (by nlinarith [le_max_right B 0] : -(TSeq m : ℝ) *
      (max B 0 + 40) ≤ 0), Real.pi_gt_three])
  have hg1_eq : gSphere7 w (∑ k : Fin 7, w k * M7.F 1 ω k) = (15 / 16 : ℝ) * (Real.sin α) ^ 4 := by
    rw [hdot1]; dsimp [gSphere7]
    rw [ite_eq_left_iff.mpr fun hn ↦ (hn (Real.abs_cos_le_one α)).elim,
      show 1 - (Real.cos α) ^ 2 = (Real.sin α) ^ 2 by linarith [Real.sin_sq_add_cos_sq α] ]; ring
  have hg1p : 0 < gSphere7 w (∑ k : Fin 7, w k * M7.F 1 ω k) := by rw [hg1_eq]; positivity
  have hg1_le : gSphere7 w (∑ k : Fin 7, w k * M7.F 1 ω k) ≤
      Real.exp (-4 * (TSeq m : ℝ) * (max B 0 + 40)) := by
    rw [hg1_eq]; exact (mul_le_mul (show (15 / 16 : ℝ) ≤ 1 by norm_num) (pow_le_pow_left₀ hsp.le
      (Real.sin_le (Real.exp_pos _).le) 4) (by positivity) (by norm_num)).trans_eq
      (by rw [one_mul, ← Real.exp_nat_mul]; congr 1; ring)
  have hinv : (Real.sqrt 7)⁻¹ ≤ 1 := inv_le_one_of_one_le₀
    (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
  have hrotp : 0 < rotProjDensity gSphere7 (rotMatrix0 SigmaL7 v07 1) w
      (∑ k : Fin 7, w k * ∑ j : Fin 7, rotMatrix0 SigmaL7 v07 1 k j * M7.F 1 ω j) := by
    rw [M7_rotProjDensity_eval w hw_n 1 ω]
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))) hg1p
  have hB_of (f : Fin (TSeq m) → ℝ) (E : ℝ) (hE : -36 ≤ E) (h0 : 0 < f ⟨0, hT1⟩)
      (h0le : f ⟨0, hT1⟩ ≤ Real.exp (-4 * (TSeq m : ℝ) * (max B 0 + 40)))
      (hf : ∀ t, 0 ≤ f t ∧ f t ≤ 1) : B ≤ |(TSeq m : ℝ)⁻¹ * ∑ t, Real.log (f t) - E| := by
    have hlnp (t : Fin (TSeq m)) : Real.log (f t) ≤ 0 := by
      rcases eq_or_lt_of_le (hf t).1 with he | hp; · rw [← he, Real.log_zero]
      exact Real.log_nonpos hp.le (hf t).2
    have hs : ∑ t : Fin (TSeq m), Real.log (f t) ≤ -4 * (TSeq m : ℝ) * (max B 0 + 40) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hT1⟩ : Fin (TSeq m)))]
      linarith [(Real.log_le_log h0 h0le).trans_eq (Real.log_exp _),
        Finset.sum_nonpos (s := Finset.univ.erase (⟨0, hT1⟩ : Fin (TSeq m))) fun t _ ↦ hlnp t]
    have ha : (TSeq m : ℝ)⁻¹ * ∑ t, Real.log (f t) ≤ -4 * (max B 0 + 40) :=
      (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hTp.le)).trans_eq (by field_simp [hTp.ne'])
    refine le_trans ?_ (neg_le_abs _); linarith [le_max_left B 0, le_max_right B 0]
  obtain ⟨hEu, hEr⟩ := M7_expect_logs_ge w hw_n
  have hB1 : B ≤ Dunrot7 m ω w := hB_of _ _ (by linarith) hg1p hg1_le fun _ ↦
    ⟨(gSphere7_bounds _ _).1, (gSphere7_bounds _ _).2.1.trans (by norm_num)⟩
  have hB2 : B ≤ Drot7 m ω w := hB_of _ _ hEr hrotp
    (by simp only [Nat.cast_zero, zero_add]; rw [M7_rotProjDensity_eval w hw_n 1 ω]
        exact (mul_le_mul_of_nonneg_right hinv hg1p.le).trans (by simpa using hg1_le)) fun _ ↦ by
    rw [M7_rotProjDensity_eval w hw_n _ ω]
    exact ⟨mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (gSphere7_bounds _ _).1,
      (mul_le_mul hinv (gSphere7_bounds _ _).2.1 (gSphere7_bounds _ _).1 (by norm_num)).trans
        (by norm_num)⟩
  obtain ⟨θ₀, hθ₀m, hθ₀e⟩ := exists_sphericalUnitVec_eq 5 w hw_sq
  have hcol : (fun r ↦ sphericalRotMatrix 7 (fun _ ↦ θ₀) r 0) = w :=
    funext fun r ↦ by rw [sphericalRotMatrix_apply]; exact congrFun hθ₀e r
  exact ⟨fun _ ↦ θ₀, fun _ _ s _ ↦ ⟨by linarith [(hθ₀m s).1, Real.pi_pos],
    by linarith [(hθ₀m s).2, Real.pi_pos]⟩, hcol ▸ hg1p, hcol ▸ hrotp, hcol ▸ hB1, hcol ▸ hB2⟩
private lemma M7_fail_unif (D : ℕ → omegaSphere7 → (Fin 7 → Fin 6 → ℝ) → ℝ)
    (hD : ∀ m ω B, ∃ θ ∈ ThetaH7, B ≤ D m ω θ) :
    (∀ m ω, ¬ BddAbove {d : ℝ | ∃ θ ∈ ThetaH7, d = D m ω θ}) ∧
    (∀ m ω, (⨆ θ ∈ ThetaH7, ENNReal.ofReal (D m ω θ)) = ⊤) ∧
    (∀ ε > 0, ¬ Tendsto (fun m ↦ muSphere7.real {ω | ∃ θ ∈ ThetaH7, ε ≤ D m ω θ}) atTop (𝓝 0)) ∧
    ¬ TendstoInProb muSphere7 (fun m ω ↦ sSup {d : ℝ | ∃ θ ∈ ThetaH7,
      d = min (TSeq m : ℝ) (D m ω θ)}) atTop (fun _ ↦ 0) := by
  have := isProb_mu7
  have hnot0 (S : ℕ → Set omegaSphere7) (hS : ∀ m, S m = Set.univ) :
      ¬ Tendsto (fun m ↦ muSphere7.real (S m)) atTop (𝓝 0) := fun ht ↦ by
    simp_rw [hS, probReal_univ] at ht; exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)
  refine ⟨fun m ω ⟨M, hM⟩ ↦ let ⟨θ, hθ, hge⟩ := hD m ω (M + 1); by linarith [hM ⟨θ, hθ, rfl⟩],
    fun m ω ↦ eq_top_iff.mpr (le_of_forall_lt fun c hc ↦ by
      obtain ⟨θ, hθ, hge⟩ := hD m ω (c.toReal + 1)
      refine lt_of_lt_of_le ?_ (le_iSup₂ (f := fun θ _ ↦ ENNReal.ofReal (D m ω θ)) θ hθ)
      rw [← ENNReal.ofReal_toReal hc.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a := c)])).mpr
        (by linarith)),
    fun ε _ ↦ hnot0 _ fun m ↦ Set.eq_univ_iff_forall.mpr fun ω ↦ hD m ω ε,
    fun ht ↦ hnot0 _ (fun m ↦ Set.eq_univ_iff_forall.mpr fun ω ↦ by
      obtain ⟨θ, hθ, hge⟩ := hD m ω (TSeq m : ℝ)
      have hT1 : (1 : ℝ) ≤ (TSeq m : ℝ) := by
        rw [TSeq_def]; exact_mod_cast (Nat.one_le_pow 5 (m + 2) (by omega))
      have hs : min (TSeq m : ℝ) (D m ω θ) ≤
          sSup {d : ℝ | ∃ θ ∈ ThetaH7, d = min (TSeq m : ℝ) (D m ω θ)} :=
        le_csSup ⟨(TSeq m : ℝ), fun d ⟨_, _, hd⟩ ↦ hd ▸ min_le_left _ _⟩ ⟨θ, hθ, rfl⟩
      rw [min_eq_left hge] at hs
      rw [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]; linarith)
      ((tendstoInProb_iff_measureReal muSphere7 _ atTop (fun _ ↦ (0 : ℝ))).mp ht 1 (by norm_num))⟩

/-- **Refutation of Literal `Lemma B.6(i)` First Display** (`MainScript-July.tex` L1638–1642):
without an additional uniform log-density equicontinuity hypothesis (`hEqui`), `Assumption1`,
`Assumption2`, `Assumption3`, distinct population eigenvalues, the spherical rotation identity,
$T^{4/\delta_\varepsilon+1} \ll N \ll \exp(T^{1/5})$, compact $\Theta_H$, and continuous unit-vector
map $H_{\mathrm{col}}$ do **not** imply uniform convergence in probability of
$T^{-1} \sum_{t=1}^T \log g_j - \mathrm{E}[\log g_j]$ in either the unrotated or rotated form. On
the `K = 7` uniform-sphere model with $C^1$ density
$g(x) = \frac{15}{16}(1 - x^2)^2 \mathbf{1}_{|x| \le 1}$, both suprema are identically $+\infty$
everywhere (with strictly positive density at $t = 1$ driving $\log g \to -\infty$), violating
$o_P(1)$ in exceedance probability, extended-real supremum, and truncated real supremum. -/
theorem lemmaB6_part_i_eq1_literal_refuted :
    ∃ (Ω PC : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (_ : NormedAddCommGroup PC) (_ : NormedSpace ℝ PC)
      (M : ApproxFactorProcess Ω 7) (SigmaL SigmaF : Matrix (Fin 7) (Fin 7) ℝ)
      (gProj : (Fin 7 → ℝ) → ℝ → ℝ) (deltaEps : ℝ) (T N : ℕ → ℕ) (W : ℝ → ℝ) (b : ℕ → ℝ)
      (v0 : Fin 7 → ℝ) (U0 : Matrix (Fin 7) (Fin 7) ℝ)
      (ThetaH : Set (Fin 7 → Fin (7 - 1) → ℝ)) (ThetaC : Set PC)
      (thetaStar : (Fin 7 → Fin (7 - 1) → ℝ) × PC)
      (G : (Fin 7 → Fin (7 - 1) → ℝ) → Fin 7 → ℝ → ℝ)
      (phi : (Fin 7 → Fin (7 - 1) → ℝ) × PC →
        ((Fin 7 → Fin (7 - 1) → ℝ) → Fin 7 → ℝ → ℝ) → (Fin 2 → Fin 7 → ℝ) → Fin 43 → ℝ)
      (psi : (Fin 7 → Fin (7 - 1) → ℝ) → Fin 43 → ℝ),
      let R0 : Matrix (Fin 7) (Fin 7) ℝ := rotMatrix0 SigmaL v0 U0
      let Hcol : (Fin 7 → Fin (7 - 1) → ℝ) → Fin 7 → ℝ := fun θ r ↦ sphericalRotMatrix 7 θ r 0
      let Dunrot : ℕ → Ω → (Fin 7 → Fin (7 - 1) → ℝ) → ℝ := fun m ω θ ↦
        |(T m : ℝ)⁻¹ * ∑ t : Fin (T m),
          Real.log (gProj (Hcol θ) (∑ k : Fin 7, Hcol θ k * M.F ((t.1 : ℤ) + 1) ω k)) -
          ∫ ω', Real.log (gProj (Hcol θ) (∑ k : Fin 7, Hcol θ k * M.F 1 ω' k)) ∂μ|
      let Drot : ℕ → Ω → (Fin 7 → Fin (7 - 1) → ℝ) → ℝ := fun m ω θ ↦
        |(T m : ℝ)⁻¹ * ∑ t : Fin (T m),
          Real.log (rotProjDensity gProj R0 (Hcol θ)
            (∑ k : Fin 7, Hcol θ k * ∑ j : Fin 7, R0 k j * M.F ((t.1 : ℤ) + 1) ω j)) -
          ∫ ω', Real.log (rotProjDensity gProj R0 (Hcol θ)
            (∑ k : Fin 7, Hcol θ k * ∑ j : Fin 7, R0 k j * M.F 1 ω' j)) ∂μ|
      Nontrivial Ω ∧ IsProbabilityMeasure μ ∧
      Assumption1 μ M SigmaL SigmaF gProj deltaEps ∧ Assumption2 atTop T W b ∧
      U0ᵀ * popGramMat SigmaL SigmaF * U0 = limitEigMat v0 ∧ U0 * U0ᵀ = 1 ∧ U0ᵀ * U0 = 1 ∧
      StrictAnti v0 ∧ (∀ i : Fin 7, 0 < v0 i) ∧ IsUnit R0.det ∧
      sphericalRotMatrix 7 thetaStar.1 = 1 ∧
      Assumption3 μ M.F R0 ThetaH ThetaC thetaStar G phi psi ∧
      IsMuchLess atTop (fun m ↦ (T m : ℝ) ^ (4 / deltaEps + 1)) (fun m ↦ (N m : ℝ)) ∧
      IsMuchLess atTop (fun m ↦ (N m : ℝ)) (fun m ↦ Real.exp ((T m : ℝ) ^ (1 / 5 : ℝ))) ∧
      IsCompact ThetaH ∧ ContinuousOn Hcol ThetaH ∧ (∀ θ ∈ ThetaH, vecNorm (Hcol θ) = 1) ∧
      (∀ m ω, ¬ BddAbove {d : ℝ | ∃ θ ∈ ThetaH, d = Dunrot m ω θ}) ∧
      (∀ m ω, (⨆ θ ∈ ThetaH, ENNReal.ofReal (Dunrot m ω θ)) = ⊤) ∧
      (∀ ε > 0, ¬ Tendsto (fun m ↦ μ.real {ω | ∃ θ ∈ ThetaH, ε ≤ Dunrot m ω θ}) atTop (𝓝 0)) ∧
      ¬ TendstoInProb μ (fun m ω ↦ sSup {d : ℝ | ∃ θ ∈ ThetaH, d = min (T m : ℝ) (Dunrot m ω θ)})
        atTop (fun _ ↦ 0) ∧
      (∀ m ω, ¬ BddAbove {d : ℝ | ∃ θ ∈ ThetaH, d = Drot m ω θ}) ∧
      (∀ m ω, (⨆ θ ∈ ThetaH, ENNReal.ofReal (Drot m ω θ)) = ⊤) ∧
      (∀ ε > 0, ¬ Tendsto (fun m ↦ μ.real {ω | ∃ θ ∈ ThetaH, ε ≤ Drot m ω θ}) atTop (𝓝 0)) ∧
      ¬ TendstoInProb μ (fun m ω ↦ sSup {d : ℝ | ∃ θ ∈ ThetaH, d = min (T m : ℝ) (Drot m ω θ)})
        atTop (fun _ ↦ 0) ∧
      (∀ (m : ℕ) (ω : Ω) (B : ℝ), ∃ θ ∈ ThetaH,
        0 < gProj (Hcol θ) (∑ k : Fin 7, Hcol θ k * M.F 1 ω k) ∧
        0 < rotProjDensity gProj R0 (Hcol θ)
          (∑ k : Fin 7, Hcol θ k * ∑ j : Fin 7, R0 k j * M.F 1 ω j) ∧
        B ≤ Dunrot m ω θ ∧ B ≤ Drot m ω θ) := by
  have hu := M7_fail_unif (fun m ω θ ↦ Dunrot7 m ω (fun r ↦ sphericalRotMatrix 7 θ r 0))
    (fun m ω B ↦ let ⟨θ, hθ, _, _, h1, _⟩ := M7_exists_theta_large m ω B; ⟨θ, hθ, h1⟩)
  have hr := M7_fail_unif (fun m ω θ ↦ Drot7 m ω (fun r ↦ sphericalRotMatrix 7 θ r 0))
    (fun m ω B ↦ let ⟨θ, hθ, _, _, _, h2⟩ := M7_exists_theta_large m ω B; ⟨θ, hθ, h2⟩)
  refine ⟨omegaSphere7, ℝ, inferInstance, muSphere7, isProb_mu7, inferInstance, inferInstance,
    M7, SigmaL7, SigmaF7, gSphere7, 4, TSeq, NSeq, rhoBump, bSeq, v07, 1, ThetaH7, Set.Icc (-1) 1,
    (thetaStarH7, 0), G7, phi7, psi7, ?_, isProb_mu7, M7_assumption1, assumption2_witness,
    by simp [M7_popGramMat], by simp, by simp,
    fun i j hij ↦ by dsimp [v07]; have : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hij; linarith,
    fun i ↦ by dsimp [v07]; have : (i.1 : ℝ) < 7 := Nat.cast_lt.mpr i.2; linarith, ?_,
    sphericalRotMatrix_thetaStarH7, M7_assumption3, rates_isMuchLess.1, rates_isMuchLess.2,
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc, ?_, fun θ _ ↦ by
      dsimp only
      rw [show (fun r ↦ sphericalRotMatrix 7 θ r 0) = sphericalUnitVec 7 (θ 0) from
        funext fun r ↦ sphericalRotMatrix_apply 7 θ r 0, vecNorm_apply,
        vecSqNorm_sphericalUnitVec 6 (θ 0), Real.sqrt_one],
    hu.1, hu.2.1, hu.2.2.1, hu.2.2.2, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, M7_exists_theta_large⟩
  · let e0 : Metric.sphere (0 : E7) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    let e1 : Metric.sphere (0 : E7) 1 := ⟨EuclideanSpace.single 1 1, by simp⟩
    refine ⟨⟨fun _ ↦ (e0, fun _ ↦ false), fun _ ↦ (e1, fun _ ↦ false), fun h ↦ ?_⟩⟩
    have h0 : ((e0 : E7) 0) = ((e1 : E7) 0) := congrArg (fun f ↦ ((f 0).1 : E7) 0) h
    simp [e0, e1] at h0
  · rw [M7_rotMatrix0, Matrix.det_smul, Matrix.det_one, mul_one]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ (Real.sqrt_pos.mpr (by norm_num)).ne')
  · refine (continuous_pi fun r ↦ ?_).continuousOn
    simp_rw [sphericalRotMatrix_apply, sphericalUnitVec_def]
    by_cases hr : r.1 < 7 - 1
    · simp only [hr, ↓reduceDIte]; fun_prop
    · simp only [hr, ↓reduceDIte]; fun_prop

end Papers.arxiv_2508_11619
