module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Hagel, "Integrable nonlinear
   oscillators with polynomial invariants: construction, Poincare geometry, and an analytic
   stability boundary", arXiv:2510.24080, https://arxiv.org/abs/2510.24080v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_24080.StabilityBoundary

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Physical-Time Boundedness, Homoclinic Separatrix, Supercritical Blow-Up, and Benchmarks

Formalization under standard Lean axioms of the physical-time stability boundary results from
Section 3 of Johannes Hagel, *Integrable nonlinear oscillators with polynomial invariants:
construction, Poincaré geometry, and an analytic stability boundary* (`arXiv:2510.24080v1`).

## Main declarations

- **Subcritical global existence, uniqueness, and uniform boundedness in physical time**:
  `Papers.arxiv_2510_24080.existsUnique_global_bounded_of_subcritical`,
  `Papers.arxiv_2510_24080.subcritical_global_bounded_zero_C`,
  `Papers.arxiv_2510_24080.subcritical_global_bounded_nonneg`,
  `Papers.arxiv_2510_24080.subcritical_global_bounded_shiftedZero`.
- **Sharp boundary orbits (`I_0 = I_{0,crit}`)**:
  `Papers.arxiv_2510_24080.global_bounded_at_saddleAmplitude` (hyperbolic saddle equilibrium) and
  `Papers.arxiv_2510_24080.global_bounded_at_criticalAmplitude` (explicit `sech^2` homoclinic
  separatrix).
- **Supercritical escape and finite-time blow-up**:
  `Papers.arxiv_2510_24080.autonomous_supercritical_no_global`,
  `Papers.arxiv_2510_24080.autonomous_supercritical_exists_finite_blowup`,
  `Papers.arxiv_2510_24080.supercritical_escape_and_blowup`,
  `Papers.arxiv_2510_24080.supercritical_escape_zero_C`,
  `Papers.arxiv_2510_24080.below_saddle_escape_zero_C`,
  `Papers.arxiv_2510_24080.supercritical_escape_shiftedZero`.
- **Section 3 numerical benchmarks and Theorem 1 scope counterexamples**:
  `Papers.arxiv_2510_24080.benchmark_140_z12_global_bounded`,
  `Papers.arxiv_2510_24080.benchmark_140_z14_escapes`,
  `Papers.arxiv_2510_24080.counterexample_negative_z0_escapes`,
  `Papers.arxiv_2510_24080.counterexample_nonzero_C_escapes`.
-/

namespace Papers.arxiv_2510_24080

public section

/-! ### 1. Subcritical Global Existence, Uniqueness, and Uniform Boundedness in Physical Time -/

/-- General subcritical physical-time stability theorem: whenever `0 < ω`, `R := √(B^2 + C^2) < A`,
`I_0 < I_{0,crit}`, and the normalized initial position `√(A + R) (z_0 / √(α_2(t_0)))` lies to the
right of the saddle threshold `z_sad`, the quadratic oscillator (2.34)–(2.35) admits a unique
global solution `z : ℝ → ℝ` on all of `ℝ`, and `Set.range z` is uniformly bounded.

Source correspondence: `arXiv:2510.24080v1`, Section 3, eqs. (3.1)–(3.4) and Theorem 1. -/
theorem existsUnique_global_bounded_of_subcritical {ω A B C t₀ z₀ p₀ : ℝ}
    (hω : 0 < ω) (hA : modAmplitude B C < A)
    (hI_lt : hagelInvariant ω A B C z₀ p₀ t₀ < criticalIntegral ω A (modAmplitude B C))
    (hsad : saddleAmplitude ω A (modAmplitude B C) ≤
      Real.sqrt (A + modAmplitude B C) * (z₀ / Real.sqrt (quadEnvelope ω A B C t₀))) :
    ∃! z : ℝ → ℝ, IsGlobalQuadOscillatorSol ω A B C t₀ z₀ p₀ z ∧
      Bornology.IsBounded (Set.range z) := by
  set R := modAmplitude B C
  have hR : 0 ≤ R := modAmplitude_nonneg B C
  have hAR : 0 < A + R := by linarith
  set x₀ := courantState ω A B C t₀ z₀ p₀
  have hE₀ : hagelInvariant ω A B C z₀ p₀ t₀ =
      autonomousQuadEnergy (ω ^ 2 * (A ^ 2 - R ^ 2)) x₀ :=
    (autonomousQuadEnergy_courantState_eq_hagelInvariant hA t₀ z₀ p₀).symm
  obtain ⟨x, hx0, hxd, z_left, z_right, _, hzl_le0, hzr_ge0, _, _, _, hu_mem, _⟩ :=
    exists_global_autonomous_of_subcritical hω hR hA hE₀ hI_lt hsad
  let z : ℝ → ℝ := fun t ↦
    (invCourantState ω A B C t (x (courantPhase ω A B C t₀ t))).1
  have hz_sol : IsGlobalQuadOscillatorSol ω A B C t₀ z₀ p₀ z :=
    (isGlobalQuadOscillatorSol_of_autonomous hA hx0 hxd).1
  have hs_pos : 0 < Real.sqrt (A + R) := Real.sqrt_pos.mpr hAR
  let M := max (-z_left) z_right
  have hz_bound : ∀ t : ℝ, |z t| ≤ M := by
    intro t
    have hα_pos : 0 < quadEnvelope ω A B C t := quadEnvelope_pos hA t
    have hα_le : Real.sqrt (quadEnvelope ω A B C t) ≤ Real.sqrt (A + R) :=
      Real.sqrt_le_sqrt (quadEnvelope_le_add_modAmplitude ω A B C t)
    have hmem := hu_mem (courantPhase ω A B C t₀ t)
    have hu_abs : |(x (courantPhase ω A B C t₀ t)).1| ≤ M / Real.sqrt (A + R) := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · rw [← neg_div, div_le_iff₀ hs_pos]
        have := hmem.1; have := le_max_left (-z_left) z_right; linarith
      · rw [le_div_iff₀ hs_pos]
        have := hmem.2; have := le_max_right (-z_left) z_right; linarith
    calc |z t| = Real.sqrt (quadEnvelope ω A B C t) * |(x (courantPhase ω A B C t₀ t)).1| := by
          simp only [z, invCourantState_apply, abs_mul,
            abs_of_pos (Real.sqrt_pos.mpr hα_pos)]
      _ ≤ Real.sqrt (A + R) * (M / Real.sqrt (A + R)) :=
          mul_le_mul hα_le hu_abs (abs_nonneg _) hs_pos.le
      _ = M := mul_div_cancel₀ M hs_pos.ne'
  have hz_bdd : Bornology.IsBounded (Set.range z) := by
    refine Metric.isBounded_closedBall (x := (0 : ℝ)) (r := M).subset ?_
    rintro _ ⟨t, rfl⟩
    simpa [Real.dist_eq] using hz_bound t
  exact ⟨z, ⟨hz_sol, hz_bdd⟩, fun z' ⟨hz'_sol, _⟩ ↦ hz'_sol.eq hA hz_sol⟩

/-- Theorem 1 (subcritical boundedness for `C = 0` and `z_sad < z_0 < z_crit`): for `C = 0`,
`0 ≤ B < A`, `0 < ω`, and initial condition `z(0) = z_0, p(0) = 0` in the open interval
`(-2 z_crit(ω), z_crit(ω))`, the solution exists globally on `ℝ`, is unique, and is uniformly
bounded.

Source correspondence: `arXiv:2510.24080v1`, Section 3, Theorem 1 (repaired domain
`z_sad < z_0 < z_crit`). -/
theorem subcritical_global_bounded_zero_C {ω A B z₀ : ℝ}
    (hω : 0 < ω) (hB : 0 ≤ B) (hBA : B < A)
    (hsad : saddleAmplitude ω A B < z₀) (hcrit : z₀ < criticalAmplitude ω A B) :
    ∃! z : ℝ → ℝ, IsGlobalQuadOscillatorSol ω A B 0 0 z₀ 0 z ∧
      Bornology.IsBounded (Set.range z) := by
  have hR : modAmplitude B 0 = B := modAmplitude_zero_right_of_nonneg hB
  have hA : modAmplitude B 0 < A := by rwa [hR]
  have hAB : 0 < A + B := by linarith
  have hI_lt : hagelInvariant ω A B 0 z₀ 0 0 < criticalIntegral ω A (modAmplitude B 0) := by
    rw [hagelInvariant_zero_eq_stroboscopicCubic hB hAB z₀, hR]
    exact (stroboscopicCubic_lt_criticalIntegral_iff hAB).mpr ⟨hcrit, hsad.ne'⟩
  have hα0 : quadEnvelope ω A B 0 0 = A + B := by
    simp
  have hsad' : saddleAmplitude ω A (modAmplitude B 0) ≤
      Real.sqrt (A + modAmplitude B 0) * (z₀ / Real.sqrt (quadEnvelope ω A B 0 0)) := by
    rw [hR, hα0, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hAB).ne']
    exact hsad.le
  exact existsUnique_global_bounded_of_subcritical hω hA hI_lt hsad'

/-- Theorem 1 (subcritical boundedness for `C = 0` and `0 ≤ z_0 < z_crit`): every nonnegative
initial displacement strictly below `z_crit(ω)` with `p(0) = 0` yields a unique globally bounded
solution on `ℝ`. -/
theorem subcritical_global_bounded_nonneg {ω A B z₀ : ℝ}
    (hω : 0 < ω) (hB : 0 ≤ B) (hBA : B < A)
    (hz₀ : 0 ≤ z₀) (hcrit : z₀ < criticalAmplitude ω A B) :
    ∃! z : ℝ → ℝ, IsGlobalQuadOscillatorSol ω A B 0 0 z₀ 0 z ∧
      Bornology.IsBounded (Set.range z) := by
  have hsad_neg : saddleAmplitude ω A B < 0 := saddleAmplitude_neg hω hB hBA
  exact subcritical_global_bounded_zero_C hω hB hBA (hsad_neg.trans_le hz₀) hcrit

/-- General phase-aligned subcritical boundedness (`B = R cos φ, C = R sin φ`, `0 ≤ R < A`):
starting at `t_0 = shiftedStroboscopicTime ω φ 0` with `p(t_0) = 0` and
`z_sad(ω) < z(t_0) < z_crit(ω)`, the solution exists globally on `ℝ`, is unique, and is uniformly
bounded. -/
theorem subcritical_global_bounded_shiftedZero {ω A B C φ z₀ : ℝ}
    (hω : 0 < ω) (hA : modAmplitude B C < A)
    (hcos : Real.cos φ * modAmplitude B C = B) (hsin : Real.sin φ * modAmplitude B C = C)
    (hsad : saddleAmplitude ω A (modAmplitude B C) < z₀)
    (hcrit : z₀ < criticalAmplitude ω A (modAmplitude B C)) :
    ∃! z : ℝ → ℝ, IsGlobalQuadOscillatorSol ω A B C (shiftedStroboscopicTime ω φ 0) z₀ 0 z ∧
      Bornology.IsBounded (Set.range z) := by
  set R := modAmplitude B C
  have hR : 0 ≤ R := modAmplitude_nonneg B C
  have hAR : 0 < A + R := by linarith
  have hI_lt : hagelInvariant ω A B C z₀ 0 (shiftedStroboscopicTime ω φ 0) <
      criticalIntegral ω A R := by
    rw [hagelInvariant_shiftedZero_eq_stroboscopicCubic hω.ne' hAR hcos hsin z₀]
    exact (stroboscopicCubic_lt_criticalIntegral_iff hAR).mpr ⟨hcrit, hsad.ne'⟩
  have hα0 : quadEnvelope ω A B C (shiftedStroboscopicTime ω φ 0) = A + R :=
    quadEnvelope_shiftedStroboscopicTime hω.ne' hcos hsin 0
  have hsad' : saddleAmplitude ω A R ≤
      Real.sqrt (A + R) *
        (z₀ / Real.sqrt (quadEnvelope ω A B C (shiftedStroboscopicTime ω φ 0))) := by
    rw [hα0, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hAR).ne']
    exact hsad.le
  exact existsUnique_global_bounded_of_subcritical hω hA hI_lt hsad'

/-! ### 2. Sharp Boundary Orbits: Hyperbolic Saddle Equilibrium and `sech^2` Homoclinic -/

/-- Exact hyperbolic saddle equilibrium trajectory at `z_0 = z_sad(ω) = -ω^2 (A - R)(A + R)^{3/2}`
and `p(t_0) = 0`: in normalized Courant–Snyder coordinates `(u, v) ≡ (-K, 0)` with
`K = ω^2 (A^2 - R^2)`, yielding the globally bounded physical trajectory
`z(t) = -K √(α_2(t))`. -/
theorem global_bounded_at_saddleAmplitude {ω A B C φ : ℝ}
    (hω : 0 < ω) (hA : modAmplitude B C < A)
    (hcos : Real.cos φ * modAmplitude B C = B) (hsin : Real.sin φ * modAmplitude B C = C) :
    ∃! z : ℝ → ℝ,
      IsGlobalQuadOscillatorSol ω A B C (shiftedStroboscopicTime ω φ 0)
        (saddleAmplitude ω A (modAmplitude B C)) 0 z ∧
      Bornology.IsBounded (Set.range z) := by
  set R := modAmplitude B C
  set t₀ := shiftedStroboscopicTime ω φ 0
  set K := ω ^ 2 * (A ^ 2 - R ^ 2)
  have hR : 0 ≤ R := modAmplitude_nonneg B C
  have hAR : 0 < A + R := by linarith
  have hs_pos : 0 < Real.sqrt (A + R) := Real.sqrt_pos.mpr hAR
  let x : ℝ → ℝ × ℝ := fun _ ↦ (-K, 0)
  have hx0 : x 0 = courantState ω A B C t₀ (saddleAmplitude ω A R) 0 := by
    rw [courantState_apply, quadEnvelope_shiftedStroboscopicTime hω.ne' hcos hsin 0,
      deriv_quadEnvelope_shiftedStroboscopicTime hω.ne' hcos hsin 0]
    ext
    · change -K = saddleAmplitude ω A R / Real.sqrt (A + R)
      rw [saddleAmplitude_eq, eq_div_iff hs_pos.ne']
      have hpow : (A + R) ^ (3 / 2 : ℝ) = (A + R) * Real.sqrt (A + R) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hAR.le (by norm_num)]
        norm_num
      rw [hpow]; dsimp [K]; ring
    · simp [x]
  have hxd : ∀ τ : ℝ, HasDerivAt x (autonomousQuadField K (x τ)) τ := by
    intro τ
    convert hasDerivAt_const τ ((-K, 0) : ℝ × ℝ) using 1
    ext <;> simp [x, autonomousQuadField_apply]
    ring
  let z : ℝ → ℝ := fun t ↦ (invCourantState ω A B C t (x (courantPhase ω A B C t₀ t))).1
  have hz_sol : IsGlobalQuadOscillatorSol ω A B C t₀ (saddleAmplitude ω A R) 0 z :=
    (isGlobalQuadOscillatorSol_of_autonomous hA hx0 hxd).1
  have hz_bdd : Bornology.IsBounded (Set.range z) := by
    refine Metric.isBounded_closedBall (x := (0 : ℝ)) (r := |K| * Real.sqrt (A + R)).subset ?_
    rintro _ ⟨t, rfl⟩
    have hα_pos : 0 < quadEnvelope ω A B C t := quadEnvelope_pos hA t
    have hα_le : Real.sqrt (quadEnvelope ω A B C t) ≤ Real.sqrt (A + R) :=
      Real.sqrt_le_sqrt (quadEnvelope_le_add_modAmplitude ω A B C t)
    simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, z, invCourantState_apply, x,
      abs_mul, abs_neg, abs_of_pos (Real.sqrt_pos.mpr hα_pos)]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hα_le (abs_nonneg K)
  exact ⟨z, ⟨hz_sol, hz_bdd⟩, fun z' ⟨hz'_sol, _⟩ ↦ hz'_sol.eq hA hz_sol⟩

/-- Explicit homoclinic separatrix orbit on the stability boundary `z_0 = z_crit(ω)`:
in normalized Courant–Snyder coordinates,
`u(τ) = -K + (3K/2) sech^2(√K τ / 2)` with `K = ω^2 (A^2 - R^2) > 0` solves `u'' + K u + u^2 = 0`
with `u(0) = K/2` (`z(t_0) = z_crit(ω)`), `u'(0) = 0` (`p(t_0) = 0`), and `|u(τ)| ≤ K`, yielding a
unique globally bounded solution on `ℝ` right on the critical threshold. -/
theorem global_bounded_at_criticalAmplitude {ω A B C φ : ℝ}
    (hω : 0 < ω) (hA : modAmplitude B C < A)
    (hcos : Real.cos φ * modAmplitude B C = B) (hsin : Real.sin φ * modAmplitude B C = C) :
    ∃! z : ℝ → ℝ,
      IsGlobalQuadOscillatorSol ω A B C (shiftedStroboscopicTime ω φ 0)
        (criticalAmplitude ω A (modAmplitude B C)) 0 z ∧
      Bornology.IsBounded (Set.range z) := by
  set R := modAmplitude B C
  set t₀ := shiftedStroboscopicTime ω φ 0
  set K := ω ^ 2 * (A ^ 2 - R ^ 2)
  have hR : 0 ≤ R := modAmplitude_nonneg B C
  have hAR : 0 < A + R := by linarith
  have hAmR : 0 < A - R := by linarith
  have hK_pos : 0 < K := by dsimp [K]; nlinarith [sq_pos_of_pos hω, mul_pos hAR hAmR]
  have hsK_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK_pos
  have hsqK : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK_pos.le
  let a := Real.sqrt K / 2
  let u_hom : ℝ → ℝ := fun τ ↦ -K + (3 * K / 2) * (Real.cosh (a * τ))⁻¹ ^ 2
  let v_hom : ℝ → ℝ := fun τ ↦
    -(3 * K * Real.sqrt K / 2) * Real.sinh (a * τ) * (Real.cosh (a * τ))⁻¹ ^ 3
  let x : ℝ → ℝ × ℝ := fun τ ↦ (u_hom τ, v_hom τ)
  have hs_pos : 0 < Real.sqrt (A + R) := Real.sqrt_pos.mpr hAR
  have hx0 : x 0 = courantState ω A B C t₀ (criticalAmplitude ω A R) 0 := by
    rw [courantState_apply, quadEnvelope_shiftedStroboscopicTime hω.ne' hcos hsin 0,
      deriv_quadEnvelope_shiftedStroboscopicTime hω.ne' hcos hsin 0]
    ext
    · dsimp only [x, u_hom]
      rw [mul_zero, Real.cosh_zero]
      change -K + 3 * K / 2 * 1⁻¹ ^ 2 = criticalAmplitude ω A R / Real.sqrt (A + R)
      rw [inv_one, one_pow, mul_one, criticalAmplitude_apply, eq_div_iff hs_pos.ne']
      have hpow : (A + R) ^ (3 / 2 : ℝ) = (A + R) * Real.sqrt (A + R) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hAR.le (by norm_num)]
        norm_num
      rw [hpow]; dsimp [K]; ring
    · simp [x, v_hom]
  have hxd : ∀ τ : ℝ, HasDerivAt x (autonomousQuadField K (x τ)) τ := by
    intro τ
    have hlin : HasDerivAt (fun s : ℝ ↦ a * s) a τ := by
      simpa using (hasDerivAt_id' τ).const_mul a
    have hc : HasDerivAt (fun s : ℝ ↦ Real.cosh (a * s)) (Real.sinh (a * τ) * a) τ :=
      (Real.hasDerivAt_cosh (a * τ)).comp τ hlin
    have hs : HasDerivAt (fun s : ℝ ↦ Real.sinh (a * s)) (Real.cosh (a * τ) * a) τ :=
      (Real.hasDerivAt_sinh (a * τ)).comp τ hlin
    have hc_ne : Real.cosh (a * τ) ≠ 0 := (Real.cosh_pos (a * τ)).ne'
    have hc_inv : HasDerivAt (fun s : ℝ ↦ (Real.cosh (a * s))⁻¹)
        (-(Real.sinh (a * τ) * a) / Real.cosh (a * τ) ^ 2) τ := hc.inv hc_ne
    have hu_d : HasDerivAt u_hom (v_hom τ) τ := by
      refine (((hc_inv.pow 2).const_mul (3 * K / 2)).const_add (-K)).congr_deriv ?_
      have hc_ne' : Real.cosh (Real.sqrt K * τ * (1 / 2)) ≠ 0 := by
        convert hc_ne using 2; dsimp only [a]; ring
      simp only [inv_pow]
      dsimp only [a, v_hom]
      field_simp [hc_ne']
      ring
    have hv_d : HasDerivAt v_hom (-K * u_hom τ - u_hom τ ^ 2) τ := by
      refine ((hs.const_mul (-(3 * K * Real.sqrt K / 2))).mul (hc_inv.pow 3)).congr_deriv ?_
      have hc_ne' : Real.cosh (Real.sqrt K * τ * (1 / 2)) ≠ 0 := by
        convert hc_ne using 2; dsimp only [a]; ring
      have hcs : Real.sinh (Real.sqrt K * τ * (1 / 2)) ^ 2 =
          Real.cosh (Real.sqrt K * τ * (1 / 2)) ^ 2 - 1 := by
        linarith [Real.cosh_sq_sub_sinh_sq (Real.sqrt K * τ * (1 / 2))]
      simp only [Pi.pow_apply, inv_pow]
      dsimp only [a, u_hom]
      field_simp [hc_ne']
      ring_nf
      simp only [hsqK, hcs]
      ring
    exact hu_d.prodMk hv_d
  let z : ℝ → ℝ := fun t ↦ (invCourantState ω A B C t (x (courantPhase ω A B C t₀ t))).1
  have hz_sol : IsGlobalQuadOscillatorSol ω A B C t₀ (criticalAmplitude ω A R) 0 z :=
    (isGlobalQuadOscillatorSol_of_autonomous hA hx0 hxd).1
  have hz_bdd : Bornology.IsBounded (Set.range z) := by
    refine Metric.isBounded_closedBall (x := (0 : ℝ)) (r := K * Real.sqrt (A + R)).subset ?_
    rintro _ ⟨t, rfl⟩
    set τ := courantPhase ω A B C t₀ t
    have hc_ge1 : 1 ≤ Real.cosh (a * τ) := Real.one_le_cosh (a * τ)
    have hinv_le1 : (Real.cosh (a * τ))⁻¹ ^ 2 ≤ 1 := by
      have h0 : 0 ≤ (Real.cosh (a * τ))⁻¹ := inv_nonneg.mpr (zero_le_one.trans hc_ge1)
      have h1 : (Real.cosh (a * τ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc_ge1
      nlinarith
    have hinv_nonneg : 0 ≤ (Real.cosh (a * τ))⁻¹ ^ 2 := sq_nonneg _
    have hu_abs : |u_hom τ| ≤ K := by
      refine abs_le.mpr ⟨?_, ?_⟩ <;> dsimp only [u_hom] <;> nlinarith
    have hα_pos : 0 < quadEnvelope ω A B C t := quadEnvelope_pos hA t
    have hα_le : Real.sqrt (quadEnvelope ω A B C t) ≤ Real.sqrt (A + R) :=
      Real.sqrt_le_sqrt (quadEnvelope_le_add_modAmplitude ω A B C t)
    simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, z, invCourantState_apply, x,
      abs_mul, abs_of_pos (Real.sqrt_pos.mpr hα_pos)]
    rw [mul_comm K]
    exact mul_le_mul hα_le hu_abs (abs_nonneg _) hs_pos.le
  exact ⟨z, ⟨hz_sol, hz_bdd⟩, fun z' ⟨hz'_sol, _⟩ ↦ hz'_sol.eq hA hz_sol⟩

/-! ### 3. Supercritical Escape and Finite-Time Blow-Up -/

private lemma energy_eq_along_global {K : ℝ} {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol (autonomousQuadField K) Set.univ x₀ x)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    (x τ).2 ^ 2 + K * (x τ).1 ^ 2 + (2 / 3 : ℝ) * (x τ).1 ^ 3 = autonomousQuadEnergy K x₀ := by
  have heq := autonomousQuadEnergy_eq_on_convex (convex_Ici 0)
    (fun s hs ↦ hx.hasDerivWithinAt hs) hτ (le_rfl : (0 : ℝ) ≤ 0)
  rw [hx.apply_zero] at heq
  simpa only [autonomousQuadEnergy_apply] using heq

private lemma finite_blowup_of_left_of_saddle_neg_vel {K : ℝ} {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hK : 0 < K) (hx : ODE.IsGlobalForwardODESol (autonomousQuadField K) Set.univ x₀ x)
    {τ₁ : ℝ} (hτ₁ : 0 ≤ τ₁) (hu₁ : (x τ₁).1 < -K) (hv₁ : (x τ₁).2 < 0) : False := by
  have hu_cont : ContinuousOn (fun s ↦ (x s).1) (Set.Ici 0) :=
    continuous_fst.comp_continuousOn hx.continuousOn
  have hv_cont : ContinuousOn (fun s ↦ (x s).2) (Set.Ici 0) :=
    continuous_snd.comp_continuousOn hx.continuousOn
  have hu_d : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt (fun r ↦ (x r).1) (x s).2 (Set.Ici 0) s :=
    fun s hs ↦ (hx.hasDerivWithinAt hs).fst
  have hv_d : ∀ s : ℝ, 0 ≤ s →
      HasDerivWithinAt (fun r ↦ (x r).2) (-K * (x s).1 - (x s).1 ^ 2) (Set.Ici 0) s :=
    fun s hs ↦ (hx.hasDerivWithinAt hs).snd
  have hu_lt_negK : ∀ τ : ℝ, τ₁ ≤ τ → (x τ).1 < -K := by
    by_contra hall; push Not at hall
    obtain ⟨τ_bad, hτ_bad, hu_bad⟩ := hall
    let Bset : Set ℝ := {s ∈ Set.Ici τ₁ | -K ≤ (x s).1}
    have hB_closed : IsClosed Bset := by
      have hsub : Bset = Set.Ici τ₁ ∩ {s ∈ Set.Ici 0 | -K ≤ (x s).1} := by
        ext s; simp only [Bset, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ici]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ⟨hτ₁.trans h1, h2⟩⟩, fun ⟨h1, ⟨_, h2⟩⟩ ↦ ⟨h1, h2⟩⟩
      rw [hsub]
      exact isClosed_Ici.inter (hu_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici)
    have hB_ne : Bset.Nonempty := ⟨τ_bad, hτ_bad, hu_bad⟩
    have hB_bdd : BddBelow Bset := ⟨τ₁, fun _ hs ↦ hs.1⟩
    set τ_star := sInf Bset
    have hτ_star_mem : τ_star ∈ Bset := hB_closed.csInf_mem hB_ne hB_bdd
    have hτ₁_lt : τ₁ < τ_star := by
      rcases hτ_star_mem.1.eq_or_lt with heq | hlt
      · rw [← heq] at hτ_star_mem; linarith [hτ_star_mem.2]
      · exact hlt
    have hu_lt_ico : ∀ s ∈ Set.Ico τ₁ τ_star, (x s).1 < -K := by
      intro s hs
      by_contra hge; push Not at hge
      exact (csInf_le hB_bdd ⟨hs.1, hge⟩).not_gt hs.2
    have hv_anti : AntitoneOn (fun s ↦ (x s).2) (Set.Icc τ₁ τ_star) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc τ₁ τ_star)
        (hv_cont.mono fun s hs ↦ hτ₁.trans hs.1)
        (fun s hs ↦ (hv_d s (hτ₁.trans (interior_subset hs).1)).differentiableWithinAt.mono
          (interior_subset.trans fun r hr ↦ hτ₁.trans hr.1))
        fun s hs ↦ ?_
      rw [interior_Icc] at hs
      rw [((hv_d s (hτ₁.trans hs.1.le)).hasDerivAt (Ici_mem_nhds (lt_of_le_of_lt hτ₁ hs.1))).deriv]
      have hus := hu_lt_ico s ⟨hs.1.le, hs.2⟩
      nlinarith
    have hu_anti : AntitoneOn (fun s ↦ (x s).1) (Set.Icc τ₁ τ_star) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc τ₁ τ_star)
        (hu_cont.mono fun s hs ↦ hτ₁.trans hs.1)
        (fun s hs ↦ (hu_d s (hτ₁.trans (interior_subset hs).1)).differentiableWithinAt.mono
          (interior_subset.trans fun r hr ↦ hτ₁.trans hr.1))
        fun s hs ↦ ?_
      rw [interior_Icc] at hs
      rw [((hu_d s (hτ₁.trans hs.1.le)).hasDerivAt (Ici_mem_nhds (lt_of_le_of_lt hτ₁ hs.1))).deriv]
      have hvs := hv_anti ⟨le_rfl, hτ₁_lt.le⟩ ⟨hs.1.le, hs.2.le⟩ hs.1.le
      linarith
    have := hu_anti ⟨le_rfl, hτ₁_lt.le⟩ ⟨hτ₁_lt.le, le_rfl⟩ hτ₁_lt.le
    linarith [hτ_star_mem.2]
  have hv_anti_all : AntitoneOn (fun s ↦ (x s).2) (Set.Ici τ₁) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici τ₁)
      (hv_cont.mono fun _ hs ↦ hτ₁.trans hs)
      (fun s hs ↦ (hv_d s (hτ₁.trans (interior_subset hs))).differentiableWithinAt.mono
        (interior_subset.trans fun _ hr ↦ hτ₁.trans hr))
      fun s hs ↦ ?_
    rw [interior_Ici] at hs
    rw [((hv_d s (hτ₁.trans hs.le)).hasDerivAt (Ici_mem_nhds (lt_of_le_of_lt hτ₁ hs))).deriv]
    have hus := hu_lt_negK s hs.le
    nlinarith
  have hv_le_all : ∀ τ : ℝ, τ₁ ≤ τ → (x τ).2 ≤ (x τ₁).2 :=
    fun τ hτ ↦ hv_anti_all le_rfl hτ hτ
  have hu_lin_bound : ∀ τ : ℝ, τ₁ ≤ τ → (x τ).1 ≤ (x τ₁).1 + (x τ₁).2 * (τ - τ₁) := by
    intro τ hτ
    rcases hτ.eq_or_lt with rfl | hlt
    · simp
    · obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (fun s ↦ (x s).1) (fun s ↦ (x s).2) hlt
        (hu_cont.mono fun r (hr : r ∈ Set.Icc τ₁ τ) ↦ hτ₁.trans hr.1)
        fun s hs ↦ (hu_d s (hτ₁.trans hs.1.le)).hasDerivAt
          (Ici_mem_nhds (lt_of_le_of_lt hτ₁ hs.1))
      have hvc := hv_le_all c hc.1.le
      have hmul : (x τ).1 - (x τ₁).1 = (x c).2 * (τ - τ₁) := by
        rw [hce, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
      nlinarith
  set E₀ := autonomousQuadEnergy K x₀
  set M := max (6 * K + 1) (6 * |E₀| + 1)
  have hM_pos : 0 < M := by linarith [le_max_left (6 * K + 1) (6 * |E₀| + 1)]
  let τ₂ := max τ₁ (τ₁ + ((x τ₁).1 + M) / (-(x τ₁).2))
  have hτ₁_le_τ₂ : τ₁ ≤ τ₂ := le_max_left _ _
  have hw_ge_M : ∀ τ : ℝ, τ₂ ≤ τ → M ≤ -(x τ).1 := by
    intro τ hτ
    have h1 := hu_lin_bound τ (hτ₁_le_τ₂.trans hτ)
    have h2 : τ₁ + ((x τ₁).1 + M) / (-(x τ₁).2) ≤ τ := (le_max_right _ _).trans hτ
    have hneg_v : 0 < -(x τ₁).2 := neg_pos.mpr hv₁
    have h3 : (x τ₁).1 + M ≤ -(x τ₁).2 * (τ - τ₁) := by
      rw [mul_comm]
      exact (div_le_iff₀ hneg_v).mp (by linarith : ((x τ₁).1 + M) / (-(x τ₁).2) ≤ τ - τ₁)
    linarith
  let w : ℝ → ℝ := fun τ ↦ -(x τ).1
  let g : ℝ → ℝ := fun τ ↦ (Real.sqrt (w τ))⁻¹
  have hg_pos : ∀ τ : ℝ, τ₂ ≤ τ → 0 < g τ := by
    intro τ hτ
    have hw1 : 1 ≤ w τ := by
      have := hw_ge_M τ hτ
      have := le_max_left (6 * K + 1) (6 * |E₀| + 1)
      dsimp only [w]; linarith
    exact inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hg_slope : ∀ τ : ℝ, τ₂ ≤ τ →
      HasDerivWithinAt g (-(1 / 2 : ℝ) * (-(x τ).2) / (w τ * Real.sqrt (w τ))) (Set.Ici τ₂) τ ∧
      -(1 / 2 : ℝ) * (-(x τ).2) / (w τ * Real.sqrt (w τ)) ≤ -(1 / (2 * Real.sqrt 3)) := by
    intro τ hτ
    have hwM := hw_ge_M τ hτ
    have hw1 : 1 ≤ w τ := by
      have := le_max_left (6 * K + 1) (6 * |E₀| + 1)
      dsimp only [w]; linarith
    have hw_pos : 0 < w τ := by linarith
    have hsw_pos : 0 < Real.sqrt (w τ) := Real.sqrt_pos.mpr hw_pos
    have hsw_sq : Real.sqrt (w τ) ^ 2 = w τ := Real.sq_sqrt hw_pos.le
    have hw_d : HasDerivWithinAt w (-(x τ).2) (Set.Ici τ₂) τ :=
      ((hu_d τ (hτ₁.trans (hτ₁_le_τ₂.trans hτ))).mono fun _ hr ↦ hτ₁.trans (hτ₁_le_τ₂.trans hr)).neg
    have hsw_d : HasDerivWithinAt (fun s ↦ Real.sqrt (w s))
        (-(x τ).2 / (2 * Real.sqrt (w τ))) (Set.Ici τ₂) τ :=
      hw_d.sqrt hw_pos.ne'
    have hg_d : HasDerivWithinAt g (-(1 / 2 : ℝ) * (-(x τ).2) / (w τ * Real.sqrt (w τ)))
        (Set.Ici τ₂) τ := by
      refine (hsw_d.inv hsw_pos.ne').congr_deriv ?_
      field_simp [hsw_pos.ne', hw_pos.ne']
      rw [hsw_sq]
    refine ⟨hg_d, ?_⟩
    have hE := energy_eq_along_global hx (hτ₁.trans (hτ₁_le_τ₂.trans hτ))
    have hE_w : (-(x τ).2) ^ 2 = E₀ - K * w τ ^ 2 + (2 / 3 : ℝ) * w τ ^ 3 := by
      dsimp only [w]; linarith [show (- (x τ).1) ^ 2 = (x τ).1 ^ 2 by ring,
        show (- (x τ).1) ^ 3 = -(x τ).1 ^ 3 by ring, show (-(x τ).2) ^ 2 = (x τ).2 ^ 2 by ring]
    have hw_6K : 6 * K ≤ w τ := by
      have := le_max_left (6 * K + 1) (6 * |E₀| + 1)
      dsimp only [w]; linarith
    have hw_6E : 6 * |E₀| ≤ w τ := by
      have := le_max_right (6 * K + 1) (6 * |E₀| + 1)
      dsimp only [w]; linarith
    have hw_cub : (1 / 3 : ℝ) * w τ ^ 3 ≤ (-(x τ).2) ^ 2 := by
      have hK_cub : K * w τ ^ 2 ≤ (1 / 6 : ℝ) * w τ ^ 3 := by nlinarith [sq_nonneg (w τ)]
      have hE_cub : |E₀| ≤ (1 / 6 : ℝ) * w τ ^ 3 := by
        have hw_le_cub : w τ ≤ w τ ^ 3 := by nlinarith [sq_nonneg (w τ)]
        linarith [abs_nonneg E₀]
      have hE_low : -|E₀| ≤ E₀ := neg_abs_le E₀
      linarith
    have hneg_v_pos : 0 < -(x τ).2 :=
      neg_pos.mpr (lt_of_le_of_lt (hv_le_all τ (hτ₁_le_τ₂.trans hτ)) hv₁)
    have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hbound_v : (1 / Real.sqrt 3) * (w τ * Real.sqrt (w τ)) ≤ -(x τ).2 := by
      refine (sq_le_sq₀ (by positivity) hneg_v_pos.le).mp ?_
      have hsq3 : (1 / Real.sqrt 3) ^ 2 = (1 / 3 : ℝ) := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      have hsq_prod : (w τ * Real.sqrt (w τ)) ^ 2 = w τ ^ 3 := by
        calc (w τ * Real.sqrt (w τ)) ^ 2 = w τ ^ 2 * Real.sqrt (w τ) ^ 2 := by ring
          _ = w τ ^ 2 * w τ := by rw [hsw_sq]
          _ = w τ ^ 3 := by ring
      calc ((1 / Real.sqrt 3) * (w τ * Real.sqrt (w τ))) ^ 2 =
            (1 / Real.sqrt 3) ^ 2 * (w τ * Real.sqrt (w τ)) ^ 2 := by ring
        _ = (1 / 3 : ℝ) * w τ ^ 3 := by rw [hsq3, hsq_prod]
        _ ≤ (-(x τ).2) ^ 2 := hw_cub
    have hden_pos : 0 < w τ * Real.sqrt (w τ) := mul_pos hw_pos hsw_pos
    rw [div_le_iff₀ hden_pos]
    calc -(1 / 2 : ℝ) * (-(x τ).2) ≤ -(1 / 2 : ℝ) * ((1 / Real.sqrt 3) * (w τ * Real.sqrt (w τ))) :=
          by linarith
      _ = -(1 / (2 * Real.sqrt 3)) * (w τ * Real.sqrt (w τ)) := by field_simp [hs3_pos.ne']
  let T_end := τ₂ + 2 * Real.sqrt 3 * g τ₂ + 1
  have hT_gt : τ₂ < T_end := by
    have : 0 < 2 * Real.sqrt 3 * g τ₂ := mul_pos (by positivity) (hg_pos τ₂ le_rfl)
    dsimp only [T_end]; linarith
  have hg_cont : ContinuousOn g (Set.Icc τ₂ T_end) := by
    refine ContinuousOn.inv₀ (ContinuousOn.sqrt ?_) fun s hs ↦ ?_
    · exact (hu_cont.mono fun r (hr : r ∈ Set.Icc τ₂ T_end) ↦
        hτ₁.trans (hτ₁_le_τ₂.trans hr.1)).neg
    · have hw1 : 1 ≤ w s := by
        have := hw_ge_M s hs.1
        have := le_max_left (6 * K + 1) (6 * |E₀| + 1)
        dsimp only [w]; linarith
      exact (Real.sqrt_pos.mpr (by linarith)).ne'
  obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope g
    (fun s ↦ -(1 / 2 : ℝ) * (-(x s).2) / (w s * Real.sqrt (w s))) hT_gt hg_cont
    fun s (hs : s ∈ Set.Ioo τ₂ T_end) ↦ (hg_slope s hs.1.le).1.hasDerivAt (Ici_mem_nhds hs.1)
  have hsl := (hg_slope c hc.1.le).2
  have hdiff : g T_end - g τ₂ =
      (-(1 / 2 : ℝ) * (-(x c).2) / (w c * Real.sqrt (w c))) * (T_end - τ₂) := by
    rw [hce, div_mul_cancel₀ _ (sub_ne_zero.mpr hT_gt.ne')]
  have hT_sub : T_end - τ₂ = 2 * Real.sqrt 3 * g τ₂ + 1 := by dsimp only [T_end]; ring
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hg_end_le : g T_end ≤ -(1 / (2 * Real.sqrt 3)) := by
    have hmul : (-(1 / 2 : ℝ) * (-(x c).2) / (w c * Real.sqrt (w c))) * (T_end - τ₂) ≤
        -(1 / (2 * Real.sqrt 3)) * (T_end - τ₂) :=
      mul_le_mul_of_nonneg_right hsl (sub_pos.mpr hT_gt).le
    rw [hT_sub] at hmul
    have hcancel : -(1 / (2 * Real.sqrt 3)) * (2 * Real.sqrt 3 * g τ₂ + 1) =
        -g τ₂ - 1 / (2 * Real.sqrt 3) := by field_simp [hs3_pos.ne']; ring
    linarith
  linarith [hg_pos T_end hT_gt.le, show (0 : ℝ) < 1 / (2 * Real.sqrt 3) by positivity]

private lemma exists_left_of_saddle_neg_vel {K : ℝ} {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hK : 0 < K) (hx : ODE.IsGlobalForwardODESol (autonomousQuadField K) Set.univ x₀ x)
    (hsuper : (1 / 3 : ℝ) * K ^ 3 < autonomousQuadEnergy K x₀ ∨
      (autonomousQuadEnergy K x₀ < (1 / 3 : ℝ) * K ^ 3 ∧ x₀.1 < -K) ∨
      (autonomousQuadEnergy K x₀ = (1 / 3 : ℝ) * K ^ 3 ∧ x₀.1 < -K ∧ x₀.2 ≤ 0)) :
    ∃ τ₁ : ℝ, 0 ≤ τ₁ ∧ (x τ₁).1 < -K ∧ (x τ₁).2 < 0 := by
  set E₀ := autonomousQuadEnergy K x₀
  have hu_cont : ContinuousOn (fun s ↦ (x s).1) (Set.Ici 0) :=
    continuous_fst.comp_continuousOn hx.continuousOn
  have hv_cont : ContinuousOn (fun s ↦ (x s).2) (Set.Ici 0) :=
    continuous_snd.comp_continuousOn hx.continuousOn
  have hu_d : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt (fun r ↦ (x r).1) (x s).2 (Set.Ici 0) s :=
    fun s hs ↦ (hx.hasDerivWithinAt hs).fst
  have hv_d : ∀ s : ℝ, 0 ≤ s →
      HasDerivWithinAt (fun r ↦ (x r).2) (-K * (x s).1 - (x s).1 ^ 2) (Set.Ici 0) s :=
    fun s hs ↦ (hx.hasDerivWithinAt hs).snd
  have hu_hasDerivAt : ∀ r : ℝ, 0 < r → HasDerivAt (fun s ↦ (x s).1) (x r).2 r :=
    fun r hr ↦ (hu_d r hr.le).hasDerivAt (Ici_mem_nhds hr)
  have hv_hasDerivAt : ∀ r : ℝ, 0 < r →
      HasDerivAt (fun s ↦ (x s).2) (-K * (x r).1 - (x r).1 ^ 2) r :=
    fun r hr ↦ (hv_d r hr.le).hasDerivAt (Ici_mem_nhds hr)
  rcases hsuper with hE_gt | ⟨hE_lt, hu0_lt⟩ | ⟨_, hu0_lt, hv0_le⟩
  · -- Case 1: `E₀ > (1/3) K^3`
    set ε := E₀ - (1 / 3 : ℝ) * K ^ 3
    have hε : 0 < ε := sub_pos.mpr hE_gt
    have hv_lower : ∀ τ : ℝ, 0 ≤ τ → (x τ).1 ≤ K / 2 → Real.sqrt ε ≤ |(x τ).2| := by
      intro τ hτ hu_le
      have hE := energy_eq_along_global hx hτ
      have hpot : K * (x τ).1 ^ 2 + (2 / 3 : ℝ) * (x τ).1 ^ 3 ≤ (1 / 3 : ℝ) * K ^ 3 := by
        have hfac : (1 / 3 : ℝ) * K ^ 3 - (K * (x τ).1 ^ 2 + (2 / 3 : ℝ) * (x τ).1 ^ 3) =
            (2 / 3 : ℝ) * ((x τ).1 + K) ^ 2 * (K / 2 - (x τ).1) := by ring
        have hnn : 0 ≤ (2 / 3 : ℝ) * ((x τ).1 + K) ^ 2 * (K / 2 - (x τ).1) := by
          have : 0 ≤ K / 2 - (x τ).1 := by linarith
          positivity
        linarith
      have hv_sq : ε ≤ (x τ).2 ^ 2 := by dsimp only [ε]; linarith
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hv_sq
    have hex_le_half : ∀ τ₀ : ℝ, 0 ≤ τ₀ → ∃ τ_a : ℝ, τ₀ ≤ τ_a ∧ (x τ_a).1 ≤ K / 2 := by
      intro τ₀ hτ₀
      by_contra hnone; push Not at hnone
      have hv_anti : AntitoneOn (fun s ↦ (x s).2) (Set.Ici τ₀) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici τ₀)
          (hv_cont.mono fun _ hs ↦ hτ₀.trans hs)
          (fun s hs ↦ (hv_d s (hτ₀.trans (interior_subset hs))).differentiableWithinAt.mono
            (interior_subset.trans fun _ hr ↦ hτ₀.trans hr))
          fun s hs ↦ ?_
        rw [interior_Ici] at hs
        rw [(hv_hasDerivAt s (lt_of_le_of_lt hτ₀ hs)).deriv]
        have := hnone s hs.le
        nlinarith
      let τ₁ := τ₀ + (max 0 (x τ₀).2 + 1) / ((3 / 4 : ℝ) * K ^ 2)
      have hK2 : 0 < (3 / 4 : ℝ) * K ^ 2 := by positivity
      have hτ₁_gt : τ₀ < τ₁ := by
        have : 0 < (max 0 (x τ₀).2 + 1) / ((3 / 4 : ℝ) * K ^ 2) :=
          div_pos (by linarith [le_max_left (0 : ℝ) (x τ₀).2]) hK2
        dsimp only [τ₁]; linarith
      obtain ⟨c₁, hc₁, hce₁⟩ := exists_hasDerivAt_eq_slope (fun s ↦ (x s).2)
        (fun s ↦ -K * (x s).1 - (x s).1 ^ 2) hτ₁_gt
        (hv_cont.mono fun _ hs ↦ hτ₀.trans hs.1)
        fun s hs ↦ hv_hasDerivAt s (lt_of_le_of_lt hτ₀ hs.1)
      have huc₁ := hnone c₁ hc₁.1.le
      have hmul₁ : (x τ₁).2 - (x τ₀).2 = (-K * (x c₁).1 - (x c₁).1 ^ 2) * (τ₁ - τ₀) := by
        rw [hce₁, div_mul_cancel₀ _ (sub_ne_zero.mpr hτ₁_gt.ne')]
      have hv_τ₁ : (x τ₁).2 ≤ -1 := by
        have h1 : -K * (x c₁).1 - (x c₁).1 ^ 2 ≤ -(3 / 4 : ℝ) * K ^ 2 := by nlinarith
        have h2 : (-K * (x c₁).1 - (x c₁).1 ^ 2) * (τ₁ - τ₀) ≤
            (-(3 / 4 : ℝ) * K ^ 2) * (τ₁ - τ₀) :=
          mul_le_mul_of_nonneg_right h1 (sub_pos.mpr hτ₁_gt).le
        have h3 : (-(3 / 4 : ℝ) * K ^ 2) * (τ₁ - τ₀) = -(max 0 (x τ₀).2 + 1) := by
          dsimp only [τ₁]; field_simp [hK2.ne']; ring
        linarith [le_max_right (0 : ℝ) (x τ₀).2]
      let τ₂ := τ₁ + ((x τ₁).1 - K / 2) + 1
      have hτ₂_gt : τ₁ < τ₂ := by
        have := hnone τ₁ hτ₁_gt.le
        dsimp only [τ₂]; linarith
      obtain ⟨c₂, hc₂, hce₂⟩ := exists_hasDerivAt_eq_slope (fun s ↦ (x s).1) (fun s ↦ (x s).2)
        hτ₂_gt (hu_cont.mono fun _ hs ↦ hτ₀.trans (hτ₁_gt.le.trans hs.1))
        fun s hs ↦ hu_hasDerivAt s (lt_of_le_of_lt (hτ₀.trans hτ₁_gt.le) hs.1)
      have hvc₂ : (x c₂).2 ≤ -1 :=
        le_trans (hv_anti hτ₁_gt.le (hτ₁_gt.le.trans hc₂.1.le) hc₂.1.le) hv_τ₁
      have hmul₂ : (x τ₂).1 - (x τ₁).1 = (x c₂).2 * (τ₂ - τ₁) := by
        rw [hce₂, div_mul_cancel₀ _ (sub_ne_zero.mpr hτ₂_gt.ne')]
      have := hnone τ₂ (hτ₁_gt.le.trans hτ₂_gt.le)
      have hsub₂ : τ₂ - τ₁ = (x τ₁).1 - K / 2 + 1 := by dsimp only [τ₂]; ring
      rw [hsub₂] at hmul₂
      nlinarith
    have hcross_negK_of_neg_vel : ∀ τ_a : ℝ, 0 ≤ τ_a → (x τ_a).1 ≤ K / 2 → (x τ_a).2 < 0 →
        ∃ τ₁ : ℝ, 0 ≤ τ₁ ∧ (x τ₁).1 < -K ∧ (x τ₁).2 < 0 := by
      intro τ_a hτ_a hu_a hv_a
      by_cases halready : (x τ_a).1 < -K
      · exact ⟨τ_a, hτ_a, halready, hv_a⟩
      push Not at halready
      have hsε_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
      have hstay_le : ∀ s : ℝ, τ_a ≤ s → (x s).1 ≤ K / 2 ∧ (x s).2 ≤ -Real.sqrt ε := by
        intro s hs
        have hv_ne_on : ∀ r ∈ Set.Icc τ_a s, (x r).2 ≠ 0 := by
          by_contra hzero; push Not at hzero
          obtain ⟨r₀, hr₀, hvr₀⟩ := hzero
          let Zset : Set ℝ := {r ∈ Set.Icc τ_a s | (x r).2 = 0}
          have hZ_closed : IsClosed Zset := by
            have hsub : Zset = Set.Icc τ_a s ∩ {r ∈ Set.Ici 0 | (x r).2 = 0} := by
              ext r
              simp only [Zset, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ici]
              exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, hτ_a.trans h1.1, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
            rw [hsub]
            exact isClosed_Icc.inter
              (hv_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton)
          have hZ_ne : Zset.Nonempty := ⟨r₀, hr₀, hvr₀⟩
          have hZ_bdd : BddBelow Zset := ⟨τ_a, fun _ h ↦ h.1.1⟩
          set τ₀ := sInf Zset
          have hτ₀_mem : τ₀ ∈ Zset := hZ_closed.csInf_mem hZ_ne hZ_bdd
          have hτ_a_lt : τ_a < τ₀ := by
            rcases hτ₀_mem.1.1.eq_or_lt with heq | hlt
            · rw [← heq] at hτ₀_mem; linarith [hτ₀_mem.2]
            · exact hlt
          have hu_anti : AntitoneOn (fun r ↦ (x r).1) (Set.Icc τ_a τ₀) := by
            refine antitoneOn_of_deriv_nonpos (convex_Icc τ_a τ₀)
              (hu_cont.mono fun _ h ↦ hτ_a.trans h.1)
              (fun r hr ↦ (hu_d r (hτ_a.trans (interior_subset hr).1)).differentiableWithinAt.mono
                (interior_subset.trans fun _ h ↦ hτ_a.trans h.1))
              fun r hr ↦ ?_
            rw [interior_Icc] at hr
            rw [(hu_hasDerivAt r (lt_of_le_of_lt hτ_a hr.1)).deriv]
            by_contra hpos; push Not at hpos
            obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hr.1.le
              (hv_cont.mono fun _ h ↦ hτ_a.trans h.1) ⟨hv_a.le, by linarith⟩
            exact (csInf_le hZ_bdd ⟨⟨hc.1, (hc.2.trans hr.2.le).trans hτ₀_mem.1.2⟩, hc0⟩).not_gt
              (lt_of_le_of_lt hc.2 hr.2)
          have hu_τ₀_le : (x τ₀).1 ≤ K / 2 :=
            le_trans (hu_anti ⟨le_rfl, hτ_a_lt.le⟩ ⟨hτ_a_lt.le, le_rfl⟩ hτ_a_lt.le) hu_a
          have hlow := hv_lower τ₀ (hτ_a.trans hτ₀_mem.1.1) hu_τ₀_le
          rw [hτ₀_mem.2, abs_zero] at hlow
          linarith
        have hv_neg_on : ∀ r ∈ Set.Icc τ_a s, (x r).2 < 0 := by
          intro r hr
          by_contra hge; push Not at hge
          obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hr.1
            (hv_cont.mono fun _ h ↦ hτ_a.trans h.1) ⟨hv_a.le, by linarith⟩
          exact hv_ne_on c ⟨hc.1, hc.2.trans hr.2⟩ hc0
        have hu_anti : AntitoneOn (fun r ↦ (x r).1) (Set.Icc τ_a s) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc τ_a s)
            (hu_cont.mono fun _ h ↦ hτ_a.trans h.1)
            (fun r hr ↦ (hu_d r (hτ_a.trans (interior_subset hr).1)).differentiableWithinAt.mono
              (interior_subset.trans fun _ h ↦ hτ_a.trans h.1))
            fun r hr ↦ ?_
          rw [interior_Icc] at hr
          rw [(hu_hasDerivAt r (lt_of_le_of_lt hτ_a hr.1)).deriv]
          exact (hv_neg_on r ⟨hr.1.le, hr.2.le⟩).le
        have hus_le : (x s).1 ≤ K / 2 :=
          le_trans (hu_anti ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs) hu_a
        have hlow := hv_lower s (hτ_a.trans hs) hus_le
        rw [abs_of_neg (hv_neg_on s ⟨hs, le_rfl⟩)] at hlow
        exact ⟨hus_le, by linarith⟩
      let τ₁ := τ_a + ((x τ_a).1 + K + 1) / Real.sqrt ε
      have hτ₁_gt : τ_a < τ₁ := by
        have hnum : 0 < (x τ_a).1 + K + 1 := by linarith
        dsimp only [τ₁]; linarith [div_pos hnum hsε_pos]
      have hτ₁_nonneg : 0 ≤ τ₁ := hτ_a.trans hτ₁_gt.le
      obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (fun r ↦ (x r).1) (fun r ↦ (x r).2)
        hτ₁_gt (hu_cont.mono fun _ h ↦ hτ_a.trans h.1)
        fun r hr ↦ hu_hasDerivAt r (lt_of_le_of_lt hτ_a hr.1)
      have hvc : (x c).2 ≤ -Real.sqrt ε := (hstay_le c hc.1.le).2
      have hmul : (x τ₁).1 - (x τ_a).1 = (x c).2 * (τ₁ - τ_a) := by
        rw [hce, div_mul_cancel₀ _ (sub_ne_zero.mpr hτ₁_gt.ne')]
      have hsub : τ₁ - τ_a = ((x τ_a).1 + K + 1) / Real.sqrt ε := by dsimp only [τ₁]; ring
      have hu₁ : (x τ₁).1 < -K := by
        have h1 : (x c).2 * (τ₁ - τ_a) ≤ (-Real.sqrt ε) * (τ₁ - τ_a) :=
          mul_le_mul_of_nonneg_right hvc (sub_pos.mpr hτ₁_gt).le
        rw [hsub] at h1
        have h2 : (-Real.sqrt ε) * (((x τ_a).1 + K + 1) / Real.sqrt ε) = -((x τ_a).1 + K + 1) := by
          field_simp [hsε_pos.ne']
        linarith
      exact ⟨τ₁, hτ₁_nonneg, hu₁,
        lt_of_le_of_lt (hstay_le τ₁ hτ₁_gt.le).2 (neg_lt_zero.mpr hsε_pos)⟩
    obtain ⟨τ_a, hτ_a, hu_a⟩ := hex_le_half 0 le_rfl
    have hva_ne : (x τ_a).2 ≠ 0 := by
      have hlow := hv_lower τ_a hτ_a hu_a
      have hsε : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
      intro h0; rw [h0, abs_zero] at hlow; linarith
    rcases lt_or_gt_of_ne hva_ne with hv_a | hv_a
    · exact hcross_negK_of_neg_vel τ_a hτ_a hu_a hv_a
    · have hsε_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
      have hex_gt_half : ∃ τ_b : ℝ, τ_a < τ_b ∧ K / 2 < (x τ_b).1 := by
        by_contra hnone; push Not at hnone
        have hu_le_all : ∀ s : ℝ, τ_a ≤ s → (x s).1 ≤ K / 2 := by
          intro s hs
          rcases hs.eq_or_lt with rfl | hlt
          · exact hu_a
          · exact hnone s hlt
        have hv_pos_on : ∀ r : ℝ, τ_a ≤ r → Real.sqrt ε ≤ (x r).2 := by
          intro r hr
          have hv_ne : ∀ s ∈ Set.Icc τ_a r, (x s).2 ≠ 0 := by
            intro s hs h0
            have hlow := hv_lower s (hτ_a.trans hs.1) (hu_le_all s hs.1)
            rw [h0, abs_zero] at hlow; linarith
          have hv_pos : 0 < (x r).2 := by
            by_contra hle; push Not at hle
            obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hr
              (hv_cont.mono fun _ h ↦ hτ_a.trans h.1) ⟨hle, hv_a.le⟩
            exact hv_ne c hc hc0
          have hlow := hv_lower r (hτ_a.trans hr) (hu_le_all r hr)
          rwa [abs_of_pos hv_pos] at hlow
        let τ_b := τ_a + (K / 2 - (x τ_a).1 + 1) / Real.sqrt ε
        have hτ_b_gt : τ_a < τ_b := by
          have : 0 < (K / 2 - (x τ_a).1 + 1) / Real.sqrt ε := div_pos (by linarith) hsε_pos
          dsimp only [τ_b]; linarith
        obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (fun r ↦ (x r).1) (fun r ↦ (x r).2)
          hτ_b_gt (hu_cont.mono fun _ h ↦ hτ_a.trans h.1)
          fun r hr ↦ hu_hasDerivAt r (lt_of_le_of_lt hτ_a hr.1)
        have hvc := hv_pos_on c hc.1.le
        have hmul : (x τ_b).1 - (x τ_a).1 = (x c).2 * (τ_b - τ_a) := by
          rw [hce, div_mul_cancel₀ _ (sub_ne_zero.mpr hτ_b_gt.ne')]
        have hsub : τ_b - τ_a = (K / 2 - (x τ_a).1 + 1) / Real.sqrt ε := by dsimp only [τ_b]; ring
        have h1 : Real.sqrt ε * (τ_b - τ_a) ≤ (x c).2 * (τ_b - τ_a) :=
          mul_le_mul_of_nonneg_right hvc (sub_pos.mpr hτ_b_gt).le
        rw [hsub] at h1
        have h2 : Real.sqrt ε * ((K / 2 - (x τ_a).1 + 1) / Real.sqrt ε) =
            K / 2 - (x τ_a).1 + 1 := by
          field_simp [hsε_pos.ne']
        linarith [hnone τ_b hτ_b_gt]
      obtain ⟨τ_b, hτ_ab, hu_b⟩ := hex_gt_half
      obtain ⟨τ_c, hτ_bc, hu_c⟩ := hex_le_half τ_b (hτ_a.trans hτ_ab.le)
      let Dset : Set ℝ := {r ∈ Set.Icc τ_b τ_c | (x r).1 ≤ K / 2}
      have hD_closed : IsClosed Dset := by
        have hsub : Dset = Set.Icc τ_b τ_c ∩ {r ∈ Set.Ici 0 | (x r).1 ≤ K / 2} := by
          ext r
          simp only [Dset, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ici]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, hτ_a.trans (hτ_ab.le.trans h1.1), h2⟩,
            fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
        rw [hsub]
        exact isClosed_Icc.inter
          (hu_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic)
      have hD_ne : Dset.Nonempty := ⟨τ_c, ⟨hτ_bc, le_rfl⟩, hu_c⟩
      have hD_bdd : BddBelow Dset := ⟨τ_b, fun _ h ↦ h.1.1⟩
      set τ_d := sInf Dset
      have hτ_d_mem : τ_d ∈ Dset := hD_closed.csInf_mem hD_ne hD_bdd
      have hτ_bd_lt : τ_b < τ_d := by
        rcases hτ_d_mem.1.1.eq_or_lt with heq | hlt
        · rw [← heq] at hτ_d_mem; linarith [hτ_d_mem.2, hu_b]
        · exact hlt
      have hu_gt_ico : ∀ r ∈ Set.Ico τ_b τ_d, K / 2 < (x r).1 := by
        intro r hr
        by_contra hle; push Not at hle
        exact (csInf_le hD_bdd ⟨⟨hr.1, hr.2.le.trans hτ_d_mem.1.2⟩, hle⟩).not_gt hr.2
      have hv_anti_bd : AntitoneOn (fun r ↦ (x r).2) (Set.Icc τ_b τ_d) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc τ_b τ_d)
          (hv_cont.mono fun _ h ↦ hτ_a.trans (hτ_ab.le.trans h.1))
          (fun r hr ↦ (hv_d r (hτ_a.trans (hτ_ab.le.trans
            (interior_subset hr).1))).differentiableWithinAt.mono
            (interior_subset.trans fun _ h ↦ hτ_a.trans (hτ_ab.le.trans h.1)))
          fun r hr ↦ ?_
        rw [interior_Icc] at hr
        rw [(hv_hasDerivAt r (lt_of_le_of_lt (hτ_a.trans hτ_ab.le) hr.1)).deriv]
        have := hu_gt_ico r ⟨hr.1.le, hr.2⟩
        nlinarith
      obtain ⟨r_m, hr_m, hre_m⟩ := exists_hasDerivAt_eq_slope (fun r ↦ (x r).1) (fun r ↦ (x r).2)
        hτ_bd_lt (hu_cont.mono fun _ h ↦ hτ_a.trans (hτ_ab.le.trans h.1))
        fun r hr ↦ hu_hasDerivAt r (lt_of_le_of_lt (hτ_a.trans hτ_ab.le) hr.1)
      have hvr_neg : (x r_m).2 < 0 := by
        have hmul : (x τ_d).1 - (x τ_b).1 = (x r_m).2 * (τ_d - τ_b) := by
          rw [hre_m, div_mul_cancel₀ _ (sub_ne_zero.mpr hτ_bd_lt.ne')]
        have hpos_dt : 0 < τ_d - τ_b := sub_pos.mpr hτ_bd_lt
        have hneg_du : (x τ_d).1 - (x τ_b).1 < 0 := by linarith [hτ_d_mem.2]
        nlinarith
      have hvd_neg : (x τ_d).2 < 0 :=
        lt_of_le_of_lt (hv_anti_bd ⟨hr_m.1.le, hr_m.2.le⟩ ⟨hτ_bd_lt.le, le_rfl⟩ hr_m.2.le) hvr_neg
      exact hcross_negK_of_neg_vel τ_d (hτ_a.trans (hτ_ab.le.trans hτ_d_mem.1.1))
        hτ_d_mem.2 hvd_neg
  · -- Case 2: `E₀ < (1/3) K^3 ∧ x₀.1 < -K`
    have hu_lt_negK : ∀ τ : ℝ, 0 ≤ τ → (x τ).1 < -K := by
      intro τ hτ
      by_contra hge; push Not at hge
      have hu0_eq : (x 0).1 = x₀.1 := congrArg Prod.fst hx.apply_zero
      obtain ⟨c, hc, hce⟩ := intermediate_value_Icc (a := 0) (b := τ) hτ
        (hu_cont.mono fun _ h ↦ h.1) ⟨by linarith, hge⟩
      dsimp only at hce
      have hEc := energy_eq_along_global hx hc.1
      rw [hce] at hEc
      nlinarith [sq_nonneg (x c).2]
    have hv_anti : AntitoneOn (fun s ↦ (x s).2) (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hv_cont
        (fun s hs ↦ (hv_d s (interior_subset hs)).differentiableWithinAt.mono interior_subset)
        fun s hs ↦ ?_
      rw [interior_Ici] at hs
      rw [(hv_hasDerivAt s hs).deriv]
      have := hu_lt_negK s hs.le
      nlinarith
    by_contra hnone; push Not at hnone
    have hv_nonneg : ∀ τ : ℝ, 0 ≤ τ → 0 ≤ (x τ).2 := fun τ hτ ↦ hnone τ hτ (hu_lt_negK τ hτ)
    have hu_mono : MonotoneOn (fun s ↦ (x s).1) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hu_cont
        (fun s hs ↦ (hu_d s (interior_subset hs)).differentiableWithinAt.mono interior_subset)
        fun s hs ↦ ?_
      rw [interior_Ici] at hs
      rw [(hu_hasDerivAt s hs).deriv]
      exact hv_nonneg s hs.le
    set c_gap := (1 / 3 : ℝ) * K ^ 3 - E₀
    have hc_gap : 0 < c_gap := sub_pos.mpr hE_lt
    set M_gap := K - 2 * x₀.1
    have hM_gap : 0 < M_gap := by dsimp only [M_gap]; linarith
    set δ := Real.sqrt (3 * c_gap / M_gap)
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
    have hv_deriv_bound : ∀ τ : ℝ, 0 ≤ τ → -K * (x τ).1 - (x τ).1 ^ 2 ≤ -K * δ := by
      intro τ hτ
      have hu_ge : x₀.1 ≤ (x τ).1 := by
        simpa [hx.apply_zero] using hu_mono (le_rfl : (0 : ℝ) ≤ 0) hτ hτ
      have hu_lt := hu_lt_negK τ hτ
      have hE := energy_eq_along_global hx hτ
      have hid : (1 / 3 : ℝ) * K ^ 3 - (K * (x τ).1 ^ 2 + (2 / 3 : ℝ) * (x τ).1 ^ 3) =
          (1 / 3 : ℝ) * (K + (x τ).1) ^ 2 * (K - 2 * (x τ).1) := by ring
      have hle_M : (1 / 3 : ℝ) * (K + (x τ).1) ^ 2 * (K - 2 * (x τ).1) ≤
          (1 / 3 : ℝ) * (K + (x τ).1) ^ 2 * M_gap := by
        have : 0 ≤ (1 / 3 : ℝ) * (K + (x τ).1) ^ 2 := by positivity
        dsimp only [M_gap]; nlinarith
      have hgap_le : c_gap ≤ (1 / 3 : ℝ) * (K + (x τ).1) ^ 2 * M_gap := by
        dsimp only [c_gap]; linarith [sq_nonneg (x τ).2]
      have hsq_ge : δ ^ 2 ≤ (-(K + (x τ).1)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity), neg_sq, div_le_iff₀ hM_gap]
        linarith
      have hneg_ge : δ ≤ -(K + (x τ).1) :=
        nonneg_le_nonneg_of_sq_le_sq (by linarith) (by simpa only [sq] using hsq_ge)
      nlinarith
    let τ_end := ((x 0).2 + 1) / (K * δ)
    have hτ_end_pos : 0 < τ_end := by
      have : 0 ≤ (x 0).2 := hv_nonneg 0 le_rfl
      dsimp only [τ_end]; positivity
    obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (fun s ↦ (x s).2)
      (fun s ↦ -K * (x s).1 - (x s).1 ^ 2) hτ_end_pos
      (hv_cont.mono fun _ h ↦ h.1)
      fun s hs ↦ hv_hasDerivAt s hs.1
    have hmul : (x τ_end).2 - (x 0).2 = (-K * (x c).1 - (x c).1 ^ 2) * (τ_end - 0) := by
      rw [hce, div_mul_cancel₀ _ (sub_ne_zero.mpr hτ_end_pos.ne')]
    have h1 : (-K * (x c).1 - (x c).1 ^ 2) * (τ_end - 0) ≤ (-K * δ) * (τ_end - 0) :=
      mul_le_mul_of_nonneg_right (hv_deriv_bound c hc.1.le) (sub_pos.mpr hτ_end_pos).le
    have h2 : (-K * δ) * (τ_end - 0) = -((x 0).2 + 1) := by
      dsimp only [τ_end]; field_simp [hK.ne', hδ_pos.ne']; ring
    linarith [hv_nonneg τ_end hτ_end_pos.le]
  · -- Case 3: `E₀ = (1/3) K^3 ∧ x₀.1 < -K ∧ x₀.2 ≤ 0`
    have hu0' : (x 0).1 < -K := by simpa [hx.apply_zero] using hu0_lt
    have hv0' : (x 0).2 ≤ 0 := by simpa [hx.apply_zero] using hv0_le
    have hvd0 : HasDerivWithinAt (fun s ↦ (x s).2) (-K * (x 0).1 - (x 0).1 ^ 2) (Set.Ici 0) 0 :=
      hv_d 0 le_rfl
    have hvd0' : HasDerivWithinAt (fun s ↦ (x s).2) (-K * (x 0).1 - (x 0).1 ^ 2) (Set.Ioi 0) 0 :=
      hvd0.mono Set.Ioi_subset_Ici_self
    have hvd0_neg : -K * (x 0).1 - (x 0).1 ^ 2 < 0 := by nlinarith
    have hu_ev : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), (x s).1 < -K := by
      have hc0 : ContinuousWithinAt (fun s ↦ (x s).1) (Set.Ioi 0) 0 :=
        (hu_cont 0 le_rfl).mono Set.Ioi_subset_Ici_self
      exact (tendsto_order.mp hc0).2 (-K) hu0'
    have hv_ev : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), (x s).2 < 0 := by
      have hlim : Filter.Tendsto (slope (fun s ↦ (x s).2) 0)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (-K * (x 0).1 - (x 0).1 ^ 2)) := by
        have h := hasDerivWithinAt_iff_tendsto_slope.mp hvd0'
        rwa [Set.sdiff_singleton_eq_self (Set.notMem_Ioi.mpr le_rfl)] at h
      have hlt_ev := (tendsto_order.mp hlim).2 0 hvd0_neg
      filter_upwards [hlt_ev, self_mem_nhdsWithin] with s hs_sl hs_gt
      simp only [slope_def_field, sub_zero] at hs_sl
      have := (div_lt_iff₀ hs_gt).mp hs_sl
      linarith
    obtain ⟨τ₁, hu₁, hv₁, hτ₁_gt⟩ := (hu_ev.and (hv_ev.and self_mem_nhdsWithin)).exists
    exact ⟨τ₁, hτ₁_gt.le, hu₁, hv₁⟩

/-- Nonexistence of global forward solutions for `autonomousQuadField K` (`K > 0`) in the
supercritical regime `E_0 > (1/3) K^3` or outside the saddle barrier `u_0 < -K`. -/
theorem autonomous_supercritical_no_global {K : ℝ} {x₀ : ℝ × ℝ}
    (hK : 0 < K)
    (hsuper : (1 / 3 : ℝ) * K ^ 3 < autonomousQuadEnergy K x₀ ∨
      (autonomousQuadEnergy K x₀ < (1 / 3 : ℝ) * K ^ 3 ∧ x₀.1 < -K) ∨
      (autonomousQuadEnergy K x₀ = (1 / 3 : ℝ) * K ^ 3 ∧ x₀.1 < -K ∧ x₀.2 ≤ 0)) :
    ¬ ∃ x : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (autonomousQuadField K) Set.univ x₀ x := by
  rintro ⟨x, hx⟩
  obtain ⟨τ₁, hτ₁, hu₁, hv₁⟩ := exists_left_of_saddle_neg_vel hK hx hsuper
  exact finite_blowup_of_left_of_saddle_neg_vel hK hx hτ₁ hu₁ hv₁

/-- Finite-time blow-up `u(τ) → -∞` as `τ → T_max⁻` for the autonomous supercritical system. -/
theorem autonomous_supercritical_exists_finite_blowup {K : ℝ} {x₀ : ℝ × ℝ}
    (hK : 0 < K)
    (hsuper : (1 / 3 : ℝ) * K ^ 3 < autonomousQuadEnergy K x₀ ∨
      (autonomousQuadEnergy K x₀ < (1 / 3 : ℝ) * K ^ 3 ∧ x₀.1 < -K) ∨
      (autonomousQuadEnergy K x₀ = (1 / 3 : ℝ) * K ^ 3 ∧ x₀.1 < -K ∧ x₀.2 ≤ 0)) :
    ∃ (T_max : ℝ) (x : ℝ → ℝ × ℝ), 0 < T_max ∧
      ODE.IsForwardODESolIco (autonomousQuadField K) Set.univ x₀ T_max x ∧
      Filter.Tendsto (fun τ ↦ (x τ).1) (nhdsWithin T_max (Set.Iio T_max)) Filter.atBot := by
  rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_univ
      (locallyLipschitzOn_autonomousQuadField K) (Set.mem_univ x₀) with
    ⟨x, hx_glob, _⟩ | ⟨T_max, hT_pos, x, _, hx_ico, _, hexit⟩
  · exact False.elim (autonomous_supercritical_no_global hK hsuper ⟨x, hx_glob⟩)
  · refine ⟨T_max, x, hT_pos, hx_ico, ?_⟩
    have hnorm := ODE.tendsto_norm_atTop_of_compact_exit
      fun C hC ↦ hexit C hC (Set.subset_univ C)
    set E₀ := autonomousQuadEnergy K x₀
    have hE_ico : ∀ τ ∈ Set.Ico 0 T_max,
        (x τ).2 ^ 2 + K * (x τ).1 ^ 2 + (2 / 3 : ℝ) * (x τ).1 ^ 3 = E₀ := by
      intro τ hτ
      have heq := autonomousQuadEnergy_eq_on_convex (convex_Ico 0 T_max)
        (fun s hs ↦ hx_ico.hasDerivWithinAt hs) hτ ⟨le_rfl, hT_pos⟩
      rw [hx_ico.apply_zero] at heq
      simpa only [autonomousQuadEnergy_apply, E₀] using heq
    have hu_top : ∀ τ ∈ Set.Ico 0 T_max, (x τ).1 ≤ max 1 (2 * |E₀| + 2) := by
      intro τ hτ
      by_contra hgt; push Not at hgt
      have h1 : 1 ≤ (x τ).1 := le_trans (le_max_left _ _) hgt.le
      have h2 : 2 * |E₀| + 2 < (x τ).1 := lt_of_le_of_lt (le_max_right _ _) hgt
      have hcub : (x τ).1 ≤ (x τ).1 ^ 3 := by nlinarith [sq_nonneg (x τ).1]
      have hE := hE_ico τ hτ
      have := le_abs_self E₀
      have hKsq : 0 ≤ K * (x τ).1 ^ 2 := by positivity
      have hsq_nn : 0 ≤ (x τ).2 ^ 2 := sq_nonneg (x τ).2
      linarith
    refine Filter.tendsto_atBot.mpr fun B ↦ ?_
    let M := max (|B| + 1) (max 1 (2 * |E₀| + 2))
    let V_bd := Real.sqrt (|E₀| + K * M ^ 2 + (2 / 3 : ℝ) * M ^ 3)
    let N_bd := M + V_bd + 1
    have h_ev_norm := (Filter.tendsto_atTop.mp hnorm) N_bd
    have h_ev_mem : ∀ᶠ τ in nhdsWithin T_max (Set.Iio T_max), τ ∈ Set.Ico 0 T_max := by
      filter_upwards [Ioo_mem_nhdsLT hT_pos] with τ hτ
      exact ⟨hτ.1.le, hτ.2⟩
    filter_upwards [h_ev_norm, h_ev_mem] with τ hN hτ
    by_contra hge; push Not at hge
    have hu_abs : |(x τ).1| ≤ M := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · have := le_max_left (|B| + 1) (max 1 (2 * |E₀| + 2))
        linarith [neg_abs_le B]
      · exact le_trans (hu_top τ hτ) (le_max_right _ _)
    have hv_sq : (x τ).2 ^ 2 ≤ |E₀| + K * M ^ 2 + (2 / 3 : ℝ) * M ^ 3 := by
      have hE := hE_ico τ hτ
      have hK_sq_nn : 0 ≤ K * (x τ).1 ^ 2 := by positivity
      have hK_M_nn : 0 ≤ K * M ^ 2 := by positivity
      have hcub : |(x τ).1 ^ 3| ≤ M ^ 3 := by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hu_abs 3
      have := abs_le.mp hcub
      have := le_abs_self E₀
      linarith
    have hv_abs : |(x τ).2| ≤ V_bd := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hv_sq
    have hnorm_le : ‖x τ‖ ≤ M + V_bd := by
      rw [Prod.norm_def]
      exact max_le (by simp [Real.norm_eq_abs]; linarith [abs_nonneg (x τ).2])
        (by simp [Real.norm_eq_abs]; linarith [abs_nonneg (x τ).1])
    dsimp only [N_bd] at hN
    linarith

/-- Physical-time supercritical escape and finite-time blow-up theorem: whenever `0 < ω`,
`R := √(B^2 + C^2) < A`, and either `I_0 > I_{0,crit}` or the initial state lies outside the
saddle barrier (`u_0 < -K` with `I_0 < I_{0,crit}`, or `I_0 = I_{0,crit}` with `u_0 < -K` and
`v_0 ≤ 0`), no global forward solution exists and there is a finite physical blow-up time
`T_phys > t_0` with `z(t) → -∞` as `t → T_phys⁻`.

Source correspondence: `arXiv:2510.24080v1`, Section 3, Theorem 1 (escape clause). -/
theorem supercritical_escape_and_blowup {ω A B C t₀ z₀ p₀ : ℝ}
    (hω : 0 < ω) (hA : modAmplitude B C < A)
    (hsuper : criticalIntegral ω A (modAmplitude B C) < hagelInvariant ω A B C z₀ p₀ t₀ ∨
      (hagelInvariant ω A B C z₀ p₀ t₀ < criticalIntegral ω A (modAmplitude B C) ∧
        Real.sqrt (A + modAmplitude B C) * (z₀ / Real.sqrt (quadEnvelope ω A B C t₀)) <
          saddleAmplitude ω A (modAmplitude B C)) ∨
      (hagelInvariant ω A B C z₀ p₀ t₀ = criticalIntegral ω A (modAmplitude B C) ∧
        Real.sqrt (A + modAmplitude B C) * (z₀ / Real.sqrt (quadEnvelope ω A B C t₀)) <
          saddleAmplitude ω A (modAmplitude B C) ∧
        (courantState ω A B C t₀ z₀ p₀).2 ≤ 0)) :
    (¬ ∃ z p : ℝ → ℝ, IsGlobalForwardQuadOscillatorSol ω A B C t₀ z₀ p₀ z p) ∧
    (∃ (T_phys : ℝ) (z p : ℝ → ℝ), t₀ < T_phys ∧
      IsForwardQuadOscillatorSolOn ω A B C t₀ T_phys z₀ p₀ z p ∧
      Filter.Tendsto z (nhdsWithin T_phys (Set.Iio T_phys)) Filter.atBot) := by
  set R := modAmplitude B C
  have hR : 0 ≤ R := modAmplitude_nonneg B C
  have hAR : 0 < A + R := by linarith
  have hAmR : 0 < A - R := by linarith
  set K := ω ^ 2 * (A ^ 2 - R ^ 2)
  have hK : 0 < K := by dsimp [K]; nlinarith [sq_pos_of_pos hω, mul_pos hAR hAmR]
  set x₀ := courantState ω A B C t₀ z₀ p₀
  have hE₀ : autonomousQuadEnergy K x₀ = hagelInvariant ω A B C z₀ p₀ t₀ :=
    autonomousQuadEnergy_courantState_eq_hagelInvariant hA t₀ z₀ p₀
  have hcritK : criticalIntegral ω A R = (1 / 3 : ℝ) * K ^ 3 := by
    rw [criticalIntegral_apply]; dsimp [K]; ring
  have hs_pos : 0 < Real.sqrt (A + R) := Real.sqrt_pos.mpr hAR
  have hsad_iff : Real.sqrt (A + R) * (z₀ / Real.sqrt (quadEnvelope ω A B C t₀)) <
      saddleAmplitude ω A R ↔ x₀.1 < -K := by
    simp only [x₀, courantState_apply]
    rw [mul_comm, ← lt_div_iff₀ hs_pos]
    have hquot : saddleAmplitude ω A R / Real.sqrt (A + R) = -K := by
      rw [saddleAmplitude_eq, div_eq_iff hs_pos.ne']
      have hpow : (A + R) ^ (3 / 2 : ℝ) = (A + R) * Real.sqrt (A + R) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hAR.le (by norm_num)]
        norm_num
      rw [hpow]; dsimp [K]; ring
    rw [hquot]
  have hsuperK : (1 / 3 : ℝ) * K ^ 3 < autonomousQuadEnergy K x₀ ∨
      (autonomousQuadEnergy K x₀ < (1 / 3 : ℝ) * K ^ 3 ∧ x₀.1 < -K) ∨
      (autonomousQuadEnergy K x₀ = (1 / 3 : ℝ) * K ^ 3 ∧ x₀.1 < -K ∧ x₀.2 ≤ 0) := by
    rw [hE₀, ← hcritK]
    rcases hsuper with h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨h1, hsad_iff.mp h2⟩)
    · exact Or.inr (Or.inr ⟨h1, hsad_iff.mp h2, h3⟩)
  refine ⟨?_, ?_⟩
  · rintro ⟨z, p, hsol⟩
    exact autonomous_supercritical_no_global hK hsuperK ⟨_, hsol.to_autonomous hA⟩
  · obtain ⟨T_max, x, hT_pos, hx_ico, hblow⟩ :=
      autonomous_supercritical_exists_finite_blowup hK hsuperK
    set φ := courantPhase ω A B C t₀
    set ψ := courantTime ω A B C t₀
    let T_phys := ψ T_max
    have hT_phys : t₀ < T_phys := (courantTime_zero hA t₀) ▸ strictMono_courantTime hA t₀ hT_pos
    let zp := fun t ↦ invCourantState ω A B C t (x (φ t))
    have hsol_ico : IsForwardQuadOscillatorSolOn ω A B C t₀ T_phys z₀ p₀
        (fun t ↦ (zp t).1) (fun t ↦ (zp t).2) :=
      isForwardQuadOscillatorSolOn_of_autonomous hA hx_ico
    refine ⟨T_phys, fun t ↦ (zp t).1, fun t ↦ (zp t).2, hT_phys, hsol_ico, ?_⟩
    have hφ_tendsto : Filter.Tendsto φ (nhdsWithin T_phys (Set.Iio T_phys))
        (nhdsWithin T_max (Set.Iio T_max)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hlim := (continuous_courantPhase (ω := ω) hA t₀).continuousAt (x := T_phys)
        rw [← show φ T_phys = T_max from courantPhase_courantTime hA t₀ T_max]
        exact hlim.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rw [← courantPhase_courantTime hA t₀ T_max]
        exact strictMono_courantPhase hA t₀ ht
    have hu_tendsto := hblow.comp hφ_tendsto
    have hs_min_pos : 0 < Real.sqrt (A - R) := Real.sqrt_pos.mpr hAmR
    refine Filter.tendsto_atBot.mpr fun M_bound ↦ ?_
    let M := min (-1) (M_bound / Real.sqrt (A - R))
    filter_upwards [(Filter.tendsto_atBot.mp hu_tendsto) M] with t ht
    have hα_ge : Real.sqrt (A - R) ≤ Real.sqrt (quadEnvelope ω A B C t) :=
      Real.sqrt_le_sqrt (by dsimp only [R]; exact sub_modAmplitude_le_quadEnvelope ω A B C t)
    have hM_neg : M < 0 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have ht_le : (x (φ t)).1 ≤ M_bound / Real.sqrt (A - R) := le_trans ht (min_le_right _ _)
    have hprod : Real.sqrt (quadEnvelope ω A B C t) * (x (φ t)).1 ≤
        Real.sqrt (A - R) * (M_bound / Real.sqrt (A - R)) := by
      have hu_neg : (x (φ t)).1 ≤ 0 := le_trans ht hM_neg.le
      nlinarith
    conv_rhs at hprod => rw [mul_div_cancel₀ M_bound hs_min_pos.ne']
    simpa only [zp, invCourantState_apply] using hprod

/-- Theorem 1 (escape above `z_crit(ω)` for `C = 0`): for `C = 0`, `0 ≤ B < A`, `0 < ω`, and
`z_0 > z_crit(ω)` with `p(0) = 0`, no global forward solution exists and `z(t) → -∞` in finite
time. -/
theorem supercritical_escape_zero_C {ω A B z₀ : ℝ}
    (hω : 0 < ω) (hB : 0 ≤ B) (hBA : B < A) (hcrit : criticalAmplitude ω A B < z₀) :
    (¬ ∃ z p : ℝ → ℝ, IsGlobalForwardQuadOscillatorSol ω A B 0 0 z₀ 0 z p) ∧
    (∃ (T_phys : ℝ) (z p : ℝ → ℝ), 0 < T_phys ∧
      IsForwardQuadOscillatorSolOn ω A B 0 0 T_phys z₀ 0 z p ∧
      Filter.Tendsto z (nhdsWithin T_phys (Set.Iio T_phys)) Filter.atBot) := by
  have hR : modAmplitude B 0 = B := modAmplitude_zero_right_of_nonneg hB
  have hA : modAmplitude B 0 < A := by rwa [hR]
  have hAB : 0 < A + B := by linarith
  have hI_gt : criticalIntegral ω A (modAmplitude B 0) < hagelInvariant ω A B 0 z₀ 0 0 := by
    rw [hagelInvariant_zero_eq_stroboscopicCubic hB hAB z₀, hR]
    exact (criticalIntegral_lt_stroboscopicCubic_iff hω hB hBA).mpr hcrit
  exact supercritical_escape_and_blowup hω hA (Or.inl hI_gt)

/-- Escape below the saddle barrier `z_0 < z_sad(ω)` for `C = 0`: for `C = 0`, `0 ≤ B < A`,
`0 < ω`, and `z_0 < z_sad(ω) = -2 z_crit(ω)` with `p(0) = 0`, no global forward solution exists
and `z(t) → -∞` in finite time. -/
theorem below_saddle_escape_zero_C {ω A B z₀ : ℝ}
    (hω : 0 < ω) (hB : 0 ≤ B) (hBA : B < A) (hsad : z₀ < saddleAmplitude ω A B) :
    (¬ ∃ z p : ℝ → ℝ, IsGlobalForwardQuadOscillatorSol ω A B 0 0 z₀ 0 z p) ∧
    (∃ (T_phys : ℝ) (z p : ℝ → ℝ), 0 < T_phys ∧
      IsForwardQuadOscillatorSolOn ω A B 0 0 T_phys z₀ 0 z p ∧
      Filter.Tendsto z (nhdsWithin T_phys (Set.Iio T_phys)) Filter.atBot) := by
  have hR : modAmplitude B 0 = B := modAmplitude_zero_right_of_nonneg hB
  have hA : modAmplitude B 0 < A := by rwa [hR]
  have hAB : 0 < A + B := by linarith
  have hI_lt : hagelInvariant ω A B 0 z₀ 0 0 < criticalIntegral ω A (modAmplitude B 0) := by
    rw [hagelInvariant_zero_eq_stroboscopicCubic hB hAB z₀, hR]
    exact (stroboscopicCubic_lt_criticalIntegral_iff hAB).mpr
      ⟨lt_trans hsad (saddleAmplitude_lt_criticalAmplitude hω hB hBA), hsad.ne⟩
  have hα0 : quadEnvelope ω A B 0 0 = A + B := by
    simp
  have hsad' : Real.sqrt (A + modAmplitude B 0) * (z₀ / Real.sqrt (quadEnvelope ω A B 0 0)) <
      saddleAmplitude ω A (modAmplitude B 0) := by
    rw [hR, hα0, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hAB).ne']
    exact hsad
  exact supercritical_escape_and_blowup hω hA (Or.inr (Or.inl ⟨hI_lt, hsad'⟩))

/-- General phase-aligned supercritical escape (`B = R cos φ, C = R sin φ`, `0 ≤ R < A`):
starting at `t_0 = shiftedStroboscopicTime ω φ 0` with `p(t_0) = 0` and `z(t_0) > z_crit(ω)`,
no global forward solution exists and `z(t) → -∞` in finite time. -/
theorem supercritical_escape_shiftedZero {ω A B C φ z₀ : ℝ}
    (hω : 0 < ω) (hA : modAmplitude B C < A)
    (hcos : Real.cos φ * modAmplitude B C = B) (hsin : Real.sin φ * modAmplitude B C = C)
    (hcrit : criticalAmplitude ω A (modAmplitude B C) < z₀) :
    (¬ ∃ z p : ℝ → ℝ,
      IsGlobalForwardQuadOscillatorSol ω A B C (shiftedStroboscopicTime ω φ 0) z₀ 0 z p) ∧
    (∃ (T_phys : ℝ) (z p : ℝ → ℝ), shiftedStroboscopicTime ω φ 0 < T_phys ∧
      IsForwardQuadOscillatorSolOn ω A B C (shiftedStroboscopicTime ω φ 0) T_phys z₀ 0 z p ∧
      Filter.Tendsto z (nhdsWithin T_phys (Set.Iio T_phys)) Filter.atBot) := by
  set R := modAmplitude B C
  have hR : 0 ≤ R := modAmplitude_nonneg B C
  have hAR : 0 < A + R := by linarith
  have hI_gt : criticalIntegral ω A R <
      hagelInvariant ω A B C z₀ 0 (shiftedStroboscopicTime ω φ 0) := by
    rw [hagelInvariant_shiftedZero_eq_stroboscopicCubic hω.ne' hAR hcos hsin z₀]
    exact (criticalIntegral_lt_stroboscopicCubic_iff hω hR hA).mpr hcrit
  exact supercritical_escape_and_blowup hω hA (Or.inl hI_gt)

/-! ### 4. Section 3 Numerical Benchmark Trajectories (`ω = 1.4`, `z_0 = 1.2` vs. `z_0 = 1.4`) -/

/-- Section 3 benchmark (Figure 4, solid curve): for `A = 1.3`, `B = 0.9`, `C = 0`, `ω = 1.4`, the
subcritical initial condition `z(0) = 1.2 < z_crit(1.4) ≈ 1.279` yields a unique globally bounded
solution on `ℝ`. -/
theorem benchmark_140_z12_global_bounded :
    ∃! z : ℝ → ℝ, IsGlobalQuadOscillatorSol (14 / 10) (13 / 10) (9 / 10) 0 0 (12 / 10) 0 z ∧
      Bornology.IsBounded (Set.range z) := by
  have hcrit_gt : (12 / 10 : ℝ) < criticalAmplitude (14 / 10) (13 / 10) (9 / 10) := by
    linarith [criticalAmplitude_benchmark_140_gt]
  exact subcritical_global_bounded_nonneg (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hcrit_gt

/-- Section 3 benchmark (Figure 4, dashed curve): for `A = 1.3`, `B = 0.9`, `C = 0`, `ω = 1.4`, the
supercritical initial condition `z(0) = 1.4 > z_crit(1.4) ≈ 1.279` admits no global forward
solution and blows up (`z(t) → -∞`) in finite time. -/
theorem benchmark_140_z14_escapes :
    (¬ ∃ z p : ℝ → ℝ,
      IsGlobalForwardQuadOscillatorSol (14 / 10) (13 / 10) (9 / 10) 0 0 (14 / 10) 0 z p) ∧
    (∃ (T_phys : ℝ) (z p : ℝ → ℝ), 0 < T_phys ∧
      IsForwardQuadOscillatorSolOn (14 / 10) (13 / 10) (9 / 10) 0 0 T_phys (14 / 10) 0 z p ∧
      Filter.Tendsto z (nhdsWithin T_phys (Set.Iio T_phys)) Filter.atBot) := by
  have hcrit_lt : criticalAmplitude (14 / 10) (13 / 10) (9 / 10) < (14 / 10 : ℝ) := by
    linarith [criticalAmplitude_benchmark_140_lt]
  exact supercritical_escape_zero_C (by norm_num) (by norm_num) (by norm_num) hcrit_lt

/-! ### 5. Theorem 1 Domain Counterexamples (Negative Branch & Nonzero `C` Phase Offset) -/

/-- Counterexample to the literal negative-`z_0` reading of Theorem 1: for `A = 1.3`, `B = 0.9`,
`C = 0`, `ω = 1.4`, and `z(0) = -3, p(0) = 0`, we have `z_0 = -3 < z_crit(1.4)` (and even
`I_0 < I_{0,crit}`), yet `z_0 < z_sad(1.4) = -2 z_crit(1.4)` so the trajectory escapes to `-∞` in
finite time. -/
theorem counterexample_negative_z0_escapes :
    ((-3 : ℝ) < criticalAmplitude (14 / 10) (13 / 10) (9 / 10)) ∧
    (¬ ∃ z p : ℝ → ℝ,
      IsGlobalForwardQuadOscillatorSol (14 / 10) (13 / 10) (9 / 10) 0 0 (-3) 0 z p) ∧
    (∃ (T_phys : ℝ) (z p : ℝ → ℝ), 0 < T_phys ∧
      IsForwardQuadOscillatorSolOn (14 / 10) (13 / 10) (9 / 10) 0 0 T_phys (-3) 0 z p ∧
      Filter.Tendsto z (nhdsWithin T_phys (Set.Iio T_phys)) Filter.atBot) := by
  have hcrit_gt : (12 / 10 : ℝ) < criticalAmplitude (14 / 10) (13 / 10) (9 / 10) :=
    criticalAmplitude_benchmark_140_gt
  have hcrit_lt : criticalAmplitude (14 / 10) (13 / 10) (9 / 10) < (14 / 10 : ℝ) :=
    criticalAmplitude_benchmark_140_lt
  have hsad_eq : saddleAmplitude (14 / 10) (13 / 10) (9 / 10) =
      -2 * criticalAmplitude (14 / 10) (13 / 10) (9 / 10) := by
    rw [saddleAmplitude_apply]
  have hsad_gt : (-3 : ℝ) < saddleAmplitude (14 / 10) (13 / 10) (9 / 10) := by linarith
  obtain ⟨hno, hblow⟩ :=
    below_saddle_escape_zero_C (by norm_num) (by norm_num) (by norm_num) hsad_gt
  exact ⟨by linarith, hno, hblow⟩

/-- Counterexample to the literal `t = 0` reading of Theorem 1 when `C ≠ 0`: for `A = 1.3`,
`B = 0`, `C = 0.9`, `ω = 1.4`, we have `R = 0.9`, so `0 < z_0 = 1 < z_crit(1.4) ≈ 1.279`.
However, at `t_0 = 0`, `α_2(0) = A = 1.3` and `α_2''(0) = 0` (unlike `α_2(t_0(φ)) = A + R = 2.2`
and `α_2''(t_0(φ)) = -4 ω^2 R`), so `I(1, 0, 0) = ω^2 A + (2/3) A^{-3/2} > I_{0,crit}`, and the
trajectory escapes to `-∞` in finite time. -/
theorem counterexample_nonzero_C_escapes :
    (0 < (1 : ℝ) ∧ (1 : ℝ) < criticalAmplitude (14 / 10) (13 / 10) (modAmplitude 0 (9 / 10))) ∧
    (¬ ∃ z p : ℝ → ℝ,
      IsGlobalForwardQuadOscillatorSol (14 / 10) (13 / 10) 0 (9 / 10) 0 1 0 z p) ∧
    (∃ (T_phys : ℝ) (z p : ℝ → ℝ), 0 < T_phys ∧
      IsForwardQuadOscillatorSolOn (14 / 10) (13 / 10) 0 (9 / 10) 0 T_phys 1 0 z p ∧
      Filter.Tendsto z (nhdsWithin T_phys (Set.Iio T_phys)) Filter.atBot) := by
  have hR : modAmplitude 0 (9 / 10) = (9 / 10 : ℝ) := by
    rw [modAmplitude_apply, zero_pow two_ne_zero, zero_add,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 10)]
  have hA : modAmplitude 0 (9 / 10) < (13 / 10 : ℝ) := by rw [hR]; norm_num
  have hcrit_gt : (1 : ℝ) < criticalAmplitude (14 / 10) (13 / 10) (modAmplitude 0 (9 / 10)) := by
    rw [hR]; linarith [criticalAmplitude_benchmark_140_gt]
  have hI_gt : criticalIntegral (14 / 10) (13 / 10) (modAmplitude 0 (9 / 10)) <
      hagelInvariant (14 / 10) (13 / 10) 0 (9 / 10) 1 0 0 := by
    rw [hR, criticalIntegral_apply, hagelInvariant_apply]
    have hα0 : quadEnvelope (14 / 10) (13 / 10) 0 (9 / 10) 0 = (13 / 10 : ℝ) := by
      simp [quadEnvelope_apply]
    have hd0 : deriv (quadEnvelope (14 / 10) (13 / 10) 0 (9 / 10)) 0 =
        2 * (14 / 10) * (9 / 10) := by
      simp [deriv_quadEnvelope]
    have hdd0 : deriv (deriv (quadEnvelope (14 / 10) (13 / 10) 0 (9 / 10))) 0 = 0 := by
      simp [deriv_deriv_quadEnvelope]
    have hα0_pos : 0 < quadEnvelope (14 / 10) (13 / 10) 0 (9 / 10) 0 := by linarith
    have hg0 : quadEnvelope (14 / 10) (13 / 10) 0 (9 / 10) 0 *
        quadCoupling (14 / 10) (13 / 10) 0 (9 / 10) 0 =
        (quadEnvelope (14 / 10) (13 / 10) 0 (9 / 10) 0) ^ (-(3 / 2 : ℝ)) :=
      quadEnvelope_mul_quadCoupling hα0_pos
    rw [mul_assoc (2 / 3 : ℝ) (quadEnvelope _ _ _ _ 0), hg0, hα0, hd0, hdd0]
    have hpos_rpow : 0 < (13 / 10 : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    linarith
  obtain ⟨hno, hblow⟩ := supercritical_escape_and_blowup (by norm_num) hA (Or.inl hI_gt)
  exact ⟨⟨by norm_num, hcrit_gt⟩, hno, hblow⟩

end

end Papers.arxiv_2510_24080
