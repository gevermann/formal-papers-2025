module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Baki Keskin, "Inverse nodal problems for Dirac differential operators with jump condition",
arXiv:2503.01403 (v1), https://arxiv.org/abs/2503.01403. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2503_01403.NodalReconstruction
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Boundary-Phase Errata Counterexamples

Constructive disproofs on genuine `DiscontinuousDiracProblem` instances with vanishing boundary
phase (`θ = 0`, `θ = β = 0`), establishing necessity of the repaired hypotheses in Lemma 1,
Theorem 2, and Theorem 3 of Baki Keskin, `arXiv:2503.01403v1`:

- `zeroPhaseProblem`: genuine same-quadrant problem (`θ = β = 0`, `V = 0`, `σ = 2`, `m = 0`)
  having `nodalT1Star L n = 0` for all `n`.
- `zeroThetaMassProblem`: genuine problem (`θ = β = 0`, `V = 0`, `σ = 1`, `m = m₀`) whose
  eigenvalues, nodal sets `E₀, E`, and limit functions `Φ, Ψ` are independent of `m₀ ∈ {±1}`.
- `lemma1_t1star_zero_counterexample`: refutes dropping `nodalT1Star L n ≠ 0` from the
  `arctan(C₁*/T₁*)` phase formula in Lemma 1 and Theorem 2.
- `theorem3_zero_theta_counterexample`: refutes dropping `L.θ ≠ 0` from Theorem 3 mass
  reconstruction and uniqueness.

## Source correspondence

- Lemma 1 & Theorem 2 right-branch phase (`T₁* = 0`): `main.tex`,
  lines 514–674, 717–759.
- Theorem 3 (`θ = 0` non-uniqueness of `m`): `main.tex`, lines 86,
  761–784.
-/

open Complex MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2503_01403

public section

/-- Non-degenerate same-quadrant discontinuous Dirac problem with `V = 0`, `θ = 0`, `β = 0`,
`σ = 2`, `m = 0`, satisfying `θ, β ∈ [0, π/2)` yet having `nodalT1Star L n = 0` for all `n`. -/
noncomputable def zeroPhaseProblem : DiscontinuousDiracProblem where
  θ := 0
  β := 0
  σ := 2
  m := 0
  V := fun _ ↦ 0
  hθ := ⟨le_rfl, Real.pi_pos⟩
  hβ := ⟨le_rfl, Real.pi_pos⟩
  hσ := zero_lt_two
  hV_cont := continuous_const
  hV_sobolev := ⟨fun _ ↦ 0, by simp [MemLp], fun _ _ ↦ by simp⟩
  hV_mean := by simp

/-- Non-degenerate explicit discontinuous Dirac problem with `V = 0`, `θ = 0`, `β = 0`,
`σ = 1`, `m = m₀`, demonstrating non-uniqueness of `m` from nodal sets and `Φ, Ψ` when
`θ = 0`. -/
noncomputable def zeroThetaMassProblem (m₀ : ℝ) : DiscontinuousDiracProblem where
  θ := 0
  β := 0
  σ := 1
  m := m₀
  V := fun _ ↦ 0
  hθ := ⟨le_rfl, Real.pi_pos⟩
  hβ := ⟨le_rfl, Real.pi_pos⟩
  hσ := zero_lt_one
  hV_cont := continuous_const
  hV_sobolev := ⟨fun _ ↦ 0, by simp [MemLp], fun _ _ ↦ by simp⟩
  hV_mean := by simp

/-- Counterexample showing `nodalT1Star L n ≠ 0` cannot be omitted from the `arctan(C₁*/T₁*)`
branch localization in `node_right_asymp` or from the right-branch `phi2` limit in `theorem2`:
on `zeroPhaseProblem` (`V = 0, θ = 0, β = 0, σ = 2, m = 0`), which satisfies `hquad`
(`0 < π/2 ∧ 0 < π/2`), we have `nodalT1Star L n = 0` for all `n`, exact eigenvalues `μ_n = n`,
exact right-branch solution `ψ₁(x, n) = (5/4 + 3/4 (-1)^n) cos(nx)` with nodes
`(m + 1/2)π/n ∈ (π/2, π)`, whereas `arctan(C₁*/T₁*) = 0`, `nodeRightAsymp L n j x = jπ/n`,
and `phi2 L (3π/4) = 0 ≠ π/2` along even-index nodes converging to `3π/4`. -/
theorem lemma1_t1star_zero_counterexample :
    let L := zeroPhaseProblem
    (L.θ < Real.pi / 2 ∧ L.β < Real.pi / 2) ∧
    (∀ n : ℕ, nodalT1Star L n = 0 ∧ nodalC1Star L n ≠ 0) ∧
    (∀ n : ℕ, 1 ≤ n → IsEigenvalue L ((n : ℝ) : ℂ) ∧
      ∀ x ∈ Icc (Real.pi / 2) Real.pi,
        psi₁ L ((n : ℝ) : ℂ) x = 0 ↔ ∃ m : ℤ, x = ((m : ℝ) + 1 / 2) * Real.pi / (n : ℝ)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ x ∈ Icc (Real.pi / 2) Real.pi,
      psi₁ L ((n : ℝ) : ℂ) x = 0 → ∀ j : ℕ,
        Real.pi / 2 ≤ (n : ℝ) ^ 2 * |x - nodeRightAsymp L n j x|) ∧
    (let x₀ : ℝ := 3 * Real.pi / 4
     let k_seq : ℕ → ℕ := fun r ↦ 2 * (r + 1)
     let j_seq : ℕ → ℕ := fun r ↦ 3 * (r + 1)
     let x_seq : ℕ → ℝ := fun r ↦ ((3 * (r + 1) : ℝ) + 1 / 2) * Real.pi / (4 * (r + 1) : ℝ)
     Tendsto k_seq atTop atTop ∧ Tendsto x_seq atTop (𝓝 x₀) ∧
     (∀ r : ℕ, x_seq r ∈ Ioo (Real.pi / 2) Real.pi ∧
       psi₁ L ((2 * k_seq r : ℝ) : ℂ) (x_seq r) = 0) ∧
     Tendsto (fun r ↦ (2 * k_seq r : ℝ) *
       (x_seq r - (j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ))) atTop (𝓝 (Real.pi / 2)) ∧
     phi2 L x₀ ≠ Real.pi / 2) := by
  intro L
  have hθ0 : L.θ = 0 := rfl
  have hβ0 : L.β = 0 := rfl
  have hσ2 : L.σ = 2 := rfl
  have hm0 : L.m = 0 := rfl
  have hV0 : ∀ t, L.V t = 0 := fun _ ↦ rfl
  have hρ0 : ∀ t, rho L.V t = 0 := fun t ↦ by dsimp only [rho]; simp [hV0]
  have hγ0 : gammaParam L = 0 := by
    rw [gammaParam_def, hθ0, hβ0, hρ0]; simp [sigmaMinus]
  have hγ_s : ∀ n : ℕ, gammaShift L n = 0 := fun n ↦ by
    rw [gammaShift_def, hθ0, hβ0, hγ0]; simp
  have hγ_E : gammaShiftEven L = 0 := hγ_s 0
  have hsp : sigmaPlus L.σ = 5 / 4 := by rw [sigmaPlus_def, hσ2]; norm_num
  have hsm : sigmaMinus L.σ = 3 / 4 := by rw [sigmaMinus_def, hσ2]; norm_num
  have hT1_all : ∀ n : ℕ, nodalT1Star L n = 0 := fun n ↦ by
    rw [nodalT1Star_def, hθ0, hβ0, hγ0, hρ0]; simp
  have hC1_val : ∀ n : ℕ, nodalC1Star L n = -(sigmaPlus L.σ + (-1 : ℝ) ^ n * sigmaMinus L.σ) :=
    fun n ↦ by
      rw [nodalC1Star_def, hθ0, hβ0, hγ0, hρ0]
      simp [Real.cos_zero]
      ring
  have hC1_ne : ∀ n : ℕ, nodalC1Star L n ≠ 0 := fun n ↦ by
    rw [hC1_val, hsp, hsm]
    rcases Nat.even_or_odd n with he | ho
    · rw [he.neg_one_pow]; norm_num
    · rw [ho.neg_one_pow]; norm_num
  have hquad : L.θ < Real.pi / 2 ∧ L.β < Real.pi / 2 := by
    rw [hθ0, hβ0]; exact ⟨half_pos Real.pi_pos, half_pos Real.pi_pos⟩
  have hpsi_exact : ∀ (μ : ℂ) (x : ℝ), x ∈ Icc (0 : ℝ) Real.pi →
      (x < Real.pi / 2 →
        psi₁ L μ x = Complex.cos (μ * (x : ℂ)) ∧
        psi₂ L μ x = Complex.sin (μ * (x : ℂ))) ∧
      (Real.pi / 2 ≤ x →
        psi₁ L μ x = (sigmaPlus L.σ : ℂ) * Complex.cos (μ * (x : ℂ)) +
          (sigmaMinus L.σ : ℂ) * Complex.cos (μ * ((Real.pi - x : ℝ) : ℂ)) ∧
        psi₂ L μ x = (sigmaPlus L.σ : ℂ) * Complex.sin (μ * (x : ℂ)) -
          (sigmaMinus L.σ : ℂ) * Complex.sin (μ * ((Real.pi - x : ℝ) : ℂ))) := by
    intro μ x hx
    let y1L : ℝ → ℂ := fun t ↦ Complex.cos (μ * (t : ℂ))
    let y2L : ℝ → ℂ := fun t ↦ Complex.sin (μ * (t : ℂ))
    let y1R : ℝ → ℂ := fun t ↦ (sigmaPlus L.σ : ℂ) * Complex.cos (μ * (t : ℂ)) +
      (sigmaMinus L.σ : ℂ) * Complex.cos (μ * ((Real.pi - t : ℝ) : ℂ))
    let y2R : ℝ → ℂ := fun t ↦ (sigmaPlus L.σ : ℂ) * Complex.sin (μ * (t : ℂ)) -
      (sigmaMinus L.σ : ℂ) * Complex.sin (μ * ((Real.pi - t : ℝ) : ℂ))
    have hderL : ∀ (s : Set ℝ) (t : ℝ),
        HasDerivWithinAt y1L (((L.V t - L.m : ℝ) : ℂ) * y2L t - μ * y2L t) s t ∧
        HasDerivWithinAt y2L (μ * y1L t - ((L.V t + L.m : ℝ) : ℂ) * y1L t) s t := by
      intro s t
      have ha : HasDerivAt (fun r : ℝ ↦ μ * (r : ℂ)) μ t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul μ
      have hc := (Complex.hasDerivAt_cos (μ * (t : ℂ))).scomp t ha
      have hs := (Complex.hasDerivAt_sin (μ * (t : ℂ))).scomp t ha
      simp only [hV0, hm0, sub_zero, add_zero, Complex.ofReal_zero, zero_mul, zero_sub]
      refine ⟨hc.hasDerivWithinAt.congr_deriv ?_, hs.hasDerivWithinAt.congr_deriv ?_⟩
      · dsimp only [y2L]; rw [smul_eq_mul]; ring
      · dsimp only [y1L]; rw [smul_eq_mul]
    have hderR : ∀ (s : Set ℝ) (t : ℝ),
        HasDerivWithinAt y1R (((L.V t - L.m : ℝ) : ℂ) * y2R t - μ * y2R t) s t ∧
        HasDerivWithinAt y2R (μ * y1R t - ((L.V t + L.m : ℝ) : ℂ) * y1R t) s t := by
      intro s t
      have ha1 : HasDerivAt (fun r : ℝ ↦ μ * (r : ℂ)) μ t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul μ
      have ha2 : HasDerivAt (fun r : ℝ ↦ μ * ((Real.pi - r : ℝ) : ℂ)) (-μ) t := by
        have hlin : HasDerivAt (fun r : ℝ ↦ (Real.pi : ℂ) - (r : ℂ)) (-1) t := by
          simpa [Complex.ofRealCLM_apply] using
            (Complex.ofRealCLM.hasDerivAt (x := t)).const_sub (Real.pi : ℂ)
        have hlin' : HasDerivAt (fun r : ℝ ↦ ((Real.pi - r : ℝ) : ℂ)) (-1) t :=
          hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ by push_cast; rfl)
        simpa using hlin'.const_mul μ
      have hc1 := ((Complex.hasDerivAt_cos (μ * (t : ℂ))).scomp t ha1).const_mul (sigmaPlus L.σ : ℂ)
      have hc2 :=
        ((Complex.hasDerivAt_cos (μ * ((Real.pi - t : ℝ) : ℂ))).scomp t ha2).const_mul
          (sigmaMinus L.σ : ℂ)
      have hs1 := ((Complex.hasDerivAt_sin (μ * (t : ℂ))).scomp t ha1).const_mul (sigmaPlus L.σ : ℂ)
      have hs2 :=
        ((Complex.hasDerivAt_sin (μ * ((Real.pi - t : ℝ) : ℂ))).scomp t ha2).const_mul
          (sigmaMinus L.σ : ℂ)
      simp only [hV0, hm0, sub_zero, add_zero, Complex.ofReal_zero, zero_mul, zero_sub]
      refine ⟨(hc1.add hc2).hasDerivWithinAt.congr_deriv ?_,
        (hs1.sub hs2).hasDerivWithinAt.congr_deriv ?_⟩
      · dsimp only [y2R]; rw [smul_eq_mul, smul_eq_mul]; ring
      · dsimp only [y1R]; rw [smul_eq_mul, smul_eq_mul]; ring
    have hj1 : y1R (Real.pi / 2) = (L.σ : ℂ) * y1L (Real.pi / 2) := by
      dsimp only [y1R, y1L]
      have harg : ((Real.pi - Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) := by
        congr 1; ring
      rw [harg, ← add_mul]
      have hsum : (sigmaPlus L.σ : ℂ) + (sigmaMinus L.σ : ℂ) = (L.σ : ℂ) := by
        exact_mod_cast sigmaPlus_add_sigmaMinus L.σ
      rw [hsum]
    have hj2 : y2R (Real.pi / 2) = (L.σ⁻¹ : ℂ) * y2L (Real.pi / 2) := by
      dsimp only [y2R, y2L]
      have harg : ((Real.pi - Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) := by
        congr 1; ring
      rw [harg, ← sub_mul]
      have hsub : (sigmaPlus L.σ : ℂ) - (sigmaMinus L.σ : ℂ) = (L.σ⁻¹ : ℂ) := by
        exact_mod_cast sigmaPlus_sub_sigmaMinus L.σ
      rw [hsub]
    have hsol : IsDiracSolution L μ y1L y2L y1R y2R := by
      refine ⟨?_, ?_, ?_, ?_, fun t _ ↦ hderL _ t, fun t _ ↦ hderR _ t, hj1, hj2⟩
      · exact (Complex.continuous_cos.comp
          (continuous_const.mul Complex.continuous_ofReal)).continuousOn
      · exact (Complex.continuous_sin.comp
          (continuous_const.mul Complex.continuous_ofReal)).continuousOn
      · have hcr : Continuous fun t : ℝ ↦ ((Real.pi - t : ℝ) : ℂ) :=
          Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)
        exact ((continuous_const.mul (Complex.continuous_cos.comp
            (continuous_const.mul Complex.continuous_ofReal))).add
          (continuous_const.mul (Complex.continuous_cos.comp
            (continuous_const.mul hcr)))).continuousOn
      · have hcr : Continuous fun t : ℝ ↦ ((Real.pi - t : ℝ) : ℂ) :=
          Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)
        exact ((continuous_const.mul (Complex.continuous_sin.comp
            (continuous_const.mul Complex.continuous_ofReal))).sub
          (continuous_const.mul (Complex.continuous_sin.comp
            (continuous_const.mul hcr)))).continuousOn
    have hc0 : y1L 0 = (Real.cos L.θ : ℂ) := by simp [y1L, hθ0]
    have hs0 : y2L 0 = -(Real.sin L.θ : ℂ) := by simp [y2L, hθ0]
    obtain ⟨hL, hR⟩ := psi_unique L μ hsol hc0 hs0
    refine ⟨fun hlt ↦ ?_, fun hge ↦ ?_⟩
    · rw [psi₁_of_lt_half_pi L μ hlt, psi₂_of_lt_half_pi L μ hlt]
      exact ⟨(hL x ⟨hx.1, hlt.le⟩).1.symm, (hL x ⟨hx.1, hlt.le⟩).2.symm⟩
    · rw [psi₁_of_half_pi_le L μ hge, psi₂_of_half_pi_le L μ hge]
      exact ⟨(hR x ⟨hge, hx.2⟩).1.symm, (hR x ⟨hge, hx.2⟩).2.symm⟩
  have hcos_pi_sub : ∀ (n : ℕ) (x : ℝ),
      Complex.cos (((n : ℝ) : ℂ) * ((Real.pi - x : ℝ) : ℂ)) =
        (-1 : ℂ) ^ n * Complex.cos (((n : ℝ) : ℂ) * (x : ℂ)) := fun n x ↦ by
    have hr : (n : ℝ) * (Real.pi - x) = -((n : ℝ) * x) + (n : ℕ) * Real.pi := by ring
    rw [← Complex.ofReal_mul, ← Complex.ofReal_cos, hr, Real.cos_add_nat_mul_pi,
      Real.cos_neg, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_one, Complex.ofReal_cos, ← Complex.ofReal_mul]
  have hsin_pi_sub : ∀ (n : ℕ) (x : ℝ),
      Complex.sin (((n : ℝ) : ℂ) * ((Real.pi - x : ℝ) : ℂ)) =
        -(-1 : ℂ) ^ n * Complex.sin (((n : ℝ) : ℂ) * (x : ℂ)) := fun n x ↦ by
    have hr : (n : ℝ) * (Real.pi - x) = -((n : ℝ) * x) + (n : ℕ) * Real.pi := by ring
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, hr, Real.sin_add_nat_mul_pi,
      Real.sin_neg, mul_neg, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_sin, ← Complex.ofReal_mul]
    ring
  have hamp_pos : ∀ n : ℕ, 0 < sigmaPlus L.σ + (-1 : ℝ) ^ n * sigmaMinus L.σ := fun n ↦ by
    rw [hsp, hsm]
    rcases Nat.even_or_odd n with he | ho
    · rw [he.neg_one_pow]; norm_num
    · rw [ho.neg_one_pow]; norm_num
  have hpsi1_nat : ∀ (n : ℕ) (x : ℝ), x ∈ Icc (Real.pi / 2) Real.pi →
      psi₁ L ((n : ℝ) : ℂ) x =
        ((sigmaPlus L.σ + (-1 : ℝ) ^ n * sigmaMinus L.σ : ℝ) : ℂ) *
          (Real.cos ((n : ℝ) * x) : ℂ) := fun n x hx ↦ by
    have hmem : x ∈ Icc (0 : ℝ) Real.pi := ⟨le_trans (half_pos Real.pi_pos).le hx.1, hx.2⟩
    rw [((hpsi_exact ((n : ℝ) : ℂ) x hmem).2 hx.1).1, hcos_pi_sub]
    have hcos_eq : Complex.cos (((n : ℝ) : ℂ) * (x : ℂ)) = (Real.cos ((n : ℝ) * x) : ℂ) := by
      rw [← Complex.ofReal_mul, Complex.ofReal_cos]
    rw [hcos_eq]
    push_cast; ring
  have heig_nodes : ∀ n : ℕ, 1 ≤ n → IsEigenvalue L ((n : ℝ) : ℂ) ∧
      ∀ x ∈ Icc (Real.pi / 2) Real.pi,
        psi₁ L ((n : ℝ) : ℂ) x = 0 ↔ ∃ m : ℤ, x = ((m : ℝ) + 1 / 2) * Real.pi / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    refine ⟨?_, ?_⟩
    · rw [← characteristicFunction_eq_zero_iff_isEigenvalue]
      change (Real.sin L.β : ℂ) * psi₁ L ((n : ℝ) : ℂ) Real.pi +
        (Real.cos L.β : ℂ) * psi₂ L ((n : ℝ) : ℂ) Real.pi = 0
      obtain ⟨_, h2⟩ := (hpsi_exact ((n : ℝ) : ℂ) Real.pi ⟨Real.pi_pos.le, le_rfl⟩).2
        (by linarith [Real.pi_pos])
      rw [hβ0, Real.sin_zero, Complex.ofReal_zero, zero_mul, zero_add, h2, hsin_pi_sub]
      have hsin_eq : Complex.sin (((n : ℝ) : ℂ) * (Real.pi : ℂ)) = 0 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, Real.sin_nat_mul_pi, Complex.ofReal_zero]
      rw [hsin_eq]
      ring
    · intro x hx
      rw [hpsi1_nat n x hx, ← Complex.ofReal_mul, Complex.ofReal_eq_zero, mul_eq_zero]
      have ha_ne : sigmaPlus L.σ + (-1 : ℝ) ^ n * sigmaMinus L.σ ≠ 0 := (hamp_pos n).ne'
      simp only [ha_ne, false_or, Real.cos_eq_zero_iff]
      constructor
      · rintro ⟨m, hm⟩
        refine ⟨m, ?_⟩
        field_simp [hn_pos.ne']
        linarith
      · rintro ⟨m, rfl⟩
        refine ⟨m, ?_⟩
        field_simp [hn_pos.ne']
  have hnode_val : ∀ (n j : ℕ) (x : ℝ),
      nodeRightAsymp L n j x = (j : ℝ) * Real.pi / (n : ℝ) := by
    intro n j x
    rw [nodeRightAsymp_def, hγ_s n, hT1_all n, div_zero, Real.arctan_zero, hρ0 x]
    have hE0 : eigenvalueShiftLimit L n = 0 := by
      rw [eigenvalueShiftLimit_def, hθ0, hβ0, hm0]
      simp
    rw [hE0]
    have hT2_0 : nodalT2Star L n x = 0 := by
      rw [nodalT2Star_def, hθ0, hm0, hE0]
      simp
    have hM_0 : nodalMStar L n x = 0 := by
      rw [nodalMStar_def, hθ0, hm0, hE0]
      simp
    rw [hT2_0, hM_0]
    simp
  have hnode_gap : ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Icc (Real.pi / 2) Real.pi,
      psi₁ L ((n : ℝ) : ℂ) x = 0 → ∀ j : ℕ,
        Real.pi / 2 ≤ (n : ℝ) ^ 2 * |x - nodeRightAsymp L n j x| := by
    intro n hn x hx hpsi0 j
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    obtain ⟨m, rfl⟩ := ((heig_nodes n hn).2 x hx).mp hpsi0
    rw [hnode_val n j]
    have hsub : ((m : ℝ) + 1 / 2) * Real.pi / (n : ℝ) - (j : ℝ) * Real.pi / (n : ℝ) =
        (((m - (j : ℤ) : ℤ) : ℝ) + 1 / 2) * Real.pi / (n : ℝ) := by
      push_cast; ring
    rw [hsub, abs_div, abs_of_pos hn_pos, abs_mul, abs_of_pos Real.pi_pos]
    have hhalf_le : (1 / 2 : ℝ) ≤ |((m - (j : ℤ) : ℤ) : ℝ) + 1 / 2| := by
      have hdist : 0 ≤ (m - (j : ℤ)) ∨ (m - (j : ℤ)) ≤ -1 := by omega
      rcases hdist with h0 | h1
      · have : (0 : ℝ) ≤ ((m - (j : ℤ) : ℤ) : ℝ) := by exact_mod_cast h0
        rw [abs_of_nonneg (by linarith)]; linarith
      · have : ((m - (j : ℤ) : ℤ) : ℝ) ≤ -1 := by exact_mod_cast h1
        rw [abs_of_nonpos (by linarith)]; linarith
    have h1 : Real.pi / 2 ≤ (n : ℝ) * (|((m - (j : ℤ) : ℤ) : ℝ) + 1 / 2| * Real.pi) := by
      calc Real.pi / 2 = 1 * ((1 / 2 : ℝ) * Real.pi) := by ring
        _ ≤ (n : ℝ) * (|((m - (j : ℤ) : ℤ) : ℝ) + 1 / 2| * Real.pi) :=
          mul_le_mul hn1 (mul_le_mul_of_nonneg_right hhalf_le Real.pi_pos.le) (by positivity)
            hn_pos.le
    calc Real.pi / 2 ≤ (n : ℝ) * (|((m - (j : ℤ) : ℤ) : ℝ) + 1 / 2| * Real.pi) := h1
      _ = (n : ℝ) ^ 2 * (|((m - (j : ℤ) : ℤ) : ℝ) + 1 / 2| * Real.pi / (n : ℝ)) := by
          field_simp [hn_pos.ne']
  refine ⟨hquad, fun n ↦ ⟨hT1_all n, hC1_ne n⟩, heig_nodes, hnode_gap, ?_⟩
  let x₀ : ℝ := 3 * Real.pi / 4
  let k_seq : ℕ → ℕ := fun r ↦ 2 * (r + 1)
  let j_seq : ℕ → ℕ := fun r ↦ 3 * (r + 1)
  let x_seq : ℕ → ℝ := fun r ↦ ((3 * (r + 1) : ℝ) + 1 / 2) * Real.pi / (4 * (r + 1) : ℝ)
  have hk_top : Tendsto k_seq atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun r hr ↦ by dsimp only [k_seq]; omega⟩
  have hseq_eq : ∀ r : ℕ, x_seq r = 3 * Real.pi / 4 + Real.pi / (8 * ((r : ℝ) + 1)) := fun r ↦ by
    dsimp only [x_seq]
    have hr_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    field_simp [hr_pos.ne']; ring
  have hx_lim : Tendsto x_seq atTop (𝓝 x₀) := by
    have hev : x_seq = fun r : ℕ ↦ 3 * Real.pi / 4 + Real.pi / (8 * ((r : ℝ) + 1)) := by
      ext r; exact hseq_eq r
    rw [hev]
    have htail : Tendsto (fun r : ℕ ↦ Real.pi / (8 * ((r : ℝ) + 1))) atTop (𝓝 0) := by
      have hid : (fun r : ℕ ↦ Real.pi / (8 * ((r : ℝ) + 1))) =
          fun r : ℕ ↦ (Real.pi / 8) * ((r : ℝ) + 1)⁻¹ := by
        ext r; rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
      rw [hid]
      simpa using (tendsto_const_nhds (x := Real.pi / 8)).mul tendsto_inv_atTop_zero_nat_add_one
    simpa [x₀] using (tendsto_const_nhds (x := 3 * Real.pi / 4)).add htail
  have hx_mem_zero : ∀ r : ℕ, x_seq r ∈ Ioo (Real.pi / 2) Real.pi ∧
      psi₁ L ((2 * k_seq r : ℝ) : ℂ) (x_seq r) = 0 := fun r ↦ by
    have hr_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have hr1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
    have hmem : x_seq r ∈ Ioo (Real.pi / 2) Real.pi := by
      rw [hseq_eq]
      constructor
      · have : 0 < Real.pi / (8 * ((r : ℝ) + 1)) := by positivity
        linarith [Real.pi_pos]
      · have : Real.pi / (8 * ((r : ℝ) + 1)) ≤ Real.pi / 8 := by
          gcongr; linarith
        linarith [Real.pi_pos]
    refine ⟨hmem, ?_⟩
    have hn_ge : 1 ≤ 2 * k_seq r := by dsimp only [k_seq]; omega
    have hcast : (2 * k_seq r : ℝ) = ((2 * k_seq r : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]
    refine ((heig_nodes (2 * k_seq r) hn_ge).2 (x_seq r) ⟨hmem.1.le, hmem.2.le⟩).mpr ?_
    refine ⟨(3 * (r + 1) : ℤ), ?_⟩
    dsimp only [x_seq, k_seq]
    push_cast
    field_simp [hr_pos.ne']; ring
  have hlim_phi : Tendsto (fun r ↦ (2 * k_seq r : ℝ) *
      (x_seq r - (j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ))) atTop (𝓝 (Real.pi / 2)) := by
    have hev : (fun r : ℕ ↦ (2 * k_seq r : ℝ) *
        (x_seq r - (j_seq r : ℝ) * Real.pi / (2 * k_seq r : ℝ))) =
        fun _ : ℕ ↦ Real.pi / 2 := by
      ext r
      dsimp only [k_seq, j_seq, x_seq]
      have hr_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
      push_cast
      field_simp [hr_pos.ne']; ring
    rw [hev]
    exact tendsto_const_nhds
  have hphi2_ne : phi2 L x₀ ≠ Real.pi / 2 := by
    rw [phi2_def, hρ0, hγ_E, hT1_all 0, div_zero, Real.arctan_zero]
    simpa [zero_div, zero_mul, zero_add, add_zero] using (half_pos Real.pi_pos).ne
  exact ⟨hk_top, hx_lim, hx_mem_zero, hlim_phi, hphi2_ne⟩
where
  tendsto_inv_atTop_zero_nat_add_one : Tendsto (fun r : ℕ ↦ ((r : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

/-- Counterexample showing `L.θ ≠ 0` is strictly required for mass reconstruction and uniqueness in
Theorem 3 (`main.tex:86, 761–784`): on `zeroThetaMassProblem m₀`
(`V = 0, θ = 0, β = 0, σ = 1`), `L₁ := zeroThetaMassProblem 1` and `L₂ := zeroThetaMassProblem (-1)`
satisfy all standing assumptions with `L₁.θ = 0`, distinct masses `L₁.m ≠ L₂.m`, yet identical
eigenvalues `μ_n = √(n^2 + 1)`, identical eigenfunction zeros `ψ₁(x, μ_n) = cos(nx)`, identical
nodal sets `E₀` and `E`, and identical asymptotic limit functions `Φ` and `Ψ`. -/
theorem theorem3_zero_theta_counterexample :
    let L₁ := zeroThetaMassProblem 1
    let L₂ := zeroThetaMassProblem (-1)
    let μ : ℕ → ℝ := fun n ↦ Real.sqrt ((n : ℝ) ^ 2 + 1)
    L₁.θ = 0 ∧ L₁.m ≠ L₂.m ∧
    (∀ n : ℕ, 1 ≤ n →
      IsEigenvalue L₁ (μ n : ℂ) ∧ IsEigenvalue L₂ (μ n : ℂ) ∧
      |μ n - unperturbedEigenvalue L₁ n| ≤ 1 / (n : ℝ) ∧
      |μ n - unperturbedEigenvalue L₂ n| ≤ 1 / (n : ℝ)) ∧
    evenNodalSet L₁ μ = evenNodalSet L₂ μ ∧
    nodalSet L₁ μ = nodalSet L₂ μ ∧
    (∀ x ∈ Ioo (0 : ℝ) (Real.pi / 2), phi L₁ x = phi L₂ x) ∧
    (∀ x ∈ Ioo (Real.pi / 2) Real.pi, phi L₁ x = phi L₂ x) ∧
    (∀ x ∈ Ioo (0 : ℝ) (Real.pi / 2), psiLimit L₁ x = psiLimit L₂ x) ∧
    (∀ x ∈ Ioo (Real.pi / 2) Real.pi, psiLimit L₁ x = psiLimit L₂ x) := by
  intro L₁ L₂ μ
  have hθ1 : L₁.θ = 0 := rfl
  have hθ2 : L₂.θ = 0 := rfl
  have hβ1 : L₁.β = 0 := rfl
  have hβ2 : L₂.β = 0 := rfl
  have hσ1 : L₁.σ = 1 := rfl
  have hσ2 : L₂.σ = 1 := rfl
  have hm_ne : L₁.m ≠ L₂.m := by dsimp only [L₁, L₂, zeroThetaMassProblem]; norm_num
  have hρ1 : ∀ x, rho L₁.V x = 0 := fun x ↦ by dsimp only [L₁, zeroThetaMassProblem, rho]; simp
  have hρ2 : ∀ x, rho L₂.V x = 0 := fun x ↦ by dsimp only [L₂, zeroThetaMassProblem, rho]; simp
  have hγ1 : gammaParam L₁ = 0 := by rw [gammaParam_def, hσ1]; simp [sigmaMinus]
  have hγ2 : gammaParam L₂ = 0 := by rw [gammaParam_def, hσ2]; simp [sigmaMinus]
  have hγ_s1 : ∀ n : ℕ, gammaShift L₁ n = 0 := fun n ↦ by
    rw [gammaShift_def, hγ1, hθ1, hβ1]; simp
  have hγ_s2 : ∀ n : ℕ, gammaShift L₂ n = 0 := fun n ↦ by
    rw [gammaShift_def, hγ2, hθ2, hβ2]; simp
  have hγE1 : gammaShiftEven L₁ = 0 := hγ_s1 0
  have hγE2 : gammaShiftEven L₂ = 0 := hγ_s2 0
  have hT1_1 : nodalT1Star L₁ 0 = 0 := by rw [nodalT1Star_def, hγ1, hθ1, hβ1, hρ1]; simp
  have hT1_2 : nodalT1Star L₂ 0 = 0 := by rw [nodalT1Star_def, hγ2, hθ2, hβ2, hρ2]; simp
  have hC1_1 : nodalC1Star L₁ 0 = -1 := by
    rw [nodalC1Star_def, hγ1, hθ1, hβ1, hρ1, hσ1]; simp [sigmaPlus, sigmaMinus]
  have hC1_2 : nodalC1Star L₂ 0 = -1 := by
    rw [nodalC1Star_def, hγ2, hθ2, hβ2, hρ2, hσ2]; simp [sigmaPlus, sigmaMinus]
  have hE1 : eigenvalueShiftLimit L₁ 0 = Real.pi / 2 := by
    rw [eigenvalueShiftLimit_def, hγ1, hσ1, hθ1, hβ1]
    have hm1 : L₁.m ^ 2 = 1 := by dsimp only [L₁, zeroThetaMassProblem]; norm_num
    have hsp : sigmaPlus (1 : ℝ) = 1 := by simp [sigmaPlus]
    have hsm : sigmaMinus (1 : ℝ) = 0 := by simp [sigmaMinus]
    rw [hm1, hsp, hsm]
    simp
  have hE2 : eigenvalueShiftLimit L₂ 0 = Real.pi / 2 := by
    rw [eigenvalueShiftLimit_def, hγ2, hσ2, hθ2, hβ2]
    have hm2 : L₂.m ^ 2 = 1 := by dsimp only [L₂, zeroThetaMassProblem]; norm_num
    have hsp : sigmaPlus (1 : ℝ) = 1 := by simp [sigmaPlus]
    have hsm : sigmaMinus (1 : ℝ) = 0 := by simp [sigmaMinus]
    rw [hm2, hsp, hsm]
    simp
  have hT2_eq : ∀ x, nodalT2Star L₁ 0 x = nodalT2Star L₂ 0 x := fun x ↦ by
    have hm1 : L₁.m ^ 2 = 1 := by dsimp only [L₁, zeroThetaMassProblem]; norm_num
    have hm2 : L₂.m ^ 2 = 1 := by dsimp only [L₂, zeroThetaMassProblem]; norm_num
    have hsp1 : sigmaPlus (1 : ℝ) = 1 := by simp [sigmaPlus]
    have hsm1 : sigmaMinus (1 : ℝ) = 0 := by simp [sigmaMinus]
    rw [nodalT2Star_def, nodalT2Star_def, hθ1, hθ2, hσ1, hσ2, hsp1, hsm1, hm1, hm2]
    simp
  have hM_eq : ∀ x, nodalMStar L₁ 0 x = nodalMStar L₂ 0 x := fun x ↦ by
    have hm1 : L₁.m ^ 2 = 1 := by dsimp only [L₁, zeroThetaMassProblem]; norm_num
    have hm2 : L₂.m ^ 2 = 1 := by dsimp only [L₂, zeroThetaMassProblem]; norm_num
    have hsp1 : sigmaPlus (1 : ℝ) = 1 := by simp [sigmaPlus]
    have hsm1 : sigmaMinus (1 : ℝ) = 0 := by simp [sigmaMinus]
    rw [nodalMStar_def, nodalMStar_def, hθ1, hθ2, hσ1, hσ2, hsp1, hsm1, hm1, hm2]
    simp
  have hsol_zero : ∀ (m₀ : ℝ) (_ : m₀ ^ 2 = 1) (n : ℕ), 1 ≤ n →
      let L := zeroThetaMassProblem m₀
      let c := (n : ℝ) / (μ n + m₀)
      ∀ x ∈ Icc (0 : ℝ) Real.pi,
        psi₁ L (μ n : ℂ) x = (Real.cos ((n : ℝ) * x) : ℂ) ∧
        psi₂ L (μ n : ℂ) x = (c * Real.sin ((n : ℝ) * x) : ℂ) := by
    intro m₀ hm_sq n hn L c x hx
    have hμ_pos : 0 < μ n := Real.sqrt_pos.mpr (by positivity)
    have hsq : μ n ^ 2 = (n : ℝ) ^ 2 + 1 := Real.sq_sqrt (by positivity)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hμ_gt1 : 1 < μ n := by
      have h1 : (1 : ℝ) < (n : ℝ) ^ 2 + 1 := by nlinarith
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt ((n : ℝ) ^ 2 + 1) := Real.sqrt_lt_sqrt (by norm_num) h1
    have hm_abs : |m₀| = 1 := by
      have h1 : |m₀| ^ 2 = 1 ^ 2 := by rw [sq_abs, hm_sq, one_pow]
      nlinarith [abs_nonneg m₀]
    have hden : μ n + m₀ ≠ 0 := by
      have hlo : -1 ≤ m₀ := (abs_le.mp hm_abs.le).1
      linarith
    have hc_add : (μ n + m₀) * c = (n : ℝ) := by
      dsimp only [c]
      exact mul_div_cancel₀ _ hden
    let y1 : ℝ → ℂ := fun t ↦ Complex.cos (((n : ℝ) : ℂ) * (t : ℂ))
    let y2 : ℝ → ℂ := fun t ↦ (c : ℂ) * Complex.sin (((n : ℝ) : ℂ) * (t : ℂ))
    have hV0 : ∀ t, L.V t = 0 := fun _ ↦ rfl
    have hder : ∀ (s : Set ℝ) (t : ℝ),
        HasDerivWithinAt y1 (((L.V t - L.m : ℝ) : ℂ) * y2 t - (μ n : ℂ) * y2 t) s t ∧
        HasDerivWithinAt y2 ((μ n : ℂ) * y1 t - ((L.V t + L.m : ℝ) : ℂ) * y1 t) s t := by
      intro s t
      have ha : HasDerivAt (fun r : ℝ ↦ ((n : ℝ) : ℂ) * (r : ℂ)) ((n : ℝ) : ℂ) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul ((n : ℝ) : ℂ)
      have hc := (Complex.hasDerivAt_cos (((n : ℝ) : ℂ) * (t : ℂ))).scomp t ha
      have hs := ((Complex.hasDerivAt_sin (((n : ℝ) : ℂ) * (t : ℂ))).scomp t ha).const_mul (c : ℂ)
      refine ⟨hc.hasDerivWithinAt.congr_deriv ?_, hs.hasDerivWithinAt.congr_deriv ?_⟩
      · dsimp only [y2]
        have hm_eq : L.m = m₀ := rfl
        rw [hV0, hm_eq, zero_sub, smul_eq_mul]
        have h1 : (-m₀ - μ n) * c = -(n : ℝ) := by linear_combination -hc_add
        have h1C : (((-m₀ : ℝ) : ℂ) - (μ n : ℂ)) * (c : ℂ) = -((n : ℝ) : ℂ) := by
          exact_mod_cast h1
        calc ((n : ℝ) : ℂ) * -Complex.sin (((n : ℝ) : ℂ) * (t : ℂ))
            = (-((n : ℝ) : ℂ)) * Complex.sin (((n : ℝ) : ℂ) * (t : ℂ)) := by ring
          _ = ((((-m₀ : ℝ) : ℂ) - (μ n : ℂ)) * (c : ℂ)) *
                Complex.sin (((n : ℝ) : ℂ) * (t : ℂ)) := by rw [← h1C]
          _ = ((-m₀ : ℝ) : ℂ) * ((c : ℂ) * Complex.sin (((n : ℝ) : ℂ) * (t : ℂ))) -
                (μ n : ℂ) * ((c : ℂ) * Complex.sin (((n : ℝ) : ℂ) * (t : ℂ))) := by ring
      · dsimp only [y1]
        have hm_eq : L.m = m₀ := rfl
        rw [hV0, hm_eq, zero_add, smul_eq_mul]
        have h1 : c * (n : ℝ) = μ n - m₀ := by
          dsimp only [c]
          rw [div_mul_eq_mul_div, ← sq, div_eq_iff hden]
          rw [show (μ n - m₀) * (μ n + m₀) = μ n ^ 2 - m₀ ^ 2 by ring, hsq, hm_sq]
          ring
        have h1C : (c : ℂ) * ((n : ℝ) : ℂ) = (μ n : ℂ) - (m₀ : ℂ) := by exact_mod_cast h1
        calc (c : ℂ) * (((n : ℝ) : ℂ) * Complex.cos (((n : ℝ) : ℂ) * (t : ℂ)))
            = ((c : ℂ) * ((n : ℝ) : ℂ)) * Complex.cos (((n : ℝ) : ℂ) * (t : ℂ)) := by ring
          _ = ((μ n : ℂ) - (m₀ : ℂ)) * Complex.cos (((n : ℝ) : ℂ) * (t : ℂ)) := by rw [h1C]
          _ = (μ n : ℂ) * Complex.cos (((n : ℝ) : ℂ) * (t : ℂ)) -
                (m₀ : ℂ) * Complex.cos (((n : ℝ) : ℂ) * (t : ℂ)) := by ring
    have hσ1 : L.σ = 1 := rfl
    have hθ0' : L.θ = 0 := rfl
    have hcont1 : Continuous y1 :=
      Complex.continuous_cos.comp (continuous_const.mul Complex.continuous_ofReal)
    have hcont2 : Continuous y2 :=
      continuous_const.mul
        (Complex.continuous_sin.comp (continuous_const.mul Complex.continuous_ofReal))
    have hsol : IsDiracSolution L (μ n : ℂ) y1 y2 y1 y2 := by
      refine ⟨hcont1.continuousOn, hcont2.continuousOn, hcont1.continuousOn, hcont2.continuousOn,
        fun t _ ↦ hder _ t, fun t _ ↦ hder _ t, ?_, ?_⟩
      · simp [hσ1]
      · simp [hσ1]
    have hc0 : y1 0 = (Real.cos L.θ : ℂ) := by simp [y1, hθ0']
    have hs0 : y2 0 = -(Real.sin L.θ : ℂ) := by simp [y2, hθ0']
    obtain ⟨hL, hR⟩ := psi_unique L (μ n : ℂ) hsol hc0 hs0
    have hy1_eq : y1 x = (Real.cos ((n : ℝ) * x) : ℂ) := by
      dsimp only [y1]; rw [← Complex.ofReal_mul, Complex.ofReal_cos]
    have hy2_eq : y2 x = (c * Real.sin ((n : ℝ) * x) : ℂ) := by
      dsimp only [y2]; rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, ← Complex.ofReal_mul]
    by_cases hlt : x < Real.pi / 2
    · rw [psi₁_of_lt_half_pi L (μ n : ℂ) hlt, psi₂_of_lt_half_pi L (μ n : ℂ) hlt]
      exact ⟨(hL x ⟨hx.1, hlt.le⟩).1.symm.trans hy1_eq,
        (hL x ⟨hx.1, hlt.le⟩).2.symm.trans hy2_eq⟩
    · have hge : Real.pi / 2 ≤ x := not_lt.mp hlt
      rw [psi₁_of_half_pi_le L (μ n : ℂ) hge, psi₂_of_half_pi_le L (μ n : ℂ) hge]
      exact ⟨(hR x ⟨hge, hx.2⟩).1.symm.trans hy1_eq,
        (hR x ⟨hge, hx.2⟩).2.symm.trans hy2_eq⟩
  have heig_all : ∀ n : ℕ, 1 ≤ n →
      IsEigenvalue L₁ (μ n : ℂ) ∧ IsEigenvalue L₂ (μ n : ℂ) ∧
      |μ n - unperturbedEigenvalue L₁ n| ≤ 1 / (n : ℝ) ∧
      |μ n - unperturbedEigenvalue L₂ n| ≤ 1 / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hμ0_1 : unperturbedEigenvalue L₁ n = (n : ℝ) := by
      rw [unperturbedEigenvalue_def, hθ1, hβ1, hγ1]; simp
    have hμ0_2 : unperturbedEigenvalue L₂ n = (n : ℝ) := by
      rw [unperturbedEigenvalue_def, hθ2, hβ2, hγ2]; simp
    have hgap : |μ n - (n : ℝ)| ≤ 1 / (n : ℝ) := by
      have hsq : μ n ^ 2 = (n : ℝ) ^ 2 + 1 := Real.sq_sqrt (by positivity)
      have hμ_ge_n : (n : ℝ) ≤ μ n := by
        calc (n : ℝ) = Real.sqrt ((n : ℝ) ^ 2) := (Real.sqrt_sq hn_pos.le).symm
          _ ≤ Real.sqrt ((n : ℝ) ^ 2 + 1) := Real.sqrt_le_sqrt (by linarith)
      have hpos_sum : 0 < μ n + (n : ℝ) := by linarith
      have h1 : (μ n - (n : ℝ)) * (μ n + (n : ℝ)) = 1 := by
        calc (μ n - (n : ℝ)) * (μ n + (n : ℝ)) = μ n ^ 2 - (n : ℝ) ^ 2 := by ring
          _ = 1 := by linarith
      rw [abs_of_nonneg (sub_nonneg.mpr hμ_ge_n)]
      have hdiv : μ n - (n : ℝ) = 1 / (μ n + (n : ℝ)) := by
        rw [eq_div_iff hpos_sum.ne']; exact h1
      rw [hdiv]
      exact one_div_le_one_div_of_le hn_pos (by linarith)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← characteristicFunction_eq_zero_iff_isEigenvalue]
      change (Real.sin L₁.β : ℂ) * psi₁ L₁ (μ n : ℂ) Real.pi +
        (Real.cos L₁.β : ℂ) * psi₂ L₁ (μ n : ℂ) Real.pi = 0
      have h2 := (hsol_zero 1 (by norm_num) n hn Real.pi ⟨Real.pi_pos.le, le_rfl⟩).2
      have hL1_eq : L₁ = zeroThetaMassProblem 1 := rfl
      rw [hβ1, Real.sin_zero, Complex.ofReal_zero, zero_mul, zero_add, Real.cos_zero,
        Complex.ofReal_one, one_mul, hL1_eq, h2, Real.sin_nat_mul_pi]
      simp
    · rw [← characteristicFunction_eq_zero_iff_isEigenvalue]
      change (Real.sin L₂.β : ℂ) * psi₁ L₂ (μ n : ℂ) Real.pi +
        (Real.cos L₂.β : ℂ) * psi₂ L₂ (μ n : ℂ) Real.pi = 0
      have h2 := (hsol_zero (-1) (by norm_num) n hn Real.pi ⟨Real.pi_pos.le, le_rfl⟩).2
      have hL2_eq : L₂ = zeroThetaMassProblem (-1) := rfl
      rw [hβ2, Real.sin_zero, Complex.ofReal_zero, zero_mul, zero_add, Real.cos_zero,
        Complex.ofReal_one, one_mul, hL2_eq, h2, Real.sin_nat_mul_pi]
      simp
    · rwa [hμ0_1]
    · rwa [hμ0_2]
  have heven_eq : evenNodalSet L₁ μ = evenNodalSet L₂ μ := by
    ext x
    simp only [mem_evenNodalSet_iff]
    constructor <;> rintro ⟨hx, k, hk, hpsi⟩
    · refine ⟨hx, k, hk, ?_⟩
      have h1 := (hsol_zero 1 (by norm_num) (2 * k) (by omega) x ⟨hx.1.le, hx.2.le⟩).1
      have h2 := (hsol_zero (-1) (by norm_num) (2 * k) (by omega) x ⟨hx.1.le, hx.2.le⟩).1
      change psi₁ (zeroThetaMassProblem 1) (μ (2 * k) : ℂ) x = 0 at hpsi
      change psi₁ (zeroThetaMassProblem (-1)) (μ (2 * k) : ℂ) x = 0
      rwa [h2, ← h1]
    · refine ⟨hx, k, hk, ?_⟩
      have h1 := (hsol_zero 1 (by norm_num) (2 * k) (by omega) x ⟨hx.1.le, hx.2.le⟩).1
      have h2 := (hsol_zero (-1) (by norm_num) (2 * k) (by omega) x ⟨hx.1.le, hx.2.le⟩).1
      change psi₁ (zeroThetaMassProblem (-1)) (μ (2 * k) : ℂ) x = 0 at hpsi
      change psi₁ (zeroThetaMassProblem 1) (μ (2 * k) : ℂ) x = 0
      rwa [h1, ← h2]
  have hnodal_eq : nodalSet L₁ μ = nodalSet L₂ μ := by
    ext x
    change (x ∈ Ioo (0 : ℝ) Real.pi ∧ ∃ n : ℕ, 1 ≤ n ∧ psi₁ L₁ (μ n : ℂ) x = 0) ↔
      (x ∈ Ioo (0 : ℝ) Real.pi ∧ ∃ n : ℕ, 1 ≤ n ∧ psi₁ L₂ (μ n : ℂ) x = 0)
    constructor <;> rintro ⟨hx, n, hn, hpsi⟩
    · refine ⟨hx, n, hn, ?_⟩
      have h1 := (hsol_zero 1 (by norm_num) n hn x ⟨hx.1.le, hx.2.le⟩).1
      have h2 := (hsol_zero (-1) (by norm_num) n hn x ⟨hx.1.le, hx.2.le⟩).1
      change psi₁ (zeroThetaMassProblem 1) (μ n : ℂ) x = 0 at hpsi
      change psi₁ (zeroThetaMassProblem (-1)) (μ n : ℂ) x = 0
      rwa [h2, ← h1]
    · refine ⟨hx, n, hn, ?_⟩
      have h1 := (hsol_zero 1 (by norm_num) n hn x ⟨hx.1.le, hx.2.le⟩).1
      have h2 := (hsol_zero (-1) (by norm_num) n hn x ⟨hx.1.le, hx.2.le⟩).1
      change psi₁ (zeroThetaMassProblem (-1)) (μ n : ℂ) x = 0 at hpsi
      change psi₁ (zeroThetaMassProblem 1) (μ n : ℂ) x = 0
      rwa [h1, ← h2]
  have hphi1_eq : ∀ x, phi1 L₁ x = phi1 L₂ x := fun x ↦ by
    rw [phi1_def, phi1_def, hρ1, hρ2, hγE1, hγE2, hθ1, hθ2]
  have hphi2_eq : ∀ x, phi2 L₁ x = phi2 L₂ x := fun x ↦ by
    rw [phi2_def, phi2_def, hρ1, hρ2, hγE1, hγE2, hT1_1, hT1_2, hC1_1, hC1_2]
  have hpsi1_eq : ∀ x, psi1Limit L₁ x = psi1Limit L₂ x := fun x ↦ by
    have hm1 : L₁.m ^ 2 = 1 := by dsimp only [L₁, zeroThetaMassProblem]; norm_num
    have hm2 : L₂.m ^ 2 = 1 := by dsimp only [L₂, zeroThetaMassProblem]; norm_num
    rw [psi1Limit_def, psi1Limit_def, hγE1, hγE2, hE1, hE2, hρ1, hρ2, hθ1, hθ2, hm1, hm2]
    simp
  have hpsi2_eq : ∀ x, psi2Limit L₁ x = psi2Limit L₂ x := fun x ↦ by
    rw [psi2Limit_def, psi2Limit_def, hγE1, hγE2, hE1, hE2, hρ1, hρ2, hT1_1, hT1_2, hC1_1, hC1_2,
      nodalMStarLimit_def, nodalMStarLimit_def, nodalT2StarLimit_def, nodalT2StarLimit_def,
      hM_eq, hT2_eq]
  refine ⟨hθ1, hm_ne, heig_all, heven_eq, hnodal_eq, fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [phi_of_lt_half_pi L₁ hx.2, phi_of_lt_half_pi L₂ hx.2, hphi1_eq]
  · rw [phi_of_half_pi_lt L₁ hx.1, phi_of_half_pi_lt L₂ hx.1, hphi2_eq]
  · have hp1 : psiLimit L₁ x = psi1Limit L₁ x := ite_eq_left_iff.mpr fun h ↦ absurd hx.2 h
    have hp2 : psiLimit L₂ x = psi1Limit L₂ x := ite_eq_left_iff.mpr fun h ↦ absurd hx.2 h
    rw [hp1, hp2, hpsi1_eq]
  · have hp1 : psiLimit L₁ x = psi2Limit L₁ x :=
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx.1.le)
    have hp2 : psiLimit L₂ x = psi2Limit L₂ x :=
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx.1.le)
    rw [hp1, hp2, hpsi2_eq]

end

end Papers.arxiv_2503_01403
