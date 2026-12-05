module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward M. Terrell, Boyce E. Griffith, "An
   efficient and accurate semi-implicit time integration scheme for dynamics in nearly- and
   fully-incompressible hyperelastic solids", arXiv:2502.14284 (v1),
   https://arxiv.org/abs/2502.14284v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_2502_14284.ModalAnalysis

/-!
# Spectral Stability and Instability Theorems for MSBDF2 and FEBDF2 (Section 4.2)

Proves the complete linear spectral stability and instability theorems for `MSBDF2` (Section 4.2.1)
and `FEBDF2` (Section 4.2.2) of Terrell and Griffith (`arXiv:2502.14284v1`) on top of the modal
amplification matrices and Routh-Hurwitz framework in `ModalAnalysis.lean`:

- `msbdf2_exists_real_unstable_eigenvalue`: when `0 ≤ c` and `Δt² (3λ - c) > 16`, `G_{MS}` admits
  a real eigenvalue `ω < -1` (`|ω| > 1`).
- `msbdf2_small_dt_unstable_of_lt_lam` & `msbdf2_zero_bulk_unstable_for_all_dt`: when `0 ≤ c < λ`
  (including `c = 0.75 λ` and `c = 0`) and `c² Δt² < λ - c`, `G_{MS}` possesses an unstable
  complex eigenvalue `‖ω‖ > 1` (for `c = 0`, for EVERY time step `Δt > 0`).
- `msbdf2_sufficient_bulk_stable`, `msbdf2_unconditional_stable_of_three_lam_le`, &
  `msbdf2_unconditional_stable_iff_three_lam_le`: when `c ≥ λ > 0` and `Δt² (3λ - c) < 16`, every
  eigenvalue `ω ∈ ℂ` of `G_{MS}` satisfies `‖ω‖ < 1`, and stability for all `Δt > 0` holds if and
  only if `c ≥ 3λ`.
- `febdf2_cfl_stable` & `febdf2_physical_cfl_half_stable`: for ANY bulk stiffness `c ≥ 0`
  (including `c = 0` and uniformly as `c → ∞`), `FEBDF2` satisfies `‖ω‖ < 1` under the shear-wave
  CFL condition `0 < Δt ≤ (1/2)(h / c_μ)` (`CFL = 0.5`).

## Formalization Notes

Section 4.2.1 (`terrell_MSBDF2_FEBDF2.tex`, line 413) heuristically states from Figure 1 that if
`c ≥ ~0.75 λ`, `|ω| < 1` and stability is ensured for all time step sizes. For the true BDF2 modal
matrix `msbdf2ModalAmp Δt λ c`, `0 ≤ c < λ` is unstable (`‖ω‖ > 1`) for all small `0 < Δt` with
`c² Δt² < λ - c`, and `0 ≤ c < 3λ` admits a real unstable eigenvalue `ω < -1` whenever
`Δt² (3λ - c) > 16`; stability for all `Δt > 0` holds iff `c ≥ 3λ` (see
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2502_14284

open Complex Matrix Filter Topology

/-! ### 1. Polynomial Asymptotics Helper Lemmas -/

private lemma exists_gt_hurwitzElimPoly_lt_neg_one {A : ℝ} (hA : 0 < A) (a₂ a₁ a₀ B : ℝ) :
    ∃ x : ℝ, B ≤ x ∧ hurwitzElimPoly A a₂ a₁ a₀ x < -1 := by
  set c₅ := |384 * A ^ 3|
  set c₄ := |768 * A ^ 3 + 32 * A ^ 2 * a₂|
  set c₃ := |512 * A ^ 3 + 128 * A ^ 2 * a₂|
  set c₂ := |4 * A * a₂ ^ 2 + 128 * A ^ 2 * a₂ + 16 * A ^ 2 * a₁ - 16 * A ^ 2 * a₀|
  set c₁ := |8 * A * a₂ ^ 2 + 32 * A ^ 2 * a₁ - 32 * A ^ 2 * a₀|
  set c₀ := |A * (4 * a₂ * a₁ - a₁ ^ 2 - 16 * A * a₀)|
  set S := c₅ + c₄ + c₃ + c₂ + c₁ + c₀ + 2
  set x := max B (max 1 (S / (32 * A ^ 3)))
  refine ⟨x, le_max_left _ _, ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) (le_max_right _ _)
  have hxS : S / (32 * A ^ 3) ≤ x := le_trans (le_max_right _ _) (le_max_right _ _)
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hA3 : 0 < 32 * A ^ 3 := by positivity
  have hSx : S ≤ 32 * A ^ 3 * x := by
    have h := (div_le_iff₀ hA3).mp hxS
    linarith
  have hp5 : 0 ≤ x ^ 5 := pow_nonneg hx_pos.le 5
  have hx4_le : x ^ 4 ≤ x ^ 5 := pow_le_pow_right₀ hx1 (by decide)
  have hx3_le : x ^ 3 ≤ x ^ 5 := pow_le_pow_right₀ hx1 (by decide)
  have hx2_le : x ^ 2 ≤ x ^ 5 := pow_le_pow_right₀ hx1 (by decide)
  have hx1_le : x ≤ x ^ 5 := by simpa using pow_le_pow_right₀ hx1 (by decide : 1 ≤ 5)
  have hx0_le : 1 ≤ x ^ 5 := one_le_pow₀ hx1
  have hexpand :
      hurwitzElimPoly A a₂ a₁ a₀ x =
        -(64 * A ^ 3 * x ^ 6 + 384 * A ^ 3 * x ^ 5 +
          (768 * A ^ 3 + 32 * A ^ 2 * a₂) * x ^ 4 +
          (512 * A ^ 3 + 128 * A ^ 2 * a₂) * x ^ 3 +
          (4 * A * a₂ ^ 2 + 128 * A ^ 2 * a₂ + 16 * A ^ 2 * a₁ - 16 * A ^ 2 * a₀) * x ^ 2 +
          (8 * A * a₂ ^ 2 + 32 * A ^ 2 * a₁ - 32 * A ^ 2 * a₀) * x +
          A * (4 * a₂ * a₁ - a₁ ^ 2 - 16 * A * a₀)) := by
    rw [hurwitzElimPoly_apply]
    ring
  have hb5 : -c₅ * x ^ 5 ≤ 384 * A ^ 3 * x ^ 5 := by
    have h := neg_abs_le (384 * A ^ 3)
    exact mul_le_mul_of_nonneg_right h hp5
  have hb4 : -c₄ * x ^ 5 ≤ (768 * A ^ 3 + 32 * A ^ 2 * a₂) * x ^ 4 := by
    have h1 : -c₄ * x ^ 4 ≤ (768 * A ^ 3 + 32 * A ^ 2 * a₂) * x ^ 4 :=
      mul_le_mul_of_nonneg_right (neg_abs_le _) (pow_nonneg hx_pos.le 4)
    have h2 : -c₄ * x ^ 5 ≤ -c₄ * x ^ 4 := by
      nlinarith [abs_nonneg (768 * A ^ 3 + 32 * A ^ 2 * a₂)]
    exact h2.trans h1
  have hb3 : -c₃ * x ^ 5 ≤ (512 * A ^ 3 + 128 * A ^ 2 * a₂) * x ^ 3 := by
    have h1 : -c₃ * x ^ 3 ≤ (512 * A ^ 3 + 128 * A ^ 2 * a₂) * x ^ 3 :=
      mul_le_mul_of_nonneg_right (neg_abs_le _) (pow_nonneg hx_pos.le 3)
    have h2 : -c₃ * x ^ 5 ≤ -c₃ * x ^ 3 := by
      nlinarith [abs_nonneg (512 * A ^ 3 + 128 * A ^ 2 * a₂)]
    exact h2.trans h1
  have hb2 :
      -c₂ * x ^ 5 ≤
        (4 * A * a₂ ^ 2 + 128 * A ^ 2 * a₂ + 16 * A ^ 2 * a₁ - 16 * A ^ 2 * a₀) * x ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right
      (neg_abs_le (4 * A * a₂ ^ 2 + 128 * A ^ 2 * a₂ + 16 * A ^ 2 * a₁ - 16 * A ^ 2 * a₀))
      (sq_nonneg x)
    have h2 : -c₂ * x ^ 5 ≤ -c₂ * x ^ 2 := by
      nlinarith [abs_nonneg
        (4 * A * a₂ ^ 2 + 128 * A ^ 2 * a₂ + 16 * A ^ 2 * a₁ - 16 * A ^ 2 * a₀)]
    exact h2.trans h1
  have hb1 : -c₁ * x ^ 5 ≤ (8 * A * a₂ ^ 2 + 32 * A ^ 2 * a₁ - 32 * A ^ 2 * a₀) * x := by
    have h1 := mul_le_mul_of_nonneg_right
      (neg_abs_le (8 * A * a₂ ^ 2 + 32 * A ^ 2 * a₁ - 32 * A ^ 2 * a₀)) hx_pos.le
    have h2 : -c₁ * x ^ 5 ≤ -c₁ * x := by
      nlinarith [abs_nonneg (8 * A * a₂ ^ 2 + 32 * A ^ 2 * a₁ - 32 * A ^ 2 * a₀)]
    exact h2.trans h1
  have hb0 : -c₀ * x ^ 5 ≤ A * (4 * a₂ * a₁ - a₁ ^ 2 - 16 * A * a₀) := by
    have h1 := neg_abs_le (A * (4 * a₂ * a₁ - a₁ ^ 2 - 16 * A * a₀))
    have h2 : -c₀ * x ^ 5 ≤ -c₀ := by
      nlinarith [abs_nonneg (A * (4 * a₂ * a₁ - a₁ ^ 2 - 16 * A * a₀))]
    exact h2.trans h1
  have hmain : 32 * A ^ 3 * x ^ 6 + 2 * x ^ 5 ≤ -hurwitzElimPoly A a₂ a₁ a₀ x := by
    have h6 : 64 * A ^ 3 * x ^ 6 = 32 * A ^ 3 * x ^ 6 + (32 * A ^ 3 * x) * x ^ 5 := by ring
    have hdom : S * x ^ 5 ≤ (32 * A ^ 3 * x) * x ^ 5 := mul_le_mul_of_nonneg_right hSx hp5
    have hS_def : S * x ^ 5 = (c₅ + c₄ + c₃ + c₂ + c₁ + c₀) * x ^ 5 + 2 * x ^ 5 := by
      dsimp only [S]; ring
    rw [hexpand, neg_neg]
    linarith
  have hpos6 : 0 < 32 * A ^ 3 * x ^ 6 := by positivity
  linarith

private lemma exists_lt_neg_two_msbdf2CharPolyReal_pos {Δt lam c : ℝ} (hc : 0 ≤ c) :
    ∃ a : ℝ, a < -1 ∧ 0 < msbdf2CharPolyReal Δt lam c a := by
  set d := 1 + (4 / 9 : ℝ) * Δt ^ 2 * c
  have hd : 0 < d := by positivity
  set c₃ := |-(8 / 3 : ℝ) + (8 / 9 : ℝ) * Δt ^ 2 * lam|
  set c₂ := |(22 / 9 : ℝ) - (4 / 9 : ℝ) * Δt ^ 2 * lam|
  set S := c₃ + c₂ + 2
  set r := max 2 (S / d)
  refine ⟨-r, ?_, ?_⟩
  · have hr2 : 2 ≤ r := le_max_left _ _
    linarith
  · have hr1 : 1 ≤ r := le_trans (by norm_num) (le_max_left _ _)
    have hrS : S / d ≤ r := le_max_right _ _
    have hrd : S ≤ d * r := by
      have h := (div_le_iff₀ hd).mp hrS
      linarith
    have hp3 : 0 ≤ r ^ 3 := pow_nonneg (by linarith) 3
    have hr2_le : r ^ 2 ≤ r ^ 3 := pow_le_pow_right₀ hr1 (by decide)
    have hr1_le : r ≤ r ^ 3 := by simpa using pow_le_pow_right₀ hr1 (by decide : 1 ≤ 3)
    have hexpand :
        msbdf2CharPolyReal Δt lam c (-r) =
          d * r ^ 4 - (-(8 / 3 : ℝ) + (8 / 9 : ℝ) * Δt ^ 2 * lam) * r ^ 3 +
            ((22 / 9 : ℝ) - (4 / 9 : ℝ) * Δt ^ 2 * lam) * r ^ 2 +
            (8 / 9 : ℝ) * r + (1 / 9 : ℝ) := by
      rw [msbdf2CharPolyReal_apply]
      dsimp only [d]
      ring
    have hb3 : -c₃ * r ^ 3 ≤ -(-(8 / 3 : ℝ) + (8 / 9 : ℝ) * Δt ^ 2 * lam) * r ^ 3 := by
      have h : -c₃ ≤ -(-(8 / 3 : ℝ) + (8 / 9 : ℝ) * Δt ^ 2 * lam) := by
        dsimp only [c₃]
        linarith [le_abs_self (-(8 / 3 : ℝ) + (8 / 9 : ℝ) * Δt ^ 2 * lam)]
      exact mul_le_mul_of_nonneg_right h hp3
    have hb2 : -c₂ * r ^ 3 ≤ ((22 / 9 : ℝ) - (4 / 9 : ℝ) * Δt ^ 2 * lam) * r ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right
        (neg_abs_le ((22 / 9 : ℝ) - (4 / 9 : ℝ) * Δt ^ 2 * lam)) (sq_nonneg r)
      have h2 : -c₂ * r ^ 3 ≤ -c₂ * r ^ 2 := by
        nlinarith [abs_nonneg ((22 / 9 : ℝ) - (4 / 9 : ℝ) * Δt ^ 2 * lam)]
      exact h2.trans h1
    have hdom : S * r ^ 3 ≤ (d * r) * r ^ 3 := mul_le_mul_of_nonneg_right hrd hp3
    have h4 : d * r ^ 4 = (d * r) * r ^ 3 := by ring
    have hS_def : S * r ^ 3 = (c₃ + c₂) * r ^ 3 + 2 * r ^ 3 := by dsimp only [S]; ring
    rw [hexpand]
    linarith [one_le_pow₀ (n := 3) hr1]

/-! ### 2. MSBDF2 Stability & Instability Theorems (Section 4.2.1) -/

/-- Cayley transform identity for `MSBDF2`:
`(9/16) (z - 1)⁴ P_{MSBDF2}(Δt, λ, c; (z + 1)/(z - 1)) = hurwitzQuartic A a₂ a₁ a₀ z`
with `s = (1/4) Δt²`, `A = s (c + λ)`, `a₂ = 1 + s (6c + 2λ)`, `a₁ = 4 + 4s (c - λ)`,
`a₀ = 4 + s (c - 3λ)`. -/
theorem msbdf2CharPoly_cayley (Δt lam c : ℝ) {z : ℂ} (hz : z ≠ 1) :
    (9 / 16 : ℂ) * (z - 1) ^ 4 * msbdf2CharPoly Δt lam c ((z + 1) / (z - 1)) =
      let s := (1 / 4 : ℝ) * Δt ^ 2
      hurwitzQuartic (s * (c + lam)) (1 + s * (6 * c + 2 * lam))
        (4 + 4 * s * (c - lam)) (4 + s * (c - 3 * lam)) z := by
  have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  dsimp only
  rw [msbdf2CharPoly_apply, hurwitzQuartic_apply]
  push_cast
  field_simp [hsub]
  ring

/-- Exact Hurwitz determinant identity for `MSBDF2`:
`H₃^{MS} = 16 s² (c + λ) (c - λ + c² Δt²)`. -/
theorem msbdf2_hurwitzDet_eq (Δt lam c : ℝ) :
    let s := (1 / 4 : ℝ) * Δt ^ 2
    let A := s * (c + lam)
    let a₂ := 1 + s * (6 * c + 2 * lam)
    let a₁ := 4 + 4 * s * (c - lam)
    let a₀ := 4 + s * (c - 3 * lam)
    A * (4 * a₂ * a₁ - a₁ ^ 2 - 16 * A * a₀) =
      16 * s ^ 2 * (c + lam) * (c - lam + c ^ 2 * Δt ^ 2) := by
  dsimp only
  ring

/-- **MSBDF2 Large-Step / Small-Bulk Instability (Section 4.2.1)**:
whenever `0 ≤ c` and `Δt² (3λ - c) > 16`, `P_{MSBDF2}(-1) < 0 < P_{MSBDF2}(-∞)`, so
`G_{MS}(Δt, λ, c)` has a real eigenvalue `ω < -1` (`|ω| > 1`). -/
theorem msbdf2_exists_real_unstable_eigenvalue {Δt lam c : ℝ}
    (hc : 0 ≤ c) (hstep : 16 < Δt ^ 2 * (3 * lam - c)) :
    ∃ ω : ℝ, ω < -1 ∧
      (ω • (1 : Matrix (Fin 4) (Fin 4) ℝ) - msbdf2ModalAmp Δt lam c).det = 0 := by
  have hd : 1 + (4 / 9 : ℝ) * Δt ^ 2 * c ≠ 0 := by positivity
  have hP_neg1 : msbdf2CharPolyReal Δt lam c (-1 : ℝ) < 0 := by
    rw [msbdf2CharPolyReal_apply]
    nlinarith
  obtain ⟨a, ha_lt, hPa⟩ := exists_lt_neg_two_msbdf2CharPolyReal_pos (Δt := Δt) (lam := lam) hc
  have hcont : Continuous (fun ω : ℝ => msbdf2CharPolyReal Δt lam c ω) := by
    simp only [msbdf2CharPolyReal_apply]
    fun_prop
  have hmem :
      (0 : ℝ) ∈ Set.Icc (msbdf2CharPolyReal Δt lam c (-1)) (msbdf2CharPolyReal Δt lam c a) :=
    ⟨hP_neg1.le, hPa.le⟩
  obtain ⟨ω, hω_mem, hω_zero⟩ :=
    intermediate_value_Icc' ha_lt.le hcont.continuousOn hmem
  dsimp only at hω_zero
  refine ⟨ω, ?_, (det_sub_msbdf2ModalAmp_real_eq_zero_iff Δt lam c hd ω).mpr hω_zero⟩
  by_cases hω_eq : ω = -1
  · subst hω_eq; linarith
  · exact lt_of_le_of_ne hω_mem.2 hω_eq

/-- Helper lifting a real unstable eigenvalue `ωR < -1` of `msbdf2ModalAmp Δt lam c` to `ℂ`. -/
private lemma exists_complex_unstable_of_real_lt_neg_one {Δt lam c ωR : ℝ}
    (hc : 0 ≤ c) (hωR_lt : ωR < -1)
    (hdetR : (ωR • (1 : Matrix (Fin 4) (Fin 4) ℝ) - msbdf2ModalAmp Δt lam c).det = 0) :
    ∃ ω : ℂ, 1 < ‖ω‖ ∧
      (ω • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        (msbdf2ModalAmp Δt lam c).map (algebraMap ℝ ℂ)).det = 0 := by
  have hd : 1 + (4 / 9 : ℝ) * Δt ^ 2 * c ≠ 0 := by positivity
  refine ⟨(ωR : ℂ), ?_, ?_⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  · have hP_real : msbdf2CharPolyReal Δt lam c ωR = 0 :=
      (det_sub_msbdf2ModalAmp_real_eq_zero_iff Δt lam c hd ωR).mp hdetR
    have hP_complex : msbdf2CharPoly Δt lam c (ωR : ℂ) = 0 := by
      have hcast : ((msbdf2CharPolyReal Δt lam c ωR : ℝ) : ℂ) =
          msbdf2CharPoly Δt lam c (ωR : ℂ) := by
        rw [msbdf2CharPolyReal_apply, msbdf2CharPoly_apply]
        push_cast
        ring
      rw [← hcast, hP_real, Complex.ofReal_zero]
    exact (det_sub_msbdf2ModalAmp_eq_zero_iff Δt lam c hd (ωR : ℂ)).mpr hP_complex

/-- Helper converting a root `(x, y)` of `hurwitzElimPoly` with `x > 0` and
`4 A (x + 1) y² = 4 A x³ + 12 A x² + 2 a₂ x + a₁ > 0` into an unstable eigenvalue `‖ω‖ > 1`
of `msbdf2ModalAmp Δt lam c` for any `c ≥ 0`. -/
private lemma exists_unstable_of_hurwitzElimPoly_zero {Δt lam c x : ℝ}
    (hΔt : 0 < Δt) (hlam : 0 < lam) (hc : 0 ≤ c) (hx_pos : 0 < x)
    (hx_zero :
      let s := (1 / 4 : ℝ) * Δt ^ 2
      hurwitzElimPoly (s * (c + lam)) (1 + s * (6 * c + 2 * lam))
        (4 + 4 * s * (c - lam)) (4 + s * (c - 3 * lam)) x = 0)
    (hnum_pos :
      let s := (1 / 4 : ℝ) * Δt ^ 2
      let A := s * (c + lam)
      let a₂ := 1 + s * (6 * c + 2 * lam)
      let a₁ := 4 + 4 * s * (c - lam)
      0 < 4 * A * x ^ 3 + 12 * A * x ^ 2 + 2 * a₂ * x + a₁) :
    ∃ ω : ℂ, 1 < ‖ω‖ ∧
      (ω • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        (msbdf2ModalAmp Δt lam c).map (algebraMap ℝ ℂ)).det = 0 := by
  have hd : 1 + (4 / 9 : ℝ) * Δt ^ 2 * c ≠ 0 := by positivity
  set s := (1 / 4 : ℝ) * Δt ^ 2
  have hs : 0 < s := by positivity
  set A := s * (c + lam)
  set a₂ := 1 + s * (6 * c + 2 * lam)
  set a₁ := 4 + 4 * s * (c - lam)
  set a₀ := 4 + s * (c - 3 * lam)
  have hA : 0 < A := mul_pos hs (by linarith)
  change hurwitzElimPoly A a₂ a₁ a₀ x = 0 at hx_zero
  change 0 < 4 * A * x ^ 3 + 12 * A * x ^ 2 + 2 * a₂ * x + a₁ at hnum_pos
  have hden_pos : 0 < 4 * A * (x + 1) := by positivity
  set y := Real.sqrt ((4 * A * x ^ 3 + 12 * A * x ^ 2 + 2 * a₂ * x + a₁) / (4 * A * (x + 1)))
  have hy_sq : y ^ 2 = (4 * A * x ^ 3 + 12 * A * x ^ 2 + 2 * a₂ * x + a₁) / (4 * A * (x + 1)) :=
    Real.sq_sqrt (div_nonneg hnum_pos.le hden_pos.le)
  have hu_eq : 4 * A * (x + 1) * y ^ 2 = 4 * A * x ^ 3 + 12 * A * x ^ 2 + 2 * a₂ * x + a₁ := by
    rw [hy_sq]
    exact mul_div_cancel₀ _ hden_pos.ne'
  set z : ℂ := ⟨x, y⟩
  have hz_ne1 : z ≠ 1 := by
    intro h1
    have him1 := congrArg Complex.im h1
    change y = 0 at him1
    have hy0_sq : y ^ 2 = 0 := by rw [him1]; ring
    nlinarith [hu_eq, hnum_pos, hA]
  have hq_z : hurwitzQuartic A a₂ a₁ a₀ z = 0 := by
    apply Complex.ext
    · rw [hurwitzQuartic_re, Complex.zero_re]
      change A * (x ^ 4 - 6 * x ^ 2 * y ^ 2 + y ^ 4) +
          4 * A * (x ^ 3 - 3 * x * y ^ 2) +
          a₂ * (x ^ 2 - y ^ 2) + a₁ * x + a₀ = 0
      have hident :
          16 * A ^ 2 * (x + 1) ^ 2 *
            (A * (x ^ 4 - 6 * x ^ 2 * y ^ 2 + y ^ 4) +
              4 * A * (x ^ 3 - 3 * x * y ^ 2) +
              a₂ * (x ^ 2 - y ^ 2) + a₁ * x + a₀) =
          hurwitzElimPoly A a₂ a₁ a₀ x +
            A * (4 * A * (x + 1) * y ^ 2 +
                (4 * A * x ^ 3 + 12 * A * x ^ 2 + 2 * a₂ * x + a₁) -
                4 * (x + 1) * (6 * A * x ^ 2 + 12 * A * x + a₂)) *
              (4 * A * (x + 1) * y ^ 2 -
                (4 * A * x ^ 3 + 12 * A * x ^ 2 + 2 * a₂ * x + a₁)) := by
        rw [hurwitzElimPoly_apply]
        ring
      have hsq_pos : 0 < 16 * A ^ 2 * (x + 1) ^ 2 := by positivity
      have hprod0 :
          16 * A ^ 2 * (x + 1) ^ 2 *
            (A * (x ^ 4 - 6 * x ^ 2 * y ^ 2 + y ^ 4) +
              4 * A * (x ^ 3 - 3 * x * y ^ 2) +
              a₂ * (x ^ 2 - y ^ 2) + a₁ * x + a₀) = 0 := by
        rw [hident, hx_zero, sub_eq_zero.mpr hu_eq, mul_zero, add_zero]
      exact (mul_eq_zero.mp hprod0).resolve_left hsq_pos.ne'
    · rw [hurwitzQuartic_im, Complex.zero_im]
      change y * (4 * A * x ^ 3 + 12 * A * x ^ 2 + 2 * a₂ * x + a₁ -
          4 * A * (x + 1) * y ^ 2) = 0
      rw [hu_eq, sub_self, mul_zero]
  set ω : ℂ := (z + 1) / (z - 1)
  have hω_gt : 1 < ‖ω‖ := (one_lt_norm_cayley_iff hz_ne1).mpr hx_pos
  have hPω : msbdf2CharPoly Δt lam c ω = 0 := by
    have hcay := msbdf2CharPoly_cayley Δt lam c hz_ne1
    dsimp only at hcay
    change (9 / 16 : ℂ) * (z - 1) ^ 4 * msbdf2CharPoly Δt lam c ω =
        hurwitzQuartic A a₂ a₁ a₀ z at hcay
    rw [hq_z] at hcay
    have hpre_ne : (9 / 16 : ℂ) * (z - 1) ^ 4 ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 4 (sub_ne_zero.mpr hz_ne1))
    exact (mul_eq_zero.mp hcay).resolve_left hpre_ne
  exact ⟨ω, hω_gt, (det_sub_msbdf2ModalAmp_eq_zero_iff Δt lam c hd ω).mpr hPω⟩

/-- Instability of `msbdf2ModalAmp Δt lam c` in the intermediate/large-step subcase
`4 + Δt² (c - λ) ≤ 0` when `0 ≤ c < λ` and `c² Δt² < λ - c`. -/
private lemma msbdf2_unstable_of_nonpos_a1 {Δt lam c : ℝ}
    (hΔt : 0 < Δt) (hc : 0 ≤ c) (hclt : c < lam)
    (hsmall : c ^ 2 * Δt ^ 2 < lam - c)
    (ha₁_nonpos : 4 + 4 * ((1 / 4 : ℝ) * Δt ^ 2) * (c - lam) ≤ 0) :
    ∃ ω : ℂ, 1 < ‖ω‖ ∧
      (ω • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        (msbdf2ModalAmp Δt lam c).map (algebraMap ℝ ℂ)).det = 0 := by
  have hlam : 0 < lam := lt_of_le_of_lt hc hclt
  have hd : 1 + (4 / 9 : ℝ) * Δt ^ 2 * c ≠ 0 := by positivity
  set s := (1 / 4 : ℝ) * Δt ^ 2
  have hs : 0 < s := by positivity
  set A := s * (c + lam)
  set a₂ := 1 + s * (6 * c + 2 * lam)
  set a₁ := 4 + 4 * s * (c - lam)
  set a₀ := 4 + s * (c - 3 * lam)
  have hA : 0 < A := mul_pos hs (by linarith)
  by_cases hlarge : 16 < Δt ^ 2 * (3 * lam - c)
  · obtain ⟨ωR, hωR_lt, hdetR⟩ := msbdf2_exists_real_unstable_eigenvalue hc hlarge
    exact exists_complex_unstable_of_real_lt_neg_one hc hωR_lt hdetR
  · have hp0 : 4 * A * (0 : ℝ) ^ 3 + 12 * A * (0 : ℝ) ^ 2 + 2 * a₂ * (0 : ℝ) ^ 1 + a₁ ≤ 0 := by
      dsimp only [a₁]
      linarith
    have hp1 : 0 < 4 * A * (1 : ℝ) ^ 3 + 12 * A * (1 : ℝ) ^ 2 + 2 * a₂ * 1 + a₁ := by
      have hsc : 0 ≤ s * c := mul_nonneg hs.le hc
      have hsl : 0 < s * lam := mul_pos hs hlam
      dsimp only [A, a₂, a₁]
      linarith
    have hp_cont :
        Continuous (fun x : ℝ => 4 * A * x ^ 3 + 12 * A * x ^ 2 + 2 * a₂ * x + a₁) := by
      fun_prop
    obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc (zero_le_one' ℝ) hp_cont.continuousOn
      ⟨by simpa using hp0, hp1.le⟩
    dsimp only at hx₀_eq
    set qx₀ := A * x₀ ^ 4 + 4 * A * x₀ ^ 3 + a₂ * x₀ ^ 2 + a₁ * x₀ + a₀
    by_cases hqx₀ : 0 < qx₀
    · have hRx₀ : 0 < hurwitzElimPoly A a₂ a₁ a₀ x₀ := by
        have hx₀_pos1 : 0 < 16 * A ^ 2 * (x₀ + 1) ^ 2 := by
          have : 0 < x₀ + 1 := by linarith [hx₀_mem.1]
          positivity
        have hrew : hurwitzElimPoly A a₂ a₁ a₀ x₀ = 16 * A ^ 2 * (x₀ + 1) ^ 2 * qx₀ := by
          rw [hurwitzElimPoly_apply]
          dsimp only [qx₀]
          rw [hx₀_eq]
          ring
        rw [hrew]
        exact mul_pos hx₀_pos1 hqx₀
      obtain ⟨b, hb_ge, hRb⟩ := exists_gt_hurwitzElimPoly_lt_neg_one hA a₂ a₁ a₀ (x₀ + 1)
      have hxb : x₀ ≤ b := by linarith
      have hcont : Continuous (fun x : ℝ => hurwitzElimPoly A a₂ a₁ a₀ x) := by
        simp only [hurwitzElimPoly_apply]
        fun_prop
      obtain ⟨x, hx_mem, hx_zero⟩ := intermediate_value_Icc' hxb hcont.continuousOn
        ⟨by linarith, hRx₀.le⟩
      dsimp only at hx_zero
      have hx_gt : x₀ < x := by
        by_cases hxeq : x = x₀
        · subst hxeq; linarith
        · exact lt_of_le_of_ne hx_mem.1 (Ne.symm hxeq)
      have hx_pos : 0 < x := lt_of_le_of_lt hx₀_mem.1 hx_gt
      have ha₂_pos : 0 < a₂ := by dsimp only [a₂]; positivity
      have hnum_pos : 0 < 4 * A * x ^ 3 + 12 * A * x ^ 2 + 2 * a₂ * x + a₁ := by
        have hdiff_pos :
            0 < (4 * A * x ^ 3 + 12 * A * x ^ 2 + 2 * a₂ * x + a₁) -
              (4 * A * x₀ ^ 3 + 12 * A * x₀ ^ 2 + 2 * a₂ * x₀ + a₁) := by
          have hfac :
              (4 * A * x ^ 3 + 12 * A * x ^ 2 + 2 * a₂ * x + a₁) -
                (4 * A * x₀ ^ 3 + 12 * A * x₀ ^ 2 + 2 * a₂ * x₀ + a₁) =
              (x - x₀) * (4 * A * (x ^ 2 + x * x₀ + x₀ ^ 2) + 12 * A * (x + x₀) + 2 * a₂) := by
            ring
          rw [hfac]
          apply mul_pos (sub_pos.mpr hx_gt)
          have : 0 ≤ x ^ 2 + x * x₀ + x₀ ^ 2 := by
            nlinarith [sq_nonneg x, sq_nonneg x₀, hx_pos.le, hx₀_mem.1]
          have : 0 ≤ x + x₀ := by linarith [hx_pos.le, hx₀_mem.1]
          positivity
        linarith
      exact exists_unstable_of_hurwitzElimPoly_zero hΔt hlam hc hx_pos hx_zero hnum_pos
    · have hq1 : 0 < A * (1 : ℝ) ^ 4 + 4 * A * (1 : ℝ) ^ 3 + a₂ * (1 : ℝ) ^ 2 + a₁ * 1 + a₀ := by
        have hsc : 0 ≤ s * c := mul_nonneg hs.le hc
        dsimp only [A, a₂, a₁, a₀]
        linarith
      have hq_cont :
          Continuous (fun x : ℝ => A * x ^ 4 + 4 * A * x ^ 3 + a₂ * x ^ 2 + a₁ * x + a₀) := by
        fun_prop
      obtain ⟨xr, hxr_mem, hxr_zero⟩ := intermediate_value_Icc hx₀_mem.2 hq_cont.continuousOn
        ⟨le_of_not_gt hqx₀, hq1.le⟩
      dsimp only at hxr_zero
      have hxr_pos : 0 < xr := by
        by_cases hxr0 : xr = 0
        · have hx₀0 : x₀ = 0 := le_antisymm (hxr0 ▸ hxr_mem.1) hx₀_mem.1
          rw [hx₀0] at hx₀_eq
          have ha₁0 : a₁ = 0 := by linarith
          rw [hxr0] at hxr_zero
          have ha₀0 : a₀ = 0 := by linarith
          dsimp only [a₁, a₀, s] at ha₁0 ha₀0
          have hdt2_pos : 0 < Δt ^ 2 := sq_pos_of_pos hΔt
          have hrel : Δt ^ 2 * (lam - 3 * c) = 0 := by linarith
          have hlam3c : lam = 3 * c := by
            have hz := (mul_eq_zero.mp hrel).resolve_left hdt2_pos.ne'
            linarith
          have hc_dt2 : c * Δt ^ 2 = 2 := by nlinarith [ha₁0, hlam3c]
          nlinarith [hsmall, hlam3c, hc_dt2]
        · exact lt_of_le_of_ne (le_trans hx₀_mem.1 hxr_mem.1) (Ne.symm hxr0)
      have hxr_ne1 : xr ≠ 1 := by
        intro h1
        rw [h1] at hxr_zero
        linarith
      set z : ℂ := (xr : ℂ)
      have hz_ne1 : z ≠ 1 := fun h1 => hxr_ne1 (Complex.ofReal_injective h1)
      have hq_z : hurwitzQuartic A a₂ a₁ a₀ z = 0 := by
        have hcast : ((A * xr ^ 4 + 4 * A * xr ^ 3 + a₂ * xr ^ 2 + a₁ * xr + a₀ : ℝ) : ℂ) =
            hurwitzQuartic A a₂ a₁ a₀ z := by
          rw [hurwitzQuartic_apply]
          dsimp only [z]
          push_cast
          ring
        rw [← hcast, hxr_zero, Complex.ofReal_zero]
      set ω : ℂ := (z + 1) / (z - 1)
      have hω_gt : 1 < ‖ω‖ := by
        rw [one_lt_norm_cayley_iff hz_ne1]
        simpa [z] using hxr_pos
      have hPω : msbdf2CharPoly Δt lam c ω = 0 := by
        have hcay := msbdf2CharPoly_cayley Δt lam c hz_ne1
        dsimp only at hcay
        change (9 / 16 : ℂ) * (z - 1) ^ 4 * msbdf2CharPoly Δt lam c ω =
            hurwitzQuartic A a₂ a₁ a₀ z at hcay
        rw [hq_z] at hcay
        have hpre_ne : (9 / 16 : ℂ) * (z - 1) ^ 4 ≠ 0 :=
          mul_ne_zero (by norm_num) (pow_ne_zero 4 (sub_ne_zero.mpr hz_ne1))
        exact (mul_eq_zero.mp hcay).resolve_left hpre_ne
      exact ⟨ω, hω_gt, (det_sub_msbdf2ModalAmp_eq_zero_iff Δt lam c hd ω).mpr hPω⟩

/-- **MSBDF2 Small-Step Sub-Critical Bulk Instability (Section 4.2.1, sharp repair of line 413)**:
whenever `0 ≤ c < λ` (including `c = 0.75 λ`), for every `Δt > 0` satisfying `c² Δt² < λ - c`
(in particular for all sufficiently small `Δt > 0`), the Hurwitz determinant
`H₃^{MS} = 16 s² (c + λ) (c - λ + c² Δt²)` is strictly negative and `G_{MS}(Δt, λ, c)` possesses
an eigenvalue `ω ∈ ℂ` with `‖ω‖ > 1`. -/
theorem msbdf2_small_dt_unstable_of_lt_lam {Δt lam c : ℝ}
    (hΔt : 0 < Δt) (hc : 0 ≤ c) (hclt : c < lam)
    (hsmall : c ^ 2 * Δt ^ 2 < lam - c) :
    ∃ ω : ℂ, 1 < ‖ω‖ ∧
      (ω • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        (msbdf2ModalAmp Δt lam c).map (algebraMap ℝ ℂ)).det = 0 := by
  have hlam : 0 < lam := lt_of_le_of_lt hc hclt
  let s := (1 / 4 : ℝ) * Δt ^ 2
  let A := s * (c + lam)
  let a₂ := 1 + s * (6 * c + 2 * lam)
  let a₁ := 4 + 4 * s * (c - lam)
  let a₀ := 4 + s * (c - 3 * lam)
  by_cases ha₁_pos : 0 < a₁
  · have hs : 0 < s := mul_pos (by norm_num) (sq_pos_of_pos hΔt)
    have hA : 0 < A := mul_pos hs (add_pos_of_nonneg_of_pos hc hlam)
    have hR0 : 0 < hurwitzElimPoly A a₂ a₁ a₀ 0 := by
      rw [hurwitzElimPoly_zero]
      have hH := msbdf2_hurwitzDet_eq Δt lam c
      dsimp only at hH
      change A * (4 * a₂ * a₁ - a₁ ^ 2 - 16 * A * a₀) =
          16 * s ^ 2 * (c + lam) * (c - lam + c ^ 2 * Δt ^ 2) at hH
      rw [hH]
      have hfac1 : 0 < 16 * s ^ 2 * (c + lam) := by positivity
      have hfac2 : c - lam + c ^ 2 * Δt ^ 2 < 0 := by linarith
      nlinarith
    obtain ⟨b, hb_ge1, hRb⟩ := exists_gt_hurwitzElimPoly_lt_neg_one hA a₂ a₁ a₀ 1
    have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb_ge1
    have hcont : Continuous (fun x : ℝ => hurwitzElimPoly A a₂ a₁ a₀ x) := by
      simp only [hurwitzElimPoly_apply]
      fun_prop
    obtain ⟨x, hx_mem, hx_zero⟩ := intermediate_value_Icc' hb_pos.le hcont.continuousOn
      ⟨by linarith, hR0.le⟩
    dsimp only at hx_zero
    have hx_pos : 0 < x := by
      by_cases hx0 : x = 0
      · subst hx0; linarith
      · exact lt_of_le_of_ne hx_mem.1 (Ne.symm hx0)
    have ha₂_pos : 0 < a₂ := by dsimp only [a₂]; positivity
    have hnum_pos : 0 < 4 * A * x ^ 3 + 12 * A * x ^ 2 + 2 * a₂ * x + a₁ := by positivity
    exact exists_unstable_of_hurwitzElimPoly_zero hΔt hlam hc hx_pos hx_zero hnum_pos
  · exact msbdf2_unstable_of_nonpos_a1 hΔt hc hclt hsmall (le_of_not_gt ha₁_pos)

/-- **MSBDF2 Unconditional Instability Without Volumetric Stiffness (`c = 0`, Section 4.2.1)**:
for any `λ > 0` and ANY time step `Δt > 0`, `G_{MS}(Δt, λ, 0)` possesses an eigenvalue `ω ∈ ℂ`
with `‖ω‖ > 1`. -/
theorem msbdf2_zero_bulk_unstable_for_all_dt {Δt lam : ℝ} (hΔt : 0 < Δt) (hlam : 0 < lam) :
    ∃ ω : ℂ, 1 < ‖ω‖ ∧
      (ω • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        (msbdf2ModalAmp Δt lam 0).map (algebraMap ℝ ℂ)).det = 0 :=
  msbdf2_small_dt_unstable_of_lt_lam hΔt le_rfl hlam (by linarith)

/-- **MSBDF2 Bulk-Dominated Spectral Stability (Section 4.2.1)**:
whenever `c ≥ λ > 0` and `Δt² (3λ - c) < 16` (in particular unconditionally for all `Δt > 0`
whenever `c ≥ 3λ`), every eigenvalue `ω ∈ ℂ` of `G_{MS}(Δt, λ, c)` satisfies `‖ω‖ < 1`. -/
theorem msbdf2_sufficient_bulk_stable {Δt lam c : ℝ}
    (hΔt : 0 < Δt) (hlam : 0 < lam) (hc : lam ≤ c)
    (hstep : Δt ^ 2 * (3 * lam - c) < 16)
    {ω : ℂ}
    (heig : (ω • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
      (msbdf2ModalAmp Δt lam c).map (algebraMap ℝ ℂ)).det = 0) :
    ‖ω‖ < 1 := by
  have hc_pos : 0 < c := lt_of_lt_of_le hlam hc
  have hd : 1 + (4 / 9 : ℝ) * Δt ^ 2 * c ≠ 0 := by positivity
  have hPω : msbdf2CharPoly Δt lam c ω = 0 :=
    (det_sub_msbdf2ModalAmp_eq_zero_iff Δt lam c hd ω).mp heig
  have hω_ne1 : ω ≠ 1 := by
    intro h1
    rw [h1] at hPω
    have hval : msbdf2CharPoly Δt lam c 1 =
        (((4 / 9 : ℝ) * Δt ^ 2 * (c + lam) : ℝ) : ℂ) := by
      rw [msbdf2CharPoly_apply]
      push_cast
      ring
    rw [hval, Complex.ofReal_eq_zero] at hPω
    have hpos : 0 < (4 / 9 : ℝ) * Δt ^ 2 * (c + lam) := by positivity
    linarith
  set z : ℂ := (ω + 1) / (ω - 1)
  have hz_ne1 : z ≠ 1 := by
    intro h1
    have hsub : ω - 1 ≠ 0 := sub_ne_zero.mpr hω_ne1
    rw [div_eq_one_iff_eq hsub] at h1
    have : (1 : ℂ) = -1 := by linear_combination h1
    norm_num at this
  have hω_eq : ω = (z + 1) / (z - 1) := by
    have hsub : ω - 1 ≠ 0 := sub_ne_zero.mpr hω_ne1
    dsimp only [z]
    field_simp [hsub]
    ring
  rw [hω_eq, norm_cayley_lt_one_iff hz_ne1]
  have hcay := msbdf2CharPoly_cayley Δt lam c hz_ne1
  rw [← hω_eq, hPω, mul_zero] at hcay
  set s := (1 / 4 : ℝ) * Δt ^ 2
  have hs : 0 < s := by positivity
  apply hurwitzQuartic_root_re_neg
    (A := s * (c + lam))
    (a₂ := 1 + s * (6 * c + 2 * lam))
    (a₁ := 4 + 4 * s * (c - lam))
    (a₀ := 4 + s * (c - 3 * lam))
  · positivity
  · dsimp only [s]; linarith
  · nlinarith
  · nlinarith
  · have hH := msbdf2_hurwitzDet_eq Δt lam c
    dsimp only at hH
    rw [hH]
    have hterm : 0 < c - lam + c ^ 2 * Δt ^ 2 := by
      nlinarith [sq_pos_of_pos hΔt, sq_pos_of_pos hc_pos]
    positivity
  · exact hcay.symm

/-- Unconditional-in-`Δt` corollary for `MSBDF2` when `c ≥ 3λ > 0`. -/
theorem msbdf2_unconditional_stable_of_three_lam_le {Δt lam c : ℝ}
    (hΔt : 0 < Δt) (hlam : 0 < lam) (hc : 3 * lam ≤ c)
    {ω : ℂ}
    (heig : (ω • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
      (msbdf2ModalAmp Δt lam c).map (algebraMap ℝ ℂ)).det = 0) :
    ‖ω‖ < 1 := by
  have hstep : Δt ^ 2 * (3 * lam - c) < 16 := by
    have hnonpos : Δt ^ 2 * (3 * lam - c) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg Δt) (by linarith)
    linarith
  exact msbdf2_sufficient_bulk_stable hΔt hlam (by linarith) hstep heig

/-- **Sharp All-`Δt` Stability Characterization for MSBDF2 (Section 4.2.1)**:
for `λ > 0` and `c ≥ 0`, every eigenvalue `ω ∈ ℂ` of `G_{MS}(Δt, λ, c)` satisfies `‖ω‖ < 1`
for all `Δt > 0` if and only if `c ≥ 3λ` (sharpening and refuting the heuristic threshold
`c ≥ ~0.75λ` stated on line 413; see `README.md#formalization-notes`). -/
theorem msbdf2_unconditional_stable_iff_three_lam_le {lam c : ℝ}
    (hlam : 0 < lam) (hc : 0 ≤ c) :
    (∀ Δt : ℝ, 0 < Δt → ∀ ω : ℂ,
      (ω • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        (msbdf2ModalAmp Δt lam c).map (algebraMap ℝ ℂ)).det = 0 →
      ‖ω‖ < 1) ↔
      3 * lam ≤ c := by
  constructor
  · intro hstab
    by_contra hlt
    have hdiff : 0 < 3 * lam - c := by linarith
    have hsqrt : 0 < Real.sqrt (3 * lam - c) := Real.sqrt_pos.mpr hdiff
    set Δt := 5 / Real.sqrt (3 * lam - c)
    have hΔt : 0 < Δt := div_pos (by norm_num) hsqrt
    have hstep : 16 < Δt ^ 2 * (3 * lam - c) := by
      have hsq : Δt ^ 2 * (3 * lam - c) = 25 := by
        dsimp only [Δt]
        rw [div_pow, Real.sq_sqrt hdiff.le, div_mul_cancel₀ _ hdiff.ne']
        norm_num
      linarith
    obtain ⟨ωR, hωR_lt, hdetR⟩ := msbdf2_exists_real_unstable_eigenvalue hc hstep
    obtain ⟨ω, hω_gt, hdetC⟩ := exists_complex_unstable_of_real_lt_neg_one hc hωR_lt hdetR
    linarith [hstab Δt hΔt ω hdetC]
  · intro hc3 Δt hΔt ω heig
    exact msbdf2_unconditional_stable_of_three_lam_le hΔt hlam hc3 heig

/-! ### 3. FEBDF2 Shear-Wave CFL Stability Theorems (Section 4.2.2) -/

/-- Cayley transform identity for `FEBDF2`:
`(9/16) (z - 1)⁴ P_{FEBDF2}(Δt, λ, c; (z + 1)/(z - 1)) = hurwitzQuartic A b₂ b₁ b₀ z`
with `s = (1/4) Δt²`, `A = s (c + λ)`, `b₂ = 1 + s (6c + 4λ)`, `b₁ = 4 + 4s (c - λ)`,
`b₀ = 4 + s (c - 5λ)`. -/
theorem febdf2CharPoly_cayley (Δt lam c : ℝ) {z : ℂ} (hz : z ≠ 1) :
    (9 / 16 : ℂ) * (z - 1) ^ 4 * febdf2CharPoly Δt lam c ((z + 1) / (z - 1)) =
      let s := (1 / 4 : ℝ) * Δt ^ 2
      hurwitzQuartic (s * (c + lam)) (1 + s * (6 * c + 4 * lam))
        (4 + 4 * s * (c - lam)) (4 + s * (c - 5 * lam)) z := by
  have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  dsimp only
  rw [febdf2CharPoly_apply, hurwitzQuartic_apply]
  push_cast
  field_simp [hsub]
  ring

/-- Exact Hurwitz determinant identity for `FEBDF2`:
`H₃^{FE} = 16 s² (c + λ)² (1 + c Δt²) > 0` for all `Δt > 0`, `λ > 0`, `c ≥ 0`. -/
theorem febdf2_hurwitzDet_eq (Δt lam c : ℝ) :
    let s := (1 / 4 : ℝ) * Δt ^ 2
    let A := s * (c + lam)
    let b₂ := 1 + s * (6 * c + 4 * lam)
    let b₁ := 4 + 4 * s * (c - lam)
    let b₀ := 4 + s * (c - 5 * lam)
    A * (4 * b₂ * b₁ - b₁ ^ 2 - 16 * A * b₀) =
      16 * s ^ 2 * (c + lam) ^ 2 * (1 + c * Δt ^ 2) := by
  dsimp only
  ring

/-- **FEBDF2 Unconditional-in-Bulk Shear-Wave CFL Stability (Section 4.2.2)**:
for ANY bulk stiffness `c ≥ 0`, any deviatoric stiffness `λ > 0`, and any time step `Δt > 0`
satisfying the two Routh-Hurwitz bounds `Δt² (λ - c) < 4` and `Δt² (5λ - c) < 16` (both of which
hold uniformly for all `c ≥ 0` whenever `Δt² λ ≤ 1`, i.e., `CFL ≤ 0.5`), every eigenvalue
`ω ∈ ℂ` of `G_{FE}(Δt, λ, c)` satisfies `‖ω‖ < 1`. -/
theorem febdf2_cfl_stable {Δt lam c : ℝ}
    (hΔt : 0 < Δt) (hlam : 0 < lam) (hc : 0 ≤ c)
    (hcfl₁ : Δt ^ 2 * (lam - c) < 4)
    (hcfl₀ : Δt ^ 2 * (5 * lam - c) < 16)
    {ω : ℂ}
    (heig : (ω • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
      (febdf2ModalAmp Δt lam c).map (algebraMap ℝ ℂ)).det = 0) :
    ‖ω‖ < 1 := by
  have hd : 1 + (4 / 9 : ℝ) * Δt ^ 2 * c ≠ 0 := by positivity
  have hPω : febdf2CharPoly Δt lam c ω = 0 :=
    (det_sub_febdf2ModalAmp_eq_zero_iff Δt lam c hd ω).mp heig
  have hω_ne1 : ω ≠ 1 := by
    intro h1
    rw [h1] at hPω
    have hval : febdf2CharPoly Δt lam c 1 =
        (((4 / 9 : ℝ) * Δt ^ 2 * (c + lam) : ℝ) : ℂ) := by
      rw [febdf2CharPoly_apply]
      push_cast
      ring
    rw [hval, Complex.ofReal_eq_zero] at hPω
    have hpos : 0 < (4 / 9 : ℝ) * Δt ^ 2 * (c + lam) := by positivity
    linarith
  set z : ℂ := (ω + 1) / (ω - 1)
  have hz_ne1 : z ≠ 1 := by
    intro h1
    have hsub : ω - 1 ≠ 0 := sub_ne_zero.mpr hω_ne1
    rw [div_eq_one_iff_eq hsub] at h1
    have : (1 : ℂ) = -1 := by linear_combination h1
    norm_num at this
  have hω_eq : ω = (z + 1) / (z - 1) := by
    have hsub : ω - 1 ≠ 0 := sub_ne_zero.mpr hω_ne1
    dsimp only [z]
    field_simp [hsub]
    ring
  rw [hω_eq, norm_cayley_lt_one_iff hz_ne1]
  have hcay := febdf2CharPoly_cayley Δt lam c hz_ne1
  rw [← hω_eq, hPω, mul_zero] at hcay
  set s := (1 / 4 : ℝ) * Δt ^ 2
  have hs : 0 < s := by positivity
  apply hurwitzQuartic_root_re_neg
    (A := s * (c + lam))
    (a₂ := 1 + s * (6 * c + 4 * lam))
    (a₁ := 4 + 4 * s * (c - lam))
    (a₀ := 4 + s * (c - 5 * lam))
  · positivity
  · dsimp only [s]; linarith
  · dsimp only [s]; linarith
  · dsimp only [s]; nlinarith [sq_nonneg Δt]
  · have hH := febdf2_hurwitzDet_eq Δt lam c
    dsimp only at hH
    rw [hH]
    have hterm : 0 < 1 + c * Δt ^ 2 := by positivity
    positivity
  · exact hcay.symm

/-- Physical mesh CFL = 0.5 theorem (lines 386–387 & line 445):
with `λ = 4 μ / (ρ₀ h²) = 4 c_μ² / h²` and any bulk stiffness `c ≥ 0` (including `c = 0` and
uniformly as `c → ∞`), any time step satisfying `0 < Δt ≤ (1/2) (h / c_μ)` (`CFL = 0.5`)
guarantees strict spectral stability `‖ω‖ < 1` for `FEBDF2`, completely independent of the
bulk wave speed `c_κ`. -/
theorem febdf2_physical_cfl_half_stable {h μ ρ₀ Δt c : ℝ}
    (hh : 0 < h) (hμ : 0 < μ) (hρ : 0 < ρ₀) (hΔt : 0 < Δt) (hc : 0 ≤ c)
    (hcfl : Δt ≤ (1 / 2 : ℝ) * (h / shearWaveSpeed μ ρ₀))
    {ω : ℂ}
    (heig : (ω • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
      (febdf2ModalAmp Δt (4 * μ / (ρ₀ * h ^ 2)) c).map (algebraMap ℝ ℂ)).det = 0) :
    ‖ω‖ < 1 := by
  have hcμ : 0 < shearWaveSpeed μ ρ₀ := by
    rw [shearWaveSpeed_apply]
    exact Real.sqrt_pos.mpr (div_pos hμ hρ)
  have hcμ_sq : shearWaveSpeed μ ρ₀ ^ 2 = μ / ρ₀ := by
    rw [shearWaveSpeed_apply]
    exact Real.sq_sqrt (div_nonneg hμ.le hρ.le)
  have hdt_sq : Δt ^ 2 ≤ (1 / 4 : ℝ) * (h ^ 2 / (μ / ρ₀)) := by
    have h1 : Δt ^ 2 ≤ ((1 / 2 : ℝ) * (h / shearWaveSpeed μ ρ₀)) ^ 2 :=
      pow_le_pow_left₀ hΔt.le hcfl 2
    have h2 : ((1 / 2 : ℝ) * (h / shearWaveSpeed μ ρ₀)) ^ 2 =
        (1 / 4 : ℝ) * (h ^ 2 / (shearWaveSpeed μ ρ₀ ^ 2)) := by ring
    rw [h2, hcμ_sq] at h1
    exact h1
  set lam := 4 * μ / (ρ₀ * h ^ 2)
  have hlam : 0 < lam := by positivity
  have hbound : Δt ^ 2 * lam ≤ 1 := by
    have hprod : Δt ^ 2 * lam ≤ ((1 / 4 : ℝ) * (h ^ 2 / (μ / ρ₀))) * lam :=
      mul_le_mul_of_nonneg_right hdt_sq hlam.le
    have hid : ((1 / 4 : ℝ) * (h ^ 2 / (μ / ρ₀))) * lam = 1 := by
      dsimp only [lam]
      field_simp [hh.ne', hμ.ne', hρ.ne']
    linarith
  have hc_dt : 0 ≤ Δt ^ 2 * c := mul_nonneg (sq_nonneg Δt) hc
  exact febdf2_cfl_stable hΔt hlam hc (by linarith) (by linarith) heig

end Papers.arxiv_2502_14284
