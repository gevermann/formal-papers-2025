module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiho Oi and Jyamira Oppekepenguin,
   "Spectral decomposition of power-bounded operators: The finite spectrum case",
   arXiv:2501.02769, https://arxiv.org/abs/2501.02769 (2025-01-06).
   Original paper copyright (c) 2025 Shiho Oi and Jyamira Oppekepenguin, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Analysis.OperatorTheory.AlgebraicOperator.PowerGrowth

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Two-Sided Power-Bounded Elements and Gelfand's Theorem (`arXiv:2501.02769`)

Formalization of the two-sided power-boundedness definition (Section 1) and the generalized
Liouville lemma, unimodular spectrum lemma, Gelfand's theorem for non-commutative complex Banach
algebras, and similarity-to-surjective-isometry example (Section 2) from Shiho Oi and Jyamira
Oppekepenguin, *Spectral decomposition of power-bounded operators: The finite spectrum case*
(`arXiv:2501.02769`, `main.tex`).

## Main declarations

- Two-sided power-boundedness:
  `Papers.arxiv_2501_02769.IsTwoSidedPowerBounded`,
  `Papers.arxiv_2501_02769.isTwoSidedPowerBounded_def`,
  `Papers.arxiv_2501_02769.isTwoSidedPowerBounded_iff`,
  `Papers.arxiv_2501_02769.IsTwoSidedPowerBounded.isUnit`,
  `Papers.arxiv_2501_02769.IsTwoSidedPowerBounded.bddAbove_norm_zpow`,
  `Papers.arxiv_2501_02769.IsTwoSidedPowerBounded.exists_norm_zpow_le`,
  `Papers.arxiv_2501_02769.IsTwoSidedPowerBounded.conj`,
  `Papers.arxiv_2501_02769.isTwoSidedPowerBounded_iff_isUnit_and_isPowerBounded`.
- Trigonometric-weighted Liouville lemma:
  `Papers.arxiv_2501_02769.exists_coeffs_eq_sum_of_trigPoly_mul_norm_le`,
  `Papers.arxiv_2501_02769.eq_const_of_trigPoly_mul_norm_le`.
- Spectrum on the unit circle & Gelfand's theorem:
  `Papers.arxiv_2501_02769.spectrum_subset_sphere_of_isTwoSidedPowerBounded`,
  `Papers.arxiv_2501_02769.norm_eq_one_of_mem_spectrum_of_isTwoSidedPowerBounded`,
  `Papers.arxiv_2501_02769.eq_smul_one_of_isTwoSidedPowerBounded_of_spectrum_eq_singleton`.
- Surjective isometry conjugates:
  `Papers.arxiv_2501_02769.isTwoSidedPowerBounded_conj_isometry`.

## Source correspondence

`main.tex`:
- Section 1, eq. `\eqref{spt}`: `Papers.arxiv_2501_02769.IsTwoSidedPowerBounded`,
  `Papers.arxiv_2501_02769.isTwoSidedPowerBounded_def`,
  `Papers.arxiv_2501_02769.isTwoSidedPowerBounded_iff`,
  `Papers.arxiv_2501_02769.IsTwoSidedPowerBounded.isUnit`,
  `Papers.arxiv_2501_02769.IsTwoSidedPowerBounded.bddAbove_norm_zpow`,
  `Papers.arxiv_2501_02769.IsTwoSidedPowerBounded.exists_norm_zpow_le`,
  `Papers.arxiv_2501_02769.isTwoSidedPowerBounded_iff_isUnit_and_isPowerBounded`.
- Section 2, Lemma `\label{liouville}`:
  `Papers.arxiv_2501_02769.exists_coeffs_eq_sum_of_trigPoly_mul_norm_le`,
  `Papers.arxiv_2501_02769.eq_const_of_trigPoly_mul_norm_le`.
- Section 2, Lemma `\label{2.2}`:
  `Papers.arxiv_2501_02769.spectrum_subset_sphere_of_isTwoSidedPowerBounded`,
  `Papers.arxiv_2501_02769.norm_eq_one_of_mem_spectrum_of_isTwoSidedPowerBounded`.
- Section 2, Theorem `\label{gelfand}`:
  `Papers.arxiv_2501_02769.eq_smul_one_of_isTwoSidedPowerBounded_of_spectrum_eq_singleton`.
- Section 2, Example (Section 2):
  `Papers.arxiv_2501_02769.isTwoSidedPowerBounded_conj_isometry`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_02769

open Filter Topology
open scoped Ring NNReal

/-! ### Section 1: Two-Sided Power-Boundedness -/

section PowerBounded

/-- An element `a` of a normed ring `B` is *two-sided power bounded* if it is a unit `u : Bˣ`
whose integer powers `{‖(u ^ n : B)‖ | n : ℤ}` are bounded above. -/
def IsTwoSidedPowerBounded {B : Type*} [NormedRing B] (a : B) : Prop :=
  ∃ u : Bˣ, (u : B) = a ∧ BddAbove (Set.range fun n : ℤ ↦ ‖((u ^ n : Bˣ) : B)‖)

theorem isTwoSidedPowerBounded_def {B : Type*} [NormedRing B] (a : B) :
    IsTwoSidedPowerBounded a ↔
      ∃ u : Bˣ, (u : B) = a ∧ BddAbove (Set.range fun n : ℤ ↦ ‖((u ^ n : Bˣ) : B)‖) :=
  Iff.rfl

@[simp, grind =]
theorem isTwoSidedPowerBounded_iff {B : Type*} [NormedRing B] (a : B) :
    IsTwoSidedPowerBounded a ↔
      ∃ u : Bˣ, (u : B) = a ∧ BddAbove (Set.range fun n : ℤ ↦ ‖((u ^ n : Bˣ) : B)‖) :=
  Iff.rfl

/-- Every two-sided power-bounded element is a unit. -/
theorem IsTwoSidedPowerBounded.isUnit {B : Type*} [NormedRing B] {a : B}
    (ha : IsTwoSidedPowerBounded a) : IsUnit a :=
  let ⟨u, hu, _⟩ := ha
  ⟨u, hu⟩

/-- The norms of all integer powers of a unit representing a two-sided power-bounded element are
bounded above. -/
theorem IsTwoSidedPowerBounded.bddAbove_norm_zpow {B : Type*} [NormedRing B] {a : B}
    (ha : IsTwoSidedPowerBounded a) {u : Bˣ} (hu : (u : B) = a) :
    BddAbove (Set.range fun n : ℤ ↦ ‖((u ^ n : Bˣ) : B)‖) := by
  obtain ⟨v, hv, hbdd⟩ := ha
  have huv : u = v := Units.val_injective (hu.trans hv.symm)
  simpa [huv] using hbdd

/-- A two-sided power-bounded element admits a strictly positive uniform norm bound on all integer
powers of any unit representing it. -/
theorem IsTwoSidedPowerBounded.exists_norm_zpow_le {B : Type*} [NormedRing B] {a : B}
    (ha : IsTwoSidedPowerBounded a) :
    ∃ M : ℝ, 0 < M ∧ ∀ u : Bˣ, (u : B) = a → ∀ n : ℤ, ‖((u ^ n : Bˣ) : B)‖ ≤ M := by
  obtain ⟨v, hv, M, hM⟩ := ha
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1), fun u hu n ↦ ?_⟩
  have huv : u = v := Units.val_injective (hu.trans hv.symm)
  rw [huv]
  exact (hM ⟨n, rfl⟩).trans (le_max_left M 1)

/-- Conjugation by a unit preserves two-sided power-boundedness. -/
theorem IsTwoSidedPowerBounded.conj {B : Type*} [NormedRing B] {a v : B}
    (ha : IsTwoSidedPowerBounded a) (hv : IsUnit v) :
    IsTwoSidedPowerBounded (v * a * Ring.inverse v) := by
  obtain ⟨M, _, hM⟩ := ha.exists_norm_zpow_le
  obtain ⟨u, hu, _⟩ := ha
  obtain ⟨uv, huv⟩ := hv
  let w : Bˣ := uv * u * uv⁻¹
  have hw_val : (w : B) = v * a * Ring.inverse v := by
    rw [← huv, Ring.inverse_unit]
    simp [w, hu]
  refine ⟨w, hw_val, ‖(uv : B)‖ * M * ‖((uv⁻¹ : Bˣ) : B)‖, Set.forall_mem_range.mpr fun n ↦ ?_⟩
  have hw_pow : w ^ n = uv * u ^ n * uv⁻¹ := (map_zpow (MulAut.conj uv) u n).symm
  rw [hw_pow]
  simp only [Units.val_mul]
  calc ‖(uv : B) * ((u ^ n : Bˣ) : B) * ((uv⁻¹ : Bˣ) : B)‖
      ≤ ‖(uv : B) * ((u ^ n : Bˣ) : B)‖ * ‖((uv⁻¹ : Bˣ) : B)‖ := norm_mul_le _ _
    _ ≤ (‖(uv : B)‖ * ‖((u ^ n : Bˣ) : B)‖) * ‖((uv⁻¹ : Bˣ) : B)‖ := by
        gcongr; exact norm_mul_le _ _
    _ ≤ ‖(uv : B)‖ * M * ‖((uv⁻¹ : Bˣ) : B)‖ := by
        gcongr; exact hM u hu n

/-- A bounded linear operator `T` is two-sided power bounded iff it is invertible and both `T` and
`Ring.inverse T` are forward power bounded. -/
theorem isTwoSidedPowerBounded_iff_isUnit_and_isPowerBounded
    {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (T : X →L[𝕜] X) :
    IsTwoSidedPowerBounded T ↔
      IsUnit T ∧ PaperLib.ContinuousLinearMap.IsPowerBounded T ∧
        PaperLib.ContinuousLinearMap.IsPowerBounded (Ring.inverse T) := by
  constructor
  · intro hT
    obtain ⟨u, hu, M, hM⟩ := hT
    refine ⟨⟨u, hu⟩, ?_, ?_⟩
    · rw [PaperLib.ContinuousLinearMap.isPowerBounded_iff_exists_le]
      refine ⟨M, fun n ↦ ?_⟩
      have hpow : T ^ n = ((u ^ (n : ℤ) : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) := by
        rw [zpow_natCast, Units.val_pow_eq_pow_val, hu]
      rw [hpow]
      exact hM ⟨n, rfl⟩
    · rw [PaperLib.ContinuousLinearMap.isPowerBounded_iff_exists_le]
      refine ⟨M, fun n ↦ ?_⟩
      have hpow : (Ring.inverse T) ^ n = ((u ^ (-(n : ℤ)) : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) := by
        rw [← hu, Ring.inverse_unit, ← Units.val_pow_eq_pow_val, inv_pow, ← zpow_natCast,
          ← zpow_neg]
      rw [hpow]
      exact hM ⟨-(n : ℤ), rfl⟩
  · rintro ⟨⟨u, hu⟩, hpos, hneg⟩
    rw [PaperLib.ContinuousLinearMap.isPowerBounded_iff_exists_le] at hpos hneg
    obtain ⟨M₁, hM₁⟩ := hpos
    obtain ⟨M₂, hM₂⟩ := hneg
    refine ⟨u, hu, max M₁ M₂, Set.forall_mem_range.mpr fun n ↦ ?_⟩
    cases n with
    | ofNat k =>
      have hpow : ((u ^ (Int.ofNat k) : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) = T ^ k := by
        rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, hu]
      rw [hpow]
      exact (hM₁ k).trans (le_max_left M₁ M₂)
    | negSucc k =>
      have hpow : ((u ^ (Int.negSucc k) : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) =
          (Ring.inverse T) ^ (k + 1) := by
        rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, ← hu, Ring.inverse_unit]
      rw [hpow]
      exact (hM₂ (k + 1)).trans (le_max_right M₁ M₂)

end PowerBounded

/-! ### Section 2: Generalized Liouville Lemma, Spectrum on the Circle, and Gelfand's Theorem -/

section Liouville

private lemma integral_exp_I_int_mul (n : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (n : ℂ) * θ) =
      if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hn
  · subst hn
    simp
  · have hc : Complex.I * (n : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn)
    have hint := integral_exp_mul_complex (a := (0 : ℝ)) (b := 2 * Real.pi) hc
    have h2pi : Complex.exp (Complex.I * (n : ℂ) * (2 * Real.pi : ℝ)) = 1 := by
      rw [show Complex.I * (n : ℂ) * (2 * Real.pi : ℝ) =
        (n : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I n
    rw [hint]
    have h0 : Complex.I * (n : ℂ) * (0 : ℝ) = 0 := by simp
    rw [h0, Complex.exp_zero]
    push_cast at h2pi ⊢
    rw [h2pi, sub_self, zero_div]

private lemma norm_exp_I_int_mul (n : ℤ) (θ : ℝ) :
    ‖Complex.exp (Complex.I * (n : ℂ) * θ)‖ = 1 := by
  rw [show Complex.I * (n : ℂ) * θ = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma norm_exp_neg_I_int_mul (n : ℤ) (θ : ℝ) :
    ‖Complex.exp (-(Complex.I * (n : ℂ) * θ))‖ = 1 := by
  rw [show -(Complex.I * (n : ℂ) * θ) = ((-((n : ℝ) * θ) : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma trigPoly_cauchy_integral_tendsto_zero {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {χ : ℂ → X} {k m : ℤ} {c : ℤ → ℂ} {M r₀ : ℝ} (hM : 0 < M) (hr₀ : 0 < r₀)
    {α p : ℕ} (hp : α < p)
    (hbound : ∀ r : ℝ, r₀ ≤ r → ∀ θ : ℝ,
      ‖∑ l ∈ Finset.Icc k m, c l * Complex.exp (Complex.I * l * θ)‖ *
        ‖χ (r * Complex.exp (Complex.I * θ))‖ ≤ M * r ^ α) :
    Tendsto (fun r : ℝ ↦ ((r ^ p)⁻¹ * (2 * Real.pi)⁻¹) •
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((∑ l ∈ Finset.Icc k m, c l * Complex.exp (Complex.I * l * θ)) *
          Complex.exp (-(Complex.I * ((k + p : ℤ) : ℂ) * θ))) •
          χ (r * Complex.exp (Complex.I * θ))) atTop (𝓝 0) := by
  let P : ℝ → ℂ := fun θ ↦ ∑ l ∈ Finset.Icc k m, c l * Complex.exp (Complex.I * l * θ)
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨R, hR⟩ := exists_nat_gt (M / ε)
  have hR_pos : 0 < (R : ℝ) := lt_trans (div_pos hM hε) hR
  filter_upwards [eventually_ge_atTop (max r₀ (max (R : ℝ) 1))] with r hr
  have hr₀_le : r₀ ≤ r := le_trans (le_max_left _ _) hr
  have hR_le : (R : ℝ) ≤ r := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hr)
  have hr1_le : 1 ≤ r := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hr)
  have hr_pos : 0 < r := lt_of_lt_of_le hr₀ hr₀_le
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hnorm_int : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
      (P θ * Complex.exp (-(Complex.I * ((k + p : ℤ) : ℂ) * θ))) •
        χ (r * Complex.exp (Complex.I * θ))‖ ≤ (M * r ^ α) * |2 * Real.pi - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ ?_
    rw [norm_smul, norm_mul, norm_exp_neg_I_int_mul, mul_one]
    exact hbound r hr₀_le θ
  rw [sub_zero, abs_of_pos h2pi_pos] at hnorm_int
  have hbound_div : ‖((r ^ p)⁻¹ * (2 * Real.pi)⁻¹) •
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (P θ * Complex.exp (-(Complex.I * ((k + p : ℤ) : ℂ) * θ))) •
          χ (r * Complex.exp (Complex.I * θ))‖ ≤ M / r ^ (p - α) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (r ^ p)⁻¹ * (2 * Real.pi)⁻¹ *
          ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
            (P θ * Complex.exp (-(Complex.I * ((k + p : ℤ) : ℂ) * θ))) •
              χ (r * Complex.exp (Complex.I * θ))‖
        ≤ (r ^ p)⁻¹ * (2 * Real.pi)⁻¹ * ((M * r ^ α) * (2 * Real.pi)) := by gcongr
      _ = M / r ^ (p - α) := by
          have hrp_eq : r ^ p = r ^ α * r ^ (p - α) := by
            rw [← pow_add, Nat.add_sub_of_le hp.le]
          rw [hrp_eq]
          have hne1 : r ^ α ≠ 0 := pow_ne_zero α hr_pos.ne'
          have hne2 : r ^ (p - α) ≠ 0 := pow_ne_zero (p - α) hr_pos.ne'
          have hne3 : 2 * Real.pi ≠ 0 := h2pi_pos.ne'
          field_simp
  have hpow_ge : (R : ℝ) ≤ r ^ (p - α) :=
    hR_le.trans (le_self_pow₀ hr1_le (by omega))
  have hdiv_lt : M / r ^ (p - α) < ε := by
    calc M / r ^ (p - α) ≤ M / (R : ℝ) := div_le_div_of_nonneg_left hM.le hR_pos hpow_ge
      _ < ε := (div_lt_iff₀ hR_pos).mpr (by rwa [div_lt_iff₀ hε, mul_comm] at hR)
  exact lt_of_le_of_lt hbound_div hdiv_lt

private lemma integral_trigPoly_taylor_term {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {k m : ℤ} {c : ℤ → ℂ} (a : ℕ → X)
    (p : ℕ) (r : ℝ) (s : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((∑ l ∈ Finset.Icc k m, c l * Complex.exp (Complex.I * l * θ)) *
        Complex.exp (-(Complex.I * ((k + p : ℤ) : ℂ) * θ)) *
        (r * Complex.exp (Complex.I * θ)) ^ s) • a s =
      ((2 * Real.pi : ℂ) * (r : ℂ) ^ s * ∑ l ∈ Finset.Icc k m,
        if l + (s : ℤ) - (k + (p : ℤ)) = 0 then c l else 0) • a s := by
  have hF_eq : (fun θ : ℝ ↦
      ((∑ l ∈ Finset.Icc k m, c l * Complex.exp (Complex.I * l * θ)) *
        Complex.exp (-(Complex.I * ((k + p : ℤ) : ℂ) * θ)) *
        (r * Complex.exp (Complex.I * θ)) ^ s) • a s) = fun θ : ℝ ↦
      (∑ l ∈ Finset.Icc k m, (c l * (r : ℂ) ^ s) *
        Complex.exp (Complex.I * ((l + (s : ℤ) - (k + (p : ℤ)) : ℤ) : ℂ) * θ)) • a s := by
    ext θ
    rw [Finset.sum_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_pow, ← Complex.exp_nat_mul]
    have hexp : Complex.exp (Complex.I * (l : ℂ) * θ) *
        Complex.exp (-(Complex.I * ((k + p : ℤ) : ℂ) * θ)) *
        Complex.exp ((s : ℂ) * (Complex.I * θ)) =
        Complex.exp (Complex.I * ((l + (s : ℤ) - (k + (p : ℤ)) : ℤ) : ℂ) * θ) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc c l * Complex.exp (Complex.I * (l : ℂ) * θ) *
          Complex.exp (-(Complex.I * ((k + p : ℤ) : ℂ) * θ)) *
          ((r : ℂ) ^ s * Complex.exp ((s : ℂ) * (Complex.I * θ)))
        = (c l * (r : ℂ) ^ s) * (Complex.exp (Complex.I * (l : ℂ) * θ) *
            Complex.exp (-(Complex.I * ((k + p : ℤ) : ℂ) * θ)) *
            Complex.exp ((s : ℂ) * (Complex.I * θ))) := by ring
      _ = (c l * (r : ℂ) ^ s) *
            Complex.exp (Complex.I * ((l + (s : ℤ) - (k + (p : ℤ)) : ℤ) : ℂ) * θ) := by
          rw [hexp]
  rw [hF_eq, intervalIntegral.integral_smul_const]
  congr 1
  have hint_sum : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ∑ l ∈ Finset.Icc k m, (c l * (r : ℂ) ^ s) *
        Complex.exp (Complex.I * ((l + (s : ℤ) - (k + (p : ℤ)) : ℤ) : ℂ) * θ) =
      ∑ l ∈ Finset.Icc k m, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (c l * (r : ℂ) ^ s) *
          Complex.exp (Complex.I * ((l + (s : ℤ) - (k + (p : ℤ)) : ℤ) : ℂ) * θ) :=
    intervalIntegral.integral_finsetSum fun l _ ↦
      Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  rw [hint_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_exp_I_int_mul]
  split_ifs <;> ring

private lemma trigPoly_cauchy_integral_eq {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {χ : ℂ → X} {k m : ℤ} {c : ℤ → ℂ} (a : ℕ → X)
    (hsum_w : ∀ w : ℂ, HasSum (fun s : ℕ ↦ w ^ s • a s) (χ w))
    (hsum_norm : ∀ r : ℝ, 0 < r → Summable (fun s : ℕ ↦ r ^ s * ‖a s‖))
    (p : ℕ) {r : ℝ} (hr_pos : 0 < r) :
    ((r ^ p)⁻¹ * (2 * Real.pi)⁻¹) •
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((∑ l ∈ Finset.Icc k m, c l * Complex.exp (Complex.I * l * θ)) *
          Complex.exp (-(Complex.I * ((k + p : ℤ) : ℂ) * θ))) •
          χ (r * Complex.exp (Complex.I * θ)) =
      ∑ l ∈ Finset.Icc k m,
        if 0 ≤ k + (p : ℤ) - l then
          ((r ^ (k + (p : ℤ) - l).toNat / r ^ p) : ℝ) • (c l • a (k + (p : ℤ) - l).toNat)
        else 0 := by
  let P : ℝ → ℂ := fun θ ↦ ∑ l ∈ Finset.Icc k m, c l * Complex.exp (Complex.I * l * θ)
  let F : ℕ → ℝ → X := fun s θ ↦
    (P θ * Complex.exp (-(Complex.I * ((k + p : ℤ) : ℂ) * θ)) *
      (r * Complex.exp (Complex.I * θ)) ^ s) • a s
  have hF_hasSum : ∀ θ : ℝ, HasSum (fun s ↦ F s θ)
      ((P θ * Complex.exp (-(Complex.I * ((k + p : ℤ) : ℂ) * θ))) •
        χ (r * Complex.exp (Complex.I * θ))) := fun θ ↦
    ((hsum_w (r * Complex.exp (Complex.I * θ))).const_smul
      (P θ * Complex.exp (-(Complex.I * ((k + p : ℤ) : ℂ) * θ)))).congr_fun fun s ↦ by
      dsimp only [F]; rw [smul_smul]
  let CP : ℝ := ∑ l ∈ Finset.Icc k m, ‖c l‖
  have hP_le : ∀ θ : ℝ, ‖P θ‖ ≤ CP := fun θ ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ by
      rw [norm_mul, norm_exp_I_int_mul, mul_one])
  have hint_hasSum : HasSum (fun s : ℕ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), F s θ)
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (P θ * Complex.exp (-(Complex.I * ((k + p : ℤ) : ℂ) * θ))) •
          χ (r * Complex.exp (Complex.I * θ))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun s _ ↦ CP * (r ^ s * ‖a s‖))
      (fun s ↦ (show Continuous (F s) by fun_prop).aestronglyMeasurable)
      (fun s ↦ Eventually.of_forall fun θ _ ↦ ?_)
      (Eventually.of_forall fun _ _ ↦ (hsum_norm r hr_pos).mul_left CP)
      intervalIntegrable_const
      (Eventually.of_forall fun θ _ ↦ hF_hasSum θ)
    dsimp only [F]
    rw [norm_smul, norm_mul, norm_mul, norm_exp_neg_I_int_mul, mul_one, norm_pow, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      show Complex.exp (Complex.I * θ) = Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * θ) by simp,
      norm_exp_I_int_mul, mul_one, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hP_le θ)
      (mul_nonneg (pow_nonneg hr_pos.le s) (norm_nonneg _))
  have hFs_eval : ∀ s : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), F s θ =
      ((2 * Real.pi : ℂ) * (r : ℂ) ^ s * ∑ l ∈ Finset.Icc k m,
        if l + (s : ℤ) - (k + (p : ℤ)) = 0 then c l else 0) • a s :=
    fun s ↦ integral_trigPoly_taylor_term a p r s
  have hzero_tail : ∀ s : ℕ, s ∉ Finset.range (p + 1) →
      ∫ θ in (0 : ℝ)..(2 * Real.pi), F s θ = 0 := by
    intro s hs
    rw [Finset.mem_range, not_lt] at hs
    rw [hFs_eval s]
    have hsum0 : (∑ l ∈ Finset.Icc k m,
        if l + (s : ℤ) - (k + (p : ℤ)) = 0 then c l else 0) = 0 :=
      Finset.sum_eq_zero fun l hl ↦ by
        rw [Finset.mem_Icc] at hl
        exact ite_eq_right (by omega)
    simp [hsum0]
  rw [← hint_hasSum.tsum_eq, tsum_eq_sum hzero_tail]
  simp_rw [hFs_eval]
  have hswap : ∑ s ∈ Finset.range (p + 1),
      ((2 * Real.pi : ℂ) * (r : ℂ) ^ s * ∑ l ∈ Finset.Icc k m,
        if l + (s : ℤ) - (k + (p : ℤ)) = 0 then c l else 0) • a s =
      ∑ l ∈ Finset.Icc k m, ∑ s ∈ Finset.range (p + 1),
        (if l + (s : ℤ) - (k + (p : ℤ)) = 0 then
          ((2 * Real.pi : ℂ) * (r : ℂ) ^ s * c l) • a s
        else 0) := by
    calc ∑ s ∈ Finset.range (p + 1),
          ((2 * Real.pi : ℂ) * (r : ℂ) ^ s * ∑ l ∈ Finset.Icc k m,
            if l + (s : ℤ) - (k + (p : ℤ)) = 0 then c l else 0) • a s
        = ∑ s ∈ Finset.range (p + 1), ∑ l ∈ Finset.Icc k m,
            (if l + (s : ℤ) - (k + (p : ℤ)) = 0 then
              ((2 * Real.pi : ℂ) * (r : ℂ) ^ s * c l) • a s
            else 0) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_smul]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          split_ifs <;> simp [mul_assoc]
      _ = _ := Finset.sum_comm
  rw [hswap, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_Icc] at hl
  by_cases hnonneg : 0 ≤ k + (p : ℤ) - l
  · rw [ite_eq_left hnonneg]
    let s₀ : ℕ := (k + (p : ℤ) - l).toNat
    have hs₀_mem : s₀ ∈ Finset.range (p + 1) := by
      rw [Finset.mem_range]
      omega
    have hinner : ∑ s ∈ Finset.range (p + 1),
        (if l + (s : ℤ) - (k + (p : ℤ)) = 0 then
          ((2 * Real.pi : ℂ) * (r : ℂ) ^ s * c l) • a s
        else 0) = ((2 * Real.pi : ℂ) * (r : ℂ) ^ s₀ * c l) • a s₀ := by
      rw [Finset.sum_eq_single s₀]
      · exact ite_eq_left (by simp [s₀]; omega)
      · intro s _ hne
        exact ite_eq_right (by omega)
      · intro hnot
        exact absurd hs₀_mem hnot
    rw [hinner]
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    rw [show (((r ^ p)⁻¹ * (2 * Real.pi)⁻¹ : ℝ) • (((2 * Real.pi : ℂ) * (r : ℂ) ^ s₀ * c l) •
        a s₀)) =
      (((r ^ p)⁻¹ * (2 * Real.pi)⁻¹ : ℂ) * ((2 * Real.pi : ℂ) * (r : ℂ) ^ s₀ * c l)) • a s₀ by
      rw [← smul_assoc, Complex.real_smul]; push_cast; rfl]
    rw [show ((r ^ s₀ / r ^ p : ℝ) • (c l • a s₀)) =
      (((r ^ s₀ / r ^ p : ℝ) : ℂ) * c l) • a s₀ by
      rw [← smul_assoc, Complex.real_smul]]
    congr 1
    push_cast
    field_simp
  · rw [ite_eq_right hnonneg]
    have hinner0 : ∑ s ∈ Finset.range (p + 1),
        (if l + (s : ℤ) - (k + (p : ℤ)) = 0 then
          ((2 * Real.pi : ℂ) * (r : ℂ) ^ s * c l) • a s
        else 0) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ ite_eq_right (by omega)
    rw [hinner0, smul_zero]

private lemma trigPoly_cauchy_integral_tendsto_coeff {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {k m : ℤ} (hkm : k ≤ m) (c : ℤ → ℂ) (a : ℕ → X) (p : ℕ) :
    Tendsto (fun r : ℝ ↦ ∑ l ∈ Finset.Icc k m,
        if 0 ≤ k + (p : ℤ) - l then
          ((r ^ (k + (p : ℤ) - l).toNat / r ^ p) : ℝ) • (c l • a (k + (p : ℤ) - l).toNat)
        else 0) atTop (𝓝 (c k • a p)) := by
  let g : ℤ → ℝ → X := fun l r ↦
    if 0 ≤ k + (p : ℤ) - l then
      ((r ^ (k + (p : ℤ) - l).toNat / r ^ p) : ℝ) • (c l • a (k + (p : ℤ) - l).toNat)
    else 0
  have hsum_lim : Tendsto (fun r : ℝ ↦ ∑ l ∈ Finset.Icc k m, g l r) atTop
      (𝓝 (∑ l ∈ Finset.Icc k m, if l = k then c k • a p else 0)) := by
    refine tendsto_finsetSum _ fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hl
    by_cases hlk : l = k
    · subst hlk
      rw [ite_eq_left rfl]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
      have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
      dsimp only [g]
      rw [ite_eq_left (by omega : 0 ≤ l + (p : ℤ) - l),
        show (l + (p : ℤ) - l).toNat = p by omega,
        div_self (pow_ne_zero p hr_pos.ne'), one_smul]
    · rw [ite_eq_right hlk]
      by_cases hnonneg : 0 ≤ k + (p : ℤ) - l
      · let s₀ : ℕ := (k + (p : ℤ) - l).toNat
        have hs₀_lt : s₀ < p := by omega
        have hdiv_lim : Tendsto (fun r : ℝ ↦ r ^ s₀ / r ^ p) atTop (𝓝 0) := by
          refine (tendsto_inv_atTop_zero.comp
            (tendsto_pow_atTop (n := p - s₀) (by omega))).congr' ?_
          filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
          have hr_ne : r ≠ 0 := (lt_of_lt_of_le zero_lt_one hr1).ne'
          have hp_eq : r ^ p = r ^ s₀ * r ^ (p - s₀) := by
            rw [← pow_add, Nat.add_sub_of_le hs₀_lt.le]
          rw [hp_eq, div_mul_eq_div_div, div_self (pow_ne_zero _ hr_ne), one_div]
          rfl
        have hsmul_lim : Tendsto (fun r : ℝ ↦ (r ^ s₀ / r ^ p) • (c l • a s₀)) atTop
            (𝓝 ((0 : ℝ) • (c l • a s₀))) :=
          hdiv_lim.smul tendsto_const_nhds
        rw [zero_smul] at hsmul_lim
        exact hsmul_lim.congr fun r ↦ by
          dsimp only [g]
          rw [ite_eq_left hnonneg]
      · have hg0 : g l = fun _ ↦ 0 := funext fun r ↦ by
          dsimp only [g]
          rw [ite_eq_right hnonneg]
        rw [hg0]
        exact tendsto_const_nhds
  have hconst_sum : (∑ l ∈ Finset.Icc k m, if l = k then c k • a p else 0) = c k • a p := by
    rw [Finset.sum_eq_single k]
    · exact ite_eq_left rfl
    · exact fun l _ hlk ↦ ite_eq_right hlk
    · exact fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, hkm⟩) hnot
  rwa [hconst_sum] at hsum_lim

/-- **Generalized Liouville lemma** with a trigonometric polynomial weight: if `χ : ℂ → X` is
entire and `‖P(θ)‖ * ‖χ(r e^{iθ})‖ ≤ M r ^ α` for all `r ≥ r₀` and `θ : ℝ`, where
`P(θ) = ∑ l ∈ Finset.Icc k m, c l * exp (i l θ)` with `c k ≠ 0`, then `χ` is a polynomial of
degree at most `α`. -/
theorem exists_coeffs_eq_sum_of_trigPoly_mul_norm_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {χ : ℂ → X} (hχ : Differentiable ℂ χ) {k m : ℤ}
    (hkm : k ≤ m) {c : ℤ → ℂ} (hck : c k ≠ 0) {M r₀ : ℝ} (hM : 0 < M) (hr₀ : 0 < r₀) {α : ℕ}
    (hbound : ∀ r : ℝ, r₀ ≤ r → ∀ θ : ℝ,
      ‖∑ l ∈ Finset.Icc k m, c l * Complex.exp (Complex.I * l * θ)‖ *
        ‖χ (r * Complex.exp (Complex.I * θ))‖ ≤ M * r ^ α) :
    ∃ a : ℕ → X, ∀ w : ℂ, χ w = ∑ s ∈ Finset.range (α + 1), w ^ s • a s := by
  have hps : HasFPowerSeriesOnBall χ (cauchyPowerSeries χ 0 (1 : ℝ≥0)) 0 ⊤ :=
    hχ.hasFPowerSeriesOnBall 0 one_pos
  obtain ⟨a, ha⟩ : ∃ a : ℕ → X,
      a = fun s ↦ cauchyPowerSeries χ 0 ((1 : ℝ≥0) : ℝ) s (fun _ ↦ 1) := ⟨_, rfl⟩
  have hterm : ∀ (s : ℕ) (w : ℂ),
      cauchyPowerSeries χ 0 ((1 : ℝ≥0) : ℝ) s (fun _ ↦ w) = w ^ s • a s := by
    intro s w
    simp [ha]
  have hsum_w : ∀ w : ℂ, HasSum (fun s : ℕ ↦ w ^ s • a s) (χ w) := by
    intro w
    have hs := hps.hasSum (by simp : w ∈ Metric.eball (0 : ℂ) ⊤)
    simp only [zero_add, hterm] at hs
    exact hs
  have hsum_norm : ∀ r : ℝ, 0 < r → Summable (fun s : ℕ ↦ r ^ s * ‖a s‖) := by
    intro r hr_pos
    have hrad : (r : ℂ) ∈ Metric.eball (0 : ℂ) (cauchyPowerSeries χ 0 (1 : ℝ≥0)).radius := by
      rw [top_le_iff.mp hps.r_le]
      simp
    refine ((cauchyPowerSeries χ 0 (1 : ℝ≥0)).summable_norm_apply hrad).congr fun s ↦ ?_
    rw [hterm, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  have hcoeff_zero : ∀ p : ℕ, α < p → a p = 0 := by
    intro p hp
    have hlim0 := trigPoly_cauchy_integral_tendsto_zero hM hr₀ hp hbound
    have hck_eq : c k • a p = 0 := by
      refine tendsto_nhds_unique ((trigPoly_cauchy_integral_tendsto_coeff hkm c a p).congr' ?_)
        hlim0
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      exact (trigPoly_cauchy_integral_eq a hsum_w hsum_norm p hr).symm
    exact (smul_eq_zero.mp hck_eq).resolve_left hck
  refine ⟨a, fun w ↦ ?_⟩
  rw [← (hsum_w w).tsum_eq]
  refine tsum_eq_sum fun s hs ↦ ?_
  rw [Finset.mem_range, not_lt] at hs
  rw [hcoeff_zero s (by omega), smul_zero]

/-- Specialization of `exists_coeffs_eq_sum_of_trigPoly_mul_norm_le` to `α = 0`: an
entire map bounded against a nontrivial trigonometric polynomial on large circles is constant. -/
theorem eq_const_of_trigPoly_mul_norm_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {χ : ℂ → X} (hχ : Differentiable ℂ χ) {k m : ℤ} (hkm : k ≤ m)
    {c : ℤ → ℂ} (hck : c k ≠ 0) {M r₀ : ℝ} (hM : 0 < M) (hr₀ : 0 < r₀)
    (hbound : ∀ r : ℝ, r₀ ≤ r → ∀ θ : ℝ,
      ‖∑ l ∈ Finset.Icc k m, c l * Complex.exp (Complex.I * l * θ)‖ *
        ‖χ (r * Complex.exp (Complex.I * θ))‖ ≤ M) :
    ∀ w₁ w₂ : ℂ, χ w₁ = χ w₂ := by
  obtain ⟨a, ha⟩ := exists_coeffs_eq_sum_of_trigPoly_mul_norm_le hχ hkm hck hM hr₀ (α := 0)
    (by simpa using hbound)
  intro w₁ w₂
  simp [ha]

end Liouville

/-! ### Section 3: Unimodular Spectrum and Gelfand's Theorem -/

section Gelfand

private lemma isUnit_one_sub_smul_and_norm_inverse_le {B : Type*} [NormedRing B]
    [NormedAlgebra ℂ B] [CompleteSpace B] (u : Bˣ) {M : ℝ}
    (hM : ∀ n : ℤ, ‖((u ^ n : Bˣ) : B)‖ ≤ M) {μ : ℂ} (hμ : ‖μ‖ ≠ 1) :
    IsUnit (1 - μ • (u : B)) ∧ ‖Ring.inverse (1 - μ • (u : B))‖ ≤ M / |‖μ‖ - 1| := by
  rcases lt_or_gt_of_ne hμ with hlt | hgt
  · have hsum_real : Summable (fun n : ℕ ↦ M * ‖μ‖ ^ n) :=
      (summable_geometric_of_lt_one (norm_nonneg μ) hlt).mul_left M
    have hpow_le : ∀ n : ℕ, ‖(μ • (u : B)) ^ n‖ ≤ M * ‖μ‖ ^ n := fun n ↦ by
      rw [smul_pow, norm_smul, norm_pow, ← Units.val_pow_eq_pow_val, ← zpow_natCast, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM n) (pow_nonneg (norm_nonneg μ) n)
    have hsum : Summable (fun n : ℕ ↦ (μ • (u : B)) ^ n) :=
      .of_norm_bounded hsum_real hpow_le
    let s : B := ∑' n : ℕ, (μ • (u : B)) ^ n
    have hs_mul_left : (μ • (u : B)) * s = ∑' n : ℕ, (μ • (u : B)) ^ (n + 1) := by
      dsimp only [s]
      simpa only [← pow_succ'] using (hsum.tsum_mul_left (μ • (u : B))).symm
    have hs_mul_right : s * (μ • (u : B)) = ∑' n : ℕ, (μ • (u : B)) ^ (n + 1) := by
      dsimp only [s]
      simpa only [← pow_succ] using (hsum.tsum_mul_right (μ • (u : B))).symm
    have hs_zero_add : s = 1 + ∑' n : ℕ, (μ • (u : B)) ^ (n + 1) := by
      simpa only [pow_zero] using hsum.tsum_eq_zero_add
    have hleft : (1 - μ • (u : B)) * s = 1 := by
      rw [sub_mul, one_mul, hs_mul_left]
      exact sub_eq_iff_eq_add.mpr hs_zero_add
    have hright : s * (1 - μ • (u : B)) = 1 := by
      rw [mul_sub, mul_one, hs_mul_right]
      exact sub_eq_iff_eq_add.mpr hs_zero_add
    let w : Bˣ := ⟨1 - μ • (u : B), s, hleft, hright⟩
    refine ⟨w.isUnit, ?_⟩
    rw [show Ring.inverse (1 - μ • (u : B)) = s from Ring.inverse_unit w]
    have hsum_norm : Summable (fun n : ℕ ↦ ‖(μ • (u : B)) ^ n‖) :=
      hsum_real.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpow_le
    have hnorm_s : ‖s‖ ≤ ∑' n : ℕ, M * ‖μ‖ ^ n :=
      (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_tsum hpow_le hsum_real)
    have htsum_eq : (∑' n : ℕ, M * ‖μ‖ ^ n) = M / |‖μ‖ - 1| := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg μ) hlt,
        abs_of_neg (sub_neg.mpr hlt), neg_sub, div_eq_mul_inv]
    exact hnorm_s.trans_eq htsum_eq
  · have hμ_ne : μ ≠ 0 := norm_ne_zero_iff.mp (lt_trans zero_lt_one hgt).ne'
    have hinv_lt : ‖μ⁻¹‖ < 1 := by
      rw [norm_inv]
      exact inv_lt_one_of_one_lt₀ hgt
    let v : B := μ⁻¹ • ((u⁻¹ : Bˣ) : B)
    have hv_pow : ∀ n : ℕ, ‖v ^ n‖ ≤ M * ‖μ⁻¹‖ ^ n := fun n ↦ by
      dsimp only [v]
      have hpow_inv : (((u⁻¹ : Bˣ) ^ n : Bˣ) : B) = ((u ^ (-(n : ℤ)) : Bˣ) : B) := by
        rw [zpow_neg, zpow_natCast, inv_pow]
      rw [smul_pow, norm_smul, norm_pow, ← Units.val_pow_eq_pow_val, hpow_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM (-(n : ℤ))) (pow_nonneg (norm_nonneg _) n)
    have hsum_real : Summable (fun n : ℕ ↦ M * ‖μ⁻¹‖ ^ n) :=
      (summable_geometric_of_lt_one (norm_nonneg _) hinv_lt).mul_left M
    have hsum : Summable (fun n : ℕ ↦ v ^ n) := .of_norm_bounded hsum_real hv_pow
    let t : B := ∑' n : ℕ, v ^ (n + 1)
    have ht_eq : t = v * ∑' n : ℕ, v ^ n := by
      dsimp only [t]
      simpa only [← pow_succ'] using hsum.tsum_mul_left v
    have ht_eq' : t = (∑' n : ℕ, v ^ n) * v := by
      dsimp only [t]
      simpa only [← pow_succ] using hsum.tsum_mul_right v
    have hmv : (μ • (u : B)) * v = 1 := by
      dsimp only [v]
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_inv_cancel₀ hμ_ne,
        one_smul, Units.mul_inv]
    have hvm : v * (μ • (u : B)) = 1 := by
      dsimp only [v]
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, inv_mul_cancel₀ hμ_ne,
        one_smul, Units.inv_mul]
    have hsum_zero : (∑' n : ℕ, v ^ n) = 1 + t := by
      simpa only [pow_zero] using hsum.tsum_eq_zero_add
    have hleft : (1 - μ • (u : B)) * (-t) = 1 := by
      rw [mul_neg, sub_mul, one_mul, neg_sub]
      nth_rw 1 [ht_eq]
      rw [← mul_assoc, hmv, one_mul, hsum_zero]
      exact add_sub_cancel_right 1 t
    have hright : (-t) * (1 - μ • (u : B)) = 1 := by
      rw [neg_mul, mul_sub, mul_one, neg_sub]
      nth_rw 1 [ht_eq']
      rw [mul_assoc, hvm, mul_one, hsum_zero]
      exact add_sub_cancel_right 1 t
    let w : Bˣ := ⟨1 - μ • (u : B), -t, hleft, hright⟩
    refine ⟨w.isUnit, ?_⟩
    rw [show Ring.inverse (1 - μ • (u : B)) = -t from Ring.inverse_unit w, norm_neg]
    have hv_succ_le : ∀ n : ℕ, ‖v ^ (n + 1)‖ ≤ M * ‖μ⁻¹‖ ^ (n + 1) := fun n ↦ hv_pow (n + 1)
    have hsum_real_succ : Summable (fun n : ℕ ↦ M * ‖μ⁻¹‖ ^ (n + 1)) :=
      (summable_nat_add_iff 1).mpr hsum_real
    have hsum_norm_succ : Summable (fun n : ℕ ↦ ‖v ^ (n + 1)‖) :=
      hsum_real_succ.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hv_succ_le
    have hnorm_t : ‖t‖ ≤ ∑' n : ℕ, M * ‖μ⁻¹‖ ^ (n + 1) :=
      (norm_tsum_le_tsum_norm hsum_norm_succ).trans
        (hsum_norm_succ.tsum_le_tsum hv_succ_le hsum_real_succ)
    have htsum_eq : (∑' n : ℕ, M * ‖μ⁻¹‖ ^ (n + 1)) = M / |‖μ‖ - 1| := by
      have hgeom : (∑' n : ℕ, ‖μ⁻¹‖ ^ (n + 1)) = ‖μ⁻¹‖ * (1 - ‖μ⁻¹‖)⁻¹ := by
        simp_rw [pow_succ']
        rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg _) hinv_lt]
      simp_rw [tsum_mul_left, hgeom, norm_inv]
      rw [abs_of_pos (sub_pos.mpr hgt)]
      have hne1 : ‖μ‖ ≠ 0 := (lt_trans zero_lt_one hgt).ne'
      have hne2 : ‖μ‖ - 1 ≠ 0 := (sub_pos.mpr hgt).ne'
      have hne3 : 1 - ‖μ‖⁻¹ ≠ 0 := (sub_pos.mpr (inv_lt_one_of_one_lt₀ hgt)).ne'
      field_simp
    exact hnorm_t.trans_eq htsum_eq

/-- Every element in the spectrum of a two-sided power-bounded element of a complex Banach algebra
lies on the unit circle. -/
theorem spectrum_subset_sphere_of_isTwoSidedPowerBounded {B : Type*} [NormedRing B]
    [NormedAlgebra ℂ B] [CompleteSpace B] {a : B} (ha : IsTwoSidedPowerBounded a) :
    spectrum ℂ a ⊆ Metric.sphere (0 : ℂ) 1 := by
  obtain ⟨M, _, hM⟩ := ha.exists_norm_zpow_le
  obtain ⟨u, hu, _⟩ := ha
  intro z hz
  rw [Metric.mem_sphere, dist_zero_right]
  have hz0 : z ≠ 0 := spectrum.ne_zero_of_mem_of_unit (a := u) (hu.symm ▸ hz)
  by_contra hne
  have hinv_ne : ‖z⁻¹‖ ≠ 1 := by
    rw [norm_inv]
    exact fun heq ↦ hne (inv_eq_one.mp heq)
  have hu1 : IsUnit (1 - z⁻¹ • (u : B)) :=
    (isUnit_one_sub_smul_and_norm_inverse_le u (hM u hu) hinv_ne).1
  have hu2 : IsUnit (z • (1 - z⁻¹ • (u : B))) := hu1.smul (Units.mk0 z hz0)
  have heq : z • (1 - z⁻¹ • (u : B)) = algebraMap ℂ B z - a := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hz0, one_smul, hu, Algebra.algebraMap_eq_smul_one]
  rw [heq] at hu2
  exact hz hu2

/-- Every element in the spectrum of a two-sided power-bounded element of a complex Banach algebra
has norm `1`. -/
theorem norm_eq_one_of_mem_spectrum_of_isTwoSidedPowerBounded {B : Type*} [NormedRing B]
    [NormedAlgebra ℂ B] [CompleteSpace B] {a : B} (ha : IsTwoSidedPowerBounded a) {z : ℂ}
    (hz : z ∈ spectrum ℂ a) : ‖z‖ = 1 :=
  mem_sphere_zero_iff_norm.mp (spectrum_subset_sphere_of_isTwoSidedPowerBounded ha hz)

private lemma isUnit_one_add_smul_sub_one_of_spectrum_eq_singleton {B : Type*} [NormedRing B]
    [NormedAlgebra ℂ B] {a : B} {lam : ℂ} (hlam_ne : lam ≠ 0)
    (hspec : spectrum ℂ a = {lam}) (z : ℂ) :
    IsUnit (1 + z • (lam⁻¹ • a - 1)) := by
  by_cases hz : z = 0
  · simp [hz]
  · let μ : ℂ := lam * (1 - z⁻¹)
    have hμ_notMem : μ ∉ spectrum ℂ a := by
      rw [hspec, Set.mem_singleton_iff]
      intro hμ_eq
      have h1 : 1 - z⁻¹ = 1 := mul_left_cancel₀ hlam_ne (by simpa [μ] using hμ_eq)
      have h2 : z⁻¹ = 0 := sub_eq_self.mp h1
      exact hz (inv_eq_zero.mp h2)
    rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one] at hμ_notMem
    let c : ℂ := -z * lam⁻¹
    have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hz) (inv_ne_zero hlam_ne)
    have heq : 1 + z • (lam⁻¹ • a - 1) = c • (μ • (1 : B) - a) := by
      calc 1 + z • (lam⁻¹ • a - 1)
          = (1 - z) • (1 : B) + (z * lam⁻¹) • a := by
            rw [smul_sub, sub_smul, one_smul, smul_smul]
            abel
        _ = (c * μ) • (1 : B) - c • a := by
            rw [show c * μ = 1 - z by dsimp only [c, μ]; field_simp; ring,
              show z * lam⁻¹ = -c by dsimp only [c]; ring, neg_smul, ← sub_eq_add_neg]
        _ = c • (μ • (1 : B) - a) := by rw [smul_sub, smul_smul]
    rw [heq]
    exact hμ_notMem.smul (Units.mk0 c hc)

private lemma trigPoly_mul_norm_resolvent_le_of_cos_ne_zero {B : Type*} [NormedRing B]
    [NormedAlgebra ℂ B] [CompleteSpace B] {a : B} {lam : ℂ} (hlam_norm : ‖lam‖ = 1)
    (hlam_ne : lam ≠ 0) (u : Bˣ) (hu : (u : B) = a) {M : ℝ} (hM_nn : 0 ≤ M)
    (hM : ∀ n : ℤ, ‖((u ^ n : Bˣ) : B)‖ ≤ M) {r : ℝ} (hr : 2 ≤ r) {θ : ℝ}
    (hcos : Real.cos θ ≠ 0) :
    ‖Complex.exp (-Complex.I * θ) + Complex.exp (Complex.I * θ)‖ *
      ‖Ring.inverse (1 + (r * Complex.exp (Complex.I * θ) + 1 / 2) • (lam⁻¹ • a - 1))‖ ≤
        3 * M := by
  let ulamInv : Bˣ := Units.map (algebraMap ℂ B).toMonoidHom
    (Units.mk0 lam⁻¹ (inv_ne_zero hlam_ne))
  let v : Bˣ := ulamInv * u
  have hv_val : (v : B) = lam⁻¹ • a := by
    simp [v, ulamInv, hu, Algebra.algebraMap_eq_smul_one]
  have hv_norm : ∀ n : ℤ, ‖((v ^ n : Bˣ) : B)‖ ≤ M := by
    intro n
    have hcomm : Commute ulamInv u := Units.ext (by simp [ulamInv, Algebra.commutes])
    have hv_pow : v ^ n = ulamInv ^ n * u ^ n := hcomm.mul_zpow n
    have hlam_pow : ((ulamInv ^ n : Bˣ) : B) = algebraMap ℂ B ((lam⁻¹) ^ n) := by
      have hmap : ulamInv ^ n = Units.map (algebraMap ℂ B).toMonoidHom
          ((Units.mk0 lam⁻¹ (inv_ne_zero hlam_ne)) ^ n) :=
        (map_zpow (Units.map (algebraMap ℂ B).toMonoidHom) _ n).symm
      rw [hmap, Units.coe_map]
      change algebraMap ℂ B ((Units.mk0 lam⁻¹ (inv_ne_zero hlam_ne) ^ n : ℂˣ) : ℂ) = _
      rw [Units.val_zpow_eq_zpow_val, Units.val_mk0]
    rw [hv_pow, Units.val_mul, hlam_pow, ← Algebra.smul_def, norm_smul, norm_zpow, norm_inv,
      hlam_norm, inv_one, one_zpow, one_mul]
    exact hM n
  let w : ℂ := r * Complex.exp (Complex.I * θ)
  have hr_pos : 0 < r := lt_of_lt_of_le two_pos hr
  have hw_norm : ‖w‖ = r := by
    dsimp only [w]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hw_sub_ne : w - 1 / 2 ≠ 0 := by
    intro h0
    have hnorm_eq : ‖w‖ = ‖(1 / 2 : ℂ)‖ := by rw [sub_eq_zero.mp h0]
    rw [hw_norm] at hnorm_eq
    norm_num at hnorm_eq
    linarith
  let μ : ℂ := (w + 1 / 2) / (w - 1 / 2)
  have hrel : 1 + (w + 1 / 2) • (lam⁻¹ • a - 1) = (-(w - 1 / 2)) • (1 - μ • (v : B)) := by
    symm
    calc (-(w - 1 / 2)) • (1 - μ • (v : B))
        = (-(w - 1 / 2)) • (1 : B) - ((-(w - 1 / 2)) * μ) • (v : B) := by
          rw [smul_sub, smul_smul]
      _ = (1 - (w + 1 / 2)) • (1 : B) + (w + 1 / 2) • (v : B) := by
          rw [show (-(w - 1 / 2)) * μ = -(w + 1 / 2) by
              dsimp only [μ]
              rw [neg_mul, mul_div_cancel₀ _ hw_sub_ne],
            show -(w - 1 / 2) = 1 - (w + 1 / 2) by ring,
            neg_smul, sub_neg_eq_add]
      _ = 1 + (w + 1 / 2) • (lam⁻¹ • a - 1) := by
          rw [← hv_val, smul_sub, sub_smul, one_smul]
          abel
  have hw_re : w.re = r * Real.cos θ := by
    dsimp only [w]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  have hhalf_re : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
  have hhalf_im : (1 / 2 : ℂ).im = 0 := by norm_num
  have hdiff_sq : ‖w + 1 / 2‖ ^ 2 - ‖w - 1 / 2‖ ^ 2 = 2 * r * Real.cos θ := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      hhalf_re, hhalf_im, add_zero, sub_zero]
    rw [hw_re]
    ring
  have hμ_ne_one : ‖μ‖ ≠ 1 := by
    intro h1
    dsimp only [μ] at h1
    rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hw_sub_ne)] at h1
    have hsq : ‖w + 1 / 2‖ ^ 2 - ‖w - 1 / 2‖ ^ 2 = 0 := by rw [h1, sub_self]
    rw [hdiff_sq] at hsq
    exact hcos ((mul_eq_zero.mp hsq).resolve_left (mul_ne_zero two_ne_zero hr_pos.ne'))
  obtain ⟨hunit_μ, hnorm_inv⟩ := isUnit_one_sub_smul_and_norm_inverse_le v hv_norm hμ_ne_one
  have hχ_eq : Ring.inverse (1 + (w + 1 / 2) • (lam⁻¹ • a - 1)) =
      (-(w - 1 / 2))⁻¹ • Ring.inverse (1 - μ • (v : B)) := by
    rw [hrel]
    obtain ⟨uw, huw⟩ := hunit_μ
    let uc : Bˣ := Units.map (algebraMap ℂ B).toMonoidHom
      (Units.mk0 (-(w - 1 / 2)) (neg_ne_zero.mpr hw_sub_ne))
    have hprod : (-(w - 1 / 2)) • (1 - μ • (v : B)) = ((uc * uw : Bˣ) : B) := by
      simp [uc, huw, Algebra.algebraMap_eq_smul_one]
    rw [hprod, Ring.inverse_unit, mul_inv_rev, Units.val_mul, ← huw, Ring.inverse_unit]
    have huc_inv : ((uc⁻¹ : Bˣ) : B) = algebraMap ℂ B ((-(w - 1 / 2))⁻¹) := by simp [uc]
    rw [huc_inv, Algebra.smul_def]
    exact (Algebra.commutes _ _).symm
  have hsub_ne : ‖w + 1 / 2‖ - ‖w - 1 / 2‖ ≠ 0 := by
    intro h0
    have hsq : ‖w + 1 / 2‖ ^ 2 - ‖w - 1 / 2‖ ^ 2 = 0 := by
      linear_combination (‖w + 1 / 2‖ + ‖w - 1 / 2‖) * h0
    rw [hdiff_sq] at hsq
    exact hcos ((mul_eq_zero.mp hsq).resolve_left (mul_ne_zero two_ne_zero hr_pos.ne'))
  have hμ_abs : |‖μ‖ - 1| = |‖w + 1 / 2‖ - ‖w - 1 / 2‖| / ‖w - 1 / 2‖ := by
    dsimp only [μ]
    rw [norm_div,
      show ‖w + 1 / 2‖ / ‖w - 1 / 2‖ - 1 = (‖w + 1 / 2‖ - ‖w - 1 / 2‖) / ‖w - 1 / 2‖ by
        rw [sub_div, div_self (norm_ne_zero_iff.mpr hw_sub_ne)],
      abs_div, abs_of_pos (norm_pos_iff.mpr hw_sub_ne)]
  have hsum_pos : 0 < ‖w + 1 / 2‖ + ‖w - 1 / 2‖ :=
    add_pos_of_nonneg_of_pos (norm_nonneg _) (norm_pos_iff.mpr hw_sub_ne)
  have hnorm_χ : ‖Ring.inverse (1 + (w + 1 / 2) • (lam⁻¹ • a - 1))‖ ≤
      M * (‖w + 1 / 2‖ + ‖w - 1 / 2‖) / |2 * r * Real.cos θ| := by
    rw [hχ_eq, norm_smul, norm_inv, norm_neg]
    calc ‖w - 1 / 2‖⁻¹ * ‖Ring.inverse (1 - μ • (v : B))‖
        ≤ ‖w - 1 / 2‖⁻¹ * (M / |‖μ‖ - 1|) := by gcongr
      _ = M / |‖w + 1 / 2‖ - ‖w - 1 / 2‖| := by
          rw [hμ_abs, div_div_eq_mul_div, mul_comm M, ← mul_div_assoc, ← mul_assoc,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_sub_ne), one_mul]
      _ = M * (‖w + 1 / 2‖ + ‖w - 1 / 2‖) / |2 * r * Real.cos θ| := by
          rw [← hdiff_sq,
            show ‖w + 1 / 2‖ ^ 2 - ‖w - 1 / 2‖ ^ 2 =
              (‖w + 1 / 2‖ - ‖w - 1 / 2‖) * (‖w + 1 / 2‖ + ‖w - 1 / 2‖) by ring,
            abs_mul, abs_of_pos hsum_pos, mul_div_mul_right _ _ hsum_pos.ne']
  have hP_norm : ‖Complex.exp (-Complex.I * θ) + Complex.exp (Complex.I * θ)‖ =
      2 * |Real.cos θ| := by
    have hP_eq : Complex.exp (-Complex.I * θ) + Complex.exp (Complex.I * θ) =
        (2 * Real.cos θ : ℝ) := by
      rw [show -Complex.I * θ = (-(θ : ℂ)) * Complex.I by ring,
        show Complex.I * θ = (θ : ℂ) * Complex.I by ring,
        Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      push_cast
      ring
    rw [hP_eq, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
  have hsum_le_3r : ‖w + 1 / 2‖ + ‖w - 1 / 2‖ ≤ 3 * r := by
    have h1 : ‖w + 1 / 2‖ ≤ r + 1 / 2 := by simpa [hw_norm] using norm_add_le w (1 / 2 : ℂ)
    have h2 : ‖w - 1 / 2‖ ≤ r + 1 / 2 := by simpa [hw_norm] using norm_sub_le w (1 / 2 : ℂ)
    linarith
  have hcos_abs_pos : 0 < |Real.cos θ| := abs_pos.mpr hcos
  calc ‖Complex.exp (-Complex.I * θ) + Complex.exp (Complex.I * θ)‖ *
        ‖Ring.inverse (1 + (w + 1 / 2) • (lam⁻¹ • a - 1))‖
      ≤ (2 * |Real.cos θ|) * (M * (‖w + 1 / 2‖ + ‖w - 1 / 2‖) / |2 * r * Real.cos θ|) := by
        rw [hP_norm]
        exact mul_le_mul_of_nonneg_left hnorm_χ (by positivity)
    _ ≤ (2 * |Real.cos θ|) * (M * (3 * r) / |2 * r * Real.cos θ|) := by gcongr
    _ = 3 * M := by
        rw [show |2 * r * Real.cos θ| = 2 * r * |Real.cos θ| by
          rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hr_pos]]
        have h1 : r ≠ 0 := hr_pos.ne'
        have h2 : |Real.cos θ| ≠ 0 := hcos_abs_pos.ne'
        field_simp

/-- **Gelfand's theorem**: if a two-sided power-bounded element `a` of a complex Banach algebra has
singleton spectrum `{lam}`, then `a = lam • 1`. -/
theorem eq_smul_one_of_isTwoSidedPowerBounded_of_spectrum_eq_singleton {B : Type*} [NormedRing B]
    [NormedAlgebra ℂ B] [CompleteSpace B] {a : B} (ha : IsTwoSidedPowerBounded a) {lam : ℂ}
    (hspec : spectrum ℂ a = {lam}) : a = lam • (1 : B) := by
  have hlam_mem : lam ∈ spectrum ℂ a := hspec ▸ Set.mem_singleton lam
  have hlam_norm : ‖lam‖ = 1 := norm_eq_one_of_mem_spectrum_of_isTwoSidedPowerBounded ha hlam_mem
  have hlam_ne : lam ≠ 0 := norm_ne_zero_iff.mp (hlam_norm ▸ one_ne_zero)
  let N : B := lam⁻¹ • a - 1
  have hunit_N : ∀ z : ℂ, IsUnit (1 + z • N) :=
    isUnit_one_add_smul_sub_one_of_spectrum_eq_singleton hlam_ne hspec
  let χ : ℂ → B := fun w ↦ Ring.inverse (1 + (w + 1 / 2) • N)
  have hχ_diff : Differentiable ℂ χ :=
    ((differentiable_id.add_const (1 / 2 : ℂ)).smul_const N |>.const_add 1).inverse
      (fun w ↦ hunit_N (w + 1 / 2))
  obtain ⟨M, hM_pos, hM⟩ := ha.exists_norm_zpow_le
  obtain ⟨u, hu, _⟩ := ha
  let P : ℝ → ℂ := fun θ ↦ Complex.exp (-Complex.I * θ) + Complex.exp (Complex.I * θ)
  have hbound_all : ∀ r : ℝ, 2 ≤ r → ∀ θ : ℝ,
      ‖∑ l ∈ Finset.Icc (-1 : ℤ) 1,
          (if l = -1 ∨ l = 1 then (1 : ℂ) else 0) * Complex.exp (Complex.I * l * θ)‖ *
        ‖χ (r * Complex.exp (Complex.I * θ))‖ ≤ 3 * M := by
    intro r hr θ
    have hP_sum : (∑ l ∈ Finset.Icc (-1 : ℤ) 1,
        (if l = -1 ∨ l = 1 then (1 : ℂ) else 0) * Complex.exp (Complex.I * l * θ)) = P θ := by
      have hIcc : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
      rw [hIcc]
      simp [P, add_comm]
    rw [hP_sum]
    by_cases hcos : Real.cos θ = 0
    · let t : ℕ → ℝ := fun n ↦ θ + ((n : ℝ) + 2)⁻¹
      have ht_lim : Tendsto t atTop (𝓝 θ) := by
        have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [t] using tendsto_const_nhds.add h0
      let g : ℝ → ℝ := fun s ↦ ‖P s‖ * ‖χ (r * Complex.exp (Complex.I * s))‖
      have hg_cont : Continuous g := by
        have hχ_cont : Continuous χ := hχ_diff.continuous
        fun_prop
      have hg_lim : Tendsto (fun n : ℕ ↦ g (t n)) atTop (𝓝 (g θ)) :=
        hg_cont.continuousAt.tendsto.comp ht_lim
      refine le_of_tendsto hg_lim (Eventually.of_forall fun n ↦ ?_)
      refine trigPoly_mul_norm_resolvent_le_of_cos_ne_zero hlam_norm hlam_ne u hu hM_pos.le
        (hM u hu) hr ?_
      have hδ_pos : 0 < ((n : ℝ) + 2)⁻¹ := by positivity
      have hδ_lt_pi : ((n : ℝ) + 2)⁻¹ < Real.pi := by
        have hhalf : ((n : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
          rw [inv_le_iff_one_le_mul₀ (by positivity)]
          linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
        linarith [Real.two_le_pi]
      have hsin_δ : Real.sin (((n : ℝ) + 2)⁻¹) > 0 := Real.sin_pos_of_pos_of_lt_pi hδ_pos hδ_lt_pi
      have hsin_θ : Real.sin θ ≠ 0 := by
        intro h0
        have hsq := Real.sin_sq_add_cos_sq θ
        rw [h0, hcos] at hsq
        norm_num at hsq
      dsimp only [t]
      rw [Real.cos_add, hcos, zero_mul, zero_sub, neg_ne_zero]
      exact mul_ne_zero hsin_θ hsin_δ.ne'
    · exact trigPoly_mul_norm_resolvent_le_of_cos_ne_zero hlam_norm hlam_ne u hu hM_pos.le
        (hM u hu) hr hcos
  have hconst := eq_const_of_trigPoly_mul_norm_le hχ_diff (k := (-1 : ℤ)) (m := 1)
    (by decide) (c := fun l ↦ if l = -1 ∨ l = 1 then (1 : ℂ) else 0) (by simp)
    (M := 3 * M) (r₀ := 2) (by positivity) two_pos hbound_all
  have h1 : χ (1 / 2) = χ (-1 / 2) := hconst (1 / 2) (-1 / 2)
  have hχ_neg : χ (-1 / 2) = 1 := by
    dsimp only [χ]
    norm_num
  have hχ_pos : χ (1 / 2) = Ring.inverse (1 + N) := by
    dsimp only [χ]
    norm_num
  rw [hχ_pos, hχ_neg] at h1
  have hu1 : IsUnit (1 + N) := by simpa using hunit_N 1
  have hN0 : N = 0 := by
    have hmul : (1 + N) * Ring.inverse (1 + N) = 1 + N := by rw [h1, mul_one]
    rw [Ring.mul_inverse_cancel _ hu1] at hmul
    exact add_eq_left.mp hmul.symm
  have hb1 : lam⁻¹ • a = 1 := sub_eq_zero.mp hN0
  calc a = lam • (lam⁻¹ • a) := by rw [smul_smul, mul_inv_cancel₀ hlam_ne, one_smul]
    _ = lam • (1 : B) := by rw [hb1]

end Gelfand

/-! ### Section 4: Conjugates of Surjective Isometries -/

section SurjectiveIsometry

open ContinuousLinearMap in
/-- Every conjugate `V * S * Ring.inverse V` of a surjective linear isometry `S : X →L[ℂ] X` by an
invertible bounded operator `V : X →L[ℂ] X` is two-sided power bounded. -/
theorem isTwoSidedPowerBounded_conj_isometry {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {T S V : X →L[ℂ] X} (hS_isom : Isometry S) (hS_surj : Function.Surjective S)
    (hV : IsUnit V) (hT : T = V * S * Ring.inverse V) : IsTwoSidedPowerBounded T := by
  let S_li : X →ₗᵢ[ℂ] X :=
    { toLinearMap := S.toLinearMap
      norm_map' := fun x ↦ by simpa [dist_zero_right] using hS_isom.dist_eq x 0 }
  let S_lie : X ≃ₗᵢ[ℂ] X := LinearIsometryEquiv.ofSurjective S_li hS_surj
  let toUnitHom : (X ≃ₗᵢ[ℂ] X) →* (X →L[ℂ] X)ˣ :=
    { toFun := fun e ↦ ⟨(e : X →L[ℂ] X), ((e⁻¹ : X ≃ₗᵢ[ℂ] X) : X →L[ℂ] X),
        by ext x; simp [LinearIsometryEquiv.inv_def],
        by ext x; simp [LinearIsometryEquiv.inv_def]⟩
      map_one' := Units.ext (by ext x; simp)
      map_mul' := fun e₁ e₂ ↦ Units.ext (by ext x; simp) }
  let uS : (X →L[ℂ] X)ˣ := toUnitHom S_lie
  have huS_val : (uS : X →L[ℂ] X) = S := by
    ext x
    change S_lie x = S x
    exact congrArg (fun f ↦ f x) (LinearIsometryEquiv.coe_ofSurjective S_li hS_surj)
  have hS_pb : IsTwoSidedPowerBounded S := by
    refine ⟨uS, huS_val, 1, Set.forall_mem_range.mpr fun n ↦ ?_⟩
    have hpow : uS ^ n = toUnitHom (S_lie ^ n) := (toUnitHom.map_zpow S_lie n).symm
    rw [hpow]
    exact opNorm_le_bound _ zero_le_one fun x ↦ by
      simp [toUnitHom]
  rw [hT]
  exact hS_pb.conj hV

end SurjectiveIsometry

end Papers.arxiv_2501_02769
