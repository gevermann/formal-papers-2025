module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Xu, Wenhai Lai, Kaiming Shen,
   "Intelligent Surface Assisted Radar Stealth Against Unauthorized ISAC", arXiv:2501.15536
   (v1), https://arxiv.org/abs/2501.15536v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2501_15536.CircleDiskGeometry
public import Papers.arxiv_2501_15536.SystemModel

/-!
# Reflected-Channel Parameterization and Feasible Region Equivalence

This module formalizes the reflected-channel scalar variable `ν = α₂ h₃ᵀ Θ ξI(ψ₂AoA)` and the
equivalence between phase-shift feasibility and membership in the annular-lune feasible region `V`
under standard Lean axioms.

## Main declarations

- `reflectedChannelVar`, `reflectedChannelVar_eq_sum`: scalar reflected-channel summary variable
  `ν` and its trigonometric sum expansion.
- `effectiveDirectChannel_eq_reflectedChannelVar`,
  `effectiveEchoChannel_eq_reflectedChannelVar`, `innerProductUtilityNu`,
  `innerProductUtility_eq_nu`: rewriting the downlink direct channel, radar echo channel, and
  inner-product sensing utility in terms of `ν`.
- `nuFeasibleSet`, `mem_nuFeasibleSet_iff`, `nuFeasibleSet_eq_annularLuneSet`,
  `nuFeasibleSet_eq_annularLuneSet_sigma`: annular-lune feasible region `V` for `ν` and its
  identification with `annularLuneSet`.
- `norm_reflectedChannelVar_le`, `reflectedChannelVar_mem_nuFeasibleSet`: necessity of `ν ∈ V`
  for every feasible phase-shift configuration across all `N`.
- `norm_reflectedChannelVar_of_one`, `nuFeasibleSet_one_counterexample`: exact circle constraint
  `‖ν‖ = α₂ α₃` and counterexample to disk sufficiency at `N = 1`.
- `synthesizePhaseShift`, `synthesizePhaseShift_unitModulus`,
  `reflectedChannelVar_synthesizePhaseShift`, `synthesizePhaseShift_isFeasible`,
  `mem_nuFeasibleSet_iff_exists_phaseShift`, `isMinOn_innerProductUtility_iff_nu`: explicit
  phase-shift synthesis from `ν ∈ V`, full feasible-region equivalence for `N ≥ 2` (and `N = 0`),
  and reduction of inner-product utility minimization from `θ` to `ν`.

## Source correspondence

Corresponds to the reflected-channel substitution and feasible-region lemma in Section IV-B of
`IS_edited.tex`:
- Reflected-channel substitution `ν`: `reflectedChannelVar`,
  `effectiveDirectChannel_eq_reflectedChannelVar`, `effectiveEchoChannel_eq_reflectedChannelVar`,
  and `innerProductUtility_eq_nu`.
- Feasible-region characterization and phase-shift synthesis: `nuFeasibleSet`,
  `reflectedChannelVar_mem_nuFeasibleSet`, `synthesizePhaseShift`,
  `mem_nuFeasibleSet_iff_exists_phaseShift`, and `isMinOn_innerProductUtility_iff_nu`.

## Formalization Notes

- For `N = 1` with `α₂ α₃ > 0`, unit-modulus phase shifts satisfy `‖ν‖ = α₂ α₃` rather than
  covering the full disk `‖ν‖ ≤ α₂ α₃` (`norm_reflectedChannelVar_of_one` and
  `nuFeasibleSet_one_counterexample`). The full disk characterization holds for `N ≥ 2` (and
  trivially `N = 0`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2501_15536

section ReflectedChannelVariable

/-- Scalar reflected-channel variable `ν = α₂ h₃ᵀ Θ ξI(ψ₂AoA)` summarizing the dependence of the
effective direct and radar echo channels on the IS phase shifts `θ`. -/
def reflectedChannelVar {M N : ℕ} (p : LoSChannelParams M N) (θ : Fin N → ℂ) : ℂ :=
  (p.α₂ : ℂ) * dotProduct p.h₃ (phaseShiftMatrix θ *ᵥ p.ξI p.ψ₂AoA)

/-- Definitional unfolding of `reflectedChannelVar`. -/
theorem reflectedChannelVar_def {M N : ℕ} (p : LoSChannelParams M N) (θ : Fin N → ℂ) :
    reflectedChannelVar p θ =
      (p.α₂ : ℂ) * dotProduct p.h₃ (phaseShiftMatrix θ *ᵥ p.ξI p.ψ₂AoA) :=
  rfl

/-- Explicit sum expansion `α₂ α₃ ξ₃ ∑ n, θ n * ξI(ψ₃AoD) n * ξI(ψ₂AoA) n` of
`reflectedChannelVar`. -/
theorem reflectedChannelVar_eq_sum {M N : ℕ} (p : LoSChannelParams M N) (θ : Fin N → ℂ) :
    reflectedChannelVar p θ =
      (p.α₂ : ℂ) * (p.α₃ : ℂ) * p.ξ₃ *
        ∑ n : Fin N, θ n * p.ξI p.ψ₃AoD n * p.ξI p.ψ₂AoA n := by
  rw [reflectedChannelVar_def]
  simp only [dotProduct, Matrix.mulVec, phaseShiftMatrix_apply]
  have hterm : ∀ n : Fin N,
      p.h₃ n * (∑ j : Fin N, (if n = j then θ n else 0) * p.ξI p.ψ₂AoA j) =
        (p.α₃ : ℂ) * p.ξ₃ * (θ n * p.ξI p.ψ₃AoD n * p.ξI p.ψ₂AoA n) := by
    intro n
    rw [Finset.sum_eq_single n]
    · simp only [↓reduceIte, LoSChannelParams.h₃_apply]
      ring
    · intro j _ hjn
      simp [Ne.symm hjn]
    · intro hn
      exact absurd (Finset.mem_univ n) hn
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- Rewriting the effective downlink direct channel `effectiveDirectChannel p.h₁ p.h₂ p.h₃ θ` as
`p.h₁ + p.ξ₂ * reflectedChannelVar p θ`. -/
theorem effectiveDirectChannel_eq_reflectedChannelVar {M N : ℕ} (p : LoSChannelParams M N)
    (θ : Fin N → ℂ) :
    effectiveDirectChannel p.h₁ p.h₂ p.h₃ θ = p.h₁ + p.ξ₂ * reflectedChannelVar p θ := by
  rw [reflectedChannelVar_def]
  exact p.effectiveDirectChannel_eq θ

/-- Rewriting the effective radar echo channel `effectiveEchoChannel p.h₄ p.H₅ p.h₃ θ m` as
`p.h₄ m + p.ξ₅ * p.ξR p.ψ₅AoA m * reflectedChannelVar p θ`. -/
theorem effectiveEchoChannel_eq_reflectedChannelVar {M N : ℕ} (p : LoSChannelParams M N)
    (θ : Fin N → ℂ) (m : Fin M) :
    effectiveEchoChannel p.h₄ p.H₅ p.h₃ θ m =
      p.h₄ m + p.ξ₅ * p.ξR p.ψ₅AoA m * reflectedChannelVar p θ := by
  rw [reflectedChannelVar_def]
  exact p.effectiveEchoChannel_eq θ m

/-- Inner-product sensing utility expressed directly as a function of the scalar reflected-channel
variable `ν`. -/
noncomputable def innerProductUtilityNu {M N : ℕ} (p : LoSChannelParams M N) (ν : ℂ) : ℝ :=
  ‖∑ m : Fin M, star (p.h₄ m + p.ξ₅ * p.ξR p.ψ₅AoA m * ν) * p.ξR p.ψ₄AoA m‖

/-- Definitional unfolding of `innerProductUtilityNu`. -/
theorem innerProductUtilityNu_def {M N : ℕ} (p : LoSChannelParams M N) (ν : ℂ) :
    innerProductUtilityNu p ν =
      ‖∑ m : Fin M, star (p.h₄ m + p.ξ₅ * p.ξR p.ψ₅AoA m * ν) * p.ξR p.ψ₄AoA m‖ :=
  rfl

/-- Equivalence between `innerProductUtility` in `θ` and `innerProductUtilityNu` evaluated at
`reflectedChannelVar p θ`. -/
theorem innerProductUtility_eq_nu {M N : ℕ} (p : LoSChannelParams M N) (θ : Fin N → ℂ) :
    innerProductUtility p.h₄ p.H₅ p.h₃ p.ξR p.ψ₄AoA θ =
      innerProductUtilityNu p (reflectedChannelVar p θ) := by
  rw [innerProductUtility_def, innerProductUtilityNu_def]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [effectiveEchoChannel_eq_reflectedChannelVar]

end ReflectedChannelVariable

section FeasibleRegionCharacterization

/-- Feasible set `V = {ν : ℂ | (P / σSq) * ‖h₁ + ξ₂ ν‖ ^ 2 ≥ η ∧ ‖ν‖ ≤ N α₂ α₃}` for the
scalar reflected-channel variable `ν`. -/
def nuFeasibleSet {M N : ℕ} (p : LoSChannelParams M N) (P σSq η : ℝ) : Set ℂ :=
  {ν : ℂ | (P / σSq) * ‖p.h₁ + p.ξ₂ * ν‖ ^ 2 ≥ η ∧ ‖ν‖ ≤ (N : ℝ) * p.α₂ * p.α₃}

/-- Membership characterization for `nuFeasibleSet`. -/
@[simp, grind =]
theorem mem_nuFeasibleSet_iff {M N : ℕ} (p : LoSChannelParams M N) (P σSq η : ℝ) (ν : ℂ) :
    ν ∈ nuFeasibleSet p P σSq η ↔
      (P / σSq) * ‖p.h₁ + p.ξ₂ * ν‖ ^ 2 ≥ η ∧ ‖ν‖ ≤ (N : ℝ) * p.α₂ * p.α₃ :=
  Iff.rfl

private lemma norm_h₁_add_xi₂_mul {M N : ℕ} {p : LoSChannelParams M N}
    (hp : IsRegularLoSParams p) (ν : ℂ) :
    ‖p.h₁ + p.ξ₂ * ν‖ = ‖ν - (-p.h₁ * star p.ξ₂)‖ := by
  have hunit : p.ξ₂ * star p.ξ₂ = 1 := mul_star_of_isUnitModulus hp.xi₂_unit
  have hfac : p.h₁ + p.ξ₂ * ν = p.ξ₂ * (ν - (-p.h₁ * star p.ξ₂)) := by
    calc
      p.h₁ + p.ξ₂ * ν = (p.ξ₂ * star p.ξ₂) * p.h₁ + p.ξ₂ * ν := by rw [hunit, one_mul]
      _ = p.ξ₂ * (ν - (-p.h₁ * star p.ξ₂)) := by ring
  rw [hfac, norm_mul, norm_eq_one_of_isUnitModulus hp.xi₂_unit, one_mul]

/-- Identification of `nuFeasibleSet p P σSq η` with the annular-lune set
`annularLuneSet (-p.h₁ * star p.ξ₂) (N * p.α₂ * p.α₃) (Real.sqrt (η * σSq / P))` under
regularity and positive `P`, `σSq`, and `η ≥ 0`. -/
theorem nuFeasibleSet_eq_annularLuneSet {M N : ℕ} {p : LoSChannelParams M N}
    (hp : IsRegularLoSParams p) {P σSq η : ℝ} (hP : 0 < P) (hσ : 0 < σSq) (hη : 0 ≤ η) :
    nuFeasibleSet p P σSq η =
      annularLuneSet (-p.h₁ * star p.ξ₂) ((N : ℝ) * p.α₂ * p.α₃)
        (Real.sqrt (η * σSq / P)) := by
  ext ν
  rw [mem_nuFeasibleSet_iff, mem_annularLuneSet_iff, norm_h₁_add_xi₂_mul hp ν]
  have hrad_nonneg : 0 ≤ η * σSq / P := by positivity
  have hsqrt_nonneg : 0 ≤ Real.sqrt (η * σSq / P) := Real.sqrt_nonneg _
  have hsnr :
      (P / σSq) * ‖ν - (-p.h₁ * star p.ξ₂)‖ ^ 2 ≥ η ↔
        Real.sqrt (η * σSq / P) ≤ ‖ν - (-p.h₁ * star p.ξ₂)‖ := by
    have h1 :
        (P / σSq) * ‖ν - (-p.h₁ * star p.ξ₂)‖ ^ 2 ≥ η ↔
          ‖ν - (-p.h₁ * star p.ξ₂)‖ ^ 2 ≥ η * σSq / P := by
      constructor <;> intro h
      · rw [ge_iff_le, div_le_iff₀ hP]
        calc
          η * σSq ≤ ((P / σSq) * ‖ν - (-p.h₁ * star p.ξ₂)‖ ^ 2) * σSq :=
            mul_le_mul_of_nonneg_right h hσ.le
          _ = ‖ν - (-p.h₁ * star p.ξ₂)‖ ^ 2 * P := by field_simp
      · rw [ge_iff_le] at h ⊢
        rw [div_le_iff₀ hP] at h
        calc
          η ≤ (‖ν - (-p.h₁ * star p.ξ₂)‖ ^ 2 * P) / σSq := (le_div_iff₀ hσ).2 h
          _ = (P / σSq) * ‖ν - (-p.h₁ * star p.ξ₂)‖ ^ 2 := by ring
    have hnorm_nn : 0 ≤ ‖ν - (-p.h₁ * star p.ξ₂)‖ := norm_nonneg _
    rw [h1, ge_iff_le, ← sq_le_sq₀ hsqrt_nonneg hnorm_nn, Real.sq_sqrt hrad_nonneg]
  rw [hsnr]
  exact and_comm

/-- Form of `nuFeasibleSet_eq_annularLuneSet` parameterized by noise standard deviation `σ > 0`
(`σSq = σ ^ 2`), matching the inner radius `σ * Real.sqrt (η / P)`. -/
theorem nuFeasibleSet_eq_annularLuneSet_sigma {M N : ℕ} {p : LoSChannelParams M N}
    (hp : IsRegularLoSParams p) {P σ η : ℝ} (hP : 0 < P) (hσ : 0 < σ) (hη : 0 ≤ η) :
    nuFeasibleSet p P (σ ^ 2) η =
      annularLuneSet (-p.h₁ * star p.ξ₂) ((N : ℝ) * p.α₂ * p.α₃)
        (σ * Real.sqrt (η / P)) := by
  rw [nuFeasibleSet_eq_annularLuneSet hp hP (sq_pos_of_pos hσ) hη]
  congr 1
  have h1 : η * σ ^ 2 / P = σ ^ 2 * (η / P) := by ring
  rw [h1, Real.sqrt_mul (sq_nonneg σ) (η / P), Real.sqrt_sq hσ.le]

/-- Necessity direction of the feasible-region bound: for any regular `LoSChannelParams` and any
unit-modulus phase shifts `θ`, `‖reflectedChannelVar p θ‖ ≤ N * p.α₂ * p.α₃`. -/
theorem norm_reflectedChannelVar_le {M N : ℕ} {p : LoSChannelParams M N}
    (hp : IsRegularLoSParams p) {θ : Fin N → ℂ} (hθ : ∀ n, IsUnitModulus (θ n)) :
    ‖reflectedChannelVar p θ‖ ≤ (N : ℝ) * p.α₂ * p.α₃ := by
  rw [reflectedChannelVar_eq_sum]
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_of_nonneg hp.alpha₂_nonneg,
    Complex.norm_of_nonneg hp.alpha₃_nonneg, norm_eq_one_of_isUnitModulus hp.xi₃_unit, mul_one]
  have hsum : ‖∑ n : Fin N, θ n * p.ξI p.ψ₃AoD n * p.ξI p.ψ₂AoA n‖ ≤ (N : ℝ) := by
    calc
      ‖∑ n : Fin N, θ n * p.ξI p.ψ₃AoD n * p.ξI p.ψ₂AoA n‖
          ≤ ∑ n : Fin N, ‖θ n * p.ξI p.ψ₃AoD n * p.ξI p.ψ₂AoA n‖ := norm_sum_le _ _
      _ = ∑ _n : Fin N, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [norm_mul, norm_mul, norm_eq_one_of_isUnitModulus (hθ n),
            norm_eq_one_of_isUnitModulus (hp.ξI_unit p.ψ₃AoD n),
            norm_eq_one_of_isUnitModulus (hp.ξI_unit p.ψ₂AoA n), mul_one, mul_one]
      _ = (N : ℝ) := by simp
  have hprod : 0 ≤ p.α₂ * p.α₃ := mul_nonneg hp.alpha₂_nonneg hp.alpha₃_nonneg
  calc
    p.α₂ * p.α₃ * ‖∑ n : Fin N, θ n * p.ξI p.ψ₃AoD n * p.ξI p.ψ₂AoA n‖
        ≤ p.α₂ * p.α₃ * (N : ℝ) := mul_le_mul_of_nonneg_left hsum hprod
    _ = (N : ℝ) * p.α₂ * p.α₃ := by ring

/-- Necessity of `reflectedChannelVar p θ ∈ nuFeasibleSet p P σSq η` for every feasible phase
shift `θ`. -/
theorem reflectedChannelVar_mem_nuFeasibleSet {M N : ℕ} {p : LoSChannelParams M N}
    (hp : IsRegularLoSParams p) {P σSq η : ℝ} {θ : Fin N → ℂ}
    (hθ : IsFeasiblePhaseShift P σSq η p.h₁ p.h₂ p.h₃ θ) :
    reflectedChannelVar p θ ∈ nuFeasibleSet p P σSq η := by
  rw [isFeasiblePhaseShift_iff, commSNR_def, effectiveDirectChannel_eq_reflectedChannelVar] at hθ
  exact ⟨hθ.2, norm_reflectedChannelVar_le hp hθ.1⟩

/-- Exact circle constraint at `N = 1`: when the IS has a single unit-modulus element,
`‖reflectedChannelVar p θ‖` is necessarily equal to `p.α₂ * p.α₃`. -/
theorem norm_reflectedChannelVar_of_one {M : ℕ} {p : LoSChannelParams M 1}
    (hp : IsRegularLoSParams p) {θ : Fin 1 → ℂ} (hθ : ∀ n, IsUnitModulus (θ n)) :
    ‖reflectedChannelVar p θ‖ = p.α₂ * p.α₃ := by
  rw [reflectedChannelVar_eq_sum]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
    Complex.norm_of_nonneg hp.alpha₂_nonneg, Complex.norm_of_nonneg hp.alpha₃_nonneg,
    norm_eq_one_of_isUnitModulus hp.xi₃_unit, norm_eq_one_of_isUnitModulus (hθ 0),
    norm_eq_one_of_isUnitModulus (hp.ξI_unit p.ψ₃AoD 0),
    norm_eq_one_of_isUnitModulus (hp.ξI_unit p.ψ₂AoA 0)]
  ring

/-- Counterexample at `N = 1` showing that `0` belongs to `nuFeasibleSet p 1 1 1` for a regular
1-element system with unit path losses, yet no unit-modulus `θ : Fin 1 → ℂ` realizes `ν = 0`. -/
theorem nuFeasibleSet_one_counterexample :
    let p : LoSChannelParams 1 1 :=
      { α₁ := 2, α₂ := 1, α₃ := 1, ξ₁ := 1, ξ₂ := 1, ξ₃ := 1, ξ₄ := 1, ξ₅ := 1,
        ψ₂AoA := 0, ψ₃AoD := 0, ψ₄AoA := 0, ψ₅AoA := 0,
        ξI := fun _ _ ↦ 1, ξR := fun _ _ ↦ 1 }
    IsRegularLoSParams p ∧ (0 : ℂ) ∈ nuFeasibleSet p 1 1 1 ∧
      ¬ ∃ θ : Fin 1 → ℂ,
        IsFeasiblePhaseShift 1 1 1 p.h₁ p.h₂ p.h₃ θ ∧ reflectedChannelVar p θ = 0 := by
  intro p
  have hp : IsRegularLoSParams p :=
    { alpha₁_nonneg := by norm_num
      alpha₂_nonneg := by norm_num
      alpha₃_nonneg := by norm_num
      xi₁_unit := isUnitModulus_one
      xi₂_unit := isUnitModulus_one
      xi₃_unit := isUnitModulus_one
      xi₄_unit := isUnitModulus_one
      xi₅_unit := isUnitModulus_one
      ξI_unit := fun _ _ ↦ isUnitModulus_one
      ξR_unit := fun _ _ ↦ isUnitModulus_one }
  refine ⟨hp, ?_, ?_⟩
  · rw [mem_nuFeasibleSet_iff, LoSChannelParams.h₁_def]
    norm_num [p]
  · rintro ⟨θ, hθ, hν⟩
    have hnorm := norm_reflectedChannelVar_of_one hp hθ.1
    rw [hν, norm_zero] at hnorm
    norm_num [p] at hnorm

end FeasibleRegionCharacterization

section PhaseShiftSynthesis

/-- Closed-form synthesis of an `N`-element IS phase-shift vector `θ` realizing a target
reflected-channel value `ν : ℂ`. -/
noncomputable def synthesizePhaseShift {M N : ℕ} (p : LoSChannelParams M N) (ν : ℂ) :
    Fin N → ℂ :=
  if h0 : N = 0 then
    fun i ↦ Fin.elim0 (h0 ▸ i)
  else if _h1 : N = 1 then
    let u : ℂ := if p.α₂ * p.α₃ = 0 then 1 else ν / ((p.α₂ : ℂ) * (p.α₃ : ℂ) * p.ξ₃)
    fun i ↦ u * star (p.ξI p.ψ₃AoD i) * star (p.ξI p.ψ₂AoA i)
  else
    let u : ℂ := if p.α₂ * p.α₃ = 0 then 0 else ν / ((p.α₂ : ℂ) * (p.α₃ : ℂ) * p.ξ₃)
    fun i ↦ unitSummands N u i * star (p.ξI p.ψ₃AoD i) * star (p.ξI p.ψ₂AoA i)

private lemma norm_target_div_le {M N : ℕ} {p : LoSChannelParams M N}
    (hp : IsRegularLoSParams p) {ν : ℂ} (hν : ‖ν‖ ≤ (N : ℝ) * p.α₂ * p.α₃) :
    ‖if p.α₂ * p.α₃ = 0 then (0 : ℂ) else ν / ((p.α₂ : ℂ) * (p.α₃ : ℂ) * p.ξ₃)‖ ≤ (N : ℝ) := by
  split_ifs with hα
  · simp
  · have hα_pos : 0 < p.α₂ * p.α₃ :=
      lt_of_le_of_ne (mul_nonneg hp.alpha₂_nonneg hp.alpha₃_nonneg) (Ne.symm hα)
    have hdenom_norm : ‖(p.α₂ : ℂ) * (p.α₃ : ℂ) * p.ξ₃‖ = p.α₂ * p.α₃ := by
      rw [norm_mul, norm_mul, Complex.norm_of_nonneg hp.alpha₂_nonneg,
        Complex.norm_of_nonneg hp.alpha₃_nonneg, norm_eq_one_of_isUnitModulus hp.xi₃_unit, mul_one]
    rw [norm_div, hdenom_norm]
    exact (div_le_iff₀ hα_pos).2 (by simpa [mul_assoc] using hν)

private lemma reflectedChannelVar_of_unitSummands {M N : ℕ} {p : LoSChannelParams M N}
    (hp : IsRegularLoSParams p) (ψ : Fin N → ℂ) (u ν : ℂ) (hsum : ∑ n : Fin N, ψ n = u)
    (hu : (p.α₂ : ℂ) * (p.α₃ : ℂ) * p.ξ₃ * u = ν) :
    reflectedChannelVar p
        (fun n ↦ ψ n * star (p.ξI p.ψ₃AoD n) * star (p.ξI p.ψ₂AoA n)) = ν := by
  rw [reflectedChannelVar_eq_sum]
  have hterm : ∀ n : Fin N,
      (ψ n * star (p.ξI p.ψ₃AoD n) * star (p.ξI p.ψ₂AoA n)) *
          p.ξI p.ψ₃AoD n * p.ξI p.ψ₂AoA n = ψ n := by
    intro n
    have h3 : star (p.ξI p.ψ₃AoD n) * p.ξI p.ψ₃AoD n = 1 :=
      star_mul_of_isUnitModulus (hp.ξI_unit p.ψ₃AoD n)
    have h2 : star (p.ξI p.ψ₂AoA n) * p.ξI p.ψ₂AoA n = 1 :=
      star_mul_of_isUnitModulus (hp.ξI_unit p.ψ₂AoA n)
    calc
      (ψ n * star (p.ξI p.ψ₃AoD n) * star (p.ξI p.ψ₂AoA n)) *
          p.ξI p.ψ₃AoD n * p.ξI p.ψ₂AoA n
          = ψ n * (star (p.ξI p.ψ₃AoD n) * p.ξI p.ψ₃AoD n) *
              (star (p.ξI p.ψ₂AoA n) * p.ξI p.ψ₂AoA n) := by ring
      _ = ψ n := by rw [h3, h2, mul_one, mul_one]
  simp_rw [hterm, hsum]
  exact hu

private lemma scale_mul_target_div_eq {M N : ℕ} {p : LoSChannelParams M N}
    (hp : IsRegularLoSParams p) {ν : ℂ} (hν : ‖ν‖ ≤ (N : ℝ) * p.α₂ * p.α₃) :
    (p.α₂ : ℂ) * (p.α₃ : ℂ) * p.ξ₃ *
        (if p.α₂ * p.α₃ = 0 then (0 : ℂ) else ν / ((p.α₂ : ℂ) * (p.α₃ : ℂ) * p.ξ₃)) = ν := by
  split_ifs with hα
  · have hν0 : ‖ν‖ ≤ 0 := by
      calc
        ‖ν‖ ≤ (N : ℝ) * p.α₂ * p.α₃ := hν
        _ = (N : ℝ) * (p.α₂ * p.α₃) := by ring
        _ = 0 := by rw [hα, mul_zero]
    have hν_eq : ν = 0 := norm_eq_zero.mp (le_antisymm hν0 (norm_nonneg ν))
    have hαc : (p.α₂ : ℂ) * (p.α₃ : ℂ) = 0 := by exact_mod_cast hα
    rw [hαc, zero_mul, zero_mul, hν_eq]
  · have hα_pos : 0 < p.α₂ * p.α₃ :=
      lt_of_le_of_ne (mul_nonneg hp.alpha₂_nonneg hp.alpha₃_nonneg) (Ne.symm hα)
    have hdenom_ne : (p.α₂ : ℂ) * (p.α₃ : ℂ) * p.ξ₃ ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_mul, norm_mul, Complex.norm_of_nonneg hp.alpha₂_nonneg,
        Complex.norm_of_nonneg hp.alpha₃_nonneg, norm_eq_one_of_isUnitModulus hp.xi₃_unit, mul_one]
      exact hα_pos.ne'
    exact mul_div_cancel₀ ν hdenom_ne

/-- Every entry of `synthesizePhaseShift p ν` has unit modulus when `2 ≤ N` and
`‖ν‖ ≤ N * p.α₂ * p.α₃`. -/
theorem synthesizePhaseShift_unitModulus {M N : ℕ} {p : LoSChannelParams M N}
    (hN : 2 ≤ N) (hp : IsRegularLoSParams p) {ν : ℂ} (hν : ‖ν‖ ≤ (N : ℝ) * p.α₂ * p.α₃)
    (n : Fin N) :
    IsUnitModulus (synthesizePhaseShift p ν n) := by
  have h0 : N ≠ 0 := by omega
  have h1 : N ≠ 1 := by omega
  simp only [synthesizePhaseShift, h0, ↓reduceDIte, h1]
  refine isUnitModulus_mul (isUnitModulus_mul ?_ ?_) ?_
  · rw [isUnitModulus_iff]
    exact unitSummands_norm hN (norm_target_div_le hp hν) n
  · exact isUnitModulus_star (hp.ξI_unit p.ψ₃AoD n)
  · exact isUnitModulus_star (hp.ξI_unit p.ψ₂AoA n)

/-- Applying `reflectedChannelVar p` to `synthesizePhaseShift p ν` recovers `ν` when `2 ≤ N` and
`‖ν‖ ≤ N * p.α₂ * p.α₃`. -/
theorem reflectedChannelVar_synthesizePhaseShift {M N : ℕ} {p : LoSChannelParams M N}
    (hN : 2 ≤ N) (hp : IsRegularLoSParams p) {ν : ℂ} (hν : ‖ν‖ ≤ (N : ℝ) * p.α₂ * p.α₃) :
    reflectedChannelVar p (synthesizePhaseShift p ν) = ν := by
  have h0 : N ≠ 0 := by omega
  have h1 : N ≠ 1 := by omega
  simp only [synthesizePhaseShift, h0, ↓reduceDIte, h1]
  set u : ℂ := if p.α₂ * p.α₃ = 0 then 0 else ν / ((p.α₂ : ℂ) * (p.α₃ : ℂ) * p.ξ₃)
  exact reflectedChannelVar_of_unitSummands hp (unitSummands N u) u ν
    (unitSummands_sum hN (norm_target_div_le hp hν)) (scale_mul_target_div_eq hp hν)

/-- Feasibility of `synthesizePhaseShift p ν` whenever `2 ≤ N` and
`ν ∈ nuFeasibleSet p P σSq η`. -/
theorem synthesizePhaseShift_isFeasible {M N : ℕ} {p : LoSChannelParams M N}
    (hN : 2 ≤ N) (hp : IsRegularLoSParams p) {P σSq η : ℝ} {ν : ℂ}
    (hν : ν ∈ nuFeasibleSet p P σSq η) :
    IsFeasiblePhaseShift P σSq η p.h₁ p.h₂ p.h₃ (synthesizePhaseShift p ν) := by
  rw [mem_nuFeasibleSet_iff] at hν
  rw [isFeasiblePhaseShift_iff]
  refine ⟨synthesizePhaseShift_unitModulus hN hp hν.2, ?_⟩
  rw [commSNR_def, effectiveDirectChannel_eq_reflectedChannelVar,
    reflectedChannelVar_synthesizePhaseShift hN hp hν.2]
  exact hν.1

/-- Zero-element special case (`N = 0`): `synthesizePhaseShift p ν` is vacuously unit-modulus
and realizes `ν` whenever `ν ∈ nuFeasibleSet p P σSq η`. -/
theorem synthesizePhaseShift_isFeasible_zero {M : ℕ} {p : LoSChannelParams M 0}
    {P σSq η : ℝ} {ν : ℂ} (hν : ν ∈ nuFeasibleSet p P σSq η) :
    IsFeasiblePhaseShift P σSq η p.h₁ p.h₂ p.h₃ (synthesizePhaseShift p ν) ∧
      reflectedChannelVar p (synthesizePhaseShift p ν) = ν := by
  rw [mem_nuFeasibleSet_iff] at hν
  have hν0 : ν = 0 := by
    have hle : ‖ν‖ ≤ 0 := by simpa using hν.2
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg ν))
  have hrec : reflectedChannelVar p (synthesizePhaseShift p ν) = ν := by
    rw [reflectedChannelVar_eq_sum, hν0]
    simp
  refine ⟨⟨fun i ↦ Fin.elim0 i, ?_⟩, hrec⟩
  rw [commSNR_def, effectiveDirectChannel_eq_reflectedChannelVar, hrec]
  exact hν.1

/-- Single-element special case (`N = 1`): when `(P / σSq) * ‖p.h₁ + p.ξ₂ * ν‖ ^ 2 ≥ η` and
`‖ν‖ = p.α₂ * p.α₃`, `synthesizePhaseShift p ν` is feasible and realizes `ν`. -/
theorem synthesizePhaseShift_isFeasible_one {M : ℕ} {p : LoSChannelParams M 1}
    (hp : IsRegularLoSParams p) {P σSq η : ℝ} {ν : ℂ}
    (hsnr : (P / σSq) * ‖p.h₁ + p.ξ₂ * ν‖ ^ 2 ≥ η) (hν : ‖ν‖ = p.α₂ * p.α₃) :
    IsFeasiblePhaseShift P σSq η p.h₁ p.h₂ p.h₃ (synthesizePhaseShift p ν) ∧
      reflectedChannelVar p (synthesizePhaseShift p ν) = ν := by
  have hrec : reflectedChannelVar p (synthesizePhaseShift p ν) = ν := by
    simp only [synthesizePhaseShift, one_ne_zero, ↓reduceDIte]
    rw [reflectedChannelVar_eq_sum]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have h3 : star (p.ξI p.ψ₃AoD 0) * p.ξI p.ψ₃AoD 0 = 1 :=
      star_mul_of_isUnitModulus (hp.ξI_unit p.ψ₃AoD 0)
    have h2 : star (p.ξI p.ψ₂AoA 0) * p.ξI p.ψ₂AoA 0 = 1 :=
      star_mul_of_isUnitModulus (hp.ξI_unit p.ψ₂AoA 0)
    split_ifs with hα
    · have hν0 : ν = 0 := norm_eq_zero.mp (hν.trans hα)
      have hαc : (p.α₂ : ℂ) * (p.α₃ : ℂ) = 0 := by exact_mod_cast hα
      simp [hαc, hν0]
    · have hα_pos : 0 < p.α₂ * p.α₃ :=
        lt_of_le_of_ne (mul_nonneg hp.alpha₂_nonneg hp.alpha₃_nonneg) (Ne.symm hα)
      have hdenom_ne : (p.α₂ : ℂ) * (p.α₃ : ℂ) * p.ξ₃ ≠ 0 := by
        rw [← norm_ne_zero_iff, norm_mul, norm_mul, Complex.norm_of_nonneg hp.alpha₂_nonneg,
          Complex.norm_of_nonneg hp.alpha₃_nonneg,
          norm_eq_one_of_isUnitModulus hp.xi₃_unit, mul_one]
        exact hα_pos.ne'
      calc
        (p.α₂ : ℂ) * (p.α₃ : ℂ) * p.ξ₃ *
            ((ν / ((p.α₂ : ℂ) * (p.α₃ : ℂ) * p.ξ₃) *
              star (p.ξI p.ψ₃AoD 0) * star (p.ξI p.ψ₂AoA 0)) *
              p.ξI p.ψ₃AoD 0 * p.ξI p.ψ₂AoA 0)
            = ((p.α₂ : ℂ) * (p.α₃ : ℂ) * p.ξ₃ * (ν / ((p.α₂ : ℂ) * (p.α₃ : ℂ) * p.ξ₃))) *
                (star (p.ξI p.ψ₃AoD 0) * p.ξI p.ψ₃AoD 0) *
                (star (p.ξI p.ψ₂AoA 0) * p.ξI p.ψ₂AoA 0) := by ring
        _ = ν := by rw [mul_div_cancel₀ _ hdenom_ne, h3, h2, mul_one, mul_one]
  refine ⟨⟨fun n ↦ ?_, ?_⟩, hrec⟩
  · simp only [synthesizePhaseShift, one_ne_zero, ↓reduceDIte]
    refine isUnitModulus_mul (isUnitModulus_mul ?_ ?_) ?_
    · split_ifs with hα
      · exact isUnitModulus_one
      · have hα_pos : 0 < p.α₂ * p.α₃ :=
          lt_of_le_of_ne (mul_nonneg hp.alpha₂_nonneg hp.alpha₃_nonneg) (Ne.symm hα)
        rw [isUnitModulus_iff, norm_div, norm_mul, norm_mul,
          Complex.norm_of_nonneg hp.alpha₂_nonneg, Complex.norm_of_nonneg hp.alpha₃_nonneg,
          norm_eq_one_of_isUnitModulus hp.xi₃_unit, mul_one, hν, div_self hα_pos.ne']
    · exact isUnitModulus_star (hp.ξI_unit p.ψ₃AoD n)
    · exact isUnitModulus_star (hp.ξI_unit p.ψ₂AoA n)
  · rw [commSNR_def, effectiveDirectChannel_eq_reflectedChannelVar, hrec]
    exact hsnr

/-- Full feasible-region characterization for `N ≥ 2`: `ν` belongs to `nuFeasibleSet p P σSq η` if
and only if `ν = reflectedChannelVar p θ` for some feasible phase shift `θ`. -/
theorem mem_nuFeasibleSet_iff_exists_phaseShift {M N : ℕ} (hN : 2 ≤ N)
    {p : LoSChannelParams M N} (hp : IsRegularLoSParams p) (P σSq η : ℝ) (ν : ℂ) :
    ν ∈ nuFeasibleSet p P σSq η ↔
      ∃ θ : Fin N → ℂ,
        IsFeasiblePhaseShift P σSq η p.h₁ p.h₂ p.h₃ θ ∧ reflectedChannelVar p θ = ν := by
  constructor
  · intro hν
    exact ⟨synthesizePhaseShift p ν, synthesizePhaseShift_isFeasible hN hp hν,
      reflectedChannelVar_synthesizePhaseShift hN hp (mem_nuFeasibleSet_iff p P σSq η ν |>.mp hν).2⟩
  · rintro ⟨θ, hθ, rfl⟩
    exact reflectedChannelVar_mem_nuFeasibleSet hp hθ

/-- Equivalence between global minimization of `innerProductUtility` over all feasible phase shifts
`θ` and global minimization of `innerProductUtilityNu p` over `nuFeasibleSet p P σSq η` for
`N ≥ 2`. -/
theorem isMinOn_innerProductUtility_iff_nu {M N : ℕ} (hN : 2 ≤ N)
    {p : LoSChannelParams M N} (hp : IsRegularLoSParams p) {P σSq η : ℝ}
    {θOpt : Fin N → ℂ} (_hθOpt : IsFeasiblePhaseShift P σSq η p.h₁ p.h₂ p.h₃ θOpt) :
    IsMinOn (innerProductUtility p.h₄ p.H₅ p.h₃ p.ξR p.ψ₄AoA)
        {θ | IsFeasiblePhaseShift P σSq η p.h₁ p.h₂ p.h₃ θ} θOpt ↔
      IsMinOn (innerProductUtilityNu p) (nuFeasibleSet p P σSq η)
        (reflectedChannelVar p θOpt) := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_ofPred_eq]
  constructor
  · intro hmin ν hν
    obtain ⟨θ, hθ, rfl⟩ := (mem_nuFeasibleSet_iff_exists_phaseShift hN hp P σSq η ν).mp hν
    rw [← innerProductUtility_eq_nu p θOpt, ← innerProductUtility_eq_nu p θ]
    exact hmin θ hθ
  · intro hmin θ hθ
    rw [innerProductUtility_eq_nu p θOpt, innerProductUtility_eq_nu p θ]
    exact hmin (reflectedChannelVar p θ) (reflectedChannelVar_mem_nuFeasibleSet hp hθ)

end PhaseShiftSynthesis

end Papers.arxiv_2501_15536
