module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Tucek, Miloslav Capek, Lukas Jelinek,
   "Density-Based Topology Optimization for Characteristic Modes Manipulation",
   arXiv:2502.03985v1, https://arxiv.org/abs/2502.03985v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2502_03985/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Modal Observables, Resonance Objectives, and Stored-Energy Q-Factor

This module formalizes the characteristic-mode observables, single-mode resonance tuning
objectives, stored energy matrix, modal radiation Q-factor, electrically small antenna Q-factor
normalization, and the Hellmann–Feynman angular-frequency derivative identity for characteristic
eigenvalues in `arXiv:2502.03985v1` (*Density-Based Topology Optimization for Characteristic
Modes Manipulation* by Jonas Tucek, Miloslav Capek, and Lukas Jelinek).

## Main declarations

* `Papers.arxiv_2502_03985.characteristicAngle`: characteristic angle `α = π - arctan(λ)` mapping
  capacitive (`λ < 0`), resonant (`λ = 0`), and inductive (`λ > 0`) modes onto `(π / 2, 3π / 2)`.
* `Papers.arxiv_2502_03985.modalSignificance`: modal significance `|t| = 1 / (1 + λ ^ 2)`
  measuring mode excitability in `(0, 1]`, together with `hasDerivAt_characteristicAngle` and
  `cos_characteristicAngle_sq`.
* `Papers.arxiv_2502_03985.resonanceObjective`: loss-penalized single-mode resonance objective
  `λ ^ 2 + ν * δ ^ 2` (`|λ| ^ 2 + ν * |δ| ^ 2`), nonnegativity, zero-locus characterizations for
  `0 < ν` and `ν = 0`, and exact partial derivatives.
* `Papers.arxiv_2502_03985.storedEnergyMatrix`: stored energy matrix `X₀'(ω) = ω ∂X₀/∂ω`
  preserving matrix symmetry.
* `Papers.arxiv_2502_03985.modalQFactor` and `Papers.arxiv_2502_03985.realModalQFactor`:
  complex and real modal radiation Q-factors `(Iᴴ X₀' I) / (2 Iᴴ R₀ I)`, nonzero complex
  scalar/phase invariance, real-imaginary quadratic decomposition, unit-radiated-power
  simplification, and exact Fréchet and parameter derivatives feeding the `(2N + 2) × (2N + 2)`
  adjoint right-hand side.
* `Papers.arxiv_2502_03985.normalizedSmallAntennaQ`: electrically small antenna scaling
  `(ka) ^ 3 * Q`.
* `Papers.arxiv_2502_03985.half_omega_mul_deriv_lam_eq_realModalQFactor_sub` and
  `Papers.arxiv_2502_03985.realModalQFactor_eq_half_omega_mul_deriv_lam_of_resonant`: exact
  Hellmann–Feynman frequency-derivative formula `(ω / 2) ∂λ/∂ω` away from and at modal resonance.

## Source correspondence

* Characteristic angle in `\label{sec:Influence}` (`main.tex`, lines 612–617):
  `characteristicAngle`, `pi_div_two_lt_characteristicAngle`,
  `characteristicAngle_lt_three_pi_div_two`, `characteristicAngle_eq_pi_iff`,
  `pi_lt_characteristicAngle_iff`, `characteristicAngle_lt_pi_iff`,
  `strictAnti_characteristicAngle`, `surjOn_characteristicAngle`.
* Single-mode resonance objective `\label{eq:MakeModeResonant1}` (`main.tex`, lines 689–703):
  `resonanceObjective`, `resonanceObjective_eq_abs_sq`, `resonanceObjective_nonneg`,
  `resonanceObjective_eq_zero_iff_of_pos`, `resonanceObjective_zero_param_eq_zero_iff`,
  `hasDerivAt_resonanceObjective_lam`, `hasDerivAt_resonanceObjective_loss`.
* Modal Q-factor `\label{eq:modalQ}` and stored energy matrix `\label{eq:stored matrix}`
  (`main.tex`, lines 822–844): `storedEnergyMatrix`, `isSymm_storedEnergyMatrix`,
  `storedEnergyMatrix_eq_smul_of_hasDerivAt`, `modalQFactor`, `realModalQFactor`,
  `modalQFactor_smul`, `re_star_dotProduct_map_ofReal_mulVec`,
  `star_dotProduct_map_ofReal_mulVec_of_isSymm`, `modalQFactor_of_unit_power`,
  `hasFDerivAt_unitPowerModalQ_re`, `hasFDerivAt_unitPowerModalQ_im`,
  `half_omega_mul_deriv_lam_eq_realModalQFactor_sub`,
  `realModalQFactor_eq_half_omega_mul_deriv_lam_of_resonant`.
* Modal significance `\label{eq:modal_significance}` and small-antenna normalization in
  `\label{tab:Qfactor}` (`main.tex`, lines 858–887): `modalSignificance`,
  `modalSignificance_pos`, `modalSignificance_le_one`, `modalSignificance_eq_one_iff`,
  `strictAntiOn_modalSignificance_Ici`, `tendsto_modalSignificance_atTop_zero`,
  `hasDerivAt_characteristicAngle`, `cos_characteristicAngle_sq`, `normalizedSmallAntennaQ`,
  `strictMono_normalizedSmallAntennaQ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_03985

open Filter Matrix
open scoped Topology

/-! ### Characteristic angle and modal significance -/

/-- The characteristic angle `α = π - arctan(λ)` associated with a real characteristic number `λ`,
taking values in `(π / 2, 3 * π / 2)` with resonance `λ = 0` mapped to `π`. -/
noncomputable def characteristicAngle (lam : ℝ) : ℝ :=
  Real.pi - Real.arctan lam

/-- Explicit formula for `characteristicAngle`. -/
theorem characteristicAngle_def (lam : ℝ) :
    characteristicAngle lam = Real.pi - Real.arctan lam := by
  rfl

/-- At modal resonance (`λ = 0`), the characteristic angle equals `π`. -/
@[simp, grind =]
theorem characteristicAngle_zero : characteristicAngle 0 = Real.pi := by
  simp [characteristicAngle_def]

/-- Negating the characteristic number reflects the characteristic angle across `π`. -/
theorem characteristicAngle_neg (lam : ℝ) :
    characteristicAngle (-lam) = 2 * Real.pi - characteristicAngle lam := by
  rw [characteristicAngle_def, characteristicAngle_def, Real.arctan_neg]
  ring

/-- Every characteristic angle is strictly greater than `π / 2`. -/
theorem pi_div_two_lt_characteristicAngle (lam : ℝ) :
    Real.pi / 2 < characteristicAngle lam := by
  rw [characteristicAngle_def]
  linarith [Real.arctan_lt_pi_div_two lam]

/-- Every characteristic angle is strictly less than `3 * π / 2`. -/
theorem characteristicAngle_lt_three_pi_div_two (lam : ℝ) :
    characteristicAngle lam < 3 * Real.pi / 2 := by
  rw [characteristicAngle_def]
  linarith [Real.neg_pi_div_two_lt_arctan lam]

/-- The characteristic angle always lies in the open interval `(π / 2, 3 * π / 2)`. -/
theorem characteristicAngle_mem_Ioo (lam : ℝ) :
    characteristicAngle lam ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2) :=
  ⟨pi_div_two_lt_characteristicAngle lam, characteristicAngle_lt_three_pi_div_two lam⟩

/-- The characteristic angle equals `π` if and only if the mode is resonant (`λ = 0`). -/
@[simp, grind =]
theorem characteristicAngle_eq_pi_iff {lam : ℝ} :
    characteristicAngle lam = Real.pi ↔ lam = 0 := by
  rw [characteristicAngle_def, sub_eq_self, Real.arctan_eq_zero_iff]

/-- The characteristic angle exceeds `π` if and only if the mode is capacitive (`λ < 0`). -/
@[simp, grind =]
theorem pi_lt_characteristicAngle_iff {lam : ℝ} :
    Real.pi < characteristicAngle lam ↔ lam < 0 := by
  rw [characteristicAngle_def, lt_sub_iff_add_lt, add_lt_iff_neg_left, Real.arctan_lt_zero]

/-- The characteristic angle is below `π` if and only if the mode is inductive (`0 < λ`). -/
@[simp, grind =]
theorem characteristicAngle_lt_pi_iff {lam : ℝ} :
    characteristicAngle lam < Real.pi ↔ 0 < lam := by
  rw [characteristicAngle_def, sub_lt_self_iff, Real.arctan_pos]

/-- `characteristicAngle` is strictly antitone over `ℝ`. -/
theorem strictAnti_characteristicAngle : StrictAnti characteristicAngle :=
  fun _ _ h ↦ sub_lt_sub_left (Real.arctan_strictMono h) Real.pi

/-- `characteristicAngle` maps `ℝ` surjectively onto `(π / 2, 3 * π / 2)`. -/
theorem surjOn_characteristicAngle :
    Set.SurjOn characteristicAngle Set.univ (Set.Ioo (Real.pi / 2) (3 * Real.pi / 2)) := by
  intro α hα
  refine ⟨Real.tan (Real.pi - α), Set.mem_univ _, ?_⟩
  rw [characteristicAngle_def, Real.arctan_tan]
  · ring
  · linarith [hα.2]
  · linarith [hα.1]

/-- The range of `characteristicAngle` is `(π / 2, 3 * π / 2)`. -/
theorem range_characteristicAngle :
    Set.range characteristicAngle = Set.Ioo (Real.pi / 2) (3 * Real.pi / 2) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨lam, rfl⟩
    exact characteristicAngle_mem_Ioo lam
  · simpa [Set.SurjOn] using surjOn_characteristicAngle

/-- The modal significance `|t| = 1 / (1 + λ ^ 2)` of a characteristic mode with real
characteristic number `λ`, quantifying mode excitability on `(0, 1]`. -/
noncomputable def modalSignificance (lam : ℝ) : ℝ :=
  1 / (1 + lam ^ 2)

/-- Explicit formula for `modalSignificance`. -/
theorem modalSignificance_def (lam : ℝ) :
    modalSignificance lam = 1 / (1 + lam ^ 2) := by
  rfl

/-- At modal resonance (`λ = 0`), the modal significance attains its maximum value `1`. -/
@[simp, grind =]
theorem modalSignificance_zero : modalSignificance 0 = 1 := by
  simp [modalSignificance_def]

/-- Modal significance is an even function of the characteristic number `λ`. -/
@[simp, grind =]
theorem modalSignificance_neg (lam : ℝ) :
    modalSignificance (-lam) = modalSignificance lam := by
  simp [modalSignificance_def]

/-- Modal significance is strictly positive for every real characteristic number `λ`. -/
theorem modalSignificance_pos (lam : ℝ) : 0 < modalSignificance lam := by
  rw [modalSignificance_def]
  positivity

/-- Modal significance never exceeds `1`. -/
theorem modalSignificance_le_one (lam : ℝ) : modalSignificance lam ≤ 1 := by
  rw [modalSignificance_def]
  exact div_le_one_of_le₀ (by nlinarith [sq_nonneg lam]) (by positivity)

/-- Modal significance equals `1` if and only if the mode is resonant (`λ = 0`). -/
@[simp, grind =]
theorem modalSignificance_eq_one_iff {lam : ℝ} :
    modalSignificance lam = 1 ↔ lam = 0 := by
  have hpos : (1 : ℝ) + lam ^ 2 ≠ 0 := by positivity
  rw [modalSignificance_def, div_eq_iff hpos, one_mul, eq_comm, add_eq_left, sq_eq_zero_iff]

/-- Modal significance is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_modalSignificance_Ici :
    StrictAntiOn modalSignificance (Set.Ici 0) := by
  intro x hx y _ hxy
  have hx0 : 0 ≤ x := hx
  rw [modalSignificance_def, modalSignificance_def]
  refine one_div_lt_one_div_of_lt (by positivity) ?_
  nlinarith [sq_nonneg x, sq_nonneg y]

/-- Modal significance tends to `0` as `λ → +∞`. -/
theorem tendsto_modalSignificance_atTop_zero :
    Tendsto modalSignificance atTop (𝓝 0) := by
  have hsq : Tendsto (fun lam : ℝ ↦ 1 + lam ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop (by norm_num))
  change Tendsto (fun lam : ℝ ↦ 1 / (1 + lam ^ 2)) atTop (𝓝 0)
  exact tendsto_const_nhds.div_atTop hsq

/-- The derivative of `characteristicAngle` at `λ` equals `-modalSignificance λ`. -/
theorem hasDerivAt_characteristicAngle (lam : ℝ) :
    HasDerivAt characteristicAngle (-modalSignificance lam) lam := by
  change HasDerivAt (fun x : ℝ ↦ Real.pi - Real.arctan x) (-modalSignificance lam) lam
  rw [modalSignificance_def]
  exact ((hasDerivAt_const lam Real.pi).fun_sub (Real.hasDerivAt_arctan lam)).congr_deriv (by ring)

/-- `characteristicAngle` is smooth (real-analytic) of class `C^⊤` on `ℝ`. -/
theorem contDiff_characteristicAngle : ContDiff ℝ ⊤ characteristicAngle := by
  change ContDiff ℝ ⊤ (fun lam : ℝ ↦ Real.pi - Real.arctan lam)
  exact contDiff_const.sub Real.contDiff_arctan

/-- The squared cosine of the characteristic angle equals the modal significance. -/
theorem cos_characteristicAngle_sq (lam : ℝ) :
    Real.cos (characteristicAngle lam) ^ 2 = modalSignificance lam := by
  rw [characteristicAngle_def, Real.cos_pi_sub, neg_sq, Real.cos_sq_arctan, modalSignificance_def]

/-! ### Single-mode resonance objective -/

/-- The single-mode resonance objective `λ ^ 2 + ν * δ ^ 2` combining squared reactive
characteristic number `λ ^ 2` and `ν`-weighted squared modal dissipation `δ ^ 2`. -/
noncomputable def resonanceObjective (ν lam δ : ℝ) : ℝ :=
  lam ^ 2 + ν * δ ^ 2

/-- Explicit formula for `resonanceObjective`. -/
theorem resonanceObjective_def (ν lam δ : ℝ) :
    resonanceObjective ν lam δ = lam ^ 2 + ν * δ ^ 2 := by
  rfl

/-- Equivalence between `resonanceObjective ν lam δ` and `|lam| ^ 2 + ν * |δ| ^ 2`. -/
theorem resonanceObjective_eq_abs_sq (ν lam δ : ℝ) :
    resonanceObjective ν lam δ = |lam| ^ 2 + ν * |δ| ^ 2 := by
  simp [resonanceObjective_def]

/-- With zero loss weight (`ν = 0`), the resonance objective reduces to `λ ^ 2`. -/
@[simp, grind =]
theorem resonanceObjective_zero_param (lam δ : ℝ) :
    resonanceObjective 0 lam δ = lam ^ 2 := by
  simp [resonanceObjective_def]

/-- At zero modal dissipation (`δ = 0`), the resonance objective reduces to `λ ^ 2`. -/
@[simp, grind =]
theorem resonanceObjective_zero_loss (ν lam : ℝ) :
    resonanceObjective ν lam 0 = lam ^ 2 := by
  simp [resonanceObjective_def]

/-- At lossless resonance (`λ = 0` and `δ = 0`), the resonance objective vanishes. -/
@[grind =]
theorem resonanceObjective_zero_zero (ν : ℝ) :
    resonanceObjective ν 0 0 = 0 := by
  simp

/-- For nonnegative loss weight `0 ≤ ν`, the resonance objective is nonnegative everywhere. -/
theorem resonanceObjective_nonneg {ν : ℝ} (hν : 0 ≤ ν) (lam δ : ℝ) :
    0 ≤ resonanceObjective ν lam δ := by
  rw [resonanceObjective_def]
  positivity

/-- For strictly positive loss weight `0 < ν`, the resonance objective vanishes if and only if
both `λ = 0` and `δ = 0`. -/
theorem resonanceObjective_eq_zero_iff_of_pos {ν lam δ : ℝ} (hν : 0 < ν) :
    resonanceObjective ν lam δ = 0 ↔ lam = 0 ∧ δ = 0 := by
  rw [resonanceObjective_def]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hlam : lam ^ 2 = 0 := by nlinarith [sq_nonneg lam, sq_nonneg δ]
    have hδ : δ ^ 2 = 0 := by nlinarith [sq_nonneg lam, sq_nonneg δ]
    exact ⟨sq_eq_zero_iff.mp hlam, sq_eq_zero_iff.mp hδ⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- With zero loss weight (`ν = 0`), the resonance objective vanishes if and only if `λ = 0`,
independent of the dissipation factor `δ`. -/
theorem resonanceObjective_zero_param_eq_zero_iff (lam δ : ℝ) :
    resonanceObjective 0 lam δ = 0 ↔ lam = 0 := by
  rw [resonanceObjective_zero_param, sq_eq_zero_iff]

/-- Exact partial derivative of `resonanceObjective` with respect to `λ`. -/
theorem hasDerivAt_resonanceObjective_lam (ν lam δ : ℝ) :
    HasDerivAt (fun l ↦ resonanceObjective ν l δ) (2 * lam) lam := by
  change HasDerivAt (fun l : ℝ ↦ l ^ 2 + ν * δ ^ 2) (2 * lam) lam
  have hsq : HasDerivAt (fun l : ℝ ↦ l ^ 2) (2 * lam) lam := by
    have hm : HasDerivAt (fun l : ℝ ↦ l * l) (2 * lam) lam :=
      ((hasDerivAt_id' lam).fun_mul (hasDerivAt_id' lam)).congr_deriv (by ring)
    simpa only [sq] using hm
  exact hsq.add_const (ν * δ ^ 2)

/-- Exact partial derivative of `resonanceObjective` with respect to `δ`. -/
theorem hasDerivAt_resonanceObjective_loss (ν lam δ : ℝ) :
    HasDerivAt (fun d ↦ resonanceObjective ν lam d) (2 * ν * δ) δ := by
  change HasDerivAt (fun d : ℝ ↦ lam ^ 2 + ν * d ^ 2) (2 * ν * δ) δ
  have hsq : HasDerivAt (fun d : ℝ ↦ ν * d ^ 2) (2 * ν * δ) δ := by
    have hd : HasDerivAt (fun d : ℝ ↦ d ^ 2) (2 * δ) δ := by
      have hm : HasDerivAt (fun d : ℝ ↦ d * d) (2 * δ) δ :=
        ((hasDerivAt_id' δ).fun_mul (hasDerivAt_id' δ)).congr_deriv (by ring)
      simpa only [sq] using hm
    exact (hd.const_mul ν).congr_deriv (by ring)
  exact ((hasDerivAt_const δ (lam ^ 2)).fun_add hsq).congr_deriv (by ring)

/-! ### Stored energy matrix, modal Q-factor, and Hellmann–Feynman frequency derivative -/

/-- The stored energy matrix `X₀'(ω) = ω ∂X₀/∂ω` obtained by entrywise angular-frequency
differentiation of the reactance matrix `X₀` scaled by `ω`. -/
noncomputable def storedEnergyMatrix {n : Type*} (X₀ : ℝ → Matrix n n ℝ) (ω : ℝ) :
    Matrix n n ℝ :=
  ω • Matrix.of (fun i j ↦ deriv (fun w ↦ X₀ w i j) ω)

/-- Explicit formula for `storedEnergyMatrix`. -/
theorem storedEnergyMatrix_def {n : Type*} (X₀ : ℝ → Matrix n n ℝ) (ω : ℝ) :
    storedEnergyMatrix X₀ ω = ω • Matrix.of (fun i j ↦ deriv (fun w ↦ X₀ w i j) ω) := by
  rfl

/-- Matrix entry evaluation for `storedEnergyMatrix`. -/
@[simp, grind =]
theorem storedEnergyMatrix_apply {n : Type*} (X₀ : ℝ → Matrix n n ℝ) (ω : ℝ) (i j : n) :
    storedEnergyMatrix X₀ ω i j = ω * deriv (fun w ↦ X₀ w i j) ω := by
  rfl

/-- If `X₀ w` is symmetric for every angular frequency `w`, then `storedEnergyMatrix X₀ ω` is
symmetric. -/
theorem isSymm_storedEnergyMatrix {n : Type*} {X₀ : ℝ → Matrix n n ℝ}
    (hX₀ : ∀ w, (X₀ w).IsSymm) (ω : ℝ) :
    (storedEnergyMatrix X₀ ω).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  have hfun : (fun w ↦ X₀ w j i) = (fun w ↦ X₀ w i j) :=
    funext fun w ↦ (hX₀ w).apply i j
  simp [storedEnergyMatrix_apply, hfun]

/-- When `X₀` has entrywise derivative `dX₀` at `ω`, `storedEnergyMatrix X₀ ω` equals `ω • dX₀`. -/
theorem storedEnergyMatrix_eq_smul_of_hasDerivAt {n : Type*}
    {X₀ : ℝ → Matrix n n ℝ} {dX₀ : Matrix n n ℝ} {ω : ℝ}
    (hX₀ : ∀ i j, HasDerivAt (fun w ↦ X₀ w i j) (dX₀ i j) ω) :
    storedEnergyMatrix X₀ ω = ω • dX₀ := by
  ext i j
  simp [(hX₀ i j).deriv]

/-- The modal radiation Q-factor `Re(Iᴴ X₀' I) / (2 Re(Iᴴ R₀ I))` of a complex modal current `I`
with respect to radiation resistance matrix `R₀` and stored energy matrix `X₀'`. -/
noncomputable def modalQFactor {n : Type*} [Fintype n]
    (R₀ X₀' : Matrix n n ℝ) (I : n → ℂ) : ℝ :=
  (star I ⬝ᵥ (X₀'.map Complex.ofReal *ᵥ I)).re /
    (2 * (star I ⬝ᵥ (R₀.map Complex.ofReal *ᵥ I)).re)

/-- Explicit formula for `modalQFactor`. -/
theorem modalQFactor_def {n : Type*} [Fintype n]
    (R₀ X₀' : Matrix n n ℝ) (I : n → ℂ) :
    modalQFactor R₀ X₀' I =
      (star I ⬝ᵥ (X₀'.map Complex.ofReal *ᵥ I)).re /
        (2 * (star I ⬝ᵥ (R₀.map Complex.ofReal *ᵥ I)).re) := by
  rfl

/-- The real modal radiation Q-factor `(Iᵀ X₀' I) / (2 Iᵀ R₀ I)` of a real characteristic
current `I`. -/
noncomputable def realModalQFactor {n : Type*} [Fintype n]
    (R₀ X₀' : Matrix n n ℝ) (I : n → ℝ) : ℝ :=
  (I ⬝ᵥ (X₀' *ᵥ I)) / (2 * (I ⬝ᵥ (R₀ *ᵥ I)))

/-- Explicit formula for `realModalQFactor`. -/
theorem realModalQFactor_def {n : Type*} [Fintype n]
    (R₀ X₀' : Matrix n n ℝ) (I : n → ℝ) :
    realModalQFactor R₀ X₀' I = (I ⬝ᵥ (X₀' *ᵥ I)) / (2 * (I ⬝ᵥ (R₀ *ᵥ I))) := by
  rfl

/-- Real-part decomposition of a Hermitian quadratic form `Iᴴ A I` with real matrix `A` into the
sum of real quadratic forms on the real and imaginary parts of `I`. -/
theorem re_star_dotProduct_map_ofReal_mulVec {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (I : n → ℂ) :
    (star I ⬝ᵥ (A.map Complex.ofReal *ᵥ I)).re =
      (fun i ↦ (I i).re) ⬝ᵥ (A *ᵥ fun i ↦ (I i).re) +
        (fun i ↦ (I i).im) ⬝ᵥ (A *ᵥ fun i ↦ (I i).im) := by
  simp_rw [dotProduct, mulVec_apply_eq_sum, map_apply, Pi.star_apply, Complex.star_def,
    Finset.mul_sum]
  rw [Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- When `A` is a real symmetric matrix, the Hermitian form `Iᴴ A I` has zero imaginary part. -/
theorem im_star_dotProduct_map_ofReal_mulVec_of_isSymm {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (I : n → ℂ) :
    (star I ⬝ᵥ (A.map Complex.ofReal *ᵥ I)).im = 0 := by
  have hdiff :
      (star I ⬝ᵥ (A.map Complex.ofReal *ᵥ I)).im =
        (fun i ↦ (I i).re) ⬝ᵥ (A *ᵥ fun i ↦ (I i).im) -
          (fun i ↦ (I i).im) ⬝ᵥ (A *ᵥ fun i ↦ (I i).re) := by
    simp_rw [dotProduct, mulVec_apply_eq_sum, map_apply, Pi.star_apply, Complex.star_def,
      Finset.mul_sum]
    rw [Complex.im_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.im_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hdiff, hA.dotProduct_mulVec_comm, sub_self]

/-- When `A` is a real symmetric matrix, the complex Hermitian form `Iᴴ A I` equals the real
scalar `(I_Reᵀ A I_Re + I_Imᵀ A I_Im)` coerced to `ℂ`. -/
theorem star_dotProduct_map_ofReal_mulVec_of_isSymm {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (I : n → ℂ) :
    star I ⬝ᵥ (A.map Complex.ofReal *ᵥ I) =
      (((fun i ↦ (I i).re) ⬝ᵥ (A *ᵥ fun i ↦ (I i).re) +
        (fun i ↦ (I i).im) ⬝ᵥ (A *ᵥ fun i ↦ (I i).im) : ℝ) : ℂ) := by
  apply Complex.ext
  · simpa using re_star_dotProduct_map_ofReal_mulVec A I
  · simpa using im_star_dotProduct_map_ofReal_mulVec_of_isSymm hA I

/-- On purely real current vectors `I : n → ℝ`, `modalQFactor` agrees with `realModalQFactor`. -/
@[simp]
theorem modalQFactor_ofReal {n : Type*} [Fintype n]
    (R₀ X₀' : Matrix n n ℝ) (I : n → ℝ) :
    modalQFactor R₀ X₀' (fun i ↦ (I i : ℂ)) = realModalQFactor R₀ X₀' I := by
  rw [modalQFactor_def, realModalQFactor_def,
    re_star_dotProduct_map_ofReal_mulVec, re_star_dotProduct_map_ofReal_mulVec]
  simp

/-- Composition form of `modalQFactor_ofReal` for `Complex.ofReal ∘ I`. -/
@[simp, grind =]
theorem modalQFactor_comp_ofReal {n : Type*} [Fintype n]
    (R₀ X₀' : Matrix n n ℝ) (I : n → ℝ) :
    modalQFactor R₀ X₀' (Complex.ofReal ∘ I) = realModalQFactor R₀ X₀' I :=
  modalQFactor_ofReal R₀ X₀' I

/-- `modalQFactor` is invariant under nonzero complex scaling and phase rotation `c • I`. -/
theorem modalQFactor_smul {n : Type*} [Fintype n]
    (R₀ X₀' : Matrix n n ℝ) (I : n → ℂ) {c : ℂ} (hc : c ≠ 0) :
    modalQFactor R₀ X₀' (c • I) = modalQFactor R₀ X₀' I := by
  have hscale : ∀ A : Matrix n n ℝ,
      (star (c • I) ⬝ᵥ (A.map Complex.ofReal *ᵥ (c • I))).re =
        Complex.normSq c * (star I ⬝ᵥ (A.map Complex.ofReal *ᵥ I)).re := by
    intro A
    have hmul :
        star (c • I) ⬝ᵥ (A.map Complex.ofReal *ᵥ (c • I)) =
          (Complex.normSq c : ℂ) * (star I ⬝ᵥ (A.map Complex.ofReal *ᵥ I)) := by
      rw [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        ← mul_assoc]
      congr 1
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    rw [hmul, Complex.re_ofReal_mul]
  have hns : Complex.normSq c ≠ 0 := mt Complex.normSq_eq_zero.mp hc
  rw [modalQFactor_def, modalQFactor_def, hscale X₀', hscale R₀,
    show 2 * (Complex.normSq c * (star I ⬝ᵥ (R₀.map Complex.ofReal *ᵥ I)).re) =
      Complex.normSq c * (2 * (star I ⬝ᵥ (R₀.map Complex.ofReal *ᵥ I)).re) by ring,
    mul_div_mul_left _ _ hns]

/-- `realModalQFactor` is invariant under nonzero real scaling `c • I`. -/
theorem realModalQFactor_smul {n : Type*} [Fintype n]
    (R₀ X₀' : Matrix n n ℝ) (I : n → ℝ) {c : ℝ} (hc : c ≠ 0) :
    realModalQFactor R₀ X₀' (c • I) = realModalQFactor R₀ X₀' I := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  rw [realModalQFactor_def, realModalQFactor_def, mulVec_smul, mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  rw [show c * (c * (I ⬝ᵥ (X₀' *ᵥ I))) = c ^ 2 * (I ⬝ᵥ (X₀' *ᵥ I)) by ring,
    show 2 * (c * (c * (I ⬝ᵥ (R₀ *ᵥ I)))) = c ^ 2 * (2 * (I ⬝ᵥ (R₀ *ᵥ I))) by ring,
    mul_div_mul_left _ _ hc2]

/-- Under unit radiated power `Re(Iᴴ R₀ I) = 1`, `modalQFactor` reduces to half the sum of the
stored-energy quadratic forms on the real and imaginary parts of `I`. -/
theorem modalQFactor_of_unit_power {n : Type*} [Fintype n]
    {R₀ : Matrix n n ℝ} (X₀' : Matrix n n ℝ) {I : n → ℂ}
    (hP : (star I ⬝ᵥ (R₀.map Complex.ofReal *ᵥ I)).re = 1) :
    modalQFactor R₀ X₀' I =
      ((fun i ↦ (I i).re) ⬝ᵥ (X₀' *ᵥ fun i ↦ (I i).re) +
        (fun i ↦ (I i).im) ⬝ᵥ (X₀' *ᵥ fun i ↦ (I i).im)) / 2 := by
  rw [modalQFactor_def, hP, mul_one, re_star_dotProduct_map_ofReal_mulVec]

private lemma hasFDerivAt_half_symm_quadForm {n : Type*} [Fintype n]
    {X₀' : Matrix n n ℝ} (hX₀' : X₀'.IsSymm) (x₀ : n → ℝ) :
    HasFDerivAt (fun x : n → ℝ ↦ (x ⬝ᵥ (X₀' *ᵥ x)) / 2)
      (∑ i : n, (X₀' *ᵥ x₀) i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i) x₀ := by
  let p : n → (n → ℝ) →L[ℝ] ℝ := fun i ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i
  have hsum :
      HasFDerivAt (fun x : n → ℝ ↦ ∑ i : n, x i * ∑ j : n, X₀' i j * x j)
        (∑ i : n, (x₀ i • ∑ j : n, X₀' i j • p j + (∑ j : n, X₀' i j * x₀ j) • p i)) x₀ := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hinner : HasFDerivAt (fun x : n → ℝ ↦ ∑ j : n, X₀' i j * x j)
        (∑ j : n, X₀' i j • p j) x₀ :=
      HasFDerivAt.fun_sum fun j _ ↦ ((p j).hasFDerivAt.const_mul (X₀' i j))
    have hprod := (p i).hasFDerivAt.fun_mul hinner
    refine hprod.congr_fderiv ?_
    ext v
    simp [add_apply, smul_apply, p, mul_comm]
  have hquad :
      HasFDerivAt (fun x : n → ℝ ↦ x ⬝ᵥ (X₀' *ᵥ x))
        ((2 : ℝ) • ∑ i : n, (X₀' *ᵥ x₀) i • p i) x₀ := by
    have hfun : (fun x : n → ℝ ↦ x ⬝ᵥ (X₀' *ᵥ x)) =
        fun x : n → ℝ ↦ ∑ i : n, x i * ∑ j : n, X₀' i j * x j := by
      ext x
      simp [dotProduct, mulVec_apply_eq_sum]
    rw [hfun]
    refine hsum.congr_fderiv ?_
    ext v
    simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply, p, smul_eq_mul]
    rw [Finset.sum_add_distrib]
    have hleft :
        (∑ i : n, x₀ i * ∑ j : n, X₀' i j * v j) = x₀ ⬝ᵥ (X₀' *ᵥ v) := by
      simp [dotProduct, mulVec_apply_eq_sum]
    have hright :
        (∑ i : n, (∑ j : n, X₀' i j * x₀ j) * v i) = (X₀' *ᵥ x₀) ⬝ᵥ v := by
      simp [dotProduct, mulVec_apply_eq_sum]
    have hcomm : x₀ ⬝ᵥ (X₀' *ᵥ v) = (X₀' *ᵥ x₀) ⬝ᵥ v := by
      rw [hX₀'.dotProduct_mulVec_comm, dotProduct_comm]
    rw [hleft, hright, hcomm]
    simp only [dotProduct, mulVec_apply_eq_sum]
    ring
  have hdiv :
      (fun x : n → ℝ ↦ (x ⬝ᵥ (X₀' *ᵥ x)) / 2) =
        fun x : n → ℝ ↦ (2⁻¹ : ℝ) * (x ⬝ᵥ (X₀' *ᵥ x)) := by
    ext x
    ring
  rw [hdiv]
  refine (hquad.const_mul (2⁻¹ : ℝ)).congr_fderiv ?_
  ext v
  simp [p]

/-- For symmetric `X₀'`, the Fréchet derivative of the unit-power modal Q-factor expression
`x ↦ (xᵀ X₀' x + IImᵀ X₀' IIm) / 2` with respect to `IRe` is the linear functional
`v ↦ (X₀' IRe)ᵀ v`. -/
theorem hasFDerivAt_unitPowerModalQ_re {n : Type*} [Fintype n]
    {X₀' : Matrix n n ℝ} (hX₀' : X₀'.IsSymm) (IRe IIm : n → ℝ) :
    HasFDerivAt (fun x : n → ℝ ↦ (x ⬝ᵥ (X₀' *ᵥ x) + IIm ⬝ᵥ (X₀' *ᵥ IIm)) / 2)
      (∑ i : n, (X₀' *ᵥ IRe) i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i) IRe := by
  have hdecomp :
      (fun x : n → ℝ ↦ (x ⬝ᵥ (X₀' *ᵥ x) + IIm ⬝ᵥ (X₀' *ᵥ IIm)) / 2) =
        fun x : n → ℝ ↦ (x ⬝ᵥ (X₀' *ᵥ x)) / 2 + (IIm ⬝ᵥ (X₀' *ᵥ IIm)) / 2 := by
    ext x
    ring
  rw [hdecomp]
  exact (hasFDerivAt_half_symm_quadForm hX₀' IRe).add_const ((IIm ⬝ᵥ (X₀' *ᵥ IIm)) / 2)

/-- For symmetric `X₀'`, the Fréchet derivative of the unit-power modal Q-factor expression
`y ↦ (IReᵀ X₀' IRe + yᵀ X₀' y) / 2` with respect to `IIm` is the linear functional
`v ↦ (X₀' IIm)ᵀ v`. -/
theorem hasFDerivAt_unitPowerModalQ_im {n : Type*} [Fintype n]
    {X₀' : Matrix n n ℝ} (hX₀' : X₀'.IsSymm) (IRe IIm : n → ℝ) :
    HasFDerivAt (fun y : n → ℝ ↦ (IRe ⬝ᵥ (X₀' *ᵥ IRe) + y ⬝ᵥ (X₀' *ᵥ y)) / 2)
      (∑ i : n, (X₀' *ᵥ IIm) i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i) IIm := by
  have hdecomp :
      (fun y : n → ℝ ↦ (IRe ⬝ᵥ (X₀' *ᵥ IRe) + y ⬝ᵥ (X₀' *ᵥ y)) / 2) =
        fun y : n → ℝ ↦ (IRe ⬝ᵥ (X₀' *ᵥ IRe)) / 2 + (y ⬝ᵥ (X₀' *ᵥ y)) / 2 := by
    ext y
    ring
  rw [hdecomp]
  exact ((hasFDerivAt_const ((IRe ⬝ᵥ (X₀' *ᵥ IRe)) / 2) IIm).fun_add
    (hasFDerivAt_half_symm_quadForm hX₀' IIm)).congr_fderiv (by simp)

/-- Evaluation of the Fréchet derivative of `(xᵀ X₀' x + IImᵀ X₀' IIm) / 2` at `IRe` on direction
`v` yields `(X₀' *ᵥ IRe) ⬝ᵥ v`. -/
theorem fderiv_unitPowerModalQ_re_apply {n : Type*} [Fintype n]
    {X₀' : Matrix n n ℝ} (hX₀' : X₀'.IsSymm) (IRe IIm v : n → ℝ) :
    fderiv ℝ (fun x : n → ℝ ↦ (x ⬝ᵥ (X₀' *ᵥ x) + IIm ⬝ᵥ (X₀' *ᵥ IIm)) / 2) IRe v =
      (X₀' *ᵥ IRe) ⬝ᵥ v := by
  rw [(hasFDerivAt_unitPowerModalQ_re hX₀' IRe IIm).fderiv]
  simp [dotProduct]

/-- Evaluation of the Fréchet derivative of `(IReᵀ X₀' IRe + yᵀ X₀' y) / 2` at `IIm` on direction
`v` yields `(X₀' *ᵥ IIm) ⬝ᵥ v`. -/
theorem fderiv_unitPowerModalQ_im_apply {n : Type*} [Fintype n]
    {X₀' : Matrix n n ℝ} (hX₀' : X₀'.IsSymm) (IRe IIm v : n → ℝ) :
    fderiv ℝ (fun y : n → ℝ ↦ (IRe ⬝ᵥ (X₀' *ᵥ IRe) + y ⬝ᵥ (X₀' *ᵥ y)) / 2) IIm v =
      (X₀' *ᵥ IIm) ⬝ᵥ v := by
  rw [(hasFDerivAt_unitPowerModalQ_im hX₀' IRe IIm).fderiv]
  simp [dotProduct]

/-! ### Electrically small antenna Q-factor normalization -/

/-- The electrically-small-antenna normalized modal Q-factor `(ka) ^ 3 * Q` at electrical size
`ka`. -/
noncomputable def normalizedSmallAntennaQ (ka Q : ℝ) : ℝ :=
  ka ^ 3 * Q

/-- Explicit formula for `normalizedSmallAntennaQ`. -/
theorem normalizedSmallAntennaQ_def (ka Q : ℝ) :
    normalizedSmallAntennaQ ka Q = ka ^ 3 * Q := by
  rfl

/-- At zero electrical size `ka = 0`, `normalizedSmallAntennaQ` vanishes. -/
@[simp, grind =]
theorem normalizedSmallAntennaQ_zero_left (Q : ℝ) :
    normalizedSmallAntennaQ 0 Q = 0 := by
  simp [normalizedSmallAntennaQ_def]

/-- At zero Q-factor `Q = 0`, `normalizedSmallAntennaQ` vanishes. -/
@[simp, grind =]
theorem normalizedSmallAntennaQ_zero_right (ka : ℝ) :
    normalizedSmallAntennaQ ka 0 = 0 := by
  simp [normalizedSmallAntennaQ_def]

/-- For strictly positive electrical size `0 < ka`, `normalizedSmallAntennaQ ka` is strictly
increasing in `Q`. -/
theorem strictMono_normalizedSmallAntennaQ {ka : ℝ} (hka : 0 < ka) :
    StrictMono (normalizedSmallAntennaQ ka) := by
  intro Q₁ Q₂ hQ
  rw [normalizedSmallAntennaQ_def, normalizedSmallAntennaQ_def]
  exact mul_lt_mul_of_pos_left hQ (pow_pos hka 3)

/-- Strict order equivalence for `normalizedSmallAntennaQ ka` when `0 < ka`. -/
theorem normalizedSmallAntennaQ_lt_iff {ka Q₁ Q₂ : ℝ} (hka : 0 < ka) :
    normalizedSmallAntennaQ ka Q₁ < normalizedSmallAntennaQ ka Q₂ ↔ Q₁ < Q₂ :=
  (strictMono_normalizedSmallAntennaQ hka).lt_iff_lt

/-- Non-strict order equivalence for `normalizedSmallAntennaQ ka` when `0 < ka`. -/
theorem normalizedSmallAntennaQ_le_iff {ka Q₁ Q₂ : ℝ} (hka : 0 < ka) :
    normalizedSmallAntennaQ ka Q₁ ≤ normalizedSmallAntennaQ ka Q₂ ↔ Q₁ ≤ Q₂ :=
  (strictMono_normalizedSmallAntennaQ hka).le_iff_le

/-! ### Hellmann–Feynman frequency-derivative theorem for modal Q-factor -/

private lemma hasDerivAt_quadForm_matrix {n : Type*} [Fintype n]
    {A : ℝ → Matrix n n ℝ} {I : ℝ → n → ℝ}
    {dA : Matrix n n ℝ} {dI : n → ℝ} {ω : ℝ}
    (hAsymm : (A ω).IsSymm)
    (hA : ∀ i j, HasDerivAt (fun w ↦ A w i j) (dA i j) ω)
    (hI : ∀ i, HasDerivAt (fun w ↦ I w i) (dI i) ω) :
    HasDerivAt (fun w ↦ I w ⬝ᵥ (A w *ᵥ I w))
      (2 * (dI ⬝ᵥ (A ω *ᵥ I ω)) + I ω ⬝ᵥ (dA *ᵥ I ω)) ω := by
  have hsum :
      HasDerivAt (fun w ↦ ∑ i : n, I w i * ∑ j : n, A w i j * I w j)
        (∑ i : n, (dI i * (∑ j : n, A ω i j * I ω j) +
          I ω i * ∑ j : n, (dA i j * I ω j + A ω i j * dI j))) ω := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hinner : HasDerivAt (fun w ↦ ∑ j : n, A w i j * I w j)
        (∑ j : n, (dA i j * I ω j + A ω i j * dI j)) ω :=
      HasDerivAt.fun_sum fun j _ ↦ (hA i j).fun_mul (hI j)
    exact (hI i).fun_mul hinner
  have hfun : (fun w ↦ I w ⬝ᵥ (A w *ᵥ I w)) =
      fun w ↦ ∑ i : n, I w i * ∑ j : n, A w i j * I w j := by
    ext w
    simp [dotProduct, mulVec_apply_eq_sum]
  rw [hfun]
  have hcomm : I ω ⬝ᵥ (A ω *ᵥ dI) = dI ⬝ᵥ (A ω *ᵥ I ω) :=
    hAsymm.dotProduct_mulVec_comm
  refine hsum.congr_deriv ?_
  have hsplit :
      (∑ i : n, (dI i * (∑ j : n, A ω i j * I ω j) +
          I ω i * ∑ j : n, (dA i j * I ω j + A ω i j * dI j))) =
        dI ⬝ᵥ (A ω *ᵥ I ω) + I ω ⬝ᵥ (dA *ᵥ I ω) + I ω ⬝ᵥ (A ω *ᵥ dI) := by
    simp_rw [dotProduct, mulVec_apply_eq_sum, Finset.mul_sum, mul_add, Finset.sum_add_distrib,
      add_assoc]
  rw [hsplit, hcomm]
  ring

/-- Scalar-parameter derivative of `(IRe(ρ)ᵀ X₀' IRe(ρ) + IIm(ρ)ᵀ X₀' IIm(ρ)) / 2` for symmetric
`X₀'`, yielding `(X₀' IRe)ᵀ dIRe + (X₀' IIm)ᵀ dIIm` for the adjoint sensitivity system. -/
theorem hasDerivAt_unitPowerModalQ {n : Type*} [Fintype n]
    {X₀' : Matrix n n ℝ} (hX₀' : X₀'.IsSymm)
    {IRe IIm : ℝ → n → ℝ} {dIRe dIIm : n → ℝ} {ρ₀ : ℝ}
    (hIRe : ∀ i, HasDerivAt (fun ρ ↦ IRe ρ i) (dIRe i) ρ₀)
    (hIIm : ∀ i, HasDerivAt (fun ρ ↦ IIm ρ i) (dIIm i) ρ₀) :
    HasDerivAt (fun ρ ↦ (IRe ρ ⬝ᵥ (X₀' *ᵥ IRe ρ) + IIm ρ ⬝ᵥ (X₀' *ᵥ IIm ρ)) / 2)
      ((X₀' *ᵥ IRe ρ₀) ⬝ᵥ dIRe + (X₀' *ᵥ IIm ρ₀) ⬝ᵥ dIIm) ρ₀ := by
  have hconst : ∀ i j, HasDerivAt (fun _ : ℝ ↦ X₀' i j) ((0 : Matrix n n ℝ) i j) ρ₀ :=
    fun i j ↦ hasDerivAt_const ρ₀ (X₀' i j)
  have hre := hasDerivAt_quadForm_matrix hX₀' hconst hIRe
  have him := hasDerivAt_quadForm_matrix hX₀' hconst hIIm
  refine ((hre.fun_add him).div_const 2).congr_deriv ?_
  simp only [zero_mulVec, dotProduct_zero, add_zero, dotProduct_comm dIRe, dotProduct_comm dIIm]
  ring

/-- Exact Hellmann–Feynman angular-frequency derivative identity for a smooth characteristic
eigenpair `(λ(w), I(w))` satisfying `X₀(w) I(w) = λ(w) R₀(w) I(w)` on a neighborhood of `ω`
with `(R₀ ω).IsSymm`, `(X₀ ω).IsSymm`, and positive radiated power `0 < I(ω)ᵀ R₀(ω) I(ω)`:
`(ω / 2) ∂λ/∂ω` equals `realModalQFactor (R₀ ω) (storedEnergyMatrix X₀ ω) (I ω)` minus the
off-resonance radiation-dispersion correction
`λ(ω) * (ω I(ω)ᵀ (∂R₀/∂ω) I(ω)) / (2 I(ω)ᵀ R₀(ω) I(ω))`. -/
theorem half_omega_mul_deriv_lam_eq_realModalQFactor_sub {n : Type*} [Fintype n]
    {R₀ X₀ : ℝ → Matrix n n ℝ} {I : ℝ → n → ℝ} {lam : ℝ → ℝ}
    {dR₀ dX₀ : Matrix n n ℝ} {dI : n → ℝ} {dlam ω : ℝ}
    (hR₀_symm : (R₀ ω).IsSymm) (hX₀_symm : (X₀ ω).IsSymm)
    (hP : 0 < I ω ⬝ᵥ (R₀ ω *ᵥ I ω))
    (hgep : ∀ᶠ w in 𝓝 ω, X₀ w *ᵥ I w = lam w • (R₀ w *ᵥ I w))
    (hX₀ : ∀ i j, HasDerivAt (fun w ↦ X₀ w i j) (dX₀ i j) ω)
    (hR₀ : ∀ i j, HasDerivAt (fun w ↦ R₀ w i j) (dR₀ i j) ω)
    (hI : ∀ i, HasDerivAt (fun w ↦ I w i) (dI i) ω)
    (hlam : HasDerivAt lam dlam ω) :
    (ω / 2) * dlam =
      realModalQFactor (R₀ ω) (storedEnergyMatrix X₀ ω) (I ω) -
        lam ω * ((ω * (I ω ⬝ᵥ (dR₀ *ᵥ I ω))) / (2 * (I ω ⬝ᵥ (R₀ ω *ᵥ I ω)))) := by
  have hlhs : HasDerivAt (fun w ↦ I w ⬝ᵥ (X₀ w *ᵥ I w))
      (2 * (dI ⬝ᵥ (X₀ ω *ᵥ I ω)) + I ω ⬝ᵥ (dX₀ *ᵥ I ω)) ω :=
    hasDerivAt_quadForm_matrix hX₀_symm hX₀ hI
  have hrhs_quad : HasDerivAt (fun w ↦ I w ⬝ᵥ (R₀ w *ᵥ I w))
      (2 * (dI ⬝ᵥ (R₀ ω *ᵥ I ω)) + I ω ⬝ᵥ (dR₀ *ᵥ I ω)) ω :=
    hasDerivAt_quadForm_matrix hR₀_symm hR₀ hI
  have hrhs : HasDerivAt (fun w ↦ lam w * (I w ⬝ᵥ (R₀ w *ᵥ I w)))
      (dlam * (I ω ⬝ᵥ (R₀ ω *ᵥ I ω)) +
        lam ω * (2 * (dI ⬝ᵥ (R₀ ω *ᵥ I ω)) + I ω ⬝ᵥ (dR₀ *ᵥ I ω))) ω :=
    hlam.fun_mul hrhs_quad
  have hev :
      (fun w ↦ I w ⬝ᵥ (X₀ w *ᵥ I w)) =ᶠ[𝓝 ω] fun w ↦ lam w * (I w ⬝ᵥ (R₀ w *ᵥ I w)) :=
    hgep.mono fun w hw ↦ by dsimp only; rw [hw, dotProduct_smul, smul_eq_mul]
  have hderiv_eq :
      2 * (dI ⬝ᵥ (X₀ ω *ᵥ I ω)) + I ω ⬝ᵥ (dX₀ *ᵥ I ω) =
        dlam * (I ω ⬝ᵥ (R₀ ω *ᵥ I ω)) +
          lam ω * (2 * (dI ⬝ᵥ (R₀ ω *ᵥ I ω)) + I ω ⬝ᵥ (dR₀ *ᵥ I ω)) :=
    hlhs.unique (hrhs.congr_of_eventuallyEq hev)
  have hgep_ω : dI ⬝ᵥ (X₀ ω *ᵥ I ω) = lam ω * (dI ⬝ᵥ (R₀ ω *ᵥ I ω)) := by
    rw [hgep.self_of_nhds, dotProduct_smul, smul_eq_mul]
  have hhf :
      I ω ⬝ᵥ (dX₀ *ᵥ I ω) =
        dlam * (I ω ⬝ᵥ (R₀ ω *ᵥ I ω)) + lam ω * (I ω ⬝ᵥ (dR₀ *ᵥ I ω)) := by
    linarith [hderiv_eq, hgep_ω]
  have hstored :
      I ω ⬝ᵥ (storedEnergyMatrix X₀ ω *ᵥ I ω) = ω * (I ω ⬝ᵥ (dX₀ *ᵥ I ω)) := by
    rw [storedEnergyMatrix_eq_smul_of_hasDerivAt hX₀, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hden : 2 * (I ω ⬝ᵥ (R₀ ω *ᵥ I ω)) ≠ 0 := by linarith
  rw [realModalQFactor_def, hstored, hhf]
  field_simp [hden]
  ring

/-- At modal resonance (`λ(ω) = 0`), the modal radiation Q-factor equals `(ω / 2) ∂λ/∂ω`
without approximation. -/
theorem realModalQFactor_eq_half_omega_mul_deriv_lam_of_resonant {n : Type*} [Fintype n]
    {R₀ X₀ : ℝ → Matrix n n ℝ} {I : ℝ → n → ℝ} {lam : ℝ → ℝ}
    {dR₀ dX₀ : Matrix n n ℝ} {dI : n → ℝ} {dlam ω : ℝ}
    (hR₀_symm : (R₀ ω).IsSymm) (hX₀_symm : (X₀ ω).IsSymm)
    (hP : 0 < I ω ⬝ᵥ (R₀ ω *ᵥ I ω))
    (hgep : ∀ᶠ w in 𝓝 ω, X₀ w *ᵥ I w = lam w • (R₀ w *ᵥ I w))
    (hX₀ : ∀ i j, HasDerivAt (fun w ↦ X₀ w i j) (dX₀ i j) ω)
    (hR₀ : ∀ i j, HasDerivAt (fun w ↦ R₀ w i j) (dR₀ i j) ω)
    (hI : ∀ i, HasDerivAt (fun w ↦ I w i) (dI i) ω)
    (hlam : HasDerivAt lam dlam ω)
    (hres : lam ω = 0) :
    realModalQFactor (R₀ ω) (storedEnergyMatrix X₀ ω) (I ω) = (ω / 2) * dlam := by
  have h := half_omega_mul_deriv_lam_eq_realModalQFactor_sub
    hR₀_symm hX₀_symm hP hgep hX₀ hR₀ hI hlam
  rw [hres, zero_mul, sub_zero] at h
  exact h.symm

/-- Non-vacuity witness on a coupled `2 × 2` symmetric impedance pencil resonant at `ω = 1`. -/
theorem realModalQFactor_two_by_two_resonance_witness :
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
    let R₀ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ R
    let X₀ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun w ↦ (w - 1) • R
    let I : ℝ → Fin 2 → ℝ := fun _ _ ↦ 1
    realModalQFactor (R₀ 1) (storedEnergyMatrix X₀ 1) (I 1) = 1 / 2 := by
  intro R R₀ X₀ I
  have hR_symm : R.IsSymm := by
    refine Matrix.IsSymm.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [R]
  have hP : 0 < I 1 ⬝ᵥ (R₀ 1 *ᵥ I 1) := by
    norm_num [I, R₀, R, dotProduct, mulVec_apply_eq_sum, Fin.sum_univ_two]
  have hgep : ∀ᶠ w in 𝓝 (1 : ℝ), X₀ w *ᵥ I w = (w - 1) • (R₀ w *ᵥ I w) :=
    Eventually.of_forall fun w ↦ by simp [X₀, R₀, smul_mulVec]
  have hX₀ : ∀ i j : Fin 2, HasDerivAt (fun w : ℝ ↦ X₀ w i j) (R i j) 1 := by
    intro i j
    simpa [X₀, one_mul] using ((hasDerivAt_id' (1 : ℝ)).sub_const 1).mul_const (R i j)
  have hR₀ : ∀ i j : Fin 2,
      HasDerivAt (fun w : ℝ ↦ R₀ w i j) ((0 : Matrix (Fin 2) (Fin 2) ℝ) i j) 1 :=
    fun i j ↦ hasDerivAt_const 1 (R i j)
  have hI : ∀ i : Fin 2, HasDerivAt (fun w : ℝ ↦ I w i) ((0 : Fin 2 → ℝ) i) 1 :=
    fun _ ↦ hasDerivAt_const 1 1
  have hlam : HasDerivAt (fun w : ℝ ↦ w - 1) 1 1 :=
    (hasDerivAt_id' (1 : ℝ)).sub_const 1
  have hQ := realModalQFactor_eq_half_omega_mul_deriv_lam_of_resonant
    hR_symm (hR_symm.smul (1 - 1)) hP hgep hX₀ hR₀ hI hlam (sub_self 1)
  linarith

end Papers.arxiv_2502_03985

end
