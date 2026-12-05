module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yu. Sachkov, "Families of Lorentzian problems on the Heisenberg group", arXiv:2511.19140
(2025-11-24), https://arxiv.org/abs/2511.19140. Original paper copyright (c) 2025 the author(s),
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2511_19140/README.md. -/

public import PaperLib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Papers.arxiv_2511_19140.Heisenberg

import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Invariant Domain, Boundary Profile, and Attainable Set Bounds

Formalization of the invariant-set half of Section 2.2 ("Invariant set") of Yu. Sachkov,
*Families of Lorentzian problems on the Heisenberg group* (`arXiv:2511.19140`):

- The boundary profile `φ_ε(x, y) = (ε² / 2) (sinh τ + τ)` with
  `τ = arcosh((x² - y²) / (2 ε²) + 1)`, boundary surface `S`, invariant domain `D`, and open
  half-domains `D_+`, `D_-`, together with calculus and monotonicity properties of `φ_ε`.
- **Lemma 1 (`lem:x|y|`)**: `firstAttainableSet ε ⊆ {q | |q.2.1| ≤ q.1}` and failure of global
  controllability (`(-1, 0, 0) ∉ firstAttainableSet ε`, `firstAttainableSet ε ≠ Set.univ`).
- **Proposition 2 (`prop:invar`)**: forward invariance of `firstInvariantDomain ε` under the
  first-family control system and the inclusion `firstAttainableSet ε ⊆ firstInvariantDomain ε`.

## Main declarations

- `Papers.arxiv_2511_19140.firstBoundaryProfile`: boundary height function `φ_ε(x, y)`.
- `Papers.arxiv_2511_19140.firstBoundarySurface`: boundary surface `S`.
- `Papers.arxiv_2511_19140.firstInvariantDomain`: invariant domain `D`.
- `Papers.arxiv_2511_19140.firstPositiveDomain`, `firstNegativeDomain`: open upper/lower
  domains `D_+` and `D_-`.
- `Papers.arxiv_2511_19140.firstAttainableSet_subset_cone`,
  `Papers.arxiv_2511_19140.not_globallyControllable_first`: Lemma 1.
- `Papers.arxiv_2511_19140.isInvariant_firstInvariantDomain`,
  `Papers.arxiv_2511_19140.firstAttainableSet_subset_domain`: Proposition 2.

## Source correspondence

- `lor_heis2.tex` (`arXiv:2511.19140`, Section 2.2):
  Lemma 1 and Proposition 2.

## Formalization Notes

- In `lor_heis2.tex` line 355, `D_+` is printed with `x > y` instead of `x > |y|`; since
  `D_+ ⊆ interior D` and `φ_ε(x, y) = 0` on `x = |y|`, `firstPositiveDomain` uses `|y| < x`.
- In `lor_heis2.tex` line 281, `v_1 = \sqrt{v_1^2 + v_2^2}` is a typographical slip for
  `v_1 = \sqrt{v_2^2 + v_3^2}`, proved here in `firstNormalVec_fst_eq_sqrt`.
- In `lor_heis2.tex` line 183, `\dot x = y_1` is a typographical slip for `\dot x = u_1`.
- In `lor_heis2.tex` line 265, the proof of `prop:invar` invokes the symmetry `z ↦ -z` alone,
  which does not preserve `ż = -(y/2) u₁ + (x/2) u₂ + ε u₃`; the genuine control-system symmetry
  reflects `(y, z) ↦ (-y, -z)` and `(u₂, u₃) ↦ (-u₂, -u₃)` simultaneously.
-/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

noncomputable section

namespace Papers.arxiv_2511_19140

/-! ### Boundary profile `φ_ε(x, y)`, surface `S`, and invariant domain `D` -/

/-- Boundary height profile `φ_ε(x, y) = (ε² / 2) (sinh τ + τ)` where
`τ = arcosh ((x² - y²) / (2 ε²) + 1)`. -/
def firstBoundaryProfile (ε x y : ℝ) : ℝ :=
  (ε ^ 2 / 2) *
    (Real.sinh (Real.arcosh ((x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1)) +
      Real.arcosh ((x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1))

lemma firstBoundaryProfile_def (ε x y : ℝ) :
    firstBoundaryProfile ε x y =
      (ε ^ 2 / 2) *
        (Real.sinh (Real.arcosh ((x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1)) +
          Real.arcosh ((x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1)) := by
  unfold firstBoundaryProfile; rfl

@[simp] lemma firstBoundaryProfile_apply (ε x y : ℝ) :
    firstBoundaryProfile ε x y =
      (ε ^ 2 / 2) *
        (Real.sinh (Real.arcosh ((x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1)) +
          Real.arcosh ((x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1)) := by
  unfold firstBoundaryProfile; rfl

/-- Boundary surface `S = {(x, y, z) ∈ M | |y| ≤ x ∧ |z| = φ_ε(x, y)}`. -/
def firstBoundarySurface (ε : ℝ) : Set HeisVec :=
  {q | |q.2.1| ≤ q.1 ∧ |q.2.2| = firstBoundaryProfile ε q.1 q.2.1}

lemma firstBoundarySurface_def (ε : ℝ) :
    firstBoundarySurface ε =
      {q | |q.2.1| ≤ q.1 ∧ |q.2.2| = firstBoundaryProfile ε q.1 q.2.1} := by
  unfold firstBoundarySurface; rfl

@[simp] lemma mem_firstBoundarySurface_iff {ε : ℝ} {q : HeisVec} :
    q ∈ firstBoundarySurface ε ↔
      |q.2.1| ≤ q.1 ∧ |q.2.2| = firstBoundaryProfile ε q.1 q.2.1 := by
  unfold firstBoundarySurface; rfl

/-- Invariant domain `D = {(x, y, z) ∈ M | |y| ≤ x ∧ |z| ≤ φ_ε(x, y)}`. -/
def firstInvariantDomain (ε : ℝ) : Set HeisVec :=
  {q | |q.2.1| ≤ q.1 ∧ |q.2.2| ≤ firstBoundaryProfile ε q.1 q.2.1}

lemma firstInvariantDomain_def (ε : ℝ) :
    firstInvariantDomain ε =
      {q | |q.2.1| ≤ q.1 ∧ |q.2.2| ≤ firstBoundaryProfile ε q.1 q.2.1} := by
  unfold firstInvariantDomain; rfl

@[simp] lemma mem_firstInvariantDomain_iff {ε : ℝ} {q : HeisVec} :
    q ∈ firstInvariantDomain ε ↔
      |q.2.1| ≤ q.1 ∧ |q.2.2| ≤ firstBoundaryProfile ε q.1 q.2.1 := by
  unfold firstInvariantDomain; rfl

/-- Open upper half-domain `D_+ = {(x, y, z) ∈ M | |y| < x ∧ 0 < z ∧ z < φ_ε(x, y)}`. -/
def firstPositiveDomain (ε : ℝ) : Set HeisVec :=
  {q | |q.2.1| < q.1 ∧ 0 < q.2.2 ∧ q.2.2 < firstBoundaryProfile ε q.1 q.2.1}

lemma firstPositiveDomain_def (ε : ℝ) :
    firstPositiveDomain ε =
      {q | |q.2.1| < q.1 ∧ 0 < q.2.2 ∧ q.2.2 < firstBoundaryProfile ε q.1 q.2.1} := by
  unfold firstPositiveDomain; rfl

@[simp] lemma mem_firstPositiveDomain_iff {ε : ℝ} {q : HeisVec} :
    q ∈ firstPositiveDomain ε ↔
      |q.2.1| < q.1 ∧ 0 < q.2.2 ∧ q.2.2 < firstBoundaryProfile ε q.1 q.2.1 := by
  unfold firstPositiveDomain; rfl

/-- Open lower half-domain `D_- = {(x, y, z) ∈ M | |y| < x ∧ -φ_ε(x, y) < z ∧ z < 0}`. -/
def firstNegativeDomain (ε : ℝ) : Set HeisVec :=
  {q | |q.2.1| < q.1 ∧ -firstBoundaryProfile ε q.1 q.2.1 < q.2.2 ∧ q.2.2 < 0}

lemma firstNegativeDomain_def (ε : ℝ) :
    firstNegativeDomain ε =
      {q | |q.2.1| < q.1 ∧ -firstBoundaryProfile ε q.1 q.2.1 < q.2.2 ∧ q.2.2 < 0} := by
  unfold firstNegativeDomain; rfl

@[simp] lemma mem_firstNegativeDomain_iff {ε : ℝ} {q : HeisVec} :
    q ∈ firstNegativeDomain ε ↔
      |q.2.1| < q.1 ∧ -firstBoundaryProfile ε q.1 q.2.1 < q.2.2 ∧ q.2.2 < 0 := by
  unfold firstNegativeDomain; rfl

lemma firstBoundaryProfile_neg_right (ε x y : ℝ) :
    firstBoundaryProfile ε x (-y) = firstBoundaryProfile ε x y := by simp

lemma firstBoundaryProfile_abs_right (ε x y : ℝ) :
    firstBoundaryProfile ε x |y| = firstBoundaryProfile ε x y := by simp [sq_abs]

lemma one_le_radialArg {ε x y : ℝ} (hxy : |y| ≤ x) :
    1 ≤ (x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1 := by
  have hy0 : 0 ≤ |y| := abs_nonneg y
  have hsq : y ^ 2 ≤ x ^ 2 := by rw [← sq_abs y]; nlinarith [hy0.trans hxy]
  linarith [div_nonneg (sub_nonneg.mpr hsq) (show 0 ≤ 2 * ε ^ 2 by positivity)]

lemma one_lt_radialArg_iff {ε x y : ℝ} (hε : 0 < ε) (hxy : |y| ≤ x) :
    1 < (x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1 ↔ |y| < x := by
  have hy0 : 0 ≤ |y| := abs_nonneg y
  have hx0 : 0 ≤ x := hy0.trans hxy
  rw [lt_add_iff_pos_left, div_pos_iff_of_pos_right (by positivity), sub_pos, ← sq_abs y]
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ by nlinarith⟩
  by_contra hle
  have heq : x = |y| := le_antisymm (not_lt.mp hle) hxy
  rw [heq] at hlt; exact lt_irrefl _ hlt

/-- Nonnegativity of `firstBoundaryProfile` on the causal cone `|y| ≤ x`. -/
theorem firstBoundaryProfile_nonneg (ε : ℝ) {x y : ℝ} (hxy : |y| ≤ x) :
    0 ≤ firstBoundaryProfile ε x y := by
  rw [firstBoundaryProfile_def]
  have hτ : 0 ≤ Real.arcosh ((x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1) :=
    Real.arcosh_nonneg (one_le_radialArg hxy)
  exact mul_nonneg (by positivity) (add_nonneg (Real.sinh_nonneg_iff.mpr hτ) hτ)

/-- On `|y| ≤ x` with `0 < ε`, `firstBoundaryProfile ε x y = 0` if and only if `x = |y|`. -/
theorem firstBoundaryProfile_eq_zero_iff {ε : ℝ} (hε : 0 < ε) {x y : ℝ} (hxy : |y| ≤ x) :
    firstBoundaryProfile ε x y = 0 ↔ x = |y| := by
  rw [firstBoundaryProfile_def]
  have ha : 1 ≤ (x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1 := one_le_radialArg hxy
  have hτ := Real.arcosh_nonneg ha
  have hsinh := Real.sinh_nonneg_iff.mpr hτ
  rw [mul_eq_zero, or_iff_right (by positivity : ε ^ 2 / 2 ≠ 0)]
  refine ⟨fun hsum ↦ ?_, fun heq ↦ by rw [heq, sq_abs]; norm_num [Real.arcosh_one]⟩
  have ha1 := (Real.arcosh_eq_zero_iff ha).mp (by linarith : Real.arcosh _ = 0)
  by_contra hne
  linarith [(one_lt_radialArg_iff hε hxy).mpr (lt_of_le_of_ne hxy (Ne.symm hne))]

/-- On `|y| ≤ x` with `0 < ε`, `0 < firstBoundaryProfile ε x y` if and only if `|y| < x`. -/
theorem firstBoundaryProfile_pos_iff {ε : ℝ} (hε : 0 < ε) {x y : ℝ} (hxy : |y| ≤ x) :
    0 < firstBoundaryProfile ε x y ↔ |y| < x := by
  rw [lt_iff_le_and_ne, ne_comm]
  have hzero := firstBoundaryProfile_eq_zero_iff hε hxy
  exact ⟨fun ⟨_, hne⟩ ↦ lt_of_le_of_ne hxy (Ne.symm (hzero.not.mp hne)),
    fun hlt ↦ ⟨firstBoundaryProfile_nonneg ε hxy, hzero.not.mpr hlt.ne'⟩⟩

theorem firstBoundaryProfile_self_eq_zero (ε y : ℝ) :
    firstBoundaryProfile ε |y| y = 0 := by simp [sq_abs]

theorem heisOne_mem_firstBoundarySurface (ε : ℝ) :
    heisOne ∈ firstBoundarySurface ε := by simp

theorem heisOne_mem_firstInvariantDomain (ε : ℝ) :
    heisOne ∈ firstInvariantDomain ε := by simp

theorem firstBoundarySurface_subset_firstInvariantDomain (ε : ℝ) :
    firstBoundarySurface ε ⊆ firstInvariantDomain ε := fun _ hq ↦ ⟨hq.1, le_of_eq hq.2⟩

theorem firstPositiveDomain_subset_firstInvariantDomain (ε : ℝ) :
    firstPositiveDomain ε ⊆ firstInvariantDomain ε := fun _ hq ↦
  ⟨hq.1.le, by rw [abs_of_pos hq.2.1]; exact hq.2.2.le⟩

theorem firstNegativeDomain_subset_firstInvariantDomain (ε : ℝ) :
    firstNegativeDomain ε ⊆ firstInvariantDomain ε := fun _ hq ↦
  ⟨hq.1.le, by rw [abs_of_neg hq.2.2]; linarith [hq.2.1]⟩

/-- Continuity of `q ↦ firstBoundaryProfile ε q.1 q.2.1` on `{q | |q.2.1| ≤ q.1}`. -/
lemma continuousOn_firstBoundaryProfile_heisVec (ε : ℝ) :
    ContinuousOn (fun q : HeisVec ↦ firstBoundaryProfile ε q.1 q.2.1)
      {q : HeisVec | |q.2.1| ≤ q.1} := by
  have hcont_τ : ContinuousOn
      (fun q : HeisVec ↦ Real.arcosh ((q.1 ^ 2 - q.2.1 ^ 2) / (2 * ε ^ 2) + 1))
      {q : HeisVec | |q.2.1| ≤ q.1} :=
    Real.continuousOn_arcosh.comp (by fun_prop) (fun _ hq ↦ one_le_radialArg hq)
  exact continuousOn_const.mul ((Real.continuous_sinh.comp_continuousOn hcont_τ).add hcont_τ)

/-- The invariant domain `firstInvariantDomain ε` is closed in `ℝ³`. -/
theorem isClosed_firstInvariantDomain (ε : ℝ) :
    IsClosed (firstInvariantDomain ε) := by
  have h1 : IsClosed {q : HeisVec | |q.2.1| ≤ q.1} :=
    isClosed_le continuous_snd.fst.abs continuous_fst
  have hcont : ContinuousOn (fun q : HeisVec ↦ |q.2.2| - firstBoundaryProfile ε q.1 q.2.1)
      {q : HeisVec | |q.2.1| ≤ q.1} :=
    continuous_snd.snd.abs.continuousOn.sub (continuousOn_firstBoundaryProfile_heisVec ε)
  have heq : firstInvariantDomain ε = {q : HeisVec | |q.2.1| ≤ q.1} ∩
      (fun q : HeisVec ↦ |q.2.2| - firstBoundaryProfile ε q.1 q.2.1) ⁻¹' Iic (0 : ℝ) := by
    ext q; simp [mem_firstInvariantDomain_iff]
  rw [heq]; exact hcont.preimage_isClosed_of_isClosed h1 isClosed_Iic

/-! ### Calculus of `firstBoundaryProfile` and exterior normal algebra on `|y| < x` -/

/-- Slope factor `α_ε(x, y) = (cosh τ + 1) / sinh τ` with
`τ = arcosh ((x² - y²) / (2 ε²) + 1)`. -/
def firstBoundarySlope (ε x y : ℝ) : ℝ :=
  (Real.cosh (Real.arcosh ((x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1)) + 1) /
    Real.sinh (Real.arcosh ((x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1))

lemma firstBoundarySlope_def (ε x y : ℝ) :
    firstBoundarySlope ε x y =
      (Real.cosh (Real.arcosh ((x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1)) + 1) /
        Real.sinh (Real.arcosh ((x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1)) := by
  unfold firstBoundarySlope; rfl

lemma sinh_arcosh_radialArg_pos {ε x y : ℝ} (hε : 0 < ε) (hxy : |y| < x) :
    0 < Real.sinh (Real.arcosh ((x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1)) :=
  Real.sinh_pos_iff.mpr (Real.arcosh_pos ((one_lt_radialArg_iff hε hxy.le).mpr hxy))

lemma firstBoundarySlope_sq_sub_one {ε x y : ℝ} (hε : 0 < ε) (hxy : |y| < x) :
    (firstBoundarySlope ε x y ^ 2 - 1) * (x ^ 2 - y ^ 2) = 4 * ε ^ 2 := by
  set a := (x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1
  set τ := Real.arcosh a
  have ha1 : 1 < a := (one_lt_radialArg_iff hε hxy.le).mpr hxy
  have hcosh : Real.cosh τ = a := Real.cosh_arcosh ha1.le
  have hcs := Real.cosh_sq_sub_sinh_sq τ
  have hsinh_sq : Real.sinh τ ^ 2 = (Real.cosh τ - 1) * (Real.cosh τ + 1) := by nlinarith
  have hcm1 : Real.cosh τ - 1 = (x ^ 2 - y ^ 2) / (2 * ε ^ 2) := by linarith
  have hxy_ne : x ^ 2 - y ^ 2 ≠ 0 :=
    ((div_pos_iff_of_pos_right (by positivity : 0 < 2 * ε ^ 2)).mp (by linarith)).ne'
  have hsl : firstBoundarySlope ε x y ^ 2 - 1 = 2 / (Real.cosh τ - 1) := by
    rw [firstBoundarySlope_def]
    change ((Real.cosh τ + 1) / Real.sinh τ) ^ 2 - 1 = 2 / (Real.cosh τ - 1)
    rw [div_pow, hsinh_sq]
    field_simp [show Real.cosh τ - 1 ≠ 0 by linarith,
      show Real.cosh τ + 1 ≠ 0 by linarith [Real.one_le_cosh τ]]
    ring
  rw [hsl, hcm1]; field_simp [hxy_ne, hε.ne']; norm_num

lemma one_lt_firstBoundarySlope {ε x y : ℝ} (hε : 0 < ε) (hxy : |y| < x) :
    1 < firstBoundarySlope ε x y := by
  have ha1 := (one_lt_radialArg_iff hε hxy.le).mpr hxy
  have hsl_pos : 0 < firstBoundarySlope ε x y := div_pos
    (by linarith [Real.one_le_cosh (Real.arcosh ((x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1))])
    (sinh_arcosh_radialArg_pos hε hxy)
  have hxy_pos : 0 < x ^ 2 - y ^ 2 :=
    (div_pos_iff_of_pos_right (by positivity : 0 < 2 * ε ^ 2)).mp (by linarith)
  have hmul := firstBoundarySlope_sq_sub_one hε hxy
  have : 0 < firstBoundarySlope ε x y ^ 2 - 1 := by nlinarith [sq_pos_of_pos hε]
  nlinarith

private lemma hasDerivAt_firstBoundarySlope_radial {ε x y : ℝ} (hε : 0 < ε) (hxy : |y| < x) :
    HasDerivAt (fun w : ℝ ↦
        (Real.cosh (Real.arcosh (w + 1)) + 1) / Real.sinh (Real.arcosh (w + 1)))
      (-((Real.cosh (Real.arcosh ((x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1)) + 1) /
        Real.sinh (Real.arcosh ((x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1)) ^ 3))
      ((x ^ 2 - y ^ 2) / (2 * ε ^ 2)) := by
  set w₀ := (x ^ 2 - y ^ 2) / (2 * ε ^ 2)
  have hw₀ : 1 < w₀ + 1 := (one_lt_radialArg_iff hε hxy.le).mpr hxy
  have hsinh_ne := (sinh_arcosh_radialArg_pos hε hxy).ne'
  have hτ : HasDerivAt (fun w : ℝ ↦ Real.arcosh (w + 1))
      ((Real.sinh (Real.arcosh (w₀ + 1)))⁻¹) w₀ := by
    simpa [(Real.sinh_arcosh hw₀.le).symm] using ((hasDerivAt_id w₀).add_const (1 : ℝ)).arcosh hw₀
  have hnum := ((Real.hasDerivAt_cosh _).comp w₀ hτ).add_const 1
  have hden := (Real.hasDerivAt_sinh _).comp w₀ hτ
  have hcs := Real.cosh_sq_sub_sinh_sq (Real.arcosh (w₀ + 1))
  have hsinh_w₀ : Real.sinh (Real.arcosh (w₀ + 1)) ≠ 0 := hsinh_ne
  refine (hnum.div hden hsinh_ne).congr_deriv ?_
  dsimp only [Function.comp_apply]
  field_simp [hsinh_w₀]
  linear_combination -hcs

private lemma hasFDerivAt_radialArg (ε x y : ℝ) (hε : 0 < ε) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ (p.1 ^ 2 - p.2 ^ 2) / (2 * ε ^ 2))
      ((x / ε ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(y / ε ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) := by
  have hx := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (x, y))).pow 2
  have hy := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (x, y))).pow 2
  refine (((hx.sub hy).const_mul (1 / (2 * ε ^ 2))).congr_fderiv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p ↦ by dsimp; ring)
  apply ContinuousLinearMap.ext; rintro ⟨dx, dy⟩
  simp only [smul_apply, sub_apply, add_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  field_simp [hε.ne']; ring

lemma hasFDerivAt_firstBoundarySlope {ε x y : ℝ} (hε : 0 < ε) (hxy : |y| < x) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ firstBoundarySlope ε p.1 p.2)
      ((-(firstBoundarySlope ε x y /
          Real.sinh (Real.arcosh ((x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1)) ^ 2 * (x / ε ^ 2))) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (firstBoundarySlope ε x y /
          Real.sinh (Real.arcosh ((x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1)) ^ 2 * (y / ε ^ 2)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ)
      (x, y) := by
  have hcomp := (hasDerivAt_firstBoundarySlope_radial hε hxy).hasFDerivAt.comp (x, y)
    (hasFDerivAt_radialArg ε x y hε)
  refine hcomp.congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨dx, dy⟩
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, firstBoundarySlope_def]
  ring

lemma hasFDerivAt_firstBoundaryProfile {ε x y : ℝ} (hε : 0 < ε) (hxy : |y| < x) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ firstBoundaryProfile ε p.1 p.2)
      ((firstBoundarySlope ε x y * x / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(firstBoundarySlope ε x y * y / 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (x, y) := by
  set w₀ := (x ^ 2 - y ^ 2) / (2 * ε ^ 2)
  have hw₀ : 1 < w₀ + 1 := (one_lt_radialArg_iff hε hxy.le).mpr hxy
  have hsinh_ne := (sinh_arcosh_radialArg_pos hε hxy).ne'
  have hτ : HasDerivAt (fun w : ℝ ↦ Real.arcosh (w + 1))
      ((Real.sinh (Real.arcosh (w₀ + 1)))⁻¹) w₀ := by
    simpa [(Real.sinh_arcosh hw₀.le).symm] using ((hasDerivAt_id w₀).add_const (1 : ℝ)).arcosh hw₀
  have hψ : HasDerivAt (fun w : ℝ ↦
      (ε ^ 2 / 2) * (Real.sinh (Real.arcosh (w + 1)) + Real.arcosh (w + 1)))
      ((ε ^ 2 / 2) * firstBoundarySlope ε x y) w₀ := by
    refine ((((Real.hasDerivAt_sinh _).comp w₀ hτ).add hτ).const_mul (ε ^ 2 / 2)).congr_deriv ?_
    rw [firstBoundarySlope_def]; dsimp only [w₀]; field_simp [hsinh_ne]
  have hcomp := hψ.hasFDerivAt.comp (x, y) (hasFDerivAt_radialArg ε x y hε)
  refine hcomp.congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨dx, dy⟩
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  field_simp [hε.ne']

/-- Partial derivative identity for `firstBoundaryProfile` on `|y| < x`:
`(∂_x φ_ε, ∂_y φ_ε) = ((α x) / 2, -(α y) / 2)` where `α = (cosh τ + 1) / sinh τ`. -/
theorem hasDerivAt_firstBoundaryProfile_fst {ε x y : ℝ} (hε : 0 < ε) (hxy : |y| < x) :
    HasDerivAt (fun t ↦ firstBoundaryProfile ε t y)
      (((Real.cosh (Real.arcosh ((x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1)) + 1) /
        Real.sinh (Real.arcosh ((x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1))) * x / 2) x := by
  have hpair : HasDerivAt (fun t : ℝ ↦ (t, y)) (1, (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  have hcomp := (hasFDerivAt_firstBoundaryProfile hε hxy).comp_hasDerivAt x hpair
  refine hcomp.congr_deriv ?_
  simp [firstBoundarySlope_def]

/-- Vector `(v₁, v₂, v₃) = (α x + y, α y + x, 2 ε)` appearing in the exterior normal dot product
`2 n · q̇ = (-u₁, u₂, u₃) · (v₁, v₂, v₃)` on `S_+`. -/
def firstNormalVec (ε x y : ℝ) : HeisVec :=
  (firstBoundarySlope ε x y * x + y, firstBoundarySlope ε x y * y + x, 2 * ε)

lemma firstNormalVec_def (ε x y : ℝ) :
    firstNormalVec ε x y =
      (firstBoundarySlope ε x y * x + y, firstBoundarySlope ε x y * y + x, 2 * ε) := by
  unfold firstNormalVec; rfl

@[simp] lemma firstNormalVec_fst (ε x y : ℝ) :
    (firstNormalVec ε x y).1 = firstBoundarySlope ε x y * x + y := by
  unfold firstNormalVec; rfl

@[simp] lemma firstNormalVec_snd_fst (ε x y : ℝ) :
    (firstNormalVec ε x y).2.1 = firstBoundarySlope ε x y * y + x := by
  unfold firstNormalVec; rfl

@[simp] lemma firstNormalVec_snd_snd (ε x y : ℝ) :
    (firstNormalVec ε x y).2.2 = 2 * ε := by
  unfold firstNormalVec; rfl

lemma firstNormalVec_fst_pos {ε x y : ℝ} (hε : 0 < ε) (hxy : |y| < x) :
    0 < (firstNormalVec ε x y).1 := by
  have hsl := one_lt_firstBoundarySlope hε hxy
  have hx : 0 < x := (abs_nonneg y).trans_lt hxy
  have hy := (abs_lt.mp hxy).1
  rw [firstNormalVec_fst]; nlinarith

lemma firstNormalVec_sq_identity {ε x y : ℝ} (hε : 0 < ε) (hxy : |y| < x) :
    (firstNormalVec ε x y).1 ^ 2 =
      (firstNormalVec ε x y).2.1 ^ 2 + (firstNormalVec ε x y).2.2 ^ 2 := by
  have hsq := firstBoundarySlope_sq_sub_one hε hxy
  rw [firstNormalVec_fst, firstNormalVec_snd_fst, firstNormalVec_snd_snd]
  linarith [show (firstBoundarySlope ε x y * x + y) ^ 2 -
      ((firstBoundarySlope ε x y * y + x) ^ 2 + (2 * ε) ^ 2) =
      (firstBoundarySlope ε x y ^ 2 - 1) * (x ^ 2 - y ^ 2) - 4 * ε ^ 2 by ring]

/-- Lightlike identity `v₁ = √(v₂² + v₃²)` for `firstNormalVec` on `|y| < x` (correcting the
typographical slip `v₁ = √(v₁² + v₂²)` in `lor_heis2.tex` line 281). -/
lemma firstNormalVec_fst_eq_sqrt {ε x y : ℝ} (hε : 0 < ε) (hxy : |y| < x) :
    (firstNormalVec ε x y).1 =
      √((firstNormalVec ε x y).2.1 ^ 2 + (firstNormalVec ε x y).2.2 ^ 2) := by
  rw [← firstNormalVec_sq_identity hε hxy, Real.sqrt_sq (firstNormalVec_fst_pos hε hxy).le]

lemma cauchy_schwarz_2d_le (a b c d : ℝ) :
    a * c + b * d ≤ √(a ^ 2 + b ^ 2) * √(c ^ 2 + d ^ 2) := by
  have hrhs := mul_nonneg (Real.sqrt_nonneg (a ^ 2 + b ^ 2)) (Real.sqrt_nonneg (c ^ 2 + d ^ 2))
  rcases le_total (a * c + b * d) 0 with hneg | hpos
  · exact hneg.trans hrhs
  · rw [← Real.sqrt_sq hpos, ← Real.sqrt_mul (add_nonneg (sq_nonneg a) (sq_nonneg b))]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (a * d - b * c)])

lemma firstNormalVec_dot_nonneg {ε x y : ℝ} (hε : 0 < ε) (hxy : |y| < x)
    {u : HeisVec} (hu : u ∈ firstControlSet) :
    0 ≤ (firstNormalVec ε x y).1 * u.1 -
      (firstNormalVec ε x y).2.1 * u.2.1 - (firstNormalVec ε x y).2.2 * u.2.2 := by
  rw [mem_firstControlSet_iff] at hu
  have hv_eq := firstNormalVec_fst_eq_sqrt hε hxy
  have hcs := cauchy_schwarz_2d_le (firstNormalVec ε x y).2.1 (firstNormalVec ε x y).2.2 u.2.1 u.2.2
  rw [← hv_eq] at hcs
  linarith [mul_le_mul_of_nonneg_left hu (firstNormalVec_fst_pos hε hxy).le]

lemma firstNormalVec_dot_eq_zero_implies_proportional {ε x y : ℝ} (hε : 0 < ε)
    (hxy : |y| < x) {u : HeisVec} (hu : u ∈ firstControlSet)
    (hzero : (firstNormalVec ε x y).1 * u.1 -
      (firstNormalVec ε x y).2.1 * u.2.1 - (firstNormalVec ε x y).2.2 * u.2.2 = 0) :
    ∃ c : ℝ, 0 ≤ c ∧ u = c • firstNormalVec ε x y := by
  rw [mem_firstControlSet_iff] at hu
  set v := firstNormalVec ε x y
  have hv1 : 0 < v.1 := firstNormalVec_fst_pos hε hxy
  have hv_sq : v.1 ^ 2 = v.2.1 ^ 2 + v.2.2 ^ 2 := firstNormalVec_sq_identity hε hxy
  have hv3_ne : v.2.2 ≠ 0 := by simp only [v, firstNormalVec_snd_snd]; positivity
  have hu1_nonneg : 0 ≤ u.1 := (Real.sqrt_nonneg _).trans hu
  have hdot : v.2.1 * u.2.1 + v.2.2 * u.2.2 = v.1 * u.1 := by linarith
  have hsq_u : u.2.1 ^ 2 + u.2.2 ^ 2 ≤ u.1 ^ 2 := by
    have := Real.sq_sqrt (add_nonneg (sq_nonneg u.2.1) (sq_nonneg u.2.2))
    nlinarith [Real.sqrt_nonneg (u.2.1 ^ 2 + u.2.2 ^ 2)]
  have hlagrange : (v.2.1 * u.2.2 - v.2.2 * u.2.1) ^ 2 ≤ 0 := by
    have hid : (v.2.1 * u.2.1 + v.2.2 * u.2.2) ^ 2 + (v.2.1 * u.2.2 - v.2.2 * u.2.1) ^ 2 =
        (v.2.1 ^ 2 + v.2.2 ^ 2) * (u.2.1 ^ 2 + u.2.2 ^ 2) := by ring
    have hmul : (v.2.1 ^ 2 + v.2.2 ^ 2) * (u.2.1 ^ 2 + u.2.2 ^ 2) ≤ (v.1 * u.1) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hsq_u (sq_nonneg v.1)
      nlinarith [hv_sq]
    rw [hdot] at hid
    linarith
  have hcross : v.2.1 * u.2.2 = v.2.2 * u.2.1 := by
    linarith [sq_eq_zero_iff.mp (le_antisymm hlagrange (sq_nonneg _))]
  have hvu_1 : v.1 * u.2.2 = v.2.2 * u.1 := by
    have h2 : v.1 ^ 2 * u.2.2 = v.2.2 * (v.1 * u.1) := by
      rw [hv_sq]
      calc (v.2.1 ^ 2 + v.2.2 ^ 2) * u.2.2
          = v.2.1 * (v.2.1 * u.2.2) + v.2.2 ^ 2 * u.2.2 := by ring
        _ = v.2.1 * (v.2.2 * u.2.1) + v.2.2 ^ 2 * u.2.2 := by rw [hcross]
        _ = v.2.2 * (v.2.1 * u.2.1 + v.2.2 * u.2.2) := by ring
        _ = v.2.2 * (v.1 * u.1) := by rw [hdot]
    exact mul_left_cancel₀ hv1.ne' (by linarith)
  refine ⟨u.2.2 / v.2.2, ?_, ?_⟩
  · have hc_mul : v.1 * (u.2.2 / v.2.2) = u.1 := by field_simp [hv3_ne]; exact hvu_1
    exact nonneg_of_mul_nonneg_right (hc_mul.symm ▸ hu1_nonneg) hv1
  · ext
    · simp only [Prod.smul_fst, smul_eq_mul]; field_simp [hv3_ne]; linarith
    · simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul]; field_simp [hv3_ne]; linarith
    · simp only [Prod.smul_snd, smul_eq_mul]; field_simp [hv3_ne]

/-! ### Lemma 1 (`lem:x|y|`): causal cone bound and lack of global controllability -/

/-- **Lemma 1 (`lem:x|y|`, part 1)**: Every point reachable from `q₀ = (0, 0, 0)` lies in the
causal cone `{q = (x, y, z) ∈ M | |y| ≤ x}`. -/
theorem firstAttainableSet_subset_cone (ε : ℝ) :
    firstAttainableSet ε ⊆ {q | |q.2.1| ≤ q.1} := by
  rintro q₁ ⟨t₁, q, u, hadm, hq0, rfl⟩
  have hx : (q t₁).1 = ∫ s in (0 : ℝ)..t₁, (u s).1 := by
    simpa [hq0] using hadm.integral_x t₁ ⟨hadm.nonneg_time, le_rfl⟩
  have hy : (q t₁).2.1 = ∫ s in (0 : ℝ)..t₁, (u s).2.1 := by
    simpa [hq0] using hadm.integral_y t₁ ⟨hadm.nonneg_time, le_rfl⟩
  rw [mem_ofPred_eq, hx, hy]
  calc |∫ s in (0 : ℝ)..t₁, (u s).2.1|
      ≤ ∫ s in (0 : ℝ)..t₁, |(u s).2.1| :=
        intervalIntegral.abs_integral_le_integral_abs hadm.nonneg_time
    _ ≤ ∫ s in (0 : ℝ)..t₁, (u s).1 := by
        refine intervalIntegral.integral_mono_ae_restrict hadm.nonneg_time
          hadm.integrable_u2.abs hadm.integrable_u1 ?_
        rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
        filter_upwards [hadm.ae_mem_U] with s hs
        exact (firstControlSet_nonneg_and_abs_le hs).2

/-- **Lemma 1 (`lem:x|y|`, part 2)**: The point `(-1, 0, 0)` is unreachable, so the first
Lorentzian control system is not globally controllable. -/
theorem not_globallyControllable_first (ε : ℝ) :
    ((-1, 0, 0) : HeisVec) ∉ firstAttainableSet ε := by
  intro hmem
  have hcone := firstAttainableSet_subset_cone ε hmem
  rw [mem_ofPred_eq] at hcone; norm_num at hcone

/-- Corollary of Lemma 1: `firstAttainableSet ε ≠ Set.univ`. -/
theorem firstAttainableSet_ne_univ (ε : ℝ) :
    firstAttainableSet ε ≠ Set.univ := fun huniv ↦
  not_globallyControllable_first ε (by rw [huniv]; trivial)

/-! ### Proposition 2 (`prop:invar`): invariance of `D` and `𝒜 ⊆ D` -/

/-- Symmetry of admissible first-family trajectories reflecting `(y, z) ↦ (-y, -z)` and
`(u₂, u₃) ↦ (-u₂, -u₃)` simultaneously. -/
lemma IsAdmissibleTrajectory.reflect_yz {ε T : ℝ} {q u : ℝ → HeisVec}
    (hadm : IsAdmissibleTrajectory ε firstControlSet T q u) :
    IsAdmissibleTrajectory ε firstControlSet T
      (fun t ↦ ((q t).1, -(q t).2.1, -(q t).2.2))
      (fun t ↦ ((u t).1, -(u t).2.1, -(u t).2.2)) where
  nonneg_time := hadm.nonneg_time
  continuousOn_q :=
    (hadm.continuousOn_q.fst.prodMk (hadm.continuousOn_q.snd.fst.neg.prodMk
      hadm.continuousOn_q.snd.snd.neg))
  bounded_u := by
    rcases hadm.bounded_u with ⟨M, hM⟩
    exact ⟨M, fun t ht ↦ by simpa [Prod.norm_def] using hM t ht⟩
  integrable_u1 := hadm.integrable_u1
  integrable_u2 := hadm.integrable_u2.neg
  integrable_u3 := hadm.integrable_u3.neg
  integrable_z_vel := by
    have heq : (fun t ↦ -(-(q t).2.1 / 2) * (u t).1 + (q t).1 / 2 * -(u t).2.1 +
        ε * -(u t).2.2) =
        fun t ↦ -(-((q t).2.1 / 2) * (u t).1 + (q t).1 / 2 * (u t).2.1 + ε * (u t).2.2) := by
      funext t; ring
    rw [heq]; exact hadm.integrable_z_vel.neg
  integral_x := hadm.integral_x
  integral_y := fun t ht ↦ by
    simp only [intervalIntegral.integral_neg]; linarith [hadm.integral_y t ht]
  integral_z := fun t ht ↦ by
    have heq : (fun s ↦ -(-(q s).2.1 / 2) * (u s).1 + (q s).1 / 2 * -(u s).2.1 +
        ε * -(u s).2.2) =
        fun s ↦ -(-((q s).2.1 / 2) * (u s).1 + (q s).1 / 2 * (u s).2.1 + ε * (u s).2.2) := by
      funext s; ring
    rw [heq, intervalIntegral.integral_neg, hadm.integral_z t ht]; ring
  ae_mem_U := by
    filter_upwards [hadm.ae_mem_U] with s hs
    rw [mem_firstControlSet_iff] at hs ⊢; simpa [neg_sq] using hs

private lemma IsAdmissibleTrajectory.cone_sub_mono {ε T : ℝ} {q u : ℝ → HeisVec}
    (hadm : IsAdmissibleTrajectory ε firstControlSet T q u) :
    MonotoneOn (fun t ↦ (q t).1 - (q t).2.1) (Icc 0 T) := by
  intro a ha b hb hab
  have ha' : a ∈ uIcc 0 T := (uIcc_of_le hadm.nonneg_time).symm ▸ ha
  have hb' : b ∈ uIcc 0 T := (uIcc_of_le hadm.nonneg_time).symm ▸ hb
  have hu1_ab := hadm.integrable_u1.mono_set (uIcc_subset_uIcc ha' hb')
  have hu2_ab := hadm.integrable_u2.mono_set (uIcc_subset_uIcc ha' hb')
  have hdiff : ((q b).1 - (q b).2.1) - ((q a).1 - (q a).2.1) =
      ∫ s in a..b, ((u s).1 - (u s).2.1) := by
    rw [hadm.integral_x b hb, hadm.integral_x a ha, hadm.integral_y b hb, hadm.integral_y a ha,
      intervalIntegral.integral_sub hu1_ab hu2_ab]
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hadm.integrable_u1.mono_set (uIcc_subset_uIcc_left ha')) hu1_ab
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hadm.integrable_u2.mono_set (uIcc_subset_uIcc_left ha')) hu2_ab
    linarith
  have hnonneg : 0 ≤ ∫ s in a..b, ((u s).1 - (u s).2.1) := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict hab ?_
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    filter_upwards [ae_mono (Measure.restrict_mono (Ioc_subset_Ioc ha.1 hb.2) le_rfl)
      hadm.ae_mem_U] with s hs
    have habs := (firstControlSet_nonneg_and_abs_le hs).2
    change (0 : ℝ) ≤ (u s).1 - (u s).2.1; linarith [(abs_le.mp habs).2]
  linarith

lemma IsAdmissibleTrajectory.cone_sub_add_mono {ε T : ℝ} {q u : ℝ → HeisVec}
    (hadm : IsAdmissibleTrajectory ε firstControlSet T q u) :
    MonotoneOn (fun t ↦ (q t).1 - (q t).2.1) (Icc 0 T) ∧
      MonotoneOn (fun t ↦ (q t).1 + (q t).2.1) (Icc 0 T) := by
  refine ⟨hadm.cone_sub_mono, ?_⟩
  have hrefl := hadm.reflect_yz.cone_sub_mono
  intro a ha b hb hab
  have h1 := hrefl ha hb hab; dsimp only at h1; linarith

lemma IsAdmissibleTrajectory.cone_invariant {ε T : ℝ} {q u : ℝ → HeisVec}
    (hadm : IsAdmissibleTrajectory ε firstControlSet T q u)
    (hq0 : |(q 0).2.1| ≤ (q 0).1) :
    ∀ t ∈ Icc 0 T, |(q t).2.1| ≤ (q t).1 := by
  intro t ht
  have ⟨hsub_mono, hadd_mono⟩ := hadm.cone_sub_add_mono
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hadm.nonneg_time⟩
  have hsub := (sub_nonneg.mpr (abs_le.mp hq0).2).trans (hsub_mono h0 ht ht.1)
  have hadd := (by linarith [(abs_le.mp hq0).1] : 0 ≤ (q 0).1 + (q 0).2.1).trans
    (hadd_mono h0 ht ht.1)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma IsAdmissibleTrajectory.radial_diff_mono {ε T : ℝ} {q u : ℝ → HeisVec}
    (hadm : IsAdmissibleTrajectory ε firstControlSet T q u)
    (hq0 : |(q 0).2.1| ≤ (q 0).1) :
    MonotoneOn (fun t ↦ (q t).1 ^ 2 - (q t).2.1 ^ 2) (Icc 0 T) := by
  have ⟨hsub_mono, hadd_mono⟩ := hadm.cone_sub_add_mono
  have hcone := hadm.cone_invariant hq0
  intro a ha b hb hab
  dsimp only
  have ha_sub : 0 ≤ (q a).1 - (q a).2.1 := sub_nonneg.mpr (abs_le.mp (hcone a ha)).2
  have ha_add : 0 ≤ (q a).1 + (q a).2.1 := by linarith [(abs_le.mp (hcone a ha)).1]
  linarith [mul_le_mul (hsub_mono ha hb hab) (hadd_mono ha hb hab) ha_add
    (ha_sub.trans (hsub_mono ha hb hab)),
    show (q a).1 ^ 2 - (q a).2.1 ^ 2 = ((q a).1 - (q a).2.1) * ((q a).1 + (q a).2.1) by ring,
    show (q b).1 ^ 2 - (q b).2.1 ^ 2 = ((q b).1 - (q b).2.1) * ((q b).1 + (q b).2.1) by ring]

private lemma IsAdmissibleTrajectory.null_edge_pos_branch {ε T : ℝ}
    {q u : ℝ → HeisVec} (hadm : IsAdmissibleTrajectory ε firstControlSet T q u)
    (hq0_cone : |(q 0).2.1| ≤ (q 0).1) (hz0 : (q 0).2.2 = 0) {t₁ : ℝ}
    (ht₁ : t₁ ∈ Icc 0 T) (hxy_t₁ : (q t₁).1 = (q t₁).2.1) :
    (q t₁).2.2 = 0 ∧ (∀ t ∈ Icc 0 t₁, (q t).1 = (q t).2.1) ∧
      (∀ᵐ s ∂volume.restrict (Ioc 0 t₁), (u s).1 = (u s).2.1 ∧ (u s).2.2 = 0) := by
  have hcone := hadm.cone_invariant hq0_cone
  have hq_eq : ∀ t ∈ Icc 0 t₁, (q t).1 = (q t).2.1 := fun t ht ↦ by
    have htT : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans ht₁.2⟩
    have hge : 0 ≤ (q t).1 - (q t).2.1 := sub_nonneg.mpr (abs_le.mp (hcone t htT)).2
    have hle : (q t).1 - (q t).2.1 ≤ (q t₁).1 - (q t₁).2.1 := hadm.cone_sub_mono htT ht₁ ht.2
    linarith
  have ht₁' : t₁ ∈ uIcc 0 T := (uIcc_of_le hadm.nonneg_time).symm ▸ ht₁
  have hu1_t₁ := hadm.integrable_u1.mono_set (uIcc_subset_uIcc_left ht₁')
  have hu2_t₁ := hadm.integrable_u2.mono_set (uIcc_subset_uIcc_left ht₁')
  have hae_U_t₁ := ae_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl ht₁.2) le_rfl)
    hadm.ae_mem_U
  have hu_ae : ∀ᵐ s ∂volume.restrict (Ioc 0 t₁), (u s).1 = (u s).2.1 ∧ (u s).2.2 = 0 := by
    have hint0 : ∫ s in (0 : ℝ)..t₁, ((u s).1 - (u s).2.1) = 0 := by
      rw [intervalIntegral.integral_sub hu1_t₁ hu2_t₁]
      linarith [hadm.integral_x t₁ ht₁, hadm.integral_y t₁ ht₁, hq_eq 0 ⟨le_rfl, ht₁.1⟩]
    have hnonneg_ae : 0 ≤ᵐ[volume.restrict (Ioc 0 t₁ ∪ Ioc t₁ 0)] fun s ↦ (u s).1 - (u s).2.1 := by
      rw [Ioc_eq_empty_of_le ht₁.1, union_empty]
      filter_upwards [hae_U_t₁] with s hs
      have hle := (abs_le.mp (firstControlSet_nonneg_and_abs_le hs).2).2
      change (0 : ℝ) ≤ (u s).1 - (u s).2.1; linarith
    have hae0 := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae hnonneg_ae
      (hu1_t₁.sub hu2_t₁)).mp hint0
    rw [Ioc_eq_empty_of_le ht₁.1, union_empty] at hae0
    filter_upwards [hae0, hae_U_t₁] with s hs0 hsU
    have hu12 : (u s).1 = (u s).2.1 := sub_eq_zero.mp hs0
    rw [mem_firstControlSet_iff, hu12] at hsU
    have hsq := Real.sq_sqrt (add_nonneg (sq_nonneg (u s).2.1) (sq_nonneg (u s).2.2))
    have hle : (u s).2.1 ^ 2 + (u s).2.2 ^ 2 ≤ (u s).2.1 ^ 2 := by
      nlinarith [Real.sqrt_nonneg ((u s).2.1 ^ 2 + (u s).2.2 ^ 2)]
    exact ⟨hu12, sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (u s).2.2])⟩
  have hzt₁ : (q t₁).2.2 = 0 := by
    rw [hadm.integral_z t₁ ht₁, hz0, zero_add, intervalIntegral.integral_of_le ht₁.1]
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    rw [← ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hu_ae, ae_restrict_mem measurableSet_Ioc] with s ⟨hu12, hu3⟩ hsIoc
    rw [hq_eq s ⟨hsIoc.1.le, hsIoc.2⟩, hu12, hu3]; ring
  exact ⟨hzt₁, hq_eq, hu_ae⟩

lemma IsAdmissibleTrajectory.null_edge_properties {ε T : ℝ} (_hε : 0 < ε)
    {q u : ℝ → HeisVec} (hadm : IsAdmissibleTrajectory ε firstControlSet T q u)
    (hq0 : q 0 ∈ firstInvariantDomain ε) {t₁ : ℝ} (ht₁ : t₁ ∈ Icc 0 T)
    (hedge : (q t₁).1 = |(q t₁).2.1|) :
    (q t₁).2.2 = 0 ∧
      (((∀ t ∈ Icc 0 t₁, (q t).1 = (q t).2.1) ∧
          (∀ᵐ s ∂volume.restrict (Ioc 0 t₁), (u s).1 = (u s).2.1 ∧ (u s).2.2 = 0)) ∨
        ((∀ t ∈ Icc 0 t₁, (q t).1 = -(q t).2.1) ∧
          (∀ᵐ s ∂volume.restrict (Ioc 0 t₁), (u s).1 = -(u s).2.1 ∧ (u s).2.2 = 0))) := by
  rw [mem_firstInvariantDomain_iff] at hq0
  have hrad_mono := hadm.radial_diff_mono hq0.1
  have hrad_t₁ : (q t₁).1 ^ 2 - (q t₁).2.1 ^ 2 = 0 := by rw [hedge, sq_abs, sub_self]
  have hrad_0 : (q 0).1 ^ 2 - (q 0).2.1 ^ 2 = 0 := by
    have hle := hrad_mono ⟨le_rfl, hadm.nonneg_time⟩ ht₁ ht₁.1
    have hge : 0 ≤ (q 0).1 ^ 2 - (q 0).2.1 ^ 2 := by
      have := hq0.1; rw [← sq_abs (q 0).2.1]; nlinarith [abs_nonneg (q 0).2.1]
    linarith
  have hq0_edge : (q 0).1 = |(q 0).2.1| := by
    have hsq : (q 0).1 ^ 2 = |(q 0).2.1| ^ 2 := by rw [sq_abs]; linarith
    have hx0 : 0 ≤ (q 0).1 := (abs_nonneg _).trans hq0.1
    nlinarith [abs_nonneg (q 0).2.1]
  have hz0 : (q 0).2.2 = 0 := by
    have hz_le := hq0.2
    rw [hq0_edge, firstBoundaryProfile_self_eq_zero] at hz_le
    exact abs_nonpos_iff.mp hz_le
  rcases le_total 0 (q t₁).2.1 with hy_nonneg | hy_nonpos
  · obtain ⟨hzt₁, hq_eq, hu_ae⟩ :=
      hadm.null_edge_pos_branch hq0.1 hz0 ht₁ (by rwa [abs_of_nonneg hy_nonneg] at hedge)
    exact ⟨hzt₁, Or.inl ⟨hq_eq, hu_ae⟩⟩
  · have hq0_cone' : |(-(q 0).2.1)| ≤ (q 0).1 := by simpa [abs_neg] using hq0.1
    obtain ⟨hzt₁, hq_eq, hu_ae⟩ := hadm.reflect_yz.null_edge_pos_branch hq0_cone'
      (by simp [hz0]) ht₁ (by dsimp only; rwa [abs_of_nonpos hy_nonpos] at hedge)
    refine ⟨by dsimp only at hzt₁; linarith, Or.inr ⟨fun t ht ↦ hq_eq t ht, ?_⟩⟩
    filter_upwards [hu_ae] with s ⟨hu12, hu3⟩
    exact ⟨by linarith, by linarith⟩

/-- Chain-rule FTC for a `C¹` function `F : ℝ × ℝ → ℝ` on `{|y| < x}` composed with an
integral curve `(x(t), y(t))` having integrable velocities `(vx, vy)`. -/
lemma integral_comp_c1_cone_eq_sub {a b : ℝ} (hab : a ≤ b)
    {x y vx vy : ℝ → ℝ} {F Fx Fy : ℝ × ℝ → ℝ}
    (hx : ∀ t ∈ Icc a b, x t = x a + ∫ s in a..t, vx s)
    (hy : ∀ t ∈ Icc a b, y t = y a + ∫ s in a..t, vy s)
    (hvx_int : IntervalIntegrable vx volume a b)
    (hvy_int : IntervalIntegrable vy volume a b)
    (hF_deriv : ∀ p : ℝ × ℝ, |p.2| < p.1 →
      HasFDerivAt F ((Fx p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (Fy p) • ContinuousLinearMap.snd ℝ ℝ ℝ) p)
    (hFx_cont : ContinuousOn Fx {p : ℝ × ℝ | |p.2| < p.1})
    (hFy_cont : ContinuousOn Fy {p : ℝ × ℝ | |p.2| < p.1})
    (hcone : ∀ t ∈ Icc a b, |y t| < x t) :
    F (x b, y b) - F (x a, y a) =
      ∫ s in a..b, (Fx (x s, y s) * vx s + Fy (x s, y s) * vy s) := by
  have mk_ac : ∀ {f vf : ℝ → ℝ}, (∀ t ∈ Icc a b, f t = f a + ∫ s in a..t, vf s) →
      IntervalIntegrable vf volume a b → AbsolutelyContinuousOnInterval f a b := by
    intro f vf hf hvf
    have h1 := hvf.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
    have h2 := (LipschitzWith.const (f a)).lipschitzOnWith.absolutelyContinuousOnInterval.add h1
    exact h2.congr fun t ht ↦ (hf t ((uIcc_of_le hab).symm ▸ ht)).symm
  have hxy_ac : AbsolutelyContinuousOnInterval (fun t ↦ (x t, y t)) a b :=
    (mk_ac hx hvx_int).prodMk (mk_ac hy hvy_int)
  have hF_loc : LocallyLipschitzOn {p : ℝ × ℝ | |p.2| < p.1} F := by
    intro p hp
    have hopen : IsOpen {q : ℝ × ℝ | |q.2| < q.1} := isOpen_lt continuous_snd.abs continuous_fst
    have hf'_cont : ContinuousAt
        (fun q : ℝ × ℝ ↦ (Fx q) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (Fy q) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      ((hFx_cont p hp).continuousAt (hopen.mem_nhds hp) |>.smul continuousAt_const).add
        ((hFy_cont p hp).continuousAt (hopen.mem_nhds hp) |>.smul continuousAt_const)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen p hp
    obtain ⟨K, t, ht, hlip⟩ :=
      (convex_ball p r).exists_nhdsWithin_lipschitzOnWith_of_hasFDerivWithinAt
        (Filter.Eventually.mono self_mem_nhdsWithin fun q hq ↦
          (hF_deriv q (hr_sub hq)).hasFDerivWithinAt)
        hf'_cont.continuousWithinAt
    have ht_nhds : t ∈ 𝓝 p := nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds p hr_pos) ▸ ht
    exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht_nhds, hlip⟩
  have hmaps : MapsTo (fun t ↦ (x t, y t)) (uIcc a b) {p : ℝ × ℝ | |p.2| < p.1} := fun t ht ↦
    hcone t ((uIcc_of_le hab).symm ▸ ht)
  have hcomp_ac : AbsolutelyContinuousOnInterval (fun t ↦ F (x t, y t)) a b :=
    hF_loc.comp_absolutelyContinuousOnInterval hmaps hxy_ac
  have hne_b : ∀ᵐ s : ℝ ∂volume, s ≠ b := ae_iff.mpr (by simp)
  have hxy_ae : ∀ᵐ s ∂volume, s ∈ uIoc a b → HasDerivAt (fun t ↦ (x t, y t)) (vx s, vy s) s := by
    filter_upwards [hvx_int.ae_hasDerivAt_integral,
      hvy_int.ae_hasDerivAt_integral, hne_b] with s hs1 hs2 hsb hs_uIoc
    rw [uIoc_of_le hab] at hs_uIoc
    have hs_icc : s ∈ uIcc a b := (uIcc_of_le hab).symm ▸ Ioc_subset_Icc_self hs_uIoc
    have hIoo : Ioo a b ∈ 𝓝 s := isOpen_Ioo.mem_nhds ⟨hs_uIoc.1, lt_of_le_of_ne hs_uIoc.2 hsb⟩
    have hdx : HasDerivAt x (vx s) s :=
      ((hs1 hs_icc a left_mem_uIcc).const_add (x a)).congr_of_eventuallyEq
        (Filter.Eventually.mono hIoo fun t ht ↦ hx t (Ioo_subset_Icc_self ht))
    have hdy : HasDerivAt y (vy s) s :=
      ((hs2 hs_icc a left_mem_uIcc).const_add (y a)).congr_of_eventuallyEq
        (Filter.Eventually.mono hIoo fun t ht ↦ hy t (Ioo_subset_Icc_self ht))
    exact hdx.prodMk hdy
  rw [← hcomp_ac.integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hxy_ae] with s hs hs_uIoc
  have hs_icc : s ∈ Icc a b := (uIcc_of_le hab).symm ▸ uIoc_subset_uIcc hs_uIoc
  have hder := (hF_deriv (x s, y s) (hcone s hs_icc)).comp_hasDerivAt s (hs hs_uIoc)
  have hsimp : ((Fx (x s, y s)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (Fy (x s, y s)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (vx s, vy s) =
      Fx (x s, y s) * vx s + Fy (x s, y s) * vy s := by
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul]
  rw [← hsimp]
  exact hder.deriv

lemma IsAdmissibleTrajectory.intervalIntegrable_normal_dot {ε T a b : ℝ} (hε : 0 < ε)
    (hab : a ≤ b) {q u : ℝ → HeisVec} (hadm : IsAdmissibleTrajectory ε firstControlSet T q u)
    (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hcone : ∀ t ∈ Icc a b, |(q t).2.1| < (q t).1) :
    IntervalIntegrable (fun s ↦ (1 / 2 : ℝ) *
      ((firstNormalVec ε (q s).1 (q s).2.1).1 * (u s).1 -
        (firstNormalVec ε (q s).1 (q s).2.1).2.1 * (u s).2.1 -
        (firstNormalVec ε (q s).1 (q s).2.1).2.2 * (u s).2.2)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have ha' : a ∈ uIcc 0 T := (uIcc_of_le hadm.nonneg_time).symm ▸ ha
  have hb' : b ∈ uIcc 0 T := (uIcc_of_le hadm.nonneg_time).symm ▸ hb
  have hq_cont : ContinuousOn q (Icc a b) :=
    hadm.continuousOn_q.mono fun t ht ↦ ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
  have hsl_cont : ContinuousOn (fun s ↦ firstBoundarySlope ε (q s).1 (q s).2.1) (Icc a b) :=
    ContinuousOn.comp (f := fun s ↦ ((q s).1, (q s).2.1))
      (g := fun p : ℝ × ℝ ↦ firstBoundarySlope ε p.1 p.2)
      (s := Icc a b) (t := {p : ℝ × ℝ | |p.2| < p.1})
      (fun p hp ↦ (hasFDerivAt_firstBoundarySlope hε hp).continuousAt.continuousWithinAt)
      (hq_cont.fst.prodMk hq_cont.snd.fst) (fun t ht ↦ hcone t ht)
  have hbnd_prod : ∀ {f g : ℝ → ℝ}, ContinuousOn f (Icc a b) → IntegrableOn g (Ioc a b) →
      IntegrableOn (fun s ↦ f s * g s) (Ioc a b) := fun {f g} hf hg ↦ by
    have hbnd : ∀ᵐ s ∂volume.restrict (Ioc a b), ‖f s‖ ≤ sSup ((fun s ↦ ‖f s‖) '' Icc a b) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact le_csSup (isCompact_Icc.bddAbove_image hf.norm) ⟨s, Ioc_subset_Icc_self hs, rfl⟩
    exact hg.bdd_mul ((hf.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) hbnd
  have heq : (fun s ↦ (1 / 2 : ℝ) *
      ((firstNormalVec ε (q s).1 (q s).2.1).1 * (u s).1 -
        (firstNormalVec ε (q s).1 (q s).2.1).2.1 * (u s).2.1 -
        (firstNormalVec ε (q s).1 (q s).2.1).2.2 * (u s).2.2)) =
      fun s ↦ ((1 / 2 : ℝ) * (firstNormalVec ε (q s).1 (q s).2.1).1) * (u s).1 -
        ((1 / 2 : ℝ) * (firstNormalVec ε (q s).1 (q s).2.1).2.1) * (u s).2.1 -
        ε * (u s).2.2 := by
    funext s; simp only [firstNormalVec_fst, firstNormalVec_snd_fst, firstNormalVec_snd_snd]; ring
  rw [heq]
  have hf1 : ContinuousOn (fun s ↦ (1 / 2 : ℝ) * (firstNormalVec ε (q s).1 (q s).2.1).1)
      (Icc a b) := by
    rw [show (fun s ↦ (1 / 2 : ℝ) * (firstNormalVec ε (q s).1 (q s).2.1).1) =
        fun s ↦ (1 / 2 : ℝ) * (firstBoundarySlope ε (q s).1 (q s).2.1 * (q s).1 + (q s).2.1) by
      funext s; simp only [firstNormalVec_fst]]
    exact continuousOn_const.mul ((hsl_cont.mul hq_cont.fst).add hq_cont.snd.fst)
  have hf2 : ContinuousOn (fun s ↦ (1 / 2 : ℝ) * (firstNormalVec ε (q s).1 (q s).2.1).2.1)
      (Icc a b) := by
    rw [show (fun s ↦ (1 / 2 : ℝ) * (firstNormalVec ε (q s).1 (q s).2.1).2.1) =
        fun s ↦ (1 / 2 : ℝ) * (firstBoundarySlope ε (q s).1 (q s).2.1 * (q s).2.1 + (q s).1) by
      funext s; simp only [firstNormalVec_snd_fst]]
    exact continuousOn_const.mul ((hsl_cont.mul hq_cont.snd.fst).add hq_cont.fst)
  exact ((hbnd_prod hf1 ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
        (hadm.integrable_u1.mono_set (uIcc_subset_uIcc ha' hb')))).sub
    (hbnd_prod hf2 ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
        (hadm.integrable_u2.mono_set (uIcc_subset_uIcc ha' hb'))))).sub
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      (hadm.integrable_u3.mono_set (uIcc_subset_uIcc ha' hb'))).const_mul ε)

lemma IsAdmissibleTrajectory.profile_sub_z_identity {ε T a b : ℝ} (hε : 0 < ε)
    (hab : a ≤ b) {q u : ℝ → HeisVec} (hadm : IsAdmissibleTrajectory ε firstControlSet T q u)
    (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hcone : ∀ t ∈ Icc a b, |(q t).2.1| < (q t).1) :
    (firstBoundaryProfile ε (q b).1 (q b).2.1 - (q b).2.2) -
      (firstBoundaryProfile ε (q a).1 (q a).2.1 - (q a).2.2) =
      ∫ s in a..b, ((1 / 2 : ℝ) *
        ((firstNormalVec ε (q s).1 (q s).2.1).1 * (u s).1 -
          (firstNormalVec ε (q s).1 (q s).2.1).2.1 * (u s).2.1 -
          (firstNormalVec ε (q s).1 (q s).2.1).2.2 * (u s).2.2)) := by
  have ha' : a ∈ uIcc 0 T := (uIcc_of_le hadm.nonneg_time).symm ▸ ha
  have hb' : b ∈ uIcc 0 T := (uIcc_of_le hadm.nonneg_time).symm ▸ hb
  have hvx_int := hadm.integrable_u1.mono_set (uIcc_subset_uIcc ha' hb')
  have hvy_int := hadm.integrable_u2.mono_set (uIcc_subset_uIcc ha' hb')
  have hvz_int := hadm.integrable_z_vel.mono_set (uIcc_subset_uIcc ha' hb')
  have hcont_slope : ContinuousOn (fun p : ℝ × ℝ ↦ firstBoundarySlope ε p.1 p.2)
      {p : ℝ × ℝ | |p.2| < p.1} :=
    fun p hp ↦ (hasFDerivAt_firstBoundarySlope hε hp).continuousAt.continuousWithinAt
  have hφ_sub := integral_comp_c1_cone_eq_sub hab
    (x := fun t ↦ (q t).1) (y := fun t ↦ (q t).2.1)
    (vx := fun t ↦ (u t).1) (vy := fun t ↦ (u t).2.1)
    (F := fun p ↦ firstBoundaryProfile ε p.1 p.2)
    (Fx := fun p ↦ firstBoundarySlope ε p.1 p.2 * p.1 / 2)
    (Fy := fun p ↦ -(firstBoundarySlope ε p.1 p.2 * p.2 / 2))
    (fun t ht ↦ by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hadm.integrable_u1.mono_set (uIcc_subset_uIcc_left ha'))
        (hvx_int.mono_set (uIcc_subset_uIcc_left ((uIcc_of_le hab).symm ▸ ht)))
      linarith [hadm.integral_x t ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩, hadm.integral_x a ha])
    (fun t ht ↦ by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hadm.integrable_u2.mono_set (uIcc_subset_uIcc_left ha'))
        (hvy_int.mono_set (uIcc_subset_uIcc_left ((uIcc_of_le hab).symm ▸ ht)))
      linarith [hadm.integral_y t ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩, hadm.integral_y a ha])
    hvx_int hvy_int (fun p hp ↦ hasFDerivAt_firstBoundaryProfile hε hp)
    ((hcont_slope.mul continuousOn_fst).div_const 2)
    (((hcont_slope.mul continuousOn_snd).div_const 2).neg) hcone
  have hz_sub : (q b).2.2 - (q a).2.2 =
      ∫ s in a..b, (-((q s).2.1 / 2) * (u s).1 + (q s).1 / 2 * (u s).2.1 + ε * (u s).2.2) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hadm.integrable_z_vel.mono_set (uIcc_subset_uIcc_left ha')) hvz_int
    linarith [hadm.integral_z b hb, hadm.integral_z a ha]
  have h_norm_int := hadm.intervalIntegrable_normal_dot hε hab ha hb hcone
  have h_congr :
      (fun s ↦ firstBoundarySlope ε (q s).1 (q s).2.1 * (q s).1 / 2 * (u s).1 +
        -(firstBoundarySlope ε (q s).1 (q s).2.1 * (q s).2.1 / 2) * (u s).2.1) =
      fun s ↦ (-((q s).2.1 / 2) * (u s).1 + (q s).1 / 2 * (u s).2.1 + ε * (u s).2.2) +
        (1 / 2 : ℝ) * ((firstNormalVec ε (q s).1 (q s).2.1).1 * (u s).1 -
          (firstNormalVec ε (q s).1 (q s).2.1).2.1 * (u s).2.1 -
          (firstNormalVec ε (q s).1 (q s).2.1).2.2 * (u s).2.2) := by
    funext s; simp only [firstNormalVec_fst, firstNormalVec_snd_fst, firstNormalVec_snd_snd]; ring
  rw [h_congr, intervalIntegral.integral_add hvz_int h_norm_int] at hφ_sub
  linarith

private lemma IsAdmissibleTrajectory.z_le_profile {ε T : ℝ} (hε : 0 < ε)
    {q u : ℝ → HeisVec} (hadm : IsAdmissibleTrajectory ε firstControlSet T q u)
    (hq0 : q 0 ∈ firstInvariantDomain ε) :
    ∀ t ∈ Icc 0 T, (q t).2.2 ≤ firstBoundaryProfile ε (q t).1 (q t).2.1 := by
  intro t₁ ht₁
  have hq0_mem := mem_firstInvariantDomain_iff.mp hq0
  have hcone := hadm.cone_invariant hq0_mem.1
  rcases (hcone t₁ ht₁).eq_or_lt with hedge | _
  · rw [(hadm.null_edge_properties hε hq0 ht₁ hedge.symm).1, ← hedge,
      firstBoundaryProfile_self_eq_zero]
  · set Z₀ : Set ℝ := {t ∈ Icc 0 t₁ | (q t).1 ^ 2 - (q t).2.1 ^ 2 = 0}
    obtain ⟨t₀, ht₀, hle_t₀, hne_after⟩ : ∃ t₀ ∈ Icc 0 t₁,
        (q t₀).2.2 ≤ firstBoundaryProfile ε (q t₀).1 (q t₀).2.1 ∧
        ∀ t ∈ Ioc t₀ t₁, (q t).1 ^ 2 - (q t).2.1 ^ 2 ≠ 0 := by
      by_cases hZ₀ : Z₀.Nonempty
      · have hZ₀_closed : IsClosed Z₀ :=
          (hadm.continuousOn_q.mono (Icc_subset_Icc le_rfl ht₁.2)).preimage_isClosed_of_isClosed
            isClosed_Icc (isClosed_eq ((continuous_fst.pow 2).sub
              ((continuous_fst.comp continuous_snd).pow 2)) continuous_const)
        have hZ₀_bdd : BddAbove Z₀ := ⟨t₁, fun _ ht ↦ ht.1.2⟩
        set t₀ := sSup Z₀
        have ht₀_mem : t₀ ∈ Z₀ := hZ₀_closed.csSup_mem hZ₀ hZ₀_bdd
        have ht₀_T : t₀ ∈ Icc 0 T := ⟨ht₀_mem.1.1, ht₀_mem.1.2.trans ht₁.2⟩
        have ht₀_edge : (q t₀).1 = |(q t₀).2.1| := by
          have hsq : (q t₀).1 ^ 2 = |(q t₀).2.1| ^ 2 := by rw [sq_abs]; linarith [ht₀_mem.2]
          have hx0 : 0 ≤ (q t₀).1 := (abs_nonneg _).trans (hcone t₀ ht₀_T)
          nlinarith [abs_nonneg (q t₀).2.1]
        have hzt₀ : (q t₀).2.2 = 0 := (hadm.null_edge_properties hε hq0 ht₀_T ht₀_edge).1
        exact ⟨t₀, ht₀_mem.1, by rw [hzt₀, ht₀_edge, firstBoundaryProfile_self_eq_zero],
          fun t ht heq0 ↦
            not_lt_of_ge (le_csSup hZ₀_bdd ⟨⟨ht₀_mem.1.1.trans ht.1.le, ht.2⟩, heq0⟩) ht.1⟩
      · rw [not_nonempty_iff_eq_empty] at hZ₀
        refine ⟨0, ⟨le_rfl, ht₁.1⟩, (abs_le.mp hq0_mem.2).2, fun t ht heq0 ↦ ?_⟩
        have hmemZ : t ∈ Z₀ := ⟨⟨ht.1.le, ht.2⟩, heq0⟩
        rw [hZ₀] at hmemZ; exact hmemZ
    have hstrict_after : ∀ t ∈ Ioc t₀ t₁, |(q t).2.1| < (q t).1 := fun t ht ↦ by
      have htT : t ∈ Icc 0 T := ⟨ht₀.1.trans ht.1.le, ht.2.trans ht₁.2⟩
      have hge : 0 ≤ (q t).1 ^ 2 - (q t).2.1 ^ 2 := by
        have := hcone t htT; rw [← sq_abs (q t).2.1]; nlinarith [abs_nonneg (q t).2.1]
      have hpos := lt_of_le_of_ne hge (Ne.symm (hne_after t ht))
      rw [← sq_abs (q t).2.1] at hpos
      have hx0 : 0 ≤ (q t).1 := (abs_nonneg _).trans (hcone t htT)
      nlinarith [abs_nonneg (q t).2.1]
    have h_sub_all : ∀ a ∈ Ioo t₀ t₁, (q t₁).2.2 - (q a).2.2 ≤
        firstBoundaryProfile ε (q t₁).1 (q t₁).2.1 - firstBoundaryProfile ε (q a).1 (q a).2.1 := by
      intro a ha
      have hid := hadm.profile_sub_z_identity hε ha.2.le
        ⟨ht₀.1.trans ha.1.le, ha.2.le.trans ht₁.2⟩ ht₁
        (fun t ht ↦ hstrict_after t ⟨ha.1.trans_le ht.1, ht.2⟩)
      have hnonneg : 0 ≤ ∫ s in a..t₁, ((1 / 2 : ℝ) *
          ((firstNormalVec ε (q s).1 (q s).2.1).1 * (u s).1 -
            (firstNormalVec ε (q s).1 (q s).2.1).2.1 * (u s).2.1 -
            (firstNormalVec ε (q s).1 (q s).2.1).2.2 * (u s).2.2)) := by
        refine intervalIntegral.integral_nonneg_of_ae_restrict ha.2.le ?_
        rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
        have hae_U_sub := ae_mono (Measure.restrict_mono (Ioc_subset_Ioc
          (ht₀.1.trans ha.1.le) ht₁.2) le_rfl) hadm.ae_mem_U
        filter_upwards [hae_U_sub, ae_restrict_mem measurableSet_Ioc] with s hsU hsIoc
        exact mul_nonneg (by positivity)
          (firstNormalVec_dot_nonneg hε (hstrict_after s ⟨ha.1.trans hsIoc.1, hsIoc.2⟩) hsU)
      linarith
    rcases ht₀.2.eq_or_lt with heq | ht₀_lt
    · exact heq ▸ hle_t₀
    · have hq_sub : ContinuousOn q (Icc t₀ t₁) :=
        hadm.continuousOn_q.mono fun t ht ↦ ⟨ht₀.1.trans ht.1, ht.2.trans ht₁.2⟩
      have hcont_Δ := ((continuousOn_firstBoundaryProfile_heisVec ε).comp hq_sub
        (fun t ht ↦ hcone t ⟨ht₀.1.trans ht.1, ht.2.trans ht₁.2⟩)).sub hq_sub.snd.snd
      have hclosed : IsClosed {t ∈ Icc t₀ t₁ |
          firstBoundaryProfile ε (q t).1 (q t).2.1 - (q t).2.2 ≤
            firstBoundaryProfile ε (q t₁).1 (q t₁).2.1 - (q t₁).2.2} :=
        hcont_Δ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have hsub_Ioo : Ioo t₀ t₁ ⊆ {t ∈ Icc t₀ t₁ | firstBoundaryProfile ε (q t).1 (q t).2.1 -
          (q t).2.2 ≤ firstBoundaryProfile ε (q t₁).1 (q t₁).2.1 - (q t₁).2.2} := fun a ha ↦
        ⟨Ioo_subset_Icc_self ha, by linarith [h_sub_all a ha]⟩
      have ht₀_cl : t₀ ∈ closure (Ioo t₀ t₁) := by
        rw [closure_Ioo ht₀_lt.ne]; exact left_mem_Icc.mpr ht₀_lt.le
      have hlim := (hclosed.closure_subset_iff.mpr hsub_Ioo ht₀_cl).2
      linarith

/-- **Proposition 2 (`prop:invar`, part 1)**: For `0 < ε`, the domain `firstInvariantDomain ε`
is forward-invariant under the first-family Lorentzian control system. -/
theorem isInvariant_firstInvariantDomain {ε T : ℝ} (hε : 0 < ε)
    {q u : ℝ → HeisVec} (hadm : IsAdmissibleTrajectory ε firstControlSet T q u)
    (hq0 : q 0 ∈ firstInvariantDomain ε) :
    ∀ t ∈ Icc 0 T, q t ∈ firstInvariantDomain ε := by
  intro t ht
  have hq0_mem := mem_firstInvariantDomain_iff.mp hq0
  rw [mem_firstInvariantDomain_iff]
  refine ⟨hadm.cone_invariant hq0_mem.1 t ht, abs_le.mpr ⟨?_, ?_⟩⟩
  · have hq0_neg : ((q 0).1, -(q 0).2.1, -(q 0).2.2) ∈ firstInvariantDomain ε := by
      rw [mem_firstInvariantDomain_iff]; simpa [abs_neg] using hq0_mem
    have hneg := hadm.reflect_yz.z_le_profile hε hq0_neg t ht
    dsimp only at hneg
    rw [firstBoundaryProfile_neg_right] at hneg
    linarith
  · exact hadm.z_le_profile hε hq0 t ht

/-- **Proposition 2 (`prop:invar`, part 2)**: For `0 < ε`, the attainable set from `q₀ = (0, 0, 0)`
is contained in `firstInvariantDomain ε`. -/
theorem firstAttainableSet_subset_domain {ε : ℝ} (hε : 0 < ε) :
    firstAttainableSet ε ⊆ firstInvariantDomain ε := by
  rintro q₁ ⟨t₁, q, u, hadm, hq0, rfl⟩
  exact isInvariant_firstInvariantDomain hε hadm
    (by rw [hq0]; exact heisOne_mem_firstInvariantDomain ε) t₁ ⟨hadm.nonneg_time, le_rfl⟩

end Papers.arxiv_2511_19140


