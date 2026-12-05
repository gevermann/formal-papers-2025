module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bayaz Daraby, Asghar Rahimi, Hasan
   Haddadzadeh, "A New Class of Fuzzy Inner Products and Fuzzy Norms over Ordered Intervals",
   arXiv:2512.22253 (v1), https://arxiv.org/abs/2512.22253. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2512_22253.FuzzyStructures
public import «Papers».arxiv_2512_22253.Inequalities
public import «Papers».arxiv_2512_22253.NormAndEquivalence
public import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Fuzzy Norm and Fuzzy Inner Product Realizations and Witnesses

This module constructs the explicit `ℓ²`/`ℓ³` fuzzy norm triple on `ℝ²` from Example 4.1 and
Remark 4.1 of `arXiv:2512.22253v1` (via `EuclideanSpace ℝ (Fin 2)` and `PiLp 3`), gives a
counterexample to the un-squared `(1 - α²)` exponent in the imaginary radicand of the source
formula together with the repaired `FuzzyNorm` triple, provides non-degenerate complex realizations
of `SimpleFuzzyInnerProduct` and `FuzzyInnerProduct` on `ℂ²`, and instantiates joint-hypothesis
non-degeneracy witnesses for the headline theorems of `FuzzyStructures`, `Inequalities`, and
`NormAndEquivalence`.

## Main declarations

- `Papers.«arxiv-2512.22253».l3NormR2`, `l3NormedR2`, `l3NormedSpaceR2`, `l3NormedR2_norm_eq`:
  the `ℓ³` norm on `ℝ²` (`EuclideanSpace ℝ (Fin 2)`) induced from `PiLp 3`.
- `Papers.«arxiv-2512.22253».exampleRawNorm`, `exampleRawNorm_norm_ne`: literal Example 4.1
  formula and counterexample showing `|‖x‖_α| ≠ 3 α² ‖x‖₂ + 2(1 - α²) ‖x‖₃` at `(1, 0)`, `α = 1/2`.
- `Papers.«arxiv-2512.22253».exampleFuzzyNorm`, `norm_exampleFuzzyNorm_eq`,
  `exampleFuzzyNorm_mem_orderedInterval`, `exampleFuzzyNormTriple`,
  `exampleFuzzyNormTriple_nondegenerate`: repaired Example 4.1 / Remark 4.1 `FuzzyNorm` triple on
  `ℝ²` with `2 ‖x‖₃ < 3 ‖x‖₂`.
- `Papers.«arxiv-2512.22253».nondegenerateComplexFuzzyInnerProduct`,
  `nondegenerateComplexFuzzyInnerProductFull`, `toInducedFuzzyNorm_witness`: non-degenerate complex
  realizations on `ℂ²`.
- `Papers.«arxiv-2512.22253».nondegenerate_fuzzy_cauchy_schwarz_witness`,
  `exists_uniform_fuzzy_inner_bound_witness`, `exists_uniform_fuzzy_norm_bound_witness`,
  `slice_isQuasinorm_witness`: joint-hypothesis non-degenerate witnesses for headline inequalities.

## Source correspondence

- Section 4 (`ASLY.tex`, lines 400--436): Example 4.1 and Remark 4.1.

## Formalization notes

- Example 4.1 (`ASLY.tex`, lines 416--423) and Remark 4.1 (line 433) write
  `4 (1 - α²) ‖x‖₃²` instead of `4 (1 - α²)² ‖x‖₃²` in the imaginary radicand while asserting
  `|‖x‖_α| = 3 α² ‖x‖₂ + 2(1 - α²) ‖x‖₃`. Replacing `4(1 - α²)` by `4(1 - α²)²` restores the exact
  convex-combination modulus (`exampleRawNorm_norm_ne`, `norm_exampleFuzzyNorm_eq`, and
  `exampleFuzzyNormTriple`).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_22253

open scoped InnerProductSpace

private lemma norm_inner_self_sq' {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] (x : X) :
    ‖⟪x, x⟫_𝕜‖ = ‖x‖ ^ 2 := by
  rw [← inner_self_re_eq_norm, inner_self_eq_norm_sq]

/-- The `ℓ³` norm on `ℝ²` (`EuclideanSpace ℝ (Fin 2)`). -/
def l3NormR2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (|x 0| ^ (3 : ℝ) + |x 1| ^ (3 : ℝ)) ^ (1 / 3 : ℝ)

lemma l3NormR2_nonneg (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ l3NormR2 x := by
  unfold l3NormR2
  positivity

private def toL3R2 (x : EuclideanSpace ℝ (Fin 2)) : PiLp 3 (fun _ : Fin 2 ↦ ℝ) :=
  (WithLp.equiv 3 (Fin 2 → ℝ)).symm (WithLp.equiv 2 (Fin 2 → ℝ) x)

@[instance_reducible]
private def l3NormInstR2 : Norm (EuclideanSpace ℝ (Fin 2)) where
  norm x := ‖toL3R2 x‖

private theorem l3NormCoreR2 :
    @NormedSpace.Core ℝ (EuclideanSpace ℝ (Fin 2)) _ _ _ l3NormInstR2 :=
  let : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩
  @NormedSpace.Core.mk ℝ (EuclideanSpace ℝ (Fin 2)) _ _ _ l3NormInstR2
    (@SeminormedSpace.Core.mk ℝ (EuclideanSpace ℝ (Fin 2)) _ _ l3NormInstR2 _
      (fun x ↦ norm_nonneg (toL3R2 x))
      (fun c x ↦ norm_smul c (toL3R2 x))
      (fun x y ↦ norm_add_le (toL3R2 x) (toL3R2 y)))
    (fun x ↦ by
      change ‖toL3R2 x‖ = 0 ↔ x = 0
      rw [norm_eq_zero]
      constructor
      · intro h
        ext i
        exact congrFun (congrArg (WithLp.equiv 3 (Fin 2 → ℝ)) h) i
      · intro h
        subst h
        rfl)

/-- The `ℓ³` `NormedAddCommGroup` structure on `ℝ²` (`EuclideanSpace ℝ (Fin 2)`), induced from
`PiLp 3 (fun _ : Fin 2 ↦ ℝ)`. -/
@[instance_reducible]
def l3NormedR2 : NormedAddCommGroup (EuclideanSpace ℝ (Fin 2)) :=
  @NormedAddCommGroup.ofCore ℝ (EuclideanSpace ℝ (Fin 2)) _ _ _ l3NormInstR2 l3NormCoreR2

/-- The `ℓ³` `NormedSpace` structure on `ℝ²` (`EuclideanSpace ℝ (Fin 2)`) compatible with
`l3NormedR2`. -/
@[instance_reducible]
def l3NormedSpaceR2 :
    @NormedSpace ℝ (EuclideanSpace ℝ (Fin 2)) _ l3NormedR2.toSeminormedAddCommGroup :=
  @NormedSpace.ofCore ℝ (EuclideanSpace ℝ (Fin 2)) _
    l3NormedR2.toSeminormedAddCommGroup
    (inferInstance : Module ℝ (EuclideanSpace ℝ (Fin 2))) l3NormCoreR2

lemma l3NormedR2_norm_eq (x : EuclideanSpace ℝ (Fin 2)) :
    @norm (EuclideanSpace ℝ (Fin 2)) l3NormedR2.toNorm x = l3NormR2 x := by
  change ‖toL3R2 x‖ = l3NormR2 x
  rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (3 : ENNReal).toReal), Fin.sum_univ_two]
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, l3NormR2]
  rfl

/-- The paper's literal formula in Example 4.1 (`ASLY.tex`, line 417), which uses `4(1 - α²)`
instead of `4(1 - α²)²` in the imaginary term. -/
def exampleRawNorm (α : Set.Ioc (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  let u := ‖x‖
  let v := l3NormR2 x
  (Real.sqrt (9 * α.1 ^ 4 * u ^ 2 + 5 * α.1 ^ 2 * (1 - α.1 ^ 2) * u * v) : ℂ) +
    Complex.I * (Real.sqrt (4 * (1 - α.1 ^ 2) * v ^ 2 +
      7 * α.1 ^ 2 * (1 - α.1 ^ 2) * u * v) : ℂ)

/-- Counterexample showing that the literal formula in Example 4.1 (`ASLY.tex`, line 417) does not
satisfy `|‖x‖_α| = 3 α² ‖x‖₂ + 2(1 - α²) ‖x‖₃` at `x = (1, 0)` and `α = 1/2`. -/
theorem exampleRawNorm_norm_ne :
    let α : Set.Ioc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    ‖exampleRawNorm α x‖ ≠ 3 * α.1 ^ 2 * ‖x‖ + 2 * (1 - α.1 ^ 2) * l3NormR2 x := by
  intro α x h
  have hx2 : ‖x‖ = 1 := by simp [x]
  have hx3 : l3NormR2 x = 1 := by simp [x, l3NormR2]
  have hsq : ‖exampleRawNorm α x‖ ^ 2 =
      (3 * α.1 ^ 2 * ‖x‖ + 2 * (1 - α.1 ^ 2) * l3NormR2 x) ^ 2 := by
    rw [h]
  have ha : 0 ≤ 9 * α.1 ^ 4 * ‖x‖ ^ 2 + 5 * α.1 ^ 2 * (1 - α.1 ^ 2) * ‖x‖ * l3NormR2 x := by
    rw [hx2, hx3]; norm_num [α]
  have hb : 0 ≤ 4 * (1 - α.1 ^ 2) * l3NormR2 x ^ 2 +
      7 * α.1 ^ 2 * (1 - α.1 ^ 2) * ‖x‖ * l3NormR2 x := by
    rw [hx2, hx3]; norm_num [α]
  have hnorm_sq : ‖exampleRawNorm α x‖ ^ 2 =
      (9 * α.1 ^ 4 * ‖x‖ ^ 2 + 5 * α.1 ^ 2 * (1 - α.1 ^ 2) * ‖x‖ * l3NormR2 x) +
      (4 * (1 - α.1 ^ 2) * l3NormR2 x ^ 2 +
        7 * α.1 ^ 2 * (1 - α.1 ^ 2) * ‖x‖ * l3NormR2 x) := by
    have hre : (exampleRawNorm α x).re =
        Real.sqrt (9 * α.1 ^ 4 * ‖x‖ ^ 2 + 5 * α.1 ^ 2 * (1 - α.1 ^ 2) * ‖x‖ * l3NormR2 x) := by
      simp [exampleRawNorm]
    have him : (exampleRawNorm α x).im =
        Real.sqrt (4 * (1 - α.1 ^ 2) * l3NormR2 x ^ 2 +
          7 * α.1 ^ 2 * (1 - α.1 ^ 2) * ‖x‖ * l3NormR2 x) := by
      simp [exampleRawNorm]
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him, ← sq, ← sq,
      Real.sq_sqrt ha, Real.sq_sqrt hb]
  rw [hnorm_sq, hx2, hx3] at hsq
  norm_num [α] at hsq

/-- Corrected fuzzy norm realization on `ℝ²` (Example 4.1 with `(1 - α²)²` in the imaginary
term): `‖x‖_α = √(9 α⁴ ‖x‖₂² + 5 α²(1 - α²) ‖x‖₂ ‖x‖₃) +
i √(4(1 - α²)² ‖x‖₃² + 7 α²(1 - α²) ‖x‖₂ ‖x‖₃)`. -/
def exampleFuzzyNorm (α : Set.Ioc (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  let u := ‖x‖
  let v := l3NormR2 x
  (Real.sqrt (9 * α.1 ^ 4 * u ^ 2 + 5 * α.1 ^ 2 * (1 - α.1 ^ 2) * u * v) : ℂ) +
    Complex.I * (Real.sqrt (4 * (1 - α.1 ^ 2) ^ 2 * v ^ 2 +
      7 * α.1 ^ 2 * (1 - α.1 ^ 2) * u * v) : ℂ)

/-- Exact modulus identity for the corrected Example 4.1 fuzzy norm:
`|‖x‖_α| = 3 α² ‖x‖₂ + 2(1 - α²) ‖x‖₃`. -/
theorem norm_exampleFuzzyNorm_eq (α : Set.Ioc (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖exampleFuzzyNorm α x‖ = 3 * α.1 ^ 2 * ‖x‖ + 2 * (1 - α.1 ^ 2) * l3NormR2 x := by
  have hα0 : 0 ≤ α.1 := le_of_lt α.2.1
  have hα1 : 0 ≤ 1 - α.1 ^ 2 := by nlinarith [α.2.1, α.2.2]
  have hu : 0 ≤ ‖x‖ := norm_nonneg x
  have hv : 0 ≤ l3NormR2 x := l3NormR2_nonneg x
  have ha : 0 ≤ 9 * α.1 ^ 4 * ‖x‖ ^ 2 + 5 * α.1 ^ 2 * (1 - α.1 ^ 2) * ‖x‖ * l3NormR2 x := by
    positivity
  have hb : 0 ≤ 4 * (1 - α.1 ^ 2) ^ 2 * l3NormR2 x ^ 2 +
      7 * α.1 ^ 2 * (1 - α.1 ^ 2) * ‖x‖ * l3NormR2 x := by
    positivity
  have hrhs : 0 ≤ 3 * α.1 ^ 2 * ‖x‖ + 2 * (1 - α.1 ^ 2) * l3NormR2 x := by positivity
  have hsq : ‖exampleFuzzyNorm α x‖ ^ 2 =
      (3 * α.1 ^ 2 * ‖x‖ + 2 * (1 - α.1 ^ 2) * l3NormR2 x) ^ 2 := by
    have hre : (exampleFuzzyNorm α x).re =
        Real.sqrt (9 * α.1 ^ 4 * ‖x‖ ^ 2 + 5 * α.1 ^ 2 * (1 - α.1 ^ 2) * ‖x‖ * l3NormR2 x) := by
      simp [exampleFuzzyNorm]
    have him : (exampleFuzzyNorm α x).im =
        Real.sqrt (4 * (1 - α.1 ^ 2) ^ 2 * l3NormR2 x ^ 2 +
          7 * α.1 ^ 2 * (1 - α.1 ^ 2) * ‖x‖ * l3NormR2 x) := by
      simp [exampleFuzzyNorm]
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him, ← sq, ← sq,
      Real.sq_sqrt ha, Real.sq_sqrt hb]
    ring
  nlinarith [norm_nonneg (exampleFuzzyNorm α x)]

/-- Convex-combination containment (Remark 4.1): `|‖x‖_α| ∈ [3 ‖x‖₂, 2 ‖x‖₃]_o`. -/
theorem exampleFuzzyNorm_mem_orderedInterval
    (α : Set.Ioc (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖exampleFuzzyNorm α x‖ ∈ orderedInterval (3 * ‖x‖) (2 * l3NormR2 x) := by
  rw [norm_exampleFuzzyNorm_eq, mem_orderedInterval_iff]
  have hα0 : 0 ≤ α.1 ^ 2 := sq_nonneg α.1
  have hα1 : 0 ≤ 1 - α.1 ^ 2 := by nlinarith [α.2.1, α.2.2]
  rcases le_total (3 * ‖x‖) (2 * l3NormR2 x) with hle | hge
  · rw [min_eq_left hle, max_eq_right hle]
    exact ⟨by nlinarith, by nlinarith⟩
  · rw [min_eq_right hge, max_eq_left hge]
    exact ⟨by nlinarith, by nlinarith⟩

/-- Canonical `FuzzyNorm` triple for Example 4.1 / Remark 4.1 on `ℝ²` (`EuclideanSpace ℝ (Fin 2)`),
combining the Euclidean `ℓ²` norm with the `ℓ³` norm `l3NormedR2` and bounds `C_α = 3`, `D_α = 2`.
-/
def exampleFuzzyNormTriple : FuzzyNorm ℝ (EuclideanSpace ℝ (Fin 2)) where
  fnorm := exampleFuzzyNorm
  membership := fun _ ↦ ⟨1, zero_le_one, le_rfl⟩
  lowerBound := fun _ ↦ 3
  upperBound := fun _ ↦ 2
  lowerBound_pos := fun _ ↦ by norm_num
  upperBound_pos := fun _ ↦ by norm_num
  secondNormed := l3NormedR2
  secondNormedSpace := l3NormedSpaceR2
  second_add_eq := fun _ _ ↦ rfl
  second_smul_eq := fun _ _ ↦ rfl
  membership_iff := fun α x ↦ by
    rw [l3NormedR2_norm_eq]
    simp only [mem_levelSet_iff, α.2.2, true_iff]
    exact exampleFuzzyNorm_mem_orderedInterval α x

/-- Non-degeneracy witness for `exampleFuzzyNormTriple` at `α = 1/2` and
`x = EuclideanSpace.single 0 1`, demonstrating the genuinely unordered endpoint interval
`[3 ‖x‖₂, 2 ‖x‖₃]_o = [2, 3]`. -/
theorem exampleFuzzyNormTriple_nondegenerate :
    let α : Set.Ioc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    exampleFuzzyNormTriple.lowerBound α = 3 ∧
      exampleFuzzyNormTriple.upperBound α = 2 ∧
      2 * l3NormR2 x < 3 * ‖x‖ ∧
      ‖exampleFuzzyNormTriple.fnorm α x‖ = 9 / 4 ∧
      (exampleFuzzyNormTriple.fnorm α x).im ≠ 0 := by
  intro α x
  have hx2 : ‖x‖ = 1 := by simp [x]
  have hx3 : l3NormR2 x = 1 := by simp [x, l3NormR2]
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · rw [hx2, hx3]
    norm_num
  · change ‖exampleFuzzyNorm α x‖ = 9 / 4
    rw [norm_exampleFuzzyNorm_eq, hx2, hx3]
    norm_num [α]
  · change (exampleFuzzyNorm α x).im ≠ 0
    have him : (exampleFuzzyNorm α x).im =
        Real.sqrt (4 * (1 - α.1 ^ 2) ^ 2 * l3NormR2 x ^ 2 +
          7 * α.1 ^ 2 * (1 - α.1 ^ 2) * ‖x‖ * l3NormR2 x) := by
      simp [exampleFuzzyNorm]
    rw [him, hx2, hx3]
    have hpos : 0 < 4 * (1 - α.1 ^ 2) ^ 2 * 1 ^ 2 +
        7 * α.1 ^ 2 * (1 - α.1 ^ 2) * 1 * 1 := by
      norm_num [α]
    exact ne_of_gt (Real.sqrt_pos.mpr hpos)

/-- Non-degenerate instantiation of `SimpleFuzzyInnerProduct` on `EuclideanSpace ℂ (Fin 2)` with
`A_α = 1`, `B_α = 2`, and `⟪x, y⟫_α = (1 + α i) ⟪x, y⟫` (genuinely complex and `α`-dependent). -/
def nondegenerateComplexFuzzyInnerProduct :
    SimpleFuzzyInnerProduct ℂ (EuclideanSpace ℂ (Fin 2)) where
  fip α x y := (1 + (α.1 : ℂ) * Complex.I) * ⟪x, y⟫_ℂ
  lowerBound _ := 1
  upperBound _ := 2
  lowerBound_pos _ := zero_lt_one
  lower_le_upper _ := by norm_num
  lower_le α x y := by
    rw [norm_mul, one_mul]
    have h1 : 1 ≤ ‖(1 : ℂ) + (α.1 : ℂ) * Complex.I‖ := by
      have hsq : 1 ≤ ‖(1 : ℂ) + (α.1 : ℂ) * Complex.I‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
          Complex.add_im, Complex.one_im, Complex.mul_im, zero_add]
        nlinarith [α.2.1]
      nlinarith [norm_nonneg ((1 : ℂ) + (α.1 : ℂ) * Complex.I)]
    have h1' := mul_le_mul_of_nonneg_right h1 (norm_nonneg (⟪x, y⟫_ℂ))
    rwa [one_mul] at h1'
  upper_le α x y := by
    rw [norm_mul]
    have h2 : ‖(1 : ℂ) + (α.1 : ℂ) * Complex.I‖ ≤ 2 := by
      have hsq : ‖(1 : ℂ) + (α.1 : ℂ) * Complex.I‖ ^ 2 ≤ 4 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
          Complex.add_im, Complex.one_im, Complex.mul_im, zero_add]
        nlinarith [α.2.1, α.2.2]
      nlinarith [norm_nonneg ((1 : ℂ) + (α.1 : ℂ) * Complex.I)]
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg (⟪x, y⟫_ℂ))

@[instance_reducible]
private def scaledCoreC2 : InnerProductSpace.Core ℂ (EuclideanSpace ℂ (Fin 2)) where
  inner x y := (4 : ℂ) * ⟪x, y⟫_ℂ
  conj_inner_symm x y := by
    simp only [map_mul, inner_conj_symm, Complex.conj_ofNat]
  re_inner_nonneg x := by
    change 0 ≤ ((4 : ℂ) * ⟪x, x⟫_ℂ).re
    rw [Complex.mul_re]
    simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    exact mul_nonneg (by norm_num) (inner_self_nonneg (𝕜 := ℂ) (x := x))
  definite x h := by
    have h4 : (4 : ℂ) ≠ 0 := by norm_num
    have hxx : ⟪x, x⟫_ℂ = 0 := (mul_eq_zero.mp h).resolve_left h4
    exact inner_self_eq_zero.mp hxx
  add_left x y z := by
    rw [inner_add_left, mul_add]
  smul_left x y r := by
    rw [inner_smul_left, mul_left_comm]

/-- Non-degenerate instantiation of `FuzzyInnerProduct` on `EuclideanSpace ℂ (Fin 2)` with
distinct classical inner products `⟪x, y⟫'` and `⟪x, y⟫'' = 4 ⟪x, y⟫'`, bounds `A_α = 2`, `B_α = 1`,
and `⟪x, y⟫_α = (2 + α i) ⟪x, y⟫'`. -/
def nondegenerateComplexFuzzyInnerProductFull :
    FuzzyInnerProduct ℂ (EuclideanSpace ℂ (Fin 2)) where
  fip α x y := (2 + (α.1 : ℂ) * Complex.I) * ⟪x, y⟫_ℂ
  membership := fun _ ↦ ⟨1, zero_le_one, le_rfl⟩
  lowerBound := fun _ ↦ 2
  upperBound := fun _ ↦ 1
  lowerBound_pos := fun _ ↦ by norm_num
  upperBound_pos := fun _ ↦ zero_lt_one
  secondNormed :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℂ (EuclideanSpace ℂ (Fin 2)) _ _ _ scaledCoreC2
  secondInner :=
    @InnerProductSpace.ofCore ℂ (EuclideanSpace ℂ (Fin 2)) _ _ _ scaledCoreC2.toCore
  second_add_eq := fun _ _ ↦ rfl
  second_smul_eq := fun _ _ ↦ rfl
  membership_iff := fun α x y ↦ by
    simp only [mem_levelSet_iff, α.2.2, true_iff, mem_orderedInterval_iff]
    have hsec : ‖@inner ℂ (EuclideanSpace ℂ (Fin 2))
        (@InnerProductSpace.ofCore ℂ (EuclideanSpace ℂ (Fin 2)) _ _ _
          scaledCoreC2.toCore).toInner x y‖ = 4 * ‖⟪x, y⟫_ℂ‖ := by
      change ‖(4 : ℂ) * ⟪x, y⟫_ℂ‖ = 4 * ‖⟪x, y⟫_ℂ‖
      rw [norm_mul]
      norm_num
    rw [hsec, ← mul_assoc, one_mul]
    have hlow : 2 ≤ ‖(2 : ℂ) + (α.1 : ℂ) * Complex.I‖ := by
      have hsq : 4 ≤ ‖(2 : ℂ) + (α.1 : ℂ) * Complex.I‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
          Complex.add_im, Complex.im_ofNat, Complex.mul_im, zero_add]
        nlinarith [α.2.1]
      nlinarith [norm_nonneg ((2 : ℂ) + (α.1 : ℂ) * Complex.I)]
    have hupp : ‖(2 : ℂ) + (α.1 : ℂ) * Complex.I‖ ≤ 4 := by
      have hsq : ‖(2 : ℂ) + (α.1 : ℂ) * Complex.I‖ ^ 2 ≤ 16 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
          Complex.add_im, Complex.im_ofNat, Complex.mul_im, zero_add]
        nlinarith [α.2.1, α.2.2]
      nlinarith [norm_nonneg ((2 : ℂ) + (α.1 : ℂ) * Complex.I)]
    have h1 : 2 * ‖⟪x, y⟫_ℂ‖ ≤ ‖((2 : ℂ) + (α.1 : ℂ) * Complex.I) * ⟪x, y⟫_ℂ‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hlow (norm_nonneg _)
    have h2 : ‖((2 : ℂ) + (α.1 : ℂ) * Complex.I) * ⟪x, y⟫_ℂ‖ ≤ 4 * ‖⟪x, y⟫_ℂ‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hupp (norm_nonneg _)
    have h24 : 2 * ‖⟪x, y⟫_ℂ‖ ≤ 4 * ‖⟪x, y⟫_ℂ‖ := by linarith [norm_nonneg (⟪x, y⟫_ℂ)]
    rw [min_eq_left h24, max_eq_right h24]
    exact ⟨h1, h2⟩

/-- Non-degenerate witness instantiating `FuzzyInnerProduct.toInducedFuzzyNorm` on
`nondegenerateComplexFuzzyInnerProductFull` at `α = 1/2` and `x = EuclideanSpace.single 0 1`. -/
theorem toInducedFuzzyNorm_witness :
    let α : Set.Ioc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    let x : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    ∃ N : FuzzyNorm ℂ (EuclideanSpace ℂ (Fin 2)),
      N.lowerBound α = Real.sqrt 2 ∧
      N.upperBound α = 1 ∧
      N.fnorm α x ≠ 0 ∧
      (N.fnorm α x).im ≠ 0 := by
  intro α x
  obtain ⟨N, hfnorm, _, hlow, hupp, _⟩ :=
    nondegenerateComplexFuzzyInnerProductFull.toInducedFuzzyNorm
  have hsq : (N.fnorm α x) ^ 2 = 2 + (1 / 2 : ℂ) * Complex.I := by
    rw [hfnorm, inducedFuzzyNorm_sq]
    change (2 + (α.1 : ℂ) * Complex.I) * ⟪x, x⟫_ℂ = 2 + (1 / 2 : ℂ) * Complex.I
    have hxx : ⟪x, x⟫_ℂ = 1 := by simp [x]
    rw [hxx, mul_one]
    norm_num [α]
  refine ⟨N, ?_, ?_, ?_, ?_⟩
  · rw [hlow]
    rfl
  · rw [hupp]
    change Real.sqrt 1 = 1
    exact Real.sqrt_one
  · intro h0
    have h0sq : ((N.fnorm α x) ^ 2).re = 0 := by simp [h0]
    rw [hsq] at h0sq
    norm_num at h0sq
  · intro him
    have himsq : ((N.fnorm α x) ^ 2).im = 0 := by
      rw [sq, Complex.mul_im, him]
      ring
    rw [hsq] at himsq
    norm_num at himsq

/-- Non-degenerate witness instantiating `SimpleFuzzyInnerProduct.fuzzy_cauchy_schwarz` on
`nondegenerateComplexFuzzyInnerProduct` at `α = 1/2` and `x = y = (1, 0) ∈ ℂ²` with strictly
positive fuzzy inner product norm `0 < |⟪x, x⟫_α|`. -/
theorem nondegenerate_fuzzy_cauchy_schwarz_witness :
    let F := nondegenerateComplexFuzzyInnerProduct
    let α : Set.Ioc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    let x : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    0 < ‖F.fip α x x‖ ∧
      ‖F.fip α x x‖ ≤
        (F.upperBound α / F.lowerBound α) *
          ‖inducedFuzzyNorm F.fip α x * inducedFuzzyNorm F.fip α x‖ := by
  intro F α x
  refine ⟨?_, F.fuzzy_cauchy_schwarz α x x⟩
  have hx : ‖x‖ = 1 := by simp [x]
  have hlo : F.lowerBound α * ‖⟪x, x⟫_ℂ‖ ≤ ‖F.fip α x x‖ := F.lower_le α x x
  rw [norm_inner_self_sq', hx] at hlo
  have hA : 0 < F.lowerBound α := F.lowerBound_pos α
  linarith

/-- Joint-hypothesis witness for `SimpleFuzzyInnerProduct.exists_uniform_fuzzy_inner_bound` on
`nondegenerateComplexFuzzyInnerProduct` with `M = 2` and nonzero `‖F.fip α x x‖`. -/
theorem exists_uniform_fuzzy_inner_bound_witness :
    let F := nondegenerateComplexFuzzyInnerProduct
    let α : Set.Ioc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    let x : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    BddAbove (Set.range (fun β : Set.Ioc (0 : ℝ) 1 ↦ F.upperBound β / F.lowerBound β)) ∧
      (⨆ β : Set.Ioc (0 : ℝ) 1, F.upperBound β / F.lowerBound β) = 2 ∧
      0 < ‖F.fip α x x‖ ∧
      ∃ M : ℝ, 1 ≤ M ∧
        ∀ (β : Set.Ioc (0 : ℝ) 1) (k : ℂ) (u v w : EuclideanSpace ℂ (Fin 2)),
          ((‖k‖ / M) * ‖F.fip β u v‖ ≤ ‖F.fip β (k • u) v‖ ∧
            ‖F.fip β (k • u) v‖ ≤ ‖k‖ * M * ‖F.fip β u v‖) ∧
          ((‖k‖ / M) * ‖F.fip β u v‖ ≤ ‖F.fip β u (k • v)‖ ∧
            ‖F.fip β u (k • v)‖ ≤ ‖k‖ * M * ‖F.fip β u v‖) ∧
          ((‖k‖ / M) * ‖F.fip β v u‖ ≤ ‖F.fip β (k • u) v‖ ∧
            ‖F.fip β (k • u) v‖ ≤ ‖k‖ * M * ‖F.fip β v u‖) ∧
          ((‖k‖ / M) * ‖F.fip β v u‖ ≤ ‖F.fip β u (k • v)‖ ∧
            ‖F.fip β u (k • v)‖ ≤ ‖k‖ * M * ‖F.fip β v u‖) ∧
          ((1 / M) * ‖F.fip β u (k • v)‖ ≤ ‖F.fip β (k • u) v‖ ∧
            ‖F.fip β (k • u) v‖ ≤ M * ‖F.fip β u (k • v)‖) ∧
          ((1 / M) * ‖F.fip β (k • u) v‖ ≤ ‖F.fip β u (k • v)‖ ∧
            ‖F.fip β u (k • v)‖ ≤ M * ‖F.fip β (k • u) v‖) ∧
          ((1 / M) * ‖F.fip β (k • v) u‖ ≤ ‖F.fip β (k • u) v‖ ∧
            ‖F.fip β (k • u) v‖ ≤ M * ‖F.fip β (k • v) u‖) ∧
          ((1 / M) * ‖F.fip β (k • v) u‖ ≤ ‖F.fip β u (k • v)‖ ∧
            ‖F.fip β u (k • v)‖ ≤ M * ‖F.fip β (k • v) u‖) ∧
          (‖F.fip β (k • u + w) v‖ ≤ M * (‖k‖ * ‖F.fip β u v‖ + ‖F.fip β w v‖)) ∧
          (‖F.fip β u (k • v + w)‖ ≤ M * (‖k‖ * ‖F.fip β u v‖ + ‖F.fip β u w‖)) := by
  intro F α x
  have hconst :
      (fun β : Set.Ioc (0 : ℝ) 1 ↦ F.upperBound β / F.lowerBound β) = fun _ ↦ (2 : ℝ) := by
    ext β
    change (2 : ℝ) / 1 = 2
    norm_num
  have hbdd :
      BddAbove (Set.range (fun β : Set.Ioc (0 : ℝ) 1 ↦ F.upperBound β / F.lowerBound β)) := by
    rw [hconst]
    exact ⟨2, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
  have hsup : (⨆ β : Set.Ioc (0 : ℝ) 1, F.upperBound β / F.lowerBound β) = 2 := by
    rw [hconst]
    exact ciSup_const
  have hpos : 0 < ‖F.fip α x x‖ := by
    have hx : ‖x‖ = 1 := by simp [x]
    have hlo : F.lowerBound α * ‖⟪x, x⟫_ℂ‖ ≤ ‖F.fip α x x‖ := F.lower_le α x x
    rw [norm_inner_self_sq', hx] at hlo
    have hA : 0 < F.lowerBound α := F.lowerBound_pos α
    linarith
  exact ⟨hbdd, hsup, hpos, F.exists_uniform_fuzzy_inner_bound hbdd⟩

/-- Joint-hypothesis witness instantiating `SimpleFuzzyNorm.exists_uniform_fuzzy_norm_bound`
on the induced simplified fuzzy norm of `nondegenerateComplexFuzzyInnerProduct`. -/
theorem exists_uniform_fuzzy_norm_bound_witness :
    let F := nondegenerateComplexFuzzyInnerProduct
    let N := F.toSimpleFuzzyNorm
    let α : Set.Ioc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    let x : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    0 < ⨅ β : Set.Ioc (0 : ℝ) 1, N.lowerBound β / N.upperBound β ∧
      0 < ‖N.fnorm α x‖ ∧
      ∃ L : ℝ, 1 ≤ L ∧
        ∀ (β : Set.Ioc (0 : ℝ) 1) (k : ℂ) (u v : EuclideanSpace ℂ (Fin 2)),
          ((‖k‖ / L) * ‖N.fnorm β u‖ ≤ ‖N.fnorm β (k • u)‖ ∧
            ‖N.fnorm β (k • u)‖ ≤ ‖k‖ * L * ‖N.fnorm β u‖) ∧
          ‖N.fnorm β (k • u + v)‖ ≤ L * (‖k‖ * ‖N.fnorm β u‖ + ‖N.fnorm β v‖) := by
  intro F N α x
  have hinf : 0 < ⨅ β : Set.Ioc (0 : ℝ) 1, N.lowerBound β / N.upperBound β := by
    have hconst : (fun β : Set.Ioc (0 : ℝ) 1 ↦ N.lowerBound β / N.upperBound β) =
        fun _ ↦ 1 / Real.sqrt 2 := by
      ext β
      simp only [N, SimpleFuzzyInnerProduct.toSimpleFuzzyNorm_lowerBound,
        SimpleFuzzyInnerProduct.toSimpleFuzzyNorm_upperBound]
      change Real.sqrt 1 / Real.sqrt 2 = 1 / Real.sqrt 2
      rw [Real.sqrt_one]
    rw [hconst, ciInf_const]
    positivity
  have hpos : 0 < ‖N.fnorm α x‖ := by
    have hlo : N.lowerBound α * ‖x‖ ≤ ‖N.fnorm α x‖ := N.lower_le α x
    rw [show ‖x‖ = 1 by simp [x], mul_one] at hlo
    exact lt_of_lt_of_le (N.lowerBound_pos α) hlo
  exact ⟨hinf, hpos, N.exists_uniform_fuzzy_norm_bound hinf⟩

/-- Joint-hypothesis witness instantiating `SimpleFuzzyNorm.slice_isQuasinorm_of_eq_bounds` on
`ℝ²` with `fnorm α x := ((2 * ‖x‖ : ℝ) : ℂ)` (`lowerBound = upperBound = 2`) and unit vector
witness `‖EuclideanSpace.single 0 (1 : ℝ)‖ = 1`. -/
theorem slice_isQuasinorm_witness :
    let N : SimpleFuzzyNorm ℝ (EuclideanSpace ℝ (Fin 2)) :=
      { fnorm := fun _ x ↦ ((2 * ‖x‖ : ℝ) : ℂ)
        lowerBound := fun _ ↦ 2
        upperBound := fun _ ↦ 2
        lowerBound_pos := fun _ ↦ by norm_num
        lower_le_upper := fun _ ↦ le_rfl
        lower_le := fun _ x ↦ by simp
        upper_le := fun _ x ↦ by simp }
    let α : Set.Ioc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    IsQuasinorm (EuclideanSpace ℝ (Fin 2)) (fun x ↦ ‖N.fnorm α x‖) ∧
      ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  intro N α
  exact ⟨N.slice_isQuasinorm_of_eq_bounds α rfl, by simp⟩

end Papers.arxiv_2512_22253
