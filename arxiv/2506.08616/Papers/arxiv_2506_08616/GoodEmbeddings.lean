module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Fageot, Peva Blanchard, Gilles
   Bareilles, Lê-Nguyên Hoang, "Generalizing while preserving monotonicity in comparison-based
   preference learning models", arXiv:2506.08616, https://arxiv.org/abs/2506.08616. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Papers.arxiv_2506_08616.Laplacian

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Low-Dimensional Characterizations, Concatenation Counterexamples, and Identity Augmentation

Complete formalization under standard Lean axioms of the structural characterizations,
concatenation counterexamples, and asymptotic identity-augmentation results for good feature
embeddings in linear Generalized Bradley–Terry (GBT) models:

1. **Two alternatives (`A = 2`)**: `twoByTwoSymm`, `2 × 2` Laplacian classification, explicit
   resolvent formula for `(1 + X * Y)⁻¹ * X`, Gram-matrix goodness `-√(a * b) ≤ c ≤ min a b`,
   Euclidean inner-product characterization, and repaired cosine/Euclidean-angle equivalences.
2. **Single feature (`D = 1`)**: Sherman–Morrison rank-one identity, pairwise sign/equality
   characterization, three-value `{u, -v, 0}` (`u, v > 0`) characterization, and block-permutation
   factorization on `Fin A`.
3. **Concatenation counterexamples**: explicit `A = 3` (`D = 1`) good embeddings and `A = 5`
   (`D = 3`) one-hot encodings whose row-stacked concatenations fail to be good.
4. **Asymptotic identity concatenation**: doubly stochastic Frobenius contraction of `(1 + Y)⁻¹`,
   perturbation bound for `M(1 + (1 / μ) • X, Y) - (1 + Y)⁻¹`, counterexample to the unscaled
   `λ` vs `λ²` exponent in `[I, x / λ]ᵀ`, and sharp `Y`-goodness theorems for `[I, x / √λ]ᵀ` and
   `[I, x / λ]ᵀ`.

## Main declarations

- `twoByTwoSymm`, `posSemidef_twoByTwoSymm_iff`, `isLaplacian_fin2_iff`,
  `inv_one_add_twoByTwoSymm_mul_smul_edgeLaplacian_mul`, `isGoodGram_twoByTwoSymm_iff`,
  `isGoodEmbedding_of_gramMatrix_eq_twoByTwoSymm_iff`,
  `exists_goodEmbedding_gramMatrix_eq_twoByTwoSymm_iff`.
- `embeddingCol`, `criticalGoodAngle`, `isGoodEmbedding_fin2_iff`,
  `isGoodEmbedding_fin2_iff_forall_pair`, `isGoodEmbedding_fin2_iff_cosine_le`,
  `isGoodEmbedding_fin2_iff_criticalGoodAngle_le_angle`,
  `counterexample_literal_angle_equal_cols`, `counterexample_literal_angle_collinear_unequal`,
  `counterexample_euclidean_angle_le_orthogonal`.
- `dimOneBlockRow`, `isGoodEmbedding_dim_one_iff_pairwise`, `isGoodEmbedding_dim_one_iff`,
  `isGoodEmbedding_dim_one_fin_iff_blockPerm`.
- `counterexampleGoodEmb1`, `counterexampleGoodEmb2`, `counterexampleLaplacian3`,
  `exists_goodEmbeddings_stack_not_good`, `counterexampleOneHot1`, `counterexampleOneHot2`,
  `counterexampleLaplacian5`, `exists_oneHotEncodings_stack_not_good`.
- `counterexample_literal_asymptotic_delta`, `isGoodGramFor_one_add_inv_smul_of_lt`,
  `isGoodFor_stackEmbeddings_one_inv_sqrt_smul`, `isGoodFor_stackEmbeddings_one_inv_smul_of_lt_sq`,
  `isGoodFor_stackEmbeddings_one_inv_smul_of_norm_lt`.

## Source correspondence

- `app_A2D1.tex` (lines 10–71): `twoByTwoSymm`, `isGoodEmbedding_fin2_iff`,
  `isGoodEmbedding_fin2_iff_criticalGoodAngle_le_angle`, `isGoodEmbedding_dim_one_iff`,
  `isGoodEmbedding_dim_one_fin_iff_blockPerm`.
- `app_counterexamples.tex` (lines 4–86): `exists_goodEmbeddings_stack_not_good`,
  `exists_oneHotEncodings_stack_not_good`.
- `app_XproofI.tex` (lines 5–61): `isGoodGramFor_one_add_inv_smul_of_lt`,
  `isGoodFor_stackEmbeddings_one_inv_sqrt_smul`, `isGoodFor_stackEmbeddings_one_inv_smul_of_lt_sq`.

## Formalization Notes

- In `app_A2D1.tex` (lines 47–49, `arXiv:2506.08616`), line 49 defines
  `θ(x_a, x_b) = (x_aᵀ x_b) / (‖x_a‖ ‖x_b‖)` (the cosine of the Euclidean angle) and line 47
  writes `θ(x_a, x_b) ≤ θ_0(‖x_a‖, ‖x_b‖) = arccos(min(‖x_a‖ / ‖x_b‖, ‖x_b‖ / ‖x_a‖))`. Because
  `arccos` is strictly decreasing on `[-1, 1]`, goodness on nonzero columns is equivalent to the
  cosine upper bound `(x_aᵀ x_b) / (‖x_a‖ ‖x_b‖) ≤ min(‖x_a‖ / ‖x_b‖, ‖x_b‖ / ‖x_a‖)` and to the
  reversed angle lower bound `angle(x_a, x_b) ≥ θ_0(‖x_a‖, ‖x_b‖)`. Both literal readings are
  refuted (`counterexample_literal_angle_equal_cols`,
  `counterexample_literal_angle_collinear_unequal`,
  `counterexample_euclidean_angle_le_orthogonal`), and both repaired equivalences are proved.
- In `app_XproofI.tex` (lines 6–11 and 22–24, `arXiv:2506.08616`), `x_λ = [I, x / λ]ᵀ` has Gram
  matrix `I + X / λ²`, whereas lines 22–24 analyze `I + X / λ` under linear threshold
  `λ > 3 √A ‖xᵀ x‖ / DiagDom(σ² Y)` (with unbound `σ`, and `DiagDom(Y)` in lines 59–60). When
  `‖xᵀ x‖_F ≪ 1`, `counterexample_literal_asymptotic_delta` refutes `[I, x / λ]ᵀ` under the linear
  threshold even for `σ = 1`; both `[I, x / √λ]ᵀ` (linear in `λ`) and `[I, x / λ]ᵀ` (in `λ²`) are
  proved in full generality.
-/

@[expose] public section

open Matrix Real
open scoped RealInnerProductSpace

namespace Papers.arxiv_2506_08616

/-! ### 1. Good embeddings for `A = 2`: `2 × 2` Gram matrices and angular geometry -/

section TwoByTwoGram

/-- Symmetric `2 × 2` real matrix `[[a, c], [c, b]]` with diagonal entries `a, b` and off-diagonal
entry `c`. -/
def twoByTwoSymm (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦ if i = 0 then (if j = 0 then a else c) else (if j = 0 then c else b)
/-- Definitional expansion of `twoByTwoSymm`. -/
theorem twoByTwoSymm_def (a b c : ℝ) : twoByTwoSymm a b c =
    fun i j ↦ if i = 0 then (if j = 0 then a else c) else (if j = 0 then c else b) := rfl
/-- Entry `(0, 0)` of `twoByTwoSymm a b c` equals `a`. -/
@[simp, grind =] theorem twoByTwoSymm_apply_zero_zero (a b c : ℝ) :
    twoByTwoSymm a b c 0 0 = a := rfl
/-- Entry `(0, 1)` of `twoByTwoSymm a b c` equals `c`. -/
@[simp, grind =] theorem twoByTwoSymm_apply_zero_one (a b c : ℝ) :
    twoByTwoSymm a b c 0 1 = c := rfl
/-- Entry `(1, 0)` of `twoByTwoSymm a b c` equals `c`. -/
@[simp, grind =] theorem twoByTwoSymm_apply_one_zero (a b c : ℝ) :
    twoByTwoSymm a b c 1 0 = c := rfl
/-- Entry `(1, 1)` of `twoByTwoSymm a b c` equals `b`. -/
@[simp, grind =] theorem twoByTwoSymm_apply_one_one (a b c : ℝ) :
    twoByTwoSymm a b c 1 1 = b := rfl
/-- `twoByTwoSymm a b c` is symmetric for all `a, b, c : ℝ`. -/
theorem isSymm_twoByTwoSymm (a b c : ℝ) : (twoByTwoSymm a b c).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
/-- Determinant formula `(twoByTwoSymm a b c).det = a * b - c ^ 2`. -/
theorem det_twoByTwoSymm (a b c : ℝ) : (twoByTwoSymm a b c).det = a * b - c ^ 2 := by
  rw [Matrix.det_fin_two]; simp; ring

private lemma dotProduct_twoByTwoSymm_mulVec (a b c : ℝ) (v : Fin 2 → ℝ) :
    v ⬝ᵥ (twoByTwoSymm a b c *ᵥ v) = a * v 0 ^ 2 + 2 * c * v 0 * v 1 + b * v 1 ^ 2 := by
  simp only [dotProduct, mulVec, Fin.sum_univ_two, twoByTwoSymm_apply_zero_zero,
    twoByTwoSymm_apply_zero_one, twoByTwoSymm_apply_one_zero, twoByTwoSymm_apply_one_one]; ring

/-- `twoByTwoSymm a b c` is positive semidefinite if and only if `0 ≤ a`, `0 ≤ b`, and
`c ^ 2 ≤ a * b`. -/
theorem posSemidef_twoByTwoSymm_iff {a b c : ℝ} :
    (twoByTwoSymm a b c).PosSemidef ↔ 0 ≤ a ∧ 0 ≤ b ∧ c ^ 2 ≤ a * b := by
  constructor
  · intro hX
    have hq : ∀ t s : ℝ, 0 ≤ a * t ^ 2 + 2 * c * t * s + b * s ^ 2 := fun t s ↦ by
      have hv : 0 ≤ (![t, s] : Fin 2 → ℝ) ⬝ᵥ (twoByTwoSymm a b c *ᵥ ![t, s]) := by
        simpa using hX.dotProduct_mulVec_nonneg ![t, s]
      rw [dotProduct_twoByTwoSymm_mulVec] at hv; simpa using hv
    have ha : 0 ≤ a := by simpa using hq 1 0
    have hb : 0 ≤ b := by simpa using hq 0 1
    refine ⟨ha, hb, ?_⟩
    rcases eq_or_lt_of_le ha with rfl | hapos
    · by_contra! hc2
      have hc0 : c ≠ 0 := fun hc ↦ by simp [hc] at hc2
      have hbad := hq (-(b + 1) / (2 * c)) 1
      have hcalc : (0 : ℝ) * (-(b + 1) / (2 * c)) ^ 2 +
          2 * c * (-(b + 1) / (2 * c)) * 1 + b * 1 ^ 2 = -1 := by field_simp [hc0]; ring
      linarith
    · nlinarith [hq (-c) a]
  · rintro ⟨ha, hb, hcab⟩
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr (isSymm_twoByTwoSymm a b c)) fun v ↦ ?_
    change 0 ≤ v ⬝ᵥ (twoByTwoSymm a b c *ᵥ v); rw [dotProduct_twoByTwoSymm_mulVec]
    rcases eq_or_lt_of_le ha with rfl | hapos
    · have hc0 : c = 0 := by nlinarith [sq_nonneg c]
      subst hc0; nlinarith [sq_nonneg (v 1)]
    · have hid : a * (a * v 0 ^ 2 + 2 * c * v 0 * v 1 + b * v 1 ^ 2) =
          (a * v 0 + c * v 1) ^ 2 + (a * b - c ^ 2) * v 1 ^ 2 := by ring
      have hnonneg : 0 ≤ (a * v 0 + c * v 1) ^ 2 + (a * b - c ^ 2) * v 1 ^ 2 :=
        add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hcab) (sq_nonneg _))
      nlinarith

private lemma neg_sqrt_le_of_sq_le_mul {a b c : ℝ} (hcab : c ^ 2 ≤ a * b) :
    -Real.sqrt (a * b) ≤ c := by
  refine neg_le_of_abs_le ?_; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcab

private lemma sq_le_mul_of_bounds {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlow : -Real.sqrt (a * b) ≤ c) (hhigh : c ≤ min a b) : c ^ 2 ≤ a * b := by
  by_cases hc : 0 ≤ c
  · calc c ^ 2 = c * c := sq c
      _ ≤ a * b := mul_le_mul (hhigh.trans (min_le_left a b)) (hhigh.trans (min_le_right a b)) hc ha
  · push Not at hc
    have hsq : (-c) ^ 2 ≤ (Real.sqrt (a * b)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    rwa [neg_sq, Real.sq_sqrt (mul_nonneg ha hb)] at hsq

/-- Classification of `2 × 2` Laplacian matrices: `Y : Matrix (Fin 2) (Fin 2) ℝ` is Laplacian if
and only if `Y = δ • edgeLaplacian 0 1` for some `δ ≥ 0`. -/
theorem isLaplacian_fin2_iff {Y : Matrix (Fin 2) (Fin 2) ℝ} :
    IsLaplacian Y ↔ ∃ δ : ℝ, 0 ≤ δ ∧ Y = δ • edgeLaplacian 0 1 := by
  constructor
  · intro hY
    refine ⟨Y 0 0, hY.diag_nonneg 0, ?_⟩
    have hrow0 : Y 0 0 + Y 0 1 = 0 := by simpa [Fin.sum_univ_two] using hY.rowSum_eq_zero 0
    have hrow1 : Y 1 0 + Y 1 1 = 0 := by simpa [Fin.sum_univ_two] using hY.rowSum_eq_zero 1
    have hsym : Y 1 0 = Y 0 1 := hY.apply_symm 1 0
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.smul_apply, edgeLaplacian_apply,
        diffVec_apply, ↓reduceIte, zero_ne_one, one_ne_zero, sub_zero, zero_sub, smul_eq_mul,
        mul_one, mul_neg, neg_neg] <;> linarith
  · rintro ⟨δ, hδ, rfl⟩; exact (isLaplacian_edgeLaplacian (0 : Fin 2) 1).smul hδ

/-- Explicit resolvent formula for `(1 + X * (δ • edgeLaplacian 0 1))⁻¹ * X` when
`X = twoByTwoSymm a b c` is positive semidefinite and `0 ≤ δ`. -/
theorem inv_one_add_twoByTwoSymm_mul_smul_edgeLaplacian_mul {a b c δ : ℝ}
    (hX : (twoByTwoSymm a b c).PosSemidef) (hδ : 0 ≤ δ) :
    (1 + twoByTwoSymm a b c * (δ • edgeLaplacian 0 1))⁻¹ * twoByTwoSymm a b c =
      (1 / (1 + δ * (a + b - 2 * c))) •
        twoByTwoSymm (a + δ * (a * b - c ^ 2)) (b + δ * (a * b - c ^ 2))
          (c + δ * (a * b - c ^ 2)) := by
  obtain ⟨ha, hb, hcab⟩ := posSemidef_twoByTwoSymm_iff.mp hX
  have hab2c : 0 ≤ a + b - 2 * c := by
    by_cases hc : c ≤ 0
    · linarith
    · push Not at hc
      have h4 : (2 * c) ^ 2 ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
      nlinarith [sq_nonneg (a + b - 2 * c)]
  set d : ℝ := 1 + δ * (a + b - 2 * c)
  have hd_ne : d ≠ 0 := (by positivity : 0 < d).ne'
  set X := twoByTwoSymm a b c; set Y := δ • edgeLaplacian (0 : Fin 2) 1
  have hdet : IsUnit (1 + X * Y).det :=
    (isUnit_iff_isUnit_det _).mp
      (isUnit_one_add_mul_of_isLaplacian hX ((isLaplacian_edgeLaplacian 0 1).smul hδ))
  set M := (1 / d) •
    twoByTwoSymm (a + δ * (a * b - c ^ 2)) (b + δ * (a * b - c ^ 2)) (c + δ * (a * b - c ^ 2))
  have hmul : (1 + X * Y) * M = X := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [X, Y, M, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
        twoByTwoSymm_apply_zero_zero, twoByTwoSymm_apply_zero_one, twoByTwoSymm_apply_one_zero,
        twoByTwoSymm_apply_one_one, edgeLaplacian_apply, diffVec_apply, ↓reduceIte, zero_ne_one,
        one_ne_zero]; field_simp [hd_ne]; dsimp only [d]; ring)
  calc (1 + X * Y)⁻¹ * X = (1 + X * Y)⁻¹ * ((1 + X * Y) * M) := by rw [hmul]
    _ = M := nonsing_inv_mul_cancel_left _ _ hdet

/-- A `2 × 2` symmetric matrix `twoByTwoSymm a b c` is a good Gram matrix if and only if
`0 ≤ a`, `0 ≤ b`, `-√(a * b) ≤ c`, and `c ≤ min a b`. -/
theorem isGoodGram_twoByTwoSymm_iff {a b c : ℝ} :
    IsGoodGram (twoByTwoSymm a b c) ↔
      0 ≤ a ∧ 0 ≤ b ∧ -Real.sqrt (a * b) ≤ c ∧ c ≤ min a b := by
  rw [isGoodGram_def]
  constructor
  · rintro ⟨hX, hgood⟩
    obtain ⟨ha, hb, hcab⟩ := posSemidef_twoByTwoSymm_iff.mp hX
    have h0 := hgood 0 isLaplacian_zero
    rw [isGoodGramFor_def, Matrix.mul_zero, add_zero, inv_one, Matrix.one_mul,
      isMaxDiagDominant_def] at h0
    exact ⟨ha, hb, neg_sqrt_le_of_sq_le_mul hcab,
      le_min (by simpa using h0 0 1) (by simpa using h0 1 0)⟩
  · rintro ⟨ha, hb, hlow, hhigh⟩
    have hcab : c ^ 2 ≤ a * b := sq_le_mul_of_bounds ha hb hlow hhigh
    have hX : (twoByTwoSymm a b c).PosSemidef := posSemidef_twoByTwoSymm_iff.mpr ⟨ha, hb, hcab⟩
    refine ⟨hX, fun Y hY ↦ ?_⟩
    obtain ⟨δ, hδ, rfl⟩ := isLaplacian_fin2_iff.mp hY
    rw [isGoodGramFor_def, inv_one_add_twoByTwoSymm_mul_smul_edgeLaplacian_mul hX hδ,
      isMaxDiagDominant_def]
    have hab2c : 0 ≤ a + b - 2 * c := by
      by_cases hc : c ≤ 0
      · linarith
      · push Not at hc
        have h4 : (2 * c) ^ 2 ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
        nlinarith [sq_nonneg (a + b - 2 * c)]
    have hd_pos : 0 < 1 / (1 + δ * (a + b - 2 * c)) := by positivity
    have hca : c ≤ a := hhigh.trans (min_le_left a b)
    have hcb : c ≤ b := hhigh.trans (min_le_right a b)
    intro i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.smul_apply, smul_eq_mul,
        twoByTwoSymm_apply_zero_zero, twoByTwoSymm_apply_zero_one, twoByTwoSymm_apply_one_zero,
        twoByTwoSymm_apply_one_one, le_refl]
    · exact mul_le_mul_of_nonneg_left (by linarith) hd_pos.le
    · exact mul_le_mul_of_nonneg_left (by linarith) hd_pos.le

/-- **Characterization of good embeddings with `2 × 2` Gram matrix**: any embedding
`x : Matrix Feat (Fin 2) ℝ` whose Gram matrix equals `twoByTwoSymm a b c` is a good embedding if
and only if `-√(a * b) ≤ c ∧ c ≤ min a b`. -/
theorem isGoodEmbedding_of_gramMatrix_eq_twoByTwoSymm_iff {Feat : Type*} [Fintype Feat]
    {x : Matrix Feat (Fin 2) ℝ} {a b c : ℝ} (hgram : gramMatrix x = twoByTwoSymm a b c) :
    IsGoodEmbedding x ↔ -Real.sqrt (a * b) ≤ c ∧ c ≤ min a b := by
  have hX : (twoByTwoSymm a b c).PosSemidef := hgram ▸ posSemidef_gramMatrix x
  obtain ⟨ha, hb, _⟩ := posSemidef_twoByTwoSymm_iff.mp hX
  rw [isGoodEmbedding_iff_isGoodGram, ← gramMatrix_def, hgram, isGoodGram_twoByTwoSymm_iff]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨ha, hb, h⟩⟩

/-- Realizability and goodness characterization for `2 × 2` symmetric matrices: `twoByTwoSymm a b c`
is the Gram matrix of a good embedding on `Fin 2` if and only if `0 ≤ a`, `0 ≤ b`,
`-√(a * b) ≤ c`, and `c ≤ min a b`. -/
theorem exists_goodEmbedding_gramMatrix_eq_twoByTwoSymm_iff {a b c : ℝ} :
    (∃ x : Matrix (Fin 2) (Fin 2) ℝ, gramMatrix x = twoByTwoSymm a b c ∧ IsGoodEmbedding x) ↔
      0 ≤ a ∧ 0 ≤ b ∧ -Real.sqrt (a * b) ≤ c ∧ c ≤ min a b := by
  rw [← isGoodGram_twoByTwoSymm_iff]
  constructor
  · rintro ⟨x, hgram, hx⟩; rwa [← hgram, gramMatrix_def, ← isGoodEmbedding_iff_isGoodGram]
  · intro hgood
    have hX : (twoByTwoSymm a b c).PosSemidef := (isGoodGram_def _).mp hgood |>.1
    obtain ⟨ha, hb, hcab⟩ := posSemidef_twoByTwoSymm_iff.mp hX
    rcases eq_or_lt_of_le ha with rfl | hapos
    · have hc0 : c = 0 := by nlinarith [sq_nonneg c]
      subst hc0
      let x : Matrix (Fin 2) (Fin 2) ℝ :=
        fun d j ↦ if d = 0 then 0 else if j = 0 then 0 else Real.sqrt b
      have hgram : gramMatrix x = twoByTwoSymm 0 b 0 := by
        ext i j; rw [gramMatrix_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp [x, Real.mul_self_sqrt hb]
      exact ⟨x, hgram, isGoodEmbedding_iff_isGoodGram.mpr (by rwa [← gramMatrix_def, hgram])⟩
    · have hsa_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr hapos
      have hrem : 0 ≤ b - c ^ 2 / a := by rw [sub_nonneg, div_le_iff₀ hapos]; linarith
      let x : Matrix (Fin 2) (Fin 2) ℝ :=
        fun d j ↦ if d = 0 then (if j = 0 then Real.sqrt a else c / Real.sqrt a)
          else (if j = 0 then 0 else Real.sqrt (b - c ^ 2 / a))
      have hgram : gramMatrix x = twoByTwoSymm a b c := by
        ext i j; rw [gramMatrix_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j
        · simp [x, Real.mul_self_sqrt hapos.le]
        · simp [x, mul_div_cancel₀ c hsa_pos.ne']
        · simp [x, div_mul_cancel₀ c hsa_pos.ne']
        · simp only [Fin.mk_one, Fin.isValue, x, ↓reduceIte, one_ne_zero,
            Real.mul_self_sqrt hrem, twoByTwoSymm_apply_one_one]
          have hsq : c / Real.sqrt a * (c / Real.sqrt a) = c ^ 2 / a := by
            rw [div_mul_div_comm, Real.mul_self_sqrt hapos.le, sq]
          linarith
      exact ⟨x, hgram, isGoodEmbedding_iff_isGoodGram.mpr (by rwa [← gramMatrix_def, hgram])⟩

end TwoByTwoGram

section TwoAlternativesAngle

/-- The Euclidean feature-column vector `x_a ∈ EuclideanSpace ℝ Feat` associated with alternative
`a : Alt` in an embedding `x : Matrix Feat Alt ℝ`. -/
noncomputable def embeddingCol {Alt Feat : Type*} (x : Matrix Feat Alt ℝ) (a : Alt) :
    EuclideanSpace ℝ Feat := WithLp.toLp 2 (fun d ↦ x d a)
/-- Definitional expansion of `embeddingCol`. -/
theorem embeddingCol_def {Alt Feat : Type*} (x : Matrix Feat Alt ℝ) (a : Alt) :
    embeddingCol x a = WithLp.toLp 2 (fun d ↦ x d a) := rfl
/-- Coordinatewise evaluation of `embeddingCol x a` at feature `d : Feat`. -/
@[simp, grind =] theorem embeddingCol_apply {Alt Feat : Type*} (x : Matrix Feat Alt ℝ)
    (a : Alt) (d : Feat) : embeddingCol x a d = x d a := rfl
/-- Euclidean inner product of two feature columns equals the corresponding `gramMatrix` entry. -/
theorem inner_embeddingCol {Alt Feat : Type*} [Fintype Feat] (x : Matrix Feat Alt ℝ)
    (a b : Alt) : ⟪embeddingCol x a, embeddingCol x b⟫ = gramMatrix x a b := by
  rw [PiLp.inner_apply, gramMatrix_apply]
  exact Finset.sum_congr rfl fun d _ ↦ mul_comm (x d b) (x d a)
/-- Squared Euclidean norm of `embeddingCol x a` equals the diagonal entry `gramMatrix x a a`. -/
theorem norm_sq_embeddingCol {Alt Feat : Type*} [Fintype Feat] (x : Matrix Feat Alt ℝ)
    (a : Alt) : ‖embeddingCol x a‖ ^ 2 = gramMatrix x a a := by
  rw [← real_inner_self_eq_norm_sq, inner_embeddingCol]

/-- Critical threshold angle `θ₀(u, v) = arccos(min(u / v, v / u))` for two norms `u, v : ℝ`. -/
noncomputable def criticalGoodAngle (u v : ℝ) : ℝ := Real.arccos (min (u / v) (v / u))
/-- Definitional expansion of `criticalGoodAngle`. -/
theorem criticalGoodAngle_def (u v : ℝ) :
    criticalGoodAngle u v = Real.arccos (min (u / v) (v / u)) := rfl
/-- For positive norms `u, v > 0`, `criticalGoodAngle u v` lies in `[0, π / 2]`. -/
theorem criticalGoodAngle_mem_Icc {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    criticalGoodAngle u v ∈ Set.Icc 0 (π / 2) := by
  rw [criticalGoodAngle_def, Set.mem_Icc]
  refine ⟨Real.arccos_nonneg _, ?_⟩
  rw [← Real.arccos_zero]; exact Real.arccos_le_arccos (le_min (by positivity) (by positivity))

private lemma gramMatrix_fin2_eq_twoByTwoSymm {Feat : Type*} [Fintype Feat]
    (x : Matrix Feat (Fin 2) ℝ) :
    gramMatrix x = twoByTwoSymm (‖embeddingCol x 0‖ ^ 2) (‖embeddingCol x 1‖ ^ 2)
      ⟪embeddingCol x 0, embeddingCol x 1⟫ := by
  rw [norm_sq_embeddingCol, norm_sq_embeddingCol, inner_embeddingCol]
  have hsym := (isSymm_gramMatrix x).apply 0 1
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, twoByTwoSymm_apply_zero_zero,
      twoByTwoSymm_apply_zero_one, twoByTwoSymm_apply_one_zero, twoByTwoSymm_apply_one_one, hsym]

/-- **Algebraic goodness characterization for two alternatives**: an embedding
`x : Matrix Feat (Fin 2) ℝ` is good if and only if
`⟪embeddingCol x 0, embeddingCol x 1⟫ ≤ min (‖embeddingCol x 0‖ ^ 2) (‖embeddingCol x 1‖ ^ 2)`. -/
theorem isGoodEmbedding_fin2_iff {Feat : Type*} [Fintype Feat] (x : Matrix Feat (Fin 2) ℝ) :
    IsGoodEmbedding x ↔
      ⟪embeddingCol x 0, embeddingCol x 1⟫ ≤
        min (‖embeddingCol x 0‖ ^ 2) (‖embeddingCol x 1‖ ^ 2) := by
  rw [isGoodEmbedding_of_gramMatrix_eq_twoByTwoSymm_iff (gramMatrix_fin2_eq_twoByTwoSymm x)]
  have hcs : -Real.sqrt (‖embeddingCol x 0‖ ^ 2 * ‖embeddingCol x 1‖ ^ 2) ≤
      ⟪embeddingCol x 0, embeddingCol x 1⟫ := by
    have hX := posSemidef_gramMatrix x
    rw [gramMatrix_fin2_eq_twoByTwoSymm x, posSemidef_twoByTwoSymm_iff] at hX
    exact neg_sqrt_le_of_sq_le_mul hX.2.2
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hcs, h⟩⟩

/-- All-pairs disjunctive form of the two-alternative goodness characterization: `x` is good if and
only if for every pair `a, b : Fin 2`, either `embeddingCol x a = embeddingCol x b` or
`⟪embeddingCol x a, embeddingCol x b⟫ ≤ min (‖embeddingCol x a‖ ^ 2) (‖embeddingCol x b‖ ^ 2)`. -/
theorem isGoodEmbedding_fin2_iff_forall_pair {Feat : Type*} [Fintype Feat]
    (x : Matrix Feat (Fin 2) ℝ) :
    IsGoodEmbedding x ↔ ∀ a b : Fin 2,
      embeddingCol x a = embeddingCol x b ∨
        ⟪embeddingCol x a, embeddingCol x b⟫ ≤
          min (‖embeddingCol x a‖ ^ 2) (‖embeddingCol x b‖ ^ 2) := by
  rw [isGoodEmbedding_fin2_iff]
  constructor
  · intro h a b; fin_cases a <;> fin_cases b
    · exact Or.inl rfl
    · exact Or.inr h
    · rw [real_inner_comm, min_comm]; exact Or.inr h
    · exact Or.inl rfl
  · intro h
    rcases h 0 1 with heq | hle
    · rw [heq, real_inner_self_eq_norm_sq, min_self]
    · exact hle

/-- If either alternative column of `x : Matrix Feat (Fin 2) ℝ` is zero, then `x` is a good
embedding. -/
theorem isGoodEmbedding_fin2_of_embeddingCol_eq_zero {Feat : Type*} [Fintype Feat]
    {x : Matrix Feat (Fin 2) ℝ} (h : embeddingCol x 0 = 0 ∨ embeddingCol x 1 = 0) :
    IsGoodEmbedding x := by
  rw [isGoodEmbedding_fin2_iff]
  rcases h with h0 | h1
  · simp [h0]
  · simp [h1]

/-- **Repaired cosine characterization for two alternatives**: for nonzero columns
`embeddingCol x 0 ≠ 0` and `embeddingCol x 1 ≠ 0`, `x` is good if and only if
`⟪x₀, x₁⟫ / (‖x₀‖ * ‖x₁‖) ≤ min (‖x₀‖ / ‖x₁‖) (‖x₁‖ / ‖x₀‖)`. -/
theorem isGoodEmbedding_fin2_iff_cosine_le {Feat : Type*} [Fintype Feat]
    {x : Matrix Feat (Fin 2) ℝ} (h0 : embeddingCol x 0 ≠ 0) (h1 : embeddingCol x 1 ≠ 0) :
    IsGoodEmbedding x ↔
      ⟪embeddingCol x 0, embeddingCol x 1⟫ / (‖embeddingCol x 0‖ * ‖embeddingCol x 1‖) ≤
        min (‖embeddingCol x 0‖ / ‖embeddingCol x 1‖)
          (‖embeddingCol x 1‖ / ‖embeddingCol x 0‖) := by
  rw [isGoodEmbedding_fin2_iff]
  set u := ‖embeddingCol x 0‖; set v := ‖embeddingCol x 1‖
  have hu : 0 < u := norm_pos_iff.mpr h0; have hv : 0 < v := norm_pos_iff.mpr h1
  rw [div_le_iff₀ (mul_pos hu hv), min_mul_of_nonneg _ _ (mul_pos hu hv).le, le_min_iff, le_min_iff]
  have h1_eq : u / v * (u * v) = u ^ 2 := by field_simp [hv.ne']
  have h2_eq : v / u * (u * v) = v ^ 2 := by field_simp [hu.ne']
  rw [h1_eq, h2_eq]

/-- **Repaired Euclidean angle characterization for two alternatives**: for nonzero columns
`embeddingCol x 0 ≠ 0` and `embeddingCol x 1 ≠ 0`, `x` is good if and only if the Euclidean angle
between the two feature columns is at least `criticalGoodAngle ‖x₀‖ ‖x₁‖`. -/
theorem isGoodEmbedding_fin2_iff_criticalGoodAngle_le_angle {Feat : Type*} [Fintype Feat]
    {x : Matrix Feat (Fin 2) ℝ} (h0 : embeddingCol x 0 ≠ 0) (h1 : embeddingCol x 1 ≠ 0) :
    IsGoodEmbedding x ↔
      criticalGoodAngle ‖embeddingCol x 0‖ ‖embeddingCol x 1‖ ≤
        InnerProductGeometry.angle (embeddingCol x 0) (embeddingCol x 1) := by
  rw [isGoodEmbedding_fin2_iff_cosine_le h0 h1, criticalGoodAngle_def, InnerProductGeometry.angle]
  set u := ‖embeddingCol x 0‖; set v := ‖embeddingCol x 1‖
  have hu : 0 < u := norm_pos_iff.mpr h0; have hv : 0 < v := norm_pos_iff.mpr h1
  set q := ⟪embeddingCol x 0, embeddingCol x 1⟫ / (u * v); set m := min (u / v) (v / u)
  have hq_mem : q ∈ Set.Icc (-1) 1 :=
    abs_le.mp (abs_real_inner_div_norm_mul_norm_le_one (embeddingCol x 0) (embeddingCol x 1))
  have hm_pos : 0 < m := lt_min (div_pos hu hv) (div_pos hv hu)
  have hm_le_one : m ≤ 1 := by
    rcases le_total u v with huv | hvu
    · exact (min_le_left _ _).trans ((div_le_one hv).mpr huv)
    · exact (min_le_right _ _).trans ((div_le_one hu).mpr hvu)
  exact (Real.strictAntiOn_arccos.le_iff_ge ⟨by linarith, hm_le_one⟩ hq_mem).symm

private lemma norm_embeddingCol_eq_of_sq {x : Matrix (Fin 2) (Fin 2) ℝ} {a : Fin 2} {r : ℝ}
    (hr : 0 ≤ r) (hsq : x 0 a * x 0 a + x 1 a * x 1 a = r ^ 2) : ‖embeddingCol x a‖ = r := by
  have h : ‖embeddingCol x a‖ ^ 2 = r ^ 2 := by
    rw [norm_sq_embeddingCol, gramMatrix_apply, Fin.sum_univ_two]; exact hsq
  nlinarith [norm_nonneg (embeddingCol x a)]

private lemma criticalGoodAngle_one_two : criticalGoodAngle 1 2 = π / 3 := by
  rw [criticalGoodAngle_def, show min ((1 : ℝ) / 2) (2 / 1) = 1 / 2 by norm_num]
  exact Real.arccos_eq_of_eq_cos (by positivity) (by linarith [Real.pi_pos])
    Real.cos_pi_div_three.symm

/-- Counterexample 1 to the literal cosine-vs-`arccos` inequality: on `Fin 2` features with equal
nonzero columns `x₀ = x₁ = (1, 0)`, `x` is a good embedding, yet
`⟪x₀, x₁⟫ / (‖x₀‖ * ‖x₁‖) = 1 > 0 = criticalGoodAngle ‖x₀‖ ‖x₁‖`. -/
theorem counterexample_literal_angle_equal_cols :
    ∃ x : Matrix (Fin 2) (Fin 2) ℝ,
      embeddingCol x 0 ≠ 0 ∧ embeddingCol x 1 ≠ 0 ∧ IsGoodEmbedding x ∧
        ¬(⟪embeddingCol x 0, embeddingCol x 1⟫ / (‖embeddingCol x 0‖ * ‖embeddingCol x 1‖) ≤
          criticalGoodAngle ‖embeddingCol x 0‖ ‖embeddingCol x 1‖) := by
  let x : Matrix (Fin 2) (Fin 2) ℝ := fun d _ ↦ if d = 0 then 1 else 0
  have hn0 : ‖embeddingCol x 0‖ = 1 := norm_embeddingCol_eq_of_sq zero_le_one (by norm_num [x])
  have hn1 : ‖embeddingCol x 1‖ = 1 := norm_embeddingCol_eq_of_sq zero_le_one (by norm_num [x])
  have hinn : ⟪embeddingCol x 0, embeddingCol x 1⟫ = 1 := by
    rw [inner_embeddingCol, gramMatrix_apply, Fin.sum_univ_two]; norm_num [x]
  refine ⟨x, norm_ne_zero_iff.mp (by linarith), norm_ne_zero_iff.mp (by linarith), ?_, ?_⟩
  · rw [isGoodEmbedding_fin2_iff, hn0, hn1, hinn]; norm_num
  · rw [hn0, hn1, hinn, criticalGoodAngle_def]; simp

/-- Counterexample 2 to both literal readings of the unreversed `≤ θ₀` condition: for collinear
unequal columns `x₀ = (1, 0)` and `x₁ = (2, 0)`, `x` is NOT a good embedding (`x₀ ≠ x₁` as well),
yet BOTH `⟪x₀, x₁⟫ / (‖x₀‖ * ‖x₁‖) ≤ criticalGoodAngle ‖x₀‖ ‖x₁‖` (`1 ≤ π / 3`) AND
`InnerProductGeometry.angle x₀ x₁ ≤ criticalGoodAngle ‖x₀‖ ‖x₁‖` (`0 ≤ π / 3`) hold. -/
theorem counterexample_literal_angle_collinear_unequal :
    ∃ x : Matrix (Fin 2) (Fin 2) ℝ,
      embeddingCol x 0 ≠ 0 ∧ embeddingCol x 1 ≠ 0 ∧ embeddingCol x 0 ≠ embeddingCol x 1 ∧
        ¬IsGoodEmbedding x ∧
        ⟪embeddingCol x 0, embeddingCol x 1⟫ / (‖embeddingCol x 0‖ * ‖embeddingCol x 1‖) ≤
          criticalGoodAngle ‖embeddingCol x 0‖ ‖embeddingCol x 1‖ ∧
        InnerProductGeometry.angle (embeddingCol x 0) (embeddingCol x 1) ≤
          criticalGoodAngle ‖embeddingCol x 0‖ ‖embeddingCol x 1‖ := by
  let x : Matrix (Fin 2) (Fin 2) ℝ := fun d j ↦ if d = 0 then (if j = 0 then 1 else 2) else 0
  have hn0 : ‖embeddingCol x 0‖ = 1 := norm_embeddingCol_eq_of_sq zero_le_one (by norm_num [x])
  have hn1 : ‖embeddingCol x 1‖ = 2 := norm_embeddingCol_eq_of_sq (by norm_num) (by norm_num [x])
  have hinn : ⟪embeddingCol x 0, embeddingCol x 1⟫ = 2 := by
    rw [inner_embeddingCol, gramMatrix_apply, Fin.sum_univ_two]; norm_num [x]
  refine ⟨x, norm_ne_zero_iff.mp (by linarith), norm_ne_zero_iff.mp (by linarith), ?_, ?_, ?_, ?_⟩
  · intro heq
    have hval : (embeddingCol x 0).ofLp 0 = (embeddingCol x 1).ofLp 0 :=
      congrArg (fun v ↦ v.ofLp 0) heq
    dsimp [embeddingCol, x] at hval; norm_num at hval
  · rw [isGoodEmbedding_fin2_iff, hn0, hn1, hinn]; norm_num
  · rw [hn0, hn1, hinn, criticalGoodAngle_one_two]; linarith [Real.pi_gt_three]
  · rw [InnerProductGeometry.angle, hn0, hn1, hinn, criticalGoodAngle_one_two,
      show (2 : ℝ) / (1 * 2) = 1 by norm_num, Real.arccos_one]; positivity

/-- Counterexample 3 to the unreversed Euclidean angle inequality: for orthogonal nonzero columns
`x₀ = (1, 0)` and `x₁ = (0, 2)`, `x` IS a good embedding, yet
`InnerProductGeometry.angle x₀ x₁ = π / 2 > π / 3 = criticalGoodAngle ‖x₀‖ ‖x₁‖`. -/
theorem counterexample_euclidean_angle_le_orthogonal :
    ∃ x : Matrix (Fin 2) (Fin 2) ℝ,
      embeddingCol x 0 ≠ 0 ∧ embeddingCol x 1 ≠ 0 ∧ IsGoodEmbedding x ∧
        ¬(InnerProductGeometry.angle (embeddingCol x 0) (embeddingCol x 1) ≤
          criticalGoodAngle ‖embeddingCol x 0‖ ‖embeddingCol x 1‖) := by
  let x : Matrix (Fin 2) (Fin 2) ℝ :=
    fun d j ↦ if d = 0 then (if j = 0 then 1 else 0) else (if j = 0 then 0 else 2)
  have hn0 : ‖embeddingCol x 0‖ = 1 := norm_embeddingCol_eq_of_sq zero_le_one (by norm_num [x])
  have hn1 : ‖embeddingCol x 1‖ = 2 := norm_embeddingCol_eq_of_sq (by norm_num) (by norm_num [x])
  have hinn : ⟪embeddingCol x 0, embeddingCol x 1⟫ = 0 := by
    rw [inner_embeddingCol, gramMatrix_apply, Fin.sum_univ_two]; norm_num [x]
  refine ⟨x, norm_ne_zero_iff.mp (by linarith), norm_ne_zero_iff.mp (by linarith), ?_, ?_⟩
  · rw [isGoodEmbedding_fin2_iff, hn0, hn1, hinn]; norm_num
  · rw [InnerProductGeometry.angle, hn0, hn1, hinn, zero_div, Real.arccos_zero,
      criticalGoodAngle_one_two]; linarith [Real.pi_pos]

end TwoAlternativesAngle

/-! ### 2. Good embeddings for `D = 1`: rank-one Sherman–Morrison and three-value partition -/

section DimOneCharacterization

/-- Canonical `1 × A` block row embedding `[u 1_{A₁}, -v 1_{A₂}, 0_{A₃}]` on `Fin A` taking value
`u` on indices `< A₁`, `-v` on `[A₁, A₁ + A₂)`, and `0` on `≥ A₁ + A₂`. -/
def dimOneBlockRow (A A₁ A₂ : ℕ) (u v : ℝ) : Matrix (Fin 1) (Fin A) ℝ :=
  fun _ i ↦ if (i : ℕ) < A₁ then u else if (i : ℕ) < A₁ + A₂ then -v else 0
/-- Definitional expansion of `dimOneBlockRow`. -/
theorem dimOneBlockRow_def (A A₁ A₂ : ℕ) (u v : ℝ) : dimOneBlockRow A A₁ A₂ u v =
    fun (_ : Fin 1) (i : Fin A) ↦
      if (i : ℕ) < A₁ then u else if (i : ℕ) < A₁ + A₂ then -v else 0 := rfl
/-- Entrywise evaluation of `dimOneBlockRow`. -/
@[simp, grind =] theorem dimOneBlockRow_apply (A A₁ A₂ : ℕ) (u v : ℝ) (d : Fin 1) (i : Fin A) :
    dimOneBlockRow A A₁ A₂ u v d i =
      if (i : ℕ) < A₁ then u else if (i : ℕ) < A₁ + A₂ then -v else 0 := rfl

/-- Sherman–Morrison rank-one resolvent identity for `D = 1` embeddings: for any
`x : Matrix (Fin 1) Alt ℝ` and any Laplacian matrix `Y`,
`(1 + (xᵀ * x) * Y)⁻¹ * (xᵀ * x) = (1 + (x 0) ⬝ᵥ (Y *ᵥ x 0))⁻¹ • (xᵀ * x)`. -/
theorem inv_one_add_gramMatrix_mul_dim_one {Alt : Type*} [Fintype Alt] [DecidableEq Alt]
    (x : Matrix (Fin 1) Alt ℝ) {Y : Matrix Alt Alt ℝ} (hY : IsLaplacian Y) :
    (1 + (xᵀ * x) * Y)⁻¹ * (xᵀ * x) = (1 + x 0 ⬝ᵥ (Y *ᵥ x 0))⁻¹ • (xᵀ * x) := by
  set X : Matrix Alt Alt ℝ := xᵀ * x; set α : ℝ := x 0 ⬝ᵥ (Y *ᵥ x 0)
  have hα_nonneg : 0 ≤ α := by simpa [α] using hY.posSemidef.dotProduct_mulVec_nonneg (x 0)
  have h1α_ne : 1 + α ≠ 0 := (by linarith : 0 < 1 + α).ne'
  have hX_entry : ∀ a b : Alt, X a b = x 0 a * x 0 b := fun a b ↦ by simp [X, Matrix.mul_apply]
  have hXYX : (X * Y) * X = α • X := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hX_entry, α, dotProduct, mulVec]
    calc (∑ k : Alt, (∑ j : Alt, x 0 a * x 0 j * Y j k) * (x 0 k * x 0 b))
        = ∑ k : Alt, ∑ j : Alt, (x 0 a * x 0 j * Y j k) * (x 0 k * x 0 b) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
      _ = ∑ j : Alt, ∑ k : Alt, (x 0 j * (Y j k * x 0 k)) * (x 0 a * x 0 b) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (∑ j : Alt, x 0 j * ∑ k : Alt, Y j k * x 0 k) * (x 0 a * x 0 b) := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hprod : (1 + X * Y) * ((1 + α)⁻¹ • X) = X := by
    rw [Matrix.mul_smul, Matrix.add_mul, Matrix.one_mul, hXYX]
    ext a b; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; field_simp [h1α_ne]
  have hdet : IsUnit (1 + X * Y).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_one_add_mul_of_isLaplacian (posSemidef_gramMatrix x) hY)
  calc (1 + X * Y)⁻¹ * X = (1 + X * Y)⁻¹ * ((1 + X * Y) * ((1 + α)⁻¹ • X)) := by rw [hprod]
    _ = (1 + α)⁻¹ • X := nonsing_inv_mul_cancel_left _ _ hdet

/-- Pairwise sign/equality characterization of `D = 1` good embeddings: `x : Matrix (Fin 1) Alt ℝ`
is good if and only if for all `a, b : Alt`, either `x 0 a = x 0 b` or `x 0 a * x 0 b ≤ 0`. -/
theorem isGoodEmbedding_dim_one_iff_pairwise {Alt : Type*} [Fintype Alt] [DecidableEq Alt]
    (x : Matrix (Fin 1) Alt ℝ) :
    IsGoodEmbedding x ↔ ∀ a b : Alt, x 0 a = x 0 b ∨ x 0 a * x 0 b ≤ 0 := by
  have hmax : IsGoodEmbedding x ↔ IsMaxDiagDominant (xᵀ * x) := by
    refine ⟨fun hx ↦ ?_, fun hM Y hY ↦ ?_⟩
    · have h0 := hx 0 isLaplacian_zero
      rwa [isGoodFor_def, isGoodGramFor_def, Matrix.mul_zero, add_zero, inv_one,
        Matrix.one_mul] at h0
    · rw [isGoodFor_def, isGoodGramFor_def, inv_one_add_gramMatrix_mul_dim_one x hY]
      have hα : 0 ≤ x 0 ⬝ᵥ (Y *ᵥ x 0) := by
        simpa using hY.posSemidef.dotProduct_mulVec_nonneg (x 0)
      exact hM.smul (inv_nonneg.mpr (by linarith))
  rw [hmax, isMaxDiagDominant_def]
  have hentry : ∀ a b : Alt, (xᵀ * x) a b = x 0 a * x 0 b := fun a b ↦ by simp [Matrix.mul_apply]
  simp_rw [hentry, ← sq]
  constructor
  · intro h a b
    by_cases hprod : x 0 a * x 0 b ≤ 0
    · exact Or.inr hprod
    · push Not at hprod; left
      have h1 := h a b; have h2 := h b a
      have hid1 : (x 0 a ^ 2 - x 0 a * x 0 b) * x 0 b ^ 2 +
          (x 0 b ^ 2 - x 0 b * x 0 a) * (x 0 a * x 0 b) = 0 := by ring
      have hid2 : (x 0 b ^ 2 - x 0 b * x 0 a) * x 0 a ^ 2 +
          (x 0 a ^ 2 - x 0 a * x 0 b) * (x 0 a * x 0 b) = 0 := by ring
      have hsq1 : x 0 b ^ 2 - x 0 b * x 0 a = 0 := by nlinarith [sq_nonneg (x 0 b)]
      have hsq2 : x 0 a ^ 2 - x 0 a * x 0 b = 0 := by nlinarith [sq_nonneg (x 0 a)]
      nlinarith [sq_nonneg (x 0 a - x 0 b)]
  · intro h a b
    rcases h a b with heq | hnp
    · rw [heq, sq]
    · exact hnp.trans (sq_nonneg _)

/-- **Three-value characterization of `D = 1` good embeddings**: `x : Matrix (Fin 1) Alt ℝ` is good
if and only if there exist `u > 0` and `v > 0` such that every entry `x 0 a` lies in
`{u, -v, 0}`. -/
theorem isGoodEmbedding_dim_one_iff {Alt : Type*} [Fintype Alt] [DecidableEq Alt]
    (x : Matrix (Fin 1) Alt ℝ) :
    IsGoodEmbedding x ↔
      ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ ∀ a : Alt, x 0 a = u ∨ x 0 a = -v ∨ x 0 a = 0 := by
  rw [isGoodEmbedding_dim_one_iff_pairwise]
  constructor
  · intro h; classical
    let u : ℝ := if hp : ∃ a : Alt, 0 < x 0 a then x 0 hp.choose else 1
    let v : ℝ := if hn : ∃ b : Alt, x 0 b < 0 then -x 0 hn.choose else 1
    have hu_pos : 0 < u := by
      dsimp only [u]; split_ifs with hp
      · exact hp.choose_spec
      · norm_num
    have hv_pos : 0 < v := by
      dsimp only [v]; split_ifs with hn
      · linarith [hn.choose_spec]
      · norm_num
    refine ⟨u, v, hu_pos, hv_pos, fun a ↦ ?_⟩
    rcases lt_trichotomy (x 0 a) 0 with hlt | heq0 | hgt
    · right; left
      have hn : ∃ b : Alt, x 0 b < 0 := ⟨a, hlt⟩
      have hv_eq : v = -x 0 hn.choose := by simp [v, hn]
      have hprod : 0 < x 0 a * x 0 hn.choose := mul_pos_of_neg_of_neg hlt hn.choose_spec
      linarith [(h a hn.choose).resolve_right (not_le_of_gt hprod)]
    · exact Or.inr (Or.inr heq0)
    · left
      have hp : ∃ b : Alt, 0 < x 0 b := ⟨a, hgt⟩
      have hu_eq : u = x 0 hp.choose := by simp [u, hp]
      have hprod : 0 < x 0 a * x 0 hp.choose := mul_pos hgt hp.choose_spec
      linarith [(h a hp.choose).resolve_right (not_le_of_gt hprod)]
  · rintro ⟨u, v, hu, hv, hval⟩ a b
    rcases hval a with ha | ha | ha <;> rcases hval b with hb | hb | hb <;> rw [ha, hb] <;>
      first | exact Or.inl rfl | exact Or.inr (by nlinarith)

/-- **Block-permutation characterization of `D = 1` good embeddings on `Fin A`**: an embedding
`x : Matrix (Fin 1) (Fin A) ℝ` is good if and only if up to a permutation `σ : Equiv.Perm (Fin A)`
of the alternatives, `x` equals `dimOneBlockRow A A₁ A₂ u v` (`[u 1_{A₁}, -v 1_{A₂}, 0_{A₃}]`) for
some `A₁ + A₂ + A₃ = A` and `u, v > 0`. -/
theorem isGoodEmbedding_dim_one_fin_iff_blockPerm {A : ℕ} (x : Matrix (Fin 1) (Fin A) ℝ) :
    IsGoodEmbedding x ↔
      ∃ (A₁ A₂ A₃ : ℕ) (_ : A₁ + A₂ + A₃ = A) (u v : ℝ) (_ : 0 < u) (_ : 0 < v)
        (σ : Equiv.Perm (Fin A)),
        x = (dimOneBlockRow A A₁ A₂ u v).submatrix id σ := by
  rw [isGoodEmbedding_dim_one_iff]
  constructor
  · rintro ⟨u, v, hu, hv, hval⟩; classical
    let S₁ : Finset (Fin A) := Finset.univ.filter fun a ↦ x 0 a = u
    let S₂ : Finset (Fin A) := Finset.univ.filter fun a ↦ x 0 a = -v
    let S₃ : Finset (Fin A) := Finset.univ.filter fun a ↦ x 0 a = 0
    have hdisj12 : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith
    have hdisj12_3 : Disjoint (S₁ ∪ S₂) S₃ := Finset.disjoint_left.mpr fun a h12 h3 ↦ by
      have h0 : x 0 a = 0 := (Finset.mem_filter.mp h3).2
      rcases Finset.mem_union.mp h12 with h1 | h2 <;> linarith [(Finset.mem_filter.mp ‹_›).2]
    have hunion : (S₁ ∪ S₂) ∪ S₃ = Finset.univ := by
      ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        S₁, S₂, S₃]; exact or_assoc.mpr (hval a)
    have hsum : S₁.card + S₂.card + S₃.card = A := by
      rw [← Finset.card_union_of_disjoint hdisj12, ← Finset.card_union_of_disjoint hdisj12_3,
        hunion, Finset.card_univ, Fintype.card_fin]
    let f : (S₁ ⊕ S₂) ⊕ S₃ → Fin A := Sum.elim (Sum.elim Subtype.val Subtype.val) Subtype.val
    have hf_bij : Function.Bijective f := by
      refine ⟨?_, fun a ↦ ?_⟩
      · rintro ((⟨a, ha⟩ | ⟨a, ha⟩) | ⟨a, ha⟩) ((⟨b, hb⟩ | ⟨b, hb⟩) | ⟨b, hb⟩) hab <;>
          simp only [f, Sum.elim_inl, Sum.elim_inr] at hab <;> subst hab <;>
          first | rfl | (exfalso; linarith [(Finset.mem_filter.mp ha).2,
            (Finset.mem_filter.mp hb).2])
      · rcases hval a with h1 | h2 | h3
        · exact ⟨Sum.inl (Sum.inl ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, h1⟩⟩), rfl⟩
        · exact ⟨Sum.inl (Sum.inr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, h2⟩⟩), rfl⟩
        · exact ⟨Sum.inr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, h3⟩⟩, rfl⟩
    let e_part : (S₁ ⊕ S₂) ⊕ S₃ ≃ Fin A := Equiv.ofBijective f hf_bij
    let e_cards : (Fin S₁.card ⊕ Fin S₂.card) ⊕ Fin S₃.card ≃ (S₁ ⊕ S₂) ⊕ S₃ :=
      Equiv.sumCongr
        (Equiv.sumCongr (Fintype.equivFinOfCardEq (Fintype.card_coe S₁)).symm
          (Fintype.equivFinOfCardEq (Fintype.card_coe S₂)).symm)
        (Fintype.equivFinOfCardEq (Fintype.card_coe S₃)).symm
    let e_fin : (Fin S₁.card ⊕ Fin S₂.card) ⊕ Fin S₃.card ≃ Fin A :=
      ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin S₃.card))).trans finSumFinEquiv).trans
        (finCongr hsum)
    let τ : Equiv.Perm (Fin A) := e_part.symm.trans (e_cards.symm.trans e_fin)
    refine ⟨S₁.card, S₂.card, S₃.card, hsum, u, v, hu, hv, τ, ?_⟩
    ext d a; fin_cases d; simp only [Fin.zero_eta, submatrix_apply, id_eq, dimOneBlockRow_apply]
    set z := e_cards.symm (e_part.symm a) with hz_def
    have ha_eq : a = e_part (e_cards z) := by simp [hz_def]
    rw [show τ a = e_fin z from rfl, ha_eq]
    rcases z with (i | j) | k
    · set s₁ : S₁ := (Fintype.equivFinOfCardEq (Fintype.card_coe S₁)).symm i
      have hfin_val : (e_fin (Sum.inl (Sum.inl i)) : ℕ) = i := by
        simp [e_fin, finSumFinEquiv_apply_left]
      rw [show e_part (e_cards (Sum.inl (Sum.inl i))) = s₁.1 from rfl, hfin_val]
      simp only [i.2, ↓reduceIte]; exact (Finset.mem_filter.mp s₁.2).2
    · set s₂ : S₂ := (Fintype.equivFinOfCardEq (Fintype.card_coe S₂)).symm j
      have hfin_val : (e_fin (Sum.inl (Sum.inr j)) : ℕ) = S₁.card + j := by
        simp [e_fin, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
      have hnlt1 : ¬S₁.card + (j : ℕ) < S₁.card := by omega
      have hlt2 : S₁.card + (j : ℕ) < S₁.card + S₂.card := by omega
      rw [show e_part (e_cards (Sum.inl (Sum.inr j))) = s₂.1 from rfl, hfin_val]
      simp only [hnlt1, hlt2, ↓reduceIte]; exact (Finset.mem_filter.mp s₂.2).2
    · set s₃ : S₃ := (Fintype.equivFinOfCardEq (Fintype.card_coe S₃)).symm k
      have hfin_val : (e_fin (Sum.inr k) : ℕ) = (S₁.card + S₂.card) + k := by
        simp [e_fin, finSumFinEquiv_apply_right]
      have hnlt1 : ¬(S₁.card + S₂.card) + (k : ℕ) < S₁.card := by omega
      have hnlt2 : ¬(S₁.card + S₂.card) + (k : ℕ) < S₁.card + S₂.card := by omega
      rw [show e_part (e_cards (Sum.inr k)) = s₃.1 from rfl, hfin_val]
      simp only [hnlt1, hnlt2, ↓reduceIte]; exact (Finset.mem_filter.mp s₃.2).2
  · rintro ⟨A₁, A₂, A₃, -, u, v, hu, hv, σ, rfl⟩
    refine ⟨u, v, hu, hv, fun a ↦ ?_⟩
    simp only [submatrix_apply, id_eq, dimOneBlockRow_apply]; split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

end DimOneCharacterization

/-! ### 3. Counterexamples to concatenation of good and one-hot embeddings -/

section ConcatenationCounterexamples

private lemma inv_one_add_mul_eq_of_int_id {Alt : Type*} [Fintype Alt] [DecidableEq Alt]
    {X Y : Matrix Alt Alt ℝ} (hX : X.PosSemidef) (hY : IsLaplacian Y)
    (XZ YZ MZ : Matrix Alt Alt ℤ) {d : ℤ} (hd : (d : ℝ) ≠ 0)
    (hXZ : X = XZ.map Int.cast) (hYZ : Y = YZ.map Int.cast)
    (hid : (1 + XZ * YZ) * MZ = d • XZ) :
    (1 + X * Y)⁻¹ * X = ((1 / (d : ℝ)) • MZ.map Int.cast) := by
  have hdet : IsUnit (1 + X * Y).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_one_add_mul_of_isLaplacian hX hY)
  set M : Matrix Alt Alt ℝ := (1 / (d : ℝ)) • MZ.map Int.cast
  have hmul : (1 + X * Y) * M = X := by
    rw [hXZ, hYZ, Matrix.mul_smul]; ext i j
    have hij := congrFun (congrFun hid i) j
    have hcast :
        (((1 + XZ.map (Int.cast : ℤ → ℝ) * YZ.map (Int.cast : ℤ → ℝ)) *
          MZ.map (Int.cast : ℤ → ℝ)) i j) = (((1 + XZ * YZ) * MZ) i j : ℝ) := by
      simp [Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, apply_ite (Int.cast : ℤ → ℝ)]
    rw [Matrix.smul_apply, hcast, hij]
    simp only [Matrix.smul_apply, map_apply, smul_eq_mul, Int.cast_mul]; field_simp [hd]
  calc (1 + X * Y)⁻¹ * X = (1 + X * Y)⁻¹ * ((1 + X * Y) * M) := by rw [hmul]
    _ = M := nonsing_inv_mul_cancel_left _ _ hdet

/-- First `1 × 3` good embedding `[0, 1, 1]` used in the `A = 3` concatenation counterexample. -/
def counterexampleGoodEmb1 : Matrix (Fin 1) (Fin 3) ℝ := fun _ j ↦ if j = 0 then 0 else 1
/-- Second `1 × 3` good embedding `[1, 1, 0]` used in the `A = 3` concatenation counterexample. -/
def counterexampleGoodEmb2 : Matrix (Fin 1) (Fin 3) ℝ := fun _ j ↦ if j = 2 then 0 else 1
/-- Complete-graph Laplacian `3 I - J` on `Fin 3` (`[[2, -1, -1], [-1, 2, -1], [-1, -1, 2]]`). -/
def counterexampleLaplacian3 : Matrix (Fin 3) (Fin 3) ℝ :=
  edgeLaplacian 0 1 + edgeLaplacian 0 2 + edgeLaplacian 1 2
/-- `counterexampleGoodEmb1` is a good embedding. -/
theorem isGoodEmbedding_counterexampleGoodEmb1 : IsGoodEmbedding counterexampleGoodEmb1 := by
  rw [isGoodEmbedding_dim_one_iff]; refine ⟨1, 1, zero_lt_one, zero_lt_one, fun a ↦ ?_⟩
  fin_cases a <;> simp [counterexampleGoodEmb1]
/-- `counterexampleGoodEmb2` is a good embedding. -/
theorem isGoodEmbedding_counterexampleGoodEmb2 : IsGoodEmbedding counterexampleGoodEmb2 := by
  rw [isGoodEmbedding_dim_one_iff]; refine ⟨1, 1, zero_lt_one, zero_lt_one, fun a ↦ ?_⟩
  fin_cases a <;> simp [counterexampleGoodEmb2]
/-- `counterexampleLaplacian3` is a Laplacian matrix on `Fin 3`. -/
theorem isLaplacian_counterexampleLaplacian3 : IsLaplacian counterexampleLaplacian3 :=
  ((isLaplacian_edgeLaplacian 0 1).add (isLaplacian_edgeLaplacian 0 2)).add
    (isLaplacian_edgeLaplacian 1 2)

private def counterexampleGram3Int : Matrix (Fin 3) (Fin 3) ℤ := fun i j ↦
  match i.1, j.1 with
  | 0, 0 => 1 | 0, 1 => 1 | 0, _ => 0
  | 1, 0 => 1 | 1, 1 => 2 | 1, _ => 1
  | _, 0 => 0 | _, 1 => 1 | _, _ => 1
private def counterexampleLap3Int : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j ↦ if i = j then 2 else -1
private def counterexampleM3NumInt : Matrix (Fin 3) (Fin 3) ℤ := fun i j ↦
  match i.1, j.1 with
  | 0, 0 => 3 | 0, 1 => 4 | 0, _ => 1
  | 1, 0 => 4 | 1, 1 => 8 | 1, _ => 4
  | _, 0 => 1 | _, 1 => 4 | _, _ => 3

/-- The row-stacked concatenation of `counterexampleGoodEmb1` and `counterexampleGoodEmb2` is not
`counterexampleLaplacian3`-good (`M 0 0 = 3 / 8 < 4 / 8 = M 0 1`). -/
theorem not_isGoodFor_stack_counterexampleGoodEmb :
    ¬IsGoodFor (stackEmbeddings counterexampleGoodEmb1 counterexampleGoodEmb2)
        counterexampleLaplacian3 := by
  set x := stackEmbeddings counterexampleGoodEmb1 counterexampleGoodEmb2
  set X := xᵀ * x; set Y := counterexampleLaplacian3
  have hX_val : X = counterexampleGram3Int.map Int.cast := by
    rw [show X = counterexampleGoodEmb1ᵀ * counterexampleGoodEmb1 +
      counterexampleGoodEmb2ᵀ * counterexampleGoodEmb2 from transpose_stackEmbeddings_mul_self _ _]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.mul_apply, Fin.mk_zero, Fin.isValue, transpose_apply,
        counterexampleGoodEmb1, counterexampleGoodEmb2, Fin.ext_iff, Fin.val_zero, Fin.val_two,
        map_apply, counterexampleGram3Int] <;> norm_num
  have hY_val : Y = counterexampleLap3Int.map Int.cast := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Y, counterexampleLaplacian3, Matrix.add_apply, edgeLaplacian_apply,
        diffVec_apply, Fin.isValue, Fin.ext_iff, map_apply, counterexampleLap3Int] <;> norm_num
  have hinv_eq : (1 + X * Y)⁻¹ * X = (1 / (8 : ℝ)) • counterexampleM3NumInt.map Int.cast :=
    inv_one_add_mul_eq_of_int_id (posSemidef_gramMatrix x)
      isLaplacian_counterexampleLaplacian3 counterexampleGram3Int counterexampleLap3Int
      counterexampleM3NumInt (d := 8) (by norm_num) hX_val hY_val (by decide)
  intro hgood; change IsGoodGramFor X Y at hgood
  rw [isGoodGramFor_def, hinv_eq, isMaxDiagDominant_def] at hgood
  have h01 := hgood 0 1
  simp only [Matrix.smul_apply, map_apply, smul_eq_mul, counterexampleM3NumInt, Fin.isValue] at h01
  norm_num at h01

/-- **Good embeddings are not closed under concatenation**: there exist two good embeddings
`x₁, x₂ : Matrix (Fin 1) (Fin 3) ℝ` whose concatenation `stackEmbeddings x₁ x₂` is not good. -/
theorem exists_goodEmbeddings_stack_not_good :
    ∃ x₁ x₂ : Matrix (Fin 1) (Fin 3) ℝ,
      IsGoodEmbedding x₁ ∧ IsGoodEmbedding x₂ ∧ ¬IsGoodEmbedding (stackEmbeddings x₁ x₂) :=
  ⟨counterexampleGoodEmb1, counterexampleGoodEmb2, isGoodEmbedding_counterexampleGoodEmb1,
    isGoodEmbedding_counterexampleGoodEmb2, fun h ↦
      not_isGoodFor_stack_counterexampleGoodEmb
        (h counterexampleLaplacian3 isLaplacian_counterexampleLaplacian3)⟩

/-- First `3 × 5` one-hot encoding (`cls = ![0, 0, 0, 1, 2]`) for the `A = 5` concatenation
counterexample. -/
def counterexampleOneHot1 : Matrix (Fin 3) (Fin 5) ℝ :=
  oneHotMatrix (fun j : Fin 5 ↦ match j.1 with | 0 | 1 | 2 => 0 | 3 => 1 | _ => 2)
/-- Second `3 × 5` one-hot encoding (`cls = ![0, 1, 2, 2, 2]`) for the `A = 5` concatenation
counterexample. -/
def counterexampleOneHot2 : Matrix (Fin 3) (Fin 5) ℝ :=
  oneHotMatrix (fun j : Fin 5 ↦ match j.1 with | 0 => 0 | 1 => 1 | _ => 2)
/-- Explicit `5 × 5` graph Laplacian matrix for the one-hot concatenation counterexample. -/
def counterexampleLaplacian5 : Matrix (Fin 5) (Fin 5) ℝ :=
  edgeLaplacian 0 1 + edgeLaplacian 0 4 + edgeLaplacian 1 2 + edgeLaplacian 1 3 + edgeLaplacian 1 4
/-- `counterexampleOneHot1` is a one-hot encoding. -/
theorem isOneHotEncoding_counterexampleOneHot1 : IsOneHotEncoding counterexampleOneHot1 :=
  isOneHotEncoding_oneHotMatrix _
/-- `counterexampleOneHot2` is a one-hot encoding. -/
theorem isOneHotEncoding_counterexampleOneHot2 : IsOneHotEncoding counterexampleOneHot2 :=
  isOneHotEncoding_oneHotMatrix _
/-- `counterexampleLaplacian5` is a Laplacian matrix on `Fin 5`. -/
theorem isLaplacian_counterexampleLaplacian5 : IsLaplacian counterexampleLaplacian5 :=
  ((((isLaplacian_edgeLaplacian 0 1).add (isLaplacian_edgeLaplacian 0 4)).add
    (isLaplacian_edgeLaplacian 1 2)).add (isLaplacian_edgeLaplacian 1 3)).add
    (isLaplacian_edgeLaplacian 1 4)

private def counterexampleGram5Int : Matrix (Fin 5) (Fin 5) ℤ := fun i j ↦
  match i.1, j.1 with
  | 0, 0 => 2 | 0, 1 => 1 | 0, 2 => 1 | 0, _ => 0
  | 1, 0 => 1 | 1, 1 => 2 | 1, 2 => 1 | 1, _ => 0
  | 2, 2 => 2 | 2, _ => 1
  | 3, 2 => 1 | 3, 3 => 2 | 3, 4 => 1 | 3, _ => 0
  | _, 2 => 1 | _, 3 => 1 | _, 4 => 2 | _, _ => 0
private def counterexampleLap5Int : Matrix (Fin 5) (Fin 5) ℤ := fun i j ↦
  match i.1, j.1 with
  | 0, 0 => 2  | 0, 1 => -1 | 0, 4 => -1 | 0, _ => 0
  | 1, 1 => 4  | 1, _ => -1
  | 2, 1 => -1 | 2, 2 => 1  | 2, _ => 0
  | 3, 1 => -1 | 3, 3 => 1  | 3, _ => 0
  | _, 0 => -1 | _, 1 => -1 | _, 4 => 2  | _, _ => 0
private def counterexampleM5NumInt : Matrix (Fin 5) (Fin 5) ℤ := fun i j ↦
  match i.1, j.1 with
  | 0, 0 => 179 | 0, 1 => 131 | 0, 2 => 159 | 0, 3 => 98  | 0, _ => 125
  | 1, 0 => 131 | 1, 1 => 169 | 1, 2 => 178 | 1, 3 => 125 | 1, _ => 127
  | 2, 0 => 159 | 2, 1 => 178 | 2, 2 => 276 | 2, 3 => 156 | 2, _ => 157
  | 3, 0 => 98  | 3, 1 => 125 | 3, 2 => 156 | 3, 3 => 202 | 3, _ => 105
  | _, 0 => 125 | _, 1 => 127 | _, 2 => 157 | _, 3 => 105 | _, _ => 174

/-- The concatenation of `counterexampleOneHot1` and `counterexampleOneHot2` is not
`counterexampleLaplacian5`-good (`M 1 1 = 169 / 187 < 178 / 187 = M 1 2`). -/
theorem not_isGoodFor_stack_counterexampleOneHot :
    ¬IsGoodFor (stackEmbeddings counterexampleOneHot1 counterexampleOneHot2)
        counterexampleLaplacian5 := by
  set x := stackEmbeddings counterexampleOneHot1 counterexampleOneHot2
  set X := xᵀ * x; set Y := counterexampleLaplacian5
  have hX_val : X = counterexampleGram5Int.map Int.cast := by
    rw [show X = counterexampleOneHot1ᵀ * counterexampleOneHot1 +
      counterexampleOneHot2ᵀ * counterexampleOneHot2 from transpose_stackEmbeddings_mul_self _ _]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue,
        transpose_apply, counterexampleOneHot1, counterexampleOneHot2, oneHotMatrix_apply,
        Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two, map_apply,
        counterexampleGram5Int] <;> norm_num
  have hY_val : Y = counterexampleLap5Int.map Int.cast := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Y, counterexampleLaplacian5, Matrix.add_apply, edgeLaplacian_apply,
        diffVec_apply, Fin.isValue, Fin.ext_iff, map_apply, counterexampleLap5Int] <;> norm_num
  have hinv_eq : (1 + X * Y)⁻¹ * X = (1 / (187 : ℝ)) • counterexampleM5NumInt.map Int.cast :=
    inv_one_add_mul_eq_of_int_id (posSemidef_gramMatrix x)
      isLaplacian_counterexampleLaplacian5 counterexampleGram5Int counterexampleLap5Int
      counterexampleM5NumInt (d := 187) (by norm_num) hX_val hY_val (by decide)
  intro hgood; change IsGoodGramFor X Y at hgood
  rw [isGoodGramFor_def, hinv_eq, isMaxDiagDominant_def] at hgood
  have h12 := hgood 1 2
  simp only [Matrix.smul_apply, map_apply, smul_eq_mul, counterexampleM5NumInt, Fin.isValue] at h12
  norm_num at h12

/-- **One-hot encodings are not closed under concatenation**: there exist two one-hot encodings
`x₁, x₂ : Matrix (Fin 3) (Fin 5) ℝ` whose concatenation `stackEmbeddings x₁ x₂` is not a good
embedding. -/
theorem exists_oneHotEncodings_stack_not_good :
    ∃ x₁ x₂ : Matrix (Fin 3) (Fin 5) ℝ,
      IsOneHotEncoding x₁ ∧ IsOneHotEncoding x₂ ∧ ¬IsGoodEmbedding (stackEmbeddings x₁ x₂) :=
  ⟨counterexampleOneHot1, counterexampleOneHot2, isOneHotEncoding_counterexampleOneHot1,
    isOneHotEncoding_counterexampleOneHot2, fun h ↦
      not_isGoodFor_stack_counterexampleOneHot
        (h counterexampleLaplacian5 isLaplacian_counterexampleLaplacian5)⟩

end ConcatenationCounterexamples

/-! ### 4. Asymptotic identity concatenation: doubly stochastic bound, erratum, and repairs -/

section AsymptoticIdentity

open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]; simp [sq]

/-- Every column of `(1 + Y)⁻¹` sums to `1` for any Laplacian matrix `Y`. -/
theorem IsLaplacian.colSum_inv_one_add {Alt : Type*} [Fintype Alt] [DecidableEq Alt]
    {Y : Matrix Alt Alt ℝ} (hY : IsLaplacian Y) (b : Alt) :
    ∑ a : Alt, (1 + Y)⁻¹ a b = 1 := by
  have hmul : (1 + Y) * (1 + Y)⁻¹ = 1 :=
    mul_nonsing_inv (1 + Y) ((isUnit_iff_isUnit_det _).mp hY.isSuperLaplacian_one_add.isUnit)
  have hsum : (∑ c : Alt, ((1 + Y) * (1 + Y)⁻¹) c b) = ∑ c : Alt, (1 : Matrix Alt Alt ℝ) c b :=
    congrArg (fun M : Matrix Alt Alt ℝ ↦ ∑ c : Alt, M c b) hmul
  have hrhs : (∑ c : Alt, (1 : Matrix Alt Alt ℝ) c b) = 1 := by simp [Matrix.one_apply]
  have hlhs : (∑ c : Alt, ((1 + Y) * (1 + Y)⁻¹) c b) = ∑ k : Alt, (1 + Y)⁻¹ k b := by
    simp only [Matrix.mul_apply, Matrix.add_apply]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_mul, Finset.sum_add_distrib, hY.colSum_eq_zero k]; simp [Matrix.one_apply]
  linarith

/-- Every row of `(1 + Y)⁻¹` sums to `1` for any Laplacian matrix `Y`. -/
theorem IsLaplacian.rowSum_inv_one_add {Alt : Type*} [Fintype Alt] [DecidableEq Alt]
    {Y : Matrix Alt Alt ℝ} (hY : IsLaplacian Y) (a : Alt) :
    ∑ b : Alt, (1 + Y)⁻¹ a b = 1 := by
  simp_rw [hY.isSuperLaplacian_one_add.inv_isSymm.apply _ a]; exact hY.colSum_inv_one_add a

/-- For any Laplacian matrix `Y` on a nontrivial alternative set, `diagDom Y ≤ 1`. -/
theorem IsLaplacian.diagDom_le_one {Alt : Type*} [Fintype Alt] [DecidableEq Alt] [Nontrivial Alt]
    {Y : Matrix Alt Alt ℝ} (hY : IsLaplacian Y) : diagDom Y ≤ 1 := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne Alt
  have hnonneg := hY.isSuperLaplacian_one_add.inv_nonneg
  calc diagDom Y ≤ (1 + Y)⁻¹ a a - (1 + Y)⁻¹ a b := diagDom_le_sub Y hab
    _ ≤ (1 + Y)⁻¹ a a := sub_le_self _ (hnonneg a b)
    _ ≤ ∑ c : Alt, (1 + Y)⁻¹ a c := Finset.single_le_sum (fun c _ ↦ hnonneg a c) (Finset.mem_univ a)
    _ = 1 := hY.rowSum_inv_one_add a

private lemma weighted_cauchy_schwarz {ι : Type*} (s : Finset ι) {p x : ι → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) :
    (∑ i ∈ s, p i * x i) ^ 2 ≤ (∑ i ∈ s, p i) * (∑ i ∈ s, p i * x i ^ 2) := by
  have hlagrange : (∑ i ∈ s, ∑ j ∈ s, p i * p j * (x i - x j) ^ 2) =
      2 * ((∑ i ∈ s, p i) * (∑ i ∈ s, p i * x i ^ 2) - (∑ i ∈ s, p i * x i) ^ 2) := by
    have hexp : (∑ i ∈ s, ∑ j ∈ s, p i * p j * (x i - x j) ^ 2) =
        ∑ i ∈ s, ∑ j ∈ s,
          ((p i * x i ^ 2) * p j - 2 * ((p i * x i) * (p j * x j)) + p i * (p j * x j ^ 2)) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hexp]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, p i * p j * (x i - x j) ^ 2 :=
    Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦
      mul_nonneg (mul_nonneg (hp i hi) (hp j hj)) (sq_nonneg _)
  linarith

/-- Doubly stochastic left Frobenius contraction: for any Laplacian matrix `Y` and square matrix
`U`, `‖(1 + Y)⁻¹ * U‖_F ≤ ‖U‖_F`. -/
theorem IsLaplacian.frobenius_norm_inv_one_add_mul_le {Alt : Type*} [Fintype Alt] [DecidableEq Alt]
    {Y : Matrix Alt Alt ℝ} (hY : IsLaplacian Y) (U : Matrix Alt Alt ℝ) :
    ‖(1 + Y)⁻¹ * U‖ ≤ ‖U‖ := by
  set B := (1 + Y)⁻¹
  have hB_nonneg := hY.isSuperLaplacian_one_add.inv_nonneg
  have hsq : ‖B * U‖ ^ 2 ≤ ‖U‖ ^ 2 := by
    rw [frobenius_norm_sq, frobenius_norm_sq]
    have hrow : ∀ i j : Alt, ((B * U) i j) ^ 2 ≤ ∑ k : Alt, B i k * U k j ^ 2 := fun i j ↦ by
      rw [Matrix.mul_apply]
      calc (∑ k : Alt, B i k * U k j) ^ 2
          ≤ (∑ k : Alt, B i k) * ∑ k : Alt, B i k * U k j ^ 2 :=
            weighted_cauchy_schwarz Finset.univ fun k _ ↦ hB_nonneg i k
        _ = ∑ k : Alt, B i k * U k j ^ 2 := by rw [hY.rowSum_inv_one_add i, one_mul]
    calc (∑ i : Alt, ∑ j : Alt, ((B * U) i j) ^ 2)
        ≤ ∑ i : Alt, ∑ j : Alt, ∑ k : Alt, B i k * U k j ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hrow i j
      _ = ∑ k : Alt, (∑ i : Alt, B i k) * ∑ j : Alt, U k j ^ 2 := by
          simp_rw [Finset.sum_comm (f := fun j k ↦ B _ k * U k j ^ 2)]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ by simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = ∑ k : Alt, ∑ j : Alt, U k j ^ 2 :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hY.colSum_inv_one_add k, one_mul]
  nlinarith [norm_nonneg (B * U), norm_nonneg U]

/-- Doubly stochastic right Frobenius contraction: for any Laplacian matrix `Y` and square matrix
`U`, `‖U * (1 + Y)⁻¹‖_F ≤ ‖U‖_F`. -/
theorem IsLaplacian.frobenius_norm_mul_inv_one_add_le {Alt : Type*} [Fintype Alt] [DecidableEq Alt]
    {Y : Matrix Alt Alt ℝ} (hY : IsLaplacian Y) (U : Matrix Alt Alt ℝ) :
    ‖U * (1 + Y)⁻¹‖ ≤ ‖U‖ := by
  calc ‖U * (1 + Y)⁻¹‖ = ‖(U * (1 + Y)⁻¹)ᵀ‖ := (Matrix.frobenius_norm_transpose _).symm
    _ = ‖(1 + Y)⁻¹ * Uᵀ‖ := by rw [transpose_mul, hY.isSuperLaplacian_one_add.inv_isSymm.eq]
    _ ≤ ‖Uᵀ‖ := hY.frobenius_norm_inv_one_add_mul_le Uᵀ
    _ = ‖U‖ := Matrix.frobenius_norm_transpose U

private lemma isUnit_and_norm_inv_one_add_sub_one_le {Alt : Type*} [Fintype Alt] [DecidableEq Alt]
    {F : Matrix Alt Alt ℝ} (hF : ‖F‖ < 1) :
    IsUnit (1 + F) ∧ ‖(1 + F)⁻¹ - 1‖ ≤ ‖F‖ / (1 - ‖F‖) := by
  have ht : ‖-F‖ < 1 := by simpa using hF
  have hu : IsUnit (1 + F) := by simpa [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one ht
  have hmul : (1 + F) * (1 + F)⁻¹ = 1 := mul_nonsing_inv (1 + F) ((isUnit_iff_isUnit_det _).mp hu)
  set U := (1 + F)⁻¹ - 1
  have hU_eq : U = -F - F * U := by
    ext i j
    have hexp : ((1 + F) * (U + 1)) i j = ((1 + F) * (1 + F)⁻¹) i j := by simp [U]
    rw [hmul] at hexp
    simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
      Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply] at hexp ⊢
    linarith
  have hU_le : ‖U‖ ≤ ‖F‖ + ‖F‖ * ‖U‖ := by
    calc ‖U‖ = ‖-F - F * U‖ := by conv_lhs => rw [hU_eq]
      _ ≤ ‖-F‖ + ‖F * U‖ := norm_sub_le _ _
      _ ≤ ‖F‖ + ‖F‖ * ‖U‖ := by rw [norm_neg]; exact add_le_add le_rfl (norm_mul_le F U)
  exact ⟨hu, (le_div_iff₀ (sub_pos.mpr hF)).mpr (by linarith)⟩

private lemma abs_add_abs_apply_le_sqrt_two_mul_frobenius {Alt : Type*} [Fintype Alt]
    [DecidableEq Alt] (D : Matrix Alt Alt ℝ) {a b : Alt} (hab : a ≠ b) :
    |D a a| + |D a b| ≤ Real.sqrt 2 * ‖D‖ := by
  have hpair : D a a ^ 2 + D a b ^ 2 ≤ ‖D‖ ^ 2 := by
    rw [frobenius_norm_sq]
    have hrow : D a a ^ 2 + D a b ^ 2 ≤ ∑ j : Alt, D a j ^ 2 := by
      rw [← Finset.sum_pair (f := fun j ↦ D a j ^ 2) hab]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    exact hrow.trans (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ a))
  have hsq : (|D a a| + |D a b|) ^ 2 ≤ (Real.sqrt 2 * ‖D‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [sq_nonneg (|D a a| - |D a b|), sq_abs (D a a), sq_abs (D a b)]
  nlinarith [abs_nonneg (D a a), abs_nonneg (D a b),
    mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg D)]

/-- On a subsingleton alternative set (`A ≤ 1`), every embedding is automatically good. -/
theorem isGoodEmbedding_of_subsingleton {Alt Feat : Type*} [Fintype Alt] [DecidableEq Alt]
    [Subsingleton Alt] [Fintype Feat] (x : Matrix Feat Alt ℝ) : IsGoodEmbedding x := by
  intro Y _ a b; rw [Subsingleton.elim a b]

/-- **Quantitative perturbation goodness theorem for `1 + (1 / μ) • X`**: for any positive
semidefinite matrix `X : Matrix Alt Alt ℝ`, any Laplacian matrix `Y` on `[Nontrivial Alt]`, and any
`μ > 3 * √A * ‖X‖_F / diagDom Y`, `(1 + ((1 + (1 / μ) • X) * Y))⁻¹ * (1 + (1 / μ) • X)` is
strictly max-diagonally dominant, hence `1 + (1 / μ) • X` is `Y`-good. -/
theorem isGoodGramFor_one_add_inv_smul_of_lt {Alt : Type*} [Fintype Alt] [DecidableEq Alt]
    [Nontrivial Alt] {X Y : Matrix Alt Alt ℝ} (hX : X.PosSemidef) (hY : IsLaplacian Y) {μ : ℝ}
    (hμ : 3 * Real.sqrt (Fintype.card Alt : ℝ) * ‖X‖ / diagDom Y < μ) :
    IsGoodGramFor (1 + (1 / μ) • X) Y := by
  have hdd_pos : 0 < diagDom Y := hY.diagDom_pos
  have hdd_le_one : diagDom Y ≤ 1 := hY.diagDom_le_one
  have hsqrt2_le : Real.sqrt 2 ≤ Real.sqrt (Fintype.card Alt : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Fintype.one_lt_card)
  have hsqrtA_gt_one : 1 < Real.sqrt (Fintype.card Alt : ℝ) :=
    lt_of_lt_of_le (by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)) hsqrt2_le
  by_cases hX0 : X = 0
  · subst hX0; rw [smul_zero, add_zero, isGoodGramFor_def, Matrix.one_mul, Matrix.mul_one]
    exact hY.isSuperLaplacian_one_add.inv_isMaxDiagDominant
  · have hX_pos : 0 < ‖X‖ := norm_pos_iff.mpr hX0
    have hμ_pos : 0 < μ := lt_trans (by positivity) hμ
    have h3X_lt : 3 * Real.sqrt (Fintype.card Alt : ℝ) * ‖X‖ < μ * diagDom Y :=
      (div_lt_iff₀ hdd_pos).mp hμ
    have h3_lt_μ : 3 * ‖X‖ < μ := by
      nlinarith [mul_le_mul_of_nonneg_left hdd_le_one hμ_pos.le]
    set E₁ : Matrix Alt Alt ℝ := (1 / μ) • X; set r : ℝ := ‖E₁‖
    have hr_eq : r = ‖X‖ / μ := by simp [r, E₁, norm_smul, abs_of_pos hμ_pos, div_eq_inv_mul]
    have hr_lt : r < 1 / 3 := by rw [hr_eq, div_lt_iff₀ hμ_pos]; linarith
    set B : Matrix Alt Alt ℝ := (1 + Y)⁻¹; set F : Matrix Alt Alt ℝ := E₁ - E₁ * B
    have h1YB : (1 + Y) * B = 1 :=
      mul_nonsing_inv (1 + Y) ((isUnit_iff_isUnit_det _).mp hY.isSuperLaplacian_one_add.isUnit)
    have hF_norm : ‖F‖ ≤ 2 * r :=
      (norm_sub_le _ _).trans
        ((add_le_add le_rfl (hY.frobenius_norm_mul_inv_one_add_le E₁)).trans_eq (two_mul r).symm)
    have hF_lt_one : ‖F‖ < 1 := by linarith
    obtain ⟨huF, hinvF_bound⟩ := isUnit_and_norm_inv_one_add_sub_one_le hF_lt_one
    have hdF : IsUnit (1 + F).det := (isUnit_iff_isUnit_det _).mp huF
    have hG_psd : (1 + E₁).PosSemidef := by
      refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr
        (isSymm_one.add ((isHermitian_iff_isSymm.mp hX.isHermitian).smul _))) fun v ↦ ?_
      change 0 ≤ v ⬝ᵥ ((1 + E₁) *ᵥ v)
      rw [add_mulVec, one_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i))
        (mul_nonneg (by positivity) (by simpa using hX.dotProduct_mulVec_nonneg v))
    have hdGY : IsUnit (1 + (1 + E₁) * Y).det :=
      (isUnit_iff_isUnit_det _).mp (isUnit_one_add_mul_of_isLaplacian hG_psd hY)
    have hGY_B : (1 + (1 + E₁) * Y) * B = 1 + F := by
      have hYB : Y * B = 1 - B := by
        have h := h1YB; rw [Matrix.add_mul, Matrix.one_mul] at h; exact eq_sub_iff_add_eq'.mpr h
      have hexp : (1 + (1 + E₁) * Y) * B = (1 + Y) * B + E₁ * (Y * B) := by
        simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]; abel
      rw [hexp, h1YB, hYB, Matrix.mul_sub, Matrix.mul_one]
    set M : Matrix Alt Alt ℝ := (1 + (1 + E₁) * Y)⁻¹ * (1 + E₁)
    have hMB_eq : M - B = B * ((1 + F)⁻¹ * (E₁ * B)) := by
      have hcheck : (1 + (1 + E₁) * Y) * (B * ((1 + F)⁻¹ * (1 + E₁))) = 1 + E₁ := by
        rw [← Matrix.mul_assoc, hGY_B, ← Matrix.mul_assoc (1 + F), mul_nonsing_inv _ hdF,
          Matrix.one_mul]
      have hM_eq : M = B * ((1 + F)⁻¹ * (1 + E₁)) := by
        calc M = (1 + (1 + E₁) * Y)⁻¹ * ((1 + (1 + E₁) * Y) * (B * ((1 + F)⁻¹ * (1 + E₁)))) := by
              rw [hcheck]
          _ = B * ((1 + F)⁻¹ * (1 + E₁)) := nonsing_inv_mul_cancel_left _ _ hdGY
      have hsum_F : (1 + F) * (1 + (1 + F)⁻¹ * (E₁ * B)) = 1 + E₁ := by
        rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, mul_nonsing_inv _ hdF,
          Matrix.one_mul]; dsimp only [F]; abel
      have hdiff_F : (1 + F)⁻¹ * (1 + E₁) = 1 + (1 + F)⁻¹ * (E₁ * B) := by
        calc (1 + F)⁻¹ * (1 + E₁)
            = (1 + F)⁻¹ * ((1 + F) * (1 + (1 + F)⁻¹ * (E₁ * B))) := by rw [hsum_F]
          _ = 1 + (1 + F)⁻¹ * (E₁ * B) := nonsing_inv_mul_cancel_left _ _ hdF
      rw [hM_eq, hdiff_F, Matrix.mul_add, Matrix.mul_one, add_sub_cancel_left]
    have hMB_norm : ‖M - B‖ ≤ 3 * r := by
      have h1F_pos : 0 < 1 - ‖F‖ := sub_pos.mpr hF_lt_one
      have hE1B_norm : ‖E₁ * B‖ ≤ r := hY.frobenius_norm_mul_inv_one_add_le E₁
      have hstep1 : ‖(1 + F)⁻¹ * (E₁ * B)‖ ≤ (1 + ‖(1 + F)⁻¹ - 1‖) * r := by
        rw [show (1 + F)⁻¹ * (E₁ * B) = E₁ * B + ((1 + F)⁻¹ - 1) * (E₁ * B) by
          rw [Matrix.sub_mul, Matrix.one_mul, add_sub_cancel]]
        exact ((norm_add_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))).trans
          (by rw [← one_add_mul]; exact mul_le_mul_of_nonneg_left hE1B_norm (by positivity))
      have hle1 : 1 + ‖(1 + F)⁻¹ - 1‖ ≤ 1 / (1 - ‖F‖) :=
        (add_le_add le_rfl hinvF_bound).trans_eq (by field_simp [h1F_pos.ne']; ring)
      have hle2 : 1 / (1 - ‖F‖) ≤ 3 := by rw [div_le_iff₀ h1F_pos]; linarith
      exact (hMB_eq ▸ hY.frobenius_norm_inv_one_add_mul_le _).trans
        (hstep1.trans (by nlinarith [norm_nonneg E₁]))
    refine IsStrictlyMaxDiagDominant.isMaxDiagDominant fun a b hab ↦ ?_
    have hentry_diff : M a a - M a b = (B a a - B a b) + ((M - B) a a - (M - B) a b) := by
      simp only [Matrix.sub_apply]; ring
    have herr : |(M - B) a a| + |(M - B) a b| < diagDom Y := by
      calc |(M - B) a a| + |(M - B) a b|
          ≤ Real.sqrt 2 * ‖M - B‖ := abs_add_abs_apply_le_sqrt_two_mul_frobenius (M - B) hab
        _ ≤ Real.sqrt (Fintype.card Alt : ℝ) * (3 * r) :=
            mul_le_mul hsqrt2_le hMB_norm (norm_nonneg _) (Real.sqrt_nonneg _)
        _ = 3 * Real.sqrt (Fintype.card Alt : ℝ) * ‖X‖ / μ := by rw [hr_eq]; ring
        _ < diagDom Y := by rw [div_lt_iff₀ hμ_pos, mul_comm (diagDom Y) μ]; exact h3X_lt
    linarith [diagDom_le_sub Y hab, neg_abs_le ((M - B) a a), le_abs_self ((M - B) a b)]

/-- **Repaired asymptotic identity concatenation (Gram-linear scaling `[I, x / √λ]ᵀ`)**: for any
embedding `x : Matrix Feat Alt ℝ`, any Laplacian matrix `Y` on `[Nontrivial Alt]`, and any
`lam > 3 * √A * ‖gramMatrix x‖_F / diagDom Y`, the concatenated embedding
`stackEmbeddings 1 ((1 / √lam) • x)` (whose Gram matrix is `1 + (1 / lam) • gramMatrix x`) is
`Y`-good. -/
theorem isGoodFor_stackEmbeddings_one_inv_sqrt_smul {Alt Feat : Type*} [Fintype Alt]
    [DecidableEq Alt] [Nontrivial Alt] [Fintype Feat] (x : Matrix Feat Alt ℝ)
    {Y : Matrix Alt Alt ℝ} (hY : IsLaplacian Y) {lam : ℝ}
    (hlam : 3 * Real.sqrt (Fintype.card Alt : ℝ) * ‖gramMatrix x‖ / diagDom Y < lam) :
    IsGoodFor (stackEmbeddings (1 : Matrix Alt Alt ℝ) ((1 / Real.sqrt lam) • x)) Y := by
  have hdd_pos : 0 < diagDom Y := hY.diagDom_pos
  have hlam_pos : 0 < lam := lt_of_le_of_lt (by positivity) hlam
  rw [isGoodFor_def, transpose_stackEmbeddings_mul_self, transpose_one, Matrix.one_mul,
    transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    show 1 / Real.sqrt lam * (1 / Real.sqrt lam) = 1 / lam by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hlam_pos.le], ← gramMatrix_def]
  exact isGoodGramFor_one_add_inv_smul_of_lt (posSemidef_gramMatrix x) hY hlam

/-- **Repaired asymptotic identity concatenation (homogeneous `[I, x / λ]ᵀ` scaling)**: for any
embedding `x : Matrix Feat Alt ℝ`, any Laplacian matrix `Y` on `[Nontrivial Alt]`, and any `lam`
satisfying `3 * √A * ‖gramMatrix x‖_F / diagDom Y < lam ^ 2`, the concatenated embedding
`stackEmbeddings 1 ((1 / lam) • x)` is `Y`-good. -/
theorem isGoodFor_stackEmbeddings_one_inv_smul_of_lt_sq {Alt Feat : Type*} [Fintype Alt]
    [DecidableEq Alt] [Nontrivial Alt] [Fintype Feat] (x : Matrix Feat Alt ℝ)
    {Y : Matrix Alt Alt ℝ} (hY : IsLaplacian Y) {lam : ℝ}
    (hlam : 3 * Real.sqrt (Fintype.card Alt : ℝ) * ‖gramMatrix x‖ / diagDom Y < lam ^ 2) :
    IsGoodFor (stackEmbeddings (1 : Matrix Alt Alt ℝ) ((1 / lam) • x)) Y := by
  rw [isGoodFor_def, transpose_stackEmbeddings_mul_self, transpose_one, Matrix.one_mul,
    transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    show 1 / lam * (1 / lam) = 1 / lam ^ 2 by rw [div_mul_div_comm, one_mul, sq], ← gramMatrix_def]
  exact isGoodGramFor_one_add_inv_smul_of_lt (posSemidef_gramMatrix x) hY hlam

/-- Linear-in-`‖x‖_F` sufficient condition for `[I, x / λ]ᵀ` to be `Y`-good: if `0 < lam` and
`√(3 * √A / diagDom Y) * ‖x‖_F < lam`, then `stackEmbeddings 1 ((1 / lam) • x)` is `Y`-good. -/
theorem isGoodFor_stackEmbeddings_one_inv_smul_of_norm_lt {Alt Feat : Type*} [Fintype Alt]
    [DecidableEq Alt] [Nontrivial Alt] [Fintype Feat] (x : Matrix Feat Alt ℝ)
    {Y : Matrix Alt Alt ℝ} (hY : IsLaplacian Y) {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam : Real.sqrt (3 * Real.sqrt (Fintype.card Alt : ℝ) / diagDom Y) * ‖x‖ < lam) :
    IsGoodFor (stackEmbeddings (1 : Matrix Alt Alt ℝ) ((1 / lam) • x)) Y := by
  refine isGoodFor_stackEmbeddings_one_inv_smul_of_lt_sq x hY ?_
  have hdd_pos : 0 < diagDom Y := hY.diagDom_pos
  have hc_nonneg : 0 ≤ 3 * Real.sqrt (Fintype.card Alt : ℝ) / diagDom Y := by positivity
  have hgram_le : ‖gramMatrix x‖ ≤ ‖x‖ ^ 2 := by
    rw [gramMatrix_def, sq]
    simpa only [Matrix.frobenius_norm_transpose] using Matrix.frobenius_norm_mul xᵀ x
  have hlhs_nonneg : 0 ≤ Real.sqrt (3 * Real.sqrt (Fintype.card Alt : ℝ) / diagDom Y) * ‖x‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x)
  have hsq_lt : (Real.sqrt (3 * Real.sqrt (Fintype.card Alt : ℝ) / diagDom Y) * ‖x‖) ^ 2 <
      lam ^ 2 := by nlinarith
  rw [mul_pow, Real.sq_sqrt hc_nonneg] at hsq_lt
  have heq : 3 * Real.sqrt (Fintype.card Alt : ℝ) * ‖gramMatrix x‖ / diagDom Y =
      (3 * Real.sqrt (Fintype.card Alt : ℝ) / diagDom Y) * ‖gramMatrix x‖ := by ring
  linarith [mul_le_mul_of_nonneg_left hgram_le hc_nonneg]

/-- **Counterexample to the unscaled `λ` vs `λ²` threshold for `[I, x / λ]ᵀ`**: on `Alt = Fin 2`
and `Feat = Fin 1`, with `x = [[1 / 100, 2 / 100]]`, `Y = edgeLaplacian 0 1`, `σ = 1` (so
`σ² • Y = Y`), and `lam = 1 / 125`, the literal inequality
`3 * √2 * ‖gramMatrix x‖_F / diagDom (σ² • Y) < lam` holds (`9 √2 / 2000 < 1 / 125`), yet
`stackEmbeddings 1 ((1 / lam) • x)` (`[I, x / λ]ᵀ`) is NOT `Y`-good. -/
theorem counterexample_literal_asymptotic_delta :
    ∃ (x : Matrix (Fin 1) (Fin 2) ℝ) (Y : Matrix (Fin 2) (Fin 2) ℝ) (σ lam : ℝ),
      IsLaplacian Y ∧ 0 < σ ∧ 0 < lam ∧
        3 * Real.sqrt (Fintype.card (Fin 2) : ℝ) * ‖gramMatrix x‖ / diagDom ((σ ^ 2) • Y) < lam ∧
        ¬IsGoodFor (stackEmbeddings (1 : Matrix (Fin 2) (Fin 2) ℝ) ((1 / lam) • x)) Y := by
  let x : Matrix (Fin 1) (Fin 2) ℝ := fun _ j ↦ if j = 0 then (1 / 100 : ℝ) else (2 / 100 : ℝ)
  let Y : Matrix (Fin 2) (Fin 2) ℝ := edgeLaplacian 0 1
  have hY : IsLaplacian Y := isLaplacian_edgeLaplacian 0 1
  have hnorm_gram : ‖gramMatrix x‖ = 1 / 2000 := by
    have hsq : ‖gramMatrix x‖ ^ 2 = (1 / 2000 : ℝ) ^ 2 := by
      rw [frobenius_norm_sq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [gramMatrix_apply]; dsimp [x]; norm_num
    nlinarith [norm_nonneg (gramMatrix x)]
  have hinv_1Y : (1 + Y)⁻¹ = twoByTwoSymm (2 / 3) (2 / 3) (1 / 3) := by
    have hd : IsUnit (1 + Y).det := (isUnit_iff_isUnit_det _).mp hY.isSuperLaplacian_one_add.isUnit
    let B : Matrix (Fin 2) (Fin 2) ℝ := twoByTwoSymm (2 / 3) (2 / 3) (1 / 3)
    have hmul : (1 + Y) * B = 1 := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [Y, B] <;> norm_num
    calc (1 + Y)⁻¹ = (1 + Y)⁻¹ * ((1 + Y) * B) := by rw [hmul, Matrix.mul_one]
      _ = B := nonsing_inv_mul_cancel_left _ _ hd
  have hdd : diagDom Y = 1 / 3 := by
    refine le_antisymm ?_ ?_
    · have h01 := diagDom_le_sub Y (by decide : (0 : Fin 2) ≠ 1)
      rw [hinv_1Y] at h01; simp only [twoByTwoSymm_apply_zero_zero,
        twoByTwoSymm_apply_zero_one] at h01; linarith
    · rw [diagDom_def, Finset.le_inf'_iff]; rintro ⟨i, j⟩ hp
      have hij : i ≠ j := (Finset.mem_offDiag.mp hp).2.2
      rw [hinv_1Y]; fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
  refine ⟨x, Y, 1, 1 / 125, hY, zero_lt_one, by norm_num, ?_, ?_⟩
  · simp only [one_pow, one_smul, Fintype.card_fin, Nat.cast_ofNat, hnorm_gram, hdd]
    have hsq : (Real.sqrt 2) ^ 2 < (16 / 9 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  · set x_lam := stackEmbeddings (1 : Matrix (Fin 2) (Fin 2) ℝ) ((1 / (1 / 125 : ℝ)) • x)
    set G := x_lamᵀ * x_lam
    have hG_val : G = twoByTwoSymm (41 / 16) (29 / 4) (25 / 8) := by
      change (stackEmbeddings (1 : Matrix (Fin 2) (Fin 2) ℝ) ((1 / (1 / 125 : ℝ)) • x))ᵀ *
        stackEmbeddings (1 : Matrix (Fin 2) (Fin 2) ℝ) ((1 / (1 / 125 : ℝ)) • x) = _
      rw [transpose_stackEmbeddings_mul_self, transpose_one, Matrix.one_mul, transpose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← gramMatrix_def]
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.add_apply, Matrix.one_apply,
          Matrix.smul_apply, smul_eq_mul, gramMatrix_apply, twoByTwoSymm_apply_zero_zero,
          twoByTwoSymm_apply_zero_one, twoByTwoSymm_apply_one_zero, twoByTwoSymm_apply_one_one]
         dsimp [x]; norm_num)
    have hdGY : IsUnit (1 + G * Y).det :=
      (isUnit_iff_isUnit_det _).mp (isUnit_one_add_mul_of_isLaplacian (posSemidef_gramMatrix _) hY)
    let M : Matrix (Fin 2) (Fin 2) ℝ := twoByTwoSymm (182 / 73) (257 / 73) (191 / 73)
    have hmul : (1 + G * Y) * M = G := by
      rw [Matrix.add_mul, Matrix.one_mul, hG_val]; ext i j
      simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [M, Y] <;> norm_num
    have hinv_eq : (1 + G * Y)⁻¹ * G = M := by
      calc (1 + G * Y)⁻¹ * G = (1 + G * Y)⁻¹ * ((1 + G * Y) * M) := by rw [hmul]
        _ = M := nonsing_inv_mul_cancel_left _ _ hdGY
    intro hgood; rw [isGoodFor_def, isGoodGramFor_def, hinv_eq, isMaxDiagDominant_def] at hgood
    have h01 := hgood 0 1; simp [M] at h01; linarith
end AsymptoticIdentity
end Papers.arxiv_2506_08616
