module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandip Kumar Maiti, Satyajit Sahoo,
   Gorachand Chakraborty, "Convexity of the Berezin range of operators on
   $\mathcal{H}_\gamma(\mathbb{D})$", arXiv:2505.24495, https://arxiv.org/abs/2505.24495. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_24495.Defs
public import PaperLib.Analysis.Complex.WeightedHardy.Composition
public import PaperLib.Dynamics.Complex.BlaschkeProduct
public import Mathlib.Analysis.Complex.Polynomial.Basic

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Multiplication Operators and Finite Blaschke Products on $\mathcal{H}_\gamma(\mathbb{D})$

Proves that polynomials and finite Blaschke products are weighted multipliers on
$\mathcal{H}_\gamma(\mathbb{D})$ for all $\gamma > 0$ (via `hγWeight_add_le_mul` and Neumann
series), proves `Ber(M_\varphi) = \varphi(\mathbb{D})`, classifies monomial, affine, conjugate,
and Blaschke Berezin ranges, gives a real-polynomial non-convexity counterexample, and proves
sharp repairs/disproofs for degenerate-parameter remarks under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_24495.hγWeight_add_le_mul`, `shiftPowOp`, `shiftPowOp_def`,
  `shiftPowOp_apply_of_mem`, `shiftPowOp_apply_of_notMem`, `coeff_shiftPowOp`,
  `norm_shiftPowOp_le`, `isWeightedMultiplier_monomial`, `isWeightedMultiplier_polynomial`,
  `isWeightedMultiplier_inv_one_sub_conj_mul`, `isWeightedMultiplier_blaschkeFactor`,
  `isWeightedMultiplier_blaschkeProduct`, `isWeightedMultiplier_to_rkhs`,
  `rkhs_multiplierOp_eq_multiplierCLM`: weighted multipliers for `γ > 0` and RKHS bridge.
* `Papers.arxiv_2505_24495.thm_3_8_isDiscWeight`, `thm_3_8`,
  `not_finiteDimensional_range_monomial`, `not_finiteDimensional_range_polynomial`:
  Berezin range/convexity and infinite-rank refutation for all nonzero polynomials.
* `Papers.arxiv_2505_24495.cor_3_4`, `cor_3_4_zero_disproof`,
  `isWeightedMultiplier_const_mul_monomial`, `cor_3_5`, `cor_3_5_degenerate_disproof`,
  `isWeightedMultiplier_affine_monomial`, `cor_3_6`, `cor_3_6_degenerate_disproof`,
  `remark_nonconvex_real_poly`, `cor_3_7`: monomial/affine disc ranges, conjugation closure,
  and non-convexity counterexample.
* `Papers.arxiv_2505_24495.finiteBlaschkeProductPaper`, `finiteBlaschkeProductPaper_def`,
  `finiteBlaschkeProductPaper_nil`, `finiteBlaschkeProductPaper_eq_blaschkeProduct`,
  `isWeightedMultiplier_finiteBlaschkeProductPaper`, `blaschkeProduct_image_ball`, `thm_3_9`,
  `thm_3_9_paper`, `thm_3_9_deg_zero_disproof`, `isWeightedMultiplier_scaledBlaschkeFactor`,
  `cor_3_8`, `cor_3_8_typo_disproof`, `remark_blaschke_scaled`: Blaschke surjectivity and ranges.

## Source correspondence (`main.tex`, Section 3.2)

- Lines 846–854: `not_finiteDimensional_range_monomial`, `not_finiteDimensional_range_polynomial`.
- Lines 855–880 (Thm. 3.8 `\label{th:berezin range_mult}` & Remark 3.11): `thm_3_8_isDiscWeight`,
  `thm_3_8`, `isWeightedMultiplier_to_rkhs`, `rkhs_multiplierOp_eq_multiplierCLM`.
- Lines 881–912 (Cors. 3.4–3.6): `cor_3_4`, `cor_3_4_zero_disproof`, `cor_3_5`,
  `cor_3_5_degenerate_disproof`, `cor_3_6`, `cor_3_6_degenerate_disproof`.
- Lines 915, 942–950 (Remark 3.12 & Cor. 3.7): `remark_nonconvex_real_poly`, `cor_3_7`.
- Lines 959–989 (Def. 3.1, Thm. 3.9, Cor. 3.8 & remark): `finiteBlaschkeProductPaper`,
  `finiteBlaschkeProductPaper_eq_blaschkeProduct`, `blaschkeProduct_image_ball`, `thm_3_9`,
  `thm_3_9_paper`, `thm_3_9_deg_zero_disproof`, `cor_3_8`, `cor_3_8_typo_disproof`,
  `remark_blaschke_scaled`.

## Formalization Notes

- Finite-rank remark (`854`): `M_p` has infinite-dimensional range for every nonzero polynomial
  `p` (`not_finiteDimensional_range_monomial`, `not_finiteDimensional_range_polynomial`).
- Cors. 3.4–3.6 (`881-912`): tacit $\mathbb{N}_{\ge 1}$ and $A \neq 0$ convention notes
  (`cor_3_4_zero_disproof`, `cor_3_5_degenerate_disproof`, `cor_3_6_degenerate_disproof`).
- Def. 3.1 (`963`) & Thm. 3.9 (`966-979`): `963` prints `\alpha_k \neq 0` for `\alpha_k = 0`;
  Thm. 3.9 needs deg. `≥ 1` (`thm_3_9_deg_zero_disproof`), `970` prints `B(z) = 1` on `𝕋`.
- Cor. 3.8 (`985-988`) & `989`: prints `\zeta ∈ \mathbb{D}` for `|\zeta| = 1`; `\zeta = 1/2` gives
  `ball 0 (1/2) ≠ ball 0 1` (`cor_3_8_typo_disproof`), `\zeta = 0` gives `{0}`
  (`remark_blaschke_scaled`).
-/

public section

noncomputable section

open Filter InnerProductSpace Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate Papers.arxiv_2505_24495

namespace Papers.arxiv_2505_24495

open Complex (WeightedHardySpace IsDiscWeight IsWeightedMultiplier blaschkeFactor
  blaschkeProduct IsUnitDiscBlaschkeZeros)
open Polynomial (X C)

/-! ### Section 1: Weighted Multipliers for All $\gamma > 0$ and RKHS Bridge -/

private lemma hγWeight_add_le_mul_of_lt_one {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (k m : ℕ) :
    hγWeight γ (k + m) ≤ hγWeight γ m * hγWeight γ k := by
  induction m with
  | zero => simp [hγWeight_zero hγ0]
  | succ m ih =>
    rw [← add_assoc, hγWeight_succ hγ0 (k + m), hγWeight_succ hγ0 m]
    have hratio : (((k + m : ℕ) : ℝ) + 1) / (((k + m : ℕ) : ℝ) + γ) ≤
        ((m : ℝ) + 1) / ((m : ℝ) + γ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ (k : ℝ) * (1 - γ) := mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hγ1.le)
      push_cast; linarith
    exact (mul_le_mul hratio ih (hγWeight_pos γ (k + m)).le (by positivity)).trans_eq (by ring)

private lemma hγWeight_succ_le_div {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    hγWeight γ (n + 1) ≤ ((n : ℝ) + 1) / γ := by
  induction n with
  | zero => rw [hγWeight_succ hγ 0, hγWeight_zero hγ]; simp
  | succ n ih =>
    rw [hγWeight_succ hγ (n + 1)]
    have hle1 : ((n : ℝ) + 1) / (((n + 1 : ℕ) : ℝ) + γ) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by push_cast; linarith)
    have h1 := mul_le_mul_of_nonneg_left ih (by positivity :
      0 ≤ (((n + 1 : ℕ) : ℝ) + 1) / (((n + 1 : ℕ) : ℝ) + γ))
    have h2 := mul_le_mul_of_nonneg_right hle1 (by positivity : 0 ≤ (((n + 1 : ℕ) : ℝ) + 1) / γ)
    linarith [show (((n + 1 : ℕ) : ℝ) + 1) / (((n + 1 : ℕ) : ℝ) + γ) * (((n : ℝ) + 1) / γ) =
      ((n : ℝ) + 1) / (((n + 1 : ℕ) : ℝ) + γ) * ((((n + 1 : ℕ) : ℝ) + 1) / γ) from by ring]

private lemma hγWeight_le_add_one_div {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (m : ℕ) :
    hγWeight γ m ≤ ((m : ℝ) + 1) / γ := by
  cases m with
  | zero =>
    rw [hγWeight_zero hγ0, Nat.cast_zero, zero_add]; exact (le_div_iff₀ hγ0).mpr (by linarith)
  | succ n =>
    exact (hγWeight_succ_le_div hγ0 n).trans
      (div_le_div_of_nonneg_right (by push_cast; linarith) hγ0.le)

/-- Polynomial growth bound on shifts of `hγWeight γ` valid for every `γ > 0`. -/
theorem hγWeight_add_le_mul {γ : ℝ} (hγ : 0 < γ) (k m : ℕ) :
    hγWeight γ (k + m) ≤ max 1 (((m : ℝ) + 1) / γ) * hγWeight γ k := by
  by_cases h1 : 1 ≤ γ
  · exact (hγWeight_antitone h1 (Nat.le_add_right k m)).trans
      (le_mul_of_one_le_left (hγWeight_pos γ k).le (le_max_left _ _))
  · have hlt : γ < 1 := lt_of_not_ge h1
    exact (hγWeight_add_le_mul_of_lt_one hγ hlt k m).trans
      (mul_le_mul_of_nonneg_right ((hγWeight_le_add_one_div hγ hlt.le m).trans
        (le_max_right _ _)) (hγWeight_pos γ k).le)

private lemma shiftPow_term_le {γ : ℝ} (hγ : 0 < γ) (m : ℕ) (f : WeightedHardySpace (hγWeight γ))
    (k : ℕ) :
    ‖f.coeff k‖ ^ 2 * hγWeight γ (k + m) ≤
      max 1 (((m : ℝ) + 1) / γ) * (‖f.coeff k‖ ^ 2 * hγWeight γ k) :=
  (mul_le_mul_of_nonneg_left (hγWeight_add_le_mul hγ k m) (sq_nonneg _)).trans_eq (by ring)

private lemma summable_shiftPow_coeff {γ : ℝ} (hγ : 0 < γ) (m : ℕ)
    (f : WeightedHardySpace (hγWeight γ)) :
    Summable (fun n : ℕ ↦ ‖if m ≤ n then f.coeff (n - m) else 0‖ ^ 2 * hγWeight γ n) := by
  rw [← summable_nat_add_iff m]
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _) (hγWeight_pos γ _).le)
    (fun k ↦ ?_) (f.summable_norm_sq_mul.mul_left (max 1 (((m : ℝ) + 1) / γ)))
  simpa only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel] using shiftPow_term_le hγ m f k

/-- Bounded shift-power multiplication operator `f ↦ (z ↦ z ^ m * f z)` on `H_γ(𝔻)`. -/
def shiftPowOp (γ : ℝ) (hγ : 0 < γ) (m : ℕ) :
    WeightedHardySpace (hγWeight γ) →L[ℂ] WeightedHardySpace (hγWeight γ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ WeightedHardySpace.ofCoeff
        (fun n ↦ if m ≤ n then f.coeff (n - m) else 0) (summable_shiftPow_coeff hγ m f)
      map_add' := fun f g ↦ WeightedHardySpace.ext_coeff fun n ↦ by
        simp only [WeightedHardySpace.coeff_ofCoeff, WeightedHardySpace.coeff_add]
        split_ifs <;> simp
      map_smul' := fun c f ↦ WeightedHardySpace.ext_coeff fun n ↦ by
        simp only [WeightedHardySpace.coeff_ofCoeff, WeightedHardySpace.coeff_smul,
          RingHom.id_apply]
        split_ifs <;> simp }
    (Real.sqrt (max 1 (((m : ℝ) + 1) / γ)))
    fun f ↦ by
      rw [WeightedHardySpace.norm_eq_sqrt_tsum, WeightedHardySpace.norm_eq_sqrt_tsum,
        ← Real.sqrt_mul (le_trans zero_le_one (le_max_left _ _)), ← tsum_mul_left]
      refine Real.sqrt_le_sqrt ?_
      have hs := summable_shiftPow_coeff hγ m f
      simp only [LinearMap.coe_mk, AddHom.coe_mk, WeightedHardySpace.coeff_ofCoeff]
      rw [← hs.sum_add_tsum_nat_add m,
        Finset.sum_eq_zero (fun i hi ↦ by simp [not_le.mpr (Finset.mem_range.mp hi)]), zero_add]
      refine ((summable_nat_add_iff m).mpr hs).tsum_le_tsum (fun k ↦ ?_)
        (f.summable_norm_sq_mul.mul_left (max 1 (((m : ℝ) + 1) / γ)))
      simpa only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel] using shiftPow_term_le hγ m f k

theorem shiftPowOp_def (γ : ℝ) (hγ : 0 < γ) (m : ℕ) (f : WeightedHardySpace (hγWeight γ)) :
    (shiftPowOp γ hγ m f).coeff = fun n ↦ if m ≤ n then f.coeff (n - m) else 0 := by rfl

@[simp, grind =]
theorem coeff_shiftPowOp (γ : ℝ) (hγ : 0 < γ) (m : ℕ) (f : WeightedHardySpace (hγWeight γ))
    (n : ℕ) :
    (shiftPowOp γ hγ m f).coeff n = if m ≤ n then f.coeff (n - m) else 0 := by rfl

@[simp, grind =]
theorem shiftPowOp_apply_of_mem (γ : ℝ) (hγ : 0 < γ) (m : ℕ) (f : WeightedHardySpace (hγWeight γ))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : shiftPowOp γ hγ m f z = z ^ m * f z := by
  rw [(shiftPowOp γ hγ m f).apply_of_mem hz]
  have hs := IsDiscWeight.summable_mul_pow (shiftPowOp γ hγ m f).summable_norm_sq_mul hz
  rw [← hs.sum_add_tsum_nat_add m, Finset.sum_eq_zero (fun i hi ↦ by
    simp [coeff_shiftPowOp, not_le.mpr (Finset.mem_range.mp hi)]), zero_add,
    show (∑' k : ℕ, (shiftPowOp γ hγ m f).coeff (k + m) * z ^ (k + m)) =
      ∑' k : ℕ, (f.coeff k * z ^ k) * z ^ m from tsum_congr fun k ↦ by
        simp only [coeff_shiftPowOp, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, pow_add]
        ring,
    ((f.hasSum_coeff_mul_pow hz).mul_right (z ^ m)).tsum_eq, mul_comm]

@[simp]
theorem shiftPowOp_apply_of_notMem (γ : ℝ) (hγ : 0 < γ) (m : ℕ)
    (f : WeightedHardySpace (hγWeight γ)) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    shiftPowOp γ hγ m f z = 0 :=
  (shiftPowOp γ hγ m f).eq_zero_of_notMem hz

theorem norm_shiftPowOp_le (γ : ℝ) (hγ : 0 < γ) (m : ℕ) :
    ‖shiftPowOp γ hγ m‖ ≤ Real.sqrt (max 1 (((m : ℝ) + 1) / γ)) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

private lemma isWeightedMultiplier_add {β : ℕ → ℝ} [IsDiscWeight β] {w₁ w₂ : ℂ → ℂ}
    (h₁ : IsWeightedMultiplier β w₁) (h₂ : IsWeightedMultiplier β w₂) :
    IsWeightedMultiplier β (fun z ↦ w₁ z + w₂ z) :=
  ⟨h₁.1.add h₂.1, fun f ↦ let ⟨g₁, hg₁⟩ := h₁.2 f; let ⟨g₂, hg₂⟩ := h₂.2 f
    ⟨g₁ + g₂, fun _ hz ↦ by simp only [WeightedHardySpace.add_apply, hg₁ hz, hg₂ hz, add_mul]⟩⟩

private lemma isWeightedMultiplier_sub {β : ℕ → ℝ} [IsDiscWeight β] {w₁ w₂ : ℂ → ℂ}
    (h₁ : IsWeightedMultiplier β w₁) (h₂ : IsWeightedMultiplier β w₂) :
    IsWeightedMultiplier β (fun z ↦ w₁ z - w₂ z) :=
  ⟨h₁.1.sub h₂.1, fun f ↦ let ⟨g₁, hg₁⟩ := h₁.2 f; let ⟨g₂, hg₂⟩ := h₂.2 f
    ⟨g₁ - g₂, fun _ hz ↦ by simp only [WeightedHardySpace.sub_apply, hg₁ hz, hg₂ hz, sub_mul]⟩⟩

private lemma isWeightedMultiplier_smul {β : ℕ → ℝ} [IsDiscWeight β] (c : ℂ) {w : ℂ → ℂ}
    (hw : IsWeightedMultiplier β w) : IsWeightedMultiplier β (fun z ↦ c * w z) :=
  ⟨(differentiableOn_const c).mul hw.1, fun f ↦ let ⟨g, hg⟩ := hw.2 f
    ⟨c • g, fun z hz ↦ by dsimp only; rw [WeightedHardySpace.smul_apply, hg hz, mul_assoc]⟩⟩

private lemma isWeightedMultiplier_mul {β : ℕ → ℝ} [IsDiscWeight β] {w₁ w₂ : ℂ → ℂ}
    (h₁ : IsWeightedMultiplier β w₁) (h₂ : IsWeightedMultiplier β w₂) :
    IsWeightedMultiplier β (fun z ↦ w₁ z * w₂ z) :=
  ⟨h₁.1.mul h₂.1, fun f ↦ let ⟨g₂, hg₂⟩ := h₂.2 f; let ⟨g₁, hg₁⟩ := h₁.2 g₂
    ⟨g₁, fun z hz ↦ (hg₁ hz).trans ((congrArg (w₁ z * ·) (hg₂ hz)).trans (mul_assoc _ _ _).symm)⟩⟩

private lemma isWeightedMultiplier_congr {β : ℕ → ℝ} [IsDiscWeight β] {w₁ w₂ : ℂ → ℂ}
    (h₁ : IsWeightedMultiplier β w₁) (hd₂ : DifferentiableOn ℂ w₂ (ball (0 : ℂ) 1))
    (heq : Set.EqOn w₁ w₂ (ball (0 : ℂ) 1)) : IsWeightedMultiplier β w₂ :=
  ⟨hd₂, fun f ↦ let ⟨g, hg⟩ := h₁.2 f
    ⟨g, fun z hz ↦ (hg hz).trans (congrArg (· * f z) (heq hz))⟩⟩

/-- Every monomial `z ↦ z ^ n` is a weighted multiplier on `H_γ(𝔻)` for all `γ > 0`. -/
theorem isWeightedMultiplier_monomial {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    IsWeightedMultiplier (hγWeight γ) (fun z : ℂ ↦ z ^ n) :=
  ⟨differentiableOn_id.pow n, fun f ↦
    ⟨shiftPowOp γ hγ n f, fun _ hz ↦ shiftPowOp_apply_of_mem γ hγ n f hz⟩⟩

/-- Every complex polynomial is a weighted multiplier on `H_γ(𝔻)` for all `γ > 0`. -/
theorem isWeightedMultiplier_polynomial {γ : ℝ} (hγ : 0 < γ) (p : Polynomial ℂ) :
    IsWeightedMultiplier (hγWeight γ) (fun z : ℂ ↦ p.eval z) := by
  induction p using Polynomial.induction_on with
  | C a => simpa only [Polynomial.eval_C] using Complex.isWeightedMultiplier_const (hγWeight γ) a
  | add p q hp hq => simpa [Polynomial.eval_add] using isWeightedMultiplier_add hp hq
  | monomial n a _ =>
    have hd : DifferentiableOn ℂ (fun z : ℂ ↦ (C a * X ^ (n + 1)).eval z) (ball (0 : ℂ) 1) := by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      exact (differentiableOn_const a).mul (differentiableOn_id.pow (n + 1))
    refine isWeightedMultiplier_congr
      (isWeightedMultiplier_smul a (isWeightedMultiplier_monomial hγ (n + 1))) hd fun z _ ↦ ?_
    simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, pow_succ]

/-- For `‖a‖ < 1` and `γ > 0`, `(1 - conj a * z)⁻¹` is a weighted multiplier on `H_γ(𝔻)` via the
Neumann series `∑' m, (conj a) ^ m • shiftPowOp γ hγ m`. -/
theorem isWeightedMultiplier_inv_one_sub_conj_mul {γ : ℝ} (hγ : 0 < γ) {a : ℂ} (ha : ‖a‖ < 1) :
    IsWeightedMultiplier (hγWeight γ) (fun z : ℂ ↦ (1 - starRingEnd ℂ a * z)⁻¹) := by
  have hden : ∀ z ∈ ball (0 : ℂ) 1, 1 - starRingEnd ℂ a * z ≠ 0 := fun z hz ↦
    Complex.one_sub_conj_mul_ne_zero_of_isUnitDiscBlaschkeZeros
      (Complex.isUnitDiscBlaschkeZeros_singleton.mpr ha) (Multiset.mem_singleton_self a)
      (ball_subset_closedBall hz)
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ (1 - starRingEnd ℂ a * z)⁻¹) (ball (0 : ℂ) 1) :=
    ((differentiableOn_const 1).sub
      ((differentiableOn_const (starRingEnd ℂ a)).mul differentiableOn_id)).inv hden
  have h1 : Summable fun m : ℕ ↦ (m : ℝ) * ‖a‖ ^ m := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
      (by rwa [Real.norm_of_nonneg (norm_nonneg a)])
  have hbase : Summable fun m : ℕ ↦ ((m : ℝ) + 1) * ‖a‖ ^ m :=
    (h1.add (summable_geometric_of_lt_one (norm_nonneg a) ha)).congr fun m ↦ by ring
  refine ⟨hdiff, fun f ↦ ?_⟩
  let v : ℕ → WeightedHardySpace (hγWeight γ) :=
    fun m ↦ (starRingEnd ℂ a) ^ m • shiftPowOp γ hγ m f
  have hv : Summable v := by
    refine Summable.of_norm_bounded (hbase.mul_left (max 1 γ⁻¹ * ‖f‖)) fun m ↦ ?_
    have hmax_ge : 1 ≤ max 1 (((m : ℝ) + 1) / γ) := le_max_left _ _
    have hsqrt_le : Real.sqrt (max 1 (((m : ℝ) + 1) / γ)) ≤ max 1 γ⁻¹ * ((m : ℝ) + 1) :=
      (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩).trans <| max_le
        (one_le_mul_of_one_le_of_one_le (le_max_left _ _)
          (by linarith [Nat.cast_nonneg (α := ℝ) m]))
        (by
          rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have hnorm_le := ((shiftPowOp γ hγ m).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right ((norm_shiftPowOp_le γ hγ m).trans hsqrt_le) (norm_nonneg f))
    rw [show ‖v m‖ = ‖a‖ ^ m * ‖shiftPowOp γ hγ m f‖ by
      dsimp [v]; rw [norm_smul, norm_pow, Complex.norm_conj]]
    exact (mul_le_mul_of_nonneg_left hnorm_le (pow_nonneg (norm_nonneg a) m)).trans_eq (by ring)
  refine ⟨∑' m : ℕ, v m, fun z hz ↦ ?_⟩
  have hsum_z : HasSum (fun m : ℕ ↦ v m z) ((∑' m : ℕ, v m) z) := by
    simpa only [WeightedHardySpace.evalCLM_apply] using
      (WeightedHardySpace.evalCLM (hγWeight γ) hz).hasSum hv.hasSum
  have hterm : (fun m : ℕ ↦ v m z) = fun m : ℕ ↦ (starRingEnd ℂ a * z) ^ m * f z :=
    funext fun m ↦ by
      simp only [v, WeightedHardySpace.smul_apply, shiftPowOp_apply_of_mem γ hγ m f hz, mul_pow]
      ring
  have hnorm_prod : ‖starRingEnd ℂ a * z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg a, norm_nonneg z, mem_ball_zero_iff.mp hz]
  rw [hterm] at hsum_z
  exact hsum_z.unique ((hasSum_geometric_of_norm_lt_one hnorm_prod).mul_right (f z))

/-- Every Blaschke factor with center inside `ball 0 1` is a weighted multiplier on `H_γ(𝔻)` for
all `γ > 0`. -/
theorem isWeightedMultiplier_blaschkeFactor {γ : ℝ} (hγ : 0 < γ) {a : ℂ} (ha : ‖a‖ < 1) :
    IsWeightedMultiplier (hγWeight γ) (blaschkeFactor a) := by
  have hprod := isWeightedMultiplier_mul
    (isWeightedMultiplier_sub (isWeightedMultiplier_congr (isWeightedMultiplier_monomial hγ 1)
      differentiableOn_id fun _ _ ↦ by simp) (Complex.isWeightedMultiplier_const (hγWeight γ) a))
    (isWeightedMultiplier_inv_one_sub_conj_mul hγ ha)
  have hdiff : DifferentiableOn ℂ (blaschkeFactor a) (ball (0 : ℂ) 1) :=
    (Complex.analyticOnNhd_blaschkeFactor a).differentiableOn.mono fun z hz heq ↦
      Complex.one_sub_conj_mul_ne_zero_of_isUnitDiscBlaschkeZeros
        (Complex.isUnitDiscBlaschkeZeros_singleton.mpr ha) (Multiset.mem_singleton_self a)
        (ball_subset_closedBall hz) (by rw [heq, sub_self])
  exact isWeightedMultiplier_congr hprod hdiff fun z _ ↦ by
    rw [Complex.blaschkeFactor_def, div_eq_mul_inv, id_eq]

/-- Every finite Blaschke product with zeros inside `ball 0 1` is a weighted multiplier on
`H_γ(𝔻)` for all `γ > 0`. -/
theorem isWeightedMultiplier_blaschkeProduct {γ : ℝ} (hγ : 0 < γ) (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) :
    IsWeightedMultiplier (hγWeight γ) (blaschkeProduct u A) := by
  induction A using Multiset.induction_on with
  | empty =>
    exact isWeightedMultiplier_congr (Complex.isWeightedMultiplier_const (hγWeight γ) (u : ℂ))
      (Complex.differentiableOn_blaschkeProduct_ball u Complex.isUnitDiscBlaschkeZeros_zero)
      fun z _ ↦ (Complex.blaschkeProduct_zero u z).symm
  | cons a s ih =>
    rw [Complex.isUnitDiscBlaschkeZeros_cons] at hA
    exact isWeightedMultiplier_congr
      (isWeightedMultiplier_mul (isWeightedMultiplier_blaschkeFactor hγ hA.1) (ih hA.2))
      (Complex.differentiableOn_blaschkeProduct_ball u
        (Complex.isUnitDiscBlaschkeZeros_cons.mpr hA))
      fun z _ ↦ (Complex.blaschkeProduct_cons u a s z).symm

/-- Bridge from `Complex.IsWeightedMultiplier` to `RKHS.IsMultiplier` on
`WeightedHardySpace β`. -/
theorem isWeightedMultiplier_to_rkhs {β : ℕ → ℝ} [IsDiscWeight β] {w : ℂ → ℂ}
    (hw : IsWeightedMultiplier β w) :
    @RKHS.IsMultiplier ℂ (WeightedHardySpace β) _ _ (WeightedHardySpace.rkhs β) w := by
  rw [@RKHS.isMultiplier_iff ℂ (WeightedHardySpace β) _ _ (WeightedHardySpace.rkhs β)]
  refine fun f ↦ let ⟨g, hg⟩ := hw.2 f; ⟨g, fun z ↦ ?_⟩
  change ((WeightedHardySpace.rkhs β).coeCLM g) z = w z * ((WeightedHardySpace.rkhs β).coeCLM f) z
  rw [WeightedHardySpace.rkhs_coe_apply, WeightedHardySpace.rkhs_coe_apply]
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact hg hz
  · rw [g.eq_zero_of_notMem hz, f.eq_zero_of_notMem hz, mul_zero]

/-- Identification of the abstract RKHS multiplier operator with
`WeightedHardySpace.multiplierCLM`. -/
theorem rkhs_multiplierOp_eq_multiplierCLM {β : ℕ → ℝ} [IsDiscWeight β] {w : ℂ → ℂ}
    (hw : IsWeightedMultiplier β w) :
    @RKHS.multiplierOp ℂ (WeightedHardySpace β) _ _ _ (WeightedHardySpace.rkhs β) w
        (isWeightedMultiplier_to_rkhs hw) = WeightedHardySpace.multiplierCLM β hw := by
  refine WeightedHardySpace.eq_multiplierCLM_of_apply_eq β hw _ fun f z _ ↦ ?_
  have hev := @RKHS.multiplierOp_apply_eval ℂ (WeightedHardySpace β) _ _ _
    (WeightedHardySpace.rkhs β) w (isWeightedMultiplier_to_rkhs hw) f z
  change ((WeightedHardySpace.rkhs β).coeCLM ((@RKHS.multiplierOp ℂ (WeightedHardySpace β) _ _ _
    (WeightedHardySpace.rkhs β) w (isWeightedMultiplier_to_rkhs hw)) f)) z =
    w z * ((WeightedHardySpace.rkhs β).coeCLM f) z at hev
  rwa [WeightedHardySpace.rkhs_coe_apply, WeightedHardySpace.rkhs_coe_apply] at hev

/-! ### Section 2: Berezin Range of Multiplication Operators and Polynomial Examples -/

/-- General Berezin range and convexity characterization for multiplication operators on any
weighted Hardy space `WeightedHardySpace β`. -/
theorem thm_3_8_isDiscWeight {β : ℕ → ℝ} [IsDiscWeight β] {φ : ℂ → ℂ}
    (hφ : IsWeightedMultiplier β φ) :
    berezinRange (WeightedHardySpace.multiplierCLM β hφ) = φ '' ball (0 : ℂ) 1 ∧
      (Convex ℝ (berezinRange (WeightedHardySpace.multiplierCLM β hφ)) ↔
        Convex ℝ (φ '' ball (0 : ℂ) 1)) := by
  have hrange : berezinRange (WeightedHardySpace.multiplierCLM β hφ) = φ '' ball (0 : ℂ) 1 := by
    rw [berezinRange_eq_rkhsBerezinRangeOn, ← rkhs_multiplierOp_eq_multiplierCLM hφ]
    exact @rkhsBerezinRangeOn_multiplierOp ℂ (WeightedHardySpace β) _ _ _
      (WeightedHardySpace.rkhs β) φ (isWeightedMultiplier_to_rkhs hφ) (ball (0 : ℂ) 1)
      fun z hz ↦ by
        rw [@WeightedHardySpace.kerFun_eq_reproducingKernel β _ z hz]
        exact WeightedHardySpace.reproducingKernel_ne_zero β hz
  exact ⟨hrange, by rw [hrange]⟩

/-- Berezin range and convexity characterization for multiplication operators on
`WeightedHardySpace (hγWeight γ)` (valid for all `γ : ℝ`, in particular all `γ > 0`). -/
theorem thm_3_8 {γ : ℝ} {φ : ℂ → ℂ} (hφ : IsWeightedMultiplier (hγWeight γ) φ) :
    berezinRange (WeightedHardySpace.multiplierCLM (hγWeight γ) hφ) = φ '' ball (0 : ℂ) 1 ∧
      (Convex ℝ (berezinRange (WeightedHardySpace.multiplierCLM (hγWeight γ) hφ)) ↔
        Convex ℝ (φ '' ball (0 : ℂ) 1)) :=
  thm_3_8_isDiscWeight hφ

/-- Every monomial multiplier `M_{z^m}` on `H_γ(𝔻)` has infinite-dimensional range. -/
theorem not_finiteDimensional_range_monomial {γ : ℝ} (hγ : 0 < γ) (m : ℕ) :
    ¬ FiniteDimensional ℂ (LinearMap.range (WeightedHardySpace.multiplierCLM
      (hγWeight γ) (isWeightedMultiplier_monomial hγ m)).toLinearMap) := by
  intro hfin
  let M := WeightedHardySpace.multiplierCLM (hγWeight γ) (isWeightedMultiplier_monomial hγ m)
  let e := WeightedHardySpace.hilbertBasis (hγWeight γ)
  have hmem : ∀ k : ℕ, e (k + m) ∈ LinearMap.range M.toLinearMap := fun k ↦ by
    refine ⟨((Real.sqrt (hγWeight γ (k + m)))⁻¹ : ℂ) •
      WeightedHardySpace.monomial (hγWeight γ) k, ?_⟩
    rw [ContinuousLinearMap.coe_coe, map_smul, WeightedHardySpace.hilbertBasis_apply]
    congr 1; ext z hz
    rw [WeightedHardySpace.multiplierCLM_apply_of_mem _ _ _ hz,
      WeightedHardySpace.monomial_apply_of_mem _ _ hz,
      WeightedHardySpace.monomial_apply_of_mem _ _ hz, pow_add, mul_comm]
  have hv_ortho :
      Orthonormal ℂ (fun k ↦ (⟨e (k + m), hmem k⟩ : LinearMap.range M.toLinearMap)) := by
    rw [orthonormal_iff_ite]; intro i j
    change ⟪e (i + m), e (j + m)⟫_ℂ = if i = j then 1 else 0
    rw [(orthonormal_iff_ite.mp e.orthonormal) (i + m) (j + m)]; simp only [add_left_inj]
  have hcard : Cardinal.aleph0 ≤ Module.rank ℂ (LinearMap.range M.toLinearMap) := by
    simpa only [Cardinal.mk_nat] using hv_ortho.linearIndependent.cardinal_le_rank
  exact not_le_of_gt (Module.rank_lt_aleph0 ℂ (LinearMap.range M.toLinearMap)) hcard

/-- Every nonzero polynomial multiplier `M_p` on `H_γ(𝔻)` is injective and hence has
infinite-dimensional range, refuting the finite-rank claim at `main.tex:854`. -/
theorem not_finiteDimensional_range_polynomial {γ : ℝ} (hγ : 0 < γ) {p : Polynomial ℂ}
    (hp : p ≠ 0) :
    ¬ FiniteDimensional ℂ (LinearMap.range (WeightedHardySpace.multiplierCLM
      (hγWeight γ) (isWeightedMultiplier_polynomial hγ p)).toLinearMap) := by
  intro hfin
  let M := WeightedHardySpace.multiplierCLM (hγWeight γ) (isWeightedMultiplier_polynomial hγ p)
  have hinj : Function.Injective M.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    by_contra hf0
    have hne : ∃ z₀ ∈ ball (0 : ℂ) 1, f z₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hf0 (WeightedHardySpace.ext fun z hz ↦ hall z hz)
    obtain ⟨z₀, hz₀, hfz₀⟩ := hne
    have hcont : ContinuousAt (f : ℂ → ℂ) z₀ :=
      f.continuousOn.continuousAt (isOpen_ball.mem_nhds hz₀)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
      ((isOpen_ball.eventually_mem hz₀).and (hcont.eventually_ne hfz₀))
    let seq : ℕ → ℂ := fun n ↦ z₀ + ((δ / ((n : ℝ) + 2) : ℝ) : ℂ)
    have hseq_inj : Function.Injective seq := fun i j hij ↦ by
      have hr : δ / ((i : ℝ) + 2) = δ / ((j : ℝ) + 2) :=
        Complex.ofReal_injective (add_left_cancel hij)
      have hm := (div_eq_div_iff (by positivity) (by positivity)).mp hr
      exact Nat.cast_injective (by nlinarith : (i : ℝ) = (j : ℝ))
    have hseq_sub : ∀ n : ℕ, seq n ∈ p.roots := fun n ↦ by
      have hdist : dist (seq n) z₀ < δ := by
        rw [dist_eq_norm, show seq n - z₀ = ((δ / ((n : ℝ) + 2) : ℝ) : ℂ) by simp [seq],
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact div_lt_self hδ_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
      obtain ⟨hz_ball, hfz_ne⟩ := hδ hdist
      have hmul : p.eval (seq n) * f (seq n) = 0 := by
        have h0 := DFunLike.congr_fun hf (seq n)
        simpa [M, WeightedHardySpace.multiplierCLM_apply_of_mem _ _ _ hz_ball] using h0
      exact (Polynomial.mem_roots hp).mpr ((mul_eq_zero.mp hmul).resolve_right hfz_ne)
    have hsub : Set.range seq ⊆ (p.roots.toFinset : Set ℂ) := by
      rintro _ ⟨n, rfl⟩
      exact Multiset.mem_toFinset.mpr (hseq_sub n)
    exact Set.infinite_range_of_injective hseq_inj ((Finset.finite_toSet _).subset hsub)
  have hlt : Module.rank ℂ (WeightedHardySpace (hγWeight γ)) < Cardinal.aleph0 := by
    rw [(LinearEquiv.ofInjective M.toLinearMap hinj).rank_eq]
    exact Module.rank_lt_aleph0 ℂ (LinearMap.range M.toLinearMap)
  have hle : Cardinal.aleph0 ≤ Module.rank ℂ (WeightedHardySpace (hγWeight γ)) := by
    simpa only [Cardinal.mk_nat] using
      (WeightedHardySpace.hilbertBasis (hγWeight γ)).orthonormal.linearIndependent.cardinal_le_rank
  exact not_le_of_gt hlt hle

private lemma pow_image_ball_eq_ball {n : ℕ} (hn : 1 ≤ n) :
    (fun z : ℂ ↦ z ^ n) '' ball (0 : ℂ) 1 = ball (0 : ℂ) 1 := by
  refine Set.Subset.antisymm ?_ fun w hw ↦ ?_
  · rintro _ ⟨z, hz, rfl⟩; rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by omega)
  · by_cases hw0 : w = 0
    · subst hw0; exact ⟨0, mem_ball_self zero_lt_one, zero_pow (by omega)⟩
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      refine ⟨((‖w‖ ^ ((n : ℝ)⁻¹) : ℝ) : ℂ) *
          Complex.exp (((Complex.arg w / n : ℝ) : ℂ) * Complex.I), ?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_pos_of_pos hw_pos _).le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact Real.rpow_lt_one hw_pos.le (mem_ball_zero_iff.mp hw) (inv_pos.mpr hn_pos)
      · dsimp only
        rw [mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hw_pos.le,
          inv_mul_cancel₀ hn_pos.ne', Real.rpow_one, ← Complex.exp_nat_mul,
          show (n : ℂ) * (((Complex.arg w / n : ℝ) : ℂ) * Complex.I) =
            (Complex.arg w : ℂ) * Complex.I by
            push_cast; field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)],
          Complex.norm_mul_exp_arg_mul_I]

/-- Corollary 3.4: for `1 ≤ n` and `γ > 0`, the Berezin range of `M_{z^n}` on `H_γ(𝔻)` is
`ball 0 1`, which is convex. -/
theorem cor_3_4 {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 1 ≤ n) :
    berezinRange (WeightedHardySpace.multiplierCLM (hγWeight γ)
        (isWeightedMultiplier_monomial hγ n)) = ball (0 : ℂ) 1 ∧
      Convex ℝ (berezinRange (WeightedHardySpace.multiplierCLM (hγWeight γ)
        (isWeightedMultiplier_monomial hγ n))) := by
  have h := (thm_3_8 (isWeightedMultiplier_monomial hγ n)).1
  rw [pow_image_ball_eq_ball hn] at h; exact ⟨h, h ▸ convex_ball (0 : ℂ) 1⟩

/-- Edge-case note for Corollary 3.4 (`n = 0`): the Berezin range of `M_{z^0} = I` is
`{1} ≠ ball 0 1`. -/
theorem cor_3_4_zero_disproof {γ : ℝ} (hγ : 0 < γ) :
    berezinRange (WeightedHardySpace.multiplierCLM (hγWeight γ)
        (isWeightedMultiplier_monomial hγ 0)) = {1} ∧
      berezinRange (WeightedHardySpace.multiplierCLM (hγWeight γ)
        (isWeightedMultiplier_monomial hγ 0)) ≠ ball (0 : ℂ) 1 := by
  have h := (thm_3_8 (isWeightedMultiplier_monomial hγ 0)).1
  rw [show (fun z : ℂ ↦ z ^ 0) '' ball (0 : ℂ) 1 = {1} by simp [pow_zero]] at h
  refine ⟨h, fun heq ↦ ?_⟩
  have h0 : (0 : ℂ) ∈ ({1} : Set ℂ) := by rw [← h, heq]; exact mem_ball_self zero_lt_one
  simp at h0

/-- Every scalar monomial `z ↦ A * z ^ n` is a weighted multiplier on `H_γ(𝔻)` for all `γ > 0`. -/
theorem isWeightedMultiplier_const_mul_monomial {γ : ℝ} (hγ : 0 < γ) (A : ℂ) (n : ℕ) :
    IsWeightedMultiplier (hγWeight γ) (fun z : ℂ ↦ A * z ^ n) :=
  isWeightedMultiplier_smul A (isWeightedMultiplier_monomial hγ n)

private lemma const_mul_ball_eq_ball {A : ℂ} (hA : A ≠ 0) :
    (fun w : ℂ ↦ A * w) '' ball (0 : ℂ) 1 = ball (0 : ℂ) ‖A‖ := by
  refine Set.Subset.antisymm ?_ fun u hu ↦ ⟨u / A, ?_, mul_div_cancel₀ u hA⟩
  · rintro _ ⟨w, hw, rfl⟩; rw [mem_ball_zero_iff, norm_mul]
    exact mul_lt_of_lt_one_right (norm_pos_iff.mpr hA) (mem_ball_zero_iff.mp hw)
  · rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.mpr hA)]
    exact mem_ball_zero_iff.mp hu

private lemma const_mul_pow_image_ball {A : ℂ} (hA : A ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    (fun z : ℂ ↦ A * z ^ n) '' ball (0 : ℂ) 1 = ball (0 : ℂ) ‖A‖ := by
  rw [show (fun z : ℂ ↦ A * z ^ n) = (fun w : ℂ ↦ A * w) ∘ (fun z : ℂ ↦ z ^ n) from rfl,
    Set.image_comp, pow_image_ball_eq_ball hn, const_mul_ball_eq_ball hA]

/-- Corollary 3.5: for `A ≠ 0`, `1 ≤ n`, and `γ > 0`, the Berezin range of `M_{A * z^n}` on
`H_γ(𝔻)` is the convex open disc `ball 0 ‖A‖`. -/
theorem cor_3_5 {γ : ℝ} (hγ : 0 < γ) {A : ℂ} (hA : A ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    berezinRange (WeightedHardySpace.multiplierCLM (hγWeight γ)
        (isWeightedMultiplier_const_mul_monomial hγ A n)) = ball (0 : ℂ) ‖A‖ ∧
      Convex ℝ (berezinRange (WeightedHardySpace.multiplierCLM (hγWeight γ)
        (isWeightedMultiplier_const_mul_monomial hγ A n))) := by
  have h := (thm_3_8 (isWeightedMultiplier_const_mul_monomial hγ A n)).1
  rw [const_mul_pow_image_ball hA hn] at h; exact ⟨h, h ▸ convex_ball (0 : ℂ) ‖A‖⟩

/-- Degenerate note for Corollary 3.5 (`A = 0`): the Berezin range of `M_0` is `{0}`, whereas
`ball 0 ‖0‖ = ∅`. -/
theorem cor_3_5_degenerate_disproof {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    berezinRange (WeightedHardySpace.multiplierCLM (hγWeight γ)
        (isWeightedMultiplier_const_mul_monomial hγ 0 n)) = {0} ∧
      berezinRange (WeightedHardySpace.multiplierCLM (hγWeight γ)
        (isWeightedMultiplier_const_mul_monomial hγ 0 n)) ≠ ball (0 : ℂ) ‖(0 : ℂ)‖ := by
  have h := (thm_3_8 (isWeightedMultiplier_const_mul_monomial hγ 0 n)).1
  rw [show (fun z : ℂ ↦ (0 : ℂ) * z ^ n) '' ball (0 : ℂ) 1 = {0} by simp [zero_mul]] at h
  refine ⟨h, fun heq ↦ ?_⟩
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ‖(0 : ℂ)‖ := by rw [← heq, h]; exact Set.mem_singleton 0
  simp at h0

/-- Every affine monomial `z ↦ A * z ^ n + B` is a weighted multiplier on `H_γ(𝔻)` for `γ > 0`.
-/
theorem isWeightedMultiplier_affine_monomial {γ : ℝ} (hγ : 0 < γ) (A B : ℂ) (n : ℕ) :
    IsWeightedMultiplier (hγWeight γ) (fun z : ℂ ↦ A * z ^ n + B) :=
  isWeightedMultiplier_add (isWeightedMultiplier_const_mul_monomial hγ A n)
    (Complex.isWeightedMultiplier_const (hγWeight γ) B)

/-- Corollary 3.6: for `A ≠ 0`, `1 ≤ n`, `B : ℂ`, and `γ > 0`, the Berezin range of
`M_{A * z^n + B}` on `H_γ(𝔻)` is the convex open disc `ball B ‖A‖`. -/
theorem cor_3_6 {γ : ℝ} (hγ : 0 < γ) {A : ℂ} (hA : A ≠ 0) (B : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    berezinRange (WeightedHardySpace.multiplierCLM (hγWeight γ)
        (isWeightedMultiplier_affine_monomial hγ A B n)) = ball B ‖A‖ ∧
      Convex ℝ (berezinRange (WeightedHardySpace.multiplierCLM (hγWeight γ)
        (isWeightedMultiplier_affine_monomial hγ A B n))) := by
  have h := (thm_3_8 (isWeightedMultiplier_affine_monomial hγ A B n)).1
  have htrans : (fun w : ℂ ↦ w + B) '' ball (0 : ℂ) ‖A‖ = ball B ‖A‖ :=
    Set.Subset.antisymm
      (by rintro _ ⟨w, hw, rfl⟩; simpa [dist_eq_norm] using mem_ball_zero_iff.mp hw)
      fun u hu ↦ ⟨u - B, by simpa [mem_ball_zero_iff, dist_eq_norm] using hu, sub_add_cancel u B⟩
  rw [show (fun z : ℂ ↦ A * z ^ n + B) '' ball (0 : ℂ) 1 = ball B ‖A‖ by
    rw [show (fun z : ℂ ↦ A * z ^ n + B) = (fun w : ℂ ↦ w + B) ∘ (fun z : ℂ ↦ A * z ^ n) from rfl,
      Set.image_comp, const_mul_pow_image_ball hA hn, htrans]] at h
  exact ⟨h, h ▸ convex_ball B ‖A‖⟩

/-- Degenerate note for Corollary 3.6 (`A = 0`): the Berezin range of `M_B` is `{B}`, whereas
`ball B ‖0‖ = ∅`. -/
theorem cor_3_6_degenerate_disproof {γ : ℝ} (hγ : 0 < γ) (B : ℂ) (n : ℕ) :
    berezinRange (WeightedHardySpace.multiplierCLM (hγWeight γ)
        (isWeightedMultiplier_affine_monomial hγ 0 B n)) = {B} ∧
      berezinRange (WeightedHardySpace.multiplierCLM (hγWeight γ)
        (isWeightedMultiplier_affine_monomial hγ 0 B n)) ≠ ball B ‖(0 : ℂ)‖ := by
  have h := (thm_3_8 (isWeightedMultiplier_affine_monomial hγ 0 B n)).1
  rw [show (fun z : ℂ ↦ (0 : ℂ) * z ^ n + B) '' ball (0 : ℂ) 1 = {B} by
    simp [zero_mul, zero_add]] at h
  refine ⟨h, fun heq ↦ ?_⟩
  have hB : B ∈ ball B ‖(0 : ℂ)‖ := by rw [← heq, h]; exact Set.mem_singleton B
  simp at hB

/-- Remark 3.12: for every `γ > 0`, the real-coefficient polynomial `z ^ 2 + 2 * z + 1` defines
a weighted multiplier on `H_γ(𝔻)` whose Berezin range is not convex. -/
theorem remark_nonconvex_real_poly {γ : ℝ} (hγ : 0 < γ) :
    let p : Polynomial ℝ := Polynomial.X ^ 2 + 2 * Polynomial.X + 1
    let φ : ℂ → ℂ := fun z ↦ (p.map Complex.ofRealHom).eval z
    (∀ z : ℂ, φ z = z ^ 2 + 2 * z + 1) ∧
      ¬ Convex ℝ (berezinRange (WeightedHardySpace.multiplierCLM (hγWeight γ)
        (isWeightedMultiplier_polynomial hγ (p.map Complex.ofRealHom)))) := by
  intro p φ
  have hφ_eq : ∀ z : ℂ, φ z = z ^ 2 + 2 * z + 1 := fun z ↦ by
    simp [φ, p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_ofNat]
  refine ⟨hφ_eq, fun hconv ↦ ?_⟩
  rw [(thm_3_8 (isWeightedMultiplier_polynomial hγ (p.map Complex.ofRealHom))).2] at hconv
  change Convex ℝ (φ '' ball (0 : ℂ) 1) at hconv
  have hball : ∀ s : ℝ, s ^ 2 = 1 → ((-1 / 2 : ℂ) + (s / 2 : ℂ) * Complex.I) ∈ ball (0 : ℂ) 1 :=
    fun s hs ↦ by
      have hsq : ‖(-1 / 2 : ℂ) + (s / 2 : ℂ) * Complex.I‖ ^ 2 < 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; norm_num; nlinarith [hs]
      rw [mem_ball_zero_iff]; nlinarith [norm_nonneg ((-1 / 2 : ℂ) + (s / 2 : ℂ) * Complex.I)]
  have hpt1 : (1 / 2 : ℂ) * Complex.I ∈ φ '' ball (0 : ℂ) 1 :=
    ⟨(-1 / 2 : ℂ) + ((1 : ℝ) / 2 : ℂ) * Complex.I, hball 1 (by norm_num), by
      rw [hφ_eq]; simp only [Complex.ofReal_one]; linear_combination (1 / 4 : ℂ) * Complex.I_sq⟩
  have hpt2 : (-1 / 2 : ℂ) * Complex.I ∈ φ '' ball (0 : ℂ) 1 :=
    ⟨(-1 / 2 : ℂ) + ((-1 : ℝ) / 2 : ℂ) * Complex.I, hball (-1) (by norm_num), by
      rw [hφ_eq]; simp only [Complex.ofReal_neg, Complex.ofReal_one]
      linear_combination (1 / 4 : ℂ) * Complex.I_sq⟩
  have hmid : (0 : ℂ) ∈ φ '' ball (0 : ℂ) 1 := by
    have hmem := hconv hpt1 hpt2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    convert hmem using 1; simp only [Complex.real_smul]; ring
  obtain ⟨z, hz, hz0⟩ := hmid; rw [hφ_eq] at hz0
  have hz_sq : (z + 1) ^ 2 = 0 := by linear_combination hz0
  rw [eq_neg_of_add_eq_zero_left (eq_zero_of_pow_eq_zero hz_sq),
    mem_ball_zero_iff, norm_neg, norm_one] at hz
  exact lt_irrefl (1 : ℝ) hz

/-- Corollary 3.7: for any real-coefficient polynomial `p`, the Berezin range of `M_p` on
`H_γ(𝔻)` is closed under complex conjugation. -/
theorem cor_3_7 {γ : ℝ} (hγ : 0 < γ) (p : Polynomial ℝ) {w : ℂ}
    (hw : w ∈ berezinRange (WeightedHardySpace.multiplierCLM (hγWeight γ)
      (isWeightedMultiplier_polynomial hγ (p.map Complex.ofRealHom)))) :
    starRingEnd ℂ w ∈ berezinRange (WeightedHardySpace.multiplierCLM (hγWeight γ)
      (isWeightedMultiplier_polynomial hγ (p.map Complex.ofRealHom))) := by
  have h := (thm_3_8 (isWeightedMultiplier_polynomial hγ (p.map Complex.ofRealHom))).1
  rw [h] at hw ⊢; obtain ⟨z, hz, rfl⟩ := hw
  refine ⟨starRingEnd ℂ z, by simpa [mem_ball_zero_iff, Complex.norm_conj] using hz, ?_⟩
  have hcomp : (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom := by ext r; simp
  simp only [Polynomial.eval_map, Polynomial.hom_eval₂, hcomp]

/-! ### Section 3: Finite Blaschke Products and Surjectivity onto $\mathbb{D}$ -/

/-- Finite Blaschke product in the convention
`B(z) = ζ * z^m * ∏_{a ∈ α} (|a| / a) * ((a - z) / (1 - conj a * z))` (with factor `z` when
`a = 0`, matching setting the prefactor to `-1`). -/
def finiteBlaschkeProductPaper (ζ : ℂ) (m : ℕ) (α : List ℂ) (z : ℂ) : ℂ :=
  ζ * z ^ m * (α.map fun a ↦
    (if a = 0 then (-1 : ℂ) else (‖a‖ : ℂ) / a) * ((a - z) / (1 - starRingEnd ℂ a * z))).prod

theorem finiteBlaschkeProductPaper_def (ζ : ℂ) (m : ℕ) (α : List ℂ) (z : ℂ) :
    finiteBlaschkeProductPaper ζ m α z = ζ * z ^ m * (α.map fun a ↦
      (if a = 0 then (-1 : ℂ) else (‖a‖ : ℂ) / a) * ((a - z) / (1 - starRingEnd ℂ a * z))).prod :=
  by rfl

@[simp, grind =]
theorem finiteBlaschkeProductPaper_nil (ζ : ℂ) (m : ℕ) (z : ℂ) :
    finiteBlaschkeProductPaper ζ m [] z = ζ * z ^ m := by simp [finiteBlaschkeProductPaper_def]

private def paperFactorPhase (a : ℂ) : ℂ := if a = 0 then 1 else -((‖a‖ : ℂ) / a)

private lemma norm_paperFactorPhase (a : ℂ) : ‖paperFactorPhase a‖ = 1 := by
  by_cases ha : a = 0
  · simp [paperFactorPhase, ha]
  · simp only [paperFactorPhase, ha, ↓reduceIte]
    rw [norm_neg, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg a),
      div_self (norm_ne_zero_iff.mpr ha)]

private lemma paperList_prod_eq_phase_mul (α : List ℂ) (z : ℂ) :
    (α.map fun a ↦
      (if a = 0 then (-1 : ℂ) else (‖a‖ : ℂ) / a) * ((a - z) / (1 - starRingEnd ℂ a * z))).prod =
      (α.map paperFactorPhase).prod * (α.map fun a ↦ blaschkeFactor a z).prod := by
  induction α with
  | nil => simp
  | cons a α ih =>
    have hfac : (if a = 0 then (-1 : ℂ) else (‖a‖ : ℂ) / a) *
        ((a - z) / (1 - starRingEnd ℂ a * z)) = paperFactorPhase a * blaschkeFactor a z := by
      rw [Complex.blaschkeFactor_def]
      by_cases ha : a = 0 <;> [simp [paperFactorPhase, ha];
        (simp only [paperFactorPhase, ha, ↓reduceIte]; ring)]
    simp only [List.map_cons, List.prod_cons, hfac, ih]; ring

private lemma norm_paperList_phase_prod {ζ : ℂ} (hζ : ‖ζ‖ = 1) (α : List ℂ) :
    ‖ζ * (α.map paperFactorPhase).prod‖ = 1 := by
  rw [norm_mul, hζ, one_mul]
  induction α with
  | nil => simp
  | cons a α ih =>
    rw [List.map_cons, List.prod_cons, norm_mul, norm_paperFactorPhase, one_mul, ih]

/-- Identification of `finiteBlaschkeProductPaper` (with unimodular `ζ`) with
`Complex.blaschkeProduct U (Multiset.replicate m 0 + Multiset.ofList α)`. -/
theorem finiteBlaschkeProductPaper_eq_blaschkeProduct {ζ : ℂ} (hζ : ‖ζ‖ = 1) (m : ℕ)
    (α : List ℂ) :
    ∃ U : Circle, ∀ z : ℂ, finiteBlaschkeProductPaper ζ m α z =
      blaschkeProduct U (Multiset.replicate m 0 + Multiset.ofList α) z := by
  let U : Circle := ⟨ζ * (α.map paperFactorPhase).prod,
    show _ ∈ Submonoid.unitSphere ℂ from
      mem_sphere_zero_iff_norm.mpr (norm_paperList_phase_prod hζ α)⟩
  refine ⟨U, fun z ↦ ?_⟩
  rw [finiteBlaschkeProductPaper_def, paperList_prod_eq_phase_mul,
    Complex.blaschkeProduct_add, Complex.blaschkeProduct_replicate,
    Complex.blaschkeFactor_zero, Complex.blaschkeProduct_def, Multiset.map_coe, Multiset.prod_coe]
  change ζ * z ^ m * ((α.map paperFactorPhase).prod * _) =
    (ζ * (α.map paperFactorPhase).prod) * z ^ m * ((1 : ℂ) * _)
  ring

/-- Every `finiteBlaschkeProductPaper` with unit-disc parameters is a weighted multiplier on
`H_γ(𝔻)` for all `γ > 0`. -/
theorem isWeightedMultiplier_finiteBlaschkeProductPaper {γ : ℝ} (hγ : 0 < γ) (ζ : ℂ) (m : ℕ)
    {α : List ℂ} (hα : ∀ a ∈ α, ‖a‖ < 1) :
    IsWeightedMultiplier (hγWeight γ) (finiteBlaschkeProductPaper ζ m α) := by
  by_cases hζ0 : ζ = 0
  · subst hζ0
    exact isWeightedMultiplier_congr (Complex.isWeightedMultiplier_const (hγWeight γ) 0)
      ((differentiableOn_const (0 : ℂ)).congr fun z _ ↦ by simp [finiteBlaschkeProductPaper_def])
      fun z _ ↦ by simp [finiteBlaschkeProductPaper_def]
  · obtain ⟨U, hU⟩ := finiteBlaschkeProductPaper_eq_blaschkeProduct
      (by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg ζ),
        div_self (norm_ne_zero_iff.mpr hζ0)] : ‖ζ / (‖ζ‖ : ℂ)‖ = 1) m α
    have hA : IsUnitDiscBlaschkeZeros (Multiset.replicate m 0 + Multiset.ofList α) :=
      Complex.isUnitDiscBlaschkeZeros_add.mpr
        ⟨Complex.isUnitDiscBlaschkeZeros_replicate m (by norm_num),
          fun a ha ↦ hα a (Multiset.mem_coe.mp ha)⟩
    have heq : ∀ z : ℂ, (‖ζ‖ : ℂ) *
        blaschkeProduct U (Multiset.replicate m 0 + Multiset.ofList α) z =
        finiteBlaschkeProductPaper ζ m α z := fun z ↦ by
      rw [← hU z, finiteBlaschkeProductPaper_def, finiteBlaschkeProductPaper_def,
        ← mul_assoc (‖ζ‖ : ℂ), ← mul_assoc (‖ζ‖ : ℂ),
        mul_div_cancel₀ ζ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hζ0))]
    exact isWeightedMultiplier_congr
      (isWeightedMultiplier_smul (‖ζ‖ : ℂ) (isWeightedMultiplier_blaschkeProduct hγ U hA))
      (((differentiableOn_const _).mul (Complex.differentiableOn_blaschkeProduct_ball U hA)).congr
        fun z _ ↦ (heq z).symm)
      fun z _ ↦ heq z

private lemma monic_and_natDegree_prod_X_sub_C (S : Multiset ℂ) :
    (S.map fun a : ℂ ↦ X - C a).prod.Monic ∧
      (S.map fun a : ℂ ↦ X - C a).prod.natDegree = S.card := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    have h1 : (X - C a).Monic := Polynomial.monic_X_sub_C a
    refine ⟨h1.mul ih.1, ?_⟩
    rw [Polynomial.Monic.natDegree_mul' h1 ih.1.ne_zero, Polynomial.natDegree_X_sub_C, ih.2]; ring

private lemma natDegree_and_norm_coeff_prod_one_sub_conj (S : Multiset ℂ)
    (hS : ∀ a ∈ S, ‖a‖ ≤ 1) :
    (S.map fun a : ℂ ↦ 1 - C (starRingEnd ℂ a) * X).prod.natDegree ≤ S.card ∧
      ‖(S.map fun a : ℂ ↦ 1 - C (starRingEnd ℂ a) * X).prod.coeff S.card‖ ≤ 1 := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    obtain ⟨hdegS, hnormS⟩ := ih fun b hb ↦ hS b (Multiset.mem_cons_of_mem hb)
    have hdeg_lin : (1 - C (starRingEnd ℂ a) * X).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    refine ⟨(Polynomial.natDegree_mul_le).trans
      ((Nat.add_le_add hdeg_lin hdegS).trans_eq (Nat.add_comm 1 S.card)), ?_⟩
    rw [show (1 - C (starRingEnd ℂ a) * X) *
        (S.map fun b : ℂ ↦ 1 - C (starRingEnd ℂ b) * X).prod =
        (S.map fun b : ℂ ↦ 1 - C (starRingEnd ℂ b) * X).prod - C (starRingEnd ℂ a) *
          (X * (S.map fun b : ℂ ↦ 1 - C (starRingEnd ℂ b) * X).prod) by ring,
      Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hdegS), zero_sub, norm_neg,
      norm_mul, Complex.norm_conj]
    exact (mul_le_mul (hS a (Multiset.mem_cons_self a S)) hnormS (norm_nonneg _)
      zero_le_one).trans_eq (one_mul 1)

private lemma blaschkeProduct_eq_mul_div_eval (u : Circle) (A : Multiset ℂ) (z : ℂ) :
    blaschkeProduct u A z =
      (u : ℂ) * (A.map fun a : ℂ ↦ X - C a).prod.eval z /
        (A.map fun a : ℂ ↦ 1 - C (starRingEnd ℂ a) * X).prod.eval z := by
  rw [Complex.blaschkeProduct_def, mul_div_assoc]; congr 1
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, Complex.blaschkeFactor_def, div_mul_div_comm]
    congr 1 <;> simp [Multiset.map_cons, Multiset.prod_cons]

/-- Every nonconstant finite Blaschke product maps the open unit disc surjectively onto itself. -/
theorem blaschkeProduct_image_ball (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) :
    blaschkeProduct u A '' ball (0 : ℂ) 1 = ball (0 : ℂ) 1 := by
  refine Set.Subset.antisymm
    (Set.image_subset_iff.mpr (Complex.mapsTo_blaschkeProduct_ball u hA hne)) fun w hw ↦ ?_
  let N : Polynomial ℂ := (A.map fun a : ℂ ↦ X - C a).prod
  let D : Polynomial ℂ := (A.map fun a : ℂ ↦ 1 - C (starRingEnd ℂ a) * X).prod
  let P : Polynomial ℂ := C (u : ℂ) * N - C w * D
  obtain ⟨hN_monic, hN_deg⟩ := monic_and_natDegree_prod_X_sub_C A
  obtain ⟨_, hD_norm⟩ := natDegree_and_norm_coeff_prod_one_sub_conj A fun a ha ↦ (hA a ha).le
  have hP_coeff : P.coeff A.card ≠ 0 := fun h0 ↦ by
    have hN_coeff : N.coeff A.card = 1 := by rw [← hN_deg]; exact hN_monic.leadingCoeff
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hN_coeff, mul_one] at h0
    have heq : (u : ℂ) = w * D.coeff A.card := sub_eq_zero.mp h0
    have hnorm_lt : ‖w * D.coeff A.card‖ < 1 := by
      rw [norm_mul]; exact (mul_le_mul_of_nonneg_left hD_norm (norm_nonneg w)).trans_lt
        ((mul_one ‖w‖).symm ▸ mem_ball_zero_iff.mp hw)
    linarith [Circle.norm_coe u, show ‖(u : ℂ)‖ = ‖w * D.coeff A.card‖ by rw [heq]]
  obtain ⟨z, hz_root⟩ := Complex.exists_root (Polynomial.natDegree_pos_iff_degree_pos.mp
    (lt_of_lt_of_le (Multiset.card_pos.mpr hne) (Polynomial.le_natDegree_of_ne_zero hP_coeff)))
  have hz_eq : (u : ℂ) * N.eval z = w * D.eval z := sub_eq_zero.mp <| by simpa [P] using hz_root
  have hD_eval_ne : D.eval z ≠ 0 := fun hDz ↦ by
    rw [hDz, mul_zero] at hz_eq
    obtain ⟨b, hbA, hzb⟩ : ∃ b ∈ A, z - b = 0 := by
      simpa [N, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff] using
        (mul_eq_zero.mp hz_eq).resolve_left (Circle.coe_ne_zero u)
    obtain ⟨a, haA, haz⟩ : ∃ a ∈ A, 1 - starRingEnd ℂ a * z = 0 := by
      simpa [D, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff] using hDz
    exact Complex.one_sub_conj_mul_ne_zero_of_isUnitDiscBlaschkeZeros hA haA
      (by rw [sub_eq_zero.mp hzb]; exact mem_closedBall_zero_iff.mpr (hA b hbA).le) haz
  have hden_ne : ∀ a ∈ A, starRingEnd ℂ a * z ≠ 1 := fun a ha heq ↦ hD_eval_ne <| by
    rw [Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map]
    exact ⟨1 - C (starRingEnd ℂ a) * X, Multiset.mem_map.mpr ⟨a, ha, rfl⟩, by simp [heq]⟩
  have hB_eq : blaschkeProduct u A z = w := by
    rw [blaschkeProduct_eq_mul_div_eval, hz_eq, mul_div_cancel_right₀ w hD_eval_ne]
  refine ⟨z, ?_, hB_eq⟩
  rw [mem_ball_zero_iff]; by_contra hge
  rcases eq_or_lt_of_le (not_lt.mp hge) with h1 | hgt1
  · have h1' := Complex.norm_blaschkeProduct_eq_one u hA (mem_sphere_zero_iff_norm.mpr h1.symm)
    rw [hB_eq] at h1'; linarith [mem_ball_zero_iff.mp hw]
  · have hgt' := Complex.one_lt_norm_blaschkeProduct u hA hne hgt1 hden_ne
    rw [hB_eq] at hgt'; linarith [mem_ball_zero_iff.mp hw]

/-- For any nonempty unit-disc zero multiset `A` and `γ > 0`, the Berezin range of the finite
Blaschke product multiplier on `H_γ(𝔻)` is `ball 0 1`, which is convex. -/
theorem thm_3_9 {γ : ℝ} (hγ : 0 < γ) (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) :
    berezinRange (WeightedHardySpace.multiplierCLM (hγWeight γ)
        (isWeightedMultiplier_blaschkeProduct hγ u hA)) = ball (0 : ℂ) 1 ∧
      Convex ℝ (berezinRange (WeightedHardySpace.multiplierCLM (hγWeight γ)
        (isWeightedMultiplier_blaschkeProduct hγ u hA))) := by
  have h := (thm_3_8 (isWeightedMultiplier_blaschkeProduct hγ u hA)).1
  rw [blaschkeProduct_image_ball u hA hne] at h; exact ⟨h, h ▸ convex_ball (0 : ℂ) 1⟩

/-- Paper-convention finite Blaschke product Berezin range when total degree `1 ≤ m + α.length`.
-/
theorem thm_3_9_paper {γ : ℝ} (hγ : 0 < γ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) (m : ℕ) {α : List ℂ}
    (hα : ∀ a ∈ α, ‖a‖ < 1) (hne : 1 ≤ m + α.length) :
    berezinRange (WeightedHardySpace.multiplierCLM (hγWeight γ)
        (isWeightedMultiplier_finiteBlaschkeProductPaper hγ ζ m hα)) = ball (0 : ℂ) 1 ∧
      Convex ℝ (berezinRange (WeightedHardySpace.multiplierCLM (hγWeight γ)
        (isWeightedMultiplier_finiteBlaschkeProductPaper hγ ζ m hα))) := by
  obtain ⟨U, hU⟩ := finiteBlaschkeProductPaper_eq_blaschkeProduct hζ m α
  have hA : IsUnitDiscBlaschkeZeros (Multiset.replicate m 0 + Multiset.ofList α) :=
    Complex.isUnitDiscBlaschkeZeros_add.mpr
      ⟨Complex.isUnitDiscBlaschkeZeros_replicate m (by norm_num),
        fun a ha ↦ hα a (Multiset.mem_coe.mp ha)⟩
  have hAne : Multiset.replicate m 0 + Multiset.ofList α ≠ 0 := fun h0 ↦ by
    have hcard := congrArg Multiset.card h0
    rw [Multiset.card_add, Multiset.card_replicate, Multiset.coe_card, Multiset.card_zero] at hcard
    omega
  have h := (thm_3_8 (isWeightedMultiplier_finiteBlaschkeProductPaper hγ ζ m hα)).1
  rw [show finiteBlaschkeProductPaper ζ m α '' ball (0 : ℂ) 1 =
      blaschkeProduct U (Multiset.replicate m 0 + Multiset.ofList α) '' ball (0 : ℂ) 1 from
      Set.image_congr fun z _ ↦ hU z, blaschkeProduct_image_ball U hA hAne] at h
  exact ⟨h, h ▸ convex_ball (0 : ℂ) 1⟩

/-- Disproof for degree-0 Blaschke products (`A = 0`): the Berezin range is `{(u : ℂ)}`, not
`ball 0 1`. -/
theorem thm_3_9_deg_zero_disproof {γ : ℝ} (hγ : 0 < γ) (u : Circle) :
    berezinRange (WeightedHardySpace.multiplierCLM (hγWeight γ)
        (isWeightedMultiplier_blaschkeProduct hγ u Complex.isUnitDiscBlaschkeZeros_zero)) =
        {(u : ℂ)} ∧
      berezinRange (WeightedHardySpace.multiplierCLM (hγWeight γ)
        (isWeightedMultiplier_blaschkeProduct hγ u Complex.isUnitDiscBlaschkeZeros_zero)) ≠
        ball (0 : ℂ) 1 := by
  have h := (thm_3_8 (isWeightedMultiplier_blaschkeProduct hγ u
    Complex.isUnitDiscBlaschkeZeros_zero)).1
  rw [show blaschkeProduct u 0 '' ball (0 : ℂ) 1 = {(u : ℂ)} by
    simp [Complex.blaschkeProduct_zero]] at h
  refine ⟨h, fun heq ↦ ?_⟩
  have h0 : (0 : ℂ) ∈ ({(u : ℂ)} : Set ℂ) := by rw [← h, heq]; exact mem_ball_self zero_lt_one
  rw [Set.mem_singleton_iff] at h0; exact Circle.coe_ne_zero u h0.symm

/-- Every scaled Blaschke factor `z ↦ ζ * (α - z) / (1 - conj α * z)` with `‖α‖ < 1` is a
weighted multiplier on `H_γ(𝔻)` for all `γ > 0`. -/
theorem isWeightedMultiplier_scaledBlaschkeFactor {γ : ℝ} (hγ : 0 < γ) (ζ : ℂ) {α : ℂ}
    (hα : ‖α‖ < 1) :
    IsWeightedMultiplier (hγWeight γ) (fun z : ℂ ↦ ζ * (α - z) / (1 - starRingEnd ℂ α * z)) := by
  have heq : ∀ z : ℂ, (-ζ) * blaschkeFactor α z =
      ζ * (α - z) / (1 - starRingEnd ℂ α * z) := fun z ↦ by rw [Complex.blaschkeFactor_def]; ring
  exact isWeightedMultiplier_congr
    (isWeightedMultiplier_smul (-ζ) (isWeightedMultiplier_blaschkeFactor hγ hα))
    (((differentiableOn_const (-ζ)).mul (isWeightedMultiplier_blaschkeFactor hγ hα).1).congr
      fun z _ ↦ (heq z).symm)
    fun z _ ↦ heq z

/-- Remark on arbitrary scaling `ζ : ℂ` for a Blaschke factor `α ∈ ball 0 1`: when `ζ ≠ 0` the
Berezin range is `ball 0 ‖ζ‖`, and when `ζ = 0` it is `{0}`. -/
theorem remark_blaschke_scaled {γ : ℝ} (hγ : 0 < γ) (ζ : ℂ) {α : ℂ} (hα : ‖α‖ < 1) :
    (ζ ≠ 0 →
      berezinRange (WeightedHardySpace.multiplierCLM (hγWeight γ)
          (isWeightedMultiplier_scaledBlaschkeFactor hγ ζ hα)) = ball (0 : ℂ) ‖ζ‖ ∧
        Convex ℝ (berezinRange (WeightedHardySpace.multiplierCLM (hγWeight γ)
          (isWeightedMultiplier_scaledBlaschkeFactor hγ ζ hα)))) ∧
    (ζ = 0 →
      berezinRange (WeightedHardySpace.multiplierCLM (hγWeight γ)
          (isWeightedMultiplier_scaledBlaschkeFactor hγ ζ hα)) = {0} ∧
        Convex ℝ (berezinRange (WeightedHardySpace.multiplierCLM (hγWeight γ)
          (isWeightedMultiplier_scaledBlaschkeFactor hγ ζ hα)))) := by
  have h := (thm_3_8 (isWeightedMultiplier_scaledBlaschkeFactor hγ ζ hα)).1
  constructor
  · intro hζ0
    let u : Circle := ⟨-(ζ / (‖ζ‖ : ℂ)), show -(ζ / (‖ζ‖ : ℂ)) ∈ Submonoid.unitSphere ℂ from
      mem_sphere_zero_iff_norm.mpr (by
        rw [norm_neg, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg ζ),
          div_self (norm_ne_zero_iff.mpr hζ0)])⟩
    have heq : ∀ z : ℂ, ζ * (α - z) / (1 - starRingEnd ℂ α * z) =
        (‖ζ‖ : ℂ) * blaschkeProduct u {α} z := fun z ↦ by
      rw [Complex.blaschkeProduct_singleton, Complex.blaschkeFactor_def]
      change ζ * (α - z) / (1 - starRingEnd ℂ α * z) =
        (‖ζ‖ : ℂ) * (-(ζ / (‖ζ‖ : ℂ)) * ((z - α) / (1 - starRingEnd ℂ α * z)))
      have hmul : (‖ζ‖ : ℂ) * (ζ / (‖ζ‖ : ℂ)) = ζ :=
        mul_div_cancel₀ ζ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hζ0))
      rw [show (‖ζ‖ : ℂ) * (-(ζ / (‖ζ‖ : ℂ)) * ((z - α) / (1 - starRingEnd ℂ α * z))) =
        -((‖ζ‖ : ℂ) * (ζ / (‖ζ‖ : ℂ))) * ((z - α) / (1 - starRingEnd ℂ α * z)) by ring, hmul]
      ring
    have hscale : (fun w : ℂ ↦ (‖ζ‖ : ℂ) * w) '' ball (0 : ℂ) 1 = ball (0 : ℂ) ‖ζ‖ := by
      simpa [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg ζ)] using
        const_mul_ball_eq_ball (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hζ0))
    rw [show (fun z : ℂ ↦ ζ * (α - z) / (1 - starRingEnd ℂ α * z)) '' ball (0 : ℂ) 1 =
        ball (0 : ℂ) ‖ζ‖ by
      rw [Set.image_congr fun z _ ↦ heq z,
        show (fun z : ℂ ↦ (‖ζ‖ : ℂ) * blaschkeProduct u {α} z) =
          (fun w : ℂ ↦ (‖ζ‖ : ℂ) * w) ∘ blaschkeProduct u {α} from rfl,
        Set.image_comp, blaschkeProduct_image_ball u
          (Complex.isUnitDiscBlaschkeZeros_singleton.mpr hα) (Multiset.singleton_ne_zero α),
        hscale]] at h
    exact ⟨h, h ▸ convex_ball (0 : ℂ) ‖ζ‖⟩
  · intro hζ0; subst hζ0
    rw [show (fun z : ℂ ↦ (0 : ℂ) * (α - z) / (1 - starRingEnd ℂ α * z)) '' ball (0 : ℂ) 1 =
      {0} by simp [zero_mul, zero_div]] at h
    exact ⟨h, h ▸ convex_singleton (0 : ℂ)⟩

/-- Corollary 3.8 (repaired): for `‖ζ‖ = 1` and `‖α‖ < 1`, the Berezin range of the Blaschke
factor multiplier is `ball 0 1`, which is convex. -/
theorem cor_3_8 {γ : ℝ} (hγ : 0 < γ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) {α : ℂ} (hα : ‖α‖ < 1) :
    berezinRange (WeightedHardySpace.multiplierCLM (hγWeight γ)
        (isWeightedMultiplier_scaledBlaschkeFactor hγ ζ hα)) = ball (0 : ℂ) 1 ∧
      Convex ℝ (berezinRange (WeightedHardySpace.multiplierCLM (hγWeight γ)
        (isWeightedMultiplier_scaledBlaschkeFactor hγ ζ hα))) := by
  have h := (remark_blaschke_scaled hγ ζ hα).1 (norm_pos_iff.mp (by rw [hζ]; exact zero_lt_one))
  rwa [hζ] at h

/-- Disproof of the source typo `ζ ∈ ball 0 1` in Corollary 3.8: at `ζ = 1 / 2 ∈ ball 0 1`, the
Berezin range is `ball 0 (1 / 2) ≠ ball 0 1`. -/
theorem cor_3_8_typo_disproof {γ : ℝ} (hγ : 0 < γ) {α : ℂ} (hα : ‖α‖ < 1) :
    (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 ∧
      berezinRange (WeightedHardySpace.multiplierCLM (hγWeight γ)
          (isWeightedMultiplier_scaledBlaschkeFactor hγ (1 / 2 : ℂ) hα)) = ball (0 : ℂ) (1 / 2) ∧
      berezinRange (WeightedHardySpace.multiplierCLM (hγWeight γ)
          (isWeightedMultiplier_scaledBlaschkeFactor hγ (1 / 2 : ℂ) hα)) ≠ ball (0 : ℂ) 1 := by
  have h := ((remark_blaschke_scaled hγ (1 / 2 : ℂ) hα).1 (by norm_num)).1
  rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at h
  refine ⟨by rw [mem_ball_zero_iff]; norm_num, h, fun heq ↦ ?_⟩
  have hpt : (3 / 4 : ℂ) ∈ ball (0 : ℂ) (1 / 2) := by
    rw [← h, heq, mem_ball_zero_iff]; norm_num
  rw [mem_ball_zero_iff] at hpt; norm_num at hpt

end Papers.arxiv_2505_24495
