module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Fan, Mark Schmidt, Christos
   Thrampoulidis, "Implicit Bias of Spectral Descent and Muon on Multiclass Separable Data",
   arXiv:2502.04664 (v1), https://arxiv.org/abs/2502.04664v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04664.SoftmaxAndLoss

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Adam Moment Bounds, Repaired Intermediate Bound, and Descent (`arXiv:2502.04664v1`)

Formalizes Appendix G first half (`main.tex:1790-2040`): unrolled moment sums and
`adam_iter_bound` (`lem:iter_bound`), first/second moment bounds (`lem:first_G_adam`,
`lem:second_G`), repaired `adam_intermediate_bound` (`lem:adam_intermediate_bound`, `β₂ ^ (t + 1)`)
with `β₁ = β₂` specialization, and `adam_descent_recursion` / repaired `adam_descent`.
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2502_04664

variable {n k d : ℕ}

/-! ### 1. Adam Update Direction, Constants, Unrolling, and `lem:iter_bound` -/

section IterBounds

/-- Entrywise Adam update direction `M_t / √V_t`. -/
def adamDir (M V : ℕ → Matrix (Fin k) (Fin d) ℝ) (t : ℕ) : Matrix (Fin k) (Fin d) ℝ :=
  Matrix.of fun c j ↦ M t c j / Real.sqrt (V t c j)

/-- Definitional expansion of `adamDir`. -/
theorem adamDir_def (M V : ℕ → Matrix (Fin k) (Fin d) ℝ) (t : ℕ) :
    adamDir M V t = Matrix.of fun c j ↦ M t c j / Real.sqrt (V t c j) := (rfl)

/-- Entrywise evaluation of `adamDir`. -/
@[simp] theorem adamDir_apply (M V : ℕ → Matrix (Fin k) (Fin d) ℝ) (t : ℕ) (c : Fin k)
    (j : Fin d) : adamDir M V t c j = M t c j / Real.sqrt (V t c j) := (rfl)

/-- Zhang Lemma 6.5 / `lem:iter_bound` constant
`α = √(β₂ * (1 - β₁)^2 / ((1 - β₂) * (β₂ - β₁^2)^2))`. -/
def adamAlpha (β₁ β₂ : ℝ) : ℝ :=
  Real.sqrt (β₂ * (1 - β₁) ^ 2 / ((1 - β₂) * (β₂ - β₁ ^ 2) ^ 2))

/-- Definitional expansion of `adamAlpha`. -/
theorem adamAlpha_def (β₁ β₂ : ℝ) :
    adamAlpha β₁ β₂ = Real.sqrt (β₂ * (1 - β₁) ^ 2 / ((1 - β₂) * (β₂ - β₁ ^ 2) ^ 2)) := (rfl)

/-- Nonnegativity of `adamAlpha`. -/
theorem adamAlpha_nonneg (β₁ β₂ : ℝ) : 0 ≤ adamAlpha β₁ β₂ := Real.sqrt_nonneg _

/-- Positivity of `adamAlpha` for `0 ≤ β₁ ≤ β₂ < 1` and `0 < β₂`. -/
theorem adamAlpha_pos {β₁ β₂ : ℝ} (hβ₁0 : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂0 : 0 < β₂)
    (hβ₂1 : β₂ < 1) : 0 < adamAlpha β₁ β₂ :=
  Real.sqrt_pos.mpr (div_pos (mul_pos hβ₂0 (sq_pos_of_pos (sub_pos.mpr (hβ₁₂.trans_lt hβ₂1))))
    (mul_pos (sub_pos.mpr hβ₂1) (sq_pos_of_pos (by nlinarith : 0 < β₂ - β₁ ^ 2))))

private lemma adamTraj_V_term_nonneg {β₂ : ℝ} (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (x : ℝ) (τ : ℕ) :
    0 ≤ (1 - β₂) * β₂ ^ τ * x ^ 2 :=
  mul_nonneg (mul_nonneg (sub_nonneg.mpr hβ₂1) (pow_nonneg hβ₂0 τ)) (sq_nonneg x)

variable {gradFn : Matrix (Fin k) (Fin d) ℝ → Matrix (Fin k) (Fin d) ℝ}
  {β₁ β₂ : ℝ} {η : ℕ → ℝ} {W M V : ℕ → Matrix (Fin k) (Fin d) ℝ}

/-- Matrix form of the Adam parameter update: `W (t + 1) = W t - η t • adamDir M V t`. -/
theorem adamTraj_update_eq_sub_smul (hAdam : AdamTraj gradFn β₁ β₂ η W M V) (t : ℕ) :
    W (t + 1) = W t - η t • adamDir M V t := by
  ext c j; simp [adamDir_apply, adamTraj_update hAdam t c j]

/-- Unrolled EMA sum formula for the Adam first moment `M t`. -/
theorem adamTraj_M_eq_sum (hAdam : AdamTraj gradFn β₁ β₂ η W M V) (t : ℕ) :
    M t = ∑ τ ∈ Finset.range (t + 1), ((1 - β₁) * β₁ ^ τ) • gradFn (W (t - τ)) := by
  induction t with
  | zero => simp [adamTraj_m0 hAdam]
  | succ t ih =>
    rw [adamTraj_m_succ hAdam t, ih, Finset.smul_sum]; conv_rhs => rw [Finset.sum_range_succ']
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun τ _ ↦ by
      rw [smul_smul, pow_succ', Nat.succ_sub_succ_eq_sub]; congr 1; ring) (by simp)

/-- Entrywise unrolled EMA sum formula for `M t c j`. -/
theorem adamTraj_M_apply (hAdam : AdamTraj gradFn β₁ β₂ η W M V) (t : ℕ) (c : Fin k) (j : Fin d) :
    M t c j = ∑ τ ∈ Finset.range (t + 1), (1 - β₁) * β₁ ^ τ * gradFn (W (t - τ)) c j := by
  simp [adamTraj_M_eq_sum hAdam t, Matrix.sum_apply, smul_eq_mul]

/-- Entrywise unrolled EMA sum formula for the Adam second moment `V t c j`. -/
theorem adamTraj_V_eq_sum (hAdam : AdamTraj gradFn β₁ β₂ η W M V) (t : ℕ) (c : Fin k) (j : Fin d) :
    V t c j = ∑ τ ∈ Finset.range (t + 1), (1 - β₂) * β₂ ^ τ * (gradFn (W (t - τ)) c j) ^ 2 := by
  induction t with
  | zero => simp [adamTraj_v0 hAdam c j]
  | succ t ih =>
    rw [adamTraj_v_succ hAdam t c j, ih, Finset.mul_sum]; conv_rhs => rw [Finset.sum_range_succ']
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun τ _ ↦ by
      rw [pow_succ', Nat.succ_sub_succ_eq_sub]; ring) (by simp)

/-- Nonnegativity of `V t c j` for `0 ≤ β₂ < 1`. -/
theorem adamTraj_V_nonneg (hAdam : AdamTraj gradFn β₁ β₂ η W M V) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (t : ℕ) (c : Fin k) (j : Fin d) : 0 ≤ V t c j :=
  (adamTraj_V_eq_sum hAdam t c j) ▸ Finset.sum_nonneg fun τ _ ↦
    adamTraj_V_term_nonneg hβ₂0 hβ₂1.le (gradFn (W (t - τ)) c j) τ

/-- Lower bound `(1 - β₂) * (gradFn (W t) c j) ^ 2 ≤ V t c j` (`τ = 0` term). -/
theorem adamTraj_V_ge_cur (hAdam : AdamTraj gradFn β₁ β₂ η W M V) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (t : ℕ) (c : Fin k) (j : Fin d) : (1 - β₂) * (gradFn (W t) c j) ^ 2 ≤ V t c j :=
  (adamTraj_V_eq_sum hAdam t c j).symm ▸ by
    simpa using Finset.single_le_sum (fun τ _ ↦ adamTraj_V_term_nonneg hβ₂0 hβ₂1.le
      (gradFn (W (t - τ)) c j) τ) (Finset.mem_range.mpr (Nat.zero_lt_succ t))

/-- Zhang Lemma 6.5 / `lem:iter_bound` (`main.tex:1807-1809`). -/
theorem adam_iter_bound (hAdam : AdamTraj gradFn β₁ β₂ η W M V) (hβ₁0 : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂)
    (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) (t : ℕ) (c : Fin k) (j : Fin d) :
    |M t c j| ≤ adamAlpha β₁ β₂ * Real.sqrt (V t c j) := by
  have h1m2 := sub_pos.mpr hβ₂1; have hdiff : 0 < β₂ - β₁ ^ 2 := by nlinarith
  have hV_nn := adamTraj_V_nonneg hAdam hβ₂0.le hβ₂1 t c j
  let a : ℕ → ℝ := fun τ ↦ (1 - β₁) / Real.sqrt (1 - β₂) * (β₁ ^ τ / Real.sqrt (β₂ ^ τ))
  let b : ℕ → ℝ := fun τ ↦ Real.sqrt ((1 - β₂) * β₂ ^ τ) * gradFn (W (t - τ)) c j
  have hsum : M t c j = ∑ τ ∈ Finset.range (t + 1), a τ * b τ :=
    (adamTraj_M_apply hAdam t c j).trans (Finset.sum_congr rfl fun τ _ ↦ by
      dsimp [a, b]; rw [Real.sqrt_mul h1m2.le]
      field_simp [(Real.sqrt_pos.mpr h1m2).ne', (Real.sqrt_pos.mpr (pow_pos hβ₂0 τ)).ne'])
  have hb : ∑ τ ∈ Finset.range (t + 1), b τ ^ 2 = V t c j :=
    (Finset.sum_congr rfl fun τ _ ↦ by dsimp [b]; rw [mul_pow, Real.sq_sqrt (mul_nonneg
      h1m2.le (pow_nonneg hβ₂0.le τ))]).trans (adamTraj_V_eq_sum hAdam t c j).symm
  have ha : ∑ τ ∈ Finset.range (t + 1), a τ ^ 2 ≤ adamAlpha β₁ β₂ ^ 2 := by
    let r := β₁ ^ 2 / β₂; have hr1 : r < 1 := (div_lt_one hβ₂0).mpr (by nlinarith)
    simp_rw [show ∀ τ, a τ ^ 2 = (1 - β₁) ^ 2 / (1 - β₂) * r ^ τ from fun τ ↦ by
      dsimp [a, r]; rw [mul_pow, div_pow, div_pow, Real.sq_sqrt h1m2.le, Real.sq_sqrt
        (pow_nonneg hβ₂0.le τ), ← pow_mul, mul_comm τ 2, pow_mul, div_pow], ← Finset.mul_sum,
      geom_sum_eq hr1.ne]
    have h1r : (r ^ (t + 1) - 1) / (r - 1) ≤ β₂ / (β₂ - β₁ ^ 2) := by
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
      exact (div_le_div_of_nonneg_right (sub_le_self _ (by positivity))
        (sub_nonneg.mpr hr1.le)).trans_eq (by dsimp [r]; field_simp [hβ₂0.ne', hdiff.ne'])
    refine (mul_le_mul_of_nonneg_left h1r (div_nonneg (sq_nonneg _) h1m2.le)).trans ?_
    rw [div_mul_div_comm, mul_comm _ β₂, adamAlpha_def]
    exact (div_le_div_of_nonneg_left (mul_nonneg hβ₂0.le (sq_nonneg _)) (mul_pos h1m2
      (sq_pos_of_pos hdiff)) (mul_le_mul_of_nonneg_left (by nlinarith : (β₂ - β₁ ^ 2) ^ 2 ≤
        β₂ - β₁ ^ 2) h1m2.le)).trans_eq (Real.sq_sqrt (by positivity)).symm
  have hsq : M t c j ^ 2 ≤ (adamAlpha β₁ β₂ * Real.sqrt (V t c j)) ^ 2 :=
    (hsum ▸ Finset.sum_mul_sq_le_sq_mul_sq _ a b).trans ((mul_le_mul_of_nonneg_right ha
      (hb.symm ▸ hV_nn)).trans_eq (by rw [hb, mul_pow, Real.sq_sqrt hV_nn]))
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq
    (mul_nonneg (adamAlpha_nonneg β₁ β₂) (Real.sqrt_nonneg _)))

/-- Coordinate bound `|M t c j / √(V t c j)| ≤ adamAlpha β₁ β₂` when `0 < V t c j`. -/
theorem abs_adamDir_apply_le_of_pos (hAdam : AdamTraj gradFn β₁ β₂ η W M V) (hβ₁0 : 0 ≤ β₁)
    (hβ₁₂ : β₁ ≤ β₂) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) {t : ℕ} {c : Fin k} {j : Fin d}
    (hV : 0 < V t c j) : |adamDir M V t c j| ≤ adamAlpha β₁ β₂ := by
  have hs := Real.sqrt_pos.mpr hV; rw [adamDir_apply, abs_div, abs_of_pos hs, div_le_iff₀ hs]
  exact adam_iter_bound hAdam hβ₁0 hβ₁₂ hβ₂0 hβ₂1 t c j

/-- Max-norm bound `entryMaxNorm (adamDir M V t) ≤ adamAlpha β₁ β₂` when `∀ c j, 0 < V t c j`. -/
theorem adamDir_entryMaxNorm_le_of_pos (hAdam : AdamTraj gradFn β₁ β₂ η W M V) (hβ₁0 : 0 ≤ β₁)
    (hβ₁₂ : β₁ ≤ β₂) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) {t : ℕ} (hV : ∀ c j, 0 < V t c j) :
    Matrix.entryMaxNorm (adamDir M V t) ≤ adamAlpha β₁ β₂ :=
  (Matrix.entryMaxNorm_le_iff _).mpr ⟨adamAlpha_nonneg β₁ β₂, fun c j ↦
    abs_adamDir_apply_le_of_pos hAdam hβ₁0 hβ₁₂ hβ₂0 hβ₂1 (hV c j)⟩

variable {data : Dataset n k d} {ω : ℝ}

/-- Initialization lower bound `β₂ ^ t * (1 - β₂) * ω ≤ V t c j` (`τ = t` term). -/
theorem adamTraj_V_ge_init (hAdam : AdamTraj (ceGrad data) β₁ β₂ η W M V) (hβ₂0 : 0 < β₂)
    (hβ₂1 : β₂ < 1) (hω : AssAdamInit data (W 0) ω) (t : ℕ) (c : Fin k) (j : Fin d) :
    β₂ ^ t * (1 - β₂) * ω ≤ V t c j := by
  have hterm := (adamTraj_V_eq_sum hAdam t c j).symm ▸ Finset.single_le_sum (fun τ _ ↦
    adamTraj_V_term_nonneg hβ₂0.le hβ₂1.le (ceGrad data (W (t - τ)) c j) τ)
    (Finset.mem_range.mpr (Nat.lt_succ_self t))
  exact ((mul_le_mul_of_nonneg_left (assAdamInit_le hω c j) (mul_nonneg (sub_nonneg.mpr hβ₂1.le)
    (pow_nonneg hβ₂0.le t))).trans_eq' (by ring)).trans (by simpa using hterm)

/-- Strict positivity `0 < V t c j` for `0 < β₂ < 1` and `AssAdamInit`. -/
theorem adamTraj_V_pos (hAdam : AdamTraj (ceGrad data) β₁ β₂ η W M V) (hβ₂0 : 0 < β₂)
    (hβ₂1 : β₂ < 1) (hω : AssAdamInit data (W 0) ω) (t : ℕ) (c : Fin k) (j : Fin d) :
    0 < V t c j :=
  lt_of_lt_of_le (mul_pos (mul_pos (pow_pos hβ₂0 t) (sub_pos.mpr hβ₂1)) (assAdamInit_pos hω))
    (adamTraj_V_ge_init hAdam hβ₂0 hβ₂1 hω t c j)

/-- Max-norm bound `entryMaxNorm (adamDir M V t) ≤ adamAlpha β₁ β₂` under `AssAdamInit`. -/
theorem adamDir_entryMaxNorm_le (hAdam : AdamTraj (ceGrad data) β₁ β₂ η W M V) (hβ₁0 : 0 ≤ β₁)
    (hβ₁₂ : β₁ ≤ β₂) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) (hω : AssAdamInit data (W 0) ω) (t : ℕ) :
    Matrix.entryMaxNorm (adamDir M V t) ≤ adamAlpha β₁ β₂ :=
  adamDir_entryMaxNorm_le_of_pos hAdam hβ₁0 hβ₁₂ hβ₂0 hβ₂1 fun c j ↦
    adamTraj_V_pos hAdam hβ₂0 hβ₂1 hω t c j

end IterBounds

/-! ### 2. First and Second Moment Bounds (`lem:first_G_adam`, `lem:second_G`) -/

section MomentBounds

private lemma exists_ne_of_two_le (hk : 2 ≤ k) (c : Fin k) : ∃ c₀ : Fin k, c₀ ≠ c :=
  if h : c.1 = 0 then ⟨⟨1, by omega⟩, fun he ↦ by simp [Fin.ext_iff] at he; omega⟩
  else ⟨⟨0, by omega⟩, fun he ↦ h (congrArg Fin.val he.symm)⟩

private lemma one_sub_ceProb_pos (hk : 2 ≤ k) (data : Dataset n k d)
    (W : Matrix (Fin k) (Fin d) ℝ) (i : Fin n) (c : Fin k) : 0 < 1 - ceProb data W i c := by
  obtain ⟨c₀, hc₀⟩ := exists_ne_of_two_le hk c
  have heq : 1 - ceProb data W i c = ∑ c' ∈ Finset.univ.erase c, ceProb data W i c' := by
    linarith [@sum_ceProb n k d ⟨by omega⟩ data W i, Finset.add_sum_erase Finset.univ
      (ceProb data W i) (Finset.mem_univ c)]
  exact heq ▸ Finset.sum_pos (fun _ _ ↦ ceProb_pos data W i _) ⟨c₀, by simp [hc₀]⟩

private lemma abs_data_h_le {data : Dataset n k d} {B : ℝ} (hB : AssDataBound data B)
    (i : Fin n) (j : Fin d) : |data.h i j| ≤ B :=
  (Finset.single_le_sum (fun r _ ↦ abs_nonneg (data.h i r)) (Finset.mem_univ j)).trans (by
    simpa only [PiLp.norm_eq_sum (ENNReal.toReal_one ▸ zero_lt_one), ENNReal.toReal_one,
      Real.norm_eq_abs, Real.rpow_one, div_one] using assDataBound_le hB i)

private lemma adamTraj_logit_sub_norm_le {data : Dataset n k d} {B β₁ β₂ ω : ℝ} {η : ℕ → ℝ}
    {W M V : ℕ → Matrix (Fin k) (Fin d) ℝ} (hB : AssDataBound data B) (hη0 : ∀ u, 0 ≤ η u)
    (hAdam : AdamTraj (ceGrad data) β₁ β₂ η W M V) (hβ₁0 : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂)
    (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) (hω : AssAdamInit data (W 0) ω) {t s : ℕ} (hs : s ≤ t)
    (i : Fin n) : ‖logit data (W (t - s)) i - logit data (W t) i‖ ≤
      B * adamAlpha β₁ β₂ * ∑ τ ∈ Finset.Icc 1 s, η (t - τ) := by
  have hmax : Matrix.entryMaxNorm (W (t - s) - W t) ≤
      adamAlpha β₁ β₂ * ∑ τ ∈ Finset.Icc 1 s, η (t - τ) := by
    induction s with
    | zero => simp [Matrix.entryMaxNorm_zero]
    | succ s ih =>
      have hup : W (t - (s + 1)) - W t = η (t - (s + 1)) • adamDir M V (t - (s + 1)) +
          (W (t - s) - W t) := by
        have h := adamTraj_update_eq_sub_smul hAdam (t - (s + 1))
        rw [show t - (s + 1) + 1 = t - s by omega] at h; rw [h]; abel
      have hicc : Finset.Icc 1 (s + 1) = insert (s + 1) (Finset.Icc 1 s) := by ext; simp; omega
      rw [hup, hicc, Finset.sum_insert (by simp), mul_add]
      refine (Matrix.entryMaxNorm_add_le _ _).trans (add_le_add ?_ (ih (Nat.le_of_succ_le hs)))
      rw [Matrix.entryMaxNorm_smul, abs_of_nonneg (hη0 _), mul_comm]
      exact mul_le_mul_of_nonneg_right (adamDir_entryMaxNorm_le hAdam hβ₁0 hβ₁₂ hβ₂0 hβ₂1 hω _)
        (hη0 _)
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (assDataBound_pos hB).le
    (adamAlpha_nonneg β₁ β₂)) (Finset.sum_nonneg fun _ _ ↦ hη0 _))]
  intro c; have hmv := abs_mulVec_le_eval_mul hB MatrixNormKind.signGDNorm (W (t - s) - W t) i c
  rw [MatrixNormKind.signGDNorm_eval] at hmv; simpa only [Real.norm_eq_abs, logit_apply,
    Pi.sub_apply, Matrix.sub_mulVec] using hmv.trans ((mul_le_mul_of_nonneg_right hmax
    (assDataBound_pos hB).le).trans_eq (by ring))

private def ceProbWeight (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ)
    (c : Fin k) (i : Fin n) : ℝ :=
  if data.y i = c then 1 - ceProb data W i c else ceProb data W i c

private lemma ceProbWeight_nonneg (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ)
    (c : Fin k) (i : Fin n) : 0 ≤ ceProbWeight data W c i := by
  by_cases hy : data.y i = c <;>
    simp [ceProbWeight, hy, sub_nonneg.mpr (ceProb_le_one ..), ceProb_nonneg data W i c]

private lemma sum_ceProbWeight_eq (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ)
    (c : Fin k) : (1 / (n : ℝ)) * ∑ i : Fin n, ceProbWeight data W c i = cePairClass data W c := by
  classical
  rw [cePairClass_def, ceProxyClass_def, ceWrongClass_def, ← Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Fin n)) (fun i ↦ data.y i = c) (ceProbWeight data W c), mul_add]
  congr 1 <;> [congr 1; congr 1] <;> exact Finset.sum_congr rfl fun i hi ↦ by
    simp [ceProbWeight, (Finset.mem_filter.mp hi).2]

private lemma ratio_diff_le {a b d e : ℝ} (hb : 0 < b) (h : |a / b - 1| ≤ Real.exp d - 1)
    (hd : d ≤ e) : |a - b| ≤ b * (Real.exp e - 1) :=
  ((mul_le_mul_of_nonneg_left h hb.le).trans_eq' (by rw [div_sub_one hb.ne', abs_div,
    abs_of_pos hb, mul_div_cancel₀ _ hb.ne'])).trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (Real.exp_le_exp.mpr hd) 1) hb.le)

private lemma ceProb_sub_le_weight {data : Dataset n k d} (hk : 2 ≤ k)
    {W' W : Matrix (Fin k) (Fin d) ℝ} {D : ℝ}
    (hD : ∀ i : Fin n, ‖logit data W' i - logit data W i‖ ≤ D) (c : Fin k) (i : Fin n) :
    |ceProb data W' i c - ceProb data W i c| ≤
      ceProbWeight data W c i * (Real.exp (2 * D) - 1) := by
  have hn : ‖logit data W i - logit data W' i‖ ≤ D := (norm_sub_rev _ _).trans_le (hD i)
  by_cases hy : data.y i = c <;> simp only [ceProbWeight, hy, ↓reduceIte]
  · have hr := abs_one_sub_softmax_ratio_sub_one_le hk (logit data W i) (logit data W' i) c
    simp only [← ceProb_def] at hr
    rw [show |ceProb data W' i c - ceProb data W i c| =
      |(1 - ceProb data W' i c) - (1 - ceProb data W i c)| by rw [← abs_neg]; ring_nf]
    exact ratio_diff_le (one_sub_ceProb_pos hk data W i c) hr (by linarith)
  · have hr := abs_softmax_ratio_sub_one_le (logit data W i) (logit data W' i) c
    simp only [← ceProb_def] at hr; exact ratio_diff_le (ceProb_pos data W i c) hr (by linarith)

private lemma abs_ceGrad_le {data : Dataset n k d} {B : ℝ} (hB : AssDataBound data B)
    (W : Matrix (Fin k) (Fin d) ℝ) (c : Fin k) (j : Fin d) :
    |ceGrad data W c j| ≤ B * cePairClass data W c := by
  rw [ceGrad_apply, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
    fun i _ ↦ ?_)) (by positivity)).trans_eq (by rw [← Finset.sum_mul, ← mul_assoc,
      sum_ceProbWeight_eq, mul_comm])
  rw [abs_mul, show |(if data.y i = c then (1 : ℝ) else 0) - ceProb data W i c| =
      ceProbWeight data W c i by by_cases hy : data.y i = c <;> simp [ceProbWeight, hy,
      abs_of_nonneg (sub_nonneg.mpr (ceProb_le_one data W i c)),
      abs_of_nonneg (ceProb_nonneg data W i c)]]
  exact mul_le_mul_of_nonneg_left (abs_data_h_le hB i j) (ceProbWeight_nonneg data W c i)

private lemma ceGrad_sub_le {data : Dataset n k d} {B D : ℝ} (hk : 2 ≤ k)
    (hB : AssDataBound data B) (hD0 : 0 ≤ D) {W' W : Matrix (Fin k) (Fin d) ℝ}
    (hD : ∀ i : Fin n, ‖logit data W' i - logit data W i‖ ≤ D) (c : Fin k) (j : Fin d) :
    |ceGrad data W' c j - ceGrad data W c j| ≤
      B * cePairClass data W c * (Real.exp (2 * D) - 1) := by
  have heq : ceGrad data W' c j - ceGrad data W c j =
      (1 / (n : ℝ)) * ∑ i : Fin n, (ceProb data W' i c - ceProb data W i c) * data.h i j := by
    simp only [ceGrad_apply, neg_mul, sub_neg_eq_add, neg_add_eq_sub, ← mul_sub,
      ← Finset.sum_sub_distrib]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [heq, abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
    fun i _ ↦ (abs_mul _ _).trans_le (mul_le_mul (ceProb_sub_le_weight hk hD c i)
      (abs_data_h_le hB i j) (abs_nonneg _) (mul_nonneg (ceProbWeight_nonneg data W c i)
      (sub_nonneg.mpr (Real.one_le_exp (by linarith))))))) (by positivity)).trans_eq ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, mul_assoc (∑ i, ceProbWeight data W c i),
    ← mul_assoc (1 / (n : ℝ)), sum_ceProbWeight_eq]; ring

private lemma ceGrad_sq_sub_le {data : Dataset n k d} {B D : ℝ} (hk : 2 ≤ k)
    (hB : AssDataBound data B) (hD0 : 0 ≤ D) {W' W : Matrix (Fin k) (Fin d) ℝ}
    (hD : ∀ i : Fin n, ‖logit data W' i - logit data W i‖ ≤ D) (c : Fin k) (j : Fin d) :
    |(ceGrad data W' c j) ^ 2 - (ceGrad data W c j) ^ 2| ≤
      B ^ 2 * (cePairClass data W c) ^ 2 * (Real.exp (4 * D) - 1) := by
  have h2 : |2 * ceGrad data W c j| ≤ 2 * (B * cePairClass data W c) := by
    simpa [abs_mul] using mul_le_mul_of_nonneg_left (abs_ceGrad_le hB W c j) zero_le_two
  have hsum : |ceGrad data W' c j + ceGrad data W c j| ≤
      B * cePairClass data W c * (Real.exp (2 * D) + 1) := by
    rw [show ceGrad data W' c j + ceGrad data W c j =
      2 * ceGrad data W c j + (ceGrad data W' c j - ceGrad data W c j) by ring]
    linarith [ceGrad_sub_le hk hB hD0 hD c j,
      abs_add_le (2 * ceGrad data W c j) (ceGrad data W' c j - ceGrad data W c j)]
  rw [show (ceGrad data W' c j) ^ 2 - (ceGrad data W c j) ^ 2 =
    (ceGrad data W' c j - ceGrad data W c j) * (ceGrad data W' c j + ceGrad data W c j) by ring,
    abs_mul]
  refine (mul_le_mul (ceGrad_sub_le hk hB hD0 hD c j) hsum (abs_nonneg _) (mul_nonneg (mul_nonneg
    (assDataBound_pos hB).le (cePairClass_nonneg data W c)) (sub_nonneg.mpr (Real.one_le_exp
    (by linarith))))).trans_eq ?_
  have hexp : Real.exp (4 * D) = Real.exp (2 * D) * Real.exp (2 * D) := by
    rw [← Real.exp_add]; ring_nf
  rw [hexp]; ring

private lemma adam_ema_ce {data : Dataset n k d} {B β₁ β₂ ω β m : ℝ} {η : ℕ → ℝ}
    {W M V : ℕ → Matrix (Fin k) (Fin d) ℝ} (hB : AssDataBound data B) (hη0 : ∀ s, 0 ≤ η s)
    (hLR2 : AssLR2 η) (hβ₁0 : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hω : AssAdamInit data (W 0) ω) (hAdam : AdamTraj (ceGrad data) β₁ β₂ η W M V)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hm : 0 < m)
    (f : Matrix (Fin k) (Fin d) ℝ → Fin k → Fin d → ℝ)
    (R : Matrix (Fin k) (Fin d) ℝ → Fin k → ℝ) (hR : ∀ U c, 0 ≤ R U c)
    (hf : ∀ {D : ℝ} {W' U : Matrix (Fin k) (Fin d) ℝ}, 0 ≤ D →
      (∀ i : Fin n, ‖logit data W' i - logit data U i‖ ≤ D) → ∀ c j,
      |f W' c j - f U c j| ≤ R U c * (Real.exp (m * D) - 1)) :
    ∃ (t₀ : ℕ) (c₂ : ℝ), 0 < t₀ ∧ 0 < c₂ ∧ ∀ t ≥ t₀, ∀ (c : Fin k) (j : Fin d),
      |(∑ s ∈ Finset.range (t + 1), (1 - β) * β ^ s * f (W (t - s)) c j) -
          (1 - β ^ (t + 1)) * f (W t) c j| ≤ R (W t) c * (1 - β) * c₂ * η t := by
  let c₁ := m * B * adamAlpha β₁ β₂
  obtain ⟨t₀, c₂, ht₀, hc₂, hηbd⟩ := assLR2_spec hLR2 hβ0 hβ1
    (mul_pos (mul_pos hm (assDataBound_pos hB)) (adamAlpha_pos hβ₁0 hβ₁₂ hβ₂0 hβ₂1))
  refine ⟨t₀, c₂, ht₀, hc₂, fun t ht c j ↦ ?_⟩
  have hgeom : ∑ s ∈ Finset.range (t + 1), (1 - β) * β ^ s = 1 - β ^ (t + 1) := by
    rw [← Finset.mul_sum, geom_sum_eq hβ1.ne]; field_simp [sub_ne_zero.mpr hβ1.ne]; ring
  have hdiff : (∑ s ∈ Finset.range (t + 1), (1 - β) * β ^ s * f (W (t - s)) c j) -
      (1 - β ^ (t + 1)) * f (W t) c j =
      ∑ s ∈ Finset.range (t + 1), (1 - β) * β ^ s * (f (W (t - s)) c j - f (W t) c j) := by
    rw [← hgeom, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum : |∑ s ∈ Finset.range (t + 1), (1 - β) * β ^ s * (f (W (t - s)) c j - f (W t) c j)| ≤
      (1 - β) * R (W t) c * ∑ s ∈ Finset.range (t + 1),
        β ^ s * (Real.exp (c₁ * ∑ τ ∈ Finset.Icc 1 s, η (t - τ)) - 1) := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs ↦ ?_)
    have hfs := hf (mul_nonneg (mul_nonneg (assDataBound_pos hB).le (adamAlpha_nonneg β₁ β₂))
      (Finset.sum_nonneg fun _ _ ↦ hη0 _)) (adamTraj_logit_sub_norm_le hB hη0 hAdam hβ₁0 hβ₁₂
      hβ₂0 hβ₂1 hω (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))) c j
    have hc1 : m * (B * adamAlpha β₁ β₂ * ∑ τ ∈ Finset.Icc 1 s, η (t - τ)) =
        c₁ * ∑ τ ∈ Finset.Icc 1 s, η (t - τ) := by dsimp [c₁]; ring
    have hβs := mul_nonneg (sub_nonneg.mpr hβ1.le) (pow_nonneg hβ0.le s)
    rw [hc1] at hfs; rw [abs_mul, abs_of_nonneg hβs]
    exact (mul_le_mul_of_nonneg_left hfs hβs).trans_eq (by ring)
  exact hdiff ▸ (hsum.trans (mul_le_mul_of_nonneg_left (hηbd t ht)
    (mul_nonneg (sub_nonneg.mpr hβ1.le) (hR (W t) c)))).trans_eq (by ring)

private lemma abs_sub_le_of_sq_sub_sq {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (h : |a ^ 2 - b ^ 2| ≤ r ^ 2) : |a - b| ≤ r := by
  refine abs_le.mpr (abs_le_of_sq_le_sq' ?_ hr)
  have h1 : |a - b| * |a - b| ≤ |a - b| * (a + b) :=
    mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
  rw [← sq_abs, sq]; refine h1.trans (h.trans_eq' ?_)
  rw [← abs_of_nonneg (add_nonneg ha hb), ← abs_mul]; congr 1; ring

variable {data : Dataset n k d} {B β₁ β₂ ω : ℝ} {η : ℕ → ℝ} {W M V : ℕ → Matrix (Fin k) (Fin d) ℝ}

/-- Lemma `lem:first_G_adam` (`main.tex:1813-1818`). -/
theorem adam_first_moment_bound (hk : 2 ≤ k) (hB : AssDataBound data B) (hη0 : ∀ s, 0 ≤ η s)
    (hLR2 : AssLR2 η) (hβ₁0 : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hω : AssAdamInit data (W 0) ω) (hAdam : AdamTraj (ceGrad data) β₁ β₂ η W M V) :
    ∃ (t₀ : ℕ) (c₂M : ℝ), 0 < t₀ ∧ 0 < c₂M ∧ ∀ t ≥ t₀, ∀ (c : Fin k) (j : Fin d),
      |M t c j - (1 - β₁ ^ (t + 1)) * ceGrad data (W t) c j| ≤
        B * (1 - β₁) * c₂M * η t * cePairClass data (W t) c := by
  by_cases hβ₁ : β₁ = 0
  · subst hβ₁; refine ⟨1, 1, Nat.one_pos, one_pos, fun t _ c j ↦ ?_⟩
    have hM0 : M t c j = ceGrad data (W t) c j := by
      rw [adamTraj_M_apply hAdam t c j, Finset.sum_range_succ']; simp [pow_succ]
    rw [hM0, zero_pow (Nat.succ_ne_zero t)]
    simpa only [sub_zero, one_mul, sub_self, abs_zero, mul_one] using
      mul_nonneg (mul_nonneg (assDataBound_pos hB).le (hη0 t)) (cePairClass_nonneg data (W t) c)
  · obtain ⟨t₀, c₂M, ht₀, hc₂, hbd⟩ := adam_ema_ce hB hη0 hLR2 hβ₁0 hβ₁₂ hβ₂0 hβ₂1 hω hAdam
      (lt_of_le_of_ne hβ₁0 (Ne.symm hβ₁)) (hβ₁₂.trans_lt hβ₂1) two_pos (ceGrad data)
      (fun U c ↦ B * cePairClass data U c) (fun U c ↦ mul_nonneg (assDataBound_pos hB).le
      (cePairClass_nonneg data U c)) (fun hD0 hD c j ↦ ceGrad_sub_le hk hB hD0 hD c j)
    exact ⟨t₀, c₂M, ht₀, hc₂, fun t ht c j ↦ by
      rw [adamTraj_M_apply hAdam t c j]; exact (hbd t ht c j).trans_eq (by ring)⟩

/-- Squared second-moment approximation bound (`lem:second_G`, `main.tex:1943-1946`). -/
theorem adam_second_moment_sq_bound (hk : 2 ≤ k) (hB : AssDataBound data B) (hη0 : ∀ s, 0 ≤ η s)
    (hLR2 : AssLR2 η) (hβ₁0 : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hω : AssAdamInit data (W 0) ω) (hAdam : AdamTraj (ceGrad data) β₁ β₂ η W M V) :
    ∃ (t₀ : ℕ) (c₂V : ℝ), 0 < t₀ ∧ 0 < c₂V ∧ ∀ t ≥ t₀, ∀ (c : Fin k) (j : Fin d),
      |V t c j - (1 - β₂ ^ (t + 1)) * (ceGrad data (W t) c j) ^ 2| ≤
        B ^ 2 * (1 - β₂) * c₂V * η t * (cePairClass data (W t) c) ^ 2 := by
  obtain ⟨t₀, c₂V, ht₀, hc₂, hbd⟩ := adam_ema_ce hB hη0 hLR2 hβ₁0 hβ₁₂ hβ₂0 hβ₂1 hω hAdam
    hβ₂0 hβ₂1 (by norm_num : (0 : ℝ) < 4) (fun U c j ↦ (ceGrad data U c j) ^ 2)
    (fun U c ↦ B ^ 2 * (cePairClass data U c) ^ 2) (fun U c ↦ mul_nonneg (sq_nonneg B)
    (sq_nonneg (cePairClass data U c))) (fun hD0 hD c j ↦ ceGrad_sq_sub_le hk hB hD0 hD c j)
  exact ⟨t₀, c₂V, ht₀, hc₂, fun t ht c j ↦ by
    rw [adamTraj_V_eq_sum hAdam t c j]; exact (hbd t ht c j).trans_eq (by ring)⟩

/-- Lemma `lem:second_G` (`main.tex:1826-1832`). -/
theorem adam_second_moment_bound (hk : 2 ≤ k) (hB : AssDataBound data B) (hη0 : ∀ s, 0 ≤ η s)
    (hLR2 : AssLR2 η) (hβ₁0 : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hω : AssAdamInit data (W 0) ω) (hAdam : AdamTraj (ceGrad data) β₁ β₂ η W M V) :
    ∃ (t₀ : ℕ) (c₂V : ℝ), 0 < t₀ ∧ 0 < c₂V ∧ ∀ t ≥ t₀, ∀ (c : Fin k) (j : Fin d),
      |Real.sqrt (V t c j) - Real.sqrt (1 - β₂ ^ (t + 1)) * (|ceGrad data (W t) c j|)| ≤
        B * Real.sqrt ((1 - β₂) * c₂V) * Real.sqrt (η t) * cePairClass data (W t) c := by
  obtain ⟨t₀, c₂V, ht₀, hc₂, hsq⟩ :=
    adam_second_moment_sq_bound hk hB hη0 hLR2 hβ₁0 hβ₁₂ hβ₂0 hβ₂1 hω hAdam
  refine ⟨t₀, c₂V, ht₀, hc₂, fun t ht c j ↦ ?_⟩
  have hB0 := (assDataBound_pos hB).le; have hT := cePairClass_nonneg data (W t) c
  refine abs_sub_le_of_sq_sub_sq (Real.sqrt_nonneg _) (by positivity) (by positivity) ?_
  rw [Real.sq_sqrt (adamTraj_V_nonneg hAdam hβ₂0.le hβ₂1 t c j), mul_pow,
    Real.sq_sqrt (sub_nonneg.mpr (pow_le_one₀ hβ₂0.le hβ₂1.le)), sq_abs, mul_pow, mul_pow,
    mul_pow, Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hβ₂1.le) hc₂.le), Real.sq_sqrt (hη0 t)]
  exact (hsq t ht c j).trans_eq (by ring)

end MomentBounds

/-! ### 3. Repaired Intermediate Alignment Bound (`lem:adam_intermediate_bound`) -/

private lemma sqrt_one_sub_le_sqrt_one_sub_pow {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (t : ℕ) :
    Real.sqrt (1 - β) ≤ Real.sqrt (1 - β ^ (t + 1)) :=
  Real.sqrt_le_sqrt (sub_le_sub_left ((pow_succ β t).symm ▸
    mul_le_of_le_one_left hβ0 (pow_le_one₀ hβ0 hβ1)) 1)

private lemma abs_one_sub_sub_sqrt_one_sub_le {x y : ℝ}
    (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) : |1 - x - Real.sqrt (1 - y)| ≤ Real.sqrt y := by
  have h1 := Real.le_sqrt_of_sq_le (by nlinarith : (1 - y) ^ 2 ≤ 1 - y)
  have h2 := Real.sqrt_le_one.mpr (sub_le_self 1 (hx0.trans hxy))
  have hm := mul_le_mul h2 (by linarith : 1 - Real.sqrt (1 - y) ≤ y) (sub_nonneg.mpr h2) zero_le_one
  rw [mul_sub, mul_one, ← sq, Real.sq_sqrt (sub_nonneg.mpr hy1)] at hm
  rw [abs_le]; constructor <;> linarith [Real.le_sqrt_of_sq_le (by nlinarith : y ^ 2 ≤ y)]

private lemma adam_entry_small_dV {m v g Tc β₁ β₂ α_M α_V ηt : ℝ} (hηt : 0 ≤ ηt)
    (hβ₁0 : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) (hαM : 0 ≤ α_M)
    (hαV : 0 ≤ α_V) (hTc : 0 ≤ Tc) (hg : g ≠ 0) (hM_bd : |m - (1 - β₁) * g| ≤ α_M * ηt * Tc)
    (hV_bd : |v - Real.sqrt (1 - β₂) * (|g|)| ≤ α_V * Real.sqrt ηt * Tc)
    (hE : 2 * |v - Real.sqrt (1 - β₂) * (|g|)| ≤ Real.sqrt (1 - β₂) * (|g|)) :
    |g * (m / v - Real.sign g)| ≤ 4 * Real.sqrt (β₂ / (1 - β₂)) * |g| +
      2 * (α_V * Real.sqrt ηt / Real.sqrt (1 - β₂) + α_M * ηt / Real.sqrt (1 - β₂)) * Tc := by
  have hg_pos := abs_pos.mpr hg; have hs := Real.sqrt_pos.mpr (sub_pos.mpr hβ₂1)
  let ΔM := m - (1 - β₁) * g; let ΔV := v - Real.sqrt (1 - β₂) * |g|
  have hv_lb : (1 / 2 : ℝ) * Real.sqrt (1 - β₂) * |g| ≤ v := by linarith only [neg_le_abs ΔV, hE]
  have hv_pos : 0 < v := lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) hs) hg_pos) hv_lb
  have hsign : g * Real.sign g = |g| := by rcases lt_or_gt_of_ne hg with h | h <;>
    [simp [Real.sign_of_neg h, abs_of_neg h]; simp [Real.sign_of_pos h, abs_of_pos h]]
  have hrat : g * (m / v - Real.sign g) =
      ((1 - β₁ - Real.sqrt (1 - β₂)) * |g| ^ 2 + (g * ΔM - ΔV * |g|)) / v := by
    rw [eq_div_iff hv_pos.ne', mul_sub, sub_mul, mul_assoc, div_mul_cancel₀ _ hv_pos.ne', hsign]
    dsimp [ΔM, ΔV]; nlinarith [sq_abs g]
  have hnum : |(1 - β₁ - Real.sqrt (1 - β₂)) * |g| ^ 2 + (g * ΔM - ΔV * |g|)| ≤
      |g| * (Real.sqrt β₂ * |g| + (α_M * ηt * Tc + α_V * Real.sqrt ηt * Tc)) :=
    ((abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))).trans (by
      simp only [abs_mul, abs_pow, abs_abs]; exact (add_le_add (mul_le_mul_of_nonneg_right
        (abs_one_sub_sub_sqrt_one_sub_le hβ₁0 hβ₁₂ hβ₂1.le) (sq_nonneg _)) (add_le_add
        (mul_le_mul_of_nonneg_left hM_bd (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hV_bd (abs_nonneg _)))).trans_eq (by ring))
  have hdiv := div_le_div₀ (by positivity) hnum (mul_pos (mul_pos (by norm_num) hs) hg_pos) hv_lb
  have hdiv_eq : |g| * (Real.sqrt β₂ * |g| + (α_M * ηt * Tc + α_V * Real.sqrt ηt * Tc)) /
      (1 / 2 * Real.sqrt (1 - β₂) * |g|) = 2 * Real.sqrt (β₂ / (1 - β₂)) * |g| +
      2 * (α_V * Real.sqrt ηt / Real.sqrt (1 - β₂) + α_M * ηt / Real.sqrt (1 - β₂)) * Tc := by
    rw [Real.sqrt_div hβ₂0.le]; field_simp [hg_pos.ne', hs.ne']; ring
  rw [hrat, abs_div, abs_of_pos hv_pos]
  linarith [hdiv.trans_eq hdiv_eq, mul_nonneg (Real.sqrt_nonneg (β₂ / (1 - β₂))) hg_pos.le]

private lemma adam_intermediate_entry_bound {data : Dataset n k d} {β₁ β₂ α_M α_V : ℝ}
    {η : ℕ → ℝ} {W M V : ℕ → Matrix (Fin k) (Fin d) ℝ} (hη0 : ∀ s, 0 ≤ η s)
    (hβ₁0 : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hAdam : AdamTraj (ceGrad data) β₁ β₂ η W M V) (hαM_nn : 0 ≤ α_M) (hαV_nn : 0 ≤ α_V)
    (t : ℕ) (c : Fin k) (j : Fin d)
    (hM_bd : |M t c j - (1 - β₁ ^ (t + 1)) * ceGrad data (W t) c j| ≤
      α_M * η t * cePairClass data (W t) c)
    (hV_bd : |Real.sqrt (V t c j) - Real.sqrt (1 - β₂ ^ (t + 1)) * (|ceGrad data (W t) c j|)| ≤
      α_V * Real.sqrt (η t) * cePairClass data (W t) c) :
    |ceGrad data (W t) c j * (adamDir M V t c j - Matrix.entrySign (ceGrad data (W t)) c j)| ≤
      4 * Real.sqrt (β₂ ^ (t + 1) / (1 - β₂ ^ (t + 1))) * |ceGrad data (W t) c j| +
        (1 / Real.sqrt (1 - β₂)) * (6 * α_V / Real.sqrt (1 - β₂ ^ (t + 1)) * Real.sqrt (η t) +
          3 * α_M * η t) * cePairClass data (W t) c := by
  let g := ceGrad data (W t) c j; let Tc := cePairClass data (W t) c
  let s := Real.sqrt (1 - β₂); let st := Real.sqrt (1 - β₂ ^ (t + 1))
  let dV := Real.sqrt (V t c j); let hv := α_V * Real.sqrt (η t) / st
  have hTc := cePairClass_nonneg data (W t) c; have hs := Real.sqrt_pos.mpr (sub_pos.mpr hβ₂1)
  have hst : 0 < st :=
    Real.sqrt_pos.mpr (sub_pos.mpr (pow_lt_one₀ hβ₂0.le hβ₂1 (by omega : t + 1 ≠ 0)))
  have hv_nn : 0 ≤ hv := by positivity
  have hη := hη0 t; have hM_nn := mul_nonneg hαM_nn hη
  have h1s : 1 ≤ 1 / s := one_le_one_div hs (Real.sqrt_le_one.mpr (by linarith))
  by_cases hg : g = 0
  · rw [show ceGrad data (W t) c j = 0 from hg, zero_mul, abs_zero, mul_zero, zero_add]
    positivity
  have hg_pos := abs_pos.mpr hg
  by_cases hE : 2 * |dV - st * (|g|)| ≤ st * (|g|)
  · rw [adamDir_apply, Matrix.entrySign_apply]
    refine (adam_entry_small_dV hη (pow_nonneg hβ₁0 (t + 1)) (pow_le_pow_left₀ hβ₁0 hβ₁₂ _)
      (pow_pos hβ₂0 (t + 1)) (pow_lt_one₀ hβ₂0.le hβ₂1 (by omega : t + 1 ≠ 0)) hαM_nn hαV_nn hTc hg
      hM_bd hV_bd hE).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hTc))
    rw [show (1 / s) * (6 * α_V / st * Real.sqrt (η t) + 3 * α_M * η t) =
      6 * (1 / s) * hv + 3 * (α_M * η t / s) from by dsimp [hv]; ring]
    nlinarith [hv_nn, h1s, div_le_div_of_nonneg_left hM_nn hs
      (sqrt_one_sub_le_sqrt_one_sub_pow hβ₂0.le hβ₂1.le t), div_nonneg hM_nn hs.le]
  push Not at hE
  have hsV : s * |g| ≤ dV := Real.le_sqrt_of_sq_le (by
    rw [mul_pow, Real.sq_sqrt (sub_pos.mpr hβ₂1).le, sq_abs]
    exact adamTraj_V_ge_cur hAdam hβ₂0.le hβ₂1 t c j)
  have hV_pos := lt_of_lt_of_le (mul_pos hs hg_pos) hsV
  have hM : |M t c j| ≤ |g| + α_M * η t * Tc := by
    have h1 := abs_sub_abs_le_abs_sub (M t c j) ((1 - β₁ ^ (t + 1)) * g)
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hβ₁0 (hβ₁₂.trans_lt hβ₂1).le))] at h1
    nlinarith [pow_nonneg hβ₁0 (t + 1), hg_pos]
  have hg_bd : |g| ≤ 2 * hv * Tc := by
    have h2 : 2 * hv * Tc = 2 * (α_V * Real.sqrt (η t) * Tc) / st := by dsimp [hv]; ring
    rw [h2, le_div_iff₀ hst]; linarith only [hE, hV_bd]
  have hgs : |g| / dV ≤ 1 / s :=
    (div_le_div_iff₀ hV_pos hs).mpr (by rw [one_mul, mul_comm]; exact hsV)
  have hsg : |Real.sign g| ≤ 1 := by
    rcases lt_trichotomy g 0 with h | h | h <;> simp [h, Real.sign_of_neg, Real.sign_of_pos]
  have h1 : |g * (adamDir M V t c j - Matrix.entrySign (ceGrad data (W t)) c j)| ≤
      (1 / s) * (2 * |g| + α_M * η t * Tc) := by
    rw [abs_mul, adamDir_apply, Matrix.entrySign_apply]
    have hdivV : |M t c j / dV| ≤ (|g| + α_M * η t * Tc) / dV := by
      rw [abs_div, abs_of_pos hV_pos]; exact div_le_div_of_nonneg_right hM hV_pos.le
    have hstep : |g| * |M t c j / dV - Real.sign g| ≤ (|g| + α_M * η t * Tc) * (|g| / dV) + |g| :=
      (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hdivV hsg))
        hg_pos.le).trans_eq (by ring)
    exact hstep.trans ((add_le_add (mul_le_mul_of_nonneg_left hgs (by positivity))
      (le_mul_of_one_le_right hg_pos.le h1s)).trans_eq (by ring))
  refine (h1.trans ?_).trans (le_add_of_nonneg_left (by positivity))
  rw [show 6 * α_V / st * Real.sqrt (η t) = 6 * hv from by dsimp [hv]; ring, mul_assoc (1 / s)]
  exact mul_le_mul_of_nonneg_left (by nlinarith [hv_nn, hM_nn, hTc, hg_bd])
    (one_div_nonneg.mpr hs.le)

/-- Repaired `lem:adam_intermediate_bound` (`main.tex:1952-1958`, Erratum 5) via `β₂ ^ (t + 1)`. -/
theorem adam_intermediate_bound
    {data : Dataset n k d} {B β₁ β₂ ω : ℝ} {η : ℕ → ℝ} {W M V : ℕ → Matrix (Fin k) (Fin d) ℝ}
    (hk : 2 ≤ k) (hB : AssDataBound data B) (hη0 : ∀ s, 0 ≤ η s) (hLR2 : AssLR2 η)
    (hβ₁0 : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hω : AssAdamInit data (W 0) ω) (hAdam : AdamTraj (ceGrad data) β₁ β₂ η W M V) :
    ∃ (t₀M t₀V : ℕ) (c₂M c₂V : ℝ), 0 < t₀M ∧ 0 < t₀V ∧ 0 < c₂M ∧ 0 < c₂V ∧
      ∀ t ≥ max t₀M t₀V,
        let α_M := B * (1 - β₁) * c₂M; let α_V := B * Real.sqrt ((1 - β₂) * c₂V)
        |Matrix.frobeniusBilin (Fin k) (Fin d) (ceGrad data (W t))
            (adamDir M V t - Matrix.entrySign (ceGrad data (W t)))| ≤
          4 * Real.sqrt (β₂ ^ (t + 1) / (1 - β₂ ^ (t + 1))) *
              Matrix.entryL1Norm (ceGrad data (W t)) +
            (2 * (d : ℝ) / Real.sqrt (1 - β₂)) *
              (6 * α_V / Real.sqrt (1 - β₂ ^ (t + 1)) * Real.sqrt (η t) + 3 * α_M * η t) *
              ceProxy data (W t) := by
  obtain ⟨t₀M, c₂M, ht₀M, hc₂M, hM⟩ :=
    adam_first_moment_bound hk hB hη0 hLR2 hβ₁0 hβ₁₂ hβ₂0 hβ₂1 hω hAdam
  obtain ⟨t₀V, c₂V, ht₀V, hc₂V, hV⟩ :=
    adam_second_moment_bound hk hB hη0 hLR2 hβ₁0 hβ₁₂ hβ₂0 hβ₂1 hω hAdam
  refine ⟨t₀M, t₀V, c₂M, c₂V, ht₀M, ht₀V, hc₂M, hc₂V, fun t ht ↦ ?_⟩; intro α_M α_V
  have hαM := mul_nonneg (mul_nonneg (assDataBound_pos hB).le
    (sub_nonneg.mpr (hβ₁₂.trans_lt hβ₂1).le)) hc₂M.le
  have hαV := mul_nonneg (assDataBound_pos hB).le (Real.sqrt_nonneg ((1 - β₂) * c₂V))
  rw [Matrix.frobeniusBilin_apply]
  refine (((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
    Finset.abs_sum_le_sum_abs _ _)).trans (Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum
    fun j _ ↦ adam_intermediate_entry_bound hη0 hβ₁0 hβ₁₂ hβ₂0 hβ₂1 hAdam hαM hαV t c j
      (hM t (by omega) c j) (hV t (by omega) c j))).trans_eq ?_
  simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, Matrix.entryL1Norm_def, sum_cePairClass]; ring

/-- Verbatim specialization of `lem:adam_intermediate_bound` (`main.tex:1955`) when `β₁ = β₂`. -/
theorem adam_intermediate_bound_eq
    {data : Dataset n k d} {B β₁ ω : ℝ} {η : ℕ → ℝ} {W M V : ℕ → Matrix (Fin k) (Fin d) ℝ}
    (hk : 2 ≤ k) (hB : AssDataBound data B) (hη0 : ∀ s, 0 ≤ η s) (hLR2 : AssLR2 η)
    (hβ0 : 0 < β₁) (hβ1 : β₁ < 1) (hω : AssAdamInit data (W 0) ω)
    (hAdam : AdamTraj (ceGrad data) β₁ β₁ η W M V) :
    ∃ (t₀M t₀V : ℕ) (c₂M c₂V : ℝ), 0 < t₀M ∧ 0 < t₀V ∧ 0 < c₂M ∧ 0 < c₂V ∧
      ∀ t ≥ max t₀M t₀V,
        let α_M := B * (1 - β₁) * c₂M; let α_V := B * Real.sqrt ((1 - β₁) * c₂V)
        |Matrix.frobeniusBilin (Fin k) (Fin d) (ceGrad data (W t))
            (adamDir M V t - Matrix.entrySign (ceGrad data (W t)))| ≤
          4 * Real.sqrt (β₁ ^ (t + 1) / (1 - β₁ ^ (t + 1))) *
              Matrix.entryL1Norm (ceGrad data (W t)) +
            (2 * (d : ℝ) / Real.sqrt (1 - β₁)) *
              (6 * α_V / Real.sqrt (1 - β₁ ^ (t + 1)) * Real.sqrt (η t) + 3 * α_M * η t) *
              ceProxy data (W t) :=
  adam_intermediate_bound hk hB hη0 hLR2 hβ0.le le_rfl hβ0 hβ1 hω hAdam

/-! ### 4. Adam Descent Lemma (`lem:adam_descent`) -/

/-- Repaired time threshold `t_A = ⌈2 log(√(1 - β₂) / 4) / log(β₂)⌉` ensuring
`4 * β₂ ^ (t / 2) / √(1 - β₂) ≤ 1` for all `t ≥ adamTA β₂`. -/
def adamTA (β₂ : ℝ) : ℕ := Nat.ceil (2 * Real.log (Real.sqrt (1 - β₂) / 4) / Real.log β₂)

/-- Definitional expansion of `adamTA`. -/
theorem adamTA_def (β₂ : ℝ) :
    adamTA β₂ = Nat.ceil (2 * Real.log (Real.sqrt (1 - β₂) / 4) / Real.log β₂) := (rfl)

private lemma adam_tA_decay_le_one {β₂ : ℝ} (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) {t : ℕ}
    (ht : adamTA β₂ ≤ t) : 4 * β₂ ^ ((t : ℝ) / 2) / Real.sqrt (1 - β₂) ≤ 1 := by
  have hs := Real.sqrt_pos.mpr (sub_pos.mpr hβ₂1); have hlog := Real.log_neg hβ₂0 hβ₂1
  have hmul := mul_le_mul_of_nonpos_right ((Nat.le_ceil _).trans (Nat.cast_le.mpr ht)) hlog.le
  rw [div_mul_cancel₀ _ hlog.ne] at hmul; rw [div_le_one hs, Real.rpow_def_of_pos hβ₂0]
  linarith [Real.exp_le_exp.mpr (by linarith :
    Real.log β₂ * ((t : ℝ) / 2) ≤ Real.log (Real.sqrt (1 - β₂) / 4)),
    Real.exp_log (div_pos hs (by norm_num : (0 : ℝ) < 4))]

private lemma one_le_dim_of_assSep {data : Dataset n k d} (hn : 0 < n) (hk : 2 ≤ k)
    (hsep : AssSep data) : (1 : ℝ) ≤ d := by
  by_contra hlt; have hd0 : d = 0 := Nat.lt_one_iff.mp (by exact_mod_cast not_le.mp hlt)
  subst hd0; obtain ⟨W, hW⟩ := (assSep_iff data).mp hsep
  obtain ⟨c₀, hc₀⟩ := exists_ne_of_two_le hk (data.y ⟨0, hn⟩)
  linarith [hW ⟨0, hn⟩ c₀ hc₀,
    show logitDiff data W ⟨0, hn⟩ c₀ = 0 by simp [logitDiff_def, Matrix.mulVec, dotProduct]]

private lemma mul_sqrt_eq_rpow_three_halves {x : ℝ} (hx : 0 ≤ x) :
    x * Real.sqrt x = x ^ ((3 : ℝ) / 2) := by
  rcases hx.eq_or_lt with rfl | hp
  · simp [Real.zero_rpow]
  · have h := Real.rpow_add hp 1 ((1 : ℝ) / 2)
    rw [Real.rpow_one, ← Real.sqrt_eq_rpow] at h; rw [← h]; norm_num

private lemma adam_descent_fo {data : Dataset n k d} {β₂ α_M α_V : ℝ} {η : ℕ → ℝ}
    {W M V : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k) (hη0 : ∀ s, 0 ≤ η s)
    (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) (hαV_nn : 0 ≤ α_V) {t : ℕ} (htA : adamTA β₂ ≤ t)
    (hinterm : |Matrix.frobeniusBilin (Fin k) (Fin d) (ceGrad data (W t))
          (adamDir M V t - Matrix.entrySign (ceGrad data (W t)))| ≤
        4 * Real.sqrt (β₂ ^ (t + 1) / (1 - β₂ ^ (t + 1))) *
            Matrix.entryL1Norm (ceGrad data (W t)) +
          (2 * (d : ℝ) / Real.sqrt (1 - β₂)) * (6 * α_V / Real.sqrt (1 - β₂ ^ (t + 1)) *
            Real.sqrt (η t) + 3 * α_M * η t) * ceProxy data (W t)) :
    Matrix.frobeniusBilin (Fin k) (Fin d) (ceGrad data (W t)) (-(η t • adamDir M V t)) ≤
      -η t * maxMargin data MatrixNormKind.signGDNorm * ceProxy data (W t) +
        (4 / Real.sqrt (1 - β₂)) * β₂ ^ ((t : ℝ) / 2) *
          maxMargin data MatrixNormKind.signGDNorm * η t * ceProxy data (W t) +
        (12 * α_V / (1 - β₂)) * (d : ℝ) * (η t) ^ ((3 : ℝ) / 2) * ceProxy data (W t) +
        (6 * α_M / Real.sqrt (1 - β₂)) * (d : ℝ) * (η t) ^ 2 * ceProxy data (W t) := by
  let g := ceGrad data (W t); let γ := maxMargin data MatrixNormKind.signGDNorm
  let s := Real.sqrt (1 - β₂); let G := ceProxy data (W t); let L := Matrix.entryL1Norm g
  let dB := Matrix.frobeniusBilin (Fin k) (Fin d) g (adamDir M V t - Matrix.entrySign g)
  have hs := Real.sqrt_pos.mpr (sub_pos.mpr hβ₂1)
  have hs_le := sqrt_one_sub_le_sqrt_one_sub_pow hβ₂0.le hβ₂1.le t
  have hdec : Real.sqrt (β₂ ^ (t + 1) / (1 - β₂ ^ (t + 1))) ≤ β₂ ^ ((t : ℝ) / 2) / s := by
    have hrt : β₂ ^ ((t : ℝ) / 2) = Real.sqrt (β₂ ^ t) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast β₂ t, ← Real.rpow_mul hβ₂0.le, mul_one_div]
    rw [Real.sqrt_div (pow_nonneg hβ₂0.le _), hrt]
    exact div_le_div₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt ((pow_succ β₂ t).symm ▸
      mul_le_of_le_one_right (pow_nonneg hβ₂0.le t) hβ₂1.le)) hs hs_le
  let R := 2 * (d : ℝ) / s * (6 * α_V / s * Real.sqrt (η t) + 3 * α_M * η t) * G
  have hbil : |dB| ≤ 4 * (β₂ ^ ((t : ℝ) / 2) / s) * L + R := hinterm.trans (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdec (by norm_num))
      (Matrix.entryL1Norm_nonneg g)) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
        (mul_nonneg (by norm_num) hαV_nn) hs hs_le) (Real.sqrt_nonneg _)) le_rfl)
      (by positivity)) (ceProxy_nonneg data (W t))))
  have hl1 : γ * G ≤ L := by simpa only [MatrixNormKind.signGDNorm_dual_eval] using
    maxMargin_mul_ceProxy_le_dual_ceGrad data MatrixNormKind.signGDNorm (W t) hn hk
  have hsplit : Matrix.frobeniusBilin (Fin k) (Fin d) g (adamDir M V t) = L + dB := by
    dsimp only [L, dB]; rw [← Matrix.frobeniusBilin_entrySign g, ← map_add, add_sub_cancel]
  have h1s := mul_le_mul_of_nonneg_left hl1
    (mul_nonneg (hη0 t) (sub_nonneg.mpr (adam_tA_decay_le_one hβ₂0 hβ₂1 htA)))
  have h1 : Matrix.frobeniusBilin (Fin k) (Fin d) g (-(η t • adamDir M V t)) ≤
      -(η t * (1 - 4 * β₂ ^ ((t : ℝ) / 2) / s) * (γ * G)) + η t * R := by
    rw [map_neg, map_smul, smul_eq_mul, hsplit, mul_add]
    calc -(η t * L + η t * dB) ≤ -η t * L + η t * (4 * (β₂ ^ ((t : ℝ) / 2) / s) * L + R) := by
          nlinarith [hη0 t, hbil, neg_le_abs dB]
      _ = -(η t * (1 - 4 * β₂ ^ ((t : ℝ) / 2) / s) * L) + η t * R := by ring
      _ ≤ -(η t * (1 - 4 * β₂ ^ ((t : ℝ) / 2) / s) * (γ * G)) + η t * R := by linarith
  have hsq : 12 * α_V / (1 - β₂) = 12 * α_V / (s * s) := by
    dsimp [s]; rw [Real.mul_self_sqrt (sub_nonneg.mpr hβ₂1.le)]
  exact h1.trans_eq (by dsimp [R]; rw [← mul_sqrt_eq_rpow_three_halves (hη0 t), hsq]; ring)

private lemma adam_descent_so {data : Dataset n k d} {B β₁ β₂ ω ζ : ℝ} {η : ℕ → ℝ}
    {W M V : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k) (hsep : AssSep data)
    (hB : AssDataBound data B) (hη_anti : Antitone η) (hη0 : ∀ s, 0 ≤ η s) (hβ₁0 : 0 ≤ β₁)
    (hβ₁₂ : β₁ ≤ β₂) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) (hω : AssAdamInit data (W 0) ω)
    (hAdam : AdamTraj (ceGrad data) β₁ β₂ η W M V) (t : ℕ) (hζ : ζ ∈ Set.Ioo (0 : ℝ) 1) :
    (1 / (2 * (n : ℝ))) * ∑ i : Fin n,
        (-(η t • adamDir M V t) *ᵥ data.h i) ⬝ᵥ
          (softmaxCov (ceProb data (W t + ζ • (-(η t • adamDir M V t))) i) *ᵥ
            (-(η t • adamDir M V t) *ᵥ data.h i)) ≤
      (2 * adamAlpha β₁ β₂ ^ 2 * B ^ 2 * Real.exp (2 * B * adamAlpha β₁ β₂ * η 0)) *
        (d : ℝ) * (η t) ^ 2 * ceProxy data (W t) := by
  let Δ := adamDir M V t; let Δt := -(η t • Δ)
  let C := 2 * adamAlpha β₁ β₂ ^ 2 * B ^ 2 * (η t) ^ 2
  let E := Real.exp (2 * B * adamAlpha β₁ β₂ * η 0)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have hB0 := (assDataBound_pos hB).le
  have hmax_Δ := adamDir_entryMaxNorm_le hAdam hβ₁0 hβ₁₂ hβ₂0 hβ₂1 hω t
  have hmax_t : Matrix.entryMaxNorm Δt ≤ η t * adamAlpha β₁ β₂ := by
    dsimp [Δt]; rw [Matrix.entryMaxNorm_neg, Matrix.entryMaxNorm_smul, abs_of_nonneg (hη0 t)]
    exact mul_le_mul_of_nonneg_left hmax_Δ (hη0 t)
  have hpt : ∀ i : Fin n, (Δt *ᵥ data.h i) ⬝ᵥ (softmaxCov (ceProb data (W t + ζ • Δt) i) *ᵥ
      (Δt *ᵥ data.h i)) ≤ 4 * B ^ 2 * (η t * adamAlpha β₁ β₂) ^ 2 *
        (1 - ceProb data (W t + ζ • Δt) i (data.y i)) := fun i ↦ by
    have hq := quadratic_mulVec_softmaxCov_le MatrixNormKind.signGDNorm hB (fun _ ↦ ceProb_nonneg
      data _ i _) (@sum_ceProb n k d ⟨by omega⟩ data (W t + ζ • Δt) i) (data.y i) Δt i
    rw [MatrixNormKind.signGDNorm_eval] at hq
    exact hq.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (Matrix.entryMaxNorm_nonneg _) hmax_t 2) (by positivity)) (sub_nonneg.mpr (ceProb_le_one ..)))
  have hG : ceProxy data (W t + ζ • Δt) ≤ E * ceProxy data (W t) := by
    have hstep : W t + ζ • Δt = W t - (ζ * η t) • Δ := by
      dsimp [Δt]; rw [smul_neg, smul_smul, sub_eq_add_neg]
    refine (hstep.symm ▸ ceProxy_sub_smul_le_entryMaxNorm hB hk (W t) Δ ζ (η t)).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (ceProxy_nonneg data (W t)))
    rw [abs_of_nonneg (mul_nonneg hζ.1.le (hη0 t))]
    have hζ1 : ζ * η t ≤ η 0 := by nlinarith [hζ.2, hη_anti (Nat.zero_le t), hη0 t]
    have hBα := mul_nonneg (mul_nonneg zero_le_two hB0) (adamAlpha_nonneg β₁ β₂)
    exact (mul_le_mul_of_nonneg_left hmax_Δ (mul_nonneg (mul_nonneg zero_le_two hB0)
      (mul_nonneg hζ.1.le (hη0 t)))).trans (by nlinarith)
  have hC : 0 ≤ C := by positivity
  have hsum : (1 / (2 * (n : ℝ))) * ∑ i : Fin n, (Δt *ᵥ data.h i) ⬝ᵥ
      (softmaxCov (ceProb data (W t + ζ • Δt) i) *ᵥ (Δt *ᵥ data.h i)) ≤
      C * ceProxy data (W t + ζ • Δt) := (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    fun i _ ↦ hpt i) (one_div_nonneg.mpr (mul_nonneg zero_le_two hn_pos.le))).trans_eq
    (by rw [← Finset.mul_sum, ceProxy_def]; dsimp [C]; field_simp [hn_pos.ne']; ring)
  exact (hsum.trans (mul_le_mul_of_nonneg_left hG hC)).trans ((le_mul_of_one_le_right
    (mul_nonneg hC (mul_nonneg (Real.exp_nonneg _) (ceProxy_nonneg data (W t))))
    (one_le_dim_of_assSep hn hk hsep)).trans_eq (by dsimp [C, E]; ring))

section CeDescent

variable {data : Dataset n k d} {B β₁ β₂ ω : ℝ} {η : ℕ → ℝ} {W M V : ℕ → Matrix (Fin k) (Fin d) ℝ}

/-- Unfactored Adam loss-recursion bound (used for `lem:adam_unnormalized_margin`). -/
theorem adam_descent_recursion (hn : 0 < n) (hk : 2 ≤ k) (hsep : AssSep data)
    (hB : AssDataBound data B) (hη_anti : Antitone η) (hη0 : ∀ s, 0 ≤ η s) (hLR2 : AssLR2 η)
    (hβ₁0 : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hω : AssAdamInit data (W 0) ω) (hAdam : AdamTraj (ceGrad data) β₁ β₂ η W M V) :
    ∃ (t₀M t₀V : ℕ) (c₂M c₂V : ℝ), 0 < t₀M ∧ 0 < t₀V ∧ 0 < c₂M ∧ 0 < c₂V ∧
      ∀ t ≥ max (max t₀M t₀V) (adamTA β₂),
        let γ := maxMargin data MatrixNormKind.signGDNorm; let α_M := B * (1 - β₁) * c₂M
        let α_V := B * Real.sqrt ((1 - β₂) * c₂V); let α_a4 := 4 / Real.sqrt (1 - β₂)
        let α_a5 := 12 * α_V / (1 - β₂)
        let α_a6 := 6 * α_M / Real.sqrt (1 - β₂) +
          2 * adamAlpha β₁ β₂ ^ 2 * B ^ 2 * Real.exp (2 * B * adamAlpha β₁ β₂ * η 0)
        ceLoss data (W (t + 1)) ≤ ceLoss data (W t) - η t * γ * ceProxy data (W t) +
          α_a4 * β₂ ^ ((t : ℝ) / 2) * γ * η t * ceProxy data (W t) +
          α_a5 * (d : ℝ) * (η t) ^ ((3 : ℝ) / 2) * ceProxy data (W t) +
          α_a6 * (d : ℝ) * (η t) ^ 2 * ceProxy data (W t) := by
  obtain ⟨t₀M, t₀V, c₂M, c₂V, ht₀M, ht₀V, hc₂M, hc₂V, hinterm⟩ :=
    adam_intermediate_bound hk hB hη0 hLR2 hβ₁0 hβ₁₂ hβ₂0 hβ₂1 hω hAdam
  refine ⟨t₀M, t₀V, c₂M, c₂V, ht₀M, ht₀V, hc₂M, hc₂V, fun t ht ↦ ?_⟩; intro γ α_M α_V α_a4 α_a5 α_a6
  obtain ⟨ζ, hζ, htaylor⟩ := ceLoss_taylor_lagrange data (W t) (-(η t • adamDir M V t))
  rw [(adamTraj_update_eq_sub_smul hAdam t).trans (sub_eq_add_neg _ _), htaylor]
  have hfo := adam_descent_fo hn hk hη0 hβ₂0 hβ₂1 (mul_nonneg (assDataBound_pos hB).le
    (Real.sqrt_nonneg _)) (by omega) (hinterm t (by omega))
  have hso := adam_descent_so hn hk hsep hB hη_anti hη0 hβ₁0 hβ₁₂ hβ₂0 hβ₂1 hω hAdam t hζ
  dsimp only [γ, α_M, α_V, α_a4, α_a5, α_a6] at hfo ⊢
  exact (add_le_add (add_le_add le_rfl hfo) hso).trans_eq (by ring)

/-- Lemma `lem:adam_descent` (`main.tex:2007-2040`, repaired with `β₂` and `exp(2 B α η₀)`). -/
theorem adam_descent (hn : 0 < n) (hk : 2 ≤ k) (hsep : AssSep data) (hB : AssDataBound data B)
    (hη_anti : Antitone η) (hη0 : ∀ s, 0 ≤ η s) (hLR2 : AssLR2 η) (hβ₁0 : 0 ≤ β₁)
    (hβ₁₂ : β₁ ≤ β₂) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) (hω : AssAdamInit data (W 0) ω)
    (hAdam : AdamTraj (ceGrad data) β₁ β₂ η W M V) :
    ∃ (t₀M t₀V : ℕ) (c₂M c₂V : ℝ), 0 < t₀M ∧ 0 < t₀V ∧ 0 < c₂M ∧ 0 < c₂V ∧
      ∀ t ≥ max (max t₀M t₀V) (adamTA β₂),
        let γ := maxMargin data MatrixNormKind.signGDNorm; let α_M := B * (1 - β₁) * c₂M
        let α_V := B * Real.sqrt ((1 - β₂) * c₂V); let α_a1 := 4 / Real.sqrt (1 - β₂)
        let α_a2 := 12 * α_V / (γ * (1 - β₂))
        let α_a3 := 6 * α_M / (γ * Real.sqrt (1 - β₂)) +
          2 * adamAlpha β₁ β₂ ^ 2 * B ^ 2 * Real.exp (2 * B * adamAlpha β₁ β₂ * η 0) / γ
        ceLoss data (W (t + 1)) ≤ ceLoss data (W t) - η t * γ * (1 - α_a1 * β₂ ^ ((t : ℝ) / 2) -
          α_a2 * (d : ℝ) * Real.sqrt (η t) - α_a3 * (d : ℝ) * η t) * ceProxy data (W t) := by
  have hγ := (assSep_iff_maxMargin_pos data MatrixNormKind.signGDNorm hn hk).mp hsep
  obtain ⟨t₀M, t₀V, c₂M, c₂V, ht₀M, ht₀V, hc₂M, hc₂V, hrec⟩ :=
    adam_descent_recursion hn hk hsep hB hη_anti hη0 hLR2 hβ₁0 hβ₁₂ hβ₂0 hβ₂1 hω hAdam
  refine ⟨t₀M, t₀V, c₂M, c₂V, ht₀M, ht₀V, hc₂M, hc₂V, fun t ht ↦ ?_⟩; intro γ α_M α_V α_a1 α_a2 α_a3
  have hrec_t := hrec t ht; dsimp only [γ, α_M, α_V, α_a1, α_a2, α_a3] at hrec_t ⊢
  rw [← mul_sqrt_eq_rpow_three_halves (hη0 t)] at hrec_t; exact hrec_t.trans_eq (by
    field_simp [hγ.ne', (sub_pos.mpr hβ₂1).ne', (Real.sqrt_pos.mpr (sub_pos.mpr hβ₂1)).ne']; ring)

end CeDescent

end Papers.arxiv_2502_04664
