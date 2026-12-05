module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zi Li Lim, "Uniform nonlinear Szemer\'{e}di
   theorem for corners in finite fields", arXiv:2501.04887v1, https://arxiv.org/abs/2501.04887.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04887.FourierPET
public import Papers.arxiv_2501_04887.TwoTermEigen
public import Papers.arxiv_2501_04887.DimensionEstimates

import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Directional `U² → U¹` Degree Lowering and Uniform Corner Asymptotics

Formalizes the directional `U²(𝔽_p × 0) → U¹(𝔽_p × 0)` degree-lowering argument and
Theorem 5.4(2)–(3) (`\label{thm: degree}`) of Zi Li Lim (`arXiv:2501.04887v1`, lines 1259–1278
and 1314–1430), parameterized by the `O(p⁶)` point-count bound on the Roth variety and proved
unconditionally via `thm_dim`.

## Main declarations

- `dualF1`, `dualF1_def`, `dualF1_isOneBounded`, `expect_mul_dualF1`,
  `norm_cornerOp_sq_le_expect_norm_dualF1_sq`: the dual function `F₁` for the middle corner weight,
  duality with `cornerOp`, and the Cauchy–Schwarz lower bound.
- `u2Horiz_conj`, `u1Horiz_sq`: conjugation invariance of `u2Horiz` and fiber `L²` expansion of
  `u1Horiz`.
- `u2Horiz_to_u1Horiz_step`: non-vacuous horizontal `U²(𝔽_p × 0) → U¹(𝔽_p × 0)` degree-lowering
  dichotomy before imposing zero directional mean on `f₂`.
- `u1Horiz_dualF1_sq_eq_cornerOp`, `u1Horiz_dualF1_sq_le`: algebraic rewrite of
  `u1Horiz p (dualF1 P Q p f₀ f₂) ^ 2` as a `cornerOp` with middle weight `1`, and `O(p⁻¹/²)` decay
  when `f₂` has zero second-coordinate mean.
- `thm_degree_two_of_rothBound`, `thm_degree_three_of_rothBound`, `thm_degree_two`,
  `thm_degree_three`, `thm_degree`: Theorem 5.4(2) (`O(p⁻¹/⁶⁴⁰)`) and Theorem 5.4(3)
  (`O(p⁻¹/⁴⁰⁹⁶⁰)`).

## Source correspondence

Section 5 (`\label{sec: degree}`) of `arXiv:2501.04887v1`: Theorem 5.4(2)–(3)
(`\label{thm: degree}`, `main.tex` lines 1267–1278 and 1314–1430).
-/

public section

namespace Papers.arxiv_2501_04887

open Finset
open scoped BigOperators

/-! ### 1. Internal analytic and algebraic helpers -/

private lemma expect_prod_eq_complex {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℂ) :
    (𝔼 x : α × β, f x) = 𝔼 a : α, 𝔼 b : β, f (a, b) := by
  simp only [Finset.expect_univ, Fintype.sum_prod_type, Fintype.card_prod,
    NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring

private lemma expect_prod_eq_swap_complex {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℂ) :
    (𝔼 x : α × β, f x) = 𝔼 b : β, 𝔼 a : α, f (a, b) :=
  (expect_prod_eq_complex f).trans (Finset.expect_comm _ _ _)

private lemma norm_mul_le_one {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) : ‖z * w‖ ≤ 1 := by
  rw [norm_mul]; nlinarith [norm_nonneg z, norm_nonneg w]

private lemma norm_expect_le_expect_norm {α : Type*} [Fintype α] (f : α → ℂ) :
    ‖𝔼 x : α, f x‖ ≤ 𝔼 x : α, ‖f x‖ := by
  simp only [Finset.expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)

private lemma norm_expect_le_of_le {α : Type*} [Fintype α] [Nonempty α] (f : α → ℂ) {B : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ B) : ‖𝔼 x : α, f x‖ ≤ B :=
  (norm_expect_le_expect_norm f).trans (Finset.expect_le Finset.univ_nonempty fun x _ ↦ hf x)

private lemma expect_sq_le_expect_sq {α : Type*} [Fintype α] [Nonempty α] (g : α → ℝ) :
    (𝔼 x : α, g x) ^ 2 ≤ 𝔼 x : α, g x ^ 2 := by
  have hcs := Finset.expect_mul_sq_le_sq_mul_sq (Finset.univ : Finset α) (fun _ ↦ (1 : ℝ)) g
  simpa [Finset.expect_const Finset.univ_nonempty] using hcs

private lemma cornerOp_add_right (P Q : RatFunc ℚ) (p : ℕ) [Fact p.Prime]
    (f₀ f₁ g h : ZMod p × ZMod p → ℂ) :
    cornerOp P Q p f₀ f₁ (fun x ↦ g x + h x) =
      cornerOp P Q p f₀ f₁ g + cornerOp P Q p f₀ f₁ h := by
  simp only [cornerOp_def, mul_add, Finset.sum_add_distrib]

private lemma cornerOp_const_mul_right (P Q : RatFunc ℚ) (p : ℕ) [Fact p.Prime] (c : ℂ)
    (f₀ f₁ g : ZMod p × ZMod p → ℂ) :
    cornerOp P Q p f₀ f₁ (fun x ↦ c * g x) = c * cornerOp P Q p f₀ f₁ g := by
  rw [cornerOp_def, cornerOp_def, ← mul_assoc, mul_comm c, mul_assoc]
  congr 1
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma cornerOp_swap (P Q : RatFunc ℚ) (p : ℕ) [Fact p.Prime]
    (f₀ f₁ f₂ : ZMod p × ZMod p → ℂ) :
    cornerOp Q P p (fun x ↦ f₀ (x.2, x.1)) (fun x ↦ f₂ (x.2, x.1)) (fun x ↦ f₁ (x.2, x.1)) =
      cornerOp P Q p f₀ f₁ f₂ := by
  rw [cornerOp_def, cornerOp_def, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ ?_
  rw [show nonPoleFinset Q P p = nonPoleFinset P Q p by ext y; simp [and_comm]]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

private lemma cornerMainTerm_swap {p : ℕ} [NeZero p] (f₀ f₁ f₂ : ZMod p × ZMod p → ℂ) :
    cornerMainTerm (fun x ↦ f₀ (x.2, x.1)) (fun x ↦ f₂ (x.2, x.1)) (fun x ↦ f₁ (x.2, x.1)) =
      cornerMainTerm f₀ f₁ f₂ := by
  rw [cornerMainTerm_def, cornerMainTerm_def, Finset.expect_comm]
  exact Finset.expect_congr rfl fun _ _ ↦ Finset.expect_congr rfl fun _ _ ↦ by ring

/-! ### 2. Dual function `dualF1` and `u1Horiz` characterization -/

/-- Dual function `F₁(x₁, x₂) = p⁻¹ ∑_{y ∈ nonPoleFinset P Q p} f₀(x₁ - P(y), x₂)
f₂(x₁ - P(y), x₂ + Q(y))` isolating the middle corner weight `f₁`. -/
noncomputable def dualF1 (P Q : RatFunc ℚ) (p : ℕ) [Fact p.Prime]
    (f₀ f₂ : ZMod p × ZMod p → ℂ) (x : ZMod p × ZMod p) : ℂ :=
  (p : ℂ)⁻¹ * ∑ y ∈ nonPoleFinset P Q p,
    f₀ (x.1 - ratEval P p y, x.2) * f₂ (x.1 - ratEval P p y, x.2 + ratEval Q p y)

/-- Definitional expansion of `dualF1`. -/
theorem dualF1_def (P Q : RatFunc ℚ) (p : ℕ) [Fact p.Prime]
    (f₀ f₂ : ZMod p × ZMod p → ℂ) (x : ZMod p × ZMod p) :
    dualF1 P Q p f₀ f₂ x = (p : ℂ)⁻¹ * ∑ y ∈ nonPoleFinset P Q p,
      f₀ (x.1 - ratEval P p y, x.2) * f₂ (x.1 - ratEval P p y, x.2 + ratEval Q p y) := by rfl

/-- Pointwise `1`-boundedness of `dualF1` when `f₀` and `f₂` are `1`-bounded. -/
theorem dualF1_isOneBounded (P Q : RatFunc ℚ) (p : ℕ) [Fact p.Prime]
    {f₀ f₂ : ZMod p × ZMod p → ℂ} (hf₀ : IsOneBounded f₀) (hf₂ : IsOneBounded f₂) :
    IsOneBounded (dualF1 P Q p f₀ f₂) := by
  rw [isOneBounded_iff] at hf₀ hf₂ ⊢
  intro x
  rw [dualF1_def, norm_mul, norm_inv, Complex.norm_natCast]
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hsum : ‖∑ y ∈ nonPoleFinset P Q p,
        f₀ (x.1 - ratEval P p y, x.2) * f₂ (x.1 - ratEval P p y, x.2 + ratEval Q p y)‖ ≤
      (p : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have hcard : ((nonPoleFinset P Q p).card : ℝ) ≤ (p : ℝ) :=
      Nat.cast_le.mpr ((nonPoleFinset P Q p).card_le_univ.trans_eq (by simp))
    exact ((Finset.sum_le_sum fun y _ ↦ norm_mul_le_one (hf₀ _) (hf₂ _)).trans_eq
      (by simp)).trans hcard
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpR.le)).trans_eq (inv_mul_cancel₀ hpR.ne')

/-- Duality identity `𝔼 x, g(x) * dualF1 P Q p f₀ f₂(x) = cornerOp P Q p f₀ g f₂`. -/
theorem expect_mul_dualF1 (P Q : RatFunc ℚ) (p : ℕ) [Fact p.Prime]
    (f₀ g f₂ : ZMod p × ZMod p → ℂ) :
    (𝔼 x : ZMod p × ZMod p, g x * dualF1 P Q p f₀ f₂ x) = cornerOp P Q p f₀ g f₂ := by
  rw [expect_prod_eq_swap_complex, cornerOp_def, ← inv_pow]
  simp only [dualF1_def, Finset.expect_univ, Fintype.card_eq_nat_card, Nat.card_zmod,
    NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  refine (Fintype.sum_equiv (Equiv.addRight (ratEval P p y)) _ _ fun x₁ ↦ ?_).symm
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  ring

/-- Cauchy–Schwarz lower bound `‖cornerOp P Q p f₀ f₁ f₂‖² ≤ ‖cornerOp P Q p f₀ (conj F₁) f₂‖`
for `1`-bounded `f₁`. -/
theorem norm_cornerOp_sq_le_expect_norm_dualF1_sq (P Q : RatFunc ℚ) (p : ℕ) [Fact p.Prime]
    {f₀ f₁ f₂ : ZMod p × ZMod p → ℂ} (hf₁ : IsOneBounded f₁) :
    ‖cornerOp P Q p f₀ f₁ f₂‖ ^ 2 ≤
      ‖cornerOp P Q p f₀ (fun x ↦ starRingEnd ℂ (dualF1 P Q p f₀ f₂ x)) f₂‖ := by
  rw [isOneBounded_iff] at hf₁
  set F₁ := dualF1 P Q p f₀ f₂
  have h1 : ‖cornerOp P Q p f₀ f₁ f₂‖ ≤ 𝔼 x : ZMod p × ZMod p, ‖F₁ x‖ := by
    rw [← expect_mul_dualF1 P Q p f₀ f₁ f₂]
    refine (norm_expect_le_expect_norm _).trans (Finset.expect_le_expect fun x _ ↦ ?_)
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hf₁ x) (norm_nonneg _)).trans_eq (one_mul _)
  have hsq : ‖cornerOp P Q p f₀ f₁ f₂‖ ^ 2 ≤ 𝔼 x : ZMod p × ZMod p, ‖F₁ x‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (expect_sq_le_expect_sq _)
  have hdual : cornerOp P Q p f₀ (fun x ↦ starRingEnd ℂ (F₁ x)) f₂ =
      ((𝔼 x : ZMod p × ZMod p, ‖F₁ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← expect_mul_dualF1 P Q p f₀ (fun x ↦ starRingEnd ℂ (F₁ x)) f₂, Complex.ofReal_expect]
    exact Finset.expect_congr rfl fun x _ ↦ by rw [Complex.conj_mul', Complex.ofReal_pow]
  rw [hdual, Complex.norm_of_nonneg (Finset.expect_nonneg fun _ _ ↦ sq_nonneg _)]
  exact hsq

/-- Conjugation symmetry of the horizontal Gowers norm `u2Horiz`. -/
@[simp] theorem u2Horiz_conj (p : ℕ) [NeZero p] (F : ZMod p × ZMod p → ℂ) :
    u2Horiz p (fun x ↦ starRingEnd ℂ (F x)) = u2Horiz p F :=
  AddCommGroup.subgroupBoxNorm_conj _ F

/-- Fiber `L²` identity `u1Horiz p F ^ 2 = 𝔼 x₂, ‖𝔼 x₁, F (x₁, x₂)‖²`. -/
theorem u1Horiz_sq (p : ℕ) [NeZero p] (F : ZMod p × ZMod p → ℂ) :
    u1Horiz p F ^ 2 = 𝔼 x₂ : ZMod p, ‖𝔼 x₁ : ZMod p, F (x₁, x₂)‖ ^ 2 :=
  (AddCommGroup.subgroupBoxNorm_prod_top_bot_pow (d := 1) (le_refl 1) F).trans
    (Finset.expect_congr rfl fun _ _ ↦ by
      rw [AddCommGroup.gowersNorm_one_eq_norm_expect, pow_one])

/-! ### 3. Non-vacuous horizontal `U²(𝔽_p × 0) → U¹(𝔽_p × 0)` degree-lowering step -/

private lemma pet_dual_lower_bound (P Q : RatFunc ℚ) (p : ℕ) [Fact p.Prime]
    {C_dim : ℕ} (hC_dim : 0 < C_dim) (hDim : rothVarietyCard P Q p ≤ C_dim * p ^ 6)
    {f₀ f₁ f₂ : ZMod p × ZMod p → ℂ}
    (hf₀ : IsOneBounded f₀) (hf₁ : IsOneBounded f₁) (hf₂ : IsOneBounded f₂) :
    ‖cornerOp P Q p f₀ f₁ f₂‖ ^ 8 / (C_dim : ℝ) ^ (1 / 4 : ℝ) ≤
      u2Horiz p (dualF1 P Q p f₀ f₂) := by
  set F₁ := dualF1 P Q p f₀ f₂
  set δ := ‖cornerOp P Q p f₀ f₁ f₂‖
  have hF₁ : IsOneBounded F₁ := dualF1_isOneBounded P Q p hf₀ hf₂
  have hF₁c : IsOneBounded (fun x ↦ starRingEnd ℂ (F₁ x)) :=
    fun x ↦ by simpa using (isOneBounded_iff F₁).mp hF₁ x
  have hpet := (norm_cornerOp_sq_le_expect_norm_dualF1_sq P Q p hf₁ (f₀ := f₀) (f₂ := f₂)).trans
    (thm_PETdual P Q p hF₁c (f₀ := f₀) (f₂ := f₂))
  rw [u2Horiz_conj] at hpet
  have hl4_1 : L4Norm (fun x ↦ starRingEnd ℂ (F₁ x)) ^ (1 / 2 : ℝ) ≤ 1 :=
    (Real.rpow_le_rpow (L4Norm_nonneg _) (L4Norm_le_one hF₁c) (by norm_num)).trans_eq
      (Real.one_rpow _)
  have hprod_le_one :
      L2Norm f₀ * L4Norm f₂ * L4Norm (fun x ↦ starRingEnd ℂ (F₁ x)) ^ (1 / 2 : ℝ) ≤ 1 := by
    have h02 : L2Norm f₀ * L4Norm f₂ ≤ 1 :=
      (mul_le_mul (L2Norm_le_one hf₀) (L4Norm_le_one hf₂) (L4Norm_nonneg _) zero_le_one).trans_eq
        (one_mul 1)
    exact (mul_le_mul h02 hl4_1 (Real.rpow_nonneg (L4Norm_nonneg _) _) zero_le_one).trans_eq
      (one_mul 1)
  have hp6_pos : (0 : ℝ) < (p : ℝ) ^ 6 := pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) 6
  have hdiv_le : (rothVarietyCard P Q p : ℝ) / (p : ℝ) ^ 6 ≤ (C_dim : ℝ) := by
    rw [div_le_iff₀ hp6_pos]; exact_mod_cast hDim
  have hdim_rpow : ((rothVarietyCard P Q p : ℝ) / (p : ℝ) ^ 6) ^ (1 / 16 : ℝ) ≤
      (C_dim : ℝ) ^ (1 / 16 : ℝ) :=
    Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) hp6_pos.le) hdiv_le (by norm_num)
  have hδ2 : δ ^ 2 ≤ u2Horiz p F₁ ^ (1 / 4 : ℝ) * (C_dim : ℝ) ^ (1 / 16 : ℝ) := by
    refine hpet.trans ?_
    have hleft : L2Norm f₀ * L4Norm f₂ *
          L4Norm (fun x ↦ starRingEnd ℂ (F₁ x)) ^ (1 / 2 : ℝ) * u2Horiz p F₁ ^ (1 / 4 : ℝ) ≤
        u2Horiz p F₁ ^ (1 / 4 : ℝ) :=
      (mul_le_mul_of_nonneg_right hprod_le_one
        (Real.rpow_nonneg (u2Horiz_nonneg p F₁) _)).trans_eq (one_mul _)
    exact mul_le_mul hleft hdim_rpow
      (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) hp6_pos.le) _)
      (Real.rpow_nonneg (u2Horiz_nonneg p F₁) _)
  have hδ8 : δ ^ 8 ≤ u2Horiz p F₁ * (C_dim : ℝ) ^ (1 / 4 : ℝ) := by
    calc δ ^ 8 = (δ ^ 2) ^ 4 := by ring
      _ ≤ (u2Horiz p F₁ ^ (1 / 4 : ℝ) * (C_dim : ℝ) ^ (1 / 16 : ℝ)) ^ 4 :=
          pow_le_pow_left₀ (sq_nonneg δ) hδ2 4
      _ = (u2Horiz p F₁ ^ (1 / 4 : ℝ)) ^ 4 * ((C_dim : ℝ) ^ (1 / 16 : ℝ)) ^ 4 := by ring
      _ = u2Horiz p F₁ * (C_dim : ℝ) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast (u2Horiz p F₁ ^ _), ← Real.rpow_mul (u2Horiz_nonneg p F₁),
            ← Real.rpow_natCast ((C_dim : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg C_dim)]
          norm_num
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hC_dim) _)).mpr hδ8

private lemma popular_set_lower_bound {p : ℕ} [Fact p.Prime] {A : ZMod p → ℝ} {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hA1 : ∀ x₂, A x₂ ≤ 1) (havg : τ ≤ 𝔼 x₂ : ZMod p, A x₂) :
    let U : Set (ZMod p) := {x₂ : ZMod p | τ / 2 ≤ A x₂}
    τ ^ 2 / 4 ≤ 𝔼 x₂ : ZMod p, U.indicator (1 : ZMod p → ℝ) x₂ * A x₂ := by
  classical
  intro U
  have hpt₁ (x₂ : ZMod p) : A x₂ ≤ τ / 2 + U.indicator (1 : ZMod p → ℝ) x₂ := by
    by_cases hx : x₂ ∈ U
    · simp only [hx, Set.indicator_of_mem, Pi.one_apply]; linarith [hA1 x₂]
    · simp only [hx, not_false_eq_true, Set.indicator_of_notMem, add_zero]
      linarith [show ¬ τ / 2 ≤ A x₂ from hx]
  have hcard : τ / 2 ≤ 𝔼 x₂ : ZMod p, U.indicator (1 : ZMod p → ℝ) x₂ := by
    have hsum := havg.trans ((Finset.expect_le_expect fun x₂ _ ↦ hpt₁ x₂).trans_eq
      (by rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]))
    linarith
  have hpt₂ (x₂ : ZMod p) :
      U.indicator (1 : ZMod p → ℝ) x₂ * (τ / 2) ≤ U.indicator (1 : ZMod p → ℝ) x₂ * A x₂ := by
    by_cases hx : x₂ ∈ U
    · simp only [hx, Set.indicator_of_mem, Pi.one_apply, one_mul]; exact hx
    · simp [hx]
  calc τ ^ 2 / 4 = (τ / 2) * (τ / 2) := by ring
    _ ≤ (𝔼 x₂ : ZMod p, U.indicator (1 : ZMod p → ℝ) x₂) * (τ / 2) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 𝔼 x₂ : ZMod p, U.indicator (1 : ZMod p → ℝ) x₂ * (τ / 2) := by rw [Finset.expect_mul]
    _ ≤ 𝔼 x₂ : ZMod p, U.indicator (1 : ZMod p → ℝ) x₂ * A x₂ :=
        Finset.expect_le_expect fun x₂ _ ↦ hpt₂ x₂

private lemma mainTerm_branch_to_u1Horiz {p : ℕ} [Fact p.Prime]
    {f₀ f₂ F₁ χ : ZMod p × ZMod p → ℂ} {E U : Set (ZMod p)}
    {φ : ZMod p → ZMod p} {ψ : ZMod p → ℝ} {τ : ℝ}
    (hf₀ : IsOneBounded f₀) (hf₂ : IsOneBounded f₂) (hτ0 : 0 ≤ τ)
    (hχ_eq : ∀ x₁ x₂,
      χ (x₁, x₂) = E.indicator 1 x₂ * (ZMod.stdAddChar (φ x₂ * x₁) : ℂ) * expPhase (ψ x₂))
    (hU_mem : ∀ x₂ ∈ U, τ / 2 ≤ (𝔼 x₁ : ZMod p, F₁ (x₁, x₂) * χ (x₁, x₂)).re)
    (hmt : τ ^ 2 / 8 ≤ ‖cornerMainTerm f₀ (fun x ↦ χ x * U.indicator 1 x.2) f₂‖) :
    τ ^ 10 / 16384 ≤ u1Horiz p F₁ ^ 2 := by
  rw [isOneBounded_iff] at hf₀ hf₂
  let χ_U : ZMod p × ZMod p → ℂ := fun x ↦ χ x * U.indicator 1 x.2
  have hmt_le : ‖cornerMainTerm f₀ χ_U f₂‖ ≤ 𝔼 x₂ : ZMod p, ‖𝔼 a : ZMod p, χ_U (a, x₂)‖ := by
    rw [cornerMainTerm_def, Finset.expect_comm]
    refine (norm_expect_le_expect_norm _).trans (Finset.expect_le_expect fun x₂ _ ↦ ?_)
    refine norm_expect_le_of_le _ fun x₁ ↦ ?_
    rw [norm_mul, norm_mul]
    have hb : ‖𝔼 b : ZMod p, f₂ (x₁, b)‖ ≤ 1 := norm_expect_le_of_le _ fun b ↦ hf₂ (x₁, b)
    have h1 : ‖f₀ (x₁, x₂)‖ * ‖𝔼 a : ZMod p, χ_U (a, x₂)‖ ≤ ‖𝔼 a : ZMod p, χ_U (a, x₂)‖ :=
      (mul_le_mul_of_nonneg_right (hf₀ (x₁, x₂)) (norm_nonneg _)).trans_eq (one_mul _)
    exact (mul_le_mul h1 hb (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
  have hτ4 : τ ^ 4 / 64 ≤ 𝔼 x₂ : ZMod p, ‖𝔼 a : ZMod p, χ_U (a, x₂)‖ ^ 2 :=
    (show τ ^ 4 / 64 = (τ ^ 2 / 8) ^ 2 by ring) ▸
      (pow_le_pow_left₀ (by positivity) (hmt.trans hmt_le) 2).trans (expect_sq_le_expect_sq _)
  have hpt (x₂ : ZMod p) :
      ‖𝔼 a : ZMod p, χ_U (a, x₂)‖ ^ 2 * (τ / 2) ≤ ‖𝔼 x₁ : ZMod p, F₁ (x₁, x₂)‖ := by
    have hχU_avg : (𝔼 a : ZMod p, χ_U (a, x₂)) =
        if φ x₂ = 0 then (E ∩ U).indicator (1 : ZMod p → ℂ) x₂ * expPhase (ψ x₂) else 0 := by
      have hterm (a : ZMod p) : χ_U (a, x₂) = (E ∩ U).indicator (1 : ZMod p → ℂ) x₂ *
          (ZMod.stdAddChar (φ x₂ * a) : ℂ) * expPhase (ψ x₂) := by
        dsimp only [χ_U]; rw [hχ_eq a x₂]
        by_cases hxE : x₂ ∈ E <;> by_cases hxU : x₂ ∈ U <;> simp [hxE, hxU]
      simp_rw [hterm]; exact expect_firstCoordEigen_term (E ∩ U) φ ψ x₂
    rw [hχU_avg]
    by_cases hgood : x₂ ∈ E ∧ x₂ ∈ U ∧ φ x₂ = 0
    · rcases hgood with ⟨hxE, hxU, hφ0⟩
      have hind : (E ∩ U).indicator (1 : ZMod p → ℂ) x₂ = 1 :=
        Set.indicator_of_mem (⟨hxE, hxU⟩ : x₂ ∈ E ∩ U) _
      simp only [hφ0, ite_true, hind, one_mul, norm_expPhase, one_pow]
      have hrow_eq : (𝔼 x₁ : ZMod p, F₁ (x₁, x₂) * χ (x₁, x₂)) =
          (𝔼 x₁ : ZMod p, F₁ (x₁, x₂)) * expPhase (ψ x₂) := by
        rw [Finset.expect_mul]
        exact Finset.expect_congr rfl fun x₁ _ ↦ by
          simp [hχ_eq x₁ x₂, hxE, hφ0, AddChar.map_zero_eq_one]
      calc τ / 2 ≤ (𝔼 x₁ : ZMod p, F₁ (x₁, x₂) * χ (x₁, x₂)).re := hU_mem x₂ hxU
        _ ≤ ‖𝔼 x₁ : ZMod p, F₁ (x₁, x₂) * χ (x₁, x₂)‖ := Complex.re_le_norm _
        _ = ‖𝔼 x₁ : ZMod p, F₁ (x₁, x₂)‖ := by rw [hrow_eq, norm_mul, norm_expPhase, mul_one]
    · have hzero : (if φ x₂ = 0 then (E ∩ U).indicator (1 : ZMod p → ℂ) x₂ * expPhase (ψ x₂)
          else 0) = 0 := by
        by_cases hφ0 : φ x₂ = 0
        · have hnot : x₂ ∉ E ∩ U := fun ⟨hxE, hxU⟩ ↦ hgood ⟨hxE, hxU, hφ0⟩
          simp [hφ0, Set.indicator_of_notMem hnot]
        · simp [hφ0]
      rw [hzero, norm_zero, sq, zero_mul, zero_mul]; exact norm_nonneg _
  have hτ5 : τ ^ 5 / 128 ≤ 𝔼 x₂ : ZMod p, ‖𝔼 x₁ : ZMod p, F₁ (x₁, x₂)‖ := by
    calc τ ^ 5 / 128 = (τ ^ 4 / 64) * (τ / 2) := by ring
      _ ≤ (𝔼 x₂ : ZMod p, ‖𝔼 a : ZMod p, χ_U (a, x₂)‖ ^ 2) * (τ / 2) :=
          mul_le_mul_of_nonneg_right hτ4 (by positivity)
      _ = 𝔼 x₂ : ZMod p, ‖𝔼 a : ZMod p, χ_U (a, x₂)‖ ^ 2 * (τ / 2) := by rw [Finset.expect_mul]
      _ ≤ 𝔼 x₂ : ZMod p, ‖𝔼 x₁ : ZMod p, F₁ (x₁, x₂)‖ :=
          Finset.expect_le_expect fun x₂ _ ↦ hpt x₂
  rw [u1Horiz_sq]
  exact (show τ ^ 10 / 16384 = (τ ^ 5 / 128) ^ 2 by ring) ▸
    (pow_le_pow_left₀ (by positivity) hτ5 2).trans (expect_sq_le_expect_sq _)

/-- Horizontal `U²(𝔽_p × 0) → U¹(𝔽_p × 0)` degree-lowering dichotomy: before assuming `f₂` has
zero directional mean, any `O(p⁻ⁿ)` bound on `cornerOp P Q p f₀ χ' f₂ - cornerMainTerm f₀ χ' f₂`
across first-coordinate eigenfunctions `χ'` implies that either `‖cornerOp P Q p f₀ f₁ f₂‖ ^ 64`
is bounded by `8 C_dim² C_ind p⁻ⁿ`, or `u1Horiz p (dualF1 P Q p f₀ f₂) ^ 2` dominates
`‖cornerOp P Q p f₀ f₁ f₂‖ ^ 320`. -/
theorem u2Horiz_to_u1Horiz_step (P Q : RatFunc ℚ) (p : ℕ) [Fact p.Prime]
    {C_dim : ℕ} (hC_dim : 0 < C_dim) (hDim : rothVarietyCard P Q p ≤ C_dim * p ^ 6)
    {C_ind η : ℝ} {f₀ f₁ f₂ : ZMod p × ZMod p → ℂ}
    (hf₀ : IsOneBounded f₀) (hf₁ : IsOneBounded f₁) (hf₂ : IsOneBounded f₂)
    (hInd : ∀ χ' : ZMod p × ZMod p → ℂ, IsFirstCoordEigenfunction χ' →
      ‖cornerOp P Q p f₀ χ' f₂ - cornerMainTerm f₀ χ' f₂‖ ≤ C_ind * (p : ℝ) ^ (-η)) :
    ‖cornerOp P Q p f₀ f₁ f₂‖ ^ 64 ≤ 8 * (C_dim : ℝ) ^ 2 * C_ind * (p : ℝ) ^ (-η) ∨
      (16384 * (C_dim : ℝ) ^ 10)⁻¹ * ‖cornerOp P Q p f₀ f₁ f₂‖ ^ 320 ≤
        u1Horiz p (dualF1 P Q p f₀ f₂) ^ 2 := by
  classical
  set F₁ := dualF1 P Q p f₀ f₂
  set δ := ‖cornerOp P Q p f₀ f₁ f₂‖
  have hC_pos : (0 : ℝ) < (C_dim : ℝ) := Nat.cast_pos.mpr hC_dim
  have hF₁ : IsOneBounded F₁ := dualF1_isOneBounded P Q p hf₀ hf₂
  set δ₁ : ℝ := δ ^ 8 / (C_dim : ℝ) ^ (1 / 4 : ℝ)
  have hδ₁_nonneg : 0 ≤ δ₁ := div_nonneg (pow_nonneg (norm_nonneg _) 8) (by positivity)
  have hδ₁_le : δ₁ ≤ u2Horiz p F₁ := pet_dual_lower_bound P Q p hC_dim hDim hf₀ hf₁ hf₂
  obtain ⟨χ, hχ, hcorr, _, hrow⟩ := prop_inverse_first hF₁ hδ₁_nonneg hδ₁_le
  set τ : ℝ := δ₁ ^ 4
  have hτ_eq : τ = δ ^ 32 / (C_dim : ℝ) := by
    dsimp only [τ, δ₁]
    rw [div_pow, ← pow_mul, ← Real.rpow_natCast ((C_dim : ℝ) ^ _), ← Real.rpow_mul hC_pos.le]
    norm_num
  have hτ0 : 0 ≤ τ := pow_nonneg hδ₁_nonneg 4
  let A : ZMod p → ℝ := fun x₂ ↦ (𝔼 x₁ : ZMod p, F₁ (x₁, x₂) * χ (x₁, x₂)).re
  have hA_ofReal (x₂ : ZMod p) :
      ((A x₂ : ℝ) : ℂ) = 𝔼 x₁ : ZMod p, F₁ (x₁, x₂) * χ (x₁, x₂) :=
    Complex.ext rfl (hrow x₂).2.symm
  have hA1 (x₂ : ZMod p) : A x₂ ≤ 1 := by
    have hF₁b := (isOneBounded_iff F₁).mp hF₁
    have hχb := (isOneBounded_iff χ).mp hχ.isOneBounded
    exact (Complex.re_le_norm _).trans
      (norm_expect_le_of_le _ fun x₁ ↦ norm_mul_le_one (hF₁b _) (hχb _))
  have havg_A : τ ≤ 𝔼 x₂ : ZMod p, A x₂ := by
    have heq : (𝔼 x : ZMod p × ZMod p, F₁ x * χ x).re = 𝔼 x₂ : ZMod p, A x₂ := by
      rw [expect_prod_eq_swap_complex]; simp_rw [← hA_ofReal]
      rw [← Complex.ofReal_expect, Complex.ofReal_re]
    exact heq ▸ hcorr
  let U : Set (ZMod p) := {x₂ : ZMod p | τ / 2 ≤ A x₂}
  have hpop : τ ^ 2 / 4 ≤ 𝔼 x₂ : ZMod p, U.indicator (1 : ZMod p → ℝ) x₂ * A x₂ :=
    popular_set_lower_bound hτ0 hA1 havg_A
  let χ_U : ZMod p × ZMod p → ℂ := fun x ↦ χ x * U.indicator 1 x.2
  have hχ_U : IsFirstCoordEigenfunction χ_U := hχ.mul_indicator_snd U
  have hcorn_re :
      (𝔼 x₂ : ZMod p, U.indicator (1 : ZMod p → ℝ) x₂ * A x₂) ≤ ‖cornerOp P Q p f₀ χ_U f₂‖ := by
    have hce : cornerOp P Q p f₀ χ_U f₂ =
        ((𝔼 x₂ : ZMod p, U.indicator (1 : ZMod p → ℝ) x₂ * A x₂ : ℝ) : ℂ) := by
      rw [← expect_mul_dualF1 P Q p f₀ χ_U f₂, expect_prod_eq_swap_complex, Complex.ofReal_expect]
      refine Finset.expect_congr rfl fun x₂ _ ↦ ?_
      rw [Complex.ofReal_mul, hA_ofReal x₂, Finset.mul_expect]
      refine Finset.expect_congr rfl fun x₁ _ ↦ ?_
      have hind_cast : ((U.indicator (1 : ZMod p → ℝ) x₂ : ℝ) : ℂ) =
          U.indicator (1 : ZMod p → ℂ) x₂ := by by_cases hx : x₂ ∈ U <;> simp [hx]
      rw [hind_cast]; dsimp only [χ_U, F₁]; ring
    rw [hce, Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
  have htri : τ ^ 2 / 4 ≤ C_ind * (p : ℝ) ^ (-η) + ‖cornerMainTerm f₀ χ_U f₂‖ := by
    have hind_step := hInd χ_U hχ_U
    have hnorm := norm_le_norm_sub_add (cornerOp P Q p f₀ χ_U f₂) (cornerMainTerm f₀ χ_U f₂)
    linarith [hpop.trans hcorn_re]
  by_cases hbranch : τ ^ 2 / 8 ≤ C_ind * (p : ℝ) ^ (-η)
  · left
    rw [hτ_eq, div_pow, ← pow_mul, div_div] at hbranch
    have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < (C_dim : ℝ) ^ 2 * 8)).mp hbranch
    calc δ ^ 64 = δ ^ (32 * 2) := by ring
      _ ≤ C_ind * (p : ℝ) ^ (-η) * ((C_dim : ℝ) ^ 2 * 8) := hmul
      _ = 8 * (C_dim : ℝ) ^ 2 * C_ind * (p : ℝ) ^ (-η) := by ring
  · right
    have hmt : τ ^ 2 / 8 ≤ ‖cornerMainTerm f₀ χ_U f₂‖ := by linarith
    rcases (isFirstCoordEigenfunction_iff χ).mp hχ with ⟨E, φ, ψ, hχ_eq⟩
    have hu1 := mainTerm_branch_to_u1Horiz hf₀ hf₂ hτ0 hχ_eq (fun _ hx ↦ hx) hmt
    refine le_trans ?_ hu1
    rw [hτ_eq, div_pow, ← pow_mul]; ring_nf; exact le_rfl

/-! ### 4. `U¹(𝔽_p × 0)` square expansion, mean-zero decay, and Theorem 5.4(2)–(3) -/

/-- Algebraic rewrite of `u1Horiz p (dualF1 P Q p f₀ f₂) ^ 2` as a `cornerOp` with middle weight
`1`. -/
theorem u1Horiz_dualF1_sq_eq_cornerOp (P Q : RatFunc ℚ) (p : ℕ) [Fact p.Prime]
    (f₀ f₂ : ZMod p × ZMod p → ℂ) :
    ((u1Horiz p (dualF1 P Q p f₀ f₂) ^ 2 : ℝ) : ℂ) =
      cornerOp P Q p
        (fun x ↦ f₀ x * (𝔼 a : ZMod p, starRingEnd ℂ (dualF1 P Q p f₀ f₂ (a, x.2)))) 1 f₂ := by
  set F₁ := dualF1 P Q p f₀ f₂
  let G : ZMod p → ℂ := fun x₂ ↦ 𝔼 a : ZMod p, starRingEnd ℂ (F₁ (a, x₂))
  have h1 : ((u1Horiz p F₁ ^ 2 : ℝ) : ℂ) =
      𝔼 x : ZMod p × ZMod p, (fun x : ZMod p × ZMod p ↦ G x.2) x * F₁ x := by
    rw [u1Horiz_sq, Complex.ofReal_expect, expect_prod_eq_swap_complex]
    refine Finset.expect_congr rfl fun x₂ _ ↦ ?_
    rw [Complex.ofReal_pow, ← Complex.conj_mul', map_expect, Finset.mul_expect]
  rw [h1, expect_mul_dualF1, cornerOp_def, cornerOp_def]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by dsimp only [G, F₁]; simp [mul_assoc]

/-- When `Q` is non-constant and `f₂` has zero second-coordinate mean, `u1Horiz p (dualF1 ...) ^ 2`
decays as `O_{P, Q}(p⁻¹/²)`. -/
theorem u1Horiz_dualF1_sq_le (P : RatFunc ℚ) {Q : RatFunc ℚ}
    (hQ : ¬ ∃ c : ℚ, Q = RatFunc.C c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime] (f₀ f₂ : ZMod p × ZMod p → ℂ),
      IsOneBounded f₀ → IsOneBounded f₂ →
      (∀ x₁ : ZMod p, (𝔼 b : ZMod p, f₂ (x₁, b)) = 0) →
        u1Horiz p (dualF1 P Q p f₀ f₂) ^ 2 ≤ C * (p : ℝ) ^ (-(1 : ℝ) / 2) := by
  obtain ⟨C, hC0, hC⟩ := cornerOp_indep_fst_approx P hQ
  refine ⟨C, hC0, fun p _ f₀ f₂ hf₀ hf₂ hmean ↦ ?_⟩
  let g₀ : ZMod p × ZMod p → ℂ :=
    fun x ↦ f₀ x * (𝔼 a : ZMod p, starRingEnd ℂ (dualF1 P Q p f₀ f₂ (a, x.2)))
  have hF₁ : IsOneBounded (dualF1 P Q p f₀ f₂) := dualF1_isOneBounded P Q p hf₀ hf₂
  have hg₀ : IsOneBounded g₀ := by
    rw [isOneBounded_iff] at hf₀ hF₁ ⊢
    exact fun x ↦ norm_mul_le_one (hf₀ x)
      (norm_expect_le_of_le _ fun a ↦ by simpa using hF₁ (a, x.2))
  have h1_bdd : IsOneBounded (1 : ZMod p × ZMod p → ℂ) := by rw [isOneBounded_iff]; intro _; simp
  have hmain0 : cornerMainTerm g₀ 1 f₂ = 0 := by
    rw [cornerMainTerm_def]
    exact Finset.expect_eq_zero fun x₁ _ ↦ Finset.expect_eq_zero fun x₂ _ ↦ by simp [hmean x₁]
  have happr := hC p g₀ 1 f₂ hg₀ h1_bdd hf₂ (fun _ _ _ ↦ rfl)
  rwa [hmain0, sub_zero, ← u1Horiz_dualF1_sq_eq_cornerOp,
    Complex.norm_of_nonneg (sq_nonneg _)] at happr

private lemma cornerOp_meanZero_le (P : RatFunc ℚ) {Q : RatFunc ℚ}
    (hQ : ¬ ∃ c : ℚ, Q = RatFunc.C c) {C_dim : ℕ} (hC_dim : 0 < C_dim)
    {C_ind η : ℝ} (hC_ind : 0 ≤ C_ind) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime],
      rothVarietyCard P Q p ≤ C_dim * p ^ 6 →
      ∀ (f₀ f₁ f₂ : ZMod p × ZMod p → ℂ),
        IsOneBounded f₀ → IsOneBounded f₁ → IsOneBounded f₂ →
        (∀ x₁ : ZMod p, (𝔼 b : ZMod p, f₂ (x₁, b)) = 0) →
        (∀ χ' : ZMod p × ZMod p → ℂ, IsFirstCoordEigenfunction χ' →
          ‖cornerOp P Q p f₀ χ' f₂ - cornerMainTerm f₀ χ' f₂‖ ≤ C_ind * (p : ℝ) ^ (-η)) →
        ‖cornerOp P Q p f₀ f₁ f₂‖ ≤
          C * (p : ℝ) ^ (-min (η / 64) ((1 : ℝ) / 640)) := by
  obtain ⟨C_u1, hC_u1, hu1_le⟩ := u1Horiz_dualF1_sq_le P hQ
  let K₁ : ℝ := 8 * (C_dim : ℝ) ^ 2 * C_ind
  let K₂ : ℝ := 16384 * (C_dim : ℝ) ^ 10 * C_u1
  have hK₁ : 0 ≤ K₁ := by positivity
  have hK₂ : 0 ≤ K₂ := by positivity
  refine ⟨max (K₁ ^ ((64 : ℝ)⁻¹)) (K₂ ^ ((320 : ℝ)⁻¹)), by positivity,
    fun p _ hDim f₀ f₁ f₂ hf₀ hf₁ hf₂ hmean hInd ↦ ?_⟩
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr (Fact.out : p.Prime).pos
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := by positivity
  set δ := ‖cornerOp P Q p f₀ f₁ f₂‖
  rcases u2Horiz_to_u1Horiz_step P Q p hC_dim hDim hf₀ hf₁ hf₂ hInd with hb1 | hb2
  · have hroot : δ ≤ K₁ ^ ((64 : ℝ)⁻¹) * (p : ℝ) ^ (-η / 64) := by
      have hr := Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) 64) hb1
        (by positivity : (0 : ℝ) ≤ ((64 : ℕ) : ℝ)⁻¹)
      rw [Real.pow_rpow_inv_natCast (norm_nonneg _) (by decide),
        Real.mul_rpow hK₁ (Real.rpow_nonneg hp0 _), ← Real.rpow_mul hp0, ← div_eq_mul_inv] at hr
      exact hr
    exact hroot.trans (mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith [min_le_left (η / 64) ((1 : ℝ) / 640)]))
      (Real.rpow_nonneg hp0 _) (by positivity))
  · have h320 : δ ^ 320 ≤ K₂ * (p : ℝ) ^ (-(1 : ℝ) / 2) := by
      have hpos : (0 : ℝ) < 16384 * (C_dim : ℝ) ^ 10 := by
        have : (0 : ℝ) < (C_dim : ℝ) := Nat.cast_pos.mpr hC_dim; positivity
      have hmul := mul_le_mul_of_nonneg_left (hb2.trans (hu1_le p f₀ f₂ hf₀ hf₂ hmean)) hpos.le
      rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, ← mul_assoc] at hmul
      exact hmul
    have hroot : δ ≤ K₂ ^ ((320 : ℝ)⁻¹) * (p : ℝ) ^ (-(1 : ℝ) / 640) := by
      have hr := Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) 320) h320
        (by positivity : (0 : ℝ) ≤ ((320 : ℕ) : ℝ)⁻¹)
      rw [Real.pow_rpow_inv_natCast (norm_nonneg _) (by decide),
        Real.mul_rpow hK₂ (Real.rpow_nonneg hp0 _), ← Real.rpow_mul hp0] at hr
      convert hr using 2; norm_num
    exact hroot.trans (mul_le_mul (le_max_right _ _)
      (Real.rpow_le_rpow_of_exponent_le hp1
        (by linarith [min_le_right (η / 64) ((1 : ℝ) / 640)]))
      (Real.rpow_nonneg hp0 _) (by positivity))

/-- One-eigenfunction corner asymptotic with saving `O_{P, Q}(p⁻¹/⁶⁴⁰)`, parameterized by the
`O(p⁶)` point-count bound on the Roth variety. -/
theorem thm_degree_two_of_rothBound {P Q : RatFunc ℚ}
    (hPQ : LinearIndependent ℚ ![P, Q, (1 : RatFunc ℚ)])
    {C_dim : ℕ} (hC_dim : 0 < C_dim)
    (hDim : ∀ (p : ℕ) [Fact p.Prime], rothVarietyCard P Q p ≤ C_dim * p ^ 6) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime] (f₀ f₁ f₂ : ZMod p × ZMod p → ℂ),
      IsOneBounded f₀ → IsOneBounded f₁ → IsOneBounded f₂ →
      IsSecondCoordEigenfunction f₂ →
        ‖cornerOp P Q p f₀ f₁ f₂ - cornerMainTerm f₀ f₁ f₂‖ ≤
          C * (p : ℝ) ^ (-(1 : ℝ) / 640) := by
  have hP : ¬ ∃ c : ℚ, P = RatFunc.C c := not_exists_C_of_linearIndependent hPQ
  have hQ : ¬ ∃ c : ℚ, Q = RatFunc.C c := not_exists_C_snd_of_linearIndependent hPQ
  obtain ⟨C₁, hC₁, hDeg₁⟩ := thm_degree_one hPQ
  obtain ⟨C_snd, hC_snd, hSnd⟩ := cornerOp_indep_snd_approx Q hP
  obtain ⟨C_step, hC_step, hStep⟩ :=
    cornerOp_meanZero_le P hQ hC_dim (C_ind := C₁) (η := (1 : ℝ) / 2) hC₁
  refine ⟨C_step + C_snd, by positivity, fun p _ f₀ f₁ f₂ hf₀ hf₁ hf₂ hEigen₂ ↦ ?_⟩
  let f₂_avg : ZMod p × ZMod p → ℂ := fun x ↦ 𝔼 b : ZMod p, f₂ (x.1, b)
  let f₂' : ZMod p × ZMod p → ℂ := fun x ↦ f₂ x - 𝔼 b : ZMod p, f₂ (x.1, b)
  have hf₂_split : f₂ = fun x ↦ f₂' x + f₂_avg x := by ext x; dsimp only [f₂', f₂_avg]; ring
  have hop_split : cornerOp P Q p f₀ f₁ f₂ =
      cornerOp P Q p f₀ f₁ f₂' + cornerOp P Q p f₀ f₁ f₂_avg := by
    conv_lhs => rw [hf₂_split]; exact cornerOp_add_right P Q p f₀ f₁ f₂' f₂_avg
  have hmain_avg : cornerMainTerm f₀ f₁ f₂_avg = cornerMainTerm f₀ f₁ f₂ := by
    rw [cornerMainTerm_def, cornerMainTerm_def]
    exact Finset.expect_congr rfl fun _ _ ↦ Finset.expect_congr rfl fun _ _ ↦ by
      dsimp only [f₂_avg]; rw [Finset.expect_const Finset.univ_nonempty]
  have hf₂_avg_bdd : IsOneBounded f₂_avg :=
    fun x ↦ norm_expect_le_of_le _ fun b ↦ (isOneBounded_iff f₂).mp hf₂ (x.1, b)
  have hEigen₂' : IsSecondCoordEigenfunction f₂' := hEigen₂.sub_expect_snd
  have hf₂'_bdd : IsOneBounded f₂' := hEigen₂.isOneBounded_sub_expect_snd
  have hbound₁ : ‖cornerOp P Q p f₀ f₁ f₂'‖ ≤ C_step * (p : ℝ) ^ (-(1 : ℝ) / 640) := by
    have h := hStep p (hDim p) f₀ f₁ f₂' hf₀ hf₁ hf₂'_bdd (expect_snd_sub_expect_snd f₂)
      fun χ' hχ' ↦ by
        rw [← neg_div]
        exact hDeg₁ p f₀ χ' f₂' hf₀ hχ'.isOneBounded hf₂'_bdd hχ' hEigen₂'
    have hexp : -min (((1 : ℝ) / 2) / 64) ((1 : ℝ) / 640) = -(1 : ℝ) / 640 := by norm_num
    rwa [hexp] at h
  have hbound₂ : ‖cornerOp P Q p f₀ f₁ f₂_avg - cornerMainTerm f₀ f₁ f₂‖ ≤
      C_snd * (p : ℝ) ^ (-(1 : ℝ) / 640) := by
    rw [← hmain_avg]
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr (Fact.out : p.Prime).pos
    exact (hSnd p f₀ f₁ f₂_avg hf₀ hf₁ hf₂_avg_bdd fun _ _ _ ↦ rfl).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)) hC_snd)
  rw [hop_split, add_sub_assoc]
  exact (norm_add_le _ _).trans ((add_le_add hbound₁ hbound₂).trans_eq (by ring))

/-- General uniform corner asymptotic for arbitrary `1`-bounded functions `f₀, f₁, f₂` with saving
`O_{P, Q}(p⁻¹/⁴⁰⁹⁶⁰)`, parameterized by the `O(p⁶)` point-count bound on the Roth variety. -/
theorem thm_degree_three_of_rothBound {P Q : RatFunc ℚ}
    (hPQ : LinearIndependent ℚ ![P, Q, (1 : RatFunc ℚ)])
    {C_dim : ℕ} (hC_dim : 0 < C_dim)
    (hDim : ∀ (p : ℕ) [Fact p.Prime], rothVarietyCard P Q p ≤ C_dim * p ^ 6) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime] (f₀ f₁ f₂ : ZMod p × ZMod p → ℂ),
      IsOneBounded f₀ → IsOneBounded f₁ → IsOneBounded f₂ →
        ‖cornerOp P Q p f₀ f₁ f₂ - cornerMainTerm f₀ f₁ f₂‖ ≤
          C * (p : ℝ) ^ (-(1 : ℝ) / 40960) := by
  have hP : ¬ ∃ c : ℚ, P = RatFunc.C c := not_exists_C_of_linearIndependent hPQ
  have hQ : ¬ ∃ c : ℚ, Q = RatFunc.C c := not_exists_C_snd_of_linearIndependent hPQ
  obtain ⟨C₂, hC₂, hDeg₂⟩ := thm_degree_two_of_rothBound hPQ hC_dim hDim
  obtain ⟨C_snd, hC_snd, hSnd⟩ := cornerOp_indep_snd_approx P hQ
  obtain ⟨C_step, hC_step, hStep⟩ :=
    cornerOp_meanZero_le Q hP hC_dim (C_ind := C₂) (η := (1 : ℝ) / 640) hC₂
  refine ⟨2 * C_step + C_snd, by positivity, fun p _ f₀ f₁ f₂ hf₀ hf₁ hf₂ ↦ ?_⟩
  let g₀ : ZMod p × ZMod p → ℂ := fun x ↦ f₀ (x.2, x.1)
  let g₁ : ZMod p × ZMod p → ℂ := fun x ↦ f₂ (x.2, x.1)
  let g₂ : ZMod p × ZMod p → ℂ := fun x ↦ f₁ (x.2, x.1)
  have hg₀ : IsOneBounded g₀ := fun x ↦ (isOneBounded_iff f₀).mp hf₀ (x.2, x.1)
  have hg₁ : IsOneBounded g₁ := fun x ↦ (isOneBounded_iff f₂).mp hf₂ (x.2, x.1)
  have hg₂ : IsOneBounded g₂ := fun x ↦ (isOneBounded_iff f₁).mp hf₁ (x.2, x.1)
  let g₂_avg : ZMod p × ZMod p → ℂ := fun x ↦ 𝔼 b : ZMod p, g₂ (x.1, b)
  let g₂' : ZMod p × ZMod p → ℂ := fun x ↦ (2 : ℂ)⁻¹ * (g₂ x - 𝔼 b : ZMod p, g₂ (x.1, b))
  have hg₂_split : g₂ = fun x ↦ (2 : ℂ) * g₂' x + g₂_avg x := by
    ext x; dsimp only [g₂', g₂_avg]; ring
  have hop_split : cornerOp Q P p g₀ g₁ g₂ =
      (2 : ℂ) * cornerOp Q P p g₀ g₁ g₂' + cornerOp Q P p g₀ g₁ g₂_avg := by
    conv_lhs => rw [hg₂_split]; rw [cornerOp_add_right, cornerOp_const_mul_right]
  have hmain_avg : cornerMainTerm g₀ g₁ g₂_avg = cornerMainTerm g₀ g₁ g₂ := by
    rw [cornerMainTerm_def, cornerMainTerm_def]
    exact Finset.expect_congr rfl fun _ _ ↦ Finset.expect_congr rfl fun _ _ ↦ by
      dsimp only [g₂_avg]; rw [Finset.expect_const Finset.univ_nonempty]
  have hg₂_avg_bdd : IsOneBounded g₂_avg :=
    fun x ↦ norm_expect_le_of_le _ fun b ↦ (isOneBounded_iff g₂).mp hg₂ (x.1, b)
  have hg₂'_bdd : IsOneBounded g₂' := by
    rw [isOneBounded_iff] at hg₂ ⊢; intro x; dsimp only [g₂']
    rw [norm_mul, norm_inv, Complex.norm_ofNat]
    have hsub : ‖g₂ x - 𝔼 b : ZMod p, g₂ (x.1, b)‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith [hg₂ x, norm_expect_le_of_le _ fun b ↦ hg₂ (x.1, b)])
    linarith
  have hg₂'_mean (x₁ : ZMod p) : (𝔼 b : ZMod p, g₂' (x₁, b)) = 0 := by
    dsimp only [g₂']; rw [← Finset.mul_expect, expect_snd_sub_expect_snd, mul_zero]
  have hDim_QP : rothVarietyCard Q P p ≤ C_dim * p ^ 6 := by
    rw [rothVarietyCard_swap]; exact hDim p
  have hbound₁ : ‖(2 : ℂ) * cornerOp Q P p g₀ g₁ g₂'‖ ≤
      2 * C_step * (p : ℝ) ^ (-(1 : ℝ) / 40960) := by
    have h := hStep p hDim_QP g₀ g₁ g₂' hg₀ hg₁ hg₂'_bdd hg₂'_mean fun χ' hχ' ↦ by
      rw [cornerOp_swap P Q p f₀ (fun x ↦ g₂' (x.2, x.1)) (fun x ↦ χ' (x.2, x.1)),
        cornerMainTerm_swap f₀ (fun x ↦ g₂' (x.2, x.1)) (fun x ↦ χ' (x.2, x.1)), ← neg_div]
      have hg₂'_sw : IsOneBounded (fun x : ZMod p × ZMod p ↦ g₂' (x.2, x.1)) :=
        fun x ↦ (isOneBounded_iff g₂').mp hg₂'_bdd (x.2, x.1)
      have hχ'_sw_eig : IsSecondCoordEigenfunction (fun x ↦ χ' (x.2, x.1)) :=
        (isSecondCoordEigenfunction_swap_iff χ').mpr hχ'
      exact hDeg₂ p f₀ (fun x ↦ g₂' (x.2, x.1)) (fun x ↦ χ' (x.2, x.1))
        hf₀ hg₂'_sw hχ'_sw_eig.isOneBounded hχ'_sw_eig
    have hexp : -min (((1 : ℝ) / 640) / 64) ((1 : ℝ) / 640) = -(1 : ℝ) / 40960 := by norm_num
    rw [hexp] at h
    rw [norm_mul, Complex.norm_ofNat, mul_assoc]
    exact mul_le_mul_of_nonneg_left h zero_le_two
  have hbound₂ : ‖cornerOp Q P p g₀ g₁ g₂_avg - cornerMainTerm g₀ g₁ g₂‖ ≤
      C_snd * (p : ℝ) ^ (-(1 : ℝ) / 40960) := by
    rw [← hmain_avg]
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr (Fact.out : p.Prime).pos
    exact (hSnd p g₀ g₁ g₂_avg hg₀ hg₁ hg₂_avg_bdd fun _ _ _ ↦ rfl).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)) hC_snd)
  rw [← cornerOp_swap P Q p f₀ f₁ f₂, ← cornerMainTerm_swap f₀ f₁ f₂, hop_split, add_sub_assoc]
  exact (norm_add_le _ _).trans ((add_le_add hbound₁ hbound₂).trans_eq (by ring))

/-- Unconditional one-eigenfunction corner asymptotic with saving `O_{P, Q}(p⁻¹/⁶⁴⁰)`. -/
theorem thm_degree_two {P Q : RatFunc ℚ}
    (hPQ : LinearIndependent ℚ ![P, Q, (1 : RatFunc ℚ)]) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime] (f₀ f₁ f₂ : ZMod p × ZMod p → ℂ),
      IsOneBounded f₀ → IsOneBounded f₁ → IsOneBounded f₂ →
      IsSecondCoordEigenfunction f₂ →
        ‖cornerOp P Q p f₀ f₁ f₂ - cornerMainTerm f₀ f₁ f₂‖ ≤
          C * (p : ℝ) ^ (-(1 : ℝ) / 640) := by
  obtain ⟨C_dim, hC_dim, hDim⟩ := thm_dim hPQ
  exact thm_degree_two_of_rothBound hPQ hC_dim hDim

/-- Unconditional uniform corner asymptotic for arbitrary `1`-bounded functions `f₀, f₁, f₂`
with saving `O_{P, Q}(p⁻¹/⁴⁰⁹⁶⁰)`. -/
theorem thm_degree_three {P Q : RatFunc ℚ}
    (hPQ : LinearIndependent ℚ ![P, Q, (1 : RatFunc ℚ)]) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime] (f₀ f₁ f₂ : ZMod p × ZMod p → ℂ),
      IsOneBounded f₀ → IsOneBounded f₁ → IsOneBounded f₂ →
        ‖cornerOp P Q p f₀ f₁ f₂ - cornerMainTerm f₀ f₁ f₂‖ ≤
          C * (p : ℝ) ^ (-(1 : ℝ) / 40960) := by
  obtain ⟨C_dim, hC_dim, hDim⟩ := thm_dim hPQ
  exact thm_degree_three_of_rothBound hPQ hC_dim hDim

/-- Combined degree-lowering asymptotic packaging the two-eigenfunction, one-eigenfunction, and
general `1`-bounded corner bounds. -/
theorem thm_degree {P Q : RatFunc ℚ}
    (hPQ : LinearIndependent ℚ ![P, Q, (1 : RatFunc ℚ)]) :
    (∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (p : ℕ) [Fact p.Prime] (f₀ f₁ f₂ : ZMod p × ZMod p → ℂ),
      IsOneBounded f₀ → IsOneBounded f₁ → IsOneBounded f₂ →
      IsFirstCoordEigenfunction f₁ → IsSecondCoordEigenfunction f₂ →
        ‖cornerOp P Q p f₀ f₁ f₂ - cornerMainTerm f₀ f₁ f₂‖ ≤ C₁ * (p : ℝ) ^ (-(1 : ℝ) / 2)) ∧
    (∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ (p : ℕ) [Fact p.Prime] (f₀ f₁ f₂ : ZMod p × ZMod p → ℂ),
      IsOneBounded f₀ → IsOneBounded f₁ → IsOneBounded f₂ →
      IsSecondCoordEigenfunction f₂ →
        ‖cornerOp P Q p f₀ f₁ f₂ - cornerMainTerm f₀ f₁ f₂‖ ≤
          C₂ * (p : ℝ) ^ (-(1 : ℝ) / 640)) ∧
    (∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ (p : ℕ) [Fact p.Prime] (f₀ f₁ f₂ : ZMod p × ZMod p → ℂ),
      IsOneBounded f₀ → IsOneBounded f₁ → IsOneBounded f₂ →
        ‖cornerOp P Q p f₀ f₁ f₂ - cornerMainTerm f₀ f₁ f₂‖ ≤
          C₃ * (p : ℝ) ^ (-(1 : ℝ) / 40960)) :=
  ⟨thm_degree_one hPQ, thm_degree_two hPQ, thm_degree_three hPQ⟩

end Papers.arxiv_2501_04887
