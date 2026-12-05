module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Weber, John Paul Strachan, Christian
   Ebenbauer, "A Poisson Jump-driven SDE Approach to Distributed Gradient Descent with Sparse
   Communication", arXiv:2511.06379 (v1), https://arxiv.org/abs/2511.06379v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticDifferentialEquation.PoissonJumpLyapunov
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Probability.StochasticDifferentialEquation.PoissonJumpIncrements
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Compiled Counterexample for Erratum 4 (`lemma:gpues-ms-lyapunov-like-theorem`)

Provides the standalone compiling counterexample `erratum4_lyapunov_ultimate_bound_counterexample`
for Weber, Strachan, and Ebenbauer (`arXiv:2511.06379v1`,
`lemma.gpues-ms-lyapunov-like-theorem.tex:15`), proved under the standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`): on `EuclideanSpace ℝ (Fin 2)` with
$V(x) = x_0^2 + 10000 x_1^2$ ($c_1 = 1$, $c_2 = 10000$, $c_3 = 1$, $\gamma' = 2010100$), all
Lyapunov hypotheses hold jointly while the mean square at $t = 71$ from $x_0 = 0$ exceeds
$\gamma' / c_3 = 2010100$, establishing the need for the repaired ultimate bound
$\gamma = c_2 \gamma' / (c_1 c_3)$ documented in `Papers/arxiv_2511_06379/README.md`
(`## Formalization Notes`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace Papers.arxiv_2511_06379

private lemma norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma integrable_sq_sub_of_memLp {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] {f : Ω → E} (hf : MemLp f 2 P) (c : E) :
    Integrable (fun ω ↦ ‖f ω - c‖ ^ 2) P :=
  (memLp_two_iff_integrable_sq_norm (hf.aestronglyMeasurable.sub
    aestronglyMeasurable_const)).mp (hf.sub (memLp_const _))

private lemma const_mul_prob_le_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Set Ω} {f : Ω → ℝ} (hint : Integrable f P)
    (hnonneg : ∀ ω, 0 ≤ f ω) (c : ℝ) (hle : ∀ᵐ ω ∂P.restrict A, c ≤ f ω) :
    c * P.real A ≤ ∫ ω, f ω ∂P := by
  have h1 := setIntegral_mono_ae_restrict (integrableOn_const (by simp)) hint.integrableOn hle
  rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
  exact h1.trans (setIntegral_le_integral hint (ae_of_all P hnonneg))

/-! ### Erratum 4: Missing `c₂ / c₁` Factor in Ultimate Bound `γ` -/

section Erratum4

private def e4Bump (s : ℝ) : ℝ := max 0 (min 1 s)
private lemma e4Bump_Icc (s : ℝ) : 0 ≤ e4Bump s ∧ e4Bump s ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
private lemma e4Bump_eq_zero {s : ℝ} (hs : s ≤ 0) : e4Bump s = 0 := by
  simp [e4Bump, (min_le_right 1 s).trans hs]
private lemma abs_e4Bump_sub_le (a b : ℝ) : |e4Bump a - e4Bump b| ≤ |a - b| := by
  have h1 : |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |min 1 a - min 1 b| := by
    rw [max_comm 0, max_comm 0]; exact abs_max_sub_max_le_abs _ _ 0
  refine h1.trans ?_; rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb <;>
    simp only [min_eq_left, min_eq_right, ha, hb] <;> rw [abs_le] <;>
    constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
private lemma e4_mul_Icc {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    0 ≤ a * b ∧ a * b ≤ 1 :=
  ⟨mul_nonneg ha.1 hb.1, (mul_le_mul_of_nonneg_right ha.2 hb.1).trans (by linarith [hb.2])⟩
private lemma e4_mul_sub_le {a₁ b₁ : ℝ} (a₂ b₂ : ℝ) (ha : 0 ≤ a₁ ∧ a₁ ≤ 1)
    (hb : 0 ≤ b₂ ∧ b₂ ≤ 1) : |a₁ * a₂ - b₁ * b₂| ≤ |a₁ - b₁| + |a₂ - b₂| := by
  have h1 : |a₁ * a₂ - b₁ * b₂| ≤ a₁ * |a₂ - b₂| + |a₁ - b₁| * b₂ := by
    rw [show a₁ * a₂ - b₁ * b₂ = a₁ * (a₂ - b₂) + (a₁ - b₁) * b₂ by ring]
    simpa [abs_mul, abs_of_nonneg ha.1, abs_of_nonneg hb.1] using
      abs_add_le (a₁ * (a₂ - b₂)) ((a₁ - b₁) * b₂)
  nlinarith [ha.1, ha.2, hb.1, hb.2, abs_nonneg (a₂ - b₂), abs_nonneg (a₁ - b₁)]
private def e4Theta (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  e4Bump (x 0 + 1) * e4Bump (1 - x 0) * e4Bump (10 * (x 1 - 100)) * e4Bump (200 - x 1)
private lemma e4Theta_Icc (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ e4Theta x ∧ e4Theta x ≤ 1 :=
  e4_mul_Icc (e4_mul_Icc (e4_mul_Icc (e4Bump_Icc _) (e4Bump_Icc _)) (e4Bump_Icc _)) (e4Bump_Icc _)
private lemma e4Theta_lip (x y : EuclideanSpace ℝ (Fin 2)) :
    |e4Theta x - e4Theta y| ≤ 22 * ‖x - y‖ := by
  have bd (r a b : ℝ) (k : Fin 2) (h : a - b = r * (x k - y k)) :
      |e4Bump a - e4Bump b| ≤ |r| * ‖x - y‖ := (abs_e4Bump_sub_le _ _).trans <| by
    have hk : |x k - y k| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) k
    rw [h, abs_mul]; exact mul_le_mul_of_nonneg_left hk (abs_nonneg r)
  have h12 := (e4_mul_sub_le (a₁ := e4Bump (x 0 + 1)) (b₁ := e4Bump (y 0 + 1)) (e4Bump (1 - x 0))
    (e4Bump (1 - y 0)) (e4Bump_Icc _) (e4Bump_Icc _)).trans
    (add_le_add (bd 1 _ _ 0 (by ring)) (bd (-1) _ _ 0 (by ring)))
  have h123 := (e4_mul_sub_le (e4Bump (10 * (x 1 - 100))) (e4Bump (10 * (y 1 - 100)))
    (e4_mul_Icc (e4Bump_Icc _) (e4Bump_Icc _)) (e4Bump_Icc _)).trans
    (add_le_add h12 (bd 10 _ _ 1 (by ring)))
  have h1234 := (e4_mul_sub_le (e4Bump (200 - x 1)) (e4Bump (200 - y 1)) (e4_mul_Icc
    (e4_mul_Icc (e4Bump_Icc _) (e4Bump_Icc _)) (e4Bump_Icc _)) (e4Bump_Icc _)).trans
    (add_le_add h123 (bd (-1) _ _ 1 (by ring)))
  dsimp [e4Theta]; norm_num at h1234; linarith [norm_nonneg (x - y)]
private def e4Drift (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-x 0 / 2, -x 1 / 100 + 2]
private def e4JumpVec (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![100 * x 1 - x 0, -x 1]
private def e4Jump (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  e4Theta x • e4JumpVec x
private def e4Lyap (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (x 0) ^ 2 + 10000 * (x 1) ^ 2
private abbrev e4f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun _ y ↦ e4Drift y
private abbrev e4g : Unit → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun _ _ y ↦ e4Jump y
private lemma e4Drift_lip (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖e4Drift x - e4Drift y‖ ≤ (1 : ℝ≥0) * ‖x - y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [e4Drift, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs, NNReal.coe_one]
  nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
private lemma e4Drift_cont : Continuous e4Drift :=
  (LipschitzWith.of_dist_le_mul fun x y ↦ by rw [dist_eq_norm]; exact e4Drift_lip x y).continuous
private lemma e4f_cont : Continuous (Function.uncurry e4f) := e4Drift_cont.comp continuous_snd
private lemma e4f_trans (a b c : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    timeDepODEFlow e4f b (timeDepODEFlow e4f a y b) c = timeDepODEFlow e4f a y c :=
  timeDepODEFlow_trans e4f_cont (fun _ ↦ e4Drift_lip) (B := ‖e4Drift 0‖₊) (fun _ ↦ le_rfl) a b c y

private lemma e4Jump_lip (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖e4Jump x - e4Jump y‖ ≤ (1000000 : ℝ≥0) * ‖x - y‖ := by
  have hv_lip (u w : EuclideanSpace ℝ (Fin 2)) : ‖e4JumpVec u - e4JumpVec w‖ ≤ 150 * ‖u - w‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [e4JumpVec, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg ((u 0 - w 0) + 100 * (u 1 - w 1)), sq_nonneg (u 0 - w 0),
      sq_nonneg (u 1 - w 1)]
  have hv_bd {z : EuclideanSpace ℝ (Fin 2)} (hz : e4Theta z ≠ 0) : ‖e4JumpVec z‖ ≤ 20003 := by
    have hp (s : ℝ) (hs : e4Bump s ≠ 0) : 0 < s := lt_of_not_ge fun h ↦ hs (e4Bump_eq_zero h)
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [e4JumpVec, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs,
      sq_abs]
    nlinarith [hp (z 0 + 1) fun h ↦ hz (by simp [e4Theta, h]), hp (1 - z 0) fun h ↦ hz
      (by simp [e4Theta, h]), hp (10 * (z 1 - 100)) fun h ↦ hz (by simp [e4Theta, h]),
      hp (200 - z 1) fun h ↦ hz (by simp [e4Theta, h])]
  have hone (u w : EuclideanSpace ℝ (Fin 2)) (hw : e4Theta w ≠ 0) :
      ‖e4Jump u - e4Jump w‖ ≤ (1000000 : ℝ≥0) * ‖u - w‖ := by
    rw [show e4Jump u - e4Jump w = e4Theta u • (e4JumpVec u - e4JumpVec w) +
      (e4Theta u - e4Theta w) • e4JumpVec w by dsimp [e4Jump]; rw [smul_sub, sub_smul]; abel]
    have htu : |e4Theta u| ≤ 1 := (abs_of_nonneg (e4Theta_Icc u).1).symm ▸ (e4Theta_Icc u).2
    have h1 : ‖e4Theta u • (e4JumpVec u - e4JumpVec w) + (e4Theta u - e4Theta w) • e4JumpVec w‖ ≤
        |e4Theta u| * ‖e4JumpVec u - e4JumpVec w‖ + |e4Theta u - e4Theta w| * ‖e4JumpVec w‖ := by
      simpa [norm_smul, Real.norm_eq_abs] using norm_add_le
        (e4Theta u • (e4JumpVec u - e4JumpVec w)) ((e4Theta u - e4Theta w) • e4JumpVec w)
    rw [NNReal.coe_ofNat]; linarith [mul_le_mul htu (hv_lip u w) (norm_nonneg _) zero_le_one,
      mul_le_mul (e4Theta_lip u w) (hv_bd hw) (norm_nonneg _) (by positivity),
      norm_nonneg (u - w)]
  by_cases hy : e4Theta y ≠ 0; · exact hone x y hy
  by_cases hx : e4Theta x ≠ 0; · rw [norm_sub_rev (e4Jump x), norm_sub_rev x]; exact hone y x hx
  push Not at hx hy; simp [e4Jump, hx, hy]

private lemma e4ODE_formula (τ₀ : ℝ) (y₀ : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    timeDepODEFlow e4f τ₀ y₀ u = WithLp.toLp 2
      ![y₀ 0 * Real.exp (-(u - τ₀) / 2), 200 + (y₀ 1 - 200) * Real.exp (-(u - τ₀) / 100)] := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun v ↦ (y₀ 0 * Real.exp (-(v - τ₀) / 2)) • e₀ +
    (200 + (y₀ 1 - 200) * Real.exp (-(v - τ₀) / 100)) • e₁
  have hinit : γ τ₀ = y₀ := by ext i; fin_cases i <;> simp [γ, e₀, e₁]
  have hderiv (v : ℝ) : HasDerivAt γ (e4Drift (γ v)) v := by
    have hl (c : ℝ) : HasDerivAt (fun x : ℝ ↦ -(x - τ₀) / c) (-1 / c) v := by
      simpa using (((hasDerivAt_id v).sub_const τ₀).neg).div_const c
    refine ((((hl 2).exp.const_mul (y₀ 0)).smul_const e₀).add
      ((((hl 100).exp.const_mul (y₀ 1 - 200)).const_add 200).smul_const e₁)).congr_deriv ?_
    ext i; fin_cases i <;> simp [γ, e₀, e₁, e4Drift] <;> ring
  refine (congrFun (timeDepODEFlow_unique e4f_cont (fun _ ↦ e4Drift_lip)
    (B := ‖e4Drift 0‖₊) (fun _ ↦ le_rfl) hinit hderiv).symm u).trans ?_
  ext i; fin_cases i <;> simp [γ, e₀, e₁]

private lemma e4ODE_0_coords (u : ℝ) : timeDepODEFlow e4f 0 0 u 0 = 0 ∧
    timeDepODEFlow e4f 0 0 u 1 = 200 - 200 * (Real.exp (u / 100))⁻¹ := by
  rw [e4ODE_formula]; simp [show -u / 100 = -(u / 100) by ring, Real.exp_neg]; ring

private lemma e4_exp_bounds : Real.exp (69 / 100 : ℝ) < 2 ∧
    (201 / 100 : ℝ) ≤ Real.exp (70 / 100 : ℝ) ∧ Real.exp (1 : ℝ) < 49 / 18 + 1 / 1000 := by
  have hb1 := Real.exp_bound' (x := (69 / 100 : ℝ)) (by norm_num) (by norm_num) (n := 5)
    (by norm_num)
  have hb2 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 70 / 100) 5
  have hb3 := Real.exp_bound' (x := (1 : ℝ)) (by norm_num) (by norm_num) (n := 3) (by norm_num)
  simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial] at hb1 hb2 hb3
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma e4_pre69_eq_ode (N : ℝ≥0 → (Unit × ℕ → ℝ≥0) → ℕ) {ω : (Unit × ℕ) → ℝ≥0}
    (hpath : IsSimpleDisjointCounting (fun (_ : Unit) s ↦ N s ω)) :
    multiPoissonJumpSDEFlow e4f e4g (fun _ : Unit ↦ N) 0 0 69 ω = timeDepODEFlow e4f 0 0 69 := by
  let M : ℝ≥0 → ℕ := fun s ↦ ∑ _ : Unit, N s ω; let m : ℕ := M 69 - M 0
  let τ : ℕ → ℝ≥0 := jumpTimeSeq M 0 69; have h069 : (0 : ℝ≥0) ≤ 69 := zero_le
  have hrec : ∀ j ≤ m, multiPoissonJumpSDEFlow e4f e4g (fun _ ↦ N) 0 0 (τ j) ω =
      timeDepODEFlow e4f 0 0 (τ j : ℝ) := by
    intro j hj; induction j with
    | zero => dsimp only [τ]; rw [jumpTimeSeq_zero M h069, NNReal.coe_zero,
        multiPoissonJumpSDEFlow_self, timeDepODEFlow_self]
    | succ j ih =>
      obtain ⟨⟨k, hk_jump, _⟩, hk_all⟩ := multiPoissonJumpSDEFlow_jump_reset e4f e4g
        (fun _ ↦ N) hpath h069 0 (by omega : j < m)
      let xMinus := timeDepODEFlow e4f (τ j : ℝ)
        (multiPoissonJumpSDEFlow e4f e4g (fun _ ↦ N) 0 0 (τ j) ω) (τ (j + 1) : ℝ)
      have hxMinus_eq : xMinus = timeDepODEFlow e4f 0 0 (τ (j + 1) : ℝ) := by
        dsimp [xMinus]; rw [ih (Nat.le_of_succ_le hj)]; exact e4f_trans _ _ _ _
      have hx1_lt : xMinus 1 < 100 := by
        rw [hxMinus_eq, (e4ODE_0_coords (τ (j + 1) : ℝ)).2]
        have hτ : (τ (j + 1) : ℝ) ≤ 69 := NNReal.coe_le_coe.mpr (jumpTimeSeq_mem_Icc M h069 _).2
        have hlt := (Real.exp_le_exp.mpr (by linarith :
          (τ (j + 1) : ℝ) / 100 ≤ 69 / 100)).trans_lt e4_exp_bounds.1
        linarith [(inv_lt_inv₀ (by norm_num) (Real.exp_pos _)).mpr hlt]
      rw [(hk_all k hk_jump).1]; change xMinus + e4Jump xMinus = _
      rw [show e4Jump xMinus = 0 by simp [e4Jump, e4Theta,
        e4Bump_eq_zero (by linarith : 10 * (xMinus 1 - 100) ≤ 0)], add_zero, hxMinus_eq]
  have hτm_le : τ m ≤ 69 := (jumpTimeSeq_mem_Icc M h069 m).2
  rw [multiPoissonJumpSDEFlow_eq_timeDepODEFlow_of_mem_Ico e4f e4g (fun _ ↦ N) hpath h069 0 le_rfl
    hτm_le le_rfl fun hlt ↦ absurd hlt (by omega), hrec m le_rfl]; exact e4f_trans _ _ _ _

private lemma e4Lyap_props :
    ContDiff ℝ 1 e4Lyap ∧
      (∃ KD : ℝ≥0, ∀ x : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ e4Lyap x‖ ≤ KD * (1 + ‖x‖)) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), 1 * ‖x - 0‖ ^ 2 ≤ e4Lyap x) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), e4Lyap x ≤ 10000 * ‖x - 0‖ ^ 2) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        poissonJumpGenerator e4Drift e4Jump 1 e4Lyap x ≤ -1 * ‖x - 0‖ ^ 2 + 2010100) := by
  let p0 := EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ)
  let p1 := EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)
  have hfderiv (x : EuclideanSpace ℝ (Fin 2)) :
      HasFDerivAt e4Lyap ((2 * x 0) • p0 + (20000 * x 1) • p1) x :=
    ((p0.hasFDerivAt.pow 2).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp [p0])).add
      (((p1.hasFDerivAt.pow 2).const_mul 10000).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp [p1]; ring))
  have hV_grad (x : EuclideanSpace ℝ (Fin 2)) :
      ‖fderiv ℝ e4Lyap x‖ ≤ (30000 : ℝ≥0) * (1 + ‖x‖) := by
    rw [(hfderiv x).fderiv]
    have hp (k : Fin 2) : ‖EuclideanSpace.proj k (𝕜 := ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v k
    have hx0 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin 2)
    have hx1 : |x 1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (1 : Fin 2)
    have hn1 :=
      (norm_smul (2 * x 0) p0).le.trans (mul_le_mul_of_nonneg_left (hp 0) (norm_nonneg _))
    have hn2 :=
      (norm_smul (20000 * x 1) p1).le.trans (mul_le_mul_of_nonneg_left (hp 1) (norm_nonneg _))
    simp only [Real.norm_eq_abs, mul_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by norm_num : (0 : ℝ) < 20000)] at hn1 hn2
    have htri := (norm_add_le ((2 * x 0) • p0) ((20000 * x 1) • p1)).trans (add_le_add hn1 hn2)
    rw [NNReal.coe_ofNat]; linarith [norm_nonneg x]
  refine ⟨((p0.contDiff.pow 2).add (contDiff_const.mul (p1.contDiff.pow 2))).of_le le_top,
    ⟨30000, hV_grad⟩,
    fun x ↦ by rw [sub_zero, norm_sq_fin2, one_mul]; dsimp [e4Lyap]; nlinarith [sq_nonneg (x 1)],
    fun x ↦ by rw [sub_zero, norm_sq_fin2]; dsimp [e4Lyap]; nlinarith [sq_nonneg (x 0)],
    fun x ↦ ?_⟩
  rw [poissonJumpGenerator_def, (hfderiv x).fderiv, sub_zero, norm_sq_fin2, NNReal.coe_one,
    one_mul]
  have hdrv : ((2 * x 0) • p0 + (20000 * x 1) • p1) (e4Drift x) =
      -(x 0) ^ 2 - 200 * (x 1) ^ 2 + 40000 * x 1 := by
    change (2 * x 0) * e4Drift x 0 + (20000 * x 1) * e4Drift x 1 = _; simp [e4Drift]; ring
  have hjmp : e4Lyap (x + e4Jump x) ≤ e4Lyap x := by
    have hx0 : (x + e4Jump x) 0 = (1 - e4Theta x) * x 0 + e4Theta x * (100 * x 1) := by
      change x 0 + (e4Jump x) 0 = _; simp [e4Jump, e4JumpVec]; ring
    have hx1 : (x + e4Jump x) 1 = (1 - e4Theta x) * x 1 := by
      change x 1 + (e4Jump x) 1 = _; simp [e4Jump, e4JumpVec]; ring
    have ht0 := (e4Theta_Icc x).1
    have ht1 : 0 ≤ 1 - e4Theta x := sub_nonneg.mpr (e4Theta_Icc x).2
    change (x + e4Jump x) 0 ^ 2 + 10000 * (x + e4Jump x) 1 ^ 2 ≤ (x 0) ^ 2 + 10000 * (x 1) ^ 2
    rw [hx0, hx1]; have hid : (x 0) ^ 2 + 10000 * (x 1) ^ 2 - (((1 - e4Theta x) * x 0 +
          e4Theta x * (100 * x 1)) ^ 2 + 10000 * ((1 - e4Theta x) * x 1) ^ 2) =
        e4Theta x * (x 0) ^ 2 + e4Theta x * (1 - e4Theta x) * (x 0 - 100 * x 1) ^ 2 +
          10000 * (e4Theta x * (1 - e4Theta x) * (x 1) ^ 2) := by ring
    nlinarith [mul_nonneg ht0 (sq_nonneg (x 0)), mul_nonneg (mul_nonneg ht0 ht1)
      (sq_nonneg (x 0 - 100 * x 1)), mul_nonneg (mul_nonneg ht0 ht1) (sq_nonneg (x 1))]
  nlinarith [sq_nonneg (199 * x 1 - 20000)]

private lemma e4_path_lower_bound (N : ℝ≥0 → ((Unit × ℕ) → ℝ≥0) → ℕ) {ω : (Unit × ℕ) → ℝ≥0}
    (hpath : IsSimpleDisjointCounting (fun (_ : Unit) s ↦ N s ω))
    (hω₁ : N 70 ω - N 69 ω = 0) (hω₂ : N 71 ω - N 70 ω = 1) :
    (10010 : ℝ) ^ 2 * Real.exp (-1) ≤ ‖poissonJumpSDEFlow e4Drift e4Jump N 0 0 71 ω - 0‖ ^ 2 := by
  have hm_N : Monotone (fun s ↦ N s ω) := ((isSimpleDisjointCounting_iff _).mp hpath).2.1 ()
  have hN69_70 : N 70 ω = N 69 ω := by
    have h1 : N 69 ω ≤ N 70 ω := hm_N (by norm_num : (69 : ℝ≥0) ≤ 70); omega
  have hN70_71 : N 71 ω = N 70 ω + 1 := by
    have h1 : N 70 ω ≤ N 71 ω := hm_N (by norm_num : (70 : ℝ≥0) ≤ 71); omega
  have h70 :
      multiPoissonJumpSDEFlow e4f e4g (fun _ ↦ N) 0 0 70 ω = timeDepODEFlow e4f 0 0 70 := by
    rw [← multiPoissonJumpSDEFlow_trans e4f_cont (fun _ ↦ e4Drift_lip) (Bf := ‖e4Drift 0‖₊)
      (fun _ ↦ le_rfl) e4g (fun _ ↦ N) hpath (zero_le : (0 : ℝ≥0) ≤ 69)
      (by norm_num : (69 : ℝ≥0) ≤ 70) 0, multiPoissonJumpSDEFlow_eq_of_count_eq e4f e4g
      (fun _ ↦ N) (by norm_num : (69 : ℝ≥0) ≤ 70) _ (by simp [hN69_70]),
      e4_pre69_eq_ode N hpath]
    exact e4f_trans _ _ _ _
  obtain ⟨τ, hτ_gt, hτ_le, h71_eq⟩ := multiPoissonJumpSDEFlow_eq_single_jump e4f e4g (fun _ ↦ N)
    hpath (by norm_num : (70 : ℝ≥0) ≤ 71) (multiPoissonJumpSDEFlow e4f e4g (fun _ ↦ N) 0 0 70 ω)
    () (by simp [hN70_71]) hN70_71
  have h71_trans := multiPoissonJumpSDEFlow_trans e4f_cont (fun _ ↦ e4Drift_lip)
    (Bf := ‖e4Drift 0‖₊) (fun _ ↦ le_rfl) e4g (fun _ ↦ N) hpath
    (zero_le : (0 : ℝ≥0) ≤ 70) (by norm_num : (70 : ℝ≥0) ≤ 71) 0
  let xMinus :=
    timeDepODEFlow e4f 70 (multiPoissonJumpSDEFlow e4f e4g (fun _ ↦ N) 0 0 70 ω) (τ : ℝ)
  have hxMinus_eq : xMinus = timeDepODEFlow e4f 0 0 (τ : ℝ) := by
    dsimp [xMinus]; rw [h70]; exact e4f_trans _ _ _ _
  have hx0 : xMinus 0 = 0 := hxMinus_eq ▸ (e4ODE_0_coords (τ : ℝ)).1
  have hτ_r : (70 : ℝ) < τ ∧ (τ : ℝ) ≤ 71 :=
    ⟨NNReal.coe_lt_coe.mpr hτ_gt, NNReal.coe_le_coe.mpr hτ_le⟩
  have hx1_eq : xMinus 1 = 200 - 200 * (Real.exp ((τ : ℝ) / 100))⁻¹ :=
    hxMinus_eq ▸ (e4ODE_0_coords (τ : ℝ)).2
  have hx1_ge : (1001 / 10 : ℝ) ≤ xMinus 1 := by
    have hge := e4_exp_bounds.2.1.trans
      (Real.exp_le_exp.mpr (by linarith : (70 : ℝ) / 100 ≤ (τ : ℝ) / 100))
    rw [hx1_eq]
    linarith [inv_le_of_inv_le₀ (by norm_num : (0 : ℝ) < 100 / 201) (by simpa using hge)]
  have hx1_le : xMinus 1 ≤ 199 := by
    have hlt := (Real.exp_le_exp.mpr (by linarith : (τ : ℝ) / 100 ≤ 1)).trans_lt
      (by linarith [e4_exp_bounds.2.2] : Real.exp 1 < 3)
    rw [hx1_eq]; linarith [(inv_lt_inv₀ (by norm_num) (Real.exp_pos _)).mpr hlt]
  have htheta_1 : e4Theta xMinus = 1 := by
    have hbo {s : ℝ} (hs : 1 ≤ s) : e4Bump s = 1 := by simp [e4Bump, hs]
    rw [e4Theta, hx0, show (0 : ℝ) + 1 = 1 by ring, show (1 : ℝ) - 0 = 1 by ring, hbo le_rfl,
      hbo (by linarith : (1 : ℝ) ≤ 10 * (xMinus 1 - 100)),
      hbo (by linarith : (1 : ℝ) ≤ 200 - xMinus 1)]; ring
  have hpost0 : (10010 : ℝ) ≤ (xMinus + e4Jump xMinus) 0 := by
    simp only [PiLp.add_apply, e4Jump, htheta_1, one_smul, e4JumpVec, Matrix.cons_val_zero]
    linarith
  have hflow_0 :
      (10010 : ℝ) * Real.exp (-1 / 2) ≤ (poissonJumpSDEFlow e4Drift e4Jump N 0 0 71 ω) 0 := by
    rw [poissonJumpSDEFlow_def, ← h71_trans, h71_eq]
    change (10010 : ℝ) * Real.exp (-1 / 2) ≤
      (timeDepODEFlow e4f (τ : ℝ) (xMinus + e4Jump xMinus) 71) 0
    rw [e4ODE_formula]; simp only [Matrix.cons_val_zero]
    exact mul_le_mul hpost0 (Real.exp_le_exp.mpr (by linarith))
      (Real.exp_pos _).le ((by norm_num : (0 : ℝ) ≤ 10010).trans hpost0)
  rw [sub_zero, norm_sq_fin2]
  have hsq := (sq_le_sq₀ (by positivity) (le_trans (by positivity) hflow_0)).mpr hflow_0
  have hexp_eq : ((10010 : ℝ) * Real.exp (-1 / 2)) ^ 2 = (10010 : ℝ) ^ 2 * Real.exp (-1) := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; norm_num
  nlinarith [sq_nonneg ((poissonJumpSDEFlow e4Drift e4Jump N 0 0 71 ω) 1)]

/-- **Erratum 4 (`lemma.gpues-ms-lyapunov-like-theorem.tex:15`)**: on `EuclideanSpace ℝ (Fin 2)`
with `V(x) = x₀² + 10000 x₁²` (`c₁ = 1, c₂ = 10000`), `c₃ = 1, γ' = 2010100`, all hypotheses
hold jointly yet at `t₀ = 0, x₀ = 0, t = 71` the mean square exceeds `γ' / c₃ = 2010100`. -/
theorem erratum4_lyapunov_ultimate_bound_counterexample :
    let E := EuclideanSpace ℝ (Fin 2)
    let bump01 : ℝ → ℝ := fun s ↦ max 0 (min 1 s)
    let f : E → E := fun x ↦ WithLp.toLp 2 ![-x 0 / 2, -x 1 / 100 + 2]
    let g : E → E := fun x ↦
      (bump01 (x 0 + 1) * bump01 (1 - x 0) * bump01 (10 * (x 1 - 100)) *
        bump01 (200 - x 1)) • WithLp.toLp 2 ![100 * x 1 - x 0, -x 1]
    let V : E → ℝ := fun x ↦ (x 0) ^ 2 + 10000 * (x 1) ^ 2
    let rFun : Unit → ℝ≥0 := fun _ ↦ 1
    let P := piUnitExpSeqLaw Unit
    let N := piPoissonCountingProcess rFun ()
    (Continuous f ∧ (∃ Lf : ℝ≥0, ∀ x y : E, ‖f x - f y‖ ≤ Lf * ‖x - y‖) ∧ Continuous g ∧
      (∃ Lg : ℝ≥0, ∀ x y : E, ‖g x - g y‖ ≤ Lg * ‖x - y‖) ∧
      IsFilteredPoissonProcess (piPoissonFiltration rFun) P N 1 ∧ ContDiff ℝ 1 V ∧
      (∃ KD : ℝ≥0, ∀ x : E, ‖fderiv ℝ V x‖ ≤ KD * (1 + ‖x‖)) ∧
      (∀ x : E, 1 * ‖x - 0‖ ^ 2 ≤ V x) ∧ (∀ x : E, V x ≤ 10000 * ‖x - 0‖ ^ 2) ∧
      (∀ x : E, poissonJumpGenerator f g 1 V x ≤ -1 * ‖x - 0‖ ^ 2 + 2010100)) ∧
      ∀ α β : ℝ, 0 < α → 0 < β →
        α * ‖(0 : E) - 0‖ ^ 2 * Real.exp (-β * ((71 : ℝ≥0) : ℝ)) + 2010100 / 1 <
          ∫ ω, ‖poissonJumpSDEFlow f g N 0 0 71 ω - 0‖ ^ 2 ∂P := by
  intro E bump01 f g V rFun P N; dsimp only [E]
  rw [show f = e4Drift from rfl, show g = e4Jump from rfl, show V = e4Lyap from rfl]
  have hg_cont : Continuous e4Jump := (LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm]; exact e4Jump_lip x y).continuous
  have hN_ind := isFilteredIndepPoisson_piPoissonCountingProcess rFun
  have hN : IsFilteredPoissonProcess (piPoissonFiltration rFun) P N 1 := hN_ind.coord ()
  obtain ⟨hV, hV_grad, hV_low, hV_upp, hGen⟩ := e4Lyap_props
  refine ⟨⟨e4Drift_cont, ⟨1, e4Drift_lip⟩, hg_cont, ⟨1000000, e4Jump_lip⟩, hN, hV,
    hV_grad, hV_low, hV_upp, hGen⟩, ?_⟩
  let A₁ : Set ((Unit × ℕ) → ℝ≥0) := {ω | N 70 ω - N 69 ω = 0}
  let A₂ : Set ((Unit × ℕ) → ℝ≥0) := {ω | N 71 ω - N 70 ω = 1}
  have hA₁_meas : MeasurableSet[(piPoissonFiltration rFun) 70] A₁ :=
    ((hN.adapted 70).sub ((hN.adapted 69).mono ((piPoissonFiltration rFun).mono
      (by norm_num : (69 : ℝ≥0) ≤ 70)) le_rfl)) (measurableSet_singleton 0)
  have hA₂_meas : MeasurableSet[MeasurableSpace.comap
      (fun ω (_ : Unit) ↦ N 71 ω - N 70 ω) inferInstance] A₂ :=
    ⟨{v : Unit → ℕ | v () = 1}, MeasurableSet.of_discrete, rfl⟩
  have hA₂_mΩ : MeasurableSet A₂ := (((hN.adapted 71).mono ((piPoissonFiltration rFun).le 71)
    le_rfl).sub ((hN.adapted 70).mono ((piPoissonFiltration rFun).le 70) le_rfl))
    (measurableSet_singleton 1)
  have hA₁_mΩ : MeasurableSet A₁ := (piPoissonFiltration rFun).le 70 _ hA₁_meas
  have hP_A₁ : P.real A₁ = Real.exp (-1) := by
    rw [show A₁ = {ω | ∑ _ : Unit, (N 70 ω - N 69 ω) = 0} by ext ω; simp [A₁],
      measureReal_sum_sub_eq_zero hN_ind (by norm_num : (69 : ℝ≥0) ≤ 70)]; simp [rFun]; norm_num
  have hP_A₂ : P.real A₂ = Real.exp (-1) := by
    rw [show A₂ = {ω | ∑ _ : Unit, (N 71 ω - N 70 ω) = 1} by ext ω; simp [A₂],
      measureReal_sum_sub_eq_one hN_ind (by norm_num : (70 : ℝ≥0) ≤ 71)]; simp [rFun]; norm_num
  have hP_inter : P.real (A₁ ∩ A₂) = Real.exp (-2) := by
    let U : ((Unit × ℕ) → ℝ≥0) → ℝ := A₁.indicator (fun _ ↦ (1 : ℝ))
    have hind := setIntegral_of_isFilteredIndepPoisson_incr (U := U) hN_ind
      (by norm_num : (70 : ℝ≥0) ≤ 71) (measurable_const.indicator hA₁_meas) hA₂_meas
    rw [← integral_indicator hA₂_mΩ, show A₂.indicator U = (A₁ ∩ A₂).indicator (fun _ ↦ (1 : ℝ))
        by ext ω; by_cases h1 : ω ∈ A₁ <;> by_cases h2 : ω ∈ A₂ <;> simp [U, h1, h2],
      integral_indicator (hA₁_mΩ.inter hA₂_mΩ), integral_indicator hA₁_mΩ, setIntegral_const,
      setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one, hP_A₁, hP_A₂,
      ← Real.exp_add] at hind
    simpa [show (-1 : ℝ) + -1 = -2 by norm_num] using hind
  have hint : Integrable (fun ω ↦ ‖poissonJumpSDEFlow e4Drift e4Jump N 0 0 71 ω - 0‖ ^ 2) P :=
    integrable_sq_sub_of_memLp (memLp_two_poissonJumpSDEFlow e4Drift_cont e4Drift_lip hg_cont
      e4Jump_lip hN 0 0 71) _
  have hfull := const_mul_prob_le_integral hint (fun _ ↦ sq_nonneg _)
    ((10010 : ℝ) ^ 2 * Real.exp (-1)) (by
      filter_upwards [ae_restrict_of_ae (ae_isSimpleDisjointCounting hN_ind),
        ae_restrict_mem (hA₁_mΩ.inter hA₂_mΩ)] with ω hpath ⟨hω₁, hω₂⟩
      exact e4_path_lower_bound N hpath hω₁ hω₂)
  have hexp3 : (1 / 21 : ℝ) < Real.exp (-3) := by
    have hpow := pow_lt_pow_left₀ e4_exp_bounds.2.2 (Real.exp_pos _).le (by norm_num : 3 ≠ 0)
    rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; rw [Real.exp_neg, one_div]
    exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos _)).mpr (by linarith)
  have hcomb : (2010100 : ℝ) < (10010 : ℝ) ^ 2 * Real.exp (-1) * P.real (A₁ ∩ A₂) := by
    rw [hP_inter, mul_assoc, ← Real.exp_add]; norm_num at *; nlinarith
  intro α β _ _; simpa using hcomb.trans_le hfull

end Erratum4

end Papers.arxiv_2511_06379
