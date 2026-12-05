module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meggie Marschner, Mathias Staudigl,
   "Tikhonov regularized exterior penalty methods for hierarchical variational inequalities",
   arXiv:2508.20872, https://arxiv.org/abs/2508.20872. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20872.Applications

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Numerical Experiment Instantiation (Section 5) and Errata Counterexamples

Formalization of the Section 5 (`Numerical Experiments`) two-player zero-sum game instantiation and
compiling Lean counterexamples for `README.md#formalization-notes` from Marschner and Staudigl
(`arXiv:2508.20872`):

1. **Section 5 — Two-Player Zero-Sum Game on $[11, 60] \times [10, 50]$**:
   - Full verification of Standing Assumption 1 (`isMaximalMonotone_gameA`,
     `isBounded_effectiveDomain_gameA`, `isMonotoneOperator_gameF`, `lipschitzWith_gameF`,
     `isStronglyMonotoneOperator_gameG`, `lipschitzWith_gameG`).
   - Exact characterization of the lower-level solution set $\mathcal{S}_0 = [11, 60] \times \{10\}$
     (`mem_lowerSolSet_game_iff`), equivalence with saddle points of
     $f(x_1, x_2) = 20 - 0.1 x_1 x_2 + x_1$ on $X$ (`mem_lowerSolSet_game_iff_saddlePoint`), and
     unique hierarchical solution $\mathcal{S}_1 = \{(11, 10)\}$ (`mem_upperSolSet_game_iff`).
   - Polynomial slow-control schedules $\beta_t = (t + 1)^{-0.55}$ and
     $\varepsilon_t = \bar{\varepsilon}(t + 1)^{-2}$ (`not_summable_gameBeta`,
     `tendsto_gameErr_div_beta`), and joint instantiation of inner-loop convergence
     (`game_inner_tendsto`) and outer-loop strong convergence to $(11, 10)$ (`game_outer_tendsto`).
2. **Compiling Errata Counterexamples**:
   - `erratum_lem_solution_counterexample` (`\label{lem:solution}`, Section 2)
   - `erratum_lem1_counterexample` (`\label{lem1}`, Section 2)
   - `erratum_eq_finalouter_counterexample` (`\label{eq:finalouter}`, Section 3.3)
   - `erratum_th_MainInexact_degenerate_theta_counterexample`
     (`\label{th:MainInexact}`, Section 4.1)
   - `erratum_ikmQ_ge_one_counterexample` (`\label{th:MainInexact}`, Section 4.1)
   - `erratum_outer_slowcontrol_counterexample` (`Theorem 2`, Section 4.2)

## Source correspondence

Anchored to `root.tex` (`arXiv:2508.20872`):
- Section 5 (`Numerical Experiments`, lines 875–913): `gameSet`, `gamePayoff`, `gameA`, `gameF`,
  `gameG`, `mem_lowerSolSet_game_iff`, `mem_lowerSolSet_game_iff_saddlePoint`,
  `mem_upperSolSet_game_iff`, `game_inner_tendsto`, `game_outer_tendsto`.

## Formalization Notes

- See `README.md#formalization-notes` for full mathematical explanations paired with the
  compiling counterexamples verified in Section `ErrataCounterexamples` below.
-/

@[expose] public section

open Bornology Filter MonotoneOperator Set Topology VariationalAnalysis
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2508_20872

/-! ### Section 5: Two-Player Zero-Sum Game & Joint Convergence Verification -/

section ZeroSumGameExperiment

/-- Feasible strategy box $X = [11, 60] \times [10, 50] \subseteq \mathbb{R}^2$ in Section 5. -/
def gameSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Icc (11 : ℝ) 60 ∧ x 1 ∈ Icc (10 : ℝ) 50}

/-- Definitional unfolding of `gameSet`. -/
theorem gameSet_def :
    gameSet = {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (11 : ℝ) 60 ∧ x 1 ∈ Icc (10 : ℝ) 50} :=
  rfl

/-- Membership characterization for `gameSet`. -/
@[simp, grind =]
theorem mem_gameSet_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ gameSet ↔ (11 ≤ x 0 ∧ x 0 ≤ 60) ∧ (10 ≤ x 1 ∧ x 1 ≤ 50) := Iff.rfl

/-- Zero-sum game payoff $f(x_1, x_2) = 20 - 0.1 x_1 x_2 + x_1$ from Section 5. -/
noncomputable def gamePayoff (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  20 - (1 / 10 : ℝ) * x 0 * x 1 + x 0

/-- Definitional unfolding of `gamePayoff`. -/
theorem gamePayoff_def (x : EuclideanSpace ℝ (Fin 2)) :
    gamePayoff x = 20 - (1 / 10 : ℝ) * x 0 * x 1 + x 0 := rfl

/-- Normal-cone operator $\mathbb{A} = \mathrm{N}_X$ for the Section 5 game. -/
noncomputable def gameA : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
  convexNormalCone gameSet

/-- Definitional unfolding of `gameA`. -/
theorem gameA_def : gameA = convexNormalCone gameSet := rfl

/-- Pseudo-gradient operator
$\mathbb{F}(x_1, x_2) = (-0.1 x_2 + 1,\, 0.1 x_1)$ for the Section 5 game. -/
noncomputable def gameF (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-(1 / 10 : ℝ) * x 1 + 1, (1 / 10 : ℝ) * x 0]

/-- Definitional unfolding of `gameF`. -/
theorem gameF_def (x : EuclideanSpace ℝ (Fin 2)) :
    gameF x = !₂[-(1 / 10 : ℝ) * x 1 + 1, (1 / 10 : ℝ) * x 0] := rfl

/-- Upper-level selection gradient $\mathbb{G}(x) = \nabla \phi(x) = x$ for
$\phi(x) = \frac{1}{2}\|x\|^2$. -/
def gameG : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id

/-- Definitional unfolding of `gameG`. -/
theorem gameG_def : gameG = (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := rfl

/-- The point $(11, 10)$ belongs to `gameSet`. -/
theorem gameSol_mem_gameSet : (!₂[11, 10] : EuclideanSpace ℝ (Fin 2)) ∈ gameSet := by
  rw [mem_gameSet_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Nonemptiness of `gameSet`. -/
theorem nonempty_gameSet : gameSet.Nonempty :=
  ⟨!₂[11, 10], gameSol_mem_gameSet⟩

/-- Closedness of `gameSet`. -/
theorem isClosed_gameSet : IsClosed gameSet := by
  have hset : gameSet =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (11 : ℝ) 60} ∩
      {x : EuclideanSpace ℝ (Fin 2) | x 1 ∈ Icc (10 : ℝ) 50} := rfl
  rw [hset]
  exact (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))

/-- Convexity of `gameSet`. -/
theorem convex_gameSet : Convex ℝ gameSet := by
  intro x hx y hy a b ha hb hab
  rw [mem_gameSet_iff] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

/-- Boundedness of `gameSet`. -/
theorem isBounded_gameSet : IsBounded gameSet := by
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 100)).subset
    fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [mem_gameSet_iff] at hx
  have hsq : ‖x‖ ^ 2 ≤ 100 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    nlinarith
  nlinarith [norm_nonneg x]

/-- Maximal monotonicity of $\mathbb{A} = \mathrm{N}_X$ in Section 5. -/
theorem isMaximalMonotone_gameA : IsMaximalMonotone gameA :=
  isMaximalMonotone_convexNormalCone nonempty_gameSet isClosed_gameSet convex_gameSet

/-- Boundedness of $\mathrm{dom}(\mathbb{A}) = X$ in Section 5. -/
theorem isBounded_effectiveDomain_gameA : IsBounded (effectiveDomain gameA) := by
  refine isBounded_gameSet.subset fun x hx ↦ ?_
  obtain ⟨u, hu⟩ := hx
  exact hu.1

/-- Monotonicity of $\mathbb{F}$ in Section 5 (skew-symmetric linear part has zero quadratic
form). -/
theorem isMonotoneOperator_gameF : IsMonotoneOperator gameF := by
  intro x y
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_two, PiLp.sub_apply, gameF,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring_nf
  exact le_rfl

/-- Lipschitz continuity of $\mathbb{F}$ in Section 5 with constant $L_F = \frac{1}{10}$. -/
theorem lipschitzWith_gameF : LipschitzWith (1 / 10 : ℝ≥0) gameF := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖gameF x - gameF y‖ ^ 2 ≤ ((1 / 10 : ℝ) * ‖x - y‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq (gameF x - gameF y), mul_pow, EuclideanSpace.norm_sq_eq (x - y)]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, gameF,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring_nf
    exact le_rfl
  push_cast
  nlinarith [norm_nonneg (gameF x - gameF y), norm_nonneg (x - y)]

/-- Strong monotonicity of $\mathbb{G} = \mathrm{id}$ in Section 5 with modulus $\mu = 1$. -/
theorem isStronglyMonotoneOperator_gameG : IsStronglyMonotoneOperator 1 gameG := fun x y ↦ by
  rw [gameG_def, id_eq, id_eq, real_inner_self_eq_norm_sq, one_mul]

/-- Lipschitz continuity of $\mathbb{G} = \mathrm{id}$ in Section 5 with constant $L_G = 1$. -/
theorem lipschitzWith_gameG : LipschitzWith 1 gameG :=
  LipschitzWith.id

/-- **Exact characterization of $\mathcal{S}_0 = [11, 60] \times \{10\}$** in Section 5. -/
theorem mem_lowerSolSet_game_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ lowerSolSet gameA gameF ↔ x 0 ∈ Icc (11 : ℝ) 60 ∧ x 1 = 10 := by
  rw [mem_lowerSolSet_iff, gameA_def, mem_convexNormalCone_iff]
  constructor
  · rintro ⟨hx, hvi⟩
    rw [mem_gameSet_iff] at hx
    refine ⟨hx.1, ?_⟩
    let y : EuclideanSpace ℝ (Fin 2) := !₂[x 0, 10]
    have hy : y ∈ gameSet := by
      rw [mem_gameSet_iff]
      simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨hx.1, by norm_num, by norm_num⟩
    have hineq := hvi y hy
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hineq
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, PiLp.neg_apply, PiLp.sub_apply,
      gameF, y, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, zero_mul, zero_add] at hineq
    have hx1_le : x 1 ≤ 10 := by nlinarith [hx.1.1]
    exact le_antisymm hx1_le hx.2.1
  · rintro ⟨hx0, hx1⟩
    have hx_mem : x ∈ gameSet := by
      rw [mem_gameSet_iff]
      exact ⟨hx0, by linarith, by linarith⟩
    refine ⟨hx_mem, fun y hy ↦ ?_⟩
    rw [mem_gameSet_iff] at hy
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, PiLp.neg_apply, PiLp.sub_apply,
      gameF, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hx1]
    have hprod : 0 ≤ (y 1 - 10) * ((1 / 10 : ℝ) * x 0) :=
      mul_nonneg (by linarith) (by linarith [hx0.1])
    linarith

/-- **Saddle-point equivalence for the Section 5 zero-sum game**:
$x^* \in \mathcal{S}_0 = \mathrm{zer}(\mathbb{F} + \mathrm{N}_X)$ if and only if
$f(x^*_1, x_2) \le f(x^*_1, x^*_2) \le f(x_1, x^*_2)$ for all $(x_1, x_2) \in X$. -/
theorem mem_lowerSolSet_game_iff_saddlePoint {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ lowerSolSet gameA gameF ↔
      x ∈ gameSet ∧ ∀ y ∈ gameSet,
        gamePayoff !₂[x 0, y 1] ≤ gamePayoff x ∧ gamePayoff x ≤ gamePayoff !₂[y 0, x 1] := by
  rw [mem_lowerSolSet_game_iff]
  constructor
  · rintro ⟨hx0, hx1⟩
    have hx_mem : x ∈ gameSet := mem_gameSet_iff.mpr ⟨hx0, by linarith, by linarith⟩
    refine ⟨hx_mem, fun y hy ↦ ?_⟩
    rw [mem_gameSet_iff] at hy
    dsimp only [gamePayoff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hx1]
    have h1 : 0 ≤ (1 / 10 : ℝ) * x 0 * (y 1 - 10) :=
      mul_nonneg (by linarith [hx0.1]) (by linarith [hy.2.1])
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hx_mem, hsaddle⟩
    rw [mem_gameSet_iff] at hx_mem
    refine ⟨hx_mem.1, ?_⟩
    have h10_mem : (!₂[x 0, 10] : EuclideanSpace ℝ (Fin 2)) ∈ gameSet := by
      rw [mem_gameSet_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨hx_mem.1, by norm_num, by norm_num⟩
    have h1 := (hsaddle !₂[x 0, 10] h10_mem).1
    dsimp only [gamePayoff] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    have hprod : 0 ≤ x 0 * (10 - x 1) := by linarith
    have hx0_pos : 0 < x 0 := by linarith [hx_mem.1.1]
    have hx1_le : x 1 ≤ 10 := by nlinarith
    exact le_antisymm hx1_le hx_mem.2.1

/-- Nonemptiness of $\mathcal{S}_0 = [11, 60] \times \{10\}$ in Section 5. -/
theorem nonempty_lowerSolSet_game : (lowerSolSet gameA gameF).Nonempty :=
  ⟨!₂[11, 10], mem_lowerSolSet_game_iff.mpr ⟨by norm_num, rfl⟩⟩

/-- **Exact characterization of the unique hierarchical solution $\mathcal{S}_1 = \{(11, 10)\}$**
in Section 5. -/
theorem mem_upperSolSet_game_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ upperSolSet gameA gameF gameG ↔ x = (!₂[11, 10] : EuclideanSpace ℝ (Fin 2)) := by
  rw [mem_upperSolSet_iff, mem_lowerSolSet_game_iff]
  constructor
  · rintro ⟨⟨hx0, hx1⟩, hvi⟩
    have h11 := hvi !₂[11, 10] (mem_lowerSolSet_game_iff.mpr ⟨by norm_num, rfl⟩)
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h11
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, PiLp.sub_apply, gameG, id_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h11
    rw [hx1] at h11
    have hx0_le : x 0 ≤ 11 := by nlinarith [hx0.1]
    have hx0_eq : x 0 = 11 := le_antisymm hx0_le hx0.1
    ext i
    fin_cases i
    · exact hx0_eq
    · exact hx1
  · rintro rfl
    refine ⟨⟨by norm_num, rfl⟩, fun v hv ↦ ?_⟩
    obtain ⟨hv0, hv1⟩ := mem_lowerSolSet_game_iff.mp hv
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, PiLp.sub_apply, gameG, id_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hv1]
    nlinarith [hv0.1]

/-- Polynomial slow-control sequence $\beta_t = (t + 1)^{-0.55}$ from Section 5. -/
noncomputable def gameBeta (t : ℕ) : ℝ :=
  ((t : ℝ) + 1) ^ (-(11 / 20 : ℝ))

/-- Polynomial inner-loop stopping tolerance $\varepsilon_t = \bar{\varepsilon} (t + 1)^{-2}$ from
Section 5. -/
noncomputable def gameEps (eps_bar : ℝ) (t : ℕ) : ℝ :=
  eps_bar * ((t : ℝ) + 1) ^ (-2 : ℝ)

/-- Optimal forward-backward step size $\gamma_t = \alpha / L_{\alpha,\beta_t}^2$ from Section 5. -/
noncomputable def gameGamma (α : ℝ) (t : ℕ) : ℝ :=
  α / tikhonovLip (1 / 10 : ℝ≥0) 1 α (gameBeta t) ^ 2

/-- Positivity of $\beta_t = (t + 1)^{-0.55}$. -/
theorem gameBeta_pos (t : ℕ) : 0 < gameBeta t := by
  dsimp only [gameBeta]
  positivity

/-- Convergence $\beta_t \to 0$ as $t \to \infty$. -/
theorem tendsto_gameBeta_zero : Tendsto gameBeta atTop (𝓝 0) := by
  have hbase : Tendsto (fun t : ℕ ↦ (t : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hrpow : Tendsto (fun x : ℝ ↦ x ^ (-(11 / 20 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  exact hrpow.comp hbase

/-- Non-summability $\sum_{t=0}^\infty \beta_t = \infty$ for $\beta_t = (t + 1)^{-0.55}$. -/
theorem not_summable_gameBeta : ¬ Summable gameBeta := by
  intro hsum
  have hle : ∀ t : ℕ, ((t : ℝ) + 1)⁻¹ ≤ gameBeta t := fun t ↦ by
    dsimp only [gameBeta]
    have h1 : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) t]
    have hexp : (-1 : ℝ) ≤ -(11 / 20 : ℝ) := by norm_num
    simpa [Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_le h1 hexp
  have hharm : Summable (fun t : ℕ ↦ ((t : ℝ) + 1)⁻¹) :=
    Summable.of_nonneg_of_le (fun t ↦ by positivity) hle hsum
  have hnat : Summable (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
    rw [← summable_nat_add_iff 1]
    simpa using hharm
  exact Real.not_summable_natCast_inv hnat

/-- Positivity of $\gamma_t = \alpha / L_{\alpha,\beta_t}^2$ for $\alpha > 0$. -/
theorem gameGamma_pos {α : ℝ} (hα : 0 < α) (t : ℕ) : 0 < gameGamma α t := by
  dsimp only [gameGamma]
  have hL := tikhonovLip_pos (1 / 10 : ℝ≥0) 1 hα (gameBeta_pos t).le
  positivity

/-- Slow-control ratio $\mathtt{e}_t / \beta_t \to 0$ for $\beta_t = (t + 1)^{-0.55}$,
$\varepsilon_t = \bar{\varepsilon} (t + 1)^{-2}$, and $\gamma_t = \alpha / L_{\alpha,\beta_t}^2$. -/
theorem tendsto_gameErr_div_beta {α θ_low θ_high D eps_bar : ℝ}
    (hα : 0 < α) (hθ_low : 0 < θ_low) :
    Tendsto (fun t ↦
      ((1 + ((1 + θ_high * D) * (1 + gameGamma α t *
          tikhonovLip (1 / 10 : ℝ≥0) 1 α (gameBeta t))) /
        (α * θ_low * gameGamma α t)) * gameEps eps_bar t) / gameBeta t)
      atTop (𝓝 0) := by
  have hL_lim : Tendsto (fun t ↦ tikhonovLip (1 / 10 : ℝ≥0) 1 α (gameBeta t))
      atTop (𝓝 ((1 / 10 : ℝ) + 0 * 1 + α)) := by
    simp_rw [tikhonovLip_def]
    push_cast
    exact (tendsto_const_nhds.add (tendsto_gameBeta_zero.mul tendsto_const_nhds)).add
      tendsto_const_nhds
  have hL_inf : (1 / 10 : ℝ) + 0 * 1 + α ≠ 0 := by positivity
  have hgam_lim : Tendsto (gameGamma α) atTop
      (𝓝 (α / ((1 / 10 : ℝ) + 0 * 1 + α) ^ 2)) :=
    tendsto_const_nhds.div (hL_lim.pow 2) (pow_ne_zero 2 hL_inf)
  have hgam_inf : α / ((1 / 10 : ℝ) + 0 * 1 + α) ^ 2 ≠ 0 := by positivity
  have hcoef_lim : Tendsto (fun t ↦
      1 + ((1 + θ_high * D) * (1 + gameGamma α t *
          tikhonovLip (1 / 10 : ℝ≥0) 1 α (gameBeta t))) /
        (α * θ_low * gameGamma α t))
      atTop (𝓝 (1 + ((1 + θ_high * D) * (1 + (α / ((1 / 10 : ℝ) + 0 * 1 + α) ^ 2) *
          ((1 / 10 : ℝ) + 0 * 1 + α))) /
        (α * θ_low * (α / ((1 / 10 : ℝ) + 0 * 1 + α) ^ 2)))) := by
    refine tendsto_const_nhds.add (Tendsto.div ?_ ?_ (by positivity))
    · exact tendsto_const_nhds.mul (tendsto_const_nhds.add (hgam_lim.mul hL_lim))
    · exact tendsto_const_nhds.mul hgam_lim
  have hratio_lim : Tendsto (fun t ↦ gameEps eps_bar t / gameBeta t) atTop (𝓝 0) := by
    have hbase : Tendsto (fun t : ℕ ↦ (t : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hrpow : Tendsto (fun x : ℝ ↦ eps_bar * x ^ (-(29 / 20 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 29 / 20)).const_mul eps_bar
    have heq : (fun t ↦ gameEps eps_bar t / gameBeta t) =
        fun t : ℕ ↦ eps_bar * ((t : ℝ) + 1) ^ (-(29 / 20 : ℝ)) := by
      funext t
      dsimp only [gameEps, gameBeta]
      have hpos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      rw [mul_div_assoc, ← Real.rpow_sub hpos]
      ring_nf
    rw [heq]
    exact hrpow.comp hbase
  have hprod : Tendsto (fun t ↦
      (1 + ((1 + θ_high * D) * (1 + gameGamma α t *
          tikhonovLip (1 / 10 : ℝ≥0) 1 α (gameBeta t))) /
        (α * θ_low * gameGamma α t)) * (gameEps eps_bar t / gameBeta t))
      atTop (𝓝 _) := hcoef_lim.mul hratio_lim
  rw [mul_zero] at hprod
  exact hprod.congr fun t ↦ by ring

/-- **Joint inner-loop convergence on the Section 5 zero-sum game**: for $\alpha = 3$, any outer
step $t$, any anchor $w$, constant relaxation $\theta = \frac{1}{2}$, and constant acceleration
$\tau = \frac{1}{8}$, all hypotheses of `tendsto_ikmV_and_ikmZ_of_exact` hold simultaneously and
$(v^k, z^k)$ converges strongly to $\bar{u}_{3, \beta_t}(w)$. -/
theorem game_inner_tendsto (t : ℕ) (w v₀ v₁ : EuclideanSpace ℝ (Fin 2)) :
    let γ : ℕ → ℝ := fun _ ↦ gameGamma 3 t
    let τ : ℕ → ℝ := fun _ ↦ 1 / 8
    let θ : ℕ → ℝ := fun _ ↦ 1 / 2
    Summable (fun k ↦
        ‖ikmV gameA gameF gameG 3 (gameBeta t) w γ τ θ (fun _ ↦ 0) v₀ v₁ k -
          auxSol gameA gameF gameG 3 (gameBeta t) w‖ ^ 2) ∧
      Tendsto (ikmV gameA gameF gameG 3 (gameBeta t) w γ τ θ (fun _ ↦ 0) v₀ v₁)
        atTop (𝓝 (auxSol gameA gameF gameG 3 (gameBeta t) w)) ∧
      Tendsto (ikmZ gameA gameF gameG 3 (gameBeta t) w γ τ θ (fun _ ↦ 0) v₀ v₁)
        atTop (𝓝 (auxSol gameA gameF gameG 3 (gameBeta t) w)) := by
  intro γ τ θ
  set L := tikhonovLip (1 / 10 : ℝ≥0) 1 3 (gameBeta t)
  have hbeta_le : gameBeta t ≤ 1 := by
    dsimp only [gameBeta]
    have h1 : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) t]
    exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  have hbeta_pos := gameBeta_pos t
  have hL_ge : 3 ≤ L := le_tikhonovLip (1 / 10 : ℝ≥0) 1 3 hbeta_pos.le
  have hL_le : L ≤ 41 / 10 := by
    dsimp only [L]
    rw [tikhonovLip_def]
    push_cast
    linarith
  have hL_sq : L ^ 2 ≤ (41 / 10 : ℝ) ^ 2 := by nlinarith
  have hq_sq : fbContractionRate 3 L (gameGamma 3 t) ^ 2 = 1 - 9 / L ^ 2 := by
    rw [fbContractionRate_sq (by norm_num) hL_ge (gameGamma 3 t)]
    dsimp only [gameGamma, L]
    have hL_pos : 0 < tikhonovLip (1 / 10 : ℝ≥0) 1 3 (gameBeta t) :=
      tikhonovLip_pos (1 / 10 : ℝ≥0) 1 (by norm_num) hbeta_pos.le
    field_simp [hL_pos.ne']
    ring
  have h2q : 2 * fbContractionRate 3 L (gameGamma 3 t) ^ 2 ≤ 2 * (1 - 9 / (41 / 10 : ℝ) ^ 2) := by
    rw [hq_sq]
    have hdiv : 9 / (41 / 10 : ℝ) ^ 2 ≤ 9 / L ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hL_sq
    linarith
  have hq_bar_lt : 2 * (1 - 9 / (41 / 10 : ℝ) ^ 2) < 1 := by norm_num
  have hparam : ∀ k, 1 ≤ k → ikmParamIneq 3 (1 / 10 : ℝ≥0) 1 (gameBeta t) γ τ θ k ≤ 0 := by
    intro k _
    rw [ikmParamIneq_def, ikmQ_def, ikmLambda_def, ikmLambda_def]
    dsimp only [γ, τ, θ]
    set Q := 1 - (1 / 2 : ℝ) + 2 * (1 / 2 : ℝ) * fbContractionRate 3 L (gameGamma 3 t) ^ 2
    have heq : Q * (1 / 8 : ℝ) * (1 + 1 / 8) + (1 - 1 / 2) / (1 / 2) * (1 / 8) * (1 - 1 / 8) -
        Q * ((1 - 1 / 2) / (1 / 2)) * (1 - 1 / 8) =
        -(47 / 64 : ℝ) * Q + 7 / 64 := by ring
    have hQ_ge : 1 / 2 ≤ Q := by
      have hsq := sq_nonneg (fbContractionRate 3 L (gameGamma 3 t))
      dsimp only [Q]
      linarith
    linarith
  exact tendsto_ikmV_and_ikmZ_of_exact isMaximalMonotone_gameA isMonotoneOperator_gameF
    lipschitzWith_gameF (isStronglyMonotoneOperator_gameG.isMonotoneOperator zero_le_one)
    lipschitzWith_gameG (by norm_num) hbeta_pos.le w v₀ v₁
    (by norm_num : (0 : ℝ) < 1 / 2) (fun _ ↦ le_rfl) (fun _ ↦ by norm_num)
    (fun _ ↦ by norm_num) monotone_const (fun _ ↦ le_rfl)
    (by norm_num : (1 / 8 : ℝ) < 1) (fun _ ↦ gameGamma_pos (by norm_num) t) hq_bar_lt
    (fun _ ↦ h2q) hparam

/-- **Joint outer-loop convergence on the Section 5 zero-sum game**: for any $\alpha > 0$, any
constant relaxation parameter $\theta \in (0, 1)$, constant $\tau = 0$, tolerance scale
$\bar{\varepsilon} = 10^{-3}$, and any initial point $w^0 \in \mathbb{R}^2$, the double-loop
`IKM` sequence `ikmOuterW` terminates finitely in every inner loop and converges strongly to the
unique analytical solution $(11, 10)$. -/
theorem game_outer_tendsto {α θ₀ : ℝ} (hα : 0 < α) (hθ₀_pos : 0 < θ₀) (hθ₀_lt : θ₀ < 1)
    (w₀ : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (ikmOuterW gameA gameF gameG α gameBeta (gameEps (1 / 1000))
      (fun t _ ↦ gameGamma α t) (fun _ _ ↦ 0) (fun _ _ ↦ θ₀) (fun _ _ ↦ 0) w₀)
      atTop (𝓝 (!₂[11, 10] : EuclideanSpace ℝ (Fin 2))) := by
  let γ_out : ℕ → ℝ := gameGamma α
  let τ : ℕ → ℕ → ℝ := fun _ _ ↦ 0
  let θ : ℕ → ℕ → ℝ := fun _ _ ↦ θ₀
  let δ : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ 0
  have hstop : ∀ t : ℕ, ∃ k : ℕ, 1 ≤ k ∧
      ‖ikmV gameA gameF gameG α (gameBeta t)
          (ikmOuterW gameA gameF gameG α gameBeta (gameEps (1 / 1000))
            (fun s _ ↦ γ_out s) τ θ δ w₀ t)
          (fun _ ↦ γ_out t) (τ t) (θ t) (δ t)
          (ikmOuterW gameA gameF gameG α gameBeta (gameEps (1 / 1000))
            (fun s _ ↦ γ_out s) τ θ δ w₀ t)
          (ikmOuterW gameA gameF gameG α gameBeta (gameEps (1 / 1000))
            (fun s _ ↦ γ_out s) τ θ δ w₀ t) (k + 1) -
        ikmZ gameA gameF gameG α (gameBeta t)
          (ikmOuterW gameA gameF gameG α gameBeta (gameEps (1 / 1000))
            (fun s _ ↦ γ_out s) τ θ δ w₀ t)
          (fun _ ↦ γ_out t) (τ t) (θ t) (δ t)
          (ikmOuterW gameA gameF gameG α gameBeta (gameEps (1 / 1000))
            (fun s _ ↦ γ_out s) τ θ δ w₀ t)
          (ikmOuterW gameA gameF gameG α gameBeta (gameEps (1 / 1000))
            (fun s _ ↦ γ_out s) τ θ δ w₀ t) k‖ ≤ gameEps (1 / 1000) t := by
    intro t
    set wt := ikmOuterW gameA gameF gameG α gameBeta (gameEps (1 / 1000))
      (fun s _ ↦ γ_out s) τ θ δ w₀ t
    have hbeta_nn := (gameBeta_pos t).le
    have hL := le_tikhonovLip (1 / 10 : ℝ≥0) 1 α hbeta_nn
    have hL_pos := tikhonovLip_pos (1 / 10 : ℝ≥0) 1 hα hbeta_nn
    have hγ_pos := gameGamma_pos hα t
    have hγ_lt : γ_out t * tikhonovLip (1 / 10 : ℝ≥0) 1 α (gameBeta t) ^ 2 < 2 * α := by
      dsimp only [γ_out, gameGamma]
      rw [div_mul_cancel₀ _ (sq_pos_of_pos hL_pos).ne']
      linarith
    set q := fbContractionRate α (tikhonovLip (1 / 10 : ℝ≥0) 1 α (gameBeta t)) (γ_out t)
    set u_bar := auxSol gameA gameF gameG α (gameBeta t) wt
    have hq_nn : 0 ≤ q := Real.sqrt_nonneg _
    have hq_lt : q < 1 := fbContractionRate_lt_one hα.le hL hγ_pos hγ_lt
    let r : ℝ := (1 - θ₀) + θ₀ * q
    have hr_nn : 0 ≤ r := by
      dsimp only [r]
      nlinarith
    have hr_lt : r < 1 := by
      dsimp only [r]
      nlinarith
    have hv_pow : ∀ k : ℕ, 1 ≤ k →
        ‖ikmV gameA gameF gameG α (gameBeta t) wt (fun _ ↦ γ_out t) (τ t) (θ t) (δ t) wt wt k -
          u_bar‖ ≤ r ^ (k - 1) * ‖wt - u_bar‖ := by
      intro k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      induction m with
      | zero =>
        simp [ikmV_one]
      | succ m ih =>
        have hkm1 : 1 ≤ m + 1 := Nat.succ_pos m
        have ihm := ih hkm1
        rw [ikmV_succ_eq_of_one_le (k := m + 1) (hk := hkm1)]
        have hz_eq : ikmZ gameA gameF gameG α (gameBeta t) wt (fun _ ↦ γ_out t) (τ t) (θ t) (δ t)
            wt wt (m + 1) =
            ikmV gameA gameF gameG α (gameBeta t) wt (fun _ ↦ γ_out t) (τ t) (θ t) (δ t)
              wt wt (m + 1) := by
          rw [ikmZ_eq_of_one_le (k := m + 1) (hk := hkm1)]
          simp [τ]
        rw [hz_eq]
        set vk := ikmV gameA gameF gameG α (gameBeta t) wt (fun _ ↦ γ_out t) (τ t) (θ t) (δ t)
          wt wt (m + 1)
        have hrew : ((1 - θ₀) • vk + θ₀ • (fbStep gameA gameF gameG α (gameBeta t) (γ_out t)
            wt vk + 0)) - u_bar =
            (1 - θ₀) • (vk - u_bar) +
              θ₀ • (fbStep gameA gameF gameG α (gameBeta t) (γ_out t) wt vk - u_bar) := by
          simp only [add_zero, sub_smul, one_smul, smul_sub]
          abel
        have hfix : fbStep gameA gameF gameG α (gameBeta t) (γ_out t) wt u_bar = u_bar :=
          fbStep_auxSol_eq isMaximalMonotone_gameA isMonotoneOperator_gameF lipschitzWith_gameF
            (isStronglyMonotoneOperator_gameG.isMonotoneOperator zero_le_one) lipschitzWith_gameG
            hα hbeta_nn hγ_pos wt
        have hfb : ‖fbStep gameA gameF gameG α (gameBeta t) (γ_out t) wt vk - u_bar‖ ≤
            q * ‖vk - u_bar‖ := by
          conv_lhs => rw [← hfix]
          exact norm_fbStep_sub_le isMaximalMonotone_gameA isMonotoneOperator_gameF
            lipschitzWith_gameF (isStronglyMonotoneOperator_gameG.isMonotoneOperator zero_le_one)
            lipschitzWith_gameG hα hbeta_nn hγ_pos wt vk u_bar
        have htri : ‖((1 - θ₀) • vk + θ₀ • (fbStep gameA gameF gameG α (gameBeta t) (γ_out t)
            wt vk + 0)) - u_bar‖ ≤ r * ‖vk - u_bar‖ := by
          rw [hrew]
          calc ‖(1 - θ₀) • (vk - u_bar) +
                  θ₀ • (fbStep gameA gameF gameG α (gameBeta t) (γ_out t) wt vk - u_bar)‖
              ≤ ‖(1 - θ₀) • (vk - u_bar)‖ +
                  ‖θ₀ • (fbStep gameA gameF gameG α (gameBeta t) (γ_out t) wt vk - u_bar)‖ :=
                norm_add_le _ _
            _ = (1 - θ₀) * ‖vk - u_bar‖ +
                  θ₀ * ‖fbStep gameA gameF gameG α (gameBeta t) (γ_out t) wt vk - u_bar‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hθ₀_lt.le),
                  Real.norm_of_nonneg hθ₀_pos.le]
            _ ≤ (1 - θ₀) * ‖vk - u_bar‖ + θ₀ * (q * ‖vk - u_bar‖) := by gcongr
            _ = r * ‖vk - u_bar‖ := by dsimp only [r]; ring
        have hp_eq : m + 1 + 1 - 1 = (m + 1 - 1) + 1 := by omega
        change ‖(1 - θ₀) • vk + θ₀ • (fbStep gameA gameF gameG α (gameBeta t) (γ_out t) wt vk + 0) -
            u_bar‖ ≤ r ^ (m + 1 + 1 - 1) * ‖wt - u_bar‖
        rw [hp_eq, pow_succ', mul_assoc]
        exact htri.trans (mul_le_mul_of_nonneg_left ihm hr_nn)
    have hv_lim : Tendsto
        (ikmV gameA gameF gameG α (gameBeta t) wt (fun _ ↦ γ_out t) (τ t) (θ t) (δ t) wt wt)
        atTop (𝓝 u_bar) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hpow : Tendsto (fun k : ℕ ↦ r ^ (k - 1) * ‖wt - u_bar‖) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ ↦ r ^ k) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt
        have h2 : Tendsto (fun k : ℕ ↦ r ^ (k - 1)) atTop (𝓝 0) := by
          rw [← tendsto_add_atTop_iff_nat 1]
          simpa using h1
        simpa using h2.mul_const ‖wt - u_bar‖
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hpow
      filter_upwards [eventually_ge_atTop 1] with k hk
      exact hv_pow k hk
    have hz_lim : Tendsto
        (ikmZ gameA gameF gameG α (gameBeta t) wt (fun _ ↦ γ_out t) (τ t) (θ t) (δ t) wt wt)
        atTop (𝓝 u_bar) := by
      have heq : ikmZ gameA gameF gameG α (gameBeta t) wt
          (fun _ ↦ γ_out t) (τ t) (θ t) (δ t) wt wt =
          ikmV gameA gameF gameG α (gameBeta t) wt
            (fun _ ↦ γ_out t) (τ t) (θ t) (δ t) wt wt := by
        funext k
        simp [ikmZ_def, τ]
      rw [heq]
      exact hv_lim
    have heps_pos : 0 < gameEps (1 / 1000) t := by
      dsimp only [gameEps]
      positivity
    exact exists_ikmStoppingTime_of_tendsto hv_lim hz_lim heps_pos
  obtain ⟨u_star, _, hu_star_mem, hlim⟩ := tendsto_ikmOuterW_of_isStronglyMonotone
    isMaximalMonotone_gameA isBounded_effectiveDomain_gameA isMonotoneOperator_gameF
    lipschitzWith_gameF zero_lt_one isStronglyMonotoneOperator_gameG lipschitzWith_gameG
    nonempty_lowerSolSet_game hα w₀ gameBeta_pos tendsto_gameBeta_zero not_summable_gameBeta
    (gameGamma_pos hα) (D := 0) hθ₀_pos (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
    (fun t k ↦ by simp [δ]) hstop (tendsto_gameErr_div_beta hα hθ₀_pos)
  rwa [mem_upperSolSet_game_iff.mp hu_star_mem] at hlim

end ZeroSumGameExperiment

/-! ### Compiling Errata Counterexamples -/

section ErrataCounterexamples

/-- **Counterexample to `\label{lem:solution}` (Section 2)**: on $\mathcal{H} = \mathbb{R}^2$,
$\mathcal{K} = \overline{B}(0, 1)$ (nonempty compact convex), and
$\mathbb{G}(x_1, x_2) = (-x_2, x_1)$ (monotone and $1$-Lipschitz, but not paramonotone),
$u^* = 0 \in \mathrm{zer}(\mathbb{G} + \mathrm{N}_{\mathcal{K}})$ and $v = (1, 0) \in \mathcal{K}$
satisfies $\langle \mathbb{G}(v), u^* - v \rangle \ge 0$, yet
$v \notin \mathrm{zer}(\mathbb{G} + \mathrm{N}_{\mathcal{K}})$. -/
theorem erratum_lem_solution_counterexample :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ !₂[-x 1, x 0]
    let u_star : EuclideanSpace ℝ (Fin 2) := 0
    let v : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    Convex ℝ K ∧
      IsMonotoneOperator G ∧
      LipschitzWith 1 G ∧
      u_star ∈ zeroSet (opAdd (ofFun G) (convexNormalCone K)) ∧
      v ∈ K ∧
      0 ≤ ⟪G v, u_star - v⟫_ℝ ∧
      v ∉ zeroSet (opAdd (ofFun G) (convexNormalCone K)) := by
  intro K G u_star v
  have hv_norm : ‖v‖ = 1 := by
    have hv_sq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, v,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    nlinarith [norm_nonneg v]
  have hlip : LipschitzWith 1 G := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    have hsq : ‖G x - G y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq (G x - G y), EuclideanSpace.norm_sq_eq (x - y)]
      simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, G,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring_nf
      exact le_rfl
    nlinarith [norm_nonneg (G x - G y), norm_nonneg (x - y)]
  refine ⟨convex_closedBall 0 1, fun x y ↦ ?_, hlip, ?_, ?_, ?_, ?_⟩
  · rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, PiLp.sub_apply, G,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring_nf
    exact le_rfl
  · rw [mem_zeroSet_add_convexNormalCone_iff]
    refine ⟨Metric.mem_closedBall_self zero_le_one, fun y _ ↦ ?_⟩
    have hG0 : G u_star = 0 := by
      ext i
      fin_cases i <;> simp [G, u_star]
    rw [hG0, inner_zero_left]
  · rw [Metric.mem_closedBall, dist_zero_right, hv_norm]
  · rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, PiLp.sub_apply, PiLp.zero_apply,
      G, u_star, v, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · rw [mem_zeroSet_add_convexNormalCone_iff]
    rintro ⟨_, hvi⟩
    have hy_norm : ‖(!₂[0, -1] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      have hy_sq : ‖(!₂[0, -1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
      nlinarith [norm_nonneg (!₂[0, -1] : EuclideanSpace ℝ (Fin 2))]
    have hy : (!₂[0, -1] : EuclideanSpace ℝ (Fin 2)) ∈ K := by
      rw [Metric.mem_closedBall, dist_zero_right, hy_norm]
    have hneg := hvi !₂[0, -1] hy
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hneg
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, PiLp.sub_apply,
      G, v, Matrix.cons_val_zero, Matrix.cons_val_one] at hneg
    norm_num at hneg

/-- **Counterexample to `\label{lem1}` (Section 2)**: omitting the square exponent on
$\|u - v\|$ in the final term $-\xi \|u - v\|^2$ yields a false identity even on $\mathbb{R}$
at $u = 2, v = 0, \xi = 1$. -/
theorem erratum_lem1_counterexample :
    let u : ℝ := 2
    let v : ℝ := 0
    let ξ : ℝ := 1
    ‖u + ξ • v‖ ^ 2 ≠ (1 + ξ) * ‖u‖ ^ 2 + ξ * (1 + ξ) * ‖v‖ ^ 2 - ξ * ‖u - v‖ := by
  norm_num

/-- **Counterexample to `\label{eq:finalouter}` (Section 3.3)**: on $\mathcal{H} = \mathbb{R}$ with
$A = \mathrm{N}_{[-1, 1]}$, $F \equiv 1$, $G \equiv 0$, $\alpha = 1$, $\beta_t = 1$,
$\gamma_t = \frac{1}{4}$, $\theta \equiv 1$, $\tau \equiv 0$, $\delta \equiv 0$, $w^t = 0$, and
$\varepsilon_t = \frac{1}{4}$, all standing assumptions hold and $K_t = 1$, yet both
$\|w^{t+1} - \bar{u}_{\alpha,\beta_t}(w^t)\| = \frac{3}{4}$ and
$\|z^{K_t} - \bar{u}_{\alpha,\beta_t}(w^t)\| = 1$ exceed the bound
$\frac{(1 + \bar{\theta} D)(1 + \gamma_t L_{\alpha,\beta_t})}{\alpha \underline{\theta}}
  \varepsilon_t = \frac{5}{16}$
of `\label{eq:finalouter}`. -/
theorem erratum_eq_finalouter_counterexample :
    let A : ℝ → Set ℝ := convexNormalCone (Icc (-1 : ℝ) 1)
    let F : ℝ → ℝ := fun _ ↦ 1
    let G : ℝ → ℝ := fun _ ↦ 0
    let α : ℝ := 1
    let β_t : ℝ := 1
    let γ_t : ℝ := 1 / 4
    let θ : ℕ → ℝ := fun _ ↦ 1
    let τ : ℕ → ℝ := fun _ ↦ 0
    let δ : ℕ → ℝ := fun _ ↦ 0
    let w_t : ℝ := 0
    let ε_t : ℝ := 1 / 4
    let K_t := ikmStoppingTime A F G α β_t w_t (fun _ ↦ γ_t) τ θ δ w_t w_t ε_t
    let w_next := ikmV A F G α β_t w_t (fun _ ↦ γ_t) τ θ δ w_t w_t (K_t + 1)
    let z_K := ikmZ A F G α β_t w_t (fun _ ↦ γ_t) τ θ δ w_t w_t K_t
    let u_bar := auxSol A F G α β_t w_t
    let rhs_paper := ((1 + 1 * (0 : ℝ)) * (1 + γ_t * tikhonovLip 0 0 α β_t)) / (α * 1) * ε_t
    IsMaximalMonotone A ∧
      Bornology.IsBounded (effectiveDomain A) ∧
      (lowerSolSet A F).Nonempty ∧
      K_t = 1 ∧
      rhs_paper = 5 / 16 ∧
      rhs_paper < ‖w_next - u_bar‖ ∧
      rhs_paper < ‖z_K - u_bar‖ := by
  intro A F G α β_t γ_t θ τ δ w_t ε_t K_t w_next z_K u_bar rhs_paper
  have hA : IsMaximalMonotone A :=
    isMaximalMonotone_convexNormalCone ⟨0, by norm_num⟩ isClosed_Icc (convex_Icc (-1 : ℝ) 1)
  have hA_dom : Bornology.IsBounded (effectiveDomain A) :=
    (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).2 ⟨1, by
      rintro x ⟨v, hv⟩
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      exact abs_le.mpr hv.1⟩
  have hS0_ne : (lowerSolSet A F).Nonempty := by
    refine ⟨-1, mem_lowerSolSet_iff.mpr ?_⟩
    rw [mem_convexNormalCone_iff]
    refine ⟨by norm_num, fun y hy ↦ ?_⟩
    simp only [F, RCLike.inner_apply, conj_trivial]
    nlinarith [hy.1]
  have hF_mono : IsMonotoneOperator F := fun _ _ ↦ by simp [F]
  have hF_lip : LipschitzWith 0 F := LipschitzWith.const' 1
  have hG_mono : IsMonotoneOperator G := fun _ _ ↦ by simp [G]
  have hG_lip : LipschitzWith 0 G := LipschitzWith.const' 0
  have hu_bar : u_bar = -1 := by
    symm
    refine (eq_auxSol_iff hA hF_mono hF_lip hG_mono hG_lip zero_lt_one zero_le_one).mpr ?_
    rw [mem_zeroSet_iff, mem_opAdd_iff]
    refine ⟨0, (mem_convexNormalCone_iff.mpr ⟨by norm_num, fun y _ ↦ by simp⟩),
      tikhonovOp F G α β_t w_t (-1), rfl, ?_⟩
    rw [tikhonovOp_apply]
    simp [F, G, α, β_t, w_t]
  have hres1 : resolvent A γ_t (-(1 / 4 : ℝ)) = -(1 / 4 : ℝ) := by
    symm
    refine (hA.eq_resolvent_iff_mem (by norm_num : (0 : ℝ) < γ_t)).mpr ?_
    rw [mem_convexNormalCone_iff]
    refine ⟨by norm_num, fun y _ ↦ ?_⟩
    simp
  have hv2_val : ikmV A F G α β_t w_t (fun _ ↦ γ_t) τ θ δ w_t w_t 2 = -(1 / 4 : ℝ) := by
    rw [ikmV_succ_eq_of_one_le (hk := le_rfl)]
    have hz1_val : ikmZ A F G α β_t w_t (fun _ ↦ γ_t) τ θ δ w_t w_t 1 = 0 := by
      rw [ikmZ_eq_of_one_le (hk := le_rfl)]
      simp [ikmV_one, τ, w_t]
    rw [hz1_val]
    have hfb0 : fbStep A F G α β_t γ_t w_t 0 = -(1 / 4 : ℝ) := by
      rw [fbStep_apply]
      have harg : (0 : ℝ) - γ_t • tikhonovOp F G α β_t w_t 0 = -(1 / 4 : ℝ) := by
        rw [tikhonovOp_apply]
        simp [F, G, α, β_t, γ_t, w_t]
      rw [harg, hres1]
    rw [hfb0]
    simp [θ, δ]
  have hK1 : K_t = 1 := by
    refine le_antisymm ?_ ?_
    · refine Nat.sInf_le ⟨le_rfl, ?_⟩
      have hz1_val : ikmZ A F G α β_t w_t (fun _ ↦ γ_t) τ θ δ w_t w_t 1 = 0 := by
        rw [ikmZ_eq_of_one_le (hk := le_rfl)]
        simp [ikmV_one, τ, w_t]
      rw [hv2_val, hz1_val]
      norm_num [ε_t]
    · exact one_le_ikmStoppingTime_of_exists (h := ⟨1, le_rfl, by
        have hz1_val : ikmZ A F G α β_t w_t (fun _ ↦ γ_t) τ θ δ w_t w_t 1 = 0 := by
          rw [ikmZ_eq_of_one_le (hk := le_rfl)]
          simp [ikmV_one, τ, w_t]
        rw [hv2_val, hz1_val]
        norm_num [ε_t]⟩)
  have hrhs : rhs_paper = 5 / 16 := by
    dsimp only [rhs_paper]
    rw [tikhonovLip_def]
    dsimp only [γ_t, α, β_t, ε_t]
    norm_num
  have hw_next_val : w_next = -(1 / 4 : ℝ) := by
    dsimp only [w_next]
    rw [hK1]
    exact hv2_val
  have hz_K_val : z_K = 0 := by
    dsimp only [z_K]
    rw [hK1, ikmZ_eq_of_one_le (hk := le_rfl)]
    simp [ikmV_one, τ, w_t]
  refine ⟨hA, hA_dom, hS0_ne, hK1, hrhs, ?_, ?_⟩
  · rw [hw_next_val, hu_bar, hrhs]
    norm_num
  · rw [hz_K_val, hu_bar, hrhs]
    norm_num

/-- **Counterexample to `\label{th:MainInexact}` under degenerate relaxation
($\underline{\theta} = 0$)**:
Assumption `\label{ass:parameters}` only specifies $\theta_k \in [0, 1]$ with
$\underline{\theta} \le \theta_k \le \bar{\theta}$, allowing $\underline{\theta} = 0$. Taking
$\mathcal{H} = \mathbb{R}$, $A = \mathrm{N}_{[-2, 2]}$, $F = 0$, $G = 0$, $\alpha = 1$,
$\beta = 0$, $w = 0$, $\gamma_k \equiv 1$, $\tau_k \equiv 0$, $\theta_k = \frac{1}{(k + 2)^2}$,
and $\delta_k \equiv 0$ satisfies all standing assumptions (including bounded $\mathrm{dom}(A) =
[-2, 2]$ and $\mathcal{S}_0 = [-2, 2] \ne \emptyset$), $(\theta_k \delta_k) \in \ell^2_+$, and
Assumptions `\label{ass:parameters}` and `\label{ass:parameterineq}`, yet $v^k \ge \frac{1}{2}$ for
all $k$ while $\bar{u} = 0$, so $\sum_{k=0}^\infty \|v^k - \bar{u}\|^2 = \infty$ and
$v^k \not\to \bar{u}$. -/
theorem erratum_th_MainInexact_degenerate_theta_counterexample :
    let A : ℝ → Set ℝ := convexNormalCone (Icc (-2 : ℝ) 2)
    let F : ℝ → ℝ := fun _ ↦ 0
    let G : ℝ → ℝ := fun _ ↦ 0
    let α : ℝ := 1
    let β : ℝ := 0
    let w : ℝ := 0
    let γ : ℕ → ℝ := fun _ ↦ 1
    let τ : ℕ → ℝ := fun _ ↦ 0
    let θ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2) ^ 2
    let δ : ℕ → ℝ := fun _ ↦ 0
    let v := ikmV A F G α β w γ τ θ δ 1 1
    let u_bar := auxSol A F G α β w
    IsMaximalMonotone A ∧
      Bornology.IsBounded (effectiveDomain A) ∧
      (lowerSolSet A F).Nonempty ∧
      (∀ k, 0 ≤ θ k ∧ θ k ≤ 1 / 4) ∧
      Monotone τ ∧
      (∀ k, 1 ≤ k → ikmParamIneq α 0 0 β γ τ θ k ≤ 0) ∧
      Summable (fun k ↦ ‖θ k • δ k‖ ^ 2) ∧
      u_bar = 0 ∧
      (∀ k, (1 / 2 : ℝ) ≤ v k) ∧
      ¬ Summable (fun k ↦ ‖v k - u_bar‖ ^ 2) := by
  intro A F G α β w γ τ θ δ v u_bar
  have hA : IsMaximalMonotone A :=
    isMaximalMonotone_convexNormalCone ⟨0, by norm_num⟩ isClosed_Icc (convex_Icc (-2 : ℝ) 2)
  have hA_dom : Bornology.IsBounded (effectiveDomain A) :=
    (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).2 ⟨2, by
      rintro x ⟨y, hy⟩
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      exact abs_le.mpr hy.1⟩
  have hS0_ne : (lowerSolSet A F).Nonempty :=
    ⟨0, mem_lowerSolSet_iff.mpr
      (mem_convexNormalCone_iff.mpr ⟨by norm_num, fun y _ ↦ by simp [F]⟩)⟩
  have hF_mono : IsMonotoneOperator F := fun _ _ ↦ by simp [F]
  have hF_lip : LipschitzWith 0 F := LipschitzWith.const' 0
  have hG_mono : IsMonotoneOperator G := fun _ _ ↦ by simp [G]
  have hG_lip : LipschitzWith 0 G := LipschitzWith.const' 0
  have hu_bar : u_bar = 0 := by
    symm
    refine (eq_auxSol_iff hA hF_mono hF_lip hG_mono hG_lip zero_lt_one le_rfl).mpr ?_
    rw [mem_zeroSet_iff, mem_opAdd_iff]
    refine ⟨0, mem_convexNormalCone_iff.mpr ⟨by norm_num, fun y _ ↦ by simp⟩, 0, ?_, add_zero 0⟩
    rw [mem_ofFun_iff, tikhonovOp_apply]
    simp [F, G, w]
  have hθ_bounds : ∀ k, 0 ≤ θ k ∧ θ k ≤ 1 / 4 := fun k ↦ by
    dsimp only [θ]
    refine ⟨by positivity, ?_⟩
    have h2 : (4 : ℝ) ≤ ((k : ℝ) + 2) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) h2
  have hparam : ∀ k, 1 ≤ k → ikmParamIneq α 0 0 β γ τ θ k ≤ 0 := fun k _ ↦ by
    rw [ikmParamIneq_def, ikmQ_def, ikmLambda_def, ikmLambda_def]
    dsimp only [τ]
    have hQ : 0 ≤ 1 - θ k + 2 * θ k * fbContractionRate α (tikhonovLip 0 0 α β) (γ k) ^ 2 := by
      have h1 := (hθ_bounds k).1
      have h2 := (hθ_bounds k).2
      have hsq := sq_nonneg (fbContractionRate α (tikhonovLip 0 0 α β) (γ k))
      nlinarith
    have hlam : 0 ≤ (1 - θ (k - 1)) / θ (k - 1) := by
      have h1 := (hθ_bounds (k - 1)).1
      have h2 := (hθ_bounds (k - 1)).2
      exact div_nonneg (by linarith) h1
    simp only [mul_zero, add_zero, sub_zero, mul_one, zero_sub, neg_nonpos]
    exact mul_nonneg hQ hlam
  have hfb0 : ∀ z : ℝ, fbStep A F G α β 1 w z = 0 := fun z ↦ by
    rw [fbStep_apply]
    have harg : z - (1 : ℝ) • tikhonovOp F G α β w z = 0 := by
      rw [tikhonovOp_apply]
      simp [F, G, α, β, w]
    rw [harg]
    symm
    exact (hA.eq_resolvent_iff_mem zero_lt_one).mpr
      (mem_convexNormalCone_iff.mpr ⟨by norm_num, fun y _ ↦ by simp⟩)
  have hv_succ : ∀ k : ℕ, 1 ≤ k → v (k + 1) = (1 - θ k) * v k := fun k hk ↦ by
    dsimp only [v]
    rw [ikmV_succ_eq_of_one_le (k := k) (hk := hk)]
    have hz_eq : ikmZ A F G α β w γ τ θ δ 1 1 k = ikmV A F G α β w γ τ θ δ 1 1 k := by
      rw [ikmZ_eq_of_one_le (k := k) (hk := hk)]
      simp [τ]
    rw [hz_eq]
    change (1 - θ k) • ikmV A F G α β w γ τ θ δ 1 1 k +
        θ k • (fbStep A F G α β (γ k) w (ikmV A F G α β w γ τ θ δ 1 1 k) + δ k) =
      (1 - θ k) * ikmV A F G α β w γ τ θ δ 1 1 k
    have hγ1 : γ k = 1 := rfl
    rw [hγ1, hfb0]
    simp [δ]
  have hv_eq : ∀ k : ℕ, 1 ≤ k →
      v k = (2 / 3 : ℝ) * (((k : ℝ) + 2) / ((k : ℝ) + 1)) := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero =>
      rw [show v (1 + 0) = 1 from ikmV_one A F G α β w γ τ θ δ 1 1]
      norm_num
    | succ m ih =>
      have hkm1 : 1 ≤ m + 1 := Nat.succ_pos m
      have ihm := ih hkm1
      rw [hv_succ (m + 1) hkm1, ihm]
      dsimp only [θ]
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
      have hm3 : (m : ℝ) + 3 ≠ 0 := by positivity
      push_cast
      field_simp [hm1, hm2, hm3]
      ring
  have hv_ge_half : ∀ k : ℕ, (1 / 2 : ℝ) ≤ v k := fun k ↦ by
    cases k with
    | zero =>
      rw [show v 0 = 1 from ikmV_zero A F G α β w γ τ θ δ 1 1]
      norm_num
    | succ k =>
      rw [hv_eq (k + 1) (Nat.succ_pos k)]
      have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 2 := by linarith
      have h2 : (1 / 2 : ℝ) ≤ (2 / 3 : ℝ) * 1 := by norm_num
      have h3 : (1 : ℝ) ≤ (((k + 1 : ℕ) : ℝ) + 2) / (((k + 1 : ℕ) : ℝ) + 1) := by
        rw [one_le_div (by positivity)]
        linarith
      nlinarith
  refine ⟨hA, hA_dom, hS0_ne, hθ_bounds, monotone_const, hparam, by simp [δ], hu_bar,
    hv_ge_half, fun hsum ↦ ?_⟩
  have hlim := hsum.tendsto_atTop_zero
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hlim (1 / 4) (by norm_num)
  have hd := hK K le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _), hu_bar, sub_zero, Real.norm_eq_abs,
    sq_abs] at hd
  have hhalf : 1 / 2 ≤ v K := hv_ge_half K
  have hsq : 1 / 4 ≤ v K ^ 2 := by nlinarith
  linarith

/-- **Failure of $Q_k < 1$ when $L_{\alpha,\beta} \ge \sqrt{2}\alpha$**:
whenever $L_F + \beta L_G + \alpha \ge \sqrt{2}\alpha$ (for instance $\alpha = 1, L_F = 1, L_G = 0,
\beta = 0$), we have $2 q(\alpha, L_{\alpha,\beta}, \gamma)^2 \ge 1$ and hence $Q_k \ge 1$ for
every step size $\gamma \in \mathbb{R}$ and every $\theta_k > 0$. -/
theorem erratum_ikmQ_ge_one_counterexample :
    ∀ γ θ_val : ℝ, 0 < θ_val →
      1 ≤ 1 - θ_val + 2 * θ_val * fbContractionRate 1 (tikhonovLip 1 0 1 0) γ ^ 2 := by
  intro γ θ_val hθ
  have hL : (1 : ℝ) ≤ tikhonovLip 1 0 1 0 := le_tikhonovLip 1 0 1 le_rfl
  rw [fbContractionRate_sq zero_le_one hL γ]
  have hL_val : tikhonovLip 1 0 1 0 = 2 := by
    rw [tikhonovLip_def]
    norm_num
  rw [hL_val]
  have hsq : 1 ≤ 2 * (1 - γ * (2 * 1 - γ * 2 ^ 2)) := by
    nlinarith [sq_nonneg (2 * γ - 1), sq_nonneg γ]
  have hnonneg : 0 ≤ θ_val * (2 * (1 - γ * (2 * 1 - γ * 2 ^ 2)) - 1) :=
    mul_nonneg hθ.le (sub_nonneg.mpr hsq)
  linarith

/-- **Counterexample to outer convergence without $\beta_t \to 0$ (`Theorem 2`, Section 4.2)**:
on $\mathcal{H} = \mathbb{R}^2$ with $A = \mathrm{N}_{[-1, 1]^2}$, $F(x_1, x_2) = (x_1, 0)$,
$G(x_1, x_2) = (x_1 + 1, x_2)$, $\alpha = 1$, $\beta_t \equiv 1$, $\varepsilon_t \equiv 0$,
$\gamma_t \equiv \frac{1}{3}$, $\theta \equiv 1$, $\tau \equiv 0$, $\delta \equiv 0$, and
$w^0 = (0, 0)$, all of Standing Assumption 1 and the literal slow-control conditions
$(\beta_t) \notin \ell^1_+(\mathbb{N})$ and $\mathtt{e}_t / \beta_t \to 0$ hold, yet
$w^t = (-\frac{1}{2} + \frac{1}{2} \cdot 3^{-t}, 0) \to (-\frac{1}{2}, 0) \notin
  \mathcal{S}_1 = \{(0, 0)\}$. -/
theorem erratum_outer_slowcontrol_counterexample :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Icc (-1 : ℝ) 1 ∧ x 1 ∈ Icc (-1 : ℝ) 1}
    let A : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) := convexNormalCone X
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ !₂[x 0, 0]
    let G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ !₂[x 0 + 1, x 1]
    let α : ℝ := 1
    let β : ℕ → ℝ := fun _ ↦ 1
    let ε : ℕ → ℝ := fun _ ↦ 0
    let w := ikmOuterW A F G α β ε (fun _ _ ↦ 1 / 3) (fun _ _ ↦ 0) (fun _ _ ↦ 1) (fun _ _ ↦ 0) 0
    IsMaximalMonotone A ∧
      Bornology.IsBounded (effectiveDomain A) ∧
      (lowerSolSet A F).Nonempty ∧
      IsMonotoneOperator F ∧
      LipschitzWith 1 F ∧
      IsStronglyMonotoneOperator 1 G ∧
      LipschitzWith 1 G ∧
      ¬ Summable β ∧
      Tendsto (fun t ↦ ε t / β t) atTop (𝓝 0) ∧
      upperSolSet A F G = {0} ∧
      Tendsto w atTop (𝓝 (!₂[-1 / 2, 0] : EuclideanSpace ℝ (Fin 2))) ∧
      (!₂[-1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) ∉ upperSolSet A F G := by
  intro X A F G α β ε w
  have hX_ne : X.Nonempty := ⟨0, by simp [X]⟩
  have hX_closed : IsClosed X :=
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))
  have hX_conv : Convex ℝ X := fun x hx y hy a b ha hb hab ↦ by
    simp only [Set.mem_ofPred_eq, mem_Icc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      X] at hx hy ⊢
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  have hA : IsMaximalMonotone A := isMaximalMonotone_convexNormalCone hX_ne hX_closed hX_conv
  have hA_dom : Bornology.IsBounded (effectiveDomain A) := by
    refine (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))).2 ⟨2, ?_⟩
    rintro x ⟨v, hv⟩
    have hxX : x ∈ X := hv.1
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      have h0 : x 0 ^ 2 ≤ 1 := by nlinarith [hxX.1.1, hxX.1.2]
      have h1 : x 1 ^ 2 ≤ 1 := by nlinarith [hxX.2.1, hxX.2.2]
      linarith
    nlinarith [norm_nonneg x]
  have hS0_ne : (lowerSolSet A F).Nonempty := by
    refine ⟨0, mem_lowerSolSet_iff.mpr
      (mem_convexNormalCone_iff.mpr ⟨by simp [X], fun y _ ↦ ?_⟩)⟩
    have hF0 : F 0 = 0 := by
      ext i
      fin_cases i <;> simp [F]
    rw [hF0, neg_zero, inner_zero_left]
  have hF_mono : IsMonotoneOperator F := fun x y ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, PiLp.sub_apply, F,
      Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, mul_zero, add_zero]
    exact mul_self_nonneg _
  have hF_lip : LipschitzWith 1 F := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    have hsq : ‖F x - F y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq (F x - F y), EuclideanSpace.norm_sq_eq (x - y)]
      simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, F,
        Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      exact le_add_of_nonneg_right (sq_nonneg _)
    nlinarith [norm_nonneg (F x - F y), norm_nonneg (x - y)]
  have hG_strong : IsStronglyMonotoneOperator 1 G := fun x y ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq (x - y)]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs,
      sq_abs, G, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    ring_nf
    exact le_rfl
  have hG_lip : LipschitzWith 1 G := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    have hsq : ‖G x - G y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq (G x - G y), EuclideanSpace.norm_sq_eq (x - y)]
      simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, G,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring_nf
      exact le_rfl
    nlinarith [norm_nonneg (G x - G y), norm_nonneg (x - y)]
  have hnot_sum : ¬ Summable β := by
    intro hsum
    have h0 := hsum.tendsto_atTop_zero
    have h1 : Tendsto β atTop (𝓝 1) := tendsto_const_nhds
    have h01 : (1 : ℝ) = 0 := tendsto_nhds_unique h1 h0
    norm_num at h01
  have hratio : Tendsto (fun t ↦ ε t / β t) atTop (𝓝 0) := by
    simp [ε, β]
  have hS1 : upperSolSet A F G = {0} := by
    ext x
    rw [mem_upperSolSet_iff, mem_lowerSolSet_iff, mem_convexNormalCone_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hxX, hviF⟩, hviG⟩
      simp only [Set.mem_ofPred_eq, mem_Icc, X] at hxX
      have hx0 : x 0 = 0 := by
        have hy_mem : (!₂[0, x 1] : EuclideanSpace ℝ (Fin 2)) ∈ X := by
          simp [X, hxX.2]
        have h0 := hviF !₂[0, x 1] hy_mem
        rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
        simp only [star_trivial, dotProduct, Fin.sum_univ_two, PiLp.neg_apply, PiLp.sub_apply,
          F, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
        nlinarith
      have hx1 : x 1 = 0 := by
        have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ lowerSolSet A F := by
          rw [mem_lowerSolSet_iff, mem_convexNormalCone_iff]
          exact ⟨by simp [X], fun y _ ↦ by
            rw [EuclideanSpace.inner_eq_star_dotProduct]
            simp only [star_trivial, dotProduct, Fin.sum_univ_two, PiLp.neg_apply, PiLp.sub_apply,
              PiLp.zero_apply, F, Matrix.cons_val_zero, Matrix.cons_val_one]
            norm_num⟩
        have h0 := hviG 0 h0_mem
        rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
        simp only [star_trivial, dotProduct, Fin.sum_univ_two, PiLp.sub_apply, PiLp.zero_apply,
          G, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
        rw [hx0] at h0
        nlinarith
      ext i
      fin_cases i
      · exact hx0
      · exact hx1
    · rintro rfl
      refine ⟨⟨by simp [X], fun y _ ↦ ?_⟩, fun y hy ↦ ?_⟩
      · rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, dotProduct, Fin.sum_univ_two, PiLp.neg_apply, PiLp.sub_apply,
          PiLp.zero_apply, F, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
      · rw [mem_lowerSolSet_iff, mem_convexNormalCone_iff] at hy
        have hy0 : y 0 = 0 := by
          have hy_mem : (!₂[0, y 1] : EuclideanSpace ℝ (Fin 2)) ∈ X := ⟨by simp, hy.1.2⟩
          have h0 := hy.2 !₂[0, y 1] hy_mem
          rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
          simp only [star_trivial, dotProduct, Fin.sum_univ_two, PiLp.neg_apply, PiLp.sub_apply,
            F, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
          nlinarith
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, dotProduct, Fin.sum_univ_two, PiLp.sub_apply, PiLp.zero_apply,
          G, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hy0]
        norm_num
  have hres_third : ∀ a b : ℝ, a ∈ Icc (-1 : ℝ) 1 → b ∈ Icc (-1 : ℝ) 1 →
      resolvent A (1 / 3) !₂[a, b] = !₂[a, b] := fun a b ha hb ↦ by
    symm
    refine (hA.eq_resolvent_iff_mem (by norm_num : (0 : ℝ) < 1 / 3)).mpr ?_
    rw [mem_convexNormalCone_iff]
    refine ⟨⟨ha, hb⟩, fun y _ ↦ ?_⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp
  have hw_formula : ∀ t : ℕ, w t = !₂[-1 / 2 + (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ t, 0] := fun t ↦ by
    induction t with
    | zero =>
      ext i
      fin_cases i <;> dsimp [w]; norm_num
    | succ t ih =>
      dsimp only [w]
      rw [ikmOuterW_succ]
      change ikmV A F G α (β t) (w t) (fun _ ↦ 1 / 3) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0)
        (w t) (w t)
        (ikmStoppingTime A F G α (β t) (w t) (fun _ ↦ 1 / 3) (fun _ ↦ 0) (fun _ ↦ 1)
          (fun _ ↦ 0) (w t) (w t) (ε t) + 1) =
        !₂[-1 / 2 + (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ (t + 1), 0]
      have harg_mem : ((-1 / 2 + (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ (t + 1)) : ℝ) ∈ Icc (-1 : ℝ) 1 := by
        have hp1 : (0 : ℝ) < (1 / 3 : ℝ) ^ (t + 1) := by positivity
        have hp2 : (1 / 3 : ℝ) ^ (t + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        exact ⟨by linarith, by linarith⟩
      have hfb_any : ∀ z : EuclideanSpace ℝ (Fin 2), z 1 = 0 →
          fbStep A F G α (β t) (1 / 3) (w t) z =
            !₂[-1 / 2 + (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ (t + 1), 0] := fun z hz1 ↦ by
        rw [fbStep_apply]
        have harg : z - (1 / 3 : ℝ) • tikhonovOp F G α (β t) (w t) z =
            !₂[-1 / 2 + (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ (t + 1), 0] := by
          rw [ih, PiLp.ext_iff]
          rintro ⟨_ | _ | _, isLt⟩
          · rw [show (⟨0, isLt⟩ : Fin 2) = 0 from rfl]
            rw [tikhonovOp_apply]
            simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.add_apply,
              F, G, α, β, Matrix.cons_val_zero]
            ring
          · rw [show (⟨0 + 1, isLt⟩ : Fin 2) = 1 from rfl]
            rw [tikhonovOp_apply]
            simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.add_apply,
              F, G, α, β, hz1, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            ring
          · omega
        rw [harg]
        exact hres_third _ _ harg_mem ⟨by norm_num, by norm_num⟩
      have hwt1 : w t 1 = 0 := by
        rw [ih]
        rfl
      have hfb_wt : fbStep A F G α (β t) (1 / 3) (w t) (w t) =
          !₂[-1 / 2 + (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ (t + 1), 0] := hfb_any (w t) hwt1
      have hv_step : ∀ k : ℕ, 1 ≤ k →
          ikmV A F G α (β t) (w t) (fun _ ↦ 1 / 3) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0)
            (w t) (w t) (k + 1) =
            !₂[-1 / 2 + (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ (t + 1), 0] := fun k hk ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
        induction m with
        | zero =>
          rw [ikmV_succ_eq_of_one_le (k := 1) (hk := le_rfl)]
          have hz1 : ikmZ A F G α (β t) (w t) (fun _ ↦ 1 / 3) (fun _ ↦ 0) (fun _ ↦ 1)
              (fun _ ↦ 0) (w t) (w t) 1 = w t := by
            rw [ikmZ_eq_of_one_le (k := 1) (hk := le_rfl)]
            simp [ikmV_one]
          rw [hz1, hfb_wt]
          simp only [sub_self, zero_smul, zero_add, add_zero, one_smul]
        | succ m ihm =>
          have hkm1 : 1 ≤ m + 1 := Nat.succ_pos m
          have hprev := ihm hkm1
          rw [ikmV_succ_eq_of_one_le (k := m + 1 + 1) (hk := hk)]
          have hzk : ikmZ A F G α (β t) (w t) (fun _ ↦ 1 / 3) (fun _ ↦ 0) (fun _ ↦ 1)
              (fun _ ↦ 0) (w t) (w t) (m + 1 + 1) =
              !₂[-1 / 2 + (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ (t + 1), 0] := by
            rw [ikmZ_eq_of_one_le (k := m + 1 + 1) (hk := hk), hprev]
            simp only [zero_smul, add_zero]
          rw [hzk, hfb_any _ rfl]
          simp only [sub_self, zero_smul, zero_add, add_zero, one_smul]
      have hK1 : 1 ≤ ikmStoppingTime A F G α (β t) (w t) (fun _ ↦ 1 / 3) (fun _ ↦ 0)
          (fun _ ↦ 1) (fun _ ↦ 0) (w t) (w t) (ε t) := by
        refine one_le_ikmStoppingTime_of_exists (h := ⟨(2 : ℕ), by norm_num, ?_⟩)
        rw [hv_step 2 (by norm_num)]
        have hz2 : ikmZ A F G α (β t) (w t) (fun _ ↦ 1 / 3) (fun _ ↦ 0) (fun _ ↦ 1)
            (fun _ ↦ 0) (w t) (w t) 2 =
            !₂[-1 / 2 + (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ (t + 1), 0] := by
          rw [ikmZ_eq_of_one_le (k := 2) (hk := by norm_num), hv_step 1 le_rfl]
          simp only [zero_smul, add_zero]
        rw [hz2]
        simp [ε]
      exact hv_step _ hK1
  have hw_lim : Tendsto w atTop (𝓝 (!₂[-1 / 2, 0] : EuclideanSpace ℝ (Fin 2))) := by
    have hpow : Tendsto (fun t : ℕ ↦ -1 / 2 + (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ t)
        atTop (𝓝 (-1 / 2 + (1 / 2 : ℝ) * 0)) :=
      tendsto_const_nhds.add
        (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)))
    rw [mul_zero, add_zero] at hpow
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
      (tendsto_iff_norm_sub_tendsto_zero.mp hpow)
    rw [hw_formula t]
    have hnorm : ‖(!₂[-1 / 2 + (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ t, 0] : EuclideanSpace ℝ (Fin 2)) -
        !₂[-1 / 2, 0]‖ =
        ‖(-1 / 2 + (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ t) - (-1 / 2)‖ := by
      have hsq : ‖(!₂[-1 / 2 + (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ t, 0] : EuclideanSpace ℝ (Fin 2)) -
          !₂[-1 / 2, 0]‖ ^ 2 =
          ‖(-1 / 2 + (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ t) - (-1 / 2)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
          Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      nlinarith [norm_nonneg
        ((!₂[-1 / 2 + (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ t, 0] : EuclideanSpace ℝ (Fin 2)) -
          !₂[-1 / 2, 0]),
        norm_nonneg ((-1 / 2 + (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ t) - (-1 / 2))]
    exact hnorm.le
  have hnot_mem : (!₂[-1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) ∉ upperSolSet A F G := by
    rw [hS1, Set.mem_singleton_iff]
    intro heq
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq
    norm_num at h0
  exact ⟨hA, hA_dom, hS0_ne, hF_mono, hF_lip, hG_strong, hG_lip, hnot_sum, hratio, hS1,
    hw_lim, hnot_mem⟩

end ErrataCounterexamples

end Papers.arxiv_2508_20872
