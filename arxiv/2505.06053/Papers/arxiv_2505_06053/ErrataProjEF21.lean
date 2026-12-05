module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rustem Islamov, Yarden As, Ilyas Fatkhullin,
   "Safe-EF: Error Feedback for Nonsmooth Constrained Optimization", arXiv:2505.06053 (v1),
   https://arxiv.org/abs/2505.06053v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06053.ProjectedEF21
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# Errata Counterexamples for Appendix C Theorem C.1 (`Projected-EF21`)

Shared real/Euclidean counterexample helpers and formal counterexamples on genuine carriers (`ℝ`,
`EuclideanSpace ℝ (Fin 2)`, `EF21State`) for the statement discrepancies in Appendix C Theorem C.1
(`\label{thm:Proj_EF21}`, `main.tex:683–689, 728–756`) of `arXiv:2505.06053v1`:

1. **Common counterexample helpers (`CommonHelpers`)**: `ext_fin_two`, `single_zero_apply`, the
   scalar sign subgradient oracle `absSubgradReal` for `|·|` on `ℝ` (`isConvexSubgradOracle_abs`,
   `isConvexSubgradOracle_abs_add_const`, `hasBoundedSubgradOracle_abs`), and exponential
   bounds (`exp_one_ge_five_halves`, `exp_002_gt`, `exp_0033_lt`).
2. **Appendix C Theorem C.1 counterexamples (`ProjEF21Counterexamples`)**:
   - `erratum_projEF21_1d_omitted_exp`: 1D counterexample showing the omitted
     $\exp(-\delta T / 4)\Lambda_0$ term is indispensable even when
     $1 < \gamma \Lambda_0 T / R^2$.
   - `erratum_projEF21_2d_avg_init`: 2D counterexample with `topKCompressor 1` showing
     $\|v^0 - \nabla f(x^0)\|^2 = 0$ cannot replace the worker-averaged distortion $V_0$.
   - `erratum_projEF21_omitted_exp_and_avg_init`: combined statement of both parts.
   - `erratum_projEF21_small_lambda0`: 1D counterexample with $0 < \gamma \Lambda_0 T / R_X^2 <
     e^{-1}$ where both the literal Theorem C.1 RHS and naive `_min` RHS are strictly negative.

All declarations live in `namespace Papers.arxiv_2505_06053` under standard Lean axioms.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open Finset BigOperators Optimization
open scoped InnerProductSpace

namespace Papers.arxiv_2505_06053

/-! ### Common Helpers -/

section CommonHelpers

/-- Extensionality for vectors in `EuclideanSpace ℝ (Fin 2)` by coordinates `0` and `1`. -/
theorem ext_fin_two {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by
  ext i; fin_cases i <;> assumption

/-- Coordinate evaluation of the first standard basis vector `EuclideanSpace.single ⟨0, hd⟩ 1`
in `EuclideanSpace ℝ (Fin d)`. -/
theorem single_zero_apply {d : ℕ} (hd : 0 < d) (j : Fin d) :
    (EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin d)) j =
      if j = ⟨0, hd⟩ then 1 else 0 := by
  simp [EuclideanSpace.single, PiLp.single_apply]

/-- Scalar sign subgradient oracle $x \mapsto \mathrm{sign}(x) \in \{-1, 1\}$ for $|\cdot|$ on
$\mathbb{R}$ (with $\mathrm{sign}(0) = 1$). -/
noncomputable def absSubgradReal (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

/-- Definitional unfolding of `absSubgradReal`. -/
theorem absSubgradReal_def (x : ℝ) : absSubgradReal x = if 0 ≤ x then 1 else -1 := by rfl

/-- Evaluation of `absSubgradReal`. -/
@[simp, grind =] theorem absSubgradReal_apply (x : ℝ) :
    absSubgradReal x = if 0 ≤ x then 1 else -1 := by rfl

/-- Every value of `absSubgradReal` has norm `1`. -/
theorem norm_absSubgradReal (x : ℝ) : ‖absSubgradReal x‖ = 1 := by
  rw [absSubgradReal_def, Real.norm_eq_abs]; split_ifs <;> norm_num

/-- `absSubgradReal` is a valid global convex subgradient oracle for `fun x : ℝ ↦ |x|`. -/
theorem isConvexSubgradOracle_abs : IsConvexSubgradOracle (fun x : ℝ ↦ |x|) absSubgradReal := by
  intro x y; dsimp only
  rw [absSubgradReal_def, Real.inner_apply]
  split_ifs with hx
  · rw [abs_of_nonneg hx]; linarith [le_abs_self y]
  · rw [abs_of_neg (not_le.mp hx)]; linarith [neg_le_abs y]

/-- `absSubgradReal` is a convex subgradient oracle for `fun x : ℝ ↦ |x| + a`. -/
theorem isConvexSubgradOracle_abs_add_const (a : ℝ) :
    IsConvexSubgradOracle (fun x : ℝ ↦ |x| + a) absSubgradReal := fun x y ↦ by
  linarith [isConvexSubgradOracle_abs x y]

/-- `absSubgradReal` is a `1`-bounded subgradient oracle on `ℝ`. -/
theorem hasBoundedSubgradOracle_abs : HasBoundedSubgradOracle 1 absSubgradReal := fun x ↦ by
  rw [norm_absSubgradReal]

/-- Numerical lower bound `5 / 2 ≤ Real.exp 1`. -/
theorem exp_one_ge_five_halves : (5 / 2 : ℝ) ≤ Real.exp 1 := by
  linarith [Real.quadratic_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1)]

/-- Numerical lower bound `1.02 < Real.exp 0.02`. -/
theorem exp_002_gt : (1.02 : ℝ) < Real.exp 0.02 := by
  linarith [Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.02)]

/-- Numerical upper bound `Real.exp 0.0033 < 1.004`. -/
theorem exp_0033_lt : Real.exp 0.0033 < (1.004 : ℝ) := by
  linarith [Real.exp_le_one_add_add_sq_div_of_le (x := (0.0033 : ℝ)) (c := (1 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)]

end CommonHelpers

/-! ### Appendix C Theorem C.1 Counterexamples -/

section ProjEF21Counterexamples

/-- Euclidean projection onto $[0, 1] \subseteq \mathbb{R}$. -/
def projUnitInterval (x : ℝ) : ℝ := max 0 (min 1 x)

/-- Definitional unfolding of `projUnitInterval`. -/
theorem projUnitInterval_def (x : ℝ) : projUnitInterval x = max 0 (min 1 x) := by rfl

/-- Evaluation of `projUnitInterval`. -/
@[simp, grind =] theorem projUnitInterval_apply (x : ℝ) :
    projUnitInterval x = max 0 (min 1 x) := by rfl

private lemma inner_proj_Icc_le_zero {a b u z : ℝ} (hab : a ≤ b) (hz : z ∈ Set.Icc a b) :
    (z - max a (min b u)) * (u - max a (min b u)) ≤ 0 := by
  rcases le_total u a with hua | hua
  · rw [min_eq_right (hua.trans hab), max_eq_left hua]; nlinarith [hz.1]
  · rcases le_total u b with hub | hub
    · rw [min_eq_right hub, max_eq_right hua]; ring_nf; exact le_rfl
    · rw [min_eq_left hub, max_eq_right hab]; nlinarith [hz.2]

/-- `projUnitInterval` satisfies `IsEuclideanProjOn (Set.Icc 0 1)`. -/
theorem isEuclideanProjOn_Icc_zero_one :
    IsEuclideanProjOn (Set.Icc (0 : ℝ) 1) projUnitInterval := fun y ↦
  ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, fun z hz ↦ by
    rw [Real.inner_apply, projUnitInterval_def, mul_comm]
    exact inner_proj_Icc_le_zero zero_le_one (u := y) hz⟩

/-- Euclidean projection onto $[-1, 1] \times [0, 1] \subseteq \mathbb{R}^2$. -/
noncomputable def projBoxFin2 (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![max (-1) (min 1 (x 0)), max 0 (min 1 (x 1))]

/-- Definitional unfolding of `projBoxFin2`. -/
theorem projBoxFin2_def (x : EuclideanSpace ℝ (Fin 2)) :
    projBoxFin2 x = WithLp.toLp 2 ![max (-1) (min 1 (x 0)), max 0 (min 1 (x 1))] := by rfl

/-- Coordinate `0` evaluation of `projBoxFin2`. -/
@[simp, grind =] theorem projBoxFin2_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    projBoxFin2 x 0 = max (-1) (min 1 (x 0)) := by rfl

/-- Coordinate `1` evaluation of `projBoxFin2`. -/
@[simp, grind =] theorem projBoxFin2_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    projBoxFin2 x 1 = max 0 (min 1 (x 1)) := by rfl

/-- `projBoxFin2` satisfies `IsEuclideanProjOn` on `[-1, 1] × [0, 1]`. -/
theorem isEuclideanProjOn_boxFin2 :
    IsEuclideanProjOn
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1}
      projBoxFin2 := fun y ↦
  ⟨⟨⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩,
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩, fun z hz ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, projBoxFin2_apply_zero, projBoxFin2_apply_one,
      RCLike.inner_apply, conj_trivial]
    linarith [inner_proj_Icc_le_zero (by norm_num : (-1 : ℝ) ≤ 1) (u := y 0) hz.1,
      inner_proj_Icc_le_zero (zero_le_one : (0 : ℝ) ≤ 1) (u := y 1) hz.2]⟩

/-- Literal initial Lyapunov expression
$\Lambda_0^{\mathrm{lit}} = f(x^0) - f(x_*) + \frac{1}{\sqrt{6} L} \|v^0 - \nabla f(x^0)\|^2$
from Theorem C.1 (`\label{thm:Proj_EF21}`, `main.tex:688`). -/
noncomputable def projEF21LitLyapunov0 {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (n : ℕ) (L : ℝ) (f : Fin n → E → ℝ) (gradF : Fin n → E → E)
    (xStar : E) (s0 : EF21State n E) : ℝ :=
  (distAverage n f s0.x - distAverage n f xStar) +
    (Real.sqrt 6 * L)⁻¹ * ‖ef21AvgEst s0 - (n : ℝ)⁻¹ • ∑ i : Fin n, gradF i s0.x‖ ^ 2

/-- Definitional unfolding of `projEF21LitLyapunov0`. -/
theorem projEF21LitLyapunov0_def {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n : ℕ) (L : ℝ) (f : Fin n → E → ℝ) (gradF : Fin n → E → E) (xStar : E)
    (s0 : EF21State n E) :
    projEF21LitLyapunov0 n L f gradF xStar s0 =
      (distAverage n f s0.x - distAverage n f xStar) +
        (Real.sqrt 6 * L)⁻¹ * ‖ef21AvgEst s0 - (n : ℝ)⁻¹ • ∑ i : Fin n, gradF i s0.x‖ ^ 2 := by
  rfl

/-- **Part (a) of Appendix C Theorem C.1 erratum (`main.tex:683–689, 751–756`)**:
On $\mathcal{X} = [0, 1] \subseteq \mathbb{R}$ ($R_{\mathcal{X}} = 1, n = 1, L = 1, \delta = 1,
C_0 = \mathrm{id}, f_0(x) = 100 x, \gamma = \frac{1}{2\sqrt{6}}, T = 1, x^0 = 1, v_0^0 = 0,
x_* = 0$), all stated hypotheses of Theorem C.1 hold (including $1 < \gamma \Lambda_0 T /
R_{\mathcal{X}}^2$), yet $f(x^1) - f(x_*) = 100$ strictly exceeds the claimed bound
$\frac{R_{\mathcal{X}}^2}{\gamma T}\left(1 + \log\frac{\gamma \Lambda_0 T}{R_{\mathcal{X}}^2}
\right)$ omitting $\exp(-\delta T / 4)\Lambda_0$. -/
theorem erratum_projEF21_1d_omitted_exp :
    let X : Set ℝ := Set.Icc 0 1
    let RX : ℝ := 1
    let L : Fin 1 → ℝ := fun _ ↦ 1
    let f : Fin 1 → ℝ → ℝ := fun _ x ↦ 100 * x
    let gradF : Fin 1 → ℝ → ℝ := fun _ _ ↦ 100
    let δ : ℝ := 1
    let C : Fin 1 → ℝ → ℝ := fun _ ↦ id
    let γ : ℝ := 1 / (2 * Real.sqrt 6)
    let T : ℕ := 1
    let s0 : EF21State 1 ℝ := ⟨1, fun _ ↦ 0⟩
    let xStar : ℝ := 0
    let Λ0 : ℝ := projEF21LitLyapunov0 1 (projEF21QuadMeanL 1 L) f gradF xStar s0
    let s := projEF21Iter 1 γ projUnitInterval C gradF s0
    IsEuclideanProjOn X projUnitInterval ∧
      (∀ i : Fin 1, IsContractiveCompressor δ (C i)) ∧
      (∀ i : Fin 1, IsLSmoothConvexOn X (L i) (f i) (gradF i)) ∧
      s0.x ∈ X ∧ xStar ∈ X ∧
      (∀ x ∈ X, distAverage 1 f xStar ≤ distAverage 1 f x) ∧
      (0 < RX ∧ ∀ x ∈ X, ‖x - xStar‖ ≤ RX) ∧
      (0 < γ ∧ γ ≤ δ / (2 * Real.sqrt 6 * projEF21QuadMeanL 1 L)) ∧
      1 < γ * Λ0 * (T : ℝ) / RX ^ 2 ∧
      (s T).x = 1 ∧
      distAverage 1 f (s T).x - distAverage 1 f xStar = 100 ∧
      RX ^ 2 / (γ * (T : ℝ)) * (1 + Real.log (γ * Λ0 * (T : ℝ) / RX ^ 2)) <
        distAverage 1 f (s T).x - distAverage 1 f xStar := by
  intro X RX L f gradF δ C γ T s0 xStar Λ0 s
  have hL : projEF21QuadMeanL 1 L = 1 := by rw [projEF21QuadMeanL_def]; norm_num [L]
  have hs6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hs6_gt : (2 : ℝ) < Real.sqrt 6 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs6_lt : Real.sqrt 6 < (5 / 2 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hΛ0 : Λ0 = 100 + 10000 / Real.sqrt 6 := by
    rw [show Λ0 = projEF21LitLyapunov0 1 (projEF21QuadMeanL 1 L) f gradF xStar s0 from rfl,
      projEF21LitLyapunov0_def, hL, ef21AvgEst_def]
    simp [distAverage_apply, f, gradF, s0, xStar]
    ring
  have hmul : (1 / (2 * Real.sqrt 6)) * (100 + 10000 / Real.sqrt 6) =
      50 / Real.sqrt 6 + 5000 / 6 := by
    calc (1 / (2 * Real.sqrt 6)) * (100 + 10000 / Real.sqrt 6)
      _ = 50 / Real.sqrt 6 + 5000 / (Real.sqrt 6 * Real.sqrt 6) := by ring
      _ = 50 / Real.sqrt 6 + 5000 / 6 := by rw [Real.mul_self_sqrt (by norm_num)]
  have hA_gt : 1 < γ * Λ0 * (T : ℝ) / RX ^ 2 := by
    rw [hΛ0]; dsimp [γ, T, RX]; push_cast
    have hpos : 0 < 50 / Real.sqrt 6 := by positivity
    nlinarith [hmul]
  have hs1 : (s 1).x = 1 := by
    have hest : ef21AvgEst s0 = 0 := by simp [ef21AvgEst_def, s0]
    change projUnitInterval (s0.x - γ • ef21AvgEst s0) = 1
    simp [hest, s0, projUnitInterval_apply]
  have hgap : distAverage 1 f (s 1).x - distAverage 1 f xStar = 100 := by
    rw [hs1]; simp [distAverage_apply, f, xStar]
  have hA_lt : γ * Λ0 * (T : ℝ) / RX ^ 2 < (860 : ℝ) := by
    rw [hΛ0]; dsimp [γ, T, RX]; push_cast
    have h1 : 50 / Real.sqrt 6 < 25 := by rw [div_lt_iff₀ hs6_pos]; linarith
    linarith [hmul]
  have hexp8 : (860 : ℝ) < Real.exp 8 := by
    have hpow : (860 : ℝ) < (5 / 2 : ℝ) ^ 8 := by norm_num
    have hexp_pow : (5 / 2 : ℝ) ^ 8 ≤ (Real.exp 1) ^ 8 :=
      pow_le_pow_left₀ (by norm_num) exp_one_ge_five_halves 8
    have h8 : (Real.exp 1) ^ 8 = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hlog : Real.log (γ * Λ0 * (T : ℝ) / RX ^ 2) < 8 :=
    (Real.log_lt_log (zero_lt_one.trans hA_gt) (hA_lt.trans hexp8)).trans_eq (Real.log_exp 8)
  have hcoeff : RX ^ 2 / (γ * (T : ℝ)) < 5 := by
    dsimp [RX, γ, T]; push_cast
    have heq : (1 : ℝ) ^ 2 / (1 / (2 * Real.sqrt 6) * 1) = 2 * Real.sqrt 6 := by
      field_simp [hs6_pos.ne']
    rw [heq]; linarith
  have hrhs_lt : RX ^ 2 / (γ * (T : ℝ)) * (1 + Real.log (γ * Λ0 * (T : ℝ) / RX ^ 2)) < 100 := by
    have hpos : 0 < 1 + Real.log (γ * Λ0 * (T : ℝ) / RX ^ 2) := by linarith [Real.log_pos hA_gt]
    have hlt : 1 + Real.log (γ * Λ0 * (T : ℝ) / RX ^ 2) < 9 := by linarith
    linarith [mul_lt_mul' hcoeff.le hlt hpos.le (by norm_num)]
  refine ⟨isEuclideanProjOn_Icc_zero_one, fun _ ↦ isContractiveCompressor_id, ?_,
    ⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩, ?_, ⟨zero_lt_one, ?_⟩,
    ⟨by positivity, ?_⟩, hA_gt, hs1, hgap, by linarith⟩
  · intro _
    refine ⟨zero_le_one, fun x _ y _ ↦ ?_, fun x _ y _ ↦ ?_, fun x _ y _ ↦ ?_⟩
    · simp [gradF, L, abs_nonneg]
    · simp [f, gradF]; linarith
    · simp [f, gradF, L]; nlinarith [sq_nonneg (y - x)]
  · intro x hx; simp [distAverage_apply, f, xStar]; linarith [hx.1]
  · intro x hx
    rw [show x - xStar = x by simp [xStar], Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hx.1], hx.2⟩
  · rw [hL, mul_one]

/-- **Part (b) of Appendix C Theorem C.1 erratum (`main.tex:683–689, 728–756`)**:
On $\mathcal{X} = [-1, 1] \times [0, 1] \subseteq \mathbb{R}^2$ ($n = 2$,
$R_{\mathcal{X}} = \sqrt{5}$, $\mathcal{C}_i = \mathrm{Top}\text{-}1$, $\delta = 1/2$, $T = 2$,
$f_0(x) = x_0^2 / 2 + 100 x_0 + 1000 x_1$, $f_1(x) = 100 x_0 + 1000 x_1$, $x^0 = (1, 0)$,
$v_0^0 = \nabla f_0(x^0) + (10000, -10001)$, $v_1^0 = \nabla f_1(x^0) + (-10000, 10001)$,
$x_* = (-1, 0)$), all hypotheses of Theorem C.1 hold and $\|v^0 - \nabla f(x^0)\| = 0$
(giving $\Lambda_0^{\mathrm{lit}} = 200$ and $1 < \gamma \Lambda_0^{\mathrm{lit}} T /
R_{\mathcal{X}}^2$), yet $x^2 = (1, 1)$ and $f(x^2) - f(x_*) = 1200$ strictly exceeds both the
literal RHS and $\exp(-\delta T / 4)\Lambda_0^{\mathrm{lit}} + \mathrm{RHS}$. -/
theorem erratum_projEF21_2d_avg_init :
    let X : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1}
    let RX : ℝ := Real.sqrt 5
    let L : Fin 2 → ℝ := ![1, 0]
    let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦
      if i = 0 then (x 0) ^ 2 / 2 + 100 * x 0 + 1000 * x 1 else 100 * x 0 + 1000 * x 1
    let gradF : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun i x ↦
      if i = 0 then WithLp.toLp 2 ![x 0 + 100, 1000] else WithLp.toLp 2 ![100, 1000]
    let δ : ℝ := 1 / 2
    let C : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ topKCompressor 1
    let γ : ℝ := 1 / (4 * Real.sqrt 3)
    let T : ℕ := 2
    let s0 : EF21State 2 (EuclideanSpace ℝ (Fin 2)) :=
      ⟨WithLp.toLp 2 ![1, 0],
        fun i ↦ if i = 0 then WithLp.toLp 2 ![10101, -9001] else WithLp.toLp 2 ![-9900, 11001]⟩
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    let Λ0 : ℝ := projEF21LitLyapunov0 2 (projEF21QuadMeanL 2 L) f gradF xStar s0
    let s := projEF21Iter 2 γ projBoxFin2 C gradF s0
    IsEuclideanProjOn X projBoxFin2 ∧
      (∀ i : Fin 2, IsContractiveCompressor δ (C i)) ∧
      (∀ i : Fin 2, IsLSmoothConvexOn X (L i) (f i) (gradF i)) ∧
      s0.x ∈ X ∧ xStar ∈ X ∧
      (∀ x ∈ X, distAverage 2 f xStar ≤ distAverage 2 f x) ∧
      (0 < RX ∧ ∀ x ∈ X, ‖x - xStar‖ ≤ RX) ∧
      (0 < γ ∧ γ ≤ δ / (2 * Real.sqrt 6 * projEF21QuadMeanL 2 L)) ∧
      ‖ef21AvgEst s0 - (2 : ℝ)⁻¹ • ∑ i : Fin 2, gradF i s0.x‖ = 0 ∧
      Λ0 = 200 ∧
      1 < γ * Λ0 * (T : ℝ) / RX ^ 2 ∧
      (s T).x = WithLp.toLp 2 ![1, 1] ∧
      distAverage 2 f (s T).x - distAverage 2 f xStar = 1200 ∧
      RX ^ 2 / (γ * (T : ℝ)) * (1 + Real.log (γ * Λ0 * (T : ℝ) / RX ^ 2)) <
        distAverage 2 f (s T).x - distAverage 2 f xStar ∧
      Real.exp (-δ * (T : ℝ) / 4) * Λ0 +
          RX ^ 2 / (γ * (T : ℝ)) * (1 + Real.log (γ * Λ0 * (T : ℝ) / RX ^ 2)) <
        distAverage 2 f (s T).x - distAverage 2 f xStar := by
  intro X RX L f gradF δ C γ T s0 xStar Λ0 s
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hC : ∀ i : Fin 2, IsContractiveCompressor δ (C i) := fun _ ↦ by
    simpa [δ, C] using
      isContractiveCompressor_topKCompressor (d := 2) (K := 1) le_rfl (by norm_num)
  have hf : ∀ i : Fin 2, IsLSmoothConvexOn X (L i) (f i) (gradF i) := by
    intro i; fin_cases i
    · change IsLSmoothConvexOn X (L 0) (f 0) (gradF 0)
      refine ⟨by simp [L], fun x _ y _ ↦ ?_, fun x _ y _ ↦ ?_, fun x _ y _ ↦ ?_⟩
      · have hsq : ‖gradF 0 x - gradF 0 y‖ ^ 2 ≤ (1 * ‖x - y‖) ^ 2 := by
          rw [one_mul, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
            Fin.sum_univ_two]
          simp [gradF, Real.norm_eq_abs, sq_abs]
          nlinarith [sq_nonneg (x 1 - y 1)]
        simpa [L] using (abs_le_of_sq_le_sq' hsq (by positivity)).2
      · rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp [f, gradF, RCLike.inner_apply]; nlinarith [sq_nonneg (y 0 - x 0)]
      · rw [PiLp.inner_apply, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [L, f, gradF, RCLike.inner_apply, Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (y 1 - x 1)]
    · change IsLSmoothConvexOn X (L 1) (f 1) (gradF 1)
      refine ⟨by simp [L], fun x _ y _ ↦ ?_, fun x _ y _ ↦ ?_, fun x _ y _ ↦ ?_⟩
      · have heq : gradF 1 x - gradF 1 y = 0 :=
          ext_fin_two (by simp [gradF, h10]) (by simp [gradF, h10])
        simp [heq, L]
      · rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [f, gradF, h10]; linarith
      · rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [f, gradF, L, h10]; linarith
  have hs0x : s0.x ∈ X :=
    ⟨⟨by norm_num [s0], by norm_num [s0]⟩, ⟨by norm_num [s0], by norm_num [s0]⟩⟩
  have hxStar : xStar ∈ X :=
    ⟨⟨by norm_num [xStar], by norm_num [xStar]⟩, ⟨by norm_num [xStar], by norm_num [xStar]⟩⟩
  have hmin : ∀ x ∈ X, distAverage 2 f xStar ≤ distAverage 2 f x := fun x hx ↦ by
    simp only [distAverage_apply, Fin.sum_univ_two, f, ↓reduceIte, h10, xStar]
    norm_num; nlinarith [hx.1.1, hx.2.1, sq_nonneg (x 0 + 1)]
  have hRX_bd : ∀ x ∈ X, ‖x - xStar‖ ≤ RX := fun x hx ↦ Real.le_sqrt_of_sq_le <| by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, xStar, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs, sub_neg_eq_add, sub_zero]
    nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]
  have hLbar : projEF21QuadMeanL 2 L = Real.sqrt (1 / 2) := by
    rw [projEF21QuadMeanL_def, Fin.sum_univ_two]; simp [L]
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_lt : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs3_ge : 1 ≤ Real.sqrt 3 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hγL : γ ≤ δ / (2 * Real.sqrt 6 * projEF21QuadMeanL 2 L) := by
    rw [hLbar]
    have hmul : Real.sqrt 6 * Real.sqrt (1 / 2) = Real.sqrt 3 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    have heq : δ / (2 * Real.sqrt 6 * Real.sqrt (1 / 2)) = γ := by
      calc δ / (2 * Real.sqrt 6 * Real.sqrt (1 / 2))
        _ = (1 / 2) / (2 * (Real.sqrt 6 * Real.sqrt (1 / 2))) := by dsimp [δ]; ring
        _ = (1 / 2) / (2 * Real.sqrt 3) := by rw [hmul]
        _ = 1 / (4 * Real.sqrt 3) := by ring
    exact heq.ge
  have herr0 : ‖ef21AvgEst s0 - (2 : ℝ)⁻¹ • ∑ i : Fin 2, gradF i s0.x‖ = 0 := by
    have heq : ef21AvgEst s0 = (2 : ℝ)⁻¹ • ∑ i : Fin 2, gradF i s0.x := by
      rw [ef21AvgEst_def, Fin.sum_univ_two, Fin.sum_univ_two]
      refine ext_fin_two ?_ ?_ <;> norm_num [s0, gradF, h10]
    rw [heq, sub_self, norm_zero]
  have hΛ0 : Λ0 = 200 := by
    rw [show Λ0 = projEF21LitLyapunov0 2 (projEF21QuadMeanL 2 L) f gradF xStar s0 from rfl,
      projEF21LitLyapunov0_def]; push_cast; rw [herr0]
    simp only [distAverage_apply, Fin.sum_univ_two, f, ↓reduceIte, h10, s0, xStar]
    norm_num
  have hA_eq : γ * Λ0 * (T : ℝ) / RX ^ 2 = 20 / Real.sqrt 3 := by
    rw [hΛ0]; dsimp [γ, T, RX]; rw [Real.sq_sqrt (by norm_num)]; ring
  have hA_gt : 1 < γ * Λ0 * (T : ℝ) / RX ^ 2 := by rw [hA_eq, one_lt_div hs3_pos]; linarith
  have hs1_eq : s 1 = projEF21Step 2 γ projBoxFin2 C gradF s0 := rfl
  have hs2_eq : s 2 = projEF21Step 2 γ projBoxFin2 C gradF (s 1) := rfl
  have hs1x : (s 1).x = WithLp.toLp 2 ![-1, 0] := by
    have hv0 : ef21AvgEst s0 = WithLp.toLp 2 ![201 / 2, 1000] := by
      rw [ef21AvgEst_def, Fin.sum_univ_two]; refine ext_fin_two ?_ ?_ <;> norm_num [s0, h10]
    rw [hs1_eq, projEF21Step_x, hv0]
    refine ext_fin_two ?_ ?_
    · rw [projBoxFin2_apply_zero]
      have h0 : 1 - γ * (201 / 2) ≤ -1 := by
        dsimp [γ]
        rw [show 1 - 1 / (4 * Real.sqrt 3) * (201 / 2) = 1 - 201 / (8 * Real.sqrt 3) by ring]
        have hgt : 2 ≤ 201 / (8 * Real.sqrt 3) := by rw [le_div_iff₀ (by positivity)]; linarith
        linarith
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, s0, Matrix.cons_val_zero]
      rw [min_eq_right (h0.trans (by norm_num)), max_eq_left h0]
    · rw [projBoxFin2_apply_one]
      have h1 : 0 - γ * 1000 ≤ 0 := by
        dsimp [γ]
        have : 0 ≤ 1 / (4 * Real.sqrt 3) * 1000 := by positivity
        linarith
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, s0, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [min_eq_right (h1.trans zero_le_one), max_eq_left h1]
  have hs1x' : (projEF21Step 2 γ projBoxFin2 C gradF s0).x = WithLp.toLp 2 ![-1, 0] := hs1x
  have hs1v0 : (s 1).v 0 = WithLp.toLp 2 ![99, -9001] := by
    rw [hs1_eq, projEF21Step_v, hs1x']
    set d0 := gradF 0 (WithLp.toLp 2 ![-1, 0]) - s0.v 0
    have hd0_0 : d0 0 = -10002 := by norm_num [d0, gradF, s0]
    have hd0_1 : d0 1 = 10001 := by norm_num [d0, gradF, s0]
    have htop := topKCompressor_one_fin_two_of_abs_le (x := d0) (by rw [hd0_0, hd0_1]; norm_num)
    refine ext_fin_two ?_ ?_
    · simp only [PiLp.add_apply, C, htop.1, hd0_0]; norm_num [s0]
    · simp only [PiLp.add_apply, C, htop.2]; norm_num [s0]
  have hs1v1 : (s 1).v 1 = WithLp.toLp 2 ![-9900, 1000] := by
    rw [hs1_eq, projEF21Step_v, hs1x']
    set d1 := gradF 1 (WithLp.toLp 2 ![-1, 0]) - s0.v 1
    have hd1_0 : d1 0 = 10000 := by norm_num [d1, gradF, s0, h10]
    have hd1_1 : d1 1 = -10001 := by norm_num [d1, gradF, s0, h10]
    have htop := topKCompressor_one_fin_two_of_abs_lt (x := d1) (by rw [hd1_0, hd1_1]; norm_num)
    refine ext_fin_two ?_ ?_
    · simp only [PiLp.add_apply, C, htop.1]; norm_num [s0, h10]
    · simp only [PiLp.add_apply, C, htop.2, hd1_1]; norm_num [s0, h10]
  have hs2x : (s 2).x = WithLp.toLp 2 ![1, 1] := by
    have hv1 : ef21AvgEst (s 1) = WithLp.toLp 2 ![-9801 / 2, -8001 / 2] := by
      rw [ef21AvgEst_def, Fin.sum_univ_two, hs1v0, hs1v1]; refine ext_fin_two ?_ ?_ <;> norm_num
    rw [hs2_eq, projEF21Step_x, hs1x, hv1]
    refine ext_fin_two ?_ ?_
    · rw [projBoxFin2_apply_zero]
      have h0 : 1 ≤ -1 - γ * (-9801 / 2) := by
        dsimp [γ]
        rw [show -1 - 1 / (4 * Real.sqrt 3) * (-9801 / 2) = -1 + 9801 / (8 * Real.sqrt 3) by ring]
        have hgt : 2 ≤ 9801 / (8 * Real.sqrt 3) := by rw [le_div_iff₀ (by positivity)]; linarith
        linarith
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      rw [min_eq_left h0, max_eq_right (by norm_num)]
    · rw [projBoxFin2_apply_one]
      have h1 : 1 ≤ 0 - γ * (-8001 / 2) := by
        dsimp [γ]
        rw [show 0 - 1 / (4 * Real.sqrt 3) * (-8001 / 2) = 8001 / (8 * Real.sqrt 3) by ring,
          le_div_iff₀ (by positivity)]
        linarith
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [min_eq_left h1, max_eq_right zero_le_one]
  have hgap : distAverage 2 f (s 2).x - distAverage 2 f xStar = 1200 := by
    rw [hs2x]
    simp only [distAverage_apply, Fin.sum_univ_two, f, ↓reduceIte, h10, xStar]
    norm_num
  have hexp4 : 20 / Real.sqrt 3 < Real.exp 4 := by
    have h1 : 20 / Real.sqrt 3 ≤ 20 := div_le_self (by norm_num) hs3_ge
    have h2 : (20 : ℝ) < (5 / 2 : ℝ) ^ 4 := by norm_num
    have h3 : (5 / 2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) exp_one_ge_five_halves 4
    have h4 : (Real.exp 1) ^ 4 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hlog : Real.log (γ * Λ0 * (T : ℝ) / RX ^ 2) < 4 := by
    rw [hA_eq]
    exact (Real.log_lt_log (by rw [← hA_eq]; exact zero_lt_one.trans hA_gt) hexp4).trans_eq
      (Real.log_exp 4)
  have hcoeff : RX ^ 2 / (γ * (T : ℝ)) < 20 := by
    dsimp [RX, γ, T]; rw [Real.sq_sqrt (by norm_num)]
    have heq : (5 : ℝ) / (1 / (4 * Real.sqrt 3) * 2) = 10 * Real.sqrt 3 := by
      field_simp [hs3_pos.ne']; ring
    rw [heq]; linarith
  have hrhs_lt : RX ^ 2 / (γ * (T : ℝ)) * (1 + Real.log (γ * Λ0 * (T : ℝ) / RX ^ 2)) < 100 := by
    have hpos : 0 < 1 + Real.log (γ * Λ0 * (T : ℝ) / RX ^ 2) := by linarith [Real.log_pos hA_gt]
    have hlt : 1 + Real.log (γ * Λ0 * (T : ℝ) / RX ^ 2) < 5 := by linarith
    linarith [mul_lt_mul' hcoeff.le hlt hpos.le (by norm_num)]
  have hexp_le : Real.exp (-δ * (T : ℝ) / 4) * Λ0 ≤ 200 := by
    rw [hΛ0]
    linarith [Real.exp_le_one_iff.mpr (by dsimp [δ, T]; norm_num : -δ * (T : ℝ) / 4 ≤ 0)]
  refine ⟨isEuclideanProjOn_boxFin2, hC, hf, hs0x, hxStar, hmin, ⟨by positivity, hRX_bd⟩,
    ⟨by positivity, hγL⟩, herr0, hΛ0, hA_gt, hs2x, hgap, by linarith, by linarith⟩

/-- **Combined Appendix C Theorem C.1 erratum (`\label{thm:Proj_EF21}`, `main.tex:683–689`)**:
(a) the $\exp(-\delta T / 4)\Lambda_0$ decay term is indispensable; and (b) worker-averaged
initial distortion $V_0$ cannot be replaced by $\|v^0 - \nabla f(x^0)\|^2$. -/
theorem erratum_projEF21_omitted_exp_and_avg_init :
    (let X : Set ℝ := Set.Icc 0 1
      let RX : ℝ := 1
      let L : Fin 1 → ℝ := fun _ ↦ 1
      let f : Fin 1 → ℝ → ℝ := fun _ x ↦ 100 * x
      let gradF : Fin 1 → ℝ → ℝ := fun _ _ ↦ 100
      let δ : ℝ := 1
      let C : Fin 1 → ℝ → ℝ := fun _ ↦ id
      let γ : ℝ := 1 / (2 * Real.sqrt 6)
      let T : ℕ := 1
      let s0 : EF21State 1 ℝ := ⟨1, fun _ ↦ 0⟩
      let xStar : ℝ := 0
      let Λ0 : ℝ := projEF21LitLyapunov0 1 (projEF21QuadMeanL 1 L) f gradF xStar s0
      let s := projEF21Iter 1 γ projUnitInterval C gradF s0
      IsEuclideanProjOn X projUnitInterval ∧
        (∀ i : Fin 1, IsContractiveCompressor δ (C i)) ∧
        (∀ i : Fin 1, IsLSmoothConvexOn X (L i) (f i) (gradF i)) ∧
        s0.x ∈ X ∧ xStar ∈ X ∧
        (∀ x ∈ X, distAverage 1 f xStar ≤ distAverage 1 f x) ∧
        (0 < RX ∧ ∀ x ∈ X, ‖x - xStar‖ ≤ RX) ∧
        (0 < γ ∧ γ ≤ δ / (2 * Real.sqrt 6 * projEF21QuadMeanL 1 L)) ∧
        1 < γ * Λ0 * (T : ℝ) / RX ^ 2 ∧
        (s T).x = 1 ∧
        distAverage 1 f (s T).x - distAverage 1 f xStar = 100 ∧
        RX ^ 2 / (γ * (T : ℝ)) * (1 + Real.log (γ * Λ0 * (T : ℝ) / RX ^ 2)) <
          distAverage 1 f (s T).x - distAverage 1 f xStar) ∧
    (let X : Set (EuclideanSpace ℝ (Fin 2)) :=
        {x | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1}
      let RX : ℝ := Real.sqrt 5
      let L : Fin 2 → ℝ := ![1, 0]
      let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦
        if i = 0 then (x 0) ^ 2 / 2 + 100 * x 0 + 1000 * x 1 else 100 * x 0 + 1000 * x 1
      let gradF : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun i x ↦
        if i = 0 then WithLp.toLp 2 ![x 0 + 100, 1000] else WithLp.toLp 2 ![100, 1000]
      let δ : ℝ := 1 / 2
      let C : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
        fun _ ↦ topKCompressor 1
      let γ : ℝ := 1 / (4 * Real.sqrt 3)
      let T : ℕ := 2
      let s0 : EF21State 2 (EuclideanSpace ℝ (Fin 2)) :=
        ⟨WithLp.toLp 2 ![1, 0],
          fun i ↦ if i = 0 then WithLp.toLp 2 ![10101, -9001] else WithLp.toLp 2 ![-9900, 11001]⟩
      let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
      let Λ0 : ℝ := projEF21LitLyapunov0 2 (projEF21QuadMeanL 2 L) f gradF xStar s0
      let s := projEF21Iter 2 γ projBoxFin2 C gradF s0
      IsEuclideanProjOn X projBoxFin2 ∧
        (∀ i : Fin 2, IsContractiveCompressor δ (C i)) ∧
        (∀ i : Fin 2, IsLSmoothConvexOn X (L i) (f i) (gradF i)) ∧
        s0.x ∈ X ∧ xStar ∈ X ∧
        (∀ x ∈ X, distAverage 2 f xStar ≤ distAverage 2 f x) ∧
        (0 < RX ∧ ∀ x ∈ X, ‖x - xStar‖ ≤ RX) ∧
        (0 < γ ∧ γ ≤ δ / (2 * Real.sqrt 6 * projEF21QuadMeanL 2 L)) ∧
        ‖ef21AvgEst s0 - (2 : ℝ)⁻¹ • ∑ i : Fin 2, gradF i s0.x‖ = 0 ∧
        Λ0 = 200 ∧
        1 < γ * Λ0 * (T : ℝ) / RX ^ 2 ∧
        (s T).x = WithLp.toLp 2 ![1, 1] ∧
        distAverage 2 f (s T).x - distAverage 2 f xStar = 1200 ∧
        RX ^ 2 / (γ * (T : ℝ)) * (1 + Real.log (γ * Λ0 * (T : ℝ) / RX ^ 2)) <
          distAverage 2 f (s T).x - distAverage 2 f xStar ∧
        Real.exp (-δ * (T : ℝ) / 4) * Λ0 +
            RX ^ 2 / (γ * (T : ℝ)) * (1 + Real.log (γ * Λ0 * (T : ℝ) / RX ^ 2)) <
          distAverage 2 f (s T).x - distAverage 2 f xStar) :=
  ⟨erratum_projEF21_1d_omitted_exp, erratum_projEF21_2d_avg_init⟩

/-- **Part (c) of Appendix C Theorem C.1 erratum (`main.tex:683–689, 751–756`)**:
when $0 < \gamma \Lambda_0 T / R_{\mathcal{X}}^2 < e^{-1}$ (here $n = 1$, $\mathcal{X} = [0, 1]$,
$R_{\mathcal{X}} = 1$, $L_0 = 1$, $f_0(x) = x^2 / 2$, $\delta = 1$, $\mathcal{C}_0 = \mathrm{id}$,
$\gamma = \frac{1}{2\sqrt{6}}$, $T = 1$, $x^0 = 0$, $v_0^0 = 1/10$, $x_* = 0$, giving
$\Lambda_0 = \frac{1}{100\sqrt{6}}$ and $\frac{\gamma \Lambda_0 T}{R_{\mathcal{X}}^2} =
\frac{1}{1200} < e^{-6}$), all stated hypotheses of Theorem C.1 hold, $(x^1, f(x^1) - f(x_*)) =
(0, 0)$, yet both the literal RHS $\frac{R_{\mathcal{X}}^2}{\gamma T}(1 + \log A)$ and the naive
unbounded-$\log$ bound $\exp(-\delta T/4)\Lambda_0 + \frac{R_{\mathcal{X}}^2}{\gamma T}(1 + \log A)$
are strictly negative (requiring $\max\{0, \log A\}$ or $\min\{\Lambda_0, \cdot\}$). -/
theorem erratum_projEF21_small_lambda0 :
    let X : Set ℝ := Set.Icc 0 1
    let RX : ℝ := 1
    let L : Fin 1 → ℝ := fun _ ↦ 1
    let f : Fin 1 → ℝ → ℝ := fun _ x ↦ x ^ 2 / 2
    let gradF : Fin 1 → ℝ → ℝ := fun _ x ↦ x
    let δ : ℝ := 1
    let C : Fin 1 → ℝ → ℝ := fun _ ↦ id
    let γ : ℝ := 1 / (2 * Real.sqrt 6)
    let T : ℕ := 1
    let s0 : EF21State 1 ℝ := ⟨0, fun _ ↦ 1 / 10⟩
    let xStar : ℝ := 0
    let Λ0 : ℝ := projEF21LitLyapunov0 1 (projEF21QuadMeanL 1 L) f gradF xStar s0
    let s := projEF21Iter 1 γ projUnitInterval C gradF s0
    IsEuclideanProjOn X projUnitInterval ∧
      (∀ i : Fin 1, IsContractiveCompressor δ (C i)) ∧
      (∀ i : Fin 1, IsLSmoothConvexOn X (L i) (f i) (gradF i)) ∧
      s0.x ∈ X ∧ xStar ∈ X ∧
      (∀ x ∈ X, distAverage 1 f xStar ≤ distAverage 1 f x) ∧
      (0 < RX ∧ ∀ x ∈ X, ‖x - xStar‖ ≤ RX) ∧
      (0 < γ ∧ γ ≤ δ / (2 * Real.sqrt 6 * projEF21QuadMeanL 1 L)) ∧
      Λ0 = 1 / (100 * Real.sqrt 6) ∧
      γ * Λ0 * (T : ℝ) / RX ^ 2 = 1 / 1200 ∧
      (s T).x = 0 ∧
      distAverage 1 f (s T).x - distAverage 1 f xStar = 0 ∧
      RX ^ 2 / (γ * (T : ℝ)) * (1 + Real.log (γ * Λ0 * (T : ℝ) / RX ^ 2)) < 0 ∧
      Real.exp (-δ * (T : ℝ) / 4) * Λ0 +
        RX ^ 2 / (γ * (T : ℝ)) * (1 + Real.log (γ * Λ0 * (T : ℝ) / RX ^ 2)) < 0 := by
  intro X RX L f gradF δ C γ T s0 xStar Λ0 s
  have hL : projEF21QuadMeanL 1 L = 1 := by rw [projEF21QuadMeanL_def]; norm_num [L]
  have hs6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hs6_gt : (2 : ℝ) < Real.sqrt 6 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hΛ0 : Λ0 = 1 / (100 * Real.sqrt 6) := by
    rw [show Λ0 = projEF21LitLyapunov0 1 (projEF21QuadMeanL 1 L) f gradF xStar s0 from rfl,
      projEF21LitLyapunov0_def, hL, ef21AvgEst_def]
    simp only [distAverage_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, Nat.cast_one, inv_one, one_mul, f, gradF, s0, xStar,
      Real.norm_eq_abs, sq_abs]
    norm_num
  have hA_eq : γ * Λ0 * (T : ℝ) / RX ^ 2 = 1 / 1200 := by
    rw [hΛ0]; dsimp [γ, T, RX]; push_cast
    calc 1 / (2 * Real.sqrt 6) * (1 / (100 * Real.sqrt 6)) * 1 / 1 ^ 2
      _ = 1 / (200 * (Real.sqrt 6 * Real.sqrt 6)) := by ring
      _ = 1 / 1200 := by rw [Real.mul_self_sqrt (by norm_num)]; norm_num
  have hs1 : (s 1).x = 0 := by
    have hest : ef21AvgEst s0 = 1 / 10 := by simp [ef21AvgEst_def, s0]
    have hneg : 0 - γ * (1 / 10) ≤ 0 := by
      have hpos : 0 ≤ γ * (1 / 10) := by positivity
      linarith
    change projUnitInterval (s0.x - γ • ef21AvgEst s0) = 0
    simp only [hest, s0, smul_eq_mul, projUnitInterval_apply]
    rw [min_eq_right (hneg.trans zero_le_one), max_eq_left hneg]
  have hgap : distAverage 1 f (s 1).x - distAverage 1 f xStar = 0 := by
    rw [hs1]; simp [distAverage_apply, f, xStar]
  have hexp6 : Real.exp 6 < (1200 : ℝ) := by
    have he1 : Real.exp 1 < (3 : ℝ) := by
      linarith [Real.exp_le_one_add_add_sq_div_of_le (x := (1 : ℝ)) (c := (1 : ℝ))
        (by norm_num) (by norm_num) (by norm_num)]
    have hpow : (Real.exp 1) ^ 6 < (3 : ℝ) ^ 6 :=
      pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by decide)
    have he6 : Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    linarith [show (3 : ℝ) ^ 6 < 1200 by norm_num]
  have hlog : Real.log (1 / 1200 : ℝ) < -6 := by
    have hgt : (6 : ℝ) < Real.log 1200 := by
      rw [← Real.log_exp 6]
      exact Real.log_lt_log (Real.exp_pos 6) hexp6
    rw [one_div, Real.log_inv]; linarith
  have hcoeff_gt : (4 : ℝ) < RX ^ 2 / (γ * (T : ℝ)) := by
    dsimp [RX, γ, T]; push_cast
    have heq : (1 : ℝ) ^ 2 / (1 / (2 * Real.sqrt 6) * 1) = 2 * Real.sqrt 6 := by
      field_simp [hs6_pos.ne']
    linarith
  have hrhs_lt : RX ^ 2 / (γ * (T : ℝ)) * (1 + Real.log (γ * Λ0 * (T : ℝ) / RX ^ 2)) < -20 := by
    rw [hA_eq]
    have hneg : 1 + Real.log (1 / 1200 : ℝ) < -5 := by linarith
    nlinarith [show (0 : ℝ) ≤ RX ^ 2 / (γ * (T : ℝ)) by positivity]
  have hexp_lt : Real.exp (-δ * (T : ℝ) / 4) * Λ0 < 1 := by
    have hexp_le : Real.exp (-δ * (T : ℝ) / 4) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by dsimp [δ, T]; norm_num)
    have hΛ0_lt : Λ0 < 1 := by rw [hΛ0, div_lt_one (by positivity)]; linarith
    have hΛ0_nn : 0 ≤ Λ0 := by rw [hΛ0]; positivity
    nlinarith
  refine ⟨isEuclideanProjOn_Icc_zero_one, fun _ ↦ isContractiveCompressor_id, ?_,
    ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, ?_, ⟨zero_lt_one, ?_⟩,
    ⟨by positivity, ?_⟩, hΛ0, hA_eq, hs1, hgap, by linarith, by linarith⟩
  · intro _
    refine ⟨zero_le_one, fun x _ y _ ↦ ?_, fun x _ y _ ↦ ?_, fun x _ y _ ↦ ?_⟩
    · simp [gradF, L]
    · simp only [f, gradF, Real.inner_apply]; nlinarith [sq_nonneg (y - x)]
    · simp only [f, gradF, L, Real.inner_apply, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (y - x)]
  · intro x _; simp only [distAverage_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, Nat.cast_one, inv_one, one_mul, f, xStar]
    nlinarith [sq_nonneg x]
  · intro x hx
    rw [show x - xStar = x by simp [xStar], Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hx.1], hx.2⟩
  · rw [hL, mul_one]

end ProjEF21Counterexamples

end Papers.arxiv_2505_06053
