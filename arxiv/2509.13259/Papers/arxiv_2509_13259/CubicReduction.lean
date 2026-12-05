module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matthew Goeckner, Donovan Harcey, Rainier Q Pederson, Axel Niyonzima, and John Zweck,
"A generalized reduction scheme for the Stochastic Weighted Particle Method",
arXiv:2509.13259 (v1), https://arxiv.org/abs/2509.13259v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2509_13259.Defs
public import Papers.arxiv_2509_13259.Standardization

/-!
# Order $K = 3$ Expanded Particle Reduction Scheme

This module formalizes the $20 \times 32$ expanded progenitor matrix linear system, its explicit
block back-substitution solution, Appendix A parameter formulas, and the 26-particle standardized
specialization (**K3**) from Section 2.3.2, Section 3.2, and Appendix A of `arXiv:2509.13259v1`.

By splitting each mixed-moment reduced particle into twins (pair moments) or quadruplets (the
triple moment $M_{111}$), block back-substitution yields closed-form expressions for all $32$
weights in terms of the target moments $(M_{k_x k_y k_z})$, scaling parameters $\delta, \gamma$,
axial length ratios $l_x, l_y, l_z \notin \{0, 1, -1\}$, unit signs $\beta_x, \beta_y, \beta_z \in
\{1, -1\}$, and speed parameter $s \neq 0$. Setting $M_{100} = M_{010} = M_{001} = 0$,
$M_{200} = M_{020} = M_{002} = 1$, and omitting the six zero-weight covariance twins at
$M_{110} = M_{101} = M_{011} = 0$ recovers the 26-particle standardized scheme **K3** of Section
3.2.

## Main declarations

- **Expanded 32-particle and standardized 26-particle families**:
  - `velocitiesK3Quad`, `weightsK3Quad`, `totalWeight_weightsK3Quad`,
    `isSignCompatible_velocitiesK3Quad`, `moment3D_k3Quad_mixed_xy_zero`.
  - `velocitiesK3TwinsXY`, `weightsK3TwinsXY`, `velocitiesK3TwinsXZ`, `weightsK3TwinsXZ`,
    `velocitiesK3TwinsYZ`, `weightsK3TwinsYZ`, `isSignCompatible_m120_iff`,
    `isSignCompatible_m210_iff`, `isSignCompatible_velocitiesK3TwinsXY`.
  - `velocitiesK3PureAxis`, `K3ExpandedIdx`, `card_k3ExpandedIdx`, `velocitiesK3Expanded`,
    `weightsK3Expanded`, `momentsIdxK3`, `progenitorK3Expanded`, `K3Std26Idx`, `card_k3Std26Idx`,
    `velocitiesK3Std26`, `weightsK3Std26`.
- **Appendix A and generalized pure-axis parameters**:
  - `k3ParamA`, `k3ParamB`, `k3ParamCPlus`, `k3ParamCMinus`, `k3PureAxisWeights`,
    `k3PureAxisWeightsGeneral`, `modifiedMomentK3X`, `k3ParamA0`, `k3ParamB0`,
    `k3OriginWeightFormula`.
- **Block back-substitution and exact order-$\le 3$ moment preservation**:
  - `modifiedMomentK3X_eq_sub`, `pureAxisBlock_mulVec_k3PureAxisWeightsGeneral`,
    `pureAxisBlock_mulVec_k3PureAxisWeights`, `weightsK3Expanded_zero_eq_originWeightFormula`,
    `preservesMomentsUpTo_three_k3Expanded`, `progenitorK3Expanded_mulVec_weightsK3Expanded`,
    `preservesMomentsUpTo_three_k3Std26`.

## Source correspondence

- `arXiv:2509.13259v1`, Section 2.3.2 (`MainArticle.tex`, lines 564–850, Eqs.
  `\eqref{k3sysexp}`, `\eqref{quadrupsignstate}`, `\eqref{eqn:w_xyz_Vector}`, `\eqref{quadvels}`,
  `\eqref{xyeq}`, `\eqref{m120signstate}`, `\eqref{xyvals}`, `\eqref{eqxmod}`, `\eqref{mexdot}`,
  `\eqref{xvalsdot}`, `\eqref{wexsoldot}`, `\eqref{wexsoldot++}`, `\eqref{wzero}`,
  `\eqref{eqn:w0_formula}`).
- `arXiv:2509.13259v1`, Section 3.2 (`MainArticle.tex`, lines 1032–1037, **K3**).
- `arXiv:2509.13259v1`, Appendix A (`MainArticle.tex`, lines 1160–1233, parameters $a_x, b_x,
  c_{x\pm}, a_y, b_y, c_{y\pm}, a_z, b_z, c_{z\pm}, a_0, b_0$).

## Formalization Notes

- Detailed Lean counterexamples for the sign, coefficient, and denominator discrepancies in
  `\eqref{xyvals}`, `\eqref{wexsoldot}`, `\eqref{wexsoldot++}`, `\eqref{eqn:w0_formula}`,
  `\eqref{eqn:s_min}` (including denominator $\alpha_z \mapsto a_z$), and Appendix A (`b_x`, `b_0`)
  are proved in `CubicReductionPositivity.lean`. Here we use the repaired forms: twin sign factor
  $\alpha_{110} = \mathrm{unitSign}(M_{110})$ (and $\alpha_{101}, \alpha_{011}$), `+` on
  $c_{x-}, c_{y-}, c_{z-}$, $+\gamma|M_{111}|$ in $b_x, b_y, b_z$,
  $w_0 = (s^3 + a_0 s + b_0) / s^3$, and $\gamma(3 - \gamma^2)|M_{111}|$ in $b_0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_13259

open scoped Matrix

/-! ### 1. Quadruplet and twin particle blocks and sign-state compatibility -/

/-- Quadruplet velocities (indices `0..3`) with speed `s / γ` and octant signs matching
`unitSign M111`. -/
def velocitiesK3Quad (M111 s γ : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  let α := unitSign M111
  let sq := s / γ
  ![vel3 (sq * α) sq sq, vel3 (-sq * α) (-sq) sq,
    vel3 (-sq * α) sq (-sq), vel3 (sq * α) (-sq) (-sq)]

lemma velocitiesK3Quad_def (M111 s γ : ℝ) :
    velocitiesK3Quad M111 s γ =
      let α := unitSign M111
      let sq := s / γ
      ![vel3 (sq * α) sq sq, vel3 (-sq * α) (-sq) sq,
        vel3 (-sq * α) sq (-sq), vel3 (sq * α) (-sq) (-sq)] := by rfl

/-- Uniform quadruplet particle weights `|M111| / (4 * (s / γ)^3)`. -/
def weightsK3Quad (M111 s γ : ℝ) : Fin 4 → ℝ :=
  fun _ ↦ |M111| / (4 * (s / γ) ^ 3)

lemma weightsK3Quad_def (M111 s γ : ℝ) :
    weightsK3Quad M111 s γ = fun _ ↦ |M111| / (4 * (s / γ) ^ 3) := by rfl

@[simp, grind =]
lemma weightsK3Quad_apply (M111 s γ : ℝ) (i : Fin 4) :
    weightsK3Quad M111 s γ i = |M111| / (4 * (s / γ) ^ 3) := by rfl

/-- Total weight $|M_{111}| / (s / \gamma)^3$ of the four quadruplet particles. -/
theorem totalWeight_weightsK3Quad (M111 s γ : ℝ) :
    totalWeight (weightsK3Quad M111 s γ) = |M111| / (s / γ) ^ 3 := by
  rw [totalWeight_def, Fin.sum_univ_four]
  simp only [weightsK3Quad_apply]
  ring

/-- Repaired $xy$-twin velocities with `unitSign M110`, `unitSign M120`, and `unitSign M210`. -/
def velocitiesK3TwinsXY (M110 M120 M210 s δ : ℝ) : Fin 6 → EuclideanSpace ℝ (Fin 3) :=
  let st := s / δ
  ![vel3 (st * unitSign M110) st 0, vel3 (-st * unitSign M110) (-st) 0,
    vel3 (st * unitSign M120) st 0, vel3 (st * unitSign M120) (-st) 0,
    vel3 st (st * unitSign M210) 0, vel3 (-st) (st * unitSign M210) 0]

lemma velocitiesK3TwinsXY_def (M110 M120 M210 s δ : ℝ) :
    velocitiesK3TwinsXY M110 M120 M210 s δ =
      let st := s / δ
      ![vel3 (st * unitSign M110) st 0, vel3 (-st * unitSign M110) (-st) 0,
        vel3 (st * unitSign M120) st 0, vel3 (st * unitSign M120) (-st) 0,
        vel3 st (st * unitSign M210) 0, vel3 (-st) (st * unitSign M210) 0] := by rfl

/-- $xy$-twin particle weights. -/
def weightsK3TwinsXY (M110 M120 M210 s δ : ℝ) : Fin 6 → ℝ :=
  let st := s / δ
  ![|M110| / (2 * st ^ 2), |M110| / (2 * st ^ 2),
    |M120| / (2 * st ^ 3), |M120| / (2 * st ^ 3),
    |M210| / (2 * st ^ 3), |M210| / (2 * st ^ 3)]

lemma weightsK3TwinsXY_def (M110 M120 M210 s δ : ℝ) :
    weightsK3TwinsXY M110 M120 M210 s δ =
      let st := s / δ
      ![|M110| / (2 * st ^ 2), |M110| / (2 * st ^ 2),
        |M120| / (2 * st ^ 3), |M120| / (2 * st ^ 3),
        |M210| / (2 * st ^ 3), |M210| / (2 * st ^ 3)] := by rfl

/-- Repaired $xz$-twin velocities with `unitSign M101`, `unitSign M102`, and `unitSign M201`. -/
def velocitiesK3TwinsXZ (M101 M102 M201 s δ : ℝ) : Fin 6 → EuclideanSpace ℝ (Fin 3) :=
  let st := s / δ
  ![vel3 (st * unitSign M101) 0 st, vel3 (-st * unitSign M101) 0 (-st),
    vel3 (st * unitSign M102) 0 st, vel3 (st * unitSign M102) 0 (-st),
    vel3 st 0 (st * unitSign M201), vel3 (-st) 0 (st * unitSign M201)]

lemma velocitiesK3TwinsXZ_def (M101 M102 M201 s δ : ℝ) :
    velocitiesK3TwinsXZ M101 M102 M201 s δ =
      let st := s / δ
      ![vel3 (st * unitSign M101) 0 st, vel3 (-st * unitSign M101) 0 (-st),
        vel3 (st * unitSign M102) 0 st, vel3 (st * unitSign M102) 0 (-st),
        vel3 st 0 (st * unitSign M201), vel3 (-st) 0 (st * unitSign M201)] := by rfl

/-- $xz$-twin particle weights. -/
def weightsK3TwinsXZ (M101 M102 M201 s δ : ℝ) : Fin 6 → ℝ :=
  let st := s / δ
  ![|M101| / (2 * st ^ 2), |M101| / (2 * st ^ 2),
    |M102| / (2 * st ^ 3), |M102| / (2 * st ^ 3),
    |M201| / (2 * st ^ 3), |M201| / (2 * st ^ 3)]

lemma weightsK3TwinsXZ_def (M101 M102 M201 s δ : ℝ) :
    weightsK3TwinsXZ M101 M102 M201 s δ =
      let st := s / δ
      ![|M101| / (2 * st ^ 2), |M101| / (2 * st ^ 2),
        |M102| / (2 * st ^ 3), |M102| / (2 * st ^ 3),
        |M201| / (2 * st ^ 3), |M201| / (2 * st ^ 3)] := by rfl

/-- Repaired $yz$-twin velocities with `unitSign M011`, `unitSign M012`, and `unitSign M021`. -/
def velocitiesK3TwinsYZ (M011 M012 M021 s δ : ℝ) : Fin 6 → EuclideanSpace ℝ (Fin 3) :=
  let st := s / δ
  ![vel3 0 (st * unitSign M011) st, vel3 0 (-st * unitSign M011) (-st),
    vel3 0 (st * unitSign M012) st, vel3 0 (st * unitSign M012) (-st),
    vel3 0 st (st * unitSign M021), vel3 0 (-st) (st * unitSign M021)]

lemma velocitiesK3TwinsYZ_def (M011 M012 M021 s δ : ℝ) :
    velocitiesK3TwinsYZ M011 M012 M021 s δ =
      let st := s / δ
      ![vel3 0 (st * unitSign M011) st, vel3 0 (-st * unitSign M011) (-st),
        vel3 0 (st * unitSign M012) st, vel3 0 (st * unitSign M012) (-st),
        vel3 0 st (st * unitSign M021), vel3 0 (-st) (st * unitSign M021)] := by rfl

/-- $yz$-twin particle weights. -/
def weightsK3TwinsYZ (M011 M012 M021 s δ : ℝ) : Fin 6 → ℝ :=
  let st := s / δ
  ![|M011| / (2 * st ^ 2), |M011| / (2 * st ^ 2),
    |M012| / (2 * st ^ 3), |M012| / (2 * st ^ 3),
    |M021| / (2 * st ^ 3), |M021| / (2 * st ^ 3)]

lemma weightsK3TwinsYZ_def (M011 M012 M021 s δ : ℝ) :
    weightsK3TwinsYZ M011 M012 M021 s δ =
      let st := s / δ
      ![|M011| / (2 * st ^ 2), |M011| / (2 * st ^ 2),
        |M012| / (2 * st ^ 3), |M012| / (2 * st ^ 3),
        |M021| / (2 * st ^ 3), |M021| / (2 * st ^ 3)] := by rfl

private lemma sign_mul_pos_right {x c : ℝ} (hc : 0 < c) :
    Real.sign (x * c) = Real.sign x := by
  obtain hx | rfl | hx := lt_trichotomy x 0
  · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos hx hc), Real.sign_of_neg hx]
  · simp
  · rw [Real.sign_of_pos (mul_pos hx hc), Real.sign_of_pos hx]

private lemma sign_pos_mul_unitSign {c M : ℝ} (hc : 0 < c) (hM : M ≠ 0) :
    Real.sign (c * unitSign M) = Real.sign M := by
  rw [mul_comm, sign_mul_pos_right hc, ← unitSign_eq_sign_of_ne_zero hM]
  rcases unitSign_eq_one_or_neg_one M with h | h <;> rw [h] <;>
    norm_num [Real.sign_of_neg]

/-- Sign-state compatibility characterization for $M_{120}$: when $v_y \neq 0$,
$\mathrm{sign}(v_x v_y^2) = \mathrm{sign}(M_{120})$ iff
$\mathrm{sign}(v_x) = \mathrm{sign}(M_{120})$. -/
theorem isSignCompatible_m120_iff {vx vy M120 : ℝ} (hvy : vy ≠ 0) :
    IsSignCompatible (vel3 vx vy 0) ![1, 2, 0] M120 ↔ Real.sign vx = Real.sign M120 := by
  rw [isSignCompatible_iff, monomialEval_fin3, vel3_apply_zero, vel3_apply_one,
    pow_one, pow_zero, mul_one, sign_mul_pos_right (sq_pos_of_ne_zero hvy)]

/-- Sign-state compatibility characterization for $M_{210}$: when $v_x \neq 0$,
$\mathrm{sign}(v_x^2 v_y) = \mathrm{sign}(M_{210})$ iff
$\mathrm{sign}(v_y) = \mathrm{sign}(M_{210})$. -/
theorem isSignCompatible_m210_iff {vx vy M210 : ℝ} (hvx : vx ≠ 0) :
    IsSignCompatible (vel3 vx vy 0) ![2, 1, 0] M210 ↔ Real.sign vy = Real.sign M210 := by
  rw [isSignCompatible_iff, monomialEval_fin3, vel3_apply_zero, vel3_apply_one,
    pow_one, pow_zero, mul_one, mul_comm (vx ^ 2) vy, sign_mul_pos_right (sq_pos_of_ne_zero hvx)]

/-- All four quadruplet velocities in `velocitiesK3Quad` are sign-compatible with $M_{111}$
whenever $s > 0$, $\gamma > 0$, and $M_{111} \neq 0$. -/
theorem isSignCompatible_velocitiesK3Quad {M111 s γ : ℝ} (hs : 0 < s) (hγ : 0 < γ)
    (hM : M111 ≠ 0) (i : Fin 4) :
    IsSignCompatible (velocitiesK3Quad M111 s γ i) ![1, 1, 1] M111 := by
  have hsq : 0 < (s / γ) ^ 3 := pow_pos (div_pos hs hγ) 3
  rw [isSignCompatible_iff, velocitiesK3Quad_def]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, monomialEval_fin3, vel3_apply_zero,
      vel3_apply_one, vel3_apply_two, pow_one] <;>
    (rw [← sign_pos_mul_unitSign hsq hM]; congr 1; ring)

/-- Each twin pair in `velocitiesK3TwinsXY` satisfies the quadrant sign-compatibility condition for
its corresponding target moment ($M_{110}, M_{120}, M_{210}$) whenever that moment is nonzero and
$s, \delta > 0$. -/
theorem isSignCompatible_velocitiesK3TwinsXY {M110 M120 M210 s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) :
    (M110 ≠ 0 → IsSignCompatible (velocitiesK3TwinsXY M110 M120 M210 s δ 0) ![1, 1, 0] M110 ∧
      IsSignCompatible (velocitiesK3TwinsXY M110 M120 M210 s δ 1) ![1, 1, 0] M110) ∧
    (M120 ≠ 0 → IsSignCompatible (velocitiesK3TwinsXY M110 M120 M210 s δ 2) ![1, 2, 0] M120 ∧
      IsSignCompatible (velocitiesK3TwinsXY M110 M120 M210 s δ 3) ![1, 2, 0] M120) ∧
    (M210 ≠ 0 → IsSignCompatible (velocitiesK3TwinsXY M110 M120 M210 s δ 4) ![2, 1, 0] M210 ∧
      IsSignCompatible (velocitiesK3TwinsXY M110 M120 M210 s δ 5) ![2, 1, 0] M210) := by
  have hst : 0 < s / δ := div_pos hs hδ
  have hst2 : 0 < (s / δ) ^ 2 := sq_pos_of_pos hst
  refine ⟨fun h110 ↦ ⟨?_, ?_⟩, fun h120 ↦ ⟨?_, ?_⟩, fun h210 ↦ ⟨?_, ?_⟩⟩
  · rw [isSignCompatible_iff, velocitiesK3TwinsXY_def]
    simp only [Matrix.cons_val_zero, monomialEval_fin3, vel3_apply_zero, vel3_apply_one,
      pow_one, pow_zero, mul_one]
    have heq : (s / δ) * unitSign M110 * (s / δ) = (s / δ) ^ 2 * unitSign M110 := by ring
    rw [heq, sign_pos_mul_unitSign hst2 h110]
  · rw [isSignCompatible_iff, velocitiesK3TwinsXY_def]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, monomialEval_fin3, vel3_apply_zero,
      vel3_apply_one, pow_one, pow_zero, mul_one]
    have heq : -(s / δ) * unitSign M110 * -(s / δ) = (s / δ) ^ 2 * unitSign M110 := by ring
    rw [heq, sign_pos_mul_unitSign hst2 h110]
  · rw [velocitiesK3TwinsXY_def]
    simp only [Matrix.cons_val]
    rw [isSignCompatible_m120_iff hst.ne', sign_pos_mul_unitSign hst h120]
  · rw [velocitiesK3TwinsXY_def]
    simp only [Matrix.cons_val]
    rw [isSignCompatible_m120_iff (neg_ne_zero.mpr hst.ne'), sign_pos_mul_unitSign hst h120]
  · rw [velocitiesK3TwinsXY_def]
    simp only [Matrix.cons_val]
    rw [isSignCompatible_m210_iff hst.ne', sign_pos_mul_unitSign hst h210]
  · rw [velocitiesK3TwinsXY_def]
    simp only [Matrix.cons_val]
    rw [isSignCompatible_m210_iff (neg_ne_zero.mpr hst.ne'), sign_pos_mul_unitSign hst h210]

/-! ### 2. Pure-axis parameters, modified moments, and pure-axis weights -/

/-- Pure-axis second-moment parameter $a_a = 1 - |M_{\mathrm{adj},1}| - |M_{\mathrm{adj},2}|$. -/
def k3ParamA (M2adj1 M2adj2 : ℝ) : ℝ :=
  1 - |M2adj1| - |M2adj2|

lemma k3ParamA_def (M2adj1 M2adj2 : ℝ) : k3ParamA M2adj1 M2adj2 = 1 - |M2adj1| - |M2adj2| := by
  rfl

/-- Repaired pure-axis mixed-cubic parameter
$b_a = \delta(|M_{\mathrm{adj},1}| + |M_{\mathrm{adj},2}| + |M_{\mathrm{adj},3}| +
|M_{\mathrm{adj},4}|) + \gamma |M_{111}|$. -/
def k3ParamB (M3adj1 M3adj2 M3adj3 M3adj4 M111 δ γ : ℝ) : ℝ :=
  δ * (|M3adj1| + |M3adj2| + |M3adj3| + |M3adj4|) + γ * |M111|

lemma k3ParamB_def (M3adj1 M3adj2 M3adj3 M3adj4 M111 δ γ : ℝ) :
    k3ParamB M3adj1 M3adj2 M3adj3 M3adj4 M111 δ γ =
      δ * (|M3adj1| + |M3adj2| + |M3adj3| + |M3adj4|) + γ * |M111| := by rfl

/-- Pure-axis parameter $c_{a+} = \beta \frac{(M_A + M_B)(\delta^2 l - 1) + M_3}{l - 1}$. -/
def k3ParamCPlus (M3 M3a M3b δ l β : ℝ) : ℝ :=
  β * ((M3a + M3b) * (δ ^ 2 * l - 1) + M3) / (l - 1)

lemma k3ParamCPlus_def (M3 M3a M3b δ l β : ℝ) :
    k3ParamCPlus M3 M3a M3b δ l β = β * ((M3a + M3b) * (δ ^ 2 * l - 1) + M3) / (l - 1) := by
  rfl

/-- Pure-axis parameter $c_{a-} = \beta \frac{(M_A + M_B)(\delta^2 l + 1) - M_3}{l + 1}$. -/
def k3ParamCMinus (M3 M3a M3b δ l β : ℝ) : ℝ :=
  β * ((M3a + M3b) * (δ ^ 2 * l + 1) - M3) / (l + 1)

lemma k3ParamCMinus_def (M3 M3a M3b δ l β : ℝ) :
    k3ParamCMinus M3 M3a M3b δ l β = β * ((M3a + M3b) * (δ ^ 2 * l + 1) - M3) / (l + 1) := by
  rfl

/-- Modified pure-axis moment vector $\widetilde{\boldsymbol{\mu}}_a$ after subtracting mixed-pair
twin and quadruplet contributions. -/
def modifiedMomentK3X
    (M100 M200 M300 M110 M101 M120 M210 M102 M201 M111 s δ γ : ℝ) : Fin 3 → ℝ :=
  ![M100 - δ ^ 2 / s ^ 2 * (M120 + M102),
    M200 - |M110| - |M101| - δ / s * (|M120| + |M210| + |M102| + |M201|) - γ / s * |M111|,
    M300 - M120 - M102]

lemma modifiedMomentK3X_def
    (M100 M200 M300 M110 M101 M120 M210 M102 M201 M111 s δ γ : ℝ) :
    modifiedMomentK3X M100 M200 M300 M110 M101 M120 M210 M102 M201 M111 s δ γ =
      ![M100 - δ ^ 2 / s ^ 2 * (M120 + M102),
        M200 - |M110| - |M101| - δ / s * (|M120| + |M210| + |M102| + |M201|) - γ / s * |M111|,
        M300 - M120 - M102] := by rfl

/-- Repaired three-particle pure-axis weight vector for standardized first and second diagonal
moments ($M_1 = 0, M_2 = 1$), using `+ k3ParamCMinus` on the second component. -/
def k3PureAxisWeights
    (M3 M3a M3b M2adj1 M2adj2 M3other1 M3other2 M111 s δ γ l β : ℝ) : Fin 3 → ℝ :=
  let a := k3ParamA M2adj1 M2adj2
  let b := k3ParamB M3a M3b M3other1 M3other2 M111 δ γ
  let cp := k3ParamCPlus M3 M3a M3b δ l β
  let cm := k3ParamCMinus M3 M3a M3b δ l β
  ![(a * s - b - cp) / (2 * s ^ 3),
    (a * s - b + cm) / (2 * s ^ 3),
    β * (M3 + (M3a + M3b) * (δ ^ 2 - 1)) / ((l ^ 2 - 1) * l * s ^ 3)]

lemma k3PureAxisWeights_def
    (M3 M3a M3b M2adj1 M2adj2 M3other1 M3other2 M111 s δ γ l β : ℝ) :
    k3PureAxisWeights M3 M3a M3b M2adj1 M2adj2 M3other1 M3other2 M111 s δ γ l β =
      let a := k3ParamA M2adj1 M2adj2
      let b := k3ParamB M3a M3b M3other1 M3other2 M111 δ γ
      let cp := k3ParamCPlus M3 M3a M3b δ l β
      let cm := k3ParamCMinus M3 M3a M3b δ l β
      ![(a * s - b - cp) / (2 * s ^ 3),
        (a * s - b + cm) / (2 * s ^ 3),
        β * (M3 + (M3a + M3b) * (δ ^ 2 - 1)) / ((l ^ 2 - 1) * l * s ^ 3)] := by rfl

/-- General three-particle pure-axis weight vector solving
$\mathbf{P}_a \mathbf{w}_a = \widetilde{\boldsymbol{\mu}}_a$ for arbitrary target moments
$M_1, M_2, M_3$. -/
def k3PureAxisWeightsGeneral
    (M1 M2 M3 M3a M3b M2adj1 M2adj2 M3other1 M3other2 M111 s δ γ l β : ℝ) : Fin 3 → ℝ :=
  let a := M2 - |M2adj1| - |M2adj2|
  let b := k3ParamB M3a M3b M3other1 M3other2 M111 δ γ
  let cp := β * ((M3a + M3b) * (δ ^ 2 * l - 1) + M3 - M1 * l * s ^ 2) / (l - 1)
  let cm := β * ((M3a + M3b) * (δ ^ 2 * l + 1) - M3 - M1 * l * s ^ 2) / (l + 1)
  ![(a * s - b - cp) / (2 * s ^ 3),
    (a * s - b + cm) / (2 * s ^ 3),
    β * (M3 + (M3a + M3b) * (δ ^ 2 - 1) - M1 * s ^ 2) / ((l ^ 2 - 1) * l * s ^ 3)]

lemma k3PureAxisWeightsGeneral_def
    (M1 M2 M3 M3a M3b M2adj1 M2adj2 M3other1 M3other2 M111 s δ γ l β : ℝ) :
    k3PureAxisWeightsGeneral M1 M2 M3 M3a M3b M2adj1 M2adj2 M3other1 M3other2 M111 s δ γ l β =
      let a := M2 - |M2adj1| - |M2adj2|
      let b := k3ParamB M3a M3b M3other1 M3other2 M111 δ γ
      let cp := β * ((M3a + M3b) * (δ ^ 2 * l - 1) + M3 - M1 * l * s ^ 2) / (l - 1)
      let cm := β * ((M3a + M3b) * (δ ^ 2 * l + 1) - M3 - M1 * l * s ^ 2) / (l + 1)
      ![(a * s - b - cp) / (2 * s ^ 3),
        (a * s - b + cm) / (2 * s ^ 3),
        β * (M3 + (M3a + M3b) * (δ ^ 2 - 1) - M1 * s ^ 2) / ((l ^ 2 - 1) * l * s ^ 3)] := by rfl

@[simp]
lemma k3PureAxisWeightsGeneral_std
    (M3 M3a M3b M2adj1 M2adj2 M3other1 M3other2 M111 s δ γ l β : ℝ) :
    k3PureAxisWeightsGeneral 0 1 M3 M3a M3b M2adj1 M2adj2 M3other1 M3other2 M111 s δ γ l β =
      k3PureAxisWeights M3 M3a M3b M2adj1 M2adj2 M3other1 M3other2 M111 s δ γ l β := by
  simp [k3PureAxisWeightsGeneral_def, k3PureAxisWeights_def, k3ParamA_def, k3ParamCPlus_def,
    k3ParamCMinus_def]

/-- Origin-weight linear speed parameter
$a_0 = -3 + (2 - \delta^2)(|M_{011}| + |M_{101}| + |M_{110}|)$. -/
def k3ParamA0 (M110 M101 M011 δ : ℝ) : ℝ :=
  -3 + (2 - δ ^ 2) * (|M011| + |M101| + |M110|)

lemma k3ParamA0_def (M110 M101 M011 δ : ℝ) :
    k3ParamA0 M110 M101 M011 δ = -3 + (2 - δ ^ 2) * (|M011| + |M101| + |M110|) := by rfl

/-- Repaired origin-weight cubic parameter $b_0$ with $\gamma(3 - \gamma^2)|M_{111}|$. -/
def k3ParamB0 (M300 M030 M003 M120 M210 M102 M201 M012 M021 M111 δ γ lx ly lz βx βy βz : ℝ) :
    ℝ :=
  βx / lx * M300 + βy / ly * M030 + βz / lz * M003 + γ * (3 - γ ^ 2) * |M111| +
    (δ ^ 2 - 1) * (βx / lx * (M102 + M120) + βy / ly * (M012 + M210) +
      βz / lz * (M021 + M201)) +
    δ * (2 - δ ^ 2) * (|M012| + |M021| + |M102| + |M120| + |M201| + |M210|)

lemma k3ParamB0_def
    (M300 M030 M003 M120 M210 M102 M201 M012 M021 M111 δ γ lx ly lz βx βy βz : ℝ) :
    k3ParamB0 M300 M030 M003 M120 M210 M102 M201 M012 M021 M111 δ γ lx ly lz βx βy βz =
      βx / lx * M300 + βy / ly * M030 + βz / lz * M003 + γ * (3 - γ ^ 2) * |M111| +
        (δ ^ 2 - 1) * (βx / lx * (M102 + M120) + βy / ly * (M012 + M210) +
          βz / lz * (M021 + M201)) +
        δ * (2 - δ ^ 2) * (|M012| + |M021| + |M102| + |M120| + |M201| + |M210|) := by rfl

/-- Repaired closed-form origin weight formula $(s^3 + a_0 s + b_0) / s^3$ when $M_{000} = 1$,
$M_{100} = M_{010} = M_{001} = 0$, and $M_{200} = M_{020} = M_{002} = 1$. -/
def k3OriginWeightFormula
    (M110 M101 M011 M300 M030 M003 M120 M210 M102 M201 M012 M021 M111
      s δ γ lx ly lz βx βy βz : ℝ) : ℝ :=
  (s ^ 3 + k3ParamA0 M110 M101 M011 δ * s +
    k3ParamB0 M300 M030 M003 M120 M210 M102 M201 M012 M021 M111 δ γ lx ly lz βx βy βz) / s ^ 3

lemma k3OriginWeightFormula_def
    (M110 M101 M011 M300 M030 M003 M120 M210 M102 M201 M012 M021 M111
      s δ γ lx ly lz βx βy βz : ℝ) :
    k3OriginWeightFormula M110 M101 M011 M300 M030 M003 M120 M210 M102 M201 M012 M021 M111
        s δ γ lx ly lz βx βy βz =
      (s ^ 3 + k3ParamA0 M110 M101 M011 δ * s +
        k3ParamB0 M300 M030 M003 M120 M210 M102 M201 M012 M021 M111 δ γ lx ly lz βx βy βz) /
          s ^ 3 := by rfl

/-! ### 3. Full 32-particle expanded system and 26-particle standardized system -/

/-- Pure-axis 3D velocity vector for coordinate axes $x, y, z$. -/
def velocitiesK3PureAxis (s lx ly lz βx βy βz : ℝ) : Fin 9 → EuclideanSpace ℝ (Fin 3) :=
  ![vel3 (βx * s) 0 0, vel3 (-βx * s) 0 0, vel3 (βx * lx * s) 0 0,
    vel3 0 (βy * s) 0, vel3 0 (-βy * s) 0, vel3 0 (βy * ly * s) 0,
    vel3 0 0 (βz * s), vel3 0 0 (-βz * s), vel3 0 0 (βz * lz * s)]

lemma velocitiesK3PureAxis_def (s lx ly lz βx βy βz : ℝ) :
    velocitiesK3PureAxis s lx ly lz βx βy βz =
      ![vel3 (βx * s) 0 0, vel3 (-βx * s) 0 0, vel3 (βx * lx * s) 0 0,
        vel3 0 (βy * s) 0, vel3 0 (-βy * s) 0, vel3 0 (βy * ly * s) 0,
        vel3 0 0 (βz * s), vel3 0 0 (-βz * s), vel3 0 0 (βz * lz * s)] := by rfl

/-- Canonical 32-particle index splitting `(origin) ⊕ (pure axes) ⊕ (xy ⊕ xz ⊕ yz) ⊕ (quad)`. -/
abbrev K3ExpandedIdx : Type :=
  Unit ⊕ Fin 9 ⊕ (Fin 6 ⊕ Fin 6 ⊕ Fin 6) ⊕ Fin 4

/-- Exact count of 32 reduced particles in the expanded $K = 3$ system. -/
theorem card_k3ExpandedIdx : Fintype.card K3ExpandedIdx = 32 := by decide

/-- Full 32-particle expanded velocity family for order $K = 3$. -/
def velocitiesK3Expanded
    (M110 M101 M011 M120 M210 M102 M201 M012 M021 M111 s δ γ lx ly lz βx βy βz : ℝ) :
    K3ExpandedIdx → EuclideanSpace ℝ (Fin 3) :=
  Sum.elim (fun _ ↦ 0)
    (Sum.elim (velocitiesK3PureAxis s lx ly lz βx βy βz)
      (Sum.elim
        (Sum.elim (velocitiesK3TwinsXY M110 M120 M210 s δ)
          (Sum.elim (velocitiesK3TwinsXZ M101 M102 M201 s δ)
            (velocitiesK3TwinsYZ M011 M012 M021 s δ)))
        (velocitiesK3Quad M111 s γ)))

lemma velocitiesK3Expanded_def
    (M110 M101 M011 M120 M210 M102 M201 M012 M021 M111 s δ γ lx ly lz βx βy βz : ℝ) :
    velocitiesK3Expanded M110 M101 M011 M120 M210 M102 M201 M012 M021 M111
        s δ γ lx ly lz βx βy βz =
      Sum.elim (fun _ ↦ 0)
        (Sum.elim (velocitiesK3PureAxis s lx ly lz βx βy βz)
          (Sum.elim
            (Sum.elim (velocitiesK3TwinsXY M110 M120 M210 s δ)
              (Sum.elim (velocitiesK3TwinsXZ M101 M102 M201 s δ)
                (velocitiesK3TwinsYZ M011 M012 M021 s δ)))
            (velocitiesK3Quad M111 s γ))) := by rfl

/-- Auxiliary non-origin 31-particle weights for `weightsK3Expanded`. -/
def weightsK3NonOrigin
    (M100 M010 M001 M200 M020 M002 M110 M101 M011
      M300 M030 M003 M120 M210 M102 M201 M012 M021 M111 s δ γ lx ly lz βx βy βz : ℝ) :
    (Fin 9 ⊕ (Fin 6 ⊕ Fin 6 ⊕ Fin 6) ⊕ Fin 4) → ℝ :=
  let wx :=
    k3PureAxisWeightsGeneral M100 M200 M300 M120 M102 M110 M101 M210 M201 M111 s δ γ lx βx
  let wy :=
    k3PureAxisWeightsGeneral M010 M020 M030 M210 M012 M110 M011 M120 M021 M111 s δ γ ly βy
  let wz :=
    k3PureAxisWeightsGeneral M001 M002 M003 M201 M021 M101 M011 M102 M012 M111 s δ γ lz βz
  let wpure : Fin 9 → ℝ :=
    ![wx 0, wx 1, wx 2, wy 0, wy 1, wy 2, wz 0, wz 1, wz 2]
  Sum.elim wpure
    (Sum.elim
      (Sum.elim (weightsK3TwinsXY M110 M120 M210 s δ)
        (Sum.elim (weightsK3TwinsXZ M101 M102 M201 s δ)
          (weightsK3TwinsYZ M011 M012 M021 s δ)))
      (weightsK3Quad M111 s γ))

lemma weightsK3NonOrigin_def
    (M100 M010 M001 M200 M020 M002 M110 M101 M011
      M300 M030 M003 M120 M210 M102 M201 M012 M021 M111 s δ γ lx ly lz βx βy βz : ℝ) :
    weightsK3NonOrigin M100 M010 M001 M200 M020 M002 M110 M101 M011
        M300 M030 M003 M120 M210 M102 M201 M012 M021 M111 s δ γ lx ly lz βx βy βz =
      let wx :=
        k3PureAxisWeightsGeneral M100 M200 M300 M120 M102 M110 M101 M210 M201 M111 s δ γ lx βx
      let wy :=
        k3PureAxisWeightsGeneral M010 M020 M030 M210 M012 M110 M011 M120 M021 M111 s δ γ ly βy
      let wz :=
        k3PureAxisWeightsGeneral M001 M002 M003 M201 M021 M101 M011 M102 M012 M111 s δ γ lz βz
      Sum.elim ![wx 0, wx 1, wx 2, wy 0, wy 1, wy 2, wz 0, wz 1, wz 2]
        (Sum.elim
          (Sum.elim (weightsK3TwinsXY M110 M120 M210 s δ)
            (Sum.elim (weightsK3TwinsXZ M101 M102 M201 s δ)
              (weightsK3TwinsYZ M011 M012 M021 s δ)))
          (weightsK3Quad M111 s γ)) := by rfl

/-- Repaired 32-particle weight vector solving $\widetilde{\mathbf{P}}\widetilde{\mathbf{w}} =
\boldsymbol{\mu}$ for all 20 moments up to order $3$. -/
def weightsK3Expanded
    (M000 M100 M010 M001 M200 M020 M002 M110 M101 M011
      M300 M030 M003 M120 M210 M102 M201 M012 M021 M111 s δ γ lx ly lz βx βy βz : ℝ) :
    K3ExpandedIdx → ℝ :=
  let wrest := weightsK3NonOrigin M100 M010 M001 M200 M020 M002 M110 M101 M011
    M300 M030 M003 M120 M210 M102 M201 M012 M021 M111 s δ γ lx ly lz βx βy βz
  Sum.elim (fun _ ↦ M000 - totalWeight wrest) wrest

lemma weightsK3Expanded_def
    (M000 M100 M010 M001 M200 M020 M002 M110 M101 M011
      M300 M030 M003 M120 M210 M102 M201 M012 M021 M111 s δ γ lx ly lz βx βy βz : ℝ) :
    weightsK3Expanded M000 M100 M010 M001 M200 M020 M002 M110 M101 M011
        M300 M030 M003 M120 M210 M102 M201 M012 M021 M111 s δ γ lx ly lz βx βy βz =
      let wrest := weightsK3NonOrigin M100 M010 M001 M200 M020 M002 M110 M101 M011
        M300 M030 M003 M120 M210 M102 M201 M012 M021 M111 s δ γ lx ly lz βx βy βz
      Sum.elim (fun _ ↦ M000 - totalWeight wrest) wrest := by rfl

/-- Block-ordered list of the 20 3D moment multi-indices of order at most $3$. -/
def momentsIdxK3 : Fin 20 → (Fin 3 → ℕ) :=
  ![![0, 0, 0],
    ![1, 0, 0], ![2, 0, 0], ![3, 0, 0],
    ![0, 1, 0], ![0, 2, 0], ![0, 3, 0],
    ![0, 0, 1], ![0, 0, 2], ![0, 0, 3],
    ![1, 1, 0], ![1, 2, 0], ![2, 1, 0],
    ![1, 0, 1], ![1, 0, 2], ![2, 0, 1],
    ![0, 1, 1], ![0, 1, 2], ![0, 2, 1],
    ![1, 1, 1]]

lemma momentsIdxK3_def :
    momentsIdxK3 =
      ![![0, 0, 0],
        ![1, 0, 0], ![2, 0, 0], ![3, 0, 0],
        ![0, 1, 0], ![0, 2, 0], ![0, 3, 0],
        ![0, 0, 1], ![0, 0, 2], ![0, 0, 3],
        ![1, 1, 0], ![1, 2, 0], ![2, 1, 0],
        ![1, 0, 1], ![1, 0, 2], ![2, 0, 1],
        ![0, 1, 1], ![0, 1, 2], ![0, 2, 1],
        ![1, 1, 1]] := by rfl

/-- The $20 \times 32$ expanded progenitor matrix $\widetilde{\mathbf{P}}$ for order $K = 3$. -/
def progenitorK3Expanded
    (M110 M101 M011 M120 M210 M102 M201 M012 M021 M111 s δ γ lx ly lz βx βy βz : ℝ) :
    Matrix (Fin 20) K3ExpandedIdx ℝ :=
  progenitorMatrix momentsIdxK3
    (velocitiesK3Expanded M110 M101 M011 M120 M210 M102 M201 M012 M021 M111 s δ γ lx ly lz βx βy βz)

/-- Canonical 26-particle index for standardized scheme **K3**. -/
abbrev K3Std26Idx : Type :=
  Unit ⊕ Fin 9 ⊕ (Fin 4 ⊕ Fin 4 ⊕ Fin 4) ⊕ Fin 4

/-- Exact count of 26 reduced particles in standardized scheme **K3**. -/
theorem card_k3Std26Idx : Fintype.card K3Std26Idx = 26 := by decide

/-- Standardized 26-particle velocity family for scheme **K3**. -/
def velocitiesK3Std26
    (M120 M210 M102 M201 M012 M021 M111 s δ γ lx ly lz βx βy βz : ℝ) :
    K3Std26Idx → EuclideanSpace ℝ (Fin 3) :=
  let st := s / δ
  Sum.elim (fun _ ↦ 0)
    (Sum.elim (velocitiesK3PureAxis s lx ly lz βx βy βz)
      (Sum.elim
        (Sum.elim
          ![vel3 (st * unitSign M120) st 0, vel3 (st * unitSign M120) (-st) 0,
            vel3 st (st * unitSign M210) 0, vel3 (-st) (st * unitSign M210) 0]
          (Sum.elim
            ![vel3 (st * unitSign M102) 0 st, vel3 (st * unitSign M102) 0 (-st),
              vel3 st 0 (st * unitSign M201), vel3 (-st) 0 (st * unitSign M201)]
            ![vel3 0 (st * unitSign M012) st, vel3 0 (st * unitSign M012) (-st),
              vel3 0 st (st * unitSign M021), vel3 0 (-st) (st * unitSign M021)]))
        (velocitiesK3Quad M111 s γ)))

lemma velocitiesK3Std26_def
    (M120 M210 M102 M201 M012 M021 M111 s δ γ lx ly lz βx βy βz : ℝ) :
    velocitiesK3Std26 M120 M210 M102 M201 M012 M021 M111 s δ γ lx ly lz βx βy βz =
      let st := s / δ
      Sum.elim (fun _ ↦ 0)
        (Sum.elim (velocitiesK3PureAxis s lx ly lz βx βy βz)
          (Sum.elim
            (Sum.elim
              ![vel3 (st * unitSign M120) st 0, vel3 (st * unitSign M120) (-st) 0,
                vel3 st (st * unitSign M210) 0, vel3 (-st) (st * unitSign M210) 0]
              (Sum.elim
                ![vel3 (st * unitSign M102) 0 st, vel3 (st * unitSign M102) 0 (-st),
                  vel3 st 0 (st * unitSign M201), vel3 (-st) 0 (st * unitSign M201)]
                ![vel3 0 (st * unitSign M012) st, vel3 0 (st * unitSign M012) (-st),
                  vel3 0 st (st * unitSign M021), vel3 0 (-st) (st * unitSign M021)]))
            (velocitiesK3Quad M111 s γ))) := by rfl

/-- Standardized 26-particle weight vector for scheme **K3**. -/
def weightsK3Std26
    (M300 M030 M003 M120 M210 M102 M201 M012 M021 M111 s δ γ lx ly lz βx βy βz : ℝ) :
    K3Std26Idx → ℝ :=
  let st := s / δ
  let wx := k3PureAxisWeights M300 M120 M102 0 0 M210 M201 M111 s δ γ lx βx
  let wy := k3PureAxisWeights M030 M210 M012 0 0 M120 M021 M111 s δ γ ly βy
  let wz := k3PureAxisWeights M003 M201 M021 0 0 M102 M012 M111 s δ γ lz βz
  let wpure : Fin 9 → ℝ := ![wx 0, wx 1, wx 2, wy 0, wy 1, wy 2, wz 0, wz 1, wz 2]
  let wmixed : (Fin 4 ⊕ Fin 4 ⊕ Fin 4) ⊕ Fin 4 → ℝ :=
    Sum.elim
      (Sum.elim
        ![|M120| / (2 * st ^ 3), |M120| / (2 * st ^ 3),
          |M210| / (2 * st ^ 3), |M210| / (2 * st ^ 3)]
        (Sum.elim
          ![|M102| / (2 * st ^ 3), |M102| / (2 * st ^ 3),
            |M201| / (2 * st ^ 3), |M201| / (2 * st ^ 3)]
          ![|M012| / (2 * st ^ 3), |M012| / (2 * st ^ 3),
            |M021| / (2 * st ^ 3), |M021| / (2 * st ^ 3)]))
      (weightsK3Quad M111 s γ)
  let wrest := Sum.elim wpure wmixed
  Sum.elim (fun _ ↦ 1 - totalWeight wrest) wrest

lemma weightsK3Std26_def
    (M300 M030 M003 M120 M210 M102 M201 M012 M021 M111 s δ γ lx ly lz βx βy βz : ℝ) :
    weightsK3Std26 M300 M030 M003 M120 M210 M102 M201 M012 M021 M111 s δ γ lx ly lz βx βy βz =
      let st := s / δ
      let wx := k3PureAxisWeights M300 M120 M102 0 0 M210 M201 M111 s δ γ lx βx
      let wy := k3PureAxisWeights M030 M210 M012 0 0 M120 M021 M111 s δ γ ly βy
      let wz := k3PureAxisWeights M003 M201 M021 0 0 M102 M012 M111 s δ γ lz βz
      let wpure : Fin 9 → ℝ := ![wx 0, wx 1, wx 2, wy 0, wy 1, wy 2, wz 0, wz 1, wz 2]
      let wmixed : (Fin 4 ⊕ Fin 4 ⊕ Fin 4) ⊕ Fin 4 → ℝ :=
        Sum.elim
          (Sum.elim
            ![|M120| / (2 * st ^ 3), |M120| / (2 * st ^ 3),
              |M210| / (2 * st ^ 3), |M210| / (2 * st ^ 3)]
            (Sum.elim
              ![|M102| / (2 * st ^ 3), |M102| / (2 * st ^ 3),
                |M201| / (2 * st ^ 3), |M201| / (2 * st ^ 3)]
              ![|M012| / (2 * st ^ 3), |M012| / (2 * st ^ 3),
                |M021| / (2 * st ^ 3), |M021| / (2 * st ^ 3)]))
          (weightsK3Quad M111 s γ)
      let wrest := Sum.elim wpure wmixed
      Sum.elim (fun _ ↦ 1 - totalWeight wrest) wrest := by rfl

/-! ### 4. Block back-substitution moment proofs -/

private lemma forall_order_le_three_3D {P : ℕ → ℕ → ℕ → Prop}
    (h000 : P 0 0 0)
    (h100 : P 1 0 0) (h010 : P 0 1 0) (h001 : P 0 0 1)
    (h200 : P 2 0 0) (h020 : P 0 2 0) (h002 : P 0 0 2)
    (h110 : P 1 1 0) (h101 : P 1 0 1) (h011 : P 0 1 1)
    (h300 : P 3 0 0) (h030 : P 0 3 0) (h003 : P 0 0 3)
    (h120 : P 1 2 0) (h210 : P 2 1 0)
    (h102 : P 1 0 2) (h201 : P 2 0 1)
    (h012 : P 0 1 2) (h021 : P 0 2 1)
    (h111 : P 1 1 1)
    {kx ky kz : ℕ} (hle : kx + ky + kz ≤ 3) : P kx ky kz := by
  have hk : kx ≤ 3 ∧ ky ≤ 3 ∧ kz ≤ 3 := ⟨by omega, by omega, by omega⟩
  rcases hk with ⟨hx, hy, hz⟩
  interval_cases kx <;> interval_cases ky <;> interval_cases kz <;>
    first | exact h000 | exact h100 | exact h010 | exact h001 | exact h200 | exact h020 |
      exact h002 | exact h110 | exact h101 | exact h011 | exact h300 | exact h030 | exact h003 |
      exact h120 | exact h210 | exact h102 | exact h201 | exact h012 | exact h021 | exact h111 |
      omega

private def quadTargetMoment (M111 s γ : ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, 0, 0 => |M111| / (s / γ) ^ 3
  | 2, 0, 0 => |M111| / (s / γ)
  | 0, 2, 0 => |M111| / (s / γ)
  | 0, 0, 2 => |M111| / (s / γ)
  | 1, 1, 1 => M111
  | _, _, _ => 0

private lemma unitSign_abs_cases (x : ℝ) :
    (unitSign x = 1 ∧ |x| = x) ∨ (unitSign x = -1 ∧ |x| = -x) := by
  rcases le_or_gt 0 x with hx | hx
  · exact Or.inl ⟨unitSign_eq_one_of_nonneg hx, abs_of_nonneg hx⟩
  · exact Or.inr ⟨unitSign_eq_neg_one_of_neg hx, abs_of_neg hx⟩

private lemma moment3D_quad_eval (M111 s γ : ℝ) (hs : s ≠ 0) (hγ : γ ≠ 0)
    (kx ky kz : ℕ) (hle : kx + ky + kz ≤ 3) :
    moment3D (velocitiesK3Quad M111 s γ) (weightsK3Quad M111 s γ) kx ky kz =
      quadTargetMoment M111 s γ kx ky kz := by
  have hst : s / γ ≠ 0 := div_ne_zero hs hγ
  refine forall_order_le_three_3D
    (P := fun kx ky kz ↦
      moment3D (velocitiesK3Quad M111 s γ) (weightsK3Quad M111 s γ) kx ky kz =
        quadTargetMoment M111 s γ kx ky kz)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hle
  all_goals
    rw [moment3D_eq_sum, Fin.sum_univ_four]
    simp only [quadTargetMoment, velocitiesK3Quad_def, weightsK3Quad_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, vel3_apply_zero, vel3_apply_one, vel3_apply_two,
      pow_zero, pow_one]
    field_simp
    rcases unitSign_abs_cases M111 with ⟨hu, ha⟩ | ⟨hu, ha⟩ <;>
      simp only [hu, ha] <;> ring

/-- Decoupling identity $\widetilde{\mathbf{P}}_{xyz,xy}\widetilde{\mathbf{w}}_{xyz} = \mathbf{0}$:
the four quadruplet particles contribute zero to $M_{110}$, $M_{120}$, and $M_{210}$. -/
theorem moment3D_k3Quad_mixed_xy_zero (M111 s γ : ℝ) (hs : s ≠ 0) (hγ : γ ≠ 0) :
    moment3D (velocitiesK3Quad M111 s γ) (weightsK3Quad M111 s γ) 1 1 0 = 0 ∧
      moment3D (velocitiesK3Quad M111 s γ) (weightsK3Quad M111 s γ) 1 2 0 = 0 ∧
      moment3D (velocitiesK3Quad M111 s γ) (weightsK3Quad M111 s γ) 2 1 0 = 0 :=
  ⟨moment3D_quad_eval M111 s γ hs hγ 1 1 0 (by decide),
    moment3D_quad_eval M111 s γ hs hγ 1 2 0 (by decide),
    moment3D_quad_eval M111 s γ hs hγ 2 1 0 (by decide)⟩

private def twinsXYTargetMoment (M110 M120 M210 s δ : ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, 0, 0 => |M110| / (s / δ) ^ 2 + (|M120| + |M210|) / (s / δ) ^ 3
  | 1, 0, 0 => M120 / (s / δ) ^ 2
  | 0, 1, 0 => M210 / (s / δ) ^ 2
  | 2, 0, 0 => |M110| + (|M120| + |M210|) / (s / δ)
  | 0, 2, 0 => |M110| + (|M120| + |M210|) / (s / δ)
  | 1, 1, 0 => M110
  | 3, 0, 0 => M120
  | 0, 3, 0 => M210
  | 1, 2, 0 => M120
  | 2, 1, 0 => M210
  | _, _, _ => 0

private lemma moment3D_twinsXY_eval (M110 M120 M210 s δ : ℝ) (hs : s ≠ 0) (hδ : δ ≠ 0)
    (kx ky kz : ℕ) (hle : kx + ky + kz ≤ 3) :
    moment3D (velocitiesK3TwinsXY M110 M120 M210 s δ) (weightsK3TwinsXY M110 M120 M210 s δ)
        kx ky kz =
      twinsXYTargetMoment M110 M120 M210 s δ kx ky kz := by
  have hst : s / δ ≠ 0 := div_ne_zero hs hδ
  refine forall_order_le_three_3D
    (P := fun kx ky kz ↦
      moment3D (velocitiesK3TwinsXY M110 M120 M210 s δ) (weightsK3TwinsXY M110 M120 M210 s δ)
        kx ky kz = twinsXYTargetMoment M110 M120 M210 s δ kx ky kz)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hle
  all_goals
    rw [moment3D_eq_sum, Fin.sum_univ_six]
    simp only [twinsXYTargetMoment, velocitiesK3TwinsXY_def, weightsK3TwinsXY_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, vel3_apply_zero, vel3_apply_one,
      vel3_apply_two, pow_zero, pow_one]
    field_simp
    rcases unitSign_abs_cases M110 with ⟨h1, a1⟩ | ⟨h1, a1⟩ <;>
      rcases unitSign_abs_cases M120 with ⟨h2, a2⟩ | ⟨h2, a2⟩ <;>
      rcases unitSign_abs_cases M210 with ⟨h3, a3⟩ | ⟨h3, a3⟩ <;>
      simp only [h1, a1, h2, a2, h3, a3] <;> ring

private def twinsXZTargetMoment (M101 M102 M201 s δ : ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, 0, 0 => |M101| / (s / δ) ^ 2 + (|M102| + |M201|) / (s / δ) ^ 3
  | 1, 0, 0 => M102 / (s / δ) ^ 2
  | 0, 0, 1 => M201 / (s / δ) ^ 2
  | 2, 0, 0 => |M101| + (|M102| + |M201|) / (s / δ)
  | 0, 0, 2 => |M101| + (|M102| + |M201|) / (s / δ)
  | 1, 0, 1 => M101
  | 3, 0, 0 => M102
  | 0, 0, 3 => M201
  | 1, 0, 2 => M102
  | 2, 0, 1 => M201
  | _, _, _ => 0

private lemma moment3D_twinsXZ_eval (M101 M102 M201 s δ : ℝ) (hs : s ≠ 0) (hδ : δ ≠ 0)
    (kx ky kz : ℕ) (hle : kx + ky + kz ≤ 3) :
    moment3D (velocitiesK3TwinsXZ M101 M102 M201 s δ) (weightsK3TwinsXZ M101 M102 M201 s δ)
        kx ky kz =
      twinsXZTargetMoment M101 M102 M201 s δ kx ky kz := by
  have hst : s / δ ≠ 0 := div_ne_zero hs hδ
  refine forall_order_le_three_3D
    (P := fun kx ky kz ↦
      moment3D (velocitiesK3TwinsXZ M101 M102 M201 s δ) (weightsK3TwinsXZ M101 M102 M201 s δ)
        kx ky kz = twinsXZTargetMoment M101 M102 M201 s δ kx ky kz)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hle
  all_goals
    rw [moment3D_eq_sum, Fin.sum_univ_six]
    simp only [twinsXZTargetMoment, velocitiesK3TwinsXZ_def, weightsK3TwinsXZ_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, vel3_apply_zero, vel3_apply_one,
      vel3_apply_two, pow_zero, pow_one]
    field_simp
    rcases unitSign_abs_cases M101 with ⟨h1, a1⟩ | ⟨h1, a1⟩ <;>
      rcases unitSign_abs_cases M102 with ⟨h2, a2⟩ | ⟨h2, a2⟩ <;>
      rcases unitSign_abs_cases M201 with ⟨h3, a3⟩ | ⟨h3, a3⟩ <;>
      simp only [h1, a1, h2, a2, h3, a3] <;> ring

private def twinsYZTargetMoment (M011 M012 M021 s δ : ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, 0, 0 => |M011| / (s / δ) ^ 2 + (|M012| + |M021|) / (s / δ) ^ 3
  | 0, 1, 0 => M012 / (s / δ) ^ 2
  | 0, 0, 1 => M021 / (s / δ) ^ 2
  | 0, 2, 0 => |M011| + (|M012| + |M021|) / (s / δ)
  | 0, 0, 2 => |M011| + (|M012| + |M021|) / (s / δ)
  | 0, 1, 1 => M011
  | 0, 3, 0 => M012
  | 0, 0, 3 => M021
  | 0, 1, 2 => M012
  | 0, 2, 1 => M021
  | _, _, _ => 0

private lemma moment3D_twinsYZ_eval (M011 M012 M021 s δ : ℝ) (hs : s ≠ 0) (hδ : δ ≠ 0)
    (kx ky kz : ℕ) (hle : kx + ky + kz ≤ 3) :
    moment3D (velocitiesK3TwinsYZ M011 M012 M021 s δ) (weightsK3TwinsYZ M011 M012 M021 s δ)
        kx ky kz =
      twinsYZTargetMoment M011 M012 M021 s δ kx ky kz := by
  have hst : s / δ ≠ 0 := div_ne_zero hs hδ
  refine forall_order_le_three_3D
    (P := fun kx ky kz ↦
      moment3D (velocitiesK3TwinsYZ M011 M012 M021 s δ) (weightsK3TwinsYZ M011 M012 M021 s δ)
        kx ky kz = twinsYZTargetMoment M011 M012 M021 s δ kx ky kz)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hle
  all_goals
    rw [moment3D_eq_sum, Fin.sum_univ_six]
    simp only [twinsYZTargetMoment, velocitiesK3TwinsYZ_def, weightsK3TwinsYZ_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, vel3_apply_zero, vel3_apply_one,
      vel3_apply_two, pow_zero, pow_one]
    field_simp
    rcases unitSign_abs_cases M011 with ⟨h1, a1⟩ | ⟨h1, a1⟩ <;>
      rcases unitSign_abs_cases M012 with ⟨h2, a2⟩ | ⟨h2, a2⟩ <;>
      rcases unitSign_abs_cases M021 with ⟨h3, a3⟩ | ⟨h3, a3⟩ <;>
      simp only [h1, a1, h2, a2, h3, a3] <;> ring

/-- Exact derivation of the modified pure-$x$ moment vector `modifiedMomentK3X` by subtracting the
$xy$-twin, $xz$-twin, and quadruplet contributions from $(M_{100}, M_{200}, M_{300})$. -/
theorem modifiedMomentK3X_eq_sub
    (M100 M200 M300 M110 M101 M120 M210 M102 M201 M111 s δ γ : ℝ)
    (hs : s ≠ 0) (hδ : δ ≠ 0) (hγ : γ ≠ 0) :
    (![M100, M200, M300] -
      ![moment3D (velocitiesK3TwinsXY M110 M120 M210 s δ)
          (weightsK3TwinsXY M110 M120 M210 s δ) 1 0 0,
        moment3D (velocitiesK3TwinsXY M110 M120 M210 s δ)
          (weightsK3TwinsXY M110 M120 M210 s δ) 2 0 0,
        moment3D (velocitiesK3TwinsXY M110 M120 M210 s δ)
          (weightsK3TwinsXY M110 M120 M210 s δ) 3 0 0] -
      ![moment3D (velocitiesK3TwinsXZ M101 M102 M201 s δ)
          (weightsK3TwinsXZ M101 M102 M201 s δ) 1 0 0,
        moment3D (velocitiesK3TwinsXZ M101 M102 M201 s δ)
          (weightsK3TwinsXZ M101 M102 M201 s δ) 2 0 0,
        moment3D (velocitiesK3TwinsXZ M101 M102 M201 s δ)
          (weightsK3TwinsXZ M101 M102 M201 s δ) 3 0 0] -
      ![moment3D (velocitiesK3Quad M111 s γ) (weightsK3Quad M111 s γ) 1 0 0,
        moment3D (velocitiesK3Quad M111 s γ) (weightsK3Quad M111 s γ) 2 0 0,
        moment3D (velocitiesK3Quad M111 s γ) (weightsK3Quad M111 s γ) 3 0 0]) =
      modifiedMomentK3X M100 M200 M300 M110 M101 M120 M210 M102 M201 M111 s δ γ := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Pi.sub_apply, Matrix.cons_val_zero, modifiedMomentK3X_def,
      moment3D_twinsXY_eval M110 M120 M210 s δ hs hδ 1 0 0 (by decide),
      moment3D_twinsXZ_eval M101 M102 M201 s δ hs hδ 1 0 0 (by decide),
      moment3D_quad_eval M111 s γ hs hγ 1 0 0 (by decide),
      twinsXYTargetMoment, twinsXZTargetMoment, quadTargetMoment]
    field_simp; ring
  · simp only [Fin.mk_one, Pi.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      modifiedMomentK3X_def,
      moment3D_twinsXY_eval M110 M120 M210 s δ hs hδ 2 0 0 (by decide),
      moment3D_twinsXZ_eval M101 M102 M201 s δ hs hδ 2 0 0 (by decide),
      moment3D_quad_eval M111 s γ hs hγ 2 0 0 (by decide),
      twinsXYTargetMoment, twinsXZTargetMoment, quadTargetMoment]
    field_simp; ring
  · simp only [Fin.reduceFinMk, Pi.sub_apply, Matrix.cons_val, modifiedMomentK3X_def,
      moment3D_twinsXY_eval M110 M120 M210 s δ hs hδ 3 0 0 (by decide),
      moment3D_twinsXZ_eval M101 M102 M201 s δ hs hδ 3 0 0 (by decide),
      moment3D_quad_eval M111 s γ hs hγ 3 0 0 (by decide),
      twinsXYTargetMoment, twinsXZTargetMoment, quadTargetMoment]
    ring

private lemma k3_pure_axis_moments
    (M1 M2 M3 M3a M3b M2adj1 M2adj2 M3other1 M3other2 M111 δ γ : ℝ)
    {s l β : ℝ} (hs : s ≠ 0) (hl : l ∉ ({0, 1, -1} : Set ℝ)) (hβ : β ^ 2 = 1) :
    let w := k3PureAxisWeightsGeneral M1 M2 M3 M3a M3b M2adj1 M2adj2 M3other1 M3other2
      M111 s δ γ l β
    w 0 + w 1 + w 2 =
      (M2 - |M2adj1| - |M2adj2|) / s ^ 2 -
        k3ParamB M3a M3b M3other1 M3other2 M111 δ γ / s ^ 3 -
        β * (M3 + (M3a + M3b) * (δ ^ 2 - 1) - M1 * s ^ 2) / (l * s ^ 3) ∧
    w 0 * (β * s) + w 1 * (-β * s) + w 2 * (β * l * s) =
      M1 - δ ^ 2 / s ^ 2 * (M3a + M3b) ∧
    w 0 * (β * s) ^ 2 + w 1 * (-β * s) ^ 2 + w 2 * (β * l * s) ^ 2 =
      M2 - |M2adj1| - |M2adj2| -
        δ / s * (|M3a| + |M3other1| + |M3b| + |M3other2|) - γ / s * |M111| ∧
    w 0 * (β * s) ^ 3 + w 1 * (-β * s) ^ 3 + w 2 * (β * l * s) ^ 3 =
      M3 - M3a - M3b := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hl
  rcases hl with ⟨hl0, hl1, hln1⟩
  have hlm1 : l - 1 ≠ 0 := sub_ne_zero.mpr hl1
  have hlp1 : l + 1 ≠ 0 := fun h ↦ hln1 (by linarith)
  have hl2 : l ^ 2 - 1 ≠ 0 := by
    have hf : l ^ 2 - 1 = (l - 1) * (l + 1) := by ring
    rw [hf]; exact mul_ne_zero hlm1 hlp1
  dsimp only
  simp only [k3PureAxisWeightsGeneral_def, k3ParamB_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  rcases sq_eq_one_iff.mp hβ with rfl | rfl <;>
    exact ⟨by field_simp; ring, by field_simp; ring, by field_simp; ring, by field_simp; ring⟩

/-- General pure-axis linear subsystem solution: `k3PureAxisWeightsGeneral` solves
$\mathbf{P}_a \mathbf{w}_a = \widetilde{\boldsymbol{\mu}}_a$. -/
theorem pureAxisBlock_mulVec_k3PureAxisWeightsGeneral
    (M1 M2 M3 M3a M3b M2adj1 M2adj2 M3other1 M3other2 M111 : ℝ)
    {s δ γ l β : ℝ} (hs : s ≠ 0) (hl : l ∉ ({0, 1, -1} : Set ℝ)) (hβ : β ^ 2 = 1) :
    pureAxisBlock ![β * s, -β * s, β * l * s] *ᵥ
      k3PureAxisWeightsGeneral M1 M2 M3 M3a M3b M2adj1 M2adj2 M3other1 M3other2 M111 s δ γ l β =
      modifiedMomentK3X M1 M2 M3 M2adj1 M2adj2 M3a M3other1 M3b M3other2 M111 s δ γ := by
  rcases k3_pure_axis_moments M1 M2 M3 M3a M3b M2adj1 M2adj2 M3other1 M3other2 M111 δ γ
      hs hl hβ with ⟨-, h1, h2, h3⟩
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases i
  · simpa only [Fin.zero_eta, pureAxisBlock_apply, Fin.val_zero, zero_add, pow_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, modifiedMomentK3X_def,
      mul_comm] using h1
  · simpa only [Fin.mk_one, pureAxisBlock_apply, Fin.val_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, modifiedMomentK3X_def, mul_comm] using h2
  · simpa only [Fin.reduceFinMk, pureAxisBlock_apply, Fin.val_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, modifiedMomentK3X_def, mul_comm] using h3

/-- Standardized pure-axis linear subsystem solution ($M_1 = 0, M_2 = 1$). -/
theorem pureAxisBlock_mulVec_k3PureAxisWeights
    (M3 M3a M3b M2adj1 M2adj2 M3other1 M3other2 M111 : ℝ)
    {s δ γ l β : ℝ} (hs : s ≠ 0) (hl : l ∉ ({0, 1, -1} : Set ℝ)) (hβ : β ^ 2 = 1) :
    pureAxisBlock ![β * s, -β * s, β * l * s] *ᵥ
      k3PureAxisWeights M3 M3a M3b M2adj1 M2adj2 M3other1 M3other2 M111 s δ γ l β =
      modifiedMomentK3X 0 1 M3 M2adj1 M2adj2 M3a M3other1 M3b M3other2 M111 s δ γ := by
  rw [← k3PureAxisWeightsGeneral_std]
  exact pureAxisBlock_mulVec_k3PureAxisWeightsGeneral 0 1 M3 M3a M3b M2adj1 M2adj2 M3other1
    M3other2 M111 hs hl hβ

private lemma sum_fin9_eq {f : Fin 9 → ℝ} :
    (∑ j : Fin 9, f j) =
      (f 0 + f 1 + f 2) + (f 3 + f 4 + f 5) + (f 6 + f 7 + f 8) := by
  have h : (∑ j : Fin 9, f j) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight]; rfl
  rw [h]; ring

/-- Closed-form origin weight identity: when $M_{000} = 1$, $M_{100} = M_{010} = M_{001} = 0$, and
$M_{200} = M_{020} = M_{002} = 1$, the origin particle weight in `weightsK3Expanded` equals
`k3OriginWeightFormula`. -/
theorem weightsK3Expanded_zero_eq_originWeightFormula
    (M110 M101 M011 M300 M030 M003 M120 M210 M102 M201 M012 M021 M111 : ℝ)
    {s δ γ lx ly lz βx βy βz : ℝ} (hs : s ≠ 0) (hδ : δ ≠ 0) (hγ : γ ≠ 0)
    (hlx : lx ∉ ({0, 1, -1} : Set ℝ)) (hly : ly ∉ ({0, 1, -1} : Set ℝ))
    (hlz : lz ∉ ({0, 1, -1} : Set ℝ))
    (hβx : βx ^ 2 = 1) (hβy : βy ^ 2 = 1) (hβz : βz ^ 2 = 1) :
    weightsK3Expanded 1 0 0 0 1 1 1 M110 M101 M011
      M300 M030 M003 M120 M210 M102 M201 M012 M021 M111 s δ γ lx ly lz βx βy βz (Sum.inl ()) =
      k3OriginWeightFormula M110 M101 M011 M300 M030 M003 M120 M210 M102 M201 M012 M021 M111
        s δ γ lx ly lz βx βy βz := by
  rcases k3_pure_axis_moments 0 1 M300 M120 M102 M110 M101 M210 M201 M111 δ γ hs hlx hβx with
    ⟨hx0, -⟩
  rcases k3_pure_axis_moments 0 1 M030 M210 M012 M110 M011 M120 M021 M111 δ γ hs hly hβy with
    ⟨hy0, -⟩
  rcases k3_pure_axis_moments 0 1 M003 M201 M021 M101 M011 M102 M012 M111 δ γ hs hlz hβz with
    ⟨hz0, -⟩
  have hlx0 : lx ≠ 0 := fun h ↦ hlx (by simp [h])
  have hly0 : ly ≠ 0 := fun h ↦ hly (by simp [h])
  have hlz0 : lz ≠ 0 := fun h ↦ hlz (by simp [h])
  have hst : s / δ ≠ 0 := div_ne_zero hs hδ
  have hsq : s / γ ≠ 0 := div_ne_zero hs hγ
  rw [weightsK3Expanded_def, Sum.elim_inl, totalWeight_def]
  simp only [weightsK3NonOrigin_def, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [sum_fin9_eq, Fin.sum_univ_six, Fin.sum_univ_six, Fin.sum_univ_six, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    weightsK3TwinsXY_def, weightsK3TwinsXZ_def, weightsK3TwinsYZ_def, weightsK3Quad_apply]
  rw [hx0, hy0, hz0, k3OriginWeightFormula_def, k3ParamA0_def, k3ParamB0_def,
    k3ParamB_def, k3ParamB_def, k3ParamB_def]
  field_simp
  ring

/-- Full 32-particle order-$3$ moment-preservation theorem: for any finite 3D particle ensemble
`(vOrig, wOrig)` and valid parameters $s, \delta, \gamma \neq 0$, $l_x, l_y, l_z \notin
\{0, 1, -1\}$, $\beta_x^2 = \beta_y^2 = \beta_z^2 = 1$, the expanded 32-particle ensemble
`(velocitiesK3Expanded ..., weightsK3Expanded ...)` preserves all 20 discrete velocity moments of
order at most $3$. -/
theorem preservesMomentsUpTo_three_k3Expanded {ι : Type*} [Fintype ι]
    (vOrig : ι → EuclideanSpace ℝ (Fin 3)) (wOrig : ι → ℝ)
    {s δ γ lx ly lz βx βy βz : ℝ} (hs : s ≠ 0) (hδ : δ ≠ 0) (hγ : γ ≠ 0)
    (hlx : lx ∉ ({0, 1, -1} : Set ℝ)) (hly : ly ∉ ({0, 1, -1} : Set ℝ))
    (hlz : lz ∉ ({0, 1, -1} : Set ℝ))
    (hβx : βx ^ 2 = 1) (hβy : βy ^ 2 = 1) (hβz : βz ^ 2 = 1) :
    PreservesMomentsUpTo 3 vOrig wOrig
      (velocitiesK3Expanded
        (moment3D vOrig wOrig 1 1 0) (moment3D vOrig wOrig 1 0 1) (moment3D vOrig wOrig 0 1 1)
        (moment3D vOrig wOrig 1 2 0) (moment3D vOrig wOrig 2 1 0) (moment3D vOrig wOrig 1 0 2)
        (moment3D vOrig wOrig 2 0 1) (moment3D vOrig wOrig 0 1 2) (moment3D vOrig wOrig 0 2 1)
        (moment3D vOrig wOrig 1 1 1) s δ γ lx ly lz βx βy βz)
      (weightsK3Expanded
        (moment3D vOrig wOrig 0 0 0)
        (moment3D vOrig wOrig 1 0 0) (moment3D vOrig wOrig 0 1 0) (moment3D vOrig wOrig 0 0 1)
        (moment3D vOrig wOrig 2 0 0) (moment3D vOrig wOrig 0 2 0) (moment3D vOrig wOrig 0 0 2)
        (moment3D vOrig wOrig 1 1 0) (moment3D vOrig wOrig 1 0 1) (moment3D vOrig wOrig 0 1 1)
        (moment3D vOrig wOrig 3 0 0) (moment3D vOrig wOrig 0 3 0) (moment3D vOrig wOrig 0 0 3)
        (moment3D vOrig wOrig 1 2 0) (moment3D vOrig wOrig 2 1 0) (moment3D vOrig wOrig 1 0 2)
        (moment3D vOrig wOrig 2 0 1) (moment3D vOrig wOrig 0 1 2) (moment3D vOrig wOrig 0 2 1)
        (moment3D vOrig wOrig 1 1 1) s δ γ lx ly lz βx βy βz) := by
  set M000 := moment3D vOrig wOrig 0 0 0
  set M100 := moment3D vOrig wOrig 1 0 0
  set M010 := moment3D vOrig wOrig 0 1 0
  set M001 := moment3D vOrig wOrig 0 0 1
  set M200 := moment3D vOrig wOrig 2 0 0
  set M020 := moment3D vOrig wOrig 0 2 0
  set M002 := moment3D vOrig wOrig 0 0 2
  set M110 := moment3D vOrig wOrig 1 1 0
  set M101 := moment3D vOrig wOrig 1 0 1
  set M011 := moment3D vOrig wOrig 0 1 1
  set M300 := moment3D vOrig wOrig 3 0 0
  set M030 := moment3D vOrig wOrig 0 3 0
  set M003 := moment3D vOrig wOrig 0 0 3
  set M120 := moment3D vOrig wOrig 1 2 0
  set M210 := moment3D vOrig wOrig 2 1 0
  set M102 := moment3D vOrig wOrig 1 0 2
  set M201 := moment3D vOrig wOrig 2 0 1
  set M012 := moment3D vOrig wOrig 0 1 2
  set M021 := moment3D vOrig wOrig 0 2 1
  set M111 := moment3D vOrig wOrig 1 1 1
  rcases k3_pure_axis_moments M100 M200 M300 M120 M102 M110 M101 M210 M201 M111 δ γ hs hlx hβx with
    ⟨-, hx1, hx2, hx3⟩
  rcases k3_pure_axis_moments M010 M020 M030 M210 M012 M110 M011 M120 M021 M111 δ γ hs hly hβy with
    ⟨-, hy1, hy2, hy3⟩
  rcases k3_pure_axis_moments M001 M002 M003 M201 M021 M101 M011 M102 M012 M111 δ γ hs hlz hβz with
    ⟨-, hz1, hz2, hz3⟩
  have hst : s / δ ≠ 0 := div_ne_zero hs hδ
  have hsq : s / γ ≠ 0 := div_ne_zero hs hγ
  have h0 : ∀ {a b c : ℕ} (w0 : ℝ), a + b + c ≠ 0 →
      particleMoment (fun _ : Unit ↦ (0 : EuclideanSpace ℝ (Fin 3)))
        (fun _ : Unit ↦ w0) ![a, b, c] = 0 := by
    intro a b c w0 hne
    rw [particleMoment_def, Finset.univ_unique, Finset.sum_singleton,
      monomialEval_zero_vel_of_ne_zero, mul_zero]
    intro hvec
    have h00 := congr_fun hvec 0
    have h01 := congr_fun hvec 1
    have h02 := congr_fun hvec 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply]
      at h00 h01 h02
    omega
  rw [preservesMomentsUpTo_three_iff_moment3D]
  intro kx ky kz hle
  refine forall_order_le_three_3D
    (P := fun kx ky kz ↦
      moment3D
        (velocitiesK3Expanded M110 M101 M011 M120 M210 M102 M201 M012 M021 M111
          s δ γ lx ly lz βx βy βz)
        (weightsK3Expanded M000 M100 M010 M001 M200 M020 M002 M110 M101 M011
          M300 M030 M003 M120 M210 M102 M201 M012 M021 M111 s δ γ lx ly lz βx βy βz)
        kx ky kz = moment3D vOrig wOrig kx ky kz)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hle
  · rw [moment3D_zero_zero_zero, weightsK3Expanded_def, totalWeight_def, Fintype.sum_sum_type,
      Finset.univ_unique, Finset.sum_singleton, Sum.elim_inl, ← totalWeight_def]
    simp only [Sum.elim_inr]; ring
  all_goals
    rw [moment3D_def, velocitiesK3Expanded_def, weightsK3Expanded_def]
    dsimp only
    rw [particleMoment_sum_elim, h0 _ (by decide), zero_add, weightsK3NonOrigin_def]
    dsimp only
    rw [particleMoment_sum_elim, particleMoment_sum_elim, particleMoment_sum_elim,
      particleMoment_sum_elim]
    simp only [← moment3D_def]
    rw [moment3D_twinsXY_eval _ _ _ s δ hs hδ _ _ _ (by decide),
      moment3D_twinsXZ_eval _ _ _ s δ hs hδ _ _ _ (by decide),
      moment3D_twinsYZ_eval _ _ _ s δ hs hδ _ _ _ (by decide),
      moment3D_quad_eval _ s γ hs hγ _ _ _ (by decide),
      moment3D_eq_sum, sum_fin9_eq]
    simp only [twinsXYTargetMoment, twinsXZTargetMoment, twinsYZTargetMoment, quadTargetMoment,
      velocitiesK3PureAxis_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, vel3_apply_zero, vel3_apply_one, vel3_apply_two, pow_zero, pow_one,
      mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]
  · rw [hx1]; field_simp; ring
  · rw [hy1]; field_simp; ring
  · rw [hz1]; field_simp; ring
  · rw [hx2]; field_simp; ring
  · rw [hy2]; field_simp; ring
  · rw [hz2]; field_simp; ring
  · ring
  · ring
  · ring
  · linarith [hx3]
  · linarith [hy3]
  · linarith [hz3]
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring

/-- Matrix linear system form: $\widetilde{\mathbf{P}}\widetilde{\mathbf{w}} = \boldsymbol{\mu}$
holds for all 20 rows of `momentsIdxK3`. -/
theorem progenitorK3Expanded_mulVec_weightsK3Expanded {ι : Type*} [Fintype ι]
    (vOrig : ι → EuclideanSpace ℝ (Fin 3)) (wOrig : ι → ℝ)
    {s δ γ lx ly lz βx βy βz : ℝ} (hs : s ≠ 0) (hδ : δ ≠ 0) (hγ : γ ≠ 0)
    (hlx : lx ∉ ({0, 1, -1} : Set ℝ)) (hly : ly ∉ ({0, 1, -1} : Set ℝ))
    (hlz : lz ∉ ({0, 1, -1} : Set ℝ))
    (hβx : βx ^ 2 = 1) (hβy : βy ^ 2 = 1) (hβz : βz ^ 2 = 1) :
    progenitorK3Expanded
      (moment3D vOrig wOrig 1 1 0) (moment3D vOrig wOrig 1 0 1) (moment3D vOrig wOrig 0 1 1)
      (moment3D vOrig wOrig 1 2 0) (moment3D vOrig wOrig 2 1 0) (moment3D vOrig wOrig 1 0 2)
      (moment3D vOrig wOrig 2 0 1) (moment3D vOrig wOrig 0 1 2) (moment3D vOrig wOrig 0 2 1)
      (moment3D vOrig wOrig 1 1 1) s δ γ lx ly lz βx βy βz *ᵥ
    weightsK3Expanded
      (moment3D vOrig wOrig 0 0 0)
      (moment3D vOrig wOrig 1 0 0) (moment3D vOrig wOrig 0 1 0) (moment3D vOrig wOrig 0 0 1)
      (moment3D vOrig wOrig 2 0 0) (moment3D vOrig wOrig 0 2 0) (moment3D vOrig wOrig 0 0 2)
      (moment3D vOrig wOrig 1 1 0) (moment3D vOrig wOrig 1 0 1) (moment3D vOrig wOrig 0 1 1)
      (moment3D vOrig wOrig 3 0 0) (moment3D vOrig wOrig 0 3 0) (moment3D vOrig wOrig 0 0 3)
      (moment3D vOrig wOrig 1 2 0) (moment3D vOrig wOrig 2 1 0) (moment3D vOrig wOrig 1 0 2)
      (moment3D vOrig wOrig 2 0 1) (moment3D vOrig wOrig 0 1 2) (moment3D vOrig wOrig 0 2 1)
      (moment3D vOrig wOrig 1 1 1) s δ γ lx ly lz βx βy βz =
    momentVec momentsIdxK3 vOrig wOrig := by
  have hpres := preservesMomentsUpTo_iff.mp
    (preservesMomentsUpTo_three_k3Expanded vOrig wOrig hs hδ hγ hlx hly hlz hβx hβy hβz)
  rw [progenitorK3Expanded, progenitorMatrix_mulVec_eq_momentVec_iff, preservesMomentsOn_iff]
  rintro _ ⟨i, rfl⟩
  apply hpres
  rw [momentsIdxK3_def, momentOrder_def, Fin.sum_univ_three]
  fin_cases i <;> decide

/-- Standardized 26-particle **K3** moment-preservation theorem: when `(vOrig, wOrig)` has
standardized moments up to order $2$ (`IsStandardized3D vOrig wOrig`), the 26-particle scheme
`(velocitiesK3Std26 ..., weightsK3Std26 ...)` preserves all 20 discrete velocity moments of order at
most $3$. -/
theorem preservesMomentsUpTo_three_k3Std26 {ι : Type*} [Fintype ι]
    (vOrig : ι → EuclideanSpace ℝ (Fin 3)) (wOrig : ι → ℝ)
    (hStd : IsStandardized3D vOrig wOrig)
    {s δ γ lx ly lz βx βy βz : ℝ} (hs : s ≠ 0) (hδ : δ ≠ 0) (hγ : γ ≠ 0)
    (hlx : lx ∉ ({0, 1, -1} : Set ℝ)) (hly : ly ∉ ({0, 1, -1} : Set ℝ))
    (hlz : lz ∉ ({0, 1, -1} : Set ℝ))
    (hβx : βx ^ 2 = 1) (hβy : βy ^ 2 = 1) (hβz : βz ^ 2 = 1) :
    PreservesMomentsUpTo 3 vOrig wOrig
      (velocitiesK3Std26
        (moment3D vOrig wOrig 1 2 0) (moment3D vOrig wOrig 2 1 0) (moment3D vOrig wOrig 1 0 2)
        (moment3D vOrig wOrig 2 0 1) (moment3D vOrig wOrig 0 1 2) (moment3D vOrig wOrig 0 2 1)
        (moment3D vOrig wOrig 1 1 1) s δ γ lx ly lz βx βy βz)
      (weightsK3Std26
        (moment3D vOrig wOrig 3 0 0) (moment3D vOrig wOrig 0 3 0) (moment3D vOrig wOrig 0 0 3)
        (moment3D vOrig wOrig 1 2 0) (moment3D vOrig wOrig 2 1 0) (moment3D vOrig wOrig 1 0 2)
        (moment3D vOrig wOrig 2 0 1) (moment3D vOrig wOrig 0 1 2) (moment3D vOrig wOrig 0 2 1)
        (moment3D vOrig wOrig 1 1 1) s δ γ lx ly lz βx βy βz) := by
  have h32 := preservesMomentsUpTo_iff.mp
    (preservesMomentsUpTo_three_k3Expanded vOrig wOrig hs hδ hγ hlx hly hlz hβx hβy hβz)
  rcases isStandardized3D_iff.mp hStd with
    ⟨h000, h100, h010, h001, h200, h020, h002, h110, h101, h011⟩
  rw [h000, h100, h010, h001, h200, h020, h002, h110, h101, h011] at h32
  set M300 := moment3D vOrig wOrig 3 0 0
  set M030 := moment3D vOrig wOrig 0 3 0
  set M003 := moment3D vOrig wOrig 0 0 3
  set M120 := moment3D vOrig wOrig 1 2 0
  set M210 := moment3D vOrig wOrig 2 1 0
  set M102 := moment3D vOrig wOrig 1 0 2
  set M201 := moment3D vOrig wOrig 2 0 1
  set M012 := moment3D vOrig wOrig 0 1 2
  set M021 := moment3D vOrig wOrig 0 2 1
  set M111 := moment3D vOrig wOrig 1 1 1
  have hmoms : ∀ k : Fin 3 → ℕ,
      particleMoment
        (velocitiesK3Std26 M120 M210 M102 M201 M012 M021 M111 s δ γ lx ly lz βx βy βz)
        (weightsK3Std26 M300 M030 M003 M120 M210 M102 M201 M012 M021 M111
          s δ γ lx ly lz βx βy βz) k =
      particleMoment
        (velocitiesK3Expanded 0 0 0 M120 M210 M102 M201 M012 M021 M111 s δ γ lx ly lz βx βy βz)
        (weightsK3Expanded 1 0 0 0 1 1 1 0 0 0 M300 M030 M003 M120 M210 M102 M201 M012 M021 M111
          s δ γ lx ly lz βx βy βz) k := by
    intro k
    have htw : totalWeight
        (Sum.elim
          ![k3PureAxisWeights M300 M120 M102 0 0 M210 M201 M111 s δ γ lx βx 0,
            k3PureAxisWeights M300 M120 M102 0 0 M210 M201 M111 s δ γ lx βx 1,
            k3PureAxisWeights M300 M120 M102 0 0 M210 M201 M111 s δ γ lx βx 2,
            k3PureAxisWeights M030 M210 M012 0 0 M120 M021 M111 s δ γ ly βy 0,
            k3PureAxisWeights M030 M210 M012 0 0 M120 M021 M111 s δ γ ly βy 1,
            k3PureAxisWeights M030 M210 M012 0 0 M120 M021 M111 s δ γ ly βy 2,
            k3PureAxisWeights M003 M201 M021 0 0 M102 M012 M111 s δ γ lz βz 0,
            k3PureAxisWeights M003 M201 M021 0 0 M102 M012 M111 s δ γ lz βz 1,
            k3PureAxisWeights M003 M201 M021 0 0 M102 M012 M111 s δ γ lz βz 2]
          (Sum.elim
            (Sum.elim
              ![|M120| / (2 * (s / δ) ^ 3), |M120| / (2 * (s / δ) ^ 3),
                |M210| / (2 * (s / δ) ^ 3), |M210| / (2 * (s / δ) ^ 3)]
              (Sum.elim
                ![|M102| / (2 * (s / δ) ^ 3), |M102| / (2 * (s / δ) ^ 3),
                  |M201| / (2 * (s / δ) ^ 3), |M201| / (2 * (s / δ) ^ 3)]
                ![|M012| / (2 * (s / δ) ^ 3), |M012| / (2 * (s / δ) ^ 3),
                  |M021| / (2 * (s / δ) ^ 3), |M021| / (2 * (s / δ) ^ 3)]))
            (weightsK3Quad M111 s γ))) =
        totalWeight (weightsK3NonOrigin 0 0 0 1 1 1 0 0 0
          M300 M030 M003 M120 M210 M102 M201 M012 M021 M111 s δ γ lx ly lz βx βy βz) := by
      simp only [totalWeight_def, weightsK3NonOrigin_def, k3PureAxisWeightsGeneral_std,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        weightsK3TwinsXY_def, weightsK3TwinsXZ_def, weightsK3TwinsYZ_def]
      rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four,
        Fin.sum_univ_six, Fin.sum_univ_six, Fin.sum_univ_six]
      simp only [abs_zero, zero_div, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
    rw [velocitiesK3Std26_def, weightsK3Std26_def, velocitiesK3Expanded_def, weightsK3Expanded_def]
    dsimp only
    rw [htw]
    simp only [particleMoment_sum_elim, weightsK3NonOrigin_def, k3PureAxisWeightsGeneral_std]
    congr 3
    rw [velocitiesK3TwinsXY_def, weightsK3TwinsXY_def,
      velocitiesK3TwinsXZ_def, weightsK3TwinsXZ_def,
      velocitiesK3TwinsYZ_def, weightsK3TwinsYZ_def]
    simp only [particleMoment_def, Fin.sum_univ_four, Fin.sum_univ_six,
      abs_zero, zero_div, zero_mul, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
  rw [preservesMomentsUpTo_iff]
  intro k hk
  rw [hmoms k]
  exact h32 k hk

end Papers.arxiv_2509_13259

end

end
