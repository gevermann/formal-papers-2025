module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vienna B. Rossmanith, "A Modified BGK
   Collision Operator for Exact Conservation in Numerical Solutions of Boltzmann-BGK",
   arXiv:2511.20664, https://arxiv.org/abs/2511.20664v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.AlgebraicStability
public import PaperLib.NumericalAnalysis.TimeIntegration.IMEXRungeKutta
public import Papers.arxiv_2511_20664.ContinuousBGK
public import Papers.arxiv_2511_20664.PhaseSpaceMesh

/-!
# TR-BDF2 Collision Sub-Step and Standard Discrete Maxwellian Non-Conservation

This module formalizes the TR-BDF2 collision sub-step of Section 3.2 and the non-conservation
analysis of Section 4 of Rossmanith, *A Modified BGK Collision Operator for Exact Conservation in
Numerical Solutions of Boltzmann-BGK* (`arXiv:2511.20664`):

1. **Three-stage TR-BDF2 Butcher tableau (`trbdf2Tableau`)**: the second-order, stiffly accurate,
   $A$-stable, and $L$-stable diagonally implicit Runge–Kutta tableau with matrix
   $$A = \begin{pmatrix} 0 & 0 & 0 \\ 1/4 & 1/4 & 0 \\ 1/3 & 1/3 & 1/3 \end{pmatrix}, \qquad
     b = \begin{pmatrix} 1/3 \\ 1/3 \\ 1/3 \end{pmatrix}, \qquad
     c = \begin{pmatrix} 0 \\ 1/2 \\ 1 \end{pmatrix},$$
   and rational stability function $R(z) = \frac{12 + 5z}{(4 - z)(3 - z)}$.
2. **Closed-form BGK relaxation update (`\eqref{eqn:collision-update}`)**: elimination of the
   two-stage TR-BDF2 system `(133)–(134)` on
   $\partial_t f = \frac{1}{\varepsilon}(\mathcal{M}^n - f)$ to obtain
   $f^{n+1}_{ij} = \theta \mathcal{M}^n_{ij} + (1 - \theta) f^n_{ij}$ with
   $$\theta =
     \frac{\Delta t(\Delta t + 12\varepsilon)}
       {(\Delta t + 3\varepsilon)(\Delta t + 4\varepsilon)},$$
   its asymptotic-preserving limit $\theta \to 1$ as $\varepsilon \to 0^+$, and its half-step
   evaluation at $\Delta t / 2$.
3. **Standard discrete Maxwellian & non-conservation (`\eqref{eqn:non-matching-moments}`)**:
   discrete standardized velocity $\mu_{ij} = (v_j - u_i)/\sqrt{T_i}$, unmodified discrete
   Maxwell–Boltzmann distribution $\mathcal{M}_{ij}$, characterization of discrete moment
   conservation, and an explicit positive grid witness showing strict mass and energy
   non-conservation under the unmodified collision step.

## Main declarations

* `Papers.arxiv_2511_20664.trbdf2Tableau`: the 3-stage TR-BDF2 Butcher tableau.
* `Papers.arxiv_2511_20664.trbdf2Tableau_isNodeConsistent`,
  `Papers.arxiv_2511_20664.trbdf2Tableau_isStifflyAccurate`,
  `Papers.arxiv_2511_20664.trbdf2Tableau_isOrderTwo`,
  `Papers.arxiv_2511_20664.trbdf2Tableau_stabilityFunction`,
  `Papers.arxiv_2511_20664.trbdf2Tableau_isAStable`,
  `Papers.arxiv_2511_20664.trbdf2Tableau_isLStable`,
  `Papers.arxiv_2511_20664.trbdf2Tableau_isStageSolution_iff`: order, stability function,
  $A$-stability, $L$-stability, and stage-solution characterization of TR-BDF2.
* `Papers.arxiv_2511_20664.collisionTheta`,
  `Papers.arxiv_2511_20664.trbdf2_twoStage_eq_collisionTheta`,
  `Papers.arxiv_2511_20664.trbdf2Tableau_stageOut_eq_collisionTheta`,
  `Papers.arxiv_2511_20664.tendsto_collisionTheta_nhdsWithin_zero`,
  `Papers.arxiv_2511_20664.collisionTheta_half_dt`: closed-form TR-BDF2 BGK relaxation weight,
  Butcher stage-output reduction, asymptotic-preserving limit, and half-step formula.
* `Papers.arxiv_2511_20664.standardizedVel`, `Papers.arxiv_2511_20664.discreteMaxwellian`,
  `Papers.arxiv_2511_20664.standardCollisionStep`,
  `Papers.arxiv_2511_20664.standardCollisionStep_discreteMass_eq_iff`,
  `Papers.arxiv_2511_20664.standardCollisionStep_discreteMomentum_eq_iff`,
  `Papers.arxiv_2511_20664.standardCollisionStep_discreteEnergy_eq_iff`,
  `Papers.arxiv_2511_20664.exists_standardCollisionStep_nonconserving`: unmodified discrete BGK
  collision step and strict non-conservation witness.

## Source correspondence

* `sec3_numerical.tex` (`\label{eqn:discrete_moments}`–`\label{eqn:collision-update}`, lines
  105–142): `standardizedVel`, `discreteMaxwellian`, `trbdf2Tableau`, `collisionTheta`,
  `trbdf2_twoStage_eq_collisionTheta`, `collisionTheta_half_dt`.
* `sec4_modified.tex` (`\label{eqn:non-matching-moments}`, lines 5–27): `standardCollisionStep`,
  `standardCollisionStep_discreteMass_eq_iff`, `exists_standardCollisionStep_nonconserving`.

## Source notes

See `Papers/arxiv_2511_20664/Errata.lean` and `Papers/arxiv_2511_20664/README.md`
(`## Formalization Notes`) for the half-step coefficient discrepancy between `sec3_numerical.tex`
line 142 and Algorithm 2 (`\label{alg:alg-timestep}`, line 133).
-/

@[expose] public section

namespace Papers.arxiv_2511_20664

open Filter Finset Matrix Real
open scoped Topology

/-! ### Three-Stage TR-BDF2 Butcher Tableau and Stability -/

section TRBDF2

/-- The 3-stage, 2nd-order, stiffly accurate, $L$-stable TR-BDF2 Butcher tableau
(`\eqref{eqn:generic-trbdf2}`):
$$A = \begin{pmatrix} 0 & 0 & 0 \\ 1/4 & 1/4 & 0 \\ 1/3 & 1/3 & 1/3 \end{pmatrix}, \qquad
  b = \begin{pmatrix} 1/3 \\ 1/3 \\ 1/3 \end{pmatrix}, \qquad
  c = \begin{pmatrix} 0 \\ 1/2 \\ 1 \end{pmatrix}.$$ -/
noncomputable def trbdf2Tableau : ButcherTableau 3 where
  matrix := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 1, 0 => 1 / 4
    | 1, 1 => 1 / 4
    | 2, 0 => 1 / 3
    | 2, 1 => 1 / 3
    | 2, 2 => 1 / 3
    | _, _ => 0
  weights := fun _ ↦ 1 / 3
  nodes := fun i ↦
    match i.1 with
    | 0 => 0
    | 1 => 1 / 2
    | _ => 1

/-- Definitional unfolding of `trbdf2Tableau`. -/
lemma trbdf2Tableau_def :
    trbdf2Tableau =
      ⟨Matrix.of fun i j ↦
          match i.1, j.1 with
          | 1, 0 => 1 / 4
          | 1, 1 => 1 / 4
          | 2, 0 => 1 / 3
          | 2, 1 => 1 / 3
          | 2, 2 => 1 / 3
          | _, _ => 0,
        fun _ ↦ 1 / 3,
        fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | _ => 1⟩ := rfl

@[simp, grind =] lemma trbdf2Tableau_weights (i : Fin 3) :
    trbdf2Tableau.weights i = 1 / 3 := rfl
@[simp, grind =] lemma trbdf2Tableau_nodes_zero : trbdf2Tableau.nodes 0 = 0 := rfl
@[simp, grind =] lemma trbdf2Tableau_nodes_one : trbdf2Tableau.nodes 1 = 1 / 2 := rfl
@[simp, grind =] lemma trbdf2Tableau_nodes_two : trbdf2Tableau.nodes 2 = 1 := rfl

/-- `trbdf2Tableau` is node-consistent (`∑ j, A_{ij} = c_i`). -/
theorem trbdf2Tableau_isNodeConsistent : trbdf2Tableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i
  fin_cases i <;> simp [Fin.sum_univ_three, trbdf2Tableau_def] <;> norm_num

/-- `trbdf2Tableau` is diagonally implicit. -/
theorem trbdf2Tableau_isDiagonallyImplicit : trbdf2Tableau.IsDiagonallyImplicit := by
  rw [ButcherTableau.isDiagonallyImplicit_iff]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [trbdf2Tableau_def]

/-- `trbdf2Tableau` is stiffly accurate (`b_j = A_{2,j}`). -/
theorem trbdf2Tableau_isStifflyAccurate : trbdf2Tableau.IsStifflyAccurate := by
  rw [ButcherTableau.isStifflyAccurate_iff]
  intro j
  fin_cases j <;> rfl

/-- `trbdf2Tableau` satisfies the classical order-2 Butcher conditions. -/
theorem trbdf2Tableau_isOrderTwo : trbdf2Tableau.IsOrderTwo := by
  rw [ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_three, Fin.isValue, trbdf2Tableau_weights, trbdf2Tableau_nodes_zero,
    trbdf2Tableau_nodes_one, trbdf2Tableau_nodes_two]
  constructor <;> norm_num

/-- Determinant of the `trbdf2Tableau` stability pencil:
$\det(I_3 - z A_{\mathbb{C}}) = (1 - z / 4)(1 - z / 3)$. -/
theorem det_trbdf2Tableau_stabilityPencil (z : ℂ) :
    (trbdf2Tableau.stabilityPencil z).det = (1 - z / 4) * (1 - z / 3) := by
  rw [Matrix.det_fin_three]
  simp only [ButcherTableau.stabilityPencil_apply, Matrix.one_apply, Fin.isValue, trbdf2Tableau_def,
    Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  push_cast
  ring

/-- Closed-form rational stability function
$$R(z) = \frac{12 + 5z}{(4 - z)(3 - z)}$$
for `trbdf2Tableau` whenever $z \ne 4$ and $z \ne 3$. -/
theorem trbdf2Tableau_stabilityFunction {z : ℂ} (hz4 : z ≠ 4) (hz3 : z ≠ 3) :
    trbdf2Tableau.stabilityFunction z = (12 + 5 * z) / ((4 - z) * (3 - z)) := by
  have h14 : 1 - z / 4 ≠ 0 := by
    intro h
    apply hz4
    linear_combination -4 * h
  have h13 : 1 - z / 3 ≠ 0 := by
    intro h
    apply hz3
    linear_combination -3 * h
  have hdet_ne : (trbdf2Tableau.stabilityPencil z).det ≠ 0 := by
    rw [det_trbdf2Tableau_stabilityPencil]
    exact mul_ne_zero h14 h13
  rw [trbdf2Tableau.stabilityFunction_eq_det_div hdet_ne, det_trbdf2Tableau_stabilityPencil]
  have hnum :
      (trbdf2Tableau.stabilityPencil z +
        z • Matrix.vecMulVec 1 trbdf2Tableau.complexWeights).det =
        (12 + 5 * z) / 12 := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.add_apply, ButcherTableau.stabilityPencil_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Pi.one_apply, ButcherTableau.complexWeights_apply, smul_eq_mul,
      Matrix.one_apply, Fin.isValue, trbdf2Tableau_def, Matrix.of_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    push_cast
    ring
  rw [hnum]
  field_simp [h14, h13, sub_ne_zero.mpr hz4.symm, sub_ne_zero.mpr hz3.symm]
  ring

/-- `trbdf2Tableau` is $A$-stable (`‖R(z)‖ ≤ 1` for all `z : ℂ` with `z.re ≤ 0`). -/
theorem trbdf2Tableau_isAStable : trbdf2Tableau.IsAStable := by
  rw [ButcherTableau.isAStable_iff]
  intro z hz
  have hz4 : z ≠ 4 := fun h ↦ by
    rw [h] at hz
    norm_num at hz
  have hz3 : z ≠ 3 := fun h ↦ by
    rw [h] at hz
    norm_num at hz
  have h14 : 1 - z / 4 ≠ 0 := fun h ↦ hz4 (by linear_combination -4 * h)
  have h13 : 1 - z / 3 ≠ 0 := fun h ↦ hz3 (by linear_combination -3 * h)
  have hdet_ne : (trbdf2Tableau.stabilityPencil z).det ≠ 0 := by
    rw [det_trbdf2Tableau_stabilityPencil]
    exact mul_ne_zero h14 h13
  refine ⟨hdet_ne, ?_⟩
  rw [trbdf2Tableau_stabilityFunction hz4 hz3, norm_div]
  have hden_ne : (4 - z) * (3 - z) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hz4.symm) (sub_ne_zero.mpr hz3.symm)
  have hden_pos : 0 < ‖(4 - z) * (3 - z)‖ := norm_pos_iff.mpr hden_ne
  rw [div_le_one hden_pos, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_mul, mul_pow,
    Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  have hdiff :
      Complex.normSq (4 - z) * Complex.normSq (3 - z) - Complex.normSq (12 + 5 * z) =
        -288 * z.re + 48 * z.re ^ 2 - 14 * z.re * (z.re ^ 2 + z.im ^ 2) +
          (z.re ^ 2 + z.im ^ 2) ^ 2 := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hnonneg :
      0 ≤ -288 * z.re + 48 * z.re ^ 2 - 14 * z.re * (z.re ^ 2 + z.im ^ 2) +
        (z.re ^ 2 + z.im ^ 2) ^ 2 := by
    have h1 : 0 ≤ -288 * z.re := by nlinarith
    have h2 : 0 ≤ 48 * z.re ^ 2 := by positivity
    have h3 : 0 ≤ -14 * z.re * (z.re ^ 2 + z.im ^ 2) := by
      have hsq : 0 ≤ z.re ^ 2 + z.im ^ 2 := by positivity
      nlinarith
    have h4 : 0 ≤ (z.re ^ 2 + z.im ^ 2) ^ 2 := by positivity
    linarith
  linarith

/-- `trbdf2Tableau` is $L$-stable (`IsAStable` and `R(z) → 0` as `‖z‖ → ∞`). -/
theorem trbdf2Tableau_isLStable : trbdf2Tableau.IsLStable := by
  refine ⟨trbdf2Tableau_isAStable, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  have hbound : ∃ R : ℝ, 8 ≤ R ∧ 28 / R < ε := by
    refine ⟨max 8 (28 / ε + 1), le_max_left _ _, ?_⟩
    have hR : 28 / ε < max 8 (28 / ε + 1) := by
      have : 28 / ε < 28 / ε + 1 := lt_add_one _
      exact lt_of_lt_of_le this (le_max_right _ _)
    have hR_pos : 0 < max 8 (28 / ε + 1) := by positivity
    rw [div_lt_iff₀ hR_pos]
    rw [div_lt_iff₀ hε] at hR
    linarith
  obtain ⟨R, hR8, hRε⟩ := hbound
  filter_upwards [eventually_cobounded_le_norm (E := ℂ) R] with z hz
  have hz8 : 8 ≤ ‖z‖ := le_trans hR8 hz
  have hz4 : z ≠ 4 := fun h ↦ by
    rw [h] at hz8
    norm_num at hz8
  have hz3 : z ≠ 3 := fun h ↦ by
    rw [h] at hz8
    norm_num at hz8
  rw [dist_zero_right, trbdf2Tableau_stabilityFunction hz4 hz3, norm_div, norm_mul]
  have h4 : ‖z‖ / 2 ≤ ‖4 - z‖ := by
    have htri : ‖z‖ - ‖(4 : ℂ)‖ ≤ ‖z - 4‖ := norm_sub_norm_le z 4
    rw [norm_sub_rev] at htri
    norm_num at htri ⊢
    linarith
  have h3 : ‖z‖ / 2 ≤ ‖3 - z‖ := by
    have htri : ‖z‖ - ‖(3 : ℂ)‖ ≤ ‖z - 3‖ := norm_sub_norm_le z 3
    rw [norm_sub_rev] at htri
    norm_num at htri ⊢
    linarith
  have hnum : ‖12 + 5 * z‖ ≤ 7 * ‖z‖ := by
    have htri : ‖12 + 5 * z‖ ≤ ‖(12 : ℂ)‖ + ‖5 * z‖ := norm_add_le _ _
    rw [norm_mul] at htri
    norm_num at htri ⊢
    linarith
  have hden : ‖z‖ ^ 2 / 4 ≤ ‖4 - z‖ * ‖3 - z‖ := by
    have hpos : 0 ≤ ‖z‖ / 2 := by positivity
    calc
      ‖z‖ ^ 2 / 4 = (‖z‖ / 2) * (‖z‖ / 2) := by ring
      _ ≤ ‖4 - z‖ * ‖3 - z‖ := mul_le_mul h4 h3 hpos (norm_nonneg _)
  have hden_pos : 0 < ‖4 - z‖ * ‖3 - z‖ := by
    have : 0 < ‖z‖ ^ 2 / 4 := by positivity
    linarith
  have hdiv1 : ‖12 + 5 * z‖ / (‖4 - z‖ * ‖3 - z‖) ≤ (7 * ‖z‖) / (‖z‖ ^ 2 / 4) :=
    div_le_div₀ (by positivity) hnum (by positivity) hden
  have hsimp : (7 * ‖z‖) / (‖z‖ ^ 2 / 4) = 28 / ‖z‖ := by
    have hzne : ‖z‖ ≠ 0 := by linarith
    field_simp
    ring
  have hdiv2 : 28 / ‖z‖ ≤ 28 / R :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hz
  linarith

/-- Stage-solution equivalence for `trbdf2Tableau`: a 3-stage vector $Y : \mathrm{Fin}\,3 \to
\mathbb{R}$ solves `trbdf2Tableau.IsStageSolution g dt y₀ Y` if and only if $Y_0 = y_0$ and
$(Y_1, Y_2)$ satisfies the two-stage TR-BDF2 recurrence (`sec3_numerical.tex` `(122)–(123)`). -/
theorem trbdf2Tableau_isStageSolution_iff (g : ℝ → ℝ) (dt y₀ : ℝ) (Y : Fin 3 → ℝ) :
    trbdf2Tableau.IsStageSolution g dt y₀ Y ↔
      Y 0 = y₀ ∧
      Y 1 = y₀ + (dt / 4) * (g (Y 0) + g (Y 1)) ∧
      3 * Y 2 - 4 * Y 1 + y₀ = dt * g (Y 2) := by
  rw [ButcherTableau.isStageSolution_iff_forall]
  have hs0 :
      (y₀ + dt • ∑ j : Fin 3, trbdf2Tableau.matrix 0 j • g (Y j) = Y 0) ↔ Y 0 = y₀ := by
    simp only [smul_eq_mul, Fin.sum_univ_three, Fin.isValue, trbdf2Tableau_def,
      Matrix.of_apply, Fin.val_zero]
    norm_num
    exact eq_comm
  have hs1 :
      (y₀ + dt • ∑ j : Fin 3, trbdf2Tableau.matrix 1 j • g (Y j) = Y 1) ↔
        Y 1 = y₀ + (dt / 4) * (g (Y 0) + g (Y 1)) := by
    simp only [smul_eq_mul, Fin.sum_univ_three, Fin.isValue, trbdf2Tableau_def,
      Matrix.of_apply, Fin.val_zero, Fin.val_one]
    norm_num
    constructor <;> intro h <;> linarith
  have hs2 :
      (y₀ + dt • ∑ j : Fin 3, trbdf2Tableau.matrix 2 j • g (Y j) = Y 2) ↔
        y₀ + (dt / 3) * (g (Y 0) + g (Y 1) + g (Y 2)) = Y 2 := by
    simp only [smul_eq_mul, Fin.sum_univ_three, Fin.isValue, trbdf2Tableau_def,
      Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    have h0 : Y 0 = y₀ := hs0.mp (h 0)
    have h1 : Y 1 = y₀ + (dt / 4) * (g (Y 0) + g (Y 1)) := hs1.mp (h 1)
    have h2 : y₀ + (dt / 3) * (g (Y 0) + g (Y 1) + g (Y 2)) = Y 2 := hs2.mp (h 2)
    refine ⟨h0, h1, ?_⟩
    linarith
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i
    · exact hs0.mpr h0
    · exact hs1.mpr h1
    · refine hs2.mpr ?_
      linarith

end TRBDF2

/-! ### Closed-Form TR-BDF2 Collision Update and Asymptotic-Preserving Limit -/

section CollisionUpdate

/-- TR-BDF2 relaxation weight for time step $\Delta t$ and Knudsen number $\varepsilon$
(`\eqref{eqn:collision-update}`):
$$\theta(\Delta t, \varepsilon) = \frac{\Delta t (\Delta t + 12\varepsilon)}
  {(\Delta t + 3\varepsilon)(\Delta t + 4\varepsilon)}.$$ -/
noncomputable def collisionTheta (dt eps : ℝ) : ℝ :=
  dt * (dt + 12 * eps) / ((dt + 3 * eps) * (dt + 4 * eps))

/-- Definitional unfolding of `collisionTheta`. -/
lemma collisionTheta_def (dt eps : ℝ) :
    collisionTheta dt eps =
      dt * (dt + 12 * eps) / ((dt + 3 * eps) * (dt + 4 * eps)) := rfl

/-- Exact formula for `1 - collisionTheta dt eps` whenever $\Delta t + 3\varepsilon \ne 0$ and
$\Delta t + 4\varepsilon \ne 0$. -/
theorem one_sub_collisionTheta {dt eps : ℝ}
    (h3 : dt + 3 * eps ≠ 0) (h4 : dt + 4 * eps ≠ 0) :
    1 - collisionTheta dt eps =
      eps * (12 * eps - 5 * dt) / ((dt + 3 * eps) * (dt + 4 * eps)) := by
  have hden : (dt + 3 * eps) * (dt + 4 * eps) ≠ 0 := mul_ne_zero h3 h4
  rw [collisionTheta_def, one_sub_div hden]
  ring

/-- **Two-stage TR-BDF2 reduction (`(133)–(140)`)**: for $\Delta t \ge 0$ and $\varepsilon > 0$,
any solution $(f^{\star}_{ij}, f^{n+1}_{ij})$ of the two-stage TR-BDF2 collision equations
$$f^{\star}_{ij} = f^n_{ij} + \frac{\Delta t}{4\varepsilon}
    (2\mathcal{M}^n_{ij} - f^n_{ij} - f^{\star}_{ij}), \qquad
  3 f^{n+1}_{ij} - 4 f^{\star}_{ij} + f^n_{ij} =
    \frac{\Delta t}{\varepsilon} (\mathcal{M}^n_{ij} - f^{n+1}_{ij})$$
equals $f^{n+1}_{ij} = \theta(\Delta t, \varepsilon) \mathcal{M}^n_{ij} +
(1 - \theta(\Delta t, \varepsilon)) f^n_{ij}$. -/
theorem trbdf2_twoStage_eq_collisionTheta {f0 M fStar f1 dt eps : ℝ}
    (hdt : 0 ≤ dt) (heps : 0 < eps)
    (hStage1 : fStar = f0 + (dt / (4 * eps)) * (2 * M - f0 - fStar))
    (hStage2 : 3 * f1 - 4 * fStar + f0 = (dt / eps) * (M - f1)) :
    f1 = collisionTheta dt eps * M + (1 - collisionTheta dt eps) * f0 := by
  have h4e : 4 * eps + dt ≠ 0 := by linarith
  have h3e : 3 * eps + dt ≠ 0 := by linarith
  have hStar : (4 * eps + dt) * fStar = (4 * eps - dt) * f0 + 2 * dt * M := by
    have h1 : 4 * eps * fStar = 4 * eps * f0 + dt * (2 * M - f0 - fStar) := by
      calc
        4 * eps * fStar = 4 * eps * (f0 + (dt / (4 * eps)) * (2 * M - f0 - fStar)) := by
          rw [← hStage1]
        _ = 4 * eps * f0 + (4 * eps * (dt / (4 * eps))) * (2 * M - f0 - fStar) := by ring
        _ = 4 * eps * f0 + dt * (2 * M - f0 - fStar) := by
          rw [mul_div_cancel₀ _ (by linarith)]
    linarith
  have h1eq : (3 * eps + dt) * f1 = 4 * eps * fStar - eps * f0 + dt * M := by
    have h2 : eps * (3 * f1 - 4 * fStar + f0) = eps * ((dt / eps) * (M - f1)) :=
      congrArg (eps * ·) hStage2
    rw [← mul_assoc, mul_div_cancel₀ _ heps.ne'] at h2
    linarith
  have hcomb : (dt + 3 * eps) * (dt + 4 * eps) * f1 =
      dt * (dt + 12 * eps) * M + eps * (12 * eps - 5 * dt) * f0 := by
    calc
      (dt + 3 * eps) * (dt + 4 * eps) * f1
          = (4 * eps + dt) * ((3 * eps + dt) * f1) := by ring
      _ = (4 * eps + dt) * (4 * eps * fStar - eps * f0 + dt * M) := by rw [h1eq]
      _ = 4 * eps * ((4 * eps + dt) * fStar) + (4 * eps + dt) * (dt * M - eps * f0) := by ring
      _ = 4 * eps * ((4 * eps - dt) * f0 + 2 * dt * M) +
            (4 * eps + dt) * (dt * M - eps * f0) := by rw [hStar]
      _ = dt * (dt + 12 * eps) * M + eps * (12 * eps - 5 * dt) * f0 := by ring
  have hden : (dt + 3 * eps) * (dt + 4 * eps) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  rw [one_sub_collisionTheta (by linarith) (by linarith), collisionTheta_def]
  field_simp [hden]
  linarith

/-- **Butcher stage-output reduction for the BGK relaxation ODE (`\eqref{eqn:collision-update}`)**:
for $\Delta t \ge 0$ and $\varepsilon > 0$, any 3-stage TR-BDF2 solution $Y$ for
$g(y) = \frac{1}{\varepsilon}(\mathcal{M} - y)$ starting from $f^n$ has stage output
$\theta(\Delta t, \varepsilon)\mathcal{M} + (1 - \theta(\Delta t, \varepsilon))f^n$. -/
theorem trbdf2Tableau_stageOut_eq_collisionTheta {f0 M dt eps : ℝ}
    (hdt : 0 ≤ dt) (heps : 0 < eps) {Y : Fin 3 → ℝ}
    (hY : trbdf2Tableau.IsStageSolution (fun y ↦ (1 / eps) * (M - y)) dt f0 Y) :
    trbdf2Tableau.stageOut (fun y ↦ (1 / eps) * (M - y)) dt f0 Y =
      collisionTheta dt eps * M + (1 - collisionTheta dt eps) * f0 := by
  rw [ButcherTableau.stageOut_eq_last_of_isStageSolution trbdf2Tableau_isStifflyAccurate hY]
  obtain ⟨h0, h1, h2⟩ :=
    (trbdf2Tableau_isStageSolution_iff (fun y ↦ (1 / eps) * (M - y)) dt f0 Y).mp hY
  have hStage1 : Y 1 = f0 + (dt / (4 * eps)) * (2 * M - f0 - Y 1) := by
    conv_lhs => rw [h1, h0]
    ring
  have hStage2 : 3 * Y 2 - 4 * Y 1 + f0 = (dt / eps) * (M - Y 2) := by
    rw [h2]
    ring
  exact trbdf2_twoStage_eq_collisionTheta hdt heps hStage1 hStage2

/-- **Asymptotic-preserving property (`\label{sec:numerical-methods}` line 119)**: for fixed
$\Delta t > 0$, $\lim_{\varepsilon \to 0^+} \theta(\Delta t, \varepsilon) = 1$, so the TR-BDF2
collision update relaxes $f^{n+1}_{ij} \to \mathcal{M}^n_{ij}$ in the fluid limit
$\varepsilon \to 0^+$. -/
theorem tendsto_collisionTheta_nhdsWithin_zero {dt : ℝ} (hdt : 0 < dt) :
    Tendsto (fun eps : ℝ ↦ collisionTheta dt eps) (𝓝[>] 0) (𝓝 1) := by
  have hcont : ContinuousAt (fun eps : ℝ ↦ collisionTheta dt eps) 0 := by
    unfold collisionTheta
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    have : (dt + 3 * (0 : ℝ)) * (dt + 4 * (0 : ℝ)) = dt ^ 2 := by ring
    rw [this]
    exact pow_ne_zero 2 hdt.ne'
  have hval : collisionTheta dt 0 = 1 := by
    rw [collisionTheta_def]
    have hne : dt ^ 2 ≠ 0 := pow_ne_zero 2 hdt.ne'
    field_simp
    ring
  rw [← hval]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- **Half-step TR-BDF2 collision weight (`sec3_numerical.tex` line 142)**: replacing $\Delta t$
with $\Delta t / 2$ in `collisionTheta` yields
$$\theta(\Delta t / 2, \varepsilon) = \frac{\Delta t (\Delta t + 24\varepsilon)}
  {(\Delta t + 6\varepsilon)(\Delta t + 8\varepsilon)}.$$ -/
theorem collisionTheta_half_dt (dt eps : ℝ) :
    collisionTheta (dt / 2) eps =
      dt * (dt + 24 * eps) / ((dt + 6 * eps) * (dt + 8 * eps)) := by
  rw [collisionTheta_def]
  have hnum : (dt / 2) * (dt / 2 + 12 * eps) = (dt * (dt + 24 * eps)) / 4 := by ring
  have hden : (dt / 2 + 3 * eps) * (dt / 2 + 4 * eps) =
      ((dt + 6 * eps) * (dt + 8 * eps)) / 4 := by ring
  rw [hnum, hden, div_div_div_cancel_right₀ (by norm_num)]

end CollisionUpdate

/-! ### Unmodified Discrete Maxwellian and Non-Conservation -/

section StandardCollision

/-- Standardized discrete velocity coordinate $\mu_{ij} = (v_j - u_i) / \sqrt{T_i}$
(`\eqref{eqn:mod_maxwellian}`). -/
noncomputable def standardizedVel (mesh : PhaseSpaceMesh) (u T : ℝ) (j : Fin mesh.nv) : ℝ :=
  (mesh.vCenter j - u) / Real.sqrt T

/-- Definitional unfolding of `standardizedVel`. -/
lemma standardizedVel_def (mesh : PhaseSpaceMesh) (u T : ℝ) (j : Fin mesh.nv) :
    standardizedVel mesh u T j = (mesh.vCenter j - u) / Real.sqrt T := rfl

/-- Unmodified discrete Maxwell–Boltzmann distribution $\mathcal{M}_{ij}$ evaluated at cell
center $(x_i, v_j)$ (`sec3_numerical.tex` lines 115–116). -/
noncomputable def discreteMaxwellian (mesh : PhaseSpaceMesh)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) (i : Fin mesh.nx) (j : Fin mesh.nv) : ℝ :=
  maxwellian (discreteMass mesh f i) (discreteVelocity mesh f i) (discreteTemperature mesh f i)
    (mesh.vCenter j)

/-- Definitional unfolding of `discreteMaxwellian`. -/
lemma discreteMaxwellian_def (mesh : PhaseSpaceMesh)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) (i : Fin mesh.nx) (j : Fin mesh.nv) :
    discreteMaxwellian mesh f i j =
      maxwellian (discreteMass mesh f i) (discreteVelocity mesh f i)
        (discreteTemperature mesh f i) (mesh.vCenter j) := rfl

/-- Closed-form expression for `discreteMaxwellian` in terms of $\rho_i$, $T_i$, and $\mu_{ij}$
when $0 < T_i$. -/
theorem discreteMaxwellian_eq_of_pos (mesh : PhaseSpaceMesh)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) {i : Fin mesh.nx}
    (hT : 0 < discreteTemperature mesh f i) (j : Fin mesh.nv) :
    discreteMaxwellian mesh f i j =
      discreteMass mesh f i / Real.sqrt (2 * π * discreteTemperature mesh f i) *
        Real.exp (-(standardizedVel mesh (discreteVelocity mesh f i)
          (discreteTemperature mesh f i) j ^ 2 / 2)) := by
  rw [discreteMaxwellian_def, maxwellian_eq_of_pos hT, standardizedVel_def, div_pow,
    Real.sq_sqrt hT.le]
  ring_nf

/-- Standard (unmodified) discrete BGK collision sub-step
$f^{\mathrm{new}}_{ij} = \theta \mathcal{M}_{ij} + (1 - \theta) f_{ij}$
(`sec4_modified.tex` line 7). -/
noncomputable def standardCollisionStep (mesh : PhaseSpaceMesh) (θ : ℝ)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) : Fin mesh.nx → Fin mesh.nv → ℝ :=
  fun i j ↦ θ * discreteMaxwellian mesh f i j + (1 - θ) * f i j

/-- Definitional unfolding of `standardCollisionStep`. -/
lemma standardCollisionStep_def (mesh : PhaseSpaceMesh) (θ : ℝ)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) :
    standardCollisionStep mesh θ f =
      fun i j ↦ θ * discreteMaxwellian mesh f i j + (1 - θ) * f i j := rfl

/-- Cellwise discrete mass conservation characterization for the unmodified collision step
(`\eqref{eqn:non-matching-moments}`): for $\theta \ne 0$, the unmodified collision step conserves
cellwise mass if and only if $\mathcal{M}_{i,\cdot}$ and $f_{i,\cdot}$ have the same discrete
zeroth moment. -/
theorem standardCollisionStep_discreteMass_eq_iff (mesh : PhaseSpaceMesh)
    {θ : ℝ} (hθ : θ ≠ 0) (f : Fin mesh.nx → Fin mesh.nv → ℝ) (i : Fin mesh.nx) :
    discreteMass mesh (standardCollisionStep mesh θ f) i = discreteMass mesh f i ↔
      discreteMass mesh (discreteMaxwellian mesh f) i = discreteMass mesh f i := by
  have hlin :
      discreteMass mesh (standardCollisionStep mesh θ f) i =
        θ * discreteMass mesh (discreteMaxwellian mesh f) i +
          (1 - θ) * discreteMass mesh f i := by
    simp only [discreteMass_def, standardCollisionStep_def, mul_add, sum_add_distrib, ← mul_sum]
    ring
  rw [hlin]
  constructor <;> intro h
  · have hmul :
        θ * (discreteMass mesh (discreteMaxwellian mesh f) i - discreteMass mesh f i) = 0 := by
      linarith
    rcases mul_eq_zero.mp hmul with rfl | hsub
    · exact absurd rfl hθ
    · exact sub_eq_zero.mp hsub
  · rw [h]
    ring

/-- Cellwise discrete momentum conservation characterization for the unmodified collision step
(`\eqref{eqn:non-matching-moments}`): for $\theta \ne 0$, the unmodified collision step conserves
cellwise momentum if and only if $\mathcal{M}_{i,\cdot}$ and $f_{i,\cdot}$ have the same discrete
first moment. -/
theorem standardCollisionStep_discreteMomentum_eq_iff (mesh : PhaseSpaceMesh)
    {θ : ℝ} (hθ : θ ≠ 0) (f : Fin mesh.nx → Fin mesh.nv → ℝ) (i : Fin mesh.nx) :
    discreteMomentum mesh (standardCollisionStep mesh θ f) i = discreteMomentum mesh f i ↔
      discreteMomentum mesh (discreteMaxwellian mesh f) i = discreteMomentum mesh f i := by
  have hlin :
      discreteMomentum mesh (standardCollisionStep mesh θ f) i =
        θ * discreteMomentum mesh (discreteMaxwellian mesh f) i +
          (1 - θ) * discreteMomentum mesh f i := by
    simp only [discreteMomentum_def, standardCollisionStep_def]
    have hsum :
        (∑ j : Fin mesh.nv,
          mesh.vCenter j * (θ * discreteMaxwellian mesh f i j + (1 - θ) * f i j)) =
          θ * (∑ j : Fin mesh.nv, mesh.vCenter j * discreteMaxwellian mesh f i j) +
            (1 - θ) * (∑ j : Fin mesh.nv, mesh.vCenter j * f i j) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum]
    ring
  rw [hlin]
  constructor <;> intro h
  · have hmul :
        θ * (discreteMomentum mesh (discreteMaxwellian mesh f) i -
          discreteMomentum mesh f i) = 0 := by
      linarith
    rcases mul_eq_zero.mp hmul with rfl | hsub
    · exact absurd rfl hθ
    · exact sub_eq_zero.mp hsub
  · rw [h]
    ring

/-- Cellwise discrete kinetic energy conservation characterization for the unmodified collision step
(`\eqref{eqn:non-matching-moments}`): for $\theta \ne 0$, the unmodified collision step conserves
cellwise kinetic energy if and only if $\mathcal{M}_{i,\cdot}$ and $f_{i,\cdot}$ have the same
discrete second moment. -/
theorem standardCollisionStep_discreteEnergy_eq_iff (mesh : PhaseSpaceMesh)
    {θ : ℝ} (hθ : θ ≠ 0) (f : Fin mesh.nx → Fin mesh.nv → ℝ) (i : Fin mesh.nx) :
    discreteEnergy mesh (standardCollisionStep mesh θ f) i = discreteEnergy mesh f i ↔
      discreteEnergy mesh (discreteMaxwellian mesh f) i = discreteEnergy mesh f i := by
  have hlin :
      discreteEnergy mesh (standardCollisionStep mesh θ f) i =
        θ * discreteEnergy mesh (discreteMaxwellian mesh f) i +
          (1 - θ) * discreteEnergy mesh f i := by
    simp only [discreteEnergy_def, standardCollisionStep_def]
    have hsum :
        (∑ j : Fin mesh.nv,
          mesh.vCenter j ^ 2 * (θ * discreteMaxwellian mesh f i j + (1 - θ) * f i j)) =
          θ * (∑ j : Fin mesh.nv, mesh.vCenter j ^ 2 * discreteMaxwellian mesh f i j) +
            (1 - θ) * (∑ j : Fin mesh.nv, mesh.vCenter j ^ 2 * f i j) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum]
    ring
  rw [hlin]
  constructor <;> intro h
  · have hmul :
        θ * (discreteEnergy mesh (discreteMaxwellian mesh f) i -
          discreteEnergy mesh f i) = 0 := by
      linarith
    rcases mul_eq_zero.mp hmul with rfl | hsub
    · exact absurd rfl hθ
    · exact sub_eq_zero.mp hsub
  · rw [h]
    ring

/-- **Non-conservation witness for the unmodified discrete BGK collision step
(`\eqref{eqn:non-matching-moments}`)**: on a concrete uniform 3-velocity phase-space mesh with
strictly positive initial distribution $f_{ij} > 0$, the unmodified collision step with any
$\theta \ne 0$ fails to conserve both total discrete mass and total discrete kinetic energy. -/
theorem exists_standardCollisionStep_nonconserving :
    ∃ (mesh : PhaseSpaceMesh) (f : Fin mesh.nx → Fin mesh.nv → ℝ),
      0 < mesh.nx ∧ 3 ≤ mesh.nv ∧ mesh.xLow < mesh.xHigh ∧ mesh.vLow < mesh.vHigh ∧
      (∀ i j, 0 < f i j) ∧
      ∀ θ : ℝ, θ ≠ 0 →
        totalMass mesh (standardCollisionStep mesh θ f) ≠ totalMass mesh f ∧
        totalEnergy mesh (standardCollisionStep mesh θ f) ≠ totalEnergy mesh f := by
  let mesh : PhaseSpaceMesh := ⟨1, 3, 0, 1, -3, 3⟩
  let f : Fin 1 → Fin 3 → ℝ :=
    fun _ j ↦ match j.1 with | 0 => 1 | 1 => 100 | _ => 1
  refine ⟨mesh, f, by decide, by decide, by norm_num, by norm_num, fun i j ↦ ?_, fun θ hθ ↦ ?_⟩
  · fin_cases i
    fin_cases j <;> norm_num [f]
  · have hdv : mesh.dv = 2 := by
      rw [PhaseSpaceMesh.dv_def]
      norm_num [mesh]
    have hv0 : mesh.vCenter (0 : Fin 3) = -2 := by
      rw [PhaseSpaceMesh.vCenter_def, hdv]
      norm_num [mesh]
    have hv1 : mesh.vCenter (1 : Fin 3) = 0 := by
      rw [PhaseSpaceMesh.vCenter_def, hdv]
      norm_num [mesh]
    have hv2 : mesh.vCenter (2 : Fin 3) = 2 := by
      rw [PhaseSpaceMesh.vCenter_def, hdv]
      norm_num [mesh]
    have hρ : discreteMass mesh f (0 : Fin 1) = 204 := by
      rw [discreteMass_def, hdv]
      change 2 * ∑ j : Fin 3, f 0 j = 204
      rw [Fin.sum_univ_three]
      norm_num [f]
    have hm : discreteMomentum mesh f (0 : Fin 1) = 0 := by
      rw [discreteMomentum_def, hdv]
      change 2 * ∑ j : Fin 3, mesh.vCenter j * f 0 j = 0
      rw [Fin.sum_univ_three, hv0, hv1, hv2]
      norm_num [f]
    have hu : discreteVelocity mesh f (0 : Fin 1) = 0 := by
      rw [discreteVelocity_def, hm, zero_div]
    have hE : discreteEnergy mesh f (0 : Fin 1) = 16 := by
      rw [discreteEnergy_def, hdv]
      change 2 * ∑ j : Fin 3, mesh.vCenter j ^ 2 * f 0 j = 16
      rw [Fin.sum_univ_three, hv0, hv1, hv2]
      norm_num [f]
    have hT : discreteTemperature mesh f (0 : Fin 1) = 4 / 51 := by
      rw [discreteTemperature_def, hE, hρ, hu]
      norm_num
    have hT_pos : 0 < discreteTemperature mesh f (0 : Fin 1) := by
      rw [hT]
      norm_num
    have hsqrt_lt : Real.sqrt (2 * π * (4 / 51 : ℝ)) < 1 := by
      have hlt1 : 2 * π * (4 / 51 : ℝ) < 1 := by
        have hpi : π ≤ 4 := Real.pi_le_four
        linarith
      calc
        Real.sqrt (2 * π * (4 / 51 : ℝ)) < Real.sqrt 1 :=
          Real.sqrt_lt_sqrt (by positivity) hlt1
        _ = 1 := Real.sqrt_one
    have hsqrt_pos : 0 < Real.sqrt (2 * π * (4 / 51 : ℝ)) := by positivity
    have hM0_pos : 0 < discreteMaxwellian mesh f (0 : Fin 1) (0 : Fin 3) := by
      rw [discreteMaxwellian_def]
      exact maxwellian_pos (by linarith) hT_pos _
    have hM2_pos : 0 < discreteMaxwellian mesh f (0 : Fin 1) (2 : Fin 3) := by
      rw [discreteMaxwellian_def]
      exact maxwellian_pos (by linarith) hT_pos _
    have hM1_gt : 204 < discreteMaxwellian mesh f (0 : Fin 1) (1 : Fin 3) := by
      rw [discreteMaxwellian_eq_of_pos mesh f hT_pos, standardizedVel_def, hv1, hu, hρ, hT]
      simp only [sub_self, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        neg_zero, Real.exp_zero, mul_one]
      exact (lt_div_iff₀ hsqrt_pos).mpr (by linarith)
    have hMassM_gt : 204 < discreteMass mesh (discreteMaxwellian mesh f) (0 : Fin 1) := by
      rw [discreteMass_def, hdv]
      change 204 < 2 * ∑ j : Fin 3, discreteMaxwellian mesh f 0 j
      rw [Fin.sum_univ_three]
      linarith
    have hMass_ne :
        totalMass mesh (standardCollisionStep mesh θ f) ≠ totalMass mesh f := by
      rw [totalMass_def, totalMass_def]
      change ∑ i : Fin 1, discreteMass mesh (standardCollisionStep mesh θ f) i ≠
        ∑ i : Fin 1, discreteMass mesh f i
      rw [Fin.sum_univ_one, Fin.sum_univ_one]
      intro heq
      have hiff := (standardCollisionStep_discreteMass_eq_iff mesh hθ f (0 : Fin 1)).mp heq
      linarith
    have hM0_eq :
        discreteMaxwellian mesh f (0 : Fin 1) (0 : Fin 3) =
          204 / Real.sqrt (2 * π * (4 / 51 : ℝ)) * Real.exp (-(51 / 2 : ℝ)) := by
      rw [discreteMaxwellian_eq_of_pos mesh f hT_pos, standardizedVel_def, hv0, hu, hρ, hT,
        div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hM2_eq :
        discreteMaxwellian mesh f (0 : Fin 1) (2 : Fin 3) =
          204 / Real.sqrt (2 * π * (4 / 51 : ℝ)) * Real.exp (-(51 / 2 : ℝ)) := by
      rw [discreteMaxwellian_eq_of_pos mesh f hT_pos, standardizedVel_def, hv2, hu, hρ, hT,
        div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hsqrt_gt : (1 / 2 : ℝ) < Real.sqrt (2 * π * (4 / 51 : ℝ)) := by
      have hgt : (1 / 4 : ℝ) < 2 * π * (4 / 51 : ℝ) := by
        have hpi : 2 ≤ π := Real.two_le_pi
        linarith
      have hhalf : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hhalf]
      exact Real.sqrt_lt_sqrt (by norm_num) hgt
    have hexp_lt : Real.exp (-(51 / 2 : ℝ)) < 1 / 1000 := by
      have hpow : (1 + (51 / 2 : ℝ) / 4) ^ 4 ≤ Real.exp (51 / 2 : ℝ) := by
        have h1 : 1 + (51 / 2 : ℝ) / 4 ≤ Real.exp ((51 / 2 : ℝ) / 4) := by
          linarith [Real.add_one_le_exp ((51 / 2 : ℝ) / 4)]
        have h2 : (1 + (51 / 2 : ℝ) / 4) ^ 4 ≤ (Real.exp ((51 / 2 : ℝ) / 4)) ^ 4 :=
          pow_le_pow_left₀ (by norm_num) h1 4
        rw [← Real.exp_nat_mul] at h2
        norm_num at h2 ⊢
        exact h2
      have hnum_gt : (1000 : ℝ) < (1 + (51 / 2 : ℝ) / 4) ^ 4 := by norm_num
      have hbig : (1000 : ℝ) < Real.exp (51 / 2 : ℝ) := lt_of_lt_of_le hnum_gt hpow
      rw [Real.exp_neg, ← one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) hbig
    have hM0_lt : discreteMaxwellian mesh f (0 : Fin 1) (0 : Fin 3) < 1 / 2 := by
      rw [hM0_eq]
      have hdiv_lt : 204 / Real.sqrt (2 * π * (4 / 51 : ℝ)) < 408 := by
        rw [div_lt_iff₀ hsqrt_pos]
        linarith
      nlinarith [Real.exp_pos (-(51 / 2 : ℝ))]
    have hEnergyM_lt :
        discreteEnergy mesh (discreteMaxwellian mesh f) (0 : Fin 1) < 16 := by
      rw [discreteEnergy_def, hdv]
      change 2 * ∑ j : Fin 3, mesh.vCenter j ^ 2 * discreteMaxwellian mesh f 0 j < 16
      rw [Fin.sum_univ_three, hv0, hv1, hv2]
      have hM2_lt : discreteMaxwellian mesh f (0 : Fin 1) (2 : Fin 3) < 1 / 2 := by
        rw [hM2_eq, ← hM0_eq]
        exact hM0_lt
      linarith
    have hEnergy_ne :
        totalEnergy mesh (standardCollisionStep mesh θ f) ≠ totalEnergy mesh f := by
      rw [totalEnergy_def, totalEnergy_def]
      change ∑ i : Fin 1, discreteEnergy mesh (standardCollisionStep mesh θ f) i ≠
        ∑ i : Fin 1, discreteEnergy mesh f i
      rw [Fin.sum_univ_one, Fin.sum_univ_one]
      have hlin :
          discreteEnergy mesh (standardCollisionStep mesh θ f) (0 : Fin 1) =
            θ * discreteEnergy mesh (discreteMaxwellian mesh f) (0 : Fin 1) +
              (1 - θ) * discreteEnergy mesh f (0 : Fin 1) := by
        rw [discreteEnergy_def, discreteEnergy_def, discreteEnergy_def]
        have hsum_eq :
            (∑ j : Fin 3, mesh.vCenter j ^ 2 * standardCollisionStep mesh θ f 0 j) =
              θ * (∑ j : Fin 3, mesh.vCenter j ^ 2 * discreteMaxwellian mesh f 0 j) +
                (1 - θ) * (∑ j : Fin 3, mesh.vCenter j ^ 2 * f 0 j) := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun j _ ↦ ?_
          rw [standardCollisionStep_def]
          ring
        rw [hsum_eq]
        ring
      rw [hlin]
      intro heq
      have hmul :
          θ * (discreteEnergy mesh (discreteMaxwellian mesh f) (0 : Fin 1) -
            discreteEnergy mesh f (0 : Fin 1)) = 0 := by
        linarith
      rcases mul_eq_zero.mp hmul with rfl | hsub
      · exact absurd rfl hθ
      · linarith
    exact ⟨hMass_ne, hEnergy_ne⟩

end StandardCollision

end Papers.arxiv_2511_20664
