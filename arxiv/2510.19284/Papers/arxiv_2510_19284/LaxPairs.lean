module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiki Jikumaru, "On the governing
   equations of membrane O surfaces", arXiv:2510.19284 (v1), https://arxiv.org/abs/2510.19284.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19284.MembraneEquilibrium

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matrix and Scalar Lax Pairs for Membrane O Surfaces

Formalization of the matrix-valued and five-component scalar Lax representations, quadratic
conservation laws, and general Bäcklund formulas from Section 5 (`\label{sec:Backlund}`,
`main.tex:580-740`) of Yoshiki Jikumaru, *On the governing equations of membrane O surfaces*
(`arXiv:2510.19284v1`):

1. **Matrix-valued Lax pair (`\eqref{eq:Lax_pair_M}`, `main.tex:594-621`)**, admissibility of the
   quadratic invariant `\mathbf{M} \cdot \mathbf{M} - m \underline{\mathbf{M}} \Lambda
   \underline{\mathbf{M}}^T = \mathrm{const}` (`main.tex:631-634`), and the matrix Bäcklund
   transformation `\mathbf{R}' = \mathbf{R} - \mathbf{M} \underline{\mathbf{M}} / M`
   (`\eqref{eq:Backlund_aux_HK}`–`\eqref{eq:Backlund_HK}`, `main.tex:642-658`).
2. **Five-component scalar Lax pair (`\eqref{eq:Lax_pair}`, `main.tex:661-740`)**, conservation of
   `\lambda^2 + \mu^2 + \omega^2 - 2m\omega\nu = 0` with `\nu = \chi - q_n \varphi^2 / (2\omega)`
   (`main.tex:711-715`), and the Bäcklund formulas for `\mathbf{r}'`, `H`, `K`, `A_1'`, `A_2'`,
   `H_\circ'`, `K_\circ'` (`\eqref{eq:Backlund}`–`\eqref{eq:eqn_H_K}`, `main.tex:718-739`).

## Main declarations

- `Papers.arxiv_2510_19284.MatrixLaxPair`,
  `Papers.arxiv_2510_19284.matrixLaxPairInvariant`,
  `Papers.arxiv_2510_19284.matrixLaxPair_quadratic_invariant`,
  `Papers.arxiv_2510_19284.matrixBacklundR`,
  `Papers.arxiv_2510_19284.matrixBacklundAuxH`,
  `Papers.arxiv_2510_19284.matrixBacklundAuxK`,
  `Papers.arxiv_2510_19284.matrixBacklundH`,
  `Papers.arxiv_2510_19284.matrixBacklundK`.
- `Papers.arxiv_2510_19284.ScalarLaxPair`,
  `Papers.arxiv_2510_19284.scalarLaxPairInvariant`,
  `Papers.arxiv_2510_19284.scalarLaxPair_quadratic_invariant`,
  `Papers.arxiv_2510_19284.backlundNu`,
  `Papers.arxiv_2510_19284.backlundSurface`,
  `Papers.arxiv_2510_19284.backlundAuxH`, `Papers.arxiv_2510_19284.backlundAuxK`,
  `Papers.arxiv_2510_19284.backlundA₁`, `Papers.arxiv_2510_19284.backlundA₁_def`,
  `Papers.arxiv_2510_19284.backlundA₂`, `Papers.arxiv_2510_19284.backlundA₂_def`,
  `Papers.arxiv_2510_19284.backlundH₀`, `Papers.arxiv_2510_19284.backlundH₀_def`,
  `Papers.arxiv_2510_19284.backlundK₀`, `Papers.arxiv_2510_19284.backlundK₀_def`.

## Source correspondence

- `main.tex` (`\label{sec:Backlund}`, `\eqref{eq:Lax_pair_M}`,
  `\eqref{eq:Lax_pair}`, `\eqref{eq:Backlund}`, `\eqref{eq:eqn_H_K}`).

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open Matrix

noncomputable section

namespace Papers.arxiv_2510_19284

/-! ### Matrix-valued Lax pair (`\eqref{eq:Lax_pair_M}`) and quadratic invariant -/

/-- **Matrix-valued Lax pair (`\eqref{eq:Lax_pair_M}`, `main.tex:594-621`)** for
`\mathbf{M}, \underline{\mathbf{M}}^T \in \mathbb{R}^3` with spectral parameter `m \in \mathbb{R}`:
`\mathbf{M}_x = m \mathbf{X} \mathbf{H} \Lambda \underline{\mathbf{M}}^T`,
`(\underline{\mathbf{M}}^T)_x = \mathbf{H}^T \mathbf{X}^T \mathbf{M}`,
`\mathbf{M}_y = m \mathbf{Y} \mathbf{K} \Lambda \underline{\mathbf{M}}^T`,
`(\underline{\mathbf{M}}^T)_y = \mathbf{K}^T \mathbf{Y}^T \mathbf{M}`. -/
def MatrixLaxPair (U : Set Plane2) (q_n m : ℝ)
    (X_vec Y_vec H_vec K_vec M_vec uM : Plane2 → Fin 3 → ℝ) : Prop :=
  ∀ pt ∈ U, ∀ i : Fin 3,
    partialX (fun z ↦ M_vec z i) pt =
      m * (X_vec pt i * (∑ j, ∑ k, H_vec pt j * oSurfaceMetric q_n j k * uM pt k)) ∧
    partialX (fun z ↦ uM z i) pt =
      H_vec pt i * (∑ k, X_vec pt k * M_vec pt k) ∧
    partialY (fun z ↦ M_vec z i) pt =
      m * (Y_vec pt i * (∑ j, ∑ k, K_vec pt j * oSurfaceMetric q_n j k * uM pt k)) ∧
    partialY (fun z ↦ uM z i) pt =
      K_vec pt i * (∑ k, Y_vec pt k * M_vec pt k)

theorem MatrixLaxPair_def (U : Set Plane2) (q_n m : ℝ)
    (X_vec Y_vec H_vec K_vec M_vec uM : Plane2 → Fin 3 → ℝ) :
    MatrixLaxPair U q_n m X_vec Y_vec H_vec K_vec M_vec uM ↔
      ∀ pt ∈ U, ∀ i : Fin 3,
        partialX (fun z ↦ M_vec z i) pt =
          m * (X_vec pt i * (∑ j, ∑ k, H_vec pt j * oSurfaceMetric q_n j k * uM pt k)) ∧
        partialX (fun z ↦ uM z i) pt =
          H_vec pt i * (∑ k, X_vec pt k * M_vec pt k) ∧
        partialY (fun z ↦ M_vec z i) pt =
          m * (Y_vec pt i * (∑ j, ∑ k, K_vec pt j * oSurfaceMetric q_n j k * uM pt k)) ∧
        partialY (fun z ↦ uM z i) pt =
          K_vec pt i * (∑ k, Y_vec pt k * M_vec pt k) :=
  Iff.rfl

/-- The quadratic invariant `\mathbf{M} \cdot \mathbf{M} - m \underline{\mathbf{M}} \Lambda
\underline{\mathbf{M}}^T` (`main.tex:633`). -/
def matrixLaxPairInvariant (q_n m : ℝ) (M_vec uM : Fin 3 → ℝ) : ℝ :=
  (∑ i, M_vec i ^ 2) - m * (∑ i, ∑ j, uM i * oSurfaceMetric q_n i j * uM j)

theorem matrixLaxPairInvariant_def (q_n m : ℝ) (M_vec uM : Fin 3 → ℝ) :
    matrixLaxPairInvariant q_n m M_vec uM =
      (∑ i, M_vec i ^ 2) - m * (∑ i, ∑ j, uM i * oSurfaceMetric q_n i j * uM j) := by rfl

/-- **Admissibility of the quadratic constraint (`main.tex:631-634`)**:
for any differentiable solution `(\mathbf{M}, \underline{\mathbf{M}})` of `\eqref{eq:Lax_pair_M}`,
`\mathbf{M} \cdot \mathbf{M} - m \underline{\mathbf{M}} \Lambda \underline{\mathbf{M}}^T` has
vanishing `x`- and `y`-partial derivatives. -/
theorem matrixLaxPair_quadratic_invariant {U : Set Plane2} {q_n m : ℝ}
    {X_vec Y_vec H_vec K_vec M_vec uM : Plane2 → Fin 3 → ℝ}
    (hM : ∀ pt ∈ U, ∀ i, DifferentiableAt ℝ (fun z ↦ M_vec z i) pt)
    (huM : ∀ pt ∈ U, ∀ i, DifferentiableAt ℝ (fun z ↦ uM z i) pt)
    (hlax : MatrixLaxPair U q_n m X_vec Y_vec H_vec K_vec M_vec uM) :
    ∀ pt ∈ U,
      partialX (fun z ↦ matrixLaxPairInvariant q_n m (M_vec z) (uM z)) pt = 0 ∧
      partialY (fun z ↦ matrixLaxPairInvariant q_n m (M_vec z) (uM z)) pt = 0 := by
  rw [MatrixLaxPair_def] at hlax
  intro pt hpt
  have hM0 := hM pt hpt 0; have hM1 := hM pt hpt 1; have hM2 := hM pt hpt 2
  have hu0 := huM pt hpt 0; have hu1 := huM pt hpt 1; have hu2 := huM pt hpt 2
  have hquad_diff : DifferentiableAt ℝ
      (fun z ↦ m * (uM z 0 * uM z 2 + -q_n * uM z 1 * uM z 1 + uM z 2 * uM z 0)) pt :=
    ((hu0.mul hu2).add ((hu1.const_mul (-q_n)).mul hu1) |>.add (hu2.mul hu0)).const_mul m
  have hsimp : (fun z ↦ matrixLaxPairInvariant q_n m (M_vec z) (uM z)) =
      fun z ↦ (M_vec z 0 ^ 2 + M_vec z 1 ^ 2 + M_vec z 2 ^ 2) -
        m * (uM z 0 * uM z 2 + -q_n * uM z 1 * uM z 1 + uM z 2 * uM z 0) := by
    funext z
    simp only [matrixLaxPairInvariant_def, Fin.sum_univ_three, oSurfaceMetric_def,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  refine ⟨?_, ?_⟩
  · rw [hsimp,
      partialX_sub (f := fun z ↦ M_vec z 0 ^ 2 + M_vec z 1 ^ 2 + M_vec z 2 ^ 2)
        ((hM0.pow 2).add (hM1.pow 2) |>.add (hM2.pow 2)) hquad_diff,
      partialX_add (f := fun z ↦ M_vec z 0 ^ 2 + M_vec z 1 ^ 2) (g := fun z ↦ M_vec z 2 ^ 2)
        ((hM0.pow 2).add (hM1.pow 2)) (hM2.pow 2),
      partialX_add (f := fun z ↦ M_vec z 0 ^ 2) (g := fun z ↦ M_vec z 1 ^ 2)
        (hM0.pow 2) (hM1.pow 2),
      partialX_const_mul m
        (f := fun z ↦ uM z 0 * uM z 2 + -q_n * uM z 1 * uM z 1 + uM z 2 * uM z 0)
        ((hu0.mul hu2).add ((hu1.const_mul (-q_n)).mul hu1) |>.add (hu2.mul hu0)),
      partialX_add (f := fun z ↦ uM z 0 * uM z 2 + -q_n * uM z 1 * uM z 1)
        (g := fun z ↦ uM z 2 * uM z 0)
        ((hu0.mul hu2).add ((hu1.const_mul (-q_n)).mul hu1)) (hu2.mul hu0),
      partialX_add (f := fun z ↦ uM z 0 * uM z 2) (g := fun z ↦ -q_n * uM z 1 * uM z 1)
        (hu0.mul hu2) ((hu1.const_mul (-q_n)).mul hu1),
      partialX_mul hu0 hu2, partialX_mul (hu1.const_mul (-q_n)) hu1,
      partialX_const_mul (-q_n) hu1, partialX_mul hu2 hu0,
      partialX_sq hM0, partialX_sq hM1, partialX_sq hM2]
    simp only [(hlax pt hpt _).1, (hlax pt hpt _).2.1, Fin.sum_univ_three, oSurfaceMetric_def,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  · rw [hsimp,
      partialY_sub (f := fun z ↦ M_vec z 0 ^ 2 + M_vec z 1 ^ 2 + M_vec z 2 ^ 2)
        ((hM0.pow 2).add (hM1.pow 2) |>.add (hM2.pow 2)) hquad_diff,
      partialY_add (f := fun z ↦ M_vec z 0 ^ 2 + M_vec z 1 ^ 2) (g := fun z ↦ M_vec z 2 ^ 2)
        ((hM0.pow 2).add (hM1.pow 2)) (hM2.pow 2),
      partialY_add (f := fun z ↦ M_vec z 0 ^ 2) (g := fun z ↦ M_vec z 1 ^ 2)
        (hM0.pow 2) (hM1.pow 2),
      partialY_const_mul m
        (f := fun z ↦ uM z 0 * uM z 2 + -q_n * uM z 1 * uM z 1 + uM z 2 * uM z 0)
        ((hu0.mul hu2).add ((hu1.const_mul (-q_n)).mul hu1) |>.add (hu2.mul hu0)),
      partialY_add (f := fun z ↦ uM z 0 * uM z 2 + -q_n * uM z 1 * uM z 1)
        (g := fun z ↦ uM z 2 * uM z 0)
        ((hu0.mul hu2).add ((hu1.const_mul (-q_n)).mul hu1)) (hu2.mul hu0),
      partialY_add (f := fun z ↦ uM z 0 * uM z 2) (g := fun z ↦ -q_n * uM z 1 * uM z 1)
        (hu0.mul hu2) ((hu1.const_mul (-q_n)).mul hu1),
      partialY_mul hu0 hu2, partialY_mul (hu1.const_mul (-q_n)) hu1,
      partialY_const_mul (-q_n) hu1, partialY_mul hu2 hu0,
      partialY_sq hM0, partialY_sq hM1, partialY_sq hM2]
    simp only [(hlax pt hpt _).2.2.1, (hlax pt hpt _).2.2.2, Fin.sum_univ_three, oSurfaceMetric_def,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring

/-- Matrix Bäcklund transformation `\mathbf{R}' = \mathbf{R} - \mathbf{M} \underline{\mathbf{M}}
/ M` (`main.tex:642-645`). -/
def matrixBacklundR (R : Matrix (Fin 3) (Fin 3) ℝ) (M_vec uM : Fin 3 → ℝ)
    (M_scalar : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  R - (1 / M_scalar) • Matrix.of fun i j ↦ M_vec i * uM j

theorem matrixBacklundR_def (R : Matrix (Fin 3) (Fin 3) ℝ) (M_vec uM : Fin 3 → ℝ)
    (M_scalar : ℝ) :
    matrixBacklundR R M_vec uM M_scalar =
      R - (1 / M_scalar) • Matrix.of fun i j ↦ M_vec i * uM j := by rfl

/-- Auxiliary scalar `H = m \mathbf{H} \Lambda \underline{\mathbf{M}}^T`
(`\eqref{eq:Backlund_aux_HK}`$_1$, `main.tex:650`). -/
def matrixBacklundAuxH (q_n m : ℝ) (H_vec uM : Fin 3 → ℝ) : ℝ :=
  m * ∑ j, ∑ k, H_vec j * oSurfaceMetric q_n j k * uM k

theorem matrixBacklundAuxH_def (q_n m : ℝ) (H_vec uM : Fin 3 → ℝ) :
    matrixBacklundAuxH q_n m H_vec uM =
      m * ∑ j, ∑ k, H_vec j * oSurfaceMetric q_n j k * uM k := by rfl

/-- Auxiliary scalar `K = m \mathbf{K} \Lambda \underline{\mathbf{M}}^T`
(`\eqref{eq:Backlund_aux_HK}`$_2$, `main.tex:651`). -/
def matrixBacklundAuxK (q_n m : ℝ) (K_vec uM : Fin 3 → ℝ) : ℝ :=
  m * ∑ j, ∑ k, K_vec j * oSurfaceMetric q_n j k * uM k

theorem matrixBacklundAuxK_def (q_n m : ℝ) (K_vec uM : Fin 3 → ℝ) :
    matrixBacklundAuxK q_n m K_vec uM =
      m * ∑ j, ∑ k, K_vec j * oSurfaceMetric q_n j k * uM k := by rfl

/-- Transformed vector `\mathbf{H}' = \mathbf{H} - (H / M) \underline{\mathbf{M}}`
(`\eqref{eq:Backlund_HK}`$_1$, `main.tex:656`). -/
def matrixBacklundH (q_n m : ℝ) (H_vec uM : Fin 3 → ℝ) (M_scalar : ℝ) : Fin 3 → ℝ :=
  fun i ↦ H_vec i - (matrixBacklundAuxH q_n m H_vec uM / M_scalar) * uM i

theorem matrixBacklundH_def (q_n m : ℝ) (H_vec uM : Fin 3 → ℝ) (M_scalar : ℝ) :
    matrixBacklundH q_n m H_vec uM M_scalar =
      fun i ↦ H_vec i - (matrixBacklundAuxH q_n m H_vec uM / M_scalar) * uM i := by rfl

/-- Transformed vector `\mathbf{K}' = \mathbf{K} - (K / M) \underline{\mathbf{M}}`
(`\eqref{eq:Backlund_HK}`$_2$, `main.tex:657`). -/
def matrixBacklundK (q_n m : ℝ) (K_vec uM : Fin 3 → ℝ) (M_scalar : ℝ) : Fin 3 → ℝ :=
  fun i ↦ K_vec i - (matrixBacklundAuxK q_n m K_vec uM / M_scalar) * uM i

theorem matrixBacklundK_def (q_n m : ℝ) (K_vec uM : Fin 3 → ℝ) (M_scalar : ℝ) :
    matrixBacklundK q_n m K_vec uM M_scalar =
      fun i ↦ K_vec i - (matrixBacklundAuxK q_n m K_vec uM / M_scalar) * uM i := by rfl

/-! ### Five-component scalar Lax pair (`\eqref{eq:Lax_pair}`) and Bäcklund formulas -/

/-- **Five-component scalar Lax pair (`\eqref{eq:Lax_pair}`, `main.tex:661-708`)** for
`(\lambda, \mu, \omega, \varphi, \chi)` with spectral parameter `m \in \mathbb{R}`. -/
def ScalarLaxPair (U : Set Plane2) (q_n m : ℝ)
    (p q A₁ A₂ A₁b A₂b H₀ K₀ lam mu om phi chi : Plane2 → ℝ) : Prop :=
  ∀ pt ∈ U,
    (partialX lam pt =
      -p pt * mu pt + (m * A₁b pt - H₀ pt) * om pt -
        m * q_n * A₁ pt * phi pt + m * H₀ pt * chi pt ∧
    partialX mu pt = p pt * lam pt ∧
    partialX om pt = H₀ pt * lam pt ∧
    partialX phi pt = A₁ pt * lam pt ∧
    partialX chi pt = A₁b pt * lam pt) ∧
    (partialY lam pt = q pt * mu pt ∧
    partialY mu pt =
      -q pt * lam pt + (m * A₂b pt - K₀ pt) * om pt -
        m * q_n * A₂ pt * phi pt + m * K₀ pt * chi pt ∧
    partialY om pt = K₀ pt * mu pt ∧
    partialY phi pt = A₂ pt * mu pt ∧
    partialY chi pt = A₂b pt * mu pt)

theorem ScalarLaxPair_def (U : Set Plane2) (q_n m : ℝ)
    (p q A₁ A₂ A₁b A₂b H₀ K₀ lam mu om phi chi : Plane2 → ℝ) :
    ScalarLaxPair U q_n m p q A₁ A₂ A₁b A₂b H₀ K₀ lam mu om phi chi ↔
      ∀ pt ∈ U,
        (partialX lam pt =
          -p pt * mu pt + (m * A₁b pt - H₀ pt) * om pt -
            m * q_n * A₁ pt * phi pt + m * H₀ pt * chi pt ∧
        partialX mu pt = p pt * lam pt ∧
        partialX om pt = H₀ pt * lam pt ∧
        partialX phi pt = A₁ pt * lam pt ∧
        partialX chi pt = A₁b pt * lam pt) ∧
        (partialY lam pt = q pt * mu pt ∧
        partialY mu pt =
          -q pt * lam pt + (m * A₂b pt - K₀ pt) * om pt -
            m * q_n * A₂ pt * phi pt + m * K₀ pt * chi pt ∧
        partialY om pt = K₀ pt * mu pt ∧
        partialY phi pt = A₂ pt * mu pt ∧
        partialY chi pt = A₂b pt * mu pt) :=
  Iff.rfl

/-- Quadratic conservation quantity `\lambda^2 + \mu^2 + \omega^2 - 2 m \omega \chi + m q_n
\varphi^2` (`main.tex:711-715`). -/
def scalarLaxPairInvariant (q_n m lam mu om phi chi : ℝ) : ℝ :=
  lam ^ 2 + mu ^ 2 + om ^ 2 - 2 * m * om * chi + m * q_n * phi ^ 2

theorem scalarLaxPairInvariant_def (q_n m lam mu om phi chi : ℝ) :
    scalarLaxPairInvariant q_n m lam mu om phi chi =
      lam ^ 2 + mu ^ 2 + om ^ 2 - 2 * m * om * chi + m * q_n * phi ^ 2 := by rfl

/-- Conservation of `\lambda^2 + \mu^2 + \omega^2 - 2m\omega\nu = \mathrm{const}` along any
differentiable solution of `\eqref{eq:Lax_pair}` (`main.tex:711-715`). -/
theorem scalarLaxPair_quadratic_invariant {U : Set Plane2} {q_n m : ℝ}
    {p q A₁ A₂ A₁b A₂b H₀ K₀ lam mu om phi chi : Plane2 → ℝ}
    (hlam : ∀ pt ∈ U, DifferentiableAt ℝ lam pt)
    (hmu : ∀ pt ∈ U, DifferentiableAt ℝ mu pt)
    (hom : ∀ pt ∈ U, DifferentiableAt ℝ om pt)
    (hphi : ∀ pt ∈ U, DifferentiableAt ℝ phi pt)
    (hchi : ∀ pt ∈ U, DifferentiableAt ℝ chi pt)
    (hlax : ScalarLaxPair U q_n m p q A₁ A₂ A₁b A₂b H₀ K₀ lam mu om phi chi) :
    ∀ pt ∈ U,
      partialX (fun z ↦ scalarLaxPairInvariant q_n m (lam z) (mu z) (om z) (phi z) (chi z)) pt =
        0 ∧
      partialY (fun z ↦ scalarLaxPairInvariant q_n m (lam z) (mu z) (om z) (phi z) (chi z)) pt =
        0 := by
  rw [ScalarLaxPair_def] at hlax
  have hfun :
      (fun z ↦ scalarLaxPairInvariant q_n m (lam z) (mu z) (om z) (phi z) (chi z)) =
        fun z ↦ lam z ^ 2 + mu z ^ 2 + om z ^ 2 - 2 * m * om z * chi z +
          m * q_n * phi z ^ 2 :=
    funext fun z ↦ scalarLaxPairInvariant_def q_n m (lam z) (mu z) (om z) (phi z) (chi z)
  intro pt hpt
  obtain ⟨⟨hlx, hmx, hox, hpx, hcx⟩, ⟨hly, hmy, hoy, hpy, hcy⟩⟩ := hlax pt hpt
  refine ⟨?_, ?_⟩
  · rw [hfun,
      partialX_add (f := fun z ↦ lam z ^ 2 + mu z ^ 2 + om z ^ 2 - 2 * m * om z * chi z)
        (g := fun z ↦ m * q_n * phi z ^ 2)
        ((((hlam pt hpt).pow 2).add ((hmu pt hpt).pow 2) |>.add ((hom pt hpt).pow 2)).sub
          (((hom pt hpt).const_mul (2 * m)).mul (hchi pt hpt)))
        (((hphi pt hpt).pow 2).const_mul (m * q_n)),
      partialX_sub (f := fun z ↦ lam z ^ 2 + mu z ^ 2 + om z ^ 2)
        (g := fun z ↦ 2 * m * om z * chi z)
        (((hlam pt hpt).pow 2).add ((hmu pt hpt).pow 2) |>.add ((hom pt hpt).pow 2))
        (((hom pt hpt).const_mul (2 * m)).mul (hchi pt hpt)),
      partialX_add (f := fun z ↦ lam z ^ 2 + mu z ^ 2) (g := fun z ↦ om z ^ 2)
        (((hlam pt hpt).pow 2).add ((hmu pt hpt).pow 2)) ((hom pt hpt).pow 2),
      partialX_add (f := fun z ↦ lam z ^ 2) (g := fun z ↦ mu z ^ 2)
        ((hlam pt hpt).pow 2) ((hmu pt hpt).pow 2),
      partialX_mul ((hom pt hpt).const_mul (2 * m)) (hchi pt hpt),
      partialX_const_mul (2 * m) (hom pt hpt),
      partialX_const_mul (m * q_n) (f := fun z ↦ phi z ^ 2) ((hphi pt hpt).pow 2),
      partialX_sq (hlam pt hpt), partialX_sq (hmu pt hpt), partialX_sq (hom pt hpt),
      partialX_sq (hphi pt hpt), hlx, hmx, hox, hpx, hcx]
    ring
  · rw [hfun,
      partialY_add (f := fun z ↦ lam z ^ 2 + mu z ^ 2 + om z ^ 2 - 2 * m * om z * chi z)
        (g := fun z ↦ m * q_n * phi z ^ 2)
        ((((hlam pt hpt).pow 2).add ((hmu pt hpt).pow 2) |>.add ((hom pt hpt).pow 2)).sub
          (((hom pt hpt).const_mul (2 * m)).mul (hchi pt hpt)))
        (((hphi pt hpt).pow 2).const_mul (m * q_n)),
      partialY_sub (f := fun z ↦ lam z ^ 2 + mu z ^ 2 + om z ^ 2)
        (g := fun z ↦ 2 * m * om z * chi z)
        (((hlam pt hpt).pow 2).add ((hmu pt hpt).pow 2) |>.add ((hom pt hpt).pow 2))
        (((hom pt hpt).const_mul (2 * m)).mul (hchi pt hpt)),
      partialY_add (f := fun z ↦ lam z ^ 2 + mu z ^ 2) (g := fun z ↦ om z ^ 2)
        (((hlam pt hpt).pow 2).add ((hmu pt hpt).pow 2)) ((hom pt hpt).pow 2),
      partialY_add (f := fun z ↦ lam z ^ 2) (g := fun z ↦ mu z ^ 2)
        ((hlam pt hpt).pow 2) ((hmu pt hpt).pow 2),
      partialY_mul ((hom pt hpt).const_mul (2 * m)) (hchi pt hpt),
      partialY_const_mul (2 * m) (hom pt hpt),
      partialY_const_mul (m * q_n) (f := fun z ↦ phi z ^ 2) ((hphi pt hpt).pow 2),
      partialY_sq (hlam pt hpt), partialY_sq (hmu pt hpt), partialY_sq (hom pt hpt),
      partialY_sq (hphi pt hpt), hly, hmy, hoy, hpy, hcy]
    ring

/-- Auxiliary variable `\nu = \chi - \frac{q_n \varphi^2}{2\omega}` (`main.tex:714`). -/
def backlundNu (q_n om phi chi : ℝ) : ℝ :=
  chi - q_n * phi ^ 2 / (2 * om)

theorem backlundNu_def (q_n om phi chi : ℝ) :
    backlundNu q_n om phi chi = chi - q_n * phi ^ 2 / (2 * om) := by rfl

/-- Equivalence `\lambda^2 + \mu^2 + \omega^2 - 2m\omega\chi + m q_n \varphi^2 = 0 \iff
\lambda^2 + \mu^2 + \omega^2 = 2m\omega\nu` (`main.tex:713-714`). -/
theorem scalarLaxPairInvariant_eq_nu {q_n m lam mu om phi chi : ℝ} (hom : om ≠ 0) :
    scalarLaxPairInvariant q_n m lam mu om phi chi = 0 ↔
      lam ^ 2 + mu ^ 2 + om ^ 2 = 2 * m * om * backlundNu q_n om phi chi := by
  rw [scalarLaxPairInvariant_def, backlundNu_def]
  field_simp [hom]
  constructor <;> intro h <;> linarith

/-- Bäcklund-transformed surface `\mathbf{r}' = \mathbf{r} - \frac{\varphi}{m\omega\nu}
(\lambda \mathbf{X} + \mu \mathbf{Y} + \omega \mathbf{N})` (`\eqref{eq:Backlund}`,
`main.tex:719`). -/
def backlundSurface (r X Y N : Space3) (m lam mu om phi nu : ℝ) : Space3 :=
  r - (phi / (m * om * nu)) • (lam • X + mu • Y + om • N)

theorem backlundSurface_def (r X Y N : Space3) (m lam mu om phi nu : ℝ) :
    backlundSurface r X Y N m lam mu om phi nu =
      r - (phi / (m * om * nu)) • (lam • X + mu • Y + om • N) := by rfl

/-- Auxiliary scalar `H` (`\eqref{eq:eqn_H_K}`$_1$, `main.tex:726`). -/
def backlundAuxH (q_n m H₀ A₁ A₁b om phi nu : ℝ) : ℝ :=
  m * (nu * H₀ + om * A₁b - q_n * phi * A₁ + (q_n * phi ^ 2 / (2 * om)) * H₀)

theorem backlundAuxH_def (q_n m H₀ A₁ A₁b om phi nu : ℝ) :
    backlundAuxH q_n m H₀ A₁ A₁b om phi nu =
      m * (nu * H₀ + om * A₁b - q_n * phi * A₁ + (q_n * phi ^ 2 / (2 * om)) * H₀) := by rfl

/-- Auxiliary scalar `K` (`\eqref{eq:eqn_H_K}`$_2$, `main.tex:728`). -/
def backlundAuxK (q_n m K₀ A₂ A₂b om phi nu : ℝ) : ℝ :=
  m * (nu * K₀ + om * A₂b - q_n * phi * A₂ + (q_n * phi ^ 2 / (2 * om)) * K₀)

theorem backlundAuxK_def (q_n m K₀ A₂ A₂b om phi nu : ℝ) :
    backlundAuxK q_n m K₀ A₂ A₂b om phi nu =
      m * (nu * K₀ + om * A₂b - q_n * phi * A₂ + (q_n * phi ^ 2 / (2 * om)) * K₀) := by rfl

/-- Bäcklund-transformed Lamé coefficient `A_1' = A_1 - \frac{H}{m\omega\nu} \varphi`
(`main.tex:734`). -/
def backlundA₁ (A₁ H m om phi nu : ℝ) : ℝ :=
  A₁ - (H / (m * om * nu)) * phi

theorem backlundA₁_def (A₁ H m om phi nu : ℝ) :
    backlundA₁ A₁ H m om phi nu = A₁ - (H / (m * om * nu)) * phi := by rfl

/-- Bäcklund-transformed Lamé coefficient `A_2' = A_2 - \frac{K}{m\omega\nu} \varphi`
(`main.tex:735`). -/
def backlundA₂ (A₂ K m om phi nu : ℝ) : ℝ :=
  A₂ - (K / (m * om * nu)) * phi

theorem backlundA₂_def (A₂ K m om phi nu : ℝ) :
    backlundA₂ A₂ K m om phi nu = A₂ - (K / (m * om * nu)) * phi := by rfl

/-- Bäcklund-transformed curvature coefficient `H_\circ' = H_\circ - \frac{H}{m\nu}`
(`main.tex:736`). -/
def backlundH₀ (H₀ H m nu : ℝ) : ℝ :=
  H₀ - H / (m * nu)

theorem backlundH₀_def (H₀ H m nu : ℝ) :
    backlundH₀ H₀ H m nu = H₀ - H / (m * nu) := by rfl

/-- Bäcklund-transformed curvature coefficient `K_\circ' = K_\circ - \frac{K}{m\nu}`
(`main.tex:737`). -/
def backlundK₀ (K₀ K m nu : ℝ) : ℝ :=
  K₀ - K / (m * nu)

theorem backlundK₀_def (K₀ K m nu : ℝ) :
    backlundK₀ K₀ K m nu = K₀ - K / (m * nu) := by rfl

end Papers.arxiv_2510_19284

end
