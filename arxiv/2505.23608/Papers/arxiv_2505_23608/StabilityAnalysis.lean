module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Peichl, Matěj Kuře, Wim Michiels,
   Tomáš Vyhlídal, "Integrated design of system structure and delayed resonator towards
   efficient non-collocated vibration absorption", arXiv:2505.23608 (v1),
   https://arxiv.org/abs/2505.23608v1, DOI: https://doi.org/10.1016/j.jsv.2025.119101. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.DelayStability
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Papers.arxiv_2505_23608.Defs
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2505_23608.DelayedResonator
import Papers.arxiv_2505_23608.StructuralAnalysis

/-!
# Closed-Loop DDAE Stability Analysis and Harmonic Vibration Suppression

Delay differential-algebraic equation (DDAE) stability formulation, characteristic
quasi-polynomial Schur-complement reduction to retarded state-space delay equations, spectral
abscissa root bounds, and end-to-end closed-loop steady-state harmonic vibration suppression for a
`d`-mass chain with a non-collocated delayed resonator, formalized under standard Lean axioms from
`arXiv:2505.23608v1` (`main_revised.tex`).

## Main declarations

- `Papers.arxiv_2505_23608.DdaeIdx`, `ddaeIdxEquivFin`, `assembleDdaeVec`: `(2 d + 4)`-state
  extended DDAE coordinate indexing and assembly `[xᵀ, x'ᵀ, x_a, x'_a, f_a, u]ᵀ`.
- `Papers.arxiv_2505_23608.ddaeE`, `ddaeB`, `ddaeA1`, `ddaeDriftMatrix`, `ddaeA0Paper`,
  `ddaeA0`, `ddaeA0ActionReaction`: descriptor, input, delayed feedback, and drift matrices
  (literal source, equation-consistent repair, and Newtonian action-reaction repair).
- `Papers.arxiv_2505_23608.ddaeEquation_assembled_iff`, `IsDdaeTrajectory`,
  `isDdaeTrajectory_iff`, `isDdaeTrajectory_actionReaction_iff`: equivalence between the DDAE
  system and the coupled chain, absorber, link-force, and delayed-control equations.
- `Papers.arxiv_2505_23608.ddaeA0Paper_absorber_sign_mismatch`,
  `ddaeA0Paper_passive_unstable_root`, `ddaeA0_passive_unstable_root`,
  `passive_actionReaction_re_neg`: positive-parameter errata counterexamples and universal passive
  Hurwitz stability of the Newtonian action-reaction DDAE.
- `Papers.arxiv_2505_23608.ddaePencil`, `ddaeCharQuasipoly`, `ddaeSpectralAbscissa`,
  `closedLoopDiffMatrixA`, `closedLoopDiffMatrixB`, `closedLoopDiffMatrix`,
  `ddaeCharQuasipoly_eq_diff_det`, `ddaeCharQuasipoly_eq_delayCharQuasipoly`: characteristic
  quasi-polynomial, Schur-complement reduction, and canonical bridge to `ODE.delayCharQuasipoly`.
- `Papers.arxiv_2505_23608.bddAbove_re_roots_ddaeCharQuasipoly`,
  `ddaeSpectralAbscissa_le_iff`, `ddaeSpectralAbscissa_actionReaction_le_iff`,
  `isUnit_ddaePencil_imag_of_spectralAbscissa_le`: retarded root real-part upper bound,
  totalization-free spectral abscissa characterization, and imaginary-axis nonsingularity.
- `Papers.arxiv_2505_23608.closedLoopPhasor`, `closedLoop_stopped_of_drTransferQ`,
  `closedLoop_stopped_of_drTransferQActionReaction`, `proposition_dr_parameters_closedLoop`,
  `proposition_dr_parameters_actionReaction_closedLoop`: closed-loop steady-state phasor and
  time-domain complete vibration suppression `x_s(t) = 0`.

## Source correspondence

- `main_revised.tex` lines 616–722 (`eq:stability-overline-x-vector`–
  `eq:stability:spectral-abscissa`).
- `main_revised.tex` lines 511–555 (`proposition:DR-parameters`, closed-loop stability proviso).

## Formalization Notes

In `eq:stability:DDAE` (`main_revised.tex` lines 692–701), the printed matrix `𝒜₀`
(`ddaeA0Paper`) has `-1` instead of `+1` in the `(x'_a, f_a)` entry, contradicting
`eq:stability:extended-xa-absorber` (`m_a x''_a(t) = +f_a(t)`) whenever `f_a(t) ≠ 0` and producing
a positive unstable eigenvalue `λ = 1` even in the passive (`g = 0`) regime. Furthermore, matching
Newton's third law across the attachment link places `-B_a` in the `(x', f_a)` block and `+1` in
`(x'_a, f_a)` (`ddaeA0ActionReaction`), making the passive system universally Hurwitz stable for
all physically positive parameters. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2505_23608

open scoped Matrix ComplexConjugate

/-! ### Extended DDAE Coordinate Indexing and Matrices -/

/-- Index type `(Fin d ⊕ Fin d) ⊕ Fin 4` of the `(2 d + 4)`-dimensional extended DDAE vector
`[xᵀ, x'ᵀ, x_a, x'_a, f_a, u]ᵀ`, where `Fin 4` indexes `0 ↦ x_a`, `1 ↦ x'_a`, `2 ↦ f_a`, and
`3 ↦ u`. -/
abbrev DdaeIdx (d : ℕ) : Type := (Fin d ⊕ Fin d) ⊕ Fin 4

/-- Canonical bijection between `DdaeIdx d` and `Fin (2 * d + 4)`. -/
def ddaeIdxEquivFin (d : ℕ) : DdaeIdx d ≃ Fin (2 * d + 4) :=
  ((finSumFinEquiv.trans (finCongr (two_mul d).symm)).sumCongr (Equiv.refl (Fin 4))).trans
    finSumFinEquiv

theorem ddaeIdxEquivFin_def (d : ℕ) :
    ddaeIdxEquivFin d =
      ((finSumFinEquiv.trans (finCongr (two_mul d).symm)).sumCongr (Equiv.refl (Fin 4))).trans
        finSumFinEquiv := by rfl

/-- Assembly of chain displacements `x`, chain velocities `dx`, absorber displacement `xa`,
absorber velocity `dxa`, total link force `fa`, and control input `u` into `DdaeIdx d → α`. -/
def assembleDdaeVec {α : Type*} {d : ℕ}
    (x dx : Fin d → α) (xa dxa fa u : α) : DdaeIdx d → α
  | Sum.inl (Sum.inl i) => x i
  | Sum.inl (Sum.inr i) => dx i
  | Sum.inr k => if k = 0 then xa else if k = 1 then dxa else if k = 2 then fa else u

theorem assembleDdaeVec_def {α : Type*} {d : ℕ} (x dx : Fin d → α) (xa dxa fa u : α) :
    assembleDdaeVec x dx xa dxa fa u = fun idx ↦
      match idx with
      | Sum.inl (Sum.inl i) => x i
      | Sum.inl (Sum.inr i) => dx i
      | Sum.inr k => if k = 0 then xa else if k = 1 then dxa else if k = 2 then fa else u := by rfl

@[simp] theorem assembleDdaeVec_inl_inl {α : Type*} {d : ℕ}
    (x dx : Fin d → α) (xa dxa fa u : α) (i : Fin d) :
    assembleDdaeVec x dx xa dxa fa u (Sum.inl (Sum.inl i)) = x i := by rfl

@[simp] theorem assembleDdaeVec_inl_inr {α : Type*} {d : ℕ}
    (x dx : Fin d → α) (xa dxa fa u : α) (i : Fin d) :
    assembleDdaeVec x dx xa dxa fa u (Sum.inl (Sum.inr i)) = dx i := by rfl

@[simp] theorem assembleDdaeVec_xa {α : Type*} {d : ℕ} (x dx : Fin d → α) (xa dxa fa u : α) :
    assembleDdaeVec x dx xa dxa fa u (Sum.inr 0) = xa := by rfl

@[simp] theorem assembleDdaeVec_dxa {α : Type*} {d : ℕ} (x dx : Fin d → α) (xa dxa fa u : α) :
    assembleDdaeVec x dx xa dxa fa u (Sum.inr 1) = dxa := by rfl

@[simp] theorem assembleDdaeVec_fa {α : Type*} {d : ℕ} (x dx : Fin d → α) (xa dxa fa u : α) :
    assembleDdaeVec x dx xa dxa fa u (Sum.inr 2) = fa := by rfl

@[simp] theorem assembleDdaeVec_u {α : Type*} {d : ℕ} (x dx : Fin d → α) (xa dxa fa u : α) :
    assembleDdaeVec x dx xa dxa fa u (Sum.inr 3) = u := by rfl

/-- Singular descriptor matrix `ℰ = diag(I_d, M, 1, m_a, 0, 0)` of the closed-loop DDAE. -/
def ddaeE {d : ℕ} (P : MassSpringChain d) (R : DelayedResonator) :
    Matrix (DdaeIdx d) (DdaeIdx d) ℝ :=
  Matrix.diagonal (assembleDdaeVec (fun _ ↦ 1) P.mass 1 R.mass 0 0)

theorem ddaeE_def {d : ℕ} (P : MassSpringChain d) (R : DelayedResonator) :
    ddaeE P R = Matrix.diagonal (assembleDdaeVec (fun _ ↦ 1) P.mass 1 R.mass 0 0) := by rfl

/-- Disturbance input vector `ℬ = [0_dᵀ, B_dᵀ, 0, 0, 0, 0]ᵀ` of the closed-loop DDAE. -/
def ddaeB (d : ℕ) : DdaeIdx d → ℝ := assembleDdaeVec 0 (disturbanceInput ℝ d) 0 0 0 0

theorem ddaeB_def (d : ℕ) : ddaeB d = assembleDdaeVec 0 (disturbanceInput ℝ d) 0 0 0 0 := by rfl

/-- Delayed position-feedback matrix `𝒜₁(g)` placing gain `g` in row `u` (`Sum.inr 3`) and
column `x_a` (`Sum.inr 0`). -/
def ddaeA1 {d : ℕ} (g : ℝ) : Matrix (DdaeIdx d) (DdaeIdx d) ℝ :=
  Matrix.of fun r c ↦ if r = Sum.inr 3 ∧ c = Sum.inr 0 then g else 0

theorem ddaeA1_def {d : ℕ} (g : ℝ) :
    (ddaeA1 g : Matrix (DdaeIdx d) (DdaeIdx d) ℝ) =
      Matrix.of fun r c : DdaeIdx d ↦ if r = Sum.inr 3 ∧ c = Sum.inr 0 then g else 0 := by rfl

@[simp] theorem ddaeA1_apply {d : ℕ} (g : ℝ) (r c : DdaeIdx d) :
    ddaeA1 g r c = if r = Sum.inr 3 ∧ c = Sum.inr 0 then g else 0 := by rfl

/-- Parametric DDAE drift matrix with chain reaction factor `chainSign` multiplying `B_a` in the
chain velocity block and absorber force factor `absSign` in row `x'_a`, column `f_a`. -/
def ddaeDriftMatrix {d : ℕ} (chainSign absSign : ℝ)
    (P : MassSpringChain d) (R : DelayedResonator) (p : Fin d) :
    Matrix (DdaeIdx d) (DdaeIdx d) ℝ :=
  Matrix.of fun r c ↦
    match r, c with
    | Sum.inl (Sum.inl i), Sum.inl (Sum.inr j) => if i = j then 1 else 0
    | Sum.inl (Sum.inr i), Sum.inl (Sum.inl j) => -P.stiffnessMatrix i j
    | Sum.inl (Sum.inr i), Sum.inl (Sum.inr j) => -P.dampingMatrix i j
    | Sum.inl (Sum.inr i), Sum.inr k => if k = 2 then chainSign * absorberInput ℝ p i else 0
    | Sum.inr k, Sum.inl (Sum.inl j) => if k = 2 ∧ j = p then R.stiffness else 0
    | Sum.inr k, Sum.inl (Sum.inr j) => if k = 2 ∧ j = p then R.damping else 0
    | Sum.inr k, Sum.inr l =>
        if k = 0 ∧ l = 1 then 1 else if k = 1 ∧ l = 2 then absSign
        else if k = 2 ∧ l = 0 then -R.stiffness else if k = 2 ∧ l = 1 then -R.damping
        else if k = 2 ∧ l = 2 then -1 else if k = 2 ∧ l = 3 then 1
        else if k = 3 ∧ l = 3 then -1 else 0
    | _, _ => 0

theorem ddaeDriftMatrix_def {d : ℕ} (chainSign absSign : ℝ)
    (P : MassSpringChain d) (R : DelayedResonator) (p : Fin d) :
    ddaeDriftMatrix chainSign absSign P R p = Matrix.of fun r c ↦
      match r, c with
      | Sum.inl (Sum.inl i), Sum.inl (Sum.inr j) => if i = j then 1 else 0
      | Sum.inl (Sum.inr i), Sum.inl (Sum.inl j) => -P.stiffnessMatrix i j
      | Sum.inl (Sum.inr i), Sum.inl (Sum.inr j) => -P.dampingMatrix i j
      | Sum.inl (Sum.inr i), Sum.inr k => if k = 2 then chainSign * absorberInput ℝ p i else 0
      | Sum.inr k, Sum.inl (Sum.inl j) => if k = 2 ∧ j = p then R.stiffness else 0
      | Sum.inr k, Sum.inl (Sum.inr j) => if k = 2 ∧ j = p then R.damping else 0
      | Sum.inr k, Sum.inr l =>
          if k = 0 ∧ l = 1 then 1 else if k = 1 ∧ l = 2 then absSign
          else if k = 2 ∧ l = 0 then -R.stiffness else if k = 2 ∧ l = 1 then -R.damping
          else if k = 2 ∧ l = 2 then -1 else if k = 2 ∧ l = 3 then 1
          else if k = 3 ∧ l = 3 then -1 else 0
      | _, _ => 0 := by rfl

/-- Drift matrix `𝒜₀` printed literally in the source display (`+B_a` in the chain velocity block
and `-1` in row `x'_a`, column `f_a`). -/
def ddaeA0Paper {d : ℕ} (P : MassSpringChain d) (R : DelayedResonator) (p : Fin d) :
    Matrix (DdaeIdx d) (DdaeIdx d) ℝ := ddaeDriftMatrix 1 (-1) P R p

theorem ddaeA0Paper_def {d : ℕ} (P : MassSpringChain d) (R : DelayedResonator) (p : Fin d) :
    ddaeA0Paper P R p = ddaeDriftMatrix 1 (-1) P R p := by rfl

/-- Repaired drift matrix `𝒜₀` matching the component equations (`+B_a` in the chain velocity
block and `+1` in row `x'_a`, column `f_a`, so `m_a x''_a = +f_a`). -/
def ddaeA0 {d : ℕ} (P : MassSpringChain d) (R : DelayedResonator) (p : Fin d) :
    Matrix (DdaeIdx d) (DdaeIdx d) ℝ := ddaeDriftMatrix 1 1 P R p

theorem ddaeA0_def {d : ℕ} (P : MassSpringChain d) (R : DelayedResonator) (p : Fin d) :
    ddaeA0 P R p = ddaeDriftMatrix 1 1 P R p := by rfl

/-- Newtonian action-reaction drift matrix `𝒜_{0,phys}` placing `-B_a` in the chain velocity block
(`M x'' + C x' + K x = B_d f_d - B_a f_a`) and `+1` in row `x'_a`, column `f_a`
(`m_a x''_a = +f_a`). -/
def ddaeA0ActionReaction {d : ℕ} (P : MassSpringChain d) (R : DelayedResonator) (p : Fin d) :
    Matrix (DdaeIdx d) (DdaeIdx d) ℝ := ddaeDriftMatrix (-1) 1 P R p

theorem ddaeA0ActionReaction_def {d : ℕ}
    (P : MassSpringChain d) (R : DelayedResonator) (p : Fin d) :
    ddaeA0ActionReaction P R p = ddaeDriftMatrix (-1) 1 P R p := by rfl

private lemma ddaeIdx_forall_iff {d : ℕ} {P : DdaeIdx d → Prop} :
    (∀ idx : DdaeIdx d, P idx) ↔
      (∀ i : Fin d, P (Sum.inl (Sum.inl i))) ∧ (∀ i : Fin d, P (Sum.inl (Sum.inr i))) ∧
        P (Sum.inr 0) ∧ P (Sum.inr 1) ∧ P (Sum.inr 2) ∧ P (Sum.inr 3) := by
  refine ⟨fun h ↦ ⟨fun i ↦ h _, fun i ↦ h _, h _, h _, h _, h _⟩, ?_⟩
  rintro ⟨hx, hdx, h0, h1, h2, h3⟩ ((i | i) | k)
  · exact hx i
  · exact hdx i
  · fin_cases k <;> assumption

/-! ### DDAE Trajectory Equivalence and Source Discrepancies Analysis -/

private lemma ddaeEquation_drift_assembled_iff {d : ℕ} (chainSign absSign : ℝ)
    (P : MassSpringChain d) (R : DelayedResonator) (p : Fin d) (g τ : ℝ)
    (fd : ℝ → ℝ) (x dx : ℝ → Fin d → ℝ) (xa dxa fa u : ℝ → ℝ) (t : ℝ) :
    (let xExt := fun s ↦ assembleDdaeVec (x s) (dx s) (xa s) (dxa s) (fa s) (u s);
      ddaeE P R *ᵥ (fun idx ↦ deriv (fun s ↦ xExt s idx) t) =
        ddaeDriftMatrix chainSign absSign P R p *ᵥ xExt t +
          ddaeA1 g *ᵥ xExt (t - τ) + fd t • ddaeB d) ↔
      (∀ i : Fin d, deriv (fun s ↦ x s i) t = dx t i) ∧
        P.massMatrix *ᵥ (fun i ↦ deriv (fun s ↦ dx s i) t) =
          -(P.stiffnessMatrix *ᵥ x t) - P.dampingMatrix *ᵥ dx t +
            (chainSign * fa t) • absorberInput ℝ p + fd t • disturbanceInput ℝ d ∧
        deriv xa t = dxa t ∧ R.mass * deriv dxa t = absSign * fa t ∧
        0 = R.stiffness * x t p + R.damping * dx t p - R.stiffness * xa t -
              R.damping * dxa t + u t - fa t ∧
        0 = g * xa (t - τ) - u t := by
  dsimp only; rw [funext_iff, ddaeIdx_forall_iff]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))))
  · exact forall_congr' fun i ↦ by
      simp [ddaeE, ddaeDriftMatrix, ddaeA1, ddaeB, Matrix.mulVec, dotProduct,
        Matrix.diagonal_apply]
  · rw [funext_iff]
    exact forall_congr' fun i ↦ by
      simp [ddaeE, ddaeDriftMatrix, ddaeA1, ddaeB, Matrix.mulVec, dotProduct,
        Matrix.diagonal_apply, Finset.sum_neg_distrib, sub_eq_add_neg, add_assoc, mul_comm]
  · simp [ddaeE, ddaeDriftMatrix, ddaeA1, ddaeB, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
  · simp [ddaeE, ddaeDriftMatrix, ddaeA1, ddaeB, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
  · simp [ddaeE, ddaeDriftMatrix, ddaeA1, ddaeB, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
      Fin.sum_univ_four, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  · have h_u : (ddaeE P R *ᵥ fun idx ↦
        deriv (fun s ↦ assembleDdaeVec (x s) (dx s) (xa s) (dxa s) (fa s) (u s) idx) t)
          (Sum.inr 3) = 0 ∧
        (ddaeDriftMatrix chainSign absSign P R p *ᵥ
          assembleDdaeVec (x t) (dx t) (xa t) (dxa t) (fa t) (u t)) (Sum.inr 3) +
          (ddaeA1 g *ᵥ assembleDdaeVec (x (t - τ)) (dx (t - τ)) (xa (t - τ)) (dxa (t - τ))
            (fa (t - τ)) (u (t - τ))) (Sum.inr 3) + fd t * ddaeB d (Sum.inr 3) =
          -u t + g * xa (t - τ) := by
      simp [ddaeE, ddaeDriftMatrix, ddaeA1, ddaeB, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
    rw [h_u.1, h_u.2]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Pointwise equivalence between the extended DDAE equation
`ℰ x̃'(t) = 𝒜₀ x̃(t) + 𝒜₁ x̃(t - τ) + f_d(t) ℬ` and the four component equations (first-order
chain dynamics, first-order absorber dynamics, link-force equation, and delayed position control
law). -/
theorem ddaeEquation_assembled_iff {d : ℕ}
    (P : MassSpringChain d) (R : DelayedResonator) (p : Fin d) (g τ : ℝ)
    (fd : ℝ → ℝ) (x dx : ℝ → Fin d → ℝ) (xa dxa fa u : ℝ → ℝ) (t : ℝ) :
    (let xExt := fun s ↦ assembleDdaeVec (x s) (dx s) (xa s) (dxa s) (fa s) (u s);
      ddaeE P R *ᵥ (fun idx ↦ deriv (fun s ↦ xExt s idx) t) =
        ddaeA0 P R p *ᵥ xExt t + ddaeA1 g *ᵥ xExt (t - τ) + fd t • ddaeB d) ↔
      (∀ i : Fin d, deriv (fun s ↦ x s i) t = dx t i) ∧
        P.massMatrix *ᵥ (fun i ↦ deriv (fun s ↦ dx s i) t) =
          -(P.stiffnessMatrix *ᵥ x t) - P.dampingMatrix *ᵥ dx t +
            fa t • absorberInput ℝ p + fd t • disturbanceInput ℝ d ∧
        deriv xa t = dxa t ∧ R.mass * deriv dxa t = fa t ∧
        0 = R.stiffness * x t p + R.damping * dx t p - R.stiffness * xa t -
              R.damping * dxa t + u t - fa t ∧
        0 = g * xa (t - τ) - u t := by
  simpa [ddaeA0_def] using ddaeEquation_drift_assembled_iff 1 1 P R p g τ fd x dx xa dxa fa u t

/-- Differentiable-differential trajectory of the closed-loop DDAE system with drift matrix `A0`. -/
def IsDdaeTrajectory {d : ℕ}
    (P : MassSpringChain d) (R : DelayedResonator)
    (A0 : Matrix (DdaeIdx d) (DdaeIdx d) ℝ) (g τ : ℝ) (fd : ℝ → ℝ)
    (x dx : ℝ → Fin d → ℝ) (xa dxa fa u : ℝ → ℝ) : Prop :=
  (∀ i : Fin d, Differentiable ℝ (fun t ↦ x t i)) ∧
    (∀ i : Fin d, Differentiable ℝ (fun t ↦ dx t i)) ∧
    Differentiable ℝ xa ∧ Differentiable ℝ dxa ∧
    ∀ t : ℝ,
      let xExt := fun s ↦ assembleDdaeVec (x s) (dx s) (xa s) (dxa s) (fa s) (u s);
      ddaeE P R *ᵥ (fun idx ↦ deriv (fun s ↦ xExt s idx) t) =
        A0 *ᵥ xExt t + ddaeA1 g *ᵥ xExt (t - τ) + fd t • ddaeB d

theorem isDdaeTrajectory_def {d : ℕ}
    (P : MassSpringChain d) (R : DelayedResonator)
    (A0 : Matrix (DdaeIdx d) (DdaeIdx d) ℝ) (g τ : ℝ) (fd : ℝ → ℝ)
    (x dx : ℝ → Fin d → ℝ) (xa dxa fa u : ℝ → ℝ) :
    IsDdaeTrajectory P R A0 g τ fd x dx xa dxa fa u ↔
      (∀ i : Fin d, Differentiable ℝ (fun t ↦ x t i)) ∧
        (∀ i : Fin d, Differentiable ℝ (fun t ↦ dx t i)) ∧
        Differentiable ℝ xa ∧ Differentiable ℝ dxa ∧
        ∀ t : ℝ,
          let xExt := fun s ↦ assembleDdaeVec (x s) (dx s) (xa s) (dxa s) (fa s) (u s);
          ddaeE P R *ᵥ (fun idx ↦ deriv (fun s ↦ xExt s idx) t) =
            A0 *ᵥ xExt t + ddaeA1 g *ᵥ xExt (t - τ) + fd t • ddaeB d := by rfl

private lemma isDdaeTrajectory_drift_iff {d : ℕ} (chainSign : ℝ)
    (P : MassSpringChain d) (R : DelayedResonator) (p : Fin d) (g τ : ℝ)
    (fd : ℝ → ℝ) (x dx : ℝ → Fin d → ℝ) (xa dxa fa u : ℝ → ℝ) :
    IsDdaeTrajectory P R (ddaeDriftMatrix chainSign 1 P R p) g τ fd x dx xa dxa fa u ↔
      IsChainTrajectory P p fd (fun t ↦ chainSign * fa t) x ∧
        Differentiable ℝ xa ∧ Differentiable ℝ (deriv xa) ∧
        (∀ t i, dx t i = deriv (fun s ↦ x s i) t) ∧ (∀ t, dxa t = deriv xa t) ∧
        (∀ t, R.mass * deriv (deriv xa) t = fa t) ∧
        (∀ t, fa t = absorberLinkForce R u (fun s ↦ x s p) xa t) ∧
        (∀ t, u t = g * xa (t - τ)) := by
  rw [isDdaeTrajectory_def, isChainTrajectory_def]
  constructor
  · rintro ⟨hdiffx, hdiffdx, hdiffxa, hdiffdxa, heq⟩
    have hall := fun t ↦
      (ddaeEquation_drift_assembled_iff chainSign 1 P R p g τ fd x dx xa dxa fa u t).mp (heq t)
    have hdx_eq : ∀ i, (fun t ↦ dx t i) = deriv (fun s ↦ x s i) :=
      fun i ↦ funext fun t ↦ ((hall t).1 i).symm
    have hdxa_eq : dxa = deriv xa := funext fun t ↦ (hall t).2.2.1.symm
    refine ⟨⟨hdiffx, fun i ↦ hdx_eq i ▸ hdiffdx i, fun t ↦ ?_⟩, hdiffxa, hdxa_eq ▸ hdiffdxa,
      fun t i ↦ ((hall t).1 i).symm, fun t ↦ (hall t).2.2.1.symm,
      fun t ↦ by simpa [hdxa_eq] using (hall t).2.2.2.1, fun t ↦ ?_,
      fun t ↦ by linarith [(hall t).2.2.2.2.2]⟩
    · have h2 := (hall t).2.1
      have hdx_t : dx t = fun i ↦ deriv (fun s ↦ x s i) t := funext fun i ↦ ((hall t).1 i).symm
      have hddx_t : (fun i ↦ deriv (fun s ↦ dx s i) t) =
          fun i ↦ deriv (deriv (fun s ↦ x s i)) t := funext fun i ↦ by rw [hdx_eq i]
      rw [hddx_t, hdx_t] at h2; ext i; have h2i := congr_fun h2 i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at h2i ⊢; linarith
    · rw [absorberLinkForce_apply, (hall t).1 p, (hall t).2.2.1]
      linarith [(hall t).2.2.2.2.1]
  · rintro ⟨⟨hdiffx, hdiffddx, hchain⟩, hdiffxa, hdiffddxa, hdx_eq, hdxa_eq, hma, hfa, hu⟩
    have hdx_fun : ∀ i, (fun t ↦ dx t i) = deriv (fun s ↦ x s i) :=
      fun i ↦ funext fun t ↦ hdx_eq t i
    have hdxa_fun : dxa = deriv xa := funext hdxa_eq
    refine ⟨hdiffx, fun i ↦ (hdx_fun i).symm ▸ hdiffddx i, hdiffxa,
      hdxa_fun.symm ▸ hdiffddxa, fun t ↦ ?_⟩
    rw [ddaeEquation_drift_assembled_iff]
    refine ⟨fun i ↦ (hdx_eq t i).symm, ?_, (hdxa_eq t).symm, ?_, ?_, by linarith [hu t]⟩
    · have hdx_t : dx t = fun i ↦ deriv (fun s ↦ x s i) t := funext (hdx_eq t)
      have hddx_t : (fun i ↦ deriv (fun s ↦ dx s i) t) =
          fun i ↦ deriv (deriv (fun s ↦ x s i)) t := funext fun i ↦ by rw [hdx_fun i]
      rw [hddx_t, hdx_t]; ext i; have hci := congr_fun (hchain t) i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hci ⊢; linarith
    · simpa [hdxa_fun] using hma t
    · have hfat := hfa t
      rw [absorberLinkForce_apply, ← hdx_eq t p, ← hdxa_eq t] at hfat; linarith

/-- Equivalence between `IsDdaeTrajectory` under `ddaeA0` and the second-order coupled chain ODE,
absorber Newton law `m_a x''_a = f_a`, link-force identity, and delayed position control law. -/
theorem isDdaeTrajectory_iff {d : ℕ}
    (P : MassSpringChain d) (R : DelayedResonator) (p : Fin d) (g τ : ℝ)
    (fd : ℝ → ℝ) (x dx : ℝ → Fin d → ℝ) (xa dxa fa u : ℝ → ℝ) :
    IsDdaeTrajectory P R (ddaeA0 P R p) g τ fd x dx xa dxa fa u ↔
      IsChainTrajectory P p fd fa x ∧ Differentiable ℝ xa ∧ Differentiable ℝ (deriv xa) ∧
        (∀ t i, dx t i = deriv (fun s ↦ x s i) t) ∧ (∀ t, dxa t = deriv xa t) ∧
        (∀ t, R.mass * deriv (deriv xa) t = fa t) ∧
        (∀ t, fa t = absorberLinkForce R u (fun s ↦ x s p) xa t) ∧
        (∀ t, u t = g * xa (t - τ)) := by
  simpa [ddaeA0_def] using isDdaeTrajectory_drift_iff 1 P R p g τ fd x dx xa dxa fa u

/-- Equivalence between `IsDdaeTrajectory` under `ddaeA0ActionReaction` and the Newtonian
action-reaction coupled chain ODE `M x'' + C x' + K x = B_d f_d - B_a f_a`, absorber Newton law
`m_a x''_a = f_a`, link-force identity, and delayed position control law. -/
theorem isDdaeTrajectory_actionReaction_iff {d : ℕ}
    (P : MassSpringChain d) (R : DelayedResonator) (p : Fin d) (g τ : ℝ)
    (fd : ℝ → ℝ) (x dx : ℝ → Fin d → ℝ) (xa dxa fa u : ℝ → ℝ) :
    IsDdaeTrajectory P R (ddaeA0ActionReaction P R p) g τ fd x dx xa dxa fa u ↔
      IsChainTrajectory P p fd (fun t ↦ -fa t) x ∧
        Differentiable ℝ xa ∧ Differentiable ℝ (deriv xa) ∧
        (∀ t i, dx t i = deriv (fun s ↦ x s i) t) ∧ (∀ t, dxa t = deriv xa t) ∧
        (∀ t, R.mass * deriv (deriv xa) t = fa t) ∧
        (∀ t, fa t = absorberLinkForce R u (fun s ↦ x s p) xa t) ∧
        (∀ t, u t = g * xa (t - τ)) := by
  simpa [ddaeA0ActionReaction_def] using
    isDdaeTrajectory_drift_iff (-1) P R p g τ fd x dx xa dxa fa u

/-- Any trajectory satisfying the literal printed DDAE matrix `ddaeA0Paper` obeys
`m_a x'_a'(t) = -f_a(t)`, violating `m_a x''_a(t) = f_a(t)` whenever `f_a(t) ≠ 0`. -/
theorem ddaeA0Paper_absorber_sign_mismatch {d : ℕ}
    (P : MassSpringChain d) (R : DelayedResonator) (p : Fin d) (g τ : ℝ)
    (fd : ℝ → ℝ) (x dx : ℝ → Fin d → ℝ) (xa dxa fa u : ℝ → ℝ) (t : ℝ)
    (h : let xExt := fun s ↦ assembleDdaeVec (x s) (dx s) (xa s) (dxa s) (fa s) (u s);
      ddaeE P R *ᵥ (fun idx ↦ deriv (fun s ↦ xExt s idx) t) =
        ddaeA0Paper P R p *ᵥ xExt t + ddaeA1 g *ᵥ xExt (t - τ) + fd t • ddaeB d) :
    R.mass * deriv dxa t = -fa t ∧ (fa t ≠ 0 → R.mass * deriv dxa t ≠ fa t) := by
  rw [ddaeA0Paper_def] at h
  have hdxa := ((ddaeEquation_drift_assembled_iff 1 (-1) P R p g τ fd x dx xa dxa fa u t).mp h)
    |>.2.2.2.1
  exact ⟨by linarith, fun hne hcontra ↦ hne (by linarith)⟩

/-! ### Characteristic Quasi-Polynomial, Passive Counterexamples, and Passive Hurwitz Stability -/

/-- Characteristic matrix pencil `ℰ z - 𝒜₀ - e^{-z τ} 𝒜₁` of the closed-loop DDAE. -/
noncomputable def ddaePencil {d : ℕ}
    (E A0 A1 : Matrix (DdaeIdx d) (DdaeIdx d) ℝ) (τ : ℝ) (z : ℂ) :
    Matrix (DdaeIdx d) (DdaeIdx d) ℂ :=
  z • E.map Complex.ofReal - A0.map Complex.ofReal -
    Complex.exp (-z * (τ : ℂ)) • A1.map Complex.ofReal

theorem ddaePencil_def {d : ℕ} (E A0 A1 : Matrix (DdaeIdx d) (DdaeIdx d) ℝ) (τ : ℝ) (z : ℂ) :
    ddaePencil E A0 A1 τ z =
      z • E.map Complex.ofReal - A0.map Complex.ofReal -
        Complex.exp (-z * (τ : ℂ)) • A1.map Complex.ofReal := by rfl

/-- Characteristic quasi-polynomial `P(z) = det(ℰ z - 𝒜₀ - e^{-z τ} 𝒜₁)` of the closed-loop
DDAE. -/
noncomputable def ddaeCharQuasipoly {d : ℕ}
    (E A0 A1 : Matrix (DdaeIdx d) (DdaeIdx d) ℝ) (τ : ℝ) (z : ℂ) : ℂ :=
  (ddaePencil E A0 A1 τ z).det

theorem ddaeCharQuasipoly_def {d : ℕ}
    (E A0 A1 : Matrix (DdaeIdx d) (DdaeIdx d) ℝ) (τ : ℝ) (z : ℂ) :
    ddaeCharQuasipoly E A0 A1 τ z = (ddaePencil E A0 A1 τ z).det := by rfl

/-- Spectral abscissa `α = sup { Re(z) | P(z) = 0 }` of the closed-loop DDAE. -/
noncomputable def ddaeSpectralAbscissa {d : ℕ}
    (E A0 A1 : Matrix (DdaeIdx d) (DdaeIdx d) ℝ) (τ : ℝ) : ℝ :=
  sSup (Complex.re '' {z : ℂ | ddaeCharQuasipoly E A0 A1 τ z = 0})

theorem ddaeSpectralAbscissa_def {d : ℕ} (E A0 A1 : Matrix (DdaeIdx d) (DdaeIdx d) ℝ) (τ : ℝ) :
    ddaeSpectralAbscissa E A0 A1 τ =
      sSup (Complex.re '' {z : ℂ | ddaeCharQuasipoly E A0 A1 τ z = 0}) := by rfl

private lemma ddaePencil_mulVec_iff {d : ℕ} (chainSign absSign : ℝ)
    (P : MassSpringChain d) (R : DelayedResonator) (p : Fin d) (g τ : ℝ) (z : ℂ)
    (v w : DdaeIdx d → ℂ) :
    ddaePencil (ddaeE P R) (ddaeDriftMatrix chainSign absSign P R p) (ddaeA1 g) τ z *ᵥ v = w ↔
      (∀ i : Fin d,
        z * v (Sum.inl (Sum.inl i)) - v (Sum.inl (Sum.inr i)) = w (Sum.inl (Sum.inl i))) ∧
        (∀ i : Fin d,
          z * (P.mass i : ℂ) * v (Sum.inl (Sum.inr i)) +
            (P.stiffnessMatrix.map Complex.ofReal *ᵥ fun j ↦ v (Sum.inl (Sum.inl j))) i +
            (P.dampingMatrix.map Complex.ofReal *ᵥ fun j ↦ v (Sum.inl (Sum.inr j))) i -
            (chainSign : ℂ) * absorberInput ℂ p i * v (Sum.inr 2) =
          w (Sum.inl (Sum.inr i))) ∧
        z * v (Sum.inr 0) - v (Sum.inr 1) = w (Sum.inr 0) ∧
        z * (R.mass : ℂ) * v (Sum.inr 1) - (absSign : ℂ) * v (Sum.inr 2) = w (Sum.inr 1) ∧
        -((R.stiffness : ℂ) * v (Sum.inl (Sum.inl p))) -
            (R.damping : ℂ) * v (Sum.inl (Sum.inr p)) +
            (R.stiffness : ℂ) * v (Sum.inr 0) + (R.damping : ℂ) * v (Sum.inr 1) +
            v (Sum.inr 2) - v (Sum.inr 3) = w (Sum.inr 2) ∧
        v (Sum.inr 3) - Complex.exp (-z * (τ : ℂ)) * (g : ℂ) * v (Sum.inr 0) = w (Sum.inr 3) := by
  set pen := ddaePencil (ddaeE P R) (ddaeDriftMatrix chainSign absSign P R p) (ddaeA1 g) τ z
  rw [funext_iff, ddaeIdx_forall_iff]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))))
  · refine forall_congr' fun i ↦ ?_
    suffices (pen *ᵥ v) (Sum.inl (Sum.inl i)) =
        z * v (Sum.inl (Sum.inl i)) - v (Sum.inl (Sum.inr i)) by rw [this]
    simp [pen, ddaePencil, ddaeE, ddaeDriftMatrix, ddaeA1, Matrix.mulVec, dotProduct,
      Matrix.diagonal_apply, apply_ite Complex.ofReal]; ring
  · refine forall_congr' fun i ↦ ?_
    suffices (pen *ᵥ v) (Sum.inl (Sum.inr i)) = z * (P.mass i : ℂ) * v (Sum.inl (Sum.inr i)) +
        (P.stiffnessMatrix.map Complex.ofReal *ᵥ fun j ↦ v (Sum.inl (Sum.inl j))) i +
        (P.dampingMatrix.map Complex.ofReal *ᵥ fun j ↦ v (Sum.inl (Sum.inr j))) i -
        (chainSign : ℂ) * absorberInput ℂ p i * v (Sum.inr 2) by rw [this]
    simp only [pen, ddaePencil, ddaeE, ddaeDriftMatrix, ddaeA1, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fin.sum_univ_four]
    by_cases hip : i = p <;>
      (simp [Matrix.diagonal_apply, apply_ite Complex.ofReal, sub_eq_add_neg, add_mul, ite_mul,
        Finset.sum_add_distrib, hip]; ring)
  · suffices (pen *ᵥ v) (Sum.inr 0) = z * v (Sum.inr 0) - v (Sum.inr 1) by rw [this]
    simp [pen, ddaePencil, ddaeE, ddaeDriftMatrix, ddaeA1, Matrix.mulVec, dotProduct,
      Matrix.diagonal_apply, Fin.sum_univ_four, apply_ite Complex.ofReal]; ring
  · suffices (pen *ᵥ v) (Sum.inr 1) =
        z * (R.mass : ℂ) * v (Sum.inr 1) - (absSign : ℂ) * v (Sum.inr 2) by rw [this]
    simp [pen, ddaePencil, ddaeE, ddaeDriftMatrix, ddaeA1, Matrix.mulVec, dotProduct,
      Matrix.diagonal_apply, Fin.sum_univ_four, apply_ite Complex.ofReal]; ring
  · suffices (pen *ᵥ v) (Sum.inr 2) = -((R.stiffness : ℂ) * v (Sum.inl (Sum.inl p))) -
        (R.damping : ℂ) * v (Sum.inl (Sum.inr p)) + (R.stiffness : ℂ) * v (Sum.inr 0) +
        (R.damping : ℂ) * v (Sum.inr 1) + v (Sum.inr 2) - v (Sum.inr 3) by rw [this]
    simp [pen, ddaePencil, ddaeE, ddaeDriftMatrix, ddaeA1, Matrix.mulVec, dotProduct,
      Matrix.diagonal_apply, Fin.sum_univ_four, apply_ite Complex.ofReal]; ring
  · suffices (pen *ᵥ v) (Sum.inr 3) =
        v (Sum.inr 3) - Complex.exp (-z * (τ : ℂ)) * (g : ℂ) * v (Sum.inr 0) by rw [this]
    simp [pen, ddaePencil, ddaeE, ddaeDriftMatrix, ddaeA1, Matrix.mulVec, dotProduct,
      Matrix.diagonal_apply, Fin.sum_univ_four, apply_ite Complex.ofReal]; ring

private lemma twoMassWitness_isPhysicallyPositive :
    (⟨![1, 1], ![1, 1, 1], ![2, 1, 2]⟩ : MassSpringChain 2).IsPhysicallyPositive := by
  rw [MassSpringChain.isPhysicallyPositive_iff]
  exact ⟨fun i ↦ by fin_cases i <;> norm_num, fun ℓ ↦ by fin_cases ℓ <;> norm_num,
    fun ℓ ↦ by fin_cases ℓ <;> norm_num⟩

/-- Even with passive zero feedback (`g = 0`), the literal printed matrix `ddaeA0Paper` admits the
strictly positive unstable real characteristic root `λ = 1 > 0` on a physically positive `d = 2`
non-collocated (`p = 0 < s = 1`) chain and resonator. -/
theorem ddaeA0Paper_passive_unstable_root (τ : ℝ) :
    let P : MassSpringChain 2 := ⟨![1, 1], ![1, 1, 1], ![2, 1, 2]⟩
    let R : DelayedResonator := ⟨16, 1, 3⟩
    P.IsPhysicallyPositive ∧ R.IsPhysicallyPositive ∧
      ddaeCharQuasipoly (ddaeE P R) (ddaeA0Paper P R 0) (ddaeA1 0) τ (1 : ℂ) = 0 := by
  intro P R
  refine ⟨twoMassWitness_isPhysicallyPositive,
    (DelayedResonator.isPhysicallyPositive_iff R).mpr (by norm_num [R]), ?_⟩
  rw [ddaeCharQuasipoly_def, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨assembleDdaeVec ![3, 1] ![3, 1] (-1) (-1) 16 0,
    fun h0 ↦ by have h3 := congr_fun h0 (Sum.inl (Sum.inl 0)); norm_num at h3, ?_⟩
  rw [ddaeA0Paper_def, ddaePencil_mulVec_iff]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by
      fin_cases i <;>
        (simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_two, chainTridiagonal_apply]; norm_num),
    by norm_num, by norm_num [R], by norm_num [R], by norm_num⟩

/-- Retaining `+B_a` in the chain velocity block (`ddaeA0`) without flipping to Newton's `-B_a`
reaction sign also admits the unstable real characteristic root `λ = 1 > 0` in the passive
(`g = 0`) regime on physically positive parameters. -/
theorem ddaeA0_passive_unstable_root (τ : ℝ) :
    let P : MassSpringChain 2 := ⟨![1, 1], ![1, 1, 1], ![2, 1, 2]⟩
    let R : DelayedResonator := ⟨8, 1, 15⟩
    P.IsPhysicallyPositive ∧ R.IsPhysicallyPositive ∧
      ddaeCharQuasipoly (ddaeE P R) (ddaeA0 P R 0) (ddaeA1 0) τ (1 : ℂ) = 0 := by
  intro P R
  refine ⟨twoMassWitness_isPhysicallyPositive,
    (DelayedResonator.isPhysicallyPositive_iff R).mpr (by norm_num [R]), ?_⟩
  rw [ddaeCharQuasipoly_def, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨assembleDdaeVec ![3, 1] ![3, 1] 2 2 16 0,
    fun h0 ↦ by have h3 := congr_fun h0 (Sum.inl (Sum.inl 0)); norm_num at h3, ?_⟩
  rw [ddaeA0_def, ddaePencil_mulVec_iff]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by
      fin_cases i <;>
        (simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_two, chainTridiagonal_apply]; norm_num),
    by norm_num, by norm_num [R], by norm_num [R], by norm_num⟩

private lemma quadForm_chainTridiagonal {d : ℕ} (w : Fin (d + 1) → ℝ) (x : Fin d → ℂ) :
    (∑ i : Fin d, conj (x i) * ((chainTridiagonal w).map Complex.ofReal *ᵥ x) i) =
      ∑ ℓ : Fin (d + 1), (w ℓ : ℂ) * (‖linkExtension x ℓ‖ ^ 2 : ℂ) := by
  have hq := chainTridiagonal_hermitian_quadForm w x
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow] at hq
  rw [← hq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum, Complex.star_def,
    mul_assoc]

private lemma eq_zero_of_linkExtension_eq_zero {R : Type*} [AddGroup R] {d : ℕ}
    {x : Fin d → R} (h : ∀ ℓ : Fin (d + 1), linkExtension x ℓ = 0) : x = 0 := by
  suffices ∀ n : ℕ, (hn : n < d) → x ⟨n, hn⟩ = 0 by ext i; exact this i.val i.isLt
  intro n; induction n with
  | zero => intro hn; simpa [linkExtension_def, hn] using h ⟨0, Nat.zero_lt_succ d⟩
  | succ k ih =>
      intro hn; have hk := h ⟨k + 1, by omega⟩
      simpa [linkExtension_def, hn, ih (Nat.lt_of_succ_lt hn)] using hk

private lemma sum_linkExtension_pos {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : ∀ ℓ, 0 < w ℓ) {x : Fin d → ℂ} (hx : x ≠ 0) :
    0 < ∑ ℓ : Fin (d + 1), w ℓ * ‖linkExtension x ℓ‖ ^ 2 := by
  have ⟨ℓ₀, hℓ₀⟩ : ∃ ℓ : Fin (d + 1), linkExtension x ℓ ≠ 0 := by
    by_contra! hall; exact hx (eq_zero_of_linkExtension_eq_zero hall)
  exact Finset.sum_pos' (fun ℓ _ ↦ mul_nonneg (hw ℓ).le (sq_nonneg _))
    ⟨ℓ₀, Finset.mem_univ _, mul_pos (hw ℓ₀) (sq_pos_of_pos (norm_pos_iff.mpr hℓ₀))⟩

/-- Universal passive Hurwitz stability of the Newtonian action-reaction DDAE: for every chain
dimension `d`, every physically positive chain `P` and resonator `R`, and passive gain `g = 0`,
every characteristic root `z` of `ddaeA0ActionReaction` satisfies `Re(z) < 0`. -/
theorem passive_actionReaction_re_neg {d : ℕ}
    (P : MassSpringChain d) (R : DelayedResonator) (p : Fin d) (τ : ℝ) (z : ℂ)
    (hP : P.IsPhysicallyPositive) (hR : R.IsPhysicallyPositive)
    (hroot : ddaeCharQuasipoly (ddaeE P R) (ddaeA0ActionReaction P R p) (ddaeA1 0) τ z = 0) :
    z.re < 0 := by
  rcases (MassSpringChain.isPhysicallyPositive_iff P).mp hP with ⟨hmP, hcP, hkP⟩
  rcases (DelayedResonator.isPhysicallyPositive_iff R).mp hR with ⟨hmR, hcR, hkR⟩
  rcases (Matrix.exists_mulVec_eq_zero_iff.mpr ((ddaeCharQuasipoly_def ..) ▸ hroot)) with
    ⟨v, hv_ne, hv0⟩
  rw [ddaeA0ActionReaction_def, ddaePencil_mulVec_iff] at hv0
  rcases hv0 with ⟨hrow_x, hrow_dx, hrow_xa, hrow_dxa, hrow_fa, hrow_u⟩
  let x : Fin d → ℂ := fun i ↦ v (Sum.inl (Sum.inl i))
  let dx : Fin d → ℂ := fun i ↦ v (Sum.inl (Sum.inr i))
  let xa : ℂ := v (Sum.inr 0)
  let dxa : ℂ := v (Sum.inr 1)
  let fa : ℂ := v (Sum.inr 2)
  let u : ℂ := v (Sum.inr 3)
  have hu0 : u = 0 := by simpa [u] using hrow_u
  have hdx : ∀ i, dx i = z * x i := fun i ↦ by
    have h := hrow_x i; simp only [Pi.zero_apply] at h; linear_combination -h
  have hdxa : dxa = z * xa := by
    simp only [Pi.zero_apply] at hrow_xa; linear_combination -hrow_xa
  have hfa : fa = ((R.stiffness : ℂ) + z * (R.damping : ℂ)) * (x p - xa) := by
    have h := hrow_fa; simp only [Pi.zero_apply] at h
    change -((R.stiffness : ℂ) * x p) - (R.damping : ℂ) * dx p + (R.stiffness : ℂ) * xa +
      (R.damping : ℂ) * dxa + fa - u = 0 at h
    rw [hdx p, hdxa, hu0] at h; linear_combination h
  have hxxa_ne : x ≠ 0 ∨ xa ≠ 0 := by
    by_contra! hboth; rcases hboth with ⟨hx0, hxa0⟩; apply hv_ne
    ext ((i | i) | k)
    · exact congr_fun hx0 i
    · change dx i = 0; rw [hdx i, hx0]; simp
    · fin_cases k
      · exact hxa0
      · change dxa = 0; rw [hdxa, hxa0, mul_zero]
      · change fa = 0; rw [hfa, hx0, hxa0]; simp
      · exact hu0
  have hma_eq : z ^ 2 * (R.mass : ℂ) * xa - fa = 0 := by
    have h := hrow_dxa; simp only [Pi.zero_apply, Complex.ofReal_one, one_mul] at h
    change z * (R.mass : ℂ) * dxa - fa = 0 at h; rw [hdxa] at h; linear_combination h
  have hchain_eq : ∀ i : Fin d, z ^ 2 * (P.mass i : ℂ) * x i +
      ((chainTridiagonal P.stiffness).map Complex.ofReal *ᵥ x) i +
      z * ((chainTridiagonal P.damping).map Complex.ofReal *ᵥ x) i +
      (if i = p then fa else 0) = 0 := fun i ↦ by
    have h := hrow_dx i
    simp only [Pi.zero_apply, Complex.ofReal_neg, Complex.ofReal_one, absorberInput_apply] at h
    change z * (P.mass i : ℂ) * dx i + (P.stiffnessMatrix.map Complex.ofReal *ᵥ x) i +
      (P.dampingMatrix.map Complex.ofReal *ᵥ dx) i - (-1 : ℂ) * (if i = p then 1 else 0) * fa = 0
      at h
    rw [hdx i, show dx = z • x from funext hdx, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
      MassSpringChain.stiffnessMatrix_def, MassSpringChain.dampingMatrix_def] at h
    by_cases hip : i = p <;> simp [hip] at h ⊢ <;> linear_combination h
  let M0 : ℝ := (∑ i : Fin d, P.mass i * ‖x i‖ ^ 2) + R.mass * ‖xa‖ ^ 2
  let C0 : ℝ := (∑ ℓ : Fin (d + 1), P.damping ℓ * ‖linkExtension x ℓ‖ ^ 2) +
    R.damping * ‖x p - xa‖ ^ 2
  let K0 : ℝ := (∑ ℓ : Fin (d + 1), P.stiffness ℓ * ‖linkExtension x ℓ‖ ^ 2) +
    R.stiffness * ‖x p - xa‖ ^ 2
  have hquad : z ^ 2 * (M0 : ℂ) + z * (C0 : ℂ) + (K0 : ℂ) = 0 := by
    have hsum0 : (∑ i : Fin d, conj (x i) * (z ^ 2 * (P.mass i : ℂ) * x i +
        ((chainTridiagonal P.stiffness).map Complex.ofReal *ᵥ x) i +
        z * ((chainTridiagonal P.damping).map Complex.ofReal *ᵥ x) i +
        (if i = p then fa else 0))) + conj xa * (z ^ 2 * (R.mass : ℂ) * xa - fa) = 0 := by
      simp [hchain_eq, hma_eq]
    have hm_sum : (∑ i : Fin d, conj (x i) * (z ^ 2 * (P.mass i : ℂ) * x i)) =
        z ^ 2 * ∑ i : Fin d, (P.mass i : ℂ) * (‖x i‖ ^ 2 : ℂ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [← Complex.conj_mul']; ring
    have hm_abs : conj xa * (z ^ 2 * (R.mass : ℂ) * xa) =
        z ^ 2 * ((R.mass : ℂ) * (‖xa‖ ^ 2 : ℂ)) := by rw [← Complex.conj_mul']; ring
    have hp_sum : (∑ i : Fin d, conj (x i) * (if i = p then fa else 0)) = conj (x p) * fa := by
      rw [Finset.sum_eq_single p]
      · simp
      · intro i _ hi; simp [hi]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hc_comm : ∀ i : Fin d, conj (x i) *
        (z * ((chainTridiagonal P.damping).map Complex.ofReal *ᵥ x) i) =
        z * (conj (x i) * ((chainTridiagonal P.damping).map Complex.ofReal *ᵥ x) i) :=
      fun _ ↦ by ring
    simp only [mul_add, mul_sub, Finset.sum_add_distrib] at hsum0
    simp_rw [hc_comm, ← Finset.mul_sum] at hsum0
    rw [hm_sum, quadForm_chainTridiagonal, quadForm_chainTridiagonal, hm_abs, hp_sum] at hsum0
    have hfa_term : conj (x p) * fa - conj xa * fa =
        ((R.stiffness : ℂ) + z * (R.damping : ℂ)) * (‖x p - xa‖ ^ 2 : ℂ) := by
      rw [hfa, ← Complex.conj_mul', map_sub]; ring
    simp only [M0, C0, K0, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_pow]
    linear_combination hsum0 - hfa_term
  have hM0_pos : 0 < M0 := by
    rcases hxxa_ne with hx_ne | hxa_ne
    · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx_ne
      exact add_pos_of_pos_of_nonneg
        (Finset.sum_pos' (fun i _ ↦ mul_nonneg (hmP i).le (sq_nonneg _))
          ⟨i₀, Finset.mem_univ _, mul_pos (hmP i₀) (sq_pos_of_pos (norm_pos_iff.mpr hi₀))⟩)
        (mul_nonneg hmR.le (sq_nonneg _))
    · exact add_pos_of_nonneg_of_pos
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hmP i).le (sq_nonneg _))
        (mul_pos hmR (sq_pos_of_pos (norm_pos_iff.mpr hxa_ne)))
  have hCK_pos : ∀ (w : Fin (d + 1) → ℝ) (wa : ℝ), (∀ ℓ, 0 < w ℓ) → 0 < wa →
      0 < (∑ ℓ : Fin (d + 1), w ℓ * ‖linkExtension x ℓ‖ ^ 2) + wa * ‖x p - xa‖ ^ 2 := by
    intro w wa hw hwa; by_cases hx0 : x = 0
    · have hdiff_ne : x p - xa ≠ 0 := by simp [hx0, hxxa_ne.resolve_left (not_not.mpr hx0)]
      exact add_pos_of_nonneg_of_pos
        (Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (hw ℓ).le (sq_nonneg _))
        (mul_pos hwa (sq_pos_of_pos (norm_pos_iff.mpr hdiff_ne)))
    · linarith [sum_linkExtension_pos hw hx0, mul_nonneg hwa.le (sq_nonneg ‖x p - xa‖)]
  have hC0_pos : 0 < C0 := hCK_pos P.damping R.damping hcP hcR
  have hK0_pos : 0 < K0 := hCK_pos P.stiffness R.stiffness hkP hkR
  have him := congr_arg Complex.im hquad; have hre := congr_arg Complex.re hquad
  simp only [sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.zero_im, Complex.add_re, Complex.mul_re, Complex.zero_re] at him hre
  by_cases hzim : z.im = 0
  · rw [hzim] at hre; nlinarith [sq_nonneg z.re]
  · rcases mul_eq_zero.mp (show z.im * (2 * z.re * M0 + C0) = 0 by linarith) with hz0 | hlin
    · exact absurd hz0 hzim
    · nlinarith

/-! ### Schur-Complement Reduction, DelayStability Bridge, and Spectral Abscissa -/

/-- Index type `(Fin d ⊕ Fin d) ⊕ Fin 2` of the `(2 d + 2)` differential coordinates
`[xᵀ, x'ᵀ, x_a, x'_a]ᵀ` after eliminating the algebraic variables `(f_a, u)`. -/
abbrev DdaeDiffIdx (d : ℕ) : Type := (Fin d ⊕ Fin d) ⊕ Fin 2

private def ddaeSplitEquiv (d : ℕ) : DdaeIdx d ≃ DdaeDiffIdx d ⊕ Fin 2 where
  toFun
    | Sum.inl x => Sum.inl (Sum.inl x)
    | Sum.inr k =>
        if h : k.val < 2 then Sum.inl (Sum.inr ⟨k.val, h⟩) else Sum.inr ⟨k.val - 2, by omega⟩
  invFun
    | Sum.inl (Sum.inl x) => Sum.inl x
    | Sum.inl (Sum.inr j) => Sum.inr ⟨j.val, by omega⟩
    | Sum.inr j => Sum.inr ⟨j.val + 2, by omega⟩
  left_inv := by rintro ((i | i) | k) <;> first | rfl | (fin_cases k <;> rfl)
  right_inv := by rintro (((i | i) | j) | j) <;> first | rfl | (fin_cases j <;> rfl)

/-- Instantaneous link-force linear functional coefficients on `DdaeDiffIdx d`. -/
def ddaeFaCoeff0 {d : ℕ} (R : DelayedResonator) (p : Fin d) : DdaeDiffIdx d → ℝ
  | Sum.inl (Sum.inl j) => if j = p then R.stiffness else 0
  | Sum.inl (Sum.inr j) => if j = p then R.damping else 0
  | Sum.inr k => if k = 0 then -R.stiffness else -R.damping

theorem ddaeFaCoeff0_def {d : ℕ} (R : DelayedResonator) (p : Fin d) :
    ddaeFaCoeff0 R p = fun c ↦
      match c with
      | Sum.inl (Sum.inl j) => if j = p then R.stiffness else 0
      | Sum.inl (Sum.inr j) => if j = p then R.damping else 0
      | Sum.inr k => if k = 0 then -R.stiffness else -R.damping := by rfl

/-- Real `(2 d + 2) × (2 d + 2)` instantaneous drift matrix `A` of the Schur-reduced closed-loop
retarded state system `x'_diff(t) = A x_diff(t) + B x_diff(t - τ)`. -/
noncomputable def closedLoopDiffMatrixA {d : ℕ} (chainSign : ℝ)
    (P : MassSpringChain d) (R : DelayedResonator) (p : Fin d) :
    Matrix (DdaeDiffIdx d) (DdaeDiffIdx d) ℝ :=
  Matrix.of fun r c ↦
    match r with
    | Sum.inl (Sum.inl i) => match c with | Sum.inl (Sum.inr j) => if i = j then 1 else 0 | _ => 0
    | Sum.inl (Sum.inr i) => (P.mass i)⁻¹ *
        ((match c with
          | Sum.inl (Sum.inl j) => -P.stiffnessMatrix i j
          | Sum.inl (Sum.inr j) => -P.dampingMatrix i j
          | Sum.inr _ => 0) + chainSign * absorberInput ℝ p i * ddaeFaCoeff0 R p c)
    | Sum.inr k =>
        if k = 0 then match c with | Sum.inr l => if l = 1 then 1 else 0 | _ => 0
        else R.mass⁻¹ * ddaeFaCoeff0 R p c

theorem closedLoopDiffMatrixA_def {d : ℕ} (chainSign : ℝ)
    (P : MassSpringChain d) (R : DelayedResonator) (p : Fin d) :
    closedLoopDiffMatrixA chainSign P R p = Matrix.of fun r c ↦
      match r with
      | Sum.inl (Sum.inl i) =>
          match c with | Sum.inl (Sum.inr j) => if i = j then 1 else 0 | _ => 0
      | Sum.inl (Sum.inr i) => (P.mass i)⁻¹ *
          ((match c with
            | Sum.inl (Sum.inl j) => -P.stiffnessMatrix i j
            | Sum.inl (Sum.inr j) => -P.dampingMatrix i j
            | Sum.inr _ => 0) + chainSign * absorberInput ℝ p i * ddaeFaCoeff0 R p c)
      | Sum.inr k =>
          if k = 0 then match c with | Sum.inr l => if l = 1 then 1 else 0 | _ => 0
          else R.mass⁻¹ * ddaeFaCoeff0 R p c := by rfl

/-- Real `(2 d + 2) × (2 d + 2)` rank-one delayed feedback matrix `B` of the Schur-reduced
closed-loop retarded state system `x'_diff(t) = A x_diff(t) + B x_diff(t - τ)`. -/
noncomputable def closedLoopDiffMatrixB {d : ℕ} (chainSign : ℝ)
    (P : MassSpringChain d) (R : DelayedResonator) (p : Fin d) (g : ℝ) :
    Matrix (DdaeDiffIdx d) (DdaeDiffIdx d) ℝ :=
  Matrix.of fun r c ↦
    if c = Sum.inr 0 then
      match r with
      | Sum.inl (Sum.inl _) => 0
      | Sum.inl (Sum.inr i) => (P.mass i)⁻¹ * (chainSign * absorberInput ℝ p i * g)
      | Sum.inr k => if k = 0 then 0 else R.mass⁻¹ * g
    else 0

theorem closedLoopDiffMatrixB_def {d : ℕ} (chainSign : ℝ)
    (P : MassSpringChain d) (R : DelayedResonator) (p : Fin d) (g : ℝ) :
    closedLoopDiffMatrixB chainSign P R p g = Matrix.of fun r c ↦
      if c = Sum.inr 0 then
        match r with
        | Sum.inl (Sum.inl _) => 0
        | Sum.inl (Sum.inr i) => (P.mass i)⁻¹ * (chainSign * absorberInput ℝ p i * g)
        | Sum.inr k => if k = 0 then 0 else R.mass⁻¹ * g
      else 0 := by rfl

private noncomputable def ddaeFaCoeff {d : ℕ}
    (R : DelayedResonator) (p : Fin d) (g : ℝ) (ζ : ℂ) : DdaeDiffIdx d → ℂ
  | Sum.inl (Sum.inl j) => if j = p then (R.stiffness : ℂ) else 0
  | Sum.inl (Sum.inr j) => if j = p then (R.damping : ℂ) else 0
  | Sum.inr k => if k = 0 then ζ * (g : ℂ) - (R.stiffness : ℂ) else -(R.damping : ℂ)

/-- Reduced `(2 d + 2) × (2 d + 2)` differential operator matrix obtained by eliminating `(f_a, u)`
from the DDAE pencil at exponential delay factor `ζ = e^{-z τ}`. -/
noncomputable def closedLoopDiffMatrix {d : ℕ} (chainSign : ℝ)
    (P : MassSpringChain d) (R : DelayedResonator) (p : Fin d) (g : ℝ) (ζ : ℂ) :
    Matrix (DdaeDiffIdx d) (DdaeDiffIdx d) ℂ :=
  (closedLoopDiffMatrixA chainSign P R p).map Complex.ofReal +
    ζ • (closedLoopDiffMatrixB chainSign P R p g).map Complex.ofReal

theorem closedLoopDiffMatrix_def {d : ℕ} (chainSign : ℝ)
    (P : MassSpringChain d) (R : DelayedResonator) (p : Fin d) (g : ℝ) (ζ : ℂ) :
    closedLoopDiffMatrix chainSign P R p g ζ =
      (closedLoopDiffMatrixA chainSign P R p).map Complex.ofReal +
        ζ • (closedLoopDiffMatrixB chainSign P R p g).map Complex.ofReal := by rfl

/-- Decomposition of `closedLoopDiffMatrix` into real instantaneous drift `closedLoopDiffMatrixA`
plus `ζ`-scaled delayed feedback `closedLoopDiffMatrixB`. -/
theorem closedLoopDiffMatrix_eq_add_smul {d : ℕ} (chainSign : ℝ)
    (P : MassSpringChain d) (R : DelayedResonator) (p : Fin d) (g : ℝ) (ζ : ℂ) :
    (closedLoopDiffMatrixA chainSign P R p).map Complex.ofReal +
        ζ • (closedLoopDiffMatrixB chainSign P R p g).map Complex.ofReal =
      closedLoopDiffMatrix chainSign P R p g ζ := by rfl

private lemma closedLoopDiffMatrix_eq_faCoeff {d : ℕ} (chainSign : ℝ)
    (P : MassSpringChain d) (R : DelayedResonator) (p : Fin d) (g : ℝ) (ζ : ℂ) :
    closedLoopDiffMatrix chainSign P R p g ζ =
      Matrix.of fun r c ↦
        match r with
        | Sum.inl (Sum.inl i) =>
            match c with | Sum.inl (Sum.inr j) => if i = j then 1 else 0 | _ => 0
        | Sum.inl (Sum.inr i) => ((P.mass i : ℂ))⁻¹ *
            ((match c with
              | Sum.inl (Sum.inl j) => -(P.stiffnessMatrix i j : ℂ)
              | Sum.inl (Sum.inr j) => -(P.dampingMatrix i j : ℂ)
              | Sum.inr _ => 0) + (chainSign : ℂ) * absorberInput ℂ p i * ddaeFaCoeff R p g ζ c)
        | Sum.inr k =>
            if k = 0 then match c with | Sum.inr l => if l = 1 then 1 else 0 | _ => 0
            else ((R.mass : ℂ))⁻¹ * ddaeFaCoeff R p g ζ c := by
  ext r c; rcases r with ((i | i) | k)
  · rcases c with ((j | j) | l) <;>
      simp [closedLoopDiffMatrix, closedLoopDiffMatrixA, closedLoopDiffMatrixB,
        apply_ite Complex.ofReal]
  · rcases c with (cj | l)
    · rcases cj with j | j <;> (by_cases hjp : j = p <;> simp [closedLoopDiffMatrix,
        closedLoopDiffMatrixA, closedLoopDiffMatrixB, ddaeFaCoeff0, ddaeFaCoeff,
        absorberInput_apply, apply_ite Complex.ofReal, hjp])
    · rcases (by fin_cases l <;> decide : l = 0 ∨ l = 1) with rfl | rfl
      · rcases eq_or_ne i p with rfl | hip
        · simp [closedLoopDiffMatrix, closedLoopDiffMatrixA, closedLoopDiffMatrixB,
            ddaeFaCoeff0, ddaeFaCoeff, absorberInput_apply]; ring
        · simp [closedLoopDiffMatrix, closedLoopDiffMatrixA, closedLoopDiffMatrixB,
            ddaeFaCoeff0, ddaeFaCoeff, absorberInput_apply, hip]
      · simp [closedLoopDiffMatrix, closedLoopDiffMatrixA, closedLoopDiffMatrixB,
          ddaeFaCoeff0, ddaeFaCoeff, absorberInput_apply, apply_ite Complex.ofReal]
  · rcases (by fin_cases k <;> decide : k = 0 ∨ k = 1) with rfl | rfl
    · rcases c with (cj | l)
      · rcases cj with j | j <;>
          simp [closedLoopDiffMatrix, closedLoopDiffMatrixA, closedLoopDiffMatrixB]
      · fin_cases l <;> simp [closedLoopDiffMatrix, closedLoopDiffMatrixA, closedLoopDiffMatrixB]
    · rcases c with (cj | l)
      · rcases cj with j | j <;> (by_cases hjp : j = p <;> simp [closedLoopDiffMatrix,
          closedLoopDiffMatrixA, closedLoopDiffMatrixB, ddaeFaCoeff0, ddaeFaCoeff, hjp])
      · rcases (by fin_cases l <;> decide : l = 0 ∨ l = 1) with rfl | rfl
        · simp [closedLoopDiffMatrix, closedLoopDiffMatrixA, closedLoopDiffMatrixB,
            ddaeFaCoeff0, ddaeFaCoeff]; ring
        · simp [closedLoopDiffMatrix, closedLoopDiffMatrixA, closedLoopDiffMatrixB,
            ddaeFaCoeff0, ddaeFaCoeff]

private lemma ddaeCharQuasipoly_drift_eq_diff_det {d : ℕ} (chainSign : ℝ)
    (P : MassSpringChain d) (R : DelayedResonator) (p : Fin d) (g τ : ℝ) (z : ℂ)
    (hmP : ∀ i : Fin d, P.mass i ≠ 0) (hmR : R.mass ≠ 0) :
    ddaeCharQuasipoly (ddaeE P R) (ddaeDriftMatrix chainSign 1 P R p) (ddaeA1 g) τ z =
      (((∏ i : Fin d, P.mass i) * R.mass : ℝ) : ℂ) *
        (z • (1 : Matrix (DdaeDiffIdx d) (DdaeDiffIdx d) ℂ) -
          closedLoopDiffMatrix chainSign P R p g (Complex.exp (-z * (τ : ℂ)))).det := by
  rw [ddaeCharQuasipoly_def, ← Matrix.det_reindex_self (ddaeSplitEquiv d)]
  let ζ : ℂ := Complex.exp (-z * (τ : ℂ))
  let M_re := Matrix.reindex (ddaeSplitEquiv d) (ddaeSplitEquiv d)
    (z • (ddaeE P R).map Complex.ofReal - (ddaeDriftMatrix chainSign 1 P R p).map Complex.ofReal -
      ζ • (ddaeA1 g).map Complex.ofReal)
  let A : Matrix (DdaeDiffIdx d) (DdaeDiffIdx d) ℂ := Matrix.submatrix M_re Sum.inl Sum.inl
  let B : Matrix (DdaeDiffIdx d) (Fin 2) ℂ := Matrix.submatrix M_re Sum.inl Sum.inr
  let C : Matrix (Fin 2) (DdaeDiffIdx d) ℂ := Matrix.submatrix M_re Sum.inr Sum.inl
  let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.submatrix M_re Sum.inr Sum.inr
  have hblocks : M_re = Matrix.fromBlocks A B C D := by ext (r | r) (c | c) <;> rfl
  let U : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then 0 else 1
  have hD_val : D = Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then -1
      else if i = 1 ∧ j = 1 then 1 else 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D, M_re, ddaeSplitEquiv, ddaeE, ddaeDriftMatrix, ddaeA1]
  have hUD : U * D = 1 := by
    rw [hD_val]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two]
  have hDU : D * U = 1 := by
    rw [hD_val]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two]
  have hD_det : D.det = 1 := by rw [hD_val, Matrix.det_fin_two]; norm_num
  let instInvD : Invertible D := ⟨U, hUD, hDU⟩
  rw [ddaePencil_def]; change M_re.det = _
  rw [hblocks, @Matrix.det_fromBlocks₂₂ _ _ _ _ _ _ _ _ A B C D instInvD, hD_det, one_mul]
  let massDiag : DdaeDiffIdx d → ℂ := fun idx ↦ match idx with
    | Sum.inl (Sum.inl _) => 1 | Sum.inl (Sum.inr i) => (P.mass i : ℂ)
    | Sum.inr k => if k = 0 then 1 else (R.mass : ℂ)
  have hC01 : ∀ col : DdaeDiffIdx d, C 0 col + C 1 col = -ddaeFaCoeff R p g ζ col := by
    rintro (cj | l)
    · rcases cj with j | j <;> (by_cases hjp : j = p <;>
        simp [C, M_re, ddaeFaCoeff, ddaeSplitEquiv, ddaeE, ddaeDriftMatrix, ddaeA1, hjp])
    · rcases (by fin_cases l <;> decide : l = 0 ∨ l = 1) with rfl | rfl
      · simp [C, M_re, ddaeFaCoeff, ddaeSplitEquiv, ddaeE, ddaeDriftMatrix, ddaeA1]; ring
      · simp [C, M_re, ddaeFaCoeff, ddaeSplitEquiv, ddaeE, ddaeDriftMatrix, ddaeA1]
  have hB1 : ∀ row : DdaeDiffIdx d, B row 1 = 0 := by
    rintro (ri | k)
    · rcases ri with i | i <;> simp [B, M_re, ddaeSplitEquiv, ddaeE, ddaeDriftMatrix, ddaeA1]
    · fin_cases k <;> simp [B, M_re, ddaeSplitEquiv, ddaeE, ddaeDriftMatrix, ddaeA1]
  have hBC : ∀ r c, (B * U * C) r c = B r 0 * (C 0 c + C 1 c) + B r 1 * C 1 c := fun r c ↦ by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, U, Matrix.of_apply]; norm_num; ring
  have hB0_inr : ∀ i : Fin d, B (Sum.inl (Sum.inr i)) 0 =
      -((chainSign : ℂ) * absorberInput ℂ p i) := fun i ↦ by
    by_cases hip : i = p <;>
      simp [B, M_re, ddaeSplitEquiv, ddaeE, ddaeDriftMatrix, ddaeA1, absorberInput_apply, hip]
  have hB0_one : B (Sum.inr 1) 0 = -1 := by
    simp [B, M_re, ddaeSplitEquiv, ddaeE, ddaeDriftMatrix, ddaeA1]
  have hrhs_inr : ∀ (i : Fin d) (col : DdaeDiffIdx d),
      (Matrix.diagonal massDiag * (z • (1 : Matrix (DdaeDiffIdx d) (DdaeDiffIdx d) ℂ) -
          closedLoopDiffMatrix chainSign P R p g ζ)) (Sum.inl (Sum.inr i)) col =
        (P.mass i : ℂ) * ((z • (1 : Matrix (DdaeDiffIdx d) (DdaeDiffIdx d) ℂ))
          (Sum.inl (Sum.inr i)) col) -
          ((match col with
            | Sum.inl (Sum.inl j) => -(P.stiffnessMatrix i j : ℂ)
            | Sum.inl (Sum.inr j) => -(P.dampingMatrix i j : ℂ)
            | Sum.inr _ => 0) +
            (chainSign : ℂ) * absorberInput ℂ p i * ddaeFaCoeff R p g ζ col) := fun i col ↦ by
    rw [Matrix.diagonal_mul, closedLoopDiffMatrix_eq_faCoeff]; dsimp only [massDiag]
    rw [Matrix.sub_apply, Matrix.of_apply, mul_sub,
      mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (hmP i))]
  have hrhs_one : ∀ col : DdaeDiffIdx d,
      (Matrix.diagonal massDiag * (z • (1 : Matrix (DdaeDiffIdx d) (DdaeDiffIdx d) ℂ) -
          closedLoopDiffMatrix chainSign P R p g ζ)) (Sum.inr 1) col =
        (R.mass : ℂ) * ((z • (1 : Matrix (DdaeDiffIdx d) (DdaeDiffIdx d) ℂ)) (Sum.inr 1) col) -
          ddaeFaCoeff R p g ζ col := fun col ↦ by
    have hk1 : (1 : Fin 2) ≠ 0 := by decide
    rw [Matrix.diagonal_mul, closedLoopDiffMatrix_eq_faCoeff]
    change (if (1 : Fin 2) = 0 then 1 else (R.mass : ℂ)) *
      ((z • (1 : Matrix (DdaeDiffIdx d) (DdaeDiffIdx d) ℂ)) (Sum.inr 1) col -
        if (1 : Fin 2) = 0 then match col with | Sum.inr l => if l = 1 then 1 else 0 | _ => 0
        else ((R.mass : ℂ))⁻¹ * ddaeFaCoeff R p g ζ col) = _
    simp only [hk1, ↓reduceIte]
    rw [mul_sub, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hmR)]
  have hschur : A - B * instInvD.invOf * C = Matrix.diagonal massDiag *
      (z • (1 : Matrix (DdaeDiffIdx d) (DdaeDiffIdx d) ℂ) -
        closedLoopDiffMatrix chainSign P R p g ζ) := by
    change A - B * U * C = _; ext r c; rcases r with ((i | i) | k)
    · rw [Matrix.sub_apply, hBC _ c, hB1 _, zero_mul, add_zero, hC01 c, Matrix.diagonal_mul,
        closedLoopDiffMatrix_eq_faCoeff]
      rcases c with (cj | l)
      · rcases cj with j | j <;> (by_cases hij : i = j <;>
          simp [A, B, M_re, massDiag, ddaeSplitEquiv, ddaeE, ddaeDriftMatrix, ddaeA1, hij])
      · fin_cases l <;> simp [A, B, M_re, massDiag, ddaeSplitEquiv, ddaeE, ddaeDriftMatrix, ddaeA1]
    · rw [Matrix.sub_apply, hBC _ c, hB1 _, zero_mul, add_zero, hC01 c, hB0_inr i, hrhs_inr i c]
      rcases c with (cj | l)
      · rcases cj with j | j <;> (by_cases hij : i = j <;>
          (simp [A, M_re, ddaeSplitEquiv, ddaeE, ddaeDriftMatrix, ddaeA1, hij]; ring))
      · fin_cases l <;> simp [A, M_re, ddaeSplitEquiv, ddaeE, ddaeDriftMatrix, ddaeA1]
    · rcases (by fin_cases k <;> decide : k = 0 ∨ k = 1) with rfl | rfl
      · rw [Matrix.sub_apply, hBC _ c, hB1 _, zero_mul, add_zero, hC01 c, Matrix.diagonal_mul,
          closedLoopDiffMatrix_eq_faCoeff]
        rcases c with (cj | l)
        · rcases cj with j | j <;>
            simp [A, B, M_re, massDiag, ddaeSplitEquiv, ddaeE, ddaeDriftMatrix, ddaeA1]
        · fin_cases l <;>
            simp [A, B, M_re, massDiag, ddaeSplitEquiv, ddaeE, ddaeDriftMatrix, ddaeA1]
      · rw [Matrix.sub_apply, hBC _ c, hB1 _, zero_mul, add_zero, hC01 c, hB0_one, hrhs_one c]
        rcases c with (cj | l)
        · rcases cj with j | j <;> simp [A, M_re, ddaeSplitEquiv, ddaeE, ddaeDriftMatrix, ddaeA1]
        · rcases (by fin_cases l <;> decide : l = 0 ∨ l = 1) with rfl | rfl
          · simp [A, M_re, ddaeSplitEquiv, ddaeE, ddaeDriftMatrix, ddaeA1]
          · simp [A, M_re, ddaeSplitEquiv, ddaeE, ddaeDriftMatrix, ddaeA1]; ring
  dsimp only [ζ] at hschur; rw [hschur, Matrix.det_mul, Matrix.det_diagonal]; congr 1
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fin.prod_univ_two]
  simp [massDiag, Complex.ofReal_mul, Complex.ofReal_prod]

/-- Schur-complement factorization of `ddaeCharQuasipoly` under `ddaeA0` into the mass product
times the `(2 d + 2) × (2 d + 2)` retarded state determinant. -/
theorem ddaeCharQuasipoly_eq_diff_det {d : ℕ}
    (P : MassSpringChain d) (R : DelayedResonator) (p : Fin d) (g τ : ℝ) (z : ℂ)
    (hmP : ∀ i : Fin d, P.mass i ≠ 0) (hmR : R.mass ≠ 0) :
    ddaeCharQuasipoly (ddaeE P R) (ddaeA0 P R p) (ddaeA1 g) τ z =
      (((∏ i : Fin d, P.mass i) * R.mass : ℝ) : ℂ) *
        (z • (1 : Matrix (DdaeDiffIdx d) (DdaeDiffIdx d) ℂ) -
          closedLoopDiffMatrix 1 P R p g (Complex.exp (-z * (τ : ℂ)))).det := by
  rw [ddaeA0_def]; exact ddaeCharQuasipoly_drift_eq_diff_det 1 P R p g τ z hmP hmR

/-- Schur-complement factorization of `ddaeCharQuasipoly` under `ddaeA0ActionReaction` into the
mass product times the `(2 d + 2) × (2 d + 2)` retarded state determinant. -/
theorem ddaeCharQuasipoly_actionReaction_eq_diff_det {d : ℕ}
    (P : MassSpringChain d) (R : DelayedResonator) (p : Fin d) (g τ : ℝ) (z : ℂ)
    (hmP : ∀ i : Fin d, P.mass i ≠ 0) (hmR : R.mass ≠ 0) :
    ddaeCharQuasipoly (ddaeE P R) (ddaeA0ActionReaction P R p) (ddaeA1 g) τ z =
      (((∏ i : Fin d, P.mass i) * R.mass : ℝ) : ℂ) *
        (z • (1 : Matrix (DdaeDiffIdx d) (DdaeDiffIdx d) ℂ) -
          closedLoopDiffMatrix (-1) P R p g (Complex.exp (-z * (τ : ℂ)))).det := by
  rw [ddaeA0ActionReaction_def]; exact ddaeCharQuasipoly_drift_eq_diff_det (-1) P R p g τ z hmP hmR

private lemma ddaeCharQuasipoly_drift_eq_delayCharQuasipoly {d : ℕ} (chainSign : ℝ)
    (P : MassSpringChain d) (R : DelayedResonator) (p : Fin d) (g τ : ℝ) (z : ℂ)
    (hmP : ∀ i : Fin d, P.mass i ≠ 0) (hmR : R.mass ≠ 0) :
    ddaeCharQuasipoly (ddaeE P R) (ddaeDriftMatrix chainSign 1 P R p) (ddaeA1 g) τ z =
      (((∏ i : Fin d, P.mass i) * R.mass : ℝ) : ℂ) *
        ODE.delayCharQuasipoly (closedLoopDiffMatrixA chainSign P R p)
          (closedLoopDiffMatrixB chainSign P R p g) τ z := by
  rw [ddaeCharQuasipoly_drift_eq_diff_det chainSign P R p g τ z hmP hmR]; congr 1
  have hmat : z • (1 : Matrix (DdaeDiffIdx d) (DdaeDiffIdx d) ℂ) -
      closedLoopDiffMatrix chainSign P R p g (Complex.exp (-z * (τ : ℂ))) =
      -ODE.delayCharMatrix (closedLoopDiffMatrixA chainSign P R p)
        (closedLoopDiffMatrixB chainSign P R p g) τ z := by
    rw [ODE.delayCharMatrix_def, Complex.coe_algebraMap, closedLoopDiffMatrix_def]; abel
  have hcard : Fintype.card (DdaeDiffIdx d) = 2 * (d + 1) := by
    simp only [DdaeDiffIdx, Fintype.card_sum, Fintype.card_fin]; omega
  have hpow : (-1 : ℂ) ^ Fintype.card (DdaeDiffIdx d) = 1 := by rw [hcard, pow_mul]; norm_num
  rw [ODE.delayCharQuasipoly_def, hmat, Matrix.det_neg, hpow, one_mul]

/-- Canonical bridge expressing `ddaeCharQuasipoly` under `ddaeA0` as the mass product times
`ODE.delayCharQuasipoly` of the `(2 d + 2) × (2 d + 2)` retarded state matrices. -/
theorem ddaeCharQuasipoly_eq_delayCharQuasipoly {d : ℕ}
    (P : MassSpringChain d) (R : DelayedResonator) (p : Fin d) (g τ : ℝ) (z : ℂ)
    (hmP : ∀ i : Fin d, P.mass i ≠ 0) (hmR : R.mass ≠ 0) :
    ddaeCharQuasipoly (ddaeE P R) (ddaeA0 P R p) (ddaeA1 g) τ z =
      (((∏ i : Fin d, P.mass i) * R.mass : ℝ) : ℂ) *
        ODE.delayCharQuasipoly (closedLoopDiffMatrixA 1 P R p)
          (closedLoopDiffMatrixB 1 P R p g) τ z := by
  rw [ddaeA0_def]; exact ddaeCharQuasipoly_drift_eq_delayCharQuasipoly 1 P R p g τ z hmP hmR

/-- Canonical bridge expressing `ddaeCharQuasipoly` under `ddaeA0ActionReaction` as the mass
product times `ODE.delayCharQuasipoly` of the `(2 d + 2) × (2 d + 2)` retarded state matrices. -/
theorem ddaeCharQuasipoly_actionReaction_eq_delayCharQuasipoly {d : ℕ}
    (P : MassSpringChain d) (R : DelayedResonator) (p : Fin d) (g τ : ℝ) (z : ℂ)
    (hmP : ∀ i : Fin d, P.mass i ≠ 0) (hmR : R.mass ≠ 0) :
    ddaeCharQuasipoly (ddaeE P R) (ddaeA0ActionReaction P R p) (ddaeA1 g) τ z =
      (((∏ i : Fin d, P.mass i) * R.mass : ℝ) : ℂ) *
        ODE.delayCharQuasipoly (closedLoopDiffMatrixA (-1) P R p)
          (closedLoopDiffMatrixB (-1) P R p g) τ z := by
  rw [ddaeA0ActionReaction_def]
  exact ddaeCharQuasipoly_drift_eq_delayCharQuasipoly (-1) P R p g τ z hmP hmR

private lemma bddAbove_re_roots_drift {d : ℕ} (chainSign : ℝ)
    (P : MassSpringChain d) (R : DelayedResonator) (p : Fin d) (g τ : ℝ)
    (hmP : ∀ i : Fin d, 0 < P.mass i) (hmR : 0 < R.mass) (hτ : 0 ≤ τ) :
    BddAbove (Complex.re '' {z : ℂ |
      ddaeCharQuasipoly (ddaeE P R) (ddaeDriftMatrix chainSign 1 P R p) (ddaeA1 g) τ z = 0}) := by
  let A := closedLoopDiffMatrixA chainSign P R p
  let B := closedLoopDiffMatrixB chainSign P R p g
  let Bnd : ℝ := ∑ r : DdaeDiffIdx d, ∑ c : DdaeDiffIdx d, (|A r c| + |B r c|)
  have hBnd_nonneg : 0 ≤ Bnd :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨Bnd, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  by_cases hzre : 0 ≤ z.re
  · have hmass_ne : (((∏ i : Fin d, P.mass i) * R.mass : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr
        (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hmP i).ne') hmR.ne')
    change ddaeCharQuasipoly (ddaeE P R) (ddaeDriftMatrix chainSign 1 P R p) (ddaeA1 g) τ z = 0
      at hz
    rw [ddaeCharQuasipoly_drift_eq_delayCharQuasipoly chainSign P R p g τ z
      (fun i ↦ (hmP i).ne') hmR.ne', mul_eq_zero] at hz
    exact (Complex.re_le_norm z).trans
      (ODE.norm_le_of_delayCharQuasipoly_eq_zero_of_re_nonneg hτ hzre (hz.resolve_left hmass_ne))
  · linarith

/-- Unconditional upper boundedness of the real parts of all characteristic roots of the retarded
closed-loop DDAE under `ddaeA0` for positive masses and nonnegative delay `τ ≥ 0`. -/
theorem bddAbove_re_roots_ddaeCharQuasipoly {d : ℕ}
    (P : MassSpringChain d) (R : DelayedResonator) (p : Fin d) (g τ : ℝ)
    (hmP : ∀ i : Fin d, 0 < P.mass i) (hmR : 0 < R.mass) (hτ : 0 ≤ τ) :
    BddAbove (Complex.re '' {z : ℂ |
      ddaeCharQuasipoly (ddaeE P R) (ddaeA0 P R p) (ddaeA1 g) τ z = 0}) := by
  rw [ddaeA0_def]; exact bddAbove_re_roots_drift 1 P R p g τ hmP hmR hτ

/-- Unconditional upper boundedness of the real parts of all characteristic roots of the retarded
closed-loop DDAE under `ddaeA0ActionReaction` for positive masses and nonnegative delay `τ ≥ 0`. -/
theorem bddAbove_re_roots_ddaeCharQuasipoly_actionReaction {d : ℕ}
    (P : MassSpringChain d) (R : DelayedResonator) (p : Fin d) (g τ : ℝ)
    (hmP : ∀ i : Fin d, 0 < P.mass i) (hmR : 0 < R.mass) (hτ : 0 ≤ τ) :
    BddAbove (Complex.re '' {z : ℂ |
      ddaeCharQuasipoly (ddaeE P R) (ddaeA0ActionReaction P R p) (ddaeA1 g) τ z = 0}) := by
  rw [ddaeA0ActionReaction_def]; exact bddAbove_re_roots_drift (-1) P R p g τ hmP hmR hτ

private lemma ddaeSpectralAbscissa_drift_le_iff {d : ℕ} (chainSign : ℝ)
    (P : MassSpringChain d) (R : DelayedResonator) (p : Fin d) (g τ ξα : ℝ)
    (hmP : ∀ i : Fin d, 0 < P.mass i) (hmR : 0 < R.mass) (hτ : 0 ≤ τ) (hξ : ξα < 0) :
    ddaeSpectralAbscissa (ddaeE P R) (ddaeDriftMatrix chainSign 1 P R p) (ddaeA1 g) τ ≤ ξα ↔
      (∃ z : ℂ,
        ddaeCharQuasipoly (ddaeE P R) (ddaeDriftMatrix chainSign 1 P R p) (ddaeA1 g) τ z = 0) ∧
        ∀ z : ℂ,
          ddaeCharQuasipoly (ddaeE P R) (ddaeDriftMatrix chainSign 1 P R p) (ddaeA1 g) τ z = 0 →
            z.re ≤ ξα := by
  let S := {z : ℂ |
    ddaeCharQuasipoly (ddaeE P R) (ddaeDriftMatrix chainSign 1 P R p) (ddaeA1 g) τ z = 0}
  change ddaeSpectralAbscissa _ _ _ _ ≤ ξα ↔ _; rw [ddaeSpectralAbscissa_def]
  change sSup (Complex.re '' S) ≤ ξα ↔ _
  have hbdd : BddAbove (Complex.re '' S) := bddAbove_re_roots_drift chainSign P R p g τ hmP hmR hτ
  constructor
  · intro hle
    have hne : S.Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Set.image_empty, Real.sSup_empty] at hle; linarith
    exact ⟨hne, fun z hz ↦ (le_csSup hbdd ⟨z, hz, rfl⟩).trans hle⟩
  · rintro ⟨⟨z₀, hz₀⟩, hall⟩
    exact csSup_le ⟨z₀.re, z₀, hz₀, rfl⟩ (by rintro _ ⟨z, hz, rfl⟩; exact hall z hz)

/-- Totalization-free equivalence for the spectral abscissa stability margin `α ≤ ξ_α < 0` under
`ddaeA0`: rules out an empty root set and bounds every characteristic root uniformly by `ξ_α`. -/
theorem ddaeSpectralAbscissa_le_iff {d : ℕ}
    (P : MassSpringChain d) (R : DelayedResonator) (p : Fin d) (g τ ξα : ℝ)
    (hmP : ∀ i : Fin d, 0 < P.mass i) (hmR : 0 < R.mass) (hτ : 0 ≤ τ) (hξ : ξα < 0) :
    ddaeSpectralAbscissa (ddaeE P R) (ddaeA0 P R p) (ddaeA1 g) τ ≤ ξα ↔
      (∃ z : ℂ, ddaeCharQuasipoly (ddaeE P R) (ddaeA0 P R p) (ddaeA1 g) τ z = 0) ∧
        ∀ z : ℂ, ddaeCharQuasipoly (ddaeE P R) (ddaeA0 P R p) (ddaeA1 g) τ z = 0 → z.re ≤ ξα := by
  rw [ddaeA0_def]; exact ddaeSpectralAbscissa_drift_le_iff 1 P R p g τ ξα hmP hmR hτ hξ

/-- Totalization-free equivalence for the spectral abscissa stability margin `α ≤ ξ_α < 0` under
`ddaeA0ActionReaction`. -/
theorem ddaeSpectralAbscissa_actionReaction_le_iff {d : ℕ}
    (P : MassSpringChain d) (R : DelayedResonator) (p : Fin d) (g τ ξα : ℝ)
    (hmP : ∀ i : Fin d, 0 < P.mass i) (hmR : 0 < R.mass) (hτ : 0 ≤ τ) (hξ : ξα < 0) :
    ddaeSpectralAbscissa (ddaeE P R) (ddaeA0ActionReaction P R p) (ddaeA1 g) τ ≤ ξα ↔
      (∃ z : ℂ,
        ddaeCharQuasipoly (ddaeE P R) (ddaeA0ActionReaction P R p) (ddaeA1 g) τ z = 0) ∧
        ∀ z : ℂ,
          ddaeCharQuasipoly (ddaeE P R) (ddaeA0ActionReaction P R p) (ddaeA1 g) τ z = 0 →
            z.re ≤ ξα := by
  rw [ddaeA0ActionReaction_def]
  exact ddaeSpectralAbscissa_drift_le_iff (-1) P R p g τ ξα hmP hmR hτ hξ

private lemma isUnit_ddaePencil_imag_of_drift_abscissa_le {d : ℕ} (chainSign : ℝ)
    (P : MassSpringChain d) (R : DelayedResonator) (p : Fin d) (g τ ξα ω : ℝ)
    (hmP : ∀ i : Fin d, 0 < P.mass i) (hmR : 0 < R.mass) (hτ : 0 ≤ τ) (hξ : ξα < 0)
    (hα : ddaeSpectralAbscissa (ddaeE P R) (ddaeDriftMatrix chainSign 1 P R p) (ddaeA1 g) τ ≤ ξα) :
    IsUnit (ddaePencil (ddaeE P R) (ddaeDriftMatrix chainSign 1 P R p) (ddaeA1 g) τ
      (Complex.I * (ω : ℂ))) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← ddaeCharQuasipoly_def]; intro hroot
  have hre := ((ddaeSpectralAbscissa_drift_le_iff chainSign P R p g τ ξα hmP hmR hτ hξ).mp hα).2
    (Complex.I * (ω : ℂ)) hroot
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul] at hre
  linarith

/-- Any strict spectral abscissa margin `α ≤ ξ_α < 0` guarantees nonsingularity of the closed-loop
DDAE pencil along the entire imaginary axis `i ω` (both for `ddaeA0` and
`ddaeA0ActionReaction`). -/
theorem isUnit_ddaePencil_imag_of_spectralAbscissa_le {d : ℕ}
    (P : MassSpringChain d) (R : DelayedResonator) (p : Fin d) (g τ ξα ω : ℝ)
    (hmP : ∀ i : Fin d, 0 < P.mass i) (hmR : 0 < R.mass) (hτ : 0 ≤ τ) (hξ : ξα < 0) :
    (ddaeSpectralAbscissa (ddaeE P R) (ddaeA0 P R p) (ddaeA1 g) τ ≤ ξα →
      IsUnit (ddaePencil (ddaeE P R) (ddaeA0 P R p) (ddaeA1 g) τ (Complex.I * (ω : ℂ)))) ∧
    (ddaeSpectralAbscissa (ddaeE P R) (ddaeA0ActionReaction P R p) (ddaeA1 g) τ ≤ ξα →
      IsUnit (ddaePencil (ddaeE P R) (ddaeA0ActionReaction P R p) (ddaeA1 g) τ
        (Complex.I * (ω : ℂ)))) :=
  ⟨fun h ↦ by
      rw [ddaeA0_def] at h ⊢
      exact isUnit_ddaePencil_imag_of_drift_abscissa_le 1 P R p g τ ξα ω hmP hmR hτ hξ h,
    fun h ↦ by
      rw [ddaeA0ActionReaction_def] at h ⊢
      exact isUnit_ddaePencil_imag_of_drift_abscissa_le (-1) P R p g τ ξα ω hmP hmR hτ hξ h⟩

/-! ### Closed-Loop Steady-State Phasor and Time-Domain Vibration Suppression -/

private lemma resonatingDSM_inv_coupling_eq_transfer {d : ℕ}
    (P : MassSpringChain d) {p s : Fin d} (hps : p < s) (ω : ℝ) :
    ((P.resonatingDSM s ω)⁻¹ *ᵥ P.resonatingCoupling s ω) ⟨p.val, hps⟩ =
      P.resonatingTransfer p s ω := by
  have hsymm : (P.resonatingDSM s ω)ᵀ = P.resonatingDSM s ω := by
    ext i j; simpa [Matrix.transpose_apply] using
      congr_fun (congr_fun (dynamicStiffness_isSymm P ω)
        ⟨i.val, lt_trans i.isLt s.isLt⟩) ⟨j.val, lt_trans j.isLt s.isLt⟩
  rw [MassSpringChain.resonatingTransfer_def]
  have hdot_tr : dotProduct (P.resonatingCoupling s ω)
      ((P.resonatingDSM s ω)⁻¹ *ᵥ resonatingInput ℂ p s) =
      dotProduct (((P.resonatingDSM s ω)⁻¹)ᵀ *ᵥ P.resonatingCoupling s ω)
        (resonatingInput ℂ p s) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdot_tr, Matrix.transpose_nonsing_inv, hsymm, dotProduct, Finset.sum_eq_single ⟨p.val, hps⟩]
  · simp [resonatingInput_apply]
  · intro j _ hj; simp [resonatingInput_apply, show j.val ≠ p.val from fun h ↦ hj (Fin.ext h)]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma closedLoop_stopped_drift {d : ℕ} (chainSign : ℝ)
    (P : MassSpringChain d) (R : DelayedResonator) {p s : Fin d} {ω g τ : ℝ} {fdVec : ℂ}
    (hsign : chainSign = 1 ∨ chainSign = -1)
    (hP : P.IsPhysicallyPositive) (hR : R.IsPhysicallyPositive) (hω : 0 < ω) (hps : p < s)
    (hDR : (g : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) =
      -((R.mass : ℂ) * (ω : ℂ) ^ 2) *
        (1 - (Complex.I * (ω : ℂ) * (R.damping : ℂ) + (R.stiffness : ℂ)) *
          ((chainSign : ℂ) * P.absorberAttachmentReceptance p s ω +
            1 / ((R.mass : ℂ) * (ω : ℂ) ^ 2))))
    {xExtVec : DdaeIdx d → ℂ}
    (hsol : ddaePencil (ddaeE P R) (ddaeDriftMatrix chainSign 1 P R p) (ddaeA1 g) τ
        (Complex.I * (ω : ℂ)) *ᵥ xExtVec = fdVec • (Complex.ofReal ∘ ddaeB d)) :
    let xVec : Fin d → ℂ := fun i ↦ xExtVec (Sum.inl (Sum.inl i))
    xVec s = 0 ∧ xExtVec (Sum.inr 2) = (chainSign : ℂ) * stoppedAbsorberForce P p s ω fdVec ∧
      xExtVec (Sum.inr 0) = -xExtVec (Sum.inr 2) / ((R.mass : ℂ) * (ω : ℂ) ^ 2) ∧
      xVec p = (chainSign : ℂ) * P.absorberAttachmentReceptance p s ω * xExtVec (Sum.inr 2) := by
  rcases (ddaePencil_mulVec_iff chainSign 1 P R p g τ _ xExtVec _).mp hsol with
    ⟨hrow_x, hrow_dx, hrow_xa, hrow_dxa, hrow_fa, hrow_u⟩
  let xVec : Fin d → ℂ := fun i ↦ xExtVec (Sum.inl (Sum.inl i))
  let dxVec : Fin d → ℂ := fun i ↦ xExtVec (Sum.inl (Sum.inr i))
  let xaVec : ℂ := xExtVec (Sum.inr 0)
  let dxaVec : ℂ := xExtVec (Sum.inr 1)
  let faVec : ℂ := xExtVec (Sum.inr 2)
  let uVec : ℂ := xExtVec (Sum.inr 3)
  have hdx : ∀ i, dxVec i = Complex.I * (ω : ℂ) * xVec i := fun i ↦ by
    have h := hrow_x i
    simp only [Pi.smul_apply, Function.comp_apply, ddaeB_def, assembleDdaeVec_inl_inl,
      Pi.zero_apply, Complex.ofReal_zero, smul_eq_mul, mul_zero] at h; linear_combination -h
  have hdxa : dxaVec = Complex.I * (ω : ℂ) * xaVec := by
    simp only [Pi.smul_apply, Function.comp_apply, ddaeB_def, assembleDdaeVec_xa,
      Complex.ofReal_zero, smul_eq_mul, mul_zero] at hrow_xa; linear_combination -hrow_xa
  have hcP := ((MassSpringChain.isPhysicallyPositive_iff P).mp hP).2.1
  rw [DelayedResonator.isPhysicallyPositive_iff] at hR
  have hmω_ne : (R.mass : ℂ) * (ω : ℂ) ^ 2 ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.1.ne')
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hω.ne'))
  have hfa_xa : -((R.mass : ℂ) * (ω : ℂ) ^ 2) * xaVec = faVec := by
    have h := hrow_dxa
    simp only [Pi.smul_apply, Function.comp_apply, ddaeB_def, assembleDdaeVec_dxa,
      Complex.ofReal_zero, Complex.ofReal_one, one_mul, smul_eq_mul, mul_zero] at h
    change Complex.I * (ω : ℂ) * (R.mass : ℂ) * dxaVec - faVec = 0 at h; rw [hdxa] at h
    linear_combination h - (R.mass : ℂ) * (ω : ℂ) ^ 2 * xaVec * Complex.I_sq
  have hxa_eq : xaVec = -faVec / ((R.mass : ℂ) * (ω : ℂ) ^ 2) := by
    rw [eq_div_iff hmω_ne]; linear_combination -hfa_xa
  have hu_eq : uVec = ((g : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ))) * xaVec := by
    have h := hrow_u
    simp only [Pi.smul_apply, Function.comp_apply, ddaeB_def, assembleDdaeVec_u,
      Complex.ofReal_zero, smul_eq_mul, mul_zero] at h
    change uVec - Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ)) * (g : ℂ) * xaVec = 0 at h
    rw [show -(Complex.I * (ω : ℂ)) * (τ : ℂ) = -Complex.I * (ω : ℂ) * (τ : ℂ) by ring] at h
    linear_combination h
  have hxp_rec : xVec p = (chainSign : ℂ) * P.absorberAttachmentReceptance p s ω * faVec := by
    have h := hrow_fa
    simp only [Pi.smul_apply, Function.comp_apply, ddaeB_def, assembleDdaeVec_fa,
      Complex.ofReal_zero, smul_eq_mul, mul_zero] at h
    change -((R.stiffness : ℂ) * xVec p) - (R.damping : ℂ) * dxVec p + (R.stiffness : ℂ) * xaVec +
      (R.damping : ℂ) * dxaVec + faVec - uVec = 0 at h
    rw [hdx p, hdxa, hu_eq, hDR] at h
    have hdiv_one := mul_one_div_cancel hmω_ne
    have hprod_zero : (Complex.I * (ω : ℂ) * (R.damping : ℂ) + (R.stiffness : ℂ)) *
        (xVec p - (chainSign : ℂ) * P.absorberAttachmentReceptance p s ω * faVec) = 0 := by
      linear_combination -h - (1 - (Complex.I * (ω : ℂ) * (R.damping : ℂ) + (R.stiffness : ℂ)) *
          (chainSign : ℂ) * P.absorberAttachmentReceptance p s ω) * hfa_xa -
        (Complex.I * (ω : ℂ) * (R.damping : ℂ) + (R.stiffness : ℂ)) * xaVec * hdiv_one
    have hck_ne : Complex.I * (ω : ℂ) * (R.damping : ℂ) + (R.stiffness : ℂ) ≠ 0 := fun h0 ↦ by
      have him := congr_arg Complex.im h0
      simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.zero_im] at him; nlinarith [hR.2.1, hω]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod_zero).resolve_left hck_ne)
  have hphasor : IsPhasorBalance P p ω fdVec ((chainSign : ℂ) * faVec) xVec := by
    rw [isPhasorBalance_iff]; ext i; have h := hrow_dx i
    simp only [Pi.smul_apply, Function.comp_apply, ddaeB_def, assembleDdaeVec_inl_inr,
      disturbanceInput_apply, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero,
      smul_eq_mul] at h
    change Complex.I * (ω : ℂ) * (P.mass i : ℂ) * dxVec i +
      (P.stiffnessMatrix.map Complex.ofReal *ᵥ xVec) i +
      (P.dampingMatrix.map Complex.ofReal *ᵥ dxVec) i -
      (chainSign : ℂ) * absorberInput ℂ p i * faVec = fdVec * (if i.val + 1 = d then 1 else 0) at h
    rw [hdx i, show dxVec = (Complex.I * (ω : ℂ)) • xVec from funext hdx, Matrix.mulVec_smul] at h
    rw [MassSpringChain.dynamicStiffness_def, Matrix.add_mulVec, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, disturbanceInput_apply] at h ⊢
    have hM_i : (P.massMatrix.map Complex.ofReal *ᵥ xVec) i = (P.mass i : ℂ) * xVec i := by
      rw [MassSpringChain.massMatrix_def, Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Matrix.diagonal, hj.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hM_i]; linear_combination h - (ω : ℂ) ^ 2 * (P.mass i : ℂ) * xVec i * Complex.I_sq
  have hres_block : P.resonatingDSM s ω *ᵥ resonatingSubvec s xVec +
      xVec s • P.resonatingCoupling s ω = ((chainSign : ℂ) * faVec) • resonatingInput ℂ p s := by
    have hsub := congr_arg (resonatingSubvec s) ((isPhasorBalance_iff P p ω _ _ xVec).mp hphasor)
    rw [resonatingSubvec_dynamicStiffness_mulVec] at hsub; rw [hsub]; ext i
    have hBd0 : disturbanceInput ℂ d ⟨i.val, lt_trans i.isLt s.isLt⟩ = 0 := by
      simp only [disturbanceInput_apply, ite_eq_right_iff]; intro h; have := s.isLt; omega
    simp only [resonatingSubvec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hBd0, mul_zero,
      zero_add, absorberInput_apply, resonatingInput_apply]
    by_cases hip : i.val = p.val <;> simp [Fin.ext_iff, hip]
  have hAR_det := (Matrix.isUnit_iff_isUnit_det _).mp
    (resonatingDSM_isUnit_of_pos_damping P s hω.ne' hcP)
  have hres_solved : resonatingSubvec s xVec +
      xVec s • ((P.resonatingDSM s ω)⁻¹ *ᵥ P.resonatingCoupling s ω) =
      ((chainSign : ℂ) * faVec) • ((P.resonatingDSM s ω)⁻¹ *ᵥ resonatingInput ℂ p s) := by
    have hmul := congr_arg ((P.resonatingDSM s ω)⁻¹ *ᵥ ·) hres_block
    rwa [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hAR_det, Matrix.one_mulVec] at hmul
  have hp_coord := congr_fun hres_solved ⟨p.val, hps⟩
  simp only [Pi.add_apply, Pi.smul_apply, resonatingSubvec_apply, smul_eq_mul] at hp_coord
  have hrec_coord : ((P.resonatingDSM s ω)⁻¹ *ᵥ resonatingInput ℂ p s) ⟨p.val, hps⟩ =
      P.absorberAttachmentReceptance p s ω := by
    rw [MassSpringChain.absorberAttachmentReceptance_def, resonatingExtendedBasis_dotProduct hps]
  rw [show (⟨p.val, lt_trans hps s.isLt⟩ : Fin d) = p from Fin.ext rfl, hrec_coord, hxp_rec,
    resonatingDSM_inv_coupling_eq_transfer] at hp_coord
  have hxs0 : xVec s = 0 :=
    (mul_eq_zero.mp (by linear_combination hp_coord :
      xVec s * P.resonatingTransfer p s ω = 0)).resolve_right
      (resonatingTransfer_ne_zero_of_pos_damping P hps hω.ne' hcP)
  have hfa_sign : (chainSign : ℂ) * faVec = stoppedAbsorberForce P p s ω fdVec :=
    ((total_absorber_force P hps hω.ne' hcP hphasor).1).mp hxs0
  have hsign_sq : (chainSign : ℂ) * (chainSign : ℂ) = 1 := by
    rcases hsign with rfl | rfl <;> norm_num
  exact ⟨hxs0, by rw [← hfa_sign]; linear_combination -faVec * hsign_sq, hxa_eq, hxp_rec⟩

/-- Steady-state closed-loop extended harmonic phasor `x̃⃗ = P(i ω)⁻¹ (f⃗_d ℬ)`. -/
noncomputable def closedLoopPhasor {d : ℕ}
    (E A0 A1 : Matrix (DdaeIdx d) (DdaeIdx d) ℝ) (τ ω : ℝ) (fdVec : ℂ) : DdaeIdx d → ℂ :=
  (ddaePencil E A0 A1 τ (Complex.I * (ω : ℂ)))⁻¹ *ᵥ (fdVec • (Complex.ofReal ∘ ddaeB d))

theorem closedLoopPhasor_def {d : ℕ}
    (E A0 A1 : Matrix (DdaeIdx d) (DdaeIdx d) ℝ) (τ ω : ℝ) (fdVec : ℂ) :
    closedLoopPhasor E A0 A1 τ ω fdVec =
      (ddaePencil E A0 A1 τ (Complex.I * (ω : ℂ)))⁻¹ *ᵥ
        (fdVec • (Complex.ofReal ∘ ddaeB d)) := by rfl

private lemma ddaePencil_mulVec_closedLoopPhasor {d : ℕ}
    {E A0 A1 : Matrix (DdaeIdx d) (DdaeIdx d) ℝ} {τ ω : ℝ} (fdVec : ℂ)
    (hunit : IsUnit (ddaePencil E A0 A1 τ (Complex.I * (ω : ℂ)))) :
    ddaePencil E A0 A1 τ (Complex.I * (ω : ℂ)) *ᵥ closedLoopPhasor E A0 A1 τ ω fdVec =
      fdVec • (Complex.ofReal ∘ ddaeB d) := by
  rw [closedLoopPhasor_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]

/-- Closed-loop steady-state full vibration suppression under `ddaeA0`: when `(g, τ)` satisfies the
delayed-resonator synthesis identity `g e^{-i ω τ} = drTransferQ P R p s ω` and the closed-loop
pencil is nonsingular at `i ω` (in particular whenever `ddaeSpectralAbscissa ... ≤ ξ_α < 0`), the
unique closed-loop harmonic solution stops the target mass (`x⃗_s = 0`), generates
`stoppedAbsorberForce P p s ω fdVec`, and determines `x⃗_a` and `x⃗_p`. -/
theorem closedLoop_stopped_of_drTransferQ {d : ℕ}
    (P : MassSpringChain d) (R : DelayedResonator) {p s : Fin d} {ω g τ : ℝ} {fdVec : ℂ}
    (hP : P.IsPhysicallyPositive) (hR : R.IsPhysicallyPositive) (hω : 0 < ω) (hps : p < s)
    (hDR : (g : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) = drTransferQ P R p s ω)
    (hunit : IsUnit (ddaePencil (ddaeE P R) (ddaeA0 P R p) (ddaeA1 g) τ (Complex.I * (ω : ℂ)))) :
    let xExtVec := closedLoopPhasor (ddaeE P R) (ddaeA0 P R p) (ddaeA1 g) τ ω fdVec
    xExtVec (Sum.inl (Sum.inl s)) = 0 ∧
      xExtVec (Sum.inr 2) = stoppedAbsorberForce P p s ω fdVec ∧
      xExtVec (Sum.inr 0) = -xExtVec (Sum.inr 2) / ((R.mass : ℂ) * (ω : ℂ) ^ 2) ∧
      xExtVec (Sum.inl (Sum.inl p)) =
        P.absorberAttachmentReceptance p s ω * xExtVec (Sum.inr 2) := by
  intro xExtVec
  have hsol : ddaePencil (ddaeE P R) (ddaeDriftMatrix 1 1 P R p) (ddaeA1 g) τ
      (Complex.I * (ω : ℂ)) *ᵥ xExtVec = fdVec • (Complex.ofReal ∘ ddaeB d) := by
    rw [← ddaeA0_def]; exact ddaePencil_mulVec_closedLoopPhasor fdVec hunit
  rw [drTransferQ_def] at hDR
  obtain ⟨hxs, hfa, hxa, hxp⟩ :=
    closedLoop_stopped_drift 1 P R (Or.inl rfl) hP hR hω hps (by simpa using hDR) hsol
  exact ⟨hxs, by simpa using hfa, hxa, by simpa using hxp⟩

/-- Closed-loop steady-state full vibration suppression under the Newtonian action-reaction DDAE
`ddaeA0ActionReaction` and synthesis target `drTransferQActionReaction`. -/
theorem closedLoop_stopped_of_drTransferQActionReaction {d : ℕ}
    (P : MassSpringChain d) (R : DelayedResonator) {p s : Fin d} {ω g τ : ℝ} {fdVec : ℂ}
    (hP : P.IsPhysicallyPositive) (hR : R.IsPhysicallyPositive) (hω : 0 < ω) (hps : p < s)
    (hDR : (g : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) =
      drTransferQActionReaction P R p s ω)
    (hunit : IsUnit (ddaePencil (ddaeE P R) (ddaeA0ActionReaction P R p) (ddaeA1 g) τ
      (Complex.I * (ω : ℂ)))) :
    let xExtVec := closedLoopPhasor (ddaeE P R) (ddaeA0ActionReaction P R p) (ddaeA1 g) τ ω fdVec
    xExtVec (Sum.inl (Sum.inl s)) = 0 ∧
      xExtVec (Sum.inr 2) = -stoppedAbsorberForce P p s ω fdVec ∧
      xExtVec (Sum.inr 0) = -xExtVec (Sum.inr 2) / ((R.mass : ℂ) * (ω : ℂ) ^ 2) ∧
      xExtVec (Sum.inl (Sum.inl p)) =
        -P.absorberAttachmentReceptance p s ω * xExtVec (Sum.inr 2) := by
  intro xExtVec
  have hsol : ddaePencil (ddaeE P R) (ddaeDriftMatrix (-1) 1 P R p) (ddaeA1 g) τ
      (Complex.I * (ω : ℂ)) *ᵥ xExtVec = fdVec • (Complex.ofReal ∘ ddaeB d) := by
    rw [← ddaeA0ActionReaction_def]; exact ddaePencil_mulVec_closedLoopPhasor fdVec hunit
  rw [drTransferQActionReaction_def] at hDR
  obtain ⟨hxs, hfa, hxa, hxp⟩ :=
    closedLoop_stopped_drift (-1) P R (Or.inr rfl) hP hR hω hps (by simpa using hDR) hsol
  exact ⟨hxs, by simpa using hfa, hxa, by simpa using hxp⟩

private lemma realMatrix_mulVec_harmonicSignal {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (w : ι → ℂ) (ω t : ℝ) (r : ι) :
    (M *ᵥ fun c ↦ harmonicSignal (w c) ω t) r =
      harmonicSignal ((M.map Complex.ofReal *ᵥ w) r) ω t := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, harmonicSignal_apply, Finset.sum_mul]
  have hterm : ∀ c : ι, M r c * (w c * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))).re =
      ((M r c : ℂ) * w c * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))).re := fun c ↦ by
    rw [← Complex.re_ofReal_mul]; congr 1; ring
  simp_rw [hterm, ← Complex.re_sum]

private lemma isDdaeTrajectory_harmonic_of_pencil_mulVec {d : ℕ}
    (P : MassSpringChain d) (R : DelayedResonator)
    (A0 : Matrix (DdaeIdx d) (DdaeIdx d) ℝ) (g τ ω fBar : ℝ) {xExtVec : DdaeIdx d → ℂ}
    (hsol : ddaePencil (ddaeE P R) A0 (ddaeA1 g) τ (Complex.I * (ω : ℂ)) *ᵥ xExtVec =
      (fBar : ℂ) • (Complex.ofReal ∘ ddaeB d)) :
    IsDdaeTrajectory P R A0 g τ (harmonicCosine fBar ω)
      (fun t i ↦ harmonicSignal (xExtVec (Sum.inl (Sum.inl i))) ω t)
      (fun t i ↦ harmonicSignal (xExtVec (Sum.inl (Sum.inr i))) ω t)
      (fun t ↦ harmonicSignal (xExtVec (Sum.inr 0)) ω t)
      (fun t ↦ harmonicSignal (xExtVec (Sum.inr 1)) ω t)
      (fun t ↦ harmonicSignal (xExtVec (Sum.inr 2)) ω t)
      (fun t ↦ harmonicSignal (xExtVec (Sum.inr 3)) ω t) := by
  rw [isDdaeTrajectory_def]
  refine ⟨fun _ ↦ differentiable_harmonicSignal _ ω, fun _ ↦ differentiable_harmonicSignal _ ω,
    differentiable_harmonicSignal _ ω, differentiable_harmonicSignal _ ω, fun t ↦ ?_⟩
  have hasm : ∀ s : ℝ, assembleDdaeVec
      (fun i ↦ harmonicSignal (xExtVec (Sum.inl (Sum.inl i))) ω s)
      (fun i ↦ harmonicSignal (xExtVec (Sum.inl (Sum.inr i))) ω s)
      (harmonicSignal (xExtVec (Sum.inr 0)) ω s) (harmonicSignal (xExtVec (Sum.inr 1)) ω s)
      (harmonicSignal (xExtVec (Sum.inr 2)) ω s) (harmonicSignal (xExtVec (Sum.inr 3)) ω s) =
      fun idx : DdaeIdx d ↦ harmonicSignal (xExtVec idx) ω s := by
    intro s; ext ((i | i) | k) <;> first | rfl | (fin_cases k <;> rfl)
  dsimp only; simp only [hasm]
  have hderiv : (fun idx : DdaeIdx d ↦ deriv (harmonicSignal (xExtVec idx) ω) t) =
      fun idx ↦ harmonicSignal (Complex.I * (ω : ℂ) * xExtVec idx) ω t :=
    funext fun idx ↦ by rw [deriv_harmonicSignal]
  have hshift : (fun idx : DdaeIdx d ↦ harmonicSignal (xExtVec idx) ω (t - τ)) =
      fun idx ↦
        harmonicSignal (Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ)) * xExtVec idx) ω t := by
    ext idx; simp only [harmonicSignal_apply]; congr 1
    rw [show Complex.I * (ω : ℂ) * ((t - τ : ℝ) : ℂ) =
        -(Complex.I * (ω : ℂ)) * (τ : ℂ) + Complex.I * (ω : ℂ) * (t : ℂ) by push_cast; ring,
      Complex.exp_add]; ring
  rw [hderiv, hshift]; ext r; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [realMatrix_mulVec_harmonicSignal, realMatrix_mulVec_harmonicSignal,
    realMatrix_mulVec_harmonicSignal, ← harmonicSignal_real_eq_harmonicCosine]
  have hb : harmonicSignal (fBar : ℂ) ω t * ddaeB d r =
      harmonicSignal ((fBar : ℂ) * (ddaeB d r : ℂ)) ω t := by
    rw [mul_comm, harmonicSignal_apply, harmonicSignal_apply, ← Complex.re_ofReal_mul]; congr 1
    ring
  rw [hb, harmonicSignal_apply, harmonicSignal_apply, harmonicSignal_apply, harmonicSignal_apply,
    ← Complex.add_re, ← Complex.add_re]; congr 1; rw [← add_mul, ← add_mul]; congr 1
  have hr := congr_fun hsol r
  rw [ddaePencil_def, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul] at hr
  simp only [Pi.sub_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul] at hr
  exact eq_of_sub_eq_zero (by linear_combination hr)

/-- End-to-end closed-loop delayed-resonator synthesis and complete steady-state vibration
suppression under `ddaeA0`: for any gain-delay pair `(g, τ)` in `IsInDrBranchSet` with realizable
delay `τ ≥ 0` and strict closed-loop spectral abscissa margin `α ≤ ξ_α < 0`, the closed-loop
harmonic trajectory satisfies the full DDAE system under cosine excitation `f̄_d cos(ω t)`,
identically stops the target mass (`x_s(t) = 0` for all `t`), and generates the required absorber
link force phasor `stoppedAbsorberForce P p s ω f̄_d`. -/
theorem proposition_dr_parameters_closedLoop {d : ℕ}
    (P : MassSpringChain d) (R : DelayedResonator) {p s : Fin d} {ω g τ ξα : ℝ} (fBar : ℝ)
    (hP : P.IsPhysicallyPositive) (hR : R.IsPhysicallyPositive) (hω : 0 < ω) (hps : p < s)
    (hBr : IsInDrBranchSet (drTransferQ P R p s ω) ω g τ) (hτ : 0 ≤ τ) (hξ : ξα < 0)
    (hα : ddaeSpectralAbscissa (ddaeE P R) (ddaeA0 P R p) (ddaeA1 g) τ ≤ ξα) :
    let xExtVec := closedLoopPhasor (ddaeE P R) (ddaeA0 P R p) (ddaeA1 g) τ ω (fBar : ℂ)
    let x : ℝ → Fin d → ℝ := fun t i ↦ harmonicSignal (xExtVec (Sum.inl (Sum.inl i))) ω t
    let dx : ℝ → Fin d → ℝ := fun t i ↦ harmonicSignal (xExtVec (Sum.inl (Sum.inr i))) ω t
    let xa : ℝ → ℝ := fun t ↦ harmonicSignal (xExtVec (Sum.inr 0)) ω t
    let dxa : ℝ → ℝ := fun t ↦ harmonicSignal (xExtVec (Sum.inr 1)) ω t
    let fa : ℝ → ℝ := fun t ↦ harmonicSignal (xExtVec (Sum.inr 2)) ω t
    let u : ℝ → ℝ := fun t ↦ harmonicSignal (xExtVec (Sum.inr 3)) ω t
    IsDdaeTrajectory P R (ddaeA0 P R p) g τ (harmonicCosine fBar ω) x dx xa dxa fa u ∧
      (∀ t : ℝ, x t s = 0) ∧ xExtVec (Sum.inr 2) = stoppedAbsorberForce P p s ω (fBar : ℂ) := by
  intro xExtVec x dx xa dxa fa u
  have hunit := (isUnit_ddaePencil_imag_of_spectralAbscissa_le P R p g τ ξα ω
    ((MassSpringChain.isPhysicallyPositive_iff P).mp hP).1
    ((DelayedResonator.isPhysicallyPositive_iff R).mp hR).1 hτ hξ).1 hα
  obtain ⟨hxs0, hfa, _, _⟩ := closedLoop_stopped_of_drTransferQ P R hP hR hω hps
    (dr_branch_imp_characteristic_eq _ hω.ne' hBr) hunit
  refine ⟨isDdaeTrajectory_harmonic_of_pencil_mulVec P R (ddaeA0 P R p) g τ ω fBar
    (ddaePencil_mulVec_closedLoopPhasor (fBar : ℂ) hunit), fun t ↦ ?_, hfa⟩
  dsimp only [x, xExtVec]; rw [hxs0]; simp [harmonicSignal_apply]

/-- End-to-end closed-loop delayed-resonator synthesis and complete steady-state vibration
suppression under the Newtonian action-reaction DDAE `ddaeA0ActionReaction` and synthesis target
`drTransferQActionReaction`. -/
theorem proposition_dr_parameters_actionReaction_closedLoop {d : ℕ}
    (P : MassSpringChain d) (R : DelayedResonator) {p s : Fin d} {ω g τ ξα : ℝ} (fBar : ℝ)
    (hP : P.IsPhysicallyPositive) (hR : R.IsPhysicallyPositive) (hω : 0 < ω) (hps : p < s)
    (hBr : IsInDrBranchSet (drTransferQActionReaction P R p s ω) ω g τ) (hτ : 0 ≤ τ) (hξ : ξα < 0)
    (hα : ddaeSpectralAbscissa (ddaeE P R) (ddaeA0ActionReaction P R p) (ddaeA1 g) τ ≤ ξα) :
    let xExtVec :=
      closedLoopPhasor (ddaeE P R) (ddaeA0ActionReaction P R p) (ddaeA1 g) τ ω (fBar : ℂ)
    let x : ℝ → Fin d → ℝ := fun t i ↦ harmonicSignal (xExtVec (Sum.inl (Sum.inl i))) ω t
    let dx : ℝ → Fin d → ℝ := fun t i ↦ harmonicSignal (xExtVec (Sum.inl (Sum.inr i))) ω t
    let xa : ℝ → ℝ := fun t ↦ harmonicSignal (xExtVec (Sum.inr 0)) ω t
    let dxa : ℝ → ℝ := fun t ↦ harmonicSignal (xExtVec (Sum.inr 1)) ω t
    let fa : ℝ → ℝ := fun t ↦ harmonicSignal (xExtVec (Sum.inr 2)) ω t
    let u : ℝ → ℝ := fun t ↦ harmonicSignal (xExtVec (Sum.inr 3)) ω t
    IsDdaeTrajectory P R (ddaeA0ActionReaction P R p) g τ (harmonicCosine fBar ω)
        x dx xa dxa fa u ∧
      (∀ t : ℝ, x t s = 0) ∧ xExtVec (Sum.inr 2) = -stoppedAbsorberForce P p s ω (fBar : ℂ) := by
  intro xExtVec x dx xa dxa fa u
  have hunit := (isUnit_ddaePencil_imag_of_spectralAbscissa_le P R p g τ ξα ω
    ((MassSpringChain.isPhysicallyPositive_iff P).mp hP).1
    ((DelayedResonator.isPhysicallyPositive_iff R).mp hR).1 hτ hξ).2 hα
  obtain ⟨hxs0, hfa, _, _⟩ := closedLoop_stopped_of_drTransferQActionReaction P R hP hR hω hps
    (dr_branch_imp_characteristic_eq _ hω.ne' hBr) hunit
  refine ⟨isDdaeTrajectory_harmonic_of_pencil_mulVec P R (ddaeA0ActionReaction P R p) g τ ω fBar
    (ddaePencil_mulVec_closedLoopPhasor (fBar : ℂ) hunit), fun t ↦ ?_, hfa⟩
  dsimp only [x, xExtVec]; rw [hxs0]; simp [harmonicSignal_apply]

end Papers.arxiv_2505_23608
