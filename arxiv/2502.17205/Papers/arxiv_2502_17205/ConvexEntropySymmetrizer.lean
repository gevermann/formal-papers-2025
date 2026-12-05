module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, Christian Rohde, "A
   hyperbolic model for two-layer thin film flow with a perfectly soluble anti-surfactant",
   arXiv:2502.17205, https://arxiv.org/abs/2502.17205, DOI: https://doi.org/10.1137/25m1736992.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2502_17205.HyperbolicSystem
public import Papers.arxiv_2502_17205.ConvexEntropyDefs
public import Papers.arxiv_2502_17205.ConvexEntropySymm
public import Papers.arxiv_2502_17205.ConvexEntropyPosDef
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Friedrichs Symmetrizers and Smoothness on $\mathcal{U}$

Section 4.3 (`arXiv:2502.17205v2`, `main.tex:1146–1147`): Friedrichs symmetrizers
$(A_0, A_1) = (H_{\bar E}, H_{\bar E}\mathbf{DF})$, symmetry, positive definiteness, equivalence
of the symmetrized PDE, and entrywise $C^\infty$ smoothness on $\mathcal{U}$.

## Main definitions

* `symmetrizerA0`, `symmetrizerA1`: Friedrichs symmetrizers $A_0(\mathbf{U})$ and
  $A_1(\mathbf{U})$.

## Main results

* `symmetrizerA0_isSymm`, `symmetrizerA1_isSymm`, `symmetrizerA0_posDef`: symmetry and positive
  definiteness on $\mathcal{U}$.
* `symmetrized_pde_iff`: equivalence between quasilinear and symmetrized PDEs on $\mathcal{U}$.
* `contDiffOn_symmetrizerA0`, `contDiffOn_symmetrizerA1`: entrywise $C^\infty$ smoothness on
  $\mathcal{U}$.

## References

* Rahul Barthwal and Christian Rohde, *A hyperbolic model for two-layer thin film flow with a
  perfectly soluble anti-surfactant*, `arXiv:2502.17205v2`, DOI `10.1137/25m1736992`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_17205

open Matrix

/-- Friedrichs zeroth-order symmetrizer $A_0(\mathbf{U}) = H_{\bar E}(\mathbf{U})$. -/
@[expose] def symmetrizerA0 (U : State) : Matrix (Fin 4) (Fin 4) ℝ := convexEntropyHessian U

/-- Friedrichs first-order symmetrizer
$A_1(\mathbf{U}) = H_{\bar E}(\mathbf{U})\mathbf{DF}(\mathbf{U})$. -/
@[expose] def symmetrizerA1 (U : State) : Matrix (Fin 4) (Fin 4) ℝ :=
  convexEntropyHessian U * fluxJacobian U

theorem symmetrizerA0_isSymm (U : State) : (symmetrizerA0 U).IsSymm :=
  convexEntropyHessian_isSymm U

theorem symmetrizerA1_isSymm {U : State} (hU : InStateSpace U) : (symmetrizerA1 U).IsSymm :=
  convexEntropyHessian_mul_fluxJacobian_isSymm hU

theorem symmetrizerA0_posDef {U : State} (hU : InStateSpace U) : (symmetrizerA0 U).PosDef :=
  convexEntropyHessian_posDef hU

/-- Equivalence on $\mathcal{U}$ between $\mathbf{U}_t + \mathbf{DF}(\mathbf{U})\mathbf{U}_x = 0$
and $A_0(\mathbf{U})\mathbf{U}_t + A_1(\mathbf{U})\mathbf{U}_x = 0$. -/
theorem symmetrized_pde_iff {U : State} (hU : InStateSpace U) (Ut Ux : State) :
    Ut + fluxJacobian U *ᵥ Ux = 0 ↔ symmetrizerA0 U *ᵥ Ut + symmetrizerA1 U *ᵥ Ux = 0 := by
  rcases (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (symmetrizerA0_posDef hU).det_pos.ne') with ⟨uA, huA⟩
  have hmul : symmetrizerA0 U *ᵥ (Ut + fluxJacobian U *ᵥ Ux) =
      symmetrizerA0 U *ᵥ Ut + symmetrizerA1 U *ᵥ Ux := by
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec]; rfl
  exact ⟨fun h ↦ by rw [← hmul, h, Matrix.mulVec_zero], fun h ↦ by
    rw [← hmul] at h; simpa [Matrix.mulVec_mulVec, ← huA] using
      congrArg (fun v : State ↦ (↑uA⁻¹ : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ v) h⟩

private lemma contDiffOn_symmetrizerA0_row0 (j : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun U : State ↦ symmetrizerA0 U 0 j) {U : State | InStateSpace U} := by
  intro U hU; rcases (inStateSpace_iff _).mp hU with ⟨hf, hb, hg, hq, _⟩
  fin_cases j <;> simp only [symmetrizerA0, convexEntropyHessian_apply] <;>
    fun_prop (disch := positivity)

private lemma contDiffOn_symmetrizerA0_row1 (j : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun U : State ↦ symmetrizerA0 U 1 j) {U : State | InStateSpace U} := by
  intro U hU; rcases (inStateSpace_iff _).mp hU with ⟨hf, hb, hg, hq, _⟩
  fin_cases j <;> simp only [symmetrizerA0, convexEntropyHessian_apply] <;>
    fun_prop (disch := positivity)

private lemma contDiffOn_symmetrizerA0_row2 (j : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun U : State ↦ symmetrizerA0 U 2 j) {U : State | InStateSpace U} := by
  intro U hU; rcases (inStateSpace_iff _).mp hU with ⟨hf, hb, hg, hq, _⟩
  fin_cases j <;> simp only [symmetrizerA0, convexEntropyHessian_apply] <;>
    fun_prop (disch := positivity)

private lemma contDiffOn_symmetrizerA0_row3 (j : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun U : State ↦ symmetrizerA0 U 3 j) {U : State | InStateSpace U} := by
  intro U hU; rcases (inStateSpace_iff _).mp hU with ⟨hf, hb, hg, hq, _⟩
  fin_cases j <;> simp only [symmetrizerA0, convexEntropyHessian_apply] <;>
    fun_prop (disch := positivity)

/-- Entrywise $C^\infty$ smoothness of $A_0(\mathbf{U})$ on $\mathcal{U}$. -/
theorem contDiffOn_symmetrizerA0 (i j : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun U : State ↦ symmetrizerA0 U i j) {U : State | InStateSpace U} := by
  fin_cases i
  · exact contDiffOn_symmetrizerA0_row0 j
  · exact contDiffOn_symmetrizerA0_row1 j
  · exact contDiffOn_symmetrizerA0_row2 j
  · exact contDiffOn_symmetrizerA0_row3 j

/-- Entrywise $C^\infty$ smoothness of $A_1(\mathbf{U})$ on $\mathcal{U}$. -/
theorem contDiffOn_symmetrizerA1 (i j : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun U : State ↦ symmetrizerA1 U i j) {U : State | InStateSpace U} := by
  have hF : ∀ k : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun U : State ↦ fluxJacobian U k j)
      {U : State | InStateSpace U} := fun k _ _ ↦ by
    fin_cases k <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      fluxJacobian_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue] <;> fun_prop
  simp only [symmetrizerA1, Matrix.mul_apply]
  exact ContDiffOn.sum fun k _ ↦ (contDiffOn_symmetrizerA0 i k).mul (hF k)

end Papers.arxiv_2502_17205
