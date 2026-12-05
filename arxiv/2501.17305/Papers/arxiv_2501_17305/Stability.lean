module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Páez Chávez, Aytül Gökçe, Thomas
   Götz, Burcu Gürbüz, "An SIRS-model considering waning efficiency and periodic
   re-vaccination", arXiv:2501.17305 (v1), https://arxiv.org/abs/2501.17305. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Compartmental
public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Analysis.ODE.SpectralInstability
public import Papers.arxiv_2501_17305.Defs
public import Papers.arxiv_2501_17305.DiscreteODE
public import Papers.arxiv_2501_17305.EndemicQuadratic
public import Papers.arxiv_2501_17305.Jacobian

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap

/-!
# Mass-Eliminated Reduced SIRSV System, Hurwitz Criterion, and Nonlinear DFE Stability

This module constructs the `(P + 2)`-dimensional mass-eliminated SIRSV ODE system obtained by
substituting `R = N - S - I - ∑ k, V_k`, establishes `X * J_red.charpoly = J.charpoly` and the
Hurwitz equivalence `J_red.IsHurwitzStable ↔ basicReproNumPosVacc < 1`, and proves nonlinear local
exponential stability (on the constant-mass hyperplane) for `R_{0,ν>0} < 1` and nonlinear Lyapunov
instability for `1 < R_{0,ν>0}` under standard Lean axioms.

## Main declarations

* `sirsvLift`, `sirsvProj`, `sirsvReducedDFE`, `sirsvReducedVectorField`: mass-eliminating lift
  and projection, reduced DFE, and reduced `(P + 2)`-dimensional SIRSV vector field.
* `sum_dfePosVacc`, `sirsvLift_sirsvReducedDFE`, `sirsvReducedVectorField_dfe`,
  `contDiff_sirsvReducedVectorField`, `contDiff_one_sirsvReducedVectorField`,
  `sum_eq_const_of_sirsvSol`, `sirsvProj_sol_of_sirsvSol`: equilibrium vanishing, smoothness,
  and trajectory correspondence between the full and reduced ODEs.
* `sirsvReducedJacobian`, `hasFDerivAt_sirsvReducedVectorField_dfe`,
  `X_mul_charpoly_sirsvReducedJacobian`, `charpoly_sirsvReducedJacobian`,
  `isHurwitzStable_sirsvReducedJacobian_iff`: reduced Jacobian, characteristic polynomial, and
  Hurwitz criterion.
* `reduced_dfe_localExpDecay`, `dfePosVacc_localExpDecay_on_massHyperplane`,
  `reduced_dfe_not_isLyapunovStable_of_basicReproNum_gt_one`,
  `dfePosVacc_not_isLyapunovStable_of_basicReproNum_gt_one`: nonlinear local exponential stability
  and Lyapunov instability of the positive-vaccination DFE.
* `fig2_beta_01_hurwitz_witness`, `fig2_beta_023_instability_witness`,
  `fig2c_beta_016_bistable_witness`: concrete Figure 2(a)/(c) witnesses at `β = 0.1`
  (`R_{0,ν>0} < 1`), `β = 0.23` (`1 < R_{0,ν>0}`), and `β = 0.16` (bistability at point `P1`).

## Source correspondence

Formalizes Section 3 (`sirbg.tex`, lines 288–327) and Section 4.1 (`sirbg.tex`, lines 387–388,
401–406, 428–430, 451–463) of `sirbg.tex` (`arXiv:2501.17305v1`):
* Lines 387–388: `sirsvLift`, `sirsvProj`, `sirsvReducedVectorField`, `sum_eq_const_of_sirsvSol`,
  `sirsvProj_sol_of_sirsvSol`.
* Line 326: `sirsvReducedJacobian`, `X_mul_charpoly_sirsvReducedJacobian`,
  `charpoly_sirsvReducedJacobian`, `isHurwitzStable_sirsvReducedJacobian_iff`,
  `reduced_dfe_localExpDecay`, `dfePosVacc_localExpDecay_on_massHyperplane`,
  `reduced_dfe_not_isLyapunovStable_of_basicReproNum_gt_one`,
  `dfePosVacc_not_isLyapunovStable_of_basicReproNum_gt_one`.
* Lines 333–345, 401–406, 428–430, 451–463: `fig2_beta_01_hurwitz_witness`,
  `fig2_beta_023_instability_witness`, `fig2c_beta_016_bistable_witness`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Polynomial Topology

namespace Papers.arxiv_2501_17305

/-! ## 1. Mass-Eliminated `(P + 2)`-Dimensional Reduced SIRSV System -/

section ReducedSystem

private lemma sum_univ_reduced {P : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin 2 ⊕ Fin P → M) :
    (∑ j : Fin 2 ⊕ Fin P, f j) =
      f (Sum.inl 0) + f (Sum.inl 1) + ∑ k : Fin P, f (Sum.inr k) := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_two]

/-- Lift a reduced state `(S, I, V₀, …, V_{P-1})` to the constant-mass hyperplane
`∑ j, Z j = N` by inserting `R = N - S - I - ∑ k, V_k`. -/
def sirsvLift (P : ℕ) (N : ℝ) (u : EuclideanSpace ℝ (Fin 2 ⊕ Fin P)) :
    EuclideanSpace ℝ (Fin 3 ⊕ Fin P) :=
  mkSIRSVState (u (Sum.inl 0)) (u (Sum.inl 1))
    (N - u (Sum.inl 0) - u (Sum.inl 1) - ∑ k : Fin P, u (Sum.inr k))
    (fun k ↦ u (Sum.inr k))

/-- Defining equality for `sirsvLift`. -/
theorem sirsvLift_def (P : ℕ) (N : ℝ) (u : EuclideanSpace ℝ (Fin 2 ⊕ Fin P)) :
    sirsvLift P N u =
      mkSIRSVState (u (Sum.inl 0)) (u (Sum.inl 1))
        (N - u (Sum.inl 0) - u (Sum.inl 1) - ∑ k : Fin P, u (Sum.inr k))
        (fun k ↦ u (Sum.inr k)) := by rfl

@[simp] theorem sirsvLift_apply_inl_zero (P : ℕ) (N : ℝ)
    (u : EuclideanSpace ℝ (Fin 2 ⊕ Fin P)) : sirsvLift P N u (Sum.inl 0) = u (Sum.inl 0) := by
  rw [sirsvLift_def, mkSIRSVState_apply_inl_zero]
@[simp] theorem sirsvLift_apply_inl_one (P : ℕ) (N : ℝ)
    (u : EuclideanSpace ℝ (Fin 2 ⊕ Fin P)) : sirsvLift P N u (Sum.inl 1) = u (Sum.inl 1) := by
  rw [sirsvLift_def, mkSIRSVState_apply_inl_one]
@[simp] theorem sirsvLift_apply_inl_two (P : ℕ) (N : ℝ) (u : EuclideanSpace ℝ (Fin 2 ⊕ Fin P)) :
    sirsvLift P N u (Sum.inl 2) =
      N - u (Sum.inl 0) - u (Sum.inl 1) - ∑ k : Fin P, u (Sum.inr k) := by
  rw [sirsvLift_def, mkSIRSVState_apply_inl_two]
@[simp] theorem sirsvLift_apply_inr (P : ℕ) (N : ℝ) (u : EuclideanSpace ℝ (Fin 2 ⊕ Fin P))
    (k : Fin P) : sirsvLift P N u (Sum.inr k) = u (Sum.inr k) := by
  rw [sirsvLift_def, mkSIRSVState_apply_inr]

@[simp] theorem compS_sirsvLift (P : ℕ) (N : ℝ) (u : EuclideanSpace ℝ (Fin 2 ⊕ Fin P)) :
    compS (sirsvLift P N u) = u (Sum.inl 0) := by rw [sirsvLift_def, compS_mkSIRSVState]
@[simp] theorem compI_sirsvLift (P : ℕ) (N : ℝ) (u : EuclideanSpace ℝ (Fin 2 ⊕ Fin P)) :
    compI (sirsvLift P N u) = u (Sum.inl 1) := by rw [sirsvLift_def, compI_mkSIRSVState]
@[simp] theorem compR_sirsvLift (P : ℕ) (N : ℝ) (u : EuclideanSpace ℝ (Fin 2 ⊕ Fin P)) :
    compR (sirsvLift P N u) =
      N - u (Sum.inl 0) - u (Sum.inl 1) - ∑ k : Fin P, u (Sum.inr k) := by
  rw [sirsvLift_def, compR_mkSIRSVState]
@[simp] theorem compV_sirsvLift (P : ℕ) (N : ℝ) (u : EuclideanSpace ℝ (Fin 2 ⊕ Fin P))
    (k : Fin P) : compV (sirsvLift P N u) k = u (Sum.inr k) := by
  rw [sirsvLift_def, compV_mkSIRSVState]

/-- Project a full SIRSV state `(S, I, R, V)` onto the `(P + 2)`-dimensional reduced coordinates
`(S, I, V)` by forgetting `R`. -/
def sirsvProj (P : ℕ) (Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)) :
    EuclideanSpace ℝ (Fin 2 ⊕ Fin P) :=
  WithLp.toLp 2 (Sum.elim ![compS Z, compI Z] (compV Z))

/-- Defining equality for `sirsvProj`. -/
theorem sirsvProj_def (P : ℕ) (Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)) :
    sirsvProj P Z = WithLp.toLp 2 (Sum.elim ![compS Z, compI Z] (compV Z)) := by rfl

@[simp] theorem sirsvProj_apply_inl_zero (P : ℕ) (Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)) :
    sirsvProj P Z (Sum.inl 0) = compS Z := by rfl
@[simp] theorem sirsvProj_apply_inl_one (P : ℕ) (Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)) :
    sirsvProj P Z (Sum.inl 1) = compI Z := by rfl
@[simp] theorem sirsvProj_apply_inr (P : ℕ) (Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)) (k : Fin P) :
    sirsvProj P Z (Sum.inr k) = compV Z k := by rfl

/-- Every lifted state has total population mass `N`. -/
theorem sum_sirsvLift (P : ℕ) (N : ℝ) (u : EuclideanSpace ℝ (Fin 2 ⊕ Fin P)) :
    (∑ j : Fin 3 ⊕ Fin P, sirsvLift P N u j) = N := by
  rw [sum_univ_sirsv]
  simp only [sirsvLift_apply_inl_zero, sirsvLift_apply_inl_one, sirsvLift_apply_inl_two,
    sirsvLift_apply_inr]; ring

/-- `sirsvProj P` is a left inverse to `sirsvLift P N`. -/
@[simp] theorem sirsvProj_sirsvLift (P : ℕ) (N : ℝ) (u : EuclideanSpace ℝ (Fin 2 ⊕ Fin P)) :
    sirsvProj P (sirsvLift P N u) = u := by
  ext j; rcases j with i | k
  · rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;> simp
  · simp

/-- On the constant-mass hyperplane `∑ j, Z j = N`, `sirsvLift P N` inverts `sirsvProj P`. -/
theorem sirsvLift_sirsvProj_of_sum_eq {P : ℕ} {N : ℝ}
    {Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)} (hsum : (∑ j : Fin 3 ⊕ Fin P, Z j) = N) :
    sirsvLift P N (sirsvProj P Z) = Z := by
  ext j; rcases j with i | k
  · rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simp [compS_def]
    · simp [compI_def]
    · rw [sum_univ_sirsv] at hsum
      simp only [sirsvLift_apply_inl_two, sirsvProj_apply_inl_zero, sirsvProj_apply_inl_one,
        sirsvProj_apply_inr, compS_def, compI_def, compV_def]; linarith
  · simp [compV_def]

/-- Positive-vaccination disease-free equilibrium in the reduced `(S, I, V)` coordinates. -/
noncomputable def sirsvReducedDFE (P : ℕ) (N : ℝ) : EuclideanSpace ℝ (Fin 2 ⊕ Fin P) :=
  sirsvProj P (dfePosVacc P N)

/-- Defining equality for `sirsvReducedDFE`. -/
theorem sirsvReducedDFE_def (P : ℕ) (N : ℝ) :
    sirsvReducedDFE P N = sirsvProj P (dfePosVacc P N) := by rfl

@[simp] theorem sirsvReducedDFE_apply_inl_zero (P : ℕ) (N : ℝ) :
    sirsvReducedDFE P N (Sum.inl 0) = 0 := by
  rw [sirsvReducedDFE_def, sirsvProj_apply_inl_zero, compS_dfePosVacc]
@[simp] theorem sirsvReducedDFE_apply_inl_one (P : ℕ) (N : ℝ) :
    sirsvReducedDFE P N (Sum.inl 1) = 0 := by
  rw [sirsvReducedDFE_def, sirsvProj_apply_inl_one, compI_dfePosVacc]
@[simp] theorem sirsvReducedDFE_apply_inr (P : ℕ) (N : ℝ) (k : Fin P) :
    sirsvReducedDFE P N (Sum.inr k) = N / P := by
  rw [sirsvReducedDFE_def, sirsvProj_apply_inr, compV_dfePosVacc]

/-- The positive-vaccination DFE `dfePosVacc P N` has total population mass `N` for `P ≥ 1`. -/
theorem sum_dfePosVacc (P : ℕ) [NeZero P] (N : ℝ) :
    (∑ j : Fin 3 ⊕ Fin P, dfePosVacc P N j) = N := by
  have hP : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne P)
  rw [dfePosVacc_def, sum_mkSIRSVState, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hP]; ring

/-- Lifting the reduced DFE recovers `dfePosVacc P N`. -/
theorem sirsvLift_sirsvReducedDFE (P : ℕ) [NeZero P] (N : ℝ) :
    sirsvLift P N (sirsvReducedDFE P N) = dfePosVacc P N :=
  sirsvLift_sirsvProj_of_sum_eq (sum_dfePosVacc P N)

/-- Reduced `(P + 2)`-dimensional SIRSV vector field obtained by eliminating `R` via total
population conservation `R = N - S - I - ∑ k, V_k`. -/
noncomputable def sirsvReducedVectorField (P : ℕ) [NeZero P] (α β γ ν N : ℝ) (ω : Fin P → ℝ)
    (u : EuclideanSpace ℝ (Fin 2 ⊕ Fin P)) : EuclideanSpace ℝ (Fin 2 ⊕ Fin P) :=
  sirsvProj P (sirsvVectorField P α β γ ν N ω (sirsvLift P N u))

/-- Defining equality for `sirsvReducedVectorField`. -/
theorem sirsvReducedVectorField_def (P : ℕ) [NeZero P] (α β γ ν N : ℝ) (ω : Fin P → ℝ)
    (u : EuclideanSpace ℝ (Fin 2 ⊕ Fin P)) :
    sirsvReducedVectorField P α β γ ν N ω u =
      sirsvProj P (sirsvVectorField P α β γ ν N ω (sirsvLift P N u)) := by rfl

private noncomputable def sirsvProjCLM (P : ℕ) :
    EuclideanSpace ℝ (Fin 3 ⊕ Fin P) →L[ℝ] EuclideanSpace ℝ (Fin 2 ⊕ Fin P) :=
  LinearMap.toContinuousLinearMap
    { toFun := sirsvProj P
      map_add' := fun _ _ ↦ by
        ext j; rcases j with i | k
        · rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
            simp [compS_def, compI_def]
        · simp [compV_def]
      map_smul' := fun _ _ ↦ by
        ext j; rcases j with i | k
        · rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
            simp [compS_def, compI_def]
        · simp [compV_def] }

/-- `sirsvReducedDFE P N` is an equilibrium of `sirsvReducedVectorField`. -/
theorem sirsvReducedVectorField_dfe (P : ℕ) [NeZero P] (α β γ ν N : ℝ) (ω : Fin P → ℝ) :
    sirsvReducedVectorField P α β γ ν N ω (sirsvReducedDFE P N) = 0 := by
  rw [sirsvReducedVectorField_def, sirsvLift_sirsvReducedDFE, sirsvVectorField_dfePosVacc]
  exact map_zero (sirsvProjCLM P)

private noncomputable def sirsvLiftLinCLM (P : ℕ) :
    EuclideanSpace ℝ (Fin 2 ⊕ Fin P) →L[ℝ] EuclideanSpace ℝ (Fin 3 ⊕ Fin P) :=
  LinearMap.toContinuousLinearMap
    { toFun := sirsvLift P 0
      map_add' := fun _ _ ↦ by
        ext j; rcases j with i | k
        · rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
            simp [Finset.sum_add_distrib]; ring
        · simp
      map_smul' := fun _ _ ↦ by
        ext j; rcases j with i | k
        · rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
            simp [← Finset.mul_sum]; ring
        · simp }

private lemma sirsvLift_eq_add_lin (P : ℕ) (N : ℝ) (u : EuclideanSpace ℝ (Fin 2 ⊕ Fin P)) :
    sirsvLift P N u = sirsvLift P N 0 + sirsvLiftLinCLM P u := by
  ext j; rcases j with i | k
  · rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      simp [sirsvLiftLinCLM]; ring
  · simp [sirsvLiftLinCLM]

private lemma sirsvLift_sub (P : ℕ) (N : ℝ) (u v : EuclideanSpace ℝ (Fin 2 ⊕ Fin P)) :
    sirsvLift P N u - sirsvLift P N v = sirsvLiftLinCLM P (u - v) := by
  rw [sirsvLift_eq_add_lin P N u, sirsvLift_eq_add_lin P N v, add_sub_add_left_eq_sub, map_sub]

private lemma norm_sirsvProj_le (P : ℕ) (Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)) :
    ‖sirsvProj P Z‖ ≤ ‖Z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, sum_univ_reduced, sum_univ_sirsv]
  simp only [sirsvProj_apply_inl_zero, sirsvProj_apply_inl_one, sirsvProj_apply_inr,
    compS_def, compI_def, compV_def]
  linarith [sq_nonneg ‖Z (Sum.inl 2)‖]

/-- The reduced SIRSV vector field is analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_sirsvReducedVectorField (P : ℕ) [NeZero P] (α β γ ν N : ℝ) (ω : Fin P → ℝ) :
    ContDiff ℝ ⊤ (sirsvReducedVectorField P α β γ ν N ω) := by
  have hlift : ContDiff ℝ ⊤ (sirsvLift P N) := by
    rw [show sirsvLift P N = fun u ↦ sirsvLift P N 0 + sirsvLiftLinCLM P u from
      funext (sirsvLift_eq_add_lin P N)]
    exact contDiff_const.add (sirsvLiftLinCLM P).contDiff
  have hEq : sirsvReducedVectorField P α β γ ν N ω =
      (sirsvProjCLM P) ∘ (sirsvVectorField P α β γ ν N ω) ∘ (sirsvLift P N) :=
    funext fun u ↦ sirsvReducedVectorField_def P α β γ ν N ω u
  rw [hEq]
  exact (sirsvProjCLM P).contDiff.comp ((contDiff_sirsvVectorField P α β γ ν N ω).comp hlift)

/-- The reduced SIRSV vector field is `C¹` (`ContDiff ℝ 1`). -/
theorem contDiff_one_sirsvReducedVectorField (P : ℕ) [NeZero P] (α β γ ν N : ℝ) (ω : Fin P → ℝ) :
    ContDiff ℝ 1 (sirsvReducedVectorField P α β γ ν N ω) :=
  (contDiff_sirsvReducedVectorField P α β γ ν N ω).of_le le_top

/-- Any forward solution of the full SIRSV ODE with initial mass `N` preserves total mass `N`
for all `t ≥ 0`, and satisfies `sirsvLift P N (sirsvProj P (Z t)) = Z t`. -/
theorem sum_eq_const_of_sirsvSol {P : ℕ} [NeZero P] {α β γ ν N : ℝ} {ω : Fin P → ℝ}
    {Z : ℝ → EuclideanSpace ℝ (Fin 3 ⊕ Fin P)}
    (hcont : ContinuousOn Z (Set.Ici 0))
    (hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt Z (sirsvVectorField P α β γ ν N ω (Z t)) (Set.Ici 0) t)
    (hsum0 : (∑ j : Fin 3 ⊕ Fin P, Z 0 j) = N) {t : ℝ} (ht : 0 ≤ t) :
    (∑ j : Fin 3 ⊕ Fin P, Z t j) = N ∧ sirsvLift P N (sirsvProj P (Z t)) = Z t := by
  have hsum_t : (∑ j : Fin 3 ⊕ Fin P, Z t j) = N := by
    have hconst := ODE.sum_eq_const_of_sum_deriv_eq_zero (a := 0) (b := t)
      (x := Z) (f := fun s ↦ sirsvVectorField P α β γ ν N ω (Z s))
      (hcont.mono fun s hs ↦ hs.1)
      (fun s hs ↦ (hderiv s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1))
      (fun s _ ↦ sum_sirsvVectorField_eq_zero P α β γ ν N ω (Z s))
      t ⟨ht, le_rfl⟩
    rw [hconst, hsum0]
  exact ⟨hsum_t, sirsvLift_sirsvProj_of_sum_eq hsum_t⟩

/-- The projection `t ↦ sirsvProj P (Z t)` of any forward SIRSV ODE solution with initial total
mass `N` solves the `(P + 2)`-dimensional reduced SIRSV ODE on `[0, ∞)`. -/
theorem sirsvProj_sol_of_sirsvSol {P : ℕ} [NeZero P] {α β γ ν N : ℝ} {ω : Fin P → ℝ}
    {Z : ℝ → EuclideanSpace ℝ (Fin 3 ⊕ Fin P)}
    (hcont : ContinuousOn Z (Set.Ici 0))
    (hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt Z (sirsvVectorField P α β γ ν N ω (Z t)) (Set.Ici 0) t)
    (hsum0 : (∑ j : Fin 3 ⊕ Fin P, Z 0 j) = N) :
    ContinuousOn (fun t ↦ sirsvProj P (Z t)) (Set.Ici 0) ∧
      ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt (fun s ↦ sirsvProj P (Z s))
          (sirsvReducedVectorField P α β γ ν N ω (sirsvProj P (Z t))) (Set.Ici 0) t := by
  refine ⟨(sirsvProjCLM P).continuous.comp_continuousOn hcont, fun t ht ↦ ?_⟩
  have hlift := (sum_eq_const_of_sirsvSol hcont hderiv hsum0 ht).2
  have hcomp := (sirsvProjCLM P).hasFDerivAt.comp_hasDerivWithinAt t (hderiv t ht)
  simpa only [Function.comp_def, sirsvProjCLM, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, sirsvReducedVectorField_def, hlift] using hcomp

end ReducedSystem

/-! ## 2. Reduced Jacobian, Characteristic Polynomial, and Hurwitz Criterion -/

section ReducedJacobian

/-- Exact `(P + 2) × (P + 2)` Jacobian matrix of the mass-eliminated reduced SIRSV vector field
at `sirsvReducedDFE P N`. -/
noncomputable def sirsvReducedJacobian (P : ℕ) [NeZero P] (α β γ ν : ℝ) (ω : Fin P → ℝ) :
    Matrix (Fin 2 ⊕ Fin P) (Fin 2 ⊕ Fin P) ℝ :=
  Matrix.fromBlocks
    (Matrix.of ![![-ν - α, -α], ![0, jacobianII P β γ ω]])
    (Matrix.of fun i _ ↦ if i = 0 then -α else 0)
    (Matrix.of fun k j ↦
      if j = 0 then (if k = 0 then ν else 0)
      else -((β / (P : ℝ)) * (1 - ω (k - 1))))
    (cyclicShiftSubId ℝ P)

/-- Defining equality for `sirsvReducedJacobian`. -/
theorem sirsvReducedJacobian_def (P : ℕ) [NeZero P] (α β γ ν : ℝ) (ω : Fin P → ℝ) :
    sirsvReducedJacobian P α β γ ν ω =
      Matrix.fromBlocks
        (Matrix.of ![![-ν - α, -α], ![0, jacobianII P β γ ω]])
        (Matrix.of fun i _ ↦ if i = 0 then -α else 0)
        (Matrix.of fun k j ↦
          if j = 0 then (if k = 0 then ν else 0)
          else -((β / (P : ℝ)) * (1 - ω (k - 1))))
        (cyclicShiftSubId ℝ P) := by rfl

/-- The Fréchet derivative of `sirsvReducedVectorField` at `sirsvReducedDFE P N` is the
continuous linear operator induced by `sirsvReducedJacobian`. -/
theorem hasFDerivAt_sirsvReducedVectorField_dfe {P : ℕ} [NeZero P] {α β γ ν N : ℝ}
    {ω : Fin P → ℝ} (hN : N ≠ 0) :
    HasFDerivAt (sirsvReducedVectorField P α β γ ν N ω)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (sirsvReducedJacobian P α β γ ν ω))
      (sirsvReducedDFE P N) := by
  have hlift : HasFDerivAt (sirsvLift P N) (sirsvLiftLinCLM P) (sirsvReducedDFE P N) := by
    rw [show sirsvLift P N = fun u ↦ sirsvLift P N 0 + sirsvLiftLinCLM P u from
      funext (sirsvLift_eq_add_lin P N)]
    simpa only [zero_add] using
      (hasFDerivAt_const (sirsvLift P N 0) (sirsvReducedDFE P N)).fun_add
        (sirsvLiftLinCLM P).hasFDerivAt
  have hfield : HasFDerivAt (sirsvVectorField P α β γ ν N ω)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (sirsvJacobian P α β γ ν ω))
      (sirsvLift P N (sirsvReducedDFE P N)) := by
    rw [sirsvLift_sirsvReducedDFE]; exact hasFDerivAt_sirsvVectorField_dfePosVacc hN
  have hcomp : HasFDerivAt (sirsvReducedVectorField P α β γ ν N ω)
      ((sirsvProjCLM P).comp
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) (sirsvJacobian P α β γ ν ω)).comp (sirsvLiftLinCLM P)))
      (sirsvReducedDFE P N) := by
    rw [show sirsvReducedVectorField P α β γ ν N ω =
        (sirsvProjCLM P) ∘ (sirsvVectorField P α β γ ν N ω) ∘ (sirsvLift P N) from
      funext fun u ↦ sirsvReducedVectorField_def P α β γ ν N ω u]
    exact (sirsvProjCLM P).hasFDerivAt.comp _ (hfield.comp _ hlift)
  refine hcomp.congr_fderiv ?_
  ext h j
  simp only [ContinuousLinearMap.comp_apply, sirsvProjCLM, sirsvLiftLinCLM,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.toEuclideanCLM_apply_apply]
  rcases j with i | k
  · rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · rw [sirsvProj_apply_inl_zero, compS_def, Matrix.toEuclideanCLM_apply_apply,
        sum_univ_sirsv, sum_univ_reduced, sirsvJacobian_def, sirsvReducedJacobian_def]
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, ↓reduceIte,
        sirsvLift_apply_inl_zero, sirsvLift_apply_inl_one, sirsvLift_apply_inl_two,
        sirsvLift_apply_inr, Fin.isValue]
      rw [← Finset.mul_sum]; ring
    · rw [sirsvProj_apply_inl_one, compI_def, Matrix.toEuclideanCLM_apply_apply,
        sum_univ_sirsv, sum_univ_reduced, sirsvJacobian_def, sirsvReducedJacobian_def]
      simp [fromBlocks_apply₁₁, fromBlocks_apply₁₂]
  · rw [sirsvProj_apply_inr, compV_def, Matrix.toEuclideanCLM_apply_apply,
      sum_univ_sirsv, sum_univ_reduced, sirsvJacobian_def, sirsvReducedJacobian_def]
    simp [fromBlocks_apply₂₁, fromBlocks_apply₂₂]

private def massCoordEquiv (P : ℕ) :
    (Fin 3 ⊕ Fin P → ℝ) ≃ₗ[ℝ] ((Fin 2 ⊕ Fin P) ⊕ Fin 1 → ℝ) where
  toFun v := Sum.elim
    (Sum.elim ![v (Sum.inl 0), v (Sum.inl 1)] (fun k ↦ v (Sum.inr k)))
    (fun _ ↦ ∑ j : Fin 3 ⊕ Fin P, v j)
  invFun w := Sum.elim
    ![w (Sum.inl (Sum.inl 0)), w (Sum.inl (Sum.inl 1)),
      w (Sum.inr 0) - w (Sum.inl (Sum.inl 0)) - w (Sum.inl (Sum.inl 1)) -
        ∑ k : Fin P, w (Sum.inl (Sum.inr k))]
    (fun k ↦ w (Sum.inl (Sum.inr k)))
  map_add' _ _ := by
    ext j; rcases j with (i | k) | m
    · rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;> rfl
    · rfl
    · simp [Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext j; rcases j with (i | k) | m
    · rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;> rfl
    · rfl
    · simp [← Finset.mul_sum]
  left_inv _ := by
    ext j; rcases j with i | k
    · rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · rfl
      · rfl
      · simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, sum_univ_sirsv]; ring
    · rfl
  right_inv _ := by
    ext j; rcases j with (i | k) | m
    · rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;> rfl
    · rfl
    · rw [Fin.eq_zero m]
      simp only [Sum.elim_inr, sum_univ_sirsv, Sum.elim_inl, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring

private lemma sum_sirsvJacobian_mulVec {P : ℕ} [NeZero P] (α β γ ν : ℝ) (ω : Fin P → ℝ)
    (v : Fin 3 ⊕ Fin P → ℝ) :
    (∑ j : Fin 3 ⊕ Fin P, (sirsvJacobian P α β γ ν ω *ᵥ v) j) = 0 := by
  have hcol (c : Fin 3 ⊕ Fin P) : (∑ r, sirsvJacobian P α β γ ν ω r c) = 0 := by
    rw [sum_univ_sirsv, sirsvJacobian_def]
    rcases c with i | m
    · rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · simp [fromBlocks_apply₁₁, fromBlocks_apply₂₁]
      · simp only [fromBlocks_apply₁₁, fromBlocks_apply₂₁, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          Fin.isValue, one_ne_zero, ↓reduceIte, jacobianII_def]
        have hshift : (∑ k : Fin P, (1 - ω (k - 1))) = ∑ k : Fin P, (1 - ω k) :=
          Equiv.sum_comp (Equiv.subRight (1 : Fin P)) (fun k : Fin P ↦ 1 - ω k)
        simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, hshift]; ring
      · simp [fromBlocks_apply₁₁, fromBlocks_apply₂₁]
    · simp only [fromBlocks_apply₁₂, fromBlocks_apply₂₂, Matrix.zero_apply, zero_add,
        cyclicShiftSubId_apply, Finset.sum_add_distrib]
      have hiff : ∀ k : Fin P, m = k - 1 ↔ k = m + 1 := fun k ↦
        ⟨fun h ↦ by rw [h, sub_add_cancel], fun h ↦ by rw [h, add_sub_cancel_right]⟩
      simp_rw [hiff]
      simp [Finset.sum_ite_eq']
  simp_rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun c _ ↦ by rw [← Finset.sum_mul, hcol c, zero_mul]

/-- The full `(P + 3) × (P + 3)` Jacobian characteristic polynomial factors as
`X * J_red.charpoly`, isolating the simple zero eigenvalue from total mass conservation. -/
theorem X_mul_charpoly_sirsvReducedJacobian (P : ℕ) [NeZero P] (α β γ ν : ℝ) (ω : Fin P → ℝ) :
    Polynomial.X * (sirsvReducedJacobian P α β γ ν ω).charpoly =
      (sirsvJacobian P α β γ ν ω).charpoly := by
  let B : Matrix (Fin 2 ⊕ Fin P) (Fin 1) ℝ :=
    Matrix.of fun i _ ↦ match i with | Sum.inl 0 => α | _ => 0
  let M : Matrix ((Fin 2 ⊕ Fin P) ⊕ Fin 1) ((Fin 2 ⊕ Fin P) ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks (sirsvReducedJacobian P α β γ ν ω) B 0 0
  have hconj :
      (massCoordEquiv P).conj (Matrix.toLin' (sirsvJacobian P α β γ ν ω)) =
        Matrix.toLin' M := by
    refine LinearMap.ext fun w ↦ funext fun j ↦ ?_
    change massCoordEquiv P (sirsvJacobian P α β γ ν ω *ᵥ (massCoordEquiv P).symm w) j =
      (M *ᵥ w) j
    rcases j with (i | k) | m
    · rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
      · simp only [massCoordEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          LinearEquiv.coe_symm_mk, Sum.elim_inl, Matrix.cons_val_zero, M, B, Matrix.mulVec,
          dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_two,
          Fin.sum_univ_one, fromBlocks_apply₁₁, fromBlocks_apply₁₂, Matrix.of_apply,
          sirsvJacobian_def, sirsvReducedJacobian_def, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
          add_zero, ↓reduceIte, Fin.isValue]
        rw [← Finset.mul_sum]; ring
      · simp [massCoordEquiv, M, B, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Fin.sum_univ_three, Fin.sum_univ_two, sirsvJacobian_def, sirsvReducedJacobian_def]
    · simp [massCoordEquiv, M, B, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fin.sum_univ_three, Fin.sum_univ_two, sirsvJacobian_def, sirsvReducedJacobian_def]
    · have hM : (M *ᵥ w) (Sum.inr m) = 0 := by
        simp [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      rw [hM]
      exact sum_sirsvJacobian_mulVec α β γ ν ω ((massCoordEquiv P).symm w)
  have hchar : M.charpoly = (sirsvJacobian P α β γ ν ω).charpoly := by
    rw [← Matrix.charpoly_toLin', ← hconj, LinearEquiv.charpoly_conj, Matrix.charpoly_toLin']
  rw [← hchar]
  change Polynomial.X * (sirsvReducedJacobian P α β γ ν ω).charpoly =
    (Matrix.fromBlocks (sirsvReducedJacobian P α β γ ν ω) B 0 0).charpoly
  rw [Matrix.charpoly_fromBlocks_zero₂₁]
  have h0 : (0 : Matrix (Fin 1) (Fin 1) ℝ).charpoly = Polynomial.X := by
    rw [Matrix.charpoly, Matrix.det_unique]; simp [Matrix.charmatrix_apply_eq]
  rw [h0, mul_comm]

/-- Exact factorization of the reduced `(P + 2) × (P + 2)` Jacobian characteristic polynomial. -/
theorem charpoly_sirsvReducedJacobian (P : ℕ) [NeZero P] (α β γ ν : ℝ) (ω : Fin P → ℝ) :
    (sirsvReducedJacobian P α β γ ν ω).charpoly =
      (Polynomial.X - Polynomial.C (jacobianII P β γ ω)) * (Polynomial.X + Polynomial.C α) *
        (Polynomial.X + Polynomial.C ν) *
        (∑ j ∈ Finset.range P, (Polynomial.X + 1) ^ j) := by
  apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ℝ))
  rw [X_mul_charpoly_sirsvReducedJacobian, charpoly_sirsvJacobian]
  have hgeom :
      Polynomial.X * (∑ j ∈ Finset.range P, (Polynomial.X + 1 : Polynomial ℝ) ^ j) =
        (Polynomial.X + 1) ^ P - 1 := by
    have h := geom_sum_mul (Polynomial.X + 1 : Polynomial ℝ) P
    rw [show (Polynomial.X + 1 : Polynomial ℝ) - 1 = Polynomial.X by ring, mul_comm] at h
    exact h
  rw [← hgeom]; ring

/-- **Hurwitz stability criterion** for the mass-eliminated SIRSV Jacobian at `dfePosVacc`:
for positive rates `α, ν, γ > 0`, `sirsvReducedJacobian` is Hurwitz stable if and only if
`basicReproNumPosVacc P β γ ω < 1`. -/
theorem isHurwitzStable_sirsvReducedJacobian_iff {P : ℕ} [NeZero P] {α β γ ν : ℝ}
    {ω : Fin P → ℝ} (hα : 0 < α) (hν : 0 < ν) (hγ : 0 < γ) :
    (sirsvReducedJacobian P α β γ ν ω).IsHurwitzStable ↔
      basicReproNumPosVacc P β γ ω < 1 := by
  rw [Matrix.isHurwitzStable_iff]
  constructor
  · intro hH
    have hroot :
        Polynomial.aeval ((jacobianII P β γ ω : ℝ) : ℂ)
          (sirsvReducedJacobian P α β γ ν ω).charpoly = 0 := by
      rw [charpoly_sirsvReducedJacobian]; simp [map_sub, map_mul]
    exact (jacobianII_lt_zero_iff hγ).1 (by simpa using hH ((jacobianII P β γ ω : ℝ) : ℂ) hroot)
  · intro hR0 μ hμ
    have hfull : Polynomial.aeval μ (sirsvJacobian P α β γ ν ω).charpoly = 0 := by
      rw [← X_mul_charpoly_sirsvReducedJacobian, map_mul, hμ, mul_zero]
    have hμ0 : μ ≠ 0 := by
      intro h0; subst h0
      rw [charpoly_sirsvReducedJacobian] at hμ
      have hJ : jacobianII P β γ ω < 0 := (jacobianII_lt_zero_iff hγ).2 hR0
      have hP : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne P)
      simp only [map_mul, map_sub, map_add, map_sum, map_pow, aeval_X, aeval_C, map_one,
        zero_sub, zero_add, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one, mul_eq_zero, neg_eq_zero, Complex.coe_algebraMap, Complex.ofReal_eq_zero] at hμ
      rcases hμ with ((h1 | h2) | h3) | h4
      · exact hJ.ne h1
      · exact hα.ne' h2
      · exact hν.ne' h3
      · exact hP h4
    exact (sirsvJacobian_spectral_criterion hα hν hγ hR0).2.2 μ hfull hμ0

end ReducedJacobian

/-! ## 3. Nonlinear Local Exponential Stability and Instability of the DFE -/

section NonlinearStability

/-- **Nonlinear local exponential stability of the reduced DFE**: when `α, ν, γ > 0`, `N ≠ 0`,
and `basicReproNumPosVacc P β γ ω < 1`, every solution of `sirsvReducedVectorField` starting
sufficiently close to `sirsvReducedDFE P N` remains in the prescribed `r`-ball and decays
exponentially to `sirsvReducedDFE P N`. -/
theorem reduced_dfe_localExpDecay {P : ℕ} [NeZero P] {α β γ ν N : ℝ} {ω : Fin P → ℝ}
    (hα : 0 < α) (hν : 0 < ν) (hγ : 0 < γ) (hN : N ≠ 0)
    (hR0 : basicReproNumPosVacc P β γ ω < 1) {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ μ > (0 : ℝ),
      ∀ u : ℝ → EuclideanSpace ℝ (Fin 2 ⊕ Fin P),
        ContinuousOn u (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt u (sirsvReducedVectorField P α β γ ν N ω (u t)) (Set.Ici 0) t) →
        ‖u 0 - sirsvReducedDFE P N‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖u t - sirsvReducedDFE P N‖ < r ∧
          ‖u t - sirsvReducedDFE P N‖ ≤
            K * Real.exp (-μ * t) * ‖u 0 - sirsvReducedDFE P N‖ :=
  ODE.exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable hr
    (sirsvReducedVectorField_dfe P α β γ ν N ω)
    (hasFDerivAt_sirsvReducedVectorField_dfe hN)
    ((Matrix.isHurwitzStable_toEuclideanCLM_iff _).2
      ((isHurwitzStable_sirsvReducedJacobian_iff hα hν hγ).2 hR0))

/-- **Nonlinear local exponential stability of `dfePosVacc` on the constant-mass hyperplane**:
when `α, ν, γ > 0`, `N ≠ 0`, and `basicReproNumPosVacc P β γ ω < 1`, for every radius `r > 0`
there exist `δ ∈ (0, r)`, `K ≥ 1`, and `μ > 0` such that every forward solution `Z` of
`sirsvVectorField` with initial total mass `∑ j, Z 0 j = N` and `‖Z 0 - dfePosVacc P N‖ < δ`
stays in the `r`-ball around `dfePosVacc P N` and decays exponentially to `dfePosVacc P N`. -/
theorem dfePosVacc_localExpDecay_on_massHyperplane {P : ℕ} [NeZero P] {α β γ ν N : ℝ}
    {ω : Fin P → ℝ} (hα : 0 < α) (hν : 0 < ν) (hγ : 0 < γ) (hN : N ≠ 0)
    (hR0 : basicReproNumPosVacc P β γ ω < 1) {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ μ > (0 : ℝ),
      ∀ Z : ℝ → EuclideanSpace ℝ (Fin 3 ⊕ Fin P),
        ContinuousOn Z (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt Z (sirsvVectorField P α β γ ν N ω (Z t)) (Set.Ici 0) t) →
        (∑ j : Fin 3 ⊕ Fin P, Z 0 j) = N →
        ‖Z 0 - dfePosVacc P N‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖Z t - dfePosVacc P N‖ < r ∧
          ‖Z t - dfePosVacc P N‖ ≤ K * Real.exp (-μ * t) * ‖Z 0 - dfePosVacc P N‖ := by
  let C : ℝ := max 1 ‖sirsvLiftLinCLM P‖
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCpos : 0 < C := lt_of_lt_of_le one_pos hC1
  obtain ⟨δ, ⟨hδpos, hδlt⟩, K₀, hK₀, μ, hμ, hdec⟩ :=
    reduced_dfe_localExpDecay (P := P) (α := α) (β := β) (γ := γ) (ν := ν) (N := N) (ω := ω)
      hα hν hγ hN hR0 (div_pos hr hCpos)
  refine ⟨δ, ⟨hδpos, hδlt.trans_le (div_le_self hr.le hC1)⟩, C * K₀,
    by nlinarith, μ, hμ, fun Z hcont hderiv hsum0 hZ0 t ht ↦ ?_⟩
  obtain ⟨hu_cont, hu_deriv⟩ := sirsvProj_sol_of_sirsvSol hcont hderiv hsum0
  have hproj0 : ‖sirsvProj P (Z 0) - sirsvReducedDFE P N‖ ≤ ‖Z 0 - dfePosVacc P N‖ := by
    rw [sirsvReducedDFE_def, show sirsvProj P (Z 0) - sirsvProj P (dfePosVacc P N) =
      sirsvProj P (Z 0 - dfePosVacc P N) from (map_sub (sirsvProjCLM P) _ _).symm]
    exact norm_sirsvProj_le P (Z 0 - dfePosVacc P N)
  obtain ⟨hball_u, hdec_u⟩ := hdec (fun s ↦ sirsvProj P (Z s)) hu_cont hu_deriv
    (hproj0.trans_lt hZ0) t ht
  have hnorm_t : ‖Z t - dfePosVacc P N‖ ≤ C * ‖sirsvProj P (Z t) - sirsvReducedDFE P N‖ := by
    have hdiff : Z t - dfePosVacc P N =
        sirsvLiftLinCLM P (sirsvProj P (Z t) - sirsvReducedDFE P N) := by
      calc Z t - dfePosVacc P N
          = sirsvLift P N (sirsvProj P (Z t)) - sirsvLift P N (sirsvReducedDFE P N) := by
              rw [(sum_eq_const_of_sirsvSol hcont hderiv hsum0 ht).2, sirsvLift_sirsvReducedDFE]
        _ = sirsvLiftLinCLM P (sirsvProj P (Z t) - sirsvReducedDFE P N) := sirsvLift_sub P N _ _
    rw [hdiff]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  refine ⟨hnorm_t.trans_lt ((mul_lt_mul_of_pos_left hball_u hCpos).trans_eq
    (mul_div_cancel₀ r hCpos.ne')), ?_⟩
  calc ‖Z t - dfePosVacc P N‖
      ≤ C * ‖sirsvProj P (Z t) - sirsvReducedDFE P N‖ := hnorm_t
    _ ≤ C * (K₀ * Real.exp (-μ * t) * ‖sirsvProj P (Z 0) - sirsvReducedDFE P N‖) :=
        mul_le_mul_of_nonneg_left hdec_u hCpos.le
    _ ≤ C * (K₀ * Real.exp (-μ * t) * ‖Z 0 - dfePosVacc P N‖) := by gcongr
    _ = (C * K₀) * Real.exp (-μ * t) * ‖Z 0 - dfePosVacc P N‖ := by ring

/-- **Nonlinear Lyapunov instability of the reduced DFE**: when `N ≠ 0`, `γ > 0`, and
`1 < basicReproNumPosVacc P β γ ω`, `sirsvReducedDFE P N` is not Lyapunov stable for
`sirsvReducedVectorField`. -/
theorem reduced_dfe_not_isLyapunovStable_of_basicReproNum_gt_one {P : ℕ} [NeZero P]
    {α β γ ν N : ℝ} {ω : Fin P → ℝ} (hN : N ≠ 0) (hγ : 0 < γ)
    (hR0 : 1 < basicReproNumPosVacc P β γ ω) :
    ¬ ODE.IsLyapunovStable (sirsvReducedVectorField P α β γ ν N ω) (sirsvReducedDFE P N) := by
  refine ODE.not_isLyapunovStable_of_contDiffAt_exists_charpoly_re_pos
    (sirsvReducedVectorField_dfe P α β γ ν N ω)
    (contDiff_one_sirsvReducedVectorField P α β γ ν N ω).contDiffAt
    (hasFDerivAt_sirsvReducedVectorField_dfe hN)
    ⟨((jacobianII P β γ ω : ℝ) : ℂ), ?_, by simpa using (jacobianII_pos_iff hγ).2 hR0⟩
  rw [Matrix.charpoly_toEuclideanCLM, charpoly_sirsvReducedJacobian]
  simp [map_sub, map_mul]

/-- **Nonlinear Lyapunov instability of `dfePosVacc`**: when `N ≠ 0`, `γ > 0`, and
`1 < basicReproNumPosVacc P β γ ω`, `dfePosVacc P N` is not Lyapunov stable for
`sirsvVectorField`. -/
theorem dfePosVacc_not_isLyapunovStable_of_basicReproNum_gt_one {P : ℕ} [NeZero P]
    {α β γ ν N : ℝ} {ω : Fin P → ℝ} (hN : N ≠ 0) (hγ : 0 < γ)
    (hR0 : 1 < basicReproNumPosVacc P β γ ω) :
    ¬ ODE.IsLyapunovStable (sirsvVectorField P α β γ ν N ω) (dfePosVacc P N) := by
  obtain ⟨hpos, hroot⟩ := sirsvJacobian_exists_pos_root (α := α) (ν := ν) hγ hR0
  refine ODE.not_isLyapunovStable_of_contDiffAt_exists_charpoly_re_pos
    (sirsvVectorField_dfePosVacc P α β γ ν N ω)
    (contDiff_one_sirsvVectorField P α β γ ν N ω).contDiffAt
    (hasFDerivAt_sirsvVectorField_dfePosVacc hN)
    ⟨((jacobianII P β γ ω : ℝ) : ℂ), ?_, by simpa using hpos⟩
  rw [Matrix.charpoly_toEuclideanCLM]
  exact hroot

end NonlinearStability

/-! ## 4. Concrete Parameter Witnesses for Figure 2(a) and Figure 2(c) -/

section ConcreteWitnesses

private lemma basicReproNumPosVacc_const_half (β : ℝ) :
    basicReproNumPosVacc 90 β (1 / 10 : ℝ) (fun _ : Fin 90 ↦ (1 / 2 : ℝ)) = 5 * β := by
  rw [basicReproNumPosVacc_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  norm_num; ring

/-- Concrete Hurwitz stability witness for Figure 2(a) (`α = 0.005, ν = 0.01`) and Figure 2(c)
(`α = 0.01, ν = 0.0003`) with `P = 90`, `γ = 0.1`, `ω ≡ 0.5` at `β = 0.1`:
`R_{0,ν>0} = 0.5 < 1` and both reduced Jacobians are Hurwitz stable. -/
theorem fig2_beta_01_hurwitz_witness :
    basicReproNumPosVacc 90 (1 / 10 : ℝ) (1 / 10 : ℝ) (fun _ : Fin 90 ↦ (1 / 2 : ℝ)) < 1 ∧
      (sirsvReducedJacobian 90 (1 / 200 : ℝ) (1 / 10 : ℝ) (1 / 10 : ℝ) (1 / 100 : ℝ)
        (fun _ : Fin 90 ↦ (1 / 2 : ℝ))).IsHurwitzStable ∧
      (sirsvReducedJacobian 90 (1 / 100 : ℝ) (1 / 10 : ℝ) (1 / 10 : ℝ) (3 / 10000 : ℝ)
        (fun _ : Fin 90 ↦ (1 / 2 : ℝ))).IsHurwitzStable := by
  have hR0 :
      basicReproNumPosVacc 90 (1 / 10 : ℝ) (1 / 10 : ℝ) (fun _ : Fin 90 ↦ (1 / 2 : ℝ)) < 1 := by
    rw [basicReproNumPosVacc_const_half]; norm_num
  exact ⟨hR0,
    (isHurwitzStable_sirsvReducedJacobian_iff (by norm_num) (by norm_num) (by norm_num)).2 hR0,
    (isHurwitzStable_sirsvReducedJacobian_iff (by norm_num) (by norm_num) (by norm_num)).2 hR0⟩

/-- Concrete nonlinear instability witness for Figure 2(a) (`α = 0.005, ν = 0.01`) and
Figure 2(c) (`α = 0.01, ν = 0.0003`) with `P = 90`, `N = 1000`, `γ = 0.1`, `ω ≡ 0.5` at
`β = 0.23`: `1 < R_{0,ν>0} = 1.15` and `dfePosVacc` is not Lyapunov stable. -/
theorem fig2_beta_023_instability_witness :
    1 < basicReproNumPosVacc 90 (23 / 100 : ℝ) (1 / 10 : ℝ) (fun _ : Fin 90 ↦ (1 / 2 : ℝ)) ∧
      ¬ ODE.IsLyapunovStable
          (sirsvVectorField 90 (1 / 200 : ℝ) (23 / 100 : ℝ) (1 / 10 : ℝ) (1 / 100 : ℝ) 1000
            (fun _ : Fin 90 ↦ (1 / 2 : ℝ)))
          (dfePosVacc 90 1000) ∧
      ¬ ODE.IsLyapunovStable
          (sirsvVectorField 90 (1 / 100 : ℝ) (23 / 100 : ℝ) (1 / 10 : ℝ) (3 / 10000 : ℝ) 1000
            (fun _ : Fin 90 ↦ (1 / 2 : ℝ)))
          (dfePosVacc 90 1000) := by
  have hR0 :
      1 < basicReproNumPosVacc 90 (23 / 100 : ℝ) (1 / 10 : ℝ) (fun _ : Fin 90 ↦ (1 / 2 : ℝ)) := by
    rw [basicReproNumPosVacc_const_half]; norm_num
  exact ⟨hR0,
    dfePosVacc_not_isLyapunovStable_of_basicReproNum_gt_one (by norm_num) (by norm_num) hR0,
    dfePosVacc_not_isLyapunovStable_of_basicReproNum_gt_one (by norm_num) (by norm_num) hR0⟩

/-- Concrete bistability witness for Figure 2(c) test point `P1` (`α = 0.01`, `β = 0.16`,
`γ = 0.1`, `ν = 0.0003`, `N = 1000`, `P = 90`, `ω ≡ 0.5`): `R_{0,ν>0} = 0.8 < 1` so the DFE is
Hurwitz stable while two distinct strictly positive endemic equilibria co-exist in
`ODE.massSimplex`. -/
theorem fig2c_beta_016_bistable_witness :
    basicReproNumPosVacc 90 (4 / 25 : ℝ) (1 / 10 : ℝ) (fun _ : Fin 90 ↦ (1 / 2 : ℝ)) < 1 ∧
      (sirsvReducedJacobian 90 (1 / 100 : ℝ) (4 / 25 : ℝ) (1 / 10 : ℝ) (3 / 10000 : ℝ)
        (fun _ : Fin 90 ↦ (1 / 2 : ℝ))).IsHurwitzStable ∧
      ∃ Z₁ Z₂ : EuclideanSpace ℝ (Fin 3 ⊕ Fin 90),
        0 < compI Z₁ ∧ compI Z₁ < compI Z₂ ∧
        sirsvVectorField 90 (1 / 100 : ℝ) (4 / 25 : ℝ) (1 / 10 : ℝ) (3 / 10000 : ℝ) 1000
          (fun _ : Fin 90 ↦ (1 / 2 : ℝ)) Z₁ = 0 ∧
        sirsvVectorField 90 (1 / 100 : ℝ) (4 / 25 : ℝ) (1 / 10 : ℝ) (3 / 10000 : ℝ) 1000
          (fun _ : Fin 90 ↦ (1 / 2 : ℝ)) Z₂ = 0 ∧
        Z₁ ∈ ODE.massSimplex (Fin 3 ⊕ Fin 90) 1000 ∧
        Z₂ ∈ ODE.massSimplex (Fin 3 ⊕ Fin 90) 1000 := by
  have hR0 :
      basicReproNumPosVacc 90 (4 / 25 : ℝ) (1 / 10 : ℝ) (fun _ : Fin 90 ↦ (1 / 2 : ℝ)) < 1 := by
    rw [basicReproNumPosVacc_const_half]; norm_num
  have hH :
      (sirsvReducedJacobian 90 (1 / 100 : ℝ) (4 / 25 : ℝ) (1 / 10 : ℝ) (3 / 10000 : ℝ)
        (fun _ : Fin 90 ↦ (1 / 2 : ℝ))).IsHurwitzStable :=
    (isHurwitzStable_sirsvReducedJacobian_iff (by norm_num) (by norm_num) (by norm_num)).2 hR0
  have hf0 : 0 < endemicQuad (reproRatio (4 / 25 : ℝ) (1 / 10))
      (scaledVaccRate (3 / 10000) (4 / 25)) (recoveryLossRatio (1 / 10) (1 / 100))
      (1 / 2) 0 := by
    rw [reproRatio_def, scaledVaccRate_def, recoveryLossRatio_def, endemicQuad_def]; norm_num
  have hzm : endemicQuadVertex (reproRatio (4 / 25 : ℝ) (1 / 10))
      (scaledVaccRate (3 / 10000) (4 / 25)) (recoveryLossRatio (1 / 10) (1 / 100)) ∈
      Set.Ioo (0 : ℝ) 1 := by
    rw [reproRatio_def, scaledVaccRate_def, recoveryLossRatio_def, endemicQuadVertex_def,
      Set.mem_Ioo]
    constructor <;> norm_num
  have hfm : endemicQuad (reproRatio (4 / 25 : ℝ) (1 / 10))
      (scaledVaccRate (3 / 10000) (4 / 25)) (recoveryLossRatio (1 / 10) (1 / 100)) (1 / 2)
      (endemicQuadVertex (reproRatio (4 / 25 : ℝ) (1 / 10))
        (scaledVaccRate (3 / 10000) (4 / 25)) (recoveryLossRatio (1 / 10) (1 / 100))) < 0 := by
    rw [reproRatio_def, scaledVaccRate_def, recoveryLossRatio_def, endemicQuad_def,
      endemicQuadVertex_def]
    norm_num
  have hRpos : 0 < reproRatio (4 / 25 : ℝ) (1 / 10) := by rw [reproRatio_def]; norm_num
  have hlamPos : 0 < scaledVaccRate (3 / 10000 : ℝ) (4 / 25) := by
    rw [scaledVaccRate_def]; norm_num
  have hδNonneg : 0 ≤ recoveryLossRatio (1 / 10 : ℝ) (1 / 100) := by
    rw [recoveryLossRatio_def]; norm_num
  obtain ⟨z₁, z₂, hz1_pos, hz12, hz2_le1, hq1, hq2⟩ :=
    (exists_two_roots_Ioc_zero_one_iff hRpos hlamPos hδNonneg (by norm_num)).2 ⟨hf0, hzm, hfm⟩
  have hbound : (1 : ℝ) < 1 / ((1 - (1 / 2 : ℝ)) * (4 / 25)) := by norm_num
  have hz1_lt : z₁ < 1 / ((1 - (1 / 2 : ℝ)) * (4 / 25)) :=
    (hz12.le.trans hz2_le1).trans_lt hbound
  have hz2_lt : z₂ < 1 / ((1 - (1 / 2 : ℝ)) * (4 / 25)) := hz2_le1.trans_lt hbound
  obtain ⟨Z₁, hI1, hEq1, -, -, hS1⟩ :=
    exists_discrete_endemic_of_endemicQuad_root (P := 90) (α := (1 / 100 : ℝ))
      (β := (4 / 25 : ℝ)) (γ := (1 / 10 : ℝ)) (ν := (3 / 10000 : ℝ)) (N := (1000 : ℝ))
      (ω := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hz1_pos hz1_lt hq1
  obtain ⟨Z₂, hI2, hEq2, -, -, hS2⟩ :=
    exists_discrete_endemic_of_endemicQuad_root (P := 90) (α := (1 / 100 : ℝ))
      (β := (4 / 25 : ℝ)) (γ := (1 / 10 : ℝ)) (ν := (3 / 10000 : ℝ)) (N := (1000 : ℝ))
      (ω := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (hz1_pos.trans hz12) hz2_lt hq2
  refine ⟨hR0, hH, Z₁, Z₂, by linarith, by linarith, hEq1, hEq2, hS1, hS2⟩

end ConcreteWitnesses

end Papers.arxiv_2501_17305
