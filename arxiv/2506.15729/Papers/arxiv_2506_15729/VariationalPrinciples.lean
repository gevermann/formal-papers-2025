module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Talamucci, "On the transpositional
   relation for nonholonomic systems", arXiv:2506.15729 (v1), https://arxiv.org/abs/2506.15729.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2506_15729.Defs
public import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Explicit Constraints, Variational Principles, and Assumption Classification
(`arXiv:2506.15729v1`, §§1.2.3–2.0)

This module formalizes Subsections 1.2.3 and 1.3 and the opening classification of Section 2
(`transp3arxive.tex:335-561`) of Federico Talamucci, *On the transpositional relation for
nonholonomic systems* (`arXiv:2506.15729v1`).

## Main declarations

- `Papers.«arxiv-2506.15729».explicitConstraint`,
  `Papers.«arxiv-2506.15729».isRegularConstraintSystem_explicitConstraint`,
  `Papers.«arxiv-2506.15729».cetaevVar_explicitConstraint`,
  `Papers.«arxiv-2506.15729».firstVar_explicitConstraint`,
  `Papers.«arxiv-2506.15729».lagrangianDeriv_explicitConstraint_indep`,
  `Papers.«arxiv-2506.15729».lagrangianDeriv_explicitConstraint_dep`,
  `Papers.«arxiv-2506.15729».transpositional_rule_explicitConstraint`: explicit-form constraints
  `v_{m+ν} - α_ν = 0` (`\label{constrexpl}`), their regularity, variations and Lagrangian
  derivatives (`\label{formexpl}`, `\label{dcdip}`, `\label{dvdip}`), and the repaired explicit
  transpositional rule (`\label{transpruleexpl}`).
- `Papers.«arxiv-2506.15729».dalembert_implies_lagrange_multipliers`,
  `Papers.«arxiv-2506.15729».dalembert_multipliers_unique`: deduction and uniqueness of the
  d'Alembert–Lagrange multipliers (`\label{eqmotodc}`) from the d'Alembert principle
  (`\label{dal}`) on the Četaev virtual displacement subspace (`\label{dc}`).
- `Papers.«arxiv-2506.15729».hamilton_suslov_integration_by_parts`,
  `Papers.«arxiv-2506.15729».vakonomic_firstVar_integral_eq_modifiedVakonomic`,
  `Papers.«arxiv-2506.15729».vakonomic_eom_of_zero_transposition`,
  `Papers.«arxiv-2506.15729».modified_vakonomic_reduction`: Remark 1 (`transp3arxive.tex:450-461`),
  Remark 2 (`\label{eqray}`, `transp3arxive.tex:488-496`), and the modified vakonomic reduction
  (`\label{hsp}`, `\label{tra}`, `\label{eqllibre}`, `\label{llibre2}`, `\label{eqllibre2}`).
- `Papers.«arxiv-2506.15729».SatisfiesConditionA`, `Papers.«arxiv-2506.15729».SatisfiesConditionB`,
  `Papers.«arxiv-2506.15729».SatisfiesConditionAB`,
  `Papers.«arxiv-2506.15729».SatisfiesConditionC0`, `Papers.«arxiv-2506.15729».SatisfiesConditionC`,
  `Papers.«arxiv-2506.15729».SatisfiesConditionC1`: variational and commutation conditions `(A)`,
  `(B)`, `(AB)`, `(C_0)`, `(C)`, and `(C_1)` (`\label{abc0}`, `\label{c1}`).
- `Papers.«arxiv-2506.15729».nondegenerate_regular_system_witness`: explicit regular
  constrained-system example verifying joint consistency of the framework hypotheses.

## Source correspondence

- `transp3arxive.tex:208-223`, `335-390` (`\label{constrexpl}`, `\label{formexpl}`,
  `\label{transpruleexpl}`, `\label{dcdip}`, `\label{dvdip}`): explicit-form constraints.
- `transp3arxive.tex:391-515` (`\label{dal}`, `\label{eqmotodc}`, `\label{hsp}`, `\label{sa}`,
  `\label{hs}`, `\label{tra}`, `\label{eqllibre}`, `\label{eqray}`, `\label{llibre2}`,
  `\label{eqllibre2}`, Remark 1, Remark 2): equations of motion and variational principles.
- `transp3arxive.tex:516-561` (`\label{abc0}`, `\label{c1}`, `\label{transprulea}`,
  `\label{transprulead0}`): classification of variational and commutation assumptions.

See `README.md#formalization-notes` and `ErrataCounterexamples.lean` for documentation of minor
source typographical and index discrepancies.
-/

@[expose] public section

namespace Papers.arxiv_2506_15729

open scoped InnerProductSpace Interval

/-! ### 1.4 Explicit-Form Constraints (`\label{constrexpl}`, `\label{formexpl}`) -/

/-- Projection `ℝ^{m+κ} →L[ℝ] ℝ^m` onto the first `m` (independent) generalized velocities. -/
noncomputable def indepVelProj (m κ : ℕ) : ConfigSpace (m + κ) →L[ℝ] ConfigSpace m :=
  { toLinearMap :=
      { toFun := fun v ↦ WithLp.toLp 2 fun r : Fin m ↦ v (Fin.castAdd κ r)
        map_add' := fun x y ↦ by ext r; simp
        map_smul' := fun c x ↦ by ext r; simp }
    cont := by
      refine PiLp.continuous_toLp 2 _ |>.comp (continuous_pi fun r ↦ ?_)
      exact (PiLp.continuous_apply 2 _ (Fin.castAdd κ r)) }

@[simp]
lemma indepVelProj_apply {m κ : ℕ} (v : ConfigSpace (m + κ)) (r : Fin m) :
    indepVelProj m κ v r = v (Fin.castAdd κ r) :=
  rfl

lemma indepVelProj_single_castAdd {m κ : ℕ} (r : Fin m) :
    indepVelProj m κ (EuclideanSpace.single (Fin.castAdd κ r) 1) =
      EuclideanSpace.single r 1 := by
  ext s
  simp [PiLp.single_apply, Fin.castAdd_inj]

lemma indepVelProj_single_natAdd {m κ : ℕ} (μ : Fin κ) :
    indepVelProj m κ (EuclideanSpace.single (Fin.natAdd m μ) 1) = 0 := by
  ext s
  simp only [indepVelProj_apply, PiLp.single_apply, PiLp.zero_apply, ite_eq_right_iff, one_ne_zero,
    imp_false]
  intro h
  have h1 : (Fin.castAdd κ s : ℕ) = (Fin.natAdd m μ : ℕ) := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at h1
  omega

/-- Function `α_ν(t, q_1, ..., q_{m+κ}, v_1, ..., v_m)` specifying an explicit-form constraint
`v_{m+ν} = α_ν(t, q, v_indep)` (`\label{constrexpl}`, `transp3arxive.tex:219-222`). -/
abbrev ExplicitAlpha (m κ : ℕ) : Type := ℝ → ConfigSpace (m + κ) × ConfigSpace m → ℝ

/-- Lift of `α_ν(t, q, v_1, ..., v_m)` to a full `StateFunc (m + κ)`. -/
noncomputable def liftExplicitAlpha {m κ : ℕ} (α : ExplicitAlpha m κ) : StateFunc (m + κ) :=
  fun t p ↦ α t (p.1, indepVelProj m κ p.2)

/-- Explicit-form constraint function `g_ν(t, q, v) = v_{m+ν} - α_ν(t, q, v_1, ..., v_m)`
(`\label{constrexpl}`, `transp3arxive.tex:219-221`). -/
noncomputable def explicitConstraint {m κ : ℕ} (α : Fin κ → ExplicitAlpha m κ) (ν : Fin κ) :
    StateFunc (m + κ) :=
  fun t p ↦ p.2 (Fin.natAdd m ν) - liftExplicitAlpha (α ν) t p

lemma explicitConstraint_def {m κ : ℕ} (α : Fin κ → ExplicitAlpha m κ) (ν : Fin κ) (t : ℝ)
    (q v : ConfigSpace (m + κ)) :
    explicitConstraint α ν t (q, v) =
      v (Fin.natAdd m ν) - α ν t (q, indepVelProj m κ v) :=
  rfl

/-- Partial derivative `∂α / ∂q_i` of an explicit constraint function `α`. -/
noncomputable def alphaCoordDeriv {m κ : ℕ} (α : ExplicitAlpha m κ) (t : ℝ)
    (q : ConfigSpace (m + κ)) (vIndep : ConfigSpace m) (i : Fin (m + κ)) : ℝ :=
  fderiv ℝ (fun x : ConfigSpace (m + κ) ↦ α t (x, vIndep)) q (EuclideanSpace.single i 1)

/-- Partial derivative `∂α / ∂v_r` (`r ∈ Fin m`) of an explicit constraint function `α`. -/
noncomputable def alphaVelDeriv {m κ : ℕ} (α : ExplicitAlpha m κ) (t : ℝ)
    (q : ConfigSpace (m + κ)) (vIndep : ConfigSpace m) (r : Fin m) : ℝ :=
  fderiv ℝ (fun u : ConfigSpace m ↦ α t (q, u)) vIndep (EuclideanSpace.single r 1)

/-- Independent-coordinate Lagrangian derivative `𝒟_r α_ν` (`r ∈ Fin m`) along `q`. -/
noncomputable def alphaLagrangianDeriv {m κ : ℕ} (α : ExplicitAlpha m κ)
    (q : ℝ → ConfigSpace (m + κ)) (t : ℝ) (r : Fin m) : ℝ :=
  deriv (fun s ↦ alphaVelDeriv α s (q s) (indepVelProj m κ (deriv q s)) r) t -
    alphaCoordDeriv α t (q t) (indepVelProj m κ (deriv q t)) (Fin.castAdd κ r)

lemma coordDeriv_liftExplicitAlpha {m κ : ℕ} (α : ExplicitAlpha m κ) (t : ℝ)
    (q v : ConfigSpace (m + κ)) (i : Fin (m + κ)) :
    coordDeriv (liftExplicitAlpha α) t q v i = alphaCoordDeriv α t q (indepVelProj m κ v) i :=
  rfl

lemma velDeriv_liftExplicitAlpha_castAdd {m κ : ℕ} {α : ExplicitAlpha m κ} {t : ℝ}
    {q v : ConfigSpace (m + κ)}
    (hα : DifferentiableAt ℝ (fun u ↦ α t (q, u)) (indepVelProj m κ v)) (r : Fin m) :
    velDeriv (liftExplicitAlpha α) t q v (Fin.castAdd κ r) =
      alphaVelDeriv α t q (indepVelProj m κ v) r := by
  rw [velDeriv_def]
  unfold liftExplicitAlpha alphaVelDeriv
  have hcomp : HasFDerivAt (fun u : ConfigSpace (m + κ) ↦ α t (q, indepVelProj m κ u))
      ((fderiv ℝ (fun u ↦ α t (q, u)) (indepVelProj m κ v)).comp (indepVelProj m κ)) v :=
    hα.hasFDerivAt.comp v (indepVelProj m κ).hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, indepVelProj_single_castAdd]

lemma velDeriv_liftExplicitAlpha_natAdd {m κ : ℕ} {α : ExplicitAlpha m κ} {t : ℝ}
    {q v : ConfigSpace (m + κ)}
    (hα : DifferentiableAt ℝ (fun u ↦ α t (q, u)) (indepVelProj m κ v)) (μ : Fin κ) :
    velDeriv (liftExplicitAlpha α) t q v (Fin.natAdd m μ) = 0 := by
  rw [velDeriv_def]
  unfold liftExplicitAlpha
  have hcomp : HasFDerivAt (fun u : ConfigSpace (m + κ) ↦ α t (q, indepVelProj m κ u))
      ((fderiv ℝ (fun u ↦ α t (q, u)) (indepVelProj m κ v)).comp (indepVelProj m κ)) v :=
    hα.hasFDerivAt.comp v (indepVelProj m κ).hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, indepVelProj_single_natAdd, map_zero]

lemma velDeriv_explicitConstraint_castAdd {m κ : ℕ} {α : Fin κ → ExplicitAlpha m κ} {ν : Fin κ}
    {t : ℝ} {q v : ConfigSpace (m + κ)}
    (hα : DifferentiableAt ℝ (fun u ↦ α ν t (q, u)) (indepVelProj m κ v)) (r : Fin m) :
    velDeriv (explicitConstraint α ν) t q v (Fin.castAdd κ r) =
      -alphaVelDeriv (α ν) t q (indepVelProj m κ v) r := by
  have hproj : DifferentiableAt ℝ (fun u : ConfigSpace (m + κ) ↦ u (Fin.natAdd m ν)) v :=
    (PiLp.proj 2 (fun _ : Fin (m + κ) ↦ ℝ) (Fin.natAdd m ν)).differentiableAt
  have hlift : DifferentiableAt ℝ (fun u ↦ liftExplicitAlpha (α ν) t (q, u)) v :=
    hα.comp v (indepVelProj m κ).differentiableAt
  have hfun : explicitConstraint α ν =
      fun s p ↦ p.2 (Fin.natAdd m ν) - liftExplicitAlpha (α ν) s p := rfl
  rw [hfun, velDeriv_sub hproj hlift, velDeriv_proj, velDeriv_liftExplicitAlpha_castAdd hα]
  have hne : Fin.castAdd κ r ≠ Fin.natAdd m ν := by
    intro h
    have h1 := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at h1
    omega
  simp [hne]

lemma velDeriv_explicitConstraint_natAdd {m κ : ℕ} {α : Fin κ → ExplicitAlpha m κ} {ν μ : Fin κ}
    {t : ℝ} {q v : ConfigSpace (m + κ)}
    (hα : DifferentiableAt ℝ (fun u ↦ α ν t (q, u)) (indepVelProj m κ v)) :
    velDeriv (explicitConstraint α ν) t q v (Fin.natAdd m μ) = if μ = ν then 1 else 0 := by
  have hproj : DifferentiableAt ℝ (fun u : ConfigSpace (m + κ) ↦ u (Fin.natAdd m ν)) v :=
    (PiLp.proj 2 (fun _ : Fin (m + κ) ↦ ℝ) (Fin.natAdd m ν)).differentiableAt
  have hlift : DifferentiableAt ℝ (fun u ↦ liftExplicitAlpha (α ν) t (q, u)) v :=
    hα.comp v (indepVelProj m κ).differentiableAt
  have hfun : explicitConstraint α ν =
      fun s p ↦ p.2 (Fin.natAdd m ν) - liftExplicitAlpha (α ν) s p := rfl
  rw [hfun, velDeriv_sub hproj hlift, velDeriv_proj,
    velDeriv_liftExplicitAlpha_natAdd hα, sub_zero]
  simp [Fin.natAdd_inj]

/-- Automatic Jacobian regularity of explicit-form constraints
(`\label{gind}` → `\label{constrexpl}`, `transp3arxive.tex:208-221`): whenever `0 < κ` and each
`α_ν` is velocity-differentiable at `(t, q, v_indep)`, the velocity Jacobian of
`explicitConstraint α` contains the `κ × κ` identity block in columns `m + 1, ..., m + κ` and
therefore has maximal rank `κ < m + κ`. -/
theorem isRegularConstraintSystem_explicitConstraint {m κ : ℕ} (hm : 0 < m)
    (α : Fin κ → ExplicitAlpha m κ) (t : ℝ) (q v : ConfigSpace (m + κ))
    (hα : ∀ ν : Fin κ, DifferentiableAt ℝ (fun u ↦ α ν t (q, u)) (indepVelProj m κ v)) :
    IsRegularConstraintSystem (explicitConstraint α) t q v := by
  refine ⟨by omega, ?_⟩
  let B := velJacobian (explicitConstraint α) t q v
  refine le_antisymm (by simpa using Matrix.rank_le_card_height B) ?_
  have hli : LinearIndependent ℝ B.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc ν
    have hcol := congrFun hc (Fin.natAdd m ν)
    simpa [B, velJacobian_apply, velDeriv_explicitConstraint_natAdd (hα _)] using hcol
  have hrank_ge := finrank_span_eq_card hli
  rw [Fintype.card_fin] at hrank_ge
  calc
    κ = Module.finrank ℝ (Submodule.span ℝ (Set.range B.row)) := hrank_ge.symm
    _ ≤ B.rank := by rw [Matrix.rank_eq_finrank_span_row]

lemma coordDeriv_explicitConstraint {m κ : ℕ} {α : Fin κ → ExplicitAlpha m κ} {ν : Fin κ}
    {t : ℝ} {q v : ConfigSpace (m + κ)}
    (hα : DifferentiableAt ℝ (fun x ↦ α ν t (x, indepVelProj m κ v)) q) (i : Fin (m + κ)) :
    coordDeriv (explicitConstraint α ν) t q v i =
      -alphaCoordDeriv (α ν) t q (indepVelProj m κ v) i := by
  have hproj : DifferentiableAt ℝ (fun _ : ConfigSpace (m + κ) ↦ v (Fin.natAdd m ν)) q :=
    differentiableAt_const _
  have hfun : explicitConstraint α ν =
      fun s p ↦ p.2 (Fin.natAdd m ν) - liftExplicitAlpha (α ν) s p := rfl
  rw [hfun, coordDeriv_sub hproj hα, coordDeriv_proj_vel, zero_sub,
    coordDeriv_liftExplicitAlpha]

/-- First formula in `\label{formexpl}` (`transp3arxive.tex:343-349`):
`δ^(c) g_ν = δq_{m+ν} - ∑_{r=1}^m (∂α_ν / ∂v_r) δq_r`. -/
theorem cetaevVar_explicitConstraint {m κ : ℕ} {α : Fin κ → ExplicitAlpha m κ} {ν : Fin κ}
    {t : ℝ} {q v : ConfigSpace (m + κ)}
    (hα : DifferentiableAt ℝ (fun u ↦ α ν t (q, u)) (indepVelProj m κ v))
    (δq : ConfigSpace (m + κ)) :
    cetaevVar (explicitConstraint α ν) t q v δq =
      δq (Fin.natAdd m ν) -
        ∑ r : Fin m, alphaVelDeriv (α ν) t q (indepVelProj m κ v) r * δq (Fin.castAdd κ r) := by
  rw [cetaevVar_def, Fin.sum_univ_add]
  have h1 : (∑ r : Fin m,
      velDeriv (explicitConstraint α ν) t q v (Fin.castAdd κ r) * δq (Fin.castAdd κ r)) =
      -∑ r : Fin m, alphaVelDeriv (α ν) t q (indepVelProj m κ v) r * δq (Fin.castAdd κ r) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [velDeriv_explicitConstraint_castAdd hα, neg_mul]
  have h2 : (∑ μ : Fin κ,
      velDeriv (explicitConstraint α ν) t q v (Fin.natAdd m μ) * δq (Fin.natAdd m μ)) =
      δq (Fin.natAdd m ν) := by
    have hcongr : ∀ μ ∈ (Finset.univ : Finset (Fin κ)),
        velDeriv (explicitConstraint α ν) t q v (Fin.natAdd m μ) * δq (Fin.natAdd m μ) =
          if μ = ν then δq (Fin.natAdd m ν) else 0 := by
      intro μ _
      rw [velDeriv_explicitConstraint_natAdd hα]
      split_ifs with h <;> simp [h]
    rw [Finset.sum_congr rfl hcongr]
    simp
  rw [h1, h2]
  ring

/-- Second formula in `\label{formexpl}` (`transp3arxive.tex:351-354`):
`δ^(v) g_ν = -∑_i (∂α_ν / ∂q_i) δq_i + δv_{m+ν} - ∑_r (∂α_ν / ∂v_r) δv_r`. -/
theorem firstVar_explicitConstraint {m κ : ℕ} {α : Fin κ → ExplicitAlpha m κ} {ν : Fin κ}
    {t : ℝ} {q v : ConfigSpace (m + κ)}
    (hαq : DifferentiableAt ℝ (fun x ↦ α ν t (x, indepVelProj m κ v)) q)
    (hαv : DifferentiableAt ℝ (fun u ↦ α ν t (q, u)) (indepVelProj m κ v))
    (δq δv : ConfigSpace (m + κ)) :
    firstVar (explicitConstraint α ν) t q v δq δv =
      -(∑ i : Fin (m + κ), alphaCoordDeriv (α ν) t q (indepVelProj m κ v) i * δq i) +
        δv (Fin.natAdd m ν) -
        ∑ r : Fin m, alphaVelDeriv (α ν) t q (indepVelProj m κ v) r * δv (Fin.castAdd κ r) := by
  have hvel : (∑ i : Fin (m + κ), velDeriv (explicitConstraint α ν) t q v i * δv i) =
      cetaevVar (explicitConstraint α ν) t q v δv := rfl
  rw [firstVar_def, hvel, cetaevVar_explicitConstraint hαv δv]
  have hcoord : (∑ i : Fin (m + κ), coordDeriv (explicitConstraint α ν) t q v i * δq i) =
      -∑ i : Fin (m + κ), alphaCoordDeriv (α ν) t q (indepVelProj m κ v) i * δq i := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coordDeriv_explicitConstraint hαq, neg_mul]
  rw [hcoord]
  ring

/-- Equivalence `\label{dcdip}` (`transp3arxive.tex:379-382`): `δ^(c) g_ν = 0` iff
`δq_{m+ν} = ∑_r (∂α_ν / ∂v_r) δq_r`. -/
theorem cetaevVar_explicitConstraint_eq_zero_iff {m κ : ℕ} {α : Fin κ → ExplicitAlpha m κ}
    {ν : Fin κ} {t : ℝ} {q v : ConfigSpace (m + κ)}
    (hα : DifferentiableAt ℝ (fun u ↦ α ν t (q, u)) (indepVelProj m κ v))
    (δq : ConfigSpace (m + κ)) :
    cetaevVar (explicitConstraint α ν) t q v δq = 0 ↔
      δq (Fin.natAdd m ν) =
        ∑ r : Fin m, alphaVelDeriv (α ν) t q (indepVelProj m κ v) r * δq (Fin.castAdd κ r) := by
  rw [cetaevVar_explicitConstraint hα, sub_eq_zero]

/-- Equivalence `\label{dvdip}` (`transp3arxive.tex:384-389`): `δ^(v) g_ν = 0` iff
`δv_{m+ν} = ∑_i (∂α_ν / ∂q_i) δq_i + ∑_r (∂α_ν / ∂v_r) δv_r`. -/
theorem firstVar_explicitConstraint_eq_zero_iff {m κ : ℕ} {α : Fin κ → ExplicitAlpha m κ}
    {ν : Fin κ} {t : ℝ} {q v : ConfigSpace (m + κ)}
    (hαq : DifferentiableAt ℝ (fun x ↦ α ν t (x, indepVelProj m κ v)) q)
    (hαv : DifferentiableAt ℝ (fun u ↦ α ν t (q, u)) (indepVelProj m κ v))
    (δq δv : ConfigSpace (m + κ)) :
    firstVar (explicitConstraint α ν) t q v δq δv = 0 ↔
      δv (Fin.natAdd m ν) =
        (∑ i : Fin (m + κ), alphaCoordDeriv (α ν) t q (indepVelProj m κ v) i * δq i) +
          ∑ r : Fin m, alphaVelDeriv (α ν) t q (indepVelProj m κ v) r * δv (Fin.castAdd κ r) := by
  rw [firstVar_explicitConstraint hαq hαv]
  constructor <;> intro h <;> linarith

/-- Third formula in `\label{formexpl}`, independent branch (`transp3arxive.tex:356-357`):
for `r ∈ Fin m`, `𝒟_r g_ν = -𝒟_r α_ν`. -/
theorem lagrangianDeriv_explicitConstraint_indep {m κ : ℕ} {α : Fin κ → ExplicitAlpha m κ}
    {ν : Fin κ} {q : ℝ → ConfigSpace (m + κ)} {t : ℝ}
    (hαq : DifferentiableAt ℝ (fun x ↦ α ν t (x, indepVelProj m κ (deriv q t))) (q t))
    (hαv : ∀ᶠ s in nhds t,
      DifferentiableAt ℝ (fun u ↦ α ν s (q s, u)) (indepVelProj m κ (deriv q s)))
    (r : Fin m) :
    lagrangianDeriv (explicitConstraint α ν) q t (Fin.castAdd κ r) =
      -alphaLagrangianDeriv (α ν) q t r := by
  have hev : (fun s ↦ velDeriv (explicitConstraint α ν) s (q s) (deriv q s) (Fin.castAdd κ r))
      =ᶠ[nhds t] fun s ↦ -(alphaVelDeriv (α ν) s (q s) (indepVelProj m κ (deriv q s)) r) := by
    filter_upwards [hαv] with s hs
    exact velDeriv_explicitConstraint_castAdd hs r
  have hneg : (fun s ↦ -(alphaVelDeriv (α ν) s (q s) (indepVelProj m κ (deriv q s)) r)) =
      -(fun s ↦ alphaVelDeriv (α ν) s (q s) (indepVelProj m κ (deriv q s)) r) := rfl
  rw [lagrangianDeriv_def, hev.deriv_eq, hneg, deriv.neg, coordDeriv_explicitConstraint hαq,
    alphaLagrangianDeriv]
  ring

/-- Third formula in `\label{formexpl}`, dependent branch (`transp3arxive.tex:359-360`):
for `μ ∈ Fin κ`, `𝒟_{m+μ} g_ν = ∂α_ν / ∂q_{m+μ}`. -/
theorem lagrangianDeriv_explicitConstraint_dep {m κ : ℕ} {α : Fin κ → ExplicitAlpha m κ}
    {ν μ : Fin κ} {q : ℝ → ConfigSpace (m + κ)} {t : ℝ}
    (hαq : DifferentiableAt ℝ (fun x ↦ α ν t (x, indepVelProj m κ (deriv q t))) (q t))
    (hαv : ∀ᶠ s in nhds t,
      DifferentiableAt ℝ (fun u ↦ α ν s (q s, u)) (indepVelProj m κ (deriv q s))) :
    lagrangianDeriv (explicitConstraint α ν) q t (Fin.natAdd m μ) =
      alphaCoordDeriv (α ν) t (q t) (indepVelProj m κ (deriv q t)) (Fin.natAdd m μ) := by
  have hev : (fun s ↦ velDeriv (explicitConstraint α ν) s (q s) (deriv q s) (Fin.natAdd m μ))
      =ᶠ[nhds t] fun _ ↦ if μ = ν then (1 : ℝ) else 0 := by
    filter_upwards [hαv] with s hs
    exact velDeriv_explicitConstraint_natAdd hs
  rw [lagrangianDeriv_def, hev.deriv_eq, deriv_const, coordDeriv_explicitConstraint hαq]
  ring

/-- Explicit decomposition of `∑_i 𝒟_i g_ν δq_i` (`\label{formexpl}`):
`∑_i 𝒟_i g_ν δq_i = -∑_r 𝒟_r α_ν δq_r + ∑_μ (∂α_ν / ∂q_{m+μ}) δq_{m+μ}`. -/
theorem sum_lagrangianDeriv_explicitConstraint {m κ : ℕ} {α : Fin κ → ExplicitAlpha m κ}
    {ν : Fin κ} {q : ℝ → ConfigSpace (m + κ)} {t : ℝ}
    (hαq : DifferentiableAt ℝ (fun x ↦ α ν t (x, indepVelProj m κ (deriv q t))) (q t))
    (hαv : ∀ᶠ s in nhds t,
      DifferentiableAt ℝ (fun u ↦ α ν s (q s, u)) (indepVelProj m κ (deriv q s)))
    (δq : ConfigSpace (m + κ)) :
    (∑ i : Fin (m + κ), lagrangianDeriv (explicitConstraint α ν) q t i * δq i) =
      -(∑ r : Fin m, alphaLagrangianDeriv (α ν) q t r * δq (Fin.castAdd κ r)) +
        ∑ μ : Fin κ,
          alphaCoordDeriv (α ν) t (q t) (indepVelProj m κ (deriv q t)) (Fin.natAdd m μ) *
            δq (Fin.natAdd m μ) := by
  rw [Fin.sum_univ_add]
  have h1 : (∑ r : Fin m,
      lagrangianDeriv (explicitConstraint α ν) q t (Fin.castAdd κ r) * δq (Fin.castAdd κ r)) =
      -∑ r : Fin m, alphaLagrangianDeriv (α ν) q t r * δq (Fin.castAdd κ r) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [lagrangianDeriv_explicitConstraint_indep hαq hαv r, neg_mul]
  have h2 : (∑ μ : Fin κ,
      lagrangianDeriv (explicitConstraint α ν) q t (Fin.natAdd m μ) * δq (Fin.natAdd m μ)) =
      ∑ μ : Fin κ,
        alphaCoordDeriv (α ν) t (q t) (indepVelProj m κ (deriv q t)) (Fin.natAdd m μ) *
          δq (Fin.natAdd m μ) := by
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [lagrangianDeriv_explicitConstraint_dep hαq hαv]
  rw [h1, h2]

/-- **Explicit-Form Transpositional Rule** (`\label{transpruleexpl}`, `transp3arxive.tex:370-376`,
with the typographical index `m+ν` repaired to `m+μ` in the final sum):
`δ^(v) g_ν - d/dt (δ^(c) g_ν) = (δv_{m+ν} - d/dt δq_{m+ν}) - ∑_r (∂α_ν/∂v_r)(δv_r - d/dt δq_r)`
`+ ∑_r (𝒟_r α_ν) δq_r - ∑_μ (∂α_ν / ∂q_{m+μ}) δq_{m+μ}`. -/
theorem transpositional_rule_explicitConstraint {m κ : ℕ} (α : Fin κ → ExplicitAlpha m κ)
    (ν : Fin κ) (q δq δv : ℝ → ConfigSpace (m + κ)) (t : ℝ)
    (hαq : DifferentiableAt ℝ (fun x ↦ α ν t (x, indepVelProj m κ (deriv q t))) (q t))
    (hαv : ∀ᶠ s in nhds t,
      DifferentiableAt ℝ (fun u ↦ α ν s (q s, u)) (indepVelProj m κ (deriv q s)))
    (hMom : ∀ r : Fin m,
      DifferentiableAt ℝ (fun s ↦ alphaVelDeriv (α ν) s (q s) (indepVelProj m κ (deriv q s)) r) t)
    (hδq : DifferentiableAt ℝ δq t) :
    firstVar (explicitConstraint α ν) t (q t) (deriv q t) (δq t) (δv t) -
        deriv (fun s ↦ cetaevVar (explicitConstraint α ν) s (q s) (deriv q s) (δq s)) t =
      (δv t (Fin.natAdd m ν) - deriv (fun s ↦ δq s (Fin.natAdd m ν)) t) -
        (∑ r : Fin m, alphaVelDeriv (α ν) t (q t) (indepVelProj m κ (deriv q t)) r *
          (δv t (Fin.castAdd κ r) - deriv (fun s ↦ δq s (Fin.castAdd κ r)) t)) +
        (∑ r : Fin m, alphaLagrangianDeriv (α ν) q t r * δq t (Fin.castAdd κ r)) -
        ∑ μ : Fin κ,
          alphaCoordDeriv (α ν) t (q t) (indepVelProj m κ (deriv q t)) (Fin.natAdd m μ) *
            δq t (Fin.natAdd m μ) := by
  have hMom_full : ∀ i : Fin (m + κ),
      DifferentiableAt ℝ (fun s ↦ velDeriv (explicitConstraint α ν) s (q s) (deriv q s) i) t := by
    intro i
    refine Fin.addCases (fun r ↦ ?_) (fun μ ↦ ?_) i
    · have hev : (fun s ↦ velDeriv (explicitConstraint α ν) s (q s) (deriv q s) (Fin.castAdd κ r))
          =ᶠ[nhds t] fun s ↦ -alphaVelDeriv (α ν) s (q s) (indepVelProj m κ (deriv q s)) r := by
        filter_upwards [hαv] with s hs
        exact velDeriv_explicitConstraint_castAdd hs r
      exact (hMom r).neg.congr_of_eventuallyEq hev
    · have hev : (fun s ↦ velDeriv (explicitConstraint α ν) s (q s) (deriv q s) (Fin.natAdd m μ))
          =ᶠ[nhds t] fun _ ↦ if μ = ν then (1 : ℝ) else 0 := by
        filter_upwards [hαv] with s hs
        exact velDeriv_explicitConstraint_natAdd hs
      exact (differentiableAt_const _).congr_of_eventuallyEq hev
  rw [transpositional_rule (explicitConstraint α ν) q δq δv t hMom_full hδq,
    sum_lagrangianDeriv_explicitConstraint hαq hαv (δq t)]
  have hαv_t : DifferentiableAt ℝ (fun u ↦ α ν t (q t, u)) (indepVelProj m κ (deriv q t)) :=
    hαv.self_of_nhds
  have htr : (∑ i : Fin (m + κ), velDeriv (explicitConstraint α ν) t (q t) (deriv q t) i *
        (δv t i - deriv (fun s ↦ δq s i) t)) =
      (δv t (Fin.natAdd m ν) - deriv (fun s ↦ δq s (Fin.natAdd m ν)) t) -
        ∑ r : Fin m, alphaVelDeriv (α ν) t (q t) (indepVelProj m κ (deriv q t)) r *
          (δv t (Fin.castAdd κ r) - deriv (fun s ↦ δq s (Fin.castAdd κ r)) t) := by
    let w : ConfigSpace (m + κ) := WithLp.toLp 2 fun i ↦ δv t i - deriv (fun s ↦ δq s i) t
    simpa [cetaevVar_def, w] using cetaevVar_explicitConstraint hαv_t w
  rw [htr]
  ring

/-! ### 1.5 Equations of Motion & Time-Integral Variational Principles (§1.3) -/

/-- The subspace `𝒲 = span {∇_v g_1, ..., ∇_v g_κ} ≤ ℝ^n` generated by the velocity gradients of
the constraint functions (`transp3arxive.tex:409`). -/
noncomputable def constraintVelSpan {n κ : ℕ} (g : Fin κ → StateFunc n) (t : ℝ)
    (q v : ConfigSpace n) : Submodule ℝ (ConfigSpace n) :=
  Submodule.span ℝ (Set.range fun ν : Fin κ ↦ velGrad (g ν) t q v)

/-- The Četaev virtual displacement subspace `𝒲^⊥ ≤ ℝ^n` consisting of all vectors `δq` satisfying
`δ^(c) g_ν = 0` for all `ν` (`transp3arxive.tex:409`, `\label{w}`). -/
noncomputable def cetaevSubspace {n κ : ℕ} (g : Fin κ → StateFunc n) (t : ℝ)
    (q v : ConfigSpace n) : Submodule ℝ (ConfigSpace n) :=
  (constraintVelSpan g t q v)ᗮ

/-- Membership in `cetaevSubspace` is equivalent to the Četaev condition `δ^(c) g_ν = 0` for all
`ν ∈ Fin κ`. -/
@[simp]
theorem mem_cetaevSubspace_iff {n κ : ℕ} {g : Fin κ → StateFunc n} {t : ℝ}
    {q v δq : ConfigSpace n} :
    δq ∈ cetaevSubspace g t q v ↔ ∀ ν : Fin κ, cetaevVar (g ν) t q v δq = 0 := by
  rw [cetaevSubspace, constraintVelSpan, Submodule.mem_orthogonal]
  constructor
  · intro h ν
    rw [cetaevVar_eq_inner]
    exact h (velGrad (g ν) t q v) (Submodule.subset_span ⟨ν, rfl⟩)
  · intro h w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨ν, rfl⟩
      rw [← cetaevVar_eq_inner]
      exact h ν
    · simp
    · intro x y _ _ hx hy
      rw [inner_add_left, hx, hy, add_zero]
    · intro c x _ hx
      rw [inner_smul_left, hx, mul_zero]

/-- Dimension of `𝒲` under regularity (`transp3arxive.tex:409`): `finrank ℝ 𝒲 = κ`. -/
theorem finrank_constraintVelSpan {n κ : ℕ} {g : Fin κ → StateFunc n} {t : ℝ}
    {q v : ConfigSpace n} (hreg : IsRegularConstraintSystem g t q v) :
    Module.finrank ℝ (constraintVelSpan g t q v) = κ :=
  (finrank_span_eq_card hreg.linearIndependent_velGrad).trans (Fintype.card_fin κ)

/-- Dimension of the Četaev virtual displacement subspace `𝒲^⊥` under regularity
(`transp3arxive.tex:409`, `\label{w}`): `finrank ℝ 𝒲^⊥ = n - κ`. -/
theorem finrank_cetaevSubspace {n κ : ℕ} {g : Fin κ → StateFunc n} {t : ℝ}
    {q v : ConfigSpace n} (hreg : IsRegularConstraintSystem g t q v) :
    Module.finrank ℝ (cetaevSubspace g t q v) = n - κ := by
  have hsum := Submodule.finrank_add_finrank_orthogonal (constraintVelSpan g t q v)
  rw [finrank_constraintVelSpan hreg, finrank_euclideanSpace_fin] at hsum
  change κ + Module.finrank ℝ (cetaevSubspace g t q v) = n at hsum
  omega

/-- **d'Alembert–Lagrange Multiplier Theorem** (`\label{dal}` → `\label{eqmotodc}`,
`transp3arxive.tex:401-417`): if the d'Alembert principle `∑_i (𝒟_i L) δq_i = 0` holds for every
virtual displacement `δq` satisfying the Četaev condition `δ^(c) g_ν = 0`, then there exist
Lagrange multipliers `μ_1, ..., μ_κ ∈ ℝ` (unique when the constraints are regular) such that
`𝒟_i L = ∑_ν μ_ν (∂g_ν / ∂v_i)` for every `i = 1, ..., n`. -/
theorem dalembert_implies_lagrange_multipliers {n κ : ℕ} (L : StateFunc n)
    (g : Fin κ → StateFunc n) (q : ℝ → ConfigSpace n) (t : ℝ)
    (hdal : ∀ δq : ConfigSpace n,
      (∀ ν : Fin κ, cetaevVar (g ν) t (q t) (deriv q t) δq = 0) →
        ∑ i : Fin n, lagrangianDeriv L q t i * δq i = 0) :
    ∃ μ : Fin κ → ℝ, ∀ i : Fin n,
      lagrangianDeriv L q t i = ∑ ν : Fin κ, μ ν * velDeriv (g ν) t (q t) (deriv q t) i := by
  let DL : ConfigSpace n := WithLp.toLp 2 fun i ↦ lagrangianDeriv L q t i
  have hmem_orth : DL ∈ (cetaevSubspace g t (q t) (deriv q t))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro δq hδq
    rw [mem_cetaevSubspace_iff] at hδq
    simpa [DL, PiLp.inner_apply, mul_comm] using hdal δq hδq
  have hmem_span : DL ∈ constraintVelSpan g t (q t) (deriv q t) := by
    simpa [cetaevSubspace, Submodule.orthogonal_orthogonal] using hmem_orth
  rw [constraintVelSpan, Submodule.mem_span_range_iff_exists_fun] at hmem_span
  rcases hmem_span with ⟨μ, hμ⟩
  refine ⟨μ, fun i ↦ ?_⟩
  have hi := congrArg (fun x : ConfigSpace n ↦ x i) hμ.symm
  simpa [DL, Finset.sum_apply] using hi

/-- Uniqueness of the d'Alembert–Lagrange multipliers `μ_ν` in `\label{eqmotodc}` under the
regularity condition `\label{gind}`. -/
theorem dalembert_multipliers_unique {n κ : ℕ} {g : Fin κ → StateFunc n}
    {t : ℝ} {q v : ConfigSpace n} (hreg : IsRegularConstraintSystem g t q v)
    {μ₁ μ₂ : Fin κ → ℝ}
    (h : ∀ i : Fin n,
      (∑ ν : Fin κ, μ₁ ν * velDeriv (g ν) t q v i) =
        ∑ ν : Fin κ, μ₂ ν * velDeriv (g ν) t q v i) :
    μ₁ = μ₂ := by
  have hcomb : ∑ ν : Fin κ, μ₁ ν • velGrad (g ν) t q v =
      ∑ ν : Fin κ, μ₂ ν • velGrad (g ν) t q v := by
    ext i
    simpa using h i
  exact Fintype.linearIndependent_iff.mp hreg.linearIndependent_velGrad (μ₁ - μ₂) (by
    simp [sub_smul, Finset.sum_sub_distrib, sub_eq_zero.mpr hcomb]) |> fun h0 ↦
      funext fun ν ↦ sub_eq_zero.mp (h0 ν)

/-- **Hamilton–Suslov Integration-by-Parts Identity** (Remark 1, `\label{sa}` from `\label{dal}`,
`transp3arxive.tex:450-461`): if the variations `δq` vanish at the endpoints `t₀` and `t₁`, then
integrating the d'Alembert expression `∑_i (𝒟_i L) δq_i` over `[t₀, t₁]` yields the negative of the
Hamilton–Suslov integrand `δ^(v) L - ∑_i (∂L / ∂v_i)(δv_i - d/dt δq_i)`. -/
theorem hamilton_suslov_integration_by_parts {n : ℕ} (L : StateFunc n)
    (q δq δv : ℝ → ConfigSpace n) (t₀ t₁ : ℝ)
    (hMom : ∀ i : Fin n, ∀ t ∈ Set.uIcc t₀ t₁,
      DifferentiableAt ℝ (fun s ↦ velDeriv L s (q s) (deriv q s) i) t)
    (hδq : ∀ t ∈ Set.uIcc t₀ t₁, DifferentiableAt ℝ δq t)
    (hIntCetaev : IntervalIntegrable
      (fun t ↦ deriv (fun s ↦ cetaevVar L s (q s) (deriv q s) (δq s)) t)
      MeasureTheory.volume t₀ t₁)
    (hIntHS : IntervalIntegrable
      (fun t ↦ firstVar L t (q t) (deriv q t) (δq t) (δv t) -
        ∑ i : Fin n, velDeriv L t (q t) (deriv q t) i *
          (δv t i - deriv (fun s ↦ δq s i) t))
      MeasureTheory.volume t₀ t₁)
    (ht₀ : δq t₀ = 0) (ht₁ : δq t₁ = 0) :
    (∫ t in t₀..t₁, ∑ i : Fin n, lagrangianDeriv L q t i * δq t i) =
      -(∫ t in t₀..t₁, (firstVar L t (q t) (deriv q t) (δq t) (δv t) -
          ∑ i : Fin n, velDeriv L t (q t) (deriv q t) i *
            (δv t i - deriv (fun s ↦ δq s i) t))) := by
  have hDiffCetaev : ∀ t ∈ Set.uIcc t₀ t₁,
      DifferentiableAt ℝ (fun s ↦ cetaevVar L s (q s) (deriv q s) (δq s)) t := by
    intro t ht
    simp_rw [cetaevVar_def]
    refine DifferentiableAt.fun_sum fun i _ ↦ (hMom i t ht).mul ?_
    exact ((PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t
      (hδq t ht).hasDerivAt).differentiableAt
  have hFTC : (∫ t in t₀..t₁, deriv (fun s ↦ cetaevVar L s (q s) (deriv q s) (δq s)) t) =
      cetaevVar L t₁ (q t₁) (deriv q t₁) (δq t₁) -
        cetaevVar L t₀ (q t₀) (deriv q t₀) (δq t₀) :=
    intervalIntegral.integral_deriv_eq_sub hDiffCetaev hIntCetaev
  rw [ht₀, ht₁, cetaevVar_zero_right, cetaevVar_zero_right, sub_zero] at hFTC
  have hPointwise : Set.EqOn
      (fun t ↦ ∑ i : Fin n, lagrangianDeriv L q t i * δq t i)
      (fun t ↦ deriv (fun s ↦ cetaevVar L s (q s) (deriv q s) (δq s)) t -
        (firstVar L t (q t) (deriv q t) (δq t) (δv t) -
          ∑ i : Fin n, velDeriv L t (q t) (deriv q t) i *
            (δv t i - deriv (fun s ↦ δq s i) t)))
      (Set.uIcc t₀ t₁) := by
    intro t ht
    have htr := transpositional_rule L q δq δv t (fun i ↦ hMom i t ht) (hδq t ht)
    linarith
  rw [intervalIntegral.integral_congr hPointwise,
    intervalIntegral.integral_sub hIntCetaev hIntHS, hFTC, zero_sub]

/-- Constrained (augmented) Lagrangian
`ℒ_R(t, q, v) = ℒ(t, q, v) + ∑_{ν=1}^κ λ_ν(t) g_ν(t, q, v)` (`transp3arxive.tex:484-485`). -/
noncomputable def constrainedLagrangian {n κ : ℕ} (L : StateFunc n) (g : Fin κ → StateFunc n)
    (lam : ℝ → Fin κ → ℝ) : StateFunc n :=
  fun t p ↦ L t p + ∑ ν : Fin κ, lam t ν * g ν t p

lemma constrainedLagrangian_def {n κ : ℕ} (L : StateFunc n) (g : Fin κ → StateFunc n)
    (lam : ℝ → Fin κ → ℝ) (t : ℝ) (p : ConfigSpace n × ConfigSpace n) :
    constrainedLagrangian L g lam t p = L t p + ∑ ν : Fin κ, lam t ν * g ν t p :=
  rfl

/-- Bridge to `TauCeti.lagrangianAction` (`\label{hsp}`, `transp3arxive.tex:433-437`):
the vakonomic action functional is the `TauCeti.lagrangianAction` of `constrainedLagrangian`. -/
lemma vakonomicAction_eq_lagrangianAction {n κ : ℕ} (L : StateFunc n) (g : Fin κ → StateFunc n)
    (lam : ℝ → Fin κ → ℝ) (q : ℝ → ConfigSpace n) (t₀ t₁ : ℝ) :
    TauCeti.lagrangianAction (constrainedLagrangian L g lam) q t₀ t₁ =
      ∫ t in t₀..t₁, (L t (q t, deriv q t) + ∑ ν : Fin κ, lam t ν * g ν t (q t, deriv q t)) := by
  rw [TauCeti.lagrangianAction_def]
  rfl

/-- Modified vakonomic left-hand side `𝒟_i ℒ_R - ∑_{j=1}^n W_{j, i} (∂ℒ_R / ∂v_j)`
(`\label{eqllibre}`, `transp3arxive.tex:480-483`). -/
noncomputable def modifiedVakonomicLHS {n κ : ℕ} (L : StateFunc n) (g : Fin κ → StateFunc n)
    (lam : ℝ → Fin κ → ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (q : ℝ → ConfigSpace n) (t : ℝ)
    (i : Fin n) : ℝ :=
  lagrangianDeriv (constrainedLagrangian L g lam) q t i -
    ∑ j : Fin n, W j i * velDeriv (constrainedLagrangian L g lam) t (q t) (deriv q t) j

/-- Variational derivation of the modified vakonomic operator `\label{eqllibre}`
(`transp3arxive.tex:474-483`): when the transpositional discrepancy satisfies
`δv_i - d/dt δq_i = ∑_j W_{i,j} δq_j` (`\label{tra}`) and `δq` vanishes at `t₀` and `t₁`, the
time integral of the frozen-time variation `δ^(v) ℒ_R` equals
`-∫_{t₀}^{t₁} ∑_i (𝒟_i ℒ_R - ∑_j W_{j,i} ∂ℒ_R/∂v_j) δq_i dt`. -/
theorem vakonomic_firstVar_integral_eq_modifiedVakonomic {n κ : ℕ} (L : StateFunc n)
    (g : Fin κ → StateFunc n) (lam : ℝ → Fin κ → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (q δq δv : ℝ → ConfigSpace n) (t₀ t₁ : ℝ)
    (hMom : ∀ i : Fin n, ∀ t ∈ Set.uIcc t₀ t₁,
      DifferentiableAt ℝ (fun s ↦ velDeriv (constrainedLagrangian L g lam) s (q s) (deriv q s) i) t)
    (hδq : ∀ t ∈ Set.uIcc t₀ t₁, DifferentiableAt ℝ δq t)
    (hC : ∀ t ∈ Set.uIcc t₀ t₁, ∀ i : Fin n,
      δv t i - deriv (fun s ↦ δq s i) t = ∑ j : Fin n, W i j * δq t j)
    (hIntCetaev : IntervalIntegrable
      (fun t ↦
        deriv (fun s ↦ cetaevVar (constrainedLagrangian L g lam) s (q s) (deriv q s) (δq s)) t)
      MeasureTheory.volume t₀ t₁)
    (hIntMod : IntervalIntegrable
      (fun t ↦ ∑ i : Fin n, modifiedVakonomicLHS L g lam W q t i * δq t i)
      MeasureTheory.volume t₀ t₁)
    (ht₀ : δq t₀ = 0) (ht₁ : δq t₁ = 0) :
    (∫ t in t₀..t₁,
        firstVar (constrainedLagrangian L g lam) t (q t) (deriv q t) (δq t) (δv t)) =
      -(∫ t in t₀..t₁, ∑ i : Fin n, modifiedVakonomicLHS L g lam W q t i * δq t i) := by
  let LR := constrainedLagrangian L g lam
  have hDiffCetaev : ∀ t ∈ Set.uIcc t₀ t₁,
      DifferentiableAt ℝ (fun s ↦ cetaevVar LR s (q s) (deriv q s) (δq s)) t := by
    intro t ht
    simp_rw [cetaevVar_def]
    refine DifferentiableAt.fun_sum fun i _ ↦ (hMom i t ht).mul ?_
    exact ((PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t
      (hδq t ht).hasDerivAt).differentiableAt
  have hFTC : (∫ t in t₀..t₁, deriv (fun s ↦ cetaevVar LR s (q s) (deriv q s) (δq s)) t) = 0 := by
    rw [intervalIntegral.integral_deriv_eq_sub hDiffCetaev hIntCetaev,
      ht₀, ht₁, cetaevVar_zero_right, cetaevVar_zero_right, sub_zero]
  have hPointwise : Set.EqOn
      (fun t ↦ firstVar LR t (q t) (deriv q t) (δq t) (δv t))
      (fun t ↦ deriv (fun s ↦ cetaevVar LR s (q s) (deriv q s) (δq s)) t -
        ∑ i : Fin n, modifiedVakonomicLHS L g lam W q t i * δq t i)
      (Set.uIcc t₀ t₁) := by
    intro t ht
    have htr := transpositional_rule LR q δq δv t (fun i ↦ hMom i t ht) (hδq t ht)
    have hW : (∑ i : Fin n, velDeriv LR t (q t) (deriv q t) i *
          (δv t i - deriv (fun s ↦ δq s i) t)) =
        ∑ i : Fin n, (∑ j : Fin n, W j i * velDeriv LR t (q t) (deriv q t) j) * δq t i := by
      calc
        (∑ i : Fin n, velDeriv LR t (q t) (deriv q t) i *
            (δv t i - deriv (fun s ↦ δq s i) t))
          = ∑ i : Fin n, velDeriv LR t (q t) (deriv q t) i * ∑ j : Fin n, W i j * δq t j :=
              Finset.sum_congr rfl fun i _ ↦ by rw [hC t ht i]
        _ = ∑ j : Fin n,
              (∑ i : Fin n, W i j * velDeriv LR t (q t) (deriv q t) i) * δq t j := by
              simp_rw [Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
              ring
    have hmod : (∑ i : Fin n, modifiedVakonomicLHS L g lam W q t i * δq t i) =
        (∑ i : Fin n, lagrangianDeriv LR q t i * δq t i) -
          ∑ i : Fin n, (∑ j : Fin n, W j i * velDeriv LR t (q t) (deriv q t) j) * δq t i := by
      simp only [modifiedVakonomicLHS, sub_mul, Finset.sum_sub_distrib, LR]
    linarith
  rw [intervalIntegral.integral_congr hPointwise,
    intervalIntegral.integral_sub hIntCetaev hIntMod, hFTC, zero_sub]

lemma coordDeriv_constrainedLagrangian {n κ : ℕ} {L : StateFunc n} {g : Fin κ → StateFunc n}
    {lam : ℝ → Fin κ → ℝ} {t : ℝ} {q v : ConfigSpace n}
    (hL : DifferentiableAt ℝ (fun x ↦ L t (x, v)) q)
    (hg : ∀ ν, DifferentiableAt ℝ (fun x ↦ g ν t (x, v)) q) (i : Fin n) :
    coordDeriv (constrainedLagrangian L g lam) t q v i =
      coordDeriv L t q v i + ∑ ν : Fin κ, lam t ν * coordDeriv (g ν) t q v i := by
  have hsum_diff : DifferentiableAt ℝ (fun x ↦ ∑ ν : Fin κ, lam t ν * g ν t (x, v)) q :=
    DifferentiableAt.fun_sum fun ν _ ↦ (hg ν).const_mul (lam t ν)
  have hfun : constrainedLagrangian L g lam =
      fun r p ↦ L r p + ∑ ν : Fin κ, lam r ν * g ν r p := rfl
  rw [hfun, coordDeriv_add hL hsum_diff]
  congr 1
  have h1 := coordDeriv_sum Finset.univ (fun ν s p ↦ lam s ν * g ν s p) t q v
    (fun ν _ ↦ (hg ν).const_mul (lam t ν)) i
  rw [h1]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  exact coordDeriv_const_mul (lam t ν) (hg ν) i

lemma velDeriv_constrainedLagrangian {n κ : ℕ} {L : StateFunc n} {g : Fin κ → StateFunc n}
    {lam : ℝ → Fin κ → ℝ} {t : ℝ} {q v : ConfigSpace n}
    (hL : DifferentiableAt ℝ (fun u ↦ L t (q, u)) v)
    (hg : ∀ ν, DifferentiableAt ℝ (fun u ↦ g ν t (q, u)) v) (i : Fin n) :
    velDeriv (constrainedLagrangian L g lam) t q v i =
      velDeriv L t q v i + ∑ ν : Fin κ, lam t ν * velDeriv (g ν) t q v i := by
  have hsum_diff : DifferentiableAt ℝ (fun u ↦ ∑ ν : Fin κ, lam t ν * g ν t (q, u)) v :=
    DifferentiableAt.fun_sum fun ν _ ↦ (hg ν).const_mul (lam t ν)
  have hfun : constrainedLagrangian L g lam =
      fun r p ↦ L r p + ∑ ν : Fin κ, lam r ν * g ν r p := rfl
  rw [hfun, velDeriv_add hL hsum_diff]
  congr 1
  have h1 := velDeriv_sum Finset.univ (fun ν s p ↦ lam s ν * g ν s p) t q v
    (fun ν _ ↦ (hg ν).const_mul (lam t ν)) i
  rw [h1]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  exact velDeriv_const_mul (lam t ν) (hg ν) i

/-- Expansion of `𝒟_i ℒ_R` into `𝒟_i ℒ` and multiplier terms:
`𝒟_i ℒ_R = 𝒟_i ℒ + ∑_ν (λ_ν 𝒟_i g_ν + λ'_ν (∂g_ν / ∂v_i))`. -/
theorem lagrangianDeriv_constrainedLagrangian {n κ : ℕ} {L : StateFunc n}
    {g : Fin κ → StateFunc n} {lam : ℝ → Fin κ → ℝ} {q : ℝ → ConfigSpace n} {t : ℝ}
    (hLq : DifferentiableAt ℝ (fun x ↦ L t (x, deriv q t)) (q t))
    (hgq : ∀ ν, DifferentiableAt ℝ (fun x ↦ g ν t (x, deriv q t)) (q t))
    (hLv : ∀ᶠ s in nhds t, DifferentiableAt ℝ (fun u ↦ L s (q s, u)) (deriv q s))
    (hgv : ∀ ν, ∀ᶠ s in nhds t, DifferentiableAt ℝ (fun u ↦ g ν s (q s, u)) (deriv q s))
    (hMomL : ∀ i, DifferentiableAt ℝ (fun s ↦ velDeriv L s (q s) (deriv q s) i) t)
    (hMomG : ∀ ν i, DifferentiableAt ℝ (fun s ↦ velDeriv (g ν) s (q s) (deriv q s) i) t)
    (hlam : ∀ ν, DifferentiableAt ℝ (fun s ↦ lam s ν) t) (i : Fin n) :
    lagrangianDeriv (constrainedLagrangian L g lam) q t i =
      lagrangianDeriv L q t i +
        ∑ ν : Fin κ, (lam t ν * lagrangianDeriv (g ν) q t i +
          deriv (fun s ↦ lam s ν) t * velDeriv (g ν) t (q t) (deriv q t) i) := by
  have hev_all : ∀ᶠ s in nhds t, ∀ ν : Fin κ,
      DifferentiableAt ℝ (fun u ↦ g ν s (q s, u)) (deriv q s) :=
    Filter.eventually_all.mpr hgv
  have hev : (fun s ↦ velDeriv (constrainedLagrangian L g lam) s (q s) (deriv q s) i) =ᶠ[nhds t]
      fun s ↦ velDeriv L s (q s) (deriv q s) i +
        ∑ ν : Fin κ, lam s ν * velDeriv (g ν) s (q s) (deriv q s) i := by
    filter_upwards [hLv, hev_all] with s hLs hgs
    exact velDeriv_constrainedLagrangian hLs hgs i
  rw [lagrangianDeriv_def, hev.deriv_eq, coordDeriv_constrainedLagrangian hLq hgq i]
  have hsum_diff : DifferentiableAt ℝ
      (fun s ↦ ∑ ν : Fin κ, lam s ν * velDeriv (g ν) s (q s) (deriv q s) i) t :=
    DifferentiableAt.fun_sum fun ν _ ↦ (hlam ν).mul (hMomG ν i)
  have hderiv_add : deriv (fun s ↦ velDeriv L s (q s) (deriv q s) i +
        ∑ ν : Fin κ, lam s ν * velDeriv (g ν) s (q s) (deriv q s) i) t =
      deriv (fun s ↦ velDeriv L s (q s) (deriv q s) i) t +
        ∑ ν : Fin κ, deriv (fun s ↦ lam s ν * velDeriv (g ν) s (q s) (deriv q s) i) t := by
    have hsum : HasDerivAt (fun s ↦ ∑ ν : Fin κ, lam s ν * velDeriv (g ν) s (q s) (deriv q s) i)
        (∑ ν : Fin κ, deriv (fun s ↦ lam s ν * velDeriv (g ν) s (q s) (deriv q s) i) t) t :=
      HasDerivAt.fun_sum fun ν _ ↦ ((hlam ν).mul (hMomG ν i)).hasDerivAt
    exact ((hMomL i).hasDerivAt.add hsum).deriv
  rw [hderiv_add]
  have hprod : (∑ ν : Fin κ, deriv (fun s ↦ lam s ν * velDeriv (g ν) s (q s) (deriv q s) i) t) =
      ∑ ν : Fin κ, (deriv (fun s ↦ lam s ν) t * velDeriv (g ν) t (q t) (deriv q t) i +
        lam t ν * deriv (fun s ↦ velDeriv (g ν) s (q s) (deriv q s) i) t) :=
    Finset.sum_congr rfl fun ν _ ↦ deriv_mul (hlam ν) (hMomG ν i)
  rw [hprod]
  simp only [lagrangianDeriv_def, Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib]
  ring

/-- **Remark 2 (Ray's Vakonomic Equations)** (`\label{eqray}`, `transp3arxive.tex:488-496`):
when `W = 0`, `modifiedVakonomicLHS = 0` is equivalent to Ray's vakonomic equations
`𝒟_i ℒ = ∑_ν (λ_ν (∂g_ν/∂q_i - d/dt ∂g_ν/∂v_i) - λ'_ν ∂g_ν/∂v_i)`, and when constraints are absent
(`κ = 0`) both the d'Alembert–Lagrange equations and Ray's equations reduce to `𝒟_i ℒ = 0`. -/
theorem vakonomic_eom_of_zero_transposition {n κ : ℕ} {L : StateFunc n}
    {g : Fin κ → StateFunc n} {lam : ℝ → Fin κ → ℝ} {q : ℝ → ConfigSpace n} {t : ℝ}
    (hLq : DifferentiableAt ℝ (fun x ↦ L t (x, deriv q t)) (q t))
    (hgq : ∀ ν, DifferentiableAt ℝ (fun x ↦ g ν t (x, deriv q t)) (q t))
    (hLv : ∀ᶠ s in nhds t, DifferentiableAt ℝ (fun u ↦ L s (q s, u)) (deriv q s))
    (hgv : ∀ ν, ∀ᶠ s in nhds t, DifferentiableAt ℝ (fun u ↦ g ν s (q s, u)) (deriv q s))
    (hMomL : ∀ i, DifferentiableAt ℝ (fun s ↦ velDeriv L s (q s) (deriv q s) i) t)
    (hMomG : ∀ ν i, DifferentiableAt ℝ (fun s ↦ velDeriv (g ν) s (q s) (deriv q s) i) t)
    (hlam : ∀ ν, DifferentiableAt ℝ (fun s ↦ lam s ν) t) (i : Fin n) :
    modifiedVakonomicLHS L g lam 0 q t i = 0 ↔
      lagrangianDeriv L q t i =
        ∑ ν : Fin κ, (lam t ν * (coordDeriv (g ν) t (q t) (deriv q t) i -
            deriv (fun s ↦ velDeriv (g ν) s (q s) (deriv q s) i) t) -
          deriv (fun s ↦ lam s ν) t * velDeriv (g ν) t (q t) (deriv q t) i) := by
  simp only [modifiedVakonomicLHS, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
  rw [lagrangianDeriv_constrainedLagrangian hLq hgq hLv hgv hMomL hMomG hlam i]
  simp only [lagrangianDeriv_def]
  have hneg : (∑ ν : Fin κ, (lam t ν * (deriv (fun s ↦ velDeriv (g ν) s (q s) (deriv q s) i) t -
          coordDeriv (g ν) t (q t) (deriv q t) i) +
        deriv (fun s ↦ lam s ν) t * velDeriv (g ν) t (q t) (deriv q t) i)) =
      -∑ ν : Fin κ, (lam t ν * (coordDeriv (g ν) t (q t) (deriv q t) i -
          deriv (fun s ↦ velDeriv (g ν) s (q s) (deriv q s) i) t) -
        deriv (fun s ↦ lam s ν) t * velDeriv (g ν) t (q t) (deriv q t) i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    ring
  rw [hneg]
  constructor <;> intro h <;> linarith

/-- **Modified Vakonomic Reduction under Llibre's Hypothesis** (`\label{llibre2}` →
`\label{eqllibre2}`, `transp3arxive.tex:504-514` — with the extraneous `W_{j,i}` factor
removed per `README.md#formalization-notes` Item 1): if `𝒟_i g_ν - ∑_j W_{j,i} (∂g_ν / ∂v_j) = 0`
holds for all `ν, i`,
then `modifiedVakonomicLHS L g lam W q t i = 0` reduces to
`𝒟_i ℒ - ∑_j W_{j,i} (∂ℒ / ∂v_j) = -∑_ν λ'_ν (∂g_ν / ∂v_i)` (with no `W_{j,i}` factor on the
right-hand side). -/
theorem modified_vakonomic_reduction {n κ : ℕ} {L : StateFunc n}
    {g : Fin κ → StateFunc n} {lam : ℝ → Fin κ → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    {q : ℝ → ConfigSpace n} {t : ℝ}
    (hLq : DifferentiableAt ℝ (fun x ↦ L t (x, deriv q t)) (q t))
    (hgq : ∀ ν, DifferentiableAt ℝ (fun x ↦ g ν t (x, deriv q t)) (q t))
    (hLv : ∀ᶠ s in nhds t, DifferentiableAt ℝ (fun u ↦ L s (q s, u)) (deriv q s))
    (hgv : ∀ ν, ∀ᶠ s in nhds t, DifferentiableAt ℝ (fun u ↦ g ν s (q s, u)) (deriv q s))
    (hMomL : ∀ i, DifferentiableAt ℝ (fun s ↦ velDeriv L s (q s) (deriv q s) i) t)
    (hMomG : ∀ ν i, DifferentiableAt ℝ (fun s ↦ velDeriv (g ν) s (q s) (deriv q s) i) t)
    (hlam : ∀ ν, DifferentiableAt ℝ (fun s ↦ lam s ν) t)
    (hLlibre : ∀ ν i,
      lagrangianDeriv (g ν) q t i -
        ∑ j : Fin n, W j i * velDeriv (g ν) t (q t) (deriv q t) j = 0)
    (i : Fin n) :
    modifiedVakonomicLHS L g lam W q t i = 0 ↔
      lagrangianDeriv L q t i - ∑ j : Fin n, W j i * velDeriv L t (q t) (deriv q t) j =
        -∑ ν : Fin κ, deriv (fun s ↦ lam s ν) t * velDeriv (g ν) t (q t) (deriv q t) i := by
  have hLv_t := hLv.self_of_nhds
  have hgv_t : ∀ ν, DifferentiableAt ℝ (fun u ↦ g ν t (q t, u)) (deriv q t) :=
    fun ν ↦ (hgv ν).self_of_nhds
  rw [modifiedVakonomicLHS,
    lagrangianDeriv_constrainedLagrangian hLq hgq hLv hgv hMomL hMomG hlam i]
  have hvel_sum : (∑ j : Fin n, W j i *
      velDeriv (constrainedLagrangian L g lam) t (q t) (deriv q t) j) =
      (∑ j : Fin n, W j i * velDeriv L t (q t) (deriv q t) j) +
        ∑ ν : Fin κ, lam t ν * ∑ j : Fin n, W j i * velDeriv (g ν) t (q t) (deriv q t) j := by
    have h1 : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        W j i * velDeriv (constrainedLagrangian L g lam) t (q t) (deriv q t) j =
          W j i * velDeriv L t (q t) (deriv q t) j +
            ∑ ν : Fin κ, lam t ν * (W j i * velDeriv (g ν) t (q t) (deriv q t) j) := by
      intro j _
      rw [velDeriv_constrainedLagrangian hLv_t hgv_t j, mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [← Finset.mul_sum]
  rw [hvel_sum]
  have hcancel : (∑ ν : Fin κ, lam t ν * lagrangianDeriv (g ν) q t i) -
      (∑ ν : Fin κ, lam t ν * ∑ j : Fin n, W j i * velDeriv (g ν) t (q t) (deriv q t) j) = 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun ν _ ↦ ?_
    rw [← mul_sub, hLlibre ν i, mul_zero]
  rw [Finset.sum_add_distrib]
  constructor <;> intro h <;> linarith

/-! ### 1.6 Variational & Commutation Conditions `(A)`, `(B)`, `(AB)`, `(C_0)`, `(C)`, `(C_1)` -/

/-- Condition `(A)` (`\label{abc0}`, `transp3arxive.tex:523-525`): `δ^(c) g_ν = 0` for all `ν`. -/
def SatisfiesConditionA {n κ : ℕ} (g : Fin κ → StateFunc n) (t : ℝ)
    (q v δq : ConfigSpace n) : Prop :=
  ∀ ν : Fin κ, cetaevVar (g ν) t q v δq = 0

@[simp]
lemma satisfiesConditionA_iff {n κ : ℕ} {g : Fin κ → StateFunc n} {t : ℝ}
    {q v δq : ConfigSpace n} :
    SatisfiesConditionA g t q v δq ↔ ∀ ν : Fin κ, cetaevVar (g ν) t q v δq = 0 :=
  Iff.rfl

/-- Condition `(B)` (`\label{abc0}`, `transp3arxive.tex:527-530`): `δ^(v) g_ν = 0` for all `ν`. -/
def SatisfiesConditionB {n κ : ℕ} (g : Fin κ → StateFunc n) (t : ℝ)
    (q v δq δv : ConfigSpace n) : Prop :=
  ∀ ν : Fin κ, firstVar (g ν) t q v δq δv = 0

@[simp]
lemma satisfiesConditionB_iff {n κ : ℕ} {g : Fin κ → StateFunc n} {t : ℝ}
    {q v δq δv : ConfigSpace n} :
    SatisfiesConditionB g t q v δq δv ↔ ∀ ν : Fin κ, firstVar (g ν) t q v δq δv = 0 :=
  Iff.rfl

/-- Combined condition `(AB)` (`transp3arxive.tex:565`): both `(A)` and `(B)` hold at
`(t, q, v)`. -/
def SatisfiesConditionAB {n κ : ℕ} (g : Fin κ → StateFunc n) (t : ℝ)
    (q v δq δv : ConfigSpace n) : Prop :=
  SatisfiesConditionA g t q v δq ∧ SatisfiesConditionB g t q v δq δv

@[simp]
lemma satisfiesConditionAB_iff {n κ : ℕ} {g : Fin κ → StateFunc n} {t : ℝ}
    {q v δq δv : ConfigSpace n} :
    SatisfiesConditionAB g t q v δq δv ↔
      SatisfiesConditionA g t q v δq ∧ SatisfiesConditionB g t q v δq δv :=
  Iff.rfl

/-- Full commutation condition `(C_0)` (`\label{abc0}`, `transp3arxive.tex:532`):
`δv_i - d/dt (δq_i) = 0` for all `i = 1, ..., n` at time `t`. -/
def SatisfiesConditionC0 {n : ℕ} (δq δv : ℝ → ConfigSpace n) (t : ℝ) : Prop :=
  ∀ i : Fin n, δv t i - deriv (fun s ↦ δq s i) t = 0

@[simp]
lemma satisfiesConditionC0_iff {n : ℕ} {δq δv : ℝ → ConfigSpace n} {t : ℝ} :
    SatisfiesConditionC0 δq δv t ↔ ∀ i : Fin n, δv t i - deriv (fun s ↦ δq s i) t = 0 :=
  Iff.rfl

/-- Generalized transpositional assumption `(C)` (`\label{tra}`, `\label{abc0}`,
`transp3arxive.tex:534`): `δv_i - d/dt (δq_i) = ∑_{j=1}^n W_{i, j} δq_j`. -/
def SatisfiesConditionC {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (δq δv : ℝ → ConfigSpace n)
    (t : ℝ) : Prop :=
  ∀ i : Fin n, δv t i - deriv (fun s ↦ δq s i) t = ∑ j : Fin n, W i j * δq t j

@[simp]
lemma satisfiesConditionC_iff {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    {δq δv : ℝ → ConfigSpace n} {t : ℝ} :
    SatisfiesConditionC W δq δv t ↔
      ∀ i : Fin n, δv t i - deriv (fun s ↦ δq s i) t = ∑ j : Fin n, W i j * δq t j :=
  Iff.rfl

/-- Partial commutation condition `(C_1)` (`\label{c1}`, `transp3arxive.tex:539-542`):
`δv_r - d/dt (δq_r) = 0` for all independent variables `r = 1, ..., m`. -/
def SatisfiesConditionC1 {m κ : ℕ} (δq δv : ℝ → ConfigSpace (m + κ)) (t : ℝ) : Prop :=
  ∀ r : Fin m, δv t (Fin.castAdd κ r) - deriv (fun s ↦ δq s (Fin.castAdd κ r)) t = 0

@[simp]
lemma satisfiesConditionC1_iff {m κ : ℕ} {δq δv : ℝ → ConfigSpace (m + κ)} {t : ℝ} :
    SatisfiesConditionC1 δq δv t ↔
      ∀ r : Fin m, δv t (Fin.castAdd κ r) - deriv (fun s ↦ δq s (Fin.castAdd κ r)) t = 0 :=
  Iff.rfl

/-- Reduced transpositional rule under condition `(A)` along the trajectory (`\label{transprulea}`,
`transp3arxive.tex:548-551`). -/
theorem transpositional_rule_of_conditionA {n κ : ℕ} (g : Fin κ → StateFunc n)
    (q δq δv : ℝ → ConfigSpace n) (t : ℝ)
    (hMom : ∀ ν i, DifferentiableAt ℝ (fun s ↦ velDeriv (g ν) s (q s) (deriv q s) i) t)
    (hδq : DifferentiableAt ℝ δq t)
    (hA : ∀ᶠ s in nhds t, SatisfiesConditionA g s (q s) (deriv q s) (δq s)) (ν : Fin κ) :
    firstVar (g ν) t (q t) (deriv q t) (δq t) (δv t) =
      (∑ i : Fin n, velDeriv (g ν) t (q t) (deriv q t) i *
          (δv t i - deriv (fun s ↦ δq s i) t)) -
        ∑ i : Fin n, lagrangianDeriv (g ν) q t i * δq t i := by
  have hev : (fun s ↦ cetaevVar (g ν) s (q s) (deriv q s) (δq s)) =ᶠ[nhds t] fun _ ↦ 0 := by
    filter_upwards [hA] with s hs
    exact hs ν
  have htr := transpositional_rule_constraints g q δq δv t hMom hδq ν
  rw [hev.deriv_eq, deriv_const, sub_zero] at htr
  exact htr

/-- Further reduction `\label{transprulead0}` (`transp3arxive.tex:554-557`) when both `(A)` and
`∑_i (𝒟_i g_ν) δq_i = 0` hold. -/
theorem transpositional_rule_of_conditionA_and_lagrangianSum_zero {n κ : ℕ}
    (g : Fin κ → StateFunc n) (q δq δv : ℝ → ConfigSpace n) (t : ℝ)
    (hMom : ∀ ν i, DifferentiableAt ℝ (fun s ↦ velDeriv (g ν) s (q s) (deriv q s) i) t)
    (hδq : DifferentiableAt ℝ δq t)
    (hA : ∀ᶠ s in nhds t, SatisfiesConditionA g s (q s) (deriv q s) (δq s)) (ν : Fin κ)
    (hD0 : ∑ i : Fin n, lagrangianDeriv (g ν) q t i * δq t i = 0) :
    firstVar (g ν) t (q t) (deriv q t) (δq t) (δv t) =
      ∑ i : Fin n, velDeriv (g ν) t (q t) (deriv q t) i *
        (δv t i - deriv (fun s ↦ δq s i) t) := by
  rw [transpositional_rule_of_conditionA g q δq δv t hMom hδq hA ν, hD0, sub_zero]

/-- **Explicit Regular Constrained-System Example**: exhibits a regular constrained mechanical
system
(`n = 2`, `κ = 1`, `g_0(t, q, v) = v_1`, `L(t, q, v) = (v_0^2 + v_1^2) / 2`) on a non-trivial
trajectory `q(t) = (t, 0)` with non-zero compatible virtual displacement `δq(t) = (1, 0)` and
`δv(t) = 0`, verifying simultaneously that `g_0 = 0`, `IsRegularConstraintSystem`
(`rank B = 1 < 2`), `SatisfiesConditionAB`, `SatisfiesConditionC0`, `finrank ℝ 𝒲^⊥ = 1`, and the
d'Alembert–Lagrange multiplier equation (`μ = 0`). -/
theorem nondegenerate_regular_system_witness :
    ∃ (L : StateFunc 2) (g : Fin 1 → StateFunc 2) (q δq δv : ℝ → ConfigSpace 2),
      (∀ t, g 0 t (q t, deriv q t) = 0) ∧
      IsRegularConstraintSystem g 0 (q 0) (deriv q 0) ∧
      Module.finrank ℝ (cetaevSubspace g 0 (q 0) (deriv q 0)) = 1 ∧
      δq 0 ≠ 0 ∧
      (∀ t, SatisfiesConditionAB g t (q t) (deriv q t) (δq t) (δv t)) ∧
      (∀ t, SatisfiesConditionC0 δq δv t) ∧
      ∃ μ : Fin 1 → ℝ, ∀ i : Fin 2,
        lagrangianDeriv L q 0 i = ∑ ν : Fin 1, μ ν * velDeriv (g ν) 0 (q 0) (deriv q 0) i := by
  let L : StateFunc 2 := fun _ p ↦ (p.2 0 ^ 2 + p.2 1 ^ 2) * (1 / 2 : ℝ)
  let g : Fin 1 → StateFunc 2 := fun _ _ p ↦ p.2 1
  let q : ℝ → ConfigSpace 2 := fun s ↦ EuclideanSpace.single 0 s
  let δq : ℝ → ConfigSpace 2 := fun _ ↦ EuclideanSpace.single 0 1
  let δv : ℝ → ConfigSpace 2 := fun _ ↦ 0
  have hdq : deriv q = fun _ ↦ EuclideanSpace.single 0 1 := by
    have hq_eq : q = fun y : ℝ ↦ y • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      ext y j; fin_cases j <;> simp [q]
    ext s i
    have hq_d : HasDerivAt (fun y : ℝ ↦ y • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        ((1 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) s :=
      (hasDerivAt_id s).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    rw [hq_eq, hq_d.deriv]
    simp
  have hvel_g : ∀ (s : ℝ) (x u : ConfigSpace 2) (i : Fin 2),
      velDeriv (g 0) s x u i = if i = 1 then 1 else 0 :=
    fun s x u i ↦ velDeriv_proj 1 i s x u
  have hcoord_g : ∀ (s : ℝ) (x u : ConfigSpace 2) (i : Fin 2),
      coordDeriv (g 0) s x u i = 0 :=
    fun s x u i ↦ coordDeriv_proj_vel 1 i s x u
  have hreg : IsRegularConstraintSystem g 0 (q 0) (deriv q 0) := by
    refine ⟨by omega, ?_⟩
    let B0 : Matrix (Fin 1) (Fin 2) ℝ :=
      Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 1 then (1 : ℝ) else 0
    have hB : velJacobian g 0 (q 0) (deriv q 0) = B0 := by
      ext ν j
      fin_cases ν
      simp [B0, velJacobian_apply, hvel_g]
    rw [hB]
    refine le_antisymm (Matrix.rank_le_card_height B0) ?_
    have hcol1 : B0.col 1 = fun _ ↦ 1 := by
      ext ν
      simp [B0]
    have hli : LinearIndependent ℝ (fun _ : Unit ↦ B0.col 1) := by
      rw [hcol1, linearIndependent_unique_iff]
      intro h
      have h0 := congrFun h 0
      norm_num at h0
    have hrank_ge := finrank_span_eq_card hli
    rw [Fintype.card_unit] at hrank_ge
    calc
      1 = Module.finrank ℝ (Submodule.span ℝ (Set.range fun _ : Unit ↦ B0.col 1)) := hrank_ge.symm
      _ ≤ B0.rank := by
          rw [Matrix.rank_eq_finrank_span_cols]
          refine Submodule.finrank_mono (Submodule.span_mono ?_)
          rintro _ ⟨_, rfl⟩
          exact ⟨1, rfl⟩
  have hdim := finrank_cetaevSubspace hreg
  have hdal : ∀ w : ConfigSpace 2,
      (∀ ν : Fin 1, cetaevVar (g ν) 0 (q 0) (deriv q 0) w = 0) →
        ∑ i : Fin 2, lagrangianDeriv L q 0 i * w i = 0 := by
    intro w _
    have hvel_L : ∀ (s : ℝ) (x u : ConfigSpace 2) (i : Fin 2), velDeriv L s x u i = u i := by
      intro s x u i
      let p0 : ConfigSpace 2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
      let p1 : ConfigSpace 2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
      have hfun : (fun z : ConfigSpace 2 ↦ L s (x, z)) =
          fun z ↦ (p0 z * p0 z + p1 z * p1 z) * (1 / 2 : ℝ) := by
        ext z; simp [L, p0, p1, sq]
      have hd0 : HasFDerivAt (fun z : ConfigSpace 2 ↦ p0 z * p0 z) ((2 * p0 u) • p0) u := by
        convert (p0.hasFDerivAt (x := u)).fun_mul (p0.hasFDerivAt (x := u)) using 1
        ext z; simp [two_mul]; ring
      have hd1 : HasFDerivAt (fun z : ConfigSpace 2 ↦ p1 z * p1 z) ((2 * p1 u) • p1) u := by
        convert (p1.hasFDerivAt (x := u)).fun_mul (p1.hasFDerivAt (x := u)) using 1
        ext z; simp [two_mul]; ring
      have hd : HasFDerivAt (fun z : ConfigSpace 2 ↦ (p0 z * p0 z + p1 z * p1 z) * (1 / 2 : ℝ))
          ((1 / 2 : ℝ) • ((2 * p0 u) • p0 + (2 * p1 u) • p1)) u :=
        (hd0.fun_add hd1).mul_const (1 / 2 : ℝ)
      rw [velDeriv_def, hfun, hd.fderiv]
      fin_cases i <;> simp [p0, p1]
    have hDL0 : ∀ i : Fin 2, lagrangianDeriv L q 0 i = 0 := by
      intro i
      rw [lagrangianDeriv_def]
      have hconst : (fun s ↦ velDeriv L s (q s) (deriv q s) i) =
          fun _ ↦ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) i := by
        ext s; simp [hvel_L, hdq]
      have hc0 : coordDeriv L 0 (q 0) (deriv q 0) i = 0 := by simp [coordDeriv_def, L]
      rw [hconst, deriv_const, hc0, sub_zero]
    simp [hDL0]
  refine ⟨L, g, q, δq, δv, ?_, hreg, hdim, ?_, ?_, ?_,
    dalembert_implies_lagrange_multipliers L g q 0 hdal⟩
  · intro t; simp [g, hdq]
  · intro h0
    have h := congrArg (fun x : ConfigSpace 2 ↦ x 0) h0
    simp [δq] at h
  · intro t
    refine ⟨fun ν ↦ ?_, fun ν ↦ ?_⟩
    · fin_cases ν
      rw [cetaevVar_def, Fin.sum_univ_two]
      simp [hvel_g, δq]
    · fin_cases ν
      rw [firstVar_def, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [hvel_g, hcoord_g, δq, δv]
  · intro t i
    simp [δq, δv]

end Papers.arxiv_2506_15729
