module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Werner, Ning Wan, Agnieszka Miedlar,
   "nlKrylov: A Unified Framework for Nonlinear GCR-type Krylov Subspace Methods",
   arXiv:2511.14713, https://arxiv.org/abs/2511.14713. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14713.NonsingularConvergence
public import Mathlib.Analysis.Normed.Operator.Banach

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Projection
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Singular Jacobian Schur-Complement Inverse Expansion (Lemma 1)

Formalizes the setup and Lemma 1 of Section 5.2 of
Werner, Wan, and Międlar on local invertibility and Schur-complement asymptotics of the Jacobian
$J_f(x)$ in a starlike cone neighborhood $W(\rho, \gamma)$ of a singular root $x^*$.

## Main declarations

- `Papers.arxiv_2511_14713.nullSpace`, `Papers.arxiv_2511_14713.rangeSpace`,
  `Papers.arxiv_2511_14713.nullProj`, `Papers.arxiv_2511_14713.rangeProj`: direct-sum
  submodules $\mathcal{N} = \ker J_f(x^*)$ and $\mathcal{X} = \mathrm{ran} J_f(x^*)$ and
  oblique projections $P_{\mathcal{N}}$ and $P_{\mathcal{X}} = I - P_{\mathcal{N}}$.
- `Papers.arxiv_2511_14713.IsSingularRootAssumptions`: Assumption 2.
- `Papers.arxiv_2511_14713.singularCone`: starlike cone neighborhood
  $W(\rho, \gamma) = \{x \in \mathbb{R}^n \mid 0 < \|\tilde{x}\| \le \rho,\,
  \|P_{\mathcal{X}} \tilde{x}\| \le \gamma \|P_{\mathcal{N}} \tilde{x}\|\}$.
- `Papers.arxiv_2511_14713.opA1`, `Papers.arxiv_2511_14713.opB1`,
  `Papers.arxiv_2511_14713.opC1`, `Papers.arxiv_2511_14713.opD1`,
  `Papers.arxiv_2511_14713.opD1Bar`, `Papers.arxiv_2511_14713.hessian_eq_sum_blockOps`:
  block-projected Hessian operators (`\eqref{eq:defA}`–`\eqref{eq:hessiansum}`).
- `Papers.arxiv_2511_14713.opD1OnNull`, `Papers.arxiv_2511_14713.opD1BarOnNull`,
  `Papers.arxiv_2511_14713.opD1InvExt`,
  `Papers.arxiv_2511_14713.singular_jacobian_inverse_expansion`: invertibility of
  $\bar{D}_1(x)$ and $D_1(x)$ on $\mathcal{N}$ and Lemma 1,
  $J_f(x)^{-1} = P_{\mathcal{N}} D_1(x)^{-1} P_{\mathcal{N}} + \mathcal{O}(1)$ on $W(\rho, \gamma)$.

## Source correspondence

Read against `nlKrylov_arxiv.tex` (`arXiv:2511.14713`):

- `\label{ass:singular}`: `nullSpace`, `rangeSpace`, `nullProj`, `rangeProj`,
  `IsSingularRootAssumptions`.
- Starlike cone $W(\rho, \gamma)$ (`nlKrylov_arxiv.tex:727`): `singularCone`.
- `\eqref{eq:defA}`–`\eqref{eq:hessiansum}`: `opA1`, `opB1`, `opC1`, `opD1`, `opD1Bar`,
  `hessian_eq_sum_blockOps`.
- `\label{lem:Jinv}`: `opD1OnNull`, `opD1BarOnNull`, `opD1InvExt`,
  `singular_jacobian_inverse_expansion`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_14713

open Filter Topology
open scoped InnerProductSpace Matrix

section DirectSumProjections

variable {n : ℕ}

/-- Null space $\mathcal{N} = \ker J^*$ of a continuous linear endomorphism $J^*$ on
$\mathbb{R}^n$. -/
def nullSpace (Jstar : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  LinearMap.ker Jstar.toLinearMap

/-- Range space $\mathcal{X} = \mathrm{ran} J^*$ of a continuous linear endomorphism $J^*$ on
$\mathbb{R}^n$. -/
def rangeSpace (Jstar : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  LinearMap.range Jstar.toLinearMap

/-- Oblique continuous linear projection onto $\mathcal{N} = \ker J^*$ parallel to
$\mathcal{X} = \mathrm{ran} J^*$, landing in the subtype $\mathcal{N}$. -/
noncomputable def nullProjOnto
    (Jstar : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hcompl : IsCompl (nullSpace Jstar) (rangeSpace Jstar)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] nullSpace Jstar :=
  ((nullSpace Jstar).projectionOnto (rangeSpace Jstar) hcompl).toContinuousLinearMap

/-- Oblique continuous linear projection $P_{\mathcal{N}} : \mathbb{R}^n \toL \mathbb{R}^n$ onto
$\mathcal{N} = \ker J^*$ parallel to $\mathcal{X} = \mathrm{ran} J^*$. -/
noncomputable def nullProj
    (Jstar : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hcompl : IsCompl (nullSpace Jstar) (rangeSpace Jstar)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((nullSpace Jstar).projection (rangeSpace Jstar) hcompl).toContinuousLinearMap

/-- Oblique continuous linear projection $P_{\mathcal{X}} = I - P_{\mathcal{N}}$ onto
$\mathcal{X} = \mathrm{ran} J^*$ parallel to $\mathcal{N} = \ker J^*$. -/
noncomputable def rangeProj
    (Jstar : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hcompl : IsCompl (nullSpace Jstar) (rangeSpace Jstar)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) - nullProj Jstar hcompl

section ProjectionLemmas

variable (Jstar : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
  (hcompl : IsCompl (nullSpace Jstar) (rangeSpace Jstar))

/-- `nullProj` is the subtype coercion of `nullProjOnto`. -/
@[simp] theorem coe_nullProjOnto_apply (v : EuclideanSpace ℝ (Fin n)) :
    (nullProjOnto Jstar hcompl v : EuclideanSpace ℝ (Fin n)) = nullProj Jstar hcompl v := rfl

/-- `nullProj` evaluates via `Submodule.projection`. -/
theorem nullProj_apply (v : EuclideanSpace ℝ (Fin n)) :
    nullProj Jstar hcompl v = (nullSpace Jstar).projection (rangeSpace Jstar) hcompl v := rfl

/-- `rangeProj` evaluates as `v - nullProj Jstar hcompl v`. -/
theorem rangeProj_apply (v : EuclideanSpace ℝ (Fin n)) :
    rangeProj Jstar hcompl v = v - nullProj Jstar hcompl v := rfl

/-- `rangeProj` equals the complementary projection onto `rangeSpace Jstar` along
`nullSpace Jstar`. -/
theorem rangeProj_apply_eq_projection (v : EuclideanSpace ℝ (Fin n)) :
    rangeProj Jstar hcompl v = (rangeSpace Jstar).projection (nullSpace Jstar) hcompl.symm v := by
  rw [rangeProj_apply, nullProj_apply, Submodule.projection_eq_self_sub_projection hcompl v]

/-- `nullProj` always lands in `nullSpace Jstar`. -/
@[simp] theorem nullProj_mem_nullSpace (v : EuclideanSpace ℝ (Fin n)) :
    nullProj Jstar hcompl v ∈ nullSpace Jstar :=
  Submodule.projection_apply_mem hcompl v

/-- `rangeProj` always lands in `rangeSpace Jstar`. -/
@[simp] theorem rangeProj_mem_rangeSpace (v : EuclideanSpace ℝ (Fin n)) :
    rangeProj Jstar hcompl v ∈ rangeSpace Jstar := by
  rw [rangeProj_apply_eq_projection]
  exact Submodule.projection_apply_mem hcompl.symm v

/-- `nullProj` fixes elements of `nullSpace Jstar`. -/
theorem nullProj_apply_of_mem_nullSpace {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ nullSpace Jstar) :
    nullProj Jstar hcompl v = v :=
  Submodule.projection_apply_of_mem_left hcompl hv

/-- `nullProj` annihilates elements of `rangeSpace Jstar`. -/
theorem nullProj_apply_of_mem_rangeSpace {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ rangeSpace Jstar) :
    nullProj Jstar hcompl v = 0 :=
  Submodule.projection_apply_of_mem_right hcompl hv

/-- `rangeProj` fixes elements of `rangeSpace Jstar`. -/
theorem rangeProj_apply_of_mem_rangeSpace {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ rangeSpace Jstar) :
    rangeProj Jstar hcompl v = v := by
  rw [rangeProj_apply, nullProj_apply_of_mem_rangeSpace Jstar hcompl hv, sub_zero]

/-- `rangeProj` annihilates elements of `nullSpace Jstar`. -/
theorem rangeProj_apply_of_mem_nullSpace {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ nullSpace Jstar) :
    rangeProj Jstar hcompl v = 0 := by
  rw [rangeProj_apply, nullProj_apply_of_mem_nullSpace Jstar hcompl hv, sub_self]

/-- Direct-sum decomposition $P_{\mathcal{N}} v + P_{\mathcal{X}} v = v$. -/
@[simp] theorem nullProj_add_rangeProj (v : EuclideanSpace ℝ (Fin n)) :
    nullProj Jstar hcompl v + rangeProj Jstar hcompl v = v := by
  rw [rangeProj_apply, add_sub_cancel]

/-- Direct-sum decomposition $P_{\mathcal{X}} v + P_{\mathcal{N}} v = v$. -/
@[simp] theorem rangeProj_add_nullProj (v : EuclideanSpace ℝ (Fin n)) :
    rangeProj Jstar hcompl v + nullProj Jstar hcompl v = v := by
  rw [add_comm, nullProj_add_rangeProj]

/-- Idempotence $P_{\mathcal{N}} \circ P_{\mathcal{N}} = P_{\mathcal{N}}$. -/
@[simp] theorem nullProj_comp_nullProj :
    (nullProj Jstar hcompl).comp (nullProj Jstar hcompl) = nullProj Jstar hcompl :=
  ContinuousLinearMap.ext fun v ↦
    nullProj_apply_of_mem_nullSpace Jstar hcompl (nullProj_mem_nullSpace Jstar hcompl v)

/-- Pointwise idempotence $P_{\mathcal{N}}(P_{\mathcal{N}} v) = P_{\mathcal{N}} v$. -/
@[simp] theorem nullProj_nullProj_apply (v : EuclideanSpace ℝ (Fin n)) :
    nullProj Jstar hcompl (nullProj Jstar hcompl v) = nullProj Jstar hcompl v :=
  nullProj_apply_of_mem_nullSpace Jstar hcompl (nullProj_mem_nullSpace Jstar hcompl v)

/-- Idempotence $P_{\mathcal{X}} \circ P_{\mathcal{X}} = P_{\mathcal{X}}$. -/
@[simp] theorem rangeProj_comp_rangeProj :
    (rangeProj Jstar hcompl).comp (rangeProj Jstar hcompl) = rangeProj Jstar hcompl :=
  ContinuousLinearMap.ext fun v ↦
    rangeProj_apply_of_mem_rangeSpace Jstar hcompl (rangeProj_mem_rangeSpace Jstar hcompl v)

/-- Pointwise idempotence $P_{\mathcal{X}}(P_{\mathcal{X}} v) = P_{\mathcal{X}} v$. -/
@[simp] theorem rangeProj_rangeProj_apply (v : EuclideanSpace ℝ (Fin n)) :
    rangeProj Jstar hcompl (rangeProj Jstar hcompl v) = rangeProj Jstar hcompl v :=
  rangeProj_apply_of_mem_rangeSpace Jstar hcompl (rangeProj_mem_rangeSpace Jstar hcompl v)

/-- Orthogonality along direct sum: $P_{\mathcal{N}} \circ P_{\mathcal{X}} = 0$. -/
@[simp] theorem nullProj_comp_rangeProj :
    (nullProj Jstar hcompl).comp (rangeProj Jstar hcompl) = 0 :=
  ContinuousLinearMap.ext fun v ↦
    nullProj_apply_of_mem_rangeSpace Jstar hcompl (rangeProj_mem_rangeSpace Jstar hcompl v)

/-- Pointwise annihilation $P_{\mathcal{N}}(P_{\mathcal{X}} v) = 0$. -/
@[simp] theorem nullProj_rangeProj_apply (v : EuclideanSpace ℝ (Fin n)) :
    nullProj Jstar hcompl (rangeProj Jstar hcompl v) = 0 :=
  nullProj_apply_of_mem_rangeSpace Jstar hcompl (rangeProj_mem_rangeSpace Jstar hcompl v)

/-- Orthogonality along direct sum: $P_{\mathcal{X}} \circ P_{\mathcal{N}} = 0$. -/
@[simp] theorem rangeProj_comp_nullProj :
    (rangeProj Jstar hcompl).comp (nullProj Jstar hcompl) = 0 :=
  ContinuousLinearMap.ext fun v ↦
    rangeProj_apply_of_mem_nullSpace Jstar hcompl (nullProj_mem_nullSpace Jstar hcompl v)

/-- Pointwise annihilation $P_{\mathcal{X}}(P_{\mathcal{N}} v) = 0$. -/
@[simp] theorem rangeProj_nullProj_apply (v : EuclideanSpace ℝ (Fin n)) :
    rangeProj Jstar hcompl (nullProj Jstar hcompl v) = 0 :=
  rangeProj_apply_of_mem_nullSpace Jstar hcompl (nullProj_mem_nullSpace Jstar hcompl v)

/-- $J^*(P_{\mathcal{N}} v) = 0$. -/
@[simp] theorem apply_nullProj_eq_zero (v : EuclideanSpace ℝ (Fin n)) :
    Jstar (nullProj Jstar hcompl v) = 0 :=
  LinearMap.mem_ker.mp (nullProj_mem_nullSpace Jstar hcompl v)

/-- $J^*(P_{\mathcal{X}} v) = J^* v$. -/
@[simp] theorem apply_rangeProj_eq (v : EuclideanSpace ℝ (Fin n)) :
    Jstar (rangeProj Jstar hcompl v) = Jstar v := by
  rw [rangeProj_apply, map_sub, apply_nullProj_eq_zero, sub_zero]

/-- $P_{\mathcal{N}}(J^* v) = 0$. -/
@[simp] theorem nullProj_apply_self_eq_zero (v : EuclideanSpace ℝ (Fin n)) :
    nullProj Jstar hcompl (Jstar v) = 0 :=
  nullProj_apply_of_mem_rangeSpace Jstar hcompl ⟨v, rfl⟩

/-- $P_{\mathcal{X}}(J^* v) = J^* v$. -/
@[simp] theorem rangeProj_apply_self_eq (v : EuclideanSpace ℝ (Fin n)) :
    rangeProj Jstar hcompl (Jstar v) = Jstar v :=
  rangeProj_apply_of_mem_rangeSpace Jstar hcompl ⟨v, rfl⟩

end ProjectionLemmas

/-- Because $J^*|_{\mathcal{X}} : \mathcal{X} \to \mathcal{X}$ is bijective, there exists an oblique
pseudoinverse $J_{\mathcal{X}}^+ : \mathbb{R}^n \toL \mathbb{R}^n$ satisfying
$J^* J_{\mathcal{X}}^+ = P_{\mathcal{X}}$, $J_{\mathcal{X}}^+ J^* = P_{\mathcal{X}}$,
$P_{\mathcal{N}} J_{\mathcal{X}}^+ = 0$, and $J_{\mathcal{X}}^+ P_{\mathcal{N}} = 0$. -/
private lemma exists_range_pseudoinverse
    (Jstar : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hcompl : IsCompl (nullSpace Jstar) (rangeSpace Jstar)) :
    ∃ Jplus : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      Jstar.comp Jplus = rangeProj Jstar hcompl ∧
      Jplus.comp Jstar = rangeProj Jstar hcompl ∧
      (nullProj Jstar hcompl).comp Jplus = 0 ∧
      Jplus.comp (nullProj Jstar hcompl) = 0 := by
  let 𝒳 := rangeSpace Jstar
  let resLin : 𝒳 →ₗ[ℝ] 𝒳 :=
    { toFun := fun u ↦ ⟨Jstar u.1, ⟨u.1, rfl⟩⟩
      map_add' := fun u v ↦ Subtype.ext (map_add Jstar u.1 v.1)
      map_smul' := fun c u ↦ Subtype.ext (map_smul Jstar c u.1) }
  have hinj : Function.Injective resLin := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker] at hu
    have hker : u.1 ∈ nullSpace Jstar := LinearMap.mem_ker.mpr (congrArg Subtype.val hu)
    have hdisj : nullSpace Jstar ⊓ rangeSpace Jstar = ⊥ := disjoint_iff.mp hcompl.disjoint
    have hmem : u.1 ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) := hdisj ▸ ⟨hker, u.2⟩
    exact (Submodule.mem_bot _).mpr (Subtype.ext ((Submodule.mem_bot _).mp hmem))
  have hbij : Function.Bijective resLin := ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let eqv : 𝒳 ≃L[ℝ] 𝒳 := (LinearEquiv.ofBijective resLin hbij).toContinuousLinearEquiv
  let projX : EuclideanSpace ℝ (Fin n) →L[ℝ] 𝒳 :=
    (𝒳.projectionOnto (nullSpace Jstar) hcompl.symm).toContinuousLinearMap
  let Jplus : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    𝒳.subtypeL.comp (eqv.symm.toContinuousLinearMap.comp projX)
  refine ⟨Jplus, ?_, ?_, ?_, ?_⟩
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, Jplus, Submodule.coe_subtypeL,
      Submodule.subtype_apply, ContinuousLinearEquiv.coe_coe]
    have hres : Jstar (eqv.symm (projX v) : EuclideanSpace ℝ (Fin n)) =
        (eqv (eqv.symm (projX v)) : EuclideanSpace ℝ (Fin n)) := rfl
    rw [hres, eqv.apply_symm_apply, rangeProj_apply_eq_projection]
    rfl
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, Jplus, Submodule.coe_subtypeL,
      Submodule.subtype_apply, ContinuousLinearEquiv.coe_coe]
    have hproj : projX (Jstar v) =
        eqv ⟨rangeProj Jstar hcompl v, rangeProj_mem_rangeSpace Jstar hcompl v⟩ := by
      apply Subtype.ext
      have h1 : (projX (Jstar v) : EuclideanSpace ℝ (Fin n)) =
          (𝒳.projection (nullSpace Jstar) hcompl.symm) (Jstar v) := rfl
      rw [h1, ← rangeProj_apply_eq_projection Jstar hcompl (Jstar v), rangeProj_apply_self_eq]
      change Jstar v = Jstar (rangeProj Jstar hcompl v)
      rw [apply_rangeProj_eq]
    rw [hproj, eqv.symm_apply_apply]
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, zero_apply, Jplus, Submodule.coe_subtypeL,
      Submodule.subtype_apply, ContinuousLinearEquiv.coe_coe]
    exact nullProj_apply_of_mem_rangeSpace Jstar hcompl (eqv.symm (projX v)).2
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, zero_apply, Jplus, Submodule.coe_subtypeL,
      Submodule.subtype_apply, ContinuousLinearEquiv.coe_coe]
    have hproj0 : projX (nullProj Jstar hcompl v) = 0 := by
      apply Subtype.ext
      have h1 : (projX (nullProj Jstar hcompl v) : EuclideanSpace ℝ (Fin n)) =
          (𝒳.projection (nullSpace Jstar) hcompl.symm) (nullProj Jstar hcompl v) := rfl
      rw [h1, ← rangeProj_apply_eq_projection Jstar hcompl (nullProj Jstar hcompl v),
        rangeProj_nullProj_apply]
      rfl
    rw [hproj0, map_zero, Submodule.coe_zero]

/-- Coercivity of $J^*$ along $\mathcal{X} = \mathrm{ran} J^*$: there exists $C_J > 0$ such
that $\|P_{\mathcal{X}} v\| \le C_J \|J^* v\|$ for every $v \in \mathbb{R}^n$. -/
theorem exists_rangeProj_norm_le
    (Jstar : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hcompl : IsCompl (nullSpace Jstar) (rangeSpace Jstar)) :
    ∃ C_J > 0, ∀ v : EuclideanSpace ℝ (Fin n),
      ‖rangeProj Jstar hcompl v‖ ≤ C_J * ‖Jstar v‖ := by
  obtain ⟨Jplus, _, hJplus_comp, _, _⟩ := exists_range_pseudoinverse Jstar hcompl
  refine ⟨‖Jplus‖ + 1, by linarith [norm_nonneg Jplus], fun v ↦ ?_⟩
  have h1 : rangeProj Jstar hcompl v = Jplus (Jstar v) := by
    rw [← ContinuousLinearMap.comp_apply, hJplus_comp]
  calc ‖rangeProj Jstar hcompl v‖ = ‖Jplus (Jstar v)‖ := by rw [h1]
    _ ≤ ‖Jplus‖ * ‖Jstar v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖Jplus‖ + 1) * ‖Jstar v‖ := by gcongr; linarith

end DirectSumProjections

section SingularAssumptionsAndCone

variable {n : ℕ}

/-- **Assumption 2**: $x^*$ is a root of $f : \mathbb{R}^n \to
\mathbb{R}^n$ whose Jacobian $J_f(x^*)$ has a one-dimensional null space $\mathcal{N} =
\mathrm{span}\{\phi\}$ complemented by its range $\mathcal{X}$, $f$ is twice Lipschitz
continuously differentiable in a neighborhood of $x^*$ with Hessian $H_f(x^*)$, and the quadratic
nondegeneracy condition $P_{\mathcal{N}} H_f(x^*)(\phi, \phi) \ne 0$ holds. -/
structure IsSingularRootAssumptions
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (Hf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n))
    (x_star φ : EuclideanSpace ℝ (Fin n)) : Prop where
  root : f x_star = 0
  nullVec_ne_zero : φ ≠ 0
  ker_eq_span :
    nullSpace (Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x_star)) = Submodule.span ℝ {φ}
  compl_ker_range :
    IsCompl (nullSpace (Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x_star)))
      (rangeSpace (Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x_star)))
  twice_lipschitz_diff :
    ∃ δ_f > 0, ∃ L_H > 0,
      (∀ y ∈ Metric.ball x_star δ_f,
        HasFDerivAt f (Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf y)) y) ∧
      HasFDerivAt (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf y)) Hf x_star ∧
      (∀ y ∈ Metric.ball x_star δ_f,
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf y) -
          Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x_star) - Hf (y - x_star)‖ ≤
            L_H * ‖y - x_star‖ ^ 2)
  nondegenerate :
    nullProj (Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x_star)) compl_ker_range (Hf φ φ) ≠ 0

/-- Starlike cone neighborhood $W(\rho, \gamma) = \{x \in \mathbb{R}^n \mid
0 < \|x - x^*\| \le \rho,\, \|P_{\mathcal{X}}(x - x^*)\| \le \gamma \|P_{\mathcal{N}}(x - x^*)\|\}$
(`nlKrylov_arxiv.tex:727`). -/
def singularCone (x_star : EuclideanSpace ℝ (Fin n))
    (PN PX : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (ρ γ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | 0 < ‖x - x_star‖ ∧ ‖x - x_star‖ ≤ ρ ∧ ‖PX (x - x_star)‖ ≤ γ * ‖PN (x - x_star)‖}

/-- Membership characterization for `singularCone`. -/
@[simp] theorem mem_singularCone_iff (x_star : EuclideanSpace ℝ (Fin n))
    (PN PX : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (ρ γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ singularCone x_star PN PX ρ γ ↔
      0 < ‖x - x_star‖ ∧ ‖x - x_star‖ ≤ ρ ∧ ‖PX (x - x_star)‖ ≤ γ * ‖PN (x - x_star)‖ :=
  Iff.rfl

/-- Inside $W(\rho, \gamma)$, $\|\tilde{x}\| \le (1 + \gamma) \|P_{\mathcal{N}} \tilde{x}\|$. -/
theorem norm_sub_le_of_mem_singularCone
    {x_star x : EuclideanSpace ℝ (Fin n)}
    {PN PX : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {ρ γ : ℝ} (hsum : ∀ v, PN v + PX v = v)
    (hx : x ∈ singularCone x_star PN PX ρ γ) :
    ‖x - x_star‖ ≤ (1 + γ) * ‖PN (x - x_star)‖ := by
  rcases hx with ⟨_, _, hcone⟩
  calc ‖x - x_star‖ = ‖PN (x - x_star) + PX (x - x_star)‖ := by rw [hsum]
    _ ≤ ‖PN (x - x_star)‖ + ‖PX (x - x_star)‖ := norm_add_le _ _
    _ ≤ ‖PN (x - x_star)‖ + γ * ‖PN (x - x_star)‖ := by gcongr
    _ = (1 + γ) * ‖PN (x - x_star)‖ := by ring

/-- Inside $W(\rho, \gamma)$ with $\gamma \ge 0$, $\|P_{\mathcal{N}} \tilde{x}\| > 0$. -/
theorem norm_nullProj_pos_of_mem_singularCone
    {x_star x : EuclideanSpace ℝ (Fin n)}
    {PN PX : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {ρ γ : ℝ} (hsum : ∀ v, PN v + PX v = v) (hγ : 0 ≤ γ)
    (hx : x ∈ singularCone x_star PN PX ρ γ) :
    0 < ‖PN (x - x_star)‖ := by
  have hpos : 0 < ‖x - x_star‖ := hx.1
  have hle : ‖x - x_star‖ ≤ (1 + γ) * ‖PN (x - x_star)‖ :=
    norm_sub_le_of_mem_singularCone hsum hx
  have h1γ : 0 < 1 + γ := by linarith
  by_contra hnonpos
  push Not at hnonpos
  have hzero : ‖PN (x - x_star)‖ = 0 := le_antisymm hnonpos (norm_nonneg _)
  rw [hzero, mul_zero] at hle
  linarith

/-- Inside $W(\rho, \gamma)$ with $\gamma \ge 0$, $P_{\mathcal{N}}(x - x^*) \ne 0$. -/
theorem nullProj_ne_zero_of_mem_singularCone
    {x_star x : EuclideanSpace ℝ (Fin n)}
    {PN PX : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {ρ γ : ℝ} (hsum : ∀ v, PN v + PX v = v) (hγ : 0 ≤ γ)
    (hx : x ∈ singularCone x_star PN PX ρ γ) :
    PN (x - x_star) ≠ 0 :=
  norm_ne_zero_iff.mp (norm_nullProj_pos_of_mem_singularCone hsum hγ hx).ne'

end SingularAssumptionsAndCone

section BlockHessianOperators

variable {n : ℕ}
  (Hf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

/-- Block-projected Hessian operator $A_1(x)(\cdot) = P_{\mathcal{X}} H_f(x^*)(\tilde{x},
P_{\mathcal{X}}(\cdot))$ (`\eqref{eq:defA}`). -/
noncomputable def opA1
    (PN PX : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x_tilde : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  let _ := PN
  PX.comp ((Hf x_tilde).comp PX)

/-- Definitional expansion of `opA1`. -/
theorem opA1_def
    (PN PX : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x_tilde : EuclideanSpace ℝ (Fin n)) :
    opA1 Hf PN PX x_tilde = PX.comp ((Hf x_tilde).comp PX) := rfl

/-- Pointwise evaluation of `opA1`. -/
@[simp] theorem opA1_apply
    (PN PX : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x_tilde v : EuclideanSpace ℝ (Fin n)) :
    opA1 Hf PN PX x_tilde v = PX (Hf x_tilde (PX v)) := rfl

/-- Block-projected Hessian operator $B_1(x)(\cdot) = P_{\mathcal{X}} H_f(x^*)(\tilde{x},
P_{\mathcal{N}}(\cdot))$ (`\eqref{eq:defB}`). -/
noncomputable def opB1
    (PN PX : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x_tilde : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  PX.comp ((Hf x_tilde).comp PN)

/-- Definitional expansion of `opB1`. -/
theorem opB1_def
    (PN PX : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x_tilde : EuclideanSpace ℝ (Fin n)) :
    opB1 Hf PN PX x_tilde = PX.comp ((Hf x_tilde).comp PN) := rfl

/-- Pointwise evaluation of `opB1`. -/
@[simp] theorem opB1_apply
    (PN PX : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x_tilde v : EuclideanSpace ℝ (Fin n)) :
    opB1 Hf PN PX x_tilde v = PX (Hf x_tilde (PN v)) := rfl

/-- Block-projected Hessian operator $C_1(x)(\cdot) = P_{\mathcal{N}} H_f(x^*)(\tilde{x},
P_{\mathcal{X}}(\cdot))$ (`\eqref{eq:defC}`). -/
noncomputable def opC1
    (PN PX : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x_tilde : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  PN.comp ((Hf x_tilde).comp PX)

/-- Definitional expansion of `opC1`. -/
theorem opC1_def
    (PN PX : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x_tilde : EuclideanSpace ℝ (Fin n)) :
    opC1 Hf PN PX x_tilde = PN.comp ((Hf x_tilde).comp PX) := rfl

/-- Pointwise evaluation of `opC1`. -/
@[simp] theorem opC1_apply
    (PN PX : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x_tilde v : EuclideanSpace ℝ (Fin n)) :
    opC1 Hf PN PX x_tilde v = PN (Hf x_tilde (PX v)) := rfl

/-- Block-projected Hessian operator $D_1(x)(\cdot) = P_{\mathcal{N}} H_f(x^*)(\tilde{x},
P_{\mathcal{N}}(\cdot))$ (`\eqref{eq:defD}`). -/
noncomputable def opD1
    (PN PX : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x_tilde : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  let _ := PX
  PN.comp ((Hf x_tilde).comp PN)

/-- Definitional expansion of `opD1`. -/
theorem opD1_def
    (PN PX : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x_tilde : EuclideanSpace ℝ (Fin n)) :
    opD1 Hf PN PX x_tilde = PN.comp ((Hf x_tilde).comp PN) := rfl

/-- Pointwise evaluation of `opD1`. -/
@[simp] theorem opD1_apply
    (PN PX : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x_tilde v : EuclideanSpace ℝ (Fin n)) :
    opD1 Hf PN PX x_tilde v = PN (Hf x_tilde (PN v)) := rfl

/-- Principal null-space Hessian operator $\bar{D}_1(x)(\cdot) = P_{\mathcal{N}}
H_f(x^*)(P_{\mathcal{N}}\tilde{x}, P_{\mathcal{N}}(\cdot))$ (`nlKrylov_arxiv.tex:736`). -/
noncomputable def opD1Bar
    (PN : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x_tilde : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  PN.comp ((Hf (PN x_tilde)).comp PN)

/-- Definitional expansion of `opD1Bar`. -/
theorem opD1Bar_def
    (PN : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x_tilde : EuclideanSpace ℝ (Fin n)) :
    opD1Bar Hf PN x_tilde = PN.comp ((Hf (PN x_tilde)).comp PN) := rfl

/-- Pointwise evaluation of `opD1Bar`. -/
@[simp] theorem opD1Bar_apply
    (PN : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x_tilde v : EuclideanSpace ℝ (Fin n)) :
    opD1Bar Hf PN x_tilde v = PN (Hf (PN x_tilde) (PN v)) := rfl

/-- Block-sum decomposition of the Hessian linear map (`\eqref{eq:hessiansum}`):
$H_f(x^*)(\tilde{x}, v) = (A_1(x) + B_1(x) + C_1(x) + D_1(x)) v$. -/
theorem hessian_apply_eq_sum_blockOps
    {PN PX : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hsum : ∀ v, PN v + PX v = v)
    (x_tilde v : EuclideanSpace ℝ (Fin n)) :
    Hf x_tilde v =
      (opA1 Hf PN PX x_tilde + opB1 Hf PN PX x_tilde +
        opC1 Hf PN PX x_tilde + opD1 Hf PN PX x_tilde) v := by
  simp only [add_apply, opA1_apply, opB1_apply, opC1_apply, opD1_apply]
  have h1 : PX (Hf x_tilde (PX v)) + PN (Hf x_tilde (PX v)) = Hf x_tilde (PX v) := by
    rw [add_comm, hsum]
  have h2 : PX (Hf x_tilde (PN v)) + PN (Hf x_tilde (PN v)) = Hf x_tilde (PN v) := by
    rw [add_comm, hsum]
  have h3 : Hf x_tilde (PN v) + Hf x_tilde (PX v) = Hf x_tilde v := by
    rw [← map_add, hsum]
  calc Hf x_tilde v = Hf x_tilde (PN v) + Hf x_tilde (PX v) := h3.symm
    _ = (PX (Hf x_tilde (PN v)) + PN (Hf x_tilde (PN v))) +
          (PX (Hf x_tilde (PX v)) + PN (Hf x_tilde (PX v))) := by rw [h1, h2]
    _ = PX (Hf x_tilde (PX v)) + PX (Hf x_tilde (PN v)) +
          PN (Hf x_tilde (PX v)) + PN (Hf x_tilde (PN v)) := by abel

/-- Quadratic form identity (`\eqref{eq:hessiansum}`):
$H_f(x^*)(\tilde{x}, \tilde{x}) = (A_1(x) + B_1(x) + C_1(x) + D_1(x))\tilde{x}$. -/
theorem hessian_eq_sum_blockOps
    {PN PX : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hsum : ∀ v, PN v + PX v = v)
    (x_tilde : EuclideanSpace ℝ (Fin n)) :
    Hf x_tilde x_tilde =
      (opA1 Hf PN PX x_tilde + opB1 Hf PN PX x_tilde +
        opC1 Hf PN PX x_tilde + opD1 Hf PN PX x_tilde) x_tilde :=
  hessian_apply_eq_sum_blockOps Hf hsum x_tilde x_tilde

/-- $P_{\mathcal{N}} A_1(x) v = 0$. -/
theorem nullProj_opA1_apply
    {PN PX : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hNX : PN.comp PX = 0)
    (x_tilde v : EuclideanSpace ℝ (Fin n)) :
    PN (opA1 Hf PN PX x_tilde v) = 0 := by
  rw [opA1_apply, ← ContinuousLinearMap.comp_apply, hNX, zero_apply]

/-- $P_{\mathcal{N}} B_1(x) v = 0$. -/
theorem nullProj_opB1_apply
    {PN PX : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hNX : PN.comp PX = 0)
    (x_tilde v : EuclideanSpace ℝ (Fin n)) :
    PN (opB1 Hf PN PX x_tilde v) = 0 := by
  rw [opB1_apply, ← ContinuousLinearMap.comp_apply, hNX, zero_apply]

/-- $P_{\mathcal{N}} D_1(x) v = D_1(x) v$. -/
theorem nullProj_opD1_apply
    {PN PX : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hNN : PN.comp PN = PN)
    (x_tilde v : EuclideanSpace ℝ (Fin n)) :
    PN (opD1 Hf PN PX x_tilde v) = opD1 Hf PN PX x_tilde v := by
  rw [opD1_apply, ← ContinuousLinearMap.comp_apply, hNN]

/-- $D_1(x)(P_{\mathcal{X}} v) = 0$. -/
theorem opD1_rangeProj_apply
    {PN PX : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hNX : PN.comp PX = 0)
    (x_tilde v : EuclideanSpace ℝ (Fin n)) :
    opD1 Hf PN PX x_tilde (PX v) = 0 := by
  have h0 : PN (PX v) = 0 := by rw [← ContinuousLinearMap.comp_apply, hNX, zero_apply]
  rw [opD1_apply, h0, map_zero, map_zero]

/-- $D_1(x)(P_{\mathcal{N}} v) = D_1(x) v$. -/
theorem opD1_nullProj_apply
    {PN PX : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hNN : PN.comp PN = PN)
    (x_tilde v : EuclideanSpace ℝ (Fin n)) :
    opD1 Hf PN PX x_tilde (PN v) = opD1 Hf PN PX x_tilde v := by
  have hN : PN (PN v) = PN v := by rw [← ContinuousLinearMap.comp_apply, hNN]
  rw [opD1_apply, hN, opD1_apply]

private lemma opNorm_proj_hessian_proj_le
    (P Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x_tilde : EuclideanSpace ℝ (Fin n)) :
    ‖P.comp ((Hf x_tilde).comp Q)‖ ≤ ‖P‖ * ‖Hf‖ * ‖Q‖ * ‖x_tilde‖ := by
  calc ‖P.comp ((Hf x_tilde).comp Q)‖
      ≤ ‖P‖ * (‖Hf x_tilde‖ * ‖Q‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ ‖P‖ * ((‖Hf‖ * ‖x_tilde‖) * ‖Q‖) := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ = ‖P‖ * ‖Hf‖ * ‖Q‖ * ‖x_tilde‖ := by ring

/-- Operator norm bound $\|A_1(x)\| \le \|P_{\mathcal{X}}\|^2 \|H_f\| \|\tilde{x}\|$. -/
theorem norm_opA1_le
    (PN PX : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x_tilde : EuclideanSpace ℝ (Fin n)) :
    ‖opA1 Hf PN PX x_tilde‖ ≤ ‖PX‖ * ‖Hf‖ * ‖PX‖ * ‖x_tilde‖ :=
  opNorm_proj_hessian_proj_le Hf PX PX x_tilde

/-- Operator norm bound $\|B_1(x)\| \le \|P_{\mathcal{X}}\| \|H_f\| \|P_{\mathcal{N}}\|
\|\tilde{x}\|$. -/
theorem norm_opB1_le
    (PN PX : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x_tilde : EuclideanSpace ℝ (Fin n)) :
    ‖opB1 Hf PN PX x_tilde‖ ≤ ‖PX‖ * ‖Hf‖ * ‖PN‖ * ‖x_tilde‖ :=
  opNorm_proj_hessian_proj_le Hf PX PN x_tilde

/-- Operator norm bound $\|C_1(x)\| \le \|P_{\mathcal{N}}\| \|H_f\| \|P_{\mathcal{X}}\|
\|\tilde{x}\|$. -/
theorem norm_opC1_le
    (PN PX : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x_tilde : EuclideanSpace ℝ (Fin n)) :
    ‖opC1 Hf PN PX x_tilde‖ ≤ ‖PN‖ * ‖Hf‖ * ‖PX‖ * ‖x_tilde‖ :=
  opNorm_proj_hessian_proj_le Hf PN PX x_tilde

/-- Operator norm bound $\|D_1(x)\| \le \|P_{\mathcal{N}}\|^2 \|H_f\| \|\tilde{x}\|$. -/
theorem norm_opD1_le
    (PN PX : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x_tilde : EuclideanSpace ℝ (Fin n)) :
    ‖opD1 Hf PN PX x_tilde‖ ≤ ‖PN‖ * ‖Hf‖ * ‖PN‖ * ‖x_tilde‖ :=
  opNorm_proj_hessian_proj_le Hf PN PN x_tilde

/-- Cone bound $\|C_1(x)\tilde{x}\| \le \|P_{\mathcal{N}}\|^2 \|H_f\| \gamma \|\tilde{x}\|^2$ for
$x \in W(\rho, \gamma)$ (`nlKrylov_arxiv.tex:829`). -/
theorem norm_opC1_self_le
    {PN PX : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {x_star x : EuclideanSpace ℝ (Fin n)} {ρ γ : ℝ} (hγ : 0 ≤ γ)
    (hx : x ∈ singularCone x_star PN PX ρ γ) :
    ‖opC1 Hf PN PX (x - x_star) (x - x_star)‖ ≤
      ‖PN‖ ^ 2 * ‖Hf‖ * γ * ‖x - x_star‖ ^ 2 := by
  set x_tilde := x - x_star
  have hcone : ‖PX x_tilde‖ ≤ γ * ‖PN x_tilde‖ := hx.2.2
  have hPN_le : ‖PN x_tilde‖ ≤ ‖PN‖ * ‖x_tilde‖ := ContinuousLinearMap.le_opNorm PN x_tilde
  calc ‖opC1 Hf PN PX x_tilde x_tilde‖
      = ‖PN (Hf x_tilde (PX x_tilde))‖ := rfl
    _ ≤ ‖PN‖ * ‖Hf x_tilde (PX x_tilde)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖PN‖ * (‖Hf x_tilde‖ * ‖PX x_tilde‖) := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖PN‖ * ((‖Hf‖ * ‖x_tilde‖) * (γ * (‖PN‖ * ‖x_tilde‖))) := by
          gcongr
          · exact ContinuousLinearMap.le_opNorm _ _
          · exact hcone.trans (mul_le_mul_of_nonneg_left hPN_le hγ)
    _ = ‖PN‖ ^ 2 * ‖Hf‖ * γ * ‖x_tilde‖ ^ 2 := by ring

end BlockHessianOperators

section SchurComplementInverse

variable {n : ℕ}

/-- Restriction of $D_1(x)$ to an endomorphism on the null space $\mathcal{N} \toL \mathcal{N}$. -/
noncomputable def opD1OnNull
    (Jstar : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hcompl : IsCompl (nullSpace Jstar) (rangeSpace Jstar))
    (Hf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x_tilde : EuclideanSpace ℝ (Fin n)) :
    nullSpace Jstar →L[ℝ] nullSpace Jstar :=
  (nullProjOnto Jstar hcompl).comp ((Hf x_tilde).comp (nullSpace Jstar).subtypeL)

/-- Restriction of $\bar{D}_1(x)$ to an endomorphism on $\mathcal{N} \toL \mathcal{N}$
(`nlKrylov_arxiv.tex:736`). -/
noncomputable def opD1BarOnNull
    (Jstar : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hcompl : IsCompl (nullSpace Jstar) (rangeSpace Jstar))
    (Hf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x_tilde : EuclideanSpace ℝ (Fin n)) :
    nullSpace Jstar →L[ℝ] nullSpace Jstar :=
  (nullProjOnto Jstar hcompl).comp
    ((Hf (nullProj Jstar hcompl x_tilde)).comp (nullSpace Jstar).subtypeL)

/-- Extended inverse $P_{\mathcal{N}} D_1(x)^{-1} P_{\mathcal{N}} : \mathbb{R}^n \toL
\mathbb{R}^n$ formed by pre- and post-composing `(opD1OnNull ...).inverse` with the direct-sum
projection onto $\mathcal{N}$. -/
noncomputable def opD1InvExt
    (Jstar : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hcompl : IsCompl (nullSpace Jstar) (rangeSpace Jstar))
    (Hf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x_tilde : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (nullSpace Jstar).subtypeL.comp
    ((opD1OnNull Jstar hcompl Hf x_tilde).inverse.comp (nullProjOnto Jstar hcompl))

/-- Pointwise evaluation of `opD1OnNull` inside $\mathbb{R}^n$. -/
theorem coe_opD1OnNull_apply
    (Jstar : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hcompl : IsCompl (nullSpace Jstar) (rangeSpace Jstar))
    (Hf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x_tilde : EuclideanSpace ℝ (Fin n)) (u : nullSpace Jstar) :
    (opD1OnNull Jstar hcompl Hf x_tilde u : EuclideanSpace ℝ (Fin n)) =
      nullProj Jstar hcompl (Hf x_tilde u.1) := rfl

/-- Pointwise evaluation of `opD1BarOnNull` inside $\mathbb{R}^n$. -/
theorem coe_opD1BarOnNull_apply
    (Jstar : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hcompl : IsCompl (nullSpace Jstar) (rangeSpace Jstar))
    (Hf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x_tilde : EuclideanSpace ℝ (Fin n)) (u : nullSpace Jstar) :
    (opD1BarOnNull Jstar hcompl Hf x_tilde u : EuclideanSpace ℝ (Fin n)) =
      nullProj Jstar hcompl (Hf (nullProj Jstar hcompl x_tilde) u.1) := rfl

/-- `opD1InvExt` vanishes on $\mathcal{X} = \mathrm{ran} P_{\mathcal{X}}$. -/
@[simp] theorem opD1InvExt_rangeProj_apply
    (Jstar : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hcompl : IsCompl (nullSpace Jstar) (rangeSpace Jstar))
    (Hf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x_tilde w : EuclideanSpace ℝ (Fin n)) :
    opD1InvExt Jstar hcompl Hf x_tilde (rangeProj Jstar hcompl w) = 0 := by
  simp only [opD1InvExt, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
    Submodule.subtype_apply]
  have h0 : nullProjOnto Jstar hcompl (rangeProj Jstar hcompl w) = 0 :=
    Subtype.ext (nullProj_rangeProj_apply Jstar hcompl w)
  rw [h0, map_zero, Submodule.coe_zero]

/-- `opD1InvExt` lands in $\mathcal{N}$, so $P_{\mathcal{X}}(P_{\mathcal{N}} D_1(x)^{-1}
P_{\mathcal{N}} w) = 0$. -/
@[simp] theorem rangeProj_opD1InvExt_apply
    (Jstar : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hcompl : IsCompl (nullSpace Jstar) (rangeSpace Jstar))
    (Hf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x_tilde w : EuclideanSpace ℝ (Fin n)) :
    rangeProj Jstar hcompl (opD1InvExt Jstar hcompl Hf x_tilde w) = 0 := by
  simp only [opD1InvExt, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
    Submodule.subtype_apply]
  exact rangeProj_apply_of_mem_nullSpace Jstar hcompl
    ((opD1OnNull Jstar hcompl Hf x_tilde).inverse (nullProjOnto Jstar hcompl w)).2

/-- $P_{\mathcal{N}}(P_{\mathcal{N}} D_1(x)^{-1} P_{\mathcal{N}} w) =
P_{\mathcal{N}} D_1(x)^{-1} P_{\mathcal{N}} w$. -/
@[simp] theorem nullProj_opD1InvExt_apply
    (Jstar : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hcompl : IsCompl (nullSpace Jstar) (rangeSpace Jstar))
    (Hf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x_tilde w : EuclideanSpace ℝ (Fin n)) :
    nullProj Jstar hcompl (opD1InvExt Jstar hcompl Hf x_tilde w) =
      opD1InvExt Jstar hcompl Hf x_tilde w := by
  simp only [opD1InvExt, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
    Submodule.subtype_apply]
  exact nullProj_apply_of_mem_nullSpace Jstar hcompl
    ((opD1OnNull Jstar hcompl Hf x_tilde).inverse (nullProjOnto Jstar hcompl w)).2

/-- Left-inverse identity on $\mathcal{N}$: whenever `opD1OnNull` is invertible,
$(P_{\mathcal{N}} D_1(x)^{-1} P_{\mathcal{N}})(D_1(x) v) = P_{\mathcal{N}} v$. -/
theorem opD1InvExt_opD1_apply
    (Jstar : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hcompl : IsCompl (nullSpace Jstar) (rangeSpace Jstar))
    (Hf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    {x_tilde : EuclideanSpace ℝ (Fin n)}
    (hinv : (opD1OnNull Jstar hcompl Hf x_tilde).IsInvertible)
    (v : EuclideanSpace ℝ (Fin n)) :
    opD1InvExt Jstar hcompl Hf x_tilde
      (opD1 Hf (nullProj Jstar hcompl) (rangeProj Jstar hcompl) x_tilde v) =
        nullProj Jstar hcompl v := by
  have hproj : nullProjOnto Jstar hcompl
      (opD1 Hf (nullProj Jstar hcompl) (rangeProj Jstar hcompl) x_tilde v) =
        opD1OnNull Jstar hcompl Hf x_tilde (nullProjOnto Jstar hcompl v) := by
    apply Subtype.ext
    rw [coe_nullProjOnto_apply, coe_opD1OnNull_apply, coe_nullProjOnto_apply, opD1_apply,
      nullProj_nullProj_apply]
  simp only [opD1InvExt, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
    Submodule.subtype_apply]
  rw [hproj, hinv.inverse_apply_self, coe_nullProjOnto_apply]

/-- Right-inverse identity on $\mathcal{N}$: whenever `opD1OnNull` is invertible,
$D_1(x)(P_{\mathcal{N}} D_1(x)^{-1} P_{\mathcal{N}} v) = P_{\mathcal{N}} v$. -/
theorem opD1_opD1InvExt_apply
    (Jstar : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hcompl : IsCompl (nullSpace Jstar) (rangeSpace Jstar))
    (Hf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    {x_tilde : EuclideanSpace ℝ (Fin n)}
    (hinv : (opD1OnNull Jstar hcompl Hf x_tilde).IsInvertible)
    (v : EuclideanSpace ℝ (Fin n)) :
    opD1 Hf (nullProj Jstar hcompl) (rangeProj Jstar hcompl) x_tilde
      (opD1InvExt Jstar hcompl Hf x_tilde v) =
        nullProj Jstar hcompl v := by
  have h1 : opD1 Hf (nullProj Jstar hcompl) (rangeProj Jstar hcompl) x_tilde
      (opD1InvExt Jstar hcompl Hf x_tilde v) =
        (opD1OnNull Jstar hcompl Hf x_tilde
          ((opD1OnNull Jstar hcompl Hf x_tilde).inverse (nullProjOnto Jstar hcompl v)) :
            EuclideanSpace ℝ (Fin n)) := by
    simp only [opD1InvExt, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
      Submodule.subtype_apply, coe_opD1OnNull_apply, opD1_apply]
    congr 2
    exact nullProj_apply_of_mem_nullSpace Jstar hcompl
      ((opD1OnNull Jstar hcompl Hf x_tilde).inverse (nullProjOnto Jstar hcompl v)).2
  rw [h1, hinv.self_apply_inverse, coe_nullProjOnto_apply]

/-- **1D invertibility of $\bar{D}_1(x)$ on $\mathcal{N}$**: under Assumption 2, whenever
$P_{\mathcal{N}} \tilde{x} \ne 0$, the restriction
$\bar{D}_1(x) : \mathcal{N} \toL \mathcal{N}$ is invertible with uniform bound
$\|\bar{D}_1(x)^{-1}\| \le C_{\bar{D}} / \|P_{\mathcal{N}} \tilde{x}\|$. -/
theorem opD1BarOnNull_isInvertible
    (Jstar : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hcompl : IsCompl (nullSpace Jstar) (rangeSpace Jstar))
    (Hf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    {φ : EuclideanSpace ℝ (Fin n)}
    (hker : nullSpace Jstar = Submodule.span ℝ {φ})
    (hnondeg : nullProj Jstar hcompl (Hf φ φ) ≠ 0) :
    ∃ C_bar > 0, ∀ x_tilde : EuclideanSpace ℝ (Fin n),
      nullProj Jstar hcompl x_tilde ≠ 0 →
        (opD1BarOnNull Jstar hcompl Hf x_tilde).IsInvertible ∧
        ‖(opD1BarOnNull Jstar hcompl Hf x_tilde).inverse‖ ≤
          C_bar / ‖nullProj Jstar hcompl x_tilde‖ := by
  have hmem_span : nullProj Jstar hcompl (Hf φ φ) ∈ Submodule.span ℝ {φ} :=
    hker ▸ nullProj_mem_nullSpace Jstar hcompl (Hf φ φ)
  obtain ⟨c₀, hc₀_eq⟩ := Submodule.mem_span_singleton.mp hmem_span
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ hnondeg (by rw [h0, zero_smul] at hc₀_eq; exact hc₀_eq.symm)
  have hφ_ne : φ ≠ 0 := by
    intro h0
    rw [h0, smul_zero] at hc₀_eq
    rw [h0] at hnondeg
    exact hnondeg hc₀_eq.symm
  have hc₀_pos : 0 < |c₀| := abs_pos.mpr hc₀_ne
  have hφ_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ_ne
  refine ⟨‖φ‖ / |c₀|, div_pos hφ_pos hc₀_pos, fun x_tilde hxN_ne ↦ ?_⟩
  have hxN_span : nullProj Jstar hcompl x_tilde ∈ Submodule.span ℝ {φ} :=
    hker ▸ nullProj_mem_nullSpace Jstar hcompl x_tilde
  obtain ⟨α, hα_eq⟩ := Submodule.mem_span_singleton.mp hxN_span
  have hα_ne : α ≠ 0 := fun h0 ↦ hxN_ne (by rw [h0, zero_smul] at hα_eq; exact hα_eq.symm)
  have hscale : opD1BarOnNull Jstar hcompl Hf x_tilde =
      (α * c₀) • ContinuousLinearMap.id ℝ (nullSpace Jstar) := by
    refine ContinuousLinearMap.ext fun u ↦ Subtype.ext ?_
    have hu_span : u.1 ∈ Submodule.span ℝ {φ} := hker ▸ u.2
    obtain ⟨β, hβ_eq⟩ := Submodule.mem_span_singleton.mp hu_span
    simp only [coe_opD1BarOnNull_apply, smul_apply, ContinuousLinearMap.id_apply,
      Submodule.coe_smul, ← hα_eq, ← hβ_eq, map_smul, ← hc₀_eq, smul_smul]
    congr 1
    ring
  have hαc₀_ne : α * c₀ ≠ 0 := mul_ne_zero hα_ne hc₀_ne
  have hinv : (opD1BarOnNull Jstar hcompl Hf x_tilde).IsInvertible := by
    rw [hscale, ContinuousLinearMap.isInvertible_smul_iff hαc₀_ne]
    exact ⟨ContinuousLinearEquiv.refl ℝ (nullSpace Jstar), rfl⟩
  refine ⟨hinv, ?_⟩
  have hinv_eq : (opD1BarOnNull Jstar hcompl Hf x_tilde).inverse =
      (α * c₀)⁻¹ • ContinuousLinearMap.id ℝ (nullSpace Jstar) := by
    rw [hscale, ContinuousLinearMap.inverse_smul, ContinuousLinearMap.inverse_id]
  have hxN_norm : ‖nullProj Jstar hcompl x_tilde‖ = |α| * ‖φ‖ := by
    rw [← hα_eq, norm_smul, Real.norm_eq_abs]
  calc ‖(opD1BarOnNull Jstar hcompl Hf x_tilde).inverse‖
      = ‖(α * c₀)⁻¹ • ContinuousLinearMap.id ℝ (nullSpace Jstar)‖ := by rw [hinv_eq]
    _ = |(α * c₀)⁻¹| * ‖ContinuousLinearMap.id ℝ (nullSpace Jstar)‖ := by
          rw [norm_smul, Real.norm_eq_abs]
    _ ≤ |(α * c₀)⁻¹| * 1 := by gcongr; exact ContinuousLinearMap.norm_id_le
    _ = (‖φ‖ / |c₀|) / ‖nullProj Jstar hcompl x_tilde‖ := by
          rw [hxN_norm, mul_one, abs_inv, abs_mul]
          field_simp [abs_ne_zero.mpr hα_ne, abs_ne_zero.mpr hc₀_ne, hφ_pos.ne']

/-- **Perturbation invertibility of $D_1(x)$ on $\mathcal{N}$ inside $W(\rho, \gamma)$**:
for $\gamma > 0$ sufficiently small, `opD1OnNull` is invertible at every $x \in W(\rho, \gamma)$
and satisfies $\|\mathrm{opD1InvExt}(x)\| \le C_D / \|P_{\mathcal{N}}(x - x^*)\|$. -/
theorem opD1OnNull_isInvertible_on_cone
    (Jstar : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hcompl : IsCompl (nullSpace Jstar) (rangeSpace Jstar))
    (Hf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    {φ : EuclideanSpace ℝ (Fin n)}
    (hker : nullSpace Jstar = Submodule.span ℝ {φ})
    (hnondeg : nullProj Jstar hcompl (Hf φ φ) ≠ 0) :
    ∃ γ₁ > 0, ∃ C_D > 0, ∀ {x_star x : EuclideanSpace ℝ (Fin n)} {ρ γ : ℝ},
      0 ≤ γ → γ ≤ γ₁ →
      x ∈ singularCone x_star (nullProj Jstar hcompl) (rangeProj Jstar hcompl) ρ γ →
      (opD1OnNull Jstar hcompl Hf (x - x_star)).IsInvertible ∧
      ‖opD1InvExt Jstar hcompl Hf (x - x_star)‖ ≤
        C_D / ‖nullProj Jstar hcompl (x - x_star)‖ := by
  obtain ⟨C_bar, hC_bar_pos, hbar⟩ :=
    opD1BarOnNull_isInvertible Jstar hcompl Hf hker hnondeg
  set PN := nullProj Jstar hcompl
  set PX := rangeProj Jstar hcompl
  set N_onto := nullProjOnto Jstar hcompl
  set K_pert : ℝ := C_bar * ‖N_onto‖ * ‖Hf‖
  have hK_nonneg : 0 ≤ K_pert := by positivity
  set γ₁ : ℝ := 1 / (2 * (K_pert + 1))
  have hγ₁_pos : 0 < γ₁ := by positivity
  set C_D : ℝ := (2 * C_bar + 1) * (‖(nullSpace Jstar).subtypeL‖ * ‖N_onto‖ + 1)
  have hC_D_pos : 0 < C_D := by positivity
  refine ⟨γ₁, hγ₁_pos, C_D, hC_D_pos, fun {x_star x ρ γ} hγ0 hγ_le hx ↦ ?_⟩
  set x_tilde := x - x_star
  have hxN_pos : 0 < ‖PN x_tilde‖ :=
    norm_nullProj_pos_of_mem_singularCone (nullProj_add_rangeProj Jstar hcompl) hγ0 hx
  have hxN_ne : PN x_tilde ≠ 0 := norm_ne_zero_iff.mp hxN_pos.ne'
  obtain ⟨hbar_inv, hbar_norm⟩ := hbar x_tilde hxN_ne
  set M : ℝ := C_bar / ‖PN x_tilde‖
  have hM_pos : 0 < M := div_pos hC_bar_pos hxN_pos
  have hdiff_op : ‖opD1OnNull Jstar hcompl Hf x_tilde - opD1BarOnNull Jstar hcompl Hf x_tilde‖ ≤
      ‖N_onto‖ * ‖Hf‖ * ‖PX x_tilde‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    have heq : (opD1OnNull Jstar hcompl Hf x_tilde - opD1BarOnNull Jstar hcompl Hf x_tilde) u =
        N_onto (Hf (PX x_tilde) u.1) := by
      apply Subtype.ext
      rw [sub_apply, Submodule.coe_sub, coe_opD1OnNull_apply, coe_opD1BarOnNull_apply,
        coe_nullProjOnto_apply, ← map_sub, ← sub_apply, ← map_sub,
        ← rangeProj_apply Jstar hcompl x_tilde]
    rw [heq]
    calc ‖N_onto (Hf (PX x_tilde) u.1)‖
        ≤ ‖N_onto‖ * ‖Hf (PX x_tilde) u.1‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖N_onto‖ * (‖Hf (PX x_tilde)‖ * ‖u‖) := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖N_onto‖ * ((‖Hf‖ * ‖PX x_tilde‖) * ‖u‖) := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖N_onto‖ * ‖Hf‖ * ‖PX x_tilde‖ * ‖u‖ := by ring
  have hM_pert : M * ‖opD1OnNull Jstar hcompl Hf x_tilde - opD1BarOnNull Jstar hcompl Hf x_tilde‖ ≤
      1 / 2 := by
    have hcone : ‖PX x_tilde‖ ≤ γ * ‖PN x_tilde‖ := hx.2.2
    calc M * ‖opD1OnNull Jstar hcompl Hf x_tilde - opD1BarOnNull Jstar hcompl Hf x_tilde‖
        ≤ (C_bar / ‖PN x_tilde‖) * (‖N_onto‖ * ‖Hf‖ * (γ * ‖PN x_tilde‖)) := by
            gcongr
            exact hdiff_op.trans (mul_le_mul_of_nonneg_left hcone (by positivity))
      _ = K_pert * γ := by dsimp [K_pert]; field_simp [hxN_pos.ne']
      _ ≤ (K_pert + 1) * γ₁ := by nlinarith
      _ = 1 / 2 := by dsimp [γ₁]; field_simp [(by linarith : K_pert + 1 ≠ 0)]
  have hD1_inv : (opD1OnNull Jstar hcompl Hf x_tilde).IsInvertible :=
    hbar_inv.of_mul_norm_sub_lt hbar_norm (by linarith)
  have hD1_inv_norm : ‖(opD1OnNull Jstar hcompl Hf x_tilde).inverse‖ ≤
      (2 * C_bar) / ‖PN x_tilde‖ := by
    have hneum := hbar_inv.norm_inverse_le_of_mul_norm_sub_lt hbar_norm (by linarith)
    have hden : (1 : ℝ) / 2 ≤
        1 - M * ‖opD1OnNull Jstar hcompl Hf x_tilde - opD1BarOnNull Jstar hcompl Hf x_tilde‖ := by
      linarith
    calc ‖(opD1OnNull Jstar hcompl Hf x_tilde).inverse‖
        ≤ M / (1 - M * ‖opD1OnNull Jstar hcompl Hf x_tilde -
            opD1BarOnNull Jstar hcompl Hf x_tilde‖) := hneum
      _ ≤ M / (1 / 2) := div_le_div_of_nonneg_left hM_pos.le (by norm_num) hden
      _ = (2 * C_bar) / ‖PN x_tilde‖ := by dsimp [M]; ring
  refine ⟨hD1_inv, ?_⟩
  calc ‖opD1InvExt Jstar hcompl Hf x_tilde‖
      ≤ ‖(nullSpace Jstar).subtypeL‖ *
          ‖(opD1OnNull Jstar hcompl Hf x_tilde).inverse.comp N_onto‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖(nullSpace Jstar).subtypeL‖ *
          (‖(opD1OnNull Jstar hcompl Hf x_tilde).inverse‖ * ‖N_onto‖) := by
        gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖(nullSpace Jstar).subtypeL‖ * (((2 * C_bar) / ‖PN x_tilde‖) * ‖N_onto‖) := by gcongr
    _ = ((2 * C_bar) * (‖(nullSpace Jstar).subtypeL‖ * ‖N_onto‖)) / ‖PN x_tilde‖ := by ring
    _ ≤ C_D / ‖PN x_tilde‖ := by
        gcongr
        dsimp [C_D]
        nlinarith [norm_nonneg (nullSpace Jstar).subtypeL, norm_nonneg N_onto]

/-- Schur-complement approximate inverse
$M(x) = (I - J_{\mathcal{X}}^+ B_1(x)) D_1^+(x) (I - C_1(x) J_{\mathcal{X}}^+) +
J_{\mathcal{X}}^+$. -/
private noncomputable def schurApproxInv
    (Jstar : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hcompl : IsCompl (nullSpace Jstar) (rangeSpace Jstar))
    (Hf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (Jplus : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x_tilde : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  let PN := nullProj Jstar hcompl
  let PX := rangeProj Jstar hcompl
  let B1 := opB1 Hf PN PX x_tilde
  let C1 := opC1 Hf PN PX x_tilde
  let D1plus := opD1InvExt Jstar hcompl Hf x_tilde
  ((ContinuousLinearMap.id ℝ _ - Jplus.comp B1).comp
    (D1plus.comp (ContinuousLinearMap.id ℝ _ - C1.comp Jplus))) + Jplus

/-- Exact block residual identity for the Schur-complement approximate inverse
$M(x) = (I - J_{\mathcal{X}}^+ B_1(x)) D_1^+(x) (I - C_1(x) J_{\mathcal{X}}^+) + J_{\mathcal{X}}^+$
applied to $J_1(x) = J^* + H_f(x^*)(\tilde{x}, \cdot)$. -/
private lemma linear_schur_approx_inv_residual
    (Jstar : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hcompl : IsCompl (nullSpace Jstar) (rangeSpace Jstar))
    (Hf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    {x_tilde : EuclideanSpace ℝ (Fin n)}
    (hinv : (opD1OnNull Jstar hcompl Hf x_tilde).IsInvertible)
    {Jplus : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hJplus_right : Jstar.comp Jplus = rangeProj Jstar hcompl)
    (hPN_Jplus : (nullProj Jstar hcompl).comp Jplus = 0)
    (z : EuclideanSpace ℝ (Fin n)) :
    let PN := nullProj Jstar hcompl
    let PX := rangeProj Jstar hcompl
    let A1 := opA1 Hf PN PX x_tilde
    let B1 := opB1 Hf PN PX x_tilde
    let C1 := opC1 Hf PN PX x_tilde
    let D1plus := opD1InvExt Jstar hcompl Hf x_tilde
    (Jstar + Hf x_tilde) (schurApproxInv Jstar hcompl Hf Jplus x_tilde z) - z =
      A1 (Jplus z) - (A1 + C1) (Jplus (B1 (D1plus (z - C1 (Jplus z))))) := by
  dsimp only
  let PN := nullProj Jstar hcompl
  let PX := rangeProj Jstar hcompl
  let A1 := opA1 Hf PN PX x_tilde
  let B1 := opB1 Hf PN PX x_tilde
  let C1 := opC1 Hf PN PX x_tilde
  let D1 := opD1 Hf PN PX x_tilde
  let D1plus := opD1InvExt Jstar hcompl Hf x_tilde
  let y := z - C1 (Jplus z)
  let u := D1plus y
  have hMz : schurApproxInv Jstar hcompl Hf Jplus x_tilde z = u - Jplus (B1 u) + Jplus z := by
    simp only [schurApproxInv, u, y, add_apply, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply, map_sub]
    abel
  have hPN_Jplus_apply : ∀ w, PN (Jplus w) = 0 := fun w ↦ by
    rw [← ContinuousLinearMap.comp_apply, hPN_Jplus, zero_apply]
  have hJstar_Jplus_apply : ∀ w, Jstar (Jplus w) = PX w := fun w ↦ by
    rw [← ContinuousLinearMap.comp_apply, hJplus_right]
  have hPX_B1 : ∀ w, PX (B1 w) = B1 w := fun w ↦
    rangeProj_rangeProj_apply Jstar hcompl (Hf x_tilde (PN w))
  have hPN_C1 : ∀ w, PN (C1 w) = C1 w := fun w ↦
    nullProj_nullProj_apply Jstar hcompl (Hf x_tilde (PX w))
  have hJstar_u : Jstar u = 0 := by
    have hu : PN u = u := nullProj_opD1InvExt_apply Jstar hcompl Hf x_tilde y
    rw [← hu]
    exact apply_nullProj_eq_zero Jstar hcompl u
  have hA1_u : A1 u = 0 := by
    dsimp only [A1, u]
    rw [opA1_apply, rangeProj_opD1InvExt_apply, map_zero, map_zero]
  have hC1_u : C1 u = 0 := by
    dsimp only [C1, u]
    rw [opC1_apply, rangeProj_opD1InvExt_apply, map_zero, map_zero]
  have hB1_Jplus : ∀ w, B1 (Jplus w) = 0 := fun w ↦ by
    dsimp only [B1]
    rw [opB1_apply, hPN_Jplus_apply, map_zero, map_zero]
  have hD1_Jplus : ∀ w, D1 (Jplus w) = 0 := fun w ↦ by
    dsimp only [D1]
    rw [opD1_apply, hPN_Jplus_apply, map_zero, map_zero]
  have hD1_u : D1 u = PN y := opD1_opD1InvExt_apply Jstar hcompl Hf hinv y
  have hJ1_apply : ∀ w, (Jstar + Hf x_tilde) w = Jstar w + A1 w + B1 w + C1 w + D1 w := fun w ↦ by
    rw [add_apply, hessian_apply_eq_sum_blockOps Hf (nullProj_add_rangeProj Jstar hcompl) x_tilde w]
    simp only [add_apply, A1, B1, C1, D1]
    abel
  rw [hMz, hJ1_apply (u - Jplus (B1 u) + Jplus z)]
  simp only [map_add, map_sub, hJstar_u, hJstar_Jplus_apply, hPX_B1, hA1_u, hB1_Jplus,
    hC1_u, hD1_u, hD1_Jplus]
  have hPNy : PN y = PN z - C1 (Jplus z) := by
    dsimp only [y]
    rw [map_sub, hPN_C1]
  have hPXP : PX z + PN z = z := rangeProj_add_nullProj Jstar hcompl z
  rw [hPNy]
  calc 0 - B1 u + PX z + (0 - A1 (Jplus (B1 u)) + A1 (Jplus z)) + (B1 u - 0 + 0) +
        (0 - C1 (Jplus (B1 u)) + C1 (Jplus z)) + (PN z - C1 (Jplus z) - 0 + 0) - z
      = (PX z + PN z - z) + A1 (Jplus z) - (A1 (Jplus (B1 u)) + C1 (Jplus (B1 u))) := by abel
    _ = A1 (Jplus z) - (A1 (Jplus (B1 u)) + C1 (Jplus (B1 u))) := by rw [hPXP, sub_self, zero_add]
    _ = A1 (Jplus z) - (A1 + C1) (Jplus (B1 u)) := by rw [add_apply]
    _ = A1 (Jplus z) - ((A1 + C1) (Jplus (B1 (D1plus z))) -
          (A1 + C1) (Jplus (B1 (D1plus (C1 (Jplus z)))))) := by
        dsimp only [u, y]; simp only [map_sub]

/-- Uniform $\mathcal{O}(1)$ operator norm bound $\|M(x) - D_1^+(x)\| \le C_M$ on $W(\rho, \gamma)$
when $\rho \le 1$ and $\|D_1^+(x)\| \|\tilde{x}\| \le C_{Dx}$. -/
private lemma schur_approx_inv_sub_norm_le
    (Jstar : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hcompl : IsCompl (nullSpace Jstar) (rangeSpace Jstar))
    (Hf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (Jplus : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    {x_tilde : EuclideanSpace ℝ (Fin n)} {C_Dx : ℝ}
    (hx_le_one : ‖x_tilde‖ ≤ 1)
    (hD1plus_x : ‖opD1InvExt Jstar hcompl Hf x_tilde‖ * ‖x_tilde‖ ≤ C_Dx) :
    let PN := nullProj Jstar hcompl
    let PX := rangeProj Jstar hcompl
    let D1plus := opD1InvExt Jstar hcompl Hf x_tilde
    let M := schurApproxInv Jstar hcompl Hf Jplus x_tilde
    let K_B := ‖PX‖ * ‖Hf‖ * ‖PN‖
    let K_C := ‖PN‖ * ‖Hf‖ * ‖PX‖
    let K_J := ‖Jplus‖
    ‖M - D1plus‖ ≤ C_Dx * K_C * K_J + K_J * K_B * C_Dx * (1 + K_C * K_J) + K_J + 1 := by
  dsimp only
  let PN := nullProj Jstar hcompl
  let PX := rangeProj Jstar hcompl
  let B1 := opB1 Hf PN PX x_tilde
  let C1 := opC1 Hf PN PX x_tilde
  let D1plus := opD1InvExt Jstar hcompl Hf x_tilde
  let M := schurApproxInv Jstar hcompl Hf Jplus x_tilde
  let K_B := ‖PX‖ * ‖Hf‖ * ‖PN‖
  let K_C := ‖PN‖ * ‖Hf‖ * ‖PX‖
  let K_J := ‖Jplus‖
  have hCDx_nonneg : 0 ≤ C_Dx :=
    (mul_nonneg (norm_nonneg D1plus) (norm_nonneg x_tilde)).trans hD1plus_x
  have hC_M_pos : 0 < C_Dx * K_C * K_J + K_J * K_B * C_Dx * (1 + K_C * K_J) + K_J + 1 := by
    positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hC_M_pos.le fun z ↦ ?_
  have hdiff_z : (M - D1plus) z =
      -D1plus (C1 (Jplus z)) - Jplus (B1 (D1plus (z - C1 (Jplus z)))) + Jplus z := by
    simp only [M, schurApproxInv, sub_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_sub]
    abel
  have opNorm3 : ∀ (A B C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
      (w : EuclideanSpace ℝ (Fin n)), ‖A (B (C w))‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ * ‖w‖ := fun A B C w ↦ by
    calc ‖A (B (C w))‖ ≤ ‖A‖ * (‖B‖ * (‖C‖ * ‖w‖)) :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
            ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
              (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))) (norm_nonneg _))
      _ = ‖A‖ * ‖B‖ * ‖C‖ * ‖w‖ := by ring
  have h1 : ‖-D1plus (C1 (Jplus z))‖ ≤ (C_Dx * K_C * K_J) * ‖z‖ := by
    rw [norm_neg]
    calc ‖D1plus (C1 (Jplus z))‖
        ≤ ‖D1plus‖ * ‖C1‖ * K_J * ‖z‖ := opNorm3 D1plus C1 Jplus z
      _ ≤ ‖D1plus‖ * (K_C * ‖x_tilde‖) * K_J * ‖z‖ := by gcongr; exact norm_opC1_le Hf PN PX x_tilde
      _ = (‖D1plus‖ * ‖x_tilde‖) * K_C * K_J * ‖z‖ := by ring
      _ ≤ C_Dx * K_C * K_J * ‖z‖ := by gcongr
  have hy_norm : ‖z - C1 (Jplus z)‖ ≤ (1 + K_C * K_J) * ‖z‖ := by
    calc ‖z - C1 (Jplus z)‖
        ≤ ‖z‖ + ‖C1‖ * (K_J * ‖z‖) :=
          (norm_sub_le _ _).trans (add_le_add_right ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))) _)
      _ ≤ ‖z‖ + (K_C * ‖x_tilde‖) * (K_J * ‖z‖) := by gcongr; exact norm_opC1_le Hf PN PX x_tilde
      _ ≤ ‖z‖ + (K_C * 1) * (K_J * ‖z‖) := by gcongr
      _ = (1 + K_C * K_J) * ‖z‖ := by ring
  have h2 : ‖Jplus (B1 (D1plus (z - C1 (Jplus z))))‖ ≤
      (K_J * K_B * C_Dx * (1 + K_C * K_J)) * ‖z‖ := by
    calc ‖Jplus (B1 (D1plus (z - C1 (Jplus z))))‖
        ≤ K_J * ‖B1‖ * ‖D1plus‖ * ‖z - C1 (Jplus z)‖ :=
          opNorm3 Jplus B1 D1plus (z - C1 (Jplus z))
      _ ≤ K_J * (K_B * ‖x_tilde‖) * ‖D1plus‖ * ‖z - C1 (Jplus z)‖ := by
          gcongr; exact norm_opB1_le Hf PN PX x_tilde
      _ = K_J * K_B * (‖D1plus‖ * ‖x_tilde‖) * ‖z - C1 (Jplus z)‖ := by ring
      _ ≤ K_J * K_B * C_Dx * ((1 + K_C * K_J) * ‖z‖) := by gcongr
      _ = (K_J * K_B * C_Dx * (1 + K_C * K_J)) * ‖z‖ := by ring
  have h3 : ‖Jplus z‖ ≤ K_J * ‖z‖ := ContinuousLinearMap.le_opNorm _ _
  calc ‖(M - D1plus) z‖
      = ‖-D1plus (C1 (Jplus z)) - Jplus (B1 (D1plus (z - C1 (Jplus z)))) + Jplus z‖ := by
          rw [hdiff_z]
    _ ≤ ‖-D1plus (C1 (Jplus z))‖ + ‖Jplus (B1 (D1plus (z - C1 (Jplus z))))‖ + ‖Jplus z‖ := by
          linarith [norm_add_le (-D1plus (C1 (Jplus z)) - Jplus (B1 (D1plus (z - C1 (Jplus z)))))
              (Jplus z),
            norm_sub_le (-D1plus (C1 (Jplus z))) (Jplus (B1 (D1plus (z - C1 (Jplus z)))))]
    _ ≤ (C_Dx * K_C * K_J + K_J * K_B * C_Dx * (1 + K_C * K_J) + K_J + 1) * ‖z‖ := by
          nlinarith [norm_nonneg z]

/-- First-order residual bound $\|J_x M(x) - I\| \le K_{\mathrm{err}} \|\tilde{x}\|$. -/
private lemma schur_approx_inv_mul_sub_id_norm_le
    (Jstar : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hcompl : IsCompl (nullSpace Jstar) (rangeSpace Jstar))
    (Hf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (Jx Jplus : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    {x_tilde : EuclideanSpace ℝ (Fin n)} {L_H C_Dx C_M : ℝ}
    (hLH : 0 ≤ L_H)
    (hD1_inv : (opD1OnNull Jstar hcompl Hf x_tilde).IsInvertible)
    (hJplus_right : Jstar.comp Jplus = rangeProj Jstar hcompl)
    (hPN_Jplus : (nullProj Jstar hcompl).comp Jplus = 0)
    (hx_le_one : ‖x_tilde‖ ≤ 1)
    (hD1plus_x : ‖opD1InvExt Jstar hcompl Hf x_tilde‖ * ‖x_tilde‖ ≤ C_Dx)
    (hRJ : ‖Jx - Jstar - Hf x_tilde‖ ≤ L_H * ‖x_tilde‖ ^ 2) :
    let PN := nullProj Jstar hcompl
    let PX := rangeProj Jstar hcompl
    let D1plus := opD1InvExt Jstar hcompl Hf x_tilde
    let M := schurApproxInv Jstar hcompl Hf Jplus x_tilde
    let K_A := ‖PX‖ * ‖Hf‖ * ‖PX‖
    let K_B := ‖PX‖ * ‖Hf‖ * ‖PN‖
    let K_C := ‖PN‖ * ‖Hf‖ * ‖PX‖
    let K_J := ‖Jplus‖
    ‖M - D1plus‖ ≤ C_M →
    ‖Jx.comp M - ContinuousLinearMap.id ℝ _‖ ≤
      (K_A * K_J + (K_A + K_C) * K_J * K_B * C_Dx * (1 + K_C * K_J) +
        L_H * C_M + L_H * C_Dx + 1) * ‖x_tilde‖ := by
  dsimp only
  intro hM_sub
  let PN := nullProj Jstar hcompl
  let PX := rangeProj Jstar hcompl
  let A1 := opA1 Hf PN PX x_tilde
  let B1 := opB1 Hf PN PX x_tilde
  let C1 := opC1 Hf PN PX x_tilde
  let D1plus := opD1InvExt Jstar hcompl Hf x_tilde
  let M := schurApproxInv Jstar hcompl Hf Jplus x_tilde
  let K_A := ‖PX‖ * ‖Hf‖ * ‖PX‖
  let K_B := ‖PX‖ * ‖Hf‖ * ‖PN‖
  let K_C := ‖PN‖ * ‖Hf‖ * ‖PX‖
  let K_J := ‖Jplus‖
  let RJ := Jx - Jstar - Hf x_tilde
  have hCDx_nonneg : 0 ≤ C_Dx :=
    (mul_nonneg (norm_nonneg D1plus) (norm_nonneg x_tilde)).trans hD1plus_x
  have hCM_nonneg : 0 ≤ C_M := (norm_nonneg _).trans hM_sub
  have hK_pos : 0 < K_A * K_J + (K_A + K_C) * K_J * K_B * C_Dx * (1 + K_C * K_J) +
      L_H * C_M + L_H * C_Dx + 1 := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK_pos.le (norm_nonneg x_tilde))
    fun z ↦ ?_
  have hJ1_res := linear_schur_approx_inv_residual Jstar hcompl Hf hD1_inv
    hJplus_right hPN_Jplus z
  dsimp only at hJ1_res
  have hUz : (Jx.comp M - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) z =
      ((Jstar + Hf x_tilde) (M z) - z) + RJ ((M - D1plus) z) + RJ (D1plus z) := by
    simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      add_apply, RJ, map_sub]
    abel
  have hy_norm : ‖z - C1 (Jplus z)‖ ≤ (1 + K_C * K_J) * ‖z‖ := by
    calc ‖z - C1 (Jplus z)‖
        ≤ ‖z‖ + ‖C1‖ * (K_J * ‖z‖) :=
          (norm_sub_le _ _).trans (add_le_add_right ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))) _)
      _ ≤ ‖z‖ + (K_C * ‖x_tilde‖) * (K_J * ‖z‖) := by gcongr; exact norm_opC1_le Hf PN PX x_tilde
      _ ≤ ‖z‖ + (K_C * 1) * (K_J * ‖z‖) := by gcongr
      _ = (1 + K_C * K_J) * ‖z‖ := by ring
  have hterm1 : ‖(Jstar + Hf x_tilde) (M z) - z‖ ≤
      (K_A * K_J + (K_A + K_C) * K_J * K_B * C_Dx * (1 + K_C * K_J)) *
        ‖x_tilde‖ * ‖z‖ := by
    rw [hJ1_res]
    have ha : ‖A1 (Jplus z)‖ ≤ K_A * K_J * ‖x_tilde‖ * ‖z‖ := by
      calc ‖A1 (Jplus z)‖ ≤ ‖A1‖ * (K_J * ‖z‖) :=
            (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
              (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
        _ ≤ (K_A * ‖x_tilde‖) * (K_J * ‖z‖) := by gcongr; exact norm_opA1_le Hf PN PX x_tilde
        _ = K_A * K_J * ‖x_tilde‖ * ‖z‖ := by ring
    have hAC : ‖A1 + C1‖ ≤ (K_A + K_C) * ‖x_tilde‖ := by
      calc ‖A1 + C1‖ ≤ ‖A1‖ + ‖C1‖ := norm_add_le _ _
        _ ≤ K_A * ‖x_tilde‖ + K_C * ‖x_tilde‖ := by
              gcongr
              · exact norm_opA1_le Hf PN PX x_tilde
              · exact norm_opC1_le Hf PN PX x_tilde
        _ = (K_A + K_C) * ‖x_tilde‖ := by ring
    have hb : ‖(A1 + C1) (Jplus (B1 (D1plus (z - C1 (Jplus z)))))‖ ≤
        ((K_A + K_C) * K_J * K_B * C_Dx * (1 + K_C * K_J)) * ‖x_tilde‖ * ‖z‖ := by
      calc ‖(A1 + C1) (Jplus (B1 (D1plus (z - C1 (Jplus z)))))‖
          ≤ ‖A1 + C1‖ * (K_J * (‖B1‖ * (‖D1plus‖ * ‖z - C1 (Jplus z)‖))) := by
            refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ?_
              (norm_nonneg _))
            refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ?_
              (norm_nonneg _))
            exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
              (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
        _ ≤ ((K_A + K_C) * ‖x_tilde‖) *
              (K_J * ((K_B * ‖x_tilde‖) * (‖D1plus‖ * ((1 + K_C * K_J) * ‖z‖)))) := by
            gcongr; exact norm_opB1_le Hf PN PX x_tilde
        _ = (K_A + K_C) * K_J * K_B * (‖D1plus‖ * ‖x_tilde‖) *
              (1 + K_C * K_J) * ‖x_tilde‖ * ‖z‖ := by ring
        _ ≤ (K_A + K_C) * K_J * K_B * C_Dx * (1 + K_C * K_J) * ‖x_tilde‖ * ‖z‖ := by gcongr
    calc ‖A1 (Jplus z) - (A1 + C1) (Jplus (B1 (D1plus (z - C1 (Jplus z)))))‖
        ≤ ‖A1 (Jplus z)‖ + ‖(A1 + C1) (Jplus (B1 (D1plus (z - C1 (Jplus z)))))‖ :=
          norm_sub_le _ _
      _ ≤ (K_A * K_J + (K_A + K_C) * K_J * K_B * C_Dx * (1 + K_C * K_J)) *
            ‖x_tilde‖ * ‖z‖ := by linarith
  have hterm2 : ‖RJ ((M - D1plus) z)‖ ≤ (L_H * C_M) * ‖x_tilde‖ * ‖z‖ := by
    calc ‖RJ ((M - D1plus) z)‖
        ≤ ‖RJ‖ * (‖M - D1plus‖ * ‖z‖) :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
            (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
      _ ≤ (L_H * ‖x_tilde‖ ^ 2) * (C_M * ‖z‖) := by gcongr
      _ = L_H * C_M * (‖x_tilde‖ * ‖x_tilde‖) * ‖z‖ := by ring
      _ ≤ L_H * C_M * (‖x_tilde‖ * 1) * ‖z‖ := by gcongr
      _ = (L_H * C_M) * ‖x_tilde‖ * ‖z‖ := by ring
  have hterm3 : ‖RJ (D1plus z)‖ ≤ (L_H * C_Dx) * ‖x_tilde‖ * ‖z‖ := by
    calc ‖RJ (D1plus z)‖
        ≤ ‖RJ‖ * (‖D1plus‖ * ‖z‖) :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
            (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
      _ ≤ (L_H * ‖x_tilde‖ ^ 2) * (‖D1plus‖ * ‖z‖) := by gcongr
      _ = L_H * (‖D1plus‖ * ‖x_tilde‖) * ‖x_tilde‖ * ‖z‖ := by ring
      _ ≤ L_H * C_Dx * ‖x_tilde‖ * ‖z‖ := by gcongr
  calc ‖(Jx.comp M - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) z‖
      = ‖((Jstar + Hf x_tilde) (M z) - z) + RJ ((M - D1plus) z) + RJ (D1plus z)‖ := by rw [hUz]
    _ ≤ ‖(Jstar + Hf x_tilde) (M z) - z‖ + ‖RJ ((M - D1plus) z)‖ + ‖RJ (D1plus z)‖ := by
          linarith [norm_add_le (((Jstar + Hf x_tilde) (M z) - z) + RJ ((M - D1plus) z))
            (RJ (D1plus z)),
            norm_add_le ((Jstar + Hf x_tilde) (M z) - z) (RJ ((M - D1plus) z))]
    _ ≤ (K_A * K_J + (K_A + K_C) * K_J * K_B * C_Dx * (1 + K_C * K_J) +
          L_H * C_M + L_H * C_Dx + 1) * ‖x_tilde‖ * ‖z‖ := by
          nlinarith [norm_nonneg x_tilde, norm_nonneg z]

/-- Finite-dimensional right-invertibility implies two-sided `ContinuousLinearMap.IsInvertible`
with explicit inverse. -/
private lemma isInvertible_of_comp_eq_id_finDim
    {A R : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hAR : A.comp R = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) :
    A.IsInvertible ∧ A.inverse = R := by
  have hAR_apply : ∀ v, A (R v) = v := fun v ↦ by
    rw [← ContinuousLinearMap.comp_apply, hAR, ContinuousLinearMap.id_apply]
  have hsurj : Function.Surjective A.toLinearMap := fun v ↦ ⟨R v, hAR_apply v⟩
  have hinj : Function.Injective A.toLinearMap := LinearMap.injective_iff_surjective.mpr hsurj
  have hRA : R.comp A = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) :=
    ContinuousLinearMap.ext fun v ↦ hinj (by
      rw [ContinuousLinearMap.id_apply]
      exact hAR_apply (A v))
  exact ⟨ContinuousLinearMap.IsInvertible.of_inverse hAR hRA,
    ContinuousLinearMap.inverse_eq hAR hRA⟩

/-- Neumann-series inversion and $\mathcal{O}(1)$ remainder bound for $J_x$ from an approximate
inverse $M$ satisfying $\|M - D_1^+\| \le C_M$ and $\|J_x M - I\| \le K_{\mathrm{err}}
\|\tilde{x}\| \le 1/2$. -/
private lemma schur_inverse_perturbation_bound
    {Jx M D1plus : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {x_tilde : EuclideanSpace ℝ (Fin n)} {C_M K_err C_Dx : ℝ}
    (hK_err : 0 ≤ K_err)
    (hM_sub : ‖M - D1plus‖ ≤ C_M)
    (hD1plus_x : ‖D1plus‖ * ‖x_tilde‖ ≤ C_Dx)
    (hU_sub : ‖Jx.comp M - ContinuousLinearMap.id ℝ _‖ ≤ K_err * ‖x_tilde‖)
    (hU_half : ‖Jx.comp M - ContinuousLinearMap.id ℝ _‖ ≤ 1 / 2) :
    Jx.IsInvertible ∧ ‖Jx.inverse - D1plus‖ ≤ 2 * C_M + 2 * K_err * C_Dx := by
  have hCM_nonneg : 0 ≤ C_M := (norm_nonneg _).trans hM_sub
  set U := Jx.comp M
  have hid_inv : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  have hid_norm : ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).inverse‖ ≤ 1 := by
    rw [ContinuousLinearMap.inverse_id]
    exact ContinuousLinearMap.norm_id_le
  have hU_inv : U.IsInvertible := hid_inv.of_mul_norm_sub_lt hid_norm (by linarith)
  have hU_inv_norm : ‖U.inverse‖ ≤ 2 := by
    have h1 := hid_inv.norm_inverse_le_of_mul_norm_sub_lt hid_norm (by linarith)
    have hden : (1 : ℝ) / 2 ≤ 1 - 1 * ‖U - ContinuousLinearMap.id ℝ _‖ := by linarith
    calc ‖U.inverse‖ ≤ 1 / (1 - 1 * ‖U - ContinuousLinearMap.id ℝ _‖) := h1
      _ ≤ 1 / (1 / 2) := div_le_div_of_nonneg_left zero_le_one (by norm_num) hden
      _ = 2 := by norm_num
  have hJx_comp : Jx.comp (M.comp U.inverse) = ContinuousLinearMap.id ℝ _ := by
    rw [← ContinuousLinearMap.comp_assoc]
    exact hU_inv.self_comp_inverse
  obtain ⟨hJx_inv, hJx_inv_eq⟩ := isInvertible_of_comp_eq_id_finDim hJx_comp
  have hU_inv_sub_id : ‖U.inverse - ContinuousLinearMap.id ℝ _‖ ≤ 2 * K_err * ‖x_tilde‖ := by
    have hfactor : U.inverse - ContinuousLinearMap.id ℝ _ =
        U.inverse.comp (ContinuousLinearMap.id ℝ _ - U) := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
        map_sub, hU_inv.inverse_apply_self]
    rw [hfactor]
    calc ‖U.inverse.comp (ContinuousLinearMap.id ℝ _ - U)‖
        ≤ ‖U.inverse‖ * ‖ContinuousLinearMap.id ℝ _ - U‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 2 * ‖U - ContinuousLinearMap.id ℝ _‖ := by rw [norm_sub_rev]; gcongr
      _ ≤ 2 * (K_err * ‖x_tilde‖) := by gcongr
      _ = 2 * K_err * ‖x_tilde‖ := by ring
  refine ⟨hJx_inv, ?_⟩
  have hsplit : Jx.inverse - D1plus =
      (M - D1plus).comp U.inverse + D1plus.comp (U.inverse - ContinuousLinearMap.id ℝ _) := by
    rw [hJx_inv_eq]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_sub]
    abel
  rw [hsplit]
  calc ‖(M - D1plus).comp U.inverse + D1plus.comp (U.inverse - ContinuousLinearMap.id ℝ _)‖
      ≤ ‖(M - D1plus).comp U.inverse‖ +
          ‖D1plus.comp (U.inverse - ContinuousLinearMap.id ℝ _)‖ := norm_add_le _ _
    _ ≤ ‖M - D1plus‖ * ‖U.inverse‖ +
          ‖D1plus‖ * ‖U.inverse - ContinuousLinearMap.id ℝ _‖ := by
        gcongr <;> exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ C_M * 2 + ‖D1plus‖ * (2 * K_err * ‖x_tilde‖) := by gcongr
    _ = 2 * C_M + 2 * K_err * (‖D1plus‖ * ‖x_tilde‖) := by ring
    _ ≤ 2 * C_M + 2 * K_err * C_Dx := by gcongr

/-- **Lemma 1 (`\label{lem:Jinv}`, Schur-complement Jacobian inverse expansion)**:
Under Assumption 2, there exist constants $\rho > 0$, $\gamma > 0$, and
$C_{\mathrm{inv}} > 0$ such that at every point $x \in W(\rho, \gamma)$:
1. $J_f(x)$ is nonsingular (`IsUnit (Jf x)` and
   `(Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x)).IsInvertible`),
2. $\|J_f(x)^{-1} - P_{\mathcal{N}} D_1(x)^{-1} P_{\mathcal{N}}\| \le C_{\mathrm{inv}}$
   (i.e., $J_f(x)^{-1} = P_{\mathcal{N}} D_1(x)^{-1} P_{\mathcal{N}} + \mathcal{O}(1)$),
3. $\|J_f(x)^{-1} P_{\mathcal{X}} w\| \le C_{\mathrm{inv}} \|P_{\mathcal{X}} w\|$ and
   $\|P_{\mathcal{X}} J_f(x)^{-1} w\| \le C_{\mathrm{inv}} \|w\|$ for all $w \in \mathbb{R}^n$,
4. $\|J_f(x)^{-1} D_1(x)\tilde{x} - P_{\mathcal{N}}\tilde{x}\| \le
   C_{\mathrm{inv}} \|D_1(x)\tilde{x}\|$. -/
theorem singular_jacobian_inverse_expansion
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {Hf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n)}
    {x_star φ : EuclideanSpace ℝ (Fin n)}
    (hass : IsSingularRootAssumptions f Jf Hf x_star φ) :
    let Jstar := Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x_star)
    let PN := nullProj Jstar hass.compl_ker_range
    let PX := rangeProj Jstar hass.compl_ker_range
    ∃ ρ > 0, ∃ γ > 0, ∃ C_inv > 0,
      ∀ x ∈ singularCone x_star PN PX ρ γ,
        IsUnit (Jf x) ∧
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x)).IsInvertible ∧
        ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x)).inverse -
            opD1InvExt Jstar hass.compl_ker_range Hf (x - x_star)‖ ≤ C_inv ∧
        (∀ w : EuclideanSpace ℝ (Fin n),
          ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x)).inverse (PX w)‖ ≤ C_inv * ‖PX w‖) ∧
        (∀ w : EuclideanSpace ℝ (Fin n),
          ‖PX ((Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x)).inverse w)‖ ≤ C_inv * ‖w‖) ∧
        ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x)).inverse
            (opD1 Hf PN PX (x - x_star) (x - x_star)) - PN (x - x_star)‖ ≤
          C_inv * ‖opD1 Hf PN PX (x - x_star) (x - x_star)‖ := by
  dsimp only
  let Jstar := Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x_star)
  let hcompl := hass.compl_ker_range
  let PN := nullProj Jstar hcompl
  let PX := rangeProj Jstar hcompl
  obtain ⟨δ_f, hδ_f_pos, L_H, hL_H_pos, _, _, hTaylor_J⟩ := hass.twice_lipschitz_diff
  obtain ⟨γ₁, hγ₁_pos, C_D, hC_D_pos, hD1_cone⟩ :=
    opD1OnNull_isInvertible_on_cone Jstar hcompl Hf hass.ker_eq_span hass.nondegenerate
  obtain ⟨Jplus, hJplus_right, _, hPN_Jplus, _⟩ := exists_range_pseudoinverse Jstar hcompl
  let γ : ℝ := min γ₁ 1
  have hγ_pos : 0 < γ := lt_min hγ₁_pos zero_lt_one
  have hγ_le_one : γ ≤ 1 := min_le_right _ _
  let K_A : ℝ := ‖PX‖ * ‖Hf‖ * ‖PX‖
  let K_B : ℝ := ‖PX‖ * ‖Hf‖ * ‖PN‖
  let K_C : ℝ := ‖PN‖ * ‖Hf‖ * ‖PX‖
  let K_J : ℝ := ‖Jplus‖
  let C_Dx : ℝ := 2 * C_D
  let C_M : ℝ := C_Dx * K_C * K_J + K_J * K_B * C_Dx * (1 + K_C * K_J) + K_J + 1
  let K_err : ℝ := K_A * K_J + (K_A + K_C) * K_J * K_B * C_Dx * (1 + K_C * K_J) +
    L_H * C_M + L_H * C_Dx + 1
  have hK_err_pos : 0 < K_err := by dsimp only [K_err, C_M, C_Dx]; positivity
  let ρ : ℝ := min (min (δ_f / 2) 1) (1 / (2 * K_err))
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; positivity
  have hρ_lt_δf : ρ < δ_f := by
    have h1 : ρ ≤ δ_f / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hρ_le_one : ρ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hρ_Kerr : K_err * ρ ≤ 1 / 2 := by
    have h1 : ρ ≤ 1 / (2 * K_err) := min_le_right _ _
    calc K_err * ρ ≤ K_err * (1 / (2 * K_err)) := by gcongr
      _ = 1 / 2 := by field_simp [hK_err_pos.ne']
  let C_rem : ℝ := 2 * C_M + 2 * K_err * C_Dx
  let C_inv : ℝ := C_rem * (‖PX‖ + 1)
  have hC_inv_pos : 0 < C_inv := by dsimp only [C_inv, C_rem, C_M, C_Dx]; positivity
  refine ⟨ρ, hρ_pos, γ, hγ_pos, C_inv, hC_inv_pos, fun x hx ↦ ?_⟩
  let x_tilde := x - x_star
  have hx_le_ρ : ‖x_tilde‖ ≤ ρ := hx.2.1
  have hx_le_one : ‖x_tilde‖ ≤ 1 := hx_le_ρ.trans hρ_le_one
  have hx_ball : x ∈ Metric.ball x_star δ_f := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hx_le_ρ.trans_lt hρ_lt_δf
  obtain ⟨hD1_inv, hD1plus_norm⟩ := hD1_cone hγ_pos.le (min_le_left _ _) hx
  have hxN_pos : 0 < ‖PN x_tilde‖ :=
    norm_nullProj_pos_of_mem_singularCone (nullProj_add_rangeProj Jstar hcompl) hγ_pos.le hx
  let D1plus := opD1InvExt Jstar hcompl Hf x_tilde
  have hD1plus_x_le : ‖D1plus‖ * ‖x_tilde‖ ≤ C_Dx := by
    have hx_cone : ‖x_tilde‖ ≤ (1 + γ) * ‖PN x_tilde‖ :=
      norm_sub_le_of_mem_singularCone (nullProj_add_rangeProj Jstar hcompl) hx
    calc ‖D1plus‖ * ‖x_tilde‖
        ≤ (C_D / ‖PN x_tilde‖) * ((1 + γ) * ‖PN x_tilde‖) := by gcongr
      _ = C_D * (1 + γ) := by field_simp [hxN_pos.ne']
      _ ≤ C_D * (1 + 1) := by gcongr
      _ = C_Dx := by dsimp only [C_Dx]; ring
  let M := schurApproxInv Jstar hcompl Hf Jplus x_tilde
  have hM_sub_norm : ‖M - D1plus‖ ≤ C_M :=
    schur_approx_inv_sub_norm_le Jstar hcompl Hf Jplus hx_le_one hD1plus_x_le
  let Jx := Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x)
  have hU_sub_id : ‖Jx.comp M - ContinuousLinearMap.id ℝ _‖ ≤ K_err * ‖x_tilde‖ :=
    schur_approx_inv_mul_sub_id_norm_le Jstar hcompl Hf Jx Jplus hL_H_pos.le hD1_inv
      hJplus_right hPN_Jplus hx_le_one hD1plus_x_le (hTaylor_J x hx_ball) hM_sub_norm
  have hU_half : ‖Jx.comp M - ContinuousLinearMap.id ℝ _‖ ≤ 1 / 2 :=
    hU_sub_id.trans ((mul_le_mul_of_nonneg_left hx_le_ρ hK_err_pos.le).trans hρ_Kerr)
  obtain ⟨hJx_inv, hrem_bound⟩ :=
    schur_inverse_perturbation_bound hK_err_pos.le hM_sub_norm hD1plus_x_le hU_sub_id hU_half
  have hJf_unit : IsUnit (Jf x) := by
    obtain ⟨eqv, heqv⟩ := hJx_inv
    have hunit_clm : IsUnit Jx := by
      refine ⟨⟨eqv.toContinuousLinearMap, eqv.symm.toContinuousLinearMap, ?_, ?_⟩, heqv⟩
      · exact ContinuousLinearMap.ext fun v ↦ eqv.apply_symm_apply v
      · exact ContinuousLinearMap.ext fun v ↦ eqv.symm_apply_apply v
    exact (MulEquiv.isUnit_map (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toMulEquiv).mp
      hunit_clm
  have hC_rem_le_C_inv : C_rem ≤ C_inv := by
    dsimp only [C_inv]
    nlinarith [norm_nonneg PX]
  refine ⟨hJf_unit, hJx_inv, hrem_bound.trans hC_rem_le_C_inv, ?_, ?_, ?_⟩
  · intro w
    have h1 : Jx.inverse (PX w) = (Jx.inverse - D1plus) (PX w) := by
      rw [sub_apply, opD1InvExt_rangeProj_apply, sub_zero]
    rw [h1]
    calc ‖(Jx.inverse - D1plus) (PX w)‖
        ≤ ‖Jx.inverse - D1plus‖ * ‖PX w‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C_inv * ‖PX w‖ := by gcongr; exact hrem_bound.trans hC_rem_le_C_inv
  · intro w
    have h1 : PX (Jx.inverse w) = PX ((Jx.inverse - D1plus) w) := by
      rw [sub_apply, map_sub, rangeProj_opD1InvExt_apply, sub_zero]
    rw [h1]
    calc ‖PX ((Jx.inverse - D1plus) w)‖
        ≤ ‖PX‖ * ‖(Jx.inverse - D1plus) w‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖PX‖ * (‖Jx.inverse - D1plus‖ * ‖w‖) := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖PX‖ + 1) * (C_rem * ‖w‖) := by gcongr; linarith
      _ = C_inv * ‖w‖ := by dsimp only [C_inv]; ring
  · have h1 : Jx.inverse (opD1 Hf PN PX x_tilde x_tilde) - PN x_tilde =
        (Jx.inverse - D1plus) (opD1 Hf PN PX x_tilde x_tilde) := by
      rw [sub_apply, opD1InvExt_opD1_apply Jstar hcompl Hf hD1_inv x_tilde]
    rw [h1]
    calc ‖(Jx.inverse - D1plus) (opD1 Hf PN PX x_tilde x_tilde)‖
        ≤ ‖Jx.inverse - D1plus‖ * ‖opD1 Hf PN PX x_tilde x_tilde‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ C_inv * ‖opD1 Hf PN PX x_tilde x_tilde‖ := by
          gcongr; exact hrem_bound.trans hC_rem_le_C_inv

end SchurComplementInverse

end Papers.arxiv_2511_14713
