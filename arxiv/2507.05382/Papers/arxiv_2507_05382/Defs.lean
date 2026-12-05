module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
M. Marques Alves, J. E. Navarro Caballero, R. T. Marcavillaca, "An inexact inertial projective
splitting algorithm with strong convergence", arXiv:2507.05382 (v1),
https://arxiv.org/abs/2507.05382. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2507_05382/README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.EnlargementCalculus
public import PaperLib.Optimization.MonotoneOperator.HaugazeauInertial

/-!
# Enlarged Primal-Dual Space, Affine Separators, and Inertial Projective Splitting

Foundational carriers, operator-enlargement lemmas, extended-solution geometry, affine cutting
functionals, and the core inexact double-inertial projective splitting iteration from M. Marques
Alves, J. E. Navarro Caballero, and R. T. Marcavillaca, *"An inexact inertial projective splitting
algorithm with strong convergence"* (`arXiv:2507.05382v1`):
- **Enlarged Hilbert space $\boldsymbol{\mathcal{H}}_\gamma$**: `EnlargedSpace`, `mkEnlarged`,
  `primal`, `dual`, `dualLast`, inner-product/norm formulas, and strong/weak convergence.
- **Preliminaries and Appendix B**: enlargement calculus (`enlargement_mono`,
  `opAdd_enlargement_subset`, `isSetMonotone_iff_graph_subset_enlargement_zero`,
  `isMaximalMonotone_iff_enlargement_zero_eq`,
  `mem_enlargement_of_tendsto_toWeakSpace_of_tendsto`), cocoercive transport
  (`mem_enlargement_ofFunOn_of_isCocoerciveOn`), product enlargements
  (`prodPairOp_enlargement_subset`), projection and finite-sum inequalities, and
  subspace/adjoint-composition weak-graph closedness (`subspace_enlargement_weak_graph_closed`,
  `mem_graph_of_tendsto_comp_adjoint`, `mem_graph_family_of_tendsto_sum_adjoint`).
- **Problem, $\mathcal{S}_e$, and separators**: `compositeInclusionOp`, `compositeSolSet`,
  `extendedSolSet`, `affineSeparator`, `affineSeparatorGrad`, `affineSeparatorMap`,
  `psCutHalfspace`, and optimality.
- **Algorithm 1 and well-definedness**: extrapolation identities, `proxErrorVec`,
  `IsInexactProxStep`, `IsInertialPSRun`, Haugazeau outer-approximation invariance, and unique
  projection well-definedness (`inertialPSRun_wellDefined`, `inertialPSRun_mem_unpSet`).

## Main declarations

`EnlargedSpace`, `mkEnlarged`, `primal`, `dual`, `dualLast`, `EnlargedSpace.ext`,
`sum_adjoint_add_dualLast`, `enlarged_inner`, `enlarged_norm_sq`, `enlarged_norm`,
`tendsto_enlarged_iff`, `tendsto_toWeakSpace_enlarged_iff`, `enlargement_mono`,
`opAdd_enlargement_subset`, `isSetMonotone_iff_graph_subset_enlargement_zero`,
`isMaximalMonotone_iff_enlargement_zero_eq`, `mem_enlargement_of_tendsto_toWeakSpace_of_tendsto`,
`mem_enlargement_ofFunOn_of_isCocoerciveOn`, `prodPairOp_enlargement_subset`,
`nearestPointProj_norm_sub_sq_le`, `nearestPointProj_inner_le_zero`, `norm_fin_sum_sq_le`,
`norm_sum_add_last_sq_le`, `subspace_enlargement_weak_graph_closed`,
`mem_graph_of_tendsto_comp_adjoint`, `mem_graph_family_of_tendsto_sum_adjoint`,
`compositeInclusionOp`, `compositeSolSet`, `mem_compositeSolSet_iff`, `extendedSolSet`,
`extendedSolSet_eq_biInter`, `isClosed_extendedSolSet`, `convex_extendedSolSet`, `affineSeparator`,
`affineSeparatorGrad`, `affineSeparatorMap`, `affineSeparator_eq_affine`,
`affineSeparator_eq_inner_grad`, `affineSeparator_nonpos_of_mem_extendedSolSet`,
`hasGradientAt_affineSeparator`, `gradient_affineSeparator`, `affineSeparatorGrad_norm_sq`,
`affineSeparatorGrad_eq_zero_iff`, `mem_extendedSolSet_of_grad_eq_zero_of_eps_zero`,
`mem_extendedSolSet_of_grad_eq_zero_of_exists_nonneg`, `primal_inertialHat`, `dual_inertialHat`,
`primal_inertialTilde`, `dual_inertialTilde`, `dualLast_inertialHat`, `dualLast_inertialTilde`,
`proxErrorVec`, `IsInexactProxStep`, `isInexactProxStep_resolvent`,
`not_isInexactProxStep_swapped_resolvent`, `inexactProxStep_inner_sub_ge`,
`affineSeparator_inertialTilde_ge`, `mem_extendedSolSet_of_stopping_criteria`, `psCutHalfspace`,
`psCutHalfspace_eq_affineSublevel`, `isClosed_psCutHalfspace`, `convex_psCutHalfspace`,
`extendedSolSet_subset_psCutHalfspace`, `IsInertialPSRun`, `inertialPSRun_wellDefined`,
`inertialPSRun_mem_unpSet`, `inertialPSRun_mem_inter`.

## Source correspondence

Anchored to `ACM25_PS.tex` (`arXiv:2507.05382v1`):
- `\label{sec:gn}`, `\label{eq:def.wn}`: `EnlargedSpace`, `mkEnlarged`,
  `primal`, `dual`, `dualLast`, `EnlargedSpace.ext`, `sum_adjoint_add_dualLast`, `enlarged_inner`,
  `enlarged_norm_sq`, `enlarged_norm`, `tendsto_enlarged_iff`, `tendsto_toWeakSpace_enlarged_iff`.
- `\label{pr:teps}`,
  `\label{eq:ineq.norm}`: `enlargement_mono`, `opAdd_enlargement_subset`,
  `isSetMonotone_iff_graph_subset_enlargement_zero`, `isMaximalMonotone_iff_enlargement_zero_eq`,
  `mem_enlargement_of_tendsto_toWeakSpace_of_tendsto`, `mem_enlargement_ofFunOn_of_isCocoerciveOn`,
  `prodPairOp_enlargement_subset`, `nearestPointProj_norm_sub_sq_le`,
  `nearestPointProj_inner_le_zero`, `norm_fin_sum_sq_le`, `norm_sum_add_last_sq_le`.
- `\label{app:ar}`, `\label{cor:proof}`:
  `subspace_enlargement_weak_graph_closed`, `mem_graph_of_tendsto_comp_adjoint`,
  `mem_graph_family_of_tendsto_sum_adjoint`.
- `\label{sec:main}`,
  `\label{lem:grad.sep}`: `compositeInclusionOp`, `compositeSolSet`, `mem_compositeSolSet_iff`,
  `extendedSolSet`, `primal_mem_compositeSolSet_of_mem_extendedSolSet`,
  `mem_compositeSolSet_iff_exists_mem_extendedSolSet`, `extendedSolSet_nonempty_iff`,
  `extendedSolSet_eq_biInter`, `isClosed_extendedSolSet`, `convex_extendedSolSet`,
  `affineSeparator`, `affineSeparatorGrad`, `affineSeparatorMap`, `affineSeparator_eq_affine`,
  `affineSeparator_eq_inner_grad`, `affineSeparator_nonpos_of_mem_extendedSolSet`,
  `hasGradientAt_affineSeparator`, `gradient_affineSeparator`, `affineSeparatorGrad_norm_sq`,
  `affineSeparatorGrad_eq_zero_iff`, `mem_extendedSolSet_of_grad_eq_zero_of_eps_zero`,
  `mem_extendedSolSet_of_grad_eq_zero_of_exists_nonneg`.
- `\label{alg:iHPEP}`,
  `\label{pro:inclutionset}`:
  `primal_inertialHat`, `dual_inertialHat`, `primal_inertialTilde`, `dual_inertialTilde`,
  `dualLast_inertialHat`, `dualLast_inertialTilde`, `dualLast_dual_inertialHat`,
  `dualLast_dual_inertialTilde`, `proxErrorVec`, `IsInexactProxStep`, `isInexactProxStep_resolvent`,
  `not_isInexactProxStep_swapped_resolvent`, `inexactProxStep_inner_sub_ge`,
  `affineSeparator_inertialTilde_ge`, `mem_extendedSolSet_of_stopping_criteria`, `psCutHalfspace`,
  `psCutHalfspace_eq_affineSublevel`, `isClosed_psCutHalfspace`, `convex_psCutHalfspace`,
  `extendedSolSet_subset_psCutHalfspace`, `IsInertialPSRun`, `inertialPSRun_wellDefined`,
  `inertialPSRun_mem_unpSet`, `inertialPSRun_mem_inter`.

## Formalization Notes

In `ACM25_PS.tex` (`arXiv:2507.05382v1`), Section 3, Remark (iii) following Algorithm 1, display
`\label{eq:arflo}` (lines 780–784) transposes the roles of $x_i^k$ and $y_i^k$ in the exact
resolvent specialization (`not_isInexactProxStep_swapped_resolvent`); the intended exact-resolvent
assignment is formalized in `isInexactProxStep_resolvent`. See `README.md#formalization-notes`.
-/

@[expose] public section
namespace Papers.arxiv_2507_05382

open Filter MonotoneOperator Set Topology
open scoped InnerProductSpace NNReal

/-! ### 1. Enlarged Primal-Dual Hilbert Space $\boldsymbol{\mathcal{H}}_\gamma$ -/

/-- Enlarged primal-dual product space `WithLp 2 (WithScaledInner γ H₀ × PiLp 2 H)`. -/
abbrev EnlargedSpace (γ : ℝ) (H₀ : Type*) {ι : Type*} (H : ι → Type*) : Type _ :=
  WithLp 2 (WithScaledInner γ H₀ × PiLp 2 H)

section EnlargedCoordinates
variable {γ : ℝ} {H₀ : Type*} {ι : Type*} {H : ι → Type*}
/-- Construct `(z, w)` in `EnlargedSpace γ H₀ H` from `z : H₀` and `w : ∀ i, H i`. -/
def mkEnlarged (z : H₀) (w : ∀ i, H i) : EnlargedSpace γ H₀ H :=
  WithLp.toLp 2 (WithScaledInner.toScaled z, WithLp.toLp 2 w)
theorem mkEnlarged_def (z : H₀) (w : ∀ i, H i) :
    mkEnlarged (γ := γ) z w = WithLp.toLp 2 (WithScaledInner.toScaled z, WithLp.toLp 2 w) := rfl
/-- Extract the primal coordinate `z : H₀` of `p : EnlargedSpace γ H₀ H`. -/
def primal (p : EnlargedSpace γ H₀ H) : H₀ := p.ofLp.1.ofScaled
theorem primal_def (p : EnlargedSpace γ H₀ H) : primal p = p.ofLp.1.ofScaled := rfl
/-- Extract the `i`-th dual coordinate `w_i : H i` of `p : EnlargedSpace γ H₀ H`. -/
def dual (p : EnlargedSpace γ H₀ H) (i : ι) : H i := p.ofLp.2.ofLp i
theorem dual_def (p : EnlargedSpace γ H₀ H) (i : ι) : dual p i = p.ofLp.2.ofLp i := rfl
/-- Coordinatewise extensionality for `EnlargedSpace γ H₀ H`. -/
@[ext] theorem EnlargedSpace.ext {p p' : EnlargedSpace γ H₀ H}
    (h₁ : primal p = primal p') (h₂ : ∀ i, dual p i = dual p' i) : p = p' :=
  (WithLp.equiv 2 _).injective (Prod.ext (WithScaledInner.ext h₁) (PiLp.ext h₂))
@[simp, grind =] theorem primal_mkEnlarged (z : H₀) (w : ∀ i, H i) :
    primal (mkEnlarged (γ := γ) z w) = z := rfl
@[simp, grind =] theorem dual_mkEnlarged (z : H₀) (w : ∀ i, H i) (i : ι) :
    dual (mkEnlarged (γ := γ) z w) i = w i := rfl
@[simp] theorem mkEnlarged_primal_dual (p : EnlargedSpace γ H₀ H) :
    mkEnlarged (primal p) (dual p) = p := by ext <;> rfl
@[simp] theorem primal_smul {S : Type*} [SMul S H₀] [∀ i, SMul S (H i)]
    (c : S) (p : EnlargedSpace γ H₀ H) : primal (c • p) = c • primal p := rfl
@[simp] theorem dual_smul {S : Type*} [SMul S H₀] [∀ i, SMul S (H i)]
    (c : S) (p : EnlargedSpace γ H₀ H) (i : ι) : dual (c • p) i = c • dual p i := rfl

section AddGroup
variable [AddCommGroup H₀] [∀ i, AddCommGroup (H i)]
@[simp] theorem primal_zero : primal (0 : EnlargedSpace γ H₀ H) = 0 := rfl
@[simp] theorem primal_add (p q : EnlargedSpace γ H₀ H) :
    primal (p + q) = primal p + primal q := rfl
@[simp] theorem primal_sub (p q : EnlargedSpace γ H₀ H) :
    primal (p - q) = primal p - primal q := rfl
@[simp] theorem primal_neg (p : EnlargedSpace γ H₀ H) : primal (-p) = -primal p := rfl
@[simp] theorem dual_zero (i : ι) : dual (0 : EnlargedSpace γ H₀ H) i = 0 := rfl
@[simp] theorem dual_add (p q : EnlargedSpace γ H₀ H) (i : ι) :
    dual (p + q) i = dual p i + dual q i := rfl
@[simp] theorem dual_sub (p q : EnlargedSpace γ H₀ H) (i : ι) :
    dual (p - q) i = dual p i - dual q i := rfl
@[simp] theorem dual_neg (p : EnlargedSpace γ H₀ H) (i : ι) : dual (-p) i = -dual p i := rfl
end AddGroup
end EnlargedCoordinates

section DualLast
variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  {ι : Type*} [Fintype ι] {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℝ (H i)] [∀ i, CompleteSpace (H i)] (G : ∀ i, H₀ →L[ℝ] H i)
/-- Dependent $n$-th dual variable $w_n = -\sum_i G_i^* w_i \in \mathcal{H}_0$. -/
noncomputable def dualLast (w : ∀ i, H i) : H₀ := -∑ i, (G i).adjoint (w i)
theorem dualLast_def (w : ∀ i, H i) : dualLast G w = -∑ i, (G i).adjoint (w i) := rfl
@[simp] theorem dualLast_zero : dualLast G (0 : ∀ i, H i) = 0 := by simp [dualLast_def]
@[simp] theorem dualLast_add (w w' : ∀ i, H i) :
    dualLast G (w + w') = dualLast G w + dualLast G w' := by
  simp only [dualLast_def, Pi.add_apply, map_add, Finset.sum_add_distrib]; abel
@[simp] theorem dualLast_sub (w w' : ∀ i, H i) :
    dualLast G (w - w') = dualLast G w - dualLast G w' := by
  simp only [dualLast_def, Pi.sub_apply, map_sub, Finset.sum_sub_distrib]; abel
@[simp] theorem dualLast_neg (w : ∀ i, H i) : dualLast G (-w) = -dualLast G w := by
  simp [dualLast_def]
@[simp] theorem dualLast_smul (c : ℝ) (w : ∀ i, H i) : dualLast G (c • w) = c • dualLast G w := by
  simp only [dualLast_def, Pi.smul_apply, map_smul, ← Finset.smul_sum, smul_neg]
/-- Cancellation identity $\bigl(\sum_i G_i^* w_i\bigr) + w_n = 0$ for `dualLast`. -/
@[simp] theorem sum_adjoint_add_dualLast (w : ∀ i, H i) :
    (∑ i, (G i).adjoint (w i)) + dualLast G w = 0 := add_neg_cancel _
end DualLast

section EnlargedHilbertGeometry
variable {γ : ℝ} [Fact (0 < γ)] {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
  {ι : Type*} {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]

section FintypeInner
variable [Fintype ι]
/-- Weighted inner product formula on `EnlargedSpace γ H₀ H`. -/
theorem enlarged_inner (p p' : EnlargedSpace γ H₀ H) :
    ⟪p, p'⟫_ℝ = γ * ⟪primal p, primal p'⟫_ℝ + ∑ i, ⟪dual p i, dual p' i⟫_ℝ := by
  rw [WithLp.prod_inner_apply, withScaledInner_inner, PiLp.inner_apply]; rfl
/-- Weighted squared norm $\|p\|_\gamma^2 = \gamma \|z\|^2 + \sum_i \|w_i\|^2$. -/
theorem enlarged_norm_sq (p : EnlargedSpace γ H₀ H) :
    ‖p‖ ^ 2 = γ * ‖primal p‖ ^ 2 + ∑ i, ‖dual p i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, enlarged_inner, real_inner_self_eq_norm_sq]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ real_inner_self_eq_norm_sq (dual p i)
/-- Induced norm formula $\|p\|_\gamma = \sqrt{\langle p, p \rangle_\gamma}$. -/
theorem enlarged_norm (p : EnlargedSpace γ H₀ H) : ‖p‖ = Real.sqrt ⟪p, p⟫_ℝ := by
  rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg p)]

private noncomputable def inrEnlargedCLM [DecidableEq ι] (i : ι) : H i →L[ℝ] EnlargedSpace γ H₀ H :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (WithScaledInner γ H₀)
    (PiLp 2 H)).symm.toContinuousLinearMap.comp ((ContinuousLinearMap.inr ℝ _ _).comp
      ((PiLp.continuousLinearEquiv 2 ℝ H).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.single ℝ H i)))
private noncomputable def inlEnlargedFintypeCLM : H₀ →L[ℝ] EnlargedSpace γ H₀ H :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (WithScaledInner γ H₀)
    (PiLp 2 H)).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.inl ℝ _ _).comp (scaledCLE γ H₀).toContinuousLinearMap)
private lemma enlarged_eq_inl_add_sum [DecidableEq ι] (q : EnlargedSpace γ H₀ H) :
    q = inlEnlargedFintypeCLM (primal q) + ∑ i, inrEnlargedCLM i (dual q i) := by
  ext j
  · simp [inlEnlargedFintypeCLM, inrEnlargedCLM, primal_def, WithLp.ofLp_sum, Prod.fst_sum]
  · simp [inlEnlargedFintypeCLM, inrEnlargedCLM, dual_def, WithLp.ofLp_sum, Prod.snd_sum]
end FintypeInner

section FiniteConvergence
variable [Finite ι]
private noncomputable def primalCLM : EnlargedSpace γ H₀ H →L[ℝ] H₀ :=
  have := Fintype.ofFinite ι
  (scaledCLE γ H₀).symm.toContinuousLinearMap.comp ((ContinuousLinearMap.fst ℝ _ _).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (WithScaledInner γ H₀) (PiLp 2 H)).toContinuousLinearMap)
private noncomputable def dualCLM (i : ι) : EnlargedSpace γ H₀ H →L[ℝ] H i :=
  have := Fintype.ofFinite ι
  (ContinuousLinearMap.proj (R := ℝ) (φ := H) i).comp
    ((PiLp.continuousLinearEquiv 2 ℝ H).toContinuousLinearMap.comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (WithLp.prodContinuousLinearEquiv 2 ℝ
        (WithScaledInner γ H₀) (PiLp 2 H)).toContinuousLinearMap))
/-- Strong convergence in `EnlargedSpace γ H₀ H` iff strong convergence of `primal` and `dual`. -/
theorem tendsto_enlarged_iff {α : Type*} {l : Filter α}
    {p : α → EnlargedSpace γ H₀ H} {pStar : EnlargedSpace γ H₀ H} :
    Tendsto p l (𝓝 pStar) ↔ Tendsto (fun k ↦ primal (p k)) l (𝓝 (primal pStar)) ∧
      ∀ i, Tendsto (fun k ↦ dual (p k) i) l (𝓝 (dual pStar i)) := by
  have := Fintype.ofFinite ι; constructor
  · exact fun hp ↦ ⟨((primalCLM (γ := γ) (H₀ := H₀) (H := H)).continuous.tendsto pStar).comp hp,
      fun i ↦ ((dualCLM (γ := γ) (H₀ := H₀) (H := H) i).continuous.tendsto pStar).comp hp⟩
  · rintro ⟨hz, hw⟩; classical
    rw [enlarged_eq_inl_add_sum pStar]
    exact ((((inlEnlargedFintypeCLM (γ := γ) (H₀ := H₀) (H := H)).continuous.tendsto _).comp hz).add
      (tendsto_finsetSum Finset.univ fun i _ ↦ ((inrEnlargedCLM (γ := γ) (H₀ := H₀) (H := H)
        i).continuous.tendsto _).comp (hw i))).congr fun k ↦ (enlarged_eq_inl_add_sum (p k)).symm
/-- Weak convergence in `WeakSpace ℝ (EnlargedSpace γ H₀ H)` iff coordinatewise weak convergence. -/
theorem tendsto_toWeakSpace_enlarged_iff {α : Type*} {l : Filter α}
    {p : α → EnlargedSpace γ H₀ H} {pStar : EnlargedSpace γ H₀ H} :
    Tendsto (fun k ↦ toWeakSpace ℝ (EnlargedSpace γ H₀ H) (p k)) l
        (𝓝 (toWeakSpace ℝ (EnlargedSpace γ H₀ H) pStar)) ↔
      Tendsto (fun k ↦ toWeakSpace ℝ H₀ (primal (p k))) l (𝓝 (toWeakSpace ℝ H₀ (primal pStar))) ∧
        ∀ i, Tendsto (fun k ↦ toWeakSpace ℝ (H i) (dual (p k) i)) l
          (𝓝 (toWeakSpace ℝ (H i) (dual pStar i))) := by
  have := Fintype.ofFinite ι; constructor
  · intro hp; rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hp
    exact ⟨TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun f ↦
        hp (f.comp (primalCLM (γ := γ) (H₀ := H₀) (H := H))),
      fun i ↦ TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun g ↦
        hp (g.comp (dualCLM (γ := γ) (H₀ := H₀) (H := H) i))⟩
  · rintro ⟨hz, hw⟩; classical
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]; intro f
    have hdecomp : ∀ q : EnlargedSpace γ H₀ H, f q = (f.comp inlEnlargedFintypeCLM) (primal q) +
        ∑ i, (f.comp (inrEnlargedCLM i)) (dual q i) := fun q ↦ by
      conv_lhs => rw [enlarged_eq_inl_add_sum q]
      simp [map_add, map_sum]
    simp_rw [hdecomp]
    exact ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hz)
      (f.comp inlEnlargedFintypeCLM)).add (tendsto_finsetSum Finset.univ fun i _ ↦
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (hw i))
          (f.comp (inrEnlargedCLM i)))
end FiniteConvergence
end EnlargedHilbertGeometry

/-! ### 2. Preliminary Operator-Enlargement, Projection, and Subspace-Limit Results -/

section EnlargementPrelims
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- Monotonicity of the $\varepsilon$-enlargement $T^{[\varepsilon]}(x)$ in $\varepsilon$
(Proposition 2.1(a)). -/
theorem enlargement_mono {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {T : H → Set H} {x : H} :
    enlargement ε₁ T x ⊆ enlargement ε₂ T x :=
  MonotoneOperator.enlargement_mono hε
/-- Pointwise sum of enlargements: $T^{[\varepsilon_1]}(x) + S^{[\varepsilon_2]}(x) \subseteq
(T + S)^{[\varepsilon_1 + \varepsilon_2]}(x)$ (Proposition 2.1(b)). -/
theorem opAdd_enlargement_subset {ε₁ ε₂ : ℝ} (T S : H → Set H) (x : H) :
    opAdd (enlargement ε₁ T) (enlargement ε₂ S) x ⊆ enlargement (ε₁ + ε₂) (opAdd T S) x :=
  MonotoneOperator.opAdd_enlargement_subset T S x
/-- Characterization of monotonicity via $0$-enlargements: $T$ is monotone iff
$\mathrm{gra}(T) \subseteq \mathrm{gra}(T^{[0]})$ (Proposition 2.1(c)). -/
theorem isSetMonotone_iff_graph_subset_enlargement_zero {T : H → Set H} :
    IsSetMonotone T ↔ graph T ⊆ graph (enlargement 0 T) :=
  MonotoneOperator.isSetMonotone_iff_graph_subset_enlargement_zero
/-- Characterization of maximal monotonicity via $0$-enlargements: $T$ is maximally monotone iff
$T = T^{[0]}$ (Proposition 2.1(d)). -/
theorem isMaximalMonotone_iff_enlargement_zero_eq {T : H → Set H} :
    IsMaximalMonotone T ↔ T = enlargement 0 T :=
  MonotoneOperator.isMaximalMonotone_iff_enlargement_zero_eq
/-- Sequential weak-strong closure of $\varepsilon$-enlargements
(Proposition 2.1(e)). -/
theorem mem_enlargement_of_tendsto_toWeakSpace_of_tendsto {T : H → Set H}
    {y v : ℕ → H} {ε : ℕ → ℝ} {y₀ v₀ : H} {ε₀ : ℝ}
    (hmem : ∀ k, v k ∈ enlargement (ε k) T (y k))
    (hy : Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H y₀)))
    (hv : Tendsto v atTop (𝓝 v₀)) (hε : Tendsto ε atTop (𝓝 ε₀)) :
    v₀ ∈ enlargement ε₀ T y₀ :=
  MonotoneOperator.mem_enlargement_of_tendsto_toWeakSpace_of_tendsto hmem hy hv hε
/-- Cocoercive enlargement transport: if $F$ is $L^{-1}$-cocoercive on $D$, then for all
$z \in D$ and $z' \in H$, $F(z) \in (F|_D)^{[L \|z' - z\|^2 / 4]}(z')$ (Lemma 2.2). -/
theorem mem_enlargement_ofFunOn_of_isCocoerciveOn {D : Set H} {L : ℝ} {F : H → H}
    (hL : 0 < L) (hF : IsCocoerciveOn D L⁻¹ F) {z : H} (hz : z ∈ D) (z' : H) :
    F z ∈ enlargement (L * ‖z' - z‖ ^ 2 / 4) (ofFunOn D F) z' :=
  MonotoneOperator.mem_enlargement_ofFunOn_of_isCocoerciveOn hL hF hz z'
/-- Binary product of enlargements: $A^{[\varepsilon^a]}(x) \times B^{[\varepsilon^b]}(y)
\subseteq (A \times B)^{[\varepsilon^a + \varepsilon^b]}(x, y)$ (Lemma 2.3). -/
theorem prodPairOp_enlargement_subset {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {ε₁ ε₂ : ℝ} (A : H₁ → Set H₁) (B : H₂ → Set H₂) (z : WithLp 2 (H₁ × H₂)) :
    prodPairOp (enlargement ε₁ A) (enlargement ε₂ B) z ⊆
      enlargement (ε₁ + ε₂) (prodPairOp A B) z :=
  MonotoneOperator.prodPairOp_enlargement_subset A B z
end EnlargementPrelims

section BasicResults
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
/-- Variational inequality for orthogonal projection onto nonempty closed convex $C \subseteq H$. -/
theorem nearestPointProj_inner_le_zero {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (x : H) {z : H} (hz : z ∈ C) :
    ⟪x - Metric.nearestPointProj C x, z - Metric.nearestPointProj C x⟫_ℝ ≤ 0 := by
  have hunp : x ∈ Metric.unpSet C := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hC_ne hC_closed hC_conv]; trivial
  obtain ⟨p, hp, -⟩ := Metric.hasUniqueNearestPoint_iff.mp (Metric.mem_unpSet_iff.mp hunp)
  exact ((Metric.mem_metricProjSet_iff_inner_le_zero hC_conv).mp
    (Metric.nearestPointProj_mem_metricProjSet ⟨p, hp⟩)).2 z hz
/-- Firm nonexpansiveness inequality for orthogonal projection onto nonempty closed convex $C$. -/
theorem nearestPointProj_norm_sub_sq_le {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (x y : H) :
    ‖Metric.nearestPointProj C x - Metric.nearestPointProj C y‖ ^ 2 ≤ ‖x - y‖ ^ 2 -
        ‖(x - Metric.nearestPointProj C x) - (y - Metric.nearestPointProj C y)‖ ^ 2 := by
  set px : H := Metric.nearestPointProj C x; set py : H := Metric.nearestPointProj C y
  have hunp : ∀ w : H, w ∈ Metric.unpSet C := fun w ↦ by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hC_ne hC_closed hC_conv]; trivial
  have h1 := nearestPointProj_inner_le_zero hC_ne hC_closed hC_conv x
    (Metric.nearestPointProj_mem_of_mem_unpSet (hunp y))
  have h2 := nearestPointProj_inner_le_zero hC_ne hC_closed hC_conv y
    (Metric.nearestPointProj_mem_of_mem_unpSet (hunp x))
  have hcross : 0 ≤ ⟪(x - px) - (y - py), px - py⟫_ℝ := by
    have h1' : ⟪x - px, px - py⟫_ℝ = -⟪x - px, py - px⟫_ℝ := by
      rw [show px - py = -(py - px) by abel, inner_neg_right]
    rw [inner_sub_left]; linarith
  have hexp : ‖x - y‖ ^ 2 =
      ‖(x - px) - (y - py)‖ ^ 2 + 2 * ⟪(x - px) - (y - py), px - py⟫_ℝ + ‖px - py‖ ^ 2 := by
    rw [show x - y = ((x - px) - (y - py)) + (px - py) by abel, norm_add_sq_real]
  linarith
end BasicResults

section NormSum
variable {H : Type*} [NormedAddCommGroup H]
/-- Finite-sum squared-norm bound `‖∑ i, x i‖ ^ 2 ≤ n * ∑ i, ‖x i‖ ^ 2`. -/
theorem norm_fin_sum_sq_le {n : ℕ} (x : Fin n → H) :
    ‖∑ i : Fin n, x i‖ ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, ‖x i‖ ^ 2 := by
  have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ x) 2
  have hdiff : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (‖x i‖ - ‖x j‖) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : (∑ i : Fin n, ∑ j : Fin n, (‖x i‖ - ‖x j‖) ^ 2) =
      2 * ((n : ℝ) * ∑ i : Fin n, ‖x i‖ ^ 2 - (∑ i : Fin n, ‖x i‖) ^ 2) := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have hmul : (∑ i : Fin n, 2 * ‖x i‖ * ∑ j : Fin n, ‖x j‖) = 2 * (∑ i : Fin n, ‖x i‖) ^ 2 := by
      rw [sq, Finset.sum_mul]; simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [hmul]; ring
  linarith
/-- Split $(n - 1) + 1$ form of the finite-sum squared-norm inequality for $n \ge 1$. -/
theorem norm_sum_add_last_sq_le {n : ℕ} (hn : 1 ≤ n) (x : Fin (n - 1) → H) (xₙ : H) :
    ‖(∑ i : Fin (n - 1), x i) + xₙ‖ ^ 2 ≤
      (n : ℝ) * ((∑ i : Fin (n - 1), ‖x i‖ ^ 2) + ‖xₙ‖ ^ 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hbd := norm_fin_sum_sq_le (Fin.snoc x xₙ)
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hbd; simpa using hbd
end NormSum

section AppendixB
section SubspaceWeakClosed
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
/-- Subspace weak-graph closedness for $\varepsilon$-enlargements on a real Hilbert space. -/
theorem subspace_enlargement_weak_graph_closed {T : H → Set H} (hT : IsMaximalMonotone T)
    {V : Submodule ℝ H} (hV : IsClosed (V : Set H)) {x u : ℕ → H} {ε : ℕ → ℝ} {xBar uBar : H}
    (hmem : ∀ k, (x k, u k) ∈ graph (enlargement (ε k) T))
    (hxu : Tendsto (fun k ↦ toWeakSpace ℝ (WithLp 2 (H × H)) (WithLp.toLp 2 (x k, u k))) atTop
      (𝓝 (toWeakSpace ℝ (WithLp 2 (H × H)) (WithLp.toLp 2 (xBar, uBar)))))
    (hε : Tendsto ε atTop (𝓝 0))
    (hx_orth : Tendsto (fun k ↦ Metric.nearestPointProj (Vᗮ : Set H) (x k)) atTop (𝓝 0))
    (hu_proj : Tendsto (fun k ↦ Metric.nearestPointProj (V : Set H) (u k)) atTop (𝓝 0)) :
    (xBar, uBar) ∈ graph T ∩ ((V : Set H) ×ˢ (Vᗮ : Set H)) ∧
      Tendsto (fun k ↦ ⟪x k, u k⟫_ℝ) atTop (𝓝 ⟪xBar, uBar⟫_ℝ) ∧ ⟪xBar, uBar⟫_ℝ = 0 := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hxu
  have hx := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun f ↦ hxu (f.comp
    ((ContinuousLinearMap.fst ℝ H H).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ H H).toContinuousLinearMap))
  have hu := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun f ↦ hxu (f.comp
    ((ContinuousLinearMap.snd ℝ H H).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ H H).toContinuousLinearMap))
  obtain ⟨hmem_bar, hxV, huV, hlim, hzero⟩ :=
    hT.mem_and_tendsto_inner_of_isClosed_subspace hV hmem hx hu hε hx_orth hu_proj
  exact ⟨⟨hmem_bar, hxV, huV⟩, hzero.symm ▸ hlim, hzero⟩
end SubspaceWeakClosed
/-- Primal-dual composition graph limit lemma (Lemma B.2). -/
theorem mem_graph_of_tendsto_comp_adjoint {H G : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {A : H → Set H} {B : G → Set G} (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    (L : H →L[ℝ] G) {r a : ℕ → H} {s b : ℕ → G} {εa εb : ℕ → ℝ} {rBar : H} {bBar : G}
    (ha : ∀ k, a k ∈ enlargement (εa k) A (r k))
    (hb : ∀ k, b k ∈ enlargement (εb k) B (s k))
    (hr : Tendsto (fun k ↦ toWeakSpace ℝ H (r k)) atTop (𝓝 (toWeakSpace ℝ H rBar)))
    (hb_weak : Tendsto (fun k ↦ toWeakSpace ℝ G (b k)) atTop (𝓝 (toWeakSpace ℝ G bBar)))
    (hεa : Tendsto εa atTop (𝓝 0)) (hεb : Tendsto εb atTop (𝓝 0))
    (hprimal : Tendsto (fun k ↦ L (r k) - s k) atTop (𝓝 0))
    (hdual : Tendsto (fun k ↦ a k + L.adjoint (b k)) atTop (𝓝 0)) :
    -L.adjoint bBar ∈ A rBar ∧ bBar ∈ B (L rBar) :=
  MonotoneOperator.mem_graph_of_tendsto_comp_adjoint hA hB L ha hb hr hb_weak hεa hεb hprimal hdual
/-- Multi-operator finite-sum adjoint graph limit corollary (Corollary B.3). -/
theorem mem_graph_family_of_tendsto_sum_adjoint {ι : Type*} [Fintype ι]
    {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    [∀ i, CompleteSpace (H i)]
    {T₀ : H₀ → Set H₀} (hT₀ : IsMaximalMonotone T₀)
    {T : ∀ i, H i → Set (H i)} (hT : ∀ i, IsMaximalMonotone (T i))
    (G : ∀ i, H₀ →L[ℝ] H i)
    {x₀ y₀ : ℕ → H₀} {ε₀ : ℕ → ℝ} {zBar : H₀}
    {x y : ℕ → ∀ i, H i} {ε : ℕ → ι → ℝ} {wBar : ∀ i, H i}
    (hmem₀ : ∀ k, y₀ k ∈ enlargement (ε₀ k) T₀ (x₀ k))
    (hmem : ∀ k i, y k i ∈ enlargement (ε k i) (T i) (x k i))
    (hx₀ : Tendsto (fun k ↦ toWeakSpace ℝ H₀ (x₀ k)) atTop (𝓝 (toWeakSpace ℝ H₀ zBar)))
    (hy : ∀ i, Tendsto (fun k ↦ toWeakSpace ℝ (H i) (y k i)) atTop
      (𝓝 (toWeakSpace ℝ (H i) (wBar i))))
    (hε₀ : Tendsto ε₀ atTop (𝓝 0))
    (hε : ∀ i, Tendsto (fun k ↦ ε k i) atTop (𝓝 0))
    (hprimal : ∀ i, Tendsto (fun k ↦ G i (x₀ k) - x k i) atTop (𝓝 0))
    (hdual : Tendsto (fun k ↦ y₀ k + ∑ i, (G i).adjoint (y k i)) atTop (𝓝 0)) :
    (∀ i, wBar i ∈ T i (G i zBar)) ∧ -(∑ i, (G i).adjoint (wBar i)) ∈ T₀ zBar :=
  MonotoneOperator.mem_graph_family_of_tendsto_sum_adjoint
    hT₀ hT G hmem₀ hmem hx₀ hy hε₀ hε hprimal hdual
end AppendixB

/-! ### 3. Composite Inclusion Problem, Extended-Solution Set $\mathcal{S}_e$, and Separators -/

section ProblemAndSeparators
variable {n : ℕ} {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  {H : Fin (n - 1) → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
  [∀ i, CompleteSpace (H i)]
/-- Multi-term composite inclusion operator $z \mapsto \sum_i G_i^* T_i(G_i z) + T_n(z)$. -/
noncomputable def compositeInclusionOp (G : ∀ i, H₀ →L[ℝ] H i) (T : ∀ i, H i → Set (H i))
    (Tₙ : H₀ → Set H₀) : H₀ → Set H₀ :=
  opAdd (opSum Finset.univ (fun i z ↦ (G i).adjoint '' T i (G i z))) Tₙ
theorem compositeInclusionOp_def (G : ∀ i, H₀ →L[ℝ] H i) (T : ∀ i, H i → Set (H i))
    (Tₙ : H₀ → Set H₀) : compositeInclusionOp G T Tₙ =
      opAdd (opSum Finset.univ (fun i z ↦ (G i).adjoint '' T i (G i z))) Tₙ := rfl
/-- Primal solution set $\mathcal{S} = \mathrm{zer}\bigl(\sum_i G_i^* T_i G_i + T_n\bigr)$. -/
noncomputable def compositeSolSet (G : ∀ i, H₀ →L[ℝ] H i) (T : ∀ i, H i → Set (H i))
    (Tₙ : H₀ → Set H₀) : Set H₀ := zeroSet (compositeInclusionOp G T Tₙ)
theorem compositeSolSet_def (G : ∀ i, H₀ →L[ℝ] H i) (T : ∀ i, H i → Set (H i))
    (Tₙ : H₀ → Set H₀) : compositeSolSet G T Tₙ = zeroSet (compositeInclusionOp G T Tₙ) := rfl
/-- Primal-dual certificate characterization of `compositeSolSet`. -/
theorem mem_compositeSolSet_iff {G : ∀ i, H₀ →L[ℝ] H i} {T : ∀ i, H i → Set (H i)}
    {Tₙ : H₀ → Set H₀} {z : H₀} : z ∈ compositeSolSet G T Tₙ ↔
      ∃ w : ∀ i, H i, (∀ i, w i ∈ T i (G i z)) ∧ dualLast G w ∈ Tₙ z := by
  rw [compositeSolSet_def, mem_zeroSet_iff, compositeInclusionOp_def, mem_opAdd_iff]; constructor
  · rintro ⟨u, hu, v, hv, huv⟩; rw [mem_opSum_iff] at hu; obtain ⟨uVec, huVec, rfl⟩ := hu
    choose w hw_mem hw_eq using fun i ↦ show ∃ w_i ∈ T i (G i z), (G i).adjoint w_i = uVec i by
      simpa using huVec i (Finset.mem_univ i)
    have hv_eq : v = dualLast G w := by
      rw [dualLast_def, show ∑ i, (G i).adjoint (w i) = ∑ i, uVec i from
        Finset.sum_congr rfl fun i _ ↦ hw_eq i]
      exact eq_neg_of_add_eq_zero_right huv
    exact ⟨w, hw_mem, hv_eq ▸ hv⟩
  · rintro ⟨w, hw, hwn⟩
    refine ⟨∑ i, (G i).adjoint (w i), ?_, dualLast G w, hwn, sum_adjoint_add_dualLast G w⟩
    rw [mem_opSum_iff]; exact ⟨fun i ↦ (G i).adjoint (w i), fun i _ ↦ ⟨w i, hw i, rfl⟩, rfl⟩
/-- Extended-solution (Kuhn–Tucker) set $\mathcal{S}_e \subseteq \boldsymbol{\mathcal{H}}_\gamma$.
-/
def extendedSolSet (γ : ℝ) (G : ∀ i, H₀ →L[ℝ] H i) (T : ∀ i, H i → Set (H i))
    (Tₙ : H₀ → Set H₀) : Set (EnlargedSpace γ H₀ H) :=
  {p | (∀ i, dual p i ∈ T i (G i (primal p))) ∧ dualLast G (dual p) ∈ Tₙ (primal p)}
theorem extendedSolSet_def (γ : ℝ) (G : ∀ i, H₀ →L[ℝ] H i) (T : ∀ i, H i → Set (H i))
    (Tₙ : H₀ → Set H₀) : extendedSolSet γ G T Tₙ =
      {p | (∀ i, dual p i ∈ T i (G i (primal p))) ∧ dualLast G (dual p) ∈ Tₙ (primal p)} := rfl
@[simp, grind =] theorem mem_extendedSolSet_iff {γ : ℝ} {G : ∀ i, H₀ →L[ℝ] H i}
    {T : ∀ i, H i → Set (H i)} {Tₙ : H₀ → Set H₀} {p : EnlargedSpace γ H₀ H} :
    p ∈ extendedSolSet γ G T Tₙ ↔
      (∀ i, dual p i ∈ T i (G i (primal p))) ∧ dualLast G (dual p) ∈ Tₙ (primal p) := Iff.rfl
/-- Every $p \in \mathcal{S}_e$ projects via `primal` into `compositeSolSet G T Tₙ`. -/
theorem primal_mem_compositeSolSet_of_mem_extendedSolSet {γ : ℝ} {G : ∀ i, H₀ →L[ℝ] H i}
    {T : ∀ i, H i → Set (H i)} {Tₙ : H₀ → Set H₀} {p : EnlargedSpace γ H₀ H}
    (hp : p ∈ extendedSolSet γ G T Tₙ) : primal p ∈ compositeSolSet G T Tₙ :=
  mem_compositeSolSet_iff.mpr ⟨dual p, hp.1, hp.2⟩
/-- `z ∈ compositeSolSet G T Tₙ` iff `mkEnlarged z w ∈ extendedSolSet γ G T Tₙ` for some `w`. -/
theorem mem_compositeSolSet_iff_exists_mem_extendedSolSet (γ : ℝ) {G : ∀ i, H₀ →L[ℝ] H i}
    {T : ∀ i, H i → Set (H i)} {Tₙ : H₀ → Set H₀} {z : H₀} :
    z ∈ compositeSolSet G T Tₙ ↔ ∃ w : ∀ i, H i, mkEnlarged z w ∈ extendedSolSet γ G T Tₙ :=
  mem_compositeSolSet_iff
/-- `extendedSolSet γ G T Tₙ` is nonempty iff `compositeSolSet G T Tₙ` is nonempty. -/
theorem extendedSolSet_nonempty_iff (γ : ℝ) (G : ∀ i, H₀ →L[ℝ] H i)
    (T : ∀ i, H i → Set (H i)) (Tₙ : H₀ → Set H₀) :
    (extendedSolSet γ G T Tₙ).Nonempty ↔ (compositeSolSet G T Tₙ).Nonempty :=
  ⟨fun ⟨p, hp⟩ ↦ ⟨primal p, primal_mem_compositeSolSet_of_mem_extendedSolSet hp⟩,
    fun ⟨z, hz⟩ ↦ let ⟨w, hw⟩ := (mem_compositeSolSet_iff_exists_mem_extendedSolSet γ).mp hz
      ⟨mkEnlarged z w, hw⟩⟩
/-- Affine cutting-plane functional $\varphi(p)$ on `EnlargedSpace γ H₀ H`. -/
noncomputable def affineSeparator {γ : ℝ} (G : ∀ i : Fin (n - 1), H₀ →L[ℝ] H i)
    (x y : ∀ i, H i) (xₙ yₙ : H₀) (ε : Fin (n - 1) → ℝ) (εₙ : ℝ) (p : EnlargedSpace γ H₀ H) : ℝ :=
  (∑ i, (⟪G i (primal p) - x i, y i - dual p i⟫_ℝ - ε i)) +
    (⟪primal p - xₙ, yₙ - dualLast G (dual p)⟫_ℝ - εₙ)
theorem affineSeparator_def {γ : ℝ} (G : ∀ i : Fin (n - 1), H₀ →L[ℝ] H i) (x y : ∀ i, H i)
    (xₙ yₙ : H₀) (ε : Fin (n - 1) → ℝ) (εₙ : ℝ) (p : EnlargedSpace γ H₀ H) :
    affineSeparator G x y xₙ yₙ ε εₙ p = (∑ i, (⟪G i (primal p) - x i, y i - dual p i⟫_ℝ - ε i)) +
      (⟪primal p - xₙ, yₙ - dualLast G (dual p)⟫_ℝ - εₙ) := rfl
/-- Riesz gradient $\nabla \varphi$ of `affineSeparator` on `EnlargedSpace γ H₀ H`. -/
noncomputable def affineSeparatorGrad (γ : ℝ) (G : ∀ i : Fin (n - 1), H₀ →L[ℝ] H i)
    (x y : ∀ i, H i) (xₙ yₙ : H₀) : EnlargedSpace γ H₀ H :=
  mkEnlarged (γ⁻¹ • ((∑ i, (G i).adjoint (y i)) + yₙ)) (fun i ↦ x i - G i xₙ)
theorem affineSeparatorGrad_def (γ : ℝ) (G : ∀ i : Fin (n - 1), H₀ →L[ℝ] H i)
    (x y : ∀ i, H i) (xₙ yₙ : H₀) : affineSeparatorGrad γ G x y xₙ yₙ =
      mkEnlarged (γ⁻¹ • ((∑ i, (G i).adjoint (y i)) + yₙ)) (fun i ↦ x i - G i xₙ) := rfl
@[simp] theorem primal_affineSeparatorGrad (γ : ℝ) (G : ∀ i : Fin (n - 1), H₀ →L[ℝ] H i)
    (x y : ∀ i, H i) (xₙ yₙ : H₀) :
    primal (affineSeparatorGrad γ G x y xₙ yₙ) = γ⁻¹ • ((∑ i, (G i).adjoint (y i)) + yₙ) := rfl
@[simp] theorem dual_affineSeparatorGrad (γ : ℝ) (G : ∀ i : Fin (n - 1), H₀ →L[ℝ] H i)
    (x y : ∀ i, H i) (xₙ yₙ : H₀) (i : Fin (n - 1)) :
    dual (affineSeparatorGrad γ G x y xₙ yₙ) i = x i - G i xₙ := rfl
/-- Explicit affine expansion of `affineSeparator` after cancellation of bilinear cross-terms. -/
theorem affineSeparator_eq_affine {γ : ℝ} (G : ∀ i : Fin (n - 1), H₀ →L[ℝ] H i)
    (x y : ∀ i, H i) (xₙ yₙ : H₀) (ε : Fin (n - 1) → ℝ) (εₙ : ℝ) (p : EnlargedSpace γ H₀ H) :
    affineSeparator G x y xₙ yₙ ε εₙ p =
      ⟪primal p, (∑ i, (G i).adjoint (y i)) + yₙ⟫_ℝ + (∑ i, ⟪x i - G i xₙ, dual p i⟫_ℝ) -
        ((∑ i, ⟪x i, y i⟫_ℝ) + ⟪xₙ, yₙ⟫_ℝ) - ((∑ i, ε i) + εₙ) := by
  rw [affineSeparator_def, Finset.sum_sub_distrib, dualLast_def, sub_neg_eq_add]
  have hsum : ∑ i, ⟪G i (primal p) - x i, y i - dual p i⟫_ℝ =
      (∑ i, ⟪primal p, (G i).adjoint (y i)⟫_ℝ) - (∑ i, ⟪primal p, (G i).adjoint (dual p i)⟫_ℝ) +
        (∑ i, ⟪x i, dual p i⟫_ℝ) - (∑ i, ⟪x i, y i⟫_ℝ) := by
    have hpt : ∀ i, ⟪G i (primal p) - x i, y i - dual p i⟫_ℝ =
        ⟪primal p, (G i).adjoint (y i)⟫_ℝ - ⟪primal p, (G i).adjoint (dual p i)⟫_ℝ +
          ⟪x i, dual p i⟫_ℝ - ⟪x i, y i⟫_ℝ := fun i ↦ by
      rw [inner_sub_left, inner_sub_right, inner_sub_right,
        ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hlast : ⟪primal p - xₙ, yₙ + ∑ i, (G i).adjoint (dual p i)⟫_ℝ =
      ⟪primal p, yₙ⟫_ℝ + (∑ i, ⟪primal p, (G i).adjoint (dual p i)⟫_ℝ) -
        ⟪xₙ, yₙ⟫_ℝ - (∑ i, ⟪G i xₙ, dual p i⟫_ℝ) := by
    rw [inner_sub_left, inner_add_right, inner_add_right, inner_sum, inner_sum,
      show ∑ i, ⟪xₙ, (G i).adjoint (dual p i)⟫_ℝ = ∑ i, ⟪G i xₙ, dual p i⟫_ℝ from
        Finset.sum_congr rfl fun i _ ↦ ContinuousLinearMap.adjoint_inner_right (G i) xₙ (dual p i)]
    ring
  rw [hsum, hlast, inner_add_right, inner_sum, show ∑ i, ⟪x i - G i xₙ, dual p i⟫_ℝ =
    (∑ i, ⟪x i, dual p i⟫_ℝ) - (∑ i, ⟪G i xₙ, dual p i⟫_ℝ) by
      simp_rw [inner_sub_left, Finset.sum_sub_distrib]]; ring
/-- Inner-product representation $\varphi(p) = \langle p, \nabla \varphi \rangle_\gamma - c$ for
$\gamma > 0$. -/
theorem affineSeparator_eq_inner_grad {γ : ℝ} [hγ : Fact (0 < γ)]
    (G : ∀ i : Fin (n - 1), H₀ →L[ℝ] H i) (x y : ∀ i, H i) (xₙ yₙ : H₀)
    (ε : Fin (n - 1) → ℝ) (εₙ : ℝ) (p : EnlargedSpace γ H₀ H) :
    affineSeparator G x y xₙ yₙ ε εₙ p = ⟪p, affineSeparatorGrad γ G x y xₙ yₙ⟫_ℝ -
        ((∑ i, ⟪x i, y i⟫_ℝ) + ⟪xₙ, yₙ⟫_ℝ + (∑ i, ε i) + εₙ) := by
  rw [affineSeparator_eq_affine, enlarged_inner, primal_affineSeparatorGrad, real_inner_smul_right,
    ← mul_assoc, mul_inv_cancel₀ hγ.out.ne', one_mul,
    show ∑ i, ⟪dual p i, dual (affineSeparatorGrad γ G x y xₙ yₙ) i⟫_ℝ =
      ∑ i, ⟪x i - G i xₙ, dual p i⟫_ℝ from
      Finset.sum_congr rfl fun i _ ↦ by rw [dual_affineSeparatorGrad, real_inner_comm]]; ring
/-- Affine functional realization of `affineSeparator` on `EnlargedSpace γ H₀ H` for $\gamma > 0$
(Lemma 3.1(a)). -/
noncomputable def affineSeparatorMap {γ : ℝ} [Fact (0 < γ)]
    (G : ∀ i : Fin (n - 1), H₀ →L[ℝ] H i) (x y : ∀ i, H i) (xₙ yₙ : H₀)
    (ε : Fin (n - 1) → ℝ) (εₙ : ℝ) : EnlargedSpace γ H₀ H →ᵃ[ℝ] ℝ where
  toFun := affineSeparator G x y xₙ yₙ ε εₙ
  linear := (InnerProductSpace.toDual ℝ (EnlargedSpace γ H₀ H)
    (affineSeparatorGrad γ G x y xₙ yₙ)).toLinearMap
  map_vadd' p v := by
    simp only [vadd_eq_add, ContinuousLinearMap.coe_coe,
      InnerProductSpace.toDual_apply_apply, affineSeparator_eq_inner_grad, inner_add_left,
      real_inner_comm]
    ring
@[simp] theorem affineSeparatorMap_apply {γ : ℝ} [Fact (0 < γ)]
    (G : ∀ i : Fin (n - 1), H₀ →L[ℝ] H i) (x y : ∀ i, H i) (xₙ yₙ : H₀)
    (ε : Fin (n - 1) → ℝ) (εₙ : ℝ) (p : EnlargedSpace γ H₀ H) :
    affineSeparatorMap G x y xₙ yₙ ε εₙ p = affineSeparator G x y xₙ yₙ ε εₙ p := rfl
/-- Separation bound $\varphi(p) \le 0$ on $\mathcal{S}_e$ for enlargement graph pairs. -/
theorem affineSeparator_nonpos_of_mem_extendedSolSet {γ : ℝ}
    (G : ∀ i : Fin (n - 1), H₀ →L[ℝ] H i) {T : ∀ i, H i → Set (H i)} {Tₙ : H₀ → Set H₀}
    {x y : ∀ i, H i} {xₙ yₙ : H₀} {ε : Fin (n - 1) → ℝ} {εₙ : ℝ}
    (hy : ∀ i, y i ∈ enlargement (ε i) (T i) (x i)) (hyₙ : yₙ ∈ enlargement εₙ Tₙ xₙ)
    {p : EnlargedSpace γ H₀ H} (hp : p ∈ extendedSolSet γ G T Tₙ) :
    affineSeparator G x y xₙ yₙ ε εₙ p ≤ 0 := by
  rw [affineSeparator_def]; refine add_nonpos (Finset.sum_nonpos fun i _ ↦ ?_) ?_
  · have h := hy i (hp.1 i)
    rw [show x i - G i (primal p) = -(G i (primal p) - x i) by abel, inner_neg_left] at h; linarith
  · have h := hyₙ hp.2
    rw [show xₙ - primal p = -(primal p - xₙ) by abel, inner_neg_left] at h; linarith
/-- Projective splitting cutting half-space $H_k = \{p \mid \varphi_k(p) \le 0\}$. -/
def psCutHalfspace {γ : ℝ} (G : ∀ i : Fin (n - 1), H₀ →L[ℝ] H i) (x y : ∀ i, H i) (xₙ yₙ : H₀)
    (ε : Fin (n - 1) → ℝ) (εₙ : ℝ) : Set (EnlargedSpace γ H₀ H) :=
  {p | affineSeparator G x y xₙ yₙ ε εₙ p ≤ 0}
theorem psCutHalfspace_def {γ : ℝ} (G : ∀ i : Fin (n - 1), H₀ →L[ℝ] H i) (x y : ∀ i, H i)
    (xₙ yₙ : H₀) (ε : Fin (n - 1) → ℝ) (εₙ : ℝ) :
    psCutHalfspace (γ := γ) G x y xₙ yₙ ε εₙ = {p | affineSeparator G x y xₙ yₙ ε εₙ p ≤ 0} := rfl
@[simp, grind =] theorem mem_psCutHalfspace_iff {γ : ℝ} {G : ∀ i : Fin (n - 1), H₀ →L[ℝ] H i}
    {x y : ∀ i, H i} {xₙ yₙ : H₀} {ε : Fin (n - 1) → ℝ} {εₙ : ℝ} {p : EnlargedSpace γ H₀ H} :
    p ∈ psCutHalfspace G x y xₙ yₙ ε εₙ ↔ affineSeparator G x y xₙ yₙ ε εₙ p ≤ 0 := Iff.rfl
/-- Identification of `psCutHalfspace` with `MonotoneOperator.affineSublevel` for $\gamma > 0$. -/
theorem psCutHalfspace_eq_affineSublevel {γ : ℝ} [Fact (0 < γ)]
    (G : ∀ i : Fin (n - 1), H₀ →L[ℝ] H i) (x y : ∀ i, H i) (xₙ yₙ : H₀)
    (ε : Fin (n - 1) → ℝ) (εₙ : ℝ) : psCutHalfspace (γ := γ) G x y xₙ yₙ ε εₙ =
      affineSublevel (affineSeparatorGrad γ G x y xₙ yₙ)
        (-((∑ i, ⟪x i, y i⟫_ℝ) + ⟪xₙ, yₙ⟫_ℝ + (∑ i, ε i) + εₙ)) := by
  ext p; rw [mem_psCutHalfspace_iff, mem_affineSublevel_iff, affineSeparator_eq_inner_grad,
    sub_eq_add_neg]
/-- Every cutting half-space `psCutHalfspace` is closed for $\gamma > 0$. -/
theorem isClosed_psCutHalfspace {γ : ℝ} [Fact (0 < γ)] (G : ∀ i : Fin (n - 1), H₀ →L[ℝ] H i)
    (x y : ∀ i, H i) (xₙ yₙ : H₀) (ε : Fin (n - 1) → ℝ) (εₙ : ℝ) :
    IsClosed (psCutHalfspace (γ := γ) G x y xₙ yₙ ε εₙ) :=
  psCutHalfspace_eq_affineSublevel (γ := γ) G x y xₙ yₙ ε εₙ ▸ isClosed_affineSublevel _ _
/-- Every cutting half-space `psCutHalfspace` is convex for $\gamma > 0$. -/
theorem convex_psCutHalfspace {γ : ℝ} [Fact (0 < γ)] (G : ∀ i : Fin (n - 1), H₀ →L[ℝ] H i)
    (x y : ∀ i, H i) (xₙ yₙ : H₀) (ε : Fin (n - 1) → ℝ) (εₙ : ℝ) :
    Convex ℝ (psCutHalfspace (γ := γ) G x y xₙ yₙ ε εₙ) :=
  psCutHalfspace_eq_affineSublevel (γ := γ) G x y xₙ yₙ ε εₙ ▸ convex_affineSublevel _ _
/-- Inclusion $\mathcal{S}_e \subseteq H_k$ for enlargement graph pairs. -/
theorem extendedSolSet_subset_psCutHalfspace {γ : ℝ} (G : ∀ i : Fin (n - 1), H₀ →L[ℝ] H i)
    {T : ∀ i, H i → Set (H i)} {Tₙ : H₀ → Set H₀} {x y : ∀ i, H i} {xₙ yₙ : H₀}
    {ε : Fin (n - 1) → ℝ} {εₙ : ℝ} (hy : ∀ i, y i ∈ enlargement (ε i) (T i) (x i))
    (hyₙ : yₙ ∈ enlargement εₙ Tₙ xₙ) :
    extendedSolSet γ G T Tₙ ⊆ psCutHalfspace G x y xₙ yₙ ε εₙ :=
  fun _ hp ↦ affineSeparator_nonpos_of_mem_extendedSolSet G hy hyₙ hp
/-- Intersection representation of `extendedSolSet` for maximally monotone $T_i, T_n$. -/
theorem extendedSolSet_eq_biInter (γ : ℝ) (G : ∀ i : Fin (n - 1), H₀ →L[ℝ] H i)
    {T : ∀ i, H i → Set (H i)} (hT : ∀ i, IsMaximalMonotone (T i))
    {Tₙ : H₀ → Set H₀} (hTₙ : IsMaximalMonotone Tₙ) : extendedSolSet γ G T Tₙ =
      ⋂ (x : ∀ i, H i) (y ∈ {y : ∀ i, H i | ∀ i, y i ∈ T i (x i)}) (xₙ : H₀) (yₙ ∈ Tₙ xₙ),
        {p | affineSeparator G x y xₙ yₙ 0 0 p ≤ 0} := by
  ext p; simp only [mem_iInter, mem_ofPred_eq]; constructor
  · intro hp x y hy xₙ yₙ hyₙ
    exact affineSeparator_nonpos_of_mem_extendedSolSet G
      (fun i ↦ subset_enlargement_of_isSetMonotone (hT i).isSetMonotone le_rfl (hy i))
      (subset_enlargement_of_isSetMonotone hTₙ.isSetMonotone le_rfl hyₙ) hp
  · intro hcut
    have hmem : WithLp.toLp 2 (dualLast G (dual p), WithLp.toLp 2 (dual p)) ∈
        prodPairOp Tₙ (depProdOp T)
          (WithLp.toLp 2 (primal p, WithLp.toLp 2 (fun i ↦ G i (primal p)))) := by
      refine (hTₙ.prodPairOp (.depProdOp hT)).mem_of_monotone fun q v hv ↦ ?_
      have hsep := hcut (fun i ↦ q.ofLp.2 i) (fun i ↦ v.ofLp.2 i) hv.2 q.ofLp.1 v.ofLp.1 hv.1
      rw [affineSeparator_def] at hsep; simp only [Pi.zero_apply, sub_zero] at hsep
      rw [WithLp.prod_inner_apply]
      simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, PiLp.inner_apply, PiLp.sub_apply]
      have h1 : ⟪primal p - q.ofLp.1, dualLast G (dual p) - v.ofLp.1⟫_ℝ =
          -⟪primal p - q.ofLp.1, v.ofLp.1 - dualLast G (dual p)⟫_ℝ := by
        rw [show dualLast G (dual p) - v.ofLp.1 = -(v.ofLp.1 - dualLast G (dual p)) by abel,
          inner_neg_right]
      have h2 : ∑ i, ⟪G i (primal p) - q.ofLp.2 i, dual p i - v.ofLp.2 i⟫_ℝ =
          -∑ i, ⟪G i (primal p) - q.ofLp.2 i, v.ofLp.2 i - dual p i⟫_ℝ := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
          rw [show dual p i - v.ofLp.2 i = -(v.ofLp.2 i - dual p i) by abel, inner_neg_right]
      linarith
    exact ⟨hmem.2, hmem.1⟩
/-- For $\gamma > 0$ and maximally monotone $T_i, T_n$, `extendedSolSet γ G T Tₙ` is closed. -/
theorem isClosed_extendedSolSet {γ : ℝ} [Fact (0 < γ)] (G : ∀ i : Fin (n - 1), H₀ →L[ℝ] H i)
    {T : ∀ i, H i → Set (H i)} (hT : ∀ i, IsMaximalMonotone (T i))
    {Tₙ : H₀ → Set H₀} (hTₙ : IsMaximalMonotone Tₙ) : IsClosed (extendedSolSet γ G T Tₙ) := by
  rw [extendedSolSet_eq_biInter γ G hT hTₙ]
  exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun xₙ ↦ isClosed_iInter fun yₙ ↦ isClosed_iInter fun _ ↦
      isClosed_psCutHalfspace G x y xₙ yₙ 0 0
/-- For $\gamma > 0$ and maximally monotone $T_i, T_n$, `extendedSolSet γ G T Tₙ` is convex. -/
theorem convex_extendedSolSet {γ : ℝ} [Fact (0 < γ)] (G : ∀ i : Fin (n - 1), H₀ →L[ℝ] H i)
    {T : ∀ i, H i → Set (H i)} (hT : ∀ i, IsMaximalMonotone (T i))
    {Tₙ : H₀ → Set H₀} (hTₙ : IsMaximalMonotone Tₙ) : Convex ℝ (extendedSolSet γ G T Tₙ) := by
  rw [extendedSolSet_eq_biInter γ G hT hTₙ]
  exact convex_iInter fun x ↦ convex_iInter fun y ↦ convex_iInter fun _ ↦
    convex_iInter fun xₙ ↦ convex_iInter fun yₙ ↦ convex_iInter fun _ ↦
      convex_psCutHalfspace G x y xₙ yₙ 0 0
/-- Fréchet gradient of `affineSeparator` on `EnlargedSpace γ H₀ H` for $\gamma > 0$. -/
theorem hasGradientAt_affineSeparator {γ : ℝ} [Fact (0 < γ)]
    (G : ∀ i : Fin (n - 1), H₀ →L[ℝ] H i) (x y : ∀ i, H i) (xₙ yₙ : H₀)
    (ε : Fin (n - 1) → ℝ) (εₙ : ℝ) (p : EnlargedSpace γ H₀ H) :
    HasGradientAt (affineSeparator G x y xₙ yₙ ε εₙ) (affineSeparatorGrad γ G x y xₙ yₙ) p := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let g := affineSeparatorGrad γ G x y xₙ yₙ
  let c := (∑ i, ⟪x i, y i⟫_ℝ) + ⟪xₙ, yₙ⟫_ℝ + (∑ i, ε i) + εₙ
  have hfun : affineSeparator (γ := γ) G x y xₙ yₙ ε εₙ =
      fun q ↦ (InnerProductSpace.toDual ℝ (EnlargedSpace γ H₀ H) g) q - c := by
    funext q
    rw [affineSeparator_eq_inner_grad, InnerProductSpace.toDual_apply_apply, real_inner_comm]
  rw [hfun]; exact ((InnerProductSpace.toDual ℝ (EnlargedSpace γ H₀ H) g).hasFDerivAt).sub_const c
/-- Global `gradient` formula for `affineSeparator` on `EnlargedSpace γ H₀ H` when $\gamma > 0$. -/
@[simp] theorem gradient_affineSeparator {γ : ℝ} [Fact (0 < γ)]
    (G : ∀ i : Fin (n - 1), H₀ →L[ℝ] H i) (x y : ∀ i, H i) (xₙ yₙ : H₀)
    (ε : Fin (n - 1) → ℝ) (εₙ : ℝ) (p : EnlargedSpace γ H₀ H) :
    gradient (affineSeparator G x y xₙ yₙ ε εₙ) p = affineSeparatorGrad γ G x y xₙ yₙ :=
  (hasGradientAt_affineSeparator G x y xₙ yₙ ε εₙ p).gradient
/-- Squared-norm identity for `affineSeparatorGrad` when $\gamma > 0$. -/
theorem affineSeparatorGrad_norm_sq {γ : ℝ} [hγ : Fact (0 < γ)]
    (G : ∀ i : Fin (n - 1), H₀ →L[ℝ] H i) (x y : ∀ i, H i) (xₙ yₙ : H₀) :
    ‖affineSeparatorGrad γ G x y xₙ yₙ‖ ^ 2 =
      γ⁻¹ * ‖(∑ i, (G i).adjoint (y i)) + yₙ‖ ^ 2 + ∑ i, ‖x i - G i xₙ‖ ^ 2 := by
  rw [enlarged_norm_sq, primal_affineSeparatorGrad, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hγ.out.le), mul_pow,
    show γ * (γ⁻¹ ^ 2 * ‖(∑ i, (G i).adjoint (y i)) + yₙ‖ ^ 2) =
      γ⁻¹ * ‖(∑ i, (G i).adjoint (y i)) + yₙ‖ ^ 2 by field_simp [hγ.out.ne']]; rfl
/-- Characterization of $\nabla \varphi = 0$ for $\gamma > 0$. -/
theorem affineSeparatorGrad_eq_zero_iff {γ : ℝ} [hγ : Fact (0 < γ)]
    (G : ∀ i : Fin (n - 1), H₀ →L[ℝ] H i) (x y : ∀ i, H i) (xₙ yₙ : H₀) :
    affineSeparatorGrad γ G x y xₙ yₙ = 0 ↔
      (∑ i, (G i).adjoint (y i)) + yₙ = 0 ∧ ∀ i, x i = G i xₙ := by
  refine ⟨fun h0 ↦ ?_, fun ⟨hy, hx⟩ ↦ ?_⟩
  · have hp : γ⁻¹ • ((∑ i, (G i).adjoint (y i)) + yₙ) = 0 := by simpa using congrArg primal h0
    have hd : ∀ i, x i - G i xₙ = 0 := fun i ↦ by simpa using congrArg (fun p ↦ dual p i) h0
    exact ⟨(smul_eq_zero.mp hp).resolve_left (inv_ne_zero hγ.out.ne'),
      fun i ↦ sub_eq_zero.mp (hd i)⟩
  · ext i <;> simp [hy, hx, sub_self]
/-- Optimality of $(x_n, y) \in \mathcal{S}_e$ when $\nabla \varphi = 0$ and tolerances vanish. -/
theorem mem_extendedSolSet_of_grad_eq_zero_of_eps_zero {γ : ℝ} [Fact (0 < γ)]
    (G : ∀ i : Fin (n - 1), H₀ →L[ℝ] H i) {T : ∀ i, H i → Set (H i)}
    (hT : ∀ i, IsMaximalMonotone (T i)) {Tₙ : H₀ → Set H₀} (hTₙ : IsMaximalMonotone Tₙ)
    {x y : ∀ i, H i} {xₙ yₙ : H₀} {ε : Fin (n - 1) → ℝ} {εₙ : ℝ}
    (hy : ∀ i, y i ∈ enlargement (ε i) (T i) (x i)) (hyₙ : yₙ ∈ enlargement εₙ Tₙ xₙ)
    (hgrad : affineSeparatorGrad γ G x y xₙ yₙ = 0) (hε : ∀ i, ε i = 0) (hεₙ : εₙ = 0) :
    mkEnlarged xₙ y ∈ extendedSolSet γ G T Tₙ := by
  obtain ⟨hysum, hx_eq⟩ := (affineSeparatorGrad_eq_zero_iff G x y xₙ yₙ).mp hgrad
  have hyₙ_eq : yₙ = dualLast G y := by rw [dualLast_def]; exact eq_neg_of_add_eq_zero_right hysum
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hmem := hy i; rwa [hε i, hx_eq i, enlargement_zero_eq_of_isMaximalMonotone (hT i)] at hmem
  · have hmem := hyₙ; rwa [hεₙ, hyₙ_eq, enlargement_zero_eq_of_isMaximalMonotone hTₙ] at hmem
/-- Optimality of $(x_n, y) \in \mathcal{S}_e$ when $\nabla \varphi = 0$, tolerances are
nonnegative, and $\varphi(\tilde{p}) \ge 0$. -/
theorem mem_extendedSolSet_of_grad_eq_zero_of_exists_nonneg {γ : ℝ} [Fact (0 < γ)]
    (G : ∀ i : Fin (n - 1), H₀ →L[ℝ] H i) {T : ∀ i, H i → Set (H i)}
    (hT : ∀ i, IsMaximalMonotone (T i)) {Tₙ : H₀ → Set H₀} (hTₙ : IsMaximalMonotone Tₙ)
    {x y : ∀ i, H i} {xₙ yₙ : H₀} {ε : Fin (n - 1) → ℝ} {εₙ : ℝ}
    (hy : ∀ i, y i ∈ enlargement (ε i) (T i) (x i)) (hyₙ : yₙ ∈ enlargement εₙ Tₙ xₙ)
    (hε_nn : ∀ i, 0 ≤ ε i) (hεₙ_nn : 0 ≤ εₙ) (hgrad : affineSeparatorGrad γ G x y xₙ yₙ = 0)
    (hex : ∃ pTilde : EnlargedSpace γ H₀ H, 0 ≤ affineSeparator G x y xₙ yₙ ε εₙ pTilde) :
    mkEnlarged xₙ y ∈ extendedSolSet γ G T Tₙ := by
  obtain ⟨pTilde, hpTilde⟩ := hex
  obtain ⟨hysum, hx_eq⟩ := (affineSeparatorGrad_eq_zero_iff G x y xₙ yₙ).mp hgrad
  have hinner_zero : (∑ i, ⟪x i, y i⟫_ℝ) + ⟪xₙ, yₙ⟫_ℝ = 0 := by
    rw [show ∑ i, ⟪x i, y i⟫_ℝ = ⟪xₙ, ∑ i, (G i).adjoint (y i)⟫_ℝ by
      rw [inner_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [hx_eq i, ContinuousLinearMap.adjoint_inner_right],
      ← inner_add_right, hysum, inner_zero_right]
  rw [affineSeparator_eq_inner_grad, hgrad, inner_zero_right, hinner_zero, zero_add, zero_sub]
    at hpTilde
  have hsum_nn : 0 ≤ ∑ i, ε i := Finset.sum_nonneg fun i _ ↦ hε_nn i
  have hsum_zero : ∑ i, ε i = 0 := by linarith
  exact mem_extendedSolSet_of_grad_eq_zero_of_eps_zero G hT hTₙ hy hyₙ hgrad
    (fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hε_nn j).mp hsum_zero i
      (Finset.mem_univ i)) (by linarith)
end ProblemAndSeparators

/-! ### 4. Inertial Extrapolation, Inexact Subproblems, Algorithm 1, and Well-Definedness -/

section InertialExtrapolation
section ModuleExtrapolation
variable {γ : ℝ} {H₀ : Type*} [AddCommGroup H₀] [Module ℝ H₀]
  {ι : Type*} {H : ι → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℝ (H i)]
/-- Coordinatewise `primal` identity for Polyak extrapolation `inertialHat`. -/
@[simp] theorem primal_inertialHat (α : ℕ → ℝ) (p : ℕ → EnlargedSpace γ H₀ H) (k : ℕ) :
    primal (inertialHat α p k) = inertialHat α (fun j ↦ primal (p j)) k := by
  simp only [inertialHat_def, primal_add, primal_smul, primal_sub]
/-- Coordinatewise `dual` identity for Polyak extrapolation `inertialHat`. -/
@[simp] theorem dual_inertialHat (α : ℕ → ℝ) (p : ℕ → EnlargedSpace γ H₀ H) (k : ℕ) (i : ι) :
    dual (inertialHat α p k) i = inertialHat α (fun j ↦ dual (p j) i) k := by
  simp only [inertialHat_def, dual_add, dual_smul, dual_sub]
/-- Coordinatewise `primal` identity for anchored extrapolation `inertialTilde`. -/
@[simp] theorem primal_inertialTilde (α β : ℕ → ℝ) (p : ℕ → EnlargedSpace γ H₀ H) (k : ℕ) :
    primal (inertialTilde α β p k) = inertialTilde α β (fun j ↦ primal (p j)) k := by
  simp only [inertialTilde_def, primal_add, primal_smul, primal_sub, primal_inertialHat]
/-- Coordinatewise `dual` identity for anchored extrapolation `inertialTilde`. -/
@[simp] theorem dual_inertialTilde (α β : ℕ → ℝ) (p : ℕ → EnlargedSpace γ H₀ H) (k : ℕ) (i : ι) :
    dual (inertialTilde α β p k) i = inertialTilde α β (fun j ↦ dual (p j) i) k := by
  simp only [inertialTilde_def, dual_add, dual_smul, dual_sub, dual_inertialHat]
end ModuleExtrapolation
section DualLastExtrapolation
variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  {ι : Type*} [Fintype ι] {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℝ (H i)] [∀ i, CompleteSpace (H i)] (G : ∀ i, H₀ →L[ℝ] H i)
/-- Linearity of `dualLast` under `inertialHat`. -/
@[simp] theorem dualLast_inertialHat (α : ℕ → ℝ) (w : ℕ → ∀ i, H i) (k : ℕ) :
    dualLast G (inertialHat α w k) = inertialHat α (fun j ↦ dualLast G (w j)) k := by
  simp only [inertialHat_def, dualLast_add, dualLast_smul, dualLast_sub]
/-- Linearity of `dualLast` under `inertialTilde`. -/
@[simp] theorem dualLast_inertialTilde (α β : ℕ → ℝ) (w : ℕ → ∀ i, H i) (k : ℕ) :
    dualLast G (inertialTilde α β w k) = inertialTilde α β (fun j ↦ dualLast G (w j)) k := by
  simp only [inertialTilde_def, dualLast_add, dualLast_smul, dualLast_sub, dualLast_inertialHat]
/-- `dualLast` of `dual (inertialHat α p k)` equals `inertialHat` of `dualLast ∘ dual ∘ p`. -/
@[simp] theorem dualLast_dual_inertialHat {γ : ℝ} (α : ℕ → ℝ)
    (p : ℕ → EnlargedSpace γ H₀ H) (k : ℕ) : dualLast G (dual (inertialHat α p k)) =
      inertialHat α (fun j ↦ dualLast G (dual (p j))) k := by
  rw [show dual (inertialHat α p k) = inertialHat α (fun j ↦ dual (p j)) k from
    funext (dual_inertialHat α p k), dualLast_inertialHat]
/-- `dualLast` of `dual (inertialTilde α β p k)` equals `inertialTilde` of `dualLast ∘ dual ∘ p`. -/
@[simp] theorem dualLast_dual_inertialTilde {γ : ℝ} (α β : ℕ → ℝ)
    (p : ℕ → EnlargedSpace γ H₀ H) (k : ℕ) : dualLast G (dual (inertialTilde α β p k)) =
      inertialTilde α β (fun j ↦ dualLast G (dual (p j))) k := by
  rw [show dual (inertialTilde α β p k) = inertialTilde α β (fun j ↦ dual (p j)) k from
    funext (dual_inertialTilde α β p k), dualLast_inertialTilde]
end DualLastExtrapolation
end InertialExtrapolation

section InexactSubproblems
/-- Subproblem residual vector $e = \lambda y + x - (r + \lambda \tilde{w})$. -/
def proxErrorVec {E : Type*} [AddCommGroup E] [Module ℝ E] (lam : ℝ) (r wTilde x y : E) : E :=
  lam • y + x - (r + lam • wTilde)
theorem proxErrorVec_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (lam : ℝ) (r wTilde x y : E) :
    proxErrorVec lam r wTilde x y = lam • y + x - (r + lam • wTilde) := rfl

section NormedSubproblem
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Relative-error inexact proximal subproblem condition around $(r, \tilde{w})$. -/
def IsInexactProxStep (σ : ℝ) (T_op : E → Set E) (r wTilde : E) (lam : ℝ) (x y : E) (ε : ℝ) :
    Prop := 0 < lam ∧ 0 ≤ ε ∧ y ∈ enlargement ε T_op x ∧
      ‖proxErrorVec lam r wTilde x y‖ ^ 2 + 2 * lam * ε ≤
        σ ^ 2 * (‖r - x‖ ^ 2 + ‖lam • (wTilde - y)‖ ^ 2)
theorem isInexactProxStep_def (σ : ℝ) (T_op : E → Set E) (r wTilde : E) (lam : ℝ) (x y : E)
    (ε : ℝ) : IsInexactProxStep σ T_op r wTilde lam x y ε ↔ 0 < lam ∧ 0 ≤ ε ∧
      y ∈ enlargement ε T_op x ∧ ‖proxErrorVec lam r wTilde x y‖ ^ 2 + 2 * lam * ε ≤
        σ ^ 2 * (‖r - x‖ ^ 2 + ‖lam • (wTilde - y)‖ ^ 2) := Iff.rfl
@[simp, grind =] theorem isInexactProxStep_iff {σ : ℝ} {T_op : E → Set E} {r wTilde : E} {lam : ℝ}
    {x y : E} {ε : ℝ} : IsInexactProxStep σ T_op r wTilde lam x y ε ↔ 0 < lam ∧ 0 ≤ ε ∧
      y ∈ enlargement ε T_op x ∧ ‖proxErrorVec lam r wTilde x y‖ ^ 2 + 2 * lam * ε ≤
        σ ^ 2 * (‖r - x‖ ^ 2 + ‖lam • (wTilde - y)‖ ^ 2) := Iff.rfl
/-- Exact-resolvent realization of `IsInexactProxStep` for maximally monotone $T$ and $\lambda > 0$.
-/
theorem isInexactProxStep_resolvent [CompleteSpace E] {T_op : E → Set E}
    (hT : IsMaximalMonotone T_op) {σ lam : ℝ} (hlam : 0 < lam) (hσ : 0 ≤ σ) (r wTilde : E) :
    IsInexactProxStep σ T_op r wTilde lam (resolvent T_op lam (r + lam • wTilde))
      (lam⁻¹ • (r + lam • wTilde - resolvent T_op lam (r + lam • wTilde))) 0 := by
  set x := resolvent T_op lam (r + lam • wTilde); set y := lam⁻¹ • (r + lam • wTilde - x)
  refine ⟨hlam, le_rfl, ?_, ?_⟩
  · rw [enlargement_zero_eq_of_isMaximalMonotone hT]; exact hT.sub_resolvent_mem hlam _
  · have herr : proxErrorVec lam r wTilde x y = 0 := by
      rw [proxErrorVec_def]; dsimp only [y]; rw [smul_inv_smul₀ hlam.ne']; abel
    rw [herr, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
    exact mul_nonneg (pow_nonneg hσ 2) (add_nonneg (sq_nonneg _) (sq_nonneg _))
/-- Single-block inner-product lower bound for `IsInexactProxStep`. -/
theorem inexactProxStep_inner_sub_ge {σ : ℝ} {T_op : E → Set E} {r wTilde : E} {lam : ℝ}
    {x y : E} {ε : ℝ} (hstep : IsInexactProxStep σ T_op r wTilde lam x y ε) :
    (1 - σ ^ 2) / (2 * lam) * (‖r - x‖ ^ 2 + ‖lam • (wTilde - y)‖ ^ 2) ≤
      ⟪r - x, y - wTilde⟫_ℝ - ε := by
  obtain ⟨hlam, -, -, herr⟩ := hstep
  have hdiff : (r - x) - lam • (y - wTilde) = -proxErrorVec lam r wTilde x y := by
    rw [proxErrorVec_def, smul_sub]; abel
  have hb_norm : ‖lam • (y - wTilde)‖ ^ 2 = ‖lam • (wTilde - y)‖ ^ 2 := by
    rw [show y - wTilde = -(wTilde - y) by abel, smul_neg, norm_neg]
  have hsq := norm_sub_sq_real (r - x) (lam • (y - wTilde))
  rw [hdiff, norm_neg, hb_norm, real_inner_smul_right] at hsq
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * lam)]; linarith
private lemma inexactProxStep_weighted_le {σ : ℝ} {T_op : E → Set E} {r wTilde : E} {lam : ℝ}
    {x y : E} {ε : ℝ} (hstep : IsInexactProxStep σ T_op r wTilde lam x y ε) :
    (1 - σ ^ 2) / 2 * (lam⁻¹ * ‖r - x‖ ^ 2 + lam * ‖wTilde - y‖ ^ 2) ≤
      ⟪r - x, y - wTilde⟫_ℝ - ε := by
  have hge := inexactProxStep_inner_sub_ge hstep; have hlam : 0 < lam := hstep.1
  rwa [norm_smul, Real.norm_of_nonneg hlam.le, mul_pow,
    show (1 - σ ^ 2) / (2 * lam) * (‖r - x‖ ^ 2 + lam ^ 2 * ‖wTilde - y‖ ^ 2) =
      (1 - σ ^ 2) / 2 * (lam⁻¹ * ‖r - x‖ ^ 2 + lam * ‖wTilde - y‖ ^ 2) by
        field_simp [hlam.ne']] at hge
private lemma inexactProxStep_inner_sub_nonneg {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1)
    {T_op : E → Set E} {r wTilde : E} {lam : ℝ} {x y : E} {ε : ℝ}
    (hstep : IsInexactProxStep σ T_op r wTilde lam x y ε) : 0 ≤ ⟪r - x, y - wTilde⟫_ℝ - ε := by
  have hlam : 0 < lam := hstep.1
  exact (mul_nonneg (mul_nonneg (by nlinarith) (by positivity)) (by positivity)).trans
    (inexactProxStep_weighted_le hstep)
end NormedSubproblem
end InexactSubproblems

section SwappedResolventCounterexample
/-- On any nontrivial real Hilbert space $H_0$, for the two-operator composite inclusion instance
($n = 2$) with $G_1 = \mathrm{id}_{H_0}$, maximally monotone linear operators
$T_1(u) = T_2(u) = \{2 u\}$, nonempty composite solution set $\mathcal{S}$, relative-error
parameter $\sigma = 1 / 2 \in [0, 1)$, stepsize $\lambda = 1 > 0$, primal anchor
$\tilde{z} = 3 v_0$ ($v_0 \ne 0$), and dual anchor $\tilde{w} = 0$, the transposed resolvent pair
$y_{\mathrm{lit}} = (I + T_1)^{-1}(G_1 \tilde{z} + \tilde{w}_1) = v_0$ and
$x_{\mathrm{lit}} = G_1 \tilde{z} + \tilde{w}_1 - y_{\mathrm{lit}} = 2 v_0$ fails
$y_{\mathrm{lit}} \in T_1^{[0]}(x_{\mathrm{lit}})$ and hence fails `IsInexactProxStep`, whereas the
direct resolvent pair $x_{\mathrm{rep}} = (I + T_1)^{-1}(G_1 \tilde{z} + \tilde{w}_1)$ and
$y_{\mathrm{rep}} = G_1 \tilde{z} + \tilde{w}_1 - x_{\mathrm{rep}}$ satisfies `IsInexactProxStep`
with $\varepsilon = 0$. -/
theorem not_isInexactProxStep_swapped_resolvent (H₀ : Type*) [NormedAddCommGroup H₀]
    [InnerProductSpace ℝ H₀] [CompleteSpace H₀] [Nontrivial H₀] :
    let G : Fin (2 - 1) → H₀ →L[ℝ] H₀ := fun _ ↦ ContinuousLinearMap.id ℝ H₀
    let T_lin : H₀ → Set H₀ := ofFun (fun u : H₀ ↦ (2 : ℝ) • u)
    let T : Fin (2 - 1) → H₀ → Set H₀ := fun _ ↦ T_lin
    let Tₙ : H₀ → Set H₀ := T_lin
    2 ≤ 2 ∧ (∀ i, IsMaximalMonotone (T i)) ∧ IsMaximalMonotone Tₙ ∧
      (compositeSolSet G T Tₙ).Nonempty ∧
      0 < (1 : ℝ) ∧
      ∃ v₀ : H₀, v₀ ≠ 0 ∧
        let zTilde : H₀ := (3 : ℝ) • v₀
        let wTilde : Fin (2 - 1) → H₀ := 0
        let y_lit : H₀ := resolvent (T 0) 1 (G 0 zTilde + (1 : ℝ) • wTilde 0)
        let x_lit : H₀ := G 0 zTilde + (1 : ℝ) • wTilde 0 - (1 : ℝ) • y_lit
        let x_rep : H₀ := resolvent (T 0) 1 (G 0 zTilde + (1 : ℝ) • wTilde 0)
        let y_rep : H₀ := (1 : ℝ)⁻¹ • (G 0 zTilde + (1 : ℝ) • wTilde 0 - x_rep)
        y_lit = v₀ ∧ x_lit = (2 : ℝ) • v₀ ∧
          y_lit ∉ enlargement 0 (T 0) x_lit ∧
          (∀ σ : ℝ, ¬ IsInexactProxStep σ (T 0) (G 0 zTilde) (wTilde 0) 1 x_lit y_lit 0) ∧
          (∀ σ : ℝ, 0 ≤ σ →
            IsInexactProxStep σ (T 0) (G 0 zTilde) (wTilde 0) 1 x_rep y_rep 0) := by
  let G : Fin (2 - 1) → H₀ →L[ℝ] H₀ := fun _ ↦ ContinuousLinearMap.id ℝ H₀
  let T_lin : H₀ → Set H₀ := ofFun (fun u : H₀ ↦ (2 : ℝ) • u)
  let T : Fin (2 - 1) → H₀ → Set H₀ := fun _ ↦ T_lin
  have hT_lin : IsMaximalMonotone T_lin :=
    isMaximalMonotone_ofFun_continuousLinearMap (S := (2 : ℝ) • ContinuousLinearMap.id ℝ H₀)
      fun u ↦ by
        change 0 ≤ ⟪u, (2 : ℝ) • u⟫_ℝ
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq]; positivity
  have hsol : (compositeSolSet G T T_lin).Nonempty :=
    ⟨0, mem_compositeSolSet_iff.mpr ⟨0,
      fun _ ↦ mem_ofFun_iff.mpr (by rw [Pi.zero_apply, map_zero, smul_zero]),
      by rw [dualLast_zero]; exact mem_ofFun_iff.mpr (smul_zero (2 : ℝ)).symm⟩⟩
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H₀)
  refine ⟨le_rfl, fun _ ↦ hT_lin, hT_lin, hsol, one_pos, v₀, hv₀, ?_⟩
  let zTilde : H₀ := (3 : ℝ) • v₀
  let wTilde : Fin (2 - 1) → H₀ := 0
  let q : H₀ := G 0 zTilde + (1 : ℝ) • wTilde 0
  have hq : q = (3 : ℝ) • v₀ := by
    change ContinuousLinearMap.id ℝ H₀ zTilde + (1 : ℝ) • (0 : H₀) = (3 : ℝ) • v₀
    rw [ContinuousLinearMap.id_apply, smul_zero, add_zero]
  have hy_lit : resolvent (T 0) 1 q = v₀ :=
    ((hT_lin.eq_resolvent_iff_mem one_pos).mpr (mem_ofFun_iff.mpr (by
      rw [hq, inv_one, one_smul]
      calc (3 : ℝ) • v₀ - v₀ = ((3 : ℝ) - 1) • v₀ := by rw [sub_smul, one_smul]
        _ = (2 : ℝ) • v₀ := by norm_num))).symm
  have hx_lit : q - (1 : ℝ) • resolvent (T 0) 1 q = (2 : ℝ) • v₀ := by
    rw [hy_lit, hq, one_smul]
    calc (3 : ℝ) • v₀ - v₀ = ((3 : ℝ) - 1) • v₀ := by rw [sub_smul, one_smul]
      _ = (2 : ℝ) • v₀ := by norm_num
  have hnot_mem : resolvent (T 0) 1 q ∉ enlargement 0 (T 0) (q - (1 : ℝ) • resolvent (T 0) 1 q) :=
    fun hmem ↦ by
      rw [hx_lit, hy_lit, enlargement_zero_eq_of_isMaximalMonotone hT_lin] at hmem
      have heq : v₀ = (4 : ℝ) • v₀ := by
        have h := mem_ofFun_iff.mp hmem
        rwa [smul_smul, show (2 : ℝ) * 2 = 4 by norm_num] at h
      have hsub : (3 : ℝ) • v₀ = 0 := by
        calc (3 : ℝ) • v₀ = (4 : ℝ) • v₀ - (1 : ℝ) • v₀ := by rw [← sub_smul]; norm_num
          _ = 0 := by rw [one_smul, ← heq, sub_self]
      exact hv₀ ((smul_eq_zero.mp hsub).resolve_left (by norm_num))
  exact ⟨hy_lit, hx_lit, hnot_mem, fun _ hstep ↦ hnot_mem hstep.2.2.1,
    fun _ hσ ↦ isInexactProxStep_resolvent hT_lin one_pos hσ (G 0 zTilde) (wTilde 0)⟩
end SwappedResolventCounterexample

section AlgorithmAndWellDefinedness
variable {γ : ℝ} {n : ℕ} {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
  [CompleteSpace H₀] {H : Fin (n - 1) → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℝ (H i)] [∀ i, CompleteSpace (H i)]
/-- Lower bound and nonnegativity of `affineSeparator` at `inertialTilde α β p k` for $\sigma \in
[0, 1)$. -/
theorem affineSeparator_inertialTilde_ge {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1)
    (G : ∀ i : Fin (n - 1), H₀ →L[ℝ] H i) {T : ∀ i, H i → Set (H i)} {Tₙ : H₀ → Set H₀}
    (α β : ℕ → ℝ) (p : ℕ → EnlargedSpace γ H₀ H) (k : ℕ) {lam : Fin (n - 1) → ℝ} {lamₙ : ℝ}
    {x y : ∀ i, H i} {xₙ yₙ : H₀} {ε : Fin (n - 1) → ℝ} {εₙ : ℝ}
    (hstep : ∀ i, IsInexactProxStep σ (T i) (G i (primal (inertialTilde α β p k)))
      (dual (inertialTilde α β p k) i) (lam i) (x i) (y i) (ε i))
    (hstepₙ : IsInexactProxStep σ Tₙ (primal (inertialTilde α β p k))
      (dualLast G (dual (inertialTilde α β p k))) lamₙ xₙ yₙ εₙ) :
    (1 - σ ^ 2) / 2 * ((∑ i, ((lam i)⁻¹ * ‖G i (primal (inertialTilde α β p k)) - x i‖ ^ 2 +
        lam i * ‖dual (inertialTilde α β p k) i - y i‖ ^ 2)) +
      (lamₙ⁻¹ * ‖primal (inertialTilde α β p k) - xₙ‖ ^ 2 +
        lamₙ * ‖dualLast G (dual (inertialTilde α β p k)) - yₙ‖ ^ 2)) ≤
      affineSeparator G x y xₙ yₙ ε εₙ (inertialTilde α β p k) ∧
    0 ≤ (1 - σ ^ 2) / 2 * ((∑ i, ((lam i)⁻¹ * ‖G i (primal (inertialTilde α β p k)) - x i‖ ^ 2 +
        lam i * ‖dual (inertialTilde α β p k) i - y i‖ ^ 2)) +
      (lamₙ⁻¹ * ‖primal (inertialTilde α β p k) - xₙ‖ ^ 2 +
        lamₙ * ‖dualLast G (dual (inertialTilde α β p k)) - yₙ‖ ^ 2)) := by
  refine ⟨by rw [affineSeparator_def, mul_add, Finset.mul_sum]
             exact add_le_add (Finset.sum_le_sum fun i _ ↦ inexactProxStep_weighted_le (hstep i))
               (inexactProxStep_weighted_le hstepₙ),
    mul_nonneg (by nlinarith : 0 ≤ (1 - σ ^ 2) / 2)
      (add_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) ?_)⟩
  · have hlam : 0 < lam i := (hstep i).1; positivity
  · have hlamₙ : 0 < lamₙ := hstepₙ.1; positivity
section RunDynamics
variable [Fact (0 < γ)]
/-- Finite-termination optimality for $(x_n, y) \in \mathcal{S}_e$ and $x_n \in \mathcal{S}$. -/
theorem mem_extendedSolSet_of_stopping_criteria {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1)
    (G : ∀ i : Fin (n - 1), H₀ →L[ℝ] H i) {T : ∀ i, H i → Set (H i)}
    (hT : ∀ i, IsMaximalMonotone (T i)) {Tₙ : H₀ → Set H₀} (hTₙ : IsMaximalMonotone Tₙ)
    {pTilde : EnlargedSpace γ H₀ H} {lam : Fin (n - 1) → ℝ} {lamₙ : ℝ}
    {x y : ∀ i, H i} {xₙ yₙ : H₀} {ε : Fin (n - 1) → ℝ} {εₙ : ℝ}
    (hstep : ∀ i, IsInexactProxStep σ (T i) (G i (primal pTilde)) (dual pTilde i)
      (lam i) (x i) (y i) (ε i))
    (hstepₙ : IsInexactProxStep σ Tₙ (primal pTilde) (dualLast G (dual pTilde)) lamₙ xₙ yₙ εₙ)
    (hx : ∀ i, x i = G i xₙ) (hy : (∑ i, (G i).adjoint (y i)) + yₙ = 0) :
    mkEnlarged xₙ y ∈ extendedSolSet γ G T Tₙ ∧ xₙ ∈ compositeSolSet G T Tₙ := by
  have hgrad := (affineSeparatorGrad_eq_zero_iff (γ := γ) G x y xₙ yₙ).mpr ⟨hy, hx⟩
  have hnn : 0 ≤ affineSeparator G x y xₙ yₙ ε εₙ pTilde := by
    rw [affineSeparator_def]
    exact add_nonneg (Finset.sum_nonneg fun i _ ↦ inexactProxStep_inner_sub_nonneg hσ₀ hσ₁
      (hstep i)) (inexactProxStep_inner_sub_nonneg hσ₀ hσ₁ hstepₙ)
  have hmem := mem_extendedSolSet_of_grad_eq_zero_of_exists_nonneg G hT hTₙ
    (fun i ↦ (hstep i).2.2.1) hstepₙ.2.2.1 (fun i ↦ (hstep i).2.1) hstepₙ.2.1 hgrad ⟨pTilde, hnn⟩
  exact ⟨hmem, primal_mem_compositeSolSet_of_mem_extendedSolSet hmem⟩
/-- Execution predicate for an infinite run of the inexact double-inertial PS method. -/
def IsInertialPSRun (σ : ℝ) (G : ∀ i : Fin (n - 1), H₀ →L[ℝ] H i)
    (T : ∀ i, H i → Set (H i)) (Tₙ : H₀ → Set H₀) (p : ℕ → EnlargedSpace γ H₀ H) (α β : ℕ → ℝ)
    (lam : ℕ → Fin (n - 1) → ℝ) (lamₙ : ℕ → ℝ) (x y : ℕ → ∀ i, H i) (xₙ yₙ : ℕ → H₀)
    (ε : ℕ → Fin (n - 1) → ℝ) (εₙ : ℕ → ℝ) : Prop :=
  0 ≤ σ ∧ σ < 1 ∧ (∀ k, 0 ≤ α k) ∧ (∀ k, 0 ≤ β k) ∧
    (∀ k i, IsInexactProxStep σ (T i) (G i (primal (inertialTilde α β p k)))
      (dual (inertialTilde α β p k) i) (lam k i) (x k i) (y k i) (ε k i)) ∧
    (∀ k, IsInexactProxStep σ Tₙ (primal (inertialTilde α β p k))
      (dualLast G (dual (inertialTilde α β p k))) (lamₙ k) (xₙ k) (yₙ k) (εₙ k)) ∧
    (∀ k, p (k + 1) = Metric.nearestPointProj (psCutHalfspace G (x k) (y k) (xₙ k) (yₙ k) (ε k)
      (εₙ k) ∩ haugazeauHalfspace (p 0) (p k)) (p 0))
theorem isInertialPSRun_def (σ : ℝ) (G : ∀ i : Fin (n - 1), H₀ →L[ℝ] H i)
    (T : ∀ i, H i → Set (H i)) (Tₙ : H₀ → Set H₀) (p : ℕ → EnlargedSpace γ H₀ H) (α β : ℕ → ℝ)
    (lam : ℕ → Fin (n - 1) → ℝ) (lamₙ : ℕ → ℝ) (x y : ℕ → ∀ i, H i) (xₙ yₙ : ℕ → H₀)
    (ε : ℕ → Fin (n - 1) → ℝ) (εₙ : ℕ → ℝ) :
    IsInertialPSRun σ G T Tₙ p α β lam lamₙ x y xₙ yₙ ε εₙ ↔
      0 ≤ σ ∧ σ < 1 ∧ (∀ k, 0 ≤ α k) ∧ (∀ k, 0 ≤ β k) ∧
        (∀ k i, IsInexactProxStep σ (T i) (G i (primal (inertialTilde α β p k)))
          (dual (inertialTilde α β p k) i) (lam k i) (x k i) (y k i) (ε k i)) ∧
        (∀ k, IsInexactProxStep σ Tₙ (primal (inertialTilde α β p k))
          (dualLast G (dual (inertialTilde α β p k))) (lamₙ k) (xₙ k) (yₙ k) (εₙ k)) ∧
        (∀ k, p (k + 1) = Metric.nearestPointProj (psCutHalfspace G (x k) (y k) (xₙ k) (yₙ k) (ε k)
          (εₙ k) ∩ haugazeauHalfspace (p 0) (p k)) (p 0)) := Iff.rfl
section RunInvariance
variable {σ : ℝ} {G : ∀ i : Fin (n - 1), H₀ →L[ℝ] H i} {T : ∀ i, H i → Set (H i)}
  {Tₙ : H₀ → Set H₀} {p : ℕ → EnlargedSpace γ H₀ H} {α β : ℕ → ℝ}
  {lam : ℕ → Fin (n - 1) → ℝ} {lamₙ : ℕ → ℝ} {x y : ℕ → ∀ i, H i} {xₙ yₙ : ℕ → H₀}
  {ε : ℕ → Fin (n - 1) → ℝ} {εₙ : ℕ → ℝ}
@[simp, grind =] theorem isInertialPSRun_iff :
    IsInertialPSRun σ G T Tₙ p α β lam lamₙ x y xₙ yₙ ε εₙ ↔
      0 ≤ σ ∧ σ < 1 ∧ (∀ k, 0 ≤ α k) ∧ (∀ k, 0 ≤ β k) ∧
        (∀ k i, IsInexactProxStep σ (T i) (G i (primal (inertialTilde α β p k)))
          (dual (inertialTilde α β p k) i) (lam k i) (x k i) (y k i) (ε k i)) ∧
        (∀ k, IsInexactProxStep σ Tₙ (primal (inertialTilde α β p k))
          (dualLast G (dual (inertialTilde α β p k))) (lamₙ k) (xₙ k) (yₙ k) (εₙ k)) ∧
        (∀ k, p (k + 1) = Metric.nearestPointProj (psCutHalfspace G (x k) (y k) (xₙ k) (yₙ k) (ε k)
          (εₙ k) ∩ haugazeauHalfspace (p 0) (p k)) (p 0)) := Iff.rfl
/-- Well-definedness and outer-approximation invariance of `IsInertialPSRun`. -/
theorem inertialPSRun_wellDefined (hrun : IsInertialPSRun σ G T Tₙ p α β lam lamₙ x y xₙ yₙ ε εₙ)
    (hsol : (compositeSolSet G T Tₙ).Nonempty) (k : ℕ) :
    extendedSolSet γ G T Tₙ ⊆ psCutHalfspace G (x k) (y k) (xₙ k) (yₙ k) (ε k) (εₙ k) ∩
        haugazeauHalfspace (p 0) (p k) ∧
      (psCutHalfspace G (x k) (y k) (xₙ k) (yₙ k) (ε k) (εₙ k) ∩
        haugazeauHalfspace (p 0) (p k)).Nonempty ∧
      IsClosed (psCutHalfspace G (x k) (y k) (xₙ k) (yₙ k) (ε k) (εₙ k) ∩
        haugazeauHalfspace (p 0) (p k)) ∧
      Convex ℝ (psCutHalfspace G (x k) (y k) (xₙ k) (yₙ k) (ε k) (εₙ k) ∩
        haugazeauHalfspace (p 0) (p k)) ∧
      extendedSolSet γ G T Tₙ ⊆ haugazeauHalfspace (p 0) (p (k + 1)) := by
  obtain ⟨-, -, -, -, hprox, hproxₙ, hstep⟩ := hrun
  have hH_cl := fun j ↦ isClosed_psCutHalfspace (γ := γ) G (x j) (y j) (xₙ j) (yₙ j) (ε j) (εₙ j)
  have hH_cv := fun j ↦ convex_psCutHalfspace (γ := γ) G (x j) (y j) (xₙ j) (yₙ j) (ε j) (εₙ j)
  obtain ⟨hsub, hne, hnext⟩ := haugazeau_subset_inter
    ((extendedSolSet_nonempty_iff γ G T Tₙ).mpr hsol) hH_cl hH_cv
    (fun j ↦ extendedSolSet_subset_psCutHalfspace G (fun i ↦ (hprox j i).2.2.1) (hproxₙ j).2.2.1)
    hstep k
  exact ⟨hsub, hne, (hH_cl k).inter (isClosed_haugazeauHalfspace (p 0) (p k)),
    (hH_cv k).inter (convex_haugazeauHalfspace (p 0) (p k)), hnext⟩
/-- Unique nearest-point projection existence for $p^0$ onto $H_k \cap W_k$ at every step
$k \ge 0$ of `IsInertialPSRun` with nonempty `compositeSolSet` (Proposition A.1). -/
theorem inertialPSRun_mem_unpSet (hrun : IsInertialPSRun σ G T Tₙ p α β lam lamₙ x y xₙ yₙ ε εₙ)
    (hsol : (compositeSolSet G T Tₙ).Nonempty) (k : ℕ) :
    p 0 ∈ Metric.unpSet (psCutHalfspace G (x k) (y k) (xₙ k) (yₙ k) (ε k) (εₙ k) ∩
      haugazeauHalfspace (p 0) (p k)) := by
  obtain ⟨-, hne, hclosed, hconv, -⟩ := inertialPSRun_wellDefined hrun hsol k
  rw [Metric.unpSet_eq_univ_of_isClosed_convex hne hclosed hconv]; trivial
/-- At every step $k \ge 0$ of `IsInertialPSRun` with nonempty `compositeSolSet`, `p (k + 1)`
belongs to $H_k \cap W_k$. -/
theorem inertialPSRun_mem_inter (hrun : IsInertialPSRun σ G T Tₙ p α β lam lamₙ x y xₙ yₙ ε εₙ)
    (hsol : (compositeSolSet G T Tₙ).Nonempty) (k : ℕ) :
    p (k + 1) ∈ psCutHalfspace G (x k) (y k) (xₙ k) (yₙ k) (ε k) (εₙ k) ∩
      haugazeauHalfspace (p 0) (p k) := by
  rw [hrun.2.2.2.2.2.2 k]
  exact Metric.nearestPointProj_mem_of_mem_unpSet (inertialPSRun_mem_unpSet hrun hsol k)
end RunInvariance
end RunDynamics
end AlgorithmAndWellDefinedness

end Papers.arxiv_2507_05382
