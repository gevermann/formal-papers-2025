module
/- Source paper attribution (adapted work):
   Title: Observability on the classes of non-nilpotent solvable three-dimensional Lie groups
   Creators: Victor Ayala, Thiago Matheus Cavalheiro, Alexandre José Santana
   Source: arXiv:2503.19899v1 (2025-03-25), https://arxiv.org/abs/2503.19899
   Copyright: Copyright © 2025 Victor Ayala, Thiago Matheus Cavalheiro, Alexandre José Santana
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: The original authors do not endorse this adapted work. -/

public import Mathlib.Algebra.Lie.Derivation.Basic
public import TauCeti.Geometry.Lie.AutomaticSmoothness
public import TauCeti.Geometry.Lie.Exponential.OneParameter
public import TauCeti.Geometry.Lie.Functor
public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Geometry.Manifold.Algebra.TypeTags

import TauCeti.Analysis.Calculus.FDeriv.Submodule
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Observability of Linear Flows on Finite-Dimensional Real Lie Groups

This module formalizes Section 1 (lines 158–162) and Section 2 (lines 173–220) of Ayala,
Cavalheiro, and Santana (`arXiv:2503.19899v1`), developing linear flows (flows of linear vector
fields), homogeneous right-coset projections, right-translation output symmetry of linear control
trajectories, local and global observability, the indistinguishability subgroup and its Lie
algebra, and the Ayala–Hacibekiroglu algebraic-topological observability characterization on
finite-dimensional smooth real Lie groups.

## Main declarations

* `LinearFlow`: smooth one-parameter subgroup of automorphisms of a charted group `G`.
* `LinearFlow.derivation`: the unique Lie derivation
  $\mathcal{D} \in \mathrm{Der}(\mathfrak{g})$ whose operator exponential describes the identity
  differential $d(\varphi_t)_e = e^{t \mathcal{D}}$.
* `LinearFlow.lieMap_eq_exp_smul_derivation`: the identity
  $d(\varphi_t)_e = e^{t \mathcal{D}}$ for every $t \in \mathbb{R}$.
* `cosetProj`, `cosetProj_mul_right_eq_iff`,
  `LinearFlow.indistinguishable_iff_forall_mul_right_cosetProj_eq`: canonical projection onto the
  right-coset space of a subgroup $K \le G$ and right-translation output symmetry along linear
  control trajectories.
* `LinearFlow.IsObservableAt`, `LinearFlow.IsLocallyObservableAt`, `LinearFlow.IsObservable`,
  `LinearFlow.IsLocallyObservable`: local and global observability of a linear flow modulo a
  subgroup $K \le G$.
* `LinearFlow.indistinguishableSubgroup`, `LinearFlow.forwardIndistinguishableSubgroup`,
  `LinearFlow.fixedSubgroup`: the two-sided indistinguishability subgroup $I$, forward
  indistinguishability subgroup $I^+$, and fixed-point subgroup $\mathrm{Fix}(\varphi)$.
* `LinearFlow.forwardIndistinguishableSubgroup_eq_indistinguishableSubgroup`: equality
  $I^+ = I$ for closed subgroups $K$ of finite-dimensional real Lie groups.
* `LinearFlow.isLocallyObservable_iff_discreteTopology`,
  `LinearFlow.isLocallyObservable_iff_lieSubalgebra_eq_bot`,
  `LinearFlow.isObservable_iff_indistinguishableSubgroup_eq_bot`,
  `LinearFlow.isObservable_iff_discreteTopology_and_fixedSubgroup_inf_eq_bot`:
  the Ayala–Hacibekiroglu characterizations of local and global observability.

## Source correspondence

* Section 1, lines 158–162: `cosetProj_mul_right_eq_iff`,
  `LinearFlow.indistinguishable_iff_forall_mul_right_cosetProj_eq`.
* Section 2, Definition 2.1 and lines 181–187: `LinearFlow`, `LinearFlow.derivation`,
  `LinearFlow.lieMap_eq_exp_smul_derivation`.
* Section 2, Remark 2.2, Definition 2.3, and Definition 2.4 (lines 189–205): `cosetProj`,
  `LinearFlow.IsObservableAt`, `LinearFlow.IsLocallyObservableAt`, `LinearFlow.IsObservable`,
  `LinearFlow.IsLocallyObservable`.
* Section 2, lines 207–220 (`\cite[Theorem 2.5]{AyalaHaci}`):
  `LinearFlow.indistinguishableSubgroup`,
  `LinearFlow.forwardIndistinguishableSubgroup_eq_indistinguishableSubgroup`,
  `LinearFlow.indistinguishableClass_eq_rightCoset`,
  `LinearFlow.isLocallyObservable_iff_discreteTopology`,
  `LinearFlow.isLocallyObservable_iff_lieSubalgebra_eq_bot`,
  `LinearFlow.isObservable_iff_discreteTopology_and_fixedSubgroup_inf_eq_bot`.

## Formalization Notes

* Line 213 states without qualification on $K$ that
  $I = \{g \in G : \varphi_t(g) \in K\;\forall t\}$ is a normal subgroup of $G$ with equivalence
  class $I g$. Right-coset equivalence $g_1 g_2^{-1} \in I \iff g_1 \in I g_2$ and the
  Ayala–Hacibekiroglu characterizations hold for every closed subgroup $K \le G$, whereas
  normality of $I$ in general uses normality of $K$ (automatic when $K = \ker h$ as in Section 2
  from Remark 2.5 onward and throughout Section 3). We formalize the coset and observability
  results for arbitrary closed subgroups $K \le G$ and provide `Subgroup.Normal` under
  `[K.Normal]`.
-/

@[expose] public section

namespace Papers.arxiv_2503_19899

open Filter Function LieGroup Manifold MulOpposite Set
open scoped ContDiff Manifold Pointwise Topology

noncomputable section

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-! ### Smooth flows of linear vector fields -/

section LinearFlowBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- A smooth linear flow on a charted group `G`: a smooth one-parameter subgroup of automorphisms
`t ↦ φ_t` of `G`, modeling the flow of a linear vector field on `G`. -/
@[ext]
structure LinearFlow where
  /-- The group endomorphism `φ_t : G →* G` at each time `t : ℝ`. -/
  hom : ℝ → G →* G
  /-- At time `0`, the flow is the identity homomorphism of `G`. -/
  hom_zero : hom 0 = MonoidHom.id G
  /-- The one-parameter group law `φ_{s + t} = φ_s ∘ φ_t`. -/
  hom_add : ∀ s t : ℝ, hom (s + t) = (hom s).comp (hom t)
  /-- Joint smoothness of `(t, g) ↦ φ_t(g)` on `ℝ × G`. -/
  contMDiff_eval : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × G ↦ hom p.1 p.2)

variable {I G}

/-- Evaluation of a `LinearFlow` at time `t : ℝ` and state `g : G`. -/
def LinearFlow.eval (φ : LinearFlow I G) (t : ℝ) (g : G) : G := φ.hom t g

/-- Coercion of a `LinearFlow` to its time-indexed evaluation map `ℝ → G → G`. -/
instance : CoeFun (LinearFlow I G) (fun _ ↦ ℝ → G → G) where
  coe := LinearFlow.eval

theorem LinearFlow.apply_def (φ : LinearFlow I G) (t : ℝ) (g : G) :
    φ t g = φ.hom t g := rfl

@[simp, grind =]
theorem LinearFlow.coe_hom (φ : LinearFlow I G) (t : ℝ) : ⇑(φ.hom t) = φ t := rfl

@[simp, grind =]
theorem LinearFlow.hom_apply (φ : LinearFlow I G) (t : ℝ) (g : G) : φ.hom t g = φ t g := rfl

@[simp, grind =]
theorem LinearFlow.apply_zero (φ : LinearFlow I G) (g : G) : φ 0 g = g := by
  rw [φ.apply_def, φ.hom_zero, MonoidHom.id_apply]

@[simp, grind =]
theorem LinearFlow.apply_add (φ : LinearFlow I G) (s t : ℝ) (g : G) :
    φ (s + t) g = φ s (φ t g) := by
  rw [φ.apply_def, φ.hom_add, MonoidHom.comp_apply, φ.hom_apply, φ.hom_apply]

@[simp, grind =]
theorem LinearFlow.map_one (φ : LinearFlow I G) (t : ℝ) : φ t 1 = 1 :=
  (φ.hom t).map_one

@[simp, grind =]
theorem LinearFlow.map_mul (φ : LinearFlow I G) (t : ℝ) (g₁ g₂ : G) :
    φ t (g₁ * g₂) = φ t g₁ * φ t g₂ :=
  (φ.hom t).map_mul g₁ g₂

@[simp, grind =]
theorem LinearFlow.map_inv (φ : LinearFlow I G) (t : ℝ) (g : G) : φ t g⁻¹ = (φ t g)⁻¹ :=
  (φ.hom t).map_inv g

@[simp, grind =]
theorem LinearFlow.map_div (φ : LinearFlow I G) (t : ℝ) (g₁ g₂ : G) :
    φ t (g₁ / g₂) = φ t g₁ / φ t g₂ :=
  (φ.hom t).map_div g₁ g₂

@[simp, grind =]
theorem LinearFlow.apply_neg_apply (φ : LinearFlow I G) (t : ℝ) (g : G) :
    φ (-t) (φ t g) = g := by
  rw [← φ.apply_add, neg_add_cancel, φ.apply_zero]

@[simp, grind =]
theorem LinearFlow.apply_apply_neg (φ : LinearFlow I G) (t : ℝ) (g : G) :
    φ t (φ (-t) g) = g := by
  rw [← φ.apply_add, add_neg_cancel, φ.apply_zero]

/-- At each fixed time `t`, the map `g ↦ φ t g` is smooth. -/
theorem LinearFlow.contMDiff_apply (φ : LinearFlow I G) (t : ℝ) : ContMDiff I I ∞ (φ t) :=
  φ.contMDiff_eval.comp (contMDiff_const.prodMk contMDiff_id)

/-- Along each fixed group element `g`, the orbit `t ↦ φ t g` is smooth. -/
theorem LinearFlow.contMDiff_orbit (φ : LinearFlow I G) (g : G) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ ↦ φ t g) :=
  φ.contMDiff_eval.comp (contMDiff_id.prodMk contMDiff_const)

/-- Joint continuity of `(t, g) ↦ φ t g` on `ℝ × G`. -/
theorem LinearFlow.continuous_uncurry (φ : LinearFlow I G) :
    Continuous (fun p : ℝ × G ↦ φ p.1 p.2) :=
  φ.contMDiff_eval.continuous

/-- Continuity of `g ↦ φ t g` at a fixed time `t`. -/
theorem LinearFlow.continuous_apply (φ : LinearFlow I G) (t : ℝ) : Continuous (φ t) :=
  (φ.contMDiff_apply t).continuous

/-- Continuity of the orbit `t ↦ φ t g` at a fixed group element `g`. -/
theorem LinearFlow.continuous_orbit (φ : LinearFlow I G) (g : G) :
    Continuous (fun t : ℝ ↦ φ t g) :=
  (φ.contMDiff_orbit g).continuous

/-- At each time `t`, a linear flow acts on `G` as a multiplicative equivalence with inverse
`φ (-t)`. -/
def LinearFlow.mulEquiv (φ : LinearFlow I G) (t : ℝ) : G ≃* G where
  toFun := φ t
  invFun := φ (-t)
  left_inv := φ.apply_neg_apply t
  right_inv := φ.apply_apply_neg t
  map_mul' := φ.map_mul t

@[simp, grind =]
theorem LinearFlow.mulEquiv_apply (φ : LinearFlow I G) (t : ℝ) (g : G) :
    φ.mulEquiv t g = φ t g := rfl

@[simp, grind =]
theorem LinearFlow.mulEquiv_symm (φ : LinearFlow I G) (t : ℝ) :
    (φ.mulEquiv t).symm = φ.mulEquiv (-t) := by ext g; rfl

/-- At each time `t`, a linear flow acts on `G` as a topological group automorphism `G ≃ₜ* G`. -/
def LinearFlow.mulHomeomorph (φ : LinearFlow I G) (t : ℝ) : G ≃ₜ* G where
  toMulEquiv := φ.mulEquiv t
  continuous_toFun := φ.continuous_apply t
  continuous_invFun := φ.continuous_apply (-t)

@[simp, grind =]
theorem LinearFlow.mulHomeomorph_apply (φ : LinearFlow I G) (t : ℝ) (g : G) :
    φ.mulHomeomorph t g = φ t g := rfl

@[simp, grind =]
theorem LinearFlow.mulHomeomorph_symm (φ : LinearFlow I G) (t : ℝ) :
    (φ.mulHomeomorph t).symm = φ.mulHomeomorph (-t) := by ext g; rfl

/-- At each time `t`, a linear flow defines a bundled smooth monoid endomorphism of `G`. -/
def LinearFlow.contMDiffMonoidMorphism (φ : LinearFlow I G) (t : ℝ) :
    ContMDiffMonoidMorphism I I ∞ G G where
  toMonoidHom := φ.hom t
  contMDiff_toFun := φ.contMDiff_apply t

@[simp, grind =]
theorem LinearFlow.coe_contMDiffMonoidMorphism (φ : LinearFlow I G) (t : ℝ) :
    ⇑(φ.contMDiffMonoidMorphism t) = φ t := rfl

@[simp]
theorem LinearFlow.contMDiffMonoidMorphism_zero (φ : LinearFlow I G) :
    φ.contMDiffMonoidMorphism 0 = ContMDiffMonoidMorphism.id := by
  apply DFunLike.coe_injective
  funext g
  rw [φ.coe_contMDiffMonoidMorphism, ContMDiffMonoidMorphism.coe_id, id_eq, φ.apply_zero]

theorem LinearFlow.contMDiffMonoidMorphism_add (φ : LinearFlow I G) (s t : ℝ) :
    φ.contMDiffMonoidMorphism (s + t) =
      (φ.contMDiffMonoidMorphism s).comp (φ.contMDiffMonoidMorphism t) := by
  apply DFunLike.coe_injective
  funext g
  rw [φ.coe_contMDiffMonoidMorphism, ContMDiffMonoidMorphism.coe_comp, Function.comp_apply,
    φ.coe_contMDiffMonoidMorphism, φ.coe_contMDiffMonoidMorphism, φ.apply_add]

variable (I G) in
/-- The trivial (stationary) linear flow `φ_t = id_G` on any charted group `G`. -/
def LinearFlow.trivial : LinearFlow I G where
  hom _ := MonoidHom.id G
  hom_zero := rfl
  hom_add _ _ := rfl
  contMDiff_eval := contMDiff_snd

@[simp, grind =]
theorem LinearFlow.trivial_apply (t : ℝ) (g : G) :
    LinearFlow.trivial I G t g = g := rfl

end LinearFlowBasic

/-! ### Infinitesimal Lie derivation of a linear flow -/

section InfinitesimalDerivation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G]

omit [FiniteDimensional ℝ E] in
private theorem cancel_inCoordinates_one
    (ϕ : TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G)) :
    let e := trivializationAt E (TangentSpace I) (1 : G)
    (e.symmL ℝ (1 : G)).comp
      ((ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
        (1 : G) (1 : G) (1 : G) (1 : G) ϕ).comp (e.continuousLinearMapAt ℝ (1 : G))) = ϕ := by
  apply ContinuousLinearMap.ext
  intro v
  have hcancel (w : TangentSpace I (1 : G)) :
      (trivializationAt E (TangentSpace I) (1 : G)).symmL ℝ (1 : G)
        ((trivializationAt E (TangentSpace I) (1 : G)).continuousLinearMapAt ℝ (1 : G) w) = w := by
    rw [Bundle.Trivialization.symmL_continuousLinearMapAt]
    exact FiberBundle.mem_baseSet_trivializationAt' (1 : G)
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  rw [hcancel, hcancel]

omit [FiniteDimensional ℝ E] in
private theorem contDiff_mfderiv_linearFlow_one (φ : LinearFlow I G) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ (show E →L[ℝ] E from mfderiv I I (φ t) (1 : G))) := by
  rw [← contMDiff_iff_contDiff]
  intro t₀
  let e := trivializationAt E (TangentSpace I) (1 : G)
  let A : TangentSpace I (1 : G) →L[ℝ] E := e.continuousLinearMapAt ℝ (1 : G)
  let B : E →L[ℝ] TangentSpace I (1 : G) := e.symmL ℝ (1 : G)
  let Amodel : E →L[ℝ] E := A
  let Bmodel : E →L[ℝ] E := B
  let f : ℝ → G → G := fun t g ↦ φ t g
  let c : ℝ → G := fun _ ↦ 1
  have hf : CMDiffAt ∞ (Function.uncurry f) (t₀, c t₀) := φ.contMDiff_eval.contMDiffAt
  have h := hf.mfderiv (m := ∞) f c contMDiffAt_const (le_refl ∞)
  have hfc : (fun s ↦ f s (c s)) = c := funext fun s ↦ φ.map_one s
  rw [hfc] at h
  have h' := (contMDiffAt_const (c := Bmodel)).clm_comp
    (h.clm_comp (contMDiffAt_const (c := Amodel)))
  convert h' using 1
  funext s
  change (mfderiv I I (f s) (1 : G) : E →L[ℝ] E) =
    Bmodel.comp
      ((ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
        (1 : G) (1 : G) (1 : G) (1 : G) (mfderiv I I (f s) (1 : G))).comp Amodel)
  exact (cancel_inCoordinates_one (ϕ := mfderiv I I (f s) (1 : G))).symm

/-- The continuous linear endomorphism on `LeftInvariantDerivation I G` induced by `lieMap` of the
flow at time `t`. -/
def LinearFlow.lieMapCLM (φ : LinearFlow I G) (t : ℝ) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G :=
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  LinearMap.toContinuousLinearMap (lieMap (φ.contMDiffMonoidMorphism t)).toLinearMap

@[simp]
theorem LinearFlow.lieMapCLM_apply (φ : LinearFlow I G) (t : ℝ)
    (X : LeftInvariantDerivation I G) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    φ.lieMapCLM t X = lieMap (φ.contMDiffMonoidMorphism t) X := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  exact LinearMap.coe_toContinuousLinearMap'
    (lieMap (φ.contMDiffMonoidMorphism t)).toLinearMap ▸ rfl

@[simp]
theorem LinearFlow.lieMapCLM_zero (φ : LinearFlow I G) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    φ.lieMapCLM 0 = 1 := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  apply ContinuousLinearMap.ext
  intro X
  rw [φ.lieMapCLM_apply, φ.contMDiffMonoidMorphism_zero, lieMap_id]
  rfl

theorem LinearFlow.lieMapCLM_add (φ : LinearFlow I G) (s t : ℝ) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    φ.lieMapCLM (s + t) = φ.lieMapCLM s * φ.lieMapCLM t := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  apply ContinuousLinearMap.ext
  intro X
  rw [φ.lieMapCLM_apply, φ.contMDiffMonoidMorphism_add, lieMap_comp, LieHom.comp_apply,
    mul_apply_eq_comp, φ.lieMapCLM_apply, φ.lieMapCLM_apply]

/-- Smoothness in `t` of the operator-valued differential `t ↦ φ.lieMapCLM t`. -/
theorem LinearFlow.contDiff_lieMapCLM (φ : LinearFlow I G) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    ContDiff ℝ ∞ φ.lieMapCLM := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  dsimp only
  let eIso := (leftInvariantDerivationLinearIsometryEquivModelVectorSpace
    (I := I) (G := G)).toContinuousLinearEquiv
  have hEq : φ.lieMapCLM = fun t : ℝ ↦
      eIso.symm.conjContinuousAlgEquiv (show E →L[ℝ] E from mfderiv I I (φ t) (1 : G)) := by
    funext t
    apply ContinuousLinearMap.ext
    intro X
    rw [φ.lieMapCLM_apply, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply]
    apply eIso.injective
    rw [eIso.apply_symm_apply, eIso.symm_symm]
    exact leftInvariantDerivationLinearIsometryEquivModelVectorSpace_lieMap
      (φ.contMDiffMonoidMorphism t) X
  rw [hEq]
  exact eIso.symm.conjContinuousAlgEquiv.toContinuousLinearEquiv.contDiff.comp
    (contDiff_mfderiv_linearFlow_one φ)

private noncomputable def lieMapUnitHom (φ : LinearFlow I G) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    ContinuousMonoidHom (Multiplicative ℝ)
      (LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G)ˣ :=
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  { toFun := fun t ↦
      { val := φ.lieMapCLM t.toAdd
        inv := φ.lieMapCLM (-t.toAdd)
        val_inv := by rw [← φ.lieMapCLM_add, add_neg_cancel, φ.lieMapCLM_zero]
        inv_val := by rw [← φ.lieMapCLM_add, neg_add_cancel, φ.lieMapCLM_zero] }
    map_one' := by ext1; exact φ.lieMapCLM_zero
    map_mul' := fun s t ↦ by ext1; exact φ.lieMapCLM_add s.toAdd t.toAdd
    continuous_toFun := Units.continuous_iff.mpr
      ⟨φ.contDiff_lieMapCLM.continuous.comp continuous_toAdd,
        φ.contDiff_lieMapCLM.continuous.comp continuous_toAdd.neg⟩ }

private theorem lieMapUnitHom_val_apply (φ : LinearFlow I G) (t : ℝ) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    ((lieMapUnitHom φ (Multiplicative.ofAdd t)) :
      LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G) = φ.lieMapCLM t := rfl

private theorem continuous_lieBracket_leftInvariantDerivation :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    ∃ B : LeftInvariantDerivation I G →L[ℝ]
        LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G,
      ∀ X Y, B X Y = ⁅X, Y⁆ := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let b0 : LeftInvariantDerivation I G →ₗ[ℝ]
      LeftInvariantDerivation I G →ₗ[ℝ] LeftInvariantDerivation I G :=
    { toFun := fun X ↦
        { toFun := fun Y ↦ ⁅X, Y⁆
          map_add' := fun Y Z ↦ lie_add X Y Z
          map_smul' := fun c Y ↦ lie_smul c X Y }
      map_add' := fun X Y ↦ LinearMap.ext fun Z ↦ add_lie X Y Z
      map_smul' := fun c X ↦ LinearMap.ext fun Z ↦ smul_lie c X Z }
  let b1 : LeftInvariantDerivation I G →ₗ[ℝ]
      LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G :=
    (LinearMap.toContinuousLinearMap :
      (LeftInvariantDerivation I G →ₗ[ℝ] LeftInvariantDerivation I G) ≃ₗ[ℝ]
        (LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G)).toLinearMap.comp b0
  exact ⟨LinearMap.toContinuousLinearMap b1, fun X Y ↦ by simp [b1, b0]⟩

/-- The bounded operator generator `d/dt|_{t = 0} d(φ_t)_e` of a linear flow on the Lie algebra
`LeftInvariantDerivation I G`. -/
def LinearFlow.derivationCLM (φ : LinearFlow I G) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G :=
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  deriv φ.lieMapCLM 0

/-- The bounded operator `φ.derivationCLM` is the unique operator `D` whose exponential describes
`φ.lieMapCLM t = exp (t • D)` for all `t : ℝ`. -/
theorem LinearFlow.lieMapCLM_eq_exp_smul_derivationCLM (φ : LinearFlow I G) (t : ℝ) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    φ.lieMapCLM t = NormedSpace.exp (t • φ.derivationCLM) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let _ : CompleteSpace (LeftInvariantDerivation I G) := FiniteDimensional.completeSpace ℝ _
  have hdiff : DifferentiableAt ℝ φ.lieMapCLM 0 :=
    (φ.contDiff_lieMapCLM.differentiable (by simp)).differentiableAt
  have heq := TauCeti.continuousMonoidHom_eq_expUnitHom_of_hasDerivAt
    (lieMapUnitHom φ) φ.derivationCLM hdiff.hasDerivAt
  have ht := congrArg (fun f ↦ ((f (Multiplicative.ofAdd t)) :
    LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G)) heq
  rw [lieMapUnitHom_val_apply, TauCeti.expUnitHom_apply, TauCeti.expUnit_coe] at ht
  exact ht

/-- Pointwise derivative at `t = 0` of `t ↦ lieMap (φ.contMDiffMonoidMorphism t) Y`. -/
theorem LinearFlow.hasDerivAt_lieMap_zero (φ : LinearFlow I G)
    (Y : LeftInvariantDerivation I G) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    HasDerivAt (fun t : ℝ ↦ lieMap (φ.contMDiffMonoidMorphism t) Y)
      (φ.derivationCLM Y) 0 := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let _ : CompleteSpace (LeftInvariantDerivation I G) := FiniteDimensional.completeSpace ℝ _
  have h0 : HasDerivAt φ.lieMapCLM φ.derivationCLM 0 :=
    ((φ.contDiff_lieMapCLM.differentiable (by simp)).differentiableAt).hasDerivAt
  simpa only [φ.lieMapCLM_apply, map_zero, add_zero] using h0.clm_apply (hasDerivAt_const (0 : ℝ) Y)

/-- The infinitesimal generator of a linear flow `φ` is a Lie derivation
`𝒟 ∈ Der(𝔤)` on `𝔤 = LeftInvariantDerivation I G`. -/
def LinearFlow.derivation (φ : LinearFlow I G) :
    LieDerivation ℝ (LeftInvariantDerivation I G) (LeftInvariantDerivation I G) where
  toLinearMap :=
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    φ.derivationCLM.toLinearMap
  leibniz' X Y := by
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    dsimp only
    obtain ⟨B, hB⟩ := continuous_lieBracket_leftInvariantDerivation (I := I) (G := G)
    have hLHS : HasDerivAt (fun t : ℝ ↦ lieMap (φ.contMDiffMonoidMorphism t) ⁅X, Y⁆)
        (φ.derivationCLM ⁅X, Y⁆) 0 := φ.hasDerivAt_lieMap_zero ⁅X, Y⁆
    have hRHS : HasDerivAt
        (fun t : ℝ ↦ B (lieMap (φ.contMDiffMonoidMorphism t) X)
          (lieMap (φ.contMDiffMonoidMorphism t) Y))
        (B (lieMap (φ.contMDiffMonoidMorphism 0) X) (φ.derivationCLM Y) +
          B (φ.derivationCLM X) (lieMap (φ.contMDiffMonoidMorphism 0) Y)) 0 :=
      B.hasDerivAt_of_bilinear (fun _ ↦ φ.hasDerivAt_lieMap_zero X)
        (fun _ ↦ φ.hasDerivAt_lieMap_zero Y)
    have hfun : (fun t : ℝ ↦ B (lieMap (φ.contMDiffMonoidMorphism t) X)
          (lieMap (φ.contMDiffMonoidMorphism t) Y)) =
        fun t : ℝ ↦ lieMap (φ.contMDiffMonoidMorphism t) ⁅X, Y⁆ := by
      funext t; rw [hB, ← LieHom.map_lie]
    rw [hfun] at hRHS
    have heq := hLHS.unique hRHS
    rw [φ.contMDiffMonoidMorphism_zero, lieMap_id, hB, hB] at heq
    change φ.derivationCLM ⁅X, Y⁆ = ⁅X, φ.derivationCLM Y⁆ - ⁅Y, φ.derivationCLM X⁆
    rw [heq]
    change ⁅X, φ.derivationCLM Y⁆ + ⁅φ.derivationCLM X, Y⁆ =
      ⁅X, φ.derivationCLM Y⁆ - ⁅Y, φ.derivationCLM X⁆
    rw [← lie_skew (φ.derivationCLM X) Y, ← sub_eq_add_neg]

theorem LinearFlow.derivation_apply_eq_derivationCLM (φ : LinearFlow I G)
    (X : LeftInvariantDerivation I G) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    φ.derivation X = φ.derivationCLM X := rfl

/-- Exponential differential formula `d(φ_t)_e = e^{t 𝒟}` on `LeftInvariantDerivation I G`. -/
theorem LinearFlow.lieMap_eq_exp_smul_derivation (φ : LinearFlow I G) (t : ℝ)
    (Y : LeftInvariantDerivation I G) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    lieMap (φ.contMDiffMonoidMorphism t) Y = NormedSpace.exp (t • φ.derivationCLM) Y := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  rw [← φ.lieMapCLM_apply, φ.lieMapCLM_eq_exp_smul_derivationCLM]

/-- Uniqueness of the Lie derivation `𝒟` satisfying `d(φ_t)_e = e^{t 𝒟}` for every `t ∈ ℝ`. -/
theorem LinearFlow.existsUnique_derivation_lieMap_eq_exp (φ : LinearFlow I G) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
      finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
    ∃! D : LieDerivation ℝ (LeftInvariantDerivation I G) (LeftInvariantDerivation I G),
      ∀ (t : ℝ) (Y : LeftInvariantDerivation I G),
        lieMap (φ.contMDiffMonoidMorphism t) Y =
          NormedSpace.exp (t • LinearMap.toContinuousLinearMap D.toLinearMap) Y := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let _ : CompleteSpace (LeftInvariantDerivation I G) := FiniteDimensional.completeSpace ℝ _
  refine ⟨φ.derivation, fun t Y ↦ ?_, fun D hD ↦ ?_⟩
  · have hCLM : LinearMap.toContinuousLinearMap φ.derivation.toLinearMap = φ.derivationCLM := by
      apply ContinuousLinearMap.ext
      intro Z
      rw [LinearMap.coe_toContinuousLinearMap', LieDerivation.coeFn_coe]
      exact φ.derivation_apply_eq_derivationCLM Z
    rw [hCLM]
    exact φ.lieMap_eq_exp_smul_derivation t Y
  · have hexp : ∀ t : ℝ,
        NormedSpace.exp (t • LinearMap.toContinuousLinearMap D.toLinearMap) =
          NormedSpace.exp (t • φ.derivationCLM) := fun t ↦ by
      apply ContinuousLinearMap.ext
      intro Y
      rw [← hD t Y, φ.lieMap_eq_exp_smul_derivation t Y]
    have hCLM := TauCeti.eq_of_forall_exp_smul_eq
      (R := LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G) hexp
    apply LieDerivation.ext
    intro Y
    have hY := congrArg (fun L : LeftInvariantDerivation I G →L[ℝ]
      LeftInvariantDerivation I G ↦ L Y) hCLM
    rw [LinearMap.coe_toContinuousLinearMap', LieDerivation.coeFn_coe] at hY
    exact hY.trans (φ.derivation_apply_eq_derivationCLM Y).symm

end InfinitesimalDerivation

/-! ### Canonical coset projections and observability -/

section ObservabilityDefs

/-- Canonical projection from a group `G` onto the right-coset homogeneous space
`Quotient (QuotientGroup.rightRel K)` of a subgroup `K ≤ G`. -/
def cosetProj {G : Type*} [Group G] (K : Subgroup G) (g : G) :
    Quotient (QuotientGroup.rightRel K) :=
  Quotient.mk (QuotientGroup.rightRel K) g

theorem cosetProj_def {G : Type*} [Group G] (K : Subgroup G) (g : G) :
    cosetProj K g = Quotient.mk (QuotientGroup.rightRel K) g := rfl

/-- Two group elements have the same right-coset projection modulo `K` if and only if
`x₁ * x₂⁻¹ ∈ K`. -/
@[simp, grind =]
theorem cosetProj_eq_iff {G : Type*} [Group G] {K : Subgroup G} {x₁ x₂ : G} :
    cosetProj K x₁ = cosetProj K x₂ ↔ x₁ * x₂⁻¹ ∈ K := by
  rw [cosetProj_def, cosetProj_def, Quotient.eq, QuotientGroup.rightRel_apply]
  exact ⟨fun h ↦ by simpa [mul_inv_rev] using K.inv_mem h,
    fun h ↦ by simpa [mul_inv_rev] using K.inv_mem h⟩

theorem cosetProj_ne_iff {G : Type*} [Group G] {K : Subgroup G} {x₁ x₂ : G} :
    cosetProj K x₁ ≠ cosetProj K x₂ ↔ x₁ * x₂⁻¹ ∉ K :=
  cosetProj_eq_iff.not

theorem cosetProj_eq_one_iff {G : Type*} [Group G] {K : Subgroup G} {g : G} :
    cosetProj K g = cosetProj K 1 ↔ g ∈ K := by
  simp [cosetProj_eq_iff]

/-- Right-translating both states by the same group element `c` preserves equality of right-coset
projections modulo `K`. -/
@[grind =]
theorem cosetProj_mul_right_eq_iff {G : Type*} [Group G] (K : Subgroup G) (x₁ x₂ c : G) :
    cosetProj K (x₁ * c) = cosetProj K (x₂ * c) ↔ cosetProj K x₁ = cosetProj K x₂ := by
  rw [cosetProj_eq_iff, cosetProj_eq_iff, mul_inv_rev, mul_assoc, mul_inv_cancel_left]

/-- For a normal subgroup `K`, equality under `cosetProj K` agrees with equality in the quotient
group `G ⧸ K`. -/
theorem cosetProj_eq_iff_quotientGroup_eq {G : Type*} [Group G] {K : Subgroup G} [hN : K.Normal]
    {x₁ x₂ : G} :
    cosetProj K x₁ = cosetProj K x₂ ↔ (x₁ : G ⧸ K) = (x₂ : G ⧸ K) := by
  rw [cosetProj_eq_iff, QuotientGroup.eq]
  constructor
  · intro h
    have hc : x₁⁻¹ * (x₁ * x₂⁻¹) * (x₁⁻¹)⁻¹ ∈ K := hN.conj_mem (x₁ * x₂⁻¹) h x₁⁻¹
    have hinv : x₂⁻¹ * x₁ ∈ K := by simpa [mul_assoc] using hc
    simpa [mul_inv_rev] using K.inv_mem hinv
  · intro h
    have hc : x₁ * (x₁⁻¹ * x₂) * x₁⁻¹ ∈ K := hN.conj_mem (x₁⁻¹ * x₂) h x₁
    have hinv : x₂ * x₁⁻¹ ∈ K := by simpa [mul_assoc] using hc
    simpa [mul_inv_rev] using K.inv_mem hinv

/-- For a group homomorphism `h : G →* H'`, equality under `cosetProj h.ker` agrees with equality
of the output values under `h`. -/
theorem cosetProj_ker_eq_iff {G H' : Type*} [Group G] [Group H'] (h : G →* H') {x₁ x₂ : G} :
    cosetProj h.ker x₁ = cosetProj h.ker x₂ ↔ h x₁ = h x₂ := by
  rw [cosetProj_eq_iff, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- A linear flow `φ` is observable at `x₁` modulo `K` if every `x₂ ≠ x₁` in `G` is separated from
`x₁` by `cosetProj K` at some nonnegative time `t ≥ 0`. -/
def LinearFlow.IsObservableAt (φ : LinearFlow I G) (K : Subgroup G) (x₁ : G) : Prop :=
  ∀ x₂ : G, x₂ ≠ x₁ → ∃ t : ℝ, 0 ≤ t ∧ cosetProj K (φ t x₁) ≠ cosetProj K (φ t x₂)

theorem LinearFlow.isObservableAt_def (φ : LinearFlow I G) (K : Subgroup G) (x₁ : G) :
    φ.IsObservableAt K x₁ =
      ∀ x₂ : G, x₂ ≠ x₁ → ∃ t : ℝ, 0 ≤ t ∧ cosetProj K (φ t x₁) ≠ cosetProj K (φ t x₂) := rfl

@[simp, grind =]
theorem LinearFlow.isObservableAt_iff (φ : LinearFlow I G) (K : Subgroup G) (x₁ : G) :
    φ.IsObservableAt K x₁ ↔
      ∀ x₂ : G, x₂ ≠ x₁ → ∃ t : ℝ, 0 ≤ t ∧ φ t (x₁ * x₂⁻¹) ∉ K := by
  simp only [LinearFlow.isObservableAt_def, cosetProj_ne_iff, ← φ.map_inv, ← φ.map_mul]

/-- A linear flow `φ` is locally observable at `x₁` modulo `K` if there exists a neighborhood `U`
of `x₁` such that every `x₂ ∈ U` with `x₂ ≠ x₁` is separated from `x₁` by `cosetProj K` at some
nonnegative time `t ≥ 0`. -/
def LinearFlow.IsLocallyObservableAt (φ : LinearFlow I G) (K : Subgroup G) (x₁ : G) : Prop :=
  ∃ U ∈ 𝓝 x₁, ∀ x₂ ∈ U, x₂ ≠ x₁ →
    ∃ t : ℝ, 0 ≤ t ∧ cosetProj K (φ t x₁) ≠ cosetProj K (φ t x₂)

theorem LinearFlow.isLocallyObservableAt_def (φ : LinearFlow I G) (K : Subgroup G) (x₁ : G) :
    φ.IsLocallyObservableAt K x₁ =
      ∃ U ∈ 𝓝 x₁, ∀ x₂ ∈ U, x₂ ≠ x₁ →
        ∃ t : ℝ, 0 ≤ t ∧ cosetProj K (φ t x₁) ≠ cosetProj K (φ t x₂) := rfl

@[simp, grind =]
theorem LinearFlow.isLocallyObservableAt_iff (φ : LinearFlow I G) (K : Subgroup G) (x₁ : G) :
    φ.IsLocallyObservableAt K x₁ ↔
      ∃ U ∈ 𝓝 x₁, ∀ x₂ ∈ U, x₂ ≠ x₁ → ∃ t : ℝ, 0 ≤ t ∧ φ t (x₁ * x₂⁻¹) ∉ K := by
  simp only [LinearFlow.isLocallyObservableAt_def, cosetProj_ne_iff, ← φ.map_inv, ← φ.map_mul]

/-- Global observability of a linear flow `φ` modulo `K`: observability at every state `x₁ ∈ G`. -/
def LinearFlow.IsObservable (φ : LinearFlow I G) (K : Subgroup G) : Prop :=
  ∀ x₁ : G, φ.IsObservableAt K x₁

theorem LinearFlow.isObservable_def (φ : LinearFlow I G) (K : Subgroup G) :
    φ.IsObservable K = ∀ x₁ : G, φ.IsObservableAt K x₁ := rfl

theorem LinearFlow.isObservable_iff (φ : LinearFlow I G) (K : Subgroup G) :
    φ.IsObservable K ↔ ∀ x₁ : G, φ.IsObservableAt K x₁ := Iff.rfl

/-- Local observability of a linear flow `φ` modulo `K`: local observability at every state
`x₁ ∈ G`. -/
def LinearFlow.IsLocallyObservable (φ : LinearFlow I G) (K : Subgroup G) : Prop :=
  ∀ x₁ : G, φ.IsLocallyObservableAt K x₁

theorem LinearFlow.isLocallyObservable_def (φ : LinearFlow I G) (K : Subgroup G) :
    φ.IsLocallyObservable K = ∀ x₁ : G, φ.IsLocallyObservableAt K x₁ := rfl

theorem LinearFlow.isLocallyObservable_iff (φ : LinearFlow I G) (K : Subgroup G) :
    φ.IsLocallyObservable K ↔ ∀ x₁ : G, φ.IsLocallyObservableAt K x₁ := Iff.rfl

/-- Observability at `x₁` implies local observability at `x₁`. -/
theorem LinearFlow.IsObservableAt.isLocallyObservableAt {φ : LinearFlow I G} {K : Subgroup G}
    {x₁ : G} (h : φ.IsObservableAt K x₁) : φ.IsLocallyObservableAt K x₁ :=
  ⟨Set.univ, Filter.univ_mem, fun x₂ _ hx₂ ↦ h x₂ hx₂⟩

/-- Global observability implies local observability everywhere on `G`. -/
theorem LinearFlow.IsObservable.isLocallyObservable {φ : LinearFlow I G} {K : Subgroup G}
    (h : φ.IsObservable K) : φ.IsLocallyObservable K :=
  fun x₁ ↦ (h x₁).isLocallyObservableAt

end ObservabilityDefs

/-! ### Indistinguishability subgroups, fixed points, and translation invariance -/

section SubgroupsAndTranslation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- Two states `g₁, g₂ ∈ G` are forward-indistinguishable under `(φ, cosetProj K)` if
`φ t (g₁ * g₂⁻¹) ∈ K` for all `t ≥ 0`. -/
def LinearFlow.Indistinguishable (φ : LinearFlow I G) (K : Subgroup G) (g₁ g₂ : G) : Prop :=
  ∀ t : ℝ, 0 ≤ t → φ t (g₁ * g₂⁻¹) ∈ K

@[simp, grind =]
theorem LinearFlow.indistinguishable_iff (φ : LinearFlow I G) (K : Subgroup G) (g₁ g₂ : G) :
    φ.Indistinguishable K g₁ g₂ ↔ ∀ t : ℝ, 0 ≤ t → φ t (g₁ * g₂⁻¹) ∈ K := Iff.rfl

/-- Forward indistinguishability agrees with agreement of projected forward trajectories
`cosetProj K (φ t g₁) = cosetProj K (φ t g₂)` for all `t ≥ 0`. -/
theorem LinearFlow.indistinguishable_iff_forall_cosetProj_eq (φ : LinearFlow I G) (K : Subgroup G)
    (g₁ g₂ : G) :
    φ.Indistinguishable K g₁ g₂ ↔
      ∀ t : ℝ, 0 ≤ t → cosetProj K (φ t g₁) = cosetProj K (φ t g₂) := by
  simp only [LinearFlow.indistinguishable_iff, cosetProj_eq_iff, ← φ.map_inv, ← φ.map_mul]

/-- Along any right-translated control trajectory `g ↦ φ t g * c t` (such as
`φ(g, u, t) = φ_t(g) φ(1, u, t)`), two initial states produce identical projected outputs modulo
`K` for all `t ≥ 0` if and only if they are indistinguishable under `(φ, cosetProj K)`. -/
theorem LinearFlow.indistinguishable_iff_forall_mul_right_cosetProj_eq (φ : LinearFlow I G)
    (K : Subgroup G) (c : ℝ → G) (g₁ g₂ : G) :
    φ.Indistinguishable K g₁ g₂ ↔
      ∀ t : ℝ, 0 ≤ t → cosetProj K (φ t g₁ * c t) = cosetProj K (φ t g₂ * c t) := by
  simp only [φ.indistinguishable_iff_forall_cosetProj_eq, cosetProj_mul_right_eq_iff]

/-- The two-sided indistinguishability subgroup `I = {g ∈ G | ∀ t : ℝ, φ t g ∈ K}`. -/
def LinearFlow.indistinguishableSubgroup (φ : LinearFlow I G) (K : Subgroup G) : Subgroup G where
  carrier := {g : G | ∀ t : ℝ, φ t g ∈ K}
  one_mem' t := by rw [φ.map_one]; exact K.one_mem
  mul_mem' {a b} ha hb t := by rw [φ.map_mul]; exact K.mul_mem (ha t) (hb t)
  inv_mem' {a} ha t := by rw [φ.map_inv]; exact K.inv_mem (ha t)

@[simp, grind =]
theorem LinearFlow.mem_indistinguishableSubgroup (φ : LinearFlow I G) (K : Subgroup G) {g : G} :
    g ∈ φ.indistinguishableSubgroup K ↔ ∀ t : ℝ, φ t g ∈ K := Iff.rfl

/-- The forward indistinguishability subgroup `I⁺ = {g ∈ G | ∀ t ≥ 0, φ t g ∈ K}`. -/
def LinearFlow.forwardIndistinguishableSubgroup (φ : LinearFlow I G) (K : Subgroup G) :
    Subgroup G where
  carrier := {g : G | ∀ t : ℝ, 0 ≤ t → φ t g ∈ K}
  one_mem' t _ := by rw [φ.map_one]; exact K.one_mem
  mul_mem' {a b} ha hb t ht := by rw [φ.map_mul]; exact K.mul_mem (ha t ht) (hb t ht)
  inv_mem' {a} ha t ht := by rw [φ.map_inv]; exact K.inv_mem (ha t ht)

@[simp, grind =]
theorem LinearFlow.mem_forwardIndistinguishableSubgroup (φ : LinearFlow I G) (K : Subgroup G)
    {g : G} :
    g ∈ φ.forwardIndistinguishableSubgroup K ↔ ∀ t : ℝ, 0 ≤ t → φ t g ∈ K := Iff.rfl

/-- The subgroup `Fix(φ) = {g ∈ G | ∀ t : ℝ, φ t g = g}` of fixed points of the linear flow `φ`. -/
def LinearFlow.fixedSubgroup (φ : LinearFlow I G) : Subgroup G where
  carrier := {g : G | ∀ t : ℝ, φ t g = g}
  one_mem' := φ.map_one
  mul_mem' {a b} ha hb t := by rw [φ.map_mul, ha t, hb t]
  inv_mem' {a} ha t := by rw [φ.map_inv, ha t]

@[simp, grind =]
theorem LinearFlow.mem_fixedSubgroup (φ : LinearFlow I G) {g : G} :
    g ∈ φ.fixedSubgroup ↔ ∀ t : ℝ, φ t g = g := Iff.rfl

/-- Every fixed point in `K` belongs to `indistinguishableSubgroup K`. -/
theorem LinearFlow.fixedSubgroup_inf_le_indistinguishableSubgroup (φ : LinearFlow I G)
    (K : Subgroup G) :
    φ.fixedSubgroup ⊓ K ≤ φ.indistinguishableSubgroup K := by
  intro g hg t
  rw [(φ.mem_fixedSubgroup.mp hg.1) t]
  exact hg.2

/-- `indistinguishableSubgroup K` is always contained in `forwardIndistinguishableSubgroup K`. -/
theorem LinearFlow.indistinguishableSubgroup_le_forwardIndistinguishableSubgroup
    (φ : LinearFlow I G) (K : Subgroup G) :
    φ.indistinguishableSubgroup K ≤ φ.forwardIndistinguishableSubgroup K :=
  fun _ hg t _ ↦ hg t

/-- `indistinguishableSubgroup K` is invariant under `φ s` for every `s ∈ ℝ`. -/
theorem LinearFlow.apply_mem_indistinguishableSubgroup_iff (φ : LinearFlow I G) (K : Subgroup G)
    (s : ℝ) {g : G} :
    φ s g ∈ φ.indistinguishableSubgroup K ↔ g ∈ φ.indistinguishableSubgroup K := by
  rw [φ.mem_indistinguishableSubgroup, φ.mem_indistinguishableSubgroup]
  refine ⟨fun h t ↦ ?_, fun h t ↦ ?_⟩
  · have ht := h (t - s); rwa [← φ.apply_add, sub_add_cancel] at ht
  · rw [← φ.apply_add]; exact h (t + s)

/-- `forwardIndistinguishableSubgroup K` is forward-invariant under `φ s` for every `s ≥ 0`. -/
theorem LinearFlow.apply_mem_forwardIndistinguishableSubgroup (φ : LinearFlow I G) (K : Subgroup G)
    {s : ℝ} (hs : 0 ≤ s) {g : G} (hg : g ∈ φ.forwardIndistinguishableSubgroup K) :
    φ s g ∈ φ.forwardIndistinguishableSubgroup K := fun t ht ↦ by
  rw [← φ.apply_add]
  exact hg (t + s) (add_nonneg ht hs)

/-- If `K` is closed in `G`, then `indistinguishableSubgroup K` is closed in `G`. -/
theorem LinearFlow.isClosed_indistinguishableSubgroup (φ : LinearFlow I G) {K : Subgroup G}
    (hK : IsClosed (K : Set G)) :
    IsClosed (φ.indistinguishableSubgroup K : Set G) := by
  have hset : (φ.indistinguishableSubgroup K : Set G) = ⋂ t : ℝ, (φ t) ⁻¹' (K : Set G) := by
    ext g
    simp only [SetLike.mem_coe, φ.mem_indistinguishableSubgroup, mem_iInter, mem_preimage]
  rw [hset]
  exact isClosed_iInter fun t ↦ hK.preimage (φ.continuous_apply t)

/-- If `K` is closed in `G`, then `forwardIndistinguishableSubgroup K` is closed in `G`. -/
theorem LinearFlow.isClosed_forwardIndistinguishableSubgroup (φ : LinearFlow I G) {K : Subgroup G}
    (hK : IsClosed (K : Set G)) :
    IsClosed (φ.forwardIndistinguishableSubgroup K : Set G) := by
  have hset : (φ.forwardIndistinguishableSubgroup K : Set G) =
      ⋂ t : {t : ℝ // 0 ≤ t}, (φ t.1) ⁻¹' (K : Set G) := by
    ext g
    simp only [SetLike.mem_coe, φ.mem_forwardIndistinguishableSubgroup, Subtype.forall,
      mem_iInter, mem_preimage]
  rw [hset]
  exact isClosed_iInter fun t ↦ hK.preimage (φ.continuous_apply t.1)

/-- If `K` is a normal subgroup of `G`, then `indistinguishableSubgroup K` is a normal subgroup of
`G`. -/
instance LinearFlow.normal_indistinguishableSubgroup (φ : LinearFlow I G) (K : Subgroup G)
    [hN : K.Normal] : (φ.indistinguishableSubgroup K).Normal where
  conj_mem x hx g t := by
    rw [φ.map_mul, φ.map_mul, φ.map_inv]
    exact hN.conj_mem (φ t x) (hx t) (φ t g)

/-- Observability at `x₁` holds if and only if `forwardIndistinguishableSubgroup K` is trivial. -/
theorem LinearFlow.isObservableAt_iff_forwardIndistinguishableSubgroup_eq_bot
    (φ : LinearFlow I G) (K : Subgroup G) (x₁ : G) :
    φ.IsObservableAt K x₁ ↔ φ.forwardIndistinguishableSubgroup K = ⊥ := by
  rw [LinearFlow.isObservableAt_iff, Subgroup.eq_bot_iff_forall]
  constructor
  · intro h g hg
    by_contra hg1
    have hx₂ : g⁻¹ * x₁ ≠ x₁ := fun heq ↦
      hg1 (inv_eq_one.mp (mul_right_cancel (heq.trans (one_mul x₁).symm)))
    obtain ⟨t, ht, hnot⟩ := h (g⁻¹ * x₁) hx₂
    have hprod : x₁ * (g⁻¹ * x₁)⁻¹ = g := by rw [mul_inv_rev, inv_inv, mul_inv_cancel_left]
    rw [hprod] at hnot
    exact hnot (hg t ht)
  · intro h x₂ hx₂
    by_contra! hall
    exact hx₂ (mul_inv_eq_one.mp (h _ hall)).symm

/-- Global observability holds if and only if `forwardIndistinguishableSubgroup K` is trivial. -/
theorem LinearFlow.isObservable_iff_forwardIndistinguishableSubgroup_eq_bot
    (φ : LinearFlow I G) (K : Subgroup G) :
    φ.IsObservable K ↔ φ.forwardIndistinguishableSubgroup K = ⊥ :=
  ⟨fun h ↦ (φ.isObservableAt_iff_forwardIndistinguishableSubgroup_eq_bot K 1).mp (h 1),
    fun h x₁ ↦ (φ.isObservableAt_iff_forwardIndistinguishableSubgroup_eq_bot K x₁).mpr h⟩

/-- Global observability is equivalent to observability at the identity `1 ∈ G`. -/
theorem LinearFlow.isObservable_iff_isObservableAt_one (φ : LinearFlow I G) (K : Subgroup G) :
    φ.IsObservable K ↔ φ.IsObservableAt K 1 := by
  rw [φ.isObservable_iff_forwardIndistinguishableSubgroup_eq_bot,
    φ.isObservableAt_iff_forwardIndistinguishableSubgroup_eq_bot]

/-- On a Lie group, local observability at any state `x₁` is equivalent to local observability at
the identity `1`. -/
theorem LinearFlow.isLocallyObservableAt_iff_one [LieGroup I ∞ G] (φ : LinearFlow I G)
    (K : Subgroup G) (x₁ : G) :
    φ.IsLocallyObservableAt K x₁ ↔ φ.IsLocallyObservableAt K 1 := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  rw [LinearFlow.isLocallyObservableAt_iff, LinearFlow.isLocallyObservableAt_iff]
  constructor
  · rintro ⟨U, hU, hsep⟩
    have hU' : U ∈ 𝓝 ((1 : G) * x₁) := by rw [one_mul]; exact hU
    refine ⟨(fun g : G ↦ g * x₁) ⁻¹' U,
      (continuous_id.mul continuous_const).continuousAt.preimage_mem_nhds hU',
      fun g hgU hg1 ↦ ?_⟩
    have hx₂ : g * x₁ ≠ x₁ := fun heq ↦
      hg1 (mul_right_cancel (heq.trans (one_mul x₁).symm))
    obtain ⟨t, ht, hnot⟩ := hsep (g * x₁) hgU hx₂
    have hprod : x₁ * (g * x₁)⁻¹ = 1 * g⁻¹ := by
      rw [mul_inv_rev, mul_inv_cancel_left, one_mul]
    rw [hprod] at hnot
    exact ⟨t, ht, hnot⟩
  · rintro ⟨V, hV, hsep⟩
    have hV' : V ∈ 𝓝 ((x₁ * x₁⁻¹)⁻¹) := by rw [mul_inv_cancel, inv_one]; exact hV
    refine ⟨(fun x₂ : G ↦ (x₁ * x₂⁻¹)⁻¹) ⁻¹' V,
      (continuous_const.mul continuous_inv).inv.continuousAt.preimage_mem_nhds hV',
      fun x₂ hx₂V hx₂ ↦ ?_⟩
    have hne1 : (x₁ * x₂⁻¹)⁻¹ ≠ 1 :=
      inv_ne_one.mpr fun heq ↦ hx₂ (mul_inv_eq_one.mp heq).symm
    obtain ⟨t, ht, hnot⟩ := hsep (x₁ * x₂⁻¹)⁻¹ hx₂V hne1
    rw [one_mul, inv_inv] at hnot
    exact ⟨t, ht, hnot⟩

/-- On a Lie group, local observability everywhere is equivalent to local observability at `1`. -/
theorem LinearFlow.isLocallyObservable_iff_isLocallyObservableAt_one [LieGroup I ∞ G]
    (φ : LinearFlow I G) (K : Subgroup G) :
    φ.IsLocallyObservable K ↔ φ.IsLocallyObservableAt K 1 :=
  ⟨fun h ↦ h 1, fun h x₁ ↦ (φ.isLocallyObservableAt_iff_one K x₁).mpr h⟩

end SubgroupsAndTranslation

/-! ### Equality `I⁺ = I` and Ayala–Hacibekiroglu observability characterization -/

section AyalaHacibekiroglu

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G]

private theorem hasDerivAt_exp_smul_pow_apply {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (A : F →L[ℝ] F) (X : F) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (A ^ k) (NormedSpace.exp (s • A) X))
      ((A ^ (k + 1)) (NormedSpace.exp (t • A) X)) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) X)
      (A (NormedSpace.exp (t • A) X)) t := by
    simpa [mul_apply_eq_comp] using
      (hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t X)
  have hcomp := (A ^ k).hasFDerivAt.comp_hasDerivAt t hexp
  have hpow : (A ^ k) (A (NormedSpace.exp (t • A) X)) =
      (A ^ (k + 1)) (NormedSpace.exp (t • A) X) := by
    rw [pow_succ, mul_apply_eq_comp]
  exact hpow ▸ hcomp

private theorem exp_smul_mem_closed_submodule_of_nonneg {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (A : F →L[ℝ] F) {p : Submodule ℝ F}
    (hp : IsClosed (p : Set F)) {X : F}
    (hpos : ∀ t : ℝ, 0 ≤ t → NormedSpace.exp (t • A) X ∈ p) (t : ℝ) :
    NormedSpace.exp (t • A) X ∈ p := by
  have hiter : ∀ (k : ℕ) (s : ℝ), 0 < s → (A ^ k) (NormedSpace.exp (s • A) X) ∈ p := by
    intro k
    induction k with
    | zero => intro s hs; simpa using hpos s hs.le
    | succ k ih =>
      intro s hs
      have hderiv := hasDerivAt_exp_smul_pow_apply A X k s
      have hev : ∀ᶠ u : ℝ in 𝓝 s,
          (A ^ k) (NormedSpace.exp (u • A) X) - (A ^ k) (NormedSpace.exp (s • A) X) ∈ p := by
        filter_upwards [Ioi_mem_nhds hs] with u hu
        exact p.sub_mem (ih u hu) (ih s hs)
      simpa using hderiv.hasFDerivAt.apply_mem_of_eventually_sub_mem hp hev 1
  have h1 : ∀ k : ℕ, (((t - 1) • A) ^ k) (NormedSpace.exp A X) ∈ p := fun k ↦ by
    rw [smul_pow]
    simpa using p.smul_mem ((t - 1) ^ k) (by simpa using hiter k 1 zero_lt_one)
  have hsum := (NormedSpace.exp_series_hasSum_exp'
    (𝔸 := F →L[ℝ] F) (𝕂 := ℝ) ((t - 1) • A)).mapL
    (ContinuousLinearMap.apply ℝ F (NormedSpace.exp A X))
  have hmem : NormedSpace.exp ((t - 1) • A) (NormedSpace.exp A X) ∈ p :=
    hp.mem_of_tendsto hsum (.of_forall fun _ ↦ p.sum_mem fun n _ ↦ p.smul_mem _ (h1 n))
  have hsplit : NormedSpace.exp (t • A) X =
      NormedSpace.exp ((t - 1) • A) (NormedSpace.exp A X) := by
    calc
      NormedSpace.exp (t • A) X = NormedSpace.exp (((t - 1) + 1) • A) X := by rw [sub_add_cancel]
      _ = NormedSpace.exp ((t - 1) • A) (NormedSpace.exp ((1 : ℝ) • A) X) :=
        ContinuousLinearMap.exp_add_smul_apply A (t - 1) 1 X
      _ = NormedSpace.exp ((t - 1) • A) (NormedSpace.exp A X) := by rw [one_smul]
  rwa [hsplit]

/-- For a closed subgroup `K` of a finite-dimensional real Lie group, the Lie subalgebra of
`forwardIndistinguishableSubgroup K` coincides with that of `indistinguishableSubgroup K`. -/
theorem LinearFlow.lieSubalgebraOfSubgroup_forwardIndistinguishableSubgroup_eq
    (φ : LinearFlow I G) {K : Subgroup G} (hK : IsClosed (K : Set G)) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) (φ.forwardIndistinguishableSubgroup K) =
      TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) (φ.indistinguishableSubgroup K) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let _ : CompleteSpace (LeftInvariantDerivation I G) := FiniteDimensional.completeSpace ℝ _
  have hIfwd := φ.isClosed_forwardIndistinguishableSubgroup hK
  have hIall := φ.isClosed_indistinguishableSubgroup hK
  have hmap (t s : ℝ) (X : LeftInvariantDerivation I G) :
      φ t (lieExp (I := I) (s • X)) =
        lieExp (I := I) (s • NormedSpace.exp (t • φ.derivationCLM) X) := by
    have hm := map_lieExp (φ.contMDiffMonoidMorphism t) (s • X)
    dsimp only [LinearFlow.coe_contMDiffMonoidMorphism] at hm
    rw [hm, map_smul, φ.lieMap_eq_exp_smul_derivation]
  apply le_antisymm
  · intro X hX
    rw [TauCeti.Lie.mem_lieSubalgebraOfSubgroup hIfwd] at hX
    rw [TauCeti.Lie.mem_lieSubalgebraOfSubgroup hIall]
    let p := (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule
    have hpClosed : IsClosed (p : Set (LeftInvariantDerivation I G)) :=
      Submodule.isClosed_of_finiteDimensional p
    have hXpos : ∀ t : ℝ, 0 ≤ t → NormedSpace.exp (t • φ.derivationCLM) X ∈ p := fun t ht ↦ by
      rw [LieSubalgebra.mem_toSubmodule, TauCeti.Lie.mem_lieSubalgebraOfSubgroup hK]
      exact fun s ↦ hmap t s X ▸ hX s t ht
    have hXall := exp_smul_mem_closed_submodule_of_nonneg φ.derivationCLM hpClosed hXpos
    intro s t
    rw [hmap t s X]
    exact (TauCeti.Lie.mem_lieSubalgebraOfSubgroup hK).mp
      ((LieSubalgebra.mem_toSubmodule _).mp (hXall t)) s
  · intro X hX
    rw [TauCeti.Lie.mem_lieSubalgebraOfSubgroup hIall] at hX
    rw [TauCeti.Lie.mem_lieSubalgebraOfSubgroup hIfwd]
    exact fun s ↦ φ.indistinguishableSubgroup_le_forwardIndistinguishableSubgroup K (hX s)

/-- Forward indistinguishability equals two-sided indistinguishability (`I⁺ = I`) for any closed
subgroup `K` of a finite-dimensional real Lie group. -/
theorem LinearFlow.forwardIndistinguishableSubgroup_eq_indistinguishableSubgroup
    (φ : LinearFlow I G) {K : Subgroup G} (hK : IsClosed (K : Set G)) :
    φ.forwardIndistinguishableSubgroup K = φ.indistinguishableSubgroup K := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hIfwd := φ.isClosed_forwardIndistinguishableSubgroup hK
  have hIall := φ.isClosed_indistinguishableSubgroup hK
  apply le_antisymm _ (φ.indistinguishableSubgroup_le_forwardIndistinguishableSubgroup K)
  intro g hg
  let Hsub := (φ.indistinguishableSubgroup K).subgroupOf (φ.forwardIndistinguishableSubgroup K)
  have hopen : IsOpen (Hsub : Set (φ.forwardIndistinguishableSubgroup K)) :=
    TauCeti.Lie.isOpen_subgroupOf_of_lieSubalgebraOfSubgroup_le hIall hIfwd
      (φ.lieSubalgebraOfSubgroup_forwardIndistinguishableSubgroup_eq hK).le
  have hclopenH : IsClopen (Hsub : Set (φ.forwardIndistinguishableSubgroup K)) :=
    ⟨Hsub.isClosed_of_isOpen hopen, hopen⟩
  let g₀ : φ.forwardIndistinguishableSubgroup K := ⟨g, hg⟩
  let C : Set (φ.forwardIndistinguishableSubgroup K) := (fun x ↦ g₀⁻¹ * x) ⁻¹' (Hsub : Set _)
  have hclopenC : IsClopen C :=
    ⟨hclopenH.1.preimage (continuous_const.mul continuous_id),
      hclopenH.2.preimage (continuous_const.mul continuous_id)⟩
  let γ : Set.Ici (0 : ℝ) → φ.forwardIndistinguishableSubgroup K :=
    fun s ↦ ⟨φ s.1 g, φ.apply_mem_forwardIndistinguishableSubgroup K s.2 hg⟩
  have hγcont : Continuous γ :=
    Continuous.subtype_mk ((φ.continuous_orbit g).comp continuous_subtype_val) _
  have hγ0 : γ ⟨0, le_rfl⟩ ∈ C := by
    change g₀⁻¹ * ⟨φ 0 g, _⟩ ∈ Hsub
    have heq : (⟨φ 0 g, φ.apply_mem_forwardIndistinguishableSubgroup K le_rfl hg⟩ :
        φ.forwardIndistinguishableSubgroup K) = g₀ := Subtype.ext (φ.apply_zero g)
    rw [heq, inv_mul_cancel]
    exact Hsub.one_mem
  let _ : ConnectedSpace (Set.Ici (0 : ℝ)) := Subtype.connectedSpace isConnected_Ici
  have huniv : γ ⁻¹' C = Set.univ :=
    IsClopen.eq_univ (hclopenC.preimage hγcont) ⟨⟨0, le_rfl⟩, hγ0⟩
  intro t
  let s : ℝ := max 0 (-t)
  have hs : 0 ≤ s := le_max_left 0 (-t)
  have hts : 0 ≤ t + s := by linarith [le_max_right 0 (-t)]
  have hmemC : γ ⟨s, hs⟩ ∈ C := by
    have hmemU : (⟨s, hs⟩ : Set.Ici (0 : ℝ)) ∈ γ ⁻¹' C := huniv.symm ▸ mem_univ _
    exact hmemU
  have hmemSub : g₀⁻¹ * γ ⟨s, hs⟩ ∈ Hsub := hmemC
  have hdiff : g⁻¹ * φ s g ∈ φ.indistinguishableSubgroup K :=
    Subgroup.mem_subgroupOf.mp hmemSub
  have hstep : (φ t g)⁻¹ * φ (t + s) g ∈ K := by
    have h1 := hdiff t
    rwa [φ.map_mul, φ.map_inv, ← φ.apply_add] at h1
  have hinvK : (φ t g)⁻¹ ∈ K := by
    simpa [mul_assoc] using K.mul_mem hstep (K.inv_mem (hg (t + s) hts))
  simpa using K.inv_mem hinvK

/-- Two states `g₁, g₂` are indistinguishable modulo a closed subgroup `K` if and only if
`g₁ * g₂⁻¹ ∈ φ.indistinguishableSubgroup K`. -/
theorem LinearFlow.indistinguishable_iff_mul_inv_mem_indistinguishableSubgroup
    (φ : LinearFlow I G) {K : Subgroup G} (hK : IsClosed (K : Set G)) {g₁ g₂ : G} :
    φ.Indistinguishable K g₁ g₂ ↔ g₁ * g₂⁻¹ ∈ φ.indistinguishableSubgroup K := by
  rw [φ.indistinguishable_iff, ← φ.mem_forwardIndistinguishableSubgroup,
    φ.forwardIndistinguishableSubgroup_eq_indistinguishableSubgroup hK]

/-- The indistinguishability equivalence class `{x ∈ G | φ.Indistinguishable K x g}` of `g ∈ G`
modulo a closed subgroup `K` equals the right coset `I g`, written
`MulOpposite.op g • (φ.indistinguishableSubgroup K : Set G)`. -/
theorem LinearFlow.indistinguishableClass_eq_rightCoset
    (φ : LinearFlow I G) {K : Subgroup G} (hK : IsClosed (K : Set G)) (g : G) :
    {x : G | φ.Indistinguishable K x g} =
      MulOpposite.op g • (φ.indistinguishableSubgroup K : Set G) := by
  ext x
  rw [Set.mem_ofPred, φ.indistinguishable_iff_mul_inv_mem_indistinguishableSubgroup hK,
    mem_rightCoset_iff, SetLike.mem_coe]

/-- Global observability holds if and only if the two-sided indistinguishability subgroup `I` is
trivial. -/
theorem LinearFlow.isObservable_iff_indistinguishableSubgroup_eq_bot
    (φ : LinearFlow I G) {K : Subgroup G} (hK : IsClosed (K : Set G)) :
    φ.IsObservable K ↔ φ.indistinguishableSubgroup K = ⊥ := by
  rw [φ.isObservable_iff_forwardIndistinguishableSubgroup_eq_bot,
    φ.forwardIndistinguishableSubgroup_eq_indistinguishableSubgroup hK]

/-- Local observability modulo a closed subgroup `K` holds if and only if the indistinguishability
subgroup `I` carries the discrete topology. -/
theorem LinearFlow.isLocallyObservable_iff_discreteTopology
    (φ : LinearFlow I G) {K : Subgroup G} (hK : IsClosed (K : Set G)) :
    φ.IsLocallyObservable K ↔ DiscreteTopology (φ.indistinguishableSubgroup K) := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  rw [φ.isLocallyObservable_iff_isLocallyObservableAt_one, LinearFlow.isLocallyObservableAt_iff]
  have hIeq := φ.forwardIndistinguishableSubgroup_eq_indistinguishableSubgroup hK
  constructor
  · rintro ⟨U, hU, hsep⟩
    rw [discreteTopology_iff_isOpen_singleton_one, isOpen_induced_iff]
    have hU' : U ∈ 𝓝 ((1 : G)⁻¹) := by rw [inv_one]; exact hU
    obtain ⟨W, hWU, hWopen, h1W⟩ := mem_nhds_iff.mp
      (continuous_inv.continuousAt.preimage_mem_nhds hU')
    refine ⟨W, hWopen, ?_⟩
    ext ⟨x, hx⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, Subgroup.coe_one]
    refine ⟨fun hxW ↦ ?_, fun h ↦ h ▸ h1W⟩
    by_contra hx1
    obtain ⟨t, _, hnot⟩ := hsep x⁻¹ (hWU hxW) (inv_ne_one.mpr hx1)
    rw [one_mul, inv_inv] at hnot
    exact hnot (hx t)
  · intro hdisc
    have hopen1 : IsOpen ({(1 : φ.indistinguishableSubgroup K)} :
        Set (φ.indistinguishableSubgroup K)) := isOpen_discrete _
    obtain ⟨V, hVopen, hVeq⟩ := isOpen_induced_iff.mp hopen1
    have h1V : (1 : G) ∈ V := by
      have h1mem : (1 : φ.indistinguishableSubgroup K) ∈ Subtype.val ⁻¹' V := by rw [hVeq]; rfl
      exact h1mem
    refine ⟨(fun g : G ↦ g⁻¹) ⁻¹' V,
      (hVopen.preimage continuous_inv).mem_nhds (by rw [Set.mem_preimage, inv_one]; exact h1V),
      fun x₂ hx₂V hx₂1 ↦ ?_⟩
    by_contra! hall
    have hmemFwd : x₂⁻¹ ∈ φ.forwardIndistinguishableSubgroup K := fun t ht ↦ by
      have h1 := hall t ht
      rwa [one_mul] at h1
    have hmemI : x₂⁻¹ ∈ φ.indistinguishableSubgroup K := hIeq ▸ hmemFwd
    have hsub : (⟨x₂⁻¹, hmemI⟩ : φ.indistinguishableSubgroup K) ∈
        ({(1 : φ.indistinguishableSubgroup K)} : Set _) := hVeq ▸ hx₂V
    exact hx₂1 (inv_eq_one.mp (Subtype.ext_iff.mp (Set.mem_singleton_iff.mp hsub)))

/-- Local observability modulo a closed subgroup `K` holds if and only if the Lie subalgebra of
`indistinguishableSubgroup K` is trivial (`= ⊥`). -/
theorem LinearFlow.isLocallyObservable_iff_lieSubalgebra_eq_bot
    (φ : LinearFlow I G) {K : Subgroup G} (hK : IsClosed (K : Set G)) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    φ.IsLocallyObservable K ↔
      TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) (φ.indistinguishableSubgroup K) = ⊥ := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  rw [φ.isLocallyObservable_iff_discreteTopology hK]
  exact TauCeti.Lie.discreteTopology_iff_lieSubalgebraOfSubgroup_eq_bot
    (φ.isClosed_indistinguishableSubgroup hK)

/-- Ayala–Hacibekiroglu characterization of global observability: for a closed subgroup `K` of a
finite-dimensional real Lie group, `(φ, cosetProj K)` is observable if and only if the
indistinguishability subgroup `I` is discrete and `Fix(φ) ∩ K = {1}`. -/
theorem LinearFlow.isObservable_iff_discreteTopology_and_fixedSubgroup_inf_eq_bot
    (φ : LinearFlow I G) {K : Subgroup G} (hK : IsClosed (K : Set G)) :
    φ.IsObservable K ↔
      DiscreteTopology (φ.indistinguishableSubgroup K) ∧ φ.fixedSubgroup ⊓ K = ⊥ := by
  constructor
  · intro hobs
    refine ⟨(φ.isLocallyObservable_iff_discreteTopology hK).mp hobs.isLocallyObservable, ?_⟩
    have hIbot := (φ.isObservable_iff_indistinguishableSubgroup_eq_bot hK).mp hobs
    exact le_bot_iff.mp (hIbot ▸ φ.fixedSubgroup_inf_le_indistinguishableSubgroup K)
  · rintro ⟨hdisc, hfix⟩
    rw [φ.isObservable_iff_indistinguishableSubgroup_eq_bot hK, Subgroup.eq_bot_iff_forall]
    intro g hg
    let γ : ℝ → φ.indistinguishableSubgroup K :=
      fun t ↦ ⟨φ t g, (φ.apply_mem_indistinguishableSubgroup_iff K t).mpr hg⟩
    have hγcont : Continuous γ := Continuous.subtype_mk (φ.continuous_orbit g) _
    have hsub : (Set.range γ).Subsingleton :=
      IsPreconnected.subsingleton (isPreconnected_range hγcont)
    have hfixg : g ∈ φ.fixedSubgroup := fun t ↦ by
      have hval : φ t g = φ 0 g := congrArg Subtype.val (hsub (mem_range_self t) (mem_range_self 0))
      rwa [φ.apply_zero] at hval
    have hgK : g ∈ K := by
      have h0 := hg 0
      rwa [φ.apply_zero] at h0
    have hmem : g ∈ φ.fixedSubgroup ⊓ K := ⟨hfixg, hgK⟩
    rwa [hfix, Subgroup.mem_bot] at hmem

end AyalaHacibekiroglu

end
end Papers.arxiv_2503_19899
