module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqi Feng, Bingzhe Hou, Kui Ji,
   "Cowen-Douglas operators on quaternionic Hilbert spaces", arXiv:2510.19523,
   https://arxiv.org/abs/2510.19523. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19523.CowenDouglas

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Geometric Rigidity and Unitary Classification for $B_n^s(\Omega_q)$

This module formalizes Section 4 of `arXiv:2510.19523` (geometric rigidity for Hermitian right
holomorphic quaternionic vector bundles and unitary classification of quaternionic Cowen--Douglas
operators) under standard Lean axioms:

1. **Congruence of right holomorphic curves (Definition 4.1)**:
   `AreCongruentCurves` together with its reflexivity, symmetry, transitivity, equivalence-relation,
   and domain-monotonicity API.
2. **Hermitian right holomorphic quaternionic bundle equivalence (Definition 4.2)**:
   `QuatBundleEquiv` and `AreQuatBundleEquiv`, bundling a fiberwise right $\mathbb{H}$-linear
   isomorphism preserving local right holomorphic cross-sections and the strong Hermitian isometry
   $\langle \gamma^{(m)}, \widetilde{\gamma} \rangle_{\mathbb{H}} =
   \langle (\Phi\gamma)^{(m)}, \Phi\widetilde{\gamma} \rangle_{\mathbb{H}}$ (whose necessity over
   $\mathbb{H}$ is witnessed in `RightHolomorphic.lean` by
   `exists_rightHolomorphic_wirtingerDz_star_mul_ne`), together with the bundle map on
   `QuatVectorBundle`, section pushforward `QuatBundleEquiv.mapSection`, reflexivity, transitivity,
   monotonicity, and construction `QuatBundleEquiv.ofUnitary` from a quaternionic unitary operator.
3. **Rigidity theorem (Theorem 4.3)**:
   `QuatBundleEquiv.quatInner_iteratedRightHolomDeriv_eq` (the inductive derivative-pairing identity
   using `fderiv_quatInner_rightHolomorphic_one`), `QuatBundleEquiv.existsUnique_quatUnitary`
   (constructing the unique global quaternionic unitary realizing $\Phi$ across a connected open
   domain via local frames, `existsUnique_quatUnitary_of_quatInner_eq`, and connectedness
   propagation), and `rigidity_theorem`.
4. **Unitary classification of $B_n^s(\Omega_q)$ (Theorem 4.4)**:
   `isQuatUnitarilyEquiv_iff_areQuatBundleEquiv_red` on axially reduced domains
   $\Omega_{\mathrm{red}} \subseteq \mathbb{C} \setminus \mathbb{R}$, and
   `isQuatUnitarilyEquiv_iff_areQuatBundleEquiv` on axially symmetric domains
   $\Omega_q \subseteq \mathbb{H} \setminus \mathbb{R}$.

## Main declarations

- `Papers.arxiv_2510_19523.AreCongruentCurves`,
  `Papers.arxiv_2510_19523.areCongruentCurves_equivalence`.
- `Papers.arxiv_2510_19523.QuatBundleEquiv`,
  `Papers.arxiv_2510_19523.QuatBundleEquiv.mapSection`,
  `Papers.arxiv_2510_19523.QuatBundleEquiv.toBundleMap`,
  `Papers.arxiv_2510_19523.QuatBundleEquiv.ofUnitary`,
  `Papers.arxiv_2510_19523.AreQuatBundleEquiv`.
- `Papers.arxiv_2510_19523.QuatBundleEquiv.quatInner_iteratedRightHolomDeriv_eq`,
  `Papers.arxiv_2510_19523.QuatBundleEquiv.rightHolomorphicFrame_mapSection`,
  `Papers.arxiv_2510_19523.QuatBundleEquiv.existsUnique_quatUnitary`,
  `Papers.arxiv_2510_19523.rigidity_theorem`.
- `Papers.arxiv_2510_19523.IsQuatUnitarilyEquiv.areCongruentCurves_cowenDouglasCurve`,
  `Papers.arxiv_2510_19523.isQuatUnitarilyEquiv_iff_areQuatBundleEquiv_red`,
  `Papers.arxiv_2510_19523.isQuatUnitarilyEquiv_iff_areQuatBundleEquiv`.

## Source correspondence

Corresponds to `sn-article.tex` (Section 4, lines 1090--1264):
- Definition 4.1 (`\label{CG}`, lines 1093--1096): `AreCongruentCurves`
- Definition 4.2 (`\label{QBE}`, lines 1098--1109): `QuatBundleEquiv`, `AreQuatBundleEquiv`
- Theorem 4.3 (`\label{RT}`, lines 1161--1234):
  `QuatBundleEquiv.quatInner_iteratedRightHolomDeriv_eq`,
  `QuatBundleEquiv.existsUnique_quatUnitary`, `rigidity_theorem`
- Theorem 4.4 (`\label{MT}`, lines 1237--1263): `isQuatUnitarilyEquiv_iff_areQuatBundleEquiv_red`,
  `isQuatUnitarilyEquiv_iff_areQuatBundleEquiv`

## Formalization Notes

- In the proof of Theorem 4.3 (`sn-article.tex`, line 1172), equation `(\ref{eq1})` has a
  typographical slip writing $\langle \widetilde{\gamma_i}^{(m)}, \widetilde{\gamma_i}^{(k)}
  \rangle_{\mathbb{H}}$ instead of $\langle \widetilde{\gamma_i}^{(m)}, \widetilde{\gamma_j}^{(k)}
  \rangle_{\mathbb{H}}$; line 1216 omits the evaluation point $(\omega_0)$ on the right-hand side
  of $U \gamma_i^{(m)}(\omega_0) = \widetilde{\gamma_i}^{(m)}(\omega_0)$ and alternates between
  $U_\omega$ and $U$. Moreover, the paper's proof assumes a global frame over $\Delta$; here
  `QuatBundleEquiv` acts on local sections over open subsets $U \subseteq \Delta$ and
  `rigidity_theorem` extends the local unitary across any connected open domain $\Delta$ without
  assuming a global frame.
-/

public section

open Filter Set Topology MulOpposite
open scoped Quaternion RealInnerProductSpace ComplexInnerProductSpace InnerProductSpace
open scoped RightActions

namespace Papers.arxiv_2510_19523

/-! ### Private Helpers -/

section PrivateHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Module ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E]

private theorem isQuatUnitary_one [CompleteSpace E] :
    IsQuatUnitary (1 : E →L[ℍᵐᵒᵖ] E) :=
  ⟨by simp, by simp⟩

private theorem isQuatUnitary_adjoint [CompleteSpace E] {U : E →L[ℍᵐᵒᵖ] E}
    (hU : IsQuatUnitary U) :
    IsQuatUnitary (quatAdjoint U) :=
  ⟨by simpa using hU.2, by simpa using hU.1⟩

private theorem isQuatUnitary_mul [CompleteSpace E] {U₁ U₂ : E →L[ℍᵐᵒᵖ] E}
    (h₁ : IsQuatUnitary U₁) (h₂ : IsQuatUnitary U₂) :
    IsQuatUnitary (U₂ * U₁) := by
  refine ⟨?_, ?_⟩
  · calc quatAdjoint (U₂ * U₁) * (U₂ * U₁)
        = quatAdjoint U₁ * (quatAdjoint U₂ * U₂) * U₁ := by rw [quatAdjoint_mul]; simp [mul_assoc]
      _ = 1 := by rw [h₂.1, mul_one, h₁.1]
  · calc (U₂ * U₁) * quatAdjoint (U₂ * U₁)
        = U₂ * (U₁ * quatAdjoint U₁) * quatAdjoint U₂ := by rw [quatAdjoint_mul]; simp [mul_assoc]
      _ = 1 := by rw [h₁.2, mul_one, h₂.2]

private theorem isQuatUnitary_quatInner_map [CompleteSpace E] {U : E →L[ℍᵐᵒᵖ] E}
    (hU : IsQuatUnitary U) (x y : E) :
    quatInner (U x) (U y) = quatInner x y :=
  ((isQuatUnitary_iff U).mp hU).2 x y

private theorem isRightHolomorphicOn_congr {f g : ℂ → E} {U : Set ℂ}
    (hU : IsOpen U) (hfg : Set.EqOn f g U) :
    IsRightHolomorphicOn f U ↔ IsRightHolomorphicOn g U := by
  simp only [isRightHolomorphicOn_iff_forall_differentiableAt_ofQuat]
  refine forall₂_congr fun z hz ↦ ?_
  have hev : (fun w ↦ ComplexRep.ofQuat (f w)) =ᶠ[𝓝 z] (fun w ↦ ComplexRep.ofQuat (g w)) :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨U, hU.mem_nhds hz, fun w hw ↦ congrArg ComplexRep.ofQuat (hfg hw)⟩
  exact hev.differentiableAt_iff

private theorem iteratedRightHolomDeriv_congr {f g : ℂ → E} {U : Set ℂ}
    (hU : IsOpen U) (hfg : Set.EqOn f g U) (m : ℕ) {ω : ℂ} (hω : ω ∈ U) :
    iteratedRightHolomDeriv m f ω = iteratedRightHolomDeriv m g ω := by
  have hev : (fun w ↦ ComplexRep.ofQuat (f w)) =ᶠ[𝓝 ω] (fun w ↦ ComplexRep.ofQuat (g w)) :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨U, hU.mem_nhds hω, fun w hw ↦ congrArg ComplexRep.ofQuat (hfg hw)⟩
  exact congrArg ComplexRep.toQuat (hev.iteratedDeriv_eq m)

private theorem iteratedRightHolomDeriv_sub [CompleteSpace E] {f g : ℂ → E} {U : Set ℂ}
    (hU : IsOpen U) (hf : IsRightHolomorphicOn f U) (hg : IsRightHolomorphicOn g U)
    (m : ℕ) {ω : ℂ} (hω : ω ∈ U) :
    iteratedRightHolomDeriv m (fun z ↦ f z - g z) ω =
      iteratedRightHolomDeriv m f ω - iteratedRightHolomDeriv m g ω := by
  induction m generalizing ω with
  | zero => simp
  | succ m ih =>
    rw [iteratedRightHolomDeriv_succ, iteratedRightHolomDeriv_succ, iteratedRightHolomDeriv_succ]
    have heq : Set.EqOn (iteratedRightHolomDeriv m (fun z ↦ f z - g z))
        (fun z ↦ iteratedRightHolomDeriv m f z - iteratedRightHolomDeriv m g z) U :=
      fun z hz ↦ ih hz
    have hcongr :
        rightHolomDeriv (iteratedRightHolomDeriv m (fun z ↦ f z - g z)) ω =
          rightHolomDeriv
            (fun z ↦ iteratedRightHolomDeriv m f z - iteratedRightHolomDeriv m g z) ω := by
      simpa only [iteratedRightHolomDeriv_one] using iteratedRightHolomDeriv_congr hU heq 1 hω
    rw [hcongr]
    exact ((hf.iteratedRightHolomDeriv hU m ω hω).hasRightHolomDerivAt.sub
      (hg.iteratedRightHolomDeriv hU m ω hω).hasRightHolomDerivAt).rightHolomDeriv_eq

omit [InnerProductSpace ℝ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] in
private theorem clm_eq_of_eqOn_quatClosedSpan_eq_top {A B : E →L[ℍᵐᵒᵖ] E} {F : Set E}
    (hspan : quatClosedSpan F = ⊤) (hF : ∀ x ∈ F, A x = B x) :
    A = B := by
  have : IsBoundedSMul ℍᵐᵒᵖ E := IsBoundedSMul.of_norm_smul_le fun q x ↦ (norm_smul q x).le
  have hclosed : IsClosed {x : E | A x = B x} := isClosed_eq A.continuous B.continuous
  have hsub : (Submodule.span ℍᵐᵒᵖ F : Set E) ⊆ {x : E | A x = B x} := fun x hx ↦
    Submodule.span_induction (fun y hy ↦ hF y hy) (by simp)
      (fun a b _ _ ha hb ↦ by change A (a + b) = B (a + b); rw [map_add, map_add, ha, hb])
      (fun q a _ ha ↦ by change A (q • a) = B (q • a); rw [map_smul, map_smul, ha]) hx
  have hcl : (quatClosedSpan F : Set E) ⊆ {x : E | A x = B x} := by
    rw [quatClosedSpan_def, Submodule.topologicalClosure_coe]
    exact closure_minimal hsub hclosed
  exact ContinuousLinearMap.ext fun x ↦ hcl (by simp [hspan])

omit [NormSMulClass ℍᵐᵒᵖ E] in
private theorem mul_sQuadraticPencil_of_mul_eq {U T₁ T₂ : E →L[ℍᵐᵒᵖ] E}
    (hUT : U * T₁ = T₂ * U) (s : ℍ) :
    U * Quaternion.sQuadraticPencil s T₁ = Quaternion.sQuadraticPencil s T₂ * U := by
  have hU2 : U * T₁ ^ 2 = T₂ ^ 2 * U := by
    calc U * T₁ ^ 2 = (U * T₁) * T₁ := by rw [pow_two, mul_assoc]
      _ = (T₂ * U) * T₁ := by rw [hUT]
      _ = T₂ * (U * T₁) := by rw [mul_assoc]
      _ = T₂ * (T₂ * U) := by rw [hUT]
      _ = T₂ ^ 2 * U := by rw [pow_two, mul_assoc]
  rw [Quaternion.sQuadraticPencil_def, Quaternion.sQuadraticPencil_def]
  simp only [mul_add, mul_sub, add_mul, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    mul_one, one_mul, hUT, hU2]

end PrivateHelpers

/-! ### 1. Definition 4.1: Congruent Right Holomorphic Curves -/

section CongruentCurves

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Module ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] [CompleteSpace E]

/-- Definition 4.1: Two curves $t_1, t_2 : \Omega \to \mathcal{G}r(n, E)$ are
congruent over $\Omega \subseteq \mathbb{C}$ if there exists a quaternionic unitary operator
$U : E \to_L[\mathbb{H}^{\mathrm{op}}] E$ such that $t_2(\omega) = U(t_1(\omega))$ for all
$\omega \in \Omega$. -/
def AreCongruentCurves (Ω : Set ℂ) (t₁ t₂ : ℂ → Submodule ℍᵐᵒᵖ E) : Prop :=
  ∃ U : E →L[ℍᵐᵒᵖ] E, IsQuatUnitary U ∧
    ∀ ω ∈ Ω, t₂ ω = Submodule.map (U : E →ₗ[ℍᵐᵒᵖ] E) (t₁ ω)

/-- Definitional unfolding of `AreCongruentCurves`. -/
theorem areCongruentCurves_def (Ω : Set ℂ) (t₁ t₂ : ℂ → Submodule ℍᵐᵒᵖ E) :
    AreCongruentCurves Ω t₁ t₂ =
      ∃ U : E →L[ℍᵐᵒᵖ] E, IsQuatUnitary U ∧
        ∀ ω ∈ Ω, t₂ ω = Submodule.map (U : E →ₗ[ℍᵐᵒᵖ] E) (t₁ ω) := by
  rfl

/-- Logical characterization of `AreCongruentCurves`. -/
@[simp, grind =]
theorem areCongruentCurves_iff {Ω : Set ℂ} {t₁ t₂ : ℂ → Submodule ℍᵐᵒᵖ E} :
    AreCongruentCurves Ω t₁ t₂ ↔
      ∃ U : E →L[ℍᵐᵒᵖ] E, IsQuatUnitary U ∧
        ∀ ω ∈ Ω, t₂ ω = Submodule.map (U : E →ₗ[ℍᵐᵒᵖ] E) (t₁ ω) :=
  Iff.rfl

/-- `AreCongruentCurves` is reflexive. -/
@[refl]
theorem AreCongruentCurves.refl (Ω : Set ℂ) (t : ℂ → Submodule ℍᵐᵒᵖ E) :
    AreCongruentCurves Ω t t :=
  ⟨1, isQuatUnitary_one, fun _ _ ↦ (Submodule.map_id _).symm⟩

/-- `AreCongruentCurves` is symmetric. -/
@[symm]
theorem AreCongruentCurves.symm {Ω : Set ℂ} {t₁ t₂ : ℂ → Submodule ℍᵐᵒᵖ E}
    (h : AreCongruentCurves Ω t₁ t₂) :
    AreCongruentCurves Ω t₂ t₁ := by
  obtain ⟨U, hU, hmap⟩ := h
  refine ⟨quatAdjoint U, isQuatUnitary_adjoint hU, fun ω hω ↦ ?_⟩
  rw [hmap ω hω, ← Submodule.map_comp]
  have hcomp : ((quatAdjoint U : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E).comp
      ((U : E →L[ℍᵐᵒᵖ] E) : E →ₗ[ℍᵐᵒᵖ] E) = LinearMap.id := by
    ext x
    exact DFunLike.congr_fun hU.1 x
  rw [hcomp, Submodule.map_id]

/-- `AreCongruentCurves` is transitive. -/
@[trans]
theorem AreCongruentCurves.trans {Ω : Set ℂ} {t₁ t₂ t₃ : ℂ → Submodule ℍᵐᵒᵖ E}
    (h₁₂ : AreCongruentCurves Ω t₁ t₂) (h₂₃ : AreCongruentCurves Ω t₂ t₃) :
    AreCongruentCurves Ω t₁ t₃ := by
  obtain ⟨U₁, hU₁, hmap₁⟩ := h₁₂
  obtain ⟨U₂, hU₂, hmap₂⟩ := h₂₃
  refine ⟨U₂ * U₁, isQuatUnitary_mul hU₁ hU₂, fun ω hω ↦ ?_⟩
  rw [hmap₂ ω hω, hmap₁ ω hω, ← Submodule.map_comp]
  rfl

/-- `AreCongruentCurves Ω` is an equivalence relation on curves into `Submodule ℍᵐᵒᵖ E`. -/
theorem areCongruentCurves_equivalence (Ω : Set ℂ) :
    Equivalence (AreCongruentCurves (E := E) Ω) :=
  ⟨AreCongruentCurves.refl Ω, AreCongruentCurves.symm, AreCongruentCurves.trans⟩

/-- Congruence of curves restricts to any subset of the domain. -/
theorem AreCongruentCurves.mono {Ω₁ Ω₂ : Set ℂ} {t₁ t₂ : ℂ → Submodule ℍᵐᵒᵖ E}
    (h : AreCongruentCurves Ω₂ t₁ t₂) (hsub : Ω₁ ⊆ Ω₂) :
    AreCongruentCurves Ω₁ t₁ t₂ := by
  obtain ⟨U, hU, hmap⟩ := h
  exact ⟨U, hU, fun ω hω ↦ hmap ω (hsub hω)⟩

end CongruentCurves

/-! ### 2. Definition 4.2: Equivalence of Hermitian Right Holomorphic Vector Bundles -/

section BundleEquiv

section FiberMapSection

variable {E : Type*} [AddCommMonoid E] [Module ℍᵐᵒᵖ E]

/-- Pointwise pushforward of a map $\gamma : \mathbb{C} \to E$ by a family of fiberwise
$\mathbb{H}^{\mathrm{op}}$-linear equivalences `f` over $\Delta$, defaulting to `0` off the fiber
domain. -/
noncomputable def fiberMapSection {Δ : Set ℂ} {t₁ t₂ : ℂ → Submodule ℍᵐᵒᵖ E}
    (f : ∀ ω ∈ Δ, (t₁ ω) ≃ₗ[ℍᵐᵒᵖ] (t₂ ω)) (γ : ℂ → E) (ω : ℂ) : E :=
  @dite E (ω ∈ Δ ∧ γ ω ∈ t₁ ω) (Classical.propDecidable _)
    (fun h ↦ (f ω h.1 ⟨γ ω, h.2⟩ : E)) (fun _ ↦ 0)

/-- Definitional unfolding of `fiberMapSection`. -/
theorem fiberMapSection_def {Δ : Set ℂ} {t₁ t₂ : ℂ → Submodule ℍᵐᵒᵖ E}
    (f : ∀ ω ∈ Δ, (t₁ ω) ≃ₗ[ℍᵐᵒᵖ] (t₂ ω)) (γ : ℂ → E) (ω : ℂ) :
    fiberMapSection f γ ω =
      @dite E (ω ∈ Δ ∧ γ ω ∈ t₁ ω) (Classical.propDecidable _)
        (fun h ↦ (f ω h.1 ⟨γ ω, h.2⟩ : E)) (fun _ ↦ 0) := by
  rfl

/-- Evaluation of `fiberMapSection` on the fiber domain. -/
@[simp, grind =]
theorem fiberMapSection_apply_of_mem {Δ : Set ℂ} {t₁ t₂ : ℂ → Submodule ℍᵐᵒᵖ E}
    (f : ∀ ω ∈ Δ, (t₁ ω) ≃ₗ[ℍᵐᵒᵖ] (t₂ ω)) {γ : ℂ → E} {ω : ℂ}
    (hω : ω ∈ Δ) (hγ : γ ω ∈ t₁ ω) :
    fiberMapSection f γ ω = (f ω hω ⟨γ ω, hγ⟩ : E) := by
  simp [fiberMapSection_def, hω, hγ]

/-- Evaluation of `fiberMapSection` outside the fiber domain. -/
theorem fiberMapSection_apply_of_not_mem {Δ : Set ℂ} {t₁ t₂ : ℂ → Submodule ℍᵐᵒᵖ E}
    (f : ∀ ω ∈ Δ, (t₁ ω) ≃ₗ[ℍᵐᵒᵖ] (t₂ ω)) {γ : ℂ → E} {ω : ℂ}
    (h : ¬ (ω ∈ Δ ∧ γ ω ∈ t₁ ω)) :
    fiberMapSection f γ ω = 0 := by
  simp [fiberMapSection_def, h]

end FiberMapSection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Module ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E]

/-- Definition 4.2: An equivalence map $\Phi : E_{t_1} \to E_{t_2}$ of Hermitian
right holomorphic quaternionic vector bundles over $\Delta \subseteq \mathbb{C}$ consists of:
1. fiberwise right $\mathbb{H}$-linear isomorphisms $\Phi|_{t_1(\omega)} : t_1(\omega)
   \xrightarrow{\sim} t_2(\omega)$ for all $\omega \in \Delta$;
2. preservation of right holomorphic cross-sections over every open subset $U \subseteq \Delta$;
3. the strong Hermitian isometry $\langle \gamma^{(m)}, \widetilde{\gamma} \rangle_{\mathbb{H}} =
   \langle (\Phi\gamma)^{(m)}, \Phi\widetilde{\gamma} \rangle_{\mathbb{H}}$ for all local right
   holomorphic cross-sections $\gamma, \widetilde{\gamma}$ and all $m \in \mathbb{N}$. -/
structure QuatBundleEquiv (Δ : Set ℂ) (t₁ t₂ : ℂ → Submodule ℍᵐᵒᵖ E) where
  /-- Fiberwise right $\mathbb{H}$-linear isomorphism $\Phi|_{t_1(\omega)} : t_1(\omega)
  \xrightarrow{\sim} t_2(\omega)$ for $\omega \in \Delta$. -/
  fiberEquiv : ∀ ω ∈ Δ, (t₁ ω) ≃ₗ[ℍᵐᵒᵖ] (t₂ ω)
  /-- Pushforward of any right holomorphic cross-section of $t_1$ over an open subset
  $U \subseteq \Delta$ is a right holomorphic cross-section of $t_2$ over $U$. -/
  map_section :
    ∀ {U : Set ℂ}, U ⊆ Δ → IsOpen U → ∀ {γ : ℂ → E},
      IsRightHolomorphicSection t₁ U γ →
      IsRightHolomorphicSection t₂ U (fiberMapSection fiberEquiv γ)
  /-- Strong Hermitian isometry $\langle \gamma^{(m)}, \widetilde{\gamma} \rangle_{\mathbb{H}} =
  \langle (\Phi\gamma)^{(m)}, \Phi\widetilde{\gamma} \rangle_{\mathbb{H}}$ on local right
  holomorphic cross-sections. -/
  inner_iteratedDeriv :
    ∀ {U : Set ℂ}, U ⊆ Δ → IsOpen U → ∀ {γ₁ γ₂ : ℂ → E},
      IsRightHolomorphicSection t₁ U γ₁ → IsRightHolomorphicSection t₁ U γ₂ →
      ∀ (m : ℕ) {ω : ℂ}, ω ∈ U →
        quatInner (iteratedRightHolomDeriv m γ₁ ω) (γ₂ ω) =
          quatInner (iteratedRightHolomDeriv m (fiberMapSection fiberEquiv γ₁) ω)
            (fiberMapSection fiberEquiv γ₂ ω)

/-- Extensionality for `QuatBundleEquiv`: two bundle equivalences agree if their fiberwise maps
coincide as vectors in $E$ on every fiber $t_1(\omega)$ for $\omega \in \Delta$. -/
@[ext]
theorem QuatBundleEquiv.ext {Δ : Set ℂ} {t₁ t₂ : ℂ → Submodule ℍᵐᵒᵖ E}
    {Φ Ψ : QuatBundleEquiv Δ t₁ t₂}
    (h : ∀ ω (hω : ω ∈ Δ) (v : t₁ ω), (Φ.fiberEquiv ω hω v : E) = (Ψ.fiberEquiv ω hω v : E)) :
    Φ = Ψ := by
  cases Φ with
  | mk f₁ _ _ =>
    cases Ψ with
    | mk f₂ _ _ =>
      congr
      funext ω hω
      ext v
      exact h ω hω v

/-- Action of a bundle equivalence $\Phi : E_{t_1} \to E_{t_2}$ on a cross-section
$\gamma : \mathbb{C} \to E$, returning $\Phi(\gamma(\omega)) \in t_2(\omega)$ when
$\omega \in \Delta$ and $\gamma(\omega) \in t_1(\omega)$, and $0$ otherwise. -/
noncomputable def QuatBundleEquiv.mapSection {Δ : Set ℂ} {t₁ t₂ : ℂ → Submodule ℍᵐᵒᵖ E}
    (Φ : QuatBundleEquiv Δ t₁ t₂) (γ : ℂ → E) (ω : ℂ) : E :=
  fiberMapSection Φ.fiberEquiv γ ω

/-- Definitional unfolding of `QuatBundleEquiv.mapSection`. -/
theorem QuatBundleEquiv.mapSection_def {Δ : Set ℂ} {t₁ t₂ : ℂ → Submodule ℍᵐᵒᵖ E}
    (Φ : QuatBundleEquiv Δ t₁ t₂) (γ : ℂ → E) (ω : ℂ) :
    Φ.mapSection γ ω = fiberMapSection Φ.fiberEquiv γ ω := by
  rfl

/-- Evaluation of `QuatBundleEquiv.mapSection` when $\omega \in \Delta$ and
$\gamma(\omega) \in t_1(\omega)$. -/
@[simp, grind =]
theorem QuatBundleEquiv.mapSection_apply_of_mem {Δ : Set ℂ} {t₁ t₂ : ℂ → Submodule ℍᵐᵒᵖ E}
    (Φ : QuatBundleEquiv Δ t₁ t₂) {γ : ℂ → E} {ω : ℂ} (hω : ω ∈ Δ) (hγ : γ ω ∈ t₁ ω) :
    Φ.mapSection γ ω = (Φ.fiberEquiv ω hω ⟨γ ω, hγ⟩ : E) :=
  fiberMapSection_apply_of_mem Φ.fiberEquiv hω hγ

/-- Evaluation of `QuatBundleEquiv.mapSection` outside the fiber domain. -/
theorem QuatBundleEquiv.mapSection_apply_of_not_mem {Δ : Set ℂ} {t₁ t₂ : ℂ → Submodule ℍᵐᵒᵖ E}
    (Φ : QuatBundleEquiv Δ t₁ t₂) {γ : ℂ → E} {ω : ℂ} (h : ¬ (ω ∈ Δ ∧ γ ω ∈ t₁ ω)) :
    Φ.mapSection γ ω = 0 :=
  fiberMapSection_apply_of_not_mem Φ.fiberEquiv h

/-- `QuatBundleEquiv.mapSection` maps right holomorphic sections of $t_1$ over any open subset
$U \subseteq \Delta$ to right holomorphic sections of $t_2$ over $U$. -/
theorem QuatBundleEquiv.isRightHolomorphicSection_mapSection {Δ U : Set ℂ}
    {t₁ t₂ : ℂ → Submodule ℍᵐᵒᵖ E} (Φ : QuatBundleEquiv Δ t₁ t₂)
    (hU_sub : U ⊆ Δ) (hU_open : IsOpen U) {γ : ℂ → E}
    (hγ : IsRightHolomorphicSection t₁ U γ) :
    IsRightHolomorphicSection t₂ U (Φ.mapSection γ) :=
  Φ.map_section hU_sub hU_open hγ

/-- Strong Hermitian isometry formulated via `QuatBundleEquiv.mapSection`. -/
theorem QuatBundleEquiv.quatInner_iteratedRightHolomDeriv_mapSection {Δ U : Set ℂ}
    {t₁ t₂ : ℂ → Submodule ℍᵐᵒᵖ E} (Φ : QuatBundleEquiv Δ t₁ t₂)
    (hU_sub : U ⊆ Δ) (hU_open : IsOpen U) {γ₁ γ₂ : ℂ → E}
    (hγ₁ : IsRightHolomorphicSection t₁ U γ₁) (hγ₂ : IsRightHolomorphicSection t₁ U γ₂)
    (m : ℕ) {ω : ℂ} (hω : ω ∈ U) :
    quatInner (iteratedRightHolomDeriv m γ₁ ω) (γ₂ ω) =
      quatInner (iteratedRightHolomDeriv m (Φ.mapSection γ₁) ω) (Φ.mapSection γ₂ ω) :=
  Φ.inner_iteratedDeriv hU_sub hU_open hγ₁ hγ₂ m hω

/-- Total-space bundle map $E_{t_1} \to E_{t_2}$ induced by a `QuatBundleEquiv`. -/
def QuatBundleEquiv.toBundleMap {Δ : Set ℂ} {t₁ t₂ : ℂ → Submodule ℍᵐᵒᵖ E}
    (Φ : QuatBundleEquiv Δ t₁ t₂) (p : QuatVectorBundle t₁ Δ) : QuatVectorBundle t₂ Δ :=
  ⟨((Φ.fiberEquiv p.1.2 p.2.1 ⟨p.1.1, p.2.2⟩ : E), p.1.2),
    ⟨p.2.1, (Φ.fiberEquiv p.1.2 p.2.1 ⟨p.1.1, p.2.2⟩).2⟩⟩

/-- Definitional unfolding of `QuatBundleEquiv.toBundleMap`. -/
theorem QuatBundleEquiv.toBundleMap_def {Δ : Set ℂ} {t₁ t₂ : ℂ → Submodule ℍᵐᵒᵖ E}
    (Φ : QuatBundleEquiv Δ t₁ t₂) (p : QuatVectorBundle t₁ Δ) :
    Φ.toBundleMap p =
      ⟨((Φ.fiberEquiv p.1.2 p.2.1 ⟨p.1.1, p.2.2⟩ : E), p.1.2),
        ⟨p.2.1, (Φ.fiberEquiv p.1.2 p.2.1 ⟨p.1.1, p.2.2⟩).2⟩⟩ := by
  rfl

/-- `QuatBundleEquiv.toBundleMap` commutes with the canonical bundle projection `proj`. -/
@[simp, grind =]
theorem QuatBundleEquiv.proj_toBundleMap {Δ : Set ℂ} {t₁ t₂ : ℂ → Submodule ℍᵐᵒᵖ E}
    (Φ : QuatBundleEquiv Δ t₁ t₂) (p : QuatVectorBundle t₁ Δ) :
    (Φ.toBundleMap p).proj = p.proj := by
  rfl

/-- Identity equivalence on any Hermitian right holomorphic quaternionic vector bundle. -/
def QuatBundleEquiv.refl (Δ : Set ℂ) (t : ℂ → Submodule ℍᵐᵒᵖ E) :
    QuatBundleEquiv Δ t t where
  fiberEquiv ω _ := LinearEquiv.refl ℍᵐᵒᵖ (t ω)
  map_section {U} hU_sub hU_open {γ} hγ := by
    have heq : Set.EqOn (fiberMapSection (fun ω _ ↦ LinearEquiv.refl ℍᵐᵒᵖ (t ω)) γ) γ U :=
      fun ω hω ↦ by
        rw [fiberMapSection_apply_of_mem _ (hU_sub hω) (hγ.2 ω hω)]
        rfl
    exact ⟨(isRightHolomorphicOn_congr hU_open heq).mpr hγ.1, fun ω hω ↦ by
      rw [heq hω]; exact hγ.2 ω hω⟩
  inner_iteratedDeriv {U} hU_sub hU_open {γ₁ γ₂} hγ₁ hγ₂ m {ω} hω := by
    have heq : Set.EqOn (fiberMapSection (fun ω _ ↦ LinearEquiv.refl ℍᵐᵒᵖ (t ω)) γ₁) γ₁ U :=
      fun z hz ↦ by
        rw [fiberMapSection_apply_of_mem _ (hU_sub hz) (hγ₁.2 z hz)]
        rfl
    rw [iteratedRightHolomDeriv_congr hU_open heq m hω,
      fiberMapSection_apply_of_mem _ (hU_sub hω) (hγ₂.2 ω hω)]
    rfl

/-- Evaluation of `QuatBundleEquiv.refl` on each fiber. -/
@[simp, grind =]
theorem QuatBundleEquiv.refl_fiberEquiv {Δ : Set ℂ} {t : ℂ → Submodule ℍᵐᵒᵖ E}
    {ω : ℂ} (hω : ω ∈ Δ) :
    (QuatBundleEquiv.refl Δ t).fiberEquiv ω hω = LinearEquiv.refl ℍᵐᵒᵖ (t ω) := by
  rfl

/-- Composition of two Hermitian right holomorphic bundle equivalences. -/
def QuatBundleEquiv.trans {Δ : Set ℂ} {t₁ t₂ t₃ : ℂ → Submodule ℍᵐᵒᵖ E}
    (Φ : QuatBundleEquiv Δ t₁ t₂) (Ψ : QuatBundleEquiv Δ t₂ t₃) :
    QuatBundleEquiv Δ t₁ t₃ where
  fiberEquiv ω hω := (Φ.fiberEquiv ω hω).trans (Ψ.fiberEquiv ω hω)
  map_section {U} hU_sub hU_open {γ} hγ := by
    have hΦγ := Φ.isRightHolomorphicSection_mapSection hU_sub hU_open hγ
    have hΨΦγ := Ψ.isRightHolomorphicSection_mapSection hU_sub hU_open hΦγ
    have heq : Set.EqOn
        (fiberMapSection (fun ω hω ↦ (Φ.fiberEquiv ω hω).trans (Ψ.fiberEquiv ω hω)) γ)
        (Ψ.mapSection (Φ.mapSection γ)) U := fun ω hω ↦ by
      have hωΔ : ω ∈ Δ := hU_sub hω
      have hγω : γ ω ∈ t₁ ω := hγ.2 ω hω
      have hΦω : Φ.mapSection γ ω ∈ t₂ ω := hΦγ.2 ω hω
      rw [fiberMapSection_apply_of_mem _ hωΔ hγω, LinearEquiv.trans_apply,
        Ψ.mapSection_apply_of_mem hωΔ hΦω]
      congr 2
      exact Subtype.ext (Φ.mapSection_apply_of_mem hωΔ hγω).symm
    exact ⟨(isRightHolomorphicOn_congr hU_open heq).mpr hΨΦγ.1, fun ω hω ↦ by
      rw [heq hω]; exact hΨΦγ.2 ω hω⟩
  inner_iteratedDeriv {U} hU_sub hU_open {γ₁ γ₂} hγ₁ hγ₂ m {ω} hω := by
    have hΦγ₁ := Φ.isRightHolomorphicSection_mapSection hU_sub hU_open hγ₁
    have hΦγ₂ := Φ.isRightHolomorphicSection_mapSection hU_sub hU_open hγ₂
    have heq : Set.EqOn
        (fiberMapSection (fun ω hω ↦ (Φ.fiberEquiv ω hω).trans (Ψ.fiberEquiv ω hω)) γ₁)
        (Ψ.mapSection (Φ.mapSection γ₁)) U := fun z hz ↦ by
      have hzΔ : z ∈ Δ := hU_sub hz
      have hγz : γ₁ z ∈ t₁ z := hγ₁.2 z hz
      have hΦz : Φ.mapSection γ₁ z ∈ t₂ z := hΦγ₁.2 z hz
      rw [fiberMapSection_apply_of_mem _ hzΔ hγz, LinearEquiv.trans_apply,
        Ψ.mapSection_apply_of_mem hzΔ hΦz]
      congr 2
      exact Subtype.ext (Φ.mapSection_apply_of_mem hzΔ hγz).symm
    have hγ₂_eq :
        fiberMapSection (fun ω hω ↦ (Φ.fiberEquiv ω hω).trans (Ψ.fiberEquiv ω hω)) γ₂ ω =
          Ψ.mapSection (Φ.mapSection γ₂) ω := by
      have hωΔ : ω ∈ Δ := hU_sub hω
      have hγ₂ω : γ₂ ω ∈ t₁ ω := hγ₂.2 ω hω
      have hΦω : Φ.mapSection γ₂ ω ∈ t₂ ω := hΦγ₂.2 ω hω
      rw [fiberMapSection_apply_of_mem _ hωΔ hγ₂ω, LinearEquiv.trans_apply,
        Ψ.mapSection_apply_of_mem hωΔ hΦω]
      congr 2
      exact Subtype.ext (Φ.mapSection_apply_of_mem hωΔ hγ₂ω).symm
    rw [iteratedRightHolomDeriv_congr hU_open heq m hω, hγ₂_eq,
      Φ.quatInner_iteratedRightHolomDeriv_mapSection hU_sub hU_open hγ₁ hγ₂ m hω,
      Ψ.quatInner_iteratedRightHolomDeriv_mapSection hU_sub hU_open hΦγ₁ hΦγ₂ m hω]

/-- Evaluation of `QuatBundleEquiv.trans` on each fiber. -/
@[simp, grind =]
theorem QuatBundleEquiv.trans_fiberEquiv {Δ : Set ℂ} {t₁ t₂ t₃ : ℂ → Submodule ℍᵐᵒᵖ E}
    (Φ : QuatBundleEquiv Δ t₁ t₂) (Ψ : QuatBundleEquiv Δ t₂ t₃)
    {ω : ℂ} (hω : ω ∈ Δ) :
    (Φ.trans Ψ).fiberEquiv ω hω = (Φ.fiberEquiv ω hω).trans (Ψ.fiberEquiv ω hω) := by
  rfl

/-- Restriction of a `QuatBundleEquiv` to a smaller base domain. -/
def QuatBundleEquiv.mono {Δ₁ Δ₂ : Set ℂ} {t₁ t₂ : ℂ → Submodule ℍᵐᵒᵖ E}
    (Φ : QuatBundleEquiv Δ₂ t₁ t₂) (hsub : Δ₁ ⊆ Δ₂) :
    QuatBundleEquiv Δ₁ t₁ t₂ where
  fiberEquiv ω hω := Φ.fiberEquiv ω (hsub hω)
  map_section {U} hU_sub hU_open {γ} hγ := by
    have hΦγ := Φ.isRightHolomorphicSection_mapSection (hU_sub.trans hsub) hU_open hγ
    have heq : Set.EqOn
        (fiberMapSection (fun ω hω ↦ Φ.fiberEquiv ω (hsub hω)) γ) (Φ.mapSection γ) U :=
      fun ω hω ↦ by
        rw [fiberMapSection_apply_of_mem _ (hU_sub hω) (hγ.2 ω hω),
          Φ.mapSection_apply_of_mem (hsub (hU_sub hω)) (hγ.2 ω hω)]
    exact ⟨(isRightHolomorphicOn_congr hU_open heq).mpr hΦγ.1, fun ω hω ↦ by
      rw [heq hω]; exact hΦγ.2 ω hω⟩
  inner_iteratedDeriv {U} hU_sub hU_open {γ₁ γ₂} hγ₁ hγ₂ m {ω} hω := by
    have heq : Set.EqOn
        (fiberMapSection (fun ω hω ↦ Φ.fiberEquiv ω (hsub hω)) γ₁) (Φ.mapSection γ₁) U :=
      fun z hz ↦ by
        rw [fiberMapSection_apply_of_mem _ (hU_sub hz) (hγ₁.2 z hz),
          Φ.mapSection_apply_of_mem (hsub (hU_sub hz)) (hγ₁.2 z hz)]
    rw [iteratedRightHolomDeriv_congr hU_open heq m hω,
      fiberMapSection_apply_of_mem _ (hU_sub hω) (hγ₂.2 ω hω),
      ← Φ.mapSection_apply_of_mem (hsub (hU_sub hω)) (hγ₂.2 ω hω)]
    exact Φ.quatInner_iteratedRightHolomDeriv_mapSection (hU_sub.trans hsub) hU_open hγ₁ hγ₂ m hω

/-- Evaluation of `QuatBundleEquiv.mono` on each fiber. -/
@[simp, grind =]
theorem QuatBundleEquiv.mono_fiberEquiv {Δ₁ Δ₂ : Set ℂ} {t₁ t₂ : ℂ → Submodule ℍᵐᵒᵖ E}
    (Φ : QuatBundleEquiv Δ₂ t₁ t₂) (hsub : Δ₁ ⊆ Δ₂) {ω : ℂ} (hω : ω ∈ Δ₁) :
    (Φ.mono hsub).fiberEquiv ω hω = Φ.fiberEquiv ω (hsub hω) := by
  rfl

/-- Every quaternionic unitary operator $U$ satisfying $t_2(\omega) = U(t_1(\omega))$ on $\Delta$
induces a canonical `QuatBundleEquiv Δ t₁ t₂`. -/
noncomputable def QuatBundleEquiv.ofUnitary [CompleteSpace E]
    {Δ : Set ℂ} {t₁ t₂ : ℂ → Submodule ℍᵐᵒᵖ E}
    (U : E →L[ℍᵐᵒᵖ] E) (hU : IsQuatUnitary U)
    (ht : ∀ ω ∈ Δ, t₂ ω = Submodule.map (U : E →ₗ[ℍᵐᵒᵖ] E) (t₁ ω)) :
    QuatBundleEquiv Δ t₁ t₂ := by
  let f : ∀ ω ∈ Δ, (t₁ ω) ≃ₗ[ℍᵐᵒᵖ] (t₂ ω) := fun ω hω ↦
    { toFun := fun v ↦ ⟨U v.1, by rw [ht ω hω]; exact ⟨v.1, v.2, rfl⟩⟩
      invFun := fun w ↦ ⟨quatAdjoint U w.1, by
        have hw : w.1 ∈ Submodule.map (U : E →ₗ[ℍᵐᵒᵖ] E) (t₁ ω) := ht ω hω ▸ w.2
        obtain ⟨x, hx, hUx⟩ := hw
        have hEq : quatAdjoint U w.1 = x := by
          rw [← hUx]
          exact DFunLike.congr_fun hU.1 x
        rwa [hEq]⟩
      left_inv := fun v ↦ Subtype.ext (DFunLike.congr_fun hU.1 v.1)
      right_inv := fun w ↦ Subtype.ext (DFunLike.congr_fun hU.2 w.1)
      map_add' := fun x y ↦ Subtype.ext (map_add U x.1 y.1)
      map_smul' := fun q x ↦ Subtype.ext (map_smul U q x.1) }
  refine ⟨f, ?_, ?_⟩
  · intro V hV_sub hV_open γ hγ
    have heq : Set.EqOn (fiberMapSection f γ) (fun ω ↦ U (γ ω)) V := fun ω hω ↦ by
      rw [fiberMapSection_apply_of_mem f (hV_sub hω) (hγ.2 ω hω)]; rfl
    refine ⟨(isRightHolomorphicOn_congr hV_open heq).mpr (hγ.1.comp_clm U), fun ω hω ↦ ?_⟩
    rw [heq hω, ht ω (hV_sub hω)]
    exact ⟨γ ω, hγ.2 ω hω, rfl⟩
  · intro V hV_sub hV_open γ₁ γ₂ hγ₁ hγ₂ m ω hω
    have heq : Set.EqOn (fiberMapSection f γ₁) (fun z ↦ U (γ₁ z)) V := fun z hz ↦ by
      rw [fiberMapSection_apply_of_mem f (hV_sub hz) (hγ₁.2 z hz)]; rfl
    rw [iteratedRightHolomDeriv_congr hV_open heq m hω,
      fiberMapSection_apply_of_mem f (hV_sub hω) (hγ₂.2 ω hω)]
    change quatInner (iteratedRightHolomDeriv m γ₁ ω) (γ₂ ω) =
      quatInner (iteratedRightHolomDeriv m (fun z ↦ U (γ₁ z)) ω) (U (γ₂ ω))
    rw [iteratedRightHolomDeriv_comp_clm hV_open hγ₁.1 U m hω, isQuatUnitary_quatInner_map hU]

/-- Underlying vector formula for `(QuatBundleEquiv.ofUnitary U hU ht).fiberEquiv`. -/
@[simp, grind =]
theorem QuatBundleEquiv.ofUnitary_fiberEquiv_apply [CompleteSpace E]
    {Δ : Set ℂ} {t₁ t₂ : ℂ → Submodule ℍᵐᵒᵖ E}
    (U : E →L[ℍᵐᵒᵖ] E) (hU : IsQuatUnitary U)
    (ht : ∀ ω ∈ Δ, t₂ ω = Submodule.map (U : E →ₗ[ℍᵐᵒᵖ] E) (t₁ ω))
    {ω : ℂ} (hω : ω ∈ Δ) (v : t₁ ω) :
    ((QuatBundleEquiv.ofUnitary U hU ht).fiberEquiv ω hω v : E) = U v.1 := by
  rfl

/-- Underlying vector formula for `((QuatBundleEquiv.ofUnitary U hU ht).fiberEquiv ω hω).symm`. -/
@[simp, grind =]
theorem QuatBundleEquiv.ofUnitary_fiberEquiv_symm_apply [CompleteSpace E]
    {Δ : Set ℂ} {t₁ t₂ : ℂ → Submodule ℍᵐᵒᵖ E}
    (U : E →L[ℍᵐᵒᵖ] E) (hU : IsQuatUnitary U)
    (ht : ∀ ω ∈ Δ, t₂ ω = Submodule.map (U : E →ₗ[ℍᵐᵒᵖ] E) (t₁ ω))
    {ω : ℂ} (hω : ω ∈ Δ) (w : t₂ ω) :
    (((QuatBundleEquiv.ofUnitary U hU ht).fiberEquiv ω hω).symm w : E) = quatAdjoint U w.1 := by
  rfl

/-- Evaluation of `(QuatBundleEquiv.ofUnitary U hU ht).mapSection` inside the domain. -/
theorem QuatBundleEquiv.ofUnitary_mapSection_apply_of_mem [CompleteSpace E]
    {Δ : Set ℂ} {t₁ t₂ : ℂ → Submodule ℍᵐᵒᵖ E}
    (U : E →L[ℍᵐᵒᵖ] E) (hU : IsQuatUnitary U)
    (ht : ∀ ω ∈ Δ, t₂ ω = Submodule.map (U : E →ₗ[ℍᵐᵒᵖ] E) (t₁ ω))
    {γ : ℂ → E} {ω : ℂ} (hω : ω ∈ Δ) (hγ : γ ω ∈ t₁ ω) :
    (QuatBundleEquiv.ofUnitary U hU ht).mapSection γ ω = U (γ ω) := by
  simp [hω, hγ]

/-- Equivalence predicate for Hermitian right holomorphic quaternionic vector bundles over
$\Delta$: `AreQuatBundleEquiv Δ t₁ t₂` holds when there exists a `QuatBundleEquiv Δ t₁ t₂`. -/
def AreQuatBundleEquiv (Δ : Set ℂ) (t₁ t₂ : ℂ → Submodule ℍᵐᵒᵖ E) : Prop :=
  Nonempty (QuatBundleEquiv Δ t₁ t₂)

/-- Definitional unfolding of `AreQuatBundleEquiv`. -/
theorem areQuatBundleEquiv_def (Δ : Set ℂ) (t₁ t₂ : ℂ → Submodule ℍᵐᵒᵖ E) :
    AreQuatBundleEquiv Δ t₁ t₂ = Nonempty (QuatBundleEquiv Δ t₁ t₂) := by
  rfl

/-- Logical characterization of `AreQuatBundleEquiv`. -/
@[simp, grind =]
theorem areQuatBundleEquiv_iff {Δ : Set ℂ} {t₁ t₂ : ℂ → Submodule ℍᵐᵒᵖ E} :
    AreQuatBundleEquiv Δ t₁ t₂ ↔ Nonempty (QuatBundleEquiv Δ t₁ t₂) :=
  Iff.rfl

/-- `AreQuatBundleEquiv` is reflexive. -/
@[refl]
theorem AreQuatBundleEquiv.refl (Δ : Set ℂ) (t : ℂ → Submodule ℍᵐᵒᵖ E) :
    AreQuatBundleEquiv Δ t t :=
  ⟨QuatBundleEquiv.refl Δ t⟩

/-- `AreQuatBundleEquiv` is transitive. -/
@[trans]
theorem AreQuatBundleEquiv.trans {Δ : Set ℂ} {t₁ t₂ t₃ : ℂ → Submodule ℍᵐᵒᵖ E}
    (h₁₂ : AreQuatBundleEquiv Δ t₁ t₂) (h₂₃ : AreQuatBundleEquiv Δ t₂ t₃) :
    AreQuatBundleEquiv Δ t₁ t₃ :=
  let ⟨Φ⟩ := h₁₂
  let ⟨Ψ⟩ := h₂₃
  ⟨Φ.trans Ψ⟩

/-- Bundle equivalence restricts to any subset of the base domain. -/
theorem AreQuatBundleEquiv.mono {Δ₁ Δ₂ : Set ℂ} {t₁ t₂ : ℂ → Submodule ℍᵐᵒᵖ E}
    (h : AreQuatBundleEquiv Δ₂ t₁ t₂) (hsub : Δ₁ ⊆ Δ₂) :
    AreQuatBundleEquiv Δ₁ t₁ t₂ :=
  let ⟨Φ⟩ := h
  ⟨Φ.mono hsub⟩

/-- Congruent curves always induce equivalent Hermitian right holomorphic quaternionic vector
bundles. -/
theorem AreCongruentCurves.areQuatBundleEquiv [CompleteSpace E]
    {Δ : Set ℂ} {t₁ t₂ : ℂ → Submodule ℍᵐᵒᵖ E} (h : AreCongruentCurves Δ t₁ t₂) :
    AreQuatBundleEquiv Δ t₁ t₂ := by
  obtain ⟨U, hU, hmap⟩ := h
  exact ⟨QuatBundleEquiv.ofUnitary U hU hmap⟩

end BundleEquiv

/-! ### 3. Theorem 4.3: Rigidity Theorem -/

section RigidityTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Module ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E]

/-- A `QuatBundleEquiv` pushes every local right holomorphic frame of $t_1$ over an open subset
$U \subseteq \Delta$ forward to a local right holomorphic frame of $t_2$ over $U$. -/
theorem QuatBundleEquiv.rightHolomorphicFrame_mapSection {Δ U : Set ℂ}
    {t₁ t₂ : ℂ → Submodule ℍᵐᵒᵖ E} {n : ℕ} {γ : Fin n → ℂ → E}
    (Φ : QuatBundleEquiv Δ t₁ t₂) (hU_sub : U ⊆ Δ) (hU_open : IsOpen U)
    (hγ : RightHolomorphicFrame t₁ U n γ) :
    RightHolomorphicFrame t₂ U n (fun i ↦ Φ.mapSection (γ i)) := by
  refine ⟨fun i ↦ (Φ.isRightHolomorphicSection_mapSection hU_sub hU_open
      (hγ.isRightHolomorphicSection i)).1, fun ω hω ↦ ?_⟩
  let e : t₁ ω ≃ₗ[ℍᵐᵒᵖ] t₂ ω := Φ.fiberEquiv ω (hU_sub hω)
  let v₁ : Fin n → t₁ ω := fun i ↦ ⟨γ i ω, hγ.apply_mem i hω⟩
  have hfun : (fun i : Fin n ↦ Φ.mapSection (γ i) ω) = (t₂ ω).subtype ∘ (e ∘ v₁) := by
    ext i
    exact Φ.mapSection_apply_of_mem (hU_sub hω) (hγ.apply_mem i hω)
  have hv₁_li : LinearIndependent ℍᵐᵒᵖ v₁ :=
    LinearIndependent.of_comp (t₁ ω).subtype (hγ.linearIndependent hω)
  have hev₁_li : LinearIndependent ℍᵐᵒᵖ (e ∘ v₁) :=
    hv₁_li.map' e.toLinearMap e.ker
  have hv₁_span : Submodule.span ℍᵐᵒᵖ (Set.range v₁) = ⊤ := by
    apply Submodule.map_injective_of_injective (t₁ ω).injective_subtype
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
    exact hγ.span_eq hω
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact hev₁_li.map' (t₂ ω).subtype (t₂ ω).ker_subtype
  · rw [hfun, Set.range_comp, ← Submodule.map_span, Set.range_comp,
      show (⇑e : t₁ ω → t₂ ω) = ⇑e.toLinearMap from rfl, ← Submodule.map_span,
      hv₁_span, Submodule.map_top, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]

variable [CompleteSpace E]

/-- Key inductive inner-product identity (equation `(\ref{eq1})` in the proof of Theorem 4.3):
for any `QuatBundleEquiv` $\Phi : E_{t_1} \to E_{t_2}$, any open $U \subseteq \Delta$, any local
right holomorphic sections $\gamma_1, \gamma_2$ of $t_1$ over $U$, and all $m, k \in \mathbb{N}$,
$\langle (\Phi\gamma_1)^{(m)}(\omega), (\Phi\gamma_2)^{(k)}(\omega) \rangle_{\mathbb{H}} =
\langle \gamma_1^{(m)}(\omega), \gamma_2^{(k)}(\omega) \rangle_{\mathbb{H}}$. -/
theorem QuatBundleEquiv.quatInner_iteratedRightHolomDeriv_eq {Δ U : Set ℂ}
    {t₁ t₂ : ℂ → Submodule ℍᵐᵒᵖ E} (Φ : QuatBundleEquiv Δ t₁ t₂)
    (hU_sub : U ⊆ Δ) (hU_open : IsOpen U) {γ₁ γ₂ : ℂ → E}
    (hγ₁ : IsRightHolomorphicSection t₁ U γ₁) (hγ₂ : IsRightHolomorphicSection t₁ U γ₂)
    (m k : ℕ) {ω : ℂ} (hω : ω ∈ U) :
    quatInner (iteratedRightHolomDeriv m (Φ.mapSection γ₁) ω)
        (iteratedRightHolomDeriv k (Φ.mapSection γ₂) ω) =
      quatInner (iteratedRightHolomDeriv m γ₁ ω) (iteratedRightHolomDeriv k γ₂ ω) := by
  have hΦγ₁ := Φ.isRightHolomorphicSection_mapSection hU_sub hU_open hγ₁
  have hΦγ₂ := Φ.isRightHolomorphicSection_mapSection hU_sub hU_open hγ₂
  induction k generalizing m ω with
  | zero =>
    simp only [iteratedRightHolomDeriv_zero]
    exact (Φ.quatInner_iteratedRightHolomDeriv_mapSection hU_sub hU_open hγ₁ hγ₂ m hω).symm
  | succ k ih =>
    have hev :
        (fun z : ℂ ↦ quatInner (iteratedRightHolomDeriv m (Φ.mapSection γ₁) z)
          (iteratedRightHolomDeriv k (Φ.mapSection γ₂) z)) =ᶠ[𝓝 ω]
        (fun z : ℂ ↦ quatInner (iteratedRightHolomDeriv m γ₁ z)
          (iteratedRightHolomDeriv k γ₂ z)) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU_open.mem_nhds hω, fun z hz ↦ ih m hz⟩
    have hfd :
        fderiv ℝ (fun z : ℂ ↦ quatInner (iteratedRightHolomDeriv m (Φ.mapSection γ₁) z)
          (iteratedRightHolomDeriv k (Φ.mapSection γ₂) z)) ω 1 =
        fderiv ℝ (fun z : ℂ ↦ quatInner (iteratedRightHolomDeriv m γ₁ z)
          (iteratedRightHolomDeriv k γ₂ z)) ω 1 :=
      congrArg (fun L ↦ L 1) (hev.fderiv_eq (𝕜 := ℝ))
    rw [fderiv_quatInner_rightHolomorphic_one
          (hΦγ₁.1.iteratedRightHolomDeriv hU_open m ω hω)
          (hΦγ₂.1.iteratedRightHolomDeriv hU_open k ω hω),
        fderiv_quatInner_rightHolomorphic_one
          (hγ₁.1.iteratedRightHolomDeriv hU_open m ω hω)
          (hγ₂.1.iteratedRightHolomDeriv hU_open k ω hω)] at hfd
    simp only [← iteratedRightHolomDeriv_succ] at hfd
    rw [ih (m + 1) hω] at hfd
    exact add_left_cancel hfd

omit [CompleteSpace E] in
private theorem eq_fiberEquiv_of_eq_on_frame
    {Δ U : Set ℂ} {t₁ t₂ : ℂ → Submodule ℍᵐᵒᵖ E} {n : ℕ} {γ : Fin n → ℂ → E}
    (Φ : QuatBundleEquiv Δ t₁ t₂) (A : E →L[ℍᵐᵒᵖ] E)
    (hU_sub : U ⊆ Δ) (hγ : RightHolomorphicFrame t₁ U n γ)
    {ω : ℂ} (hω : ω ∈ U) (hframe : ∀ i : Fin n, A (γ i ω) = Φ.mapSection (γ i) ω) :
    ∀ v : t₁ ω, A v.1 = (Φ.fiberEquiv ω (hU_sub hω) v : E) := by
  intro v
  have hv_span : v.1 ∈ Submodule.span ℍᵐᵒᵖ (Set.range (fun i ↦ γ i ω)) :=
    (hγ.span_eq hω).symm ▸ v.2
  have hmain : ∃ hx : v.1 ∈ t₁ ω, A v.1 = (Φ.fiberEquiv ω (hU_sub hω) ⟨v.1, hx⟩ : E) := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv_span
    · rintro _ ⟨i, rfl⟩
      refine ⟨hγ.apply_mem i hω, ?_⟩
      rw [hframe i, Φ.mapSection_apply_of_mem (hU_sub hω) (hγ.apply_mem i hω)]
    · exact ⟨(t₁ ω).zero_mem, by
        change A 0 = ((Φ.fiberEquiv ω (hU_sub hω) 0 : t₂ ω) : E)
        simp⟩
    · rintro x y _ _ ⟨hx, hAx⟩ ⟨hy, hAy⟩
      refine ⟨(t₁ ω).add_mem hx hy, ?_⟩
      change A (x + y) = (Φ.fiberEquiv ω (hU_sub hω) (⟨x, hx⟩ + ⟨y, hy⟩) : E)
      rw [map_add, map_add, Submodule.coe_add, hAx, hAy]
    · rintro q x _ ⟨hx, hAx⟩
      refine ⟨(t₁ ω).smul_mem q hx, ?_⟩
      change A (q • x) = (Φ.fiberEquiv ω (hU_sub hω) (q • ⟨x, hx⟩) : E)
      rw [map_smul, map_smul, SetLike.val_smul, hAx]
  exact hmain.2

/-- Strong fiberwise rigidity (Theorem 4.3): every `QuatBundleEquiv` $\Phi : E_{t_1} \to E_{t_2}$
between spanning right holomorphic curves over a connected open domain $\Delta \subseteq \mathbb{C}$
is realized by a unique global quaternionic unitary operator $U : E \to_L[\mathbb{H}^{\mathrm{op}}]
E$ agreeing with $\Phi|_{t_1(\omega)}$ on every fiber $\omega \in \Delta$. -/
theorem QuatBundleEquiv.existsUnique_quatUnitary
    {n : ℕ} {Δ : Set ℂ} {t₁ t₂ : ℂ → Submodule ℍᵐᵒᵖ E}
    (hΔ_open : IsOpen Δ) (hΔ_conn : IsConnected Δ)
    (ht₁ : IsRightHolomorphicCurve n Δ t₁) (ht₂ : IsRightHolomorphicCurve n Δ t₂)
    (hspan₁ : quatClosedSpan (⋃ ω ∈ Δ, (t₁ ω : Set E)) = ⊤)
    (hspan₂ : quatClosedSpan (⋃ ω ∈ Δ, (t₂ ω : Set E)) = ⊤)
    (Φ : QuatBundleEquiv Δ t₁ t₂) :
    ∃! U : E →L[ℍᵐᵒᵖ] E, IsQuatUnitary U ∧
      ∀ ω (hω : ω ∈ Δ) (v : t₁ ω), U v.1 = (Φ.fiberEquiv ω hω v : E) := by
  obtain ⟨ω₀, hω₀⟩ := hΔ_conn.nonempty
  obtain ⟨U₀, hU₀_sub, hU₀_open, hω₀_U₀, γ₀, hγ₀⟩ := ht₁ ω₀ hω₀
  obtain ⟨r₀, hr₀_pos, hB₀_U₀⟩ := Metric.isOpen_iff.mp hU₀_open ω₀ hω₀_U₀
  set B₀ : Set ℂ := Metric.ball ω₀ r₀
  have hB₀_sub : B₀ ⊆ Δ := hB₀_U₀.trans hU₀_sub
  have hω₀_B₀ : ω₀ ∈ B₀ := Metric.mem_ball_self hr₀_pos
  have hγ₀_B₀ : RightHolomorphicFrame t₁ B₀ n γ₀ := hγ₀.mono hB₀_U₀
  let η₀ : Fin n → ℂ → E := fun i ↦ Φ.mapSection (γ₀ i)
  have hη₀_B₀ : RightHolomorphicFrame t₂ B₀ n η₀ :=
    Φ.rightHolomorphicFrame_mapSection hB₀_sub Metric.isOpen_ball hγ₀_B₀
  have hv_span : quatClosedSpan
      (Set.range (fun p : ℕ × Fin n ↦ iteratedRightHolomDeriv p.1 (γ₀ p.2) ω₀)) = ⊤ :=
    ht₁.quatClosedSpan_iteratedDeriv_eq_top hΔ_open hΔ_conn hspan₁ hB₀_sub Metric.isOpen_ball
      hω₀_B₀ hγ₀_B₀
  have hw_span : quatClosedSpan
      (Set.range (fun p : ℕ × Fin n ↦ iteratedRightHolomDeriv p.1 (η₀ p.2) ω₀)) = ⊤ :=
    ht₂.quatClosedSpan_iteratedDeriv_eq_top hΔ_open hΔ_conn hspan₂ hB₀_sub Metric.isOpen_ball
      hω₀_B₀ hη₀_B₀
  have hinner : ∀ a b : ℕ × Fin n,
      quatInner (iteratedRightHolomDeriv a.1 (η₀ a.2) ω₀)
          (iteratedRightHolomDeriv b.1 (η₀ b.2) ω₀) =
        quatInner (iteratedRightHolomDeriv a.1 (γ₀ a.2) ω₀)
          (iteratedRightHolomDeriv b.1 (γ₀ b.2) ω₀) := fun a b ↦
    Φ.quatInner_iteratedRightHolomDeriv_eq hB₀_sub Metric.isOpen_ball
      (hγ₀_B₀.isRightHolomorphicSection a.2) (hγ₀_B₀.isRightHolomorphicSection b.2) a.1 b.1 hω₀_B₀
  obtain ⟨U, ⟨hU_unit, hU_deriv⟩, _⟩ :=
    existsUnique_quatUnitary_of_quatInner_eq hv_span hw_span hinner
  have hU_B₀_frame : ∀ i : Fin n, ∀ ω ∈ B₀, U (γ₀ i ω) = η₀ i ω := by
    intro i ω hω
    have hdiff_hol : IsRightHolomorphicOn (fun z ↦ U (γ₀ i z) - η₀ i z) B₀ :=
      ((hγ₀_B₀.isRightHolomorphicOn i).comp_clm U).sub (hη₀_B₀.isRightHolomorphicOn i)
    have hzero : U (γ₀ i ω) - η₀ i ω = 0 :=
      hdiff_hol.eqOn_zero_of_iteratedRightHolomDeriv_eq_zero Metric.isOpen_ball
        (convex_ball ω₀ r₀).isPreconnected hω₀_B₀ (fun k ↦ by
          rw [iteratedRightHolomDeriv_sub Metric.isOpen_ball
            ((hγ₀_B₀.isRightHolomorphicOn i).comp_clm U) (hη₀_B₀.isRightHolomorphicOn i) k hω₀_B₀,
            iteratedRightHolomDeriv_comp_clm Metric.isOpen_ball (hγ₀_B₀.isRightHolomorphicOn i)
              U k hω₀_B₀,
            hU_deriv (k, i), sub_self]) ω hω
    exact sub_eq_zero.mp hzero
  let W : Set ℂ := {ω ∈ Δ | ∀ (hω : ω ∈ Δ) (v : t₁ ω), U v.1 = (Φ.fiberEquiv ω hω v : E)}
  let V : Set ℂ := interior W
  have hB₀_sub_W : B₀ ⊆ W := fun ω hω ↦
    ⟨hB₀_sub hω, fun _ v ↦
      eq_fiberEquiv_of_eq_on_frame Φ U hB₀_sub hγ₀_B₀ hω (fun i ↦ hU_B₀_frame i ω hω) v⟩
  have hB₀_sub_V : B₀ ⊆ V := interior_maximal hB₀_sub_W Metric.isOpen_ball
  have hV_ne : (Δ ∩ V).Nonempty := ⟨ω₀, hω₀, hB₀_sub_V hω₀_B₀⟩
  have hV_closed_in_Δ : ∀ ω₁ ∈ Δ, ω₁ ∈ closure V → ω₁ ∈ V := by
    intro ω₁ hω₁ hcl
    obtain ⟨U₁, hU₁_sub, hU₁_open, hω₁_U₁, γ₁, hγ₁⟩ := ht₁ ω₁ hω₁
    obtain ⟨r₁, hr₁_pos, hB₁_U₁⟩ := Metric.isOpen_iff.mp hU₁_open ω₁ hω₁_U₁
    set B₁ : Set ℂ := Metric.ball ω₁ r₁
    have hB₁_sub : B₁ ⊆ Δ := hB₁_U₁.trans hU₁_sub
    have hγ₁_B₁ : RightHolomorphicFrame t₁ B₁ n γ₁ := hγ₁.mono hB₁_U₁
    have hη₁_B₁ : RightHolomorphicFrame t₂ B₁ n (fun i ↦ Φ.mapSection (γ₁ i)) :=
      Φ.rightHolomorphicFrame_mapSection hB₁_sub Metric.isOpen_ball hγ₁_B₁
    have hB₁_ne_V : (B₁ ∩ V).Nonempty :=
      mem_closure_iff.mp hcl B₁ Metric.isOpen_ball (Metric.mem_ball_self hr₁_pos)
    have hB₁_frame : ∀ i : Fin n, ∀ z ∈ B₁, U (γ₁ i z) = Φ.mapSection (γ₁ i) z := fun i ↦
      ((hγ₁_B₁.isRightHolomorphicOn i).comp_clm U).eqOn_of_eqOn_nonempty_open Metric.isOpen_ball
        (convex_ball ω₁ r₁).isPreconnected (hη₁_B₁.isRightHolomorphicOn i)
        Set.inter_subset_left (Metric.isOpen_ball.inter isOpen_interior) hB₁_ne_V fun w hw ↦ by
          have hwW : w ∈ W := interior_subset hw.2
          rw [Φ.mapSection_apply_of_mem (hB₁_sub hw.1) (hγ₁_B₁.apply_mem i hw.1)]
          exact hwW.2 (hB₁_sub hw.1) ⟨γ₁ i w, hγ₁_B₁.apply_mem i hw.1⟩
    have hB₁_sub_W : B₁ ⊆ W := fun z hz ↦
      ⟨hB₁_sub hz, fun _ v ↦
        eq_fiberEquiv_of_eq_on_frame Φ U hB₁_sub hγ₁_B₁ hz (fun i ↦ hB₁_frame i z hz) v⟩
    exact interior_maximal hB₁_sub_W Metric.isOpen_ball (Metric.mem_ball_self hr₁_pos)
  have hΔ_sub_V : Δ ⊆ V := by
    have hU2_open : IsOpen (Δ \ V) := by
      have hEq : Δ \ V = Δ ∩ (closure V)ᶜ := by
        ext ω
        simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_compl_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun hcl ↦ h2 (hV_closed_in_Δ ω h1 hcl)⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, fun hV ↦ h2 (subset_closure hV)⟩⟩
      rw [hEq]
      exact hΔ_open.inter isClosed_closure.isOpen_compl
    by_contra hnot
    obtain ⟨ω₁, hω₁_Δ, hω₁_notV⟩ := Set.not_subset.mp hnot
    obtain ⟨_, _, h1, _, h2⟩ := hΔ_conn.isPreconnected V (Δ \ V) isOpen_interior hU2_open
      (fun ω hω ↦ (em (ω ∈ V)).elim Or.inl fun h ↦ Or.inr ⟨hω, h⟩) hV_ne
      ⟨ω₁, hω₁_Δ, hω₁_Δ, hω₁_notV⟩
    exact h2 h1
  have hU_agree : ∀ ω (hω : ω ∈ Δ) (v : t₁ ω), U v.1 = (Φ.fiberEquiv ω hω v : E) :=
    fun ω hω v ↦ (interior_subset (hΔ_sub_V hω)).2 hω v
  refine ⟨U, ⟨hU_unit, hU_agree⟩, fun U' ⟨_, hU'_agree⟩ ↦ ?_⟩
  refine clm_eq_of_eqOn_quatClosedSpan_eq_top hspan₁ fun x hx ↦ ?_
  obtain ⟨ω, hω, hxω⟩ := Set.mem_iUnion₂.mp hx
  rw [hU'_agree ω hω ⟨x, hxω⟩, hU_agree ω hω ⟨x, hxω⟩]

/-- Theorem 4.3 (`\label{RT}`, Rigidity Theorem): Let $\Delta \subseteq \mathbb{C}$ be a connected
open domain and $t_1, t_2 : \Delta \to \mathcal{G}r(n, E)$ be right holomorphic curves with
$\bigvee_{\mathbb{H}} \{t_1(\omega) \mid \omega \in \Delta\} =
\bigvee_{\mathbb{H}} \{t_2(\omega) \mid \omega \in \Delta\} = E$. Then $t_1$ and $t_2$ are
congruent over $\Delta$ if and only if $E_{t_1}$ and $E_{t_2}$ are equivalent as Hermitian right
holomorphic quaternionic vector bundles over $\Delta$. -/
theorem rigidity_theorem {n : ℕ} {Δ : Set ℂ} {t₁ t₂ : ℂ → Submodule ℍᵐᵒᵖ E}
    (hΔ_open : IsOpen Δ) (hΔ_conn : IsConnected Δ)
    (ht₁ : IsRightHolomorphicCurve n Δ t₁) (ht₂ : IsRightHolomorphicCurve n Δ t₂)
    (hspan₁ : quatClosedSpan (⋃ ω ∈ Δ, (t₁ ω : Set E)) = ⊤)
    (hspan₂ : quatClosedSpan (⋃ ω ∈ Δ, (t₂ ω : Set E)) = ⊤) :
    AreCongruentCurves Δ t₁ t₂ ↔ AreQuatBundleEquiv Δ t₁ t₂ := by
  constructor
  · exact AreCongruentCurves.areQuatBundleEquiv
  · rintro ⟨Φ⟩
    obtain ⟨U, ⟨hU_unit, hU_agree⟩, _⟩ :=
      Φ.existsUnique_quatUnitary hΔ_open hΔ_conn ht₁ ht₂ hspan₁ hspan₂
    refine ⟨U, hU_unit, fun ω hω ↦ ?_⟩
    ext y
    rw [Submodule.mem_map]
    constructor
    · intro hy
      let v : t₁ ω := (Φ.fiberEquiv ω hω).symm ⟨y, hy⟩
      refine ⟨v.1, v.2, ?_⟩
      change U v.1 = y
      rw [hU_agree ω hω v]
      exact congrArg Subtype.val ((Φ.fiberEquiv ω hω).apply_symm_apply ⟨y, hy⟩)
    · rintro ⟨x, hx, rfl⟩
      change U x ∈ t₂ ω
      rw [hU_agree ω hω ⟨x, hx⟩]
      exact (Φ.fiberEquiv ω hω ⟨x, hx⟩).2

end RigidityTheorem

/-! ### 4. Theorem 4.4: Unitary Classification of $B_n^s(\Omega_q)$ -/

section UnitaryClassification

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Module ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] [CompleteSpace E]

/-- Quaternionic unitary equivalence of bounded operators implies congruence of their associated
Cowen--Douglas kernel curves over any complex subset $\Omega \subseteq \mathbb{C}$. -/
theorem IsQuatUnitarilyEquiv.areCongruentCurves_cowenDouglasCurve
    {Ω : Set ℂ} {T₁ T₂ : E →L[ℍᵐᵒᵖ] E} (h : IsQuatUnitarilyEquiv T₁ T₂) :
    AreCongruentCurves Ω (cowenDouglasCurve T₁) (cowenDouglasCurve T₂) := by
  obtain ⟨U, hU, hUT⟩ := h
  refine ⟨U, hU, fun ω _ ↦ ?_⟩
  ext y
  rw [mem_cowenDouglasCurve_iff, Submodule.mem_map]
  constructor
  · intro hy
    have hUU : U (quatAdjoint U y) = y := DFunLike.congr_fun hU.2 y
    refine ⟨quatAdjoint U y, ?_, hUU⟩
    rw [mem_cowenDouglasCurve_iff]
    have hcomm := DFunLike.congr_fun (mul_sQuadraticPencil_of_mul_eq hUT (ω : ℍ)) (quatAdjoint U y)
    change U (Quaternion.sQuadraticPencil (ω : ℍ) T₁ (quatAdjoint U y)) =
      Quaternion.sQuadraticPencil (ω : ℍ) T₂ (U (quatAdjoint U y)) at hcomm
    rw [hUU, hy] at hcomm
    have hleft := congrArg (quatAdjoint U) hcomm
    rw [map_zero] at hleft
    exact (DFunLike.congr_fun hU.1 _).symm.trans hleft
  · rintro ⟨x, hx, rfl⟩
    rw [mem_cowenDouglasCurve_iff] at hx
    have hcomm := DFunLike.congr_fun (mul_sQuadraticPencil_of_mul_eq hUT (ω : ℍ)) x
    change U (Quaternion.sQuadraticPencil (ω : ℍ) T₁ x) =
      Quaternion.sQuadraticPencil (ω : ℍ) T₂ (U x) at hcomm
    change Quaternion.sQuadraticPencil (ω : ℍ) T₂ (U x) = 0
    rw [← hcomm, hx, map_zero]

/-- Theorem 4.4 (axially reduced domain version): Two quaternionic Cowen--Douglas operators
$T_1, T_2 \in B_n^s(\Omega_{\mathrm{red}})$ on a connected open domain
$\Omega_{\mathrm{red}} \subseteq \mathbb{C} \setminus \mathbb{R}$ are quaternionically unitarily
equivalent if and only if their Hermitian right holomorphic vector bundles over
$\Omega_{\mathrm{red}}$ are equivalent. -/
theorem isQuatUnitarilyEquiv_iff_areQuatBundleEquiv_red
    {n : ℕ} {Ω_red : Set ℂ} {T₁ T₂ : E →L[ℍᵐᵒᵖ] E}
    (hΩ_open : IsOpen Ω_red) (hΩ_conn : IsConnected Ω_red)
    (hIm : ∀ ω ∈ Ω_red, ω.im ≠ 0)
    (hT₁ : IsQuatCowenDouglasRed n Ω_red T₁)
    (hT₂ : IsQuatCowenDouglasRed n Ω_red T₂) :
    IsQuatUnitarilyEquiv T₁ T₂ ↔
      AreQuatBundleEquiv Ω_red (cowenDouglasCurve T₁) (cowenDouglasCurve T₂) := by
  constructor
  · intro h
    exact (h.areCongruentCurves_cowenDouglasCurve (Ω := Ω_red)).areQuatBundleEquiv
  · intro hEquiv
    have ht₁ := hT₁.isRightHolomorphicCurve hΩ_open hIm
    have ht₂ := hT₂.isRightHolomorphicCurve hΩ_open hIm
    have hspan₁ : quatClosedSpan (⋃ ω ∈ Ω_red, (cowenDouglasCurve T₁ ω : Set E)) = ⊤ :=
      hT₁.quatClosedSpan_ker_eq_top
    have hspan₂ : quatClosedSpan (⋃ ω ∈ Ω_red, (cowenDouglasCurve T₂ ω : Set E)) = ⊤ :=
      hT₂.quatClosedSpan_ker_eq_top
    obtain ⟨V, hV_unit, hV_map⟩ :=
      (rigidity_theorem hΩ_open hΩ_conn ht₁ ht₂ hspan₁ hspan₂).mpr hEquiv
    obtain ⟨ω₀, hω₀⟩ := hΩ_conn.nonempty
    obtain ⟨r, hr_pos, hball_sub, γ, hγ⟩ :=
      hT₁.exists_rightHolomorphicFrame_ball hΩ_open hIm hω₀
    set B : Set ℂ := Metric.ball ω₀ r
    have hTball : IsQuatCowenDouglasRed n B T₁ :=
      hT₁.mono_subset hΩ_open hΩ_conn hIm hball_sub Metric.isOpen_ball
        ⟨ω₀, Metric.mem_ball_self hr_pos⟩
    have hVT_frame : ∀ i : Fin n, ∀ ω ∈ B, (V * T₁) (γ i ω) = (T₂ * V) (γ i ω) := by
      intro i ω hω
      have hsec₁ : IsRightHolomorphicSection (cowenDouglasCurve T₁) B (γ i) :=
        hγ.isRightHolomorphicSection i
      have hsec₂ : IsRightHolomorphicSection (cowenDouglasCurve T₂) B (fun z ↦ V (γ i z)) :=
        ⟨(hγ.isRightHolomorphicOn i).comp_clm V, fun z hz ↦ by
          rw [hV_map z (hball_sub hz)]
          exact ⟨γ i z, hγ.apply_mem i hz, rfl⟩⟩
      have heig₁ : T₁ (γ i ω) = γ i ω <• (ω : ℍ) :=
        hsec₁.mem_rightEigenspace Metric.isOpen_ball hω
      have heig₂ : T₂ (V (γ i ω)) = V (γ i ω) <• (ω : ℍ) :=
        hsec₂.mem_rightEigenspace Metric.isOpen_ball hω
      calc (V * T₁) (γ i ω)
          = V (T₁ (γ i ω)) := rfl
        _ = V (γ i ω <• (ω : ℍ)) := by rw [heig₁]
        _ = (V (γ i ω)) <• (ω : ℍ) := V.map_smul (op (ω : ℍ)) (γ i ω)
        _ = T₂ (V (γ i ω)) := heig₂.symm
        _ = (T₂ * V) (γ i ω) := rfl
    have hVT : V * T₁ = T₂ * V := by
      refine clm_eq_of_eqOn_quatClosedSpan_eq_top hTball.quatClosedSpan_ker_eq_top fun x hx ↦ ?_
      obtain ⟨ω, hω, hxω⟩ := Set.mem_iUnion₂.mp hx
      rw [← cowenDouglasCurve_def, ← hγ.span_eq hω] at hxω
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [map_add, map_add, ha, hb])
        (fun q a _ ha ↦ by rw [map_smul, map_smul, ha]) hxω
      rintro _ ⟨i, rfl⟩
      exact hVT_frame i ω hω
    exact ⟨V, hV_unit, hVT⟩

/-- Theorem 4.4 (`\label{MT}`, Unitary Classification of $B_n^s(\Omega_q)$): Let
$\Omega_q \subseteq \mathbb{H} \setminus \mathbb{R}$ be an axially symmetric connected open domain
and let $T_1, T_2 \in B_n^s(\Omega_q)$. Then $T_1$ and $T_2$ are quaternionically unitarily
equivalent if and only if their associated Hermitian right holomorphic quaternionic vector bundles
over $\Omega_{\mathrm{red}}$ are equivalent. -/
theorem isQuatUnitarilyEquiv_iff_areQuatBundleEquiv
    {n : ℕ} {Ω_q : Set ℍ} {T₁ T₂ : E →L[ℍᵐᵒᵖ] E}
    (hΩ_sym : Quaternion.IsAxiallySymmetric Ω_q)
    (hΩ_open : IsOpen Ω_q) (hΩ_conn : IsConnected Ω_q)
    (hΩ_im : ∀ ω ∈ Ω_q, ω.im ≠ 0)
    (hT₁ : IsQuatCowenDouglas n Ω_q T₁)
    (hT₂ : IsQuatCowenDouglas n Ω_q T₂) :
    IsQuatUnitarilyEquiv T₁ T₂ ↔
      AreQuatBundleEquiv (axiallyReducedSet Ω_q) (cowenDouglasCurve T₁) (cowenDouglasCurve T₂) := by
  have hdisj : Disjoint Ω_q (Set.range ((↑) : ℝ → ℍ)) :=
    Set.disjoint_left.mpr fun ω hω hreal ↦ hΩ_im ω hω (mem_range_coe_real_iff_im_eq_zero.mp hreal)
  exact isQuatUnitarilyEquiv_iff_areQuatBundleEquiv_red
    (isOpen_axiallyReducedSet hΩ_open hdisj)
    (isConnected_axiallyReducedSet hΩ_conn)
    (fun ω hω ↦ (axiallyReducedSet_subset_upperHalfPlane hdisj hω).ne')
    ((isQuatCowenDouglas_iff_red hΩ_sym T₁).mp hT₁)
    ((isQuatCowenDouglas_iff_red hΩ_sym T₂).mp hT₂)

end UnitaryClassification

end Papers.arxiv_2510_19523
