module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni da Silva Nunes, Jaime Ripoll, "A
   lower bound of the energy functional of a class of vector fields and a characterization of
   the sphere", arXiv:2504.18975 (v1), https://arxiv.org/abs/2504.18975. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.ObataRigidity
public import PaperLib.Geometry.Riemannian.VectorFieldEnergy
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Papers.arxiv_2504_18975.CohomogeneityOne
public import Papers.arxiv_2504_18975.EquivariantCriticality
public import Papers.arxiv_2504_18975.NormalFrameIdentities
public import Papers.arxiv_2504_18975.SphereInfimum
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import PaperLib.Geometry.GeometricFlowsMinMax.PerelmanScaling
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt

/-!
# Lower Bound and Spherical Rigidity for Cohomogeneity-1 Invariant Vector Fields

This module formalizes Section 3 and the main theorem (Theorem `\ref{main}`) of Nunes and Ripoll
(`arXiv:2504.18975v1`, *"A lower bound of the energy functional of a class of vector fields and a
characterization of the sphere"*):

1. **Invariant energy lower bound (`vectorFieldEnergy_ge_of_isInvariant_isotropy`)**:
   On a compact, boundaryless smooth Riemannian $n$-manifold ($n \ge 2$) with
   $\mathrm{Ric}_M \ge (n - 1) k^2$ and a cohomogeneity-$1$ isometric action of $G$ admitting a
   separating principal-orbit distance $d : M \to [a, b]$ and satisfying the repaired isotropy
   conditions (`IsIsotropyTangentiallyFixedPointFree` on $M^*$ and `IsIsotropyFixedPointFreeAt` on
   $M \setminus M^*$), every nonzero smooth $G$-invariant vector field
   $V \in \Xi(M) \setminus \{0\}$ satisfies $F(V) \ge k^2$.
2. **Variational criticality and rough-Laplacian eigenvalue
   (`roughLaplacian_eq_sq_smul_of_vectorFieldEnergy_eq`)**:
   Any nonzero smooth $G$-invariant vector field attaining $F(V) = k^2$ minimizes $F$ on
   $\Xi(M)^G \setminus \{0\}$, hence is critical on $\Xi(M)^G$, critical on all of $\Xi(M)$ by
   Theorem `\ref{inv}`, and satisfies $\nabla^* \nabla V = k^2 V$.
3. **Normal-frame algebraic/ODE chain (`principal_normal_ode_of_vectorFieldEnergy_mgradient_eq`)**:
   Formalizes the pointwise equations `\eqref{f}`, `\eqref{B}`, `\eqref{z}`, `\eqref{phi}`,
   `\eqref{p}`, $N(N(f)) = -k^2 f$, and $\Delta(N(f)) = -n k^2 N(f)$ on the principal set $M^*$,
   deducing $\Delta(\Delta h) = -n k^2 \Delta h$ globally on $M$ with $\Delta h$ nonconstant
   (`laplaceBeltrami_laplaceBeltrami_eq_neg_mul`).
4. **Main theorem (`exists_riemannianIsometry_sphere_of_vectorFieldEnergy_eq`, `main_theorem`)**:
   Applies Obata's rigidity theorem (`PaperLib.Geometry.Riemannian.ObataRigidity`) to conclude
   that equality $F(V) = k^2$ ($k > 0$, $n = d + 1 \ge 2$) implies $M$ is globally smoothly
   isometric to the round sphere $\mathbb{S}_k^{d+1}$ of constant sectional curvature $k^2$, and
   combines this with Theorem `\ref{inf}` (`SphereInfimum`) for the full characterization.

## Main declarations

* `Papers.«arxiv-2504.18975».vectorFieldEnergy_ge_of_isInvariant_isotropy`
* `Papers.«arxiv-2504.18975».isVectorFieldEnergyCriticalOnInvariant_of_minimizer`
* `Papers.«arxiv-2504.18975».roughLaplacian_eq_sq_smul_of_vectorFieldEnergy_eq`
* `Papers.«arxiv-2504.18975».principal_normal_ode_of_vectorFieldEnergy_mgradient_eq`
* `Papers.«arxiv-2504.18975».laplaceBeltrami_laplaceBeltrami_eq_neg_mul`
* `Papers.«arxiv-2504.18975».exists_riemannianIsometry_sphere_of_vectorFieldEnergy_eq`
* `Papers.«arxiv-2504.18975».main_theorem`

## Source correspondence

* `main.tex` (`arXiv:2504.18975v1`):
  * Section 1, Theorem `\ref{main}` (lines 113–125):
    `vectorFieldEnergy_ge_of_isInvariant_isotropy`,
    `exists_riemannianIsometry_sphere_of_vectorFieldEnergy_eq`, `main_theorem`.
  * Section 3, proof of Theorem `\ref{main}` (lines 360–521):
    `principal_normal_ode_of_vectorFieldEnergy_mgradient_eq` (equations `\eqref{f}`,
    `\eqref{B}`, `\eqref{z}`, `\eqref{phi}`, `\eqref{p}`, `N(N(f)) = -k^2 f`,
    `\Delta(N(f)) = -n k^2 N(f)`), `laplaceBeltrami_laplaceBeltrami_eq_neg_mul` (using the
    geometric sign $\Delta = \mathrm{div}\circ\mathrm{grad}$ throughout, so eigenfunctions on
    $\mathbb{S}_k^n$ satisfy $\Delta u = -n k^2 u$).
-/

public section

open Bundle CovariantDerivative FiberBundle Function LinearMap Manifold MeasureTheory Metric Module
  Riemannian Set TauCeti TauCeti.Manifold Topology VectorField
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2504_18975

/-- Dimension fact `finrank ℝ (EuclideanSpace ℝ (Fin (d + 2))) = (d + 1) + 1` for round spheres
$\mathbb{S}_k^{d+1} \subset \mathbb{R}^{d+2}$. -/
local instance instFactFinrankEuclideanSpaceAddTwo (d : ℕ) :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 2))) = (d + 1) + 1) :=
  ⟨by simp⟩

private lemma tensorInner_self_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (A : V →ₗ[ℝ] V) :
    tensorInner A A =
      ∑ i, ∑ j, inner ℝ (A (stdOrthonormalBasis ℝ V i)) (stdOrthonormalBasis ℝ V j) ^ 2 := by
  simp only [tensorInner_def, sq]

private lemma tensorInner_symm_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (A B : V →ₗ[ℝ] V) :
    tensorInner A B = tensorInner B A := by
  simp only [tensorInner_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma continuous_tensorSqNorm_leviCivita_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    Continuous
      (fun x ↦ tensorSqNorm I (fun y ↦ ((leviCivitaConnection I M) X y).toLinearMap) x) := by
  classical
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)
  let _ : IsManifold I ((0 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (WithTop.coe_le_coe.mpr le_top)
  let _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (WithTop.coe_le_coe.mpr le_top)
  let _ : ContMDiffVectorBundle 0 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let _ : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    _root_.IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  rw [continuous_iff_continuousAt]; intro x
  let e := trivializationAt E (TangentSpace I) x
  let eh := e.continuousLinearMap (RingHom.id ℝ) e; let c := Module.finBasis ℝ E
  let hb (i : Fin (Module.finrank ℝ E)) (y : M) : TangentSpace I y :=
    if hy : y ∈ e.baseSet then e.orthonormalBasis c ⟨y, hy⟩ i else 0
  have hx_mem : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  have hb_on (i : Fin (Module.finrank ℝ E)) : ContMDiffOn I I.tangent 0 (T% (hb i)) e.baseSet :=
    (e.contMDiffOn_orthonormalBasis (I := I) (n := 0) c i).congr fun y hy ↦ by simp [hb, hy]
  have hb_cd (i : Fin (Module.finrank ℝ E)) : ContMDiffAt I I.tangent 0 (T% (hb i)) x :=
    (hb_on i).contMDiffAt (e.open_baseSet.mem_nhds hx_mem)
  have hAX := contMDiffOn_leviCivitaConnection (I := I) (n := 0) (m := ∞) (k := ∞)
    e.open_baseSet (by simp) (by simp) (hX.contMDiffOn.of_le (by simp))
  have hAX_loc : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E) 0
      (fun y ↦ (eh ⟨y, leviCivitaConnection I M X y⟩).2) e.baseSet := by
    rw [← eh.contMDiffOn_section_iff e.open_baseSet (by simp [eh])]; exact hAX
  have hterm (i j : Fin (Module.finrank ℝ E)) :
      ContinuousAt (fun y ↦ inner ℝ ((leviCivitaConnection I M) X y (hb i y)) (hb j y) ^ 2) x := by
    have hbi_on : ContMDiffOn I 𝓘(ℝ, E) 0 (fun y ↦ (e ⟨y, hb i y⟩).2) e.baseSet :=
      (e.contMDiffOn_section_iff e.open_baseSet (by simp [e])).1 (hb_on i)
    have hXi_triv_on : ContMDiffOn I 𝓘(ℝ, E) 0
        (fun y ↦ (e ⟨y, (leviCivitaConnection I M) X y (hb i y)⟩).2) e.baseSet := by
      refine (hAX_loc.clm_apply hbi_on).congr fun y hy ↦ ?_
      simp only [eh, Bundle.Trivialization.continuousLinearMap_apply,
        ContinuousLinearMap.comp_apply, e.symmL_apply hy,
        e.continuousLinearMapAt_apply_of_mem ℝ hy, e.symm_apply_apply_mk hy (hb i y)]
    have hXi : ContinuousAt (T% (fun y ↦ (leviCivitaConnection I M) X y (hb i y))) x :=
      (((e.contMDiffOn_section_iff e.open_baseSet (by simp [e])).2 hXi_triv_on).contMDiffAt
        (e.open_baseSet.mem_nhds hx_mem)).continuousAt
    exact (hXi.inner_bundle (hb_cd j).continuousAt).pow 2
  have hsum_inner (i : Fin (Module.finrank ℝ E)) :
      ContinuousAt (fun y ↦ ∑ j, inner ℝ ((leviCivitaConnection I M) X y (hb i y)) (hb j y) ^ 2)
        x := by
    let U : Finset (Fin (Module.finrank ℝ E)) := Finset.univ
    change ContinuousAt
      (fun y ↦ ∑ j ∈ U, inner ℝ ((leviCivitaConnection I M) X y (hb i y)) (hb j y) ^ 2) x
    induction U using Finset.induction_on with
    | empty => simpa using continuousAt_const
    | insert j s hjs ih =>
      have heq : (fun y ↦ ∑ k ∈ insert j s,
            inner ℝ ((leviCivitaConnection I M) X y (hb i y)) (hb k y) ^ 2) =
          fun y ↦ inner ℝ ((leviCivitaConnection I M) X y (hb i y)) (hb j y) ^ 2 +
            ∑ k ∈ s, inner ℝ ((leviCivitaConnection I M) X y (hb i y)) (hb k y) ^ 2 :=
        funext fun y ↦ Finset.sum_insert hjs
      rw [heq]; exact (hterm i j).add ih
  have hsum_cont : ContinuousAt (fun y ↦ ∑ i, ∑ j,
      inner ℝ ((leviCivitaConnection I M) X y (hb i y)) (hb j y) ^ 2) x := by
    let U : Finset (Fin (Module.finrank ℝ E)) := Finset.univ
    change ContinuousAt (fun y ↦ ∑ i ∈ U, ∑ j,
      inner ℝ ((leviCivitaConnection I M) X y (hb i y)) (hb j y) ^ 2) x
    induction U using Finset.induction_on with
    | empty => simpa using continuousAt_const
    | insert i s his ih =>
      have heq : (fun y ↦ ∑ k ∈ insert i s, ∑ j,
            inner ℝ ((leviCivitaConnection I M) X y (hb k y)) (hb j y) ^ 2) =
          fun y ↦ (∑ j, inner ℝ ((leviCivitaConnection I M) X y (hb i y)) (hb j y) ^ 2) +
            ∑ k ∈ s, ∑ j, inner ℝ ((leviCivitaConnection I M) X y (hb k y)) (hb j y) ^ 2 :=
        funext fun y ↦ Finset.sum_insert his
      rw [heq]; exact (hsum_inner i).add ih
  have hev : (fun y ↦ ∑ i, ∑ j,
        inner ℝ ((leviCivitaConnection I M) X y (hb i y)) (hb j y) ^ 2) =ᶠ[𝓝 x]
      fun y ↦ tensorSqNorm I (fun z ↦ ((leviCivitaConnection I M) X z).toLinearMap) y := by
    filter_upwards [e.open_baseSet.mem_nhds hx_mem] with y hy
    have hby : ∀ i, hb i y = e.orthonormalBasis c ⟨y, hy⟩ i := fun i ↦ dite_eq_left hy
    have h1 : tensorSqNorm I (fun z ↦ ((leviCivitaConnection I M) X z).toLinearMap) y =
        tensorInner ((leviCivitaConnection I M) X y).toLinearMap
          ((leviCivitaConnection I M) X y).toLinearMap := by
      simp only [tensorSqNorm_def, tensorInner_def, ContinuousLinearMap.coe_coe, sq]
    rw [h1, tensorInner_eq_sum_of_orthonormalBasis _ _ (e.orthonormalBasis c ⟨y, hy⟩)]
    simp_rw [hby, sq]
    rfl
  exact hsum_cont.congr_of_eventuallyEq hev.symm

/-! ### 1. Lower bound on $F(V)$ for cohomogeneity-1 invariant vector fields -/

section LowerBoundAndCriticality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [I.Boundaryless]
  [T2Space M] [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Theorem `\ref{main}`, lower bound (`arXiv:2504.18975v1`, Section 3, `(\ref{eq})`)**:
On a compact, boundaryless smooth Riemannian $n$-manifold ($n \ge 2$) with
$\mathrm{Ric}_M \ge (n - 1) k^2$ and a cohomogeneity-$1$ isometric action of $G$ satisfying the
isotropy conditions of Proposition `\ref{corolario}` and Lemma `\ref{operator}`, every nonzero
smooth $G$-invariant vector field $V \in \Xi(M) \setminus \{0\}$ satisfies $F(V) \ge k^2$. -/
theorem vectorFieldEnergy_ge_of_isInvariant_isotropy
    {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
    {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
    {φ : G →* TauCeti.Isom I M}
    {M_star : Set M} {d : M → ℝ} {a b : ℝ}
    (hprin : IsCohomogeneityOnePrincipalSet I IG φ M_star)
    (hdist : IsSeparatingPrincipalDistance I IG φ M_star d a b)
    (hn : 2 ≤ Module.finrank ℝ E)
    (hfree : IsIsotropyTangentiallyFixedPointFree I IG φ M_star)
    (hsing : ∀ p, p ∉ M_star → IsIsotropyFixedPointFreeAt I φ p)
    {k : ℝ}
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * k ^ 2 * ‖v‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x v v)
    {V : Π p : M, TangentSpace I p} (hV_smooth : CMDiff ∞ (T% V))
    (hV_inv : IsInvariantVectorField I φ V) (hne : ∃ x : M, V x ≠ 0) :
    k ^ 2 ≤ vectorFieldEnergy I V := by
  obtain ⟨h, hh_cd, _, hgrad⟩ :=
    exists_mgradient_eq_of_isInvariant_isotropy hprin hdist hfree hsing hV_smooth hV_inv
  rw [← hgrad]
  rw [← hgrad] at hne
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by
    convert (inferInstance : IsManifold I ∞ M); simp
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (WithTop.coe_le_coe.mpr le_top)
  let μ := TauCeti.riemannianVolume I M
  let n : ℝ := Module.finrank ℝ E
  have hn_ge2 : (2 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn
  have hn1_pos : 0 < n - 1 := by linarith
  have hgrad_cd : CMDiff ∞ (T% (mgradient I h)) := contMDiff_mgradient (by simpa using hh_cd)
  have hL2_pos : 0 < vectorFieldL2NormSq I (mgradient I h) :=
    vectorFieldL2NormSq_pos I hgrad_cd.continuous hne
  let b : ∀ x : M, OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    fun x ↦ stdOrthonormalBasis ℝ (TangentSpace I x)
  have hhess_eq : ∀ x : M,
      (∑ i, ∑ j, hessian I h x (b x i) (b x j) ^ 2) =
        tensorSqNorm I (fun y ↦ ((leviCivitaConnection I M) (mgradient I h) y).toLinearMap) x := by
    intro x
    rw [← hessianSqNorm_eq_sum_of_orthonormalBasis I h x (b x),
      tensorSqNorm_leviCivita_mgradient_eq_hessianSqNorm]
  have hH_int : Integrable (fun x ↦ tensorSqNorm I
      (fun y ↦ ((leviCivitaConnection I M) (mgradient I h) y).toLinearMap) x) μ :=
    (continuous_tensorSqNorm_leviCivita_apply I hgrad_cd).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hRic_int : Integrable (fun x ↦
      (leviCivitaConnection I M).ricciTensor x (mgradient I h x) (mgradient I h x)) μ := by
    have hcomb := integrable_sum_hessian_sq_add_ricci hh_cd (HasCompactSupport.of_compactSpace h) b
    simp_rw [hhess_eq] at hcomb
    exact (hcomb.sub hH_int).congr (Filter.Eventually.of_forall fun x ↦ add_sub_cancel_left _ _)
  have hL2_int : Integrable (fun x : M ↦ ‖mgradient I h x‖ ^ 2) μ := by
    simpa only [real_inner_self_eq_norm_sq] using
      (hgrad_cd.continuous.inner_bundle hgrad_cd.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hint_ric : (n - 1) * k ^ 2 * vectorFieldL2NormSq I (mgradient I h) ≤
      ∫ x, (leviCivitaConnection I M).ricciTensor x (mgradient I h x) (mgradient I h x) ∂μ := by
    rw [vectorFieldL2NormSq_def, ← integral_const_mul]
    exact integral_mono (hL2_int.const_mul ((n - 1) * k ^ 2)) hRic_int
      fun x ↦ hRic x (mgradient I h x)
  have hboch := vectorFieldEnergy_mgradient_ge I hn hh_cd hne
  change 1 / ((n - 1) * vectorFieldL2NormSq I (mgradient I h)) *
      ∫ x, (leviCivitaConnection I M).ricciTensor x (mgradient I h x) (mgradient I h x) ∂μ ≤
    vectorFieldEnergy I (mgradient I h) at hboch
  have hden_pos : 0 < (n - 1) * vectorFieldL2NormSq I (mgradient I h) := mul_pos hn1_pos hL2_pos
  have hmul : k ^ 2 ≤ 1 / ((n - 1) * vectorFieldL2NormSq I (mgradient I h)) *
      ∫ x, (leviCivitaConnection I M).ricciTensor x (mgradient I h x) (mgradient I h x) ∂μ := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hden_pos]
    linarith
  exact hmul.trans hboch

omit [I.Boundaryless] [T2Space M] in
/-- Any global minimizer of `vectorFieldEnergy` among nonzero smooth $G$-invariant vector fields
is a critical point of `vectorFieldEnergy` restricted to $G$-invariant vector fields. -/
theorem isVectorFieldEnergyCriticalOnInvariant_of_minimizer
    {G : Type*} [Group G] (φ : G →* TauCeti.Isom I M)
    {V : Π p : M, TangentSpace I p} (hV_smooth : CMDiff ∞ (T% V))
    (hV_inv : IsInvariantVectorField I φ V) (hne : ∃ x : M, V x ≠ 0)
    (hmin : ∀ W : Π p : M, TangentSpace I p, CMDiff ∞ (T% W) →
      IsInvariantVectorField I φ W → (∃ x : M, W x ≠ 0) →
      vectorFieldEnergy I V ≤ vectorFieldEnergy I W) :
    IsVectorFieldEnergyCriticalOnInvariant I φ V := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (WithTop.coe_le_coe.mpr le_top)
  refine ⟨hV_smooth, hV_inv, hne, fun Y hY_smooth hY_inv ↦ ?_⟩
  let lam := vectorFieldEnergy I V
  let A := vectorFieldDirichletInner I V Y - lam * vectorFieldL2Inner I V Y
  let B := vectorFieldDirichletEnergy I Y - lam * vectorFieldL2NormSq I Y
  have ⟨x₀, hx₀⟩ := hne
  let δ : ℝ := ‖V x₀‖ / (‖Y x₀‖ + 1)
  have hδ_pos : 0 < δ := div_pos (norm_pos_iff.mpr hx₀) (by positivity)
  have hquad (t : ℝ) (ht : |t| < δ) : 0 ≤ 2 * t * A + t ^ 2 * B := by
    let W : Π p : M, TangentSpace I p := V + t • Y
    have hW_smooth : CMDiff ∞ (T% W) :=
      hV_smooth.add_section ((contMDiff_const (c := t)).smul_section hY_smooth)
    have hW_inv : IsInvariantVectorField I φ W := fun g x ↦ by
      change mfderiv I I (φ g) x (V x + t • Y x) = V (φ g x) + t • Y (φ g x)
      rw [map_add, map_smul, hV_inv g x, hY_inv g x]
    have hW_ne : ∃ x : M, W x ≠ 0 := by
      refine ⟨x₀, fun h0 ↦ ?_⟩
      have hsub : ‖V x₀‖ ≤ |t| * ‖Y x₀‖ := by
        have hv : V x₀ = -(t • Y x₀) := eq_neg_of_add_eq_zero_left h0
        rw [hv, norm_neg, norm_smul, Real.norm_eq_abs]
      have hlt : |t| * (‖Y x₀‖ + 1) < ‖V x₀‖ := (lt_div_iff₀ (by positivity)).mp ht
      nlinarith [abs_nonneg t]
    have hW_cont : Continuous (T% W) := hW_smooth.continuous
    have hL2_pos : 0 < vectorFieldL2NormSq I W := vectorFieldL2NormSq_pos I hW_cont hW_ne
    have hle : lam ≤ vectorFieldEnergy I W := hmin W hW_smooth hW_inv hW_ne
    rw [vectorFieldEnergy_def, le_div_iff₀ hL2_pos] at hle
    have hdir : vectorFieldDirichletEnergy I W =
        vectorFieldDirichletEnergy I V + 2 * t * vectorFieldDirichletInner I V Y +
          t ^ 2 * vectorFieldDirichletEnergy I Y := by
      rw [vectorFieldDirichletEnergy_def, vectorFieldDirichletEnergy_def,
        vectorFieldDirichletInner_def, vectorFieldDirichletEnergy_def]
      let nablaV : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
        fun x ↦ ((leviCivitaConnection I M) V x).toLinearMap
      let nablaY : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
        fun x ↦ ((leviCivitaConnection I M) Y x).toLinearMap
      let nablaW : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
        fun x ↦ ((leviCivitaConnection I M) W x).toLinearMap
      have hcov_W (x : M) : nablaW x = nablaV x + t • nablaY x := by
        ext v
        have hlin := DFunLike.congr_fun
          ((leviCivitaConnection I M).isCovariantDerivativeOnUniv.add
            (hV_smooth.mdifferentiableAt (by simp))
            (((contMDiff_const (c := t)).smul_section hY_smooth).mdifferentiableAt (by simp))
            (Set.mem_univ x)) v
        have hsm := (leviCivitaConnection I M).covariantDerivative_smul_section_apply
          (mdifferentiableAt_const (c := t)) (hY_smooth.mdifferentiableAt (by simp)) v
        rw [mvfderiv_const, zero_apply, zero_smul, add_zero] at hsm
        change (leviCivitaConnection I M) (V + (fun _ : M ↦ t) • Y) x v =
          (leviCivitaConnection I M) V x v + t • (leviCivitaConnection I M) Y x v
        rw [hlin, add_apply, hsm]
      have hpt (x : M) :
          tensorSqNorm I nablaW x =
            tensorSqNorm I nablaV x + 2 * t * tensorInner (nablaV x) (nablaY x) +
              t ^ 2 * tensorSqNorm I nablaY x := by
        rw [tensorSqNorm_def, tensorSqNorm_def, tensorSqNorm_def,
          ← tensorInner_self_apply, ← tensorInner_self_apply, ← tensorInner_self_apply,
          hcov_W, tensorInner_add_right,
          tensorInner_symm_apply (nablaV x + t • nablaY x) (nablaV x),
          tensorInner_symm_apply (nablaV x + t • nablaY x) (t • nablaY x),
          tensorInner_add_right, tensorInner_add_right,
          tensorInner_smul_right,
          tensorInner_symm_apply (t • nablaY x) (nablaV x),
          tensorInner_smul_right,
          tensorInner_smul_right,
          tensorInner_symm_apply (t • nablaY x) (nablaY x),
          tensorInner_smul_right]
        ring
      change ∫ x, tensorSqNorm I nablaW x ∂TauCeti.riemannianVolume I M = _
      simp_rw [hpt]
      have hint_VV := (continuous_tensorSqNorm_leviCivita_apply I hV_smooth)
        |>.integrable_of_hasCompactSupport
          (μ := TauCeti.riemannianVolume I M) (HasCompactSupport.of_compactSpace _)
      have hint_YY := (continuous_tensorSqNorm_leviCivita_apply I hY_smooth)
        |>.integrable_of_hasCompactSupport
          (μ := TauCeti.riemannianVolume I M) (HasCompactSupport.of_compactSpace _)
      have hint_VY : Integrable (fun x ↦ tensorInner (nablaV x) (nablaY x))
          (TauCeti.riemannianVolume I M) := by
        let nablaVY : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
          fun x ↦ ((leviCivitaConnection I M) (V + Y) x).toLinearMap
        have hpol (x : M) :
            tensorInner (nablaV x) (nablaY x) =
            (1 / 2 : ℝ) * (tensorSqNorm I nablaVY x -
              tensorSqNorm I nablaV x - tensorSqNorm I nablaY x) := by
          have hcov_VY : nablaVY x = nablaV x + nablaY x := by
            ext v
            exact DFunLike.congr_fun
              ((leviCivitaConnection I M).isCovariantDerivativeOnUniv.add
                (hV_smooth.mdifferentiableAt (by simp)) (hY_smooth.mdifferentiableAt (by simp))
                (Set.mem_univ x)) v
          rw [tensorSqNorm_def, tensorSqNorm_def, tensorSqNorm_def,
            ← tensorInner_self_apply, ← tensorInner_self_apply, ← tensorInner_self_apply,
            hcov_VY, tensorInner_add_right,
            tensorInner_symm_apply (nablaV x + nablaY x) (nablaV x),
            tensorInner_symm_apply (nablaV x + nablaY x) (nablaY x),
            tensorInner_add_right, tensorInner_add_right,
            tensorInner_symm_apply (nablaY x) (nablaV x)]
          ring
        simp_rw [hpol]
        have hint_sum := (continuous_tensorSqNorm_leviCivita_apply I
            (hV_smooth.add_section hY_smooth)).integrable_of_hasCompactSupport
          (μ := TauCeti.riemannianVolume I M) (HasCompactSupport.of_compactSpace _)
        exact ((hint_sum.sub hint_VV).sub hint_YY).const_mul (1 / 2)
      have h12 : Integrable (fun x : M ↦
          tensorSqNorm I nablaV x + 2 * t * tensorInner (nablaV x) (nablaY x))
          (TauCeti.riemannianVolume I M) := hint_VV.add (hint_VY.const_mul (2 * t))
      rw [integral_add h12 (hint_YY.const_mul (t ^ 2)),
        integral_add hint_VV (hint_VY.const_mul (2 * t)),
        integral_const_mul, integral_const_mul]
    have hl2 : vectorFieldL2NormSq I W =
        vectorFieldL2NormSq I V + 2 * t * vectorFieldL2Inner I V Y +
          t ^ 2 * vectorFieldL2NormSq I Y := by
      rw [vectorFieldL2NormSq_def, vectorFieldL2NormSq_def, vectorFieldL2Inner_def,
        vectorFieldL2NormSq_def]
      have hpt (x : M) :
          ‖W x‖ ^ 2 = ‖V x‖ ^ 2 + 2 * t * inner ℝ (V x) (Y x) + t ^ 2 * ‖Y x‖ ^ 2 := by
        dsimp only [W, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_comm (Y x) (V x), real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        ring
      simp_rw [hpt]
      have h1 : Integrable (fun x : M ↦ ‖V x‖ ^ 2) (TauCeti.riemannianVolume I M) := by
        simpa only [real_inner_self_eq_norm_sq] using
          (hV_smooth.continuous.inner_bundle hV_smooth.continuous).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      have h2 : Integrable (fun x : M ↦ inner ℝ (V x) (Y x)) (TauCeti.riemannianVolume I M) :=
        (hV_smooth.continuous.inner_bundle hY_smooth.continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have h3 : Integrable (fun x : M ↦ ‖Y x‖ ^ 2) (TauCeti.riemannianVolume I M) := by
        simpa only [real_inner_self_eq_norm_sq] using
          (hY_smooth.continuous.inner_bundle hY_smooth.continuous).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      have h12 : Integrable (fun x : M ↦ ‖V x‖ ^ 2 + 2 * t * inner ℝ (V x) (Y x))
          (TauCeti.riemannianVolume I M) := h1.add (h2.const_mul (2 * t))
      rw [integral_add h12 (h3.const_mul (t ^ 2)),
        integral_add h1 (h2.const_mul (2 * t)), integral_const_mul, integral_const_mul]
    rw [hdir, hl2] at hle
    have hlam_eq : vectorFieldDirichletEnergy I V = lam * vectorFieldL2NormSq I V := by
      dsimp only [lam]
      rw [vectorFieldEnergy_def, div_mul_cancel₀ _
        (vectorFieldL2NormSq_pos I hV_smooth.continuous hne).ne']
    dsimp only [A, B]
    nlinarith
  have hA_eq : A = 0 := by
    by_contra hA
    rcases lt_trichotomy A 0 with hneg | hzero | hpos
    · let t : ℝ := min (δ / 2) (-A / (|B| + 1))
      have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (div_pos (neg_pos.mpr hneg) (by positivity))
      have ht_lt : |t| < δ := by
        rw [abs_of_pos ht_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
      have ht_le : t ≤ -A / (|B| + 1) := min_le_right _ _
      have htB : t * (|B| + 1) ≤ -A := (le_div_iff₀ (by positivity)).mp ht_le
      have hq := hquad t ht_lt
      nlinarith [le_abs_self B, sq_nonneg t]
    · exact hA hzero
    · let t : ℝ := -min (δ / 2) (A / (|B| + 1))
      have ht_neg : t < 0 :=
        neg_lt_zero.mpr (lt_min (half_pos hδ_pos) (div_pos hpos (by positivity)))
      have ht_lt : |t| < δ := by
        rw [abs_of_neg ht_neg, neg_neg]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
      have ht_le : -t ≤ A / (|B| + 1) := by
        dsimp only [t]; rw [neg_neg]; exact min_le_right _ _
      have htB : (-t) * (|B| + 1) ≤ A := (le_div_iff₀ (by positivity)).mp ht_le
      have hq := hquad t ht_lt
      nlinarith [le_abs_self B, sq_nonneg t]
  dsimp only [A, lam] at hA_eq
  linarith

/-- **Rough-Laplacian Euler–Lagrange equation for equality-case invariant minimizers**:
Under the hypotheses of Theorem `\ref{main}`, any nonzero smooth $G$-invariant vector field $V$
achieving $F(V) = k^2$ is a critical point of $F$ on all of $\Xi(M)$ and satisfies
$\nabla^* \nabla V = k^2 V$ everywhere on $M$. -/
theorem roughLaplacian_eq_sq_smul_of_vectorFieldEnergy_eq
    {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
    {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    {φ : G →* TauCeti.Isom I M}
    (hφ : ContMDiff (IG.prod I) I ∞ (fun q : G × M ↦ φ q.1 q.2))
    {M_star : Set M} {d : M → ℝ} {a b : ℝ}
    (hprin : IsCohomogeneityOnePrincipalSet I IG φ M_star)
    (hdist : IsSeparatingPrincipalDistance I IG φ M_star d a b)
    (hn : 2 ≤ Module.finrank ℝ E)
    (hfree : IsIsotropyTangentiallyFixedPointFree I IG φ M_star)
    (hsing : ∀ p, p ∉ M_star → IsIsotropyFixedPointFreeAt I φ p)
    {k : ℝ}
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * k ^ 2 * ‖v‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x v v)
    {V : Π p : M, TangentSpace I p} (hV_smooth : CMDiff ∞ (T% V))
    (hV_inv : IsInvariantVectorField I φ V) (hne : ∃ x : M, V x ≠ 0)
    (heq : vectorFieldEnergy I V = k ^ 2) :
    ∀ x : M, (leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M) V x =
      k ^ 2 • V x := by
  have hcrit_inv : IsVectorFieldEnergyCriticalOnInvariant I φ V :=
    isVectorFieldEnergyCriticalOnInvariant_of_minimizer I φ hV_smooth hV_inv hne
      fun W hW_cd hW_inv hW_ne ↦ by
        rw [heq]
        exact vectorFieldEnergy_ge_of_isInvariant_isotropy I hprin hdist hn hfree hsing hRic
          hW_cd hW_inv hW_ne
  have hcrit : IsVectorFieldEnergyCritical I V :=
    isVectorFieldEnergyCritical_of_isInvariant_compact I IG φ hφ hcrit_inv
  intro x
  rw [roughLaplacian_eq_vectorFieldEnergy_smul_of_isVectorFieldEnergyCritical I hcrit x, heq]

end LowerBoundAndCriticality

/-! ### 2. Normal-frame ODE/Laplacian chain and Obata spherical rigidity -/

section NormalFrameChainAndRigidity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [I.Boundaryless]
  [T2Space M] [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Section 3 normal-frame identity chain (`arXiv:2504.18975v1`, `(\ref{f})`–`(\ref{p})`,
lines 451–510)**:
When $h \in C^\infty(M)$ is $G$-invariant with $V = \mathrm{grad}\, h \ne 0$, $F(V) = k^2$
($k > 0$), $\mathrm{Ric}_M \ge (n - 1) k^2$, and $\nabla^* \nabla V = k^2 V$, on the principal set
$M^*$ (with $N = \mathrm{principalUnitNormal } I\;d$, $f = \langle \mathrm{grad}\, h, N \rangle$,
mean curvature $H$, and squared second fundamental form $|B|^2$):
1. `(N(f) + H f)^2 = n f^2 (H^2 - |B|^2 / (n - 1))` (`\eqref{f}`),
2. `f^2 (H^2 - |B|^2 / (n - 1)) = 0` (`\eqref{z}`),
3. `N(f) + H f = 0` (`\eqref{phi}`),
4. `N(N(f)) - (n - 1) H N(f) - |B|^2 f = -k^2 f` (`\eqref{p}`),
5. `N(N(f)) = -k^2 f` (`main.tex:498`),
6. `\Delta h = n N(f)` and `\Delta(N(f)) = -n k^2 N(f)` (`main.tex:504-509`, with
   $\Delta = \mathrm{div}\circ\mathrm{grad}$). -/
theorem principal_normal_ode_of_vectorFieldEnergy_mgradient_eq
    {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
    {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
    {φ : G →* TauCeti.Isom I M}
    (hφ : ContMDiff (IG.prod I) I ∞ (fun q : G × M ↦ φ q.1 q.2))
    {M_star : Set M} {d : M → ℝ} {a b : ℝ}
    (hprin : IsCohomogeneityOnePrincipalSet I IG φ M_star)
    (hdist : IsSeparatingPrincipalDistance I IG φ M_star d a b)
    (hn : 2 ≤ Module.finrank ℝ E)
    (hfree : IsIsotropyTangentiallyFixedPointFree I IG φ M_star)
    {k : ℝ}
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * k ^ 2 * ‖v‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x v v)
    {h : M → ℝ} (hh : CMDiff ∞ h) (hh_inv : ∀ g x, h (φ g x) = h x)
    (hne : ∃ x : M, mgradient I h x ≠ 0)
    (heq : vectorFieldEnergy I (mgradient I h) = k ^ 2)
    (hrl : ∀ x : M,
      (leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M) (mgradient I h) x =
        k ^ 2 • mgradient I h x) :
    let N := principalUnitNormal I d
    let f : M → ℝ := fun x ↦ inner ℝ (mgradient I h x) (N x)
    let H_curv := principalMeanCurvature I N
    let B_sq := principalSecondFundamentalFormNormSq I N
    let n : ℝ := Module.finrank ℝ E
    ∀ p ∈ M_star,
      (derivAlong I N f p + H_curv p * f p) ^ 2 =
        n * (f p) ^ 2 * ((H_curv p) ^ 2 - B_sq p / (n - 1)) ∧
      (f p) ^ 2 * ((H_curv p) ^ 2 - B_sq p / (n - 1)) = 0 ∧
      derivAlong I N f p + H_curv p * f p = 0 ∧
      derivAlong I N (derivAlong I N f) p -
        (n - 1) * H_curv p * derivAlong I N f p - B_sq p * f p = -(k ^ 2) * f p ∧
      derivAlong I N (derivAlong I N f) p = -(k ^ 2) * f p ∧
      laplaceBeltrami I h p = n * derivAlong I N f p ∧
      laplaceBeltrami I (derivAlong I N f) p = -n * k ^ 2 * derivAlong I N f p := by
  intro N f H_curv B_sq n
  let hN := isPrincipalUnitNormal_principalUnitNormal hprin hdist
  have hn_ge2 : (2 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn
  have hn1_pos : 0 < n - 1 := by linarith
  have hn_pos : 0 < n := by linarith
  have hlap_eq :=
    (laplaceBeltrami_sq_eq_of_vectorFieldEnergy_mgradient_eq I hn hh hne hRic heq).1
  have hstep123 (p : M) (hp : p ∈ M_star) :
      (derivAlong I N f p + H_curv p * f p) ^ 2 =
        n * (f p) ^ 2 * ((H_curv p) ^ 2 - B_sq p / (n - 1)) ∧
      (f p) ^ 2 * ((H_curv p) ^ 2 - B_sq p / (n - 1)) = 0 ∧
      derivAlong I N f p + H_curv p * f p = 0 := by
    have hdh :=
      (laplaceBeltrami_sq_eq_of_invariant hprin hN hn hφ
        (hh.contMDiffOn.of_le (by simp)) hh_inv).2 p hp
    have hhess := hessianSqNorm_eq_of_invariant hprin hdist hφ
      (hh.contMDiffOn.of_le (by simp)) hh_inv hp
    have hlp := hlap_eq p
    change (laplaceBeltrami I h p) ^ 2 =
      (derivAlong I N f p) ^ 2 - 2 * (n - 1) * f p * H_curv p * derivAlong I N f p +
        (n - 1) ^ 2 * (f p) ^ 2 * (H_curv p) ^ 2 at hdh
    change hessianSqNorm I h p = (derivAlong I N f p) ^ 2 + (f p) ^ 2 * B_sq p at hhess
    change (laplaceBeltrami I h p) ^ 2 = n * hessianSqNorm I h p at hlp
    have hf_eq : (derivAlong I N f p + H_curv p * f p) ^ 2 =
        n * (f p) ^ 2 * ((H_curv p) ^ 2 - B_sq p / (n - 1)) := by
      have hmul : (n - 1) * ((derivAlong I N f p + H_curv p * f p) ^ 2) =
          (n - 1) * (n * (f p) ^ 2 * ((H_curv p) ^ 2 - B_sq p / (n - 1))) := by
        have hdiv : (n - 1) * (B_sq p / (n - 1)) = B_sq p := mul_div_cancel₀ _ hn1_pos.ne'
        linear_combination hdh - hlp - n * hhess + n * (f p) ^ 2 * hdiv
      exact mul_left_cancel₀ hn1_pos.ne' hmul
    have hB_le : (H_curv p) ^ 2 - B_sq p / (n - 1) ≤ 0 := by
      have hle := sq_meanCurvature_le_div hprin hN hn hp
      change (H_curv p) ^ 2 ≤ B_sq p / (n - 1) at hle
      linarith
    have hz_eq : (f p) ^ 2 * ((H_curv p) ^ 2 - B_sq p / (n - 1)) = 0 := by
      have hnonneg : 0 ≤ n * ((f p) ^ 2 * ((H_curv p) ^ 2 - B_sq p / (n - 1))) := by
        nlinarith [sq_nonneg (derivAlong I N f p + H_curv p * f p)]
      have hnonpos : n * ((f p) ^ 2 * ((H_curv p) ^ 2 - B_sq p / (n - 1))) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hn_pos.le
          (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (f p)) hB_le)
      exact mul_eq_zero.mp (le_antisymm hnonpos hnonneg) |>.resolve_left hn_pos.ne'
    have hphi_eq : derivAlong I N f p + H_curv p * f p = 0 := by
      rw [mul_assoc, hz_eq, mul_zero] at hf_eq
      exact sq_eq_zero_iff.mp hf_eq
    exact ⟨hf_eq, hz_eq, hphi_eq⟩
  have hstep45 (p : M) (hp : p ∈ M_star) :
      derivAlong I N (derivAlong I N f) p -
        (n - 1) * H_curv p * derivAlong I N f p - B_sq p * f p = -(k ^ 2) * f p ∧
      derivAlong I N (derivAlong I N f) p = -(k ^ 2) * f p := by
    obtain ⟨_, hz_eq, hphi_eq⟩ := hstep123 p hp
    have hrl_p := hrl p
    have hrl_norm := roughLaplacian_mgradient_eq_of_invariant hprin hdist hn hφ hfree hh hh_inv hp
    change (leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M)
        (mgradient I h) p =
      (-derivAlong I N (derivAlong I N f) p +
        (n - 1) * H_curv p * derivAlong I N f p + B_sq p * f p) • N p at hrl_norm
    rw [hrl_p] at hrl_norm
    have hinner := congrArg (fun v ↦ inner ℝ v (N p)) hrl_norm
    rw [real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hN.2.1 p hp, one_pow, mul_one] at hinner
    change k ^ 2 * f p = -derivAlong I N (derivAlong I N f) p +
      (n - 1) * H_curv p * derivAlong I N f p + B_sq p * f p at hinner
    have hp_eq : derivAlong I N (derivAlong I N f) p -
        (n - 1) * H_curv p * derivAlong I N f p - B_sq p * f p = -(k ^ 2) * f p := by
      linarith
    have hB_f : B_sq p * f p = (n - 1) * (H_curv p) ^ 2 * f p := by
      by_cases hfp : f p = 0
      · simp [hfp]
      · have hB_div : (H_curv p) ^ 2 - B_sq p / (n - 1) = 0 :=
          (mul_eq_zero.mp hz_eq).resolve_left (pow_ne_zero 2 hfp)
        have hB_eq : B_sq p = (n - 1) * (H_curv p) ^ 2 := by
          have := (div_eq_iff hn1_pos.ne').mp (sub_eq_zero.mp hB_div).symm
          linarith
        rw [hB_eq]
    have hNf_eq : derivAlong I N f p = -(H_curv p * f p) := eq_neg_of_add_eq_zero_left hphi_eq
    have hNNf_eq : derivAlong I N (derivAlong I N f) p = -(k ^ 2) * f p := by
      rw [hNf_eq, hB_f] at hp_eq
      linarith
    exact ⟨hp_eq, hNNf_eq⟩
  intro p hp
  obtain ⟨hf_eq, hz_eq, hphi_eq⟩ := hstep123 p hp
  obtain ⟨hp_eq, hNNf_eq⟩ := hstep45 p hp
  have hlap_h : laplaceBeltrami I h p = n * derivAlong I N f p := by
    have hl := (laplaceBeltrami_eq_of_invariant hprin hN hn hφ
      (hh.contMDiffOn.of_le (by simp)) hh_inv).2 p hp
    change laplaceBeltrami I h p = derivAlong I N f p - (n - 1) * H_curv p * f p at hl
    have hNf_eq : derivAlong I N f p = -(H_curv p * f p) := eq_neg_of_add_eq_zero_left hphi_eq
    nlinarith
  have hlap_Nf : laplaceBeltrami I (derivAlong I N f) p = -n * k ^ 2 * derivAlong I N f p := by
    have hl := laplaceBeltrami_derivAlong_normal_eq hprin hdist hn hφ hh hh_inv hp
    change laplaceBeltrami I (derivAlong I N f) p =
      derivAlong I N (derivAlong I N (derivAlong I N f)) p -
        (n - 1) * H_curv p * derivAlong I N (derivAlong I N f) p at hl
    have hev_NNf : derivAlong I N (derivAlong I N f) =ᶠ[𝓝 p] fun x ↦ -(k ^ 2) * f x := by
      filter_upwards [hprin.1.mem_nhds hp] with x hx
      exact (hstep45 x hx).2
    have hNNNf : derivAlong I N (derivAlong I N (derivAlong I N f)) p =
        -(k ^ 2) * derivAlong I N f p := by
      have hf_on : ContMDiffOn I 𝓘(ℝ) ∞ f M_star :=
        (hh.contMDiffOn.contMDiffOn_mvfderiv_apply hprin.1
          (contMDiffOn_principalUnitNormal hprin hdist) (by simp)).congr
          fun x _ ↦ (derivAlong_eq_inner_mgradient I N h x).symm
      have hf_md : MDifferentiableAt I 𝓘(ℝ) f p :=
        (hf_on.contMDiffAt (hprin.1.mem_nhds hp)).mdifferentiableAt (by simp)
      rw [derivAlong_def, hev_NNf.mvfderiv_eq]
      have hfn : (fun x ↦ -(k ^ 2) * f x) = (fun y ↦ (-(k ^ 2)) • f y) := rfl
      rw [hfn, mvfderiv_const_smul hf_md, smul_apply, ← derivAlong_def]
      rfl
    have hNf_eq : derivAlong I N f p = -(H_curv p * f p) := eq_neg_of_add_eq_zero_left hphi_eq
    rw [hl, hNNNf, hNNf_eq, hNf_eq]
    ring
  exact ⟨hf_eq, hz_eq, hphi_eq, hp_eq, hNNf_eq, hlap_h, hlap_Nf⟩

/-- **Global Laplace–Beltrami eigenfunction property of $\Delta h$ (`arXiv:2504.18975v1`, Section 3,
lines 504–514)**:
In the equality case $F(\mathrm{grad}\, h) = k^2$ ($k > 0$), the globally smooth function
$u := \Delta h \in C^\infty(M)$ is nonconstant on $M$ and satisfies
$$\Delta u = -n k^2 u \quad \text{everywhere on } M.$$ -/
theorem laplaceBeltrami_laplaceBeltrami_eq_neg_mul
    {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
    {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
    {φ : G →* TauCeti.Isom I M}
    (hφ : ContMDiff (IG.prod I) I ∞ (fun q : G × M ↦ φ q.1 q.2))
    {M_star : Set M} {d : M → ℝ} {a b : ℝ}
    (hprin : IsCohomogeneityOnePrincipalSet I IG φ M_star)
    (hdist : IsSeparatingPrincipalDistance I IG φ M_star d a b)
    (hn : 2 ≤ Module.finrank ℝ E)
    (hfree : IsIsotropyTangentiallyFixedPointFree I IG φ M_star)
    {k : ℝ} (hk : 0 < k)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * k ^ 2 * ‖v‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x v v)
    {h : M → ℝ} (hh : CMDiff ∞ h) (hh_inv : ∀ g x, h (φ g x) = h x)
    (hne : ∃ x : M, mgradient I h x ≠ 0)
    (heq : vectorFieldEnergy I (mgradient I h) = k ^ 2)
    (hrl : ∀ x : M,
      (leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M) (mgradient I h) x =
        k ^ 2 • mgradient I h x) :
    ContMDiff I 𝓘(ℝ) ∞ (laplaceBeltrami I h) ∧
      (∃ x y : M, laplaceBeltrami I h x ≠ laplaceBeltrami I h y) ∧
      (∀ x : M, laplaceBeltrami I (laplaceBeltrami I h) x =
        -(Module.finrank ℝ E : ℝ) * k ^ 2 * laplaceBeltrami I h x) := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by
    convert (inferInstance : IsManifold I ∞ M); simp
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M :=
    IsManifold.of_le (by simp : ((1 : ℕ∞ω) + 1) ≤ ∞)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (WithTop.coe_le_coe.mpr le_top)
  let hN := isPrincipalUnitNormal_principalUnitNormal hprin hdist
  let N := principalUnitNormal I d
  let f : M → ℝ := fun x ↦ inner ℝ (mgradient I h x) (N x)
  let n : ℝ := Module.finrank ℝ E
  have hn_pos : 0 < n := by
    have : (2 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn
    linarith
  have hchain := principal_normal_ode_of_vectorFieldEnergy_mgradient_eq
    I hφ hprin hdist hn hfree hRic hh hh_inv hne heq hrl
  have hu_cd : ContMDiff I 𝓘(ℝ) ∞ (laplaceBeltrami I h) :=
    contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp) hh
  have heig : ∀ x : M,
      laplaceBeltrami I (laplaceBeltrami I h) x = -n * k ^ 2 * laplaceBeltrami I h x := by
    have hcont_lhs : Continuous (laplaceBeltrami I (laplaceBeltrami I h)) :=
      (contMDiff_laplaceBeltrami (n := 0) (m := ∞) (k := ∞) (by simp) (by simp)
        (hu_cd.of_le (WithTop.coe_le_coe.mpr le_top))).continuous
    have hcont_rhs : Continuous (fun x : M ↦ -n * k ^ 2 * laplaceBeltrami I h x) :=
      continuous_const.mul hu_cd.continuous
    have heq_on : ∀ p ∈ M_star,
        laplaceBeltrami I (laplaceBeltrami I h) p = -n * k ^ 2 * laplaceBeltrami I h p := by
      intro p hp
      have hev_u : laplaceBeltrami I h =ᶠ[𝓝 p] fun x ↦ n * derivAlong I N f x := by
        filter_upwards [hprin.1.mem_nhds hp] with x hx
        exact (hchain x hx).2.2.2.2.2.1
      have hlap_congr : laplaceBeltrami I (laplaceBeltrami I h) p =
          laplaceBeltrami I (fun x ↦ n * derivAlong I N f x) p := by
        rw [laplaceBeltrami_def, laplaceBeltrami_def, divergence_def, divergence_def]
        have hg_ev : mgradient I (laplaceBeltrami I h) =ᶠ[𝓝 p]
            mgradient I (fun x ↦ n * derivAlong I N f x) :=
          hev_u.eventuallyEq_nhds.mono fun x hx ↦ by
            rw [mgradient_def, mgradient_def, hx.mvfderiv_eq]
        have hcov := (leviCivitaConnection I M).isCovariantDerivativeOnUniv
        have hg1_md : MDiffAt (T% (mgradient I (laplaceBeltrami I h))) p :=
          ((contMDiff_mgradient (n := ∞) (by simpa using hu_cd)).mdifferentiableAt (by simp))
        have hev_b : (T% (mgradient I (laplaceBeltrami I h))) =ᶠ[𝓝 p]
            (T% (mgradient I (fun x ↦ n * derivAlong I N f x))) :=
          hg_ev.mono fun x hx ↦ congrArg (TotalSpace.mk' E x) hx
        have hg2_md : MDiffAt (T% (mgradient I (fun x ↦ n * derivAlong I N f x))) p :=
          hg1_md.congr_of_eventuallyEq hev_b.symm
        rw [hcov.congr_of_eventuallyEq hg1_md hg2_md Filter.univ_mem hg_ev]
      have hf_on : ContMDiffOn I 𝓘(ℝ) ∞ f M_star :=
        (hh.contMDiffOn.contMDiffOn_mvfderiv_apply hprin.1
          (contMDiffOn_principalUnitNormal hprin hdist) (by simp)).congr
          fun x _ ↦ (derivAlong_eq_inner_mgradient I N h x).symm
      have hNf_on : ContMDiffOn I 𝓘(ℝ) ∞ (derivAlong I N f) M_star :=
        hf_on.contMDiffOn_mvfderiv_apply hprin.1
          (contMDiffOn_principalUnitNormal hprin hdist) (by simp)
      have hgrad_smul : mgradient I (fun x ↦ n * derivAlong I N f x) =ᶠ[𝓝 p]
          n • mgradient I (derivAlong I N f) := by
        filter_upwards [hprin.1.mem_nhds hp] with x hx
        have hmd_x : MDifferentiableAt I 𝓘(ℝ) (derivAlong I N f) x :=
          (hNf_on.contMDiffAt (hprin.1.mem_nhds hx)).mdifferentiableAt (by simp)
        have hfn : (fun y ↦ n * derivAlong I N f y) = (fun y ↦ n • derivAlong I N f y) := rfl
        rw [mgradient_def, Pi.smul_apply, mgradient_def, hfn, mvfderiv_const_smul hmd_x, map_smul]
      have hlap_smul : laplaceBeltrami I (fun x ↦ n * derivAlong I N f x) p =
          n * laplaceBeltrami I (derivAlong I N f) p := by
        rw [laplaceBeltrami_def, laplaceBeltrami_def, divergence_def, divergence_def]
        have hcov := (leviCivitaConnection I M).isCovariantDerivativeOnUniv
        have hg_nf_md : MDiffAt (T% (mgradient I (derivAlong I N f))) p :=
          (contMDiffAt_mgradient (n := 1)
            ((hNf_on.of_le (by simp)).contMDiffAt
              (hprin.1.mem_nhds hp))).mdifferentiableAt one_ne_zero
        have hsmul_md : MDiffAt (T% (n • mgradient I (derivAlong I N f))) p :=
          mdifferentiableAt_const.smul_section hg_nf_md
        have hev_b : (T% (mgradient I (fun x ↦ n * derivAlong I N f x))) =ᶠ[𝓝 p]
            (T% (n • mgradient I (derivAlong I N f))) :=
          hgrad_smul.mono fun x hx ↦ congrArg (TotalSpace.mk' E x) hx
        have h1_md : MDiffAt (T% (mgradient I (fun x ↦ n * derivAlong I N f x))) p :=
          hsmul_md.congr_of_eventuallyEq hev_b
        rw [hcov.congr_of_eventuallyEq h1_md hsmul_md Filter.univ_mem hgrad_smul]
        have hlin := (leviCivitaConnection I M).covariantDerivative_smul_section_apply
          (mdifferentiableAt_const (c := n)) hg_nf_md
        have htr : LinearMap.trace ℝ (TangentSpace I p)
            (leviCivitaConnection I M (n • mgradient I (derivAlong I N f)) p).toLinearMap =
            n * LinearMap.trace ℝ (TangentSpace I p)
              (leviCivitaConnection I M (mgradient I (derivAlong I N f)) p).toLinearMap := by
          rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ (TangentSpace I p)),
            LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ (TangentSpace I p)),
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi := hlin (stdOrthonormalBasis ℝ (TangentSpace I p) i)
          rw [mvfderiv_const, zero_apply, zero_smul, add_zero] at hi
          change inner ℝ (stdOrthonormalBasis ℝ (TangentSpace I p) i)
              ((leviCivitaConnection I M) ((fun _ : M ↦ n) • mgradient I (derivAlong I N f)) p
                (stdOrthonormalBasis ℝ (TangentSpace I p) i)) = _
          rw [hi, real_inner_smul_right]
          rfl
        exact htr
      obtain ⟨_, _, _, _, _, hlp, hlnf⟩ := hchain p hp
      rw [hlap_congr, hlap_smul, hlnf, hlp]
      ring
    have hcl : closure M_star ⊆
        {x | laplaceBeltrami I (laplaceBeltrami I h) x = -n * k ^ 2 * laplaceBeltrami I h x} :=
      (isClosed_eq hcont_lhs hcont_rhs).closure_subset_iff.mpr heq_on
    rw [hprin.2.1.closure_eq] at hcl
    exact fun x ↦ hcl (Set.mem_univ x)
  have hnc : ∃ x y : M, laplaceBeltrami I h x ≠ laplaceBeltrami I h y := by
    obtain ⟨x₀, hx₀⟩ := hne
    have hne_u : ∃ x : M, laplaceBeltrami I h x ≠ 0 := by
      by_contra! hall
      have hf_zero : ∀ p ∈ M_star, f p = 0 := by
        intro p hp
        obtain ⟨_, _, _, _, hNNf, hlp, _⟩ := hchain p hp
        have hNf0 : derivAlong I N f p = 0 := by
          have h0 := hall p
          rw [hlp] at h0
          exact (mul_eq_zero.mp h0).resolve_left hn_pos.ne'
        have hev_Nf : derivAlong I N f =ᶠ[𝓝 p] 0 := by
          filter_upwards [hprin.1.mem_nhds hp] with x hx
          have h0 := hall x
          rw [(hchain x hx).2.2.2.2.2.1] at h0
          exact (mul_eq_zero.mp h0).resolve_left hn_pos.ne'
        have hNNf0 : derivAlong I N (derivAlong I N f) p = 0 := by
          rw [derivAlong_def, hev_Nf.mvfderiv_eq]; simp
        rw [hNNf0] at hNNf
        exact (mul_eq_zero.mp hNNf.symm).resolve_left (neg_ne_zero.mpr (pow_ne_zero 2 hk.ne'))
      have hgrad_zero : ∀ p ∈ M_star, mgradient I h p = 0 := by
        intro p hp
        rw [mgradient_eq_derivAlong_smul_principalUnitNormal hprin hN hφ
            (fun x _ ↦ (hh x).mdifferentiableAt (by simp)) hh_inv hp,
          derivAlong_eq_inner_mgradient, show inner ℝ (mgradient I h p) (N p) = f p from rfl,
          hf_zero p hp, zero_smul]
      have hgrad_cont : Continuous (T% (mgradient I h)) :=
        (contMDiff_mgradient (n := ∞) (by simpa using hh)).continuous
      have hcont_inner : Continuous (fun x : M ↦ inner ℝ (mgradient I h x) (mgradient I h x)) :=
        hgrad_cont.inner_bundle hgrad_cont
      have hcl : closure M_star ⊆
          {x | inner ℝ (mgradient I h x) (mgradient I h x) = 0} :=
        (isClosed_eq hcont_inner continuous_const).closure_subset_iff.mpr fun p hp ↦ by
          change inner ℝ (mgradient I h p) (mgradient I h p) = 0
          rw [hgrad_zero p hp, inner_zero_left]
      rw [hprin.2.1.closure_eq] at hcl
      exact hx₀ (inner_self_eq_zero.mp (hcl (Set.mem_univ x₀)))
    obtain ⟨x₁, hx₁⟩ := hne_u
    have hint_zero : ∫ x : M, laplaceBeltrami I h x ∂TauCeti.riemannianVolume I M = 0 := by
      simp_rw [laplaceBeltrami_def]
      exact TauCeti.Manifold.integral_divergence_eq_zero
        (contMDiff_mgradient (n := 1) (hh.of_le (by simp : ((1 : ℕ∞ω) + 1) ≤ ∞)))
        (HasCompactSupport.of_compactSpace _)
    by_contra! hconst
    have hconst_fn : (fun x : M ↦ laplaceBeltrami I h x) = fun _ ↦ laplaceBeltrami I h x₁ :=
      funext fun x ↦ hconst x x₁
    rw [hconst_fn, integral_const, smul_eq_mul, mul_eq_zero] at hint_zero
    have hvol_pos : (0 : ℝ) < (TauCeti.riemannianVolume I M).real Set.univ := by
      have : Nonempty M := ⟨x₁⟩
      have hopen := (TauCeti.isOpenPosMeasure_riemannianVolume (I := I) (M := M)).open_pos
        Set.univ isOpen_univ Set.univ_nonempty
      exact ENNReal.toReal_pos hopen
        (measure_lt_top (TauCeti.riemannianVolume I M) Set.univ).ne
    rcases hint_zero with hvol0 | hu0
    · linarith
    · exact hx₁ hu0
  exact ⟨hu_cd, hnc, heig⟩

/-- **Theorem `\ref{main}`, forward spherical rigidity (`arXiv:2504.18975v1`,
Section 3, lines 514–516)**:
Under the standing hypotheses of Theorem `\ref{main}` with $k > 0$ and $\dim M = d + 1 \ge 2$
(`1 ≤ d`), if there exists a nonzero smooth $G$-invariant vector field
$V \in \Xi(M) \setminus \{0\}$ achieving $F(V) = k^2$, then $M$ is globally smoothly isometric to
the round $(d + 1)$-sphere $\mathbb{S}_k^{d+1}$ of constant sectional curvature $k^2$. -/
theorem exists_riemannianIsometry_sphere_of_vectorFieldEnergy_eq
    [ConnectedSpace M]
    {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
    {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    {φ : G →* TauCeti.Isom I M}
    (hφ : ContMDiff (IG.prod I) I ∞ (fun q : G × M ↦ φ q.1 q.2))
    {M_star : Set M} {d_dist : M → ℝ} {a b : ℝ}
    (hprin : IsCohomogeneityOnePrincipalSet I IG φ M_star)
    (hdist : IsSeparatingPrincipalDistance I IG φ M_star d_dist a b)
    {d : ℕ}
    (hd : 1 ≤ d) (hdim : Module.finrank ℝ E = d + 1)
    (hfree : IsIsotropyTangentiallyFixedPointFree I IG φ M_star)
    (hsing : ∀ p, p ∉ M_star → IsIsotropyFixedPointFreeAt I φ p)
    {k : ℝ} (hk : 0 < k)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * k ^ 2 * ‖v‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x v v)
    {V : Π p : M, TangentSpace I p} (hV_smooth : CMDiff ∞ (T% V))
    (hV_inv : IsInvariantVectorField I φ V) (hne : ∃ x : M, V x ≠ 0)
    (heq : vectorFieldEnergy I V = k ^ 2) :
    Nonempty (TauCeti.RiemannianIsometry (𝓡 (d + 1)) I
      (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
        (E := EuclideanSpace ℝ (Fin (d + 2))) (n := d + 1)
        (1 / k) (one_div_pos.mpr hk))) M) := by
  have hn : 2 ≤ Module.finrank ℝ E := by omega
  obtain ⟨h, hh_cd, hh_inv, hgrad⟩ :=
    exists_mgradient_eq_of_isInvariant_isotropy hprin hdist hfree hsing hV_smooth hV_inv
  have hrl := roughLaplacian_eq_sq_smul_of_vectorFieldEnergy_eq
    I hφ hprin hdist hn hfree hsing hRic hV_smooth hV_inv hne heq
  rw [← hgrad] at hne heq hrl
  obtain ⟨hu_cd, hnc, heig⟩ := laplaceBeltrami_laplaceBeltrami_eq_neg_mul
    I hφ hprin hdist hn hfree hk hRic hh_cd hh_inv hne heq hrl
  obtain ⟨Ψ⟩ := exists_riemannianIsometry_sphereRoundMetricOfRadius_of_laplaceBeltrami_eq_neg_mul
    (I := I) hd hdim (sq_pos_of_pos hk) hRic hu_cd hnc heig
  have hr_eq : 1 / Real.sqrt (k ^ 2) = 1 / k := by rw [Real.sqrt_sq hk.le]
  let g_a := TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin (d + 2))) (n := d + 1)
    (1 / k) (one_div_pos.mpr hk)
  let g_b := TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin (d + 2))) (n := d + 1)
    (1 / Real.sqrt (k ^ 2)) (one_div_pos.mpr (Real.sqrt_pos.mpr (sq_pos_of_pos hk)))
  let Φ_ab : TauCeti.RiemannianIsometry (𝓡 (d + 1)) (𝓡 (d + 1))
      (TauCeti.WithMetric g_a) (TauCeti.WithMetric g_b) :=
    { toFun := fun x ↦ TauCeti.WithMetric.toWithMetric g_b x.ofWithMetric
      invFun := fun y ↦ TauCeti.WithMetric.toWithMetric g_a y.ofWithMetric
      left_inv := fun x ↦ TauCeti.WithMetric.toWithMetric_ofWithMetric g_a x
      right_inv := fun y ↦ TauCeti.WithMetric.toWithMetric_ofWithMetric g_b y
      contMDiff_toFun :=
        TauCeti.WithMetric.contMDiff_toWithMetric.comp TauCeti.WithMetric.contMDiff_ofWithMetric
      contMDiff_invFun :=
        TauCeti.WithMetric.contMDiff_toWithMetric.comp TauCeti.WithMetric.contMDiff_ofWithMetric
      inner_mfderiv' := fun x v w ↦ by
        change inner ℝ
            (mfderiv (𝓡 (d + 1)) (𝓡 (d + 1))
              (TauCeti.WithMetric.toWithMetric g_b ∘ TauCeti.WithMetric.ofWithMetric) x v)
            (mfderiv (𝓡 (d + 1)) (𝓡 (d + 1))
              (TauCeti.WithMetric.toWithMetric g_b ∘ TauCeti.WithMetric.ofWithMetric) x w) =
          inner ℝ v w
        rw [mfderiv_comp x
            (TauCeti.WithMetric.contMDiff_toWithMetric.mdifferentiableAt WithTop.top_ne_zero)
            (TauCeti.WithMetric.contMDiff_ofWithMetric.mdifferentiableAt WithTop.top_ne_zero),
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          TauCeti.WithMetric.inner_def, TauCeti.WithMetric.ofWithMetric_toWithMetric,
          TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
          TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
          TauCeti.WithMetric.inner_def]
        dsimp only [g_a, g_b]
        rw [TauCeti.sphereRoundMetricOfRadius_inner, TauCeti.sphereRoundMetricOfRadius_inner,
          hr_eq] }
  exact ⟨Φ_ab.trans Ψ⟩

omit [I.Boundaryless] [T2Space M] in
private lemma vectorFieldEnergy_mpullback_of_riemannianIsometry
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [LindelofSpace M']
    [MeasurableSpace M'] [BorelSpace M'] [IsManifold I' ∞ M']
    [RiemannianBundle (fun x : M' ↦ TangentSpace I' x)]
    [IsContinuousRiemannianBundle E' (fun x : M' ↦ TangentSpace I' x)]
    [IsContMDiffRiemannianBundle I' ∞ E' (fun x : M' ↦ TangentSpace I' x)]
    (Ψ : TauCeti.RiemannianIsometry I I' M M')
    {X : Π x : M', TangentSpace I' x} (hX : CMDiff ∞ (T% X)) :
    vectorFieldEnergy I (VectorField.mpullback I I' Ψ X) = vectorFieldEnergy I' X := by
  have hmp : MeasurePreserving Ψ (TauCeti.riemannianVolume I M)
      (TauCeti.riemannianVolume I' M') :=
    TauCeti.Manifold.measurePreserving_riemannianVolume_of_isometry Ψ
  have hdir : vectorFieldDirichletEnergy I (VectorField.mpullback I I' Ψ X) =
      vectorFieldDirichletEnergy I' X := by
    rw [vectorFieldDirichletEnergy_def, vectorFieldDirichletEnergy_def]
    let nablaM : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
      fun x ↦ ((leviCivitaConnection I M) (VectorField.mpullback I I' Ψ X) x).toLinearMap
    let nablaM' : ∀ z : M', TangentSpace I' z →ₗ[ℝ] TangentSpace I' z :=
      fun z ↦ ((leviCivitaConnection I' M') X z).toLinearMap
    have hpt : ∀ x : M, tensorSqNorm I nablaM x = tensorSqNorm I' nablaM' (Ψ x) := by
      intro x
      obtain ⟨e, he⟩ := Ψ.isLocalRiemannianIsometry.exists_linearIsometryEquiv_eq_mfderiv x
      have hX_md : MDiffAt (T% X) (Ψ x) := hX.mdifferentiableAt (by simp)
      rw [tensorSqNorm_def, tensorSqNorm_def, ← tensorInner_self_apply, ← tensorInner_self_apply]
      refine tensorInner_conj_linearIsometryEquiv e _ _ _ _
        (fun v ↦ ?_) (fun v ↦ ?_)
      · change e ((leviCivitaConnection I M) (VectorField.mpullback I I' Ψ X) x v) =
          (leviCivitaConnection I' M') X (Ψ x) (e v)
        rw [he, he, Ψ.isLocalRiemannianIsometry.mfderiv_leviCivitaConnection_mpullback hX_md v]
      · change e ((leviCivitaConnection I M) (VectorField.mpullback I I' Ψ X) x v) =
          (leviCivitaConnection I' M') X (Ψ x) (e v)
        rw [he, he, Ψ.isLocalRiemannianIsometry.mfderiv_leviCivitaConnection_mpullback hX_md v]
    change ∫ x, tensorSqNorm I nablaM x ∂TauCeti.riemannianVolume I M = _
    simp_rw [hpt]
    exact hmp.integral_comp Ψ.toHomeomorph.measurableEmbedding (tensorSqNorm I' nablaM')
  have hl2 : vectorFieldL2NormSq I (VectorField.mpullback I I' Ψ X) =
      vectorFieldL2NormSq I' X := by
    rw [vectorFieldL2NormSq_def, vectorFieldL2NormSq_def]
    have hpt : ∀ x : M, ‖VectorField.mpullback I I' Ψ X x‖ ^ 2 = ‖X (Ψ x)‖ ^ 2 := fun x ↦ by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        Ψ.isLocalRiemannianIsometry.inner_mpullback]
    simp_rw [hpt]
    exact hmp.integral_comp Ψ.toHomeomorph.measurableEmbedding (fun z ↦ ‖X z‖ ^ 2)
  rw [vectorFieldEnergy_def, hdir, hl2, vectorFieldEnergy_def]

/-- **Theorem `\ref{main}` (`arXiv:2504.18975v1`, Section 1, lines 113–125)**:
Let $M$ be a compact, connected, boundaryless smooth Riemannian manifold of dimension
$n = d + 1 \ge 2$ (`1 ≤ d`), and let $G \subset \mathrm{Iso}(M)$ be a compact Lie group acting
smoothly by isometries with cohomogeneity $1$, admitting a separating principal-orbit distance
$d : M \to [a, b]$ and satisfying the repaired isotropy conditions
(`IsIsotropyTangentiallyFixedPointFree` on $M^*$ and `IsIsotropyFixedPointFreeAt` on
$M \setminus M^*$). If $\mathrm{Ric}_M \ge (n - 1) k^2$ with $k > 0$, then:
1. $F(V) \ge k^2$ for every nonzero smooth $G$-invariant vector field
   $V \in \Xi(M) \setminus \{0\}$;
2. If $V \in \Xi(M) \setminus \{0\}$ is $G$-invariant and achieves $F(V) = k^2$, then $M$ is
   globally smoothly isometric to the round sphere $\mathbb{S}_k^{d+1}$ of constant sectional
   curvature $k^2$, and $V$ attains the global infimum
   $\inf_{X \in \Xi(M) \setminus \{0\}} F(X) = k^2$;
3. Conversely, if $M$ is globally smoothly isometric to $\mathbb{S}_k^{d+1}$, then
   $\inf_{X \in \Xi(M) \setminus \{0\}} F(X) = k^2$, and there exists a nonzero smooth vector field
   (in particular, the image under the isometry of the tangential projection of any nonzero
   constant ambient vector field) attaining $F(X) = k^2$. -/
theorem main_theorem
    [ConnectedSpace M]
    {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
    {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    {φ : G →* TauCeti.Isom I M}
    (hφ : ContMDiff (IG.prod I) I ∞ (fun q : G × M ↦ φ q.1 q.2))
    {M_star : Set M} {d_dist : M → ℝ} {a b : ℝ}
    (hprin : IsCohomogeneityOnePrincipalSet I IG φ M_star)
    (hdist : IsSeparatingPrincipalDistance I IG φ M_star d_dist a b)
    {d : ℕ}
    (hd : 1 ≤ d) (hdim : Module.finrank ℝ E = d + 1)
    (hfree : IsIsotropyTangentiallyFixedPointFree I IG φ M_star)
    (hsing : ∀ p, p ∉ M_star → IsIsotropyFixedPointFreeAt I φ p)
    {k : ℝ} (hk : 0 < k)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * k ^ 2 * ‖v‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x v v) :
    (∀ (V : Π p : M, TangentSpace I p), CMDiff ∞ (T% V) →
      IsInvariantVectorField I φ V → (∃ x : M, V x ≠ 0) →
      k ^ 2 ≤ vectorFieldEnergy I V) ∧
    (∀ (V : Π p : M, TangentSpace I p), CMDiff ∞ (T% V) →
      IsInvariantVectorField I φ V → (∃ x : M, V x ≠ 0) →
      vectorFieldEnergy I V = k ^ 2 →
      Nonempty (TauCeti.RiemannianIsometry (𝓡 (d + 1)) I
        (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
          (E := EuclideanSpace ℝ (Fin (d + 2))) (n := d + 1)
          (1 / k) (one_div_pos.mpr hk))) M) ∧
      vectorFieldEnergy I V =
        sInf {E_val : ℝ | ∃ X : Π x : M, TangentSpace I x,
          CMDiff ∞ (T% X) ∧ (∃ x : M, X x ≠ 0) ∧
          E_val = vectorFieldEnergy I X}) ∧
    (Nonempty (TauCeti.RiemannianIsometry (𝓡 (d + 1)) I
        (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
          (E := EuclideanSpace ℝ (Fin (d + 2))) (n := d + 1)
          (1 / k) (one_div_pos.mpr hk))) M) →
      sInf {E_val : ℝ | ∃ X : Π x : M, TangentSpace I x,
        CMDiff ∞ (T% X) ∧ (∃ x : M, X x ≠ 0) ∧
        E_val = vectorFieldEnergy I X} = k ^ 2 ∧
      ∃ X : Π x : M, TangentSpace I x,
        CMDiff ∞ (T% X) ∧ (∃ x : M, X x ≠ 0) ∧ vectorFieldEnergy I X = k ^ 2) := by
  let hHomeo := TauCeti.WithMetric.homeomorph (g := TauCeti.sphereRoundMetricOfRadius
    (E := EuclideanSpace ℝ (Fin (d + 2))) (n := d + 1) (1 / k) (one_div_pos.mpr hk))
  let _ : T2Space (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
      (E := EuclideanSpace ℝ (Fin (d + 2))) (n := d + 1) (1 / k) (one_div_pos.mpr hk))) :=
    Homeomorph.t2Space hHomeo.symm
  let _ : CompactSpace (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
      (E := EuclideanSpace ℝ (Fin (d + 2))) (n := d + 1) (1 / k) (one_div_pos.mpr hk))) :=
    Homeomorph.compactSpace hHomeo.symm
  let _ : LindelofSpace (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
      (E := EuclideanSpace ℝ (Fin (d + 2))) (n := d + 1) (1 / k) (one_div_pos.mpr hk))) :=
    inferInstance
  have hn : 2 ≤ Module.finrank ℝ E := by omega
  have hlower : ∀ (V : Π p : M, TangentSpace I p), CMDiff ∞ (T% V) →
      IsInvariantVectorField I φ V → (∃ x : M, V x ≠ 0) →
      k ^ 2 ≤ vectorFieldEnergy I V := fun V hV_cd hV_inv hne ↦
    vectorFieldEnergy_ge_of_isInvariant_isotropy I hprin hdist hn hfree hsing hRic hV_cd hV_inv hne
  have hconv : Nonempty (TauCeti.RiemannianIsometry (𝓡 (d + 1)) I
      (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
        (E := EuclideanSpace ℝ (Fin (d + 2))) (n := d + 1)
        (1 / k) (one_div_pos.mpr hk))) M) →
      sInf {E_val : ℝ | ∃ X : Π x : M, TangentSpace I x,
        CMDiff ∞ (T% X) ∧ (∃ x : M, X x ≠ 0) ∧
        E_val = vectorFieldEnergy I X} = k ^ 2 ∧
      ∃ X : Π x : M, TangentSpace I x,
        CMDiff ∞ (T% X) ∧ (∃ x : M, X x ≠ 0) ∧ vectorFieldEnergy I X = k ^ 2 := by
    rintro ⟨Ψ⟩
    let c₀ : EuclideanSpace ℝ (Fin (d + 2)) := EuclideanSpace.single 0 1
    have hc₀ : c₀ ≠ 0 := by
      intro h0
      have h1 := congrFun (congrArg WithLp.ofLp h0) 0
      simp [c₀] at h1
    obtain ⟨hP_cd, ⟨y₀, hy₀⟩, hP_eq⟩ := sphere_vectorFieldEnergy_constProj_eq hd hk hc₀
    let X₀ : Π x : M, TangentSpace I x :=
      VectorField.mpullback I (𝓡 (d + 1)) Ψ.symm (sphereConstProjField k hk c₀)
    have hX₀_cd : CMDiff ∞ (T% X₀) :=
      Ψ.symm.isLocalRiemannianIsometry.contMDiff_mpullback hP_cd
    have hX₀_ne : ∃ x : M, X₀ x ≠ 0 := by
      refine ⟨Ψ y₀, fun h0 ↦ hy₀ ?_⟩
      have h1 := Ψ.symm.isLocalRiemannianIsometry.mfderiv_apply_mpullback
        (sphereConstProjField k hk c₀) (Ψ y₀)
      change mfderiv I (𝓡 (d + 1)) Ψ.symm (Ψ y₀) (X₀ (Ψ y₀)) =
        sphereConstProjField k hk c₀ (Ψ.symm (Ψ y₀)) at h1
      rw [h0, map_zero, Ψ.symm_apply_apply] at h1
      exact h1.symm
    have hX₀_eq : vectorFieldEnergy I X₀ = k ^ 2 := by
      have hmp : X₀ = VectorField.mpullback I (𝓡 (d + 1)) Ψ.symm (sphereConstProjField k hk c₀) :=
        rfl
      rw [hmp, vectorFieldEnergy_mpullback_of_riemannianIsometry I (𝓡 (d + 1)) Ψ.symm hP_cd, hP_eq]
    have hAll_ge : ∀ (X : Π x : M, TangentSpace I x),
        CMDiff ∞ (T% X) → (∃ x : M, X x ≠ 0) → k ^ 2 ≤ vectorFieldEnergy I X := by
      intro X hX_cd ⟨x₁, hx₁⟩
      let X_S := VectorField.mpullback (𝓡 (d + 1)) I Ψ X
      have hXS_cd := Ψ.isLocalRiemannianIsometry.contMDiff_mpullback hX_cd
      have hXS_ne : ∃ y, X_S y ≠ 0 := by
        refine ⟨Ψ.symm x₁, fun h0 ↦ hx₁ ?_⟩
        have h1 := Ψ.isLocalRiemannianIsometry.mfderiv_apply_mpullback X (Ψ.symm x₁)
        change mfderiv (𝓡 (d + 1)) I Ψ (Ψ.symm x₁) (X_S (Ψ.symm x₁)) = X (Ψ (Ψ.symm x₁)) at h1
        rw [h0, map_zero, Ψ.apply_symm_apply] at h1
        exact h1.symm
      rw [← vectorFieldEnergy_mpullback_of_riemannianIsometry (𝓡 (d + 1)) I Ψ hX_cd]
      exact sphere_vectorFieldEnergy_ge hd hk hXS_cd hXS_ne
    have hsInf : sInf {E_val : ℝ | ∃ X : Π x : M, TangentSpace I x,
        CMDiff ∞ (T% X) ∧ (∃ x : M, X x ≠ 0) ∧ E_val = vectorFieldEnergy I X} = k ^ 2 := by
      refine le_antisymm ?_ ?_
      · refine csInf_le ⟨k ^ 2, ?_⟩ ⟨X₀, hX₀_cd, hX₀_ne, hX₀_eq.symm⟩
        rintro E_val ⟨X, hX, hneX, rfl⟩
        exact hAll_ge X hX hneX
      · refine le_csInf ⟨k ^ 2, X₀, hX₀_cd, hX₀_ne, hX₀_eq.symm⟩ ?_
        rintro E_val ⟨X, hX, hneX, rfl⟩
        exact hAll_ge X hX hneX
    exact ⟨hsInf, X₀, hX₀_cd, hX₀_ne, hX₀_eq⟩
  refine ⟨hlower, fun V hV_cd hV_inv hne heq ↦ ?_, hconv⟩
  have hiso := exists_riemannianIsometry_sphere_of_vectorFieldEnergy_eq
    I hφ hprin hdist hd hdim hfree hsing hk hRic hV_cd hV_inv hne heq
  exact ⟨hiso, heq.trans (hconv hiso).1.symm⟩

end NormalFrameChainAndRigidity

end Papers.arxiv_2504_18975
end
