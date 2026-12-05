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

public import PaperLib.Geometry.Riemannian.CodimOneGauss
public import Papers.arxiv_2504_18975.CohomogeneityOne
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian

import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Isometry.LeviCivita
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Normal-Frame Differential Identities on Cohomogeneity-1 Principal Orbits

This module formalizes the normal-frame Laplace–Beltrami, Hessian, and rough-Laplacian identities
from Sections 2 and 3 of Nunes and Ripoll (`arXiv:2504.18975v1`) on the principal orbit set $M^*$:

1. **Directional derivative and principal second fundamental form**:
   Defines `derivAlong`, normalized mean curvature `principalMeanCurvature` ($H$), and squared
   second fundamental form `principalSecondFundamentalFormNormSq` ($|B|^2$) with respect to any
   unit normal field $N$ orthogonal to the principal orbits, and proves $H^2 \le |B|^2 / (n - 1)$
   (`sq_meanCurvature_le_div`) and the normal gradient alignment $\mathrm{grad}\, u = N(u)\, N$
   (`mgradient_eq_derivAlong_smul_principalUnitNormal`).
2. **Normal-frame Laplace–Beltrami and Hessian identities**:
   Proves Proposition `\ref{laplaquad}` (`laplaceBeltrami_eq_of_invariant` and
   `laplaceBeltrami_sq_eq_of_invariant`) for any smooth unit normal $N$ orthogonal to principal
   orbits (including smoothness of $f = \langle \mathrm{grad}\, h, N \rangle$ on $M^*$), and the
   squared Hessian identity $|\mathrm{Hess}\, h|_{\mathrm{HS}}^2 = N(f)^2 + f^2 |B|^2$
   (`hessianSqNorm_eq_of_invariant`) for $N = \mathrm{grad}\, d$.
3. **Rough Laplacian and iterated normal derivative identities**:
   Proves $\nabla^* \nabla (\mathrm{grad}\, h) = (-N(N(f)) + (n - 1) H N(f) + |B|^2 f) N$
   (`roughLaplacian_mgradient_eq_of_invariant` and `roughLaplacian_smul_normal_eq`) and
   $\Delta(N(f)) = N(N(N(f))) - (n - 1) H N(N(f))$ (`laplaceBeltrami_derivAlong_normal_eq`).

## Main declarations

* `Papers.«arxiv-2504.18975».derivAlong`,
  `Papers.«arxiv-2504.18975».principalMeanCurvature`,
  `Papers.«arxiv-2504.18975».principalSecondFundamentalFormNormSq`,
  `Papers.«arxiv-2504.18975».sq_meanCurvature_le_div`
* `Papers.«arxiv-2504.18975».mgradient_eq_derivAlong_smul_principalUnitNormal`,
  `Papers.«arxiv-2504.18975».laplaceBeltrami_eq_of_invariant`,
  `Papers.«arxiv-2504.18975».laplaceBeltrami_sq_eq_of_invariant`,
  `Papers.«arxiv-2504.18975».hessianSqNorm_eq_of_invariant`
* `Papers.«arxiv-2504.18975».roughLaplacian_mgradient_eq_of_invariant`,
  `Papers.«arxiv-2504.18975».roughLaplacian_smul_normal_eq`,
  `Papers.«arxiv-2504.18975».laplaceBeltrami_derivAlong_normal_eq`

## Source correspondence

* `main.tex` (`arXiv:2504.18975v1`):
  * Section 2, Proposition `\ref{laplaquad}` (lines 310–358):
    `laplaceBeltrami_eq_of_invariant`, `laplaceBeltrami_sq_eq_of_invariant`.
  * Section 3, normal-frame identities (lines 431–510):
    `sq_meanCurvature_le_div`, `hessianSqNorm_eq_of_invariant`,
    `roughLaplacian_smul_normal_eq`, `laplaceBeltrami_derivAlong_normal_eq`.
-/

public section

open Bundle CovariantDerivative FiberBundle Function Manifold Metric Module Set
  Riemannian TauCeti TauCeti.Manifold Topology VectorField
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2504_18975

/-! ### Normal-frame Laplace–Beltrami, Hessian, and rough-Laplacian identities -/

section NormalFrameIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The directional derivative $X(u)(p) = du_p(X(p))$ of a scalar function `u : M → ℝ` along a
vector field `X`. -/
@[expose]
def derivAlong (X : Π p : M, TangentSpace I p) (u : M → ℝ) (p : M) : ℝ :=
  mvfderiv I u p (X p)

/-- Definitional unfolding of `derivAlong`. -/
theorem derivAlong_def (X : Π p : M, TangentSpace I p) (u : M → ℝ) (p : M) :
    derivAlong I X u p = mvfderiv I u p (X p) :=
  rfl

theorem derivAlong_eq_inner_mgradient [FiniteDimensional ℝ E] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (X : Π p : M, TangentSpace I p) (u : M → ℝ) (p : M) :
    derivAlong I X u p = inner ℝ (mgradient I u p) (X p) :=
  (inner_mgradient (X p)).symm

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {I}
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  {φ : G →* TauCeti.Isom I M}

/-- The directional derivative $N(u)$ of a $G$-invariant function along $N = \mathrm{grad}\, d$ is
$G$-invariant on the principal set $M^*$. -/
theorem derivAlong_principalUnitNormal_invariant
    {M_star : Set M} {d : M → ℝ} {a b : ℝ}
    (hprin : IsCohomogeneityOnePrincipalSet I IG φ M_star)
    (hdist : IsSeparatingPrincipalDistance I IG φ M_star d a b)
    {u : M → ℝ} (hu_inv : ∀ g x, u (φ g x) = u x)
    (g : G) {p : M} (hp : p ∈ M_star) :
    derivAlong I (principalUnitNormal I d) u (φ g p) =
      derivAlong I (principalUnitNormal I d) u p := by
  rw [derivAlong_def, derivAlong_def, ← isInvariant_principalUnitNormal_on hprin hdist g hp]
  have hcomp : u ∘ φ g = u := funext (hu_inv g)
  by_cases hmd : MDiffAt u (φ g p)
  · have hchain := mvfderiv_comp_apply p hmd
      ((φ g).isLocalRiemannianIsometry.mdifferentiableAt p) (principalUnitNormal I d p)
    rw [← hchain, hcomp]
  · have hnot : ¬MDiffAt u p := by
      intro hmdp
      have hpt : φ g⁻¹ (φ g p) = p := by
        rw [map_inv]
        exact (φ g).symm_apply_apply p
      have hmdp' : MDiffAt u (φ g⁻¹ (φ g p)) := by rwa [hpt]
      have hcomp_inv : u ∘ φ g⁻¹ = u := funext (hu_inv g⁻¹)
      have h1 : MDiffAt (u ∘ φ g⁻¹) (φ g p) :=
        hmdp'.comp (φ g p) ((φ g⁻¹).isLocalRiemannianIsometry.mdifferentiableAt (φ g p))
      rw [hcomp_inv] at h1
      exact hmd h1
    simp [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hmd,
      mfderiv_zero_of_not_mdifferentiableAt hnot]

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

section
variable (I)

/-- The normalized mean curvature
$H(p) = -\frac{1}{n - 1}\sum_{i=1}^{n-1} \langle \nabla_{E_i} N, E_i \rangle$
of the principal orbit through $p \in M^*$ with respect to a unit normal field $N$. -/
@[expose]
def principalMeanCurvature
    (N : Π p : M, TangentSpace I p) (p : M) : ℝ :=
  -(∑ i, inner ℝ (leviCivitaConnection I M N p
    (stdOrthonormalBasis ℝ (TangentSpace I p) i))
    (stdOrthonormalBasis ℝ (TangentSpace I p) i)) /
    ((Module.finrank ℝ E : ℝ) - 1)

/-- Definitional unfolding of `principalMeanCurvature`. -/
theorem principalMeanCurvature_def
    (N : Π p : M, TangentSpace I p) (p : M) :
    principalMeanCurvature I N p =
      -(∑ i, inner ℝ (leviCivitaConnection I M N p
        (stdOrthonormalBasis ℝ (TangentSpace I p) i))
        (stdOrthonormalBasis ℝ (TangentSpace I p) i)) /
        ((Module.finrank ℝ E : ℝ) - 1) :=
  rfl

/-- The squared Hilbert–Schmidt norm
$|B(p)|^2 = \sum_{i,j=1}^{n-1} \langle \nabla_{E_i} N, E_j \rangle^2$
of the second fundamental form of the principal orbit through $p \in M^*$ with respect to a unit
normal field $N$. -/
@[expose]
def principalSecondFundamentalFormNormSq
    (N : Π p : M, TangentSpace I p) (p : M) : ℝ :=
  ∑ i, ∑ j, (inner ℝ (leviCivitaConnection I M N p
    (stdOrthonormalBasis ℝ (TangentSpace I p) i))
    (stdOrthonormalBasis ℝ (TangentSpace I p) j)) ^ 2

/-- Definitional unfolding of `principalSecondFundamentalFormNormSq`. -/
theorem principalSecondFundamentalFormNormSq_def
    (N : Π p : M, TangentSpace I p) (p : M) :
    principalSecondFundamentalFormNormSq I N p =
      ∑ i, ∑ j, (inner ℝ (leviCivitaConnection I M N p
        (stdOrthonormalBasis ℝ (TangentSpace I p) i))
        (stdOrthonormalBasis ℝ (TangentSpace I p) j)) ^ 2 :=
  rfl

end

private lemma inner_leviCivitaConnection_unitNormal_self_eq_zero
    {M_star : Set M} {N : Π p : M, TangentSpace I p}
    (hprin : IsCohomogeneityOnePrincipalSet I IG φ M_star)
    (hN : IsPrincipalUnitNormal I IG φ M_star N)
    {p : M} (hp : p ∈ M_star) (v : TangentSpace I p) :
    inner ℝ (leviCivitaConnection I M N p v) (N p) = 0 := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (WithTop.coe_le_coe.mpr le_top)
  have hN_md : MDiffAt (T% N) p :=
    (hN.1.contMDiffAt (hprin.1.mem_nhds hp)).mdifferentiableAt (by simp)
  have hmet := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
    (FiberBundle.extend E v) hN_md hN_md
  have hev : (fun y : M ↦ inner ℝ (N y) (N y)) =ᶠ[𝓝 p] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hprin.1.mem_nhds hp] with y hy
    rw [real_inner_self_eq_norm_sq, hN.2.1 y hy, one_pow]
  rw [hev.mvfderiv_eq, mvfderiv_const, zero_apply] at hmet
  simp only [FiberBundle.extend_apply_self] at hmet
  linarith [real_inner_comm (N p) (leviCivitaConnection I M N p v)]

private lemma inner_leviCivitaConnection_principalUnitNormal_symm
    {M_star : Set M} {d : M → ℝ} {a b : ℝ}
    (hprin : IsCohomogeneityOnePrincipalSet I IG φ M_star)
    (hdist : IsSeparatingPrincipalDistance I IG φ M_star d a b)
    {p : M} (hp : p ∈ M_star) (u v : TangentSpace I p) :
    inner ℝ (leviCivitaConnection I M (principalUnitNormal I d) p u) v =
      inner ℝ (leviCivitaConnection I M (principalUnitNormal I d) p v) u := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (WithTop.coe_le_coe.mpr le_top)
  rw [show principalUnitNormal I d = mgradient I d from rfl, ← hessian_def, ← hessian_def]
  exact hessian_symm p
    ((hdist.2.2.2.1.contMDiffAt (hprin.1.mem_nhds hp)).of_le (by simp)) u v

private lemma leviCivitaConnection_principalUnitNormal_apply_self
    {M_star : Set M} {d : M → ℝ} {a b : ℝ}
    (hprin : IsCohomogeneityOnePrincipalSet I IG φ M_star)
    (hdist : IsSeparatingPrincipalDistance I IG φ M_star d a b)
    {p : M} (hp : p ∈ M_star) :
    leviCivitaConnection I M (principalUnitNormal I d) p (principalUnitNormal I d p) = 0 := by
  have hN := isPrincipalUnitNormal_principalUnitNormal hprin hdist
  apply ext_inner_right ℝ
  intro v
  rw [inner_leviCivitaConnection_principalUnitNormal_symm hprin hdist hp,
    inner_leviCivitaConnection_unitNormal_self_eq_zero hprin hN hp, inner_zero_left]

private noncomputable def adaptedPrincipalBasis
    {M_star : Set M} {N : Π p : M, TangentSpace I p}
    (hprin : IsCohomogeneityOnePrincipalSet I IG φ M_star)
    (hN : IsPrincipalUnitNormal I IG φ M_star N)
    {p : M} (hp : p ∈ M_star) :
    OrthonormalBasis (Option (Fin (Module.finrank ℝ (orbitTangentSubmodule I IG φ p)))) ℝ
      (TangentSpace I p) := by
  let _ : FiniteDimensional ℝ (TangentSpace I p) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) p
  let K := orbitTangentSubmodule I IG φ p
  let bT := stdOrthonormalBasis ℝ K
  let f : Option (Fin (Module.finrank ℝ K)) → TangentSpace I p := fun o ↦
    match o with
    | some i => (bT i : TangentSpace I p)
    | none => N p
  have hon : Orthonormal ℝ f := by
    refine ⟨fun o ↦ ?_, fun o₁ o₂ hne ↦ ?_⟩
    · cases o with
      | none => exact hN.2.1 p hp
      | some i => simpa only [f, Submodule.norm_coe] using bT.orthonormal.1 i
    · cases o₁ <;> cases o₂
      · exact (hne rfl).elim
      · dsimp only [f]
        exact Submodule.inner_left_of_mem_orthogonal (bT _).2
          (show N p ∈ Kᗮ from hN.2.2 p hp)
      · dsimp only [f]
        exact Submodule.inner_right_of_mem_orthogonal (bT _).2
          (show N p ∈ Kᗮ from hN.2.2 p hp)
      · dsimp only [f]
        exact bT.orthonormal.2 fun hij ↦ hne (congrArg some hij)
  have hcard : Fintype.card (Option (Fin (Module.finrank ℝ K))) =
      Module.finrank ℝ (TangentSpace I p) := by
    have hsum := Submodule.finrank_add_finrank_orthogonal K
    rw [hprin.2.2.2 p hp] at hsum
    rw [Fintype.card_option, Fintype.card_fin]
    omega
  exact (basisOfOrthonormalOfCardEqFinrank hon hcard).toOrthonormalBasis
    (by rwa [coe_basisOfOrthonormalOfCardEqFinrank])

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma adaptedPrincipalBasis_none
    {M_star : Set M} {N : Π p : M, TangentSpace I p}
    (hprin : IsCohomogeneityOnePrincipalSet I IG φ M_star)
    (hN : IsPrincipalUnitNormal I IG φ M_star N)
    {p : M} (hp : p ∈ M_star) :
    adaptedPrincipalBasis hprin hN hp none = N p := by
  dsimp only [adaptedPrincipalBasis]
  rw [_root_.Module.Basis.coe_toOrthonormalBasis]
  exact congrFun (coe_basisOfOrthonormalOfCardEqFinrank _ _) none

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma adaptedPrincipalBasis_some
    {M_star : Set M} {N : Π p : M, TangentSpace I p}
    (hprin : IsCohomogeneityOnePrincipalSet I IG φ M_star)
    (hN : IsPrincipalUnitNormal I IG φ M_star N)
    {p : M} (hp : p ∈ M_star)
    (i : Fin (Module.finrank ℝ (orbitTangentSubmodule I IG φ p))) :
    adaptedPrincipalBasis hprin hN hp (some i) =
      (stdOrthonormalBasis ℝ (orbitTangentSubmodule I IG φ p) i : TangentSpace I p) := by
  dsimp only [adaptedPrincipalBasis]
  rw [_root_.Module.Basis.coe_toOrthonormalBasis]
  exact congrFun (coe_basisOfOrthonormalOfCardEqFinrank _ _) (some i)

private lemma principalMeanCurvature_eq_adapted_sum
    {M_star : Set M} {N : Π p : M, TangentSpace I p}
    (hprin : IsCohomogeneityOnePrincipalSet I IG φ M_star)
    (hN : IsPrincipalUnitNormal I IG φ M_star N)
    {p : M} (hp : p ∈ M_star) :
    principalMeanCurvature I N p =
      -(∑ i : Fin (Module.finrank ℝ (orbitTangentSubmodule I IG φ p)),
        inner ℝ (leviCivitaConnection I M N p
          (stdOrthonormalBasis ℝ (orbitTangentSubmodule I IG φ p) i))
          (stdOrthonormalBasis ℝ (orbitTangentSubmodule I IG φ p) i)) /
        ((Module.finrank ℝ E : ℝ) - 1) := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (WithTop.coe_le_coe.mpr le_top)
  let B := adaptedPrincipalBasis hprin hN hp
  rw [principalMeanCurvature_def]
  congr 2
  have htr : ∑ i, inner ℝ (leviCivitaConnection I M N p
      (stdOrthonormalBasis ℝ (TangentSpace I p) i))
      (stdOrthonormalBasis ℝ (TangentSpace I p) i) =
      ∑ o, inner ℝ (leviCivitaConnection I M N p (B o)) (B o) := by
    have h1 := (LinearMap.trace_eq_sum_inner
      (leviCivitaConnection I M N p).toLinearMap
      (stdOrthonormalBasis ℝ (TangentSpace I p))).trans
      (Finset.sum_congr rfl fun i _ ↦ real_inner_comm _ _)
    have h2 := (LinearMap.trace_eq_sum_inner
      (leviCivitaConnection I M N p).toLinearMap B).trans
      (Finset.sum_congr rfl fun o _ ↦ real_inner_comm _ _)
    exact h1.symm.trans h2
  rw [htr, Fintype.sum_option]
  dsimp only [B]
  rw [adaptedPrincipalBasis_none,
    inner_leviCivitaConnection_unitNormal_self_eq_zero hprin hN hp (N p), zero_add]
  simp only [adaptedPrincipalBasis_some]

private lemma principalSecondFundamentalFormNormSq_eq_adapted_sum
    {M_star : Set M} {d : M → ℝ} {a b : ℝ}
    (hprin : IsCohomogeneityOnePrincipalSet I IG φ M_star)
    (hdist : IsSeparatingPrincipalDistance I IG φ M_star d a b)
    {p : M} (hp : p ∈ M_star) :
    principalSecondFundamentalFormNormSq I (principalUnitNormal I d) p =
      ∑ i : Fin (Module.finrank ℝ (orbitTangentSubmodule I IG φ p)),
        ∑ j : Fin (Module.finrank ℝ (orbitTangentSubmodule I IG φ p)),
          (inner ℝ (leviCivitaConnection I M (principalUnitNormal I d) p
            (stdOrthonormalBasis ℝ (orbitTangentSubmodule I IG φ p) i))
            (stdOrthonormalBasis ℝ (orbitTangentSubmodule I IG φ p) j)) ^ 2 := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (WithTop.coe_le_coe.mpr le_top)
  let hN := isPrincipalUnitNormal_principalUnitNormal hprin hdist
  let B := adaptedPrincipalBasis hprin hN hp
  have htsq : principalSecondFundamentalFormNormSq I (principalUnitNormal I d) p =
      ∑ o₁, ∑ o₂,
        (inner ℝ (leviCivitaConnection I M (principalUnitNormal I d) p (B o₁)) (B o₂)) ^ 2 := by
    simpa [principalSecondFundamentalFormNormSq_def, tensorSqNorm_def] using
      tensorSqNorm_eq_sum_of_orthonormalBasis I
        (fun y ↦ (leviCivitaConnection I M (principalUnitNormal I d) y).toLinearMap) p B
  rw [htsq, Fintype.sum_option]
  have hnone : ∑ o₂, (inner ℝ (leviCivitaConnection I M (principalUnitNormal I d) p (B none))
      (B o₂)) ^ 2 = 0 := by
    dsimp only [B]
    simp [adaptedPrincipalBasis_none,
      leviCivitaConnection_principalUnitNormal_apply_self hprin hdist hp]
  rw [hnone, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_option]
  dsimp only [B]
  rw [adaptedPrincipalBasis_none,
    inner_leviCivitaConnection_unitNormal_self_eq_zero hprin hN hp,
    zero_pow two_ne_zero, zero_add]
  simp only [adaptedPrincipalBasis_some]

/-- **Mean curvature vs. second fundamental form inequality (`(\ref{B})`, `main.tex:458-465`)**:
$H(p)^2 \le |B(p)|^2 / (n - 1)$ on the principal set $M^*$ for $n = \dim M \ge 2$. -/
theorem sq_meanCurvature_le_div
    {M_star : Set M} {N : Π p : M, TangentSpace I p}
    (hprin : IsCohomogeneityOnePrincipalSet I IG φ M_star)
    (hN : IsPrincipalUnitNormal I IG φ M_star N)
    (hn : 2 ≤ Module.finrank ℝ E)
    {p : M} (hp : p ∈ M_star) :
    (principalMeanCurvature I N p) ^ 2 ≤
      principalSecondFundamentalFormNormSq I N p / ((Module.finrank ℝ E : ℝ) - 1) := by
  let _ : FiniteDimensional ℝ (TangentSpace I p) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) p
  let K := orbitTangentSubmodule I IG φ p
  let bT := stdOrthonormalBasis ℝ K
  let B := adaptedPrincipalBasis hprin hN hp
  have hdimK : Module.finrank ℝ K = Module.finrank ℝ E - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal K
    rw [hprin.2.2.2 p hp] at hsum
    change Module.finrank ℝ K + 1 = Module.finrank ℝ E at hsum
    omega
  have hn1_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
    linarith
  have hcardK : (Fintype.card (Fin (Module.finrank ℝ K)) : ℝ) = (Module.finrank ℝ E : ℝ) - 1 := by
    rw [Fintype.card_fin, hdimK, Nat.cast_sub (by omega), Nat.cast_one]
  let a : Fin (Module.finrank ℝ K) → ℝ := fun i ↦
    inner ℝ (leviCivitaConnection I M N p (bT i)) (bT i)
  have hcs : (∑ i, a i) ^ 2 ≤ ((Module.finrank ℝ E : ℝ) - 1) * ∑ i, (a i) ^ 2 := by
    have hnn : 0 ≤ ∑ i : Fin (Module.finrank ℝ K),
        ∑ j : Fin (Module.finrank ℝ K), (a i - a j) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have hexp : ∑ i : Fin (Module.finrank ℝ K), ∑ j : Fin (Module.finrank ℝ K), (a i - a j) ^ 2 =
        2 * (Fintype.card (Fin (Module.finrank ℝ K)) : ℝ) * ∑ i, (a i) ^ 2 -
          2 * (∑ i, a i) ^ 2 := by
      have h1 : ∀ i j : Fin (Module.finrank ℝ K),
          (a i - a j) ^ 2 = a i ^ 2 + a j ^ 2 - 2 * (a i * a j) := fun i j ↦ by ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, sq]
      ring
    rw [hcardK] at hexp
    linarith
  have htsq : principalSecondFundamentalFormNormSq I N p =
      ∑ o₁, ∑ o₂, (inner ℝ (leviCivitaConnection I M N p (B o₁)) (B o₂)) ^ 2 := by
    simpa [principalSecondFundamentalFormNormSq_def, tensorSqNorm_def] using
      tensorSqNorm_eq_sum_of_orthonormalBasis I
        (fun y ↦ (leviCivitaConnection I M N y).toLinearMap) p B
  have hdiag_le : ∑ i, (a i) ^ 2 ≤ principalSecondFundamentalFormNormSq I N p := by
    rw [htsq, Fintype.sum_option]
    refine le_add_of_nonneg_of_le
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [Fintype.sum_option]
    refine le_add_of_nonneg_of_le (sq_nonneg _) ?_
    have hterm : (a i) ^ 2 =
        (inner ℝ (leviCivitaConnection I M N p (B (some i))) (B (some i))) ^ 2 := by
      dsimp only [a, B]
      rw [adaptedPrincipalBasis_some]
    rw [hterm]
    exact Finset.single_le_sum
      (f := fun j ↦ (inner ℝ (leviCivitaConnection I M N p (B (some i))) (B (some j))) ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  rw [principalMeanCurvature_eq_adapted_sum hprin hN hp, div_pow, neg_sq]
  rw [div_le_div_iff₀ (sq_pos_of_pos hn1_pos) hn1_pos]
  nlinarith [sq_nonneg (∑ i, a i), hcs, hdiag_le]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma mgradient_mem_orthogonal_of_invariantOn
    {M_star : Set M} (hprin : IsCohomogeneityOnePrincipalSet I IG φ M_star)
    (hφ : ContMDiff (IG.prod I) I ∞ (fun q : G × M ↦ φ q.1 q.2))
    {u : M → ℝ} {p : M} (hp : p ∈ M_star)
    (hu_md : MDifferentiableAt I 𝓘(ℝ) u p)
    (hu_inv : ∀ g, ∀ x ∈ M_star, u (φ g x) = u x) :
    mgradient I u p ∈ (orbitTangentSubmodule I IG φ p)ᗮ := by
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨v, rfl⟩
  have h1 : φ 1 p = p := by rw [map_one, RiemannianIsometry.one_apply]
  have horb_md : MDifferentiableAt IG I (fun g : G ↦ φ g p) 1 :=
    (hφ.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  have hev_g : (u ∘ fun g : G ↦ φ g p) =ᶠ[𝓝 (1 : G)] fun _ : G ↦ u p := by
    filter_upwards [horb_md.continuousAt.preimage_mem_nhds
      (hprin.1.mem_nhds (by rwa [h1] : φ 1 p ∈ M_star))] with g _
    exact hu_inv g p hp
  have h0 : mvfderiv IG (u ∘ fun g : G ↦ φ g p) 1 v = 0 := by
    rw [hev_g.mvfderiv_eq, mvfderiv_const, zero_apply]
  have hu_md1 : MDifferentiableAt I 𝓘(ℝ) u (φ 1 p) := by rwa [h1]
  have hchain := mfderiv_comp_apply (1 : G) hu_md1 horb_md v
  change mvfderiv IG (u ∘ fun g : G ↦ φ g p) 1 v =
    mvfderiv I u (φ 1 p) (mfderiv IG I (fun g : G ↦ φ g p) 1 v) at hchain
  rw [hchain] at h0
  have hcast_eq : (tangentSpaceCast I h1).comp
      (mfderiv IG I (fun g : G ↦ φ g p) 1).toLinearMap v =
      tangentSpaceCast I h1 (mfderiv IG I (fun g : G ↦ φ g p) 1 v) := rfl
  rw [hcast_eq, real_inner_comm, inner_mgradient]
  generalize hq : φ 1 p = q at h1 h0 ⊢
  subst h1
  exact h0

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- On the principal set $M^*$, the gradient of any differentiable $G$-invariant function $u$
aligns with any unit normal $N$: $\mathrm{grad}\, u(p) = N(u)(p) \, N(p)$. -/
theorem mgradient_eq_derivAlong_smul_principalUnitNormal
    {M_star : Set M} {N : Π p : M, TangentSpace I p}
    (hprin : IsCohomogeneityOnePrincipalSet I IG φ M_star)
    (hN : IsPrincipalUnitNormal I IG φ M_star N)
    (hφ : ContMDiff (IG.prod I) I ∞ (fun q : G × M ↦ φ q.1 q.2))
    {u : M → ℝ} (hu_md : ∀ p ∈ M_star, MDifferentiableAt I 𝓘(ℝ) u p)
    (hu_inv : ∀ g x, u (φ g x) = u x)
    {p : M} (hp : p ∈ M_star) :
    mgradient I u p = derivAlong I N u p • N p := by
  have horth := mgradient_mem_orthogonal_of_invariantOn hprin hφ hp (hu_md p hp)
    (fun g x _ ↦ hu_inv g x)
  rw [eq_inner_smul_principalUnitNormal hprin hN hp horth, derivAlong_eq_inner_mgradient]

private lemma divergence_unitNormal (hn : 2 ≤ Module.finrank ℝ E)
    (N : Π p : M, TangentSpace I p) (p : M) :
    divergence I N p = -((Module.finrank ℝ E : ℝ) - 1) * principalMeanCurvature I N p := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (WithTop.coe_le_coe.mpr le_top)
  rw [divergence_def, principalMeanCurvature_def]
  have htr : LinearMap.trace ℝ (TangentSpace I p)
      (leviCivitaConnection I M N p).toLinearMap =
      ∑ i, inner ℝ (leviCivitaConnection I M N p
        (stdOrthonormalBasis ℝ (TangentSpace I p) i))
        (stdOrthonormalBasis ℝ (TangentSpace I p) i) := by
    rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ (TangentSpace I p))]
    exact Finset.sum_congr rfl fun i _ ↦ real_inner_comm _ _
  rw [htr]
  have hn_ne : ((Module.finrank ℝ E : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
    linarith
  field_simp [hn_ne]

private lemma contMDiffOn_derivAlong_unitNormal
    {M_star : Set M} {N : Π p : M, TangentSpace I p}
    (hprin : IsCohomogeneityOnePrincipalSet I IG φ M_star)
    (hN : IsPrincipalUnitNormal I IG φ M_star N) {k : ℕ∞}
    {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ) ((k + 1 : ℕ∞) : ℕ∞ω) u M_star) :
    ContMDiffOn I 𝓘(ℝ) (k : ℕ∞ω) (derivAlong I N u) M_star := by
  let _ : IsManifold I ((k : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞)
    (by rw [← WithTop.coe_one, ← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr le_top)
  intro x hx
  have hux : ContMDiffAt I 𝓘(ℝ) ((k : ℕ∞ω) + 1) u x := by
    simpa [WithTop.coe_add] using hu.contMDiffAt (hprin.1.mem_nhds hx)
  have hNx : ContMDiffAt I I.tangent (k : ℕ∞ω) (T% N) x :=
    (hN.1.contMDiffAt (hprin.1.mem_nhds hx)).of_le (WithTop.coe_le_coe.mpr le_top)
  have h1 := ContMDiffAt.inner_bundle (E := fun y : M ↦ TangentSpace I y) (b := id)
    (contMDiffAt_mgradient (n := (k : ℕ∞ω)) hux) hNx
  exact ContMDiffAt.contMDiffWithinAt
    (h1.congr (fun y _ ↦ derivAlong_eq_inner_mgradient I N u y)
      (derivAlong_eq_inner_mgradient I N u x))

private lemma laplaceBeltrami_eq_of_invariantOn
    {M_star : Set M} {N : Π p : M, TangentSpace I p}
    (hprin : IsCohomogeneityOnePrincipalSet I IG φ M_star)
    (hN : IsPrincipalUnitNormal I IG φ M_star N) (hn : 2 ≤ Module.finrank ℝ E)
    (hφ : ContMDiff (IG.prod I) I ∞ (fun q : G × M ↦ φ q.1 q.2))
    {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ) 2 u M_star)
    (hu_inv : ∀ g, ∀ x ∈ M_star, u (φ g x) = u x)
    {p : M} (hp : p ∈ M_star) :
    laplaceBeltrami I u p =
      derivAlong I N (derivAlong I N u) p -
        ((Module.finrank ℝ E : ℝ) - 1) * principalMeanCurvature I N p *
          derivAlong I N u p := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (WithTop.coe_le_coe.mpr le_top)
  let g_u : M → ℝ := derivAlong I N u
  have hgrad_ev : mgradient I u =ᶠ[𝓝 p] g_u • N := by
    filter_upwards [hprin.1.mem_nhds hp] with x hx
    have hux_md : MDifferentiableAt I 𝓘(ℝ) u x :=
      (hu.contMDiffAt (hprin.1.mem_nhds hx)).mdifferentiableAt (by norm_num : (2 : ℕ∞ω) ≠ 0)
    have horth := mgradient_mem_orthogonal_of_invariantOn hprin hφ hx hux_md hu_inv
    change mgradient I u x = derivAlong I N u x • N x
    rw [eq_inner_smul_principalUnitNormal hprin hN hx horth, derivAlong_eq_inner_mgradient]
  have hgu_on : ContMDiffOn I 𝓘(ℝ) 1 g_u M_star :=
    contMDiffOn_derivAlong_unitNormal hprin hN (k := 1) hu
  have hgu_md : MDifferentiableAt I 𝓘(ℝ) g_u p :=
    (hgu_on.contMDiffAt (hprin.1.mem_nhds hp)).mdifferentiableAt one_ne_zero
  have hN_md : MDiffAt (T% N) p :=
    (hN.1.contMDiffAt (hprin.1.mem_nhds hp)).mdifferentiableAt (by simp)
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOnUniv
  have hguN_md : MDiffAt (T% (g_u • N)) p := hgu_md.smul_section hN_md
  have hev_b : (T% (mgradient I u)) =ᶠ[𝓝 p] (T% (g_u • N)) :=
    hgrad_ev.mono fun x hx ↦ congrArg (TotalSpace.mk' E x) hx
  have hgm_md : MDiffAt (T% (mgradient I u)) p := hguN_md.congr_of_eventuallyEq hev_b
  rw [laplaceBeltrami_def, divergence_def,
    hcov.congr_of_eventuallyEq hgm_md hguN_md Filter.univ_mem hgrad_ev, ← divergence_def,
    divergence_smul_function I g_u N p hgu_md hN_md, divergence_unitNormal hn N p,
    derivAlong_def]
  ring

/-- **Proposition `\ref{laplaquad}` (linear form and smoothness, `arXiv:2504.18975v1`, Section 2,
lines 310–358)**: for any smooth unit normal field $N$ orthogonal to the principal orbits $M^*$ and
any smooth $G$-invariant function $h$, the normal component
$f = \langle \mathrm{grad}\, h, N \rangle$ is smooth on $M^*$ and
$\Delta h = N(f) - (n - 1) H f$ on $M^*$. -/
theorem laplaceBeltrami_eq_of_invariant
    {M_star : Set M} {N : Π p : M, TangentSpace I p}
    (hprin : IsCohomogeneityOnePrincipalSet I IG φ M_star)
    (hN : IsPrincipalUnitNormal I IG φ M_star N) (hn : 2 ≤ Module.finrank ℝ E)
    (hφ : ContMDiff (IG.prod I) I ∞ (fun q : G × M ↦ φ q.1 q.2))
    {h : M → ℝ} (hh : ContMDiffOn I 𝓘(ℝ) ∞ h M_star)
    (hh_inv : ∀ g x, h (φ g x) = h x) :
    let f : M → ℝ := fun x ↦ inner ℝ (mgradient I h x) (N x)
    ContMDiffOn I 𝓘(ℝ) ∞ f M_star ∧
      ∀ p ∈ M_star, laplaceBeltrami I h p =
        derivAlong I N f p -
          ((Module.finrank ℝ E : ℝ) - 1) * principalMeanCurvature I N p * f p := by
  intro f
  have hf_eq : f = derivAlong I N h := funext fun x ↦ (derivAlong_eq_inner_mgradient I N h x).symm
  refine ⟨?_, fun p hp ↦ ?_⟩
  · rw [hf_eq]
    exact contMDiffOn_derivAlong_unitNormal hprin hN (k := ⊤) (by simpa using hh)
  · rw [hf_eq]
    exact laplaceBeltrami_eq_of_invariantOn hprin hN hn hφ
      (hh.of_le (WithTop.coe_le_coe.mpr le_top)) (fun g x _ ↦ hh_inv g x) hp

/-- **Proposition `\ref{laplaquad}` (`(\ref{dh})`, `arXiv:2504.18975v1`, Section 2,
lines 310–358)**: for any smooth unit normal field $N$ orthogonal to the principal orbits $M^*$ and
any smooth $G$-invariant function $h$, $f = \langle \mathrm{grad}\, h, N \rangle \in C^\infty(M^*)$
and $(\Delta h)^2 = N(f)^2 - 2(n - 1) f H N(f) + (n - 1)^2 f^2 H^2$ on $M^*$. -/
theorem laplaceBeltrami_sq_eq_of_invariant
    {M_star : Set M} {N : Π p : M, TangentSpace I p}
    (hprin : IsCohomogeneityOnePrincipalSet I IG φ M_star)
    (hN : IsPrincipalUnitNormal I IG φ M_star N) (hn : 2 ≤ Module.finrank ℝ E)
    (hφ : ContMDiff (IG.prod I) I ∞ (fun q : G × M ↦ φ q.1 q.2))
    {h : M → ℝ} (hh : ContMDiffOn I 𝓘(ℝ) ∞ h M_star)
    (hh_inv : ∀ g x, h (φ g x) = h x) :
    let f : M → ℝ := fun x ↦ inner ℝ (mgradient I h x) (N x)
    ContMDiffOn I 𝓘(ℝ) ∞ f M_star ∧
      ∀ p ∈ M_star, (laplaceBeltrami I h p) ^ 2 =
        (derivAlong I N f p) ^ 2 -
          2 * ((Module.finrank ℝ E : ℝ) - 1) * f p * principalMeanCurvature I N p *
            derivAlong I N f p +
          ((Module.finrank ℝ E : ℝ) - 1) ^ 2 * (f p) ^ 2 * (principalMeanCurvature I N p) ^ 2 := by
  intro f
  obtain ⟨hf_cd, hlin⟩ := laplaceBeltrami_eq_of_invariant hprin hN hn hφ hh hh_inv
  refine ⟨hf_cd, fun p hp ↦ ?_⟩
  rw [hlin p hp]
  ring

/-- **Normal-frame squared Hessian identity (`main.tex:443-448`)**:
$|\mathrm{Hess}\, h|_{\mathrm{HS}}^2 = N(f)^2 + f^2 |B|^2$ on $M^*$. -/
theorem hessianSqNorm_eq_of_invariant
    {M_star : Set M} {d : M → ℝ} {a b : ℝ}
    (hprin : IsCohomogeneityOnePrincipalSet I IG φ M_star)
    (hdist : IsSeparatingPrincipalDistance I IG φ M_star d a b)
    (hφ : ContMDiff (IG.prod I) I ∞ (fun q : G × M ↦ φ q.1 q.2))
    {h : M → ℝ} (hh : ContMDiffOn I 𝓘(ℝ) 2 h M_star)
    (hh_inv : ∀ g x, h (φ g x) = h x)
    {p : M} (hp : p ∈ M_star) :
    let N := principalUnitNormal I d
    let f : M → ℝ := fun x ↦ inner ℝ (mgradient I h x) (N x)
    hessianSqNorm I h p =
      (derivAlong I N f p) ^ 2 + (f p) ^ 2 * principalSecondFundamentalFormNormSq I N p := by
  intro N f
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (WithTop.coe_le_coe.mpr le_top)
  let hN := isPrincipalUnitNormal_principalUnitNormal hprin hdist
  have hh_at : ContMDiffAt I 𝓘(ℝ) 2 h p := hh.contMDiffAt (hprin.1.mem_nhds hp)
  have hh_md : ∀ x ∈ M_star, MDifferentiableAt I 𝓘(ℝ) h x := fun x hx ↦
    (hh.contMDiffAt (hprin.1.mem_nhds hx)).mdifferentiableAt (by norm_num : (2 : ℕ∞ω) ≠ 0)
  have hf_eq : ∀ x ∈ M_star, f x = derivAlong I N h x := fun x _ ↦
    (derivAlong_eq_inner_mgradient I N h x).symm
  have hgrad_ev : mgradient I h =ᶠ[𝓝 p] f • N := by
    filter_upwards [hprin.1.mem_nhds hp] with x hx
    change mgradient I h x = f x • N x
    rw [hf_eq x hx]
    exact mgradient_eq_derivAlong_smul_principalUnitNormal hprin hN hφ hh_md hh_inv hx
  have hf_on : ContMDiffOn I 𝓘(ℝ) 1 f M_star :=
    (contMDiffOn_derivAlong_unitNormal hprin hN (k := 1) hh).congr
      fun x _ ↦ (derivAlong_eq_inner_mgradient I N h x).symm
  have hf_md : MDifferentiableAt I 𝓘(ℝ) f p :=
    (hf_on.contMDiffAt (hprin.1.mem_nhds hp)).mdifferentiableAt one_ne_zero
  have hN_md : MDiffAt (T% N) p :=
    (hN.1.contMDiffAt (hprin.1.mem_nhds hp)).mdifferentiableAt (by simp)
  have hhess_apply (u w : TangentSpace I p) :
      hessian I h p u w =
        mvfderiv I f p u * inner ℝ (N p) w +
          f p * inner ℝ (leviCivitaConnection I M N p u) w := by
    have hcov := (leviCivitaConnection I M).isCovariantDerivativeOnUniv
    have hfn_md : MDiffAt (T% (f • N)) p := hf_md.smul_section hN_md
    have hev_bundle : (T% (mgradient I h)) =ᶠ[𝓝 p] (T% (f • N)) :=
      hgrad_ev.mono fun x hx ↦ congrArg (TotalSpace.mk' E x) hx
    have hgm_md : MDiffAt (T% (mgradient I h)) p := hfn_md.congr_of_eventuallyEq hev_bundle
    rw [hessian_def, hcov.congr_of_eventuallyEq hgm_md hfn_md Filter.univ_mem hgrad_ev,
      hcov.leibniz hN_md hf_md, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      inner_add_left, real_inner_smul_left, real_inner_smul_left]
    ring
  let K := orbitTangentSubmodule I IG φ p
  let bT := stdOrthonormalBasis ℝ K
  let B := adaptedPrincipalBasis hprin hN hp
  rw [hessianSqNorm_eq_sum_of_orthonormalBasis I h p B, Fintype.sum_option]
  have hnone : ∑ o₂, (hessian I h p (B none) (B o₂)) ^ 2 = (derivAlong I N f p) ^ 2 := by
    rw [Fintype.sum_option, adaptedPrincipalBasis_none]
    have hnn : hessian I h p (N p) (N p) = derivAlong I N f p := by
      rw [hhess_apply, real_inner_self_eq_norm_sq, hN.2.1 p hp, one_pow,
        mul_one, leviCivitaConnection_principalUnitNormal_apply_self hprin hdist hp,
        inner_zero_left, mul_zero, add_zero, derivAlong_def]
    have hnj (j : Fin (Module.finrank ℝ K)) : hessian I h p (N p) (B (some j)) = 0 := by
      rw [hhess_apply, adaptedPrincipalBasis_some,
        Submodule.inner_left_of_mem_orthogonal (bT j).2 (hN.2.2 p hp),
        mul_zero, zero_add, leviCivitaConnection_principalUnitNormal_apply_self hprin hdist hp,
        inner_zero_left, mul_zero]
    rw [hnn]
    change (derivAlong I N f p) ^ 2 + ∑ j, (hessian I h p (N p) (B (some j))) ^ 2 =
      (derivAlong I N f p) ^ 2
    simp only [hnj, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
      add_zero]
  have hsome : ∑ i : Fin (Module.finrank ℝ K), ∑ o₂, (hessian I h p (B (some i)) (B o₂)) ^ 2 =
      (f p) ^ 2 * principalSecondFundamentalFormNormSq I N p := by
    rw [principalSecondFundamentalFormNormSq_eq_adapted_sum hprin hdist hp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_option, Finset.mul_sum]
    have hin : hessian I h p (B (some i)) (B none) = 0 := by
      rw [hessian_symm p hh_at, adaptedPrincipalBasis_none, hhess_apply,
        adaptedPrincipalBasis_some,
        Submodule.inner_left_of_mem_orthogonal (bT i).2 (hN.2.2 p hp),
        mul_zero, zero_add, leviCivitaConnection_principalUnitNormal_apply_self hprin hdist hp,
        inner_zero_left, mul_zero]
    rw [hin, zero_pow two_ne_zero, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hhess_apply, adaptedPrincipalBasis_some, adaptedPrincipalBasis_some,
      Submodule.inner_left_of_mem_orthogonal (bT j).2 (hN.2.2 p hp),
      mul_zero, zero_add, mul_pow]
  rw [hnone, hsome]

private lemma roughLaplacian_congr_of_eventuallyEq [T2Space M]
    {σ₁ σ₂ : Π x : M, TangentSpace I x} (hσ₁ : CMDiff ∞ (T% σ₁)) (hσ₂ : CMDiff ∞ (T% σ₂))
    {p : M} (hσ : σ₁ =ᶠ[𝓝 p] σ₂) :
    (leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M) σ₁ p =
      (leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M) σ₂ p := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I p)
  rw [roughLaplacian_eq_sum _ _ _ p b, roughLaplacian_eq_sum _ _ _ p b]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨Y, hY, hYv⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (b i)
  rw [← hYv, (leviCivitaConnection I M).secondCovariantDerivative_apply _ hσ₁ p hY (Y p),
    (leviCivitaConnection I M).secondCovariantDerivative_apply _ hσ₂ p hY (Y p)]
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOnUniv
  have h1_md : MDiffAt (T% σ₁) p := hσ₁.mdifferentiableAt (by simp)
  have h2_md : MDiffAt (T% σ₂) p := hσ₂.mdifferentiableAt (by simp)
  have h_inner_ev : (fun y ↦ leviCivitaConnection I M σ₁ y (Y y)) =ᶠ[𝓝 p]
      fun y ↦ leviCivitaConnection I M σ₂ y (Y y) := by
    filter_upwards [hσ.eventuallyEq_nhds] with y hy
    exact DFunLike.congr_fun
      (hcov.congr_of_eventuallyEq (hσ₁.mdifferentiableAt (by simp))
        (hσ₂.mdifferentiableAt (by simp)) Filter.univ_mem hy) (Y y)
  have hd1_md : MDiffAt (T% (fun y ↦ leviCivitaConnection I M σ₁ y (Y y))) p :=
    ((leviCivitaConnection I M).contMDiff_apply hY hσ₁).mdifferentiableAt (by simp)
  have hd2_md : MDiffAt (T% (fun y ↦ leviCivitaConnection I M σ₂ y (Y y))) p :=
    ((leviCivitaConnection I M).contMDiff_apply hY hσ₂).mdifferentiableAt (by simp)
  congr 1
  · exact DFunLike.congr_fun
      (hcov.congr_of_eventuallyEq hd1_md hd2_md Filter.univ_mem h_inner_ev) (Y p)
  · exact DFunLike.congr_fun
      (hcov.congr_of_eventuallyEq h1_md h2_md Filter.univ_mem hσ)
      (leviCivitaConnection I M Y p (Y p))

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma inner_mgradient_principalUnitNormal_invariantOn
    {M_star : Set M} {d : M → ℝ} {a b : ℝ}
    (hprin : IsCohomogeneityOnePrincipalSet I IG φ M_star)
    (hdist : IsSeparatingPrincipalDistance I IG φ M_star d a b)
    {h : M → ℝ} (hh_inv : ∀ g x, h (φ g x) = h x)
    (g : G) {x : M} (hx : x ∈ M_star)
    (hh_gx : MDifferentiableAt I 𝓘(ℝ) h (φ g x)) :
    inner ℝ (mgradient I h (φ g x)) (principalUnitNormal I d (φ g x)) =
      inner ℝ (mgradient I h x) (principalUnitNormal I d x) := by
  have hcomp : h ∘ φ g = h := funext (hh_inv g)
  have hgrad_g : mfderiv I I (φ g) x (mgradient I h x) = mgradient I h (φ g x) := by
    have hnat := (φ g).isLocalRiemannianIsometry.mfderiv_mgradient_comp hh_gx
    rwa [hcomp] at hnat
  rw [← hgrad_g, ← isInvariant_principalUnitNormal_on hprin hdist g hx,
    (φ g).isLocalRiemannianIsometry.inner_mfderiv]

/-- **Rough Laplacian of a $G$-invariant gradient field (`main.tex:480-482`)**:
on $M^*$, $\nabla^* \nabla (\mathrm{grad}\, h) = (-N(N(f)) + (n - 1) H N(f) + |B|^2 f) N$. -/
theorem roughLaplacian_mgradient_eq_of_invariant
    [T2Space M]
    {M_star : Set M} {d : M → ℝ} {a b : ℝ}
    (hprin : IsCohomogeneityOnePrincipalSet I IG φ M_star)
    (hdist : IsSeparatingPrincipalDistance I IG φ M_star d a b)
    (hn : 2 ≤ Module.finrank ℝ E)
    (hφ : ContMDiff (IG.prod I) I ∞ (fun q : G × M ↦ φ q.1 q.2))
    (hfree : IsIsotropyTangentiallyFixedPointFree I IG φ M_star)
    {h : M → ℝ} (hh : CMDiff ∞ h) (hh_inv : ∀ g x, h (φ g x) = h x)
    {p : M} (hp : p ∈ M_star) :
    let N := principalUnitNormal I d
    let f : M → ℝ := fun x ↦ inner ℝ (mgradient I h x) (N x)
    (leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M) (mgradient I h) p =
      (-derivAlong I N (derivAlong I N f) p +
        ((Module.finrank ℝ E : ℝ) - 1) * principalMeanCurvature I N p * derivAlong I N f p +
        principalSecondFundamentalFormNormSq I N p * f p) • N p := by
  intro N f
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (WithTop.coe_le_coe.mpr le_top)
  let _ : FiniteDimensional ℝ (TangentSpace I p) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) p
  let _ := FiniteDimensional.completeSpace ℝ (TangentSpace I p)
  let hN := isPrincipalUnitNormal_principalUnitNormal hprin hdist
  obtain ⟨ρ, -, hρ_supp⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) p).mem_iff.mp
    (hprin.1.mem_nhds hp)
  have hρ_cd : ContMDiff I 𝓘(ℝ) ∞ (ρ : M → ℝ) := ρ.contMDiff
  have hρ_one : (ρ : M → ℝ) =ᶠ[𝓝 p] 1 := ρ.eventuallyEq_one
  let N_loc : Π x : M, TangentSpace I x := (ρ : M → ℝ) • N
  have hN_loc_cd : CMDiff ∞ (T% N_loc) :=
    hρ_cd.contMDiffOn.smul_section_of_tsupport hprin.1 hρ_supp
      (contMDiffOn_principalUnitNormal hprin hdist)
  have hN_ev : N_loc =ᶠ[𝓝 p] N := hρ_one.mono fun x hx ↦ by
    change ρ x • N x = N x
    rw [hx]
    exact one_smul ℝ (N x)
  have hf_on : ContMDiffOn I 𝓘(ℝ) ∞ f M_star :=
    (contMDiffOn_derivAlong_unitNormal hprin hN (k := ⊤) (by simpa using hh.contMDiffOn)).congr
      fun x _ ↦ (derivAlong_eq_inner_mgradient I N h x).symm
  let f_loc : M → ℝ := fun x ↦ ρ x * f x
  have hf_loc_cd : CMDiff ∞ f_loc := by
    intro y
    by_cases hy : y ∈ tsupport (ρ : M → ℝ)
    · exact (hρ_cd.contMDiffOn.mul hf_on).contMDiffAt
        (hprin.1.mem_nhds (hρ_supp hy))
    · have hev0 : f_loc =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isClosed_tsupport (ρ : M → ℝ)).isOpen_compl.mem_nhds hy] with x hx
        simp [f_loc, image_eq_zero_of_notMem_tsupport hx]
      exact contMDiffAt_const.congr_of_eventuallyEq hev0
  have hf_ev : f_loc =ᶠ[𝓝 p] f := hρ_one.mono fun x hx ↦ by
    change ρ x * f x = f x
    rw [hx]
    exact one_mul (f x)
  have hh_md : ∀ x ∈ M_star, MDifferentiableAt I 𝓘(ℝ) h x := fun x _ ↦
    (hh x).mdifferentiableAt (by simp)
  have hf_eq : ∀ x ∈ M_star, f x = derivAlong I N h x := fun x _ ↦
    (derivAlong_eq_inner_mgradient I N h x).symm
  have hgrad_ev : mgradient I h =ᶠ[𝓝 p] f_loc • N_loc := by
    filter_upwards [hprin.1.mem_nhds hp, hf_ev, hN_ev] with x hx hfx hNx
    change mgradient I h x = f_loc x • N_loc x
    rw [hfx, hNx, hf_eq x hx]
    exact mgradient_eq_derivAlong_smul_principalUnitNormal hprin hN hφ hh_md hh_inv hx
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have hrl_congr := roughLaplacian_congr_of_eventuallyEq
    (contMDiff_mgradient hh) (hf_loc_cd.smul_section hN_loc_cd) hgrad_ev
  have hleib := (leviCivitaConnection I M).roughLaplacian_smul hf_loc_cd hN_loc_cd p
  let W := (leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M) N_loc p
  let B := adaptedPrincipalBasis hprin hN hp
  have hW_orth : W ∈ (orbitTangentSubmodule I IG φ p)ᗮ := by
    refine mem_orthogonal_of_isotropy_fixed I IG φ
      (isotropyTrivialOnNormalAt_of_finrank_orthogonal_eq_one I IG φ (hprin.2.2.2 p hp)
        (hN.2.2 p hp) (hN.2.1 p hp)
        (fun g' ↦ isInvariant_principalUnitNormal_on hprin hdist g' hp))
      (hfree p hp) fun g hg ↦ ?_
    let N_pull := mpullback I I (φ g) N_loc
    have hN_pull_cd : CMDiff ∞ (T% N_pull) :=
      (φ g).isLocalRiemannianIsometry.contMDiff_mpullback hN_loc_cd
    have hN_pull_ev : N_pull =ᶠ[𝓝 p] N_loc := by
      have hg_cont : ContinuousAt (φ g) p :=
        ((φ g).isLocalRiemannianIsometry.mdifferentiableAt p).continuousAt
      have hpre : ∀ᶠ x in 𝓝 p, N_loc (φ g x) = N (φ g x) := by
        have h1 : Filter.Tendsto (φ g) (𝓝 p) (𝓝 p) := by
          have h0 := hg_cont.tendsto
          rwa [hg] at h0
        exact h1.eventually hN_ev
      filter_upwards [hprin.1.mem_nhds hp, hN_ev, hpre] with x hx hNx hNgx
      apply (φ g).isLocalRiemannianIsometry.mfderiv_injective x
      rw [(φ g).isLocalRiemannianIsometry.mfderiv_apply_mpullback, hNx, hNgx,
        isInvariant_principalUnitNormal_on hprin hdist g hx]
    have hrl_pull := roughLaplacian_congr_of_eventuallyEq hN_pull_cd hN_loc_cd hN_pull_ev
    have hinv_cancel (y : M) : φ g⁻¹ (φ g y) = y := by
      rw [map_inv]
      exact (φ g).symm_apply_apply y
    have hpush : mfderiv I I (φ g) p
        ((leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M) N_pull p) =
        (leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M) N_loc ((φ g) p) := by
      have hleft : Function.LeftInverse
          (fun v ↦ tangentSpaceCast I (hinv_cancel p) (mfderiv I I (φ g⁻¹) ((φ g) p) v))
          (mfderiv I I (φ g) p) := by
        intro v
        dsimp only
        apply tangentSpaceCast_eq_of_heq
        have hcomp := mfderiv_comp_apply p
          ((φ g⁻¹).isLocalRiemannianIsometry.mdifferentiableAt ((φ g) p))
          ((φ g).isLocalRiemannianIsometry.mdifferentiableAt p) v
        rw [← hcomp]
        have hfn : (φ g⁻¹ : M → M) ∘ (φ g : M → M) = id := funext hinv_cancel
        rw [hfn, mfderiv_id, ContinuousLinearMap.id_apply]
        exact HEq.rfl
      let _ : FiniteDimensional ℝ (TangentSpace I ((φ g) p)) :=
        VectorBundle.finiteDimensional ℝ E (TangentSpace I) ((φ g) p)
      have hfin : Module.finrank ℝ (TangentSpace I p) =
          Module.finrank ℝ (TangentSpace I ((φ g) p)) := by rw [hg]
      have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp
        (show Function.Injective (mfderiv I I (φ g) p).toLinearMap from hleft.injective)
      have hright : Function.RightInverse
          (fun v ↦ tangentSpaceCast I (hinv_cancel p) (mfderiv I I (φ g⁻¹) ((φ g) p) v))
          (mfderiv I I (φ g) p) := by
        intro w
        obtain ⟨v, rfl⟩ := hsurj w
        exact congrArg (mfderiv I I (φ g) p) (hleft v)
      let L : TangentSpace I p ≃ₗᵢ[ℝ] TangentSpace I ((φ g) p) :=
        { toLinearEquiv :=
            { toFun := mfderiv I I (φ g) p
              invFun := fun v ↦ tangentSpaceCast I (hinv_cancel p)
                (mfderiv I I (φ g⁻¹) ((φ g) p) v)
              map_add' := map_add _
              map_smul' := map_smul _
              left_inv := hleft
              right_inv := hright }
          norm_map' := fun v ↦ by
            rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
              ← real_inner_self_eq_norm_sq]
            exact (φ g).isLocalRiemannianIsometry.inner_mfderiv p v v }
      let B' : OrthonormalBasis
          (Option (Fin (Module.finrank ℝ (orbitTangentSubmodule I IG φ p)))) ℝ
          (TangentSpace I ((φ g) p)) := B.map L
      rw [roughLaplacian_eq_sum _ _ N_pull p B,
        roughLaplacian_eq_sum _ _ N_loc ((φ g) p) B', map_neg, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      obtain ⟨Y, hY, hYa⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (B a)
      let Yg : Π y : M, TangentSpace I y := fun y ↦ mfderiv I I (φ g) ((φ g⁻¹) y) (Y ((φ g⁻¹) y))
      have hYg_cd : CMDiff ∞ (T% Yg) := by
        have hcomp := ((φ g).isLocalRiemannianIsometry.contMDiff.contMDiff_tangentMap le_rfl).comp
          (hY.comp (φ g⁻¹).isLocalRiemannianIsometry.contMDiff)
        refine hcomp.congr fun y ↦ ?_
        have hpt : φ g (φ g⁻¹ y) = y := by
          rw [map_inv]
          exact (φ g).apply_symm_apply y
        simp only [Function.comp_apply, tangentMap, Yg]; ext
        · exact hpt.symm
        · exact heq_of_eq rfl
      have hmpY : mpullback I I (φ g) Yg = Y := by
        funext y
        apply (φ g).isLocalRiemannianIsometry.mfderiv_injective y
        rw [(φ g).isLocalRiemannianIsometry.mfderiv_apply_mpullback]
        dsimp only [Yg]
        have hpt := hinv_cancel y; generalize hq : φ g⁻¹ (φ g y) = q at hpt ⊢; subst hpt; rfl
      have hYgp : Yg ((φ g) p) = mfderiv I I (φ g) p (B a) := by
        dsimp only [Yg]
        have hpt := hinv_cancel p
        generalize hq : φ g⁻¹ (φ g p) = q at hpt ⊢
        subst hpt
        rw [hYa]
      have h2_cov := (leviCivitaConnection I M).secondCovariantDerivative_apply
        (leviCivitaConnection I M) hN_pull_cd p hY (B a)
      rw [hYa] at h2_cov
      have h1_cov := (leviCivitaConnection I M).secondCovariantDerivative_apply
        (leviCivitaConnection I M) hN_loc_cd ((φ g) p) hYg_cd (mfderiv I I (φ g) p (B a))
      rw [hYgp] at h1_cov
      have hmp_eq : mpullback I I (φ g) (fun y ↦ leviCivitaConnection I M N_loc y (Yg y)) =
          fun y ↦ leviCivitaConnection I M N_pull y (Y y) := by
        funext y
        apply (φ g).isLocalRiemannianIsometry.mfderiv_injective y
        rw [(φ g).isLocalRiemannianIsometry.mfderiv_apply_mpullback]
        have hpt := hinv_cancel y
        have hYgy : Yg (φ g y) = mfderiv I I (φ g) y (Y y) := by
          dsimp only [Yg]; generalize hq : φ g⁻¹ (φ g y) = q at hpt ⊢; subst hpt; rfl
        rw [hYgy, ← (φ g).isLocalRiemannianIsometry.mfderiv_leviCivitaConnection_mpullback
          (hN_loc_cd.mdifferentiableAt (by simp)) (Y y)]
      have hB'a : B' a = mfderiv I I (φ g) p (B a) := B.map_apply L a
      rw [h2_cov, hB'a, h1_cov, map_sub, ← hmp_eq,
        (φ g).isLocalRiemannianIsometry.mfderiv_leviCivitaConnection_mpullback
          (((leviCivitaConnection I M).contMDiff_apply hYg_cd hN_loc_cd).mdifferentiableAt
            (by simp)) (B a)]
      congr 1
      have hN_eq : N_pull = mpullback I I (φ g) N_loc := rfl
      have hY_eq : Y = mpullback I I (φ g) Yg := hmpY.symm
      rw [hN_eq,
        (φ g).isLocalRiemannianIsometry.mfderiv_leviCivitaConnection_mpullback
          (hN_loc_cd.mdifferentiableAt (by simp))]
      congr 1
      rw [hY_eq,
        (φ g).isLocalRiemannianIsometry.mfderiv_leviCivitaConnection_mpullback
          (hYg_cd.mdifferentiableAt (by simp)) (B a)]
    rw [hrl_pull] at hpush
    rw [hpush]
    generalize hq : φ g p = q at hg ⊢
    subst hg
    rfl
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOnUniv
  have hN_loc_at : leviCivitaConnection I M N_loc p = leviCivitaConnection I M N p :=
    hcov.congr_of_eventuallyEq (hN_loc_cd.mdifferentiableAt (by simp))
      (((contMDiffOn_principalUnitNormal hprin hdist).contMDiffAt
        (hprin.1.mem_nhds hp)).mdifferentiableAt (by simp))
      Filter.univ_mem hN_ev
  have hW_inner : inner ℝ W (N p) = principalSecondFundamentalFormNormSq I N p := by
    dsimp only [W]
    rw [roughLaplacian_eq_sum _ _ N_loc p B, inner_neg_left,
      principalSecondFundamentalFormNormSq_def]
    have htsq : ∑ i, ∑ j, (inner ℝ (leviCivitaConnection I M N p
        (stdOrthonormalBasis ℝ (TangentSpace I p) i))
        (stdOrthonormalBasis ℝ (TangentSpace I p) j)) ^ 2 =
        ∑ a, ‖leviCivitaConnection I M N p (B a)‖ ^ 2 := by
      have h1 := (tensorSqNorm_eq_sum_of_orthonormalBasis I
        (fun y ↦ (leviCivitaConnection I M N y).toLinearMap) p
        (stdOrthonormalBasis ℝ (TangentSpace I p))).symm.trans
        (tensorSqNorm_eq_sum_of_orthonormalBasis I
          (fun y ↦ (leviCivitaConnection I M N y).toLinearMap) p B)
      calc ∑ i, ∑ j, (inner ℝ (leviCivitaConnection I M N p
            (stdOrthonormalBasis ℝ (TangentSpace I p) i))
            (stdOrthonormalBasis ℝ (TangentSpace I p) j)) ^ 2
          = ∑ i, ∑ j, (inner ℝ ((leviCivitaConnection I M N p).toLinearMap
              (stdOrthonormalBasis ℝ (TangentSpace I p) i))
              (stdOrthonormalBasis ℝ (TangentSpace I p) j)) ^ 2 := rfl
        _ = ∑ a, ∑ c, (inner ℝ ((leviCivitaConnection I M N p).toLinearMap (B a)) (B c)) ^ 2 := h1
        _ = ∑ a, ∑ c, (inner ℝ (leviCivitaConnection I M N p (B a)) (B c)) ^ 2 := rfl
        _ = ∑ a, ‖leviCivitaConnection I M N p (B a)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          calc ∑ c, inner ℝ (leviCivitaConnection I M N p (B a)) (B c) ^ 2
              = ∑ c, inner ℝ (leviCivitaConnection I M N p (B a))
                  (inner ℝ (B c) (leviCivitaConnection I M N p (B a)) • B c) :=
                Finset.sum_congr rfl fun c _ ↦ by
                  rw [real_inner_smul_right, real_inner_comm (B c), sq]
            _ = inner ℝ (leviCivitaConnection I M N p (B a))
                  (∑ c, inner ℝ (B c) (leviCivitaConnection I M N p (B a)) • B c) :=
                (inner_sum _ _ _).symm
            _ = ‖leviCivitaConnection I M N p (B a)‖ ^ 2 := by
                rw [B.sum_repr', real_inner_self_eq_norm_sq]
    rw [htsq, sum_inner, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    obtain ⟨Y, hY, hYa⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (B a)
    have h2_cov := (leviCivitaConnection I M).secondCovariantDerivative_apply
      (leviCivitaConnection I M) hN_loc_cd p hY (B a)
    rw [hYa] at h2_cov
    rw [h2_cov, inner_sub_left]
    have h2_zero : inner ℝ (leviCivitaConnection I M N_loc p (leviCivitaConnection I M Y p (B a)))
        (N p) = 0 := by
      rw [hN_loc_at]; exact inner_leviCivitaConnection_unitNormal_self_eq_zero hprin hN hp _
    have h1_eq : inner ℝ (leviCivitaConnection I M
        (fun y ↦ leviCivitaConnection I M N_loc y (Y y)) p (B a)) (N p) =
        -‖leviCivitaConnection I M N p (B a)‖ ^ 2 := by
      have horth_ev : (fun y ↦ inner ℝ (leviCivitaConnection I M N_loc y (Y y)) (N_loc y)) =ᶠ[𝓝 p]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [hprin.1.mem_nhds hp, hN_ev.eventuallyEq_nhds] with y hy hNy
        have hcov_y := hcov.congr_of_eventuallyEq (hN_loc_cd.mdifferentiableAt (by simp))
          (((contMDiffOn_principalUnitNormal hprin hdist).contMDiffAt
            (hprin.1.mem_nhds hy)).mdifferentiableAt (by simp)) Filter.univ_mem hNy
        rw [DFunLike.congr_fun hcov_y (Y y), hNy.self_of_nhds,
          inner_leviCivitaConnection_unitNormal_self_eq_zero hprin hN hy]
      have hmet := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq (x := p)
        (FiberBundle.extend E (B a))
        (((leviCivitaConnection I M).contMDiff_apply hY hN_loc_cd).mdifferentiableAt (by simp))
        (hN_loc_cd.mdifferentiableAt (by simp))
      have hext : FiberBundle.extend E (B a) p = B a :=
        FiberBundle.extend_apply_self E (B a)
      rw [horth_ev.mvfderiv_eq, mvfderiv_const, zero_apply] at hmet
      dsimp only at hmet
      rw [hext, hN_ev.self_of_nhds, hN_loc_at, hYa, real_inner_self_eq_norm_sq] at hmet
      linarith
    rw [h1_eq, h2_zero, sub_zero, neg_neg]
  have hW_eq : W = principalSecondFundamentalFormNormSq I N p • N p := by
    rw [eq_inner_smul_principalUnitNormal hprin hN hp hW_orth, hW_inner]
  have hf_inv_on : ∀ (g : G) {x : M}, x ∈ M_star → f (φ g x) = f x := fun g x hx ↦
    inner_mgradient_principalUnitNormal_invariantOn hprin hdist hh_inv g hx
      ((hh (φ g x)).mdifferentiableAt (by simp))
  have hf_on2 : ContMDiffOn I 𝓘(ℝ) 2 f M_star :=
    hf_on.of_le (WithTop.coe_le_coe.mpr le_top)
  have hf_grad_ev : mgradient I f_loc =ᶠ[𝓝 p] derivAlong I N f • N := by
    filter_upwards [hprin.1.mem_nhds hp, hf_ev.eventuallyEq_nhds] with x hx hfx
    have hgrad_x : mgradient I f_loc x = mgradient I f x := by
      rw [mgradient_def, mgradient_def, hfx.mvfderiv_eq]
    rw [hgrad_x]
    have hfx_md : MDifferentiableAt I 𝓘(ℝ) f x :=
      (hf_on.contMDiffAt (hprin.1.mem_nhds hx)).mdifferentiableAt (by simp)
    have horth_f := mgradient_mem_orthogonal_of_invariantOn hprin hφ hx hfx_md
      (fun g y hy ↦ hf_inv_on g hy)
    change mgradient I f x = derivAlong I N f x • N x
    rw [eq_inner_smul_principalUnitNormal hprin hN hx horth_f, derivAlong_eq_inner_mgradient]
  have hcov_grad : leviCivitaConnection I M N_loc p (mgradient I f_loc p) = 0 := by
    rw [hN_loc_at, hf_grad_ev.self_of_nhds]
    change leviCivitaConnection I M N p (derivAlong I N f p • N p) = 0
    rw [map_smul, leviCivitaConnection_principalUnitNormal_apply_self hprin hdist hp, smul_zero]
  have hlap_f : laplaceBeltrami I f_loc p =
      derivAlong I N (derivAlong I N f) p -
        ((Module.finrank ℝ E : ℝ) - 1) * principalMeanCurvature I N p * derivAlong I N f p := by
    have hlap_congr : laplaceBeltrami I f_loc p = laplaceBeltrami I f p := by
      rw [laplaceBeltrami_def, laplaceBeltrami_def, divergence_def, divergence_def]
      have hg_ev : mgradient I f_loc =ᶠ[𝓝 p] mgradient I f :=
        hf_ev.eventuallyEq_nhds.mono fun x hx ↦ by
          rw [mgradient_def, mgradient_def, hx.mvfderiv_eq]
      have hev_b : (fun x ↦ TotalSpace.mk' E x (mgradient I f_loc x)) =ᶠ[𝓝 p]
          fun x ↦ TotalSpace.mk' E x (mgradient I f x) :=
        hg_ev.mono fun x hx ↦ congrArg (TotalSpace.mk' E x) hx
      let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by norm_num)
      have hfp2 : ContMDiffAt I 𝓘(ℝ) (1 + 1) f p := by
        simpa only [one_add_one_eq_two] using hf_on2.contMDiffAt (hprin.1.mem_nhds hp)
      have hgf_md : MDiffAt (fun x ↦ TotalSpace.mk' E x (mgradient I f x)) p :=
        (contMDiffAt_mgradient (n := 1) hfp2).mdifferentiableAt one_ne_zero
      have hgfl_md : MDiffAt (fun x ↦ TotalSpace.mk' E x (mgradient I f_loc x)) p :=
        hgf_md.congr_of_eventuallyEq hev_b
      rw [hcov.congr_of_eventuallyEq hgfl_md hgf_md Filter.univ_mem hg_ev]
    rw [hlap_congr]
    exact laplaceBeltrami_eq_of_invariantOn hprin hN hn hφ hf_on2
      (fun g x hx ↦ hf_inv_on g hx) hp
  rw [hrl_congr, hleib]
  change f_loc p • W - (2 : ℝ) • leviCivitaConnection I M N_loc p (mgradient I f_loc p) -
      laplaceBeltrami I f_loc p • N_loc p = _
  rw [hf_ev.self_of_nhds, hN_ev.self_of_nhds, hW_eq, hcov_grad, hlap_f, smul_zero, sub_zero,
    smul_smul, ← sub_smul]
  congr 1; ring

/-- **Rough Laplacian of $f N$ (`main.tex:480-482`)**:
when $f N$ is globally smooth on $M$,
$\nabla^* \nabla (f N) = (-N(N(f)) + (n - 1) H N(f) + |B|^2 f) N$ on $M^*$. -/
theorem roughLaplacian_smul_normal_eq
    [T2Space M]
    {M_star : Set M} {d : M → ℝ} {a b : ℝ}
    (hprin : IsCohomogeneityOnePrincipalSet I IG φ M_star)
    (hdist : IsSeparatingPrincipalDistance I IG φ M_star d a b)
    (hn : 2 ≤ Module.finrank ℝ E)
    (hφ : ContMDiff (IG.prod I) I ∞ (fun q : G × M ↦ φ q.1 q.2))
    (hfree : IsIsotropyTangentiallyFixedPointFree I IG φ M_star)
    {h : M → ℝ} (hh : CMDiff ∞ h) (hh_inv : ∀ g x, h (φ g x) = h x)
    (hfn_smooth : CMDiff ∞ (T% (fun x ↦
      inner ℝ (mgradient I h x) (principalUnitNormal I d x) • principalUnitNormal I d x)))
    {p : M} (hp : p ∈ M_star) :
    let N := principalUnitNormal I d
    let f : M → ℝ := fun x ↦ inner ℝ (mgradient I h x) (N x)
    (leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M)
        (fun x ↦ f x • N x) p =
      (-derivAlong I N (derivAlong I N f) p +
        ((Module.finrank ℝ E : ℝ) - 1) * principalMeanCurvature I N p * derivAlong I N f p +
        principalSecondFundamentalFormNormSq I N p * f p) • N p := by
  intro N f
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by
    convert (inferInstance : IsManifold I ∞ M); simp
  let hN := isPrincipalUnitNormal_principalUnitNormal hprin hdist
  have hh_md : ∀ x ∈ M_star, MDifferentiableAt I 𝓘(ℝ) h x := fun x _ ↦
    (hh x).mdifferentiableAt (by simp)
  have hf_eq : ∀ x ∈ M_star, f x = derivAlong I N h x := fun x _ ↦
    (derivAlong_eq_inner_mgradient I N h x).symm
  have hev : (fun x ↦ f x • N x) =ᶠ[𝓝 p] mgradient I h := by
    filter_upwards [hprin.1.mem_nhds hp] with x hx
    rw [hf_eq x hx]
    exact (mgradient_eq_derivAlong_smul_principalUnitNormal hprin hN hφ hh_md hh_inv hx).symm
  rw [roughLaplacian_congr_of_eventuallyEq hfn_smooth (contMDiff_mgradient hh) hev]
  exact roughLaplacian_mgradient_eq_of_invariant hprin hdist hn hφ hfree hh hh_inv hp

/-- **Laplacian of $N(f)$ (`main.tex:504-509`)**:
since $N(f)$ is $G$-invariant on $M^*$,
$\Delta(N(f)) = N(N(N(f))) - (n - 1) H N(N(f))$ on $M^*$. -/
theorem laplaceBeltrami_derivAlong_normal_eq
    {M_star : Set M} {d : M → ℝ} {a b : ℝ}
    (hprin : IsCohomogeneityOnePrincipalSet I IG φ M_star)
    (hdist : IsSeparatingPrincipalDistance I IG φ M_star d a b)
    (hn : 2 ≤ Module.finrank ℝ E)
    (hφ : ContMDiff (IG.prod I) I ∞ (fun q : G × M ↦ φ q.1 q.2))
    {h : M → ℝ} (hh : CMDiff ∞ h) (hh_inv : ∀ g x, h (φ g x) = h x)
    {p : M} (hp : p ∈ M_star) :
    let N := principalUnitNormal I d
    let f : M → ℝ := fun x ↦ inner ℝ (mgradient I h x) (N x)
    laplaceBeltrami I (derivAlong I N f) p =
      derivAlong I N (derivAlong I N (derivAlong I N f)) p -
        ((Module.finrank ℝ E : ℝ) - 1) * principalMeanCurvature I N p *
          derivAlong I N (derivAlong I N f) p := by
  intro N f
  let hN := isPrincipalUnitNormal_principalUnitNormal hprin hdist
  have hf_on : ContMDiffOn I 𝓘(ℝ) 3 f M_star :=
    (contMDiffOn_derivAlong_unitNormal hprin hN (k := 3) (hh.contMDiffOn.of_le (by simp))).congr
      fun x _ ↦ (derivAlong_eq_inner_mgradient I N h x).symm
  have hNf_on : ContMDiffOn I 𝓘(ℝ) 2 (derivAlong I N f) M_star :=
    contMDiffOn_derivAlong_unitNormal hprin hN (k := 2) hf_on
  have hf_inv_on : ∀ (g : G) {x : M}, x ∈ M_star → f (φ g x) = f x := fun g x hx ↦
    inner_mgradient_principalUnitNormal_invariantOn hprin hdist hh_inv g hx
      ((hh (φ g x)).mdifferentiableAt (by simp))
  have hNf_inv_on : ∀ (g : G) (x : M), x ∈ M_star →
      derivAlong I N f (φ g x) = derivAlong I N f x := by
    intro g x hx
    have hgx : φ g x ∈ M_star := hprin.2.2.1 g x hx
    dsimp only [N]
    rw [derivAlong_def, derivAlong_def, ← isInvariant_principalUnitNormal_on hprin hdist g hx]
    have hev_g : (f ∘ φ g) =ᶠ[𝓝 x] f := by
      filter_upwards [hprin.1.mem_nhds hx] with y hy
      exact hf_inv_on g hy
    have hchain := mfderiv_comp_apply x
      ((hf_on.contMDiffAt (hprin.1.mem_nhds hgx)).mdifferentiableAt
        (by norm_num : (3 : ℕ∞ω) ≠ 0))
      ((φ g).isLocalRiemannianIsometry.mdifferentiableAt x) (principalUnitNormal I d x)
    change mvfderiv I (f ∘ φ g) x (principalUnitNormal I d x) =
      mvfderiv I f (φ g x) (mfderiv I I (φ g) x (principalUnitNormal I d x)) at hchain
    rw [← hchain, hev_g.mvfderiv_eq]
  exact laplaceBeltrami_eq_of_invariantOn hprin hN hn hφ hNf_on hNf_inv_on hp

end NormalFrameIdentities

end Papers.arxiv_2504_18975
end
