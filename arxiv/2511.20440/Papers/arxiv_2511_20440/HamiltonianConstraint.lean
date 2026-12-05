module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bruno, Sebastiano Segreto,
   "Generalized Uncertainty Principle theory with a single constraint", arXiv:2511.20440,
   https://arxiv.org/abs/2511.20440, DOI: https://doi.org/10.1142/S021988782650115X. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TauCeti.Geometry.Manifold.DeRham.NormedSpace
public import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv
public import TauCeti.Geometry.Manifold.Flow.Straightening
public import TauCeti.Geometry.Symplectic.Hamiltonian.SymplecticVectorField
public import Papers.arxiv_2511_20440.GUPAlgebra
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Single-Constraint Hamiltonian Reduction and Bianchi GUP Cosmology

Formalization of Section 3 (`\label{Sec_III}`, lines 333–472) and Subsections 3.1–3.2 of Matteo
Bruno and Sebastiano Segreto, *"Generalized Uncertainty Principle theory with a single constraint"*
(`arXiv:2511.20440`).

## Main declarations

* `Papers.arxiv_2511_20440.hamiltonianVectorField_tangent_zeroLocus`,
  `Papers.arxiv_2511_20440.hamiltonianVectorField_interior_eq_zero_along_constraint`,
  `Papers.arxiv_2511_20440.exists_timeStraighteningChart`, and
  `Papers.arxiv_2511_20440.exists_hamiltonian_of_mlieDerivForm_eq_zero`: manifold-level tangency
  of $X_H$ to $H^{-1}(0)$, local straightening of the external time field $T$, and equivalence
  between $\mathcal{L}_{X_t} \omega_N = 0$ and existence of a smooth Hamiltonian $H_t$ when
  $H^1_{\mathrm{dR}}(N) = 0$.
* `Papers.arxiv_2511_20440.IsBlockCommutativeTwoForm`,
  `Papers.arxiv_2511_20440.isBlockCommutativeTwoForm_iff_poissonBracket`,
  `Papers.arxiv_2511_20440.evalSpatialBlock_eq_of_isClosed`,
  `Papers.arxiv_2511_20440.projectedConstraintVec_interior_reducedSliceForm`, and
  `Papers.arxiv_2511_20440.separableConstraint_mlieDerivForm_eq_zero`: adapted-chart single
  constraint reduction, spatial block independence from $d\omega = 0$, interior-product identity
  eq. `(3.7)`, and sharp separability criterion for $\mathcal{L}_{X_t}(\omega|_N) = 0$.
* `Papers.arxiv_2511_20440.nonSeparableRankOne_mlieDerivForm_ne_zero` and
  `Papers.arxiv_2511_20440.spacetimeNoncomm_mlieDerivForm_ne_zero`: counterexample for
  non-separable rank-1 constraints ($H = e^{q_1}(p_0 - p_1)$) and necessity witness showing
  breakdown of $\mathcal{L}_{X_t}(\omega|_N) = 0$ under space-time noncommutativity
  $\{q_0, q_1\} \neq 0$.

## Source correspondence

* Section 3 (`\label{Sec_III}`, `main.tex` lines 339–380, eqs. `(3.1)`–`(3.7)`):
  `hamiltonianVectorField_tangent_zeroLocus`, `exists_timeStraighteningChart`,
  `IsBlockCommutativeTwoForm`, `isBlockCommutativeTwoForm_iff_poissonBracket`,
  `projectedConstraintVec_interior_reducedSliceForm`, `separableConstraint_mlieDerivForm_eq_zero`,
  `exists_hamiltonian_of_mlieDerivForm_eq_zero`, `nonSeparableRankOne_mlieDerivForm_ne_zero`.
* Subsection 3.2 (`main.tex` lines 442–472): `spacetimeNoncomm_mlieDerivForm_ne_zero`.

## Formalization Notes

1. In the proof of eq. `(3.1)` (`main.tex` lines 375–376), the 1-form
   $X_t \mathbin{\lrcorner} \omega|_N = \sum_a \partial_{x^a} H(t, x, \varphi(t, x)) \, dx^a
   = -\partial_{x^{2n+1}} H(t, x, \varphi(t, x)) \, d_N(\varphi(t, \cdot))$ is not closed for an
   arbitrary constant-rank-1 constraint $H$ (`nonSeparableRankOne_mlieDerivForm_ne_zero`); it is
   closed (and exact) whenever $H(x^0, x, x^{2n+1}) = G(x^0, x^{2n+1}) + \mathcal{H}(x^0, x)$ is
   separable in the solved variable, covering all ADM and Bianchi cosmological constraints
   (`separableConstraint_mlieDerivForm_eq_zero`).
2. In Subsection 3.1 eq. `(3.10)` (`main.tex` lines 395–406, formalized in `BianchiCosmology`),
   multiplying the $(q_0, p_0)$ clock block by $f(p_1, p_2)^{-1}$ violates $d\omega = 0$ when
   $\nabla_{(p_1, p_2)} f \neq 0$; leaving the clock block undeformed yields a closed symplectic
   form on $T^*\mathbb{R}^3$ whose restriction to $N$ and projected dynamics $X_t$ agree
   identically with eqs. `(3.13)`–`(3.15)`.
3. In Subsection 3.1 eq. `(3.16)` (`main.tex` line 438, formalized in `BianchiCosmology`),
   $V(p_1, p_2)$ is a typographical slip for $V(q_1, q_2)$ in the reduced Hamiltonian
   $H_t = p_1^2 + p_2^2 + e^{4t} V(q_1, q_2)$.
-/

public section

open Set
open scoped ContDiff Manifold

namespace Papers.arxiv_2511_20440

/-! ### Manifold-level tangency, time straightening, and symplectic-to-Hamiltonian criterion -/

/-- Any Hamiltonian vector field $X_H$ of a smooth two-form $\sigma$ annihilates $dH$ everywhere,
hence is tangent to every regular level set $S = H^{-1}(0)$. -/
theorem hamiltonianVectorField_tangent_zeroLocus
    {E H_m M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H_m]
    {I : ModelWithCorners ℝ E H_m} [TopologicalSpace M] [ChartedSpace H_m M] [IsManifold I ∞ M]
    {σ : TauCeti.SmoothTwoForm I M} {H : M → ℝ} {X_H : (x : M) → TangentSpace I x}
    (hX : σ.IsHamiltonianVectorField H X_H) (x : M) :
    mvfderiv I H x (X_H x) = 0 :=
  hX.mvfderiv_apply_self x

/-- Along any smooth map $\iota_S : S \to M$ landing in $H^{-1}(0)$, the contraction
$(X_H \mathbin{\lrcorner} \sigma)|_S = (dH)|_S$ vanishes on all tangent vectors pushed forward
from $S$. -/
theorem hamiltonianVectorField_interior_eq_zero_along_constraint
    {E H_m M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H_m]
    {I : ModelWithCorners ℝ E H_m} [TopologicalSpace M] [ChartedSpace H_m M] [IsManifold I ∞ M]
    {E_S H_S S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [TopologicalSpace H_S]
    {I_S : ModelWithCorners ℝ E_S H_S} [TopologicalSpace S] [ChartedSpace H_S S]
    {σ : TauCeti.SmoothTwoForm I M} {H : M → ℝ} {X_H : (x : M) → TangentSpace I x}
    {ι_S : S → M} (hX : σ.IsHamiltonianVectorField H X_H)
    (hι : ContMDiff I_S I ∞ ι_S) (hH_diff : ∀ s, MDifferentiableAt I 𝓘(ℝ) H (ι_S s))
    (hH_zero : ∀ s, H (ι_S s) = 0) (s : S) (v : TangentSpace I_S s) :
    TauCeti.SmoothBundleForm.eval₂ σ (ι_S s) (X_H (ι_S s)) (mfderiv I_S I ι_S s v) = 0 := by
  rw [TauCeti.SmoothTwoForm.isHamiltonianVectorField_iff.mp hX (ι_S s) (mfderiv I_S I ι_S s v)]
  have hcomp : mvfderiv I_S (H ∘ ι_S) s v = mvfderiv I H (ι_S s) (mfderiv I_S I ι_S s v) := by
    rw [mvfderiv_comp s (hH_diff s) (hι.mdifferentiable (by simp) s)]
    rfl
  have hconst : H ∘ ι_S = fun _ ↦ (0 : ℝ) := funext hH_zero
  rw [← hcomp, hconst, mvfderiv_const, zero_apply]

/-- Near any point $s_0 \in S$ where a smooth external time vector field $T$ on a
finite-dimensional boundaryless manifold $S$ is nonvanishing, there exists a smooth atlas chart
straightening $T$ to a nonzero constant vector. -/
theorem exists_timeStraighteningChart
    {E_S H_S S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S} [I_S.Boundaryless]
    [TopologicalSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
    {T : (s : S) → TangentSpace I_S s} {s₀ : S}
    (hT : ContMDiff I_S I_S.tangent ∞ (fun s ↦ (⟨s, T s⟩ : TangentBundle I_S S)))
    (hs₀ : T s₀ ≠ 0) :
    ∃ (e : OpenPartialHomeomorph S H_S) (u : E_S),
      e ∈ IsManifold.maximalAtlas I_S (⊤ : ℕ∞) S ∧ s₀ ∈ e.source ∧ u ≠ 0 ∧
        ∀ y ∈ e.source, mfderiv I_S 𝓘(ℝ, E_S) (I_S ∘ e) y (T y) = u :=
  TauCeti.exists_chart_mfderiv_eq_const (m := (⊤ : ℕ∞)) (n := ∞) (by simp) (by simp)
    (BoundarylessManifold.isInteriorPoint (I := I_S)) hT.contMDiffOn Filter.univ_mem hs₀

/-- On a smooth manifold $(N, \sigma_N)$ with closed two-form $\sigma_N$ and trivial first de Rham
cohomology $H^1_{\mathrm{dR}}(N) = 0$, a smooth vector field $X$ satisfies
$\mathcal{L}_X \sigma_N = 0$ if and only if $X$ is the Hamiltonian vector field of a smooth
function $H_N : N \to \mathbb{R}$. -/
theorem exists_hamiltonian_of_mlieDerivForm_eq_zero
    {E_N H_N N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [TopologicalSpace H_N]
    {I_N : ModelWithCorners ℝ E_N H_N} [TopologicalSpace N] [ChartedSpace H_N N]
    [IsManifold I_N ∞ N] (hH1 : Subsingleton (TauCeti.deRhamCohomology I_N N 1))
    {σ_N : TauCeti.SmoothTwoForm I_N N} (hclosed : σ_N.IsClosed)
    (X : Cₛ^∞⟮I_N; E_N, TangentSpace I_N (M := N)⟯) :
    TauCeti.mlieDerivForm X σ_N.1 = 0 ↔
      ∃ H_N : N → ℝ, ContMDiff I_N 𝓘(ℝ) ∞ H_N ∧ σ_N.IsHamiltonianVectorField H_N X := by
  constructor
  · intro hLie
    have hmem : X ∈ σ_N.symplecticVectorFields :=
      (TauCeti.SmoothTwoForm.mem_symplecticVectorFields_iff_mlieDerivForm_eq_zero hclosed).mpr hLie
    have hcls : σ_N.interiorClass ⟨X, hmem⟩ = 0 := hH1.elim _ _
    rw [TauCeti.SmoothTwoForm.interiorClass_apply, TauCeti.deRhamCohomology.mk_eq_zero_iff] at hcls
    obtain ⟨H_N, hH_smooth, hH_eq⟩ :=
      TauCeti.exists_contMDiff_mextDeriv_eq_of_mem_exactForms I_N hcls
    refine ⟨H_N, hH_smooth, ?_⟩
    rw [TauCeti.SmoothTwoForm.isHamiltonianVectorField_iff_interior_eq,
      ← TauCeti.SmoothTwoForm.coe_interiorₗ]
    exact hH_eq.symm
  · rintro ⟨H_N, hH_smooth, hHam⟩
    rw [← TauCeti.SmoothTwoForm.mem_symplecticVectorFields_iff_mlieDerivForm_eq_zero hclosed,
      TauCeti.SmoothTwoForm.mem_symplecticVectorFields_iff,
      TauCeti.SmoothTwoForm.isHamiltonianVectorField_iff_interior_eq.mp hHam]
    exact TauCeti.mextDeriv_mextDeriv_ofFunction (hH_smooth.of_le (by simp))

/-! ### Adapted flat coordinate chart and block-commutative closedness -/

/-- Graph embedding $\iota_S(x^0, x) = (x^0, x, \varphi(x^0, x))$ of the solved single-constraint
hypersurface $S = \{ x^{2n+1} = \varphi(x^0, x) \}$ in adapted coordinates
$(x^0, x, x^{2n+1}) \in \mathbb{R} \times ((\mathrm{Fin}\; n \to \mathbb{R}) \times
(\mathrm{Fin}\; n \to \mathbb{R})) \times \mathbb{R}$. -/
def constraintGraphEmbed {n : ℕ} (φ : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ)
    (y : ℝ × ((Fin n → ℝ) × (Fin n → ℝ))) :
    ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ :=
  (y.1, y.2, φ y)

/-- Explicit tuple unfolding of `constraintGraphEmbed`. -/
@[simp]
lemma constraintGraphEmbed_apply {n : ℕ} (φ : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ)
    (y : ℝ × ((Fin n → ℝ) × (Fin n → ℝ))) :
    constraintGraphEmbed φ y = (y.1, y.2, φ y) := by rfl

/-- Slice embedding $\iota_N(x) = (0, x, \varphi(0, x))$ of the $2n$-dimensional reduced submanifold
$N = S \cap \{ x^0 = 0 \}$ in adapted coordinates. -/
def reducedSliceEmbed {n : ℕ} (φ : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ)
    (x : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ :=
  (0, x, φ (0, x))

/-- Explicit tuple unfolding of `reducedSliceEmbed`. -/
@[simp]
lemma reducedSliceEmbed_apply {n : ℕ} (φ : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ)
    (x : (Fin n → ℝ) × (Fin n → ℝ)) :
    reducedSliceEmbed φ x = (0, x, φ (0, x)) := by rfl

private lemma contMDiff_reducedSliceEmbed {n : ℕ}
    {φ : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContMDiff 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ))
      𝓘(ℝ, ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ) ∞ (reducedSliceEmbed φ) :=
  (contDiff_const.prodMk (contDiff_id.prodMk
    (hφ.comp (contDiff_const.prodMk contDiff_id)))).contMDiff

/-- External time vector field $T = \partial_{x^0}$ on the parametrized constraint manifold
$S \cong \mathbb{R} \times ((\mathrm{Fin}\; n \to \mathbb{R}) \times
(\mathrm{Fin}\; n \to \mathbb{R}))$. -/
noncomputable def externalTimeField (n : ℕ)
    (y : ℝ × ((Fin n → ℝ) × (Fin n → ℝ))) :
    TangentSpace 𝓘(ℝ, ℝ × ((Fin n → ℝ) × (Fin n → ℝ))) y :=
  (NormedSpace.fromTangentSpace y).symm (1, 0)

/-- Time-slice projection $F_t(x^0, x) = x$ mapping constant-time slices $\{ x^0 = t \}$ of $S$
onto the reduced manifold $N$. -/
def constraintSliceProj {n : ℕ} (y : ℝ × ((Fin n → ℝ) × (Fin n → ℝ))) :
    (Fin n → ℝ) × (Fin n → ℝ) :=
  y.2

/-- Explicit unfolding of `constraintSliceProj`. -/
@[simp]
lemma constraintSliceProj_apply {n : ℕ} (y : ℝ × ((Fin n → ℝ) × (Fin n → ℝ))) :
    constraintSliceProj y = y.2 := by rfl

/-- Intrinsic representation $(X^0, X^a)$ on $S$ of an ambient vector field $X$ along
`constraintGraphEmbed φ`. -/
noncomputable def intrinsicConstraintVec {n : ℕ}
    (φ : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ)
    (X : (z : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ) →
      TangentSpace 𝓘(ℝ, ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ) z)
    (y : ℝ × ((Fin n → ℝ) × (Fin n → ℝ))) :
    TangentSpace 𝓘(ℝ, ℝ × ((Fin n → ℝ) × (Fin n → ℝ))) y :=
  let v := NormedSpace.fromTangentSpace (constraintGraphEmbed φ y) (X (constraintGraphEmbed φ y))
  (NormedSpace.fromTangentSpace y).symm (v.1, v.2.1)

/-- Family of time-dependent projected vector fields $X_t(x) = dF_t(X|_S(t, x))$ on the reduced
phase space $N \cong (\mathrm{Fin}\; n \to \mathbb{R}) \times (\mathrm{Fin}\; n \to \mathbb{R})$. -/
noncomputable def projectedConstraintVec {n : ℕ}
    (φ : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ)
    (X : (z : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ) →
      TangentSpace 𝓘(ℝ, ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ) z)
    (t : ℝ) (x : (Fin n → ℝ) × (Fin n → ℝ)) :
    TangentSpace 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) x :=
  (NormedSpace.fromTangentSpace x).symm
    (NormedSpace.fromTangentSpace (constraintGraphEmbed φ (t, x))
      (X (constraintGraphEmbed φ (t, x)))).2.1

/-- Explicit unfolding of `projectedConstraintVec`. -/
@[simp]
lemma projectedConstraintVec_apply {n : ℕ}
    (φ : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ)
    (X : (z : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ) →
      TangentSpace 𝓘(ℝ, ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ) z)
    (t : ℝ) (x : (Fin n → ℝ) × (Fin n → ℝ)) :
    projectedConstraintVec φ X t x = (NormedSpace.fromTangentSpace x).symm
      (NormedSpace.fromTangentSpace (constraintGraphEmbed φ (t, x))
        (X (constraintGraphEmbed φ (t, x)))).2.1 := by rfl

/-- Pullback two-form $\omega|_N = \iota_N^* \sigma$ on the reduced slice
$N \cong (\mathrm{Fin}\; n \to \mathbb{R}) \times (\mathrm{Fin}\; n \to \mathbb{R})$. -/
noncomputable def reducedSliceForm {n : ℕ}
    (φ : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (σ : TauCeti.SmoothTwoForm 𝓘(ℝ, ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ)
      (ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ)) :
    TauCeti.SmoothTwoForm 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) ((Fin n → ℝ) × (Fin n → ℝ)) :=
  TauCeti.SmoothForm.mpullback (reducedSliceEmbed φ) (contMDiff_reducedSliceEmbed hφ) σ

/-- Pullback unfolding of `reducedSliceForm`. -/
lemma reducedSliceForm_mpullback {n : ℕ}
    (φ : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφm : ContMDiff 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ))
      𝓘(ℝ, ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ) ∞ (reducedSliceEmbed φ))
    (σ : TauCeti.SmoothTwoForm 𝓘(ℝ, ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ)
      (ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ)) :
    reducedSliceForm φ hφ σ =
      TauCeti.SmoothForm.mpullback (reducedSliceEmbed φ) hφm σ := by rfl

/-- Pushing `intrinsicConstraintVec φ X (t, x)` forward by `constraintSliceProj` yields
`projectedConstraintVec φ X t x`. -/
theorem mfderiv_constraintSliceProj_intrinsicConstraintVec {n : ℕ}
    (φ : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ)
    (X : (z : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ) →
      TangentSpace 𝓘(ℝ, ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ) z)
    (t : ℝ) (x : (Fin n → ℝ) × (Fin n → ℝ)) :
    mfderiv 𝓘(ℝ, ℝ × ((Fin n → ℝ) × (Fin n → ℝ))) 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ))
      constraintSliceProj (t, x) (intrinsicConstraintVec φ X (t, x)) =
      projectedConstraintVec φ X t x := by
  let p : (ℝ × ((Fin n → ℝ) × (Fin n → ℝ))) →L[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)) :=
    ContinuousLinearMap.snd ℝ ℝ ((Fin n → ℝ) × (Fin n → ℝ))
  have hp : fderiv ℝ constraintSliceProj (t, x) = p := p.fderiv
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hp]; rfl

/-- Whenever $H(x^0, x, \varphi(x^0, x)) = 0$ with $\partial_{2n+1} H \neq 0$ along $S$, any
Hamiltonian vector field $X_H$ of $H$ is the pushforward of `intrinsicConstraintVec φ X_H` along
`constraintGraphEmbed φ`. -/
theorem mfderiv_constraintGraphEmbed_intrinsicConstraintVec {n : ℕ}
    {σ : TauCeti.SmoothTwoForm 𝓘(ℝ, ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ)
      (ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ)}
    {H : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ → ℝ}
    {X_H : (z : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ) →
      TangentSpace 𝓘(ℝ, ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ) z}
    {φ : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ}
    (hX : σ.IsHamiltonianVectorField H X_H)
    (hH_diff : Differentiable ℝ H) (hφ_diff : Differentiable ℝ φ)
    (hH_graph : ∀ y, H (constraintGraphEmbed φ y) = 0)
    (hH_reg : ∀ y, fderiv ℝ H (constraintGraphEmbed φ y) (0, 0, 1) ≠ 0)
    (y : ℝ × ((Fin n → ℝ) × (Fin n → ℝ))) :
    mfderiv 𝓘(ℝ, ℝ × ((Fin n → ℝ) × (Fin n → ℝ)))
      𝓘(ℝ, ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ)
      (constraintGraphEmbed φ) y (intrinsicConstraintVec φ X_H y) =
      X_H (constraintGraphEmbed φ y) := by
  set z := constraintGraphEmbed φ y
  set v := NormedSpace.fromTangentSpace z (X_H z)
  let embCLM : (ℝ × ((Fin n → ℝ) × (Fin n → ℝ))) →L[ℝ]
      (ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ((Fin n → ℝ) × (Fin n → ℝ))).prod
      ((ContinuousLinearMap.snd ℝ ℝ ((Fin n → ℝ) × (Fin n → ℝ))).prod (fderiv ℝ φ y))
  have hemb : HasFDerivAt (constraintGraphEmbed φ) embCLM y :=
    (ContinuousLinearMap.fst ℝ ℝ _).hasFDerivAt.prodMk
      ((ContinuousLinearMap.snd ℝ ℝ _).hasFDerivAt.prodMk (hφ_diff y).hasFDerivAt)
  have hcomp0 : HasFDerivAt (fun w ↦ H (constraintGraphEmbed φ w))
      ((fderiv ℝ H z).comp embCLM) y :=
    (hH_diff z).hasFDerivAt.comp y hemb
  have hzero : fderiv ℝ (fun w ↦ H (constraintGraphEmbed φ w)) y (v.1, v.2.1) = 0 := by
    have hfn : (fun w ↦ H (constraintGraphEmbed φ w)) = fun _ ↦ (0 : ℝ) := funext hH_graph
    rw [hfn, fderiv_const_apply, zero_apply]
  rw [hcomp0.fderiv] at hzero
  have hdH_v : fderiv ℝ H z v = 0 := by
    have hmv := hX.mvfderiv_apply_self z
    rwa [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply] at hmv
  have hdiff : v = embCLM (v.1, v.2.1) + (v.2.2 - fderiv ℝ φ y (v.1, v.2.1)) • (0, 0, (1 : ℝ)) := by
    ext <;> simp [embCLM]
  rw [hdiff, map_add, map_smul, smul_eq_mul] at hdH_v
  have h1 : fderiv ℝ H z (embCLM (v.1, v.2.1)) = 0 := hzero
  rw [h1, zero_add] at hdH_v
  have hv_last : v.2.2 = fderiv ℝ φ y (v.1, v.2.1) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hdH_v).resolve_right (hH_reg y))
  rw [mfderiv_eq_fderiv, hemb.fderiv]
  apply (NormedSpace.fromTangentSpace z).injective
  simp only [ContinuousLinearMap.comp_apply, intrinsicConstraintVec]
  ext <;> simp [embCLM, z, v, hv_last]

/-- Block-commutativity hypothesis $\omega_a = 0 = \mathring{\omega}_a$ in adapted coordinates
$(x^0, x, x^{2n+1})$, stating that the $(x^0, x^a)$ and $(x^a, x^{2n+1})$ cross-blocks of the
two-form vanish identically. -/
structure IsBlockCommutativeTwoForm {n : ℕ}
    (σ : TauCeti.SmoothTwoForm 𝓘(ℝ, ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ)
      (ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ)) : Prop where
  /-- Vanishing of the $\omega_a \, dx^0 \wedge dx^a$ cross-block. -/
  time_spatial_zero : ∀ z (u : (Fin n → ℝ) × (Fin n → ℝ)),
    TauCeti.SmoothBundleForm.eval₂ σ z
      ((NormedSpace.fromTangentSpace z).symm (1, 0, 0))
      ((NormedSpace.fromTangentSpace z).symm (0, u, 0)) = 0
  /-- Vanishing of the $\mathring{\omega}_a \, dx^a \wedge dx^{2n+1}$ cross-block. -/
  spatial_solved_zero : ∀ z (u : (Fin n → ℝ) × (Fin n → ℝ)),
    TauCeti.SmoothBundleForm.eval₂ σ z
      ((NormedSpace.fromTangentSpace z).symm (0, u, 0))
      ((NormedSpace.fromTangentSpace z).symm (0, 0, 1)) = 0

/-- Spatial coordinate functional $x^a$ on $(\mathrm{Fin}\; n \to \mathbb{R}) \times
(\mathrm{Fin}\; n \to \mathbb{R})$ for $a \in \mathrm{Fin}\; n \oplus \mathrm{Fin}\; n$. -/
def spatialCoordFn {n : ℕ} (a : Fin n ⊕ Fin n) (x : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  match a with
  | Sum.inl i => x.1 i
  | Sum.inr i => x.2 i

/-- Explicit evaluation of `spatialCoordFn` on position indices. -/
@[simp]
lemma spatialCoordFn_inl {n : ℕ} (i : Fin n) (x : (Fin n → ℝ) × (Fin n → ℝ)) :
    spatialCoordFn (Sum.inl i) x = x.1 i := by
  rfl

/-- Explicit evaluation of `spatialCoordFn` on momentum indices. -/
@[simp]
lemma spatialCoordFn_inr {n : ℕ} (i : Fin n) (x : (Fin n → ℝ) × (Fin n → ℝ)) :
    spatialCoordFn (Sum.inr i) x = x.2 i := by
  rfl

private lemma mvfderiv_adapted_x0 {n : ℕ} (z : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ)
    (w : TangentSpace 𝓘(ℝ, ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ) z) :
    mvfderiv 𝓘(ℝ, ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ) (fun y ↦ y.1) z w =
      (NormedSpace.fromTangentSpace z w).1 := by
  let clm : (ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ (((Fin n → ℝ) × (Fin n → ℝ)) × ℝ)
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ clm z (NormedSpace.fromTangentSpace z w) = clm (NormedSpace.fromTangentSpace z w)
  rw [clm.fderiv]

private lemma mvfderiv_adapted_xlast {n : ℕ} (z : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ)
    (w : TangentSpace 𝓘(ℝ, ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ) z) :
    mvfderiv 𝓘(ℝ, ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ) (fun y ↦ y.2.2) z w =
      (NormedSpace.fromTangentSpace z w).2.2 := by
  let clm : (ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ((Fin n → ℝ) × (Fin n → ℝ)) ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (((Fin n → ℝ) × (Fin n → ℝ)) × ℝ))
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ clm z (NormedSpace.fromTangentSpace z w) = clm (NormedSpace.fromTangentSpace z w)
  rw [clm.fderiv]

private lemma mvfderiv_adapted_spatial {n : ℕ} (a : Fin n ⊕ Fin n)
    (z : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ)
    (w : TangentSpace 𝓘(ℝ, ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ) z) :
    mvfderiv 𝓘(ℝ, ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ)
      (fun y ↦ spatialCoordFn a y.2.1) z w =
      spatialCoordFn a (NormedSpace.fromTangentSpace z w).2.1 := by
  cases a with
  | inl i =>
    let clm : (ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp
        ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)).comp
          ((ContinuousLinearMap.fst ℝ ((Fin n → ℝ) × (Fin n → ℝ)) ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (((Fin n → ℝ) × (Fin n → ℝ)) × ℝ))))
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply]
    change fderiv ℝ clm z (NormedSpace.fromTangentSpace z w) =
      clm (NormedSpace.fromTangentSpace z w)
    rw [clm.fderiv]
  | inr i =>
    let clm : (ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp
        ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)).comp
          ((ContinuousLinearMap.fst ℝ ((Fin n → ℝ) × (Fin n → ℝ)) ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (((Fin n → ℝ) × (Fin n → ℝ)) × ℝ))))
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply]
    change fderiv ℝ clm z (NormedSpace.fromTangentSpace z w) =
      clm (NormedSpace.fromTangentSpace z w)
    rw [clm.fderiv]

private lemma adapted_vec_decomp {n : ℕ}
    (z : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ)
    (w : TangentSpace 𝓘(ℝ, ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ) z) :
    w = (NormedSpace.fromTangentSpace z w).1 • (NormedSpace.fromTangentSpace z).symm (1, 0, 0) +
      (NormedSpace.fromTangentSpace z).symm (0, (NormedSpace.fromTangentSpace z w).2.1, 0) +
      (NormedSpace.fromTangentSpace z w).2.2 • (NormedSpace.fromTangentSpace z).symm (0, 0, 1) := by
  apply (NormedSpace.fromTangentSpace z).injective
  simp only [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]
  ext <;> simp

/-- For any nondegenerate two-form $\sigma$ on the adapted chart space, the block-commutativity
condition $\omega_a = 0 = \mathring{\omega}_a$ is equivalent to the vanishing of the Poisson
brackets $\{x^0, x^a\} = 0 = \{x^a, x^{2n+1}\}$ for all $a \in \{1, \dots, 2n\}$. -/
theorem isBlockCommutativeTwoForm_iff_poissonBracket {n : ℕ}
    {σ : TauCeti.SmoothTwoForm 𝓘(ℝ, ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ)
      (ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ)}
    (hnd : σ.IsNondegenerate) :
    IsBlockCommutativeTwoForm σ ↔
      (∀ (a : Fin n ⊕ Fin n) z,
        σ.poissonBracket (fun y ↦ y.1) (fun y ↦ spatialCoordFn a y.2.1) z = 0) ∧
      (∀ (a : Fin n ⊕ Fin n) z,
        σ.poissonBracket (fun y ↦ spatialCoordFn a y.2.1) (fun y ↦ y.2.2) z = 0) := by
  constructor
  · intro hcomm
    refine ⟨fun a z ↦ ?_, fun a z ↦ ?_⟩
    · rw [← TauCeti.SmoothTwoForm.neg_poissonBracket, neg_eq_zero,
        hnd.poissonBracket_eq_mvfderiv, mvfderiv_adapted_spatial]
      set X0 := σ.hamiltonianVectorField (fun y ↦ y.1) z with hX0_def
      set v0 := NormedSpace.fromTangentSpace z X0
      have hv_sp : v0.2.1 = 0 := by
        have hker : ∀ w_sp : (Fin n → ℝ) × (Fin n → ℝ),
            TauCeti.SmoothBundleForm.eval₂ σ z
              ((NormedSpace.fromTangentSpace z).symm (0, v0.2.1, 0))
              ((NormedSpace.fromTangentSpace z).symm (0, w_sp, 0)) = 0 := by
          intro w_sp
          have heq := hnd.eval₂_hamiltonianVectorField (fun y ↦ y.1) z
            ((NormedSpace.fromTangentSpace z).symm (0, w_sp, 0))
          rw [← hX0_def, mvfderiv_adapted_x0, ContinuousLinearEquiv.apply_symm_apply] at heq
          conv_lhs at heq => rw [adapted_vec_decomp z X0]
          simp only [TauCeti.SmoothBundleForm.eval₂_add_left,
            TauCeti.SmoothBundleForm.eval₂_smul_left, smul_eq_mul,
            hcomm.time_spatial_zero z w_sp, mul_zero, zero_add] at heq
          have h2 : TauCeti.SmoothBundleForm.eval₂ σ z
              ((NormedSpace.fromTangentSpace z).symm (0, 0, 1))
              ((NormedSpace.fromTangentSpace z).symm (0, w_sp, 0)) = 0 := by
            rw [TauCeti.SmoothBundleForm.eval₂_swap, hcomm.spatial_solved_zero, neg_zero]
          rw [h2, mul_zero, add_zero] at heq
          exact heq
        have hall : ∀ w, TauCeti.SmoothBundleForm.eval₂ σ z
            ((NormedSpace.fromTangentSpace z).symm (0, v0.2.1, 0)) w = 0 := by
          intro w
          rw [adapted_vec_decomp z w]
          have hswap : TauCeti.SmoothBundleForm.eval₂ σ z
              ((NormedSpace.fromTangentSpace z).symm (0, v0.2.1, 0))
              ((NormedSpace.fromTangentSpace z).symm (1, 0, 0)) = 0 := by
            rw [TauCeti.SmoothBundleForm.eval₂_swap, hcomm.time_spatial_zero, neg_zero]
          simp only [TauCeti.SmoothBundleForm.eval₂_add_right,
            TauCeti.SmoothBundleForm.eval₂_smul_right, smul_eq_mul, hswap, hker,
            hcomm.spatial_solved_zero, mul_zero, add_zero]
        have hzero := (TauCeti.SmoothTwoForm.isNondegenerate_iff_separatingLeft.mp hnd) z _ hall
        have hzero' := congr_arg (NormedSpace.fromTangentSpace z) hzero
        simpa using congr_arg (fun t ↦ t.2.1) hzero'
      cases a <;> simp [hv_sp]
    · rw [hnd.poissonBracket_eq_mvfderiv, mvfderiv_adapted_spatial]
      set Xl := σ.hamiltonianVectorField (fun y ↦ y.2.2) z with hXl_def
      set vl := NormedSpace.fromTangentSpace z Xl
      have hv_sp : vl.2.1 = 0 := by
        have hker : ∀ w_sp : (Fin n → ℝ) × (Fin n → ℝ),
            TauCeti.SmoothBundleForm.eval₂ σ z
              ((NormedSpace.fromTangentSpace z).symm (0, vl.2.1, 0))
              ((NormedSpace.fromTangentSpace z).symm (0, w_sp, 0)) = 0 := by
          intro w_sp
          have heq := hnd.eval₂_hamiltonianVectorField (fun y ↦ y.2.2) z
            ((NormedSpace.fromTangentSpace z).symm (0, w_sp, 0))
          rw [← hXl_def, mvfderiv_adapted_xlast, ContinuousLinearEquiv.apply_symm_apply] at heq
          conv_lhs at heq => rw [adapted_vec_decomp z Xl]
          simp only [TauCeti.SmoothBundleForm.eval₂_add_left,
            TauCeti.SmoothBundleForm.eval₂_smul_left, smul_eq_mul,
            hcomm.time_spatial_zero z w_sp, mul_zero, zero_add] at heq
          have h2 : TauCeti.SmoothBundleForm.eval₂ σ z
              ((NormedSpace.fromTangentSpace z).symm (0, 0, 1))
              ((NormedSpace.fromTangentSpace z).symm (0, w_sp, 0)) = 0 := by
            rw [TauCeti.SmoothBundleForm.eval₂_swap, hcomm.spatial_solved_zero, neg_zero]
          rw [h2, mul_zero, add_zero] at heq
          exact heq
        have hall : ∀ w, TauCeti.SmoothBundleForm.eval₂ σ z
            ((NormedSpace.fromTangentSpace z).symm (0, vl.2.1, 0)) w = 0 := by
          intro w
          rw [adapted_vec_decomp z w]
          have hswap : TauCeti.SmoothBundleForm.eval₂ σ z
              ((NormedSpace.fromTangentSpace z).symm (0, vl.2.1, 0))
              ((NormedSpace.fromTangentSpace z).symm (1, 0, 0)) = 0 := by
            rw [TauCeti.SmoothBundleForm.eval₂_swap, hcomm.time_spatial_zero, neg_zero]
          simp only [TauCeti.SmoothBundleForm.eval₂_add_right,
            TauCeti.SmoothBundleForm.eval₂_smul_right, smul_eq_mul, hswap, hker,
            hcomm.spatial_solved_zero, mul_zero, add_zero]
        have hzero := (TauCeti.SmoothTwoForm.isNondegenerate_iff_separatingLeft.mp hnd) z _ hall
        have hzero' := congr_arg (NormedSpace.fromTangentSpace z) hzero
        simpa using congr_arg (fun t ↦ t.2.1) hzero'
      cases a <;> simp [hv_sp]
  · rintro ⟨hp0, hpl⟩
    refine ⟨fun z u ↦ ?_, fun z u ↦ ?_⟩
    · set Xl := σ.hamiltonianVectorField (fun y ↦ y.2.2) z with hXl_def
      set vl := NormedSpace.fromTangentSpace z Xl
      have hvl_sp : vl.2.1 = 0 := by
        refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
        · have h := hpl (Sum.inl i) z
          rwa [hnd.poissonBracket_eq_mvfderiv, ← hXl_def, mvfderiv_adapted_spatial] at h
        · have h := hpl (Sum.inr i) z
          rwa [hnd.poissonBracket_eq_mvfderiv, ← hXl_def, mvfderiv_adapted_spatial] at h
      have hvl_last : vl.2.2 = 0 := by
        have h := (hnd.isHamiltonianVectorField_hamiltonianVectorField
          (fun y ↦ y.2.2)).mvfderiv_apply_self z
        rwa [← hXl_def, mvfderiv_adapted_xlast] at h
      have hXl : Xl = vl.1 • (NormedSpace.fromTangentSpace z).symm (1, 0, 0) := by
        conv_lhs => rw [adapted_vec_decomp z Xl]
        simp [vl, hvl_sp, hvl_last]
      have hvl0_ne : vl.1 ≠ 0 := by
        intro h0
        have hXl0 : Xl = 0 := by rw [hXl, h0, zero_smul]
        have heq := hnd.eval₂_hamiltonianVectorField (fun y ↦ y.2.2) z
          ((NormedSpace.fromTangentSpace z).symm (0, 0, 1))
        rw [← hXl_def, hXl0, TauCeti.SmoothBundleForm.eval₂_zero_left, mvfderiv_adapted_xlast,
          ContinuousLinearEquiv.apply_symm_apply] at heq
        exact zero_ne_one heq
      have heq := hnd.eval₂_hamiltonianVectorField (fun y ↦ y.2.2) z
        ((NormedSpace.fromTangentSpace z).symm (0, u, 0))
      rw [← hXl_def, hXl, TauCeti.SmoothBundleForm.eval₂_smul_left, smul_eq_mul,
        mvfderiv_adapted_xlast, ContinuousLinearEquiv.apply_symm_apply] at heq
      exact (mul_eq_zero.mp heq).resolve_left hvl0_ne
    · set X0 := σ.hamiltonianVectorField (fun y ↦ y.1) z with hX0_def
      set v0 := NormedSpace.fromTangentSpace z X0
      have hv0_sp : v0.2.1 = 0 := by
        refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
        · have h := hp0 (Sum.inl i) z
          rw [← TauCeti.SmoothTwoForm.neg_poissonBracket, neg_eq_zero,
            hnd.poissonBracket_eq_mvfderiv, ← hX0_def, mvfderiv_adapted_spatial] at h
          exact h
        · have h := hp0 (Sum.inr i) z
          rw [← TauCeti.SmoothTwoForm.neg_poissonBracket, neg_eq_zero,
            hnd.poissonBracket_eq_mvfderiv, ← hX0_def, mvfderiv_adapted_spatial] at h
          exact h
      have hv0_first : v0.1 = 0 := by
        have h :=
          (hnd.isHamiltonianVectorField_hamiltonianVectorField (fun y ↦ y.1)).mvfderiv_apply_self z
        rwa [← hX0_def, mvfderiv_adapted_x0] at h
      have hX0 : X0 = v0.2.2 • (NormedSpace.fromTangentSpace z).symm (0, 0, 1) := by
        conv_lhs => rw [adapted_vec_decomp z X0]
        simp [v0, hv0_sp, hv0_first]
      have hv0_ne : v0.2.2 ≠ 0 := by
        intro h0
        have hX00 : X0 = 0 := by rw [hX0, h0, zero_smul]
        have heq := hnd.eval₂_hamiltonianVectorField (fun y ↦ y.1) z
          ((NormedSpace.fromTangentSpace z).symm (1, 0, 0))
        rw [← hX0_def, hX00, TauCeti.SmoothBundleForm.eval₂_zero_left, mvfderiv_adapted_x0,
          ContinuousLinearEquiv.apply_symm_apply] at heq
        exact zero_ne_one heq
      have heq := hnd.eval₂_hamiltonianVectorField (fun y ↦ y.1) z
        ((NormedSpace.fromTangentSpace z).symm (0, u, 0))
      rw [← hX0_def, hX0, TauCeti.SmoothBundleForm.eval₂_smul_left, smul_eq_mul,
        mvfderiv_adapted_x0, ContinuousLinearEquiv.apply_symm_apply,
        TauCeti.SmoothBundleForm.eval₂_swap, mul_neg, neg_eq_zero] at heq
      exact (mul_eq_zero.mp heq).resolve_left hv0_ne

/-- Spatial block evaluation $\Omega_z(u, v) = \sigma_z((0, u, 0), (0, v, 0))$ of an ambient
two-form in adapted coordinates. -/
noncomputable def evalSpatialBlock {n : ℕ}
    (σ : TauCeti.SmoothTwoForm 𝓘(ℝ, ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ)
      (ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ))
    (z : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ)
    (u v : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  TauCeti.SmoothBundleForm.eval₂ σ z
    ((NormedSpace.fromTangentSpace z).symm (0, u, 0))
    ((NormedSpace.fromTangentSpace z).symm (0, v, 0))

/-- Closedness $d\sigma = 0$ combined with block-commutativity $\omega_a = 0 = \mathring{\omega}_a$
forces the spatial block $\Omega(x^0, x, x^{2n+1})$ to be independent of both $x^0$ and
$x^{2n+1}$. -/
theorem evalSpatialBlock_eq_of_isClosed {n : ℕ}
    {σ : TauCeti.SmoothTwoForm 𝓘(ℝ, ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ)
      (ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ)}
    (hclosed : σ.IsClosed) (hcomm : IsBlockCommutativeTwoForm σ)
    (t₁ t₂ : ℝ) (x : (Fin n → ℝ) × (Fin n → ℝ)) (y₁ y₂ : ℝ)
    (u v : (Fin n → ℝ) × (Fin n → ℝ)) :
    evalSpatialBlock σ (t₁, x, y₁) u v = evalSpatialBlock σ (t₂, x, y₂) u v := by
  let raw : (ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ) →
      (ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ) [⋀^Fin 2]→L[ℝ] ℝ := σ.1
  have hσ_diff : Differentiable ℝ raw :=
    (TauCeti.isSmoothForm_modelSpace_iff.mp σ.isSmoothForm).differentiable (by simp)
  let e₀ : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ := (1, 0, 0)
  let el : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ := (0, 0, 1)
  let u' : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ := (0, u, 0)
  let v' : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ := (0, v, 0)
  have heval : ∀ z : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ,
      evalSpatialBlock σ z u v = raw z ![u', v'] := fun z ↦ by
    rw [evalSpatialBlock, TauCeti.SmoothBundleForm.eval₂_apply]; rfl
  have h_e0_w : ∀ (w : (Fin n → ℝ) × (Fin n → ℝ)) (z : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ),
      raw z ![e₀, (0, w, 0)] = 0 := fun w z ↦ by
    have h := hcomm.time_spatial_zero z w; rwa [TauCeti.SmoothBundleForm.eval₂_apply] at h
  have h_el_w : ∀ (w : (Fin n → ℝ) × (Fin n → ℝ)) (z : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ),
      raw z ![el, (0, w, 0)] = 0 := fun w z ↦ by
    have h := hcomm.spatial_solved_zero z w
    rwa [TauCeti.SmoothBundleForm.eval₂_swap, neg_eq_zero,
      TauCeti.SmoothBundleForm.eval₂_apply] at h
  have hd_zero : ∀ z, extDeriv raw z = 0 := fun z ↦ by
    rw [← TauCeti.mextDeriv_eq_extDeriv, (TauCeti.SmoothForm.isClosed_def σ).mp hclosed]; rfl
  have hfderiv_e0 : ∀ z, fderiv ℝ (fun w ↦ raw w ![u', v']) z e₀ = 0 := fun z ↦ by
    have h3 : extDeriv raw z ![e₀, u', v'] = 0 := by rw [hd_zero z]; simp
    rw [extDeriv_apply (hσ_diff z) ![e₀, u', v'], Fin.sum_univ_three] at h3
    have hr0 : (0 : Fin 3).removeNth ![e₀, u', v'] = ![u', v'] := by funext i; fin_cases i <;> rfl
    have hr1 : (1 : Fin 3).removeNth ![e₀, u', v'] = ![e₀, v'] := by funext i; fin_cases i <;> rfl
    have hr2 : (2 : Fin 3).removeNth ![e₀, u', v'] = ![e₀, u'] := by funext i; fin_cases i <;> rfl
    rw [hr0, hr1, hr2] at h3
    have hc1 : (fun w ↦ raw w ![e₀, v']) = Function.const _ (0 : ℝ) := funext (h_e0_w v)
    have hc2 : (fun w ↦ raw w ![e₀, u']) = Function.const _ (0 : ℝ) := funext (h_e0_w u)
    rw [hc1, hc2] at h3; simpa using h3
  have hfderiv_el : ∀ z, fderiv ℝ (fun w ↦ raw w ![u', v']) z el = 0 := fun z ↦ by
    have h3 : extDeriv raw z ![el, u', v'] = 0 := by rw [hd_zero z]; simp
    rw [extDeriv_apply (hσ_diff z) ![el, u', v'], Fin.sum_univ_three] at h3
    have hr0 : (0 : Fin 3).removeNth ![el, u', v'] = ![u', v'] := by funext i; fin_cases i <;> rfl
    have hr1 : (1 : Fin 3).removeNth ![el, u', v'] = ![el, v'] := by funext i; fin_cases i <;> rfl
    have hr2 : (2 : Fin 3).removeNth ![el, u', v'] = ![el, u'] := by funext i; fin_cases i <;> rfl
    rw [hr0, hr1, hr2] at h3
    have hc1 : (fun w ↦ raw w ![el, v']) = Function.const _ (0 : ℝ) := funext (h_el_w v)
    have hc2 : (fun w ↦ raw w ![el, u']) = Function.const _ (0 : ℝ) := funext (h_el_w u)
    rw [hc1, hc2] at h3; simpa using h3
  have happ_diff : Differentiable ℝ (fun w ↦ raw w ![u', v']) :=
    (ContinuousAlternatingMap.apply ℝ (ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ) ℝ
      ![u', v']).differentiable.comp hσ_diff
  have ht_const : evalSpatialBlock σ (t₁, x, y₁) u v = evalSpatialBlock σ (t₂, x, y₁) u v := by
    rw [heval, heval]
    refine is_const_of_deriv_eq_zero (f := fun t ↦ raw (t, x, y₁) ![u', v']) ?_ ?_ t₁ t₂
    · exact happ_diff.comp (differentiable_id.prodMk (differentiable_const _))
    · intro t
      have hemb : HasDerivAt (fun s : ℝ ↦ (s, x, y₁)) e₀ t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t (x, y₁))
      have hd := ((happ_diff (t, x, y₁)).hasFDerivAt.comp_hasDerivAt t hemb).deriv
      exact hd.trans (hfderiv_e0 (t, x, y₁))
  have hy_const : evalSpatialBlock σ (t₂, x, y₁) u v = evalSpatialBlock σ (t₂, x, y₂) u v := by
    rw [heval, heval]
    refine is_const_of_deriv_eq_zero (f := fun y ↦ raw (t₂, x, y) ![u', v']) ?_ ?_ y₁ y₂
    · exact happ_diff.comp ((differentiable_const t₂).prodMk
        ((differentiable_const x).prodMk differentiable_id))
    · intro y
      have hemb : HasDerivAt (fun s : ℝ ↦ (t₂, x, s)) el y :=
        (hasDerivAt_const y t₂).prodMk ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
      have hd := ((happ_diff (t₂, x, y)).hasFDerivAt.comp_hasDerivAt y hemb).deriv
      exact hd.trans (hfderiv_el (t₂, x, y))
  exact ht_const.trans hy_const

private lemma reducedSliceForm_eval₂_eq_spatialBlock {n : ℕ}
    {φ : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {σ : TauCeti.SmoothTwoForm 𝓘(ℝ, ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ)
      (ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ)}
    (hcomm : IsBlockCommutativeTwoForm σ)
    (x : (Fin n → ℝ) × (Fin n → ℝ))
    (u v : TangentSpace 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) x) :
    TauCeti.SmoothBundleForm.eval₂ (reducedSliceForm φ hφ σ) x u v =
      evalSpatialBlock σ (0, x, φ (0, x))
        (NormedSpace.fromTangentSpace x u) (NormedSpace.fromTangentSpace x v) := by
  rw [reducedSliceForm, TauCeti.SmoothForm.eval₂_mpullback]
  set z := reducedSliceEmbed φ x
  set u₀ := NormedSpace.fromTangentSpace x u
  set v₀ := NormedSpace.fromTangentSpace x v
  set du := mfderiv 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ))
    𝓘(ℝ, ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ) (reducedSliceEmbed φ) x u
  set dv := mfderiv 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ))
    𝓘(ℝ, ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ) (reducedSliceEmbed φ) x v
  let φ₀ : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ := fun w ↦ φ (0, w)
  have hφ₀ : DifferentiableAt ℝ φ₀ x :=
    (hφ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x
  have hemb : HasFDerivAt (reducedSliceEmbed φ)
      ((0 : ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] ℝ).prod
        ((ContinuousLinearMap.id ℝ ((Fin n → ℝ) × (Fin n → ℝ))).prod (fderiv ℝ φ₀ x))) x :=
    (hasFDerivAt_const (0 : ℝ) x).prodMk ((hasFDerivAt_id x).prodMk hφ₀.hasFDerivAt)
  have hdu0 : (NormedSpace.fromTangentSpace z du).1 = 0 ∧
      (NormedSpace.fromTangentSpace z du).2.1 = u₀ := by
    simp [du, u₀, z, mfderiv_eq_fderiv, hemb.fderiv]
  have hdv0 : (NormedSpace.fromTangentSpace z dv).1 = 0 ∧
      (NormedSpace.fromTangentSpace z dv).2.1 = v₀ := by
    simp [dv, v₀, z, mfderiv_eq_fderiv, hemb.fderiv]
  rw [adapted_vec_decomp z du, adapted_vec_decomp z dv, hdu0.1, hdu0.2, hdv0.1, hdv0.2]
  simp only [zero_smul, zero_add, TauCeti.SmoothBundleForm.eval₂_add_left,
    TauCeti.SmoothBundleForm.eval₂_add_right, TauCeti.SmoothBundleForm.eval₂_smul_left,
    TauCeti.SmoothBundleForm.eval₂_smul_right, TauCeti.SmoothBundleForm.eval₂_self,
    hcomm.spatial_solved_zero, smul_eq_mul, mul_zero, add_zero]
  have hswap : TauCeti.SmoothBundleForm.eval₂ σ z
      ((NormedSpace.fromTangentSpace z).symm (0, 0, 1))
      ((NormedSpace.fromTangentSpace z).symm (0, v₀, 0)) = 0 := by
    rw [TauCeti.SmoothBundleForm.eval₂_swap, hcomm.spatial_solved_zero, neg_zero]
  rw [hswap, mul_zero, add_zero]
  rfl

/-- Interior-product identity on the reduced slice: under $d\sigma = 0$ and
$\omega_a = 0 = \mathring{\omega}_a$, for every time $t$ and $x \in N$,
$(X_t \mathbin{\lrcorner} \omega|_N)_x = \sum_a \partial_{x^a} H(t, x, \varphi(t, x)) \, dx^a
= -\partial_{x^{2n+1}} H(t, x, \varphi(t, x)) \, d_N(\varphi(t, \cdot))_x$. -/
theorem projectedConstraintVec_interior_reducedSliceForm {n : ℕ}
    {σ : TauCeti.SmoothTwoForm 𝓘(ℝ, ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ)
      (ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ)}
    {H : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ → ℝ}
    {X_H : (z : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ) →
      TangentSpace 𝓘(ℝ, ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ) z}
    {φ : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hclosed : σ.IsClosed) (hcomm : IsBlockCommutativeTwoForm σ)
    (hX : σ.IsHamiltonianVectorField H X_H)
    (hH_diff : Differentiable ℝ H)
    (hH_graph : ∀ y, H (constraintGraphEmbed φ y) = 0)
    (t : ℝ) (x : (Fin n → ℝ) × (Fin n → ℝ))
    (v : TangentSpace 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) x) :
    TauCeti.RoughForm.interior (projectedConstraintVec φ X_H t) (reducedSliceForm φ hφ σ).1 x ![v] =
      fderiv ℝ H (constraintGraphEmbed φ (t, x)) (0, NormedSpace.fromTangentSpace x v, 0) ∧
    fderiv ℝ H (constraintGraphEmbed φ (t, x)) (0, NormedSpace.fromTangentSpace x v, 0) =
      -fderiv ℝ H (constraintGraphEmbed φ (t, x)) (0, 0, 1) *
        fderiv ℝ (fun x' ↦ φ (t, x')) x (NormedSpace.fromTangentSpace x v) := by
  set z := constraintGraphEmbed φ (t, x)
  set v₀ := NormedSpace.fromTangentSpace x v
  refine ⟨?_, ?_⟩
  · have hint : TauCeti.RoughForm.interior (projectedConstraintVec φ X_H t)
        (reducedSliceForm φ hφ σ).1 x ![v] =
        TauCeti.SmoothBundleForm.eval₂ (reducedSliceForm φ hφ σ) x
          (projectedConstraintVec φ X_H t x) v := by
      rw [TauCeti.RoughForm.interior_apply_eq_curryLeft, TauCeti.SmoothBundleForm.eval₂_apply]
      rfl
    rw [hint, reducedSliceForm_eval₂_eq_spatialBlock hφ hcomm,
      evalSpatialBlock_eq_of_isClosed hclosed hcomm 0 t x (φ (0, x)) (φ (t, x))]
    simp only [projectedConstraintVec, ContinuousLinearEquiv.apply_symm_apply]
    have hHam := TauCeti.SmoothTwoForm.isHamiltonianVectorField_iff.mp hX z
      ((NormedSpace.fromTangentSpace z).symm (0, v₀, 0))
    simp only [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply] at hHam
    conv_lhs at hHam => rw [adapted_vec_decomp z (X_H z)]
    simp only [TauCeti.SmoothBundleForm.eval₂_add_left, TauCeti.SmoothBundleForm.eval₂_smul_left,
      smul_eq_mul, hcomm.time_spatial_zero, mul_zero, zero_add] at hHam
    have hswap : TauCeti.SmoothBundleForm.eval₂ σ z
        ((NormedSpace.fromTangentSpace z).symm (0, 0, 1))
        ((NormedSpace.fromTangentSpace z).symm (0, v₀, 0)) = 0 := by
      rw [TauCeti.SmoothBundleForm.eval₂_swap, hcomm.spatial_solved_zero, neg_zero]
    rw [hswap, mul_zero, add_zero] at hHam
    exact hHam
  · let φ_t : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ := fun x' ↦ φ (t, x')
    have hφ_t : DifferentiableAt ℝ φ_t x :=
      (hφ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x
    let embCLM : ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ]
        (ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ) :=
      (0 : ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] ℝ).prod
        ((ContinuousLinearMap.id ℝ ((Fin n → ℝ) × (Fin n → ℝ))).prod (fderiv ℝ φ_t x))
    have hemb : HasFDerivAt (fun x' ↦ constraintGraphEmbed φ (t, x')) embCLM x :=
      (hasFDerivAt_const t x).prodMk ((hasFDerivAt_id x).prodMk hφ_t.hasFDerivAt)
    have hcomp : HasFDerivAt (fun x' ↦ H (constraintGraphEmbed φ (t, x')))
        ((fderiv ℝ H z).comp embCLM) x :=
      (hH_diff z).hasFDerivAt.comp x hemb
    have hzero : fderiv ℝ (fun x' ↦ H (constraintGraphEmbed φ (t, x'))) x v₀ = 0 := by
      have hfn : (fun x' ↦ H (constraintGraphEmbed φ (t, x'))) = fun _ ↦ (0 : ℝ) :=
        funext fun x' ↦ hH_graph (t, x')
      rw [hfn, fderiv_const_apply, zero_apply]
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply] at hzero
    have hsplit : embCLM v₀ = (0, v₀, 0) + (fderiv ℝ φ_t x v₀) • (0, 0, (1 : ℝ)) := by
      ext <;> simp [embCLM]
    rw [hsplit, map_add, map_smul, smul_eq_mul] at hzero
    linarith

/-- Sharp repaired single-constraint symplecticity theorem: whenever the constraint Hamiltonian is
separable in the solved variable, $H(x^0, x, x^{2n+1}) = G(x^0, x^{2n+1}) + \mathcal{H}(x^0, x)$,
and $\sigma$ is closed and block-commutative, the projected vector field $X_t$ has spatial
Hamiltonian $\mathcal{H}(t, \cdot)$ on $(N, \omega|_N)$, its interior product
$X_t \mathbin{\lrcorner} \omega|_N$ is closed, and $\mathcal{L}_{X_t}(\omega|_N) = 0$. -/
theorem separableConstraint_mlieDerivForm_eq_zero {n : ℕ}
    {σ : TauCeti.SmoothTwoForm 𝓘(ℝ, ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ)
      (ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ)}
    {H : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ → ℝ}
    {G : ℝ → ℝ → ℝ} {H_sp : ℝ → (Fin n → ℝ) × (Fin n → ℝ) → ℝ}
    {X_H : (z : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ) →
      TangentSpace 𝓘(ℝ, ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ) z}
    {φ : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hclosed : σ.IsClosed) (hcomm : IsBlockCommutativeTwoForm σ)
    (hX : σ.IsHamiltonianVectorField H X_H)
    (hX_diff : Differentiable ℝ
      (fun z ↦ NormedSpace.fromTangentSpace z (X_H z)))
    (hH_diff : Differentiable ℝ H)
    (hsep : ∀ z, H z = G z.1 z.2.2 + H_sp z.1 z.2.1)
    (hHsp_smooth : ∀ t, ContDiff ℝ 2 (H_sp t))
    (t : ℝ) :
    (reducedSliceForm φ hφ σ).IsHamiltonianVectorField (H_sp t) (projectedConstraintVec φ X_H t) ∧
    TauCeti.mextDeriv (TauCeti.RoughForm.interior (projectedConstraintVec φ X_H t)
      (reducedSliceForm φ hφ σ).1) = 0 ∧
    TauCeti.mlieDerivForm (projectedConstraintVec φ X_H t) (reducedSliceForm φ hφ σ).1 = 0 := by
  have hHam_t : (reducedSliceForm φ hφ σ).IsHamiltonianVectorField (H_sp t)
      (projectedConstraintVec φ X_H t) := by
    rw [TauCeti.SmoothTwoForm.isHamiltonianVectorField_iff]
    intro x v
    set z := constraintGraphEmbed φ (t, x)
    set v₀ := NormedSpace.fromTangentSpace x v
    rw [reducedSliceForm_eval₂_eq_spatialBlock hφ hcomm,
      evalSpatialBlock_eq_of_isClosed hclosed hcomm 0 t x (φ (0, x)) (φ (t, x))]
    simp only [projectedConstraintVec, ContinuousLinearEquiv.apply_symm_apply]
    have hHam := TauCeti.SmoothTwoForm.isHamiltonianVectorField_iff.mp hX z
      ((NormedSpace.fromTangentSpace z).symm (0, v₀, 0))
    rw [TauCeti.mvfderiv_eq_fderiv_apply] at hHam
    conv_lhs at hHam => rw [adapted_vec_decomp z (X_H z)]
    simp only [TauCeti.SmoothBundleForm.eval₂_add_left, TauCeti.SmoothBundleForm.eval₂_smul_left,
      smul_eq_mul, hcomm.time_spatial_zero, mul_zero, zero_add] at hHam
    have hswap : TauCeti.SmoothBundleForm.eval₂ σ z
        ((NormedSpace.fromTangentSpace z).symm (0, 0, 1))
        ((NormedSpace.fromTangentSpace z).symm (0, v₀, 0)) = 0 := by
      rw [TauCeti.SmoothBundleForm.eval₂_swap, hcomm.spatial_solved_zero, neg_zero]
    rw [hswap, mul_zero, add_zero] at hHam
    conv_rhs at hHam => rw [NormedSpace.fromTangentSpace_symm_apply]
    let emb : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ :=
      fun w ↦ (t, w, φ (t, x))
    let embCLM : ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ]
        (ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ) :=
      (0 : ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] ℝ).prod
        ((ContinuousLinearMap.id ℝ ((Fin n → ℝ) × (Fin n → ℝ))).prod 0)
    have hemb : HasFDerivAt emb embCLM x :=
      (hasFDerivAt_const t x).prodMk
        ((hasFDerivAt_id x).prodMk (hasFDerivAt_const (φ (t, x)) x))
    have hcomp1 : HasFDerivAt (fun w ↦ H (emb w)) ((fderiv ℝ H z).comp embCLM) x :=
      (hH_diff z).hasFDerivAt.comp x hemb
    have hcomp2 : HasFDerivAt (fun w ↦ H (emb w)) (fderiv ℝ (H_sp t) x) x := by
      have hfn : (fun w ↦ H (emb w)) = fun w ↦ G t (φ (t, x)) + H_sp t w :=
        funext fun w ↦ hsep (emb w)
      rw [hfn]
      simpa using (hasFDerivAt_const (G t (φ (t, x))) x).fun_add
        (((hHsp_smooth t).differentiable (by simp) x).hasFDerivAt)
    have heq_clm := hcomp1.unique hcomp2
    have happ := congr_arg (fun L ↦ L v₀) heq_clm
    simp only [ContinuousLinearMap.comp_apply, embCLM, ContinuousLinearMap.prod_apply,
      zero_apply, ContinuousLinearMap.id_apply] at happ
    change evalSpatialBlock σ z _ v₀ = _
    rw [evalSpatialBlock, hHam, happ, TauCeti.mvfderiv_eq_fderiv_apply]
    rfl
  have hd_int : TauCeti.mextDeriv (TauCeti.RoughForm.interior (projectedConstraintVec φ X_H t)
      (reducedSliceForm φ hφ σ).1) = 0 := by
    rw [TauCeti.SmoothTwoForm.isHamiltonianVectorField_iff_interior_eq.mp hHam_t]
    exact TauCeti.mextDeriv_mextDeriv_ofFunction
      ((hHsp_smooth t).contMDiff)
  have hXt_mdiff : MDifferentiable 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ))
      𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)).tangent
      (fun x ↦ (projectedConstraintVec φ X_H t x :
        TangentBundle 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) ((Fin n → ℝ) × (Fin n → ℝ)))) := by
    intro x
    rw [TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt]
    have hgraph_diff : Differentiable ℝ
        (fun x' : (Fin n → ℝ) × (Fin n → ℝ) ↦ constraintGraphEmbed φ (t, x')) :=
      (differentiable_const t).prodMk
        (differentiable_id.prodMk ((hφ.comp (contDiff_const.prodMk contDiff_id)).differentiable
          (by simp)))
    have hcomp_diff : Differentiable ℝ
        (fun x' : (Fin n → ℝ) × (Fin n → ℝ) ↦
          (NormedSpace.fromTangentSpace (constraintGraphEmbed φ (t, x'))
            (X_H (constraintGraphEmbed φ (t, x')))).2.1) :=
      ((ContinuousLinearMap.fst ℝ ((Fin n → ℝ) × (Fin n → ℝ)) ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (((Fin n → ℝ) × (Fin n → ℝ)) × ℝ))).differentiable.comp
        (hX_diff.comp hgraph_diff)
    exact hcomp_diff x
  have hLie : TauCeti.mlieDerivForm (projectedConstraintVec φ X_H t)
      (reducedSliceForm φ hφ σ).1 = 0 := by
    rw [reducedSliceForm, TauCeti.SmoothForm.mlieDerivForm_eq_mextDeriv_interior hXt_mdiff
      (hclosed.mpullback (reducedSliceEmbed φ) (contMDiff_reducedSliceEmbed hφ))]
    exact hd_int
  exact ⟨hHam_t, hd_int, hLie⟩

/-! ### Counterexample 1: non-separable rank-1 constraint on Darboux $\mathbb{R}^4$ -/

/-- Canonical constant linear `TauCeti.SymplecticForm` $dp_0 \wedge dq_0 + \sum_{i=1}^n
dp_i \wedge dq_i$ on the adapted chart space $\mathbb{R} \times ((\mathrm{Fin}\; n \to \mathbb{R})
\times (\mathrm{Fin}\; n \to \mathbb{R})) \times \mathbb{R}$. -/
noncomputable def adaptedDarbouxLinearForm (n : ℕ) :
    TauCeti.SymplecticForm (ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ) where
  toBilinForm := LinearMap.mk₂ ℝ
    (fun u w ↦ (-u.1 * w.2.2 + u.2.2 * w.1) + gupBilinForm n 1 0 u.2.1 w.2.1)
    (fun u₁ u₂ w ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (fun c u w ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring)
    (fun u w₁ w₂ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring)
    (fun c u w ↦ by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]; ring)
  isAlt u := by
    simp only [LinearMap.mk₂_apply]
    have h := gupBilinForm_isAlt n 1 0 (by simp) u.2.1
    linarith
  nondegenerate := by
    refine ⟨fun u hu ↦ ?_, fun w hw ↦ ?_⟩
    · have h0 : u.1 = 0 := by
        have h := hu (0, 0, 1); simp only [LinearMap.mk₂_apply, map_zero, add_zero] at h; linarith
      have hl : u.2.2 = 0 := by
        have h := hu (1, 0, 0); simp only [LinearMap.mk₂_apply, map_zero, add_zero] at h; linarith
      have hsp : u.2.1 = 0 := by
        refine (gupBilinForm_nondegenerate n 1 0 one_ne_zero).1 u.2.1 fun z ↦ ?_
        have h := hu (0, z, 0)
        simpa [LinearMap.mk₂_apply, h0, hl] using h
      exact Prod.ext h0 (Prod.ext hsp hl)
    · have h0 : w.1 = 0 := by
        have h := hw (0, 0, 1)
        simp only [LinearMap.mk₂_apply, map_zero, LinearMap.zero_apply, add_zero] at h; linarith
      have hl : w.2.2 = 0 := by
        have h := hw (1, 0, 0)
        simp only [LinearMap.mk₂_apply, map_zero, LinearMap.zero_apply, add_zero] at h; linarith
      have hsp : w.2.1 = 0 := by
        refine (gupBilinForm_nondegenerate n 1 0 one_ne_zero).2 w.2.1 fun z ↦ ?_
        have h := hw (0, z, 0)
        simpa [LinearMap.mk₂_apply, h0, hl] using h
      exact Prod.ext h0 (Prod.ext hsp hl)

/-- Smooth canonical Darboux symplectic form on adapted coordinates satisfies
`IsBlockCommutativeTwoForm`. -/
theorem adaptedDarboux_isBlockCommutative (n : ℕ) :
    IsBlockCommutativeTwoForm (adaptedDarbouxLinearForm n).constSmooth := by
  refine ⟨fun z u ↦ ?_, fun z u ↦ ?_⟩ <;>
  · rw [TauCeti.SymplecticForm.fromTangentSpace_constSmooth_apply]
    simp [adaptedDarbouxLinearForm]

/-- Everywhere rank-1 non-separable constraint $H(q_0, (q_1, p_1), p_0) = e^{q_1}(p_0 - p_1)$ on
Darboux $\mathbb{R}^4$. -/
noncomputable def nonSeparableRankOneH
    (z : ℝ × ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ℝ) : ℝ :=
  Real.exp (z.2.1.1 0) * (z.2.2 - z.2.1.2 0)

/-- Solved constraint graph $\varphi(q_0, (q_1, p_1)) = p_1$ of $H = e^{q_1}(p_0 - p_1) = 0$. -/
def nonSeparableGraphPhi (y : ℝ × ((Fin 1 → ℝ) × (Fin 1 → ℝ))) : ℝ :=
  y.2.2 0

/-- Coordinate unfolding of `nonSeparableGraphPhi`. -/
lemma nonSeparableGraphPhi_def :
    nonSeparableGraphPhi = fun y : ℝ × ((Fin 1 → ℝ) × (Fin 1 → ℝ)) ↦ y.2.2 0 := by rfl

/-- Hamiltonian vector field $X_H = -e^{q_1} \partial_{q_0} + e^{q_1} \partial_{q_1} +
e^{q_1}(p_0 - p_1) \partial_{p_1}$ of `nonSeparableRankOneH` for `adaptedDarbouxLinearForm 1`. -/
noncomputable def nonSeparableRankOneVec
    (z : ℝ × ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ℝ) :
    TangentSpace 𝓘(ℝ, ℝ × ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ℝ) z :=
  let e := Real.exp (z.2.1.1 0)
  (NormedSpace.fromTangentSpace z).symm
    (-e, (fun _ ↦ e, fun _ ↦ e * (z.2.2 - z.2.1.2 0)), 0)

private lemma hasFDerivAt_nonSeparableRankOneH
    (z : ℝ × ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ℝ) :
    HasFDerivAt nonSeparableRankOneH
      ((Real.exp (z.2.1.1 0) * (z.2.2 - z.2.1.2 0)) •
          ((ContinuousLinearMap.proj (0 : Fin 1)).comp
            ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp
              ((ContinuousLinearMap.fst ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ)) ℝ).comp
                (ContinuousLinearMap.snd ℝ ℝ (((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ℝ))))) +
        Real.exp (z.2.1.1 0) •
          (((ContinuousLinearMap.snd ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ)) ℝ).comp
              (ContinuousLinearMap.snd ℝ ℝ (((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ℝ))) -
            ((ContinuousLinearMap.proj (0 : Fin 1)).comp
              ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp
                ((ContinuousLinearMap.fst ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ)) ℝ).comp
                  (ContinuousLinearMap.snd ℝ ℝ (((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ℝ))))))) z := by
  let dq₁ : (ℝ × ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (0 : Fin 1)).comp
      ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp
        ((ContinuousLinearMap.fst ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ)) ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ℝ))))
  let dp₀' : (ℝ × ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ)) ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ℝ))
  let dp₁ : (ℝ × ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (0 : Fin 1)).comp
      ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp
        ((ContinuousLinearMap.fst ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ)) ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ℝ))))
  have he : HasFDerivAt (fun w : ℝ × ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ℝ ↦ Real.exp (w.2.1.1 0))
      (Real.exp (z.2.1.1 0) • dq₁) z :=
    dq₁.hasFDerivAt.exp
  have hsub : HasFDerivAt (fun w : ℝ × ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ℝ ↦ w.2.2 - w.2.1.2 0)
      (dp₀' - dp₁) z :=
    dp₀'.hasFDerivAt.sub dp₁.hasFDerivAt
  refine HasFDerivAt.congr_fderiv (he.fun_mul hsub) ?_
  rw [smul_smul, mul_comm (z.2.2 - z.2.1.2 0), add_comm]

/-- Counterexample to unseparated single-constraint symplecticity: on Darboux $\mathbb{R}^4$
(which is symplectic and block-commutative), the everywhere rank-1 constraint
$H = e^{q_1}(p_0 - p_1)$ has Hamiltonian vector field `nonSeparableRankOneVec` nowhere tangent to
$N$, yet $\mathcal{L}_{X_t}(\omega|_N) \neq 0$ for every $t \in \mathbb{R}$. -/
theorem nonSeparableRankOne_mlieDerivForm_ne_zero :
    let σ := (adaptedDarbouxLinearForm 1).constSmooth
    have hφ : ContDiff ℝ ∞ nonSeparableGraphPhi := by
      rw [nonSeparableGraphPhi_def]
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ)
        (0 : Fin 1)).contDiff.comp contDiff_snd).comp contDiff_snd
    σ.IsSymplectic ∧
    IsBlockCommutativeTwoForm σ ∧
    (∀ z, fderiv ℝ nonSeparableRankOneH z (0, 0, 1) ≠ 0) ∧
    (∀ y, nonSeparableRankOneH (constraintGraphEmbed nonSeparableGraphPhi y) = 0) ∧
    σ.IsHamiltonianVectorField nonSeparableRankOneH nonSeparableRankOneVec ∧
    (∀ x, (NormedSpace.fromTangentSpace (reducedSliceEmbed nonSeparableGraphPhi x)
      (nonSeparableRankOneVec (reducedSliceEmbed nonSeparableGraphPhi x))).1 ≠ 0) ∧
    ∀ t : ℝ, TauCeti.mlieDerivForm
      (projectedConstraintVec nonSeparableGraphPhi nonSeparableRankOneVec t)
      (reducedSliceForm nonSeparableGraphPhi hφ σ).1 ≠ 0 := by
  intro σ hφ
  refine ⟨TauCeti.SymplecticForm.isSymplectic_constSmooth _,
    adaptedDarboux_isBlockCommutative 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro z; rw [(hasFDerivAt_nonSeparableRankOneH z).fderiv]; simp [Real.exp_ne_zero]
  · intro y; simp [nonSeparableRankOneH, nonSeparableGraphPhi]
  · rw [TauCeti.SmoothTwoForm.isHamiltonianVectorField_iff]
    intro z v
    rw [TauCeti.SymplecticForm.fromTangentSpace_constSmooth_apply,
      TauCeti.mvfderiv_eq_fderiv_apply, (hasFDerivAt_nonSeparableRankOneH z).fderiv]
    conv_rhs => rw [← NormedSpace.fromTangentSpace_apply z v]
    set v₀ := NormedSpace.fromTangentSpace z v
    simp only [nonSeparableRankOneVec, ContinuousLinearEquiv.apply_symm_apply,
      adaptedDarbouxLinearForm, LinearMap.mk₂_apply, gupBilinForm_apply, Fin.sum_univ_one,
      Matrix.zero_apply, inv_one, one_pow, mul_zero, zero_mul, add_zero, add_apply, smul_apply,
      sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  · intro x; simp [nonSeparableRankOneVec, Real.exp_ne_zero]
  · intro t hLie
    set ωN := reducedSliceForm nonSeparableGraphPhi hφ σ
    set Xt := projectedConstraintVec nonSeparableGraphPhi nonSeparableRankOneVec t
    have hXt_fun : (fun x' ↦ (Xt x' : (Fin 1 → ℝ) × (Fin 1 → ℝ))) =
        fun x' : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
          (fun _ : Fin 1 ↦ Real.exp (x'.1 0), (0 : Fin 1 → ℝ)) := by
      funext x'
      simp only [Xt, projectedConstraintVec, nonSeparableRankOneVec, constraintGraphEmbed_apply]
      rw [ContinuousLinearEquiv.apply_symm_apply, NormedSpace.fromTangentSpace_symm_apply]
      simp [nonSeparableGraphPhi]; rfl
    have hXt_cont : ContDiff ℝ ∞
        (fun x' : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
          (fun _ : Fin 1 ↦ Real.exp (x'.1 0), (0 : Fin 1 → ℝ))) :=
      (contDiff_pi.mpr fun _ ↦
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).contDiff.comp
          contDiff_fst).exp).prodMk contDiff_const
    have hXt_mdiff : MDifferentiable 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ))
        𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)).tangent
        (fun x ↦ (Xt x :
          TangentBundle 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) ((Fin 1 → ℝ) × (Fin 1 → ℝ)))) := by
      intro x
      rw [TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt]
      change DifferentiableAt ℝ (fun x' ↦ (Xt x' : (Fin 1 → ℝ) × (Fin 1 → ℝ))) x
      rw [hXt_fun]
      exact hXt_cont.differentiable (by simp) x
    have hωN_closed : ωN.IsClosed :=
      (TauCeti.SymplecticForm.isClosed_constSmooth _).mpullback _ (contMDiff_reducedSliceEmbed hφ)
    rw [TauCeti.SmoothForm.mlieDerivForm_eq_mextDeriv_interior hXt_mdiff hωN_closed] at hLie
    let α : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) → ((Fin 1 → ℝ) × (Fin 1 → ℝ)) [⋀^Fin 1]→L[ℝ] ℝ :=
      TauCeti.RoughForm.interior Xt ωN.1
    let eq₁ : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (Pi.single 0 1, 0)
    let ep₁ : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (0, Pi.single 0 1)
    have hα_eval : ∀ (y w : (Fin 1 → ℝ) × (Fin 1 → ℝ)),
        α y (fun _ ↦ w) = -Real.exp (y.1 0) * w.2 0 := by
      intro y w
      have h1 : α y (fun _ ↦ w) =
          TauCeti.SmoothBundleForm.eval₂ ωN y (Xt y)
            ((NormedSpace.fromTangentSpace y).symm w) := by
        rw [TauCeti.SmoothBundleForm.eval₂_apply]
        change TauCeti.RoughForm.interior Xt ωN.1 y
          (fun _ ↦ (NormedSpace.fromTangentSpace y).symm w) = _
        rw [TauCeti.RoughForm.interior_apply]
        congr 1; funext i; fin_cases i <;> rfl
      rw [h1, reducedSliceForm_eval₂_eq_spatialBlock hφ (adaptedDarboux_isBlockCommutative 1)]
      simp only [evalSpatialBlock, TauCeti.SymplecticForm.fromTangentSpace_constSmooth_apply,
        ContinuousLinearEquiv.apply_symm_apply]
      rw [NormedSpace.fromTangentSpace_apply, congr_fun hXt_fun y]
      simp [adaptedDarbouxLinearForm]
    have hα_diff : DifferentiableAt ℝ α 0 := by
      have hXt_sm : ContMDiff 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ))
          𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)).tangent ∞
          (fun x ↦ (Xt x :
            TangentBundle 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) ((Fin 1 → ℝ) × (Fin 1 → ℝ)))) := by
        rw [contMDiff_vectorSpace_iff_contDiff]
        change ContDiff ℝ ∞ (fun x' ↦ (Xt x' : (Fin 1 → ℝ) × (Fin 1 → ℝ)))
        rw [hXt_fun]
        exact hXt_cont
      have hsm : TauCeti.IsSmoothForm 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) ∞ α :=
        ωN.isSmoothForm.interior hXt_sm
      exact (TauCeti.isSmoothForm_modelSpace_iff.mp hsm).differentiable (by simp) 0
    have hd0 : extDeriv α 0 ![eq₁, ep₁] = 0 := by
      rw [← TauCeti.mextDeriv_eq_extDeriv, hLie]; rfl
    rw [TauCeti.extDeriv_apply_pair_of_differentiableAt hα_diff eq₁ ep₁] at hd0
    have hf1 : (fun y ↦ α y (fun _ ↦ ep₁)) =
        fun y : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ -Real.exp (y.1 0) := by
      ext y
      simp [hα_eval, ep₁]
    have hf2 : (fun y ↦ α y (fun _ ↦ eq₁)) = fun _ ↦ (0 : ℝ) := by
      ext y
      simp [hα_eval, eq₁]
    rw [hf1, hf2, fderiv_const_apply, zero_apply, sub_zero] at hd0
    let dq₁ : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (0 : Fin 1)).comp
        (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))
    have hexp : HasFDerivAt (fun y : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ -Real.exp (y.1 0))
        (-dq₁) 0 := by
      simpa [dq₁] using (dq₁.hasFDerivAt (x := 0)).exp.fun_neg
    rw [hexp.fderiv] at hd0
    simp [dq₁, eq₁] at hd0

/-! ### Subsection 3.2: space-time noncommutativity breaks $\mathcal{L}_{X_t}\omega|_N = 0$ -/

/-- Skew-symmetric $2 \times 2$ matrix $\begin{pmatrix} 0 & l \\ -l & 0 \end{pmatrix}$ encoding
position-position noncommutativity $\{q_1, q_2\} = l$. -/
def bianchiSpatialMatrix (l : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 1 then l else if i = 1 ∧ j = 0 then -l else 0

/-- Entrywise evaluation of `bianchiSpatialMatrix`. -/
@[simp]
lemma bianchiSpatialMatrix_apply (l : ℝ) (i j : Fin 2) :
    bianchiSpatialMatrix l i j =
      if i = 0 ∧ j = 1 then l else if i = 1 ∧ j = 0 then -l else 0 := by rfl

/-- `bianchiSpatialMatrix` is skew-symmetric. -/
theorem bianchiSpatialMatrix_transpose (l : ℝ) :
    (bianchiSpatialMatrix l).transpose = -bianchiSpatialMatrix l := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bianchiSpatialMatrix]

/-- Constant-coefficient symplectic GUP two-form $\omega = dp_0 \wedge dq_0 + dp_1 \wedge dq_1 +
dp_0 \wedge dp_1$ on $T^*\mathbb{R}^2$ exhibiting space-time noncommutativity $\{q_0, q_1\} = 1$. -/
noncomputable def spacetimeNCAmbientForm :
    TauCeti.SmoothTwoForm 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
  (gupLinearSymplecticForm 2 1 (bianchiSpatialMatrix 1) one_ne_zero
    (bianchiSpatialMatrix_transpose 1)).constSmooth

/-- Separable cosmological constraint Hamiltonian $H = -p_0^2 + p_1^2 + e^{4 q_0}(4 + \sin q_1)$ on
$T^*\mathbb{R}^2$ with bounded positive potential $V(q_1) = 4 + \sin q_1 > 0$. -/
noncomputable def spacetimeNCHamiltonian (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  -(x.2 0) ^ 2 + (x.2 1) ^ 2 + Real.exp (4 * x.1 0) * (4 + Real.sin (x.1 1))

/-- Positive hyperboloid branch $p_0 = \sqrt{p_1^2 + e^{4 q_0}(4 + \sin q_1)} > 0$ for
`spacetimeNCHamiltonian`. -/
noncomputable def spacetimeNCSolvedP0 (t : ℝ) (z : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : ℝ :=
  Real.sqrt ((z.2 0) ^ 2 + Real.exp (4 * t) * (4 + Real.sin (z.1 0)))

/-- Embedding $\iota_N(q_1, p_1) = ((0, q_1), (\sqrt{p_1^2 + 4 + \sin q_1}, p_1))$ of the reduced
slice $N = S_+ \cap \{ q_0 = 0 \} \cong \mathbb{R}^2$ into $T^*\mathbb{R}^2$. -/
noncomputable def spacetimeNCReducedEmbed (z : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  (![0, z.1 0], ![spacetimeNCSolvedP0 0 z, z.2 0])

private lemma contDiff_spacetimeNCReducedEmbed :
    ContDiff ℝ ∞ spacetimeNCReducedEmbed := by
  let proj0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ)
    (0 : Fin 1)).contDiff (n := ∞)
  have hrad : ContDiff ℝ ∞
      (fun z : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
        (z.2 0) ^ 2 + Real.exp (4 * 0) * (4 + Real.sin (z.1 0))) :=
    ((proj0.comp contDiff_snd).pow 2).add
      (contDiff_const.mul (contDiff_const.add ((proj0.comp contDiff_fst).sin)))
  have hrad_ne : ∀ z : (Fin 1 → ℝ) × (Fin 1 → ℝ),
      (z.2 0) ^ 2 + Real.exp (4 * 0) * (4 + Real.sin (z.1 0)) ≠ 0 := by
    intro z
    have hsin : -1 ≤ Real.sin (z.1 0) := Real.neg_one_le_sin (z.1 0)
    have hsq : 0 ≤ (z.2 0) ^ 2 := sq_nonneg _
    simp only [mul_zero, Real.exp_zero, one_mul]
    linarith
  have hp₀ : ContDiff ℝ ∞ (spacetimeNCSolvedP0 0) := hrad.sqrt hrad_ne
  refine (contDiff_pi.mpr fun i ↦ ?_).prodMk (contDiff_pi.mpr fun i ↦ ?_) <;> fin_cases i
  · exact contDiff_const
  · exact proj0.comp contDiff_fst
  · exact hp₀
  · exact proj0.comp contDiff_snd

/-- Induced two-form $\omega|_N = \iota_N^* \omega$ on $N \cong \mathbb{R}^2$ for the space-time
noncommutative model. -/
noncomputable def spacetimeNCReducedForm :
    TauCeti.SmoothTwoForm 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) ((Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
  TauCeti.SmoothForm.mpullback spacetimeNCReducedEmbed
    contDiff_spacetimeNCReducedEmbed.contMDiff spacetimeNCAmbientForm

/-- Projected vector field $X_t = dF_t(X_H|_{S_+})$ on $N \cong \mathbb{R}^2$ for
`spacetimeNCHamiltonian` and `spacetimeNCAmbientForm`. -/
noncomputable def spacetimeNCProjectedVec (t : ℝ) (z : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    TangentSpace 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) z :=
  (NormedSpace.fromTangentSpace z).symm
    (fun _ ↦ -2 * z.2 0 + 4 * Real.exp (4 * t) * (4 + Real.sin (z.1 0)),
     fun _ ↦ Real.exp (4 * t) * Real.cos (z.1 0))

/-- Necessity of space-time commutativity $\{x^0, x^a\} = 0$ (Subsection 3.2): on $T^*\mathbb{R}^2$
with $\{q_0, q_1\} = 1 \neq 0$, even though `spacetimeNCAmbientForm` and `spacetimeNCReducedForm`
are globally symplectic and `spacetimeNCHamiltonian` is separable of cosmological form
$-p_0^2 + p_1^2 + e^{4 q_0} V(q_1)$ with $V > 0$, the reduced Lie derivative satisfies
$\mathcal{L}_{X_t}(\omega|_N) \neq 0$ for every $t \in \mathbb{R}$. -/
theorem spacetimeNoncomm_mlieDerivForm_ne_zero :
    spacetimeNCAmbientForm.IsSymplectic ∧
    (∀ x, gupPoissonBracket (fun _ ↦ 1) (fun _ ↦ bianchiSpatialMatrix 1)
      (fun y ↦ y.1 0) (fun y ↦ y.1 1) x = 1) ∧
    spacetimeNCReducedForm.IsSymplectic ∧
    (∀ z, spacetimeNCHamiltonian (spacetimeNCReducedEmbed z) = 0) ∧
    ∀ t : ℝ, TauCeti.mlieDerivForm (spacetimeNCProjectedVec t) spacetimeNCReducedForm.1 ≠ 0 := by
  have hrad_pos : ∀ z : (Fin 1 → ℝ) × (Fin 1 → ℝ),
      3 ≤ (z.2 0) ^ 2 + (4 + Real.sin (z.1 0)) := fun z ↦ by
    have := Real.neg_one_le_sin (z.1 0); have := sq_nonneg (z.2 0); linarith
  have hφ0_ge : ∀ z : (Fin 1 → ℝ) × (Fin 1 → ℝ), Real.sqrt 3 ≤ spacetimeNCSolvedP0 0 z := fun z ↦ by
    simp only [spacetimeNCSolvedP0, mul_zero, Real.exp_zero, one_mul]
    exact Real.sqrt_le_sqrt (hrad_pos z)
  have hφ0_pos : ∀ z : (Fin 1 → ℝ) × (Fin 1 → ℝ), 0 < spacetimeNCSolvedP0 0 z := fun z ↦
    lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) (hφ0_ge z)
  have hhasFDeriv_φ0 : ∀ z : (Fin 1 → ℝ) × (Fin 1 → ℝ),
      let dq₁ : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (0 : Fin 1)).comp
          (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))
      let dp₁ : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (0 : Fin 1)).comp
          (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))
      HasFDerivAt (spacetimeNCSolvedP0 0)
        ((1 / (2 * spacetimeNCSolvedP0 0 z)) •
          ((2 * z.2 0) • dp₁ + Real.cos (z.1 0) • dq₁)) z := by
    intro z dq₁ dp₁
    have h1 : HasFDerivAt (fun w : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
        (w.2 0) ^ 2 + Real.exp (4 * 0) * (4 + Real.sin (w.1 0)))
        ((2 * z.2 0) • dp₁ + Real.cos (z.1 0) • dq₁) z := by
      have hp : HasFDerivAt (fun w : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ (w.2 0) ^ 2)
          ((2 * z.2 0) • dp₁) z := by
        simpa [dp₁, sq, two_mul, add_smul] using dp₁.hasFDerivAt.fun_mul dp₁.hasFDerivAt
      have hq : HasFDerivAt
          (fun w : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ Real.exp (4 * 0) * (4 + Real.sin (w.1 0)))
          (Real.cos (z.1 0) • dq₁) z := by
        have hsin : HasFDerivAt (fun w : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ Real.sin (w.1 0))
            (Real.cos (z.1 0) • dq₁) z :=
          dq₁.hasFDerivAt.sin
        have hadd := (hasFDerivAt_const (4 : ℝ) z).fun_add hsin
        simpa using (hasFDerivAt_const (Real.exp (4 * 0)) z).fun_mul hadd
      exact hp.fun_add hq
    have hne : (z.2 0) ^ 2 + Real.exp (4 * 0) * (4 + Real.sin (z.1 0)) ≠ 0 := by
      simp only [mul_zero, Real.exp_zero, one_mul]
      linarith [hrad_pos z]
    exact h1.sqrt hne
  have heval_red : ∀ (z : (Fin 1 → ℝ) × (Fin 1 → ℝ))
      (u w : TangentSpace 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) z),
      TauCeti.SmoothBundleForm.eval₂ spacetimeNCReducedForm z u w =
        (1 - Real.cos (z.1 0) / (2 * spacetimeNCSolvedP0 0 z)) *
          (-(NormedSpace.fromTangentSpace z u).1 0 * (NormedSpace.fromTangentSpace z w).2 0 +
            (NormedSpace.fromTangentSpace z u).2 0 * (NormedSpace.fromTangentSpace z w).1 0) := by
    intro z u w
    rw [spacetimeNCReducedForm, TauCeti.SmoothForm.eval₂_mpullback, spacetimeNCAmbientForm]
    let dq₁ : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (0 : Fin 1)).comp
        (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))
    let dp₁ : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (0 : Fin 1)).comp
        (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))
    let dφ := (1 / (2 * spacetimeNCSolvedP0 0 z)) •
      ((2 * z.2 0) • dp₁ + Real.cos (z.1 0) • dq₁)
    have hemb : HasFDerivAt spacetimeNCReducedEmbed
        ((ContinuousLinearMap.pi ![0, dq₁]).prod (ContinuousLinearMap.pi ![dφ, dp₁])) z := by
      refine HasFDerivAt.prodMk (hasFDerivAt_pi.mpr fun i ↦ ?_) (hasFDerivAt_pi.mpr fun i ↦ ?_) <;>
        fin_cases i
      · exact hasFDerivAt_const 0 z
      · exact dq₁.hasFDerivAt
      · exact hhasFDeriv_φ0 z
      · exact dp₁.hasFDerivAt
    rw [TauCeti.SymplecticForm.eval₂_constSmooth_mfderiv_eq,
      TauCeti.mvfderiv_eq_fderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply, hemb.fderiv]
    set u₀ := NormedSpace.fromTangentSpace z u
    set w₀ := NormedSpace.fromTangentSpace z w
    change (gupLinearSymplecticForm 2 1 (bianchiSpatialMatrix 1) one_ne_zero
      (bianchiSpatialMatrix_transpose 1))
      (((ContinuousLinearMap.pi ![0, dq₁]).prod (ContinuousLinearMap.pi ![dφ, dp₁])) u₀)
      (((ContinuousLinearMap.pi ![0, dq₁]).prod (ContinuousLinearMap.pi ![dφ, dp₁])) w₀) = _
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [gupLinearSymplecticForm_apply, gupBilinForm_apply, Fin.sum_univ_two,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_apply, bianchiSpatialMatrix, Matrix.of_apply, and_self,
      ↓reduceIte, h10, Fin.zero_eq_one_iff, Nat.succ_succ_ne_one, and_false, false_and, inv_one,
      one_pow, dφ, dq₁, dp₁, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul]
    ring
  have hμ_ne : ∀ z : (Fin 1 → ℝ) × (Fin 1 → ℝ),
      1 - Real.cos (z.1 0) / (2 * spacetimeNCSolvedP0 0 z) ≠ 0 := by
    intro z
    have hcos : Real.cos (z.1 0) ≤ 1 := Real.cos_le_one (z.1 0)
    have h3 : (1 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hden : 0 < 2 * spacetimeNCSolvedP0 0 z := by linarith [hφ0_pos z]
    have hlt : Real.cos (z.1 0) / (2 * spacetimeNCSolvedP0 0 z) < 1 := by
      rw [div_lt_one hden]; linarith [hφ0_ge z]
    linarith
  refine ⟨TauCeti.SymplecticForm.isSymplectic_constSmooth _, ?_, ?_, ?_, ?_⟩
  · intro x; rw [gupPoissonBracket_q_q]; simp [bianchiSpatialMatrix]
  · refine ⟨(TauCeti.SymplecticForm.isClosed_constSmooth _).mpullback _
      contDiff_spacetimeNCReducedEmbed.contMDiff, ?_⟩
    rw [TauCeti.SmoothTwoForm.isNondegenerate_iff_separatingLeft]
    intro z v hv
    have h1 := hv ((NormedSpace.fromTangentSpace z).symm (0, Pi.single 0 1))
    have h2 := hv ((NormedSpace.fromTangentSpace z).symm (Pi.single 0 1, 0))
    rw [heval_red] at h1 h2
    simp only [ContinuousLinearEquiv.apply_symm_apply, Pi.zero_apply, Pi.single_eq_same,
      mul_one, mul_zero, add_zero, zero_add] at h1 h2
    have hv1 : (NormedSpace.fromTangentSpace z v).1 0 = 0 := by
      have h := (mul_eq_zero.mp h1).resolve_left (hμ_ne z); linarith
    have hv2 : (NormedSpace.fromTangentSpace z v).2 0 = 0 :=
      (mul_eq_zero.mp h2).resolve_left (hμ_ne z)
    apply (NormedSpace.fromTangentSpace z).injective
    rw [map_zero]
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
      fin_cases i <;> first | exact hv1 | exact hv2
  · intro z
    simp only [spacetimeNCHamiltonian, spacetimeNCReducedEmbed, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, Real.exp_zero, one_mul, spacetimeNCSolvedP0]
    have hnn : 0 ≤ (z.2 0) ^ 2 + (4 + Real.sin (z.1 0)) := by linarith [hrad_pos z]
    rw [Real.sq_sqrt hnn]
    ring
  · intro t hLie
    have hXt_cont : ContDiff ℝ ∞
        (fun z : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
          (fun _ : Fin 1 ↦ -2 * z.2 0 + 4 * Real.exp (4 * t) * (4 + Real.sin (z.1 0)),
           fun _ : Fin 1 ↦ Real.exp (4 * t) * Real.cos (z.1 0))) := by
      let dq₁ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)
      let dp₁ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)
      exact (contDiff_pi.mpr fun _ ↦
        (contDiff_const.mul (dp₁.contDiff.comp contDiff_snd)).add
          (contDiff_const.mul (contDiff_const.add
            ((dq₁.contDiff.comp contDiff_fst).sin)))).prodMk
        (contDiff_pi.mpr fun _ ↦
          contDiff_const.mul ((dq₁.contDiff.comp contDiff_fst).cos))
    have hXt_mdiff : MDifferentiable 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ))
        𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)).tangent
        (fun z ↦ (spacetimeNCProjectedVec t z :
          TangentBundle 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) ((Fin 1 → ℝ) × (Fin 1 → ℝ)))) := by
      intro z
      rw [TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt]
      exact hXt_cont.differentiable (by simp) z
    have hω_closed : spacetimeNCReducedForm.IsClosed :=
      (TauCeti.SymplecticForm.isClosed_constSmooth _).mpullback _
        contDiff_spacetimeNCReducedEmbed.contMDiff
    rw [TauCeti.SmoothForm.mlieDerivForm_eq_mextDeriv_interior hXt_mdiff hω_closed] at hLie
    let α : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) → ((Fin 1 → ℝ) × (Fin 1 → ℝ)) [⋀^Fin 1]→L[ℝ] ℝ :=
      TauCeti.RoughForm.interior (spacetimeNCProjectedVec t) spacetimeNCReducedForm.1
    let eq₁ : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (Pi.single 0 1, 0)
    let ep₁ : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (0, Pi.single 0 1)
    have hα_eval : ∀ (y w : (Fin 1 → ℝ) × (Fin 1 → ℝ)),
        α y (fun _ ↦ w) =
          (1 - Real.cos (y.1 0) / (2 * spacetimeNCSolvedP0 0 y)) *
            ((2 * y.2 0 - 4 * Real.exp (4 * t) * (4 + Real.sin (y.1 0))) * w.2 0 +
              Real.exp (4 * t) * Real.cos (y.1 0) * w.1 0) := by
      intro y w
      have h1 : α y (fun _ ↦ w) =
          TauCeti.SmoothBundleForm.eval₂ spacetimeNCReducedForm y
            (spacetimeNCProjectedVec t y) ((NormedSpace.fromTangentSpace y).symm w) := by
        rw [TauCeti.SmoothBundleForm.eval₂_apply]
        change TauCeti.RoughForm.interior (spacetimeNCProjectedVec t)
          spacetimeNCReducedForm.1 y (fun _ ↦ (NormedSpace.fromTangentSpace y).symm w) = _
        rw [TauCeti.RoughForm.interior_apply]
        congr 1; funext i; fin_cases i <;> rfl
      rw [h1, heval_red]
      simp only [spacetimeNCProjectedVec, ContinuousLinearEquiv.apply_symm_apply]
      ring
    have hα_diff : DifferentiableAt ℝ α 0 := by
      have hsm : TauCeti.IsSmoothForm 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) ∞ α :=
        spacetimeNCReducedForm.isSmoothForm.interior
          (contMDiff_vectorSpace_iff_contDiff.2 hXt_cont)
      exact (TauCeti.isSmoothForm_modelSpace_iff.mp hsm).differentiable (by simp) 0
    have hd0 : extDeriv α 0 ![eq₁, ep₁] = 0 := by rw [← TauCeti.mextDeriv_eq_extDeriv, hLie]; rfl
    rw [TauCeti.extDeriv_apply_pair_of_differentiableAt hα_diff eq₁ ep₁] at hd0
    have hrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hφ0_at_zero : spacetimeNCSolvedP0 0 0 = 2 := by simp [spacetimeNCSolvedP0, hrt4]
    have hd1 : fderiv ℝ (fun y ↦ α y (fun _ ↦ ep₁)) 0 eq₁ = -(7 / 2 : ℝ) * Real.exp (4 * t) := by
      have hline : HasDerivAt (fun s : ℝ ↦ α (s • eq₁) (fun _ ↦ ep₁))
          (-(7 / 2 : ℝ) * Real.exp (4 * t)) 0 := by
        have hfn : (fun s : ℝ ↦ α (s • eq₁) (fun _ ↦ ep₁)) =
            fun s : ℝ ↦ (1 - Real.cos s * (2 * Real.sqrt (4 + Real.sin s))⁻¹) *
              (-4 * Real.exp (4 * t) * (4 + Real.sin s)) := by
          ext s; rw [hα_eval]; simp [eq₁, ep₁, spacetimeNCSolvedP0, div_eq_mul_inv]
        rw [hfn]
        have hsq : HasDerivAt (fun s : ℝ ↦ Real.sqrt (4 + Real.sin s)) (1 / 4) 0 := by
          have hs1 : HasDerivAt (fun s : ℝ ↦ 4 + Real.sin s) (Real.cos 0) 0 := by
            simpa using (hasDerivAt_const (0 : ℝ) (4 : ℝ)).fun_add (Real.hasDerivAt_sin 0)
          refine (hs1.sqrt (by norm_num [Real.sin_zero])).congr_deriv ?_
          simp [hrt4]; norm_num
        have h2sq :
            HasDerivAt (fun s : ℝ ↦ (2 * Real.sqrt (4 + Real.sin s))⁻¹) (-(1 / 32 : ℝ)) 0 := by
          have hm : HasDerivAt (fun s : ℝ ↦ 2 * Real.sqrt (4 + Real.sin s))
              (2 * (1 / 4 : ℝ)) 0 := by
            simpa using (hasDerivAt_const (0 : ℝ) (2 : ℝ)).fun_mul hsq
          refine (hm.inv (by norm_num [Real.sin_zero, hrt4])).congr_deriv ?_
          simp [hrt4]; norm_num
        have hμ : HasDerivAt (fun s : ℝ ↦ 1 - Real.cos s * (2 * Real.sqrt (4 + Real.sin s))⁻¹)
            (1 / 32 : ℝ) 0 := by
          have hc := (Real.hasDerivAt_cos 0).fun_mul h2sq
          refine ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub hc).congr_deriv ?_
          simp [hrt4]
        have hB : HasDerivAt (fun s : ℝ ↦ -4 * Real.exp (4 * t) * (4 + Real.sin s))
            (-4 * Real.exp (4 * t)) 0 := by
          have hs1 : HasDerivAt (fun s : ℝ ↦ 4 + Real.sin s) 1 0 := by
            simpa [Real.cos_zero] using
              (hasDerivAt_const (0 : ℝ) (4 : ℝ)).fun_add (Real.hasDerivAt_sin 0)
          refine ((hasDerivAt_const (0 : ℝ) (-4 * Real.exp (4 * t))).fun_mul hs1).congr_deriv ?_
          ring
        refine (hμ.fun_mul hB).congr_deriv ?_
        simp [hrt4]; ring
      have hdiff1 : DifferentiableAt ℝ (fun y ↦ α y (fun _ ↦ ep₁)) 0 :=
        ((ContinuousAlternatingMap.apply ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ)) ℝ
          (fun _ : Fin 1 ↦ ep₁)).hasFDerivAt.comp (0 : (Fin 1 → ℝ) × (Fin 1 → ℝ))
          hα_diff.hasFDerivAt).differentiableAt
      have hemb1 : HasDerivAt (fun s : ℝ ↦ s • eq₁) eq₁ 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const eq₁
      have hdiff1' : HasFDerivAt (fun y ↦ α y (fun _ ↦ ep₁))
          (fderiv ℝ (fun y ↦ α y (fun _ ↦ ep₁)) 0) ((0 : ℝ) • eq₁) := by
        rw [zero_smul]; exact hdiff1.hasFDerivAt
      have hcomp1 := hdiff1'.comp_hasDerivAt (0 : ℝ) hemb1
      change HasDerivAt (fun s : ℝ ↦ α (s • eq₁) (fun _ ↦ ep₁))
        (fderiv ℝ (fun y ↦ α y (fun _ ↦ ep₁)) 0 eq₁) 0 at hcomp1
      exact hcomp1.unique hline
    have hd2 : fderiv ℝ (fun y ↦ α y (fun _ ↦ eq₁)) 0 ep₁ = 0 := by
      have hline : HasDerivAt (fun s : ℝ ↦ α (s • ep₁) (fun _ ↦ eq₁)) 0 0 := by
        have hfn : (fun s : ℝ ↦ α (s • ep₁) (fun _ ↦ eq₁)) =
            fun s : ℝ ↦ (1 - (2 * Real.sqrt (s ^ 2 + 4))⁻¹) * Real.exp (4 * t) := by
          ext s; rw [hα_eval]; simp [eq₁, ep₁, spacetimeNCSolvedP0, div_eq_mul_inv]
        rw [hfn]
        have hs1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 4) 0 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).fun_add (hasDerivAt_const (0 : ℝ) (4 : ℝ))
        have hsq : HasDerivAt (fun s : ℝ ↦ Real.sqrt (s ^ 2 + 4)) 0 0 := by
          simpa using hs1.sqrt (by norm_num : (0 : ℝ) ^ 2 + 4 ≠ 0)
        have h2sq : HasDerivAt (fun s : ℝ ↦ (2 * Real.sqrt (s ^ 2 + 4))⁻¹) 0 0 := by
          have hm : HasDerivAt (fun s : ℝ ↦ 2 * Real.sqrt (s ^ 2 + 4)) 0 0 := by
            simpa using (hasDerivAt_const (0 : ℝ) (2 : ℝ)).fun_mul hsq
          refine (hm.inv (by norm_num [hrt4])).congr_deriv ?_; simp
        have hμ : HasDerivAt (fun s : ℝ ↦ 1 - (2 * Real.sqrt (s ^ 2 + 4))⁻¹) 0 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub h2sq
        simpa using hμ.fun_mul (hasDerivAt_const (0 : ℝ) (Real.exp (4 * t)))
      have hdiff2 : DifferentiableAt ℝ (fun y ↦ α y (fun _ ↦ eq₁)) 0 :=
        ((ContinuousAlternatingMap.apply ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ)) ℝ
          (fun _ : Fin 1 ↦ eq₁)).hasFDerivAt.comp (0 : (Fin 1 → ℝ) × (Fin 1 → ℝ))
          hα_diff.hasFDerivAt).differentiableAt
      have hemb2 : HasDerivAt (fun s : ℝ ↦ s • ep₁) ep₁ 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const ep₁
      have hdiff2' : HasFDerivAt (fun y ↦ α y (fun _ ↦ eq₁))
          (fderiv ℝ (fun y ↦ α y (fun _ ↦ eq₁)) 0) ((0 : ℝ) • ep₁) := by
        rw [zero_smul]; exact hdiff2.hasFDerivAt
      have hcomp2 := hdiff2'.comp_hasDerivAt (0 : ℝ) hemb2
      change HasDerivAt (fun s : ℝ ↦ α (s • ep₁) (fun _ ↦ eq₁))
        (fderiv ℝ (fun y ↦ α y (fun _ ↦ eq₁)) 0 ep₁) 0 at hcomp2
      exact hcomp2.unique hline
    rw [hd1, hd2, sub_zero] at hd0
    have hexp_pos : 0 < Real.exp (4 * t) := Real.exp_pos _
    linarith

end Papers.arxiv_2511_20440

end
