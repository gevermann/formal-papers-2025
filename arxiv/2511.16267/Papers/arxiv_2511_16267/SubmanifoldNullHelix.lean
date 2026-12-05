module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatma Almaz, "On the invariant trajectories
   of lightlike paths near central potential singularities in semi-Riemannian manifolds of index
   2", arXiv:2511.16267, https://arxiv.org/abs/2511.16267. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16267.LocalNullHelix
public import Papers.arxiv_2511_16267.SubmanifoldCovDerivs

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Semi-Riemannian Submanifolds and Null Helices (Theorem 3.2)

Formalization of Section 3 (**Theorem 3.2**, Eqs. 3.20–3.39) of `arXiv:2511.16267`:
a 3D semi-Riemannian submanifold of index `2` in a semi-Riemannian manifold `(M', g')` that
preserves local null helices is totally geodesic (`IsTotallyGeodesic f g g'`), with the totally
umbilical specialization derived as a corollary.

## Source correspondence

* `Special_Curves_in_Lightlike_Cone_5-Space.tex`
  (`arXiv:2511.16267`), Section 3, Theorem 3.2 and Eqs. (3.20)–(3.39) (lines 551–798).

## Formalization notes

The source presentation of Theorem 3.2 in
`Special_Curves_in_Lightlike_Cone_5-Space.tex` contains the
following discrepancies, handled faithfully here:
* **Ambient signature (`.tex:553`)**: The theorem statement writes
  `"an Riemannian manifold \tilde{M}"`, which admits no semi-Riemannian isometric immersion from
  a 3D index-`2` manifold (`not_isSemiRiemannianIsometricImmersion_of_riemannian`). Lean
  generalizes the ambient space to any smooth semi-Riemannian manifold `(M', g')`.
* **Eq. (3.29) (`.tex:649-650`)**: Omits `B` in
  `\tilde{\nabla}_\zeta(\zeta, \nabla_\zeta \zeta, \zeta)` (intended as
  `\tilde{\nabla} B(\zeta, \nabla_\zeta \zeta, \zeta)`).
* **Eq. (3.32) (`.tex:688`)**: Writes `6 h k₁ B(\xi_i, \xi_k)` instead of
  `10 h k₁ B(\xi_i, \xi_k)`; Lean uses the true expansion (`10 * h * k₁`) from Eq. (3.31).
* **Eq. (3.36) (`.tex:738`)**: Writes `-64 B(\xi_i, A^{B(\xi_i,\xi_i)}(\xi_i))` instead of
  `-16 B(\xi_i, A^{B(\xi_i,\xi_i)}(\xi_i))` (the quartic scaling factor under `ξᵢ ↦ 2 ξᵢ`); Lean
  uses the factor `16` in `eq337_of_eq335`.
* **Extra proof assumptions (`.tex:754-796`)**: The proof assumes total umbilicity and
  parallel mean curvature (`\nabla^\perp H = 0`), absent from Theorem 3.2's statement
  (`L551-557`). Lean proves Theorem 3.2 unconditionally without these extra assumptions
  (`isTotallyGeodesic_of_nullHelix_preserved`) and derives the totally umbilical specialization
  (`isTotallyGeodesic_of_isTotallyUmbilical_of_nullHelix_preserved`) as a corollary.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold QuadraticForm Set
  TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2511_16267

section Helpers

private lemma contMDiff_of_isometry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M'] {f : M → M'}
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {g' : ContMDiffNondegenerateMetric (I := I') (M := M')}
    (hf : IsSemiRiemannianIsometricImmersion g g' f) : ContMDiff I I' ∞ f :=
  ((isSemiRiemannianIsometricImmersion_def g g' f).mp hf).1

private lemma contMDiffAt_add_section {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*}
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M'] {ψ : ℝ → M'}
    {Z₁ Z₂ : ∀ r : ℝ, TangentSpace I' (ψ r)} {t₀ : ℝ}
    (hZ₁ : ContMDiffAt 𝓘(ℝ, ℝ) (I'.prod 𝓘(ℝ, E')) ∞
      (fun r ↦ TotalSpace.mk' E' (ψ r) (Z₁ r)) t₀)
    (hZ₂ : ContMDiffAt 𝓘(ℝ, ℝ) (I'.prod 𝓘(ℝ, E')) ∞
      (fun r ↦ TotalSpace.mk' E' (ψ r) (Z₂ r)) t₀) :
    ContMDiffAt 𝓘(ℝ, ℝ) (I'.prod 𝓘(ℝ, E')) ∞
      (fun r ↦ TotalSpace.mk' E' (ψ r) (Z₁ r + Z₂ r)) t₀ := by
  let e' := trivializationAt E' (TangentSpace I') (ψ t₀)
  have ht₀ : ψ t₀ ∈ e'.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have h1 := (e'.contMDiffAt_iff (f := fun r ↦ TotalSpace.mk' E' (ψ r) (Z₁ r))
    ((e'.coe_mem_source).2 ht₀)).mp hZ₁
  have h2 := (e'.contMDiffAt_iff (f := fun r ↦ TotalSpace.mk' E' (ψ r) (Z₂ r))
    ((e'.coe_mem_source).2 ht₀)).mp hZ₂
  rw [e'.contMDiffAt_iff (f := fun r ↦ TotalSpace.mk' E' (ψ r) (Z₁ r + Z₂ r))
    ((e'.coe_mem_source).2 ht₀)]
  refine ⟨h1.1, (h1.2.add h2.2).congr_of_eventuallyEq ?_⟩
  filter_upwards [h1.1.continuousAt.preimage_mem_nhds (e'.open_baseSet.mem_nhds ht₀)] with r hr
  simp only [Pi.add_apply, ← e'.continuousLinearMapAt_apply_of_mem (R := ℝ) hr, map_add]

private lemma contMDiffOn_mfderiv_alongCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M'] {f : M → M'}
    (hf : ContMDiff I I' ∞ f) {s : Set ℝ} (hs : IsOpen s) {γ : ℝ → M}
    {V : ∀ r : ℝ, TangentSpace I (γ r)}
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (V r)) s) :
    ContMDiffOn 𝓘(ℝ, ℝ) (I'.prod 𝓘(ℝ, E')) ∞
      (fun r ↦ TotalSpace.mk' E' (f (γ r)) (mfderiv I I' f (γ r) (V r))) s := fun r hr ↦
  ((hf.contMDiffAt.contMDiffAt_tangentMap (X := TotalSpace.mk' E (γ r) _) le_rfl).comp r
    ((hV r hr).contMDiffAt (hs.mem_nhds hr))).contMDiffWithinAt

end Helpers

/-! ### 3. Theorem 3.2: Submanifolds Preserving Null Helices in $M^3_2$ -/

section Theorem32

section ThirdOrderDef

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']

/-- **Equation (3.21)**: `∇̃_ζ' ∇̃_ζ' ∇̃_ζ' ζ' = K • ∇̃_ζ' ζ'` on `s`. -/
@[expose] def IsThirdOrderNullHelixOn [FiniteDimensional ℝ E']
    (g' : ContMDiffNondegenerateMetric (I := I') (M := M'))
    (γ' : ℝ → M') (s : Set ℝ) (K : ℝ) : Prop :=
  ∀ t ∈ s,
    alongCurve g'.leviCivitaConnection γ'
        (alongCurve g'.leviCivitaConnection γ'
          (alongCurve g'.leviCivitaConnection γ' (curveVelocity I' γ'))) t =
      K • alongCurve g'.leviCivitaConnection γ' (curveVelocity I' γ') t

/-- Global version of `IsThirdOrderNullHelixOn` on `ℝ`. -/
@[expose] def IsThirdOrderNullHelix [FiniteDimensional ℝ E']
    (g' : ContMDiffNondegenerateMetric (I := I') (M := M'))
    (γ' : ℝ → M') (K : ℝ) : Prop :=
  ∀ t : ℝ,
    alongCurve g'.leviCivitaConnection γ'
        (alongCurve g'.leviCivitaConnection γ'
          (alongCurve g'.leviCivitaConnection γ' (curveVelocity I' γ'))) t =
      K • alongCurve g'.leviCivitaConnection γ' (curveVelocity I' γ') t

/-- Any 3D null helix `IsNullHelix3DOn g' γ' s H' K₁' K₂'` on an open set `s` satisfies
`IsThirdOrderNullHelixOn g' γ' s (H' ^ 2 + 2 * K₁' * K₂')` (Theorem 3.1, Eq. 3.2). -/
theorem isThirdOrderNullHelixOn_of_isNullHelix3DOn [FiniteDimensional ℝ E']
    {g' : ContMDiffNondegenerateMetric (I := I') (M := M')} {γ' : ℝ → M'} {s : Set ℝ}
    (hs : IsOpen s) {H' K₁' K₂' : ℝ} (hγ' : IsNullHelix3DOn g' γ' s H' K₁' K₂') :
    IsThirdOrderNullHelixOn g' γ' s (H' ^ 2 + 2 * K₁' * K₂') := by
  obtain ⟨hnull, N', W', hN', hW', _, hfrenet⟩ := hγ'
  intro t ht
  exact alongCurve_three_zeta_of_nullFrenet3DOn hs ht
    (fun r hr ↦ differentiableAt_sectionCoord_curveVelocityOn hs hr hnull.1)
    (differentiableAt_sectionCoord_of_contMDiffOn hs ht hN')
    (fun r hr ↦ differentiableAt_sectionCoord_of_contMDiffOn hs hr hW') hfrenet

end ThirdOrderDef

section Eq337Sec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- **Equation (3.37)**: Combination eliminating degree-4 terms from `eq335Expr`. -/
@[expose] def eq337Expr (f : M → M')
    (B : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I' (f x))
    (DB : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I' (f x))
    (Q : M) (h k₁ : ℝ) (uᵢ uⱼ uₖ : TangentSpace I Q) : TangentSpace I' (f Q) :=
  (360 * k₁ ^ 2) • B Q uᵢ uⱼ + (270 * k₁ ^ 2) • B Q uₖ uₖ - (384 * h) • DB Q uᵢ uᵢ uᵢ

/-- **Theorem 3.2, Equation (3.38)**: Parity in `(uᵢ, uⱼ) ↦ (-uᵢ, -uⱼ)` on `eq337Expr` yields
`4 B_Q(ξᵢ, ξⱼ) + 3 B_Q(ξₖ, ξₖ) = 0`. -/
theorem four_secondFF_add_three_secondFF_eq_zero {f : M → M'}
    {B : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I' (f x)}
    {DB : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I' (f x)}
    {Q : M} {h k₁ : ℝ} (hk₁ : k₁ ≠ 0) {ξᵢ ξⱼ ξₖ : TangentSpace I Q}
    (hpos : eq337Expr f B DB Q h k₁ ξᵢ ξⱼ ξₖ = 0)
    (hneg : eq337Expr f B DB Q h k₁ (-ξᵢ) (-ξⱼ) ξₖ = 0) :
    (4 : ℝ) • B Q ξᵢ ξⱼ + (3 : ℝ) • B Q ξₖ ξₖ = 0 := by
  have hsum : eq337Expr f B DB Q h k₁ ξᵢ ξⱼ ξₖ +
      eq337Expr f B DB Q h k₁ (-ξᵢ) (-ξⱼ) ξₖ = 0 := by rw [hpos, hneg, add_zero]
  simp only [eq337Expr, map_neg, LinearMap.neg_apply, neg_neg, smul_neg] at hsum
  have hfac : (180 * k₁ ^ 2) • ((4 : ℝ) • B Q ξᵢ ξⱼ + (3 : ℝ) • B Q ξₖ ξₖ) = 0 := by
    rw [← hsum]; simp only [smul_add, smul_smul]; module
  exact (smul_eq_zero.mp hfac).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hk₁))

end Eq337Sec

section AlgebraicCore

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

private lemma bilinear_vanish_on_null_frame
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {Q : M}
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    (T : TangentSpace I Q →ₗ[ℝ] TangentSpace I Q →ₗ[ℝ] W)
    (hTsymm : ∀ u v : TangentSpace I Q, T u v = T v u)
    (heq : ∀ uᵢ uⱼ uₖ : TangentSpace I Q, IsPointwiseNullFrenetFrame3D g Q uᵢ uⱼ uₖ →
      (4 : ℝ) • T uᵢ uⱼ + (3 : ℝ) • T uₖ uₖ = 0)
    {ξᵢ ξⱼ ξₖ : TangentSpace I Q} (hframe : IsPointwiseNullFrenetFrame3D g Q ξᵢ ξⱼ ξₖ) :
    T ξᵢ ξᵢ = 0 ∧ T ξⱼ ξⱼ = 0 ∧ T ξᵢ ξₖ = 0 ∧ T ξⱼ ξₖ = 0 ∧
      (4 : ℝ) • T ξᵢ ξⱼ + (3 : ℝ) • T ξₖ ξₖ = 0 := by
  have hsub : ∀ a b c : TangentSpace I Q,
      IsPointwiseNullFrenetFrame3D g Q a b c → T b b = 0 ∧ T b c = 0 := by
    intro a b c ⟨haa, hbb, hab, hcc, hac, hbc⟩
    have hba : g Q b a = 1 := (g.apply_comm Q b a).trans hab
    have hca : g Q c a = 0 := (g.apply_comm Q c a).trans hac
    have hcb : g Q c b = 0 := (g.apply_comm Q c b).trans hbc
    let uᵢ : ℝ → TangentSpace I Q := fun t ↦ a + t • c + (t ^ 2 / 2) • b
    let uₖ : ℝ → TangentSpace I Q := fun t ↦ c + t • b
    have hft : ∀ t : ℝ, IsPointwiseNullFrenetFrame3D g Q (uᵢ t) b (uₖ t) := fun t ↦ by
      refine ⟨?_, hbb, ?_, ?_, ?_, ?_⟩ <;>
        (simp only [uᵢ, uₖ, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
          haa, hbb, hab, hcc, hac, hbc, hba, hca, hcb]; ring)
    have hΦ_eq : ∀ t : ℝ, (4 : ℝ) • T (uᵢ t) b + (3 : ℝ) • T (uₖ t) (uₖ t) =
        ((4 : ℝ) • T a b + (3 : ℝ) • T c c) + (10 * t) • T b c + (5 * t ^ 2) • T b b := fun t ↦ by
      simp only [uᵢ, uₖ, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        hTsymm c b, smul_add, smul_smul]; module
    have hΦ0 := heq (uᵢ 0) b (uₖ 0) (hft 0)
    have hΦ1 := heq (uᵢ 1) b (uₖ 1) (hft 1)
    have hΦm1 := heq (uᵢ (-1)) b (uₖ (-1)) (hft (-1))
    have h20 : (20 : ℝ) • T b c = 0 := by
      have hd := congrArg₂ (· - ·) hΦ1 hΦm1
      rw [sub_zero, hΦ_eq 1, hΦ_eq (-1)] at hd
      calc (20 : ℝ) • T b c = _ := by module
        _ = 0 := hd
    have h10 : (10 : ℝ) • T b b = 0 := by
      have hs := congrArg₂ (· - ·) (congrArg₂ (· + ·) hΦ1 hΦm1) (congrArg ((2 : ℝ) • ·) hΦ0)
      rw [add_zero, smul_zero, sub_zero, hΦ_eq 1, hΦ_eq (-1), hΦ_eq 0] at hs
      calc (10 : ℝ) • T b b = _ := by module
        _ = 0 := hs
    exact ⟨(smul_eq_zero.mp h10).resolve_left (by norm_num),
      (smul_eq_zero.mp h20).resolve_left (by norm_num)⟩
  obtain ⟨hjj, hjk⟩ := hsub ξᵢ ξⱼ ξₖ hframe
  have hswap : IsPointwiseNullFrenetFrame3D g Q ξⱼ ξᵢ ξₖ := by
    obtain ⟨hii, hjj', hij, hkk, hik, hjk'⟩ := hframe
    exact ⟨hjj', hii, (g.apply_comm Q ξⱼ ξᵢ).trans hij, hkk, hjk', hik⟩
  obtain ⟨hii, hik⟩ := hsub ξⱼ ξᵢ ξₖ hswap
  exact ⟨hii, hjj, hik, hjk, heq ξᵢ ξⱼ ξₖ hframe⟩

private lemma frame_of_basis_indices
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {Q : M}
    {ι : Type*} [DecidableEq ι] (e : (ι → ℝ) ≃ₗ[ℝ] TangentSpace I Q)
    {ia ib ic : ι} (hab : ia ≠ ib) (hac : ia ≠ ic) (hbc : ib ≠ ic)
    (hg_coord : ∀ u v, g Q (e u) (e v) = -(u ia * v ia) - u ib * v ib + u ic * v ic) :
    let s2 : ℝ := 1 / Real.sqrt 2
    IsPointwiseNullFrenetFrame3D g Q
      (e (s2 • Pi.single ic 1 + s2 • Pi.single ia 1))
      (e (s2 • Pi.single ic 1 - s2 • Pi.single ia 1)) (e (Pi.single ib 1)) := by
  intro s2
  have hs2_sq : s2 ^ 2 = 1 / 2 := by
    simp only [s2, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [hg_coord]
     simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
       hab, hab.symm, hac, hac.symm, hbc, hbc.symm, ↓reduceIte]
     ring_nf)
  simp only [hs2_sq]; norm_num

/-- **Algebraic core of Theorem 3.2**: In a `3`-dimensional semi-Riemannian tangent space `T_Q M`
of index `2`, any symmetric bilinear map `T : T_Q M →ₗ[ℝ] T_Q M →ₗ[ℝ] W` satisfying
`4 T(ξᵢ, ξⱼ) + 3 T(ξₖ, ξₖ) = 0` on every pointwise 3D null Frenet frame `(ξᵢ, ξⱼ, ξₖ)` vanishes
identically (`T = 0`). -/
theorem bilinear_eq_zero_of_four_add_three_eq_zero
    (hdim : Module.finrank ℝ E = 3) {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {Q : M}
    (hindex : (g.signature Q).2 = 2) {W : Type*} [AddCommGroup W] [Module ℝ W]
    (T : TangentSpace I Q →ₗ[ℝ] TangentSpace I Q →ₗ[ℝ] W)
    (hTsymm : ∀ u v : TangentSpace I Q, T u v = T v u)
    (heq : ∀ ξᵢ ξⱼ ξₖ : TangentSpace I Q, IsPointwiseNullFrenetFrame3D g Q ξᵢ ξⱼ ξₖ →
      (4 : ℝ) • T ξᵢ ξⱼ + (3 : ℝ) • T ξₖ ξₖ = 0) :
    ∀ u v : TangentSpace I Q, T u v = 0 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  let q : QuadraticForm ℝ (TangentSpace I Q) := (g Q).toBilinForm.toQuadraticMap
  have hq_nd : q.Nondegenerate :=
    (g.nondegenerate Q).toQuadraticMap (LinearMap.BilinForm.isSymm_iff_flip.mp (g.symm Q))
  have hsig : sigNeg q = 2 := by simpa [q, g.signature_snd Q] using hindex
  obtain ⟨e⟩ := QuadraticForm.equivalent_weightedSumSquares_ite_lt_sigNeg q hq_nd
  have hdimT : Module.finrank ℝ (TangentSpace I Q) = 3 := hdim
  let w : Fin (Module.finrank ℝ (TangentSpace I Q)) → ℝ :=
    fun i ↦ if i.val < sigNeg q then (-1 : ℝ) else 1
  let qw := QuadraticMap.weightedSumSquares ℝ w
  have hg_polar : ∀ u v : TangentSpace I Q,
      g Q u v = (1 / 2 : ℝ) * (q (u + v) - q u - q v) := fun u v ↦ by
    have h1 : q (u + v) = g Q (u + v) (u + v) := rfl
    have h2 : q u = g Q u u := rfl; have h3 : q v = g Q v v := rfl
    rw [h1, h2, h3]; simp only [map_add, add_apply, g.apply_comm Q v u]; ring
  let i0 : Fin (Module.finrank ℝ (TangentSpace I Q)) := ⟨0, by omega⟩
  let i1 : Fin (Module.finrank ℝ (TangentSpace I Q)) := ⟨1, by omega⟩
  let i2 : Fin (Module.finrank ℝ (TangentSpace I Q)) := ⟨2, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [Fin.ext_iff, i0, i1]
  have hi02 : i0 ≠ i2 := by simp [Fin.ext_iff, i0, i2]
  have hi12 : i1 ≠ i2 := by simp [Fin.ext_iff, i1, i2]
  have huniv : (Finset.univ : Finset (Fin (Module.finrank ℝ (TangentSpace I Q)))) =
      {i0, i1, i2} := by
    ext ⟨v, hv⟩; have hv3 : v < 3 := hdimT ▸ hv
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      i0, i1, i2, true_iff]; omega
  have hqw : ∀ x, qw x = -(x i0) ^ 2 - (x i1) ^ 2 + (x i2) ^ 2 := fun x ↦ by
    simp only [qw, QuadraticMap.weightedSumSquares_apply, huniv, Finset.sum_insert,
      Finset.mem_insert, Finset.mem_singleton, hi01, hi02, hi12, or_self, not_false_eq_true,
      Finset.sum_singleton]
    have hw0 : w i0 = -1 := by simp [w, i0, hsig]
    have hw1 : w i1 = -1 := by simp [w, i1, hsig]
    have hw2 : w i2 = 1 := by simp [w, i2, hsig]
    rw [hw0, hw1, hw2]; ring
  have hg_coord : ∀ u v,
      g Q (e.symm u) (e.symm v) = -(u i0 * v i0) - u i1 * v i1 + u i2 * v i2 := fun u v ↦ by
    rw [hg_polar, ← map_add, e.symm.map_app, e.symm.map_app, e.symm.map_app, hqw, hqw, hqw]
    simp only [Pi.add_apply]; ring
  have hg_swap : ∀ u v,
      g Q (e.symm u) (e.symm v) = -(u i1 * v i1) - u i0 * v i0 + u i2 * v i2 := fun u v ↦ by
    rw [hg_coord]; ring
  let s2 : ℝ := 1 / Real.sqrt 2
  have hs2_sq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let b0 : Fin (Module.finrank ℝ (TangentSpace I Q)) → ℝ := Pi.single i0 1
  let b1 : Fin (Module.finrank ℝ (TangentSpace I Q)) → ℝ := Pi.single i1 1
  let b2 : Fin (Module.finrank ℝ (TangentSpace I Q)) → ℝ := Pi.single i2 1
  let e₀ := e.symm b0; let e₁ := e.symm b1; let e₂ := e.symm b2
  obtain ⟨h1_ii, h1_jj, h1_ik, _, h1_43⟩ := bilinear_vanish_on_null_frame T hTsymm heq
    (frame_of_basis_indices e.toLinearEquiv.symm hi01 hi02 hi12 hg_coord)
  obtain ⟨h2_ii, h2_jj, _, _, _⟩ := bilinear_vanish_on_null_frame T hTsymm heq
    (frame_of_basis_indices e.toLinearEquiv.symm hi01.symm hi12 hi02 hg_swap)
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_add, smul_sub, smul_smul, ← sq, hs2_sq]
    at h1_ii h1_jj h1_ik h1_43 h2_ii h2_jj
  change (1 / 2 : ℝ) • T e₂ e₂ + (1 / 2 : ℝ) • T e₀ e₂ +
      ((1 / 2 : ℝ) • T e₂ e₀ + (1 / 2 : ℝ) • T e₀ e₀) = 0 at h1_ii
  change (1 / 2 : ℝ) • T e₂ e₂ - (1 / 2 : ℝ) • T e₀ e₂ -
      ((1 / 2 : ℝ) • T e₂ e₀ - (1 / 2 : ℝ) • T e₀ e₀) = 0 at h1_jj
  change s2 • T e₂ e₁ + s2 • T e₀ e₁ = 0 at h1_ik
  change (4 * (1 / 2 : ℝ)) • T e₂ e₂ + (4 * (1 / 2 : ℝ)) • T e₀ e₂ -
      ((4 * (1 / 2 : ℝ)) • T e₂ e₀ + (4 * (1 / 2 : ℝ)) • T e₀ e₀) +
      (3 : ℝ) • T e₁ e₁ = 0 at h1_43
  change (1 / 2 : ℝ) • T e₂ e₂ + (1 / 2 : ℝ) • T e₁ e₂ +
      ((1 / 2 : ℝ) • T e₂ e₁ + (1 / 2 : ℝ) • T e₁ e₁) = 0 at h2_ii
  change (1 / 2 : ℝ) • T e₂ e₂ - (1 / 2 : ℝ) • T e₁ e₂ -
      ((1 / 2 : ℝ) • T e₂ e₁ - (1 / 2 : ℝ) • T e₁ e₁) = 0 at h2_jj
  have hpair : ∀ a b : TangentSpace I Q, T a b = T b a →
      ((1 / 2 : ℝ) • T a a + (1 / 2 : ℝ) • T b a +
        ((1 / 2 : ℝ) • T a b + (1 / 2 : ℝ) • T b b) = 0) →
      ((1 / 2 : ℝ) • T a a - (1 / 2 : ℝ) • T b a -
        ((1 / 2 : ℝ) • T a b - (1 / 2 : ℝ) • T b b) = 0) →
      T a b = 0 ∧ T b b = -T a a := fun a b hab hp hm ↦ by
    have h2 : (2 : ℝ) • T a b = 0 := by
      have hd := congrArg₂ (· - ·) hp hm; rw [sub_zero, ← hab] at hd
      calc (2 : ℝ) • T a b = _ := by module
        _ = 0 := hd
    have hbb : T b b = -T a a := by
      have hs := congrArg₂ (· + ·) hp hm; rw [add_zero] at hs
      refine eq_neg_of_add_eq_zero_right ?_
      calc T a a + T b b = _ := by module
        _ = 0 := hs
    exact ⟨(smul_eq_zero.mp h2).resolve_left (by norm_num), hbb⟩
  obtain ⟨h21, h11_eq⟩ := hpair e₂ e₁ (hTsymm e₂ e₁) h2_ii h2_jj
  obtain ⟨h20, h00_eq⟩ := hpair e₂ e₀ (hTsymm e₂ e₀) h1_ii h1_jj
  have h12 := (hTsymm e₁ e₂).trans h21; have h02 := (hTsymm e₀ e₂).trans h20
  have h01 : T e₀ e₁ = 0 := by
    have hsum : s2 • (T e₀ e₁ + T e₁ e₂) = 0 := by
      rw [← h1_ik, hTsymm e₂ e₁, smul_add, add_comm]
    have h012 := (smul_eq_zero.mp hsum).resolve_left
      (one_div_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)))
    rwa [h12, add_zero] at h012
  have h22 : T e₂ e₂ = 0 := by
    have h1 : T e₂ e₂ = (4 * (1 / 2 : ℝ)) • T e₂ e₂ + (4 * (1 / 2 : ℝ)) • T e₀ e₂ -
        ((4 * (1 / 2 : ℝ)) • T e₂ e₀ + (4 * (1 / 2 : ℝ)) • T e₀ e₀) +
        (3 : ℝ) • T e₁ e₁ := by
      rw [h20, h02, h00_eq, h11_eq]; module
    rw [h1, h1_43]
  have h00 : T e₀ e₀ = 0 := by rw [h00_eq, h22, neg_zero]
  have h11 : T e₁ e₁ = 0 := by rw [h11_eq, h22, neg_zero]
  have h10 := (hTsymm e₁ e₀).trans h01
  have hexpand : ∀ z : TangentSpace I Q,
      z = (e z i0) • e₀ + (e z i1) • e₁ + (e z i2) • e₂ := fun z ↦ by
    have hc : e z = (e z i0) • b0 + (e z i1) • b1 + (e z i2) • b2 := by
      ext ⟨m, hm⟩; have hm3 : m < 3 := hdimT ▸ hm
      interval_cases m <;>
        simp [b0, b1, b2, i0, i1, i2, hi01, hi02, hi12, hi01.symm, hi02.symm, hi12.symm]
    calc z = e.symm (e z) := (e.symm_apply_apply z).symm
      _ = (e z i0) • e₀ + (e z i1) • e₁ + (e z i2) • e₂ := by
          conv_lhs => rw [hc]
          simp only [map_add, map_smul, e₀, e₁, e₂]
  intro u v; rw [hexpand u, hexpand v]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    h00, h01, h02, h10, h11, h12, h20, h21, h22, smul_zero, add_zero]

/-- Global version of `bilinear_eq_zero_of_four_add_three_eq_zero` across all `x : M`. -/
theorem secondFF_eq_zero_of_four_add_three_eq_zero
    (hdim : Module.finrank ℝ E = 3) {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hindex : ∀ x : M, (g.signature x).2 = 2)
    {W : M → Type*} [∀ x : M, AddCommGroup (W x)] [∀ x : M, Module ℝ (W x)]
    (T : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] W x)
    (hTsymm : ∀ (x : M) (u v : TangentSpace I x), T x u v = T x v u)
    (heq : ∀ (x : M) (ξᵢ ξⱼ ξₖ : TangentSpace I x), IsPointwiseNullFrenetFrame3D g x ξᵢ ξⱼ ξₖ →
      (4 : ℝ) • T x ξᵢ ξⱼ + (3 : ℝ) • T x ξₖ ξₖ = 0) :
    ∀ (x : M) (u v : TangentSpace I x), T x u v = 0 :=
  fun x ↦ bilinear_eq_zero_of_four_add_three_eq_zero hdim (hindex x) (T x) (hTsymm x) (heq x)

private lemma isPointwiseNullFrenetFrame3D_scale
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {Q : M}
    {ξᵢ ξⱼ ξₖ : TangentSpace I Q} (hframe : IsPointwiseNullFrenetFrame3D g Q ξᵢ ξⱼ ξₖ)
    {r s : ℝ} (hr : r ≠ 0) (hs : s ^ 2 = 1) :
    IsPointwiseNullFrenetFrame3D g Q (r • ξᵢ) (r⁻¹ • ξⱼ) (s • ξₖ) := by
  obtain ⟨hii, hjj, hij, hkk, hik, hjk⟩ :=
    isPointwiseNullFrenetFrame3D_scale_first_second hframe hr
  refine ⟨hii, hjj, hij, ?_, ?_, ?_⟩
  · simp only [map_smul, smul_apply, smul_eq_mul, hkk]
    calc s * (s * -1) = -(s ^ 2) := by ring
      _ = -1 := by rw [hs]
  · rw [map_smul, hik, smul_zero]
  · rw [map_smul, hjk, smul_zero]

/-- **Theorem 3.2 (Totally geodesic conclusion for totally umbilical submanifolds)**. -/
theorem isTotallyGeodesic_of_isTotallyUmbilical_of_four_add_three_eq_zero
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    {f : M → M'} {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {B : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I' (f x)}
    {H_mean : ∀ x : M, TangentSpace I' (f x)}
    (humb : ∀ (x : M) (u v : TangentSpace I x), B x u v = g x u v • H_mean x)
    (hframe_eq : ∀ Q : M, ∃ ξᵢ ξⱼ ξₖ : TangentSpace I Q,
      IsPointwiseNullFrenetFrame3D g Q ξᵢ ξⱼ ξₖ ∧
      (4 : ℝ) • B Q ξᵢ ξⱼ + (3 : ℝ) • B Q ξₖ ξₖ = 0) :
    ∀ (x : M) (u v : TangentSpace I x), B x u v = 0 := by
  intro Q u v
  obtain ⟨ξᵢ, ξⱼ, ξₖ, ⟨_, _, hij, hkk, _, _⟩, heq338⟩ := hframe_eq Q
  have hH0 : H_mean Q = 0 := by
    rw [humb Q ξᵢ ξⱼ, humb Q ξₖ ξₖ, hij, hkk, one_smul, neg_one_smul] at heq338
    calc H_mean Q = (4 : ℝ) • H_mean Q + (3 : ℝ) • (-H_mean Q) := by module
      _ = 0 := heq338
  rw [humb Q u v, hH0, smul_zero]

end AlgebraicCore

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*}
  [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {f : M → M'} {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {g' : ContMDiffNondegenerateMetric (I := I') (M := M')}

section Eq332To335
variable (f) (g) (g')
  (B : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I' (f x))
  (DB : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
    TangentSpace I x →ₗ[ℝ] TangentSpace I' (f x))
  (D2B : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I' (f x))

/-- **Equation (3.32)**: Evaluation of the normal third-order null helix condition at `t = 0`. -/
@[expose] def eq332Expr [FiniteDimensional ℝ E]
    (Q : M) (h k₁ k₂ K : ℝ) (uᵢ uⱼ uₖ : TangentSpace I Q) : TangentSpace I' (f Q) :=
  (4 * h ^ 2 + 4 * k₁ * k₂ - K + 3 * h ^ 2) • B Q uᵢ uᵢ +
    (4 * k₁ ^ 2) • B Q uᵢ uⱼ + (6 * h) • DB Q uᵢ uᵢ uᵢ +
    (3 * k₁) • DB Q uᵢ uₖ uᵢ + (2 * k₁) • DB Q uₖ uᵢ uᵢ + k₁ • DB Q uᵢ uᵢ uₖ +
    (10 * h * k₁) • B Q uᵢ uₖ + (3 * k₁ ^ 2) • B Q uₖ uₖ +
    D2B Q uᵢ uᵢ uᵢ uᵢ - B Q uᵢ (shapeOperator f g g' B Q (B Q uᵢ uᵢ) uᵢ)

/-- **Equation (3.33)**: Symmetric combination of `eq332Expr` under `uₖ ↦ -uₖ`. -/
@[expose] def eq333Expr [FiniteDimensional ℝ E]
    (Q : M) (h k₁ Ω : ℝ) (uᵢ uⱼ uₖ : TangentSpace I Q) : TangentSpace I' (f Q) :=
  Ω • B Q uᵢ uᵢ + (8 * k₁ ^ 2) • B Q uᵢ uⱼ + (12 * h) • DB Q uᵢ uᵢ uᵢ +
    (2 : ℝ) • D2B Q uᵢ uᵢ uᵢ uᵢ + (6 * k₁ ^ 2) • B Q uₖ uₖ -
    (2 : ℝ) • B Q uᵢ (shapeOperator f g g' B Q (B Q uᵢ uᵢ) uᵢ)

/-- **Equation (3.35)**: Combination eliminating the `B(uᵢ, uᵢ)` term from `eq333Expr`. -/
@[expose] def eq335Expr [FiniteDimensional ℝ E]
    (Q : M) (h k₁ : ℝ) (uᵢ uⱼ uₖ : TangentSpace I Q) : TangentSpace I' (f Q) :=
  (24 * k₁ ^ 2) • B Q uᵢ uⱼ + (18 * k₁ ^ 2) • B Q uₖ uₖ -
    (48 * h) • DB Q uᵢ uᵢ uᵢ - (24 : ℝ) • D2B Q uᵢ uᵢ uᵢ uᵢ +
    (24 : ℝ) • B Q uᵢ (shapeOperator f g g' B Q (B Q uᵢ uᵢ) uᵢ)

end Eq332To335

/-- **Equation (3.33)**: Adding `eq332Expr` for `(uᵢ, uⱼ, uₖ)` and `(uᵢ, uⱼ, -uₖ)`. -/
theorem eq333_of_eq332 [FiniteDimensional ℝ E]
    {B : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I' (f x)}
    {DB : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I' (f x)}
    {D2B : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I' (f x)}
    {Q : M} {h k₁ k₂ K₁' K₂' : ℝ} {uᵢ uⱼ uₖ : TangentSpace I Q}
    (hpos : eq332Expr f g g' B DB D2B Q h k₁ k₂ K₁' uᵢ uⱼ uₖ = 0)
    (hneg : eq332Expr f g g' B DB D2B Q h k₁ k₂ K₂' uᵢ uⱼ (-uₖ) = 0) :
    eq333Expr f g g' B DB D2B Q h k₁
      ((4 * h ^ 2 + 4 * k₁ * k₂ - K₁' + 3 * h ^ 2) +
        (4 * h ^ 2 + 4 * k₁ * k₂ - K₂' + 3 * h ^ 2)) uᵢ uⱼ uₖ = 0 := by
  have hsum := congrArg₂ (· + ·) hpos hneg; rw [add_zero] at hsum
  simp only [eq332Expr, eq333Expr, map_neg, LinearMap.neg_apply, smul_neg, neg_neg] at hsum ⊢
  rw [← hsum]; module

/-- **Equations (3.34)–(3.35)**: Eliminating `B(uᵢ, uᵢ)` from `eq333Expr`. -/
theorem eq335_of_eq333 [FiniteDimensional ℝ E]
    {B : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I' (f x)}
    {DB : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I' (f x)}
    {D2B : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I' (f x)}
    {Q : M} {h k₁ Ω : ℝ} {uᵢ uⱼ uₖ : TangentSpace I Q}
    (h1 : eq333Expr f g g' B DB D2B Q h k₁ Ω uᵢ uⱼ uₖ = 0)
    (h2 : eq333Expr f g g' B DB D2B Q h k₁ Ω ((2 : ℝ) • uᵢ) ((1 / 2 : ℝ) • uⱼ) uₖ = 0) :
    eq335Expr f g g' B DB D2B Q h k₁ uᵢ uⱼ uₖ = 0 := by
  have hcomb := congrArg₂ (· - ·) (congrArg ((4 : ℝ) • ·) h1) h2
  rw [smul_zero, sub_zero] at hcomb
  simp only [eq333Expr, eq335Expr, shapeOperator_smul, map_smul, LinearMap.smul_apply,
    smul_add, smul_sub, smul_smul] at hcomb ⊢
  rw [← hcomb]; module

/-- **Equations (3.36)–(3.37)**: Eliminating `D2B` and `B(uᵢ, A^{B(uᵢ,uᵢ)}uᵢ)`. -/
theorem eq337_of_eq335 [FiniteDimensional ℝ E]
    {B : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I' (f x)}
    {DB : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I' (f x)}
    {D2B : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I' (f x)}
    {Q : M} {h k₁ : ℝ} {uᵢ uⱼ uₖ : TangentSpace I Q}
    (h1 : eq335Expr f g g' B DB D2B Q h k₁ uᵢ uⱼ uₖ = 0)
    (h2 : eq335Expr f g g' B DB D2B Q h k₁ ((2 : ℝ) • uᵢ) ((1 / 2 : ℝ) • uⱼ) uₖ = 0) :
    eq337Expr f B DB Q h k₁ uᵢ uⱼ uₖ = 0 := by
  have hcomb := congrArg₂ (· - ·) (congrArg ((16 : ℝ) • ·) h1) h2
  rw [smul_zero, sub_zero] at hcomb
  simp only [eq335Expr, eq337Expr, shapeOperator_smul, map_smul, LinearMap.smul_apply,
    smul_add, smul_sub, smul_smul] at hcomb ⊢
  rw [← hcomb]; module

/-- **Theorem 3.2, Equation (3.39)**: Totally umbilical reduction of Eq. (3.34). -/
theorem eq339_of_totallyUmbilical [FiniteDimensional ℝ E]
    {B : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I' (f x)}
    {H_mean : ∀ x : M, TangentSpace I' (f x)}
    (humb : ∀ (x : M) (u v : TangentSpace I x), B x u v = g x u v • H_mean x)
    (Q : M) (Ω : ℝ) (ξᵢ : TangentSpace I Q) :
    Ω • B Q ξᵢ ξᵢ - (5 : ℝ) • B Q ξᵢ (shapeOperator f g g' B Q (B Q ξᵢ ξᵢ) ξᵢ) =
      Ω • B Q ξᵢ ξᵢ - (5 * g' (f Q) (B Q ξᵢ ξᵢ) (B Q ξᵢ ξᵢ)) • H_mean Q := by
  rw [humb Q ξᵢ (shapeOperator f g g' B Q (B Q ξᵢ ξᵢ) ξᵢ),
    g.apply_comm Q ξᵢ _, inner_shapeOperator_eq, smul_smul]

private lemma gauss_alongCurve_three_decomp [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [T2Space M'] (hf : IsSemiRiemannianIsometricImmersion g g' f) {s : Set ℝ} (hs : IsOpen s)
    {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s) {t : ℝ} (ht : t ∈ s) :
    (∀ r ∈ s, alongCurve g'.leviCivitaConnection (f ∘ γ) (curveVelocity I' (f ∘ γ)) r =
      mfderiv I I' f (γ r) (alongCurve g.leviCivitaConnection γ (curveVelocity I γ) r) +
        secondFundamentalForm f g g' (γ r) (curveVelocity I γ r) (curveVelocity I γ r)) ∧
    (alongCurve g'.leviCivitaConnection (f ∘ γ)
        (alongCurve g'.leviCivitaConnection (f ∘ γ)
          (alongCurve g'.leviCivitaConnection (f ∘ γ) (curveVelocity I' (f ∘ γ)))) t =
      mfderiv I I' f (γ t)
          (alongCurve g.leviCivitaConnection γ
              (fun r ↦ alongCurve g.leviCivitaConnection γ
                  (alongCurve g.leviCivitaConnection γ (curveVelocity I γ)) r -
                shapeOperator f g g' (secondFundamentalForm f g g') (γ r)
                  (secondFundamentalForm f g g' (γ r) (curveVelocity I γ r) (curveVelocity I γ r))
                  (curveVelocity I γ r)) t -
            shapeOperator f g g' (secondFundamentalForm f g g') (γ t)
              (secondFundamentalForm f g g' (γ t) (curveVelocity I γ t)
                  (alongCurve g.leviCivitaConnection γ (curveVelocity I γ) t) +
                normalAlongCurve f g g' γ
                  (fun r ↦ secondFundamentalForm f g g' (γ r) (curveVelocity I γ r)
                    (curveVelocity I γ r)) t) (curveVelocity I γ t)) +
        (secondFundamentalForm f g g' (γ t) (curveVelocity I γ t)
            (alongCurve g.leviCivitaConnection γ
                (alongCurve g.leviCivitaConnection γ (curveVelocity I γ)) t -
              shapeOperator f g g' (secondFundamentalForm f g g') (γ t)
                (secondFundamentalForm f g g' (γ t) (curveVelocity I γ t) (curveVelocity I γ t))
                (curveVelocity I γ t)) +
          normalAlongCurve f g g' γ
            (fun r ↦ secondFundamentalForm f g g' (γ r) (curveVelocity I γ r)
                (alongCurve g.leviCivitaConnection γ (curveVelocity I γ) r) +
              normalAlongCurve f g g' γ
                (fun r ↦ secondFundamentalForm f g g' (γ r) (curveVelocity I γ r)
                  (curveVelocity I γ r)) r) t)) := by
  let B := secondFundamentalForm f g g'
  let cov := g.leviCivitaConnection; let cov' := g'.leviCivitaConnection
  let ζ := curveVelocity I γ; let ζ₁ := alongCurve cov γ ζ; let ζ₂ := alongCurve cov γ ζ₁
  let B0 : ∀ r, TangentSpace I' (f (γ r)) := fun r ↦ B (γ r) (ζ r) (ζ r)
  let T2 : ∀ r, TangentSpace I (γ r) :=
    fun r ↦ ζ₂ r - shapeOperator f g g' B (γ r) (B0 r) (ζ r)
  let N2 : ∀ r, TangentSpace I' (f (γ r)) :=
    fun r ↦ B (γ r) (ζ r) (ζ₁ r) + normalAlongCurve f g g' γ (fun u ↦ B0 u) r
  let ζ' := curveVelocity I' (f ∘ γ)
  have hf_sm := contMDiff_of_isometry hf
  have hζ_on := contMDiffOn_totalSpaceMk_curveVelocity hs hγ
  have hζ₁_on := contMDiffOn_totalSpaceMk_alongCurve g hs hζ_on
  have hζ₂_on := contMDiffOn_totalSpaceMk_alongCurve g hs hζ₁_on
  have hB0_on := contMDiffOn_secondFundamentalForm_alongCurve hf hs hγ hζ_on hζ_on
  have hA0_on := contMDiffOn_shapeOperator_along hf hs hγ hB0_on hζ_on
  have hT2_on : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (T2 r)) s :=
    fun r hr ↦ (contMDiffAt_sub_section ((hζ₂_on r hr).contMDiffAt (hs.mem_nhds hr))
      ((hA0_on r hr).contMDiffAt (hs.mem_nhds hr))).contMDiffWithinAt
  have hB01_on := contMDiffOn_secondFundamentalForm_alongCurve hf hs hγ hζ_on hζ₁_on
  have hNB0_on := contMDiffOn_normalAlongCurve hf hs hγ hB0_on
  have hN2_on : ContMDiffOn 𝓘(ℝ, ℝ) (I'.prod 𝓘(ℝ, E')) ∞
      (fun r ↦ TotalSpace.mk' E' (f (γ r)) (N2 r)) s := fun r hr ↦
    (contMDiffAt_add_section ((hB01_on r hr).contMDiffAt (hs.mem_nhds hr))
      ((hNB0_on r hr).contMDiffAt (hs.mem_nhds hr))).contMDiffWithinAt
  have hζ'_ev : ∀ r ∈ s, ζ' =ᶠ[𝓝 r] fun u ↦ mfderiv I I' f (γ u) (ζ u) := fun r hr ↦
    Filter.eventually_of_mem (hs.mem_nhds hr) fun u hu ↦ by
      simp only [ζ', ζ, curveVelocity_apply]
      exact mfderiv_comp_apply u (hf_sm.mdifferentiableAt (by simp))
        (((hγ u hu).contMDiffAt (hs.mem_nhds hu)).mdifferentiableAt (by simp)) _
  have hG1 : ∀ r ∈ s, alongCurve cov' (f ∘ γ) ζ' r =
      mfderiv I I' f (γ r) (ζ₁ r) + B (γ r) (ζ r) (ζ r) := fun r hr ↦ by
    rw [alongCurve_congr (γ := f ∘ γ) _ _ (hζ'_ev r hr)]
    exact gauss_alongCurve_of_isSemiRiemannianIsometricImmersion hf hs hγ hr
      (differentiableAt_sectionCoord_curveVelocityOn hs hr hγ)
  have hG2 : ∀ r ∈ s, alongCurve cov' (f ∘ γ) (alongCurve cov' (f ∘ γ) ζ') r =
      mfderiv I I' f (γ r) (T2 r) + N2 r := fun r hr ↦ by
    have heq : alongCurve cov' (f ∘ γ) ζ' =ᶠ[𝓝 r]
        fun u ↦ mfderiv I I' f (γ u) (ζ₁ u) + B0 u :=
      Filter.eventually_of_mem (hs.mem_nhds hr) fun u hu ↦ hG1 u hu
    rw [alongCurve_congr (γ := f ∘ γ) _ _ heq,
      alongCurve_add cov' (f ∘ γ) (fun u ↦ mfderiv I I' f (γ u) (ζ₁ u)) B0
        (differentiableAt_sectionCoord_of_contMDiffOn hs hr
          (contMDiffOn_mfderiv_alongCurve hf_sm hs hζ₁_on))
        (differentiableAt_sectionCoord_of_contMDiffOn hs hr hB0_on),
      gauss_alongCurve_of_isSemiRiemannianIsometricImmersion hf hs hγ hr
        (differentiableAt_sectionCoord_of_contMDiffOn hs hr hζ₁_on),
      weingarten_alongCurveOn hf hs hγ (fun u _ ↦ secondFundamentalForm_mem_normalSpaceAt hf _ _ _)
        hr (differentiableAt_sectionCoord_of_contMDiffOn hs hr hB0_on)]
    dsimp only [T2, N2]; rw [map_sub]; abel
  refine ⟨hG1, ?_⟩
  have heq2 : alongCurve cov' (f ∘ γ) (alongCurve cov' (f ∘ γ) ζ') =ᶠ[𝓝 t]
      fun u ↦ mfderiv I I' f (γ u) (T2 u) + N2 u :=
    Filter.eventually_of_mem (hs.mem_nhds ht) fun u hu ↦ hG2 u hu
  rw [alongCurve_congr (γ := f ∘ γ) _ _ heq2,
    alongCurve_add cov' (f ∘ γ) (fun u ↦ mfderiv I I' f (γ u) (T2 u)) N2
      (differentiableAt_sectionCoord_of_contMDiffOn hs ht
        (contMDiffOn_mfderiv_alongCurve hf_sm hs hT2_on))
      (differentiableAt_sectionCoord_of_contMDiffOn hs ht hN2_on),
    gauss_alongCurve_of_isSemiRiemannianIsometricImmersion hf hs hγ ht
      (differentiableAt_sectionCoord_of_contMDiffOn hs ht hT2_on),
    weingarten_alongCurveOn hf hs hγ
      (fun u _ ↦ (normalSpaceAt I f g' (γ u)).add_mem
        (secondFundamentalForm_mem_normalSpaceAt hf _ _ _)
        (normalAlongCurve_mem_normalSpaceAt hf γ (fun v ↦ B0 v) u))
      ht (differentiableAt_sectionCoord_of_contMDiffOn hs ht hN2_on)]
  dsimp only [T2, N2, B0, ζ₂, ζ₁, ζ, B, cov, cov']
  simp only [map_add, map_neg, sub_eq_add_neg]; abel

/-- **Equations (3.22)–(3.31) on an open set `s`**. -/
theorem gauss_alongCurve_three_normalOn [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [T2Space M'] (hf : IsSemiRiemannianIsometricImmersion g g' f) {s : Set ℝ} (hs : IsOpen s)
    {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s) (K : ℝ) {t : ℝ} (ht : t ∈ s) :
    let B := secondFundamentalForm f g g'; let DB := covDerivSecondFF f g g'
    let D2B := covDeriv2SecondFF f g g'; let ζ := curveVelocity I γ
    let ζ₁ := alongCurve g.leviCivitaConnection γ ζ
    let ζ₂ := alongCurve g.leviCivitaConnection γ ζ₁
    let ζ' := curveVelocity I' (f ∘ γ)
    normalProj f g g' (γ t)
        (alongCurve g'.leviCivitaConnection (f ∘ γ)
          (alongCurve g'.leviCivitaConnection (f ∘ γ)
            (alongCurve g'.leviCivitaConnection (f ∘ γ) ζ')) t -
          K • alongCurve g'.leviCivitaConnection (f ∘ γ) ζ' t) =
      (4 : ℝ) • B (γ t) (ζ t) (ζ₂ t) + (3 : ℝ) • DB (γ t) (ζ t) (ζ₁ t) (ζ t) +
        (2 : ℝ) • DB (γ t) (ζ₁ t) (ζ t) (ζ t) + DB (γ t) (ζ t) (ζ t) (ζ₁ t) +
        (3 : ℝ) • B (γ t) (ζ₁ t) (ζ₁ t) + D2B (γ t) (ζ t) (ζ t) (ζ t) (ζ t) -
        B (γ t) (ζ t) (shapeOperator f g g' B (γ t) (B (γ t) (ζ t) (ζ t)) (ζ t)) -
        K • B (γ t) (ζ t) (ζ t) := by
  intro B DB D2B ζ ζ₁ ζ₂ ζ'
  let cov := g.leviCivitaConnection; let cov' := g'.leviCivitaConnection
  obtain ⟨hG1, hG3⟩ := gauss_alongCurve_three_decomp hf hs hγ ht
  let B0 : ∀ r, TangentSpace I' (f (γ r)) := fun r ↦ B (γ r) (ζ r) (ζ r)
  let A0 : ∀ r, TangentSpace I (γ r) := fun r ↦ shapeOperator f g g' B (γ r) (B0 r) (ζ r)
  let B01 : ∀ r, TangentSpace I' (f (γ r)) := fun r ↦ B (γ r) (ζ r) (ζ₁ r)
  let B10 : ∀ r, TangentSpace I' (f (γ r)) := fun r ↦ B (γ r) (ζ₁ r) (ζ r)
  let NB0 : ∀ r, TangentSpace I' (f (γ r)) := normalAlongCurve f g g' γ B0
  let DB00 : ∀ r, TangentSpace I' (f (γ r)) := fun r ↦ DB (γ r) (ζ r) (ζ r) (ζ r)
  have hζ_on := contMDiffOn_totalSpaceMk_curveVelocity hs hγ
  have hζ₁_on := contMDiffOn_totalSpaceMk_alongCurve g hs hζ_on
  have hB0_on := contMDiffOn_secondFundamentalForm_alongCurve hf hs hγ hζ_on hζ_on
  have hB01_on := contMDiffOn_secondFundamentalForm_alongCurve hf hs hγ hζ_on hζ₁_on
  have hB10_on := contMDiffOn_secondFundamentalForm_alongCurve hf hs hγ hζ₁_on hζ_on
  have hNB0_on := contMDiffOn_normalAlongCurve hf hs hγ hB0_on
  have hDB00_on := contMDiffOn_covDerivSecondFF_alongCurve hf hs hγ hζ_on hζ_on hζ_on
  have hdiff : ∀ {Z : ∀ r, TangentSpace I' (f (γ r))},
      ContMDiffOn 𝓘(ℝ, ℝ) (I'.prod 𝓘(ℝ, E')) ∞ (fun r ↦ TotalSpace.mk' E' (f (γ r)) (Z r)) s →
      DifferentiableAt ℝ (sectionCoord ℝ (F := E') (f ∘ γ) Z (f (γ t))) t :=
    fun hZ ↦ differentiableAt_sectionCoord_of_contMDiffOn hs ht hZ
  have hmem_G3 : secondFundamentalForm f g g' (γ t) (ζ t) (ζ₂ t - A0 t) +
      normalAlongCurve f g g' γ (fun r ↦ B01 r + NB0 r) t ∈ normalSpaceAt I f g' (γ t) :=
    (normalSpaceAt I f g' (γ t)).add_mem
      (secondFundamentalForm_mem_normalSpaceAt hf (γ t) (ζ t) (ζ₂ t - A0 t))
      (normalAlongCurve_mem_normalSpaceAt hf γ (fun r ↦ B01 r + NB0 r) t)
  have hnorm_G3 : normalProj f g g' (γ t)
      (alongCurve cov' (f ∘ γ) (alongCurve cov' (f ∘ γ) (alongCurve cov' (f ∘ γ) ζ')) t) =
      B (γ t) (ζ t) (ζ₂ t) - B (γ t) (ζ t) (A0 t) +
        normalAlongCurve f g g' γ (fun r ↦ B01 r + NB0 r) t := by
    rw [hG3, map_add, normalProj_mfderiv hf (γ t), zero_add]
    change normalProj f g g' (γ t) (secondFundamentalForm f g g' (γ t) (ζ t) (ζ₂ t - A0 t) +
      normalAlongCurve f g g' γ (fun r ↦ B01 r + NB0 r) t) = _
    rw [normalProj_of_mem_normalSpaceAt f g g' (γ t) hmem_G3]
    exact congrArg (· + normalAlongCurve f g g' γ (fun r ↦ B01 r + NB0 r) t)
      (map_sub (B (γ t) (ζ t)) (ζ₂ t) (A0 t))
  have hnorm_G1 : normalProj f g g' (γ t) (alongCurve cov' (f ∘ γ) ζ' t) =
      B (γ t) (ζ t) (ζ t) := by
    rw [hG1 t ht, map_add, normalProj_mfderiv hf (γ t), zero_add,
      normalProj_of_mem_normalSpaceAt f g g' (γ t)
        (secondFundamentalForm_mem_normalSpaceAt hf (γ t) (ζ t) (ζ t))]
  have hNB0_eq : ∀ r ∈ s, NB0 r = DB00 r + B10 r + B01 r := fun r hr ↦ by
    have h9 := covDerivSecondFFAlongCurve_eq hf hs hγ hζ_on hζ_on hr
    rw [covDerivSecondFFAlongCurve_apply] at h9
    dsimp only [NB0, DB00, B10, B01, B0]; rw [← h9]; abel
  have h329 : normalAlongCurve f g g' γ B01 t =
      DB (γ t) (ζ t) (ζ₁ t) (ζ t) + B (γ t) (ζ₁ t) (ζ₁ t) + B (γ t) (ζ t) (ζ₂ t) := by
    have h9 := covDerivSecondFFAlongCurve_eq hf hs hγ hζ_on hζ₁_on ht
    rw [covDerivSecondFFAlongCurve_apply] at h9; dsimp only [B01]; rw [← h9]; abel
  have h329' : normalAlongCurve f g g' γ B10 t =
      DB (γ t) (ζ₁ t) (ζ t) (ζ t) + B (γ t) (ζ t) (ζ₂ t) + B (γ t) (ζ₁ t) (ζ₁ t) := by
    have h9 := covDerivSecondFFAlongCurve_eq hf hs hγ hζ₁_on hζ_on ht
    rw [covDerivSecondFFAlongCurve_apply] at h9; dsimp only [B10]
    rw [← h9, secondFundamentalForm_symm hf (γ t) (ζ₂ t) (ζ t)]; abel
  have h210 : normalAlongCurve f g g' γ DB00 t =
      D2B (γ t) (ζ t) (ζ t) (ζ t) (ζ t) +
        DB (γ t) (ζ₁ t) (ζ t) (ζ t) + DB (γ t) (ζ t) (ζ₁ t) (ζ t) +
        DB (γ t) (ζ t) (ζ t) (ζ₁ t) := by
    have h10 := covDeriv2SecondFFAlongCurve_eq hf hs hγ hζ_on hζ_on hζ_on ht
    dsimp only [DB00]; rw [← h10]; abel
  have hDB00_B10_on : ContMDiffOn 𝓘(ℝ, ℝ) (I'.prod 𝓘(ℝ, E')) ∞
      (fun r ↦ TotalSpace.mk' E' (f (γ r)) (DB00 r + B10 r)) s := fun r hr ↦
    (contMDiffAt_add_section ((hDB00_on r hr).contMDiffAt (hs.mem_nhds hr))
      ((hB10_on r hr).contMDiffAt (hs.mem_nhds hr))).contMDiffWithinAt
  have h330 : normalAlongCurve f g g' γ NB0 t =
      normalAlongCurve f g g' γ DB00 t + normalAlongCurve f g g' γ B10 t +
        normalAlongCurve f g g' γ B01 t := by
    have heq : NB0 =ᶠ[𝓝 t] fun r ↦ (DB00 r + B10 r) + B01 r :=
      Filter.eventually_of_mem (hs.mem_nhds ht) hNB0_eq
    simp only [normalAlongCurve_apply]
    rw [alongCurve_congr (γ := f ∘ γ) _ _ heq,
      alongCurve_add cov' (f ∘ γ) (fun r ↦ DB00 r + B10 r) B01
        (hdiff hDB00_B10_on) (hdiff hB01_on),
      alongCurve_add cov' (f ∘ γ) DB00 B10 (hdiff hDB00_on) (hdiff hB10_on),
      map_add, map_add]
  have hN2_expand : normalAlongCurve f g g' γ (fun r ↦ B01 r + NB0 r) t =
      normalAlongCurve f g g' γ B01 t + normalAlongCurve f g g' γ NB0 t := by
    simp only [normalAlongCurve_apply]
    rw [alongCurve_add cov' (f ∘ γ) B01 NB0 (hdiff hB01_on) (hdiff hNB0_on), map_add]
  rw [map_sub, map_smul, hnorm_G3, hnorm_G1, hN2_expand, h330, h210, h329', h329]
  dsimp only [A0, B0]; module

/-- **Equations (3.22)–(3.31)**: Global version of `gauss_alongCurve_three_normalOn` on `ℝ`. -/
theorem gauss_alongCurve_three_normal [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [T2Space M'] (hf : IsSemiRiemannianIsometricImmersion g g' f)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (K : ℝ) (t : ℝ) :
    let B := secondFundamentalForm f g g'; let DB := covDerivSecondFF f g g'
    let D2B := covDeriv2SecondFF f g g'; let ζ := curveVelocity I γ
    let ζ₁ := alongCurve g.leviCivitaConnection γ ζ
    let ζ₂ := alongCurve g.leviCivitaConnection γ ζ₁
    let ζ' := curveVelocity I' (f ∘ γ)
    normalProj f g g' (γ t)
        (alongCurve g'.leviCivitaConnection (f ∘ γ)
          (alongCurve g'.leviCivitaConnection (f ∘ γ)
            (alongCurve g'.leviCivitaConnection (f ∘ γ) ζ')) t -
          K • alongCurve g'.leviCivitaConnection (f ∘ γ) ζ' t) =
      (4 : ℝ) • B (γ t) (ζ t) (ζ₂ t) + (3 : ℝ) • DB (γ t) (ζ t) (ζ₁ t) (ζ t) +
        (2 : ℝ) • DB (γ t) (ζ₁ t) (ζ t) (ζ t) + DB (γ t) (ζ t) (ζ t) (ζ₁ t) +
        (3 : ℝ) • B (γ t) (ζ₁ t) (ζ₁ t) + D2B (γ t) (ζ t) (ζ t) (ζ t) (ζ t) -
        B (γ t) (ζ t) (shapeOperator f g g' B (γ t) (B (γ t) (ζ t) (ζ t)) (ζ t)) -
        K • B (γ t) (ζ t) (ζ t) :=
  gauss_alongCurve_three_normalOn hf isOpen_univ hγ.contMDiffOn K (mem_univ t)

/-- **Equation (3.32) on `Ioo (-ε) ε`**: Normal third-order null helix equation at `t = 0`. -/
theorem eq332_of_gauss_three_normalOn [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [T2Space M'] (hf : IsSemiRiemannianIsometricImmersion g g' f)
    {Q : M} {ε h k₁ k₂ K : ℝ} (hε : 0 < ε) {uᵢ uⱼ uₖ : TangentSpace I Q}
    {γ : ℝ → M} (hγ : IsNullCurveOn g γ (Ioo (-ε) ε)) (hγ0 : γ 0 = Q)
    {N W : ∀ t, TangentSpace I (γ t)}
    (hW_c : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun r ↦ TotalSpace.mk' E (γ r) (W r)) (Ioo (-ε) ε))
    (heq : HasNullFrenetEquations3DOn g.leviCivitaConnection γ N W
      (fun _ ↦ h) (fun _ ↦ k₁) (fun _ ↦ k₂) (Ioo (-ε) ε))
    (hinit : curveVelocity I γ 0 = uᵢ ∧ N 0 = uⱼ ∧ W 0 = uₖ)
    (h_amb_helix :
      alongCurve g'.leviCivitaConnection (f ∘ γ)
        (alongCurve g'.leviCivitaConnection (f ∘ γ)
          (alongCurve g'.leviCivitaConnection (f ∘ γ) (curveVelocity I' (f ∘ γ)))) 0 =
      K • alongCurve g'.leviCivitaConnection (f ∘ γ) (curveVelocity I' (f ∘ γ)) 0) :
    eq332Expr f g g' (secondFundamentalForm f g g')
      (covDerivSecondFF f g g') (covDeriv2SecondFF f g g') Q h k₁ k₂ K uᵢ uⱼ uₖ = 0 := by
  have h0_mem : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  have hgauss := gauss_alongCurve_three_normalOn hf isOpen_Ioo hγ.1 K h0_mem
  dsimp only at hgauss
  rw [h_amb_helix, sub_self, map_zero] at hgauss
  have hζ₁0 : alongCurve g.leviCivitaConnection γ (curveVelocity I γ) 0 =
      h • curveVelocity I γ 0 + k₁ • W 0 := (heq 0 h0_mem).1
  have hζ₂0 := alongCurve_two_zeta_of_nullFrenet3DOn isOpen_Ioo h0_mem
    (differentiableAt_sectionCoord_curveVelocityOn isOpen_Ioo h0_mem hγ.1)
    (differentiableAt_sectionCoord_of_contMDiffOn isOpen_Ioo h0_mem hW_c) heq
  have h0_eq := hgauss.symm
  rw [hζ₂0, hζ₁0] at h0_eq
  revert h0_eq
  generalize hγ0' : γ 0 = q; rw [hγ0] at hγ0'; subst hγ0'
  rcases hinit with ⟨hζ0, hN0, hW0⟩; rw [hζ0, hN0, hW0]
  intro h0_eq
  simp only [eq332Expr, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_add, smul_smul, secondFundamentalForm_symm hf Q uₖ uᵢ] at h0_eq ⊢
  have hs1 : 4 * h ^ 2 + 4 * k₁ * k₂ - K + 3 * h ^ 2 =
      4 * (h ^ 2 + k₁ * k₂) + 3 * (h * h) - K := by ring
  have hs3 : 10 * h * k₁ = 4 * (h * k₁) + (3 * (h * k₁) + 3 * (k₁ * h)) := by ring
  have hs4 : 6 * h = 3 * h + 2 * h + h := by ring
  have hs6 : 3 * k₁ ^ 2 = 3 * (k₁ * k₁) := by ring
  rw [hs1, hs3, hs4, hs6, ← h0_eq]; module

/-- **Equation (3.32) on `ℝ`**: Global version of `eq332_of_gauss_three_normalOn`. -/
theorem eq332_of_gauss_three_normal [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [T2Space M'] (hf : IsSemiRiemannianIsometricImmersion g g' f)
    {Q : M} {h k₁ k₂ K : ℝ} {uᵢ uⱼ uₖ : TangentSpace I Q}
    {γ : ℝ → M} (hγ : IsNullCurve g γ) (hγ0 : γ 0 = Q)
    {N W : ∀ t, TangentSpace I (γ t)}
    (hW_c : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (W r)))
    (heq : HasNullFrenetEquations3D g.leviCivitaConnection γ N W
      (fun _ ↦ h) (fun _ ↦ k₁) (fun _ ↦ k₂))
    (hinit : curveVelocity I γ 0 = uᵢ ∧ N 0 = uⱼ ∧ W 0 = uₖ)
    (h_amb_helix :
      alongCurve g'.leviCivitaConnection (f ∘ γ)
        (alongCurve g'.leviCivitaConnection (f ∘ γ)
          (alongCurve g'.leviCivitaConnection (f ∘ γ) (curveVelocity I' (f ∘ γ)))) 0 =
      K • alongCurve g'.leviCivitaConnection (f ∘ γ) (curveVelocity I' (f ∘ γ)) 0) :
    eq332Expr f g g' (secondFundamentalForm f g g')
      (covDerivSecondFF f g g') (covDeriv2SecondFF f g g') Q h k₁ k₂ K uᵢ uⱼ uₖ = 0 :=
  eq332_of_gauss_three_normalOn hf zero_lt_one ⟨hγ.1.contMDiffOn, fun t _ ↦ hγ.2 t⟩ hγ0
    hW_c.contMDiffOn (fun t _ ↦ heq t) hinit h_amb_helix

private lemma tangential_gauss_three_eq [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [T2Space M'] (hf : IsSemiRiemannianIsometricImmersion g g' f)
    {Q : M} {ε h k₁ k₂ K : ℝ} (hε : 0 < ε) {uᵢ uⱼ uₖ : TangentSpace I Q}
    {γ : ℝ → M} (hγ : IsNullCurveOn g γ (Ioo (-ε) ε)) (hγ0 : γ 0 = Q)
    {N W : ∀ t, TangentSpace I (γ t)}
    (hN_c : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun r ↦ TotalSpace.mk' E (γ r) (N r)) (Ioo (-ε) ε))
    (hW_c : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun r ↦ TotalSpace.mk' E (γ r) (W r)) (Ioo (-ε) ε))
    (hframe0 : IsPointwiseNullFrenetFrame3D g Q uᵢ uⱼ uₖ)
    (heq : HasNullFrenetEquations3DOn g.leviCivitaConnection γ N W
      (fun _ ↦ h) (fun _ ↦ k₁) (fun _ ↦ k₂) (Ioo (-ε) ε))
    (hinit : curveVelocity I γ 0 = uᵢ ∧ N 0 = uⱼ ∧ W 0 = uₖ)
    (h_amb_helix :
      alongCurve g'.leviCivitaConnection (f ∘ γ)
        (alongCurve g'.leviCivitaConnection (f ∘ γ)
          (alongCurve g'.leviCivitaConnection (f ∘ γ) (curveVelocity I' (f ∘ γ)))) 0 =
      K • alongCurve g'.leviCivitaConnection (f ∘ γ) (curveVelocity I' (f ∘ γ)) 0) :
    K * h = h ^ 3 + 2 * h * k₁ * k₂ -
      6 * h * g' (f Q) (secondFundamentalForm f g g' Q uᵢ uⱼ)
        (secondFundamentalForm f g g' Q uᵢ uᵢ) -
      k₁ * g' (f Q) (secondFundamentalForm f g g' Q uₖ uⱼ)
        (secondFundamentalForm f g g' Q uᵢ uᵢ) -
      5 * k₁ * g' (f Q) (secondFundamentalForm f g g' Q uᵢ uⱼ)
        (secondFundamentalForm f g g' Q uᵢ uₖ) -
      (g' (f Q) (covDerivSecondFF f g g' Q uᵢ uⱼ uᵢ)
          (secondFundamentalForm f g g' Q uᵢ uᵢ) +
        2 * g' (f Q) (secondFundamentalForm f g g' Q uᵢ uⱼ)
          (covDerivSecondFF f g g' Q uᵢ uᵢ uᵢ)) := by
  let B := secondFundamentalForm f g g'; let DB := covDerivSecondFF f g g'
  let cov := g.leviCivitaConnection; let cov' := g'.leviCivitaConnection
  have hs : IsOpen (Ioo (-ε) ε) := isOpen_Ioo
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  obtain ⟨hG1, hG3⟩ := gauss_alongCurve_three_decomp hf hs hγ.1 h0
  let ζ := curveVelocity I γ; let ζ₁ := alongCurve cov γ ζ; let ζ₂ := alongCurve cov γ ζ₁
  let B0 : ∀ r, TangentSpace I' (f (γ r)) := fun r ↦ B (γ r) (ζ r) (ζ r)
  let A0 : ∀ r, TangentSpace I (γ r) := fun r ↦ shapeOperator f g g' B (γ r) (B0 r) (ζ r)
  let T2 : ∀ r, TangentSpace I (γ r) := fun r ↦ ζ₂ r - A0 r
  let N2 : ∀ r, TangentSpace I' (f (γ r)) :=
    fun r ↦ B (γ r) (ζ r) (ζ₁ r) + normalAlongCurve f g g' γ B0 r
  have htan : alongCurve cov γ T2 0 - shapeOperator f g g' B (γ 0) (N2 0) (ζ 0) -
      K • ζ₁ 0 = 0 := by
    have hsub := congrArg (tangentialProj f g g' (γ 0)) (sub_eq_zero.mpr h_amb_helix)
    rw [map_zero, map_sub, map_smul, hG3, hG1 0 h0, map_add, map_add, map_add,
      tangentialProj_mfderiv hf (γ 0), tangentialProj_mfderiv hf (γ 0),
      tangentialProj_of_mem_normalSpaceAt f g g' (γ 0)
        (secondFundamentalForm_mem_normalSpaceAt hf (γ 0) _ _),
      tangentialProj_of_mem_normalSpaceAt f g g' (γ 0)
        (normalAlongCurve_mem_normalSpaceAt hf γ _ 0),
      tangentialProj_of_mem_normalSpaceAt f g g' (γ 0)
        (secondFundamentalForm_mem_normalSpaceAt hf (γ 0) _ _),
      add_zero, add_zero, add_zero] at hsub
    exact hsub
  have hζ_on := contMDiffOn_totalSpaceMk_curveVelocity hs hγ.1
  have hζ₁_on := contMDiffOn_totalSpaceMk_alongCurve g hs hζ_on
  have hζ₂_on := contMDiffOn_totalSpaceMk_alongCurve g hs hζ₁_on
  have hB0_on := contMDiffOn_secondFundamentalForm_alongCurve hf hs hγ.1 hζ_on hζ_on
  have hA0_on := contMDiffOn_shapeOperator_along hf hs hγ.1 hB0_on hζ_on
  have hBN_on := contMDiffOn_secondFundamentalForm_alongCurve hf hs hγ.1 hζ_on hN_c
  have hT2_eq : alongCurve cov γ T2 0 = alongCurve cov γ ζ₂ 0 - alongCurve cov γ A0 0 :=
    alongCurve_sub cov γ ζ₂ A0 (differentiableAt_sectionCoord_of_contMDiffOn hs h0 hζ₂_on)
      (differentiableAt_sectionCoord_of_contMDiffOn hs h0 hA0_on)
  have hζ₁0 : ζ₁ 0 = h • ζ 0 + k₁ • W 0 := (heq 0 h0).1
  have hN₁0 : alongCurve cov γ N 0 = (-h) • N 0 + k₂ • W 0 := (heq 0 h0).2.1
  have hζ₃0 : alongCurve cov γ ζ₂ 0 = (h ^ 2 + 2 * k₁ * k₂) • (h • ζ 0 + k₁ • W 0) := by
    have h3 := alongCurve_three_zeta_of_nullFrenet3DOn isOpen_Ioo h0
      (fun r hr ↦ differentiableAt_sectionCoord_curveVelocityOn isOpen_Ioo hr hγ.1)
      (differentiableAt_sectionCoord_of_contMDiffOn isOpen_Ioo h0 hN_c)
      (fun r hr ↦ differentiableAt_sectionCoord_of_contMDiffOn isOpen_Ioo hr hW_c) heq
    change alongCurve cov γ ζ₂ 0 = _ at h3
    rw [h3, show alongCurve cov γ (curveVelocity I γ) 0 = ζ₁ 0 from rfl, hζ₁0]
  have hγ0_at : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 0 :=
    ((hγ.1 0 h0).contMDiffAt (hs.mem_nhds h0)).mdifferentiableAt (by simp)
  have hfγ0_at : MDifferentiableAt 𝓘(ℝ, ℝ) I' (f ∘ γ) 0 :=
    ((contMDiff_of_isometry hf).mdifferentiableAt (by simp)).comp 0 hγ0_at
  have hd_g :=
    g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.deriv_apply_alongCurve
      hγ0_at (differentiableAt_sectionCoord_of_contMDiffOn hs h0 hA0_on)
      (differentiableAt_sectionCoord_of_contMDiffOn hs h0 hN_c)
  have heq_inner : (fun r ↦ g (γ r) (A0 r) (N r)) =
      fun r ↦ g' (f (γ r)) (B (γ r) (ζ r) (N r)) (B0 r) := funext fun r ↦ by
    dsimp only [A0, B0]
    rw [inner_shapeOperator_eq, secondFundamentalForm_symm hf (γ r) (ζ r) (N r)]
  have hd_g' :=
    g'.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.deriv_apply_alongCurve
      hfγ0_at (differentiableAt_sectionCoord_of_contMDiffOn hs h0 hBN_on)
      (differentiableAt_sectionCoord_of_contMDiffOn hs h0 hB0_on)
  dsimp only [Function.comp_apply] at hd_g'
  have hNB0_0 : normalAlongCurve f g g' γ B0 0 =
      DB (γ 0) (ζ 0) (ζ 0) (ζ 0) + (2 * h) • B (γ 0) (ζ 0) (ζ 0) +
        (2 * k₁) • B (γ 0) (ζ 0) (W 0) := by
    have h9 := covDerivSecondFFAlongCurve_eq hf hs hγ.1 hζ_on hζ_on h0
    rw [covDerivSecondFFAlongCurve_apply] at h9
    have hsub : normalAlongCurve f g g' γ B0 0 =
        DB (γ 0) (ζ 0) (ζ 0) (ζ 0) + B (γ 0) (ζ₁ 0) (ζ 0) + B (γ 0) (ζ 0) (ζ₁ 0) := by
      dsimp only [B0]; rw [← h9]; abel
    rw [hsub, hζ₁0, secondFundamentalForm_symm hf (γ 0) (h • ζ 0 + k₁ • W 0) (ζ 0)]
    simp only [map_add, map_smul]; module
  have hNBN_0 : normalAlongCurve f g g' γ (fun r ↦ B (γ r) (ζ r) (N r)) 0 =
      DB (γ 0) (ζ 0) (N 0) (ζ 0) + k₁ • B (γ 0) (W 0) (N 0) +
        k₂ • B (γ 0) (ζ 0) (W 0) := by
    have h9 := covDerivSecondFFAlongCurve_eq hf hs hγ.1 hζ_on hN_c h0
    rw [covDerivSecondFFAlongCurve_apply] at h9
    have hsub : normalAlongCurve f g g' γ (fun r ↦ B (γ r) (ζ r) (N r)) 0 =
        DB (γ 0) (ζ 0) (N 0) (ζ 0) + B (γ 0) (ζ₁ 0) (N 0) +
          B (γ 0) (ζ 0) (alongCurve cov γ N 0) := by
      rw [← h9]; abel
    rw [hsub, hζ₁0, hN₁0]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply]; module
  have hA0_inner : g (γ 0) (alongCurve cov γ A0 0) (N 0) =
      3 * h * g' (f (γ 0)) (B (γ 0) (ζ 0) (N 0)) (B (γ 0) (ζ 0) (ζ 0)) +
        k₁ * g' (f (γ 0)) (B (γ 0) (W 0) (N 0)) (B (γ 0) (ζ 0) (ζ 0)) +
        2 * k₁ * g' (f (γ 0)) (B (γ 0) (ζ 0) (N 0)) (B (γ 0) (ζ 0) (W 0)) +
        g' (f (γ 0)) (DB (γ 0) (ζ 0) (N 0) (ζ 0)) (B (γ 0) (ζ 0) (ζ 0)) +
        g' (f (γ 0)) (B (γ 0) (ζ 0) (N 0)) (DB (γ 0) (ζ 0) (ζ 0) (ζ 0)) := by
    change deriv (fun r ↦ g (γ r) (A0 r) (N r)) 0 = _ at hd_g
    rw [heq_inner, hd_g'] at hd_g
    have h1 : g' (f (γ 0)) (alongCurve cov' (f ∘ γ) (fun r ↦ B (γ r) (ζ r) (N r)) 0) (B0 0) =
        g' (f (γ 0)) (normalAlongCurve f g g' γ (fun r ↦ B (γ r) (ζ r) (N r)) 0)
          (B (γ 0) (ζ 0) (ζ 0)) := by
      rw [← inner_normalProj_eq_of_mem_normalSpaceAt f g g' (γ 0) _
        (secondFundamentalForm_mem_normalSpaceAt hf (γ 0) (ζ 0) (ζ 0))]
      rw [normalAlongCurve_apply]
    have h2 : g' (f (γ 0)) (B (γ 0) (ζ 0) (N 0)) (alongCurve cov' (f ∘ γ) B0 0) =
        g' (f (γ 0)) (B (γ 0) (ζ 0) (N 0)) (normalAlongCurve f g g' γ B0 0) := by
      rw [g'.apply_comm (f (γ 0)), ← inner_normalProj_eq_of_mem_normalSpaceAt f g g' (γ 0) _
        (secondFundamentalForm_mem_normalSpaceAt hf (γ 0) (ζ 0) (N 0)),
        g'.apply_comm (f (γ 0))]
      rw [normalAlongCurve_apply]
    have h3 : g (γ 0) (A0 0) (alongCurve cov γ N 0) =
        (-h) * g' (f (γ 0)) (B (γ 0) (ζ 0) (N 0)) (B (γ 0) (ζ 0) (ζ 0)) +
          k₂ * g' (f (γ 0)) (B (γ 0) (ζ 0) (W 0)) (B (γ 0) (ζ 0) (ζ 0)) := by
      rw [hN₁0, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      dsimp only [A0, B0]
      rw [inner_shapeOperator_eq, inner_shapeOperator_eq,
        secondFundamentalForm_symm hf (γ 0) (ζ 0) (N 0),
        secondFundamentalForm_symm hf (γ 0) (ζ 0) (W 0)]
    rw [h1, h2, h3, hNBN_0, hNB0_0] at hd_g
    simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul] at hd_g; linarith
  have hN2_0 : N2 0 = DB (γ 0) (ζ 0) (ζ 0) (ζ 0) + (3 * h) • B (γ 0) (ζ 0) (ζ 0) +
      (3 * k₁) • B (γ 0) (ζ 0) (W 0) := by
    simp only [N2]; rw [hNB0_0, hζ₁0, map_add, map_smul, map_smul]; module
  have hpair := congrArg (fun v ↦ g (γ 0) v (N 0)) htan
  simp only [map_zero, zero_apply, map_sub, sub_apply, map_smul, smul_apply,
    smul_eq_mul] at hpair
  rw [hT2_eq, map_sub, sub_apply, hζ₃0, hζ₁0, hN2_0, inner_shapeOperator_eq, hA0_inner] at hpair
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul] at hpair
  dsimp only [ζ] at hpair
  revert hpair
  generalize hq : γ 0 = q; rw [hγ0] at hq; subst hq
  rcases hinit with ⟨hζ0, hN0, hW0⟩
  rw [hζ0, hN0, hW0, hframe0.2.2.1, (g.apply_comm Q uₖ uⱼ).trans hframe0.2.2.2.2.2]
  intro hpair; linarith

private lemma secondFF_null_self_eq_zero [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [I.Boundaryless] [T2Space M'] (hf : IsSemiRiemannianIsometricImmersion g g' f)
    (hpreserve : ∀ (γ : ℝ → M) (ε h k₁ k₂ : ℝ), 0 < ε → 0 < h → 0 < k₁ → 0 < k₂ →
      IsNullHelix3DOn g γ (Ioo (-ε) ε) h k₁ k₂ →
      ∃ K : ℝ, IsThirdOrderNullHelixOn g' (f ∘ γ) (Ioo (-ε) ε) K)
    {Q : M} {uᵢ uⱼ uₖ : TangentSpace I Q}
    (hframe : IsPointwiseNullFrenetFrame3D g Q uᵢ uⱼ uₖ) :
    secondFundamentalForm f g g' Q uᵢ uᵢ = 0 := by
  let B := secondFundamentalForm f g g'; let DB := covDerivSecondFF f g g'
  let D2B := covDeriv2SecondFF f g g'
  let α : ℝ := 6 * g' (f Q) (B Q uᵢ uⱼ) (B Q uᵢ uᵢ) + 2
  let β : ℝ := g' (f Q) (B Q uₖ uⱼ) (B Q uᵢ uᵢ) +
    5 * g' (f Q) (B Q uᵢ uⱼ) (B Q uᵢ uₖ) +
    g' (f Q) (DB Q uᵢ uⱼ uᵢ) (B Q uᵢ uᵢ) +
    2 * g' (f Q) (B Q uᵢ uⱼ) (DB Q uᵢ uᵢ uᵢ)
  let V₀ : TangentSpace I' (f Q) := B Q uᵢ uᵢ
  let V_sq : TangentSpace I' (f Q) := (6 : ℝ) • DB Q uᵢ uᵢ uᵢ + (10 : ℝ) • B Q uᵢ uₖ
  let V_lin : TangentSpace I' (f Q) :=
    (4 : ℝ) • B Q uᵢ uⱼ + (3 : ℝ) • DB Q uᵢ uₖ uᵢ + (2 : ℝ) • DB Q uₖ uᵢ uᵢ +
      DB Q uᵢ uᵢ uₖ + (3 : ℝ) • B Q uₖ uₖ + D2B Q uᵢ uᵢ uᵢ uᵢ -
      B Q uᵢ (shapeOperator f g g' B Q (B Q uᵢ uᵢ) uᵢ)
  have hpoly : ∀ h : ℝ, 0 < h →
      (6 * h ^ 3 + α * h + β) • V₀ + h ^ 2 • V_sq + h • V_lin = 0 := by
    intro h hh
    obtain ⟨ε, γ, N, W, hε, hγ0, hζ0, hN0, hW0, hnull, hN_c, hW_c, hframeOn, hfrenet⟩ :=
      exists_local_nullHelix3D_of_pointwiseFrame Q hframe h 1 1
    obtain ⟨K, hK⟩ := hpreserve γ ε h 1 1 hε hh one_pos one_pos
      ⟨hnull, N, W, hN_c, hW_c, hframeOn, hfrenet⟩
    have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
    have h_amb := hK 0 h0
    have hnorm := eq332_of_gauss_three_normalOn hf hε hnull hγ0 hW_c hfrenet
      ⟨hζ0, hN0, hW0⟩ h_amb
    have htan := tangential_gauss_three_eq hf hε hnull hγ0 hN_c hW_c hframe hfrenet
      ⟨hζ0, hN0, hW0⟩ h_amb
    have hnorm' : (4 * h ^ 2 + 4 - K + 3 * h ^ 2) • V₀ + h • V_sq + V_lin = 0 := by
      simp only [eq332Expr, mul_one, one_pow, one_smul] at hnorm
      rw [← hnorm]; simp only [V₀, V_sq, V_lin, smul_add, smul_smul]; module
    have hmul := congrArg (fun v ↦ h • v) hnorm'
    rw [smul_zero, smul_add, smul_add, smul_smul, smul_smul] at hmul
    have hc0 : h * (4 * h ^ 2 + 4 - K + 3 * h ^ 2) = 6 * h ^ 3 + α * h + β := by
      have htan' : K * h = h ^ 3 + 2 * h - (α - 2) * h - β := by
        dsimp only [α, β, B, DB] at *
        linarith [htan]
      calc h * (4 * h ^ 2 + 4 - K + 3 * h ^ 2) = 7 * h ^ 3 + 4 * h - K * h := by ring
        _ = 7 * h ^ 3 + 4 * h - (h ^ 3 + 2 * h - (α - 2) * h - β) := by rw [htan']
        _ = 6 * h ^ 3 + α * h + β := by ring
    have hc1 : h * h = h ^ 2 := by ring
    rwa [hc0, hc1] at hmul
  have P1 := hpoly 1 (by norm_num)
  have P2 := hpoly 2 (by norm_num)
  have P3 := hpoly 3 (by norm_num)
  have P4 := hpoly 4 (by norm_num)
  have hcomb := congrArg₂ (· - ·)
    (congrArg₂ (· + ·) (congrArg₂ (· - ·) P1 (congrArg ((3 : ℝ) • ·) P2))
      (congrArg ((3 : ℝ) • ·) P3)) P4
  rw [smul_zero, sub_zero, add_zero, sub_zero] at hcomb
  have h36 : (-36 : ℝ) • V₀ = 0 := by
    calc (-36 : ℝ) • V₀ = _ := by module
      _ = 0 := hcomb
  exact (smul_eq_zero.mp h36).resolve_left (by norm_num)

/-- **Equation (3.38) from local null-helix preservation**: For any pointwise 3D null Frenet frame
`(ξᵢ, ξⱼ, ξₖ)` at `Q ∈ M`, `4 B_Q(ξᵢ, ξⱼ) + 3 B_Q(ξₖ, ξₖ) = 0`. -/
theorem four_secondFF_add_three_secondFF_eq_zero_of_nullHelix_preserved
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [I.Boundaryless] [T2Space M']
    (hf : IsSemiRiemannianIsometricImmersion g g' f)
    (hpreserve : ∀ (γ : ℝ → M) (ε h k₁ k₂ : ℝ), 0 < ε → 0 < h → 0 < k₁ → 0 < k₂ →
      IsNullHelix3DOn g γ (Ioo (-ε) ε) h k₁ k₂ →
      ∃ K : ℝ, IsThirdOrderNullHelixOn g' (f ∘ γ) (Ioo (-ε) ε) K)
    {Q : M} {ξᵢ ξⱼ ξₖ : TangentSpace I Q}
    (hframe : IsPointwiseNullFrenetFrame3D g Q ξᵢ ξⱼ ξₖ) :
    (4 : ℝ) • secondFundamentalForm f g g' Q ξᵢ ξⱼ +
      (3 : ℝ) • secondFundamentalForm f g g' Q ξₖ ξₖ = 0 := by
  let B := secondFundamentalForm f g g'; let DB := covDerivSecondFF f g g'
  let D2B := covDeriv2SecondFF f g g'
  have hBii : B Q ξᵢ ξᵢ = 0 := secondFF_null_self_eq_zero hf hpreserve hframe
  have hshape0 : shapeOperator f g g' B Q 0 = 0 := by
    simpa using shapeOperator_smul f g g' B Q 0 0
  have h332 : ∀ h k₁ s : ℝ, 0 < h → 0 < k₁ → s ^ 2 = 1 →
      ∃ K : ℝ, eq332Expr f g g' B DB D2B Q h k₁ 1 K ξᵢ ξⱼ (s • ξₖ) = 0 := by
    intro h k₁ s hh hk₁ hs
    have hfr := isPointwiseNullFrenetFrame3D_scale hframe one_ne_zero hs
    rw [one_smul, inv_one, one_smul] at hfr
    obtain ⟨ε, γ, N, W, hε, hγ0, hζ0, hN0, hW0, hnull, hN_c, hW_c, hframeOn, hfrenet⟩ :=
      exists_local_nullHelix3D_of_pointwiseFrame Q hfr h k₁ 1
    obtain ⟨K, hK⟩ := hpreserve γ ε h k₁ 1 hε hh hk₁ one_pos
      ⟨hnull, N, W, hN_c, hW_c, hframeOn, hfrenet⟩
    exact ⟨K, eq332_of_gauss_three_normalOn hf hε hnull hγ0 hW_c hfrenet
      ⟨hζ0, hN0, hW0⟩ (hK 0 ⟨neg_lt_zero.mpr hε, hε⟩)⟩
  have h333 : ∀ h k₁ : ℝ, 0 < h → 0 < k₁ →
      (8 * k₁ ^ 2) • B Q ξᵢ ξⱼ + (12 * h) • DB Q ξᵢ ξᵢ ξᵢ +
        (2 : ℝ) • D2B Q ξᵢ ξᵢ ξᵢ ξᵢ + (6 * k₁ ^ 2) • B Q ξₖ ξₖ = 0 := by
    intro h k₁ hh hk₁
    obtain ⟨K₁, hpos⟩ := h332 h k₁ 1 hh hk₁ (by norm_num)
    obtain ⟨K₂, hneg⟩ := h332 h k₁ (-1) hh hk₁ (by norm_num)
    rw [one_smul] at hpos; rw [neg_one_smul] at hneg
    have h3 := eq333_of_eq332 hpos hneg
    simp only [eq333Expr, hBii, hshape0, smul_zero, zero_add, LinearMap.zero_apply,
      map_zero, sub_zero] at h3
    exact h3
  have E12 := h333 1 2 (by norm_num) (by norm_num)
  have E11 := h333 1 1 (by norm_num) (by norm_num)
  have hcomb := congrArg₂ (· - ·) E12 E11
  rw [sub_zero] at hcomb
  have h6 : (6 : ℝ) • ((4 : ℝ) • B Q ξᵢ ξⱼ + (3 : ℝ) • B Q ξₖ ξₖ) = 0 := by
    calc (6 : ℝ) • ((4 : ℝ) • B Q ξᵢ ξⱼ + (3 : ℝ) • B Q ξₖ ξₖ) = _ := by module
      _ = 0 := hcomb
  exact (smul_eq_zero.mp h6).resolve_left (by norm_num)

/-- **Theorem 3.2 (Strictly positive curvatures form)**: Let `(M, g)` be a `3`-dimensional
semi-Riemannian manifold of index `2` and `f : (M, g) → (M', g')` a `C^∞` semi-Riemannian
isometric immersion. If every local 3D null helix `γ` on `(-ε, ε)` (`0 < ε`) with strictly
positive constant curvatures `0 < h`, `0 < k₁`, `0 < k₂` is mapped to a curve `f ∘ γ` satisfying
`∇̃_ζ'³ ζ' = K • ∇̃_ζ' ζ'` on `(-ε, ε)` for some constant `K : ℝ`, then `f` is totally geodesic
(`secondFundamentalForm f g g' = 0`). -/
theorem isTotallyGeodesic_of_posNullHelix_preserved
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [I.Boundaryless] [T2Space M']
    (hdim : Module.finrank ℝ E = 3) (hindex : ∀ x : M, (g.signature x).2 = 2)
    (hf : IsSemiRiemannianIsometricImmersion g g' f)
    (hpreserve : ∀ (γ : ℝ → M) (ε h k₁ k₂ : ℝ), 0 < ε → 0 < h → 0 < k₁ → 0 < k₂ →
      IsNullHelix3DOn g γ (Ioo (-ε) ε) h k₁ k₂ →
      ∃ K : ℝ, IsThirdOrderNullHelixOn g' (f ∘ γ) (Ioo (-ε) ε) K) :
    IsTotallyGeodesic f g g' :=
  secondFF_eq_zero_of_four_add_three_eq_zero hdim hindex
    (secondFundamentalForm f g g') (secondFundamentalForm_symm hf)
    (fun _ _ _ _ hframe ↦
      four_secondFF_add_three_secondFF_eq_zero_of_nullHelix_preserved hf hpreserve hframe)

/-- **Theorem 3.2 (Primary statement)**: Let `(M, g)` be a `3`-dimensional semi-Riemannian
manifold of index `2` and `f : (M, g) → (M', g')` a `C^∞` semi-Riemannian isometric immersion.
If every local 3D null helix `γ` on `(-ε, ε)` (`0 < ε`) with constant curvatures `h ≠ 0, k₁, k₂`
is mapped to a curve `f ∘ γ` satisfying `∇̃_ζ'³ ζ' = K • ∇̃_ζ' ζ'` on `(-ε, ε)` for some
constant `K : ℝ`, then `f` is totally geodesic (`secondFundamentalForm f g g' = 0`). -/
theorem isTotallyGeodesic_of_nullHelix_preserved
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [I.Boundaryless] [T2Space M']
    (hdim : Module.finrank ℝ E = 3) (hindex : ∀ x : M, (g.signature x).2 = 2)
    (hf : IsSemiRiemannianIsometricImmersion g g' f)
    (hpreserve : ∀ (γ : ℝ → M) (ε h k₁ k₂ : ℝ), 0 < ε → h ≠ 0 →
      IsNullHelix3DOn g γ (Ioo (-ε) ε) h k₁ k₂ →
      ∃ K : ℝ, IsThirdOrderNullHelixOn g' (f ∘ γ) (Ioo (-ε) ε) K) :
    IsTotallyGeodesic f g g' :=
  isTotallyGeodesic_of_posNullHelix_preserved hdim hindex hf
    fun γ ε h k₁ k₂ hε hh _ _ hγ ↦ hpreserve γ ε h k₁ k₂ hε (ne_of_gt hh) hγ

/-- **Theorem 3.2 (Ambient 3D null-helix form)**: If every local 3D null helix `γ` on `(-ε, ε)`
with constant curvatures `h ≠ 0, k₁, k₂` in `(M³₂, g)` is mapped to a 3D null helix `f ∘ γ` on
`(-ε, ε)` with constant curvatures `(H', K₁', K₂')` in `(M', g')`, then `f` is totally
geodesic. -/
theorem isTotallyGeodesic_of_isNullHelix3DOn_preserved
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [I.Boundaryless] [T2Space M']
    (hdim : Module.finrank ℝ E = 3) (hindex : ∀ x : M, (g.signature x).2 = 2)
    (hf : IsSemiRiemannianIsometricImmersion g g' f)
    (hpreserve : ∀ (γ : ℝ → M) (ε h k₁ k₂ : ℝ), 0 < ε → h ≠ 0 →
      IsNullHelix3DOn g γ (Ioo (-ε) ε) h k₁ k₂ →
      ∃ H' K₁' K₂' : ℝ, IsNullHelix3DOn g' (f ∘ γ) (Ioo (-ε) ε) H' K₁' K₂') :
    IsTotallyGeodesic f g g' :=
  isTotallyGeodesic_of_posNullHelix_preserved hdim hindex hf fun γ ε h k₁ k₂ hε hh _ _ hγ ↦
    let ⟨H', K₁', K₂', hγ'⟩ := hpreserve γ ε h k₁ k₂ hε (ne_of_gt hh) hγ
    ⟨H' ^ 2 + 2 * K₁' * K₂', isThirdOrderNullHelixOn_of_isNullHelix3DOn isOpen_Ioo hγ'⟩

/-- **Theorem 3.2 (Totally umbilical specialization)**: If `f : (M³₂, g) → (M', g')` is a totally
umbilical isometric immersion preserving null helices, then `f` is totally geodesic. -/
theorem isTotallyGeodesic_of_isTotallyUmbilical_of_nullHelix_preserved
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [I.Boundaryless] [T2Space M']
    (hdim : Module.finrank ℝ E = 3) (hindex : ∀ x : M, (g.signature x).2 = 2)
    (hf : IsSemiRiemannianIsometricImmersion g g' f)
    (humb : IsTotallyUmbilical f g g')
    (hpreserve : ∀ (γ : ℝ → M) (ε h k₁ k₂ : ℝ), 0 < ε → h ≠ 0 →
      IsNullHelix3DOn g γ (Ioo (-ε) ε) h k₁ k₂ →
      ∃ K : ℝ, IsThirdOrderNullHelixOn g' (f ∘ γ) (Ioo (-ε) ε) K) :
    IsTotallyGeodesic f g g' := by
  intro Q u v
  obtain ⟨ξᵢ, ξⱼ, _, hframe⟩ := exists_pointwiseNullFrenetFrame3D hdim hindex Q
  have hgeod := isTotallyGeodesic_of_posNullHelix_preserved hdim hindex hf
    (fun γ ε h k₁ k₂ hε hh _ _ hγ ↦ hpreserve γ ε h k₁ k₂ hε (ne_of_gt hh) hγ)
  have hH0 : meanCurvature f g g' Q = 0 := by
    have h0 := hgeod Q ξᵢ ξⱼ
    rw [humb Q ξᵢ ξⱼ, hframe.2.2.1, one_smul] at h0
    exact h0
  rw [humb Q u v, hH0, smul_zero]

/-- **Obstruction to a Riemannian ambient manifold (cf. `.tex:553`)**: A nonempty `3`-dimensional
semi-Riemannian manifold `(M, g)` of index `2` admits no semi-Riemannian isometric immersion into a
Riemannian manifold `(M', g')` (`0 ≤ g' y v v`). -/
theorem not_isSemiRiemannianIsometricImmersion_of_riemannian [Nonempty M]
    (hdim : Module.finrank ℝ E = 3) (hindex : ∀ x : M, (g.signature x).2 = 2)
    (hriem : ∀ (y : M') (v : TangentSpace I' y), 0 ≤ g' y v v) :
    ¬ IsSemiRiemannianIsometricImmersion g g' f := by
  intro hf
  let Q : M := Classical.arbitrary M
  obtain ⟨_, _, ξₖ, _, _, _, hkk, _, _⟩ := exists_pointwiseNullFrenetFrame3D hdim hindex Q
  have h0 : 0 ≤ g' (f Q) (mfderiv I I' f Q ξₖ) (mfderiv I I' f Q ξₖ) :=
    hriem (f Q) (mfderiv I I' f Q ξₖ)
  rw [((isSemiRiemannianIsometricImmersion_def g g' f).mp hf).2 Q ξₖ ξₖ, hkk] at h0
  norm_num at h0

end Theorem32

end Papers.arxiv_2511_16267
