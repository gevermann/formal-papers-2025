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

public import Papers.arxiv_2511_16267.NullHelix3D

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame

/-!
# Pointwise Null Frenet Frames and Local Existence of 3D Null Helices

Pointwise null Frenet frames at a point `Q ∈ M` and local existence of smooth (`C^∞`) null helices
with arbitrary initial pointwise null Frenet frame `(ξᵢ, ξⱼ, ξₖ)` and arbitrary constant curvatures
`(h, k₁, k₂)` on any boundaryless semi-Riemannian manifold `(M, g)` (in particular, existence of
pointwise frames on any `3`-dimensional semi-Riemannian manifold of index `2`).

All constructions and proofs are carried out under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) using Sylvester's law of inertia (`TauCeti.LinearAlgebra`) and
Picard–Lindelöf existence/uniqueness (`Mathlib.Analysis.ODE`).

## Main declarations

* `Papers.arxiv_2511_16267.IsPointwiseNullFrenetFrame3D`: pointwise null Frenet frame condition at
  `Q ∈ M` (Eq. 3.12).
* `Papers.arxiv_2511_16267.isPointwiseNullFrenetFrame3D_def`,
  `Papers.arxiv_2511_16267.isPointwiseNullFrenetFrame3D_iff`,
  `Papers.arxiv_2511_16267.isPointwiseNullFrenetFrame3D_neg_third`,
  `Papers.arxiv_2511_16267.isPointwiseNullFrenetFrame3D_scale_first_second`,
  `Papers.arxiv_2511_16267.isPointwiseNullFrenetFrame3D_neg_first_second`: definitional
  unfolding and frame symmetry transformations.
* `Papers.arxiv_2511_16267.exists_pointwiseNullFrenetFrame3D`: every `3`-dimensional
  semi-Riemannian manifold `(M, g)` of index `2` admits a pointwise 3D null Frenet frame at every
  point `Q ∈ M`.
* `Papers.arxiv_2511_16267.exists_local_nullHelix3D_of_pointwiseFrame`,
  `Papers.arxiv_2511_16267.exists_isNullHelix3DOn_of_pointwiseFrame`: local existence of a
  smooth 3D null helix on `(-ε, ε)` realizing any initial pointwise null Frenet frame and any
  constant curvatures `(h, k₁, k₂)`.

## Source correspondence

* `null_helices_in_M23.tex`
  (`arXiv:2511.16267v2`), Section 3, Eq. (2.3) and Theorem 3 setup.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Metric QuadraticForm Set
  TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2511_16267

/-! ### 1. Pointwise 3D Null Frenet Frames -/

section PointwiseFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A triple `(ξᵢ, ξⱼ, ξₖ)` in `T_Q M` is a *pointwise 3D null Frenet frame*
at `Q ∈ M` with respect to `g` if `g_Q(ξᵢ, ξᵢ) = g_Q(ξⱼ, ξⱼ) = 0`, `g_Q(ξᵢ, ξⱼ) = 1`,
`g_Q(ξₖ, ξₖ) = -1`, and `g_Q(ξᵢ, ξₖ) = g_Q(ξⱼ, ξₖ) = 0`. -/
@[expose] def IsPointwiseNullFrenetFrame3D
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Q : M) (ξᵢ ξⱼ ξₖ : TangentSpace I Q) : Prop :=
  g Q ξᵢ ξᵢ = 0 ∧ g Q ξⱼ ξⱼ = 0 ∧ g Q ξᵢ ξⱼ = 1 ∧
    g Q ξₖ ξₖ = -1 ∧ g Q ξᵢ ξₖ = 0 ∧ g Q ξⱼ ξₖ = 0

/-- Definitional unfolding of `IsPointwiseNullFrenetFrame3D`. -/
theorem isPointwiseNullFrenetFrame3D_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Q : M) (ξᵢ ξⱼ ξₖ : TangentSpace I Q) :
    IsPointwiseNullFrenetFrame3D g Q ξᵢ ξⱼ ξₖ =
      (g Q ξᵢ ξᵢ = 0 ∧ g Q ξⱼ ξⱼ = 0 ∧ g Q ξᵢ ξⱼ = 1 ∧
        g Q ξₖ ξₖ = -1 ∧ g Q ξᵢ ξₖ = 0 ∧ g Q ξⱼ ξₖ = 0) := rfl

/-- Equivalence unfolding `IsPointwiseNullFrenetFrame3D`. -/
@[simp, grind =]
theorem isPointwiseNullFrenetFrame3D_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Q : M) (ξᵢ ξⱼ ξₖ : TangentSpace I Q) :
    IsPointwiseNullFrenetFrame3D g Q ξᵢ ξⱼ ξₖ ↔
      g Q ξᵢ ξᵢ = 0 ∧ g Q ξⱼ ξⱼ = 0 ∧ g Q ξᵢ ξⱼ = 1 ∧
        g Q ξₖ ξₖ = -1 ∧ g Q ξᵢ ξₖ = 0 ∧ g Q ξⱼ ξₖ = 0 := Iff.rfl

/-- Rescaling `(ξᵢ, ξⱼ, ξₖ) ↦ (ξᵢ, ξⱼ, -ξₖ)` preserves `IsPointwiseNullFrenetFrame3D`. -/
theorem isPointwiseNullFrenetFrame3D_neg_third
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {Q : M}
    {ξᵢ ξⱼ ξₖ : TangentSpace I Q}
    (hframe : IsPointwiseNullFrenetFrame3D g Q ξᵢ ξⱼ ξₖ) :
    IsPointwiseNullFrenetFrame3D g Q ξᵢ ξⱼ (-ξₖ) := by
  obtain ⟨hii, hjj, hij, hkk, hik, hjk⟩ := hframe
  refine ⟨hii, hjj, hij, ?_, ?_, ?_⟩
  · simp [map_neg, hkk]
  · simp [map_neg, hik]
  · simp [map_neg, hjk]

/-- Rescaling `(ξᵢ, ξⱼ, ξₖ) ↦ (r • ξᵢ, r⁻¹ • ξⱼ, ξₖ)` for `r ≠ 0` preserves
`IsPointwiseNullFrenetFrame3D`. -/
theorem isPointwiseNullFrenetFrame3D_scale_first_second
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {Q : M}
    {ξᵢ ξⱼ ξₖ : TangentSpace I Q}
    (hframe : IsPointwiseNullFrenetFrame3D g Q ξᵢ ξⱼ ξₖ) {r : ℝ} (hr : r ≠ 0) :
    IsPointwiseNullFrenetFrame3D g Q (r • ξᵢ) (r⁻¹ • ξⱼ) ξₖ := by
  obtain ⟨hii, hjj, hij, hkk, hik, hjk⟩ := hframe
  refine ⟨?_, ?_, ?_, hkk, ?_, ?_⟩
  · simp [map_smul, hii]
  · simp [map_smul, hjj]
  · simp only [map_smul, smul_apply, smul_eq_mul, hij, mul_one, inv_mul_cancel₀ hr]
  · simp [map_smul, hik]
  · simp [map_smul, hjk]

/-- Rescaling `(ξᵢ, ξⱼ, ξₖ) ↦ (-ξᵢ, -ξⱼ, ξₖ)` preserves `IsPointwiseNullFrenetFrame3D`. -/
theorem isPointwiseNullFrenetFrame3D_neg_first_second
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {Q : M}
    {ξᵢ ξⱼ ξₖ : TangentSpace I Q}
    (hframe : IsPointwiseNullFrenetFrame3D g Q ξᵢ ξⱼ ξₖ) :
    IsPointwiseNullFrenetFrame3D g Q (-ξᵢ) (-ξⱼ) ξₖ := by
  obtain ⟨hii, hjj, hij, hkk, hik, hjk⟩ := hframe
  refine ⟨?_, ?_, ?_, hkk, ?_, ?_⟩
  · simp [map_neg, hii]
  · simp [map_neg, hjj]
  · simp [map_neg, hij]
  · simp [map_neg, hik]
  · simp [map_neg, hjk]

/-- Every `3`-dimensional semi-Riemannian manifold `(M, g)` of index `2` admits a pointwise 3D
null Frenet frame `(ξᵢ, ξⱼ, ξₖ)` at every point `Q ∈ M`. -/
theorem exists_pointwiseNullFrenetFrame3D
    (hdim : Module.finrank ℝ E = 3)
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hindex : ∀ x : M, (g.signature x).2 = 2)
    (Q : M) :
    ∃ ξᵢ ξⱼ ξₖ : TangentSpace I Q, IsPointwiseNullFrenetFrame3D g Q ξᵢ ξⱼ ξₖ := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  let q : QuadraticForm ℝ (TangentSpace I Q) := (g Q).toBilinForm.toQuadraticMap
  have hq_nd : q.Nondegenerate :=
    (g.nondegenerate Q).toQuadraticMap (LinearMap.BilinForm.isSymm_iff_flip.mp (g.symm Q))
  have hsig : sigNeg q = 2 := by
    simpa [q, g.signature_snd Q] using hindex Q
  obtain ⟨e⟩ := QuadraticForm.equivalent_weightedSumSquares_ite_lt_sigNeg q hq_nd
  have hdimT : Module.finrank ℝ (TangentSpace I Q) = 3 := hdim
  let w : Fin (Module.finrank ℝ (TangentSpace I Q)) → ℝ :=
    fun i ↦ if i.val < sigNeg q then (-1 : ℝ) else 1
  let qw := QuadraticMap.weightedSumSquares ℝ w
  have he_app : ∀ v, q (e.symm v) = qw v := fun v ↦ e.symm.map_app v
  have hg_polar : ∀ u v : TangentSpace I Q,
      g Q u v = (1 / 2 : ℝ) * (q (u + v) - q u - q v) := fun u v ↦ by
    have h1 : q (u + v) = g Q (u + v) (u + v) := rfl
    have h2 : q u = g Q u u := rfl
    have h3 : q v = g Q v v := rfl
    rw [h1, h2, h3]
    simp only [map_add, add_apply, g.apply_comm Q v u]
    ring
  let i0 : Fin (Module.finrank ℝ (TangentSpace I Q)) := ⟨0, by omega⟩
  let i1 : Fin (Module.finrank ℝ (TangentSpace I Q)) := ⟨1, by omega⟩
  let i2 : Fin (Module.finrank ℝ (TangentSpace I Q)) := ⟨2, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [Fin.ext_iff, i0, i1]
  have hi02 : i0 ≠ i2 := by simp [Fin.ext_iff, i0, i2]
  have hi12 : i1 ≠ i2 := by simp [Fin.ext_iff, i1, i2]
  have huniv : (Finset.univ : Finset (Fin (Module.finrank ℝ (TangentSpace I Q)))) =
      {i0, i1, i2} := by
    ext ⟨v, hv⟩
    have hv3 : v < 3 := hdimT ▸ hv
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      i0, i1, i2]
    interval_cases v <;> decide
  have hqw : ∀ x, qw x = -(x i0) ^ 2 - (x i1) ^ 2 + (x i2) ^ 2 := fun x ↦ by
    simp only [qw, QuadraticMap.weightedSumSquares_apply, huniv]
    rw [Finset.sum_insert (by simp [hi01, hi02]), Finset.sum_insert (by simp [hi12]),
      Finset.sum_singleton]
    have hw0 : w i0 = -1 := by simp [w, i0, hsig]
    have hw1 : w i1 = -1 := by simp [w, i1, hsig]
    have hw2 : w i2 = 1 := by simp [w, i2, hsig]
    rw [hw0, hw1, hw2]
    ring
  have hg_coord : ∀ u v,
      g Q (e.symm u) (e.symm v) = -(u i0 * v i0) - u i1 * v i1 + u i2 * v i2 := fun u v ↦ by
    rw [hg_polar, ← map_add, he_app, he_app, he_app, hqw, hqw, hqw]
    simp only [Pi.add_apply]
    ring
  let s2 : ℝ := 1 / Real.sqrt 2
  have hs2_sq : s2 ^ 2 = 1 / 2 := by
    simp only [s2, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let aᵢ : Fin (Module.finrank ℝ (TangentSpace I Q)) → ℝ :=
    s2 • Pi.single i2 1 + s2 • Pi.single i0 1
  let aⱼ : Fin (Module.finrank ℝ (TangentSpace I Q)) → ℝ :=
    s2 • Pi.single i2 1 - s2 • Pi.single i0 1
  let aₖ : Fin (Module.finrank ℝ (TangentSpace I Q)) → ℝ := Pi.single i1 1
  refine ⟨e.symm aᵢ, e.symm aⱼ, e.symm aₖ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hg_coord]
    simp only [aᵢ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      hi01.symm, hi02.symm, ↓reduceIte, mul_one, mul_zero, add_zero]
    ring_nf; simp only [hi02, hi12, ↓reduceIte, hs2_sq]; norm_num
  · rw [hg_coord]
    simp only [aⱼ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      hi01.symm, hi02.symm, ↓reduceIte, mul_one, mul_zero, sub_zero]
    ring_nf; simp only [hi02, hi12, ↓reduceIte, hs2_sq]; norm_num
  · rw [hg_coord]
    simp only [aᵢ, aⱼ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      hi01.symm, hi02.symm, ↓reduceIte, mul_one, mul_zero, add_zero, sub_zero]
    ring_nf; simp only [hi02, hi12, ↓reduceIte, hs2_sq]; norm_num
  · rw [hg_coord]
    simp only [aₖ, Pi.single_apply, hi01, hi12.symm, ↓reduceIte]
    norm_num
  · rw [hg_coord]
    simp only [aᵢ, aₖ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      hi01, hi01.symm, hi02.symm, hi12, hi12.symm, ↓reduceIte]
    norm_num
  · rw [hg_coord]
    simp only [aⱼ, aₖ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      hi01, hi01.symm, hi02.symm, hi12, hi12.symm, ↓reduceIte]
    norm_num

end PointwiseFrame

/-! ### 2. Local Existence of Smooth 3D Null Helices -/

section LocalExistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma contDiffOn_chart_christoffelMap
    [FiniteDimensional ℝ E]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (Q : M) :
    ContDiffOn ℝ ∞
      (fun x : E ↦ christoffelMap (Module.finBasis ℝ E)
        (g.leviCivitaConnection.isCovariantDerivativeOn
          (s := (trivializationAt E (TangentSpace I) Q).baseSet))
        ((extChartAt I Q).symm x))
      (extChartAt I Q).target := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1 + 1) M := by
    simpa using (inferInstance : IsManifold I ∞ M)
  let _ : ContMDiffVectorBundle ((∞ : ℕ∞ω) + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let trivQ := trivializationAt E (TangentSpace I) Q
  let _ : ContMDiffCovariantDerivativeOn E ∞ g.leviCivitaConnection.toFun trivQ.baseSet :=
    ⟨fun hY ↦ g.isLeviCivitaConnection_leviCivitaConnection.contMDiffOn le_rfl
      trivQ.open_baseSet hY⟩
  have hΓ : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E) ∞
      (christoffelMap (Module.finBasis ℝ E)
        (g.leviCivitaConnection.isCovariantDerivativeOn (s := trivQ.baseSet)))
      trivQ.baseSet :=
    contMDiffOn_christoffelMap (Module.finBasis ℝ E)
      (g.leviCivitaConnection.isCovariantDerivativeOn (s := trivQ.baseSet))
  have hmaps : MapsTo (extChartAt I Q).symm (extChartAt I Q).target trivQ.baseSet := fun x hx ↦ by
    rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I Q]
    exact (extChartAt I Q).map_target hx
  exact (hΓ.comp (contMDiffOn_extChartAt_symm Q) hmaps).contDiffOn

private def nullHelixODEField
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (h k₁ k₂ : ℝ)
    (p : E × E × E × E) : E × E × E × E :=
  (p.2.1,
    -Γ p.1 p.2.1 p.2.1 + h • p.2.1 + k₁ • p.2.2.2,
    -Γ p.1 p.2.2.1 p.2.1 + (-h) • p.2.2.1 + k₂ • p.2.2.2,
    -Γ p.1 p.2.2.2 p.2.1 + k₂ • p.2.1 + k₁ • p.2.2.1)

private lemma contDiffOn_nullHelixODEField
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {U : Set E} (hΓ : ContDiffOn ℝ ∞ Γ U) (h k₁ k₂ : ℝ) :
    ContDiffOn ℝ ∞ (nullHelixODEField Γ h k₁ k₂) (U ×ˢ (Set.univ : Set (E × E × E))) := by
  let S : Set (E × E × E × E) := U ×ˢ Set.univ
  have hx : ContDiffOn ℝ ∞ (fun p : E × E × E × E ↦ p.1) S := contDiffOn_fst
  have hvζ : ContDiffOn ℝ ∞ (fun p : E × E × E × E ↦ p.2.1) S :=
    contDiffOn_fst.comp contDiffOn_snd (mapsTo_univ _ _)
  have hvN : ContDiffOn ℝ ∞ (fun p : E × E × E × E ↦ p.2.2.1) S :=
    contDiffOn_fst.comp (contDiffOn_snd.comp contDiffOn_snd (mapsTo_univ _ _)) (mapsTo_univ _ _)
  have hvW : ContDiffOn ℝ ∞ (fun p : E × E × E × E ↦ p.2.2.2) S :=
    contDiffOn_snd.comp (contDiffOn_snd.comp contDiffOn_snd (mapsTo_univ _ _)) (mapsTo_univ _ _)
  have hΓp : ContDiffOn ℝ ∞ (fun p : E × E × E × E ↦ Γ p.1) S :=
    hΓ.comp contDiffOn_fst fun _ hp ↦ hp.1
  have h2 : ContDiffOn ℝ ∞
      (fun p : E × E × E × E ↦ -Γ p.1 p.2.1 p.2.1 + h • p.2.1 + k₁ • p.2.2.2) S :=
    (((hΓp.clm_apply hvζ).clm_apply hvζ).neg.add (contDiffOn_const.smul hvζ)).add
      (contDiffOn_const.smul hvW)
  have h3 : ContDiffOn ℝ ∞
      (fun p : E × E × E × E ↦ -Γ p.1 p.2.2.1 p.2.1 + (-h) • p.2.2.1 + k₂ • p.2.2.2) S :=
    (((hΓp.clm_apply hvN).clm_apply hvζ).neg.add (contDiffOn_const.smul hvN)).add
      (contDiffOn_const.smul hvW)
  have h4 : ContDiffOn ℝ ∞
      (fun p : E × E × E × E ↦ -Γ p.1 p.2.2.2 p.2.1 + k₂ • p.2.1 + k₁ • p.2.2.1) S :=
    (((hΓp.clm_apply hvW).clm_apply hvζ).neg.add (contDiffOn_const.smul hvζ)).add
      (contDiffOn_const.smul hvN)
  exact hvζ.prodMk (h2.prodMk (h3.prodMk h4))

private lemma contDiffOn_infty_of_hasDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → F} {s : Set F} (hf : ContDiffOn ℝ ∞ f s) {y : ℝ → F} {a b : ℝ}
    (hy' : ∀ t ∈ Ioo a b, HasDerivAt y (f (y t)) t)
    (hys : ∀ t ∈ Ioo a b, y t ∈ s) :
    ContDiffOn ℝ ∞ y (Ioo a b) := by
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero =>
    exact contDiffOn_zero.mpr (HasDerivAt.continuousOn fun t ht ↦ hy' t ht)
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun t ht ↦ (hy' t ht).differentiableAt.differentiableWithinAt,
      fun hω ↦ by simp at hω, ?_⟩
    have hcomp : ContDiffOn ℝ n (fun t ↦ f (y t)) (Ioo a b) :=
      hf.of_le (by simp) |>.comp ih hys
    exact hcomp.congr fun t ht ↦ (hy' t ht).deriv

private lemma contMDiffOn_totalSpaceMk_symmL
    (Q : M) {γ : ℝ → M} {s : Set ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s)
    (hγ_base : ∀ t ∈ s, γ t ∈ (trivializationAt E (TangentSpace I) Q).baseSet)
    {v : ℝ → E} (hv : ContDiffOn ℝ ∞ v s) :
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun r ↦ TotalSpace.mk' E (γ r)
        ((trivializationAt E (TangentSpace I) Q).symmL ℝ (γ r) (v r))) s := by
  have hadd : (∞ : ℕ∞ω) + 1 = ∞ := by simp
  have : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa only [hadd] using ‹IsManifold I ∞ M›
  have : IsManifold I ((1 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by norm_num)
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let trivQ := trivializationAt E (TangentSpace I) Q
  have hmaps : MapsTo
      (fun r ↦ TotalSpace.mk' E (γ r) (trivQ.symmL ℝ (γ r) (v r))) s trivQ.source := by
    intro r hr
    rw [TangentBundle.trivializationAt_source (I := I)]
    exact (TangentBundle.trivializationAt_baseSet (I := I) Q) ▸ hγ_base r hr
  rw [trivQ.contMDiffOn_iff hmaps]
  refine ⟨hγ, hv.contMDiffOn.congr fun r hr ↦ ?_⟩
  change (trivQ ⟨γ r, trivQ.symmL ℝ (γ r) (v r)⟩).2 = v r
  rw [← trivQ.continuousLinearMapAt_apply_of_mem (R := ℝ) (hγ_base r hr),
    trivQ.continuousLinearMapAt_symmL (R := ℝ) (hγ_base r hr) (v r)]

private lemma curveVelocity_eq_symmL
    (Q : M) {γ : ℝ → M} {s : Set ℝ} (hs : IsOpen s)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s)
    (hγ_base : ∀ t ∈ s, γ t ∈ (trivializationAt E (TangentSpace I) Q).baseSet)
    {x_c : ℝ → E} (hx_c : ∀ t ∈ s, extChartAt I Q (γ t) = x_c t)
    {t : ℝ} (ht : t ∈ s) :
    curveVelocity I γ t =
      (trivializationAt E (TangentSpace I) Q).symmL ℝ (γ t) (deriv x_c t) := by
  let trivQ := trivializationAt E (TangentSpace I) Q
  have hγ_at : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
    ((hγ t ht).contMDiffAt (hs.mem_nhds ht)).mdifferentiableAt (by simp)
  have hmf : HasMFDerivAt[univ] γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (curveVelocity I γ t)) := by
    rw [← curveVelocityWithin_univ]
    exact hasMFDerivWithinAt_curveVelocityWithin hγ_at.mdifferentiableWithinAt
  have hvel := derivWithin_extChartAt_comp γ (hγ_base t ht) uniqueDiffWithinAt_univ hmf
  rw [derivWithin_univ] at hvel
  have heq : (extChartAt I Q ∘ γ) =ᶠ[𝓝 t] x_c :=
    Filter.eventually_of_mem (hs.mem_nhds ht) fun r hr ↦ hx_c r hr
  rw [heq.deriv_eq] at hvel
  have hsym := congrArg (trivQ.symmL ℝ (γ t)) hvel
  rw [trivQ.symmL_continuousLinearMapAt (R := ℝ) (hγ_base t ht)] at hsym
  exact hsym.symm

private lemma alongCurve_eq_symmL_add_christoffel
    [FiniteDimensional ℝ E]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (Q : M) {γ : ℝ → M} {s : Set ℝ} (hs : IsOpen s)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s)
    (hγ_base : ∀ t ∈ s, γ t ∈ (trivializationAt E (TangentSpace I) Q).baseSet)
    {V : ∀ t, TangentSpace I (γ t)}
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (V r)) s)
    {v_c x_c : ℝ → E}
    (hv_c : ∀ t ∈ s, V t = (trivializationAt E (TangentSpace I) Q).symmL ℝ (γ t) (v_c t))
    (hx_c : ∀ t ∈ s, extChartAt I Q (γ t) = x_c t)
    {t : ℝ} (ht : t ∈ s) :
    alongCurve cov γ V t =
      (trivializationAt E (TangentSpace I) Q).symmL ℝ (γ t)
        (deriv v_c t +
          christoffelMap (Module.finBasis ℝ E)
            (cov.isCovariantDerivativeOn
              (s := (trivializationAt E (TangentSpace I) Q).baseSet))
            (γ t) (v_c t) (deriv x_c t)) := by
  let trivQ := trivializationAt E (TangentSpace I) Q
  have hγ_at : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
    ((hγ t ht).contMDiffAt (hs.mem_nhds ht)).mdifferentiableAt (by simp)
  have hV_at : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) t :=
    differentiableAt_sectionCoord_of_contMDiffOn hs ht hV
  rw [← alongCurveWithin_univ,
    ← CovariantDerivative.symmL_alongCurveInChartWithin cov γ V (hγ_base t ht)
      hγ_at.mdifferentiableWithinAt hV_at.differentiableWithinAt,
    CovariantDerivative.alongCurveInChartWithin_apply, derivWithin_univ, derivWithin_univ]
  have heq_v : sectionCoord ℝ (F := E) γ V Q =ᶠ[𝓝 t] v_c := by
    filter_upwards [hs.mem_nhds ht] with r hr
    rw [sectionCoord_apply, hv_c r hr,
      trivQ.continuousLinearMapAt_symmL (R := ℝ) (hγ_base r hr)]
  have heq_x : (extChartAt I Q ∘ γ) =ᶠ[𝓝 t] x_c :=
    Filter.eventually_of_mem (hs.mem_nhds ht) fun r hr ↦ hx_c r hr
  rw [heq_v.self_of_nhds, heq_v.deriv_eq, heq_x.deriv_eq]

private lemma hasDerivAt_quad {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {y : ℝ → F × F × F × F} {p : F × F × F × F} {t : ℝ} (h : HasDerivAt y p t) :
    HasDerivAt (fun r ↦ (y r).1) p.1 t ∧
    HasDerivAt (fun r ↦ (y r).2.1) p.2.1 t ∧
    HasDerivAt (fun r ↦ (y r).2.2.1) p.2.2.1 t ∧
    HasDerivAt (fun r ↦ (y r).2.2.2) p.2.2.2 t := by
  have h1 : HasDerivAt (fun r ↦ (y r).1) p.1 t :=
    (ContinuousLinearMap.fst ℝ F (F × F × F)).hasFDerivAt.comp_hasDerivAt t h
  have h234 : HasDerivAt (fun r ↦ (y r).2) p.2 t :=
    (ContinuousLinearMap.snd ℝ F (F × F × F)).hasFDerivAt.comp_hasDerivAt t h
  have h2 : HasDerivAt (fun r ↦ (y r).2.1) p.2.1 t :=
    (ContinuousLinearMap.fst ℝ F (F × F)).hasFDerivAt.comp_hasDerivAt t h234
  have h34 : HasDerivAt (fun r ↦ (y r).2.2) p.2.2 t :=
    (ContinuousLinearMap.snd ℝ F (F × F)).hasFDerivAt.comp_hasDerivAt t h234
  have h3 : HasDerivAt (fun r ↦ (y r).2.2.1) p.2.2.1 t :=
    (ContinuousLinearMap.fst ℝ F F).hasFDerivAt.comp_hasDerivAt t h34
  have h4 : HasDerivAt (fun r ↦ (y r).2.2.2) p.2.2.2 t :=
    (ContinuousLinearMap.snd ℝ F F).hasFDerivAt.comp_hasDerivAt t h34
  exact ⟨h1, h2, h3, h4⟩

private lemma symmL_eq_of_eq
    (triv : Trivialization E (TotalSpace.proj : TangentBundle I M → M))
    [Trivialization.IsLinear ℝ triv]
    {p q : M} (hpq : p = q) (v : E) :
    (triv.symmL ℝ p v : E) = (triv.symmL ℝ q v : E) := by
  subst hpq; rfl

private lemma isPointwiseNullFrenetFrame3D_of_eq
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {p q : M} (hpq : p = q)
    {u₁ v₁ w₁ : TangentSpace I p} {u₂ v₂ w₂ : TangentSpace I q}
    (hu : (u₁ : E) = u₂) (hv : (v₁ : E) = v₂) (hw : (w₁ : E) = w₂)
    (h : IsPointwiseNullFrenetFrame3D g q u₂ v₂ w₂) :
    IsPointwiseNullFrenetFrame3D g p u₁ v₁ w₁ := by
  subst hpq
  have hu' : u₁ = u₂ := hu
  have hv' : v₁ = v₂ := hv
  have hw' : w₁ = w₂ := hw
  subst hu' hv' hw'
  exact h

private abbrev vec6 (x₀ x₁ x₂ x₃ x₄ x₅ : ℝ) : Fin 6 → ℝ := ![x₀, x₁, x₂, x₃, x₄, x₅]

@[simp] private lemma vec6_0 (x₀ x₁ x₂ x₃ x₄ x₅ : ℝ) : vec6 x₀ x₁ x₂ x₃ x₄ x₅ 0 = x₀ := rfl
@[simp] private lemma vec6_1 (x₀ x₁ x₂ x₃ x₄ x₅ : ℝ) : vec6 x₀ x₁ x₂ x₃ x₄ x₅ 1 = x₁ := rfl
@[simp] private lemma vec6_2 (x₀ x₁ x₂ x₃ x₄ x₅ : ℝ) : vec6 x₀ x₁ x₂ x₃ x₄ x₅ 2 = x₂ := rfl
@[simp] private lemma vec6_3 (x₀ x₁ x₂ x₃ x₄ x₅ : ℝ) : vec6 x₀ x₁ x₂ x₃ x₄ x₅ 3 = x₃ := rfl
@[simp] private lemma vec6_4 (x₀ x₁ x₂ x₃ x₄ x₅ : ℝ) : vec6 x₀ x₁ x₂ x₃ x₄ x₅ 4 = x₄ := rfl
@[simp] private lemma vec6_5 (x₀ x₁ x₂ x₃ x₄ x₅ : ℝ) : vec6 x₀ x₁ x₂ x₃ x₄ x₅ 5 = x₅ := rfl

private def frameErrorLinearMap (h k₁ k₂ : ℝ) : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ vec6
        (2 * h * x 0 + 2 * k₁ * x 4)
        (-2 * h * x 1 + 2 * k₂ * x 5)
        (k₂ * x 4 + k₁ * x 5)
        (2 * k₂ * x 4 + 2 * k₁ * x 5)
        (k₂ * x 0 + k₁ * x 2 + k₁ * x 3 + h * x 4)
        (k₁ * x 1 + k₂ * x 2 + k₂ * x 3 - h * x 5)
      map_add' := fun x y ↦ by
        ext i
        fin_cases i <;> simp [vec6] <;> ring
      map_smul' := fun c x ↦ by
        ext i
        fin_cases i <;> simp [vec6] <;> ring }

private lemma isNullFrenetFrame3DOn_of_frenetEquations
    [FiniteDimensional ℝ E]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {γ : ℝ → M} {N W : ∀ t, TangentSpace I (γ t)}
    {ε h k₁ k₂ : ℝ} (hε : 0 < ε)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Ioo (-ε) ε))
    (hN : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (N r)) (Ioo (-ε) ε))
    (hW : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (W r)) (Ioo (-ε) ε))
    (h0 : IsPointwiseNullFrenetFrame3D g (γ 0) (curveVelocity I γ 0) (N 0) (W 0))
    (hfrenet : HasNullFrenetEquations3DOn g.leviCivitaConnection γ N W
      (fun _ ↦ h) (fun _ ↦ k₁) (fun _ ↦ k₂) (Ioo (-ε) ε)) :
    IsNullFrenetFrame3DOn g γ N W (Ioo (-ε) ε) := by
  let cov := g.leviCivitaConnection
  have hcompat : g.IsMetricCompatible cov :=
    g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  let ζ := curveVelocity I γ
  let L := frameErrorLinearMap h k₁ k₂
  let Φ : ℝ → (Fin 6 → ℝ) := fun t ↦ vec6
    (g (γ t) (ζ t) (ζ t))
    (g (γ t) (N t) (N t))
    (g (γ t) (ζ t) (N t) - 1)
    (g (γ t) (W t) (W t) + 1)
    (g (γ t) (ζ t) (W t))
    (g (γ t) (N t) (W t))
  obtain ⟨hζζ0, hNN0, hζN0, hWW0, hζW0, hNW0⟩ := h0
  have hΦ0 : Φ 0 = 0 := by
    ext i
    dsimp only [Φ, ζ]
    fin_cases i <;> simp [hζζ0, hNN0, hζN0, hWW0, hζW0, hNW0]
  have hΦ' : ∀ t ∈ Ioo (-ε) ε, HasDerivAt Φ (L (Φ t)) t := fun t ht ↦ by
    have hγ_at : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
      ((hγ t ht).contMDiffAt (isOpen_Ioo.mem_nhds ht)).mdifferentiableAt (by simp)
    have hζ_c : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ ζ (γ t)) t :=
      differentiableAt_sectionCoord_curveVelocityOn isOpen_Ioo ht hγ
    have hN_c : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ N (γ t)) t :=
      differentiableAt_sectionCoord_of_contMDiffOn isOpen_Ioo ht hN
    have hW_c : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) t :=
      differentiableAt_sectionCoord_of_contMDiffOn isOpen_Ioo ht hW
    obtain ⟨hFζ, hFN, hFW⟩ := hfrenet t ht
    have hd0 : HasDerivAt (fun r ↦ Φ r 0) (L (Φ t) 0) t := by
      have hval : g (γ t) (cov.alongCurve γ ζ t) (ζ t) +
          g (γ t) (ζ t) (cov.alongCurve γ ζ t) = L (Φ t) 0 := by
        dsimp only [L, frameErrorLinearMap, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk, Φ]
        rw [hFζ]
        simp only [vec6_0, vec6_4, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
        dsimp only [ζ]
        rw [g.apply_comm (γ t) (W t) (curveVelocity I γ t)]
        ring
      exact hval ▸ hcompat.hasDerivAt_apply_alongCurve hγ_at hζ_c hζ_c
    have hd1 : HasDerivAt (fun r ↦ Φ r 1) (L (Φ t) 1) t := by
      have hval : g (γ t) (cov.alongCurve γ N t) (N t) +
          g (γ t) (N t) (cov.alongCurve γ N t) = L (Φ t) 1 := by
        dsimp only [L, frameErrorLinearMap, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk, Φ]
        rw [hFN]
        simp only [vec6_1, vec6_5, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
        rw [g.apply_comm (γ t) (W t) (N t)]
        ring
      exact hval ▸ hcompat.hasDerivAt_apply_alongCurve hγ_at hN_c hN_c
    have hd2 : HasDerivAt (fun r ↦ Φ r 2) (L (Φ t) 2) t := by
      have hval : g (γ t) (cov.alongCurve γ ζ t) (N t) +
          g (γ t) (ζ t) (cov.alongCurve γ N t) = L (Φ t) 2 := by
        dsimp only [L, frameErrorLinearMap, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk, Φ]
        rw [hFζ, hFN]
        simp only [vec6_2, vec6_4, vec6_5, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
        dsimp only [ζ]
        rw [g.apply_comm (γ t) (N t) (W t), g.apply_comm (γ t) (curveVelocity I γ t) (W t)]
        ring
      exact hval ▸ (hcompat.hasDerivAt_apply_alongCurve hγ_at hζ_c hN_c).sub_const 1
    have hd3 : HasDerivAt (fun r ↦ Φ r 3) (L (Φ t) 3) t := by
      have hval : g (γ t) (cov.alongCurve γ W t) (W t) +
          g (γ t) (W t) (cov.alongCurve γ W t) = L (Φ t) 3 := by
        dsimp only [L, frameErrorLinearMap, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk, Φ]
        rw [hFW]
        simp only [vec6_3, vec6_4, vec6_5, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
        dsimp only [ζ]
        rw [g.apply_comm (γ t) (W t) (curveVelocity I γ t), g.apply_comm (γ t) (W t) (N t)]
        ring
      exact hval ▸ (hcompat.hasDerivAt_apply_alongCurve hγ_at hW_c hW_c).add_const 1
    have hd4 : HasDerivAt (fun r ↦ Φ r 4) (L (Φ t) 4) t := by
      have hval : g (γ t) (cov.alongCurve γ ζ t) (W t) +
          g (γ t) (ζ t) (cov.alongCurve γ W t) = L (Φ t) 4 := by
        dsimp only [L, frameErrorLinearMap, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk, Φ]
        rw [hFζ, hFW]
        simp only [vec6_0, vec6_2, vec6_3, vec6_4, map_add, map_smul, add_apply, smul_apply,
          smul_eq_mul]
        dsimp only [ζ]
        ring
      exact hval ▸ hcompat.hasDerivAt_apply_alongCurve hγ_at hζ_c hW_c
    have hd5 : HasDerivAt (fun r ↦ Φ r 5) (L (Φ t) 5) t := by
      have hval : g (γ t) (cov.alongCurve γ N t) (W t) +
          g (γ t) (N t) (cov.alongCurve γ W t) = L (Φ t) 5 := by
        dsimp only [L, frameErrorLinearMap, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk, Φ]
        rw [hFN, hFW]
        simp only [vec6_1, vec6_2, vec6_3, vec6_5, map_add, map_smul, add_apply, smul_apply,
          smul_eq_mul]
        dsimp only [ζ]
        rw [g.apply_comm (γ t) (N t) (curveVelocity I γ t)]
        ring
      exact hval ▸ hcompat.hasDerivAt_apply_alongCurve hγ_at hN_c hW_c
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact hd0
    · exact hd1
    · exact hd2
    · exact hd3
    · exact hd4
    · exact hd5
  have hzero : EqOn Φ (fun _ : ℝ ↦ (0 : Fin 6 → ℝ)) (Ioo (-ε) ε) :=
    ODE_solution_unique_of_mem_Ioo (v := fun _ : ℝ ↦ ⇑L) (s := fun _ : ℝ ↦ Set.univ)
      (fun _ _ ↦ L.lipschitzWith.lipschitzOnWith) ⟨neg_lt_zero.mpr hε, hε⟩
      (fun t ht ↦ ⟨hΦ' t ht, trivial⟩)
      (fun t _ ↦ ⟨by simpa only [map_zero] using hasDerivAt_const t (0 : Fin 6 → ℝ), trivial⟩)
      hΦ0
  intro t ht
  have hΦt := hzero ht
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact congrFun hΦt 0
  · exact congrFun hΦt 1
  · exact sub_eq_zero.mp (congrFun hΦt 2)
  · exact eq_neg_of_add_eq_zero_left (congrFun hΦt 3)
  · exact congrFun hΦt 4
  · exact congrFun hΦt 5

/-- **Local existence of smooth 3D null helices**: On any boundaryless semi-Riemannian manifold
`(M, g)`, given a point `Q ∈ M`, a pointwise 3D null Frenet frame `(ξᵢ, ξⱼ, ξₖ)` at `Q`, and
arbitrary constants `(h, k₁, k₂ : ℝ)`, there exist `ε > 0`, a smooth null curve `γ : ℝ → M`, and a
smooth 3D null Frenet frame `(N, W)` along `γ` on `(-ε, ε)` satisfying the 3D null Frenet equations
with constant curvatures `(h, k₁, k₂)` and initial conditions `γ(0) = Q`, `γ'(0) = ξᵢ`,
`N(0) = ξⱼ`, and `W(0) = ξₖ`. -/
theorem exists_local_nullHelix3D_of_pointwiseFrame
    [FiniteDimensional ℝ E] [I.Boundaryless]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (Q : M) {ξᵢ ξⱼ ξₖ : TangentSpace I Q}
    (hframe : IsPointwiseNullFrenetFrame3D g Q ξᵢ ξⱼ ξₖ)
    (h k₁ k₂ : ℝ) :
    ∃ (ε : ℝ) (γ : ℝ → M) (N W : ∀ t, TangentSpace I (γ t)),
      0 < ε ∧
      γ 0 = Q ∧
      curveVelocity I γ 0 = ξᵢ ∧
      N 0 = ξⱼ ∧
      W 0 = ξₖ ∧
      IsNullCurveOn g γ (Ioo (-ε) ε) ∧
      ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (N r)) (Ioo (-ε) ε) ∧
      ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (W r)) (Ioo (-ε) ε) ∧
      IsNullFrenetFrame3DOn g γ N W (Ioo (-ε) ε) ∧
      HasNullFrenetEquations3DOn g.leviCivitaConnection γ N W
        (fun _ ↦ h) (fun _ ↦ k₁) (fun _ ↦ k₂) (Ioo (-ε) ε) := by
  let e := extChartAt I Q
  let trivQ := trivializationAt E (TangentSpace I) Q
  let Γ : E → E →L[ℝ] E →L[ℝ] E := fun x ↦
    christoffelMap (Module.finBasis ℝ E)
      (g.leviCivitaConnection.isCovariantDerivativeOn (s := trivQ.baseSet)) (e.symm x)
  have hΓ : ContDiffOn ℝ ∞ Γ e.target := contDiffOn_chart_christoffelMap g Q
  let F := nullHelixODEField Γ h k₁ k₂
  let S : Set (E × E × E × E) := e.target ×ˢ Set.univ
  have hS_open : IsOpen S := (isOpen_extChartAt_target Q).prod isOpen_univ
  have hF : ContDiffOn ℝ ∞ F S := contDiffOn_nullHelixODEField hΓ h k₁ k₂
  let y₀ : E × E × E × E :=
    (e Q, trivQ.continuousLinearMapAt ℝ Q ξᵢ,
      trivQ.continuousLinearMapAt ℝ Q ξⱼ, trivQ.continuousLinearMapAt ℝ Q ξₖ)
  have hy₀_mem : y₀ ∈ S := ⟨mem_extChartAt_target Q, trivial⟩
  have hF_at : ContDiffAt ℝ 1 F y₀ := (hF.contDiffAt (hS_open.mem_nhds hy₀_mem)).of_le (by simp)
  obtain ⟨y, hy0, ε₀, hε₀, hy'⟩ :=
    ContDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ hF_at 0
  simp only [zero_sub, zero_add] at hy'
  have h0_mem₀ : (0 : ℝ) ∈ Ioo (-ε₀) ε₀ := ⟨neg_lt_zero.mpr hε₀, hε₀⟩
  have hy_cont0 : ContinuousAt (fun t ↦ (y t).1) 0 :=
    (hasDerivAt_quad (hy' 0 h0_mem₀)).1.continuousAt
  have hy0_target : (y 0).1 ∈ e.target := by
    rw [hy0]
    exact mem_extChartAt_target Q
  have hnhds0 : Ioo (-ε₀) ε₀ ∩ (fun t ↦ (y t).1) ⁻¹' e.target ∈ 𝓝 (0 : ℝ) :=
    Filter.inter_mem (isOpen_Ioo.mem_nhds h0_mem₀)
      (hy_cont0.preimage_mem_nhds ((isOpen_extChartAt_target Q).mem_nhds hy0_target))
  obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.mp hnhds0
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hε_sub
  have hy_ode : ∀ t ∈ Ioo (-ε) ε, HasDerivAt y (F (y t)) t :=
    fun t ht ↦ hy' t (hε_sub ht).1
  have hy_target : ∀ t ∈ Ioo (-ε) ε, (y t).1 ∈ e.target :=
    fun t ht ↦ (hε_sub ht).2
  have hy_smooth : ContDiffOn ℝ ∞ y (Ioo (-ε) ε) :=
    contDiffOn_infty_of_hasDerivAt hF hy_ode fun t ht ↦ ⟨hy_target t ht, trivial⟩
  let γ : ℝ → M := fun t ↦ e.symm (y t).1
  let N : ∀ t, TangentSpace I (γ t) := fun t ↦ trivQ.symmL ℝ (γ t) (y t).2.2.1
  let W : ∀ t, TangentSpace I (γ t) := fun t ↦ trivQ.symmL ℝ (γ t) (y t).2.2.2
  have hγ_base : ∀ t ∈ Ioo (-ε) ε, γ t ∈ trivQ.baseSet := fun t ht ↦ by
    rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I Q]
    exact e.map_target (hy_target t ht)
  have hx_c : ∀ t ∈ Ioo (-ε) ε, e (γ t) = (y t).1 :=
    fun t ht ↦ e.right_inv (hy_target t ht)
  have hγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Ioo (-ε) ε) :=
    (contMDiffOn_extChartAt_symm Q).comp
      (contDiffOn_fst.comp hy_smooth (mapsTo_univ _ _)).contMDiffOn hy_target
  have hvN_smooth : ContDiffOn ℝ ∞ (fun t ↦ (y t).2.2.1) (Ioo (-ε) ε) :=
    contDiffOn_fst.comp
      (contDiffOn_snd.comp (contDiffOn_snd.comp hy_smooth (mapsTo_univ _ _)) (mapsTo_univ _ _))
      (mapsTo_univ _ _)
  have hvW_smooth : ContDiffOn ℝ ∞ (fun t ↦ (y t).2.2.2) (Ioo (-ε) ε) :=
    contDiffOn_snd.comp
      (contDiffOn_snd.comp (contDiffOn_snd.comp hy_smooth (mapsTo_univ _ _)) (mapsTo_univ _ _))
      (mapsTo_univ _ _)
  have hN_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun r ↦ TotalSpace.mk' E (γ r) (N r)) (Ioo (-ε) ε) :=
    contMDiffOn_totalSpaceMk_symmL Q hγ_smooth hγ_base hvN_smooth
  have hW_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun r ↦ TotalSpace.mk' E (γ r) (W r)) (Ioo (-ε) ε) :=
    contMDiffOn_totalSpaceMk_symmL Q hγ_smooth hγ_base hvW_smooth
  have h0_mem : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  have hγ0 : γ 0 = Q := by
    simp only [γ, hy0, y₀]
    exact e.left_inv (mem_extChartAt_source Q)
  have hζ_eq : ∀ t ∈ Ioo (-ε) ε, curveVelocity I γ t = trivQ.symmL ℝ (γ t) (y t).2.1 :=
    fun t ht ↦ by
      rw [curveVelocity_eq_symmL Q isOpen_Ioo hγ_smooth hγ_base hx_c ht,
        (hasDerivAt_quad (hy_ode t ht)).1.deriv]
      rfl
  have hQ_base : Q ∈ trivQ.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) Q
  have hζ0 : curveVelocity I γ 0 = ξᵢ := by
    rw [hζ_eq 0 h0_mem]
    simp only [hy0, y₀]
    rw [symmL_eq_of_eq trivQ hγ0]
    exact trivQ.symmL_continuousLinearMapAt (R := ℝ) hQ_base ξᵢ
  have hN0 : N 0 = ξⱼ := by
    simp only [N, hy0, y₀]
    rw [symmL_eq_of_eq trivQ hγ0]
    exact trivQ.symmL_continuousLinearMapAt (R := ℝ) hQ_base ξⱼ
  have hW0 : W 0 = ξₖ := by
    simp only [W, hy0, y₀]
    rw [symmL_eq_of_eq trivQ hγ0]
    exact trivQ.symmL_continuousLinearMapAt (R := ℝ) hQ_base ξₖ
  have hζ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun r ↦ TotalSpace.mk' E (γ r) (curveVelocity I γ r)) (Ioo (-ε) ε) :=
    contMDiffOn_totalSpaceMk_curveVelocity isOpen_Ioo hγ_smooth
  have hfrenet : HasNullFrenetEquations3DOn g.leviCivitaConnection γ N W
      (fun _ ↦ h) (fun _ ↦ k₁) (fun _ ↦ k₂) (Ioo (-ε) ε) := by
    intro t ht
    obtain ⟨hd1, hd2, hd3, hd4⟩ := hasDerivAt_quad (hy_ode t ht)
    have hx_d : deriv (fun r ↦ (y r).1) t = (y t).2.1 := hd1.deriv
    have hvζ_d : deriv (fun r ↦ (y r).2.1) t =
        -Γ (y t).1 (y t).2.1 (y t).2.1 + h • (y t).2.1 + k₁ • (y t).2.2.2 := hd2.deriv
    have hvN_d : deriv (fun r ↦ (y r).2.2.1) t =
        -Γ (y t).1 (y t).2.2.1 (y t).2.1 + (-h) • (y t).2.2.1 + k₂ • (y t).2.2.2 := hd3.deriv
    have hvW_d : deriv (fun r ↦ (y r).2.2.2) t =
        -Γ (y t).1 (y t).2.2.2 (y t).2.1 + k₂ • (y t).2.1 + k₁ • (y t).2.2.1 := hd4.deriv
    refine ⟨?_, ?_, ?_⟩
    · rw [alongCurve_eq_symmL_add_christoffel g.leviCivitaConnection Q isOpen_Ioo hγ_smooth
        hγ_base hζ_smooth hζ_eq hx_c ht, hx_d, hvζ_d]
      change trivQ.symmL ℝ (γ t)
        ((-Γ (y t).1 (y t).2.1 (y t).2.1 + h • (y t).2.1 + k₁ • (y t).2.2.2) +
          Γ (y t).1 (y t).2.1 (y t).2.1) = _
      rw [show (-Γ (y t).1 (y t).2.1 (y t).2.1 + h • (y t).2.1 + k₁ • (y t).2.2.2) +
          Γ (y t).1 (y t).2.1 (y t).2.1 = h • (y t).2.1 + k₁ • (y t).2.2.2 by abel,
        map_add, map_smul, map_smul, hζ_eq t ht]
    · rw [alongCurve_eq_symmL_add_christoffel g.leviCivitaConnection Q isOpen_Ioo hγ_smooth
        hγ_base hN_smooth (fun _ _ ↦ rfl) hx_c ht, hx_d, hvN_d]
      change trivQ.symmL ℝ (γ t)
        ((-Γ (y t).1 (y t).2.2.1 (y t).2.1 + (-h) • (y t).2.2.1 + k₂ • (y t).2.2.2) +
          Γ (y t).1 (y t).2.2.1 (y t).2.1) = _
      rw [show (-Γ (y t).1 (y t).2.2.1 (y t).2.1 + (-h) • (y t).2.2.1 + k₂ • (y t).2.2.2) +
          Γ (y t).1 (y t).2.2.1 (y t).2.1 = (-h) • (y t).2.2.1 + k₂ • (y t).2.2.2 by abel,
        map_add, map_smul, map_smul]
    · rw [alongCurve_eq_symmL_add_christoffel g.leviCivitaConnection Q isOpen_Ioo hγ_smooth
        hγ_base hW_smooth (fun _ _ ↦ rfl) hx_c ht, hx_d, hvW_d]
      change trivQ.symmL ℝ (γ t)
        ((-Γ (y t).1 (y t).2.2.2 (y t).2.1 + k₂ • (y t).2.1 + k₁ • (y t).2.2.1) +
          Γ (y t).1 (y t).2.2.2 (y t).2.1) = _
      rw [show (-Γ (y t).1 (y t).2.2.2 (y t).2.1 + k₂ • (y t).2.1 + k₁ • (y t).2.2.1) +
          Γ (y t).1 (y t).2.2.2 (y t).2.1 = k₂ • (y t).2.1 + k₁ • (y t).2.2.1 by abel,
        map_add, map_smul, map_smul, hζ_eq t ht]
  have h0_frame : IsPointwiseNullFrenetFrame3D g (γ 0) (curveVelocity I γ 0) (N 0) (W 0) :=
    isPointwiseNullFrenetFrame3D_of_eq hγ0 hζ0 hN0 hW0 hframe
  have hframeOn : IsNullFrenetFrame3DOn g γ N W (Ioo (-ε) ε) :=
    isNullFrenetFrame3DOn_of_frenetEquations hε hγ_smooth hN_smooth hW_smooth h0_frame hfrenet
  have hnull : IsNullCurveOn g γ (Ioo (-ε) ε) := by
    refine ⟨hγ_smooth, fun t ht ↦ ?_⟩
    obtain ⟨hζζ, _, hζN, _, _, _⟩ := hframeOn t ht
    refine ⟨fun h0 ↦ ?_, hζζ⟩
    rw [h0, map_zero, zero_apply] at hζN
    exact zero_ne_one hζN
  exact ⟨ε, γ, N, W, hε, hγ0, hζ0, hN0, hW0, hnull, hN_smooth, hW_smooth, hframeOn, hfrenet⟩

/-- Corollary: given a pointwise 3D null Frenet frame `(ξᵢ, ξⱼ, ξₖ)` at `Q ∈ M` and constant
curvatures `(h, k₁, k₂ : ℝ)`, there exists a smooth 3D null helix `γ` on `(-ε, ε)` with
`γ(0) = Q` and `γ'(0) = ξᵢ`. -/
theorem exists_isNullHelix3DOn_of_pointwiseFrame
    [FiniteDimensional ℝ E] [I.Boundaryless]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (Q : M) {ξᵢ ξⱼ ξₖ : TangentSpace I Q}
    (hframe : IsPointwiseNullFrenetFrame3D g Q ξᵢ ξⱼ ξₖ)
    (h k₁ k₂ : ℝ) :
    ∃ (ε : ℝ) (γ : ℝ → M),
      0 < ε ∧
      γ 0 = Q ∧
      curveVelocity I γ 0 = ξᵢ ∧
      IsNullHelix3DOn g γ (Ioo (-ε) ε) h k₁ k₂ := by
  obtain ⟨ε, γ, N, W, hε, hγ0, hζ0, _, _, hnull, hN, hW, hframeOn, hfrenet⟩ :=
    exists_local_nullHelix3D_of_pointwiseFrame Q hframe h k₁ k₂
  exact ⟨ε, γ, hε, hγ0, hζ0, hnull, N, W, hN, hW, hframeOn, hfrenet⟩

end LocalExistence

end Papers.arxiv_2511_16267
