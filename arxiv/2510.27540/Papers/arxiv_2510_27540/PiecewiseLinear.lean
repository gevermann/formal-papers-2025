module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kira van Treek, Javier F. Peña, Juan C.
   Vera, Luis F. Zuluaga, "Linear Convergence and Error Bounds for Optimization Without Strong
   Convexity", arXiv:2510.27540, https://arxiv.org/abs/2510.27540. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27540.Defs

import PaperLib.Optimization.Convex.PolyhedralErrorBound
import TauCeti.Geometry.Convex.Cone.FiniteDuality

/-!
# Relative Hoffman Bounds and Local Error Bounds for Piecewise Affine Operators

Formalization of Section 3 of *Linear Convergence and Error Bounds for
Optimization Without Strong Convexity* (`arXiv:2510.27540v1`), together with algebraic closure
properties of piecewise affine operators on $\mathbb{R}^n$:

- Nonnegativity and finiteness of the relative Hoffman constant $H(G|P)$ for an affine operator
  $G : \mathbb{R}^n \to \mathbb{R}^n$ on a convex polyhedron $P$ with $P \cap G^{-1}(0) \ne
  \emptyset$, yielding the global polyhedral affine error bound
  $\mathrm{dist}(x, P \cap G^{-1}(0)) \le H(G|P) \|G(x)\|$ for all $x \in P$.
- Strict positive lower bound $\inf_{x \in P} \|G(x)\| > 0$ via Farkas' lemma when $P$ is a
  nonempty convex polyhedron disjoint from $G^{-1}(0)$.
- Local error bound (`hasLocalErrorBound_piecewiseAffineOp` and
  `hasLocalErrorBound_piecewiseAffineOp_of_pos`) for any piecewise
  affine operator $F = \bigcup_{j=1}^k F_j|_{P_j}$ with nonempty fixed-point set, with sharp
  constant $K_F = \max_{j : P_j \cap \mathcal{F}_F \ne \emptyset} H(I - F_j | P_j)$ and explicit
  locality radius.
- Closure of `IsPiecewiseAffine` under affine maps, scalar multiplication, negation, addition,
  subtraction, and composition.

## Main declarations

- `relHoffmanConst_nonneg`, `relHoffmanConst_bddAbove_of_isConvexPolyhedron`,
  `infDist_inter_zero_le_relHoffmanConst_mul`, `hoffmanConst_nonneg`,
  `infDist_zero_le_hoffmanConst_mul`.
- `exists_pos_le_norm_affine_of_disjoint`.
- `hasLocalErrorBound_piecewiseAffineOp`, `hasLocalErrorBound_piecewiseAffineOp_of_pos`.
- `isPiecewiseAffine_of_affineMap`, `isPiecewiseAffine_id`, `isPiecewiseAffine_const`,
  `IsPiecewiseAffine.smul`, `IsPiecewiseAffine.neg`, `IsPiecewiseAffine.add`,
  `IsPiecewiseAffine.sub`, `IsPiecewiseAffine.comp`.

## Source correspondence

- `LC_EB_PLQ_arXiv.tex` (`arXiv:2510.27540v1`), Section 3:
  - Equation `\eqref{def.rel.Hoffman}`: `relHoffmanConst_nonneg`,
    `relHoffmanConst_bddAbove_of_isConvexPolyhedron`, `infDist_inter_zero_le_relHoffmanConst_mul`.
  - Theorem `\label{thm:HpieceWiseLin}`: `hasLocalErrorBound_piecewiseAffineOp`,
    `hasLocalErrorBound_piecewiseAffineOp_of_pos`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2510_27540

/-! ### Relative Hoffman Constants and Global Polyhedral Affine Error Bounds -/

private theorem affine_eq_zero_iff_contLinear_eq {n : ℕ} (G : Euc n →ᴬ[ℝ] Euc n) (x : Euc n) :
    G x = 0 ↔ G.contLinear x = -G 0 := by
  have hlin : G.contLinear x = G x - G 0 := by
    simpa [vsub_eq_sub] using G.contLinear_apply_vsub x 0
  rw [hlin]
  exact ⟨fun h ↦ by rw [h, zero_sub], fun h ↦ sub_eq_zero.mp (by simpa using h)⟩

private theorem inter_zero_eq_inter_contLinear {n : ℕ} (G : Euc n →ᴬ[ℝ] Euc n) (P : Set (Euc n)) :
    P ∩ G ⁻¹' {0} = {x ∈ P | G.contLinear x = -G 0} := by
  ext x
  simp [affine_eq_zero_iff_contLinear_eq]

private theorem exists_pos_infDist_inter_zero_le_mul {n : ℕ} {G : Euc n →ᴬ[ℝ] Euc n}
    {P : Set (Euc n)} (hP : TauCeti.IsConvexPolyhedron P) (hne : (P ∩ G ⁻¹' {0}).Nonempty) :
    ∃ c > 0, ∀ x ∈ P, Metric.infDist x (P ∩ G ⁻¹' {0}) ≤ c * ‖G x‖ := by
  have hS_eq := inter_zero_eq_inter_contLinear G P
  have hne' : ({x ∈ P | G.contLinear x = -G 0}).Nonempty := by rwa [← hS_eq]
  obtain ⟨c, hc_pos, hc⟩ := TauCeti.exists_hoffman_bound_inter_affine hP G.contLinear (-G 0) hne'
  refine ⟨c, hc_pos, fun x hxP ↦ ?_⟩
  let hS_poly := TauCeti.isConvexPolyhedron_inter_affine hP G.contLinear (-G 0)
  let y := GameTheory.hilbertProjection {x ∈ P | G.contLinear x = -G 0} hne'
    hS_poly.isClosed.isComplete hS_poly.convex x
  have hy_mem : y ∈ P ∩ G ⁻¹' {0} := by
    rw [hS_eq]
    exact GameTheory.hilbertProjection_mem _ hne' hS_poly.isClosed.isComplete hS_poly.convex x
  have hdist : Metric.infDist x (P ∩ G ⁻¹' {0}) ≤ ‖x - y‖ := by
    rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hy_mem
  have hGx : ‖G.contLinear x - (-G 0)‖ = ‖G x‖ := by
    have hlin : G.contLinear x = G x - G 0 := by
      simpa [vsub_eq_sub] using G.contLinear_apply_vsub x 0
    rw [hlin, sub_neg_eq_add, sub_add_cancel]
  calc Metric.infDist x (P ∩ G ⁻¹' {0}) ≤ ‖x - y‖ := hdist
    _ ≤ c * ‖G.contLinear x - (-G 0)‖ := hc x hxP
    _ = c * ‖G x‖ := by rw [hGx]

/-- The relative Hoffman constant $H(G|P)$ is always nonnegative. -/
theorem relHoffmanConst_nonneg {n : ℕ} (G : Euc n →ᴬ[ℝ] Euc n) (P : Set (Euc n)) :
    0 ≤ relHoffmanConst G P := by
  by_cases hsub : P ⊆ G ⁻¹' {0}
  · simp [hsub]
  · rw [relHoffmanConst_eq_sSup hsub]
    exact Real.sSup_nonneg fun r ⟨x, _, hr⟩ ↦ hr ▸ div_nonneg Metric.infDist_nonneg (norm_nonneg _)

/-- When $P$ is a convex polyhedron and $P \cap G^{-1}(0) \ne \emptyset$, the ratio set defining
$H(G|P)$ is bounded above. -/
theorem relHoffmanConst_bddAbove_of_isConvexPolyhedron {n : ℕ} {G : Euc n →ᴬ[ℝ] Euc n}
    {P : Set (Euc n)} (hP : TauCeti.IsConvexPolyhedron P) (hne : (P ∩ G ⁻¹' {0}).Nonempty) :
    BddAbove ((fun x : Euc n ↦ Metric.infDist x (P ∩ G ⁻¹' {0}) / ‖G x‖) '' (P \ G ⁻¹' {0})) := by
  obtain ⟨c, _, hc⟩ := exists_pos_infDist_inter_zero_le_mul hP hne
  refine ⟨c, ?_⟩
  rintro _ ⟨x, ⟨hxP, hx0⟩, rfl⟩
  have hGx_ne : G x ≠ 0 := by simpa using hx0
  exact (div_le_iff₀ (norm_pos_iff.mpr hGx_ne)).mpr (hc x hxP)

/-- Global relative Hoffman error bound: for any convex polyhedron $P$ and affine map $G$ with
$P \cap G^{-1}(0) \ne \emptyset$, every $x \in P$ satisfies
$\mathrm{dist}(x, P \cap G^{-1}(0)) \le H(G|P) \|G(x)\|$. -/
theorem infDist_inter_zero_le_relHoffmanConst_mul {n : ℕ} {G : Euc n →ᴬ[ℝ] Euc n}
    {P : Set (Euc n)} (hP : TauCeti.IsConvexPolyhedron P) (hne : (P ∩ G ⁻¹' {0}).Nonempty)
    {x : Euc n} (hx : x ∈ P) :
    Metric.infDist x (P ∩ G ⁻¹' {0}) ≤ relHoffmanConst G P * ‖G x‖ := by
  by_cases hx0 : x ∈ G ⁻¹' {0}
  · have hx_inter : x ∈ P ∩ G ⁻¹' {0} := ⟨hx, hx0⟩
    rw [Metric.infDist_zero_of_mem hx_inter]
    exact mul_nonneg (relHoffmanConst_nonneg G P) (norm_nonneg _)
  · have hnsub : ¬ P ⊆ G ⁻¹' {0} := fun hsub ↦ hx0 (hsub hx)
    have hGx_ne : G x ≠ 0 := by simpa using hx0
    have hle : Metric.infDist x (P ∩ G ⁻¹' {0}) / ‖G x‖ ≤ relHoffmanConst G P := by
      rw [relHoffmanConst_eq_sSup hnsub]
      exact le_csSup (relHoffmanConst_bddAbove_of_isConvexPolyhedron hP hne) ⟨x, ⟨hx, hx0⟩, rfl⟩
    exact (div_le_iff₀ (norm_pos_iff.mpr hGx_ne)).mp hle

/-- The standard Hoffman constant $H(G)$ is always nonnegative. -/
theorem hoffmanConst_nonneg {n : ℕ} (G : Euc n →ᴬ[ℝ] Euc n) :
    0 ≤ hoffmanConst G :=
  relHoffmanConst_nonneg G Set.univ

/-- Global Hoffman error bound on $\mathbb{R}^n$: if $G^{-1}(0) \ne \emptyset$, then
$\mathrm{dist}(x, G^{-1}(0)) \le H(G) \|G(x)\|$ for all $x \in \mathbb{R}^n$. -/
theorem infDist_zero_le_hoffmanConst_mul {n : ℕ} {G : Euc n →ᴬ[ℝ] Euc n}
    (hne : (G ⁻¹' {0}).Nonempty) (x : Euc n) :
    Metric.infDist x (G ⁻¹' {0}) ≤ hoffmanConst G * ‖G x‖ := by
  have hne' : ((Set.univ : Set (Euc n)) ∩ G ⁻¹' {0}).Nonempty := by simpa using hne
  simpa [hoffmanConst_def] using
    infDist_inter_zero_le_relHoffmanConst_mul TauCeti.isConvexPolyhedron_univ hne' (Set.mem_univ x)

/-! ### Positive Lower Bound for an Affine Map Disjoint from Zero on a Polyhedron -/

private theorem eq_zero_of_forall_inner_single_eq_zero {n : ℕ} {y : Euc n}
    (hy : ∀ k : Fin n, ⟪EuclideanSpace.single k (1 : ℝ), y⟫_ℝ = 0) :
    y = 0 := by
  ext k
  simpa [EuclideanSpace.inner_single_left] using hy k

/-- If $P \subseteq \mathbb{R}^n$ is a nonempty convex polyhedron and $G : \mathbb{R}^n \to
\mathbb{R}^n$ is an affine operator with $P \cap G^{-1}(0) = \emptyset$, then $\|G(x)\|$ is
bounded away from zero uniformly on $P$. -/
theorem exists_pos_le_norm_affine_of_disjoint {n : ℕ} {P : Set (Euc n)} (hne : P.Nonempty)
    (hP : TauCeti.IsConvexPolyhedron P) {G : Euc n →ᴬ[ℝ] Euc n}
    (hdisj : Disjoint P (G ⁻¹' {0})) :
    ∃ ε > 0, ∀ x ∈ P, ε ≤ ‖G x‖ := by
  classical
  obtain ⟨m, a, b, rfl⟩ := TauCeti.isConvexPolyhedron_iff_exists_inner_le.mp hP
  let e : Fin n → Euc n := fun k ↦ EuclideanSpace.single k (1 : ℝ)
  let Idx := Fin m ⊕ Fin n ⊕ Fin n ⊕ Unit
  let v : Idx → Euc n × ℝ :=
    Sum.elim (fun i ↦ (a i, b i))
      (Sum.elim (fun k ↦ (G.contLinear.adjoint (e k), ⟪e k, -G 0⟫_ℝ))
        (Sum.elim (fun k ↦ (-G.contLinear.adjoint (e k), -⟪e k, -G 0⟫_ℝ))
          (fun _ ↦ ((0 : Euc n), (1 : ℝ)))))
  let C : PointedCone ℝ (Euc n × ℝ) := PointedCone.hull ℝ (Set.range v)
  have hmem : ((0 : Euc n), (-1 : ℝ)) ∈ C := by
    by_contra hnot
    have hCfg : C.FG := Submodule.fg_span (Set.finite_range v)
    obtain ⟨f, hfC, hfneg⟩ := hCfg.exists_cone_dual_nonneg_and_lt_zero hnot
    let d : Euc n :=
      (InnerProductSpace.toDual ℝ (Euc n)).symm
        (f.comp (LinearMap.inl ℝ (Euc n) ℝ)).toContinuousLinearMap
    let t : ℝ := f (0, 1)
    have hf_eval (u : Euc n) (r : ℝ) : f (u, r) = ⟪d, u⟫_ℝ + r * t := by
      have hdecomp : (u, r) = LinearMap.inl ℝ (Euc n) ℝ u + r • ((0 : Euc n), (1 : ℝ)) := by
        ext <;> simp
      rw [hdecomp, map_add, map_smul, smul_eq_mul]
      simp [d, t]
    have ht_pos : 0 < t := by
      have h0 : f (0, -1) < 0 := hfneg
      rw [hf_eval] at h0
      simp only [inner_zero_right, zero_add] at h0
      linarith
    let x₀ : Euc n := -(t⁻¹ • d)
    have hx₀_P : x₀ ∈ {x : Euc n | ∀ i, ⟪a i, x⟫_ℝ ≤ b i} := fun i ↦ by
      have h0 : 0 ≤ f (a i, b i) := hfC (a i, b i) (PointedCone.subset_hull ⟨Sum.inl i, rfl⟩)
      rw [hf_eval, real_inner_comm] at h0
      have hmul : 0 ≤ t⁻¹ * (⟪a i, d⟫_ℝ + b i * t) := mul_nonneg (inv_nonneg.mpr ht_pos.le) h0
      have h1 : t⁻¹ * (⟪a i, d⟫_ℝ + b i * t) = -(t⁻¹ * ⟪a i, d⟫_ℝ) * (-1) + b i := by
        field_simp [ht_pos.ne']
      rw [inner_neg_right, inner_smul_right]
      nlinarith [inv_mul_cancel₀ ht_pos.ne']
    have hx₀_G : x₀ ∈ G ⁻¹' {0} := by
      rw [Set.mem_preimage, Set.mem_singleton_iff, affine_eq_zero_iff_contLinear_eq]
      have hzero_vec : G.contLinear d + t • (-G 0) = 0 := by
        refine eq_zero_of_forall_inner_single_eq_zero fun k ↦ ?_
        have hp : 0 ≤ f (G.contLinear.adjoint (e k), ⟪e k, -G 0⟫_ℝ) :=
          hfC _ (PointedCone.subset_hull ⟨Sum.inr (Sum.inl k), rfl⟩)
        have hm : 0 ≤ f (-G.contLinear.adjoint (e k), -⟪e k, -G 0⟫_ℝ) :=
          hfC _ (PointedCone.subset_hull ⟨Sum.inr (Sum.inr (Sum.inl k)), rfl⟩)
        rw [hf_eval] at hp hm
        rw [inner_neg_right] at hm
        have heq : ⟪d, G.contLinear.adjoint (e k)⟫_ℝ + ⟪e k, -G 0⟫_ℝ * t = 0 := by linarith
        rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm] at heq
        rw [inner_add_right, inner_smul_right, mul_comm t]
        exact heq
      have hGkd : G.contLinear d = -(t • (-G 0)) := eq_neg_of_add_eq_zero_left hzero_vec
      calc G.contLinear x₀
          = -(t⁻¹ • G.contLinear d) := by simp [x₀]
        _ = -(t⁻¹ • (-(t • (-G 0)))) := by rw [hGkd]
        _ = -G 0 := by rw [smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
    exact Set.disjoint_left.mp hdisj hx₀_P hx₀_G
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun (Nonneg ℝ)).mp hmem
  let lam : Fin m → ℝ := fun i ↦ (w (Sum.inl i) : ℝ)
  let alpha : Fin n → ℝ := fun k ↦
    (w (Sum.inr (Sum.inl k)) : ℝ) - (w (Sum.inr (Sum.inr (Sum.inl k))) : ℝ)
  let s : ℝ := (w (Sum.inr (Sum.inr (Sum.inr ()))) : ℝ)
  let μ : Euc n := ∑ k : Fin n, alpha k • e k
  have hfst : (∑ i : Fin m, lam i • a i) + G.contLinear.adjoint μ = 0 := by
    have h1 := congrArg Prod.fst hw
    dsimp only [Idx] at h1
    rw [Prod.fst_sum, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type] at h1
    have hunit0 : ∑ x : Unit, (w (Sum.inr (Sum.inr (Sum.inr x))) •
        v (Sum.inr (Sum.inr (Sum.inr x)))).1 = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [v, smul_zero]
    rw [hunit0, add_zero] at h1
    have hs1 : ∑ i : Fin m, (w (Sum.inl i) • v (Sum.inl i)).1 = ∑ i : Fin m, lam i • a i :=
      Finset.sum_congr rfl fun i _ ↦ rfl
    have hs2 : ∑ k : Fin n, (w (Sum.inr (Sum.inl k)) • v (Sum.inr (Sum.inl k))).1 =
        ∑ k : Fin n, (w (Sum.inr (Sum.inl k)) : ℝ) • G.contLinear.adjoint (e k) :=
      Finset.sum_congr rfl fun k _ ↦ rfl
    have hs3 : ∑ k : Fin n, (w (Sum.inr (Sum.inr (Sum.inl k))) •
        v (Sum.inr (Sum.inr (Sum.inl k)))).1 =
        ∑ k : Fin n, (w (Sum.inr (Sum.inr (Sum.inl k))) : ℝ) •
          (-G.contLinear.adjoint (e k)) :=
      Finset.sum_congr rfl fun k _ ↦ rfl
    rw [hs1, hs2, hs3] at h1
    have hadj : G.contLinear.adjoint μ = ∑ k : Fin n, alpha k • G.contLinear.adjoint (e k) := by
      simp only [μ, map_sum, map_smul]
    rw [hadj]
    have hpair : ∑ k : Fin n, alpha k • G.contLinear.adjoint (e k) =
        (∑ k : Fin n, (w (Sum.inr (Sum.inl k)) : ℝ) • G.contLinear.adjoint (e k)) +
          ∑ k : Fin n, (w (Sum.inr (Sum.inr (Sum.inl k))) : ℝ) •
            (-G.contLinear.adjoint (e k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [alpha, sub_smul, smul_neg]
      abel
    rw [hpair, ← add_assoc]
    simpa [lam, add_assoc] using h1
  have hsnd : (∑ i : Fin m, lam i * b i) + ⟪μ, -G 0⟫_ℝ + s = -1 := by
    have h2 := congrArg Prod.snd hw
    dsimp only [Idx] at h2
    rw [Prod.snd_sum, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type] at h2
    have hunit_s : ∑ x : Unit, (w (Sum.inr (Sum.inr (Sum.inr x))) •
        v (Sum.inr (Sum.inr (Sum.inr x)))).2 = s := by
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, v,
        Sum.elim_inr, Prod.smul_snd]
      change (w (Sum.inr (Sum.inr (Sum.inr ()))) : ℝ) * 1 = s
      exact mul_one _
    have hs1 : ∑ i : Fin m, (w (Sum.inl i) • v (Sum.inl i)).2 =
        ∑ i : Fin m, lam i * b i :=
      Finset.sum_congr rfl fun i _ ↦ rfl
    have hs2 : ∑ k : Fin n, (w (Sum.inr (Sum.inl k)) • v (Sum.inr (Sum.inl k))).2 =
        ∑ k : Fin n, (w (Sum.inr (Sum.inl k)) : ℝ) * ⟪e k, -G 0⟫_ℝ :=
      Finset.sum_congr rfl fun k _ ↦ rfl
    have hs3 : ∑ k : Fin n, (w (Sum.inr (Sum.inr (Sum.inl k))) •
        v (Sum.inr (Sum.inr (Sum.inl k)))).2 =
        ∑ k : Fin n, (w (Sum.inr (Sum.inr (Sum.inl k))) : ℝ) * (-⟪e k, -G 0⟫_ℝ) :=
      Finset.sum_congr rfl fun k _ ↦ rfl
    rw [hs1, hs2, hs3, hunit_s] at h2
    have hinner_μ : ⟪μ, -G 0⟫_ℝ = ∑ k : Fin n, alpha k * ⟪e k, -G 0⟫_ℝ := by
      simp only [μ, sum_inner, real_inner_smul_left]
    have hpair : ∑ k : Fin n, alpha k * ⟪e k, -G 0⟫_ℝ =
        (∑ k : Fin n, (w (Sum.inr (Sum.inl k)) : ℝ) * ⟪e k, -G 0⟫_ℝ) +
          ∑ k : Fin n, (w (Sum.inr (Sum.inr (Sum.inl k))) : ℝ) * (-⟪e k, -G 0⟫_ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [alpha, sub_mul, mul_neg]
      abel
    rw [hinner_μ, hpair]
    simpa [lam, s, add_assoc] using h2
  have hs_nonneg : 0 ≤ s := (w (Sum.inr (Sum.inr (Sum.inr ())))).2
  have hlam_nonneg (i : Fin m) : 0 ≤ lam i := (w (Sum.inl i)).2
  refine ⟨1 / (‖μ‖ + 1), by positivity, fun x hx ↦ ?_⟩
  have hinner_zero : ⟪(∑ i : Fin m, lam i • a i) + G.contLinear.adjoint μ, x⟫_ℝ = 0 := by
    rw [hfst, inner_zero_left]
  rw [inner_add_left, sum_inner, ContinuousLinearMap.adjoint_inner_left] at hinner_zero
  have hsum_le : ∑ i : Fin m, ⟪lam i • a i, x⟫_ℝ ≤ ∑ i : Fin m, lam i * b i :=
    Finset.sum_le_sum fun i _ ↦ by
      rw [real_inner_smul_left]
      exact mul_le_mul_of_nonneg_left (hx i) (hlam_nonneg i)
  have hGx_eq : G x = G.contLinear x - (-G 0) := by
    have hlin : G.contLinear x = G x - G 0 := by
      simpa [vsub_eq_sub] using G.contLinear_apply_vsub x 0
    rw [hlin, sub_neg_eq_add, sub_add_cancel]
  have hge1 : 1 ≤ ⟪μ, G x⟫_ℝ := by
    rw [hGx_eq, inner_sub_right]
    linarith
  have hcs : 1 ≤ (‖μ‖ + 1) * ‖G x‖ := by
    calc (1 : ℝ) ≤ ⟪μ, G x⟫_ℝ := hge1
      _ ≤ ‖μ‖ * ‖G x‖ := real_inner_le_norm μ (G x)
      _ ≤ (‖μ‖ + 1) * ‖G x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  exact (div_le_iff₀' (by positivity)).mpr hcs

/-! ### Local Error Bound for Piecewise Affine Operators -/

/-- Maximum relative Hoffman constant $H(I - F_j | P_j)$ over all pieces $P_j$ meeting the
fixed-point set of `piecewiseAffineOp P F` (defaulting to `0` if none meet it). -/
noncomputable def maxActiveRelHoffmanConst {n k : ℕ} (P : Fin k → Set (Euc n))
    (F : Fin k → (Euc n →ᴬ[ℝ] Euc n)) : ℝ := by
  classical
  let J₀ := Finset.univ.filter fun j : Fin k ↦
    (P j ∩ fixSet (piecewiseAffineOp P F)).Nonempty
  exact if hJ₀ : J₀.Nonempty then
    J₀.sup' hJ₀ fun j ↦ relHoffmanConst (ContinuousAffineMap.id ℝ (Euc n) - F j) (P j)
  else 0

/-- Every active piece $P_j$ (meeting $\mathcal{F}_F$) has relative Hoffman constant at most
`maxActiveRelHoffmanConst P F`. -/
theorem relHoffmanConst_le_maxActiveRelHoffmanConst {n k : ℕ} (P : Fin k → Set (Euc n))
    (F : Fin k → (Euc n →ᴬ[ℝ] Euc n)) {j : Fin k}
    (hj : (P j ∩ fixSet (piecewiseAffineOp P F)).Nonempty) :
    relHoffmanConst (ContinuousAffineMap.id ℝ (Euc n) - F j) (P j) ≤
      maxActiveRelHoffmanConst P F := by
  classical
  let J₀ := Finset.univ.filter fun i : Fin k ↦
    (P i ∩ fixSet (piecewiseAffineOp P F)).Nonempty
  have hj_mem : j ∈ J₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
  have hJ₀ : J₀.Nonempty := ⟨j, hj_mem⟩
  dsimp only [maxActiveRelHoffmanConst]
  split_ifs with hneg
  · exact Finset.le_sup' (fun i ↦ relHoffmanConst (ContinuousAffineMap.id ℝ (Euc n) - F i) (P i))
      hj_mem
  · exact absurd hJ₀ hneg

/-- `maxActiveRelHoffmanConst P F` is always nonnegative. -/
theorem maxActiveRelHoffmanConst_nonneg {n k : ℕ} (P : Fin k → Set (Euc n))
    (F : Fin k → (Euc n →ᴬ[ℝ] Euc n)) :
    0 ≤ maxActiveRelHoffmanConst P F := by
  classical
  dsimp only [maxActiveRelHoffmanConst]
  split_ifs with hJ₀
  · obtain ⟨j, hj⟩ := hJ₀
    exact (relHoffmanConst_nonneg _ _).trans
      (Finset.le_sup' (fun i ↦
        relHoffmanConst (ContinuousAffineMap.id ℝ (Euc n) - F i) (P i)) hj)
  · exact le_rfl

/-- If every active piece satisfies $H(I - F_j | P_j) \le M$, then `maxActiveRelHoffmanConst P F`
is at most $M$ (provided $0 \le M$). -/
theorem maxActiveRelHoffmanConst_le {n k : ℕ} (P : Fin k → Set (Euc n))
    (F : Fin k → (Euc n →ᴬ[ℝ] Euc n)) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ j : Fin k, (P j ∩ fixSet (piecewiseAffineOp P F)).Nonempty →
      relHoffmanConst (ContinuousAffineMap.id ℝ (Euc n) - F j) (P j) ≤ M) :
    maxActiveRelHoffmanConst P F ≤ M := by
  classical
  dsimp only [maxActiveRelHoffmanConst]
  split_ifs with hJ₀
  · refine Finset.sup'_le hJ₀ _ fun j hj ↦ hM j (Finset.mem_filter.mp hj).2
  · exact hM0

private theorem piecewiseAffine_residual_eq {n k : ℕ} {P : Fin k → Set (Euc n)}
    {F : Fin k → (Euc n →ᴬ[ℝ] Euc n)} (hcomp : IsCompatiblePolyhedralCollection P F)
    {j : Fin k} {x : Euc n} (hx : x ∈ P j) :
    ‖piecewiseAffineOp P F x - x‖ = ‖(ContinuousAffineMap.id ℝ (Euc n) - F j) x‖ := by
  rw [piecewiseAffineOp_apply_of_mem hcomp hx, ContinuousAffineMap.sub_apply]
  change ‖(F j) x - x‖ = ‖x - (F j) x‖
  rw [norm_sub_rev]

private theorem piecewiseAffine_inter_fixSet_eq {n k : ℕ} {P : Fin k → Set (Euc n)}
    {F : Fin k → (Euc n →ᴬ[ℝ] Euc n)} (hcomp : IsCompatiblePolyhedralCollection P F) (j : Fin k) :
    P j ∩ fixSet (piecewiseAffineOp P F) =
      P j ∩ (ContinuousAffineMap.id ℝ (Euc n) - F j) ⁻¹' {0} := by
  ext x
  refine ⟨fun ⟨hxP, hxFix⟩ ↦ ⟨hxP, ?_⟩, fun ⟨hxP, hxG⟩ ↦ ⟨hxP, ?_⟩⟩
  · rw [mem_fixSet_iff, piecewiseAffineOp_apply_of_mem hcomp hxP] at hxFix
    simp [hxFix]
  · simp only [Set.mem_preimage, Set.mem_singleton_iff, ContinuousAffineMap.sub_apply,
      ContinuousAffineMap.coe_id, id_eq, sub_eq_zero] at hxG
    rw [mem_fixSet_iff, piecewiseAffineOp_apply_of_mem hcomp hxP]
    exact hxG.symm

private theorem hasLocalErrorBound_piecewiseAffineOp_of_majorant {n k : ℕ}
    {P : Fin k → Set (Euc n)} {F : Fin k → (Euc n →ᴬ[ℝ] Euc n)}
    (hcomp : IsCompatiblePolyhedralCollection P F)
    {M R : ℝ} (hM_pos : 0 < M)
    (hM_ge : maxActiveRelHoffmanConst P F ≤ M)
    (hR_pos : 0 < R)
    (hR_le : ∀ j : Fin k, Disjoint (P j) (fixSet (piecewiseAffineOp P F)) →
      ∀ x ∈ P j, R ≤ M * ‖(ContinuousAffineMap.id ℝ (Euc n) - F j) x‖) :
    HasLocalErrorBound (piecewiseAffineOp P F) R M := by
  refine ⟨hR_pos, hM_pos, fun x hxR ↦ ?_⟩
  let T := piecewiseAffineOp P F
  let G (j : Fin k) : Euc n →ᴬ[ℝ] Euc n := ContinuousAffineMap.id ℝ (Euc n) - F j
  have hx_univ : x ∈ ⋃ j : Fin k, P j := by
    rw [hcomp.2.1]
    exact Set.mem_univ x
  obtain ⟨j, hxP⟩ := Set.mem_iUnion.mp hx_univ
  rw [piecewiseAffine_residual_eq hcomp hxP]
  by_cases hj : (P j ∩ fixSet T).Nonempty
  · have hj_G : (P j ∩ G j ⁻¹' {0}).Nonempty := by
      rwa [← piecewiseAffine_inter_fixSet_eq hcomp j]
    have hdist_sub : Metric.infDist x (fixSet T) ≤ Metric.infDist x (P j ∩ G j ⁻¹' {0}) := by
      rw [← piecewiseAffine_inter_fixSet_eq hcomp j]
      exact Metric.infDist_le_infDist_of_subset Set.inter_subset_right hj
    have hhoff : relHoffmanConst (G j) (P j) ≤ M :=
      (relHoffmanConst_le_maxActiveRelHoffmanConst P F hj).trans hM_ge
    calc Metric.infDist x (fixSet T)
        ≤ Metric.infDist x (P j ∩ G j ⁻¹' {0}) := hdist_sub
      _ ≤ relHoffmanConst (G j) (P j) * ‖G j x‖ :=
          infDist_inter_zero_le_relHoffmanConst_mul (hcomp.1 j).2 hj_G hxP
      _ ≤ M * ‖G j x‖ := mul_le_mul_of_nonneg_right hhoff (norm_nonneg _)
  · have hdisj : Disjoint (P j) (fixSet T) :=
      Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hj)
    exact hxR.trans (hR_le j hdisj x hxP)

/-- Every piecewise affine operator $F = \bigcup_{j=1}^k F_j|_{P_j}$ on $\mathbb{R}^n$ with
nonempty fixed-point set satisfies a local error bound for any positive constant $K \ge
\max_{j : P_j \cap \mathcal{F}_F \ne \emptyset} H(I - F_j | P_j)$. -/
theorem hasLocalErrorBound_piecewiseAffineOp_of_le {n k : ℕ} {P : Fin k → Set (Euc n)}
    {F : Fin k → (Euc n →ᴬ[ℝ] Euc n)} (hcomp : IsCompatiblePolyhedralCollection P F)
    (_hfix : (fixSet (piecewiseAffineOp P F)).Nonempty)
    {K : ℝ} (hK_pos : 0 < K) (hK_ge : maxActiveRelHoffmanConst P F ≤ K) :
    ∃ R₀ > 0, ∀ R : ℝ, 0 < R → R ≤ R₀ →
      HasLocalErrorBound (piecewiseAffineOp P F) R K := by
  classical
  let T := piecewiseAffineOp P F
  let G (j : Fin k) : Euc n →ᴬ[ℝ] Euc n := ContinuousAffineMap.id ℝ (Euc n) - F j
  have hex_eps : ∀ j : Fin k, ∃ ε > 0,
      Disjoint (P j) (fixSet T) → ∀ x ∈ P j, ε ≤ ‖G j x‖ := fun j ↦ by
    by_cases hdisj : Disjoint (P j) (fixSet T)
    · have hdisj_G : Disjoint (P j) (G j ⁻¹' {0}) := by
        rw [Set.disjoint_left] at hdisj ⊢
        intro x hxP hxG
        have hx_inter : x ∈ P j ∩ G j ⁻¹' {0} := ⟨hxP, hxG⟩
        rw [← piecewiseAffine_inter_fixSet_eq hcomp j] at hx_inter
        exact hdisj hxP hx_inter.2
      obtain ⟨ε, hε_pos, hε⟩ :=
        exists_pos_le_norm_affine_of_disjoint (hcomp.1 j).1 (hcomp.1 j).2 hdisj_G
      exact ⟨ε, hε_pos, fun _ ↦ hε⟩
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hdisj⟩
  choose ε hε_pos hε using hex_eps
  let J₁ := Finset.univ.filter fun j : Fin k ↦ Disjoint (P j) (fixSet T)
  let R₀ : ℝ := if h1 : J₁.Nonempty then K * J₁.inf' h1 ε else 1
  have hR₀_pos : 0 < R₀ := by
    dsimp only [R₀]
    split_ifs with h1
    · exact mul_pos hK_pos ((Finset.lt_inf'_iff h1).mpr fun j _ ↦ hε_pos j)
    · exact zero_lt_one
  refine ⟨R₀, hR₀_pos, fun R hR_pos hR_le ↦ ?_⟩
  refine hasLocalErrorBound_piecewiseAffineOp_of_majorant hcomp hK_pos hK_ge
    hR_pos fun j hdisj x hxP ↦ ?_
  have hj_mem : j ∈ J₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hdisj⟩
  have h1 : J₁.Nonempty := ⟨j, hj_mem⟩
  have hR₀_eq : R₀ = K * J₁.inf' h1 ε := by simp [R₀, h1]
  calc R ≤ R₀ := hR_le
    _ = K * J₁.inf' h1 ε := hR₀_eq
    _ ≤ K * ε j := mul_le_mul_of_nonneg_left (Finset.inf'_le ε hj_mem) hK_pos.le
    _ ≤ K * ‖G j x‖ := mul_le_mul_of_nonneg_left (hε j hdisj x hxP) hK_pos.le

/-- Positive `maxActiveRelHoffmanConst P F` implies the fixed-point set of
`piecewiseAffineOp P F` is nonempty. -/
theorem fixSet_nonempty_of_maxActiveRelHoffmanConst_pos {n k : ℕ} {P : Fin k → Set (Euc n)}
    {F : Fin k → (Euc n →ᴬ[ℝ] Euc n)} (hH_pos : 0 < maxActiveRelHoffmanConst P F) :
    (fixSet (piecewiseAffineOp P F)).Nonempty := by
  classical
  let J₀ := Finset.univ.filter fun j : Fin k ↦
    (P j ∩ fixSet (piecewiseAffineOp P F)).Nonempty
  by_contra hnot
  have hJ₀ : ¬ J₀.Nonempty := fun ⟨j, hj⟩ ↦
    let ⟨x, _, hxFix⟩ := (Finset.mem_filter.mp hj).2
    hnot ⟨x, hxFix⟩
  have hzero : maxActiveRelHoffmanConst P F = 0 := by
    dsimp only [maxActiveRelHoffmanConst]
    split_ifs with h
    · exact absurd (by simpa [J₀] using h) hJ₀
    · rfl
  linarith

/-- Every piecewise affine operator $F = \bigcup_{j=1}^k F_j|_{P_j}$ on $\mathbb{R}^n$ with
nonempty fixed-point set satisfies a local error bound with constant $\max(H, 1)$, where
$H = \max_{j : P_j \cap \mathcal{F}_F \ne \emptyset} H(I - F_j | P_j)$. -/
theorem hasLocalErrorBound_piecewiseAffineOp {n k : ℕ} {P : Fin k → Set (Euc n)}
    {F : Fin k → (Euc n →ᴬ[ℝ] Euc n)} (hcomp : IsCompatiblePolyhedralCollection P F)
    (hfix : (fixSet (piecewiseAffineOp P F)).Nonempty) :
    ∃ R₀ > 0, ∀ R : ℝ, 0 < R → R ≤ R₀ →
      HasLocalErrorBound (piecewiseAffineOp P F) R (max (maxActiveRelHoffmanConst P F) 1) :=
  hasLocalErrorBound_piecewiseAffineOp_of_le hcomp hfix
    (lt_of_lt_of_le zero_lt_one (le_max_right _ 1)) (le_max_left _ 1)

/-- When $H = \max_{j : P_j \cap \mathcal{F}_F \ne \emptyset} H(I - F_j | P_j) > 0$,
$F = \bigcup_{j=1}^k F_j|_{P_j}$ satisfies a local error bound with exact constant $H$. -/
theorem hasLocalErrorBound_piecewiseAffineOp_of_pos {n k : ℕ} {P : Fin k → Set (Euc n)}
    {F : Fin k → (Euc n →ᴬ[ℝ] Euc n)} (hcomp : IsCompatiblePolyhedralCollection P F)
    (hH_pos : 0 < maxActiveRelHoffmanConst P F) :
    ∃ R₀ > 0, ∀ R : ℝ, 0 < R → R ≤ R₀ →
      HasLocalErrorBound (piecewiseAffineOp P F) R (maxActiveRelHoffmanConst P F) :=
  hasLocalErrorBound_piecewiseAffineOp_of_le hcomp
    (fixSet_nonempty_of_maxActiveRelHoffmanConst_pos hH_pos) hH_pos le_rfl

/-! ### Closure Properties of Piecewise Affine Operators -/

private theorem isPiecewiseAffine_of_finite_cover {n : ℕ} {ι : Type*} [Finite ι]
    {T : Euc n → Euc n} (Q : ι → Set (Euc n)) (A : ι → (Euc n →ᴬ[ℝ] Euc n))
    (hQ_poly : ∀ idx : ι, TauCeti.IsConvexPolyhedron (Q idx))
    (hQ_cover : (⋃ idx : ι, Q idx) = Set.univ)
    (hQA : ∀ idx : ι, ∀ x ∈ Q idx, T x = A idx x) :
    IsPiecewiseAffine T := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let S := {idx : ι // (Q idx).Nonempty}
  let k := Fintype.card S
  let e : Fin k ≃ S := (Fintype.equivFin S).symm
  let P' : Fin k → Set (Euc n) := fun i ↦ Q (e i).1
  let F' : Fin k → (Euc n →ᴬ[ℝ] Euc n) := fun i ↦ A (e i).1
  have hcomp : IsCompatiblePolyhedralCollection P' F' := by
    refine ⟨fun i ↦ ⟨(e i).2, hQ_poly (e i).1⟩, ?_, fun i j x hxi hxj ↦ ?_⟩
    · apply Set.eq_univ_of_forall
      intro x
      have hx_univ : x ∈ ⋃ idx : ι, Q idx := by
        rw [hQ_cover]
        exact Set.mem_univ x
      obtain ⟨idx, hx_idx⟩ := Set.mem_iUnion.mp hx_univ
      let s : S := ⟨idx, ⟨x, hx_idx⟩⟩
      refine Set.mem_iUnion.mpr ⟨(Fintype.equivFin S) s, ?_⟩
      simpa [P', e, s] using hx_idx
    · rw [← hQA (e i).1 x hxi, ← hQA (e j).1 x hxj]
  refine ⟨k, P', F', hcomp, funext fun x ↦ ?_⟩
  have hx_univ : x ∈ ⋃ i : Fin k, P' i := by
    rw [hcomp.2.1]
    exact Set.mem_univ x
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx_univ
  rw [piecewiseAffineOp_apply_of_mem hcomp hxi]
  exact hQA (e i).1 x hxi

/-- Every continuous affine operator on $\mathbb{R}^n$ is piecewise affine. -/
theorem isPiecewiseAffine_of_affineMap {n : ℕ} (F : Euc n →ᴬ[ℝ] Euc n) :
    IsPiecewiseAffine F := by
  have hcomp : IsCompatiblePolyhedralCollection (fun _ : Fin 1 ↦ (Set.univ : Set (Euc n)))
      (fun _ : Fin 1 ↦ F) :=
    ⟨fun _ ↦ ⟨Set.univ_nonempty, TauCeti.isConvexPolyhedron_univ⟩,
      Set.iUnion_const Set.univ, fun _ _ _ _ _ ↦ rfl⟩
  refine ⟨1, fun _ ↦ Set.univ, fun _ ↦ F, hcomp, funext fun x ↦ ?_⟩
  exact (piecewiseAffineOp_apply_of_mem hcomp (i := 0) (Set.mem_univ x)).symm

/-- The identity operator on $\mathbb{R}^n$ is piecewise affine. -/
theorem isPiecewiseAffine_id (n : ℕ) :
    IsPiecewiseAffine (id : Euc n → Euc n) :=
  isPiecewiseAffine_of_affineMap (ContinuousAffineMap.id ℝ (Euc n))

/-- Every constant operator on $\mathbb{R}^n$ is piecewise affine. -/
theorem isPiecewiseAffine_const {n : ℕ} (c : Euc n) :
    IsPiecewiseAffine (fun _ : Euc n ↦ c) :=
  isPiecewiseAffine_of_affineMap (ContinuousAffineMap.const ℝ (Euc n) c)

/-- Scalar multiples of piecewise affine operators are piecewise affine. -/
theorem IsPiecewiseAffine.smul {n : ℕ} (c : ℝ) {T : Euc n → Euc n} (hT : IsPiecewiseAffine T) :
    IsPiecewiseAffine (c • T) := by
  obtain ⟨k, P, F, hcomp, rfl⟩ := hT
  have hcomp' : IsCompatiblePolyhedralCollection P (fun i ↦ c • F i) :=
    ⟨hcomp.1, hcomp.2.1, fun i j x hxi hxj ↦ by
      simp [hcomp.2.2 i j x hxi hxj]⟩
  refine ⟨k, P, fun i ↦ c • F i, hcomp', funext fun x ↦ ?_⟩
  have hx_univ : x ∈ ⋃ i : Fin k, P i := by
    rw [hcomp.2.1]
    exact Set.mem_univ x
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx_univ
  simp [piecewiseAffineOp_apply_of_mem hcomp hxi, piecewiseAffineOp_apply_of_mem hcomp' hxi]

/-- The negation of a piecewise affine operator is piecewise affine. -/
theorem IsPiecewiseAffine.neg {n : ℕ} {T : Euc n → Euc n} (hT : IsPiecewiseAffine T) :
    IsPiecewiseAffine (-T) := by
  simpa [neg_one_smul] using hT.smul (-1 : ℝ)

/-- The sum of two piecewise affine operators is piecewise affine. -/
theorem IsPiecewiseAffine.add {n : ℕ} {T₁ T₂ : Euc n → Euc n} (hT₁ : IsPiecewiseAffine T₁)
    (hT₂ : IsPiecewiseAffine T₂) :
    IsPiecewiseAffine (T₁ + T₂) := by
  obtain ⟨k₁, P₁, F₁, hcomp₁, rfl⟩ := hT₁
  obtain ⟨k₂, P₂, F₂, hcomp₂, rfl⟩ := hT₂
  refine isPiecewiseAffine_of_finite_cover
    (fun p : Fin k₁ × Fin k₂ ↦ P₁ p.1 ∩ P₂ p.2)
    (fun p : Fin k₁ × Fin k₂ ↦ F₁ p.1 + F₂ p.2)
    (fun p ↦ (hcomp₁.1 p.1).2.inter (hcomp₂.1 p.2).2)
    ?_ (fun p x ⟨hx₁, hx₂⟩ ↦ by
      simp [piecewiseAffineOp_apply_of_mem hcomp₁ hx₁, piecewiseAffineOp_apply_of_mem hcomp₂ hx₂])
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (by rw [hcomp₁.2.1]; exact Set.mem_univ x)
  obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp (by rw [hcomp₂.2.1]; exact Set.mem_univ x)
  exact Set.mem_iUnion.mpr ⟨(i, j), ⟨hxi, hxj⟩⟩

/-- The difference of two piecewise affine operators is piecewise affine. -/
theorem IsPiecewiseAffine.sub {n : ℕ} {T₁ T₂ : Euc n → Euc n} (hT₁ : IsPiecewiseAffine T₁)
    (hT₂ : IsPiecewiseAffine T₂) :
    IsPiecewiseAffine (T₁ - T₂) := by
  rw [sub_eq_add_neg]
  exact hT₁.add hT₂.neg

/-- The composition of two piecewise affine operators is piecewise affine. -/
theorem IsPiecewiseAffine.comp {n : ℕ} {T₁ T₂ : Euc n → Euc n} (hT₁ : IsPiecewiseAffine T₁)
    (hT₂ : IsPiecewiseAffine T₂) :
    IsPiecewiseAffine (T₂ ∘ T₁) := by
  obtain ⟨k₁, P₁, F₁, hcomp₁, rfl⟩ := hT₁
  obtain ⟨k₂, P₂, F₂, hcomp₂, rfl⟩ := hT₂
  refine isPiecewiseAffine_of_finite_cover
    (fun p : Fin k₁ × Fin k₂ ↦ P₁ p.1 ∩ (F₁ p.1) ⁻¹' (P₂ p.2))
    (fun p : Fin k₁ × Fin k₂ ↦ (F₂ p.2).comp (F₁ p.1))
    (fun p ↦ (hcomp₁.1 p.1).2.inter ((hcomp₂.1 p.2).2.preimage (F₁ p.1)))
    ?_ (fun p x ⟨hx₁, hx₂⟩ ↦ by
      simp [piecewiseAffineOp_apply_of_mem hcomp₁ hx₁, piecewiseAffineOp_apply_of_mem hcomp₂ hx₂])
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (by rw [hcomp₁.2.1]; exact Set.mem_univ x)
  obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp
    (by rw [hcomp₂.2.1]; exact Set.mem_univ (piecewiseAffineOp P₁ F₁ x))
  rw [piecewiseAffineOp_apply_of_mem hcomp₁ hxi] at hxj
  exact Set.mem_iUnion.mpr ⟨(i, j), ⟨hxi, hxj⟩⟩

end Papers.arxiv_2510_27540
