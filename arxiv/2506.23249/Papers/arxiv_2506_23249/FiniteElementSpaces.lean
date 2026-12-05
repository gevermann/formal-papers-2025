/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria P. Fernando, S. M. Mallikarjunaiah,
   "An \textsf{AT1} phase-field framework for quasi-static anti-plane shear fracture: Unifying
   $\xi$-based adaptivity and nonlinear strain energy density function", arXiv:2506.23249 (v1),
   https://arxiv.org/abs/2506.23249. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.BilinearQ1.Galerkin
public import Papers.arxiv_2506_23249.SimplicialMesh

import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Continuous Galerkin Finite Element Spaces for Phase-Field Fracture

Formalization of the finite element function spaces of Section 3 (`\label{fem}`, lines 507–522)
and Cartesian `Q₁` bridge (Abstract, line 207; Section 4, `\label{rd}`, lines 555–690) of Fernando
and Mallikarjunaiah (`arXiv:2506.23249v1`, `P2-MPF-SMM.tex`).

## Main declarations

- **Nodal `P₁` bases and continuous Galerkin spaces**: `NodalP1Basis`,
  `PlanarSimplicialMesh.canonicalNodalP1Basis`, `NodalP1Basis.partition_of_unity`, `feSpace`,
  `finrank_feSpace`, `exists_w1p_of_mem_feSpace`, `feSpace.toW1p`, `feSpace.toW1p_injective`.
- **Dirichlet and crack-irreversibility subspaces**: `feHomDirichletSpace`, `feInhomDirichletSet`,
  `dirichletLift`, `feInhomDirichletEquivHom`, `crackedFaces`, `discreteCrackRegion`,
  `feCrackSpace`.
- **Bilinear `Q₁` bridge and unit-square mesh**: `q1BasisFun`, `q1DirichletSpan`, `unitSquareMesh`,
  `unitSquareBasis`, `unitSquare_fe_witnesses`.

## Source correspondence

Read against `P2-MPF-SMM.tex`:
- Section 3 (`\label{fem}`, lines 507–522): `NodalP1Basis`, `feSpace` (`\mathcal{S}_h`),
  `feHomDirichletSpace` (`\mathcal{S}_{d,h}`), `feInhomDirichletSet`, `crackedFaces`
  (`\mathscr{F}_h^{CR}`, defined via `\psi_h \le \Xi_{CR}` on line 518), `discreteCrackRegion`,
  `feCrackSpace` (`\mathcal{S}_{cr,h}`).
- Abstract (line 207) and Section 4 (`\label{rd}`, lines 555–690): `q1BasisFun`,
  `q1DirichletSpan`, `unitSquareMesh`, `unitSquareBasis`.
-/
@[expose] public section
noncomputable section
namespace Papers.arxiv_2506_23249
open MeasureTheory Set TopologicalSpace
open scoped NNReal

private lemma cont_sum {ι X : Type*} [TopologicalSpace X] (s : Finset ι) {f : ι → X → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    rw [show (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x from
      funext fun _ ↦ Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma contOn_sum {ι X : Type*} [TopologicalSpace X] {s : Set X} (t : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert i t hi ih =>
    rw [show (fun x ↦ ∑ j ∈ insert i t, f j x) = fun x ↦ f i x + ∑ j ∈ t, f j x from
      funext fun _ ↦ Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_affineMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (a : E →ᵃ[ℝ] F) :
    Continuous a := by
  have h : (a : E → F) = fun x ↦ a.linear.toContinuousLinearMap x + a 0 := funext fun x ↦ by
    simpa [vadd_eq_add, add_comm] using a.map_vadd (0 : E) x
  rw [h]; exact a.linear.toContinuousLinearMap.continuous.add continuous_const

/-! ### 3. Nodal $P_1$ Lagrange Basis and Continuous Galerkin Spaces -/
section P1Spaces
variable {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
/-- A conforming nodal $P_1$ Lagrange basis `\{\zeta_i\}_{i \in \mathcal{I}_h}` on `M`. -/
@[ext]
structure NodalP1Basis (M : PlanarSimplicialMesh ι κ ε) where
  /-- Nodal basis functions `\zeta_i : \mathbb{R}^2 \to \mathbb{R}`. -/
  basis : ι → EuclideanSpace ℝ (Fin 2) → ℝ
  /-- Continuity of each `\zeta_i` across `\overline{\Lambda}`. -/
  continuousOn :
    ∀ i : ι, ContinuousOn (basis i) (closure (M.domain : Set (EuclideanSpace ℝ (Fin 2))))
  /-- Each `\zeta_i` agrees with an affine map on every closed cell `\bar{\tau}`. -/
  piecewiseAffine : ∀ (i : ι) (k : κ),
    ∃ a : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ, Set.EqOn (basis i) a (M.cellClosed k)
  /-- Diagonal Kronecker delta `\zeta_i(\mathbf{z}_i) = 1`. -/
  kronecker_self : ∀ i : ι, basis i (M.vertices i) = 1
  /-- Off-diagonal Kronecker delta `\zeta_i(\mathbf{z}_j) = 0` for `i \ne j`. -/
  kronecker_ne : ∀ ⦃i j : ι⦄, i ≠ j → basis i (M.vertices j) = 0
/-- Combined Kronecker delta identity `\zeta_i(\mathbf{z}_j) = \delta_{ij}`. -/
@[simp] theorem NodalP1Basis.kronecker [DecidableEq ι] {M : PlanarSimplicialMesh ι κ ε}
    (B : NodalP1Basis M) (i j : ι) : B.basis i (M.vertices j) = if i = j then 1 else 0 := by
  by_cases h : i = j <;> simp [h, B.kronecker_self, B.kronecker_ne]
section CanonicalBasis

variable (M : PlanarSimplicialMesh ι κ ε)

/-- Barycentric coordinate triple of `x` with respect to cell `k` of `M`. -/
def PlanarSimplicialMesh.cellBaryCoord (k : κ) (x : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ :=
  let ξ := (M.refAffineEquiv k).symm x; ![1 - ξ 0 - ξ 1, ξ 0, ξ 1]

private lemma cellBaryCoord_unique {k : κ} {x : EuclideanSpace ℝ (Fin 2)} {w : Fin 3 → ℝ}
    (hw1 : ∑ j : Fin 3, w j = 1) (hwx : ∑ j : Fin 3, w j • M.cellCoords k j = x) :
    w = M.cellBaryCoord k x := by
  let η : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![w 1, w 2]
  have hsum : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_three] using hw1
  have happ : M.refAffineEquiv k η = x := by
    rw [M.refAffineEquiv_apply]; have h0 : η 0 = w 1 := rfl; have h1 : η 1 = w 2 := rfl
    rw [h0, h1, show 1 - w 1 - w 2 = w 0 by linarith]; simpa [Fin.sum_univ_three] using hwx
  have heq := (M.refAffineEquiv k).eq_symm_apply.mpr happ
  have h0 : w 1 = ((M.refAffineEquiv k).symm x) 0 := congrArg (fun v ↦ v 0) heq
  have h1 : w 2 = ((M.refAffineEquiv k).symm x) 1 := congrArg (fun v ↦ v 1) heq
  ext j; fin_cases j <;> [
    (change w 0 = 1 - ((M.refAffineEquiv k).symm x) 0 - ((M.refAffineEquiv k).symm x) 1;
      linarith); exact h0; exact h1]
/-- Cell-local barycentric shape function associated with global vertex `i` on cell `k`. -/
def PlanarSimplicialMesh.localBaryCoord (k : κ) (i : ι) (x : EuclideanSpace ℝ (Fin 2)) : ℝ := by
  classical exact ∑ j : Fin 3, if M.cellVertices k j = i then M.cellBaryCoord k x j else 0
private lemma localBaryCoord_affine (k : κ) (i : ι) :
    ∃ a : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ, ∀ x, M.localBaryCoord k i x = a x := by
  classical
  let e := (M.refAffineEquiv k).symm; let c : Fin 3 → ℝ := ![1 - e 0 0 - e 0 1, e 0 0, e 0 1]
  let p0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap
  let p1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap
  let eL : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := e.linear.toLinearMap
  let L : Fin 3 → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    ![-(p0.comp eL) - (p1.comp eL), p0.comp eL, p1.comp eL]
  have hlin : ∀ (j : Fin 3) (x : EuclideanSpace ℝ (Fin 2)),
      M.cellBaryCoord k x j = c j + L j x := fun j x ↦ by
    have he : e x = e.linear x + e 0 := by
      simpa [e, vadd_eq_add] using e.map_vadd (0 : EuclideanSpace ℝ (Fin 2)) x
    have h0 := congrArg (fun v ↦ v 0) he; have h1 := congrArg (fun v ↦ v 1) he
    simp only [PiLp.add_apply] at h0 h1
    fin_cases j
    · change 1 - e x 0 - e x 1 = (1 - e 0 0 - e 0 1) + (-(e.linear x 0) - e.linear x 1)
      rw [h0, h1]; ring
    · change e x 0 = e 0 0 + e.linear x 0; rw [h0]; ring
    · change e x 1 = e 0 1 + e.linear x 1; rw [h1]; ring
  let cSum := ∑ j : Fin 3, if M.cellVertices k j = i then c j else 0
  let lSum := ∑ j : Fin 3, if M.cellVertices k j = i then L j else 0
  refine ⟨⟨fun x ↦ cSum + lSum x, lSum, fun p v ↦ by simp [vadd_eq_add]; ring⟩, fun x ↦ ?_⟩
  change (∑ j : Fin 3, if M.cellVertices k j = i then M.cellBaryCoord k x j else 0) =
    cSum + lSum x
  simp only [cSum, lSum, LinearMap.sum_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by by_cases h : M.cellVertices k j = i <;> simp [h, hlin j x]
private lemma localBaryCoord_on_edge [DecidableEq ι] (k : κ) (i : ι) {a b : Fin 3}
    (hab : a ≠ b) (t : ℝ) :
    M.localBaryCoord k i ((1 - t) • M.cellCoords k a + t • M.cellCoords k b) =
      (if M.cellVertices k a = i then 1 - t else 0) +
        (if M.cellVertices k b = i then t else 0) := by
  let w : Fin 3 → ℝ := fun j ↦ if j = a then 1 - t else if j = b then t else 0
  have hsum : ∑ j : Fin 3, w j = 1 := by
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | simp [w, Fin.sum_univ_three]
  have hcomb : ∑ j : Fin 3, w j • M.cellCoords k j =
      (1 - t) • M.cellCoords k a + t • M.cellCoords k b := by
    ext c; simp only [w, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | (simp; done) | (simp; ring)
  rw [PlanarSimplicialMesh.localBaryCoord, ← cellBaryCoord_unique M hsum hcomb]
  dsimp only [w]
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab |
    (simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceFinMk, Fin.zero_eta,
      Fin.mk_one, Fin.reduceEq, ↓reduceIte]; split_ifs <;> ring)
private lemma localBaryCoord_eq_on_overlap {k₁ k₂ : κ} {i : ι} {x : EuclideanSpace ℝ (Fin 2)}
    (hx₁ : x ∈ M.cellClosed k₁) (hx₂ : x ∈ M.cellClosed k₂) :
    M.localBaryCoord k₁ i x = M.localBaryCoord k₂ i x := by
  classical
  by_cases hne : k₁ = k₂
  · subst hne; rfl
  have hmem : x ∈ triangleHull (fun j ↦ M.vertices (M.cellVertices k₁ j)) ∩
      triangleHull (fun j ↦ M.vertices (M.cellVertices k₂ j)) := ⟨hx₁, hx₂⟩
  rcases M.conforming k₁ k₂ hne with
    hemp | ⟨j₁, j₂, hvert, hsing⟩ | ⟨a₁, b₁, a₂, b₂, hab₁, hab₂, ha, hb, hseg⟩
  · rw [hemp] at hmem; exact hmem.elim
  · rw [hsing, mem_singleton_iff] at hmem
    let e₁ : Fin 3 → ℝ := fun j ↦ if j = j₁ then 1 else 0
    let e₂ : Fin 3 → ℝ := fun j ↦ if j = j₂ then 1 else 0
    have hw₁ := cellBaryCoord_unique M (k := k₁) (x := x) (w := e₁) (by simp [e₁])
      (by simp [e₁, hmem])
    have hw₂ := cellBaryCoord_unique M (k := k₂) (x := x) (w := e₂) (by simp [e₂])
      (by simp [e₂, ← hvert, hmem])
    have hterm : ∀ (k : κ) (r : Fin 3),
        (∑ j : Fin 3, if M.cellVertices k j = i then (if j = r then (1 : ℝ) else 0) else 0) =
          if M.cellVertices k r = i then 1 else 0 := fun k r ↦ by
      have h1 : ∀ j : Fin 3,
          (if M.cellVertices k j = i then (if j = r then (1 : ℝ) else 0) else 0) =
          if j = r then (if M.cellVertices k r = i then 1 else 0) else 0 :=
        fun j ↦ by by_cases hj : j = r <;> simp [hj]
      simp [h1]
    simp only [PlanarSimplicialMesh.localBaryCoord, ← hw₁, ← hw₂, e₁, e₂, hterm, hvert]
  · rw [hseg, segment_eq_image] at hmem; obtain ⟨t, _, ht⟩ := hmem
    have h1 : x = (1 - t) • M.cellCoords k₁ a₁ + t • M.cellCoords k₁ b₁ := ht.symm
    have h2 : x = (1 - t) • M.cellCoords k₂ a₂ + t • M.cellCoords k₂ b₂ := by
      rw [← ht, M.cellCoords_apply, M.cellCoords_apply, ha, hb]
    conv_lhs => rw [h1, localBaryCoord_on_edge M k₁ i hab₁ t]
    conv_rhs => rw [h2, localBaryCoord_on_edge M k₂ i hab₂ t]
    rw [ha, hb]
/-- Global canonical nodal basis function assembled cellwise via barycentric coordinates. -/
def PlanarSimplicialMesh.canonicalBasisFun (i : ι) (x : EuclideanSpace ℝ (Fin 2)) : ℝ := by
  classical exact if hx : ∃ k : κ, x ∈ M.cellClosed k then M.localBaryCoord hx.choose i x else 0
private lemma canonicalBasisFun_eq_local {k : κ} {i : ι} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ M.cellClosed k) : M.canonicalBasisFun i x = M.localBaryCoord k i x := by
  classical
  have hex : ∃ k' : κ, x ∈ M.cellClosed k' := ⟨k, hx⟩
  simp only [PlanarSimplicialMesh.canonicalBasisFun, hex, ↓reduceDIte]
  exact localBaryCoord_eq_on_overlap M hex.choose_spec hx
/-- Kronecker delta values of `canonicalBasisFun` at mesh vertices. -/
theorem PlanarSimplicialMesh.canonicalBasisFun_vertex (i j : ι) :
    (i = j → M.canonicalBasisFun i (M.vertices j) = 1) ∧
    (i ≠ j → M.canonicalBasisFun i (M.vertices j) = 0) := by
  classical
  obtain ⟨k, r, hr⟩ := M.vertex_mem_cells j
  have hv : M.vertices j ∈ M.cellClosed k := hr ▸ subset_convexHull ℝ _ ⟨r, rfl⟩
  let er : Fin 3 → ℝ := fun s ↦ if s = r then 1 else 0
  have hw := cellBaryCoord_unique M (k := k) (x := M.vertices j) (w := er)
    (by simp [er]) (by simp [er, hr])
  have hterm : ∀ s : Fin 3, (if M.cellVertices k s = i then er s else 0) =
      if s = r then (if M.cellVertices k r = i then 1 else 0) else 0 := fun s ↦ by
    by_cases hs : s = r <;> simp [er, hs]
  have hev : M.canonicalBasisFun i (M.vertices j) = if j = i then 1 else 0 := by
    rw [canonicalBasisFun_eq_local M hv, PlanarSimplicialMesh.localBaryCoord, ← hw]
    simp [hterm, hr]
  exact ⟨fun hij ↦ by rw [hev, hij]; simp, fun hij ↦ by rw [hev]; simp [hij.symm]⟩
/-- Canonical conforming nodal $P_1$ Lagrange basis constructed directly from `M`. -/
def PlanarSimplicialMesh.canonicalNodalP1Basis : NodalP1Basis M where
  basis := M.canonicalBasisFun
  continuousOn i := by
    rw [← M.cover]
    refine (locallyFinite_of_finite _).continuousOn_iUnion (fun k ↦ (M.cellClosed_props k).1)
      fun k ↦ ?_
    obtain ⟨a, ha⟩ := localBaryCoord_affine M k i
    exact (continuous_affineMap a).continuousOn.congr fun x hx ↦
      (canonicalBasisFun_eq_local M hx).trans (ha x)
  piecewiseAffine i k := by
    obtain ⟨a, ha⟩ := localBaryCoord_affine M k i
    exact ⟨a, fun x hx ↦ (canonicalBasisFun_eq_local M hx).trans (ha x)⟩
  kronecker_self i := (M.canonicalBasisFun_vertex i i).1 rfl
  kronecker_ne _ _ hij := (M.canonicalBasisFun_vertex _ _).2 hij
/-- Every canonical basis function is globally nonnegative on `ℝ²`. -/
theorem PlanarSimplicialMesh.canonicalNodalP1Basis_nonneg (i : ι)
    (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ M.canonicalNodalP1Basis.basis i x := by
  classical
  change 0 ≤ M.canonicalBasisFun i x
  by_cases hx : ∃ k : κ, x ∈ M.cellClosed k
  · obtain ⟨k, hk⟩ := hx; rw [canonicalBasisFun_eq_local M hk, PlanarSimplicialMesh.localBaryCoord]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    split_ifs
    · obtain ⟨w, hw0, hw1, hwx⟩ := mem_triangleHull_iff.mp hk
      exact cellBaryCoord_unique M hw1 hwx ▸ hw0 j
    · exact le_rfl
  · simp [PlanarSimplicialMesh.canonicalBasisFun, hx]
end CanonicalBasis
section BasisProperties
variable {M : PlanarSimplicialMesh ι κ ε} (B : NodalP1Basis M)
private lemma NodalP1Basis.eval_eq_sum_cell [DecidableEq ι] (i : ι) {k : κ}
    {x : EuclideanSpace ℝ (Fin 2)} {w : Fin 3 → ℝ} (hw1 : ∑ j : Fin 3, w j = 1)
    (hwx : ∑ j : Fin 3, w j • M.cellCoords k j = x) (hx : x ∈ M.cellClosed k) :
    B.basis i x = ∑ j : Fin 3, w j * if i = M.cellVertices k j then (1 : ℝ) else 0 := by
  obtain ⟨a, ha⟩ := B.piecewiseAffine i k
  have hcomb : Finset.univ.affineCombination ℝ (M.cellCoords k) w = x := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1, hwx]
  rw [ha hx, ← hcomb, Finset.map_affineCombination _ _ _ hw1 a,
    Finset.affineCombination_eq_linear_combination _ _ _ hw1]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [Function.comp_def]
  rw [← ha (subset_convexHull ℝ _ ⟨j, rfl⟩), M.cellCoords_apply, B.kronecker, smul_eq_mul]
/-- Pointwise bounds `0 \le \zeta_i(x) \le 1` and partition of unity `\sum_i \zeta_i(x) = 1` on
`\overline{\Lambda}` for any `NodalP1Basis`. -/
theorem NodalP1Basis.partition_of_unity {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ closure (M.domain : Set (EuclideanSpace ℝ (Fin 2)))) :
    (∀ i : ι, 0 ≤ B.basis i x ∧ B.basis i x ≤ 1) ∧ ∑ i : ι, B.basis i x = 1 := by
  classical
  rw [← M.cover, mem_iUnion] at hx; obtain ⟨k, hk⟩ := hx; change x ∈ M.cellClosed k at hk
  obtain ⟨w, hw0, hw1, hwx⟩ := mem_triangleHull_iff.mp hk
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [B.eval_eq_sum_cell i hw1 hwx hk]
    exact ⟨Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw0 j) (by split_ifs <;> norm_num),
      (Finset.sum_le_sum fun j _ ↦ by split_ifs <;> nlinarith [hw0 j]).trans_eq hw1⟩
  · simp_rw [B.eval_eq_sum_cell _ hw1 hwx hk]; rw [Finset.sum_comm]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact hw1
/-- Any two nodal $P_1$ bases on the same mesh agree on `\overline{\Lambda}`. -/
theorem NodalP1Basis.eqOn_closure (B₁ B₂ : NodalP1Basis M) (i : ι) :
    Set.EqOn (B₁.basis i) (B₂.basis i) (closure (M.domain : Set (EuclideanSpace ℝ (Fin 2)))) := by
  classical
  intro x hx; rw [← M.cover, mem_iUnion] at hx; obtain ⟨k, hk⟩ := hx
  change x ∈ M.cellClosed k at hk; obtain ⟨w, _, hw1, hwx⟩ := mem_triangleHull_iff.mp hk
  rw [B₁.eval_eq_sum_cell i hw1 hwx hk, B₂.eval_eq_sum_cell i hw1 hwx hk]
/-- Continuous Galerkin $P_1$ finite element space `\mathcal{S}_h = \mathrm{span}\{\zeta_i\}`. -/
def feSpace (M : PlanarSimplicialMesh ι κ ε) (B : NodalP1Basis M) :
    Submodule ℝ (EuclideanSpace ℝ (Fin 2) → ℝ) := Submodule.span ℝ (Set.range B.basis)
/-- Definitional formula for `feSpace`. -/
theorem feSpace_def (M : PlanarSimplicialMesh ι κ ε) (B : NodalP1Basis M) :
    feSpace M B = Submodule.span ℝ (Set.range B.basis) := rfl
/-- Coordinate expansion characterization of membership in `feSpace`. -/
@[simp, grind =] theorem mem_feSpace_iff {M : PlanarSimplicialMesh ι κ ε} {B : NodalP1Basis M}
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} :
    φ ∈ feSpace M B ↔ ∃ c : ι → ℝ, φ = ∑ i : ι, c i • B.basis i := by
  rw [feSpace_def, Submodule.mem_span_range_iff_exists_fun]; exact exists_congr fun _ ↦ eq_comm
/-- Linear independence of `B.basis` from the Kronecker delta property. -/
theorem linearIndependent_nodalP1Basis (M : PlanarSimplicialMesh ι κ ε) (B : NodalP1Basis M) :
    LinearIndependent ℝ B.basis := by
  classical
  rw [Fintype.linearIndependent_iff]; intro c hc j
  simpa [Finset.sum_apply, B.kronecker] using congrFun hc (M.vertices j)
/-- `feSpace M B` is finite-dimensional over `ℝ`. -/
instance instModuleFiniteFeSpace (M : PlanarSimplicialMesh ι κ ε) (B : NodalP1Basis M) :
    Module.Finite ℝ (feSpace M B) := Module.Finite.span_of_finite ℝ (Set.finite_range B.basis)
/-- Exact dimension identity `\dim \mathcal{S}_h = |\mathcal{I}_h|`. -/
@[simp] theorem finrank_feSpace (M : PlanarSimplicialMesh ι κ ε) (B : NodalP1Basis M) :
    Module.finrank ℝ (feSpace M B) = Fintype.card ι := by
  rw [feSpace_def, finrank_span_eq_card (linearIndependent_nodalP1Basis M B)]
/-- Every `\phi_h \in \mathcal{S}_h` expands uniquely in terms of its nodal values. -/
theorem eq_sum_nodal_of_mem_feSpace {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : φ ∈ feSpace M B) : φ = ∑ i : ι, φ (M.vertices i) • B.basis i := by
  classical
  obtain ⟨c, rfl⟩ := mem_feSpace_iff.mp hφ
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Finset.sum_apply, B.kronecker]
/-- Every `\phi_h \in \mathcal{S}_h` is continuous on `\overline{\Lambda}`. -/
theorem continuousOn_of_mem_feSpace {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : φ ∈ feSpace M B) :
    ContinuousOn φ (closure (M.domain : Set (EuclideanSpace ℝ (Fin 2)))) := by
  obtain ⟨c, rfl⟩ := mem_feSpace_iff.mp hφ
  rw [show (∑ i : ι, c i • B.basis i) = fun x ↦ ∑ i : ι, c i * B.basis i x from
    funext fun _ ↦ by simp [Finset.sum_apply]]
  exact contOn_sum Finset.univ fun i _ ↦ continuousOn_const.mul (B.continuousOn i)
/-- Every `\phi_h \in \mathcal{S}_h` agrees with an affine map on each closed cell `\bar{\tau}`. -/
theorem piecewiseAffine_of_mem_feSpace {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : φ ∈ feSpace M B) (k : κ) :
    ∃ a : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ, Set.EqOn φ a (M.cellClosed k) := by
  obtain ⟨c, rfl⟩ := mem_feSpace_iff.mp hφ
  choose aff haff using fun i : ι ↦ B.piecewiseAffine i k
  refine ⟨⟨fun x ↦ ∑ i : ι, c i * aff i x, ∑ i : ι, c i • (aff i).linear, fun p v ↦ ?_⟩,
    fun x hx ↦ ?_⟩
  · simp only [vadd_eq_add, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      have hv := (aff i).map_vadd p v; rw [vadd_eq_add, vadd_eq_add] at hv; rw [hv]; ring
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, AffineMap.coe_mk]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (c i * ·) (haff i hx)
/-- Every function `\phi \in \mathcal{S}_h` is represented in `H^1(\Lambda) = W^{1,2}(\Lambda)`. -/
theorem exists_w1p_of_mem_feSpace {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : φ ∈ feSpace M B) :
    ∃ u : TauCeti.W1p volume M.domain 2,
      TauCeti.W1p.value u =ᵐ[volume.restrict (M.domain : Set (EuclideanSpace ℝ (Fin 2)))] φ := by
  classical
  have hfin := M.isFiniteMeasure_domain; have hcl := continuousOn_of_mem_feSpace B hφ
  choose aff haff using fun k : κ ↦ piecewiseAffine_of_mem_feSpace B hφ k
  let K : ℝ≥0 := Finset.univ.sup fun k : κ ↦ ‖(aff k).linear.toContinuousLinearMap‖₊
  have hcell : ∀ k : κ, LipschitzOnWith K φ (M.cellClosed k) := fun k ↦
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      rw [dist_eq_norm, haff k hx, haff k hy]
      have hv : aff k x - aff k y = (aff k).linear.toContinuousLinearMap (x - y) := by
        have h := (aff k).map_vadd y (x - y); rw [vadd_eq_add, vadd_eq_add, sub_add_cancel] at h
        exact sub_eq_iff_eq_add.mpr h
      exact hv ▸ ((aff k).linear.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr
          (Finset.le_sup (f := fun j : κ ↦ ‖(aff j).linear.toContinuousLinearMap‖₊)
            (Finset.mem_univ k))) (norm_nonneg _))
  have hball : ∀ x ∈ (M.domain : Set (EuclideanSpace ℝ (Fin 2))),
      ∃ r > 0, LipschitzOnWith K φ (Metric.ball x r) := fun x hx ↦ by
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp M.domain.isOpen x hx
    refine ⟨r, hr, FiniteElement.lipschitzOnWith_of_finite_closed_cover (convex_ball x r)
      Finset.univ M.cellClosed φ K (fun k _ ↦ (M.cellClosed_props k).1) (fun y hy ↦ ?_)
      fun k _ ↦ (hcell k).mono Set.inter_subset_right⟩
    have hmem : y ∈ ⋃ k : κ, M.cellClosed k := M.cover.symm ▸ subset_closure (hsub hy)
    obtain ⟨k, hk⟩ := mem_iUnion.mp hmem; exact mem_iUnion₂.mpr ⟨k, Finset.mem_univ k, hk⟩
  have hloc : LocallyLipschitzOn (M.domain : Set (EuclideanSpace ℝ (Fin 2))) φ := fun x hx ↦
    let ⟨r, hr, hl⟩ := hball x hx
    ⟨K, Metric.ball x r, nhdsWithin_le_nhds (Metric.ball_mem_nhds x hr), hl⟩
  obtain ⟨C, hC⟩ := M.isCompact_closure_domain.exists_bound_of_continuousOn hcl
  have hu : MemLp φ 2 (volume.restrict (M.domain : Set (EuclideanSpace ℝ (Fin 2)))) :=
    MemLp.of_bound ((hcl.mono subset_closure).aestronglyMeasurable M.domain.isOpen.measurableSet)
      C ((ae_restrict_iff' M.domain.isOpen.measurableSet).mpr
        (Filter.Eventually.of_forall fun x hx ↦ hC x (subset_closure hx)))
  have hD : MemLp (fderiv ℝ φ) 2 (volume.restrict (M.domain : Set (EuclideanSpace ℝ (Fin 2)))) :=
    MemLp.of_bound (measurable_fderiv ℝ φ).aestronglyMeasurable (K : ℝ)
      ((ae_restrict_iff' M.domain.isOpen.measurableSet).mpr (Filter.Eventually.of_forall
        fun x hx ↦ let ⟨_, hr, hl⟩ := hball x hx
          norm_fderiv_le_of_lipschitzOn ℝ (Metric.ball_mem_nhds x hr) hl))
  exact ⟨(TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    hu hD hloc.hasWeakFDerivOn_fderiv).choose,
    (TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
      hu hD hloc.hasWeakFDerivOn_fderiv).choose_spec.1⟩
/-- Every nodal $P_1$ basis function `\zeta_i` belongs to `H^1(\Lambda) = W^{1,2}(\Lambda)`. -/
theorem NodalP1Basis.exists_w1p (i : ι) :
    ∃ u : TauCeti.W1p volume M.domain 2,
      TauCeti.W1p.value u =ᵐ[volume.restrict (M.domain : Set (EuclideanSpace ℝ (Fin 2)))]
        B.basis i := exists_w1p_of_mem_feSpace B (Submodule.subset_span ⟨i, rfl⟩)
/-- Canonical linear embedding `\mathcal{S}_h \hookrightarrow H^1(\Lambda)`. -/
def feSpace.toW1p (M : PlanarSimplicialMesh ι κ ε) (B : NodalP1Basis M) :
    feSpace M B →ₗ[ℝ] TauCeti.W1p volume M.domain 2 where
  toFun φ := (exists_w1p_of_mem_feSpace B φ.2).choose
  map_add' φ₁ φ₂ := TauCeti.W1p.ext_value <| Lp.ext <|
    (exists_w1p_of_mem_feSpace B (φ₁ + φ₂).2).choose_spec.trans <|
      (((exists_w1p_of_mem_feSpace B φ₁.2).choose_spec).symm.add
        ((exists_w1p_of_mem_feSpace B φ₂.2).choose_spec).symm).trans
        (TauCeti.W1p.value_add_ae _ _).symm
  map_smul' c φ := TauCeti.W1p.ext_value <| Lp.ext <|
    (exists_w1p_of_mem_feSpace B (c • φ).2).choose_spec.trans <|
      (((exists_w1p_of_mem_feSpace B φ.2).choose_spec).symm.const_smul c).trans
        (TauCeti.W1p.value_smul_ae c _).symm
/-- Almost-everywhere representative identity for `feSpace.toW1p`. -/
theorem feSpace.value_toW1p_ae (φ : feSpace M B) :
    TauCeti.W1p.value (feSpace.toW1p M B φ) =ᵐ[volume.restrict (M.domain : Set _)] φ.1 :=
  (exists_w1p_of_mem_feSpace B φ.2).choose_spec
/-- Injectivity of the Sobolev embedding `\mathcal{S}_h \hookrightarrow H^1(\Lambda)`. -/
theorem feSpace.toW1p_injective : Function.Injective (feSpace.toW1p M B) := by
  rw [injective_iff_map_eq_zero]; intro φ hφ0
  have hae : (φ.1 : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (M.domain : Set _)] 0 := by
    have hval := feSpace.value_toW1p_ae B φ; rw [hφ0] at hval
    have hz : TauCeti.W1p.value (0 : TauCeti.W1p volume M.domain 2) = 0 := by
      rw [← TauCeti.W1p.valueL_apply, map_zero]
    exact hval.symm.trans (by rw [hz]; exact Lp.coeFn_zero _ _ _)
  have hdom : Set.EqOn φ.1 0 (M.domain : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro x hx; by_contra hne
    have hca : ContinuousAt φ.1 x :=
      ((continuousOn_of_mem_feSpace B φ.2).mono subset_closure x hx).continuousAt
        (M.domain.isOpen.mem_nhds hx)
    obtain ⟨U, hUs, hUo, hUm⟩ := _root_.mem_nhds_iff.mp
      ((hca.eventually_ne hne).and (M.domain.isOpen.mem_nhds hx))
    have hnull : volume U = 0 := by
      have ha : volume.restrict (M.domain : Set _) {y | φ.1 y ≠ 0} = 0 := by
        simpa [Filter.EventuallyEq, ae_iff] using hae
      rw [Measure.restrict_apply₀' M.domain.isOpen.measurableSet.nullMeasurableSet] at ha
      exact measure_mono_null (fun y hy ↦ by
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, SetLike.mem_coe]
        exact ⟨(hUs hy).1, (hUs hy).2⟩) ha
    exact (hUo.measure_pos volume ⟨x, hUm⟩).ne' hnull
  have hcl := hdom.of_subset_closure (continuousOn_of_mem_feSpace B φ.2) continuousOn_const
    subset_closure Subset.rfl
  ext x; rw [eq_sum_nodal_of_mem_feSpace B φ.2]; simp [fun i ↦ hcl (M.vertex_mem_closure i)]
/-- Homogeneous Dirichlet finite element space `\mathcal{S}_{d,h}`. -/
def feHomDirichletSpace (M : PlanarSimplicialMesh ι κ ε) (B : NodalP1Basis M) :
    Submodule ℝ (EuclideanSpace ℝ (Fin 2) → ℝ) where
  carrier := {φ | φ ∈ feSpace M B ∧ ∀ i ∈ M.dirichletNodes, φ (M.vertices i) = 0}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ ↦ rfl⟩
  add_mem' := fun ⟨h₁, z₁⟩ ⟨h₂, z₂⟩ ↦
    ⟨Submodule.add_mem _ h₁ h₂, fun i hi ↦ by simp [z₁ i hi, z₂ i hi]⟩
  smul_mem' := fun c _ ⟨h, z⟩ ↦ ⟨Submodule.smul_mem _ c h, fun i hi ↦ by simp [z i hi]⟩
/-- Definitional formula for `feHomDirichletSpace`. -/
theorem feHomDirichletSpace_def (M : PlanarSimplicialMesh ι κ ε) (B : NodalP1Basis M) :
    (feHomDirichletSpace M B : Set (EuclideanSpace ℝ (Fin 2) → ℝ)) =
      {φ | φ ∈ feSpace M B ∧ ∀ i ∈ M.dirichletNodes, φ (M.vertices i) = 0} := rfl
/-- Membership characterization for `feHomDirichletSpace`. -/
@[simp, grind =] theorem mem_feHomDirichletSpace_iff {φ : EuclideanSpace ℝ (Fin 2) → ℝ} :
    φ ∈ feHomDirichletSpace M B ↔
      φ ∈ feSpace M B ∧ ∀ i ∈ M.dirichletNodes, φ (M.vertices i) = 0 := Iff.rfl
/-- Inclusion `\mathcal{S}_{d,h} \le \mathcal{S}_h`. -/
theorem feHomDirichletSpace_le_feSpace : feHomDirichletSpace M B ≤ feSpace M B := fun _ h ↦ h.1
/-- Non-homogeneous Dirichlet finite element affine set `\mathcal{S}^n_{g,h}`. -/
def feInhomDirichletSet (M : PlanarSimplicialMesh ι κ ε) (B : NodalP1Basis M)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) : Set (EuclideanSpace ℝ (Fin 2) → ℝ) :=
  {φ | φ ∈ feSpace M B ∧ ∀ i ∈ M.dirichletNodes, φ (M.vertices i) = g (M.vertices i)}
/-- Definitional formula for `feInhomDirichletSet`. -/
theorem feInhomDirichletSet_def (M : PlanarSimplicialMesh ι κ ε) (B : NodalP1Basis M)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    feInhomDirichletSet M B g =
      {φ | φ ∈ feSpace M B ∧ ∀ i ∈ M.dirichletNodes, φ (M.vertices i) = g (M.vertices i)} := rfl
/-- Membership characterization for `feInhomDirichletSet`. -/
@[simp, grind =] theorem mem_feInhomDirichletSet_iff {g φ : EuclideanSpace ℝ (Fin 2) → ℝ} :
    φ ∈ feInhomDirichletSet M B g ↔
      φ ∈ feSpace M B ∧ ∀ i ∈ M.dirichletNodes, φ (M.vertices i) = g (M.vertices i) := Iff.rfl
/-- Canonical Dirichlet boundary interpolant lifting `g` on `M.dirichletNodes`. -/
def dirichletLift (M : PlanarSimplicialMesh ι κ ε) (B : NodalP1Basis M)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ := by
  classical exact ∑ i : ι, (if i ∈ M.dirichletNodes then g (M.vertices i) else 0) • B.basis i
/-- Definitional formula for `dirichletLift`. -/
theorem dirichletLift_def (M : PlanarSimplicialMesh ι κ ε) (B : NodalP1Basis M)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) : dirichletLift M B g = by
      classical
      exact ∑ i : ι, (if i ∈ M.dirichletNodes then g (M.vertices i) else 0) • B.basis i := rfl
/-- `dirichletLift M B g` belongs to `feInhomDirichletSet M B g`. -/
theorem dirichletLift_mem_feInhomDirichletSet (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    dirichletLift M B g ∈ feInhomDirichletSet M B g := by
  classical
  refine ⟨mem_feSpace_iff.mpr ⟨_, rfl⟩, fun i hi ↦ ?_⟩
  simp only [dirichletLift, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, B.kronecker]; simp [hi]
/-- Every non-homogeneous Dirichlet finite element set `\mathcal{S}^n_{g,h}` is nonempty. -/
theorem feInhomDirichletSet_nonempty (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    (feInhomDirichletSet M B g).Nonempty :=
  ⟨dirichletLift M B g, dirichletLift_mem_feInhomDirichletSet B g⟩
/-- Affine-translate characterization: `\phi \in \mathcal{S}^n_{g,h}` iff
`\phi - \phi_0 \in \mathcal{S}_{d,h}` for any fixed `\phi_0 \in \mathcal{S}^n_{g,h}`. -/
theorem sub_mem_feHomDirichletSpace_iff {g φ₀ φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ₀ : φ₀ ∈ feInhomDirichletSet M B g) :
    φ - φ₀ ∈ feHomDirichletSpace M B ↔ φ ∈ feInhomDirichletSet M B g := by
  rw [mem_feHomDirichletSpace_iff, mem_feInhomDirichletSet_iff]
  refine ⟨fun ⟨hsub, hz⟩ ↦ ⟨by simpa using Submodule.add_mem _ hsub hφ₀.1, fun i hi ↦ by
    have := hz i hi; simp only [Pi.sub_apply, sub_eq_zero] at this
    exact this.trans (hφ₀.2 i hi)⟩,
    fun ⟨hφ, hg⟩ ↦ ⟨Submodule.sub_mem _ hφ hφ₀.1, fun i hi ↦ by simp [hg i hi, hφ₀.2 i hi]⟩⟩
/-- Explicit affine-translate equivalence `\mathcal{S}_{d,h} \simeq \mathcal{S}^n_{g,h}`. -/
def feInhomDirichletEquivHom (M : PlanarSimplicialMesh ι κ ε) (B : NodalP1Basis M)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) : feHomDirichletSpace M B ≃ feInhomDirichletSet M B g where
  toFun ψ := ⟨dirichletLift M B g + ψ.1, by
    rw [← sub_mem_feHomDirichletSpace_iff B (dirichletLift_mem_feInhomDirichletSet B g),
      add_sub_cancel_left]; exact ψ.2⟩
  invFun φ := ⟨φ.1 - dirichletLift M B g,
    (sub_mem_feHomDirichletSpace_iff B (dirichletLift_mem_feInhomDirichletSet B g)).mpr φ.2⟩
  left_inv ψ := by ext x; simp
  right_inv φ := by ext x; simp
/-- Discrete cracked faces `\mathscr{F}^{CR}_h(\psi_h, \Xi_{CR})`. -/
def crackedFaces (M : PlanarSimplicialMesh ι κ ε)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (tol : ℝ) : Finset ε := by
  classical
  exact @Finset.filter ε (fun e ↦ ∀ z ∈ M.faceClosed e, ψ z ≤ tol) (Classical.decPred _) Finset.univ
/-- Definitional formula for `crackedFaces`. -/
theorem crackedFaces_def (M : PlanarSimplicialMesh ι κ ε)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (tol : ℝ) :
    crackedFaces M ψ tol = by
      classical
      exact @Finset.filter ε (fun e ↦ ∀ z ∈ M.faceClosed e, ψ z ≤ tol)
        (Classical.decPred _) Finset.univ := rfl
/-- Membership characterization for `crackedFaces`. -/
@[simp, grind =] theorem mem_crackedFaces_iff {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {tol : ℝ}
    {e : ε} : e ∈ crackedFaces M ψ tol ↔ ∀ z ∈ M.faceClosed e, ψ z ≤ tol := by
  classical simp [crackedFaces_def]
/-- For `\psi \in \mathcal{S}_h`, face cracking is equivalent to the two endpoint inequalities. -/
theorem mem_crackedFaces_iff_vertices {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : ψ ∈ feSpace M B) {tol : ℝ} {e : ε} :
    e ∈ crackedFaces M ψ tol ↔
      ψ (M.vertices (M.faces e 0)) ≤ tol ∧ ψ (M.vertices (M.faces e 1)) ≤ tol := by
  rw [mem_crackedFaces_iff]
  refine ⟨fun h ↦ ⟨h _ (left_mem_segment _ _ _), h _ (right_mem_segment _ _ _)⟩,
    fun ⟨h0, h1⟩ z hz ↦ ?_⟩
  obtain ⟨k, a, b, _, ha, hb⟩ := M.face_mem_cells e
  obtain ⟨aff, haff⟩ := piecewiseAffine_of_mem_feSpace B hψ k
  have hsub : M.faceClosed e ⊆ M.cellClosed k := by
    rw [PlanarSimplicialMesh.faceClosed_def, ha, hb]
    exact (M.cellClosed_props k).2.2.1.segment_subset
      (subset_convexHull ℝ _ ⟨a, rfl⟩) (subset_convexHull ℝ _ ⟨b, rfl⟩)
  rw [PlanarSimplicialMesh.faceClosed_def, segment_eq_image] at hz; obtain ⟨t, ht, rfl⟩ := hz
  have hpt : (1 - t) • M.vertices (M.faces e 0) + t • M.vertices (M.faces e 1) ∈ M.cellClosed k :=
    hsub (by rw [PlanarSimplicialMesh.faceClosed_def, segment_eq_image]; exact ⟨t, ht, rfl⟩)
  rw [haff hpt, show (1 - t) • M.vertices (M.faces e 0) + t • M.vertices (M.faces e 1) =
      AffineMap.lineMap (M.vertices (M.faces e 0)) (M.vertices (M.faces e 1)) t from
    (AffineMap.lineMap_apply_module _ _ _).symm, AffineMap.apply_lineMap,
    AffineMap.lineMap_apply_module, ← haff (hsub (left_mem_segment _ _ _)),
    ← haff (hsub (right_mem_segment _ _ _)), smul_eq_mul, smul_eq_mul]
  nlinarith [ht.1, ht.2]
/-- Discrete crack region `C_h = \bigcup_{f \in \mathscr{F}^{CR}_h} \bar{f}`. -/
def discreteCrackRegion (M : PlanarSimplicialMesh ι κ ε)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (tol : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ e ∈ crackedFaces M ψ tol, M.faceClosed e
/-- Definitional formula for `discreteCrackRegion`. -/
theorem discreteCrackRegion_def (M : PlanarSimplicialMesh ι κ ε)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (tol : ℝ) :
    discreteCrackRegion M ψ tol = ⋃ e ∈ crackedFaces M ψ tol, M.faceClosed e := rfl
/-- Membership characterization for `discreteCrackRegion`. -/
@[simp, grind =] theorem mem_discreteCrackRegion_iff {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {tol : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ discreteCrackRegion M ψ tol ↔ ∃ e ∈ crackedFaces M ψ tol, z ∈ M.faceClosed e := by
  simp [discreteCrackRegion_def]
/-- `discreteCrackRegion` is closed in `EuclideanSpace ℝ (Fin 2)` and contained in
`\overline{\Lambda}`. -/
theorem discreteCrackRegion_props (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (tol : ℝ) :
    IsClosed (discreteCrackRegion M ψ tol) ∧
      discreteCrackRegion M ψ tol ⊆ closure (M.domain : Set (EuclideanSpace ℝ (Fin 2))) :=
  ⟨by rw [discreteCrackRegion_def]; exact isClosed_biUnion_finset fun e _ ↦ M.isClosed_faceClosed e,
    fun _ hz ↦ let ⟨e, _, hze⟩ := mem_discreteCrackRegion_iff.mp hz
      M.faceClosed_subset_closure e hze⟩
/-- Discrete crack-irreversibility finite element space `\mathcal{S}^n_{cr,h}`. -/
def feCrackSpace (M : PlanarSimplicialMesh ι κ ε) (B : NodalP1Basis M)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (tol : ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin 2) → ℝ) where
  carrier := {φ | φ ∈ feSpace M B ∧ ∀ z ∈ discreteCrackRegion M ψ tol, φ z = 0}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ ↦ rfl⟩
  add_mem' := fun ⟨h₁, z₁⟩ ⟨h₂, z₂⟩ ↦
    ⟨Submodule.add_mem _ h₁ h₂, fun z hz ↦ by simp [z₁ z hz, z₂ z hz]⟩
  smul_mem' := fun c _ ⟨h, z⟩ ↦ ⟨Submodule.smul_mem _ c h, fun z' hz' ↦ by simp [z z' hz']⟩
/-- Definitional formula for `feCrackSpace`. -/
theorem feCrackSpace_def (M : PlanarSimplicialMesh ι κ ε) (B : NodalP1Basis M)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (tol : ℝ) :
    (feCrackSpace M B ψ tol : Set (EuclideanSpace ℝ (Fin 2) → ℝ)) =
      {φ | φ ∈ feSpace M B ∧ ∀ z ∈ discreteCrackRegion M ψ tol, φ z = 0} := rfl
/-- Membership characterization for `feCrackSpace`. -/
@[simp, grind =] theorem mem_feCrackSpace_iff {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {tol : ℝ}
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} :
    φ ∈ feCrackSpace M B ψ tol ↔
      φ ∈ feSpace M B ∧ ∀ z ∈ discreteCrackRegion M ψ tol, φ z = 0 := Iff.rfl
/-- Inclusion `\mathcal{S}^n_{cr,h} \le \mathcal{S}_h`, antitonicity in `\Xi_{CR}`, and
monotonicity in `\psi_h`. -/
theorem feCrackSpace_mono {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin 2) → ℝ} {tol₁ tol₂ : ℝ}
    (hψ : ∀ z, ψ₁ z ≤ ψ₂ z) (htol : tol₁ ≤ tol₂) :
    feCrackSpace M B ψ₁ tol₁ ≤ feSpace M B ∧
    feCrackSpace M B ψ₁ tol₂ ≤ feCrackSpace M B ψ₁ tol₁ ∧
    feCrackSpace M B ψ₁ tol₁ ≤ feCrackSpace M B ψ₂ tol₁ :=
  ⟨fun _ h ↦ h.1, fun _ ⟨hφ, hz⟩ ↦ ⟨hφ, fun z hzm ↦ hz z <|
    let ⟨e, he, hze⟩ := mem_discreteCrackRegion_iff.mp hzm
    mem_discreteCrackRegion_iff.mpr ⟨e, mem_crackedFaces_iff.mpr
      fun w hw ↦ (mem_crackedFaces_iff.mp he w hw).trans htol, hze⟩⟩,
    fun _ ⟨hφ, hz⟩ ↦ ⟨hφ, fun z hzm ↦ hz z <|
      let ⟨e, he, hze⟩ := mem_discreteCrackRegion_iff.mp hzm
      mem_discreteCrackRegion_iff.mpr ⟨e, mem_crackedFaces_iff.mpr
        fun w hw ↦ (hψ w).trans (mem_crackedFaces_iff.mp he w hw), hze⟩⟩⟩
end BasisProperties
end P1Spaces

/-! ### 4. Bilinear $Q_1$ Space Bridge and Unit-Square Mesh Instantiation -/

section BilinearQ1Bridge

/-- Global continuous tensor-product $Q_1$ nodal basis function on `[x_0, x_0 + (m + 1) h]^2`. -/
def q1BasisFun (m : ℕ) (x₀ h : ℝ) (p : Fin m × Fin m) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Matrix.hatFun1D x₀ h p.1 (z 0) * Matrix.hatFun1D x₀ h p.2 (z 1)
/-- Definitional formula for `q1BasisFun`. -/
theorem q1BasisFun_def (m : ℕ) (x₀ h : ℝ) (p : Fin m × Fin m) (z : EuclideanSpace ℝ (Fin 2)) :
    q1BasisFun m x₀ h p z = Matrix.hatFun1D x₀ h p.1 (z 0) * Matrix.hatFun1D x₀ h p.2 (z 1) := rfl
/-- Every `q1BasisFun m x₀ h p` is continuous and agrees with `Matrix.q1CellVal` on each cell. -/
theorem q1BasisFun_continuous_and_cellVal {m : ℕ} {x₀ h : ℝ} (hh : 0 < h)
    (k l : Fin (m + 1)) (p : Fin m × Fin m) :
    Continuous (q1BasisFun m x₀ h p) ∧
    ∀ {z : EuclideanSpace ℝ (Fin 2)},
      z 0 ∈ Icc (Matrix.gridNode1D x₀ h k.1) (Matrix.gridNode1D x₀ h (k.1 + 1)) →
      z 1 ∈ Icc (Matrix.gridNode1D x₀ h l.1) (Matrix.gridNode1D x₀ h (l.1 + 1)) →
      q1BasisFun m x₀ h p z = Matrix.q1CellVal k l p x₀ h (z 0) (z 1) := by
  refine ⟨((Matrix.continuous_hatFun1D x₀ h p.1).comp (PiLp.continuous_apply 2 _ 0)).mul
    ((Matrix.continuous_hatFun1D x₀ h p.2).comp (PiLp.continuous_apply 2 _ 1)),
    fun hz0 hz1 ↦ ?_⟩
  rw [q1BasisFun_def, Matrix.hatFun1D_eq_cellHat1D hh k p.1 hz0,
    Matrix.hatFun1D_eq_cellHat1D hh l p.2 hz1, Matrix.q1CellVal_def]
/-- Kronecker delta property of `q1BasisFun` at interior grid nodes. -/
theorem q1BasisFun_gridNode {m : ℕ} {x₀ h : ℝ} (hh : 0 < h) (p q : Fin m × Fin m) :
    q1BasisFun m x₀ h p (WithLp.toLp 2
        ![Matrix.gridNode1D x₀ h (q.1.1 + 1), Matrix.gridNode1D x₀ h (q.2.1 + 1)]) =
      if p = q then 1 else 0 := by
  rw [q1BasisFun_def]
  have h0 : (WithLp.toLp 2 ![Matrix.gridNode1D x₀ h (q.1.1 + 1),
      Matrix.gridNode1D x₀ h (q.2.1 + 1)] : EuclideanSpace ℝ (Fin 2)) 0 =
      Matrix.gridNode1D x₀ h (q.1.1 + 1) := rfl
  have h1 : (WithLp.toLp 2 ![Matrix.gridNode1D x₀ h (q.1.1 + 1),
      Matrix.gridNode1D x₀ h (q.2.1 + 1)] : EuclideanSpace ℝ (Fin 2)) 1 =
      Matrix.gridNode1D x₀ h (q.2.1 + 1) := rfl
  rw [h0, h1, Matrix.hatFun1D_gridNode hh p.1 q.1, Matrix.hatFun1D_gridNode hh p.2 q.2]
  by_cases hpq : p = q
  · subst hpq; simp
  · by_cases h1e : p.1 = q.1
    · have h2e : p.2 ≠ q.2 := fun h2 ↦ hpq (Prod.ext h1e h2); simp [hpq, h1e, h2e]
    · simp [hpq, h1e]
/-- Homogeneous Dirichlet bilinear $Q_1$ finite element space on `[x_0, x_0 + (m + 1) h]^2`. -/
def q1DirichletSpan (m : ℕ) (x₀ h : ℝ) : Submodule ℝ (EuclideanSpace ℝ (Fin 2) → ℝ) :=
  Submodule.span ℝ (Set.range (q1BasisFun m x₀ h))
/-- Definitional formula for `q1DirichletSpan`. -/
theorem q1DirichletSpan_def (m : ℕ) (x₀ h : ℝ) :
    q1DirichletSpan m x₀ h = Submodule.span ℝ (Set.range (q1BasisFun m x₀ h)) := rfl
/-- Membership characterization for `q1DirichletSpan`. -/
@[simp, grind =] theorem mem_q1DirichletSpan_iff {m : ℕ} {x₀ h : ℝ}
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} : φ ∈ q1DirichletSpan m x₀ h ↔
      ∃ c : Fin m × Fin m → ℝ, φ = ∑ p : Fin m × Fin m, c p • q1BasisFun m x₀ h p := by
  rw [q1DirichletSpan_def, Submodule.mem_span_range_iff_exists_fun]
  exact exists_congr fun _ ↦ eq_comm
/-- Every function in `q1DirichletSpan m x₀ h` (`0 < h`) is continuous on
`Matrix.q1ClosedSquare m x₀ h`, vanishes on its boundary, and has dimension `m^2`. -/
theorem q1DirichletSpan_props {m : ℕ} {x₀ h : ℝ} (hh : 0 < h) :
    (∀ φ ∈ q1DirichletSpan m x₀ h, ContinuousOn φ (Matrix.q1ClosedSquare m x₀ h)) ∧
    (∀ φ ∈ q1DirichletSpan m x₀ h, ∀ z ∈ Matrix.q1ClosedSquare m x₀ h,
      z ∉ Matrix.q1OpenSquare m x₀ h → φ z = 0) ∧
    Module.finrank ℝ (q1DirichletSpan m x₀ h) = m * m := by
  refine ⟨fun φ hφ ↦ ?_, fun φ hφ z hcl hnop ↦ ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := mem_q1DirichletSpan_iff.mp hφ
    rw [show (∑ p : Fin m × Fin m, c p • q1BasisFun m x₀ h p) =
        fun x ↦ ∑ p : Fin m × Fin m, c p * q1BasisFun m x₀ h p x from
      funext fun _ ↦ by simp [Finset.sum_apply]]
    exact (cont_sum Finset.univ fun p _ ↦ continuous_const.mul
      (q1BasisFun_continuous_and_cellVal hh 0 0 p).1).continuousOn
  · obtain ⟨c, rfl⟩ := mem_q1DirichletSpan_iff.mp hφ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hz_edge : z 0 = x₀ ∨ z 0 = Matrix.gridNode1D x₀ h (m + 1) ∨
        z 1 = x₀ ∨ z 1 = Matrix.gridNode1D x₀ h (m + 1) := by
      rw [Matrix.mem_q1ClosedSquare_iff] at hcl; rw [Matrix.mem_q1OpenSquare_iff] at hnop
      by_contra hnone; push Not at hnone
      exact hnop ⟨⟨lt_of_le_of_ne hcl.1.1 (Ne.symm hnone.1), lt_of_le_of_ne hcl.1.2 hnone.2.1⟩,
        ⟨lt_of_le_of_ne hcl.2.1 (Ne.symm hnone.2.2.1), lt_of_le_of_ne hcl.2.2 hnone.2.2.2⟩⟩
    have hhat0 : ∀ i : Fin m, Matrix.hatFun1D x₀ h i x₀ = 0 := fun i ↦ by
      rw [Matrix.hatFun1D_eq_cellHat1D hh 0 i (by
        simp only [Fin.val_zero, Matrix.gridNode1D_zero, Matrix.gridNode1D_succ, zero_add]
        exact ⟨le_rfl, by linarith⟩), Matrix.cellHat1D_left_zero]
    have hhat1 : ∀ i : Fin m, Matrix.hatFun1D x₀ h i (Matrix.gridNode1D x₀ h (m + 1)) = 0 :=
      fun i ↦ by
        rw [Matrix.hatFun1D_eq_cellHat1D hh (Fin.last m) i
          ⟨Matrix.gridNode1D_mono x₀ hh.le (Nat.le_succ m), le_rfl⟩, Matrix.cellHat1D_right_last]
    rcases hz_edge with h | h | h | h <;> simp [q1BasisFun_def, h, hhat0, hhat1]
  · have hli : LinearIndependent ℝ (q1BasisFun m x₀ h) := by
      rw [Fintype.linearIndependent_iff]; intro c hc q
      simpa [Finset.sum_apply, q1BasisFun_gridNode hh] using congrFun hc (WithLp.toLp 2
        ![Matrix.gridNode1D x₀ h (q.1.1 + 1), Matrix.gridNode1D x₀ h (q.2.1 + 1)])
    rw [q1DirichletSpan_def, finrank_span_eq_card hli, Fintype.card_prod, Fintype.card_fin]
end BilinearQ1Bridge
section UnitSquareWitness
/-- The closure of `(0, 1)^2` coincides with `Matrix.q1ClosedSquare 1 0 (1 / 2) = [0, 1]^2`. -/
@[simp] theorem closure_unitSquareOpen_eq_q1ClosedSquare :
    closure (unitSquareOpen : Set (EuclideanSpace ℝ (Fin 2))) =
      Matrix.q1ClosedSquare 1 0 (1 / 2) := by
  let vec2HomeoProd : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ :=
    { toFun := fun z ↦ (z 0, z 1), invFun := fun p ↦ WithLp.toLp 2 ![p.1, p.2]
      left_inv := fun z ↦ by ext i; fin_cases i <;> rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := (PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1)
      continuous_invFun := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
        (continuous_pi fun i ↦ by fin_cases i; exacts [continuous_fst, continuous_snd]) }
  have hpre : (unitSquareOpen : Set (EuclideanSpace ℝ (Fin 2))) =
      vec2HomeoProd ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
    ext z; change (0 < z 0 ∧ z 0 < 1 ∧ 0 < z 1 ∧ z 1 < 1) ↔ (z 0 ∈ Ioo 0 1 ∧ z 1 ∈ Ioo 0 1)
    simp only [mem_Ioo]; tauto
  rw [hpre, ← vec2HomeoProd.preimage_closure, closure_prod_eq, closure_Ioo (zero_ne_one' ℝ)]
  have hvp : ∀ z : EuclideanSpace ℝ (Fin 2), vec2HomeoProd z = (z 0, z 1) := fun _ ↦ rfl
  ext z; simp only [mem_preimage, hvp, mem_prod, mem_Icc, Matrix.mem_q1ClosedSquare_iff,
    Matrix.gridNode1D_def]; norm_num
private lemma mem_closure_unitSquareOpen_iff {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ closure (unitSquareOpen : Set (EuclideanSpace ℝ (Fin 2))) ↔
      0 ≤ z 0 ∧ z 0 ≤ 1 ∧ 0 ≤ z 1 ∧ z 1 ≤ 1 := by
  rw [closure_unitSquareOpen_eq_q1ClosedSquare, Matrix.mem_q1ClosedSquare_iff,
    Matrix.gridNode1D_def]; norm_num; tauto
/-- Four corner vertices `(0,0), (1,0), (1,1), (0,1)` of the unit square mesh. -/
def unitSquareVertices : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![0, 1]]
/-- Triangle-to-vertex incidence for the two diagonal triangles of `[0, 1]^2`. -/
def unitSquareCellVerts : Fin 2 → Fin 3 → Fin 4 := ![![0, 1, 2], ![0, 2, 3]]
/-- Five edge incidences (four boundary sides plus diagonal) of `[0, 1]^2`. -/
def unitSquareFaces : Fin 5 → Fin 2 → Fin 4 :=
  ![![0, 1], ![1, 2], ![2, 3], ![3, 0], ![0, 2]]
private lemma unitSquare_dist_eq (a b c d : ℝ) :
    dist (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![c, d]) =
      Real.sqrt ((a - c) ^ 2 + (b - d) ^ 2) := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
private lemma mem_unitSquareCell_zero_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ triangleHull (fun j ↦ unitSquareVertices (unitSquareCellVerts 0 j)) ↔
      0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1 := by
  rw [mem_triangleHull_iff]
  refine ⟨fun ⟨w, hw0, hw1, hwx⟩ ↦ ?_, fun ⟨h1, h10, h01⟩ ↦
    ⟨![1 - x 0, x 0 - x 1, x 1],
      fun j ↦ by fin_cases j <;> [exact sub_nonneg.mpr h01; exact sub_nonneg.mpr h10; exact h1],
      by simp [Fin.sum_univ_three], by
      ext i; fin_cases i <;> simp [Fin.sum_univ_three, unitSquareCellVerts, unitSquareVertices]⟩⟩
  have hx0 := congrArg (fun v ↦ v 0) hwx.symm; have hx1 := congrArg (fun v ↦ v 1) hwx.symm
  have hsum : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_three] using hw1
  simp [Fin.sum_univ_three, unitSquareCellVerts, unitSquareVertices] at hx0 hx1
  exact ⟨by linarith [hw0 2], by linarith [hw0 1], by linarith [hw0 0]⟩
private lemma mem_unitSquareCell_one_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ triangleHull (fun j ↦ unitSquareVertices (unitSquareCellVerts 1 j)) ↔
      0 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ 1 := by
  rw [mem_triangleHull_iff]
  refine ⟨fun ⟨w, hw0, hw1, hwx⟩ ↦ ?_, fun ⟨h0, h01, h11⟩ ↦
    ⟨![1 - x 1, x 0, x 1 - x 0],
      fun j ↦ by fin_cases j <;> [exact sub_nonneg.mpr h11; exact h0; exact sub_nonneg.mpr h01],
      by simp [Fin.sum_univ_three], by
      ext i; fin_cases i <;> simp [Fin.sum_univ_three, unitSquareCellVerts, unitSquareVertices]⟩⟩
  have hx0 := congrArg (fun v ↦ v 0) hwx.symm; have hx1 := congrArg (fun v ↦ v 1) hwx.symm
  have hsum : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_three] using hw1
  simp [Fin.sum_univ_three, unitSquareCellVerts, unitSquareVertices] at hx0 hx1
  exact ⟨by linarith [hw0 1], by linarith [hw0 2], by linarith [hw0 0]⟩
private lemma unitSquare_area_cells (k : Fin 2) :
    triangleArea (fun j ↦ unitSquareVertices (unitSquareCellVerts k j)) = 1 / 2 := by
  fin_cases k
  · rw [triangleArea_def, FiniteElement.PlanarTriangle.signedArea_def]
    norm_num [unitSquareVertices, unitSquareCellVerts]
  · rw [triangleArea_def, FiniteElement.PlanarTriangle.signedArea_def]
    norm_num [unitSquareVertices, unitSquareCellVerts]
private lemma unitSquare_diam_cells (k : Fin 2) :
    triangleDiam (fun j ↦ unitSquareVertices (unitSquareCellVerts k j)) = Real.sqrt 2 := by
  rw [triangleDiam_def]; apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg 2) fun x hx y hy ↦ ?_
    have hbd : ∀ z ∈ triangleHull (fun j ↦ unitSquareVertices (unitSquareCellVerts k j)),
        0 ≤ z 0 ∧ z 0 ≤ 1 ∧ 0 ≤ z 1 ∧ z 1 ≤ 1 := fun z hz ↦ by
      fin_cases k
      · obtain ⟨a, _, c⟩ := mem_unitSquareCell_zero_iff.mp hz
        exact ⟨by linarith, c, a, by linarith⟩
      · obtain ⟨a, _, c⟩ := mem_unitSquareCell_one_iff.mp hz
        exact ⟨a, by linarith, by linarith, c⟩
    have hx' := hbd x hx; have hy' := hbd y hy
    have hsq : dist x y ^ 2 ≤ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      nlinarith [hx'.1, hx'.2.1, hy'.1, hy'.2.1, hx'.2.2.1, hx'.2.2.2, hy'.2.2.1, hy'.2.2.2]
    nlinarith [dist_nonneg (x := x) (y := y), Real.sqrt_nonneg 2,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · have h0 : unitSquareVertices 0 ∈
        triangleHull (fun j ↦ unitSquareVertices (unitSquareCellVerts k j)) := by
      fin_cases k <;> exact subset_convexHull ℝ _ ⟨0, rfl⟩
    have h2 : unitSquareVertices 2 ∈
        triangleHull (fun j ↦ unitSquareVertices (unitSquareCellVerts k j)) := by
      fin_cases k <;> [exact subset_convexHull ℝ _ ⟨2, rfl⟩; exact subset_convexHull ℝ _ ⟨1, rfl⟩]
    have hd : dist (unitSquareVertices 0) (unitSquareVertices 2) = Real.sqrt 2 := by
      simp [unitSquareVertices, unitSquare_dist_eq]; norm_num
    exact hd ▸ Metric.dist_le_diam_of_mem (isCompact_triangleHull _).isBounded h0 h2
private lemma unitSquare_perim_cells (k : Fin 2) :
    trianglePerim (fun j ↦ unitSquareVertices (unitSquareCellVerts k j)) = 2 + Real.sqrt 2 := by
  fin_cases k
  · rw [trianglePerim_def]; simp [unitSquareCellVerts, unitSquareVertices, unitSquare_dist_eq]
    norm_num
  · rw [trianglePerim_def]; simp [unitSquareCellVerts, unitSquareVertices, unitSquare_dist_eq]
    norm_num; ring
/-- Concrete nondegenerate conforming two-triangle mesh splitting `[0, 1]^2` along `x_0 = x_1`,
with verified shape-regularity bound `2 + \sqrt{2}`. -/
def unitSquareMesh : PlanarSimplicialMesh (Fin 4) (Fin 2) (Fin 5) where
  domain := unitSquareOpen
  vertices := unitSquareVertices
  vertices_injective i j hij := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hij
    fin_cases i <;> fin_cases j <;> simp [unitSquareVertices] at h0 h1 <;> rfl
  cellVertices := unitSquareCellVerts
  cell_nondegenerate k := by
    rw [FiniteElement.PlanarTriangle.isNondegenerate_iff, ← triangleArea_def,
      unitSquare_area_cells k]; norm_num
  faces := unitSquareFaces
  face_distinct e := by fin_cases e <;> decide
  vertex_mem_cells i := by
    fin_cases i <;> [exact ⟨0, 0, rfl⟩; exact ⟨0, 1, rfl⟩; exact ⟨0, 2, rfl⟩; exact ⟨1, 2, rfl⟩]
  face_mem_cells e := by
    fin_cases e <;> [exact ⟨0, 0, 1, by decide, rfl, rfl⟩;
      exact ⟨0, 1, 2, by decide, rfl, rfl⟩; exact ⟨1, 1, 2, by decide, rfl, rfl⟩;
      exact ⟨1, 2, 0, by decide, rfl, rfl⟩; exact ⟨0, 0, 2, by decide, rfl, rfl⟩]
  dirichletNodes := Finset.univ
  dirichletNodes_subset_frontier i _ := by
    rw [frontier, mem_sdiff, mem_closure_unitSquareOpen_iff,
      unitSquareOpen.isOpen.interior_eq, SetLike.mem_coe, mem_unitSquareOpen_iff]
    fin_cases i <;> norm_num [unitSquareVertices]
  cover := by
    ext x; rw [mem_iUnion, mem_closure_unitSquareOpen_iff]
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨h0l, h0u, h1l, h1u⟩ ↦ ?_⟩
    · fin_cases k
      · obtain ⟨a, _, c⟩ := mem_unitSquareCell_zero_iff.mp hk
        exact ⟨by linarith, c, a, by linarith⟩
      · obtain ⟨a, _, c⟩ := mem_unitSquareCell_one_iff.mp hk
        exact ⟨a, by linarith, by linarith, c⟩
    · rcases le_total (x 1) (x 0) with hle | hle
      · exact ⟨0, mem_unitSquareCell_zero_iff.mpr ⟨h1l, hle, h0u⟩⟩
      · exact ⟨1, mem_unitSquareCell_one_iff.mpr ⟨h0l, hle, h1u⟩⟩
  conforming k₁ k₂ hne := by
    have hdiag : triangleHull (fun j ↦ unitSquareVertices (unitSquareCellVerts 0 j)) ∩
        triangleHull (fun j ↦ unitSquareVertices (unitSquareCellVerts 1 j)) =
        segment ℝ (unitSquareVertices (unitSquareCellVerts 0 0))
          (unitSquareVertices (unitSquareCellVerts 0 2)) := by
      ext x; rw [mem_inter_iff, mem_unitSquareCell_zero_iff, mem_unitSquareCell_one_iff,
        segment_eq_image]
      refine ⟨fun ⟨⟨_, _, h01⟩, ⟨h0, _, _⟩⟩ ↦ ⟨x 0, ⟨h0, h01⟩,
        by ext i; fin_cases i <;> simp [unitSquareCellVerts, unitSquareVertices]; linarith⟩,
        fun ⟨t, ⟨ht0, ht1⟩, htx⟩ ↦ ?_⟩
      have h0 : x 0 = t := by
        simpa [unitSquareCellVerts, unitSquareVertices] using congrArg (fun v ↦ v 0) htx.symm
      have h1 : x 1 = t := by
        simpa [unitSquareCellVerts, unitSquareVertices] using congrArg (fun v ↦ v 1) htx.symm
      rw [h0, h1]; exact ⟨⟨ht0, le_rfl, ht1⟩, ⟨ht0, le_rfl, ht1⟩⟩
    fin_cases k₁ <;> fin_cases k₂
    · exact absurd rfl hne
    · exact Or.inr (Or.inr ⟨0, 2, 0, 1, by decide, by decide, rfl, rfl, hdiag⟩)
    · exact Or.inr (Or.inr ⟨0, 1, 0, 2, by decide, by decide, rfl, rfl, inter_comm _ _ ▸ hdiag⟩)
    · exact absurd rfl hne
  shapeRegularityConst := 2 + Real.sqrt 2
  shapeRegularityConst_pos := by positivity
  shape_regular k := by
    rw [triangleInradiusDiam_def, unitSquare_diam_cells k, unitSquare_area_cells k,
      unitSquare_perim_cells k, abs_of_nonneg (by norm_num)]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hpos : 0 < 2 + Real.sqrt 2 := by positivity
    rw [show Real.sqrt 2 / (4 * ((1 : ℝ) / 2) / (2 + Real.sqrt 2)) = 1 + Real.sqrt 2 by
      field_simp [hpos.ne']; linarith [hsq]]; linarith
/-- Exact mesh size `meshSize unitSquareMesh = \sqrt{2}`, shape-regularity ratio
`1 + \sqrt{2}`, and explicit affine reference map formulas. -/
theorem unitSquareMesh_props (z : EuclideanSpace ℝ (Fin 2)) :
    unitSquareMesh.meshSize = Real.sqrt 2 ∧
    (∀ k : Fin 2, unitSquareMesh.cellDiam k / unitSquareMesh.cellInradiusDiam k =
      1 + Real.sqrt 2) ∧
    unitSquareMesh.refAffineEquiv 0 z = WithLp.toLp 2 ![z 0 + z 1, z 1] ∧
    unitSquareMesh.refAffineEquiv 1 z = WithLp.toLp 2 ![z 0, z 0 + z 1] := by
  refine ⟨le_antisymm ((PlanarSimplicialMesh.meshSize_le_iff _).mpr fun k ↦ by
      rw [PlanarSimplicialMesh.cellDiam_def, PlanarSimplicialMesh.cellCoords_def]
      exact (unitSquare_diam_cells k).le)
    (by have h := unitSquareMesh.cellDiam_le_meshSize 0
        rwa [PlanarSimplicialMesh.cellDiam_def, PlanarSimplicialMesh.cellCoords_def,
          show unitSquareMesh.vertices = unitSquareVertices from rfl,
          show unitSquareMesh.cellVertices = unitSquareCellVerts from rfl,
          unitSquare_diam_cells 0] at h), fun k ↦ ?_,
    by rw [PlanarSimplicialMesh.refAffineEquiv_apply]; ext i; fin_cases i <;>
        simp [unitSquareMesh, unitSquareCellVerts, unitSquareVertices],
    by rw [PlanarSimplicialMesh.refAffineEquiv_apply]; ext i; fin_cases i <;>
        simp [unitSquareMesh, unitSquareCellVerts, unitSquareVertices]⟩
  rw [PlanarSimplicialMesh.cellDiam_def, PlanarSimplicialMesh.cellInradiusDiam_def,
    PlanarSimplicialMesh.cellCoords_def, triangleInradiusDiam_def]
  change triangleDiam (fun j ↦ unitSquareVertices (unitSquareCellVerts k j)) /
    (4 * |triangleArea (fun j ↦ unitSquareVertices (unitSquareCellVerts k j))| /
      trianglePerim (fun j ↦ unitSquareVertices (unitSquareCellVerts k j))) = 1 + Real.sqrt 2
  rw [unitSquare_diam_cells k, unitSquare_area_cells k, unitSquare_perim_cells k,
    abs_of_nonneg (by norm_num)]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpos : 0 < 2 + Real.sqrt 2 := by positivity
  field_simp [hpos.ne']; linarith [hsq]
/-- Explicit closed-form piecewise-linear hat functions on `unitSquareMesh`. -/
def unitSquareHat (i : Fin 4) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  match i with
  | 0 => 1 - max (x 0) (x 1) | 1 => max 0 (x 0 - x 1)
  | 2 => min (x 0) (x 1) | 3 => max 0 (x 1 - x 0)
/-- Definitional formula for `unitSquareHat`. -/
theorem unitSquareHat_def (i : Fin 4) (x : EuclideanSpace ℝ (Fin 2)) :
    unitSquareHat i x = match i with
      | 0 => 1 - max (x 0) (x 1) | 1 => max 0 (x 0 - x 1)
      | 2 => min (x 0) (x 1) | 3 => max 0 (x 1 - x 0) := rfl
/-- Concrete `NodalP1Basis unitSquareMesh` realized by `unitSquareHat`. -/
def unitSquareBasis : NodalP1Basis unitSquareMesh where
  basis := unitSquareHat
  continuousOn i := by
    have c0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := PiLp.continuous_apply 2 _ 0
    have c1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := PiLp.continuous_apply 2 _ 1
    exact Continuous.continuousOn <| by
      fin_cases i <;> [exact continuous_const.sub (c0.max c1);
        exact continuous_const.max (c0.sub c1); exact c0.min c1;
        exact continuous_const.max (c1.sub c0)]
  piecewiseAffine i k := by
    let p0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap
    let p1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap
    let mkA (c : ℝ) (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
      { toFun := fun x ↦ c + L x, linear := L, map_vadd' := fun _ _ ↦ by simp [vadd_eq_add]; ring }
    fin_cases k
    · have hle : ∀ x ∈ unitSquareMesh.cellClosed 0, x 1 ≤ x 0 :=
        fun x hx ↦ (mem_unitSquareCell_zero_iff.mp hx).2.1
      fin_cases i
      · exact ⟨mkA 1 (-p0), fun x hx ↦ by
          simp [mkA, p0, unitSquareHat, max_eq_left (hle x hx)]; ring⟩
      · exact ⟨mkA 0 (p0 - p1), fun x hx ↦ by
          simp [mkA, p0, p1, unitSquareHat, max_eq_right (sub_nonneg.mpr (hle x hx))]⟩
      · exact ⟨p1.toAffineMap, fun x hx ↦ by simp [unitSquareHat, p1, min_eq_right (hle x hx)]⟩
      · exact ⟨0, fun x hx ↦ by simp [unitSquareHat, max_eq_left (sub_nonpos.mpr (hle x hx))]⟩
    · have hle : ∀ x ∈ unitSquareMesh.cellClosed 1, x 0 ≤ x 1 :=
        fun x hx ↦ (mem_unitSquareCell_one_iff.mp hx).2.1
      fin_cases i
      · exact ⟨mkA 1 (-p1), fun x hx ↦ by
          simp [mkA, p1, unitSquareHat, max_eq_right (hle x hx)]; ring⟩
      · exact ⟨0, fun x hx ↦ by simp [unitSquareHat, max_eq_left (sub_nonpos.mpr (hle x hx))]⟩
      · exact ⟨p0.toAffineMap, fun x hx ↦ by simp [unitSquareHat, p0, min_eq_left (hle x hx)]⟩
      · exact ⟨mkA 0 (p1 - p0), fun x hx ↦ by
          simp [mkA, p0, p1, unitSquareHat, max_eq_right (sub_nonneg.mpr (hle x hx))]⟩
  kronecker_self i := by
    fin_cases i <;> norm_num [unitSquareHat, unitSquareMesh, unitSquareVertices]
  kronecker_ne i j hij := by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | norm_num [unitSquareHat, unitSquareMesh, unitSquareVertices]
/-- Concrete nontrivial finite element space and crack-space witnesses on `unitSquareMesh`. -/
theorem unitSquare_fe_witnesses :
    Module.finrank ℝ (feSpace unitSquareMesh unitSquareBasis) = 4 ∧
    unitSquareBasis.basis 0 ∈ feSpace unitSquareMesh unitSquareBasis ∧
    unitSquareBasis.basis 0 ≠ 0 ∧
    (feInhomDirichletSet unitSquareMesh unitSquareBasis (fun z ↦ z 0)).Nonempty ∧
    unitSquareBasis.basis 0 ∈
      feCrackSpace unitSquareMesh unitSquareBasis
        (unitSquareBasis.basis 0 + unitSquareBasis.basis 1) (1 / 2) := by
  refine ⟨by rw [finrank_feSpace, Fintype.card_fin], Submodule.subset_span ⟨0, rfl⟩,
    fun h0 ↦ ?_, feInhomDirichletSet_nonempty _ _, ⟨Submodule.subset_span ⟨0, rfl⟩, fun z hz ↦ ?_⟩⟩
  · have hval := congrFun h0 (unitSquareMesh.vertices 0)
    rw [unitSquareBasis.kronecker_self] at hval; norm_num at hval
  · obtain ⟨e, he, hze⟩ := mem_discreteCrackRegion_iff.mp hz
    have he_eq : e = 2 := by
      have hm := (mem_crackedFaces_iff_vertices unitSquareBasis
        (Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩)
          (Submodule.subset_span ⟨1, rfl⟩))).mp he
      fin_cases e <;> first | rfl | (simp [unitSquareBasis, unitSquareHat, unitSquareMesh,
        unitSquareFaces, unitSquareVertices] at hm; norm_num at hm)
    subst he_eq; rw [PlanarSimplicialMesh.faceClosed_def, segment_eq_image] at hze
    obtain ⟨t, ht, rfl⟩ := hze
    have h01 : ((1 - t) • unitSquareMesh.vertices (unitSquareMesh.faces 2 0) +
        t • unitSquareMesh.vertices (unitSquareMesh.faces 2 1)) 1 = 1 := by
      simp [unitSquareMesh, unitSquareFaces, unitSquareVertices]
    have h00 : ((1 - t) • unitSquareMesh.vertices (unitSquareMesh.faces 2 0) +
        t • unitSquareMesh.vertices (unitSquareMesh.faces 2 1)) 0 ≤ 1 := by
      simp [unitSquareMesh, unitSquareFaces, unitSquareVertices]; linarith [ht.1]
    change unitSquareHat 0 _ = 0; rw [unitSquareHat, h01, max_eq_right h00, sub_self]
end UnitSquareWitness
end Papers.arxiv_2506_23249
end
