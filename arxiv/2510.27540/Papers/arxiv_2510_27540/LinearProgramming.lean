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

public import Papers.arxiv_2510_27540.Equivalence
public import Papers.arxiv_2510_27540.PiecewiseLinear
public import Papers.arxiv_2510_27540.PolyhedralGeometry
public import Papers.arxiv_2510_27540.ProximalSplitting
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose

import PaperLib.Optimization.Convex.PolyhedralErrorBound
import PaperLib.Optimization.GameTheory.VariationalInequality

/-!
# Linear Programming Hoffman Bounds and Data-Independent Linear Convergence

Formalization of Section 4.3 of *Linear Convergence and Error Bounds for
Optimization Without Strong Convexity* (`arXiv:2510.27540v1`):

- Polyhedral feasible region `lpFeasibleSet A b = {x : Ax ≤ b}`, tight faces `lpTightFace A b J`,
  normal cones `lpCone A J`, chambers `lpPiece A b J = lpTightFace A b J + lpCone A J`
  (`\eqref{eq.PJ}`), Moore--Penrose projections `lpSubProj A b J`, and compatible cover
  `lpIndexSet A b`.
- LP Douglas--Rachford operator `lpDrOp A b c γ α` (`\eqref{eq.FDR.LP}`) and piecewise affine
  residual `lpPieceAffineOp A b c γ α J` (`\eqref{eq.GJ.LP}`, `\eqref{eq:IminusFLP}`).
- Lemma 3: `relHoffmanConst_lpPieceAffineOp_le_hoffmanConst` and the
  Moore--Penrose bound `hoffmanConst_lpPieceAffineOp_le` (`≤ 1 / (2 * α)`).
- Theorem 6: data-independent local error bound `K ≤ 1 / (2 * α)`, tight
  constant bounds `√((1 - α) / α) ≤ K_tilde ≤ 1 / (2 * α)`, linear convergence rate
  `ρ ≤ 1 - 2 * α * (1 - α)` for `lpDrOp`, and ADMM specialization `thm_LP_admm` (`K = 1`,
  `ρ ≤ 1 / 2`) via `admmOp_simple_eq_smul_drOp`.

## Main declarations

- `lpRow`, `lpFeasibleSet`, `lpSubmatrix`, `lpSubRhs`, `lpTightFace`, `lpCone`, `lpPiece`,
  `lpSubProj`, `lpIndexSet`, `lpIndexCard`, `lpIndexEquiv`, `lpPieceFamily`, `lpSubProjFamily`.
- `moorePenroseInverse_comp_self_comp_adjoint`, `lpSubProj_eq_of_mem`,
  `projPoly_lpFeasibleSet_eq_lpSubProj`, `iUnion_lpPiece_eq_univ`,
  `isCompatiblePolyhedralCollection_of_lpPiece`, `isCompatiblePolyhedralCollection_lpSubProj`.
- `lpObj`, `proxOp_lpObj`, `lpDrOp`, `lpDrOp_eq`, `lpPieceAffineOp`,
  `sub_lpDrOp_eq_lpPieceAffineOp_of_mem`, `sub_lpDrOp_eq_piecewiseAffineOp`.
- `relHoffmanConst_lpPieceAffineOp_le_hoffmanConst`, `norm_moorePenrose_comp_le_one`,
  `hoffmanConst_lpPieceAffineOp_le`.
- `fixSet_lpDrOp_nonempty_of_exists_isMinOn`, `fixSet_lpDrOp_ne_univ_iff`, `thm_LP_drOp`,
  `thm_LP_admm`.

## Source correspondence

- `LC_EB_PLQ_arXiv.tex` (`arXiv:2510.27540v1`), Section 4.3: `\eqref{model.LP}`,
  `\eqref{eq.FDR.LP}`, `\eqref{eq.PJ}`,
  `\eqref{eq.GJ.LP}`, `\eqref{eq:IminusFLP}`, Lemma 3, and Theorem 6.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace Matrix NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2510_27540

/-! ### Polyhedral Feasible Region and Normal-Cone Chamber Decomposition -/

/-- The `i`-th row of `A : Matrix (Fin m) (Fin n) ℝ` viewed as a vector in `Euc n`. -/
noncomputable def lpRow {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : Euc n :=
  WithLp.toLp 2 (A i)

/-- Definitional unfolding for `lpRow`. -/
theorem lpRow_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    lpRow A i = WithLp.toLp 2 (A i) := (rfl)

/-- Coordinate evaluation of `lpRow`. -/
@[simp]
theorem lpRow_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (k : Fin n) :
    lpRow A i k = A i k := (rfl)

/-- Inner product with `lpRow A i` computes the `i`-th coordinate of `A *ᵥ x`. -/
@[simp]
theorem inner_lpRow {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (x : Euc n) :
    ⟪lpRow A i, x⟫_ℝ = (A *ᵥ x.ofLp) i := by
  simp only [lpRow, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm (x k) (A i k)

/-- Polyhedral feasible set $X := \{x \in \mathbb{R}^n : Ax \le b\}$ of `\eqref{model.LP}`. -/
def lpFeasibleSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) : Set (Euc n) :=
  {x : Euc n | ∀ i : Fin m, (A *ᵥ x.ofLp) i ≤ b i}

/-- Definitional unfolding for `lpFeasibleSet`. -/
theorem lpFeasibleSet_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    lpFeasibleSet A b = {x : Euc n | ∀ i : Fin m, (A *ᵥ x.ofLp) i ≤ b i} := (rfl)

/-- Membership characterization for `lpFeasibleSet`. -/
@[simp]
theorem mem_lpFeasibleSet_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : Euc n} :
    x ∈ lpFeasibleSet A b ↔ ∀ i : Fin m, (A *ᵥ x.ofLp) i ≤ b i := Iff.rfl

/-- Half-space inner-product presentation of `lpFeasibleSet`. -/
theorem lpFeasibleSet_eq_setOf_forall_inner {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) :
    lpFeasibleSet A b = {x : Euc n | ∀ i : Fin m, ⟪lpRow A i, x⟫_ℝ ≤ b i} := by ext x; simp

/-- The LP feasible set `lpFeasibleSet A b` is a convex polyhedron. -/
theorem isConvexPolyhedron_lpFeasibleSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) :
    TauCeti.IsConvexPolyhedron (lpFeasibleSet A b) := by
  rw [lpFeasibleSet_eq_setOf_forall_inner]
  exact TauCeti.isConvexPolyhedron_halfspaceInter (lpRow A) b

/-- The LP feasible set `lpFeasibleSet A b` is closed. -/
theorem isClosed_lpFeasibleSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    IsClosed (lpFeasibleSet A b) := (isConvexPolyhedron_lpFeasibleSet A b).isClosed

/-- The LP feasible set `lpFeasibleSet A b` is convex. -/
theorem convex_lpFeasibleSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Convex ℝ (lpFeasibleSet A b) := (isConvexPolyhedron_lpFeasibleSet A b).convex

/-- The row submatrix $A_J$ selecting rows indexed by $J \subseteq [m]$. -/
def lpSubmatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m)) :
    Matrix J (Fin n) ℝ := fun j k ↦ A j.1 k

/-- Definitional unfolding for `lpSubmatrix`. -/
theorem lpSubmatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m)) :
    lpSubmatrix A J = fun j k ↦ A j.1 k := (rfl)

/-- Entry evaluation for `lpSubmatrix`. -/
@[simp]
theorem lpSubmatrix_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m))
    (j : J) (k : Fin n) : lpSubmatrix A J j k = A j.1 k := (rfl)

/-- Coordinate evaluation of `(lpSubmatrix A J).toEuclideanLin x`. -/
@[simp]
theorem lpSubmatrix_toEuclideanLin_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (J : Finset (Fin m)) (x : Euc n) (j : J) :
    (lpSubmatrix A J).toEuclideanLin x j = (A *ᵥ x.ofLp) j.1 := by
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, lpSubmatrix_apply]

/-- Adjoint evaluation: `(lpSubmatrix A J)ᵀ.toEuclideanLin s = ∑ j : J, s j • lpRow A j.1`. -/
@[simp]
theorem lpSubmatrix_transpose_toEuclideanLin {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (J : Finset (Fin m)) (s : EuclideanSpace ℝ J) :
    (lpSubmatrix A J)ᵀ.toEuclideanLin s = ∑ j : J, s j • lpRow A j.1 := by
  ext k; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, lpRow, mul_comm]

/-- The subvector $b_J$ selecting entries indexed by $J \subseteq [m]$. -/
noncomputable def lpSubRhs {m : ℕ} (b : Fin m → ℝ) (J : Finset (Fin m)) : EuclideanSpace ℝ J :=
  WithLp.toLp 2 fun j : J ↦ b j.1

/-- Definitional unfolding for `lpSubRhs`. -/
theorem lpSubRhs_def {m : ℕ} (b : Fin m → ℝ) (J : Finset (Fin m)) :
    lpSubRhs b J = WithLp.toLp 2 fun j : J ↦ b j.1 := (rfl)

/-- Coordinate evaluation for `lpSubRhs`. -/
@[simp]
theorem lpSubRhs_apply {m : ℕ} (b : Fin m → ℝ) (J : Finset (Fin m)) (j : J) :
    lpSubRhs b J j = b j.1 := (rfl)

/-- Tight face $X_J := \{x \in X : A_J x = b_J\}$ for active constraint set $J$. -/
def lpTightFace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (J : Finset (Fin m)) : Set (Euc n) :=
  {x ∈ lpFeasibleSet A b | ∀ j ∈ J, (A *ᵥ x.ofLp) j = b j}

/-- Definitional unfolding for `lpTightFace`. -/
theorem lpTightFace_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (J : Finset (Fin m)) :
    lpTightFace A b J = {x ∈ lpFeasibleSet A b | ∀ j ∈ J, (A *ᵥ x.ofLp) j = b j} := (rfl)

/-- Membership characterization for `lpTightFace`. -/
@[simp]
theorem mem_lpTightFace_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {J : Finset (Fin m)} {x : Euc n} :
    x ∈ lpTightFace A b J ↔ x ∈ lpFeasibleSet A b ∧ ∀ j ∈ J, (A *ᵥ x.ofLp) j = b j := Iff.rfl

/-- Matrix-linear characterization of `lpTightFace`: `x ∈ X` and `A_J x = b_J`. -/
theorem mem_lpTightFace_iff_toEuclideanLin {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {J : Finset (Fin m)} {x : Euc n} :
    x ∈ lpTightFace A b J ↔
      x ∈ lpFeasibleSet A b ∧ (lpSubmatrix A J).toEuclideanLin x = lpSubRhs b J := by
  simp only [mem_lpTightFace_iff, PiLp.ext_iff, lpSubmatrix_toEuclideanLin_apply, lpSubRhs_apply,
    Subtype.forall]

/-- Every tight face `lpTightFace A b J` is contained in `lpFeasibleSet A b`. -/
theorem lpTightFace_subset_lpFeasibleSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (J : Finset (Fin m)) :
    lpTightFace A b J ⊆ lpFeasibleSet A b := fun _ hx ↦ hx.1

/-- For `J = ∅`, `lpTightFace A b ∅ = lpFeasibleSet A b`. -/
@[simp]
theorem lpTightFace_empty {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    lpTightFace A b ∅ = lpFeasibleSet A b := by ext x; simp

/-- Every tight face `lpTightFace A b J` is a convex polyhedron. -/
theorem isConvexPolyhedron_lpTightFace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (J : Finset (Fin m)) : TauCeti.IsConvexPolyhedron (lpTightFace A b J) := by
  have heq : lpTightFace A b J = {x ∈ lpFeasibleSet A b |
      (lpSubmatrix A J).toEuclideanLin.toContinuousLinearMap x = lpSubRhs b J} := by
    ext x; exact mem_lpTightFace_iff_toEuclideanLin
  rw [heq]
  exact TauCeti.isConvexPolyhedron_inter_affine (isConvexPolyhedron_lpFeasibleSet A b)
    (lpSubmatrix A J).toEuclideanLin.toContinuousLinearMap (lpSubRhs b J)

/-- Conical hull $A_J^\top \mathbb{R}_+^{|J|}$ of active constraint normals. -/
def lpCone {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m)) : Set (Euc n) :=
  {v : Euc n | ∃ s : EuclideanSpace ℝ J, (∀ j : J, 0 ≤ s j) ∧
    v = (lpSubmatrix A J)ᵀ.toEuclideanLin s}

/-- Definitional unfolding for `lpCone`. -/
theorem lpCone_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m)) :
    lpCone A J = {v : Euc n | ∃ s : EuclideanSpace ℝ J, (∀ j : J, 0 ≤ s j) ∧
      v = (lpSubmatrix A J)ᵀ.toEuclideanLin s} := (rfl)

/-- Membership characterization for `lpCone`. -/
@[simp]
theorem mem_lpCone_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {J : Finset (Fin m)}
    {v : Euc n} :
    v ∈ lpCone A J ↔ ∃ s : EuclideanSpace ℝ J, (∀ j : J, 0 ≤ s j) ∧
      v = (lpSubmatrix A J)ᵀ.toEuclideanLin s := Iff.rfl

/-- Sum characterization of `lpCone`: `v = ∑ j : J, s j • lpRow A j.1` with `0 ≤ s j`. -/
theorem mem_lpCone_iff_sum {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {J : Finset (Fin m)}
    {v : Euc n} :
    v ∈ lpCone A J ↔ ∃ s : J → ℝ, (∀ j, 0 ≤ s j) ∧ v = ∑ j : J, s j • lpRow A j.1 := by
  simp only [mem_lpCone_iff, lpSubmatrix_transpose_toEuclideanLin]
  exact ⟨fun ⟨s, hs, hv⟩ ↦ ⟨fun j ↦ s j, hs, hv⟩, fun ⟨s, hs, hv⟩ ↦ ⟨WithLp.toLp 2 s, hs, hv⟩⟩

/-- Zero always lies in `lpCone A J`. -/
theorem zero_mem_lpCone {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m)) :
    (0 : Euc n) ∈ lpCone A J := ⟨0, fun _ ↦ le_rfl, by simp⟩

/-- For `J = ∅`, `lpCone A ∅ = {0}`. -/
@[simp]
theorem lpCone_empty {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    lpCone A ∅ = {(0 : Euc n)} := by
  ext v; simp only [mem_lpCone_iff, lpSubmatrix_transpose_toEuclideanLin, Finset.univ_eq_attach,
    Finset.attach_empty, Finset.sum_empty, mem_singleton_iff]
  exact ⟨fun ⟨_, _, hv⟩ ↦ hv, fun hv ↦ ⟨0, fun j ↦ False.elim (Finset.notMem_empty j.1 j.2), hv⟩⟩

/-- Every active normal cone `lpCone A J` is a convex polyhedron. -/
theorem isConvexPolyhedron_lpCone {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (J : Finset (Fin m)) : TauCeti.IsConvexPolyhedron (lpCone A J) := by
  let orth : Set (EuclideanSpace ℝ J) := {s : EuclideanSpace ℝ J | ∀ j : J, 0 ≤ s j}
  have horth : TauCeti.IsConvexPolyhedron orth := by
    have heq : orth = {s : EuclideanSpace ℝ J |
        ∀ j : J, ⟪-EuclideanSpace.single j (1 : ℝ), s⟫_ℝ ≤ 0} := by
      ext s; simp [orth, inner_neg_left, EuclideanSpace.inner_single_left]
    rw [heq]; exact TauCeti.isConvexPolyhedron_halfspaceInter _ (fun _ ↦ 0)
  let T := (lpSubmatrix A J)ᵀ.toEuclideanLin.toContinuousLinearMap.toContinuousAffineMap
  have him : lpCone A J = T '' orth := by
    ext v; simp only [mem_lpCone_iff, Set.mem_image, orth, Set.mem_ofPred_eq, T,
      ContinuousLinearMap.coe_toContinuousAffineMap]
    exact ⟨fun ⟨s, hs, hv⟩ ↦ ⟨s, hs, hv.symm⟩, fun ⟨s, hs, hv⟩ ↦ ⟨s, hs, hv.symm⟩⟩
  rw [him]; exact isConvexPolyhedron_image_affineMap_of_finiteDimensional T horth

/-- Normal-cone chamber $P_J := X_J + A_J^\top \mathbb{R}_+^{|J|}$ (`\eqref{eq.PJ}`). -/
def lpPiece {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (J : Finset (Fin m)) : Set (Euc n) := lpTightFace A b J + lpCone A J

/-- Definitional unfolding for `lpPiece`. -/
theorem lpPiece_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (J : Finset (Fin m)) : lpPiece A b J = lpTightFace A b J + lpCone A J := (rfl)

/-- Membership characterization for `lpPiece`. -/
theorem mem_lpPiece_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {J : Finset (Fin m)} {u : Euc n} :
    u ∈ lpPiece A b J ↔ ∃ x' ∈ lpTightFace A b J, ∃ v ∈ lpCone A J, x' + v = u := Set.mem_add

/-- Every tight face `lpTightFace A b J` is contained in `lpPiece A b J`. -/
theorem lpTightFace_subset_lpPiece {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (J : Finset (Fin m)) : lpTightFace A b J ⊆ lpPiece A b J :=
  fun x hx ↦ mem_lpPiece_iff.mpr ⟨x, hx, 0, zero_mem_lpCone A J, add_zero x⟩

/-- Nonemptiness of `lpTightFace A b J` implies nonemptiness of `lpPiece A b J`. -/
theorem lpPiece_nonempty_of_lpTightFace_nonempty {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {J : Finset (Fin m)} (hne : (lpTightFace A b J).Nonempty) :
    (lpPiece A b J).Nonempty := hne.mono (lpTightFace_subset_lpPiece A b J)

/-- Every chamber `lpPiece A b J` is a convex polyhedron. -/
theorem isConvexPolyhedron_lpPiece {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (J : Finset (Fin m)) : TauCeti.IsConvexPolyhedron (lpPiece A b J) :=
  isConvexPolyhedron_add (isConvexPolyhedron_lpTightFace A b J) (isConvexPolyhedron_lpCone A J)

/-- For `J = ∅`, `lpPiece A b ∅ = lpFeasibleSet A b`. -/
@[simp]
theorem lpPiece_empty {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    lpPiece A b ∅ = lpFeasibleSet A b := by
  rw [lpPiece_def, lpTightFace_empty, lpCone_empty]; ext x; simp

/-- Affine projection $\Pi_J(u) := (I - A_J^\dagger A_J)u + A_J^\dagger b_J$ onto
$\{x \in \mathbb{R}^n : A_J x = b_J\}$. -/
noncomputable def lpSubProj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (J : Finset (Fin m)) : Euc n →ᴬ[ℝ] Euc n :=
  let A_J := (lpSubmatrix A J).toEuclideanLin
  (ContinuousLinearMap.id ℝ (Euc n) -
    (A_J.moorePenroseInverse ∘ₗ A_J).toContinuousLinearMap).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (Euc n) (A_J.moorePenroseInverse (lpSubRhs b J))

/-- Definitional unfolding for `lpSubProj`. -/
theorem lpSubProj_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (J : Finset (Fin m)) :
    lpSubProj A b J =
      let A_J := (lpSubmatrix A J).toEuclideanLin
      (ContinuousLinearMap.id ℝ (Euc n) -
        (A_J.moorePenroseInverse ∘ₗ A_J).toContinuousLinearMap).toContinuousAffineMap +
        ContinuousAffineMap.const ℝ (Euc n) (A_J.moorePenroseInverse (lpSubRhs b J)) := (rfl)

/-- Explicit evaluation of `lpSubProj`. -/
@[simp]
theorem lpSubProj_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (J : Finset (Fin m)) (u : Euc n) :
    lpSubProj A b J u =
      u - (lpSubmatrix A J).toEuclideanLin.moorePenroseInverse
          ((lpSubmatrix A J).toEuclideanLin u) +
        (lpSubmatrix A J).toEuclideanLin.moorePenroseInverse (lpSubRhs b J) := by
  simp [lpSubProj]

/-- Moore--Penrose identity `(L⁺ ∘ₗ L) ∘ₗ L† = L†` for finite-dimensional real inner product
spaces. -/
theorem moorePenroseInverse_comp_self_comp_adjoint {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (L : E →ₗ[ℝ] F) :
    (L.moorePenroseInverse ∘ₗ L) ∘ₗ LinearMap.adjoint L = LinearMap.adjoint L := by
  have h := L.isMoorePenroseInverse_moorePenroseInverse
  refine LinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
  calc ⟪((L.moorePenroseInverse ∘ₗ L) ∘ₗ LinearMap.adjoint L) x, y⟫_ℝ
      = ⟪LinearMap.adjoint L x, (L.moorePenroseInverse ∘ₗ L) y⟫_ℝ := h.isSymmetric_comp' _ y
    _ = ⟪x, L (L.moorePenroseInverse (L y))⟫_ℝ := LinearMap.adjoint_inner_left _ _ _
    _ = ⟪x, L y⟫_ℝ := by rw [h.apply_apply_apply y]
    _ = ⟪LinearMap.adjoint L x, y⟫_ℝ := (LinearMap.adjoint_inner_left _ _ _).symm

/-- Pointwise form of `moorePenroseInverse_comp_self_comp_adjoint`. -/
theorem moorePenroseInverse_comp_self_apply_adjoint {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (L : E →ₗ[ℝ] F) (y : F) :
    L.moorePenroseInverse (L (LinearMap.adjoint L y)) = LinearMap.adjoint L y :=
  LinearMap.congr_fun (moorePenroseInverse_comp_self_comp_adjoint L) y

private lemma lpSubmatrix_adjoint_eq_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (J : Finset (Fin m)) :
    LinearMap.adjoint (lpSubmatrix A J).toEuclideanLin = (lpSubmatrix A J)ᵀ.toEuclideanLin := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint]

private lemma moorePenroseInverse_apply_mem_lpCone {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (J : Finset (Fin m)) {v : Euc n} (hv : v ∈ lpCone A J) :
    (lpSubmatrix A J).toEuclideanLin.moorePenroseInverse
      ((lpSubmatrix A J).toEuclideanLin v) = v := by
  obtain ⟨s, _, rfl⟩ := mem_lpCone_iff.mp hv
  rw [← lpSubmatrix_adjoint_eq_transpose]
  exact moorePenroseInverse_comp_self_apply_adjoint (lpSubmatrix A J).toEuclideanLin s

/-- On `lpPiece A b J`, `lpSubProj A b J (x' + v) = x'` for `x' ∈ lpTightFace A b J` and
`v ∈ lpCone A J`. -/
theorem lpSubProj_eq_of_mem {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (J : Finset (Fin m)) {x' v : Euc n} (hx' : x' ∈ lpTightFace A b J)
    (hv : v ∈ lpCone A J) : lpSubProj A b J (x' + v) = x' := by
  have hx_eq : (lpSubmatrix A J).toEuclideanLin x' = lpSubRhs b J :=
    (mem_lpTightFace_iff_toEuclideanLin.mp hx').2
  have hv_eq := moorePenroseInverse_apply_mem_lpCone A J hv
  rw [lpSubProj_apply, map_add, map_add, hx_eq, hv_eq]; abel

/-- For `x' ∈ lpTightFace A b J` and `v ∈ lpCone A J`, the orthogonal projection onto
`lpFeasibleSet A b` sends `x' + v` to `x'`. -/
theorem projPoly_lpFeasibleSet_eq_of_mem {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} (hX_ne : (lpFeasibleSet A b).Nonempty) (J : Finset (Fin m))
    {x' v : Euc n} (hx' : x' ∈ lpTightFace A b J) (hv : v ∈ lpCone A J) :
    projPoly (lpFeasibleSet A b) hX_ne (isClosed_lpFeasibleSet A b)
      (convex_lpFeasibleSet A b) (x' + v) = x' := by
  symm; rw [projPoly_def, GameTheory.eq_hilbertProjection_iff]
  refine ⟨hx'.1, fun y hy ↦ ?_⟩
  obtain ⟨s, hs, rfl⟩ := mem_lpCone_iff_sum.mp hv
  rw [show x' + (∑ j : J, s j • lpRow A j.1) - x' = ∑ j : J, s j • lpRow A j.1 by abel,
    sum_inner]
  refine Finset.sum_nonpos fun j _ ↦ ?_
  rw [real_inner_smul_left, inner_sub_right, inner_lpRow, inner_lpRow,
    (mem_lpTightFace_iff.mp hx').2 j.1 j.2]
  exact mul_nonpos_of_nonneg_of_nonpos (hs j) (sub_nonpos.mpr ((mem_lpFeasibleSet_iff.mp hy) j.1))

/-- For every `J : Finset (Fin m)` and `u ∈ lpPiece A b J`, the orthogonal projection onto
`lpFeasibleSet A b` coincides with `lpSubProj A b J`. -/
theorem projPoly_lpFeasibleSet_eq_lpSubProj {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} (hX_ne : (lpFeasibleSet A b).Nonempty) (J : Finset (Fin m))
    {u : Euc n} (hu : u ∈ lpPiece A b J) :
    projPoly (lpFeasibleSet A b) hX_ne (isClosed_lpFeasibleSet A b)
      (convex_lpFeasibleSet A b) u = lpSubProj A b J u := by
  obtain ⟨x', hx', v, hv, rfl⟩ := mem_lpPiece_iff.mp hu
  rw [projPoly_lpFeasibleSet_eq_of_mem hX_ne J hx' hv, lpSubProj_eq_of_mem A b J hx' hv]

/-- Index collection $\mathcal{J} := \{J \subseteq [m] : \mathrm{rank}(A_J^\top) = |J|,\;
X_J \ne \emptyset\}$. -/
def lpIndexSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Set (Finset (Fin m)) :=
  {J : Finset (Fin m) |
    LinearIndependent ℝ (fun j : J ↦ lpRow A j.1) ∧ (lpTightFace A b J).Nonempty}

/-- Definitional unfolding for `lpIndexSet`. -/
theorem lpIndexSet_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    lpIndexSet A b = {J : Finset (Fin m) |
      LinearIndependent ℝ (fun j : J ↦ lpRow A j.1) ∧ (lpTightFace A b J).Nonempty} := (rfl)

/-- Membership characterization for `lpIndexSet`. -/
@[simp]
theorem mem_lpIndexSet_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {J : Finset (Fin m)} :
    J ∈ lpIndexSet A b ↔
      LinearIndependent ℝ (fun j : J ↦ lpRow A j.1) ∧ (lpTightFace A b J).Nonempty := Iff.rfl

/-- When `lpFeasibleSet A b` is nonempty, `∅ ∈ lpIndexSet A b`. -/
theorem empty_mem_lpIndexSet {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (hX_ne : (lpFeasibleSet A b).Nonempty) : ∅ ∈ lpIndexSet A b :=
  ⟨linearIndependent_empty_type, by simpa using hX_ne⟩

/-- Normal-cone chamber decomposition: $\bigcup_{J \in \mathcal{J}} P_J = \mathbb{R}^n$. -/
theorem iUnion_lpPiece_eq_univ {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (hX_ne : (lpFeasibleSet A b).Nonempty) :
    (⋃ J ∈ lpIndexSet A b, lpPiece A b J) = Set.univ := by
  classical
  refine Set.eq_univ_of_forall fun u ↦ ?_
  let X := lpFeasibleSet A b
  let x' := projPoly X hX_ne (isClosed_lpFeasibleSet A b) (convex_lpFeasibleSet A b) u
  have hx' : x' ∈ X := GameTheory.hilbertProjection_mem X hX_ne
    (isClosed_lpFeasibleSet A b).isComplete (convex_lpFeasibleSet A b) u
  have hnorm : ∀ y : Euc n, (∀ i : Fin m, ⟪lpRow A i, y⟫_ℝ ≤ b i) → ⟪u - x', y - x'⟫_ℝ ≤ 0 :=
    fun y hy ↦ GameTheory.inner_hilbertProjection_le_zero hX_ne
      (isClosed_lpFeasibleSet A b).isComplete (convex_lpFeasibleSet A b) u
      (by simpa [X, lpFeasibleSet_eq_setOf_forall_inner] using hy)
  have hx'_inner : ∀ i : Fin m, ⟪lpRow A i, x'⟫_ℝ ≤ b i := by
    simpa [X, lpFeasibleSet_eq_setOf_forall_inner] using hx'
  obtain ⟨c₀, hc₀_nonneg, hc₀_inact, hc₀_sum⟩ :=
    TauCeti.mem_active_cone_of_forall_inner_le_zero (lpRow A) b hx'_inner hnorm
  obtain ⟨J, μ, hJ_li, hμ_nonneg, _, hμ_supp, hμ_sum⟩ :=
    TauCeti.exists_linearIndependent_nonneg_sum_eq hc₀_nonneg hc₀_sum
  let J' : Finset (Fin m) := J.filter fun j ↦ μ j ≠ 0
  let ι : J' → J := fun j ↦ ⟨j.1, (Finset.mem_filter.mp j.2).1⟩
  have hι_inj : Function.Injective ι := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simpa [ι] using h
  have hJ'_li : LinearIndependent ℝ (fun j : J' ↦ lpRow A j.1) := hJ_li.comp ι hι_inj
  have hx'_face : x' ∈ lpTightFace A b J' := by
    refine mem_lpTightFace_iff.mpr ⟨hx', fun j hj ↦ ?_⟩
    have hjc : c₀ j ≠ 0 := fun hc ↦ (Finset.mem_filter.mp hj).2 (hμ_supp j hc)
    rw [← inner_lpRow A j x']
    exact le_antisymm (hx'_inner j) (le_of_not_gt fun hlt ↦ hjc (hc₀_inact j hlt))
  have hv_cone : u - x' ∈ lpCone A J' := by
    refine mem_lpCone_iff_sum.mpr ⟨fun j : J' ↦ μ j.1, fun j ↦ hμ_nonneg j.1, ?_⟩
    have hfilt : ∑ j ∈ J, μ j • lpRow A j = ∑ j ∈ J', μ j • lpRow A j :=
      (Finset.sum_subset (Finset.filter_subset _ J) fun j hj hjn ↦ by
        simp [show μ j = 0 by by_contra h; exact hjn (Finset.mem_filter.mpr ⟨hj, h⟩)]).symm
    rw [hμ_sum, hfilt]
    exact (Finset.sum_coe_sort J' (fun j ↦ μ j • lpRow A j)).symm
  exact Set.mem_iUnion₂.mpr ⟨J', ⟨hJ'_li, ⟨x', hx'_face⟩⟩,
    mem_lpPiece_iff.mpr ⟨x', hx'_face, u - x', hv_cone, add_sub_cancel x' u⟩⟩

/-- Cardinality of the normal-cone chamber index set `lpIndexSet A b`. -/
noncomputable def lpIndexCard {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) : ℕ := by
  classical
  exact Fintype.card {J : Finset (Fin m) // J ∈ lpIndexSet A b}

/-- Canonical enumeration of `{J : Finset (Fin m) // J ∈ lpIndexSet A b}` by `Fin`. -/
noncomputable def lpIndexEquiv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Fin (lpIndexCard A b) ≃ {J : Finset (Fin m) // J ∈ lpIndexSet A b} := by
  classical
  exact (Fintype.equivFin {J : Finset (Fin m) // J ∈ lpIndexSet A b}).symm

/-- Indexed chamber family `i ↦ lpPiece A b (lpIndexEquiv A b i).1`. -/
noncomputable def lpPieceFamily {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Fin (lpIndexCard A b) → Set (Euc n) := fun i ↦ lpPiece A b (lpIndexEquiv A b i).1

/-- Evaluation lemma for `lpPieceFamily`. -/
@[simp]
theorem lpPieceFamily_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (i : Fin (lpIndexCard A b)) :
    lpPieceFamily A b i = lpPiece A b (lpIndexEquiv A b i).1 := (rfl)

/-- Indexed affine projection family `i ↦ lpSubProj A b (lpIndexEquiv A b i).1`. -/
noncomputable def lpSubProjFamily {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Fin (lpIndexCard A b) → (Euc n →ᴬ[ℝ] Euc n) := fun i ↦ lpSubProj A b (lpIndexEquiv A b i).1

/-- Evaluation lemma for `lpSubProjFamily`. -/
@[simp]
theorem lpSubProjFamily_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (i : Fin (lpIndexCard A b)) :
    lpSubProjFamily A b i = lpSubProj A b (lpIndexEquiv A b i).1 := (rfl)

/-- Reusable compatibility constructor: any operator `T` agreeing on every `lpPiece A b J`
(`J ∈ lpIndexSet A b`) with an affine map `F J` forms a compatible polyhedral collection on
`lpPieceFamily A b` whose `piecewiseAffineOp` equals `T`. -/
theorem isCompatiblePolyhedralCollection_of_lpPiece {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} (hX_ne : (lpFeasibleSet A b).Nonempty) (T : Euc n → Euc n)
    (F : Finset (Fin m) → (Euc n →ᴬ[ℝ] Euc n))
    (hTF : ∀ J ∈ lpIndexSet A b, ∀ x ∈ lpPiece A b J, T x = F J x) :
    IsCompatiblePolyhedralCollection (lpPieceFamily A b)
        (fun i ↦ F (lpIndexEquiv A b i).1) ∧
      T = piecewiseAffineOp (lpPieceFamily A b) (fun i ↦ F (lpIndexEquiv A b i).1) := by
  have hcover : (⋃ i : Fin (lpIndexCard A b), lpPieceFamily A b i) = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨J, hJ, hxJ⟩ := Set.mem_iUnion₂.mp ((iUnion_lpPiece_eq_univ hX_ne) ▸ Set.mem_univ x)
    exact Set.mem_iUnion.mpr ⟨(lpIndexEquiv A b).symm ⟨J, hJ⟩, by simpa [lpPieceFamily] using hxJ⟩
  have hcomp : IsCompatiblePolyhedralCollection (lpPieceFamily A b)
      (fun i ↦ F (lpIndexEquiv A b i).1) := by
    refine ⟨fun i ↦ ⟨lpPiece_nonempty_of_lpTightFace_nonempty
        (mem_lpIndexSet_iff.mp (lpIndexEquiv A b i).2).2,
      isConvexPolyhedron_lpPiece A b _⟩, hcover, fun i j x hxi hxj ↦ ?_⟩
    rw [← hTF _ (lpIndexEquiv A b i).2 x hxi, ← hTF _ (lpIndexEquiv A b j).2 x hxj]
  refine ⟨hcomp, funext fun x ↦ ?_⟩
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hcover ▸ Set.mem_univ x)
  rw [piecewiseAffineOp_apply_of_mem hcomp hxi]
  exact hTF _ (lpIndexEquiv A b i).2 x hxi

/-- The chamber decomposition `{(lpSubProj A b J, lpPiece A b J) : J ∈ lpIndexSet A b}` is a
compatible polyhedral collection whose `piecewiseAffineOp` equals `projPoly (lpFeasibleSet A b)`.
-/
theorem isCompatiblePolyhedralCollection_lpSubProj {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} (hX_ne : (lpFeasibleSet A b).Nonempty) :
    IsCompatiblePolyhedralCollection (lpPieceFamily A b) (lpSubProjFamily A b) ∧
      projPoly (lpFeasibleSet A b) hX_ne (isClosed_lpFeasibleSet A b)
          (convex_lpFeasibleSet A b) =
        piecewiseAffineOp (lpPieceFamily A b) (lpSubProjFamily A b) :=
  isCompatiblePolyhedralCollection_of_lpPiece hX_ne
    (projPoly (lpFeasibleSet A b) hX_ne (isClosed_lpFeasibleSet A b) (convex_lpFeasibleSet A b))
    (lpSubProj A b) fun J _ _ hu ↦ projPoly_lpFeasibleSet_eq_lpSubProj hX_ne J hu

/-! ### LP Douglas--Rachford Operator and Piecewise Affine Structure -/

/-- Extended-real linear objective $g(z) := \langle c, z \rangle$ of `\eqref{model.LP}`. -/
noncomputable def lpObj {n : ℕ} (c : Euc n) (z : Euc n) : EReal := ((⟪c, z⟫_ℝ : ℝ) : EReal)

/-- Definitional unfolding for `lpObj`. -/
theorem lpObj_def {n : ℕ} (c : Euc n) :
    lpObj c = fun z : Euc n ↦ ((⟪c, z⟫_ℝ : ℝ) : EReal) := (rfl)

/-- Evaluation lemma for `lpObj`. -/
@[simp]
theorem lpObj_apply {n : ℕ} (c z : Euc n) : lpObj c z = ((⟪c, z⟫_ℝ : ℝ) : EReal) := (rfl)

/-- Every linear objective `lpObj c` belongs to $\Gamma_0(\mathbb{R}^n)$. -/
theorem inGamma0_lpObj {n : ℕ} (c : Euc n) : VariationalAnalysis.InGamma0 (lpObj c) := by
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
    (continuous_coe_real_ereal.comp (continuous_const.inner continuous_id)).lowerSemicontinuous,
    ?_⟩
  rintro ⟨x₁, t₁⟩ h₁ ⟨x₂, t₂⟩ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, lpObj_apply, EReal.coe_le_coe_iff, Prod.smul_mk, Prod.mk_add_mk,
    smul_eq_mul] at h₁ h₂ ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; nlinarith

/-- Proximal operator of `lpObj c`: $\mathrm{prox}_{\gamma g}(x) = x - \gamma c$. -/
theorem proxOp_lpObj {n : ℕ} (c : Euc n) {γ : ℝ} (hγ : 0 < γ) (x : Euc n) :
    proxOp (lpObj c) γ x = x - γ • c := by
  symm
  rw [proxOp_eq_iff_mem_subdifferential (inGamma0_lpObj c) hγ, TauCeti.mem_subdifferential_iff]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun z ↦ ?_⟩
  simp only [innerₗ_apply_apply, lpObj_apply]
  rw [← EReal.coe_add, EReal.coe_le_coe_iff,
    show γ⁻¹ • (x - (x - γ • c)) = c by
      rw [sub_sub_cancel, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul],
    real_inner_comm (x - γ • c) c, real_inner_comm z c, ← inner_add_left, add_sub_cancel]

/-- Reflector of `lpObj c`: $\mathrm{ref}_{\gamma g}(x) = x - 2\gamma c$. -/
theorem reflectOp_lpObj {n : ℕ} (c : Euc n) {γ : ℝ} (hγ : 0 < γ) (x : Euc n) :
    reflectOp (lpObj c) γ x = x - (2 * γ) • c := by
  rw [reflectOp_apply, proxOp_lpObj c hγ]; module

/-- Douglas--Rachford fixed-point operator for the linear program `\eqref{model.LP}`. -/
noncomputable def lpDrOp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Euc n) (γ α : ℝ) (x : Euc n) : Euc n :=
  drOp (VariationalAnalysis.charIndicator (lpFeasibleSet A b)) (lpObj c) γ α x

/-- Definitional unfolding for `lpDrOp`. -/
theorem lpDrOp_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Euc n) (γ α : ℝ) :
    lpDrOp A b c γ α =
      drOp (VariationalAnalysis.charIndicator (lpFeasibleSet A b)) (lpObj c) γ α := (rfl)

/-- Evaluation lemma for `lpDrOp`. -/
@[simp]
theorem lpDrOp_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Euc n) (γ α : ℝ) (x : Euc n) :
    lpDrOp A b c γ α x =
      drOp (VariationalAnalysis.charIndicator (lpFeasibleSet A b)) (lpObj c) γ α x := (rfl)

/-- For nonempty `lpFeasibleSet A b`, `0 < γ`, and `α ∈ (0, 1)`, `lpDrOp` is `α`-averaged. -/
theorem isAveragedOp_lpDrOp {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (hX_ne : (lpFeasibleSet A b).Nonempty) (c : Euc n) {γ α : ℝ} (hγ : 0 < γ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) : IsAveragedOp α (lpDrOp A b c γ α) :=
  isAveragedOp_drOp (VariationalAnalysis.inGamma0_charIndicator_iff.mpr
    ⟨hX_ne, isClosed_lpFeasibleSet A b, convex_lpFeasibleSet A b⟩) (inGamma0_lpObj c) hγ hα

/-- Closed-form LP Douglas--Rachford operator (`\eqref{eq.FDR.LP}`):
$F_{DR}(x) = (1 - 2\alpha)x + 2\alpha \Pi_X(x) - 2\alpha \gamma c$. -/
theorem lpDrOp_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (hX_ne : (lpFeasibleSet A b).Nonempty) (c : Euc n) {γ : ℝ} (hγ : 0 < γ)
    (α : ℝ) (x : Euc n) :
    lpDrOp A b c γ α x =
      (1 - 2 * α) • x +
        (2 * α) • projPoly (lpFeasibleSet A b) hX_ne (isClosed_lpFeasibleSet A b)
          (convex_lpFeasibleSet A b) x -
        (2 * α * γ) • c := by
  rw [lpDrOp_apply, drOp_apply, prOp_apply, reflectOp_lpObj c hγ, reflectOp_apply,
    proxOp_charIndicator_eq_projPoly hX_ne (isClosed_lpFeasibleSet A b)
      (convex_lpFeasibleSet A b) hγ]
  module

/-- Chamber residual affine operator
$G_J(x) := 2\alpha(A_J^\dagger A_J x - A_J^\dagger b_J + \gamma c)$ (`\eqref{eq.GJ.LP}`). -/
noncomputable def lpPieceAffineOp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Euc n) (γ α : ℝ) (J : Finset (Fin m)) : Euc n →ᴬ[ℝ] Euc n :=
  let A_J := (lpSubmatrix A J).toEuclideanLin
  ((2 * α) • (A_J.moorePenroseInverse ∘ₗ A_J).toContinuousLinearMap).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (Euc n)
      ((2 * α) • (γ • c - A_J.moorePenroseInverse (lpSubRhs b J)))

/-- Definitional unfolding for `lpPieceAffineOp`. -/
theorem lpPieceAffineOp_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Euc n) (γ α : ℝ) (J : Finset (Fin m)) :
    lpPieceAffineOp A b c γ α J =
      let A_J := (lpSubmatrix A J).toEuclideanLin
      ((2 * α) • (A_J.moorePenroseInverse ∘ₗ A_J).toContinuousLinearMap).toContinuousAffineMap +
        ContinuousAffineMap.const ℝ (Euc n)
          ((2 * α) • (γ • c - A_J.moorePenroseInverse (lpSubRhs b J))) := (rfl)

/-- Explicit evaluation of `lpPieceAffineOp`. -/
@[simp]
theorem lpPieceAffineOp_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Euc n) (γ α : ℝ) (J : Finset (Fin m)) (x : Euc n) :
    lpPieceAffineOp A b c γ α J x =
      (2 * α) • ((lpSubmatrix A J).toEuclideanLin.moorePenroseInverse
          ((lpSubmatrix A J).toEuclideanLin x) -
        (lpSubmatrix A J).toEuclideanLin.moorePenroseInverse (lpSubRhs b J) + γ • c) := by
  simp only [lpPieceAffineOp, ContinuousAffineMap.add_apply,
    ContinuousLinearMap.coe_toContinuousAffineMap, FunLike.coe_smul, Pi.smul_apply]
  change (2 * α) • (lpSubmatrix A J).toEuclideanLin.moorePenroseInverse
      ((lpSubmatrix A J).toEuclideanLin x) +
    (2 * α) • (γ • c - (lpSubmatrix A J).toEuclideanLin.moorePenroseInverse (lpSubRhs b J)) = _
  rw [← smul_add]; congr 1; abel

/-- On each chamber `lpPiece A b J`, the residual `x - lpDrOp A b c γ α x` agrees with
`lpPieceAffineOp A b c γ α J x`. -/
theorem sub_lpDrOp_eq_lpPieceAffineOp_of_mem {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} (hX_ne : (lpFeasibleSet A b).Nonempty) (c : Euc n) {γ : ℝ} (hγ : 0 < γ)
    (α : ℝ) (J : Finset (Fin m)) {x : Euc n} (hx : x ∈ lpPiece A b J) :
    x - lpDrOp A b c γ α x = lpPieceAffineOp A b c γ α J x := by
  rw [lpDrOp_eq hX_ne c hγ α x, projPoly_lpFeasibleSet_eq_lpSubProj hX_ne J hx, lpSubProj_apply,
    lpPieceAffineOp_apply]
  module

/-- Compatible polyhedral representation of `lpDrOp` with piece maps `I - G_J`. -/
theorem isCompatiblePolyhedralCollection_lpDrOp {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} (hX_ne : (lpFeasibleSet A b).Nonempty) (c : Euc n) {γ : ℝ} (hγ : 0 < γ)
    (α : ℝ) :
    IsCompatiblePolyhedralCollection (lpPieceFamily A b)
        (fun i ↦ ContinuousAffineMap.id ℝ (Euc n) -
          lpPieceAffineOp A b c γ α (lpIndexEquiv A b i).1) ∧
      lpDrOp A b c γ α = piecewiseAffineOp (lpPieceFamily A b)
        (fun i ↦ ContinuousAffineMap.id ℝ (Euc n) -
          lpPieceAffineOp A b c γ α (lpIndexEquiv A b i).1) :=
  isCompatiblePolyhedralCollection_of_lpPiece hX_ne (lpDrOp A b c γ α)
    (fun J ↦ ContinuousAffineMap.id ℝ (Euc n) - lpPieceAffineOp A b c γ α J)
    fun J _ x hx ↦ by
      simp only [ContinuousAffineMap.sub_apply, ContinuousAffineMap.coe_id, id_eq]
      rw [← sub_lpDrOp_eq_lpPieceAffineOp_of_mem hX_ne c hγ α J hx]; abel

/-- Piecewise affine identity $I - F_{DR} = \bigcup_{J \in \mathcal{J}} G_J|_{P_J}$
(`\eqref{eq:IminusFLP}`). -/
theorem sub_lpDrOp_eq_piecewiseAffineOp {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} (hX_ne : (lpFeasibleSet A b).Nonempty) (c : Euc n) {γ : ℝ} (hγ : 0 < γ)
    (α : ℝ) :
    IsCompatiblePolyhedralCollection (lpPieceFamily A b)
        (fun i ↦ lpPieceAffineOp A b c γ α (lpIndexEquiv A b i).1) ∧
      (fun x : Euc n ↦ x - lpDrOp A b c γ α x) =
        piecewiseAffineOp (lpPieceFamily A b)
          (fun i ↦ lpPieceAffineOp A b c γ α (lpIndexEquiv A b i).1) :=
  isCompatiblePolyhedralCollection_of_lpPiece hX_ne (fun x ↦ x - lpDrOp A b c γ α x)
    (lpPieceAffineOp A b c γ α) fun J _ _ hx ↦
      sub_lpDrOp_eq_lpPieceAffineOp_of_mem hX_ne c hγ α J hx

/-! ### Chamber Relative Hoffman Bounds -/

private lemma lpPieceAffineOp_eq_zero_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c : Euc n} {γ α : ℝ} (hα : α ≠ 0) {J : Finset (Fin m)} {z : Euc n} :
    lpPieceAffineOp A b c γ α J z = 0 ↔
      (lpSubmatrix A J).toEuclideanLin.moorePenroseInverse
          ((lpSubmatrix A J).toEuclideanLin z) -
        (lpSubmatrix A J).toEuclideanLin.moorePenroseInverse (lpSubRhs b J) + γ • c = 0 := by
  rw [lpPieceAffineOp_apply, smul_eq_zero, or_iff_right (mul_ne_zero two_ne_zero hα)]

/-- Distance invariance `\eqref{eq:distLP}`: whenever $G_J^{-1}(0) \cap P_J \ne \emptyset$ and
$\alpha \ne 0$, every $x \in P_J$ satisfies $\mathrm{dist}(x, P_J \cap G_J^{-1}(0)) =
\mathrm{dist}(x, G_J^{-1}(0))$. -/
theorem infDist_inter_lpPiece_eq_infDist_lpPieceAffineOp {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c : Euc n} {γ α : ℝ} (hα : α ≠ 0)
    {J : Finset (Fin m)}
    (hne : (lpPieceAffineOp A b c γ α J ⁻¹' {0} ∩ lpPiece A b J).Nonempty)
    {x : Euc n} (hx : x ∈ lpPiece A b J) :
    Metric.infDist x (lpPiece A b J ∩ lpPieceAffineOp A b c γ α J ⁻¹' {0}) =
      Metric.infDist x (lpPieceAffineOp A b c γ α J ⁻¹' {0}) := by
  let A_J := (lpSubmatrix A J).toEuclideanLin
  let G := lpPieceAffineOp A b c γ α J
  obtain ⟨z₀, hz₀G, hz₀P⟩ := hne
  obtain ⟨x₀, hx₀_face, v₀, hv₀_cone, rfl⟩ := mem_lpPiece_iff.mp hz₀P
  have hz₀_eq : v₀ + γ • c = 0 := by
    have h0 := (lpPieceAffineOp_eq_zero_iff hα).mp (Set.mem_preimage.mp hz₀G)
    have hx₀_rhs : A_J x₀ = lpSubRhs b J := (mem_lpTightFace_iff_toEuclideanLin.mp hx₀_face).2
    have hv₀_proj : A_J.moorePenroseInverse (A_J v₀) = v₀ :=
      moorePenroseInverse_apply_mem_lpCone A J hv₀_cone
    rwa [map_add, map_add, hx₀_rhs, hv₀_proj, add_sub_cancel_left] at h0
  obtain ⟨x', hx'_face, v, hv_cone, rfl⟩ := mem_lpPiece_iff.mp hx
  let p : Euc n := x' + v₀
  have hp_piece : p ∈ lpPiece A b J := mem_lpPiece_iff.mpr ⟨x', hx'_face, v₀, hv₀_cone, rfl⟩
  have hp_zero : p ∈ G ⁻¹' {0} := by
    rw [Set.mem_preimage, Set.mem_singleton_iff, lpPieceAffineOp_eq_zero_iff hα]
    have hx'_rhs : A_J x' = lpSubRhs b J := (mem_lpTightFace_iff_toEuclideanLin.mp hx'_face).2
    have hv₀_proj : A_J.moorePenroseInverse (A_J v₀) = v₀ :=
      moorePenroseInverse_apply_mem_lpCone A J hv₀_cone
    rw [map_add, map_add, hx'_rhs, hv₀_proj, add_sub_cancel_left]; exact hz₀_eq
  have hge : Metric.infDist (x' + v) (lpPiece A b J ∩ G ⁻¹' {0}) ≤
      Metric.infDist (x' + v) (G ⁻¹' {0}) := by
    refine le_trans (Metric.infDist_le_dist_of_mem ⟨hp_piece, hp_zero⟩) ?_
    refine (Metric.le_infDist ⟨p, hp_zero⟩).mpr fun z hz ↦ ?_
    have hz_eq := (lpPieceAffineOp_eq_zero_iff hα).mp (Set.mem_preimage.mp hz)
    have hp_eq := (lpPieceAffineOp_eq_zero_iff hα).mp (Set.mem_preimage.mp hp_zero)
    have hAp_z : A_J.moorePenroseInverse (A_J (z - p)) = 0 := by
      have hsub := congrArg₂ (· - ·) hz_eq hp_eq
      rw [sub_zero] at hsub
      rw [map_sub, map_sub]
      convert hsub using 1
      abel
    have hv_proj : A_J.moorePenroseInverse (A_J (v - v₀)) = v - v₀ := by
      rw [map_sub, map_sub, moorePenroseInverse_apply_mem_lpCone A J hv_cone,
        moorePenroseInverse_apply_mem_lpCone A J hv₀_cone]
    have horth : ⟪(x' + v) - p, z - p⟫_ℝ = 0 := by
      rw [show (x' + v) - p = v - v₀ by dsimp [p]; abel, ← hv_proj]
      change ⟪(A_J.moorePenroseInverse ∘ₗ A_J) (v - v₀), z - p⟫_ℝ = 0
      rw [A_J.isMoorePenroseInverse_moorePenroseInverse.isSymmetric_comp' (v - v₀) (z - p)]
      change ⟪v - v₀, A_J.moorePenroseInverse (A_J (z - p))⟫_ℝ = 0
      rw [hAp_z, inner_zero_right]
    have hsq : ‖(x' + v) - p‖ ^ 2 ≤ ‖(x' + v) - z‖ ^ 2 := by
      have hsub : ‖(x' + v) - z‖ ^ 2 =
          ‖(x' + v) - p‖ ^ 2 - 2 * ⟪(x' + v) - p, z - p⟫_ℝ + ‖z - p‖ ^ 2 := by
        rw [show (x' + v) - z = ((x' + v) - p) - (z - p) by abel, norm_sub_sq_real]
      rw [hsub, horth]; linarith [sq_nonneg ‖z - p‖]
    rw [dist_eq_norm, dist_eq_norm]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  exact le_antisymm hge
    (Metric.infDist_le_infDist_of_subset Set.inter_subset_right ⟨p, hp_piece, hp_zero⟩)

/-- Chamber relative Hoffman bound: whenever
$G_J^{-1}(0) \cap P_J \ne \emptyset$, $H(G_J | P_J) \le H(G_J)$. -/
theorem relHoffmanConst_lpPieceAffineOp_le_hoffmanConst {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Euc n) (γ α : ℝ)
    (J : Finset (Fin m))
    (hne : (lpPieceAffineOp A b c γ α J ⁻¹' {0} ∩ lpPiece A b J).Nonempty) :
    relHoffmanConst (lpPieceAffineOp A b c γ α J) (lpPiece A b J) ≤
      hoffmanConst (lpPieceAffineOp A b c γ α J) := by
  by_cases hα : α = 0
  · subst hα
    rw [relHoffmanConst_of_subset fun x _ ↦ by simp [lpPieceAffineOp_apply]]
    exact hoffmanConst_nonneg _
  · by_cases hsub : lpPiece A b J ⊆ lpPieceAffineOp A b c γ α J ⁻¹' {0}
    · rw [relHoffmanConst_of_subset hsub]; exact hoffmanConst_nonneg _
    · have hnsub_univ : ¬ (Set.univ : Set (Euc n)) ⊆ lpPieceAffineOp A b c γ α J ⁻¹' {0} :=
        fun hu ↦ hsub fun x _ ↦ hu (Set.mem_univ x)
      obtain ⟨x₀, hx₀P, hx₀0⟩ := Set.not_subset.mp hsub
      have hne_img : ((fun x : Euc n ↦ Metric.infDist x
          (lpPiece A b J ∩ lpPieceAffineOp A b c γ α J ⁻¹' {0}) /
          ‖lpPieceAffineOp A b c γ α J x‖) ''
          (lpPiece A b J \ lpPieceAffineOp A b c γ α J ⁻¹' {0})).Nonempty :=
        ⟨_, x₀, ⟨hx₀P, hx₀0⟩, rfl⟩
      have hne_univ : ((Set.univ : Set (Euc n)) ∩
          lpPieceAffineOp A b c γ α J ⁻¹' {0}).Nonempty := by
        obtain ⟨z₀, hz₀G, _⟩ := hne; exact ⟨z₀, Set.mem_univ z₀, hz₀G⟩
      have hbdd := relHoffmanConst_bddAbove_of_isConvexPolyhedron TauCeti.isConvexPolyhedron_univ
        hne_univ
      rw [relHoffmanConst_eq_sSup hsub, hoffmanConst_def, relHoffmanConst_eq_sSup hnsub_univ]
      refine csSup_le hne_img ?_
      rintro _ ⟨x, ⟨hxP, hx0⟩, rfl⟩
      dsimp only
      have hinf : Metric.infDist x (lpPiece A b J ∩ lpPieceAffineOp A b c γ α J ⁻¹' {0}) =
          Metric.infDist x (Set.univ ∩ lpPieceAffineOp A b c γ α J ⁻¹' {0}) := by
        rw [infDist_inter_lpPiece_eq_infDist_lpPieceAffineOp hα hne hxP, Set.univ_inter]
      rw [hinf]
      exact le_csSup hbdd ⟨x, ⟨Set.mem_univ x, hx0⟩, rfl⟩

/-- The orthogonal projection $L^\dagger L$ onto $(\ker L)^\perp$ is nonexpansive:
$\|L^\dagger(L x)\| \le \|x\|$. -/
theorem norm_moorePenrose_comp_le_one {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (L : E →ₗ[ℝ] F) (x : E) :
    ‖L.moorePenroseInverse (L x)‖ ≤ ‖x‖ := by
  have h := L.isMoorePenroseInverse_moorePenroseInverse
  let p := L.moorePenroseInverse (L x)
  have hinner : ‖p‖ ^ 2 ≤ ‖x‖ * ‖p‖ := by
    calc ‖p‖ ^ 2 = ⟪(L.moorePenroseInverse ∘ₗ L) x, p⟫_ℝ := (real_inner_self_eq_norm_sq p).symm
      _ = ⟪x, (L.moorePenroseInverse ∘ₗ L) p⟫_ℝ := h.isSymmetric_comp' x p
      _ = ⟪x, p⟫_ℝ := by
          change ⟪x, L.moorePenroseInverse (L (L.moorePenroseInverse (L x)))⟫_ℝ = ⟪x, p⟫_ℝ
          rw [h.apply_apply_apply x]
      _ ≤ ‖x‖ * ‖p‖ := real_inner_le_norm x p
  change ‖p‖ ≤ ‖x‖
  by_cases hp : ‖p‖ = 0
  · exact hp.symm ▸ norm_nonneg x
  · exact le_of_mul_le_mul_right (by simpa [sq] using hinner)
      (lt_of_le_of_ne (norm_nonneg p) (Ne.symm hp))

/-- Uniform Hoffman bound $H(G_J) \le \frac{1}{2\alpha}$ whenever $G_J^{-1}(0) \ne \emptyset$ and
$\alpha > 0$. -/
theorem hoffmanConst_lpPieceAffineOp_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Euc n) (γ : ℝ) {α : ℝ} (hα : 0 < α) (J : Finset (Fin m))
    (hne : (lpPieceAffineOp A b c γ α J ⁻¹' {0}).Nonempty) :
    hoffmanConst (lpPieceAffineOp A b c γ α J) ≤ 1 / (2 * α) := by
  let A_J := (lpSubmatrix A J).toEuclideanLin
  let G := lpPieceAffineOp A b c γ α J
  obtain ⟨z₀, hz₀⟩ := hne
  have hz₀_eq : A_J.moorePenroseInverse (A_J z₀) =
      A_J.moorePenroseInverse (lpSubRhs b J) - γ • c := by
    have h0 := (lpPieceAffineOp_eq_zero_iff hα.ne').mp (Set.mem_preimage.mp hz₀)
    rw [← sub_eq_zero]; convert h0 using 1; abel
  by_cases hsub : (Set.univ : Set (Euc n)) ⊆ G ⁻¹' {0}
  · rw [hoffmanConst_def, relHoffmanConst_of_subset hsub]; positivity
  · obtain ⟨x₀, hx₀⟩ := Set.not_subset.mp hsub
    have hne_img : ((fun x : Euc n ↦ Metric.infDist x (Set.univ ∩ G ⁻¹' {0}) / ‖G x‖) ''
        (Set.univ \ G ⁻¹' {0})).Nonempty := ⟨_, x₀, hx₀, rfl⟩
    rw [hoffmanConst_def, relHoffmanConst_eq_sSup hsub]
    refine csSup_le hne_img ?_
    rintro _ ⟨x, ⟨_, hx0⟩, rfl⟩
    let p₀ : Euc n := x - A_J.moorePenroseInverse (A_J (x - z₀))
    have hp₀_zero : p₀ ∈ G ⁻¹' {0} := by
      rw [Set.mem_preimage, Set.mem_singleton_iff, lpPieceAffineOp_eq_zero_iff hα.ne']
      have hmp : A_J.moorePenroseInverse (A_J p₀) = A_J.moorePenroseInverse (A_J z₀) := by
        dsimp only [p₀]
        rw [map_sub, map_sub,
          A_J.isMoorePenroseInverse_moorePenroseInverse.apply_apply_apply (x - z₀),
          map_sub, map_sub]; abel
      rw [hmp, hz₀_eq]; abel
    have hdiff : (2 * α) • (x - p₀) = G x := by
      rw [show x - p₀ = A_J.moorePenroseInverse (A_J x) -
          A_J.moorePenroseInverse (A_J z₀) by
        dsimp only [p₀]; rw [sub_sub_cancel, map_sub, map_sub], hz₀_eq, lpPieceAffineOp_apply]
      congr 1; abel
    have hGx_pos : 0 < ‖G x‖ := norm_pos_iff.mpr (by simpa using hx0)
    have hdist_le : Metric.infDist x (Set.univ ∩ G ⁻¹' {0}) ≤ ‖x - p₀‖ := by
      rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem ⟨Set.mem_univ p₀, hp₀_zero⟩
    have hnorm_eq : ‖x - p₀‖ = (1 / (2 * α)) * ‖G x‖ := by
      have hns := congrArg norm hdiff
      rw [norm_smul, Real.norm_of_nonneg (by positivity)] at hns
      field_simp [hα.ne']; linarith
    exact (div_le_iff₀ hGx_pos).mpr (hdist_le.trans_eq hnorm_eq)

/-! ### Fixed Points, Optimality, and Main Theorem -/

private lemma lpObj_add_charIndicator_isMinOn_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} (hX_ne : (lpFeasibleSet A b).Nonempty) (c xStar : Euc n) :
    IsMinOn (fun z : Euc n ↦ VariationalAnalysis.charIndicator (lpFeasibleSet A b) z + lpObj c z)
        Set.univ xStar ↔
      xStar ∈ lpFeasibleSet A b ∧
        IsMinOn (fun z : Euc n ↦ ⟪c, z⟫_ℝ) (lpFeasibleSet A b) xStar := by
  constructor
  · intro hmin
    have ⟨x₀, hx₀⟩ := hX_ne
    have hfin :
        VariationalAnalysis.charIndicator (lpFeasibleSet A b) xStar + lpObj c xStar < ⊤ :=
      lt_of_le_of_lt (hmin (Set.mem_univ x₀)) (by simp [hx₀, EReal.coe_lt_top])
    have hxStar_mem : xStar ∈ lpFeasibleSet A b := by
      by_contra hnot; simp [hnot] at hfin
    refine ⟨hxStar_mem, fun z hz ↦ ?_⟩
    simpa [hxStar_mem, hz, EReal.coe_le_coe_iff] using hmin (Set.mem_univ z)
  · rintro ⟨hxStar_mem, hmin⟩ z _
    by_cases hz : z ∈ lpFeasibleSet A b
    · simpa [hxStar_mem, hz, EReal.coe_le_coe_iff] using hmin hz
    · simp [hz]

/-- Exact characterization of LP optimal solutions as the projection of DR fixed points:
$\arg\min_{x \in X} c^\top x = \Pi_X(\mathcal{F}_{F_{DR}})$. -/
theorem projPoly_image_fixSet_lpDrOp_eq_isMinOn {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} (hX_ne : (lpFeasibleSet A b).Nonempty) (c : Euc n)
    {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    {xStar : Euc n | xStar ∈ lpFeasibleSet A b ∧
        IsMinOn (fun x ↦ ⟪c, x⟫_ℝ) (lpFeasibleSet A b) xStar} =
      projPoly (lpFeasibleSet A b) hX_ne (isClosed_lpFeasibleSet A b)
        (convex_lpFeasibleSet A b) '' fixSet (lpDrOp A b c γ α) := by
  let f := VariationalAnalysis.charIndicator (lpFeasibleSet A b)
  let g := lpObj c
  have hf : VariationalAnalysis.InGamma0 f := VariationalAnalysis.inGamma0_charIndicator_iff.mpr
    ⟨hX_ne, isClosed_lpFeasibleSet A b, convex_lpFeasibleSet A b⟩
  have ⟨x₀, hx₀⟩ := hX_ne
  have hqual : ∃ x₀ : Euc n, f x₀ ≠ ⊤ ∧ g x₀ ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, g w ≤ (M : EReal) := by
    refine ⟨x₀, by simp [f, hx₀], EReal.coe_ne_top _, ⟪c, x₀⟫_ℝ + 1, ?_⟩
    have hcont : Continuous (fun w : Euc n ↦ ⟪c, w⟫_ℝ) := continuous_const.inner continuous_id
    filter_upwards [hcont.continuousAt.eventually
      (isOpen_Iio.mem_nhds (lt_add_one ⟪c, x₀⟫_ℝ))] with w hw
    exact EReal.coe_le_coe_iff.mpr hw.le
  have hlhs : {x : Euc n | IsMinOn (fun z ↦ f z + g z) Set.univ x} =
      {xStar : Euc n | xStar ∈ lpFeasibleSet A b ∧
        IsMinOn (fun x ↦ ⟪c, x⟫_ℝ) (lpFeasibleSet A b) xStar} :=
    Set.ext fun xStar ↦ lpObj_add_charIndicator_isMinOn_iff hX_ne c xStar
  have hrhs : proxOp f γ '' fixSet (drOp f g γ α) =
      projPoly (lpFeasibleSet A b) hX_ne (isClosed_lpFeasibleSet A b)
        (convex_lpFeasibleSet A b) '' fixSet (lpDrOp A b c γ α) := by
    ext z; refine exists_congr fun y ↦ and_congr Iff.rfl ?_
    rw [proxOp_charIndicator_eq_projPoly hX_ne (isClosed_lpFeasibleSet A b)
      (convex_lpFeasibleSet A b) hγ]
  rw [← hlhs, ← hrhs]
  exact proxOp_image_fixSet_drOp_eq_isMinOn_add hf (inGamma0_lpObj c) hqual hγ hα

/-- Every fixed point of `lpDrOp A b c γ α` projects to an optimal LP solution. -/
theorem isMinOn_of_mem_fixSet_lpDrOp {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (hX_ne : (lpFeasibleSet A b).Nonempty) (c : Euc n) {γ α : ℝ} (hγ : 0 < γ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) {xBar : Euc n} (hxBar : xBar ∈ fixSet (lpDrOp A b c γ α)) :
    projPoly (lpFeasibleSet A b) hX_ne (isClosed_lpFeasibleSet A b)
        (convex_lpFeasibleSet A b) xBar ∈ lpFeasibleSet A b ∧
      IsMinOn (fun x ↦ ⟪c, x⟫_ℝ) (lpFeasibleSet A b)
        (projPoly (lpFeasibleSet A b) hX_ne (isClosed_lpFeasibleSet A b)
          (convex_lpFeasibleSet A b) xBar) := by
  have hmem : projPoly (lpFeasibleSet A b) hX_ne (isClosed_lpFeasibleSet A b)
      (convex_lpFeasibleSet A b) xBar ∈
      projPoly (lpFeasibleSet A b) hX_ne (isClosed_lpFeasibleSet A b)
        (convex_lpFeasibleSet A b) '' fixSet (lpDrOp A b c γ α) := ⟨xBar, hxBar, rfl⟩
  rwa [← projPoly_image_fixSet_lpDrOp_eq_isMinOn hX_ne c hγ hα] at hmem

/-- Existence of an LP optimal solution implies `(fixSet (lpDrOp A b c γ α)).Nonempty`. -/
theorem fixSet_lpDrOp_nonempty_of_exists_isMinOn {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} (hX_ne : (lpFeasibleSet A b).Nonempty) {c : Euc n}
    (hopt : ∃ xStar ∈ lpFeasibleSet A b, IsMinOn (fun x ↦ ⟪c, x⟫_ℝ) (lpFeasibleSet A b) xStar)
    {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (fixSet (lpDrOp A b c γ α)).Nonempty := by
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ := hopt
  have hmem : xStar ∈ projPoly (lpFeasibleSet A b) hX_ne (isClosed_lpFeasibleSet A b)
      (convex_lpFeasibleSet A b) '' fixSet (lpDrOp A b c γ α) := by
    rw [← projPoly_image_fixSet_lpDrOp_eq_isMinOn hX_ne c hγ hα]; exact ⟨hxStar_mem, hxStar_min⟩
  obtain ⟨y, hy, _⟩ := hmem; exact ⟨y, hy⟩

/-- Characterization of when all points are fixed by `lpDrOp`:
`fixSet (lpDrOp A b c γ α) = Set.univ ↔ c = 0 ∧ lpFeasibleSet A b = Set.univ`. -/
theorem fixSet_lpDrOp_eq_univ_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (hX_ne : (lpFeasibleSet A b).Nonempty) (c : Euc n) {γ α : ℝ} (hγ : 0 < γ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    fixSet (lpDrOp A b c γ α) = Set.univ ↔ c = 0 ∧ lpFeasibleSet A b = Set.univ := by
  let P_X := projPoly (lpFeasibleSet A b) hX_ne (isClosed_lpFeasibleSet A b)
    (convex_lpFeasibleSet A b)
  constructor
  · intro huniv
    have hproj : ∀ x : Euc n, P_X x - x = γ • c := fun x ↦ by
      have hx : lpDrOp A b c γ α x = x := mem_fixSet_iff.mp (huniv ▸ Set.mem_univ x)
      rw [lpDrOp_eq hX_ne c hγ α x] at hx
      have hzero : (2 * α) • (P_X x - x - γ • c) = 0 := by
        calc (2 * α) • (P_X x - x - γ • c)
            = ((1 - 2 * α) • x + (2 * α) • P_X x - (2 * α * γ) • c) - x := by module
          _ = 0 := sub_eq_zero.mpr hx
      rw [smul_eq_zero, or_iff_right (mul_ne_zero two_ne_zero hα.1.ne')] at hzero
      exact sub_eq_zero.mp hzero
    have ⟨x₀, hx₀⟩ := hX_ne
    have hc0 : c = 0 := by
      have hx₀_proj : P_X x₀ = x₀ := by
        simpa [P_X, projPoly_def] using GameTheory.hilbertProjection_eq_self hX_ne
          (isClosed_lpFeasibleSet A b).isComplete (convex_lpFeasibleSet A b) hx₀
      have hgc := hproj x₀
      rwa [hx₀_proj, sub_self, eq_comm, smul_eq_zero, or_iff_right hγ.ne'] at hgc
    refine ⟨hc0, Set.eq_univ_of_forall fun x ↦ ?_⟩
    have hx_proj : P_X x = x := by have h := hproj x; rwa [hc0, smul_zero, sub_eq_zero] at h
    rw [← hx_proj]
    exact GameTheory.hilbertProjection_mem _ hX_ne (isClosed_lpFeasibleSet A b).isComplete
      (convex_lpFeasibleSet A b) x
  · rintro ⟨rfl, hX_univ⟩
    refine Set.eq_univ_of_forall fun x ↦ mem_fixSet_iff.mpr ?_
    rw [lpDrOp_eq hX_ne 0 hγ α x]
    have hx_proj : P_X x = x := by
      simpa [P_X, projPoly_def] using GameTheory.hilbertProjection_eq_self hX_ne
        (isClosed_lpFeasibleSet A b).isComplete (convex_lpFeasibleSet A b)
        (hX_univ ▸ Set.mem_univ x)
    change (1 - 2 * α) • x + (2 * α) • P_X x - (2 * α * γ) • (0 : Euc n) = x
    rw [hx_proj, smul_zero, sub_zero]; module

/-- Non-degeneracy of the DR fixed-point set:
`fixSet (lpDrOp A b c γ α) ≠ Set.univ ↔ c ≠ 0 ∨ lpFeasibleSet A b ≠ Set.univ`. -/
theorem fixSet_lpDrOp_ne_univ_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (hX_ne : (lpFeasibleSet A b).Nonempty) (c : Euc n) {γ α : ℝ} (hγ : 0 < γ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    fixSet (lpDrOp A b c γ α) ≠ Set.univ ↔ c ≠ 0 ∨ lpFeasibleSet A b ≠ Set.univ := by
  rw [ne_eq, fixSet_lpDrOp_eq_univ_iff hX_ne c hγ hα, not_and_or]

private lemma lp_linear_rate_bounds {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ 1 - 2 * α * (1 - α) ∧ 1 - 2 * α * (1 - α) < 1 := by
  have h1 : 0 < 2 * α * (1 - α) := mul_pos (mul_pos two_pos hα.1) (sub_pos.mpr hα.2)
  have h2 : 1 - 2 * α * (1 - α) = (1 - α) ^ 2 + α ^ 2 := by ring
  exact ⟨by rw [h2]; positivity, by linarith⟩

private lemma lp_dr_error_bound_radius {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (hX_ne : (lpFeasibleSet A b).Nonempty) (c : Euc n) {γ α : ℝ} (hγ : 0 < γ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hfix : (fixSet (lpDrOp A b c γ α)).Nonempty) :
    ∃ R₀ > 0, ∀ R ∈ Set.Ioc 0 R₀, HasLocalErrorBound (lpDrOp A b c γ α) R (1 / (2 * α)) := by
  obtain ⟨hcomp, heq⟩ := isCompatiblePolyhedralCollection_lpDrOp hX_ne c hγ α
  let P := lpPieceFamily A b
  let F : Fin (lpIndexCard A b) → (Euc n →ᴬ[ℝ] Euc n) := fun i ↦
    ContinuousAffineMap.id ℝ (Euc n) - lpPieceAffineOp A b c γ α (lpIndexEquiv A b i).1
  have hK_pos : 0 < 1 / (2 * α) := by have := hα.1; positivity
  have hM_le : maxActiveRelHoffmanConst P F ≤ 1 / (2 * α) := by
    refine maxActiveRelHoffmanConst_le P F hK_pos.le fun i hi ↦ ?_
    rw [show ContinuousAffineMap.id ℝ (Euc n) - F i =
      lpPieceAffineOp A b c γ α (lpIndexEquiv A b i).1 by dsimp only [F]; abel]
    obtain ⟨y, hyP, hyFix⟩ := hi
    have hyG : y ∈ lpPieceAffineOp A b c γ α (lpIndexEquiv A b i).1 ⁻¹' {0} := by
      rw [Set.mem_preimage, Set.mem_singleton_iff, ← sub_lpDrOp_eq_lpPieceAffineOp_of_mem hX_ne c
        hγ α (lpIndexEquiv A b i).1 hyP]
      have hy_eq : piecewiseAffineOp P F y = y := mem_fixSet_iff.mp hyFix
      rw [← heq] at hy_eq; rw [hy_eq, sub_self]
    exact (relHoffmanConst_lpPieceAffineOp_le_hoffmanConst A b c γ α (lpIndexEquiv A b i).1
      ⟨y, hyG, hyP⟩).trans (hoffmanConst_lpPieceAffineOp_le A b c γ hα.1 _ ⟨y, hyG⟩)
  obtain ⟨R₀, hR₀_pos, hR₀⟩ :=
    hasLocalErrorBound_piecewiseAffineOp_of_le hcomp (heq ▸ hfix) hK_pos hM_le
  exact ⟨R₀, hR₀_pos, fun R ⟨hR0, hRR₀⟩ ↦ heq ▸ hR₀ R hR0 hRR₀⟩

private lemma tendsto_eventually_infDist_le {n : ℕ} {F : Euc n → Euc n} {xBar : Euc n}
    (hxBar : xBar ∈ fixSet F) {x : ℕ → Euc n} (htend : Tendsto x atTop (𝓝 xBar))
    {R : ℝ} (hR : 0 < R) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀, Metric.infDist (x k) (fixSet F) ≤ R := by
  have hlim : Tendsto (fun k : ℕ ↦ ‖x k - xBar‖) atTop (𝓝 0) := by
    have ht := (continuous_sub_right xBar).norm.continuousAt.tendsto.comp htend
    simpa [Function.comp_def] using ht
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hlim R hR
  refine ⟨K₀, fun k hk ↦ ?_⟩
  have h1 : Metric.infDist (x k) (fixSet F) ≤ ‖x k - xBar‖ := by
    simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hxBar
  have h2 : ‖x k - xBar‖ < R := by
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hK₀ k hk
  exact h1.trans h2.le

/-- Data-independent LP Douglas--Rachford error bound and linear convergence:
for any solvable linear program `\eqref{model.LP}` with parameters `γ > 0` and `α ∈ (0, 1)`,
`lpDrOp A b c γ α` satisfies the local error bound with constant `1 / (2 * α)` and local linear
convergence rate `1 - 2 * α * (1 - α)` for small `R > 0`. When `fixSet (lpDrOp A b c γ α) ≠
Set.univ`, `√((1 - α) / α) ≤ tightErrorBoundConst ... ≤ 1 / (2 * α)`, and every DR iteration
converges linearly to a fixed point projecting onto an optimal solution. -/
theorem thm_LP_drOp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Euc n) {γ α : ℝ} (hX_ne : (lpFeasibleSet A b).Nonempty)
    (hopt : ∃ xStar ∈ lpFeasibleSet A b,
      IsMinOn (fun x ↦ ⟪c, x⟫_ℝ) (lpFeasibleSet A b) xStar)
    (hγ : 0 < γ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ R₀ > 0,
      (∀ R ∈ Set.Ioc 0 R₀,
        HasLocalErrorBound (lpDrOp A b c γ α) R (1 / (2 * α)) ∧
        HasLinearConvergenceOn (lpDrOp A b c γ α) R (1 - 2 * α * (1 - α))) ∧
      (fixSet (lpDrOp A b c γ α) ≠ Set.univ →
        ∀ R ∈ Set.Ioc 0 R₀,
          Real.sqrt ((1 - α) / α) ≤ tightErrorBoundConst (lpDrOp A b c γ α) R ∧
          tightErrorBoundConst (lpDrOp A b c γ α) R ≤ 1 / (2 * α)) ∧
      (∀ (x : ℕ → Euc n), (∀ k : ℕ, x (k + 1) = lpDrOp A b c γ α (x k)) →
        ∃ xBar ∈ fixSet (lpDrOp A b c γ α),
          Tendsto x atTop (𝓝 xBar) ∧
          projPoly (lpFeasibleSet A b) hX_ne (isClosed_lpFeasibleSet A b)
            (convex_lpFeasibleSet A b) xBar ∈ lpFeasibleSet A b ∧
          IsMinOn (fun z ↦ ⟪c, z⟫_ℝ) (lpFeasibleSet A b)
            (projPoly (lpFeasibleSet A b) hX_ne (isClosed_lpFeasibleSet A b)
              (convex_lpFeasibleSet A b) xBar) ∧
          (∀ R ∈ Set.Ioc 0 R₀, ∀ k : ℕ,
            Metric.infDist (x k) (fixSet (lpDrOp A b c γ α)) ≤ R →
              Metric.infDist (x (k + 1)) (fixSet (lpDrOp A b c γ α)) ≤
                (1 - 2 * α * (1 - α)) *
                  Metric.infDist (x k) (fixSet (lpDrOp A b c γ α))) ∧
          (∃ K₀ : ℕ, ∀ k ≥ K₀,
            Metric.infDist (x (k + 1)) (fixSet (lpDrOp A b c γ α)) ≤
              (1 - 2 * α * (1 - α)) *
                Metric.infDist (x k) (fixSet (lpDrOp A b c γ α)))) := by
  let F := lpDrOp A b c γ α
  have hF_avg : IsAveragedOp α F := isAveragedOp_lpDrOp hX_ne c hγ hα
  have hfix : (fixSet F).Nonempty := fixSet_lpDrOp_nonempty_of_exists_isMinOn hX_ne hopt hγ hα
  obtain ⟨R₀, hR₀_pos, hEB⟩ := lp_dr_error_bound_radius hX_ne c hγ hα hfix
  obtain ⟨hρ0, hρ1⟩ := lp_linear_rate_bounds hα
  have hLC : ∀ R ∈ Set.Ioc 0 R₀, HasLinearConvergenceOn F R (1 - 2 * α * (1 - α)) := by
    intro R hR
    by_cases hne_univ : fixSet F = Set.univ
    · refine ⟨hR.1, hρ0, hρ1, fun x _ ↦ ?_⟩
      rw [hne_univ, Metric.infDist_zero_of_mem (Set.mem_univ _),
        Metric.infDist_zero_of_mem (Set.mem_univ _), mul_zero]
    · obtain ⟨_, _, hρ_upper, hstep⟩ :=
        infDist_apply_le_of_hasLocalErrorBound hF_avg hfix hne_univ (hEB R hR)
      have hK_eq : 1 - (1 - α) / (2 * α * (1 / (2 * α)) ^ 2) = 1 - 2 * α * (1 - α) := by
        field_simp [hα.1.ne']
      rw [hK_eq] at hρ_upper
      exact ⟨hR.1, hρ0, hρ1, fun x hxR ↦
        (hstep x hxR).trans (mul_le_mul_of_nonneg_right hρ_upper Metric.infDist_nonneg)⟩
  refine ⟨R₀, hR₀_pos, fun R hR ↦ ⟨hEB R hR, hLC R hR⟩, ?_, ?_⟩
  · intro hne_univ R hR
    have hbounds :=
      tightErrorBoundConst_and_tightLinearRate_bounds hF_avg hfix hne_univ hR.1 (hEB R hR)
    have h1 : Real.sqrt ((1 - α) / α) ≤ tightErrorBoundConst F R := by
      have hρ0_t := hbounds.2.1; have hρ1_t := hbounds.2.2.1
      have h1ρsq_pos : 0 < 1 - tightLinearRate F R ^ 2 := by nlinarith
      have h1ρsq_le : 1 - tightLinearRate F R ^ 2 ≤ 1 := by
        nlinarith [sq_nonneg (tightLinearRate F R)]
      have hfrac : (1 - α) / α ≤ (1 - α) / (α * (1 - tightLinearRate F R ^ 2)) := by
        rw [div_le_div_iff₀ hα.1 (mul_pos hα.1 h1ρsq_pos)]
        nlinarith [mul_nonneg (sub_pos.mpr hα.2).le hα.1.le]
      exact (Real.sqrt_le_sqrt hfrac).trans hbounds.2.2.2.2.2.1
    have h2 : tightErrorBoundConst F R ≤ 1 / (2 * α) := by
      rw [tightErrorBoundConst_def]
      obtain ⟨x₀, hx₀1, hx₀2⟩ :=
        exists_not_mem_fixSet_infDist_le hF_avg.continuous hfix hne_univ hR.1
      refine csSup_le ⟨_, x₀, ⟨hx₀1, hx₀2⟩, rfl⟩ ?_
      rintro _ ⟨x, hxS, rfl⟩
      exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hxS.1))).mpr ((hEB R hR).2.2 x hxS.2)
    exact ⟨h1, h2⟩
  · intro x hx
    obtain ⟨xBar, hxBar, htend⟩ := tendsto_iterate_of_isAveragedOp hF_avg hfix hx
    obtain ⟨hxBar_mem, hxBar_min⟩ := isMinOn_of_mem_fixSet_lpDrOp hX_ne c hγ hα hxBar
    obtain ⟨K₀, hK₀⟩ := tendsto_eventually_infDist_le hxBar htend hR₀_pos
    have hstep : ∀ R ∈ Set.Ioc 0 R₀, ∀ k : ℕ, Metric.infDist (x k) (fixSet F) ≤ R →
        Metric.infDist (x (k + 1)) (fixSet F) ≤
          (1 - 2 * α * (1 - α)) * Metric.infDist (x k) (fixSet F) := fun R hR k hkR ↦ by
      rw [hx k]; exact (hLC R hR).2.2.2 (x k) hkR
    exact ⟨xBar, hxBar, htend, hxBar_mem, hxBar_min, hstep, K₀,
      fun k hk ↦ hstep R₀ ⟨hR₀_pos, le_rfl⟩ k (hK₀ k hk)⟩

private lemma infDist_smul_fixSet_eq {n : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {F_admm F_dr : Euc n → Euc n} (hfix_ne : (fixSet F_dr).Nonempty)
    (hrel : ∀ w : Euc n, F_admm w = γ • F_dr (γ⁻¹ • w)) (y : Euc n) :
    Metric.infDist (γ • y) (fixSet F_admm) = γ * Metric.infDist y (fixSet F_dr) := by
  have hmem : ∀ z : Euc n, z ∈ fixSet F_dr ↔ γ • z ∈ fixSet F_admm := fun z ↦ by
    simp only [mem_fixSet_iff, hrel, inv_smul_smul₀ hγ.ne']
    exact ⟨fun h ↦ by rw [h], fun h ↦ smul_right_injective (Euc n) hγ.ne' h⟩
  have ⟨z₀, hz₀⟩ := hfix_ne
  have hfix_admm_ne : (fixSet F_admm).Nonempty := ⟨γ • z₀, (hmem z₀).mp hz₀⟩
  refine le_antisymm ?_ ?_
  · rw [← mul_le_mul_iff_right₀ (inv_pos.mpr hγ), ← mul_assoc, inv_mul_cancel₀ hγ.ne', one_mul]
    refine (Metric.le_infDist hfix_ne).mpr fun z hz ↦ ?_
    rw [inv_mul_le_iff₀ hγ, dist_eq_norm,
      show γ * ‖y - z‖ = dist (γ • y) (γ • z) by
        rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hγ.le]]
    exact Metric.infDist_le_dist_of_mem ((hmem z).mp hz)
  · refine (Metric.le_infDist hfix_admm_ne).mpr fun w hw ↦ ?_
    have h1 : Metric.infDist y (fixSet F_dr) ≤ dist y (γ⁻¹ • w) :=
      Metric.infDist_le_dist_of_mem ((hmem (γ⁻¹ • w)).mpr (by simpa [hγ.ne'] using hw))
    rw [dist_eq_norm] at h1
    have h2 : γ * ‖y - γ⁻¹ • w‖ = dist (γ • y) w := by
      calc γ * ‖y - γ⁻¹ • w‖ = ‖γ • (y - γ⁻¹ • w)‖ := by
            rw [norm_smul, Real.norm_of_nonneg hγ.le]
        _ = dist (γ • y) w := by rw [smul_sub, smul_inv_smul₀ hγ.ne', dist_eq_norm]
    linarith [mul_le_mul_of_nonneg_left h1 hγ.le]

/-- LP ADMM error bound and linear convergence: at `\alpha = 1 / 2`, the LP
Douglas--Rachford operator `lpDrOp A b c γ_admm⁻¹ (1 / 2)` satisfies `K = 1` and rate `ρ ≤ 1 / 2`.
Via `admmOp_simple_eq_smul_drOp`, the ADMM operator
`admmOp (charIndicator (lpFeasibleSet A b)) (lpObj c) (-1) 1 0 γ_admm` satisfies
`HasLocalErrorBound F_admm R' 1`, `HasLinearConvergenceOn F_admm R' (1 / 2)`,
`tightErrorBoundConst F_admm R' = 1` whenever `fixSet F_admm ≠ univ`, and linear convergence of
every ADMM iteration to `wBar ∈ fixSet F_admm` with `projPoly X ... (γ_admm⁻¹ • wBar)` optimal. -/
theorem thm_LP_admm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Euc n) {γ_admm : ℝ} (hX_ne : (lpFeasibleSet A b).Nonempty)
    (hopt : ∃ xStar ∈ lpFeasibleSet A b,
      IsMinOn (fun x ↦ ⟪c, x⟫_ℝ) (lpFeasibleSet A b) xStar)
    (hγ : 0 < γ_admm) :
    let X := lpFeasibleSet A b
    let F_dr := lpDrOp A b c γ_admm⁻¹ (1 / 2)
    let F_admm := admmOp (VariationalAnalysis.charIndicator X) (lpObj c)
      (-1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) 0 γ_admm
    ∃ R₀ > 0,
      (∀ R ∈ Set.Ioc 0 R₀,
        HasLocalErrorBound F_dr R 1 ∧ HasLinearConvergenceOn F_dr R (1 / 2) ∧
        (fixSet F_dr ≠ Set.univ → tightErrorBoundConst F_dr R = 1)) ∧
      (∀ R' ∈ Set.Ioc 0 (γ_admm * R₀),
        HasLocalErrorBound F_admm R' 1 ∧ HasLinearConvergenceOn F_admm R' (1 / 2) ∧
        (fixSet F_admm ≠ Set.univ → tightErrorBoundConst F_admm R' = 1)) ∧
      (∀ (w : ℕ → Euc n), (∀ k : ℕ, w (k + 1) = F_admm (w k)) →
        ∃ wBar ∈ fixSet F_admm,
          Tendsto w atTop (𝓝 wBar) ∧
          projPoly X hX_ne (isClosed_lpFeasibleSet A b) (convex_lpFeasibleSet A b)
            (γ_admm⁻¹ • wBar) ∈ X ∧
          IsMinOn (fun z ↦ ⟪c, z⟫_ℝ) X (projPoly X hX_ne (isClosed_lpFeasibleSet A b)
            (convex_lpFeasibleSet A b) (γ_admm⁻¹ • wBar)) ∧
          (∀ R' ∈ Set.Ioc 0 (γ_admm * R₀), ∀ k : ℕ,
            Metric.infDist (w k) (fixSet F_admm) ≤ R' →
              Metric.infDist (w (k + 1)) (fixSet F_admm) ≤
                (1 / 2 : ℝ) * Metric.infDist (w k) (fixSet F_admm)) ∧
          (∃ K₀ : ℕ, ∀ k ≥ K₀,
            Metric.infDist (w (k + 1)) (fixSet F_admm) ≤
              (1 / 2 : ℝ) * Metric.infDist (w k) (fixSet F_admm))) := by
  dsimp only
  let X := lpFeasibleSet A b
  let F_dr := lpDrOp A b c γ_admm⁻¹ (1 / 2)
  let F_admm := admmOp (VariationalAnalysis.charIndicator X) (lpObj c)
    (-1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) 0 γ_admm
  have hf : VariationalAnalysis.InGamma0 (VariationalAnalysis.charIndicator X) :=
    VariationalAnalysis.inGamma0_charIndicator_iff.mpr
      ⟨hX_ne, isClosed_lpFeasibleSet A b, convex_lpFeasibleSet A b⟩
  have hrel : ∀ w : Euc n, F_admm w = γ_admm • F_dr (γ_admm⁻¹ • w) := fun w ↦ by
    have h := admmOp_simple_eq_smul_drOp hf (inGamma0_lpObj c) hγ (γ_admm⁻¹ • w)
    rw [smul_inv_smul₀ hγ.ne'] at h
    calc F_admm w = γ_admm • (γ_admm⁻¹ • F_admm w) := (smul_inv_smul₀ hγ.ne' _).symm
      _ = γ_admm • F_dr (γ_admm⁻¹ • w) := by rw [h]; rfl
  have hfix_dr : (fixSet F_dr).Nonempty := fixSet_lpDrOp_nonempty_of_exists_isMinOn
    hX_ne hopt (inv_pos.mpr hγ) ⟨by norm_num, by norm_num⟩
  have hfix_equiv : ∀ w : Euc n, w ∈ fixSet F_admm ↔ γ_admm⁻¹ • w ∈ fixSet F_dr := fun w ↦ by
    simp only [mem_fixSet_iff, hrel w]
    exact ⟨fun h ↦ by have := congrArg (γ_admm⁻¹ • ·) h; rwa [inv_smul_smul₀ hγ.ne'] at this,
      fun h ↦ by rw [h, smul_inv_smul₀ hγ.ne']⟩
  have hinfDist_w : ∀ w : Euc n,
      Metric.infDist w (fixSet F_admm) = γ_admm * Metric.infDist (γ_admm⁻¹ • w) (fixSet F_dr) :=
    fun w ↦ by
      simpa [smul_inv_smul₀ hγ.ne'] using infDist_smul_fixSet_eq hγ hfix_dr hrel (γ_admm⁻¹ • w)
  have hres_w : ∀ w : Euc n, ‖F_admm w - w‖ = γ_admm * ‖F_dr (γ_admm⁻¹ • w) - γ_admm⁻¹ • w‖ :=
    fun w ↦ by
      rw [show F_admm w - w = γ_admm • (F_dr (γ_admm⁻¹ • w) - γ_admm⁻¹ • w) by
        rw [smul_sub, smul_inv_smul₀ hγ.ne', hrel w], norm_smul, Real.norm_of_nonneg hγ.le]
  obtain ⟨R₀, hR₀_pos, hDR, hTight, hIter⟩ :=
    thm_LP_drOp A b c hX_ne hopt (γ := γ_admm⁻¹) (α := 1 / 2)
      (inv_pos.mpr hγ) ⟨by norm_num, by norm_num⟩
  have hnorm_half1 : (1 / (2 * (1 / 2 : ℝ))) = 1 := by norm_num
  have hnorm_half2 : (1 - 2 * (1 / 2 : ℝ) * (1 - 1 / 2)) = (1 / 2 : ℝ) := by norm_num
  have hnorm_half3 : Real.sqrt ((1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ)) = 1 := by norm_num
  rw [hnorm_half1, hnorm_half2] at hDR
  rw [hnorm_half3, hnorm_half1] at hTight
  rw [hnorm_half2] at hIter
  have hDR_half : ∀ R ∈ Set.Ioc 0 R₀,
      HasLocalErrorBound F_dr R 1 ∧ HasLinearConvergenceOn F_dr R (1 / 2) ∧
      (fixSet F_dr ≠ Set.univ → tightErrorBoundConst F_dr R = 1) := fun R hR ↦
    ⟨(hDR R hR).1, (hDR R hR).2, fun hne ↦ le_antisymm (hTight hne R hR).2 (hTight hne R hR).1⟩
  have hADMM_half : ∀ R' ∈ Set.Ioc 0 (γ_admm * R₀),
      HasLocalErrorBound F_admm R' 1 ∧ HasLinearConvergenceOn F_admm R' (1 / 2) ∧
      (fixSet F_admm ≠ Set.univ → tightErrorBoundConst F_admm R' = 1) := by
    intro R' hR'
    let R := γ_admm⁻¹ * R'
    have hR : R ∈ Set.Ioc 0 R₀ :=
      ⟨mul_pos (inv_pos.mpr hγ) hR'.1, (inv_mul_le_iff₀ hγ).mpr hR'.2⟩
    have hR'_eq : γ_admm * R = R' := by dsimp [R]; field_simp [hγ.ne']
    obtain ⟨hEB_dr, hLC_dr, hK_dr⟩ := hDR_half R hR
    refine ⟨⟨hR'.1, zero_lt_one, fun w hw ↦ ?_⟩,
      ⟨hR'.1, by norm_num, by norm_num, fun w hw ↦ ?_⟩, fun hne_admm ↦ ?_⟩
    · rw [hinfDist_w w, hres_w w, one_mul]
      have hy : Metric.infDist (γ_admm⁻¹ • w) (fixSet F_dr) ≤ R := by
        rw [hinfDist_w w, ← hR'_eq] at hw; exact le_of_mul_le_mul_left hw hγ
      have h1 := hEB_dr.2.2 (γ_admm⁻¹ • w) hy; rw [one_mul] at h1
      exact mul_le_mul_of_nonneg_left h1 hγ.le
    · have hy : Metric.infDist (γ_admm⁻¹ • w) (fixSet F_dr) ≤ R := by
        rw [hinfDist_w w, ← hR'_eq] at hw; exact le_of_mul_le_mul_left hw hγ
      have hstep := hLC_dr.2.2.2 _ hy
      have heq_f : Metric.infDist (F_admm w) (fixSet F_admm) =
          γ_admm * Metric.infDist (F_dr (γ_admm⁻¹ • w)) (fixSet F_dr) := by
        rw [hrel w]; exact infDist_smul_fixSet_eq hγ hfix_dr hrel _
      rw [heq_f, hinfDist_w w]; nlinarith [hγ.le]
    · have hne_dr : fixSet F_dr ≠ Set.univ := fun huniv ↦ hne_admm <|
        Set.eq_univ_of_forall fun w ↦ (hfix_equiv w).mpr (huniv ▸ Set.mem_univ _)
      have htight_eq : tightErrorBoundConst F_admm R' = tightErrorBoundConst F_dr R := by
        rw [tightErrorBoundConst_def, tightErrorBoundConst_def]
        congr 1; ext r; simp only [Set.mem_image, Set.mem_ofPred_eq]; constructor
        · rintro ⟨w, ⟨hw_not, hw_R'⟩, rfl⟩
          refine ⟨γ_admm⁻¹ • w, ⟨fun h ↦ hw_not ((hfix_equiv w).mpr h), ?_⟩, ?_⟩
          · rw [hinfDist_w w, ← hR'_eq] at hw_R'; exact le_of_mul_le_mul_left hw_R' hγ
          · rw [hinfDist_w w, hres_w w, mul_div_mul_left _ _ hγ.ne']
        · rintro ⟨y, ⟨hy_not, hy_R⟩, rfl⟩
          refine ⟨γ_admm • y, ⟨fun h ↦ hy_not (by simpa [hγ.ne'] using (hfix_equiv _).mp h), ?_⟩,
            ?_⟩
          · rw [hinfDist_w (γ_admm • y), inv_smul_smul₀ hγ.ne', ← hR'_eq]
            exact mul_le_mul_of_nonneg_left hy_R hγ.le
          · rw [hinfDist_w (γ_admm • y), hres_w (γ_admm • y), inv_smul_smul₀ hγ.ne',
              mul_div_mul_left _ _ hγ.ne']
      rw [htight_eq, hK_dr hne_dr]
  refine ⟨R₀, hR₀_pos, hDR_half, hADMM_half, fun w hw ↦ ?_⟩
  let x : ℕ → Euc n := fun k ↦ γ_admm⁻¹ • w k
  have hx : ∀ k : ℕ, x (k + 1) = F_dr (x k) := fun k ↦ by
    dsimp only [x]; rw [hw k]
    change γ_admm⁻¹ • F_admm (w k) = F_dr (γ_admm⁻¹ • w k)
    rw [hrel (w k), inv_smul_smul₀ hγ.ne']
  obtain ⟨xBar, hxBar, htend, hxBar_mem, hxBar_min, _, _, _⟩ := hIter x hx
  let wBar : Euc n := γ_admm • xBar
  have hwBar_fix : wBar ∈ fixSet F_admm := (hfix_equiv wBar).mpr <| by
    dsimp only [wBar]; rwa [inv_smul_smul₀ hγ.ne']
  have hw_tend : Tendsto w atTop (𝓝 wBar) := by
    have heq_w : w = fun k ↦ γ_admm • x k := funext fun k ↦ by simp [x, hγ.ne']
    rw [heq_w]; exact tendsto_const_nhds.smul htend
  have hw_step : ∀ R' ∈ Set.Ioc 0 (γ_admm * R₀), ∀ k : ℕ,
      Metric.infDist (w k) (fixSet F_admm) ≤ R' →
        Metric.infDist (w (k + 1)) (fixSet F_admm) ≤
          (1 / 2 : ℝ) * Metric.infDist (w k) (fixSet F_admm) := fun R' hR' k hkR ↦ by
    rw [hw k]; exact (hADMM_half R' hR').2.1.2.2.2 (w k) hkR
  obtain ⟨K₁, hK₁⟩ := tendsto_eventually_infDist_le hwBar_fix hw_tend (mul_pos hγ hR₀_pos)
  refine ⟨wBar, hwBar_fix, hw_tend, by simpa [wBar, hγ.ne'] using hxBar_mem,
    by simpa [wBar, hγ.ne'] using hxBar_min, hw_step, K₁,
    fun k hk ↦ hw_step (γ_admm * R₀) ⟨mul_pos hγ hR₀_pos, le_rfl⟩ k (hK₁ k hk)⟩

end Papers.arxiv_2510_27540
