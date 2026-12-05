module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cooper, Zhibin Du, "Determinants of
   Steiner Distance Hypermatrices", arXiv:2505.10501 (v1), https://arxiv.org/abs/2505.10501.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedTreePoset
public import PaperLib.Combinatorics.SimpleGraph.SteinerHypermatrixSign
public import PaperLib.LinearAlgebra.Multilinear.HyperdeterminantCongruence
public import PaperLib.LinearAlgebra.Multilinear.HypermatrixMultilinear
public import PaperLib.RingTheory.MvPolynomial.WaringRank.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Definitions for Steiner Distance Hypermatrices on Trees (`arXiv:2505.10501v1`)

This module introduces the paper-specific definitions, coordinate matrices, near-diagonal model
hypermatrices, and reflection/twisted operators studied by Cooper & Du (`arXiv:2505.10501v1`),
isolated inside `namespace Papers.arxiv_2505_10501` on canonical `SimpleGraph`, `Hypermatrix`,
`Matrix`, `Submodule`, and `MvPolynomial` carriers.

## Main declarations

- `Papers.arxiv_2505_10501.allOnesVec`, `Papers.arxiv_2505_10501.zeroSumSubmodule`:
  the all-ones vector `J : V → ℝ` and zero-sum hyperplane `ℋ_V = {c : V → ℝ | c ⬝ᵥ J = 0}`.
- `Papers.arxiv_2505_10501.IsConditionallyNegDef`,
  `Papers.arxiv_2505_10501.IsConditionallyStrictNegDef`: conditional (strict) negative
  definiteness on `zeroSumSubmodule V`.
- `Papers.arxiv_2505_10501.edgeChild`, `Papers.arxiv_2505_10501.cutSet`,
  `Papers.arxiv_2505_10501.cutIndicator`, `Papers.arxiv_2505_10501.centeredCutVec`,
  `Papers.arxiv_2505_10501.cutCoordMatrix`, `Papers.arxiv_2505_10501.augCutCoordMatrix`,
  `Papers.arxiv_2505_10501.rootedCompCutCoordMatrix`,
  `Papers.arxiv_2505_10501.augIncidenceMatrix`: rooted tree cut indicators, centered cut vectors,
  coordinate matrices `P_T` and `P'_T`, and explicit incidence inverse `X`.
- `Papers.arxiv_2505_10501.nearDiagOffHypermatrix`,
  `Papers.arxiv_2505_10501.nearDiagIdentityHypermatrix`,
  `Papers.arxiv_2505_10501.nearDiagModelHypermatrix`: near-diagonal model hypermatrices `U` and
  `𝕀_{n-1}^k ⊕ [0]`.
- `Papers.arxiv_2505_10501.allOnesMatrix`, `Papers.arxiv_2505_10501.reflectionAllOnesMatrix`,
  `Papers.arxiv_2505_10501.steinerDistMatrix`, `Papers.arxiv_2505_10501.twistedDistMatrix`,
  `Papers.arxiv_2505_10501.symTwistedDistMatrix`, `Papers.arxiv_2505_10501.quarticTwistC1`,
  `Papers.arxiv_2505_10501.quarticTwistC3`: reflection matrix `A = (2 / |V|) J_V - I_V` and
  order-`2` / order-`4` twisted distance operators.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2505.10501v1`):
- Lines 67, 126–132, 165–171: `allOnesVec`, `zeroSumSubmodule`,
  `IsConditionallyNegDef`, `IsConditionallyStrictNegDef`, `cutSet`, `cutIndicator`,
  `centeredCutVec`, `cutCoordMatrix`, `augCutCoordMatrix`, `augIncidenceMatrix`.
- Lines 205–218:
  `rootedCompCutCoordMatrix`, `nearDiagOffHypermatrix`, `nearDiagIdentityHypermatrix`,
  `nearDiagModelHypermatrix`.
- Lines 304–325, 368–375: `allOnesMatrix`, `reflectionAllOnesMatrix`,
  `steinerDistMatrix`, `twistedDistMatrix`, `symTwistedDistMatrix`, `quarticTwistC1`,
  `quarticTwistC3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_10501

open SimpleGraph

/-! ### 1. All-Ones Vector, Zero-Sum Hyperplane, and Conditional Negative Definiteness -/

/-- The all-ones vector `J : V → ℝ` sending every vertex to `1`. -/
def allOnesVec (V : Type*) : V → ℝ := fun _ ↦ 1

theorem allOnesVec_def (V : Type*) : allOnesVec V = fun _ ↦ (1 : ℝ) := by rfl

@[simp]
theorem allOnesVec_apply {V : Type*} (v : V) : allOnesVec V v = 1 := by rfl

@[simp]
theorem dotProduct_allOnesVec {V : Type*} [Fintype V] (c : V → ℝ) :
    c ⬝ᵥ allOnesVec V = ∑ v : V, c v := by
  simp [dotProduct]

@[simp]
theorem allOnesVec_dotProduct {V : Type*} [Fintype V] (c : V → ℝ) :
    allOnesVec V ⬝ᵥ c = ∑ v : V, c v := by
  simp [dotProduct]

theorem dotProduct_allOnesVec_self (V : Type*) [Fintype V] :
    allOnesVec V ⬝ᵥ allOnesVec V = (Fintype.card V : ℝ) := by
  simp

/-- The zero-sum hyperplane `ℋ_V = {c : V → ℝ | c ⬝ᵥ J = 0}` orthogonal to `allOnesVec V`. -/
def zeroSumSubmodule (V : Type*) [Fintype V] : Submodule ℝ (V → ℝ) where
  carrier := {c : V → ℝ | c ⬝ᵥ allOnesVec V = 0}
  add_mem' {a b} ha hb := by
    change (a + b) ⬝ᵥ allOnesVec V = 0
    rw [add_dotProduct, ha, hb, add_zero]
  zero_mem' := zero_dotProduct _
  smul_mem' r {a} ha := by
    change (r • a) ⬝ᵥ allOnesVec V = 0
    rw [smul_dotProduct, ha, smul_zero]

@[simp]
theorem mem_zeroSumSubmodule_iff {V : Type*} [Fintype V] (c : V → ℝ) :
    c ∈ zeroSumSubmodule V ↔ ∑ v : V, c v = 0 := by
  change c ⬝ᵥ allOnesVec V = 0 ↔ _
  rw [dotProduct_allOnesVec]

/-- An order-`k` hypermatrix `A : Hypermatrix k V ℝ` is *conditionally negative definite* if
`A.eval c ≤ 0` for all `c ≠ 0` in `zeroSumSubmodule V`. -/
def IsConditionallyNegDef {k : ℕ} {V : Type*} [Fintype V] (A : Hypermatrix k V ℝ) : Prop :=
  ∀ c : V → ℝ, c ≠ 0 → c ∈ zeroSumSubmodule V → A.eval c ≤ 0

@[simp]
theorem isConditionallyNegDef_iff {k : ℕ} {V : Type*} [Fintype V] (A : Hypermatrix k V ℝ) :
    IsConditionallyNegDef A ↔
      ∀ c : V → ℝ, c ≠ 0 → c ∈ zeroSumSubmodule V → A.eval c ≤ 0 := by
  rfl

/-- An order-`k` hypermatrix `A : Hypermatrix k V ℝ` is *conditionally strictly negative definite*
if `A.eval c < 0` for all `c ≠ 0` in `zeroSumSubmodule V`. -/
def IsConditionallyStrictNegDef {k : ℕ} {V : Type*} [Fintype V] (A : Hypermatrix k V ℝ) : Prop :=
  ∀ c : V → ℝ, c ≠ 0 → c ∈ zeroSumSubmodule V → A.eval c < 0

@[simp]
theorem isConditionallyStrictNegDef_iff {k : ℕ} {V : Type*} [Fintype V] (A : Hypermatrix k V ℝ) :
    IsConditionallyStrictNegDef A ↔
      ∀ c : V → ℝ, c ≠ 0 → c ∈ zeroSumSubmodule V → A.eval c < 0 := by
  rfl

theorem IsConditionallyStrictNegDef.isConditionallyNegDef {k : ℕ} {V : Type*} [Fintype V]
    {A : Hypermatrix k V ℝ} (h : IsConditionallyStrictNegDef A) :
    IsConditionallyNegDef A :=
  fun c hc0 hc ↦ le_of_lt (h c hc0 hc)

/-! ### 2. Rooted Tree Cut Vectors and Coordinate Matrices (`P_T`, `P'_T`, `X`) -/

/-- Child endpoint `w ≠ r` of an edge `e : T.edgeFinset` with respect to root `r`. -/
noncomputable def edgeChild {V : Type*} {T : SimpleGraph V} [Fintype T.edgeSet]
    (hT : T.IsTree) (r : V) (e : T.edgeFinset) : {w : V // w ≠ r} :=
  (hT.treeParentEdgeEquiv r).symm e

theorem edgeChild_def {V : Type*} {T : SimpleGraph V} [Fintype T.edgeSet]
    (hT : T.IsTree) (r : V) (e : T.edgeFinset) :
    edgeChild hT r e = (hT.treeParentEdgeEquiv r).symm e := by rfl

@[simp]
theorem treeParentEdgeEquiv_edgeChild {V : Type*} {T : SimpleGraph V} [Fintype T.edgeSet]
    (hT : T.IsTree) (r : V) (e : T.edgeFinset) :
    hT.treeParentEdgeEquiv r (edgeChild hT r e) = e :=
  (hT.treeParentEdgeEquiv r).apply_symm_apply e

@[simp]
theorem edgeChild_treeParentEdgeEquiv {V : Type*} {T : SimpleGraph V} [Fintype T.edgeSet]
    (hT : T.IsTree) (r : V) (w : {w : V // w ≠ r}) :
    edgeChild hT r (hT.treeParentEdgeEquiv r w) = w :=
  (hT.treeParentEdgeEquiv r).symm_apply_apply w

/-- Chosen component `A(e) = T.edgeSide w (hT.treeParent r w)` of `T - e` not containing the root
`r`, where `w = edgeChild hT r e`. -/
noncomputable def cutSet {V : Type*} [Fintype V] {T : SimpleGraph V} [Fintype T.edgeSet]
    (hT : T.IsTree) (r : V) (e : T.edgeFinset) : Finset V :=
  T.edgeSide (edgeChild hT r e).1 (hT.treeParent r (edgeChild hT r e).1)

theorem cutSet_def {V : Type*} [Fintype V] {T : SimpleGraph V} [Fintype T.edgeSet]
    (hT : T.IsTree) (r : V) (e : T.edgeFinset) :
    cutSet hT r e = T.edgeSide (edgeChild hT r e).1 (hT.treeParent r (edgeChild hT r e).1) := by
  rfl

@[simp]
theorem cutSet_treeParentEdgeEquiv {V : Type*} [Fintype V] {T : SimpleGraph V} [Fintype T.edgeSet]
    (hT : T.IsTree) (r : V) (w : {w : V // w ≠ r}) :
    cutSet hT r (hT.treeParentEdgeEquiv r w) = T.edgeSide w.1 (hT.treeParent r w.1) := by
  simp [cutSet_def]

/-- `{0, 1}`-valued cut indicator vector `a_e : V → ℝ` of `cutSet hT r e`. -/
noncomputable def cutIndicator {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [Fintype T.edgeSet] (hT : T.IsTree) (r : V) (e : T.edgeFinset) : V → ℝ :=
  fun v ↦ if v ∈ cutSet hT r e then 1 else 0

theorem cutIndicator_def {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [Fintype T.edgeSet] (hT : T.IsTree) (r : V) (e : T.edgeFinset) :
    cutIndicator hT r e = fun v ↦ if v ∈ cutSet hT r e then 1 else 0 := by rfl

@[simp]
theorem cutIndicator_apply {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [Fintype T.edgeSet] (hT : T.IsTree) (r : V) (e : T.edgeFinset) (v : V) :
    cutIndicator hT r e v = if v ∈ cutSet hT r e then 1 else 0 := by rfl

@[simp]
theorem dotProduct_cutIndicator {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [Fintype T.edgeSet] (hT : T.IsTree) (r : V) (e : T.edgeFinset) (c : V → ℝ) :
    c ⬝ᵥ cutIndicator hT r e = ∑ v ∈ cutSet hT r e, c v := by
  simp [dotProduct, cutIndicator_apply, Finset.sum_ite_mem]

/-- Centered cut vector `a'_e = a_e - (|A(e)| / |V|) • J` in `zeroSumSubmodule V`. -/
noncomputable def centeredCutVec {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [Fintype T.edgeSet] (hT : T.IsTree) (r : V) (e : T.edgeFinset) : V → ℝ :=
  cutIndicator hT r e - ((cutSet hT r e).card / (Fintype.card V : ℝ)) • allOnesVec V

theorem centeredCutVec_def {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [Fintype T.edgeSet] (hT : T.IsTree) (r : V) (e : T.edgeFinset) :
    centeredCutVec hT r e =
      cutIndicator hT r e - ((cutSet hT r e).card / (Fintype.card V : ℝ)) • allOnesVec V := by
  rfl

@[simp]
theorem centeredCutVec_apply {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [Fintype T.edgeSet] (hT : T.IsTree) (r : V) (e : T.edgeFinset) (v : V) :
    centeredCutVec hT r e v =
      (if v ∈ cutSet hT r e then (1 : ℝ) else 0) -
        (cutSet hT r e).card / (Fintype.card V : ℝ) := by
  simp [centeredCutVec_def]

/-- The `T.edgeFinset × V` coordinate matrix `P_T` whose `e`-th row is `(a'_e)^T`. -/
noncomputable def cutCoordMatrix {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [Fintype T.edgeSet] (hT : T.IsTree) (r : V) : Matrix T.edgeFinset V ℝ :=
  Matrix.of fun e v ↦ centeredCutVec hT r e v

theorem cutCoordMatrix_def {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [Fintype T.edgeSet] (hT : T.IsTree) (r : V) :
    cutCoordMatrix hT r = Matrix.of fun e v ↦ centeredCutVec hT r e v := by rfl

@[simp]
theorem cutCoordMatrix_apply {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [Fintype T.edgeSet] (hT : T.IsTree) (r : V) (e : T.edgeFinset) (v : V) :
    cutCoordMatrix hT r e v = centeredCutVec hT r e v := by rfl

/-- The `V × V` augmented coordinate matrix `P'_T` indexed on rows by `V`, having rows `(a'_e)^T`
for non-root vertices `u ≠ r` (`A(e)` = descendant component not containing `r`) and row `J^T` at
`r`. -/
noncomputable def augCutCoordMatrix {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [Fintype T.edgeSet] (hT : T.IsTree) (r : V) : Matrix V V ℝ :=
  Matrix.of fun u v ↦
    if hu : u = r then 1
    else centeredCutVec hT r (hT.treeParentEdgeEquiv r ⟨u, hu⟩) v

theorem augCutCoordMatrix_def {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [Fintype T.edgeSet] (hT : T.IsTree) (r : V) :
    augCutCoordMatrix hT r = Matrix.of fun u v ↦
      if hu : u = r then 1
      else centeredCutVec hT r (hT.treeParentEdgeEquiv r ⟨u, hu⟩) v := by rfl

@[simp]
theorem augCutCoordMatrix_apply_root {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [Fintype T.edgeSet] (hT : T.IsTree) (r v : V) :
    augCutCoordMatrix hT r r v = 1 := by
  simp [augCutCoordMatrix_def]

theorem augCutCoordMatrix_apply_ne_root {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree) {r u : V} (hu : u ≠ r) (v : V) :
    augCutCoordMatrix hT r u v =
      centeredCutVec hT r (hT.treeParentEdgeEquiv r ⟨u, hu⟩) v := by
  rw [augCutCoordMatrix_def, Matrix.of_apply, dite_eq_right_of_eq_false (eq_false hu)]

/-- Augmented coordinate matrix using the root-containing cut component `(cutSet hT r e)ᶜ`,
satisfying `rootedCompCutCoordMatrix hT r *ᵥ c = -(Z *ᵥ c)` on `zeroSumSubmodule V`. -/
noncomputable def rootedCompCutCoordMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree) (r : V) : Matrix V V ℝ :=
  Matrix.of fun u v ↦
    if hu : u = r then 1
    else -centeredCutVec hT r (hT.treeParentEdgeEquiv r ⟨u, hu⟩) v

theorem rootedCompCutCoordMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree) (r : V) :
    rootedCompCutCoordMatrix hT r = Matrix.of fun u v ↦
      if hu : u = r then 1
      else -centeredCutVec hT r (hT.treeParentEdgeEquiv r ⟨u, hu⟩) v := by rfl

@[simp]
theorem rootedCompCutCoordMatrix_apply_root {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree) (r v : V) :
    rootedCompCutCoordMatrix hT r r v = 1 := by
  simp [rootedCompCutCoordMatrix_def]

theorem rootedCompCutCoordMatrix_apply_ne_root {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree) {r u : V} (hu : u ≠ r) (v : V) :
    rootedCompCutCoordMatrix hT r u v =
      -centeredCutVec hT r (hT.treeParentEdgeEquiv r ⟨u, hu⟩) v := by
  rw [rootedCompCutCoordMatrix_def, Matrix.of_apply, dite_eq_right_of_eq_false (eq_false hu)]

/-- Explicit inverse matrix `X = (P'_T)⁻¹`: for each non-root column `w ≠ r` (corresponding to
edge `e = {p, w}` with `w ∈ A(e)` and `p ∈ B(e)`), entry `+1` at `w`, `-1` at
`p = hT.treeParent r w`, and `0` elsewhere; for column `r`, constant entry `1 / |V|`. -/
noncomputable def augIncidenceMatrix {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) : Matrix V V ℝ :=
  Matrix.of fun v u ↦
    if u = r then (1 : ℝ) / (Fintype.card V : ℝ)
    else if v = u then 1
    else if v = hT.treeParent r u then -1
    else 0

theorem augIncidenceMatrix_def {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) :
    augIncidenceMatrix hT r = Matrix.of fun v u ↦
      if u = r then (1 : ℝ) / (Fintype.card V : ℝ)
      else if v = u then 1
      else if v = hT.treeParent r u then -1
      else 0 := by rfl

@[simp]
theorem augIncidenceMatrix_apply_root {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (r v : V) :
    augIncidenceMatrix hT r v r = (1 : ℝ) / (Fintype.card V : ℝ) := by
  simp [augIncidenceMatrix_def]

theorem augIncidenceMatrix_apply_ne_root {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {r u : V} (hu : u ≠ r) (v : V) :
    augIncidenceMatrix hT r v u =
      if v = u then 1 else if v = hT.treeParent r u then -1 else 0 := by
  rw [augIncidenceMatrix_def, Matrix.of_apply, ite_eq_right hu]

/-! ### 3. Near-Diagonal Model Hypermatrices (`U`, `𝕀_{n-1}^k ⊕ [0]`) -/

/-- Off-diagonal model hypermatrix `U` on a vertex type `V` with designated root `r : V`: for
`m : Fin k → V`, let `S = {j | m j ≠ r}`. If `1 ≤ |S| ≤ k - 1` and all `m j` for `j ∈ S` equal a
single non-root vertex `w ≠ r`, then `U m = (-1)^{|S| - 1}`; otherwise `U m = 0`. -/
def nearDiagOffHypermatrix {V : Type*} [DecidableEq V] (k : ℕ) (r : V) : Hypermatrix k V ℝ :=
  fun m ↦
    let S := Finset.univ.filter fun j : Fin k ↦ m j ≠ r
    if S.Nonempty ∧ S.card < k ∧ ∀ j₁ ∈ S, ∀ j₂ ∈ S, m j₁ = m j₂ then
      (-1 : ℝ) ^ (S.card - 1)
    else 0

theorem nearDiagOffHypermatrix_def {V : Type*} [DecidableEq V] (k : ℕ) (r : V) :
    nearDiagOffHypermatrix k r = fun m ↦
      let S := Finset.univ.filter fun j : Fin k ↦ m j ≠ r
      if S.Nonempty ∧ S.card < k ∧ ∀ j₁ ∈ S, ∀ j₂ ∈ S, m j₁ = m j₂ then
        (-1 : ℝ) ^ (S.card - 1)
      else 0 := by rfl

@[simp]
theorem nearDiagOffHypermatrix_apply {V : Type*} [DecidableEq V] (k : ℕ) (r : V)
    (m : Fin k → V) :
    nearDiagOffHypermatrix k r m =
      if (Finset.univ.filter fun j : Fin k ↦ m j ≠ r).Nonempty ∧
          (Finset.univ.filter fun j : Fin k ↦ m j ≠ r).card < k ∧
          ∀ j₁ ∈ Finset.univ.filter (fun j : Fin k ↦ m j ≠ r),
            ∀ j₂ ∈ Finset.univ.filter (fun j : Fin k ↦ m j ≠ r), m j₁ = m j₂ then
        (-1 : ℝ) ^ ((Finset.univ.filter fun j : Fin k ↦ m j ≠ r).card - 1)
      else 0 := by
  simp [nearDiagOffHypermatrix_def]

/-- Padded identity hypermatrix `𝕀_{n-1}^k ⊕ [0]` on `V` with root `r : V`: entry `1` on constant
tuples `(w, …, w)` with `w ≠ r`, and `0` elsewhere. -/
def nearDiagIdentityHypermatrix {V : Type*} [DecidableEq V] (k : ℕ) (r : V) : Hypermatrix k V ℝ :=
  Hypermatrix.diagonalTensor k (fun v : V ↦ if v = r then (0 : ℝ) else 1)

theorem nearDiagIdentityHypermatrix_def {V : Type*} [DecidableEq V] (k : ℕ) (r : V) :
    nearDiagIdentityHypermatrix k r =
      Hypermatrix.diagonalTensor k (fun v : V ↦ if v = r then (0 : ℝ) else 1) := by rfl

@[simp]
theorem nearDiagIdentityHypermatrix_apply_of_pos {V : Type*} [DecidableEq V] {k : ℕ} (hk : 0 < k)
    (r : V) (m : Fin k → V) :
    nearDiagIdentityHypermatrix k r m =
      if ∀ j : Fin k, m j = m ⟨0, hk⟩ then (if m ⟨0, hk⟩ = r then 0 else 1) else 0 := by
  rw [nearDiagIdentityHypermatrix_def, Hypermatrix.diagonalTensor_apply_of_pos hk]

/-- Parity-dependent near-diagonal model hypermatrix: `U - 2 • (𝕀_{n-1}^k ⊕ [0])` when `k` is
even, and `U` when `k` is odd. -/
def nearDiagModelHypermatrix {V : Type*} [DecidableEq V] (k : ℕ) (r : V) : Hypermatrix k V ℝ :=
  if Even k then nearDiagOffHypermatrix k r - (2 : ℝ) • nearDiagIdentityHypermatrix k r
  else nearDiagOffHypermatrix k r

theorem nearDiagModelHypermatrix_def {V : Type*} [DecidableEq V] (k : ℕ) (r : V) :
    nearDiagModelHypermatrix k r =
      if Even k then nearDiagOffHypermatrix k r - (2 : ℝ) • nearDiagIdentityHypermatrix k r
      else nearDiagOffHypermatrix k r := by rfl

@[simp]
theorem nearDiagModelHypermatrix_of_even {V : Type*} [DecidableEq V] {k : ℕ} (hk : Even k)
    (r : V) :
    nearDiagModelHypermatrix k r =
      nearDiagOffHypermatrix k r - (2 : ℝ) • nearDiagIdentityHypermatrix k r := by
  rw [nearDiagModelHypermatrix_def, ite_eq_left hk]

@[simp]
theorem nearDiagModelHypermatrix_of_odd {V : Type*} [DecidableEq V] {k : ℕ} (hk : Odd k)
    (r : V) :
    nearDiagModelHypermatrix k r = nearDiagOffHypermatrix k r := by
  rw [nearDiagModelHypermatrix_def, ite_eq_right (Nat.not_even_iff_odd.mpr hk)]

/-! ### 4. All-Ones Reflection Matrix and Twisted Distance Forms -/

/-- All-ones matrix `J_V : Matrix V V ℝ` with every entry equal to `1`. -/
def allOnesMatrix (V : Type*) : Matrix V V ℝ := Matrix.of fun _ _ ↦ 1

theorem allOnesMatrix_def (V : Type*) : allOnesMatrix V = Matrix.of fun _ _ ↦ (1 : ℝ) := by rfl

@[simp]
theorem allOnesMatrix_apply {V : Type*} (u v : V) : allOnesMatrix V u v = 1 := by rfl

/-- Reflection matrix `A = (2 / |V|) • J_V - I_V` across `ℝ ∙ allOnesVec V` negating `ℋ_V`. -/
noncomputable def reflectionAllOnesMatrix (V : Type*) [Fintype V] [DecidableEq V] : Matrix V V ℝ :=
  ((2 : ℝ) / (Fintype.card V : ℝ)) • allOnesMatrix V - 1

theorem reflectionAllOnesMatrix_def (V : Type*) [Fintype V] [DecidableEq V] :
    reflectionAllOnesMatrix V = ((2 : ℝ) / (Fintype.card V : ℝ)) • allOnesMatrix V - 1 := by rfl

@[simp]
theorem reflectionAllOnesMatrix_apply {V : Type*} [Fintype V] [DecidableEq V] (u v : V) :
    reflectionAllOnesMatrix V u v =
      (2 : ℝ) / (Fintype.card V : ℝ) - if u = v then 1 else 0 := by
  simp [reflectionAllOnesMatrix_def, Matrix.one_apply]

/-- Distance matrix `M : Matrix V V ℝ` of a graph `G`, matching `G.steinerHypermatrix 2` at
`![u, v]`. -/
noncomputable def steinerDistMatrix {V : Type*} (G : SimpleGraph V) : Matrix V V ℝ :=
  Matrix.of fun u v ↦ (G.steinerHypermatrix 2 : Hypermatrix 2 V ℝ) ![u, v]

theorem steinerDistMatrix_def {V : Type*} (G : SimpleGraph V) :
    steinerDistMatrix G =
      Matrix.of fun u v ↦ (G.steinerHypermatrix 2 : Hypermatrix 2 V ℝ) ![u, v] := by rfl

@[simp]
theorem steinerDistMatrix_apply {V : Type*} (G : SimpleGraph V) (u v : V) :
    steinerDistMatrix G u v = (G.steinerHypermatrix 2 : Hypermatrix 2 V ℝ) ![u, v] := by rfl

/-- Twisted distance matrix `C = M * A`. -/
noncomputable def twistedDistMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Matrix V V ℝ :=
  steinerDistMatrix G * reflectionAllOnesMatrix V

theorem twistedDistMatrix_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    twistedDistMatrix G = steinerDistMatrix G * reflectionAllOnesMatrix V := by rfl

/-- Symmetrized twisted distance matrix `D = M * A + A * M`. -/
noncomputable def symTwistedDistMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Matrix V V ℝ :=
  steinerDistMatrix G * reflectionAllOnesMatrix V +
    reflectionAllOnesMatrix V * steinerDistMatrix G

theorem symTwistedDistMatrix_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    symTwistedDistMatrix G =
      steinerDistMatrix G * reflectionAllOnesMatrix V +
        reflectionAllOnesMatrix V * steinerDistMatrix G := by rfl

/-- Order-`4` twisted Steiner hypermatrix `C_1 = M(·, ·, ·, A ·)`, contracting index `3 : Fin 4`
against `reflectionAllOnesMatrix V`. -/
noncomputable def quarticTwistC1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Hypermatrix 4 V ℝ :=
  fun m ↦ ∑ v : V,
    (G.steinerHypermatrix 4 : Hypermatrix 4 V ℝ) (Function.update m 3 v) *
      reflectionAllOnesMatrix V v (m 3)

theorem quarticTwistC1_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    quarticTwistC1 G = fun m ↦ ∑ v : V,
      (G.steinerHypermatrix 4 : Hypermatrix 4 V ℝ) (Function.update m 3 v) *
        reflectionAllOnesMatrix V v (m 3) := by rfl

@[simp]
theorem quarticTwistC1_apply {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (m : Fin 4 → V) :
    quarticTwistC1 G m = ∑ v : V,
      (G.steinerHypermatrix 4 : Hypermatrix 4 V ℝ) (Function.update m 3 v) *
        reflectionAllOnesMatrix V v (m 3) := by rfl

/-- Order-`4` twisted Steiner hypermatrix `C_3 = M(·, A ·, A ·, A ·)`, contracting indices
`1, 2, 3 : Fin 4` against `reflectionAllOnesMatrix V`. -/
noncomputable def quarticTwistC3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Hypermatrix 4 V ℝ :=
  fun m ↦ ∑ v₁ : V, ∑ v₂ : V, ∑ v₃ : V,
    (G.steinerHypermatrix 4 : Hypermatrix 4 V ℝ) ![m 0, v₁, v₂, v₃] *
      (reflectionAllOnesMatrix V v₁ (m 1) * reflectionAllOnesMatrix V v₂ (m 2) *
        reflectionAllOnesMatrix V v₃ (m 3))

theorem quarticTwistC3_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    quarticTwistC3 G = fun m ↦ ∑ v₁ : V, ∑ v₂ : V, ∑ v₃ : V,
      (G.steinerHypermatrix 4 : Hypermatrix 4 V ℝ) ![m 0, v₁, v₂, v₃] *
        (reflectionAllOnesMatrix V v₁ (m 1) * reflectionAllOnesMatrix V v₂ (m 2) *
          reflectionAllOnesMatrix V v₃ (m 3)) := by rfl

@[simp]
theorem quarticTwistC3_apply {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (m : Fin 4 → V) :
    quarticTwistC3 G m = ∑ v₁ : V, ∑ v₂ : V, ∑ v₃ : V,
      (G.steinerHypermatrix 4 : Hypermatrix 4 V ℝ) ![m 0, v₁, v₂, v₃] *
        (reflectionAllOnesMatrix V v₁ (m 1) * reflectionAllOnesMatrix V v₂ (m 2) *
          reflectionAllOnesMatrix V v₃ (m 3)) := by rfl

end Papers.arxiv_2505_10501
