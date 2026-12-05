module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kosio Beshkov, "A Quotient Homology Theory
   of Representation in Neural Networks", arXiv:2502.01360 (v4),
   https://arxiv.org/abs/2502.01360. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.MixedPolyhedron
public import Papers.arxiv_2502_01360.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Residual Neural Network Polyhedral and Overlap Decompositions

Formalization of the residual neural network proposition in `arXiv:2502.01360v4`
(`main.tex:715-737`), built on `Defs.lean` and
`PaperLib.Geometry.Convex.MixedPolyhedron`:

- **Residual neural networks (`ResNetParams`, `evalResNet`)**: layerwise maps
  `x_{l+1} = ReLU(W_l x_l + b_l) + M_l x_l` with continuity (`continuous_evalResNet`).
- **Branch codewords and polyhedral decomposition**: `resnetBranchCodeword`,
  `resnetGlobalCodeword`, `resnetCodewordSet`, `resnetPolyhedralDecomposition`, covering
  (`iUnion_resnetCodewordSet`), and disjointness (`pairwise_disjoint_resnetCodewordSet`).
- **Piecewise-affine representation, left matrix products, and convexity**:
  `resnetAffineMap`, `resnetProductMatrix`, `evalResNet_eq_resnetAffineMap`,
  `resnetAffineMap_zeroBias_eq_mulVec`, `evalResNet_zeroBias_eq_mulVec`,
  `isMixedPolyhedron_resnetCodewordSet_univ`, `convex_resnetCodewordSet_univ`, and
  `convex_resnetCodewordSet`.
- **Overlap and rank decompositions, LP feasibility, and concrete witnesses**:
  `resnetOverlapDecomposition`, `resnetOverlapSetoid`, `resnetRankDecomposition`,
  `resnet_two_sources_repaired`, `resnet_two_sources_partition_repaired`,
  `resnet_lp_feasibility_iff_mem_image`, `resnet_overlap_nonvacuous`, and
  `resnet_bias_affects_overlap_witness`.

## Source correspondence

Compiled `main.tex`:
- Appendix C.2 (`Proposition C.4`, `main.tex:715-737`): ResNet evaluation (`evalResNet`),
  piecewise-affine left matrix product (`resnetAffineMap`, `resnetProductMatrix`,
  `evalResNet_eq_resnetAffineMap`, `evalResNet_zeroBias_eq_mulVec`), and well-definedness of
  `resnetOverlapDecomposition` and `resnetOverlapSetoid`.

## Source notes

- The proof sketch in `main.tex:721` states that biases `b_l` can be ignored as they do not impact
  the presence of overlaps. Theorem `resnet_bias_affects_overlap_witness` demonstrates that
  changing only `b_l` can turn an injective ResNet with trivial overlap decomposition into one
  with a nonempty overlap decomposition.
-/

public section

noncomputable section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2502_01360

/-! ### 1. Residual Neural Networks and Continuity -/

/-- Parameter tuples `(W_i, b_i, M_i)` for a depth-`L` residual neural network with layer widths
`width : Fin (L + 1) → ℕ`, implementing `x_{i+1} = ReLU(W_i x_i + b_i) + M_i x_i`
(`main.tex:716`). Declared as an `abbrev` so projections `(θ i).1`, `(θ i).2.1`, `(θ i).2.2`
and dependent types reduce directly to `width`. -/
abbrev ResNetParams {L : ℕ} (width : Fin (L + 1) → ℕ) : Type :=
  (i : Fin L) →
    Matrix (Fin (width i.succ)) (Fin (width i.castSucc)) ℝ ×
      ((Fin (width i.succ) → ℝ) ×
        Matrix (Fin (width i.succ)) (Fin (width i.castSucc)) ℝ)

/-- Prefix evaluation `Φ^l(x) = x_l` of a residual neural network with parameters `θ`
(`main.tex:716, 722`), recursively applying `x_{i+1} = ReLU(W_i x_i + b_i) + M_i x_i` at every
layer `i : Fin L`. -/
def evalResNet {L : ℕ} (width : Fin (L + 1) → ℕ) (θ : ResNetParams width)
    (x : Fin (width 0) → ℝ) : (l : Fin (L + 1)) → Fin (width l) → ℝ :=
  Fin.induction x fun i prev r ↦
    max 0 (((θ i).1 *ᵥ prev) r + (θ i).2.1 r) + ((θ i).2.2 *ᵥ prev) r

/-- At layer `0`, residual network evaluation returns the input vector `x`. -/
@[simp] theorem evalResNet_zero {L : ℕ} (width : Fin (L + 1) → ℕ) (θ : ResNetParams width)
    (x : Fin (width 0) → ℝ) :
    evalResNet width θ x 0 = x :=
  Fin.induction_zero ..

/-- Recursive step of residual network evaluation (`main.tex:716`):
`x_{i+1} = ReLU(W_i x_i + b_i) + M_i x_i`. -/
@[simp] theorem evalResNet_succ {L : ℕ} (width : Fin (L + 1) → ℕ) (θ : ResNetParams width)
    (x : Fin (width 0) → ℝ) (i : Fin L) :
    evalResNet width θ x i.succ = fun r ↦
      max 0 (((θ i).1 *ᵥ evalResNet width θ x i.castSucc) r + (θ i).2.1 r) +
        ((θ i).2.2 *ᵥ evalResNet width θ x i.castSucc) r :=
  Fin.induction_succ ..

/-- Every layer evaluation `x ↦ evalResNet width θ x l` of a residual neural network is
continuous. -/
theorem continuous_evalResNet {L : ℕ} (width : Fin (L + 1) → ℕ) (θ : ResNetParams width)
    (l : Fin (L + 1)) :
    Continuous fun x ↦ evalResNet width θ x l := by
  induction l using Fin.induction with
  | zero =>
    simp only [evalResNet_zero]
    exact continuous_id
  | succ i ih =>
    simp only [evalResNet_succ]
    refine continuous_pi fun r ↦ Continuous.add ?_ ?_
    · refine continuous_const.max (Continuous.add ?_ continuous_const)
      change Continuous fun x ↦ ∑ c, (θ i).1 r c * evalResNet width θ x i.castSucc c
      fun_prop
    · change Continuous fun x ↦ ∑ c, (θ i).2.2 r c * evalResNet width θ x i.castSucc c
      fun_prop

/-! ### 2. Branch Codewords and Polyhedral Decompositions -/

/-- ReLU branch activation codeword `c_i(x) = sign(W_i x_i + b_i) ∈ Bool^{n_{i+1}}` at layer
`i : Fin L` of a residual neural network. -/
def resnetBranchCodeword {L : ℕ} (width : Fin (L + 1) → ℕ) (θ : ResNetParams width)
    (i : Fin L) (x : Fin (width 0) → ℝ) : Fin (width i.succ) → Bool :=
  fun r ↦ codewordSign (((θ i).1 *ᵥ evalResNet width θ x i.castSucc) r + (θ i).2.1 r)

theorem resnetBranchCodeword_def {L : ℕ} (width : Fin (L + 1) → ℕ) (θ : ResNetParams width)
    (i : Fin L) (x : Fin (width 0) → ℝ) :
    resnetBranchCodeword width θ i x = fun r ↦
      codewordSign (((θ i).1 *ᵥ evalResNet width θ x i.castSucc) r + (θ i).2.1 r) := by rfl

@[simp] theorem resnetBranchCodeword_apply {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : ResNetParams width) (i : Fin L) (x : Fin (width 0) → ℝ)
    (r : Fin (width i.succ)) :
    resnetBranchCodeword width θ i x r =
      codewordSign (((θ i).1 *ᵥ evalResNet width θ x i.castSucc) r + (θ i).2.1 r) := by rfl

/-- Stacked ResNet global codeword vector `[c_0(x), ..., c_{l-1}(x)]` up to layer `l ≤ L`. -/
def resnetGlobalCodeword {L : ℕ} (width : Fin (L + 1) → ℕ) (θ : ResNetParams width)
    (l : ℕ) (hl : l ≤ L) (x : Fin (width 0) → ℝ) :
    (j : Fin l) → Fin (width ⟨j.val + 1, by omega⟩) → Bool :=
  fun j ↦ resnetBranchCodeword width θ ⟨j.val, by omega⟩ x

theorem resnetGlobalCodeword_def {L : ℕ} (width : Fin (L + 1) → ℕ) (θ : ResNetParams width)
    (l : ℕ) (hl : l ≤ L) (x : Fin (width 0) → ℝ) :
    resnetGlobalCodeword width θ l hl x =
      fun j : Fin l ↦ resnetBranchCodeword width θ ⟨j.val, by omega⟩ x := by rfl

@[simp] theorem resnetGlobalCodeword_apply {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : ResNetParams width) (l : ℕ) (hl : l ≤ L) (x : Fin (width 0) → ℝ) (j : Fin l) :
    resnetGlobalCodeword width θ l hl x j =
      resnetBranchCodeword width θ ⟨j.val, by omega⟩ x := by rfl

/-- Global codeword region `G^l_J|_R` for a residual neural network (`main.tex:722`). -/
def resnetCodewordSet {L : ℕ} (width : Fin (L + 1) → ℕ) (θ : ResNetParams width)
    (l : ℕ) (hl : l ≤ L) (R : Set (Fin (width 0) → ℝ))
    (J : (j : Fin l) → Fin (width ⟨j.val + 1, by omega⟩) → Bool) :
    Set (Fin (width 0) → ℝ) :=
  {x ∈ R | resnetGlobalCodeword width θ l hl x = J}

theorem resnetCodewordSet_def {L : ℕ} (width : Fin (L + 1) → ℕ) (θ : ResNetParams width)
    (l : ℕ) (hl : l ≤ L) (R : Set (Fin (width 0) → ℝ))
    (J : (j : Fin l) → Fin (width ⟨j.val + 1, by omega⟩) → Bool) :
    resnetCodewordSet width θ l hl R J =
      {x ∈ R | resnetGlobalCodeword width θ l hl x = J} := by rfl

@[simp] theorem mem_resnetCodewordSet_iff {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : ResNetParams width) (l : ℕ) (hl : l ≤ L) (R : Set (Fin (width 0) → ℝ))
    (J : (j : Fin l) → Fin (width ⟨j.val + 1, by omega⟩) → Bool)
    {x : Fin (width 0) → ℝ} :
    x ∈ resnetCodewordSet width θ l hl R J ↔
      x ∈ R ∧ resnetGlobalCodeword width θ l hl x = J := by rfl

/-- Polyhedral decomposition `G^l|_R` of a residual neural network (`main.tex:722-736`). -/
def resnetPolyhedralDecomposition {L : ℕ} (width : Fin (L + 1) → ℕ) (θ : ResNetParams width)
    (l : ℕ) (hl : l ≤ L) (R : Set (Fin (width 0) → ℝ)) :
    Set (Set (Fin (width 0) → ℝ)) :=
  Set.range (resnetCodewordSet width θ l hl R)

theorem resnetPolyhedralDecomposition_def {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : ResNetParams width) (l : ℕ) (hl : l ≤ L) (R : Set (Fin (width 0) → ℝ)) :
    resnetPolyhedralDecomposition width θ l hl R =
      Set.range (resnetCodewordSet width θ l hl R) := by rfl

@[simp] theorem mem_resnetPolyhedralDecomposition_iff {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : ResNetParams width) (l : ℕ) (hl : l ≤ L) (R : Set (Fin (width 0) → ℝ))
    {S : Set (Fin (width 0) → ℝ)} :
    S ∈ resnetPolyhedralDecomposition width θ l hl R ↔
      ∃ J, resnetCodewordSet width θ l hl R J = S := by
  rw [resnetPolyhedralDecomposition_def, Set.mem_range]

/-- The ResNet codeword regions `G^l_J|_R` cover `R`. -/
theorem iUnion_resnetCodewordSet {L : ℕ} (width : Fin (L + 1) → ℕ) (θ : ResNetParams width)
    (l : ℕ) (hl : l ≤ L) (R : Set (Fin (width 0) → ℝ)) :
    (⋃ J, resnetCodewordSet width θ l hl R J) = R := by
  ext x
  simp only [mem_iUnion, mem_resnetCodewordSet_iff]
  exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨resnetGlobalCodeword width θ l hl x, hx, rfl⟩⟩

/-- Distinct ResNet global codewords define pairwise disjoint regions. -/
theorem pairwise_disjoint_resnetCodewordSet {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : ResNetParams width) (l : ℕ) (hl : l ≤ L) (R : Set (Fin (width 0) → ℝ)) :
    Pairwise (Function.onFun Disjoint (resnetCodewordSet width θ l hl R)) := by
  intro J₁ J₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_resnetCodewordSet_iff] at hx₁ hx₂
  exact hne (hx₁.2.symm.trans hx₂.2)

/-! ### 3. Affine Map Representation, Left Matrix Product, and Convexity -/

/-- Exact continuous affine map `Φ^l_J : ℝ^{n₀} →ᴬ[ℝ] ℝ^{n_l}` on the ResNet codeword region
`G^l_J`, composing `z ↦ (diagBool(J_k) * W_k + M_k) *ᵥ z + diagBool(J_k) *ᵥ b_k` across stages
`k = 0, ..., l - 1` (`main.tex:724-736`). -/
def resnetAffineMap {L : ℕ} (width : Fin (L + 1) → ℕ) (θ : ResNetParams width) :
    (l : ℕ) → (hl : l ≤ L) →
    ((j : Fin l) → Fin (width ⟨j.val + 1, by omega⟩) → Bool) →
    ((Fin (width 0) → ℝ) →ᴬ[ℝ] (Fin (width ⟨l, by omega⟩) → ℝ))
  | 0, _, _ => ContinuousAffineMap.id ℝ (Fin (width 0) → ℝ)
  | l + 1, hl, J =>
    let prev := resnetAffineMap width θ l (by omega) fun j ↦ J j.castSucc
    let i : Fin L := ⟨l, by omega⟩
    let Q : Matrix (Fin (width i.succ)) (Fin (width i.succ)) ℝ :=
      diagBool (J ⟨l, Nat.lt_succ_self l⟩)
    let W : Matrix (Fin (width i.succ)) (Fin (width i.castSucc)) ℝ := (θ i).1
    let b : Fin (width i.succ) → ℝ := (θ i).2.1
    let M : Matrix (Fin (width i.succ)) (Fin (width i.castSucc)) ℝ := (θ i).2.2
    let stepLin : (Fin (width i.castSucc) → ℝ) →L[ℝ] (Fin (width i.succ) → ℝ) :=
      (Q * W + M).mulVecLin.toContinuousLinearMap
    let stepAff : (Fin (width i.castSucc) → ℝ) →ᴬ[ℝ] (Fin (width i.succ) → ℝ) :=
      stepLin.toContinuousAffineMap + ContinuousAffineMap.const ℝ _ (Q *ᵥ b)
    stepAff.comp prev

theorem resnetAffineMap_zero {L : ℕ} (width : Fin (L + 1) → ℕ) (θ : ResNetParams width)
    (hl : 0 ≤ L) (J) :
    resnetAffineMap width θ 0 hl J = ContinuousAffineMap.id ℝ (Fin (width 0) → ℝ) := by rfl

theorem resnetAffineMap_succ_apply {L : ℕ} (width : Fin (L + 1) → ℕ) (θ : ResNetParams width)
    (l : ℕ) (hl : l + 1 ≤ L)
    (J : (j : Fin (l + 1)) → Fin (width ⟨j.val + 1, by omega⟩) → Bool)
    (x : Fin (width 0) → ℝ) :
    resnetAffineMap width θ (l + 1) hl J x =
      (diagBool (J (Fin.last l)) :
          Matrix (Fin (width (⟨l, by omega⟩ : Fin L).succ))
            (Fin (width (⟨l, by omega⟩ : Fin L).succ)) ℝ) *ᵥ
        ((θ ⟨l, by omega⟩).1 *ᵥ
          resnetAffineMap width θ l (by omega) (fun j ↦ J j.castSucc) x +
          (θ ⟨l, by omega⟩).2.1) +
        (θ ⟨l, by omega⟩).2.2 *ᵥ
          resnetAffineMap width θ l (by omega) (fun j ↦ J j.castSucc) x := by
  let i : Fin L := ⟨l, by omega⟩
  let Q : Matrix (Fin (width i.succ)) (Fin (width i.succ)) ℝ :=
    diagBool (J ⟨l, Nat.lt_succ_self l⟩)
  let W : Matrix (Fin (width i.succ)) (Fin (width i.castSucc)) ℝ := (θ i).1
  let b : Fin (width i.succ) → ℝ := (θ i).2.1
  let M : Matrix (Fin (width i.succ)) (Fin (width i.castSucc)) ℝ := (θ i).2.2
  let prev := resnetAffineMap width θ l (by omega) (fun j ↦ J j.castSucc) x
  change (Q * W + M) *ᵥ prev + Q *ᵥ b = Q *ᵥ (W *ᵥ prev + b) + M *ᵥ prev
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add]
  abel

/-- Recursive left matrix product `∏_{k=1}^l (diagBool(J_k) * W_k + M_k)` (`main.tex:731, 736`),
giving the linear part of `resnetAffineMap` and the full map when biases vanish. -/
def resnetProductMatrix {L : ℕ} (width : Fin (L + 1) → ℕ) (θ : ResNetParams width) :
    (l : ℕ) → (hl : l ≤ L) →
    ((j : Fin l) → Fin (width ⟨j.val + 1, by omega⟩) → Bool) →
    Matrix (Fin (width ⟨l, by omega⟩)) (Fin (width 0)) ℝ
  | 0, _, _ => (1 : Matrix (Fin (width 0)) (Fin (width 0)) ℝ)
  | l + 1, hl, J =>
    let i : Fin L := ⟨l, by omega⟩
    let Q : Matrix (Fin (width i.succ)) (Fin (width i.succ)) ℝ :=
      diagBool (J ⟨l, Nat.lt_succ_self l⟩)
    let prev : Matrix (Fin (width i.castSucc)) (Fin (width 0)) ℝ :=
      resnetProductMatrix width θ l (by omega) (fun j ↦ J j.castSucc)
    (Q * (θ i).1 + (θ i).2.2) * prev

theorem resnetProductMatrix_zero {L : ℕ} (width : Fin (L + 1) → ℕ) (θ : ResNetParams width)
    (hl : 0 ≤ L) (J) :
    resnetProductMatrix width θ 0 hl J =
      (1 : Matrix (Fin (width 0)) (Fin (width 0)) ℝ) := by rfl

theorem resnetProductMatrix_succ {L : ℕ} (width : Fin (L + 1) → ℕ) (θ : ResNetParams width)
    (l : ℕ) (hl : l + 1 ≤ L)
    (J : (j : Fin (l + 1)) → Fin (width ⟨j.val + 1, by omega⟩) → Bool) :
    let i : Fin L := ⟨l, by omega⟩
    let Q : Matrix (Fin (width i.succ)) (Fin (width i.succ)) ℝ :=
      diagBool (J (Fin.last l))
    let prev : Matrix (Fin (width i.castSucc)) (Fin (width 0)) ℝ :=
      resnetProductMatrix width θ l (by omega) (fun j ↦ J j.castSucc)
    resnetProductMatrix width θ (l + 1) hl J = (Q * (θ i).1 + (θ i).2.2) * prev := by rfl

/-- The continuous linear part of `resnetAffineMap` equals multiplication by `resnetProductMatrix`.
-/
theorem resnetAffineMap_contLinear_eq {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : ResNetParams width) (l : ℕ) (hl : l ≤ L)
    (J : (j : Fin l) → Fin (width ⟨j.val + 1, by omega⟩) → Bool) :
    (resnetAffineMap width θ l hl J).contLinear =
      (resnetProductMatrix width θ l hl J).mulVecLin.toContinuousLinearMap := by
  induction l with
  | zero =>
    ext v r
    change (ContinuousAffineMap.id ℝ (Fin (width 0) → ℝ)).contLinear v r =
      ((1 : Matrix (Fin (width 0)) (Fin (width 0)) ℝ) *ᵥ v) r
    rw [Matrix.one_mulVec]
    rfl
  | succ k ih =>
    ext v r
    have hlin : (resnetAffineMap width θ (k + 1) hl J).contLinear v =
        resnetAffineMap width θ (k + 1) hl J v - resnetAffineMap width θ (k + 1) hl J 0 := by
      have hd := (congrFun (resnetAffineMap width θ (k + 1) hl J).decomp v).symm
      change (resnetAffineMap width θ (k + 1) hl J).contLinear v +
          resnetAffineMap width θ (k + 1) hl J 0 =
        resnetAffineMap width θ (k + 1) hl J v at hd
      exact eq_sub_of_add_eq hd
    have hprev : resnetAffineMap width θ k (by omega) (fun j ↦ J j.castSucc) v -
          resnetAffineMap width θ k (by omega) (fun j ↦ J j.castSucc) 0 =
        resnetProductMatrix width θ k (by omega) (fun j ↦ J j.castSucc) *ᵥ v := by
      have hd := (congrFun (resnetAffineMap width θ k (by omega)
        (fun j ↦ J j.castSucc)).decomp v).symm
      change (resnetAffineMap width θ k (by omega) (fun j ↦ J j.castSucc)).contLinear v +
          resnetAffineMap width θ k (by omega) (fun j ↦ J j.castSucc) 0 =
        resnetAffineMap width θ k (by omega) (fun j ↦ J j.castSucc) v at hd
      rw [← hd, add_sub_cancel_right, ih (by omega) (fun j ↦ J j.castSucc)]
      rfl
    have hvec : (resnetAffineMap width θ (k + 1) hl J).contLinear v =
        resnetProductMatrix width θ (k + 1) hl J *ᵥ v := by
      rw [hlin, resnetAffineMap_succ_apply, resnetAffineMap_succ_apply, resnetProductMatrix_succ]
      let i : Fin L := ⟨k, by omega⟩
      let prevv : Fin (width i.castSucc) → ℝ :=
        resnetAffineMap width θ k (by omega) (fun j ↦ J j.castSucc) v
      let prev0 : Fin (width i.castSucc) → ℝ :=
        resnetAffineMap width θ k (by omega) (fun j ↦ J j.castSucc) 0
      let Q : Matrix (Fin (width i.succ)) (Fin (width i.succ)) ℝ :=
        diagBool (J (Fin.last k))
      let W := (θ i).1
      let b := (θ i).2.1
      let M := (θ i).2.2
      let prevMat : Matrix (Fin (width i.castSucc)) (Fin (width 0)) ℝ :=
        resnetProductMatrix width θ k (by omega) (fun j ↦ J j.castSucc)
      calc (Q *ᵥ (W *ᵥ prevv + b) + M *ᵥ prevv) - (Q *ᵥ (W *ᵥ prev0 + b) + M *ᵥ prev0)
          = Q *ᵥ (W *ᵥ (prevv - prev0)) + M *ᵥ (prevv - prev0) := by
              rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_sub,
                Matrix.mulVec_sub, Matrix.mulVec_sub]
              abel
        _ = (Q * W + M) *ᵥ (prevv - prev0) := by
              rw [Matrix.add_mulVec, Matrix.mulVec_mulVec]
        _ = ((Q * W + M) * prevMat) *ᵥ v := by
              rw [hprev, Matrix.mulVec_mulVec]
    exact congrFun hvec r

/-- The matrix of `(resnetAffineMap width θ l hl J).contLinear` is `resnetProductMatrix`. -/
theorem resnetAffineMap_contLinear_toMatrix'_eq {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : ResNetParams width) (l : ℕ) (hl : l ≤ L)
    (J : (j : Fin l) → Fin (width ⟨j.val + 1, by omega⟩) → Bool) :
    (resnetAffineMap width θ l hl J).contLinear.toLinearMap.toMatrix' =
      resnetProductMatrix width θ l hl J := by
  ext r c
  rw [LinearMap.toMatrix'_apply]
  change (resnetAffineMap width θ l hl J).contLinear (Pi.single c 1) r = _
  rw [resnetAffineMap_contLinear_eq]
  change (resnetProductMatrix width θ l hl J *ᵥ Pi.single c 1) r = _
  simp [Matrix.mulVec_single]

/-- On every ResNet global codeword region `G^l_J` (`0 ≤ l ≤ L`), `evalResNet` equals the affine
map `resnetAffineMap width θ l hl J` (`main.tex:724-736`). -/
theorem evalResNet_eq_resnetAffineMap {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : ResNetParams width) (l : ℕ) (hl : l ≤ L)
    (J : (j : Fin l) → Fin (width ⟨j.val + 1, by omega⟩) → Bool)
    {x : Fin (width 0) → ℝ} (hx : x ∈ resnetCodewordSet width θ l hl univ J) :
    evalResNet width θ x ⟨l, by omega⟩ = resnetAffineMap width θ l hl J x := by
  induction l with
  | zero =>
    change evalResNet width θ x 0 = ContinuousAffineMap.id ℝ (Fin (width 0) → ℝ) x
    rw [evalResNet_zero]
    simp
  | succ k ih =>
    have hxprev : x ∈ resnetCodewordSet width θ k (by omega) univ (fun j ↦ J j.castSucc) := by
      refine ⟨mem_univ x, funext fun j ↦ ?_⟩
      simpa [resnetGlobalCodeword] using congrFun hx.2 j.castSucc
    have ihx := ih (by omega) (fun j ↦ J j.castSucc) hxprev
    have hcur : resnetBranchCodeword width θ ⟨k, by omega⟩ x = J (Fin.last k) := by
      simpa [resnetGlobalCodeword] using congrFun hx.2 (Fin.last k)
    rw [resnetAffineMap_succ_apply]
    funext r
    change evalResNet width θ x (⟨k, by omega⟩ : Fin L).succ r = _
    rw [evalResNet_succ]
    have ihx' : evalResNet width θ x (⟨k, by omega⟩ : Fin L).castSucc =
        resnetAffineMap width θ k (by omega) (fun j ↦ J j.castSucc) x := ihx
    rw [ihx']
    have hr := congrFun hcur r
    rw [resnetBranchCodeword_apply] at hr
    rw [ihx'] at hr
    change max 0 (((θ ⟨k, by omega⟩).1 *ᵥ _) r + (θ ⟨k, by omega⟩).2.1 r) +
        ((θ ⟨k, by omega⟩).2.2 *ᵥ _) r =
      (diagBool (J (Fin.last k)) *ᵥ _) r + ((θ ⟨k, by omega⟩).2.2 *ᵥ _) r
    rw [diagBool_mulVec_apply]
    cases hJ : J (Fin.last k) r with
    | true =>
      rw [hJ, codewordSign_eq_true] at hr
      rw [max_eq_right hr.le]
      simp
    | false =>
      rw [hJ, codewordSign_eq_false] at hr
      rw [max_eq_left hr]
      simp

/-- When all biases `(θ i).2.1` vanish, `resnetAffineMap` reduces to left multiplication by
`resnetProductMatrix` (`main.tex:731, 736`). -/
theorem resnetAffineMap_zeroBias_eq_mulVec {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : ResNetParams width) (hbias : ∀ i : Fin L, (θ i).2.1 = 0)
    (l : ℕ) (hl : l ≤ L)
    (J : (j : Fin l) → Fin (width ⟨j.val + 1, by omega⟩) → Bool)
    (x : Fin (width 0) → ℝ) :
    resnetAffineMap width θ l hl J x = resnetProductMatrix width θ l hl J *ᵥ x := by
  have hzero : resnetAffineMap width θ l hl J 0 = 0 := by
    induction l with
    | zero => rfl
    | succ k ih =>
      rw [resnetAffineMap_succ_apply, ih (by omega) (fun j ↦ J j.castSucc),
        hbias ⟨k, by omega⟩, Matrix.mulVec_zero, add_zero, Matrix.mulVec_zero, Matrix.mulVec_zero,
        add_zero]
  have hdecomp := (congrFun (resnetAffineMap width θ l hl J).decomp x).symm
  change (resnetAffineMap width θ l hl J).contLinear x + resnetAffineMap width θ l hl J 0 =
    resnetAffineMap width θ l hl J x at hdecomp
  rw [← hdecomp, hzero, add_zero, resnetAffineMap_contLinear_eq]
  rfl

/-- Equation (`main.tex:731, 736`): when all biases `(θ i).2.1 = 0`, `evalResNet` on every global
codeword region `G^l_J` equals `(resnetProductMatrix width θ l hl J) *ᵥ x`. -/
theorem evalResNet_zeroBias_eq_mulVec {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : ResNetParams width) (hbias : ∀ i : Fin L, (θ i).2.1 = 0)
    (l : ℕ) (hl : l ≤ L)
    (J : (j : Fin l) → Fin (width ⟨j.val + 1, by omega⟩) → Bool)
    {x : Fin (width 0) → ℝ} (hx : x ∈ resnetCodewordSet width θ l hl univ J) :
    evalResNet width θ x ⟨l, by omega⟩ = resnetProductMatrix width θ l hl J *ᵥ x := by
  rw [evalResNet_eq_resnetAffineMap width θ l hl J hx,
    resnetAffineMap_zeroBias_eq_mulVec width θ hbias l hl J x]

/-- Every ambient ResNet codeword region `G^l_J|_{univ}` is a mixed halfspace polyhedron
(`Convex.IsMixedPolyhedron`). -/
theorem isMixedPolyhedron_resnetCodewordSet_univ {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : ResNetParams width) (l : ℕ) (hl : l ≤ L)
    (J : (j : Fin l) → Fin (width ⟨j.val + 1, by omega⟩) → Bool) :
    Convex.IsMixedPolyhedron (resnetCodewordSet width θ l hl univ J) := by
  induction l with
  | zero =>
    have heq : resnetCodewordSet width θ 0 hl univ J = Set.univ := by
      ext x
      refine ⟨fun _ ↦ mem_univ x, fun hx ↦ ⟨hx, funext fun j ↦ Fin.elim0 j⟩⟩
    rw [heq]
    exact Convex.isMixedPolyhedron_univ
  | succ k ih =>
    have hkL : k < L := by omega
    have ihk := ih hkL.le (fun j ↦ J j.castSucc)
    let Jprev : (j : Fin k) → Fin (width ⟨j.val + 1, by omega⟩) → Bool := fun j ↦ J j.castSucc
    let i : Fin L := ⟨k, hkL⟩
    let W : Matrix (Fin (width i.succ)) (Fin (width i.castSucc)) ℝ := (θ i).1
    let b : Fin (width i.succ) → ℝ := (θ i).2.1
    let prevMap := resnetAffineMap width θ k hkL.le Jprev
    let A : (Fin (width 0) → ℝ) →ᴬ[ℝ] (Fin (width ⟨k + 1, by omega⟩) → ℝ) :=
      W.mulVecLin.toContinuousLinearMap.toContinuousAffineMap.comp prevMap +
        ContinuousAffineMap.const ℝ _ b
    have hA : ∀ x, A x = W *ᵥ prevMap x + b := fun x ↦ rfl
    let g : Fin (width ⟨k + 1, by omega⟩) → ((Fin (width 0) → ℝ) →ᴬ[ℝ] ℝ) :=
      fun r ↦ if J (Fin.last k) r then ContinuousAffineMap.const ℝ _ 0
        else (ContinuousLinearMap.proj (R := ℝ) r).toContinuousAffineMap.comp A
    let h : Fin (width ⟨k + 1, by omega⟩) → ((Fin (width 0) → ℝ) →ᴬ[ℝ] ℝ) :=
      fun r ↦ if J (Fin.last k) r
        then -((ContinuousLinearMap.proj (R := ℝ) r).toContinuousAffineMap.comp A)
        else ContinuousAffineMap.const ℝ _ (-1)
    have heq : resnetCodewordSet width θ (k + 1) hl univ J =
        resnetCodewordSet width θ k hkL.le univ Jprev ∩
          {x | (∀ r, g r x ≤ 0) ∧ (∀ r, h r x < 0)} := by
      ext x
      rw [mem_resnetCodewordSet_iff, mem_inter_iff, mem_resnetCodewordSet_iff]
      simp only [mem_univ, true_and, Set.mem_ofPred_eq]
      constructor
      · intro hxeq
        have hxprev : resnetGlobalCodeword width θ k hkL.le x = Jprev := by
          funext j
          simpa [Jprev, resnetGlobalCodeword] using congrFun hxeq j.castSucc
        refine ⟨hxprev, ?_⟩
        have hlast : resnetBranchCodeword width θ i x = J (Fin.last k) := by
          simpa [resnetGlobalCodeword] using congrFun hxeq (Fin.last k)
        have heval := evalResNet_eq_resnetAffineMap width θ k hkL.le Jprev ⟨mem_univ x, hxprev⟩
        have hAx : ∀ r, A x r =
            (W *ᵥ evalResNet width θ x i.castSucc) r + b r := by
          intro r
          rw [hA x, ← heval]
          rfl
        have hsign : ∀ r, codewordSign (A x r) = J (Fin.last k) r := by
          intro r
          have hr := congrFun hlast r
          rw [resnetBranchCodeword_apply] at hr
          rwa [← hAx r] at hr
        refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩
        · simp only [g]
          split_ifs with hJ
          · simp
          · have hrJ := hsign r
            simp only [hJ, codewordSign_eq_false] at hrJ
            exact hrJ
        · simp only [h]
          split_ifs with hJ
          · have hrJ := hsign r
            simp only [hJ, codewordSign_eq_true] at hrJ
            simpa using hrJ
          · norm_num
      · rintro ⟨hxprev, hg, hh⟩
        have heval := evalResNet_eq_resnetAffineMap width θ k hkL.le Jprev ⟨mem_univ x, hxprev⟩
        have hAx : ∀ r, A x r =
            (W *ᵥ evalResNet width θ x i.castSucc) r + b r := by
          intro r
          rw [hA x, ← heval]
          rfl
        funext j
        cases j using Fin.lastCases with
        | cast j =>
          simpa [Jprev, resnetGlobalCodeword] using congrFun hxprev j
        | last =>
          funext r
          simp only [resnetGlobalCodeword_apply, resnetBranchCodeword_apply]
          have hgr := hg r
          have hhr := hh r
          cases hJ : J (Fin.last k) r with
          | true =>
            simp only [h, hJ, ↓reduceIte, ContinuousAffineMap.neg_apply,
              ContinuousAffineMap.comp_apply, ContinuousLinearMap.coe_toContinuousAffineMap,
              ContinuousLinearMap.proj_apply, neg_lt_zero] at hhr
            rw [hAx r] at hhr
            exact codewordSign_eq_true.mpr hhr
          | false =>
            simp only [g, hJ, Bool.false_eq_true, ↓reduceIte, ContinuousAffineMap.comp_apply,
              ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousLinearMap.proj_apply] at hgr
            rw [hAx r] at hgr
            exact codewordSign_eq_false.mpr hgr
    rw [heq]
    exact ihk.inter (Convex.isMixedPolyhedron_setOf_forall g h)

/-- Every ambient ResNet codeword region `G^l_J|_{univ}` is convex. -/
theorem convex_resnetCodewordSet_univ {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : ResNetParams width) (l : ℕ) (hl : l ≤ L)
    (J : (j : Fin l) → Fin (width ⟨j.val + 1, by omega⟩) → Bool) :
    Convex ℝ (resnetCodewordSet width θ l hl univ J) :=
  (isMixedPolyhedron_resnetCodewordSet_univ width θ l hl J).convex

/-- On any convex supporting set `R`, each ResNet codeword region `G^l_J|_R` is convex. -/
theorem convex_resnetCodewordSet {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : ResNetParams width) (l : ℕ) (hl : l ≤ L)
    {R : Set (Fin (width 0) → ℝ)} (hR : Convex ℝ R)
    (J : (j : Fin l) → Fin (width ⟨j.val + 1, by omega⟩) → Bool) :
    Convex ℝ (resnetCodewordSet width θ l hl R J) := by
  have heq : resnetCodewordSet width θ l hl R J =
      R ∩ resnetCodewordSet width θ l hl univ J := by
    ext x
    rw [mem_resnetCodewordSet_iff, mem_inter_iff, mem_resnetCodewordSet_iff]
    simp
  rw [heq]
  exact hR.inter (convex_resnetCodewordSet_univ width θ l hl J)

/-! ### 4. ResNet Overlap Decomposition, Two Sources, and LP Feasibility -/

/-- ResNet overlap decomposition `O_Φ` (`main.tex:715-737`) on a subset `M ⊆ ℝ^{n₀}` at layer
`l ≤ L`, defined using `overlapDecomposition` relative to the ResNet codeword cells `G^l_J|_M`.
-/
def resnetOverlapDecomposition {L : ℕ} (width : Fin (L + 1) → ℕ) (θ : ResNetParams width)
    (l : ℕ) (hl : l ≤ L) (M : Set (Fin (width 0) → ℝ)) : Set (Set M) :=
  let f : M → Fin (width ⟨l, by omega⟩) → ℝ :=
    fun x ↦ evalResNet width θ x.1 ⟨l, by omega⟩
  let G : ((j : Fin l) → Fin (width ⟨j.val + 1, by omega⟩) → Bool) → Set M :=
    fun J ↦ {x : M | x.1 ∈ resnetCodewordSet width θ l hl M J}
  overlapDecomposition f G

theorem resnetOverlapDecomposition_def {L : ℕ} (width : Fin (L + 1) → ℕ) (θ : ResNetParams width)
    (l : ℕ) (hl : l ≤ L) (M : Set (Fin (width 0) → ℝ)) :
    resnetOverlapDecomposition width θ l hl M =
      overlapDecomposition (fun x : M ↦ evalResNet width θ x.1 ⟨l, by omega⟩)
        (fun J ↦ {x : M | x.1 ∈ resnetCodewordSet width θ l hl M J}) := by rfl

@[simp] theorem mem_resnetOverlapDecomposition_iff {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : ResNetParams width) (l : ℕ) (hl : l ≤ L) (M : Set (Fin (width 0) → ℝ))
    {S : Set M} :
    S ∈ resnetOverlapDecomposition width θ l hl M ↔
      ∃ x : M,
        S = fiberClass (fun y : M ↦ evalResNet width θ y.1 ⟨l, by omega⟩) x ∧
        IsOverlapPoint (fun y : M ↦ evalResNet width θ y.1 ⟨l, by omega⟩)
          (fun J ↦ {y : M | y.1 ∈ resnetCodewordSet width θ l hl M J}) x := by
  rw [resnetOverlapDecomposition_def, mem_overlapDecomposition_iff]

/-- Equivalence relation `overlapSetoid` on `M` induced by the ResNet overlap decomposition
`resnetOverlapDecomposition` (`main.tex:715-737`). -/
def resnetOverlapSetoid {L : ℕ} (width : Fin (L + 1) → ℕ) (θ : ResNetParams width)
    (l : ℕ) (hl : l ≤ L) (M : Set (Fin (width 0) → ℝ)) : Setoid M :=
  overlapSetoid (fun x : M ↦ evalResNet width θ x.1 ⟨l, by omega⟩)
    (fun J ↦ {x : M | x.1 ∈ resnetCodewordSet width θ l hl M J})

theorem resnetOverlapSetoid_def {L : ℕ} (width : Fin (L + 1) → ℕ) (θ : ResNetParams width)
    (l : ℕ) (hl : l ≤ L) (M : Set (Fin (width 0) → ℝ)) :
    resnetOverlapSetoid width θ l hl M =
      overlapSetoid (fun x : M ↦ evalResNet width θ x.1 ⟨l, by omega⟩)
        (fun J ↦ {x : M | x.1 ∈ resnetCodewordSet width θ l hl M J}) := by rfl

@[simp] theorem resnetOverlapSetoid_iff {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : ResNetParams width) (l : ℕ) (hl : l ≤ L) (M : Set (Fin (width 0) → ℝ)) {x y : M} :
    (resnetOverlapSetoid width θ l hl M).r x y ↔
      x = y ∨
        (evalResNet width θ x.1 ⟨l, by omega⟩ = evalResNet width θ y.1 ⟨l, by omega⟩ ∧
          IsOverlapPoint (fun z : M ↦ evalResNet width θ z.1 ⟨l, by omega⟩)
            (fun J ↦ {z : M | z.1 ∈ resnetCodewordSet width θ l hl M J}) x) := by
  rw [resnetOverlapSetoid_def, overlapSetoid_iff]

/-- The ResNet overlap relation is finer than the fiber equivalence relation of `evalResNet`. -/
theorem resnetOverlapSetoid_le_fiberSetoid {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : ResNetParams width) (l : ℕ) (hl : l ≤ L) (M : Set (Fin (width 0) → ℝ)) :
    resnetOverlapSetoid width θ l hl M ≤
      fiberSetoid (fun x : M ↦ evalResNet width θ x.1 ⟨l, by omega⟩) := by
  rintro x y hxy
  rw [resnetOverlapSetoid_iff] at hxy
  rcases hxy with rfl | ⟨hfeq, _⟩
  · rfl
  · exact hfeq

/-- Every class in `resnetOverlapDecomposition` is a well-defined non-singleton fiber class of
`evalResNet`. -/
theorem resnetOverlapDecomposition_subset_nonSingletonFiberPartition {L : ℕ}
    (width : Fin (L + 1) → ℕ) (θ : ResNetParams width) (l : ℕ) (hl : l ≤ L)
    (M : Set (Fin (width 0) → ℝ)) :
    resnetOverlapDecomposition width θ l hl M ⊆
      nonSingletonFiberPartition (fun x : M ↦ evalResNet width θ x.1 ⟨l, by omega⟩) := by
  intro S hS
  rw [mem_resnetOverlapDecomposition_iff] at hS
  rcases hS with ⟨x, rfl, hov⟩
  rw [isOverlapPoint_iff_exists_ne] at hov
  rcases hov with ⟨J₁, J₂, hne, ⟨y₁, hy₁, hy₁eq⟩, ⟨y₂, hy₂, hy₂eq⟩⟩
  have hy₁' : y₁.1 ∈ resnetCodewordSet width θ l hl M J₁ := hy₁
  have hy₂' : y₂.1 ∈ resnetCodewordSet width θ l hl M J₂ := hy₂
  rw [mem_resnetCodewordSet_iff] at hy₁' hy₂'
  have hyne : y₁ ≠ y₂ := by
    rintro rfl
    exact hne (hy₁'.2.symm.trans hy₂'.2)
  rw [mem_nonSingletonFiberPartition_iff]
  rcases eq_or_ne x y₁ with rfl | hxy₁
  · exact ⟨x, y₂, hyne, rfl, hy₂eq.symm⟩
  · exact ⟨x, y₁, hxy₁, rfl, hy₁eq.symm⟩

/-- An injective ResNet evaluation has an empty overlap decomposition. -/
theorem resnetOverlapDecomposition_eq_empty_of_injective {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : ResNetParams width) (l : ℕ) (hl : l ≤ L) (M : Set (Fin (width 0) → ℝ))
    (hinj : Function.Injective (fun x : M ↦ evalResNet width θ x.1 ⟨l, by omega⟩)) :
    resnetOverlapDecomposition width θ l hl M = ∅ := by
  ext S
  simp only [mem_empty_iff_false, iff_false]
  intro hS
  have hns := resnetOverlapDecomposition_subset_nonSingletonFiberPartition width θ l hl M hS
  rw [mem_nonSingletonFiberPartition_iff] at hns
  rcases hns with ⟨x, y, hxy, _, hfxy⟩
  exact hxy (hinj hfxy)

/-- ResNet rank decomposition `R_Φ` (`main.tex:474, 715-737`): fiber classes `[x]` of `M` whose
points lie in a ResNet codeword cell `G^l_J` on which `resnetProductMatrix` has rank strictly
below `d`. -/
def resnetRankDecomposition {L : ℕ} (width : Fin (L + 1) → ℕ) (θ : ResNetParams width)
    (l : ℕ) (hl : l ≤ L) (M : Set (Fin (width 0) → ℝ)) (d : ℕ) : Set (Set M) :=
  let f : M → Fin (width ⟨l, by omega⟩) → ℝ :=
    fun x ↦ evalResNet width θ x.1 ⟨l, by omega⟩
  {S ∈ fiberPartition f |
    ∃ (x : M) (J : (j : Fin l) → Fin (width ⟨j.val + 1, by omega⟩) → Bool),
      S = fiberClass f x ∧
      x.1 ∈ resnetCodewordSet width θ l hl M J ∧
      Matrix.rank (resnetProductMatrix width θ l hl J) < d}

theorem resnetRankDecomposition_def {L : ℕ} (width : Fin (L + 1) → ℕ) (θ : ResNetParams width)
    (l : ℕ) (hl : l ≤ L) (M : Set (Fin (width 0) → ℝ)) (d : ℕ) :
    resnetRankDecomposition width θ l hl M d =
      let f : M → Fin (width ⟨l, by omega⟩) → ℝ :=
        fun x ↦ evalResNet width θ x.1 ⟨l, by omega⟩
      {S ∈ fiberPartition f |
        ∃ (x : M) (J : (j : Fin l) → Fin (width ⟨j.val + 1, by omega⟩) → Bool),
          S = fiberClass f x ∧
          x.1 ∈ resnetCodewordSet width θ l hl M J ∧
          Matrix.rank (resnetProductMatrix width θ l hl J) < d} := by rfl

@[simp] theorem mem_resnetRankDecomposition_iff {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : ResNetParams width) (l : ℕ) (hl : l ≤ L) (M : Set (Fin (width 0) → ℝ)) (d : ℕ)
    {S : Set M} :
    S ∈ resnetRankDecomposition width θ l hl M d ↔
      let f : M → Fin (width ⟨l, by omega⟩) → ℝ :=
        fun x ↦ evalResNet width θ x.1 ⟨l, by omega⟩
      ∃ (x : M) (J : (j : Fin l) → Fin (width ⟨j.val + 1, by omega⟩) → Bool),
        S = fiberClass f x ∧
        x.1 ∈ resnetCodewordSet width θ l hl M J ∧
        Matrix.rank (resnetProductMatrix width θ l hl J) < d := by
  rw [resnetRankDecomposition_def]
  exact ⟨fun ⟨_, h⟩ ↦ h,
    fun ⟨x, J, hS, hx, hr⟩ ↦ ⟨mem_fiberPartition_iff.mpr ⟨x, hS.symm⟩, x, J, hS, hx, hr⟩⟩

/-- Repaired two-sources theorem for residual neural networks: every non-singleton equivalence
class `[x]` of `M` under `evalResNet` at layer `l ≤ L` lies in either the ResNet rank
decomposition (`rank < width 0`) or `resnetOverlapDecomposition`. -/
theorem resnet_two_sources_repaired {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : ResNetParams width) (l : ℕ) (hl : l ≤ L) (M : Set (Fin (width 0) → ℝ)) :
    nonSingletonFiberPartition (fun x : M ↦ evalResNet width θ x.1 ⟨l, by omega⟩) ⊆
      resnetRankDecomposition width θ l hl M (width 0) ∪
        resnetOverlapDecomposition width θ l hl M := by
  intro S hS
  let f : M → Fin (width ⟨l, by omega⟩) → ℝ :=
    fun x ↦ evalResNet width θ x.1 ⟨l, by omega⟩
  rw [mem_nonSingletonFiberPartition_iff] at hS
  rcases hS with ⟨x, y, hxy, rfl, hfxy⟩
  let Jx := resnetGlobalCodeword width θ l hl x.1
  by_cases hsame : ∀ z ∈ fiberClass f x, z.1 ∈ resnetCodewordSet width θ l hl M Jx
  · left
    rw [mem_resnetRankDecomposition_iff]
    refine ⟨x, Jx, rfl, ⟨x.2, rfl⟩, ?_⟩
    have hxG : x.1 ∈ resnetCodewordSet width θ l hl univ Jx := ⟨mem_univ _, rfl⟩
    have hyG : y.1 ∈ resnetCodewordSet width θ l hl univ Jx := by
      have hsy := hsame y (mem_fiberClass_iff.mpr hfxy)
      rw [mem_resnetCodewordSet_iff] at hsy ⊢
      exact ⟨mem_univ _, hsy.2⟩
    have heqx := evalResNet_eq_resnetAffineMap width θ l hl Jx hxG
    have heqy := evalResNet_eq_resnetAffineMap width θ l hl Jx hyG
    have haff : resnetAffineMap width θ l hl Jx x.1 = resnetAffineMap width θ l hl Jx y.1 := by
      rw [← heqx, ← heqy]
      exact hfxy
    let T := (resnetAffineMap width θ l hl Jx).contLinear.toLinearMap
    have hnotinj : ¬ Function.Injective (resnetProductMatrix width θ l hl Jx).mulVec := by
      intro hinj
      apply hxy
      apply Subtype.ext
      apply hinj
      rw [← resnetAffineMap_contLinear_toMatrix'_eq width θ l hl Jx,
        LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
      have hlin_x : T x.1 + resnetAffineMap width θ l hl Jx 0 =
          resnetAffineMap width θ l hl Jx x.1 :=
        (congrFun (resnetAffineMap width θ l hl Jx).decomp x.1).symm
      have hlin_y : T y.1 + resnetAffineMap width θ l hl Jx 0 =
          resnetAffineMap width θ l hl Jx y.1 :=
        (congrFun (resnetAffineMap width θ l hl Jx).decomp y.1).symm
      exact add_right_cancel (hlin_x.trans (haff.trans hlin_y.symm))
    have hne : (resnetProductMatrix width θ l hl Jx).rank ≠ Fintype.card (Fin (width 0)) :=
      fun heq ↦ hnotinj ((Matrix.rank_eq_card_iff_mulVec_injective _).mp heq)
    have hle : (resnetProductMatrix width θ l hl Jx).rank ≤ width 0 := by
      simpa using Matrix.rank_le_width (resnetProductMatrix width θ l hl Jx)
    rw [Fintype.card_fin] at hne
    exact Nat.lt_of_le_of_ne hle hne
  · right
    push Not at hsame
    rcases hsame with ⟨z, hxz, hznot⟩
    let Jz := resnetGlobalCodeword width θ l hl z.1
    have hJne : Jx ≠ Jz := by
      intro heq
      apply hznot
      exact ⟨z.2, heq.symm⟩
    rw [mem_resnetOverlapDecomposition_iff]
    refine ⟨x, rfl, ?_⟩
    rw [isOverlapPoint_iff_exists_ne]
    refine ⟨Jx, Jz, hJne, ⟨x, ?_, rfl⟩, ⟨z, ?_, ?_⟩⟩
    · change x.1 ∈ resnetCodewordSet width θ l hl M Jx
      exact ⟨x.2, rfl⟩
    · change z.1 ∈ resnetCodewordSet width θ l hl M Jz
      exact ⟨z.2, rfl⟩
    · exact (mem_fiberClass_iff.mp hxz).symm

/-- Disjoint-union form of `resnet_two_sources_repaired`: non-singleton fiber classes decompose
as the disjoint union `(R_ns \ O) ∪ O`. -/
theorem resnet_two_sources_partition_repaired {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : ResNetParams width) (l : ℕ) (hl : l ≤ L) (M : Set (Fin (width 0) → ℝ)) :
    let f : M → Fin (width ⟨l, by omega⟩) → ℝ :=
      fun x ↦ evalResNet width θ x.1 ⟨l, by omega⟩
    let R_ns := nonSingletonFiberPartition f ∩ resnetRankDecomposition width θ l hl M (width 0)
    let O := resnetOverlapDecomposition width θ l hl M
    nonSingletonFiberPartition f = (R_ns \ O) ∪ O ∧ Disjoint (R_ns \ O) O := by
  intro f R_ns O
  constructor
  · ext S
    constructor
    · intro hS
      by_cases hSO : S ∈ O
      · exact Or.inr hSO
      · rcases resnet_two_sources_repaired width θ l hl M hS with hR | hO
        · exact Or.inl ⟨⟨hS, hR⟩, hSO⟩
        · exact absurd hO hSO
    · rintro (⟨⟨hS, _⟩, _⟩ | hO)
      · exact hS
      · exact resnetOverlapDecomposition_subset_nonSingletonFiberPartition width θ l hl M hO
  · exact disjoint_sdiff_self_left

/-- Equivalence relation on `M` generated by the disjoint ResNet rank-and-overlap partition
`(R_ns \ O) ∪ O`. -/
def resnetRankOverlapSetoid {L : ℕ} (width : Fin (L + 1) → ℕ) (θ : ResNetParams width)
    (l : ℕ) (hl : l ≤ L) (M : Set (Fin (width 0) → ℝ)) : Setoid M :=
  let f : M → Fin (width ⟨l, by omega⟩) → ℝ :=
    fun x ↦ evalResNet width θ x.1 ⟨l, by omega⟩
  let R_ns := nonSingletonFiberPartition f ∩ resnetRankDecomposition width θ l hl M (width 0)
  let O := resnetOverlapDecomposition width θ l hl M
  { r := fun x y ↦ x = y ∨ ∃ S ∈ (R_ns \ O) ∪ O, x ∈ S ∧ y ∈ S
    iseqv := by
      let r : M → M → Prop := fun x y ↦ x = y ∨ ∃ S ∈ (R_ns \ O) ∪ O, x ∈ S ∧ y ∈ S
      have hpart := (resnet_two_sources_partition_repaired width θ l hl M).1
      have hr_iff : ∀ x y : M, r x y ↔ (fiberSetoid f).r x y := by
        intro x y
        constructor
        · rintro (rfl | ⟨S, hS, hxS, hyS⟩)
          · rfl
          · rw [← hpart, mem_nonSingletonFiberPartition_iff] at hS
            rcases hS with ⟨z, _, _, hSz, _⟩
            have hxS' : x ∈ fiberClass f z := hSz ▸ hxS
            have hyS' : y ∈ fiberClass f z := hSz ▸ hyS
            exact (mem_fiberClass_iff.mp hxS').symm.trans (mem_fiberClass_iff.mp hyS')
        · intro hxy
          rcases eq_or_ne x y with rfl | hne
          · exact Or.inl rfl
          · right
            refine ⟨fiberClass f x, ?_, mem_fiberClass_iff.mpr rfl, mem_fiberClass_iff.mpr hxy⟩
            rw [← hpart, mem_nonSingletonFiberPartition_iff]
            exact ⟨x, y, hne, rfl, hxy⟩
      refine ⟨fun x ↦ (hr_iff x x).mpr rfl, fun h ↦ (hr_iff _ _).mpr ((hr_iff _ _).mp h).symm,
        fun h₁ h₂ ↦ (hr_iff _ _).mpr (((hr_iff _ _).mp h₁).trans ((hr_iff _ _).mp h₂))⟩ }

/-- `resnetRankOverlapSetoid` coincides with `fiberSetoid` for any ResNet layer `l ≤ L`. -/
theorem resnetRankOverlapSetoid_eq_fiberSetoid {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : ResNetParams width) (l : ℕ) (hl : l ≤ L) (M : Set (Fin (width 0) → ℝ)) :
    resnetRankOverlapSetoid width θ l hl M =
      fiberSetoid (fun x : M ↦ evalResNet width θ x.1 ⟨l, by omega⟩) := by
  ext x y
  let f : M → Fin (width ⟨l, by omega⟩) → ℝ :=
    fun x ↦ evalResNet width θ x.1 ⟨l, by omega⟩
  have hpart := (resnet_two_sources_partition_repaired width θ l hl M).1
  change (x = y ∨ ∃ S ∈ _, x ∈ S ∧ y ∈ S) ↔ f x = f y
  constructor
  · rintro (rfl | ⟨S, hS, hxS, hyS⟩)
    · rfl
    · rw [← hpart, mem_nonSingletonFiberPartition_iff] at hS
      rcases hS with ⟨z, _, _, hSz, _⟩
      have hxS' : x ∈ fiberClass f z := hSz ▸ hxS
      have hyS' : y ∈ fiberClass f z := hSz ▸ hyS
      exact (mem_fiberClass_iff.mp hxS').symm.trans (mem_fiberClass_iff.mp hyS')
  · intro hxy
    rcases eq_or_ne x y with rfl | hne
    · exact Or.inl rfl
    · right
      refine ⟨fiberClass f x, ?_, mem_fiberClass_iff.mpr rfl, mem_fiberClass_iff.mpr hxy⟩
      rw [← hpart, mem_nonSingletonFiberPartition_iff]
      exact ⟨x, y, hne, rfl, hxy⟩

/-- Linear programming overlap feasibility for residual neural networks: for `P₂ ⊆ G^l_{J₂}` and
`p ∈ G^l_{J₁}`, solving `resnetAffineMap ... J₂ x = resnetAffineMap ... J₁ p` over `x ∈ P₂` is
equivalent to membership `evalResNet ... p ∈ evalResNet '' P₂`. -/
theorem resnet_lp_feasibility_iff_mem_image {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : ResNetParams width) (l : ℕ) (hl : l ≤ L)
    (J₁ J₂ : (j : Fin l) → Fin (width ⟨j.val + 1, by omega⟩) → Bool)
    {P₂ : Set (Fin (width 0) → ℝ)}
    (hP₂ : P₂ ⊆ resnetCodewordSet width θ l hl univ J₂)
    {p : Fin (width 0) → ℝ} (hp : p ∈ resnetCodewordSet width θ l hl univ J₁) :
    ({x ∈ P₂ | resnetAffineMap width θ l hl J₂ x =
        resnetAffineMap width θ l hl J₁ p}).Nonempty ↔
      evalResNet width θ p ⟨l, by omega⟩ ∈
        (fun y ↦ evalResNet width θ y ⟨l, by omega⟩) '' P₂ := by
  have hp_eq := evalResNet_eq_resnetAffineMap width θ l hl J₁ hp
  constructor
  · rintro ⟨x, hx, haff⟩
    refine ⟨x, hx, ?_⟩
    dsimp only
    rw [evalResNet_eq_resnetAffineMap width θ l hl J₂ (hP₂ hx), hp_eq, haff]
  · rintro ⟨x, hx, heq⟩
    dsimp only at heq
    refine ⟨x, hx, ?_⟩
    rw [← evalResNet_eq_resnetAffineMap width θ l hl J₂ (hP₂ hx), ← hp_eq, heq]

/-- H-representation LP feasibility form for residual neural networks (`main.tex:200-206,
715-737`). -/
theorem resnet_lp_feasibility_hPolyhedron_iff {L m : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : ResNetParams width) (l : ℕ) (hl : l ≤ L)
    (J₁ J₂ : (j : Fin l) → Fin (width ⟨j.val + 1, by omega⟩) → Bool)
    (A₂ : Matrix (Fin m) (Fin (width 0)) ℝ) (b₂ : Fin m → ℝ)
    (M : Set (Fin (width 0) → ℝ))
    (hP₂ : hPolyhedron A₂ b₂ ∩ M ⊆ resnetCodewordSet width θ l hl univ J₂)
    {p : Fin (width 0) → ℝ} (hp : p ∈ resnetCodewordSet width θ l hl univ J₁) :
    ({x | A₂ *ᵥ x ≤ b₂ ∧ x ∈ M ∧
        resnetAffineMap width θ l hl J₂ x = resnetAffineMap width θ l hl J₁ p}).Nonempty ↔
      evalResNet width θ p ⟨l, by omega⟩ ∈
        (fun y ↦ evalResNet width θ y ⟨l, by omega⟩) '' (hPolyhedron A₂ b₂ ∩ M) := by
  have hiff := resnet_lp_feasibility_iff_mem_image width θ l hl J₁ J₂ hP₂ hp
  refine Iff.trans ?_ hiff
  constructor
  · rintro ⟨x, hAx, hxM, haff⟩
    exact ⟨x, ⟨hAx, hxM⟩, haff⟩
  · rintro ⟨x, ⟨hAx, hxM⟩, haff⟩
    exact ⟨x, hAx, hxM, haff⟩

/-! ### 5. Concrete Non-Vacuity and Bias-Sensitivity Witnesses -/

private def nonvacResNetParams : ResNetParams (fun _ : Fin 3 ↦ 1)
  | ⟨0, _⟩ => (Matrix.of ![![(-2 : ℝ)]], ![0], 1)
  | ⟨1, _⟩ => (Matrix.of ![![(1 : ℝ)]], ![0], 1)

private theorem nonvacResNet_eval_one (x : Fin 1 → ℝ) :
    evalResNet (fun _ : Fin 3 ↦ 1) nonvacResNetParams x 1 = ![max 0 (-2 * x 0) + x 0] := by
  change evalResNet _ nonvacResNetParams x (0 : Fin 2).succ = _
  rw [evalResNet_succ]
  simp only [Fin.castSucc_zero, evalResNet_zero]
  ext r
  fin_cases r
  simp [nonvacResNetParams, Matrix.mulVec, dotProduct]

private theorem nonvacResNet_eval_two (x : Fin 1 → ℝ) :
    evalResNet (fun _ : Fin 3 ↦ 1) nonvacResNetParams x 2 =
      ![max 0 (max 0 (-2 * x 0) + x 0) + (max 0 (-2 * x 0) + x 0)] := by
  change evalResNet _ nonvacResNetParams x (1 : Fin 2).succ = _
  rw [evalResNet_succ]
  have h1 : evalResNet (fun _ : Fin 3 ↦ 1) nonvacResNetParams x (1 : Fin 2).castSucc =
      ![max 0 (-2 * x 0) + x 0] := nonvacResNet_eval_one x
  rw [h1]
  ext r
  fin_cases r
  simp [nonvacResNetParams, Matrix.mulVec, dotProduct]

/-- Non-vacuity witness: a 2-layer ResNet with identity skip connections `M_i = 1` having
distinct points `x₀ ≠ x₁` in distinct global codeword regions mapping to the same output, yielding
a nonempty `resnetOverlapDecomposition`. -/
theorem resnet_overlap_nonvacuous :
    ∃ (d : ℕ) (θ : ResNetParams (fun _ : Fin 3 ↦ d)) (x₀ x₁ : Fin d → ℝ),
      (∀ i : Fin 2, (θ i).2.2 = 1) ∧
      x₀ ≠ x₁ ∧
      resnetGlobalCodeword (fun _ ↦ d) θ 2 le_rfl x₀ ≠
        resnetGlobalCodeword (fun _ ↦ d) θ 2 le_rfl x₁ ∧
      evalResNet (fun _ ↦ d) θ x₀ ⟨2, by omega⟩ = evalResNet (fun _ ↦ d) θ x₁ ⟨2, by omega⟩ ∧
      (resnetOverlapDecomposition (fun _ ↦ d) θ 2 le_rfl Set.univ).Nonempty := by
  let width : Fin 3 → ℕ := fun _ ↦ 1
  let θ := nonvacResNetParams
  let x₀ : Fin 1 → ℝ := ![-1]
  let x₁ : Fin 1 → ℝ := ![1]
  have hskip : ∀ i : Fin 2, (θ i).2.2 = 1 := fun i ↦ by fin_cases i <;> rfl
  have hne : x₀ ≠ x₁ := by
    intro h
    have h0 := congrFun h 0
    norm_num [x₀, x₁] at h0
  have hc0 : resnetBranchCodeword width θ 0 x₀ 0 = true := by
    rw [resnetBranchCodeword_apply, codewordSign_eq_true]
    change (0 : ℝ) < ((θ 0).1 *ᵥ evalResNet width θ x₀ 0) 0 + (θ 0).2.1 0
    rw [evalResNet_zero]
    norm_num [θ, nonvacResNetParams, Matrix.mulVec, dotProduct, x₀]
  have hc1 : resnetBranchCodeword width θ 0 x₁ 0 = false := by
    rw [resnetBranchCodeword_apply, codewordSign_eq_false]
    change ((θ 0).1 *ᵥ evalResNet width θ x₁ 0) 0 + (θ 0).2.1 0 ≤ 0
    rw [evalResNet_zero]
    norm_num [θ, nonvacResNetParams, Matrix.mulVec, dotProduct, x₁]
  have hJne : resnetGlobalCodeword width θ 2 le_rfl x₀ ≠
      resnetGlobalCodeword width θ 2 le_rfl x₁ := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp only [resnetGlobalCodeword_apply] at h00
    change resnetBranchCodeword width θ 0 x₀ 0 = resnetBranchCodeword width θ 0 x₁ 0 at h00
    rw [hc0, hc1] at h00
    exact Bool.false_ne_true h00.symm
  have heq : evalResNet width θ x₀ ⟨2, by omega⟩ = evalResNet width θ x₁ ⟨2, by omega⟩ := by
    change evalResNet width θ x₀ 2 = evalResNet width θ x₁ 2
    rw [nonvacResNet_eval_two, nonvacResNet_eval_two]
    ext r
    fin_cases r
    norm_num [x₀, x₁]
  refine ⟨1, θ, x₀, x₁, hskip, hne, hJne, heq, ?_⟩
  let U : Set (Fin 1 → ℝ) := Set.univ
  let f : U → Fin 1 → ℝ := fun x ↦ evalResNet width θ x.1 ⟨2, by omega⟩
  let G : ((j : Fin 2) → Fin 1 → Bool) → Set U :=
    fun J ↦ {x | x.1 ∈ resnetCodewordSet width θ 2 le_rfl U J}
  refine ⟨fiberClass f ⟨x₀, mem_univ _⟩, ?_⟩
  rw [mem_resnetOverlapDecomposition_iff]
  refine ⟨⟨x₀, mem_univ _⟩, rfl, (isOverlapPoint_iff_exists_ne f G _).mpr ?_⟩
  refine ⟨resnetGlobalCodeword width θ 2 le_rfl x₀, resnetGlobalCodeword width θ 2 le_rfl x₁,
    hJne, ⟨⟨x₀, mem_univ _⟩, ⟨mem_univ _, rfl⟩, rfl⟩,
    ⟨⟨x₁, mem_univ _⟩, ⟨mem_univ _, rfl⟩, heq.symm⟩⟩

private def biasWitnessW : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(2 : ℝ), -2], ![2, -2]]

private def biasWitnessZeroParams : ResNetParams (fun _ : Fin 2 ↦ 2) :=
  fun _ ↦ (biasWitnessW, ![0, 0], 1)

private def biasWitnessShiftedParams : ResNetParams (fun _ : Fin 2 ↦ 2) :=
  fun _ ↦ (biasWitnessW, ![0, 4], 1)

private theorem biasWitnessZero_eval (x : Fin 2 → ℝ) :
    evalResNet (fun _ : Fin 2 ↦ 2) biasWitnessZeroParams x 1 =
      ![max 0 (2 * x 0 - 2 * x 1) + x 0, max 0 (2 * x 0 - 2 * x 1) + x 1] := by
  change evalResNet _ biasWitnessZeroParams x (0 : Fin 1).succ = _
  rw [evalResNet_succ]
  simp only [Fin.castSucc_zero, evalResNet_zero]
  ext r
  fin_cases r <;>
    simp [biasWitnessZeroParams, biasWitnessW, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      sub_eq_add_neg]

private theorem biasWitnessShifted_eval (x : Fin 2 → ℝ) :
    evalResNet (fun _ : Fin 2 ↦ 2) biasWitnessShiftedParams x 1 =
      ![max 0 (2 * x 0 - 2 * x 1) + x 0, max 0 (2 * x 0 - 2 * x 1 + 4) + x 1] := by
  change evalResNet _ biasWitnessShiftedParams x (0 : Fin 1).succ = _
  rw [evalResNet_succ]
  simp only [Fin.castSucc_zero, evalResNet_zero]
  ext r
  fin_cases r <;>
    simp [biasWitnessShiftedParams, biasWitnessW, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      sub_eq_add_neg]

/-- Counterexample to the informal remark in `main.tex:721` ("we shall ignore the biases `b_l` as
they do not impact the presence of overlaps"): keeping weights `W`, identity skip connections
`M = 1`, and widths fixed, changing only the bias `b` can turn a globally injective ResNet with
empty overlap decomposition into one with a nonempty overlap decomposition. -/
theorem resnet_bias_affects_overlap_witness :
    ∃ (L d : ℕ) (θ₀ θ₁ : ResNetParams (fun _ : Fin (L + 1) ↦ d)),
      0 < L ∧
      (∀ i, (θ₀ i).1 = (θ₁ i).1 ∧ (θ₀ i).2.2 = (θ₁ i).2.2) ∧
      (∀ i, (θ₀ i).2.2 = 1) ∧
      Function.Injective (fun x ↦ evalResNet (fun _ ↦ d) θ₀ x (Fin.last L)) ∧
      resnetOverlapDecomposition (fun _ ↦ d) θ₀ L le_rfl Set.univ = ∅ ∧
      (resnetOverlapDecomposition (fun _ ↦ d) θ₁ L le_rfl Set.univ).Nonempty := by
  let width : Fin 2 → ℕ := fun _ ↦ 2
  let θ₀ := biasWitnessZeroParams
  let θ₁ := biasWitnessShiftedParams
  have hinj : Function.Injective (fun x ↦ evalResNet width θ₀ x (Fin.last 1)) := by
    intro x y hxy
    have h0 := congrFun hxy 0
    have h1 := congrFun hxy 1
    change evalResNet width θ₀ x 1 0 = evalResNet width θ₀ y 1 0 at h0
    change evalResNet width θ₀ x 1 1 = evalResNet width θ₀ y 1 1 at h1
    rw [biasWitnessZero_eval, biasWitnessZero_eval] at h0 h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    have hdiff : x 0 - x 1 = y 0 - y 1 := by linarith
    have hm : max 0 (2 * x 0 - 2 * x 1) = max 0 (2 * y 0 - 2 * y 1) := by
      rw [show 2 * x 0 - 2 * x 1 = 2 * (x 0 - x 1) by ring,
        show 2 * y 0 - 2 * y 1 = 2 * (y 0 - y 1) by ring, hdiff]
    have hx0 : x 0 = y 0 := by linarith
    have hx1 : x 1 = y 1 := by linarith
    ext i
    fin_cases i
    · exact hx0
    · exact hx1
  have hempty : resnetOverlapDecomposition width θ₀ 1 le_rfl Set.univ = ∅ := by
    refine resnetOverlapDecomposition_eq_empty_of_injective width θ₀ 1 le_rfl Set.univ ?_
    intro x y hxy
    exact Subtype.ext (hinj hxy)
  let x₀ : Fin 2 → ℝ := ![-1, 0]
  let x₁ : Fin 2 → ℝ := ![-3, -4]
  have hc0 : resnetBranchCodeword width θ₁ 0 x₀ 0 = false := by
    rw [resnetBranchCodeword_apply, codewordSign_eq_false]
    change ((θ₁ 0).1 *ᵥ evalResNet width θ₁ x₀ 0) 0 + (θ₁ 0).2.1 0 ≤ 0
    rw [evalResNet_zero]
    norm_num [θ₁, biasWitnessShiftedParams, biasWitnessW, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, x₀]
  have hc1 : resnetBranchCodeword width θ₁ 0 x₁ 0 = true := by
    rw [resnetBranchCodeword_apply, codewordSign_eq_true]
    change (0 : ℝ) < ((θ₁ 0).1 *ᵥ evalResNet width θ₁ x₁ 0) 0 + (θ₁ 0).2.1 0
    rw [evalResNet_zero]
    norm_num [θ₁, biasWitnessShiftedParams, biasWitnessW, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, x₁]
  have hJne : resnetGlobalCodeword width θ₁ 1 le_rfl x₀ ≠
      resnetGlobalCodeword width θ₁ 1 le_rfl x₁ := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp only [resnetGlobalCodeword_apply] at h00
    change resnetBranchCodeword width θ₁ 0 x₀ 0 = resnetBranchCodeword width θ₁ 0 x₁ 0 at h00
    rw [hc0, hc1] at h00
    exact Bool.false_ne_true h00
  have heq : evalResNet width θ₁ x₀ ⟨1, by omega⟩ = evalResNet width θ₁ x₁ ⟨1, by omega⟩ := by
    change evalResNet width θ₁ x₀ 1 = evalResNet width θ₁ x₁ 1
    rw [biasWitnessShifted_eval, biasWitnessShifted_eval]
    ext r
    fin_cases r <;> norm_num [x₀, x₁]
  refine ⟨1, 2, θ₀, θ₁, Nat.one_pos, fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ rfl, hinj, hempty, ?_⟩
  let U : Set (Fin 2 → ℝ) := Set.univ
  let f : U → Fin 2 → ℝ := fun x ↦ evalResNet width θ₁ x.1 ⟨1, by omega⟩
  let G : ((j : Fin 1) → Fin 2 → Bool) → Set U :=
    fun J ↦ {x | x.1 ∈ resnetCodewordSet width θ₁ 1 le_rfl U J}
  refine ⟨fiberClass f ⟨x₀, mem_univ _⟩, ?_⟩
  rw [mem_resnetOverlapDecomposition_iff]
  refine ⟨⟨x₀, mem_univ _⟩, rfl, (isOverlapPoint_iff_exists_ne f G _).mpr ?_⟩
  refine ⟨resnetGlobalCodeword width θ₁ 1 le_rfl x₀, resnetGlobalCodeword width θ₁ 1 le_rfl x₁,
    hJne, ⟨⟨x₀, mem_univ _⟩, ⟨mem_univ _, rfl⟩, rfl⟩,
    ⟨⟨x₁, mem_univ _⟩, ⟨mem_univ _, rfl⟩, heq.symm⟩⟩

end Papers.arxiv_2502_01360
