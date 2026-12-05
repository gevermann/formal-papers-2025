module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsemo Aristide, "The algebra and the
   geometry aspect of Deep learning", arXiv:2510.18862v1, https://arxiv.org/abs/2510.18862.
   Original paper copyright (c) 2025 Tsemo Aristide, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.BarronRidge
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Papers.arxiv_2510_18862.MatrixCalculus

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Deep Neural Networks, Softmax Calculus, ReLU Distributional Derivative, and Backpropagation

Formalization of layered neural networks, softmax Jacobians, the distributional derivative of ReLU,
and backpropagation from Tsemo Aristide, *The algebra and the geometry aspect of Deep learning*
(`arXiv:2510.18862v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* **Architecture & forward pass**: `DeepNetworkArchitecture`, `layerWidth`,
  `sum_layerWidth_eq_card`, `vecSoftmax`, `LayerWeights`, `batchAffine`, `forwardPreAct`,
  `forwardAct`, `networkOutput`, `predictedClass`, `crossEntropyLoss`,
  `crossEntropyLoss_oneHot`, `crossEntropyLoss_nonneg`.
* **Softmax & ReLU calculus**: `hasFDerivAt_vecSoftmax`, `hasDerivAt_vecSoftmax_diag`,
  `hasDerivAt_vecSoftmax_offDiag`, `reluDeriv`, and `relu_distributional_deriv`.
* **Backpropagation & initialization**: `hasGradientAt_crossEntropy_rowSoftmax`,
  `backprop_lastLayer_invN_erratum_counterexample`, `backprop_hidden_grad`, `backprop_preAct_grad`,
  `backprop_weight_grad`, `backprop_bias_grad`, `hasGradientAt_networkCrossEntropyLoss_weight`,
  `fderiv_networkCrossEntropyLoss_bias`, `zero_init_symmetry_collapse`, and
  `deepBackprop_twoLayer_nonvacuity`.
-/

public section

namespace Papers.arxiv_2510_18862

open TopologicalSpace
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius Distributions

section Architecture

universe u

/-- A layered neural network architecture of depth `d + 1`, consisting of a finite node type `G`
partitioned into `d + 1` pairwise disjoint layers `G_0, G_1, ..., G_d`. -/
structure DeepNetworkArchitecture (d : ℕ) : Type (u + 1) where
  /-- The underlying finite node type of the network. -/
  G : Type u
  [instFintype : Fintype G]
  [instDecidableEq : DecidableEq G]
  /-- Partition of `G` into `d + 1` layers. -/
  layers : Fin (d + 1) → Finset G
  /-- Distinct layers are pairwise disjoint. -/
  pairwiseDisjoint : (Set.univ : Set (Fin (d + 1))).PairwiseDisjoint layers
  /-- The union of all layers covers `G`. -/
  biUnion_layers : Finset.univ.biUnion layers = Finset.univ

attribute [local instance]
  DeepNetworkArchitecture.instFintype DeepNetworkArchitecture.instDecidableEq

/-- Width `n_i = |G_i|` of the `i`-th layer in a `DeepNetworkArchitecture`. -/
def layerWidth {d : ℕ} (net : DeepNetworkArchitecture.{u} d) (i : Fin (d + 1)) : ℕ :=
  (net.layers i).card

/-- Unapplied definitional equation for `layerWidth`. -/
theorem layerWidth_def {d : ℕ} : (layerWidth (d := d) : DeepNetworkArchitecture.{u} d → _) =
    fun net i ↦ (net.layers i).card := by rfl

/-- Evaluation of `layerWidth` on a network architecture and layer index. -/
@[simp] theorem layerWidth_apply {d : ℕ} (net : DeepNetworkArchitecture.{u} d) (i : Fin (d + 1)) :
    layerWidth net i = (net.layers i).card := by rfl

/-- Every node in a `DeepNetworkArchitecture` belongs to a unique layer `G_i`. -/
theorem DeepNetworkArchitecture.existsUnique_layer {d : ℕ} (net : DeepNetworkArchitecture.{u} d)
    (g : net.G) : ∃! i : Fin (d + 1), g ∈ net.layers i := by
  obtain ⟨i, _, hgi⟩ := Finset.mem_biUnion.mp (net.biUnion_layers.symm ▸ Finset.mem_univ g)
  exact ⟨i, hgi, fun j hgj ↦ by_contra fun hji ↦ Finset.disjoint_left.mp
    (net.pairwiseDisjoint (Set.mem_univ j) (Set.mem_univ i) hji) hgj hgi⟩

/-- The sum of the layer widths `n_0 + ... + n_d` equals the total number of nodes `|G|`. -/
theorem sum_layerWidth_eq_card {d : ℕ} (net : DeepNetworkArchitecture.{u} d) :
    ∑ i : Fin (d + 1), layerWidth net i = Fintype.card net.G := by
  simp only [layerWidth_apply]
  have hpw : ((Finset.univ : Finset (Fin (d + 1))) : Set (Fin (d + 1))).PairwiseDisjoint
      net.layers := by simpa only [Finset.coe_univ] using net.pairwiseDisjoint
  rw [← Finset.card_biUnion hpw, net.biUnion_layers, Finset.card_univ]

/-- Canonical `DeepNetworkArchitecture` realizing prescribed layer widths `n : Fin (d + 1) → ℕ`. -/
def canonicalArchitecture {d : ℕ} (n : Fin (d + 1) → ℕ) : DeepNetworkArchitecture.{0} d where
  G := Σ i : Fin (d + 1), Fin (n i)
  layers i := Finset.univ.map ⟨Sigma.mk i, sigma_mk_injective⟩
  pairwiseDisjoint i _ j _ hij := Finset.disjoint_left.mpr fun _ hxi hxj ↦ by
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hxi; obtain ⟨b, _, heq⟩ := Finset.mem_map.mp hxj
    exact hij (congrArg Sigma.fst heq).symm
  biUnion_layers := by
    ext ⟨i, a⟩; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map,
      Function.Embedding.coeFn_mk, true_and, iff_true]; exact ⟨i, a, rfl⟩

/-- The `i`-th layer of `canonicalArchitecture n` has width `n i`. -/
theorem layerWidth_canonicalArchitecture {d : ℕ} (n : Fin (d + 1) → ℕ) (i : Fin (d + 1)) :
    layerWidth (canonicalArchitecture n) i = n i := by
  simp only [layerWidth_apply, canonicalArchitecture, Finset.card_map, Finset.card_univ,
    Fintype.card_fin]

end Architecture

section ForwardAndLoss

/-- Vector softmax on `ℝ^m`, defined via `Finset.univ.softmax`. -/
noncomputable def vecSoftmax {m : ℕ} (x : Fin m → ℝ) (i : Fin m) : ℝ := Finset.univ.softmax x i
/-- Unapplied definitional equation for `vecSoftmax`. -/
theorem vecSoftmax_def {m : ℕ} : (vecSoftmax (m := m)) = fun x i ↦ Finset.univ.softmax x i := by rfl
/-- Evaluation of `vecSoftmax` in terms of `Finset.softmax`. -/
@[simp] theorem vecSoftmax_apply {m : ℕ} (x : Fin m → ℝ) (i : Fin m) :
    vecSoftmax x i = Finset.univ.softmax x i := by rfl

/-- Explicit exponential-ratio formula for `vecSoftmax`. -/
theorem vecSoftmax_eq_exp_div_sum {m : ℕ} (x : Fin m → ℝ) (i : Fin m) :
    vecSoftmax x i = Real.exp (x i) / ∑ j : Fin m, Real.exp (x j) := by
  rw [vecSoftmax_apply, Finset.softmax_apply]

/-- Every coordinate of `vecSoftmax x` is strictly positive when `0 < m`. -/
theorem vecSoftmax_pos {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ) (i : Fin m) : 0 < vecSoftmax x i :=
  Finset.softmax_pos ⟨⟨0, hm⟩, Finset.mem_univ _⟩ x i

private lemma vecSoftmax_pos_of_index {m : ℕ} (x : Fin m → ℝ) (i : Fin m) : 0 < vecSoftmax x i :=
  Finset.softmax_pos ⟨i, Finset.mem_univ i⟩ x i

/-- Every coordinate of `vecSoftmax x` is nonnegative. -/
theorem vecSoftmax_nonneg {m : ℕ} (x : Fin m → ℝ) (i : Fin m) : 0 ≤ vecSoftmax x i :=
  Finset.softmax_nonneg Finset.univ x i

/-- Every coordinate of `vecSoftmax x` is at most `1`. -/
theorem vecSoftmax_le_one {m : ℕ} (x : Fin m → ℝ) (i : Fin m) : vecSoftmax x i ≤ 1 :=
  Finset.softmax_le_one x (Finset.mem_univ i)

/-- The coordinates of `vecSoftmax x` sum to `1` when `0 < m`. -/
theorem sum_vecSoftmax_eq_one {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ) :
    ∑ i : Fin m, vecSoftmax x i = 1 := Finset.sum_softmax ⟨⟨0, hm⟩, Finset.mem_univ _⟩ x

/-- At a constant vector, `vecSoftmax` assigns equal weight `1 / m` to every coordinate. -/
theorem vecSoftmax_const {m : ℕ} (c : ℝ) (i : Fin m) :
    vecSoftmax (fun _ : Fin m ↦ c) i = (m : ℝ)⁻¹ := by
  simpa only [vecSoftmax_apply, Finset.card_univ, Fintype.card_fin] using
    Finset.softmax_const (s := (Finset.univ : Finset (Fin m))) ⟨i, Finset.mem_univ i⟩ c i

/-- Entrywise ReLU activation applied to a matrix `Z : Matrix (Fin N) (Fin m) ℝ`. -/
def reluMatrix {N m : ℕ} (Z : Matrix (Fin N) (Fin m) ℝ) : Matrix (Fin N) (Fin m) ℝ :=
  Matrix.of fun l j ↦ Real.relu (Z l j)
/-- Unapplied definitional equation for `reluMatrix`. -/
theorem reluMatrix_def {N m : ℕ} :
    (reluMatrix (N := N) (m := m)) = fun Z ↦ Matrix.of fun l j ↦ Real.relu (Z l j) := by rfl
/-- Entrywise evaluation of `reluMatrix`. -/
@[simp] theorem reluMatrix_apply {N m : ℕ} (Z : Matrix (Fin N) (Fin m) ℝ) (l : Fin N) (j : Fin m) :
    reluMatrix Z l j = Real.relu (Z l j) := by rfl
/-- `reluMatrix` maps the zero matrix to the zero matrix. -/
theorem reluMatrix_zero {N m : ℕ} : reluMatrix (0 : Matrix (Fin N) (Fin m) ℝ) = 0 := by
  ext l j; simp only [reluMatrix_apply, Matrix.zero_apply, Real.relu_zero]

/-- Row-wise softmax activation applied independently to each sample row of `Z`. -/
noncomputable def rowSoftmax {N m : ℕ} (Z : Matrix (Fin N) (Fin m) ℝ) : Matrix (Fin N) (Fin m) ℝ :=
  Matrix.of fun l j ↦ vecSoftmax (Z l) j
/-- Unapplied definitional equation for `rowSoftmax`. -/
theorem rowSoftmax_def {N m : ℕ} :
    (rowSoftmax (N := N) (m := m)) = fun Z ↦ Matrix.of fun l j ↦ vecSoftmax (Z l) j := by rfl
/-- Entrywise evaluation of `rowSoftmax`. -/
@[simp] theorem rowSoftmax_apply {N m : ℕ} (Z : Matrix (Fin N) (Fin m) ℝ) (l : Fin N) (j : Fin m) :
    rowSoftmax Z l j = vecSoftmax (Z l) j := by rfl
/-- Every entry of `rowSoftmax Z` is strictly positive. -/
theorem rowSoftmax_pos {N m : ℕ} (Z : Matrix (Fin N) (Fin m) ℝ) (l : Fin N) (j : Fin m) :
    0 < rowSoftmax Z l j := vecSoftmax_pos_of_index (Z l) j
/-- Every entry of `rowSoftmax Z` is nonnegative. -/
theorem rowSoftmax_nonneg {N m : ℕ} (Z : Matrix (Fin N) (Fin m) ℝ) (l : Fin N) (j : Fin m) :
    0 ≤ rowSoftmax Z l j := vecSoftmax_nonneg (Z l) j
/-- Every row of `rowSoftmax Z` sums to `1` when `0 < m`. -/
theorem sum_rowSoftmax_eq_one {N m : ℕ} (hm : 0 < m) (Z : Matrix (Fin N) (Fin m) ℝ) (l : Fin N) :
    ∑ j : Fin m, rowSoftmax Z l j = 1 := sum_vecSoftmax_eq_one hm (Z l)

/-- Weight matrix `W : ℝ^{n_in × n_out}` and bias vector `b : ℝ^{n_out}` for a dense layer. -/
structure LayerWeights (n_in n_out : ℕ) where
  /-- Layer weight matrix. -/
  W : Matrix (Fin n_in) (Fin n_out) ℝ
  /-- Layer bias vector broadcast across batch rows. -/
  b : Fin n_out → ℝ

/-- Batched affine transformation `H * W + 1_N bᵀ` sending `H : ℝ^{N × n_in}` to `ℝ^{N × n_out}`. -/
def batchAffine {N n_in n_out : ℕ} (H : Matrix (Fin N) (Fin n_in) ℝ)
    (W : Matrix (Fin n_in) (Fin n_out) ℝ) (b : Fin n_out → ℝ) : Matrix (Fin N) (Fin n_out) ℝ :=
  Matrix.of fun i j ↦ (H * W) i j + b j
/-- Unapplied definitional equation for `batchAffine`. -/
theorem batchAffine_def {N n_in n_out : ℕ} :
    (batchAffine (N := N) (n_in := n_in) (n_out := n_out)) =
      fun H W b ↦ Matrix.of fun i j ↦ (H * W) i j + b j := by rfl
/-- Entrywise evaluation of `batchAffine`. -/
@[simp] theorem batchAffine_apply {N n_in n_out : ℕ} (H : Matrix (Fin N) (Fin n_in) ℝ)
    (W : Matrix (Fin n_in) (Fin n_out) ℝ) (b : Fin n_out → ℝ) (i : Fin N) (j : Fin n_out) :
    batchAffine H W b i j = (H * W) i j + b j := by rfl
/-- Matrix-sum decomposition `batchAffine H W b = H * W + replicateRow b`. -/
theorem batchAffine_eq_mul_add_replicateRow {N n_in n_out : ℕ}
    (H : Matrix (Fin N) (Fin n_in) ℝ) (W : Matrix (Fin n_in) (Fin n_out) ℝ) (b : Fin n_out → ℝ) :
    batchAffine H W b = H * W + Matrix.replicateRow (Fin N) b := by
  ext i j; simp only [batchAffine_apply, Matrix.add_apply, Matrix.replicateRow_apply]

/-- Recursive post-activation matrices `H_k` (`0 ≤ k ≤ d`): `H_0 = X`, `reluMatrix` for `k < d`,
and `rowSoftmax` at `k = d`. -/
noncomputable def forwardAct (d : ℕ) {N : ℕ} (n : ℕ → ℕ)
    (params : (i : Fin d) → LayerWeights (n i.1) (n (i.1 + 1))) (X : Matrix (Fin N) (Fin (n 0)) ℝ) :
    (k : ℕ) → k ≤ d → Matrix (Fin N) (Fin (n k)) ℝ
  | 0, _ => X
  | m + 1, hm1 =>
    let Z := batchAffine (forwardAct d n params X m (Nat.le_of_succ_le hm1))
      (params ⟨m, hm1⟩).W (params ⟨m, hm1⟩).b
    if m + 1 < d then reluMatrix Z else rowSoftmax Z

/-- Pre-activation matrix `Z_k = H_{k-1} W_k + b_k` at layer `k` (`1 ≤ k ≤ d`). -/
noncomputable def forwardPreAct (d : ℕ) {N : ℕ} (n : ℕ → ℕ)
    (params : (i : Fin d) → LayerWeights (n i.1) (n (i.1 + 1))) (X : Matrix (Fin N) (Fin (n 0)) ℝ) :
    (k : ℕ) → 1 ≤ k → k ≤ d → Matrix (Fin N) (Fin (n k)) ℝ
  | 0, hk1, _ => absurd hk1 (by decide)
  | m + 1, _, hm1 => batchAffine (forwardAct d n params X m (Nat.le_of_succ_le hm1))
      (params ⟨m, hm1⟩).W (params ⟨m, hm1⟩).b

/-- At layer `0`, `forwardAct` returns the input dataset matrix `X`. -/
@[simp] theorem forwardAct_zero (d : ℕ) {N : ℕ} (n : ℕ → ℕ)
    (params : (i : Fin d) → LayerWeights (n i.1) (n (i.1 + 1)))
    (X : Matrix (Fin N) (Fin (n 0)) ℝ) (h0 : 0 ≤ d) : forwardAct d n params X 0 h0 = X := by rfl

/-- Recursive pre-activation step `Z_{m+1} = batchAffine H_m W_{m+1} b_{m+1}`. -/
@[simp] theorem forwardPreAct_succ (d : ℕ) {N : ℕ} (n : ℕ → ℕ)
    (params : (i : Fin d) → LayerWeights (n i.1) (n (i.1 + 1))) (X : Matrix (Fin N) (Fin (n 0)) ℝ)
    (m : ℕ) (hm1 : 1 ≤ m + 1) (hmd : m + 1 ≤ d) :
    forwardPreAct d n params X (m + 1) hm1 hmd =
      batchAffine (forwardAct d n params X m (Nat.le_of_succ_le hmd))
        (params ⟨m, hmd⟩).W (params ⟨m, hmd⟩).b := by rfl

/-- Recursive post-activation step `H_k` for `1 ≤ k ≤ d` in terms of `forwardPreAct`. -/
theorem forwardAct_eq_ite_forwardPreAct (d : ℕ) {N : ℕ} (n : ℕ → ℕ)
    (params : (i : Fin d) → LayerWeights (n i.1) (n (i.1 + 1))) (X : Matrix (Fin N) (Fin (n 0)) ℝ)
    (k : ℕ) (hk1 : 1 ≤ k) (hkd : k ≤ d) : forwardAct d n params X k hkd =
      if k < d then reluMatrix (forwardPreAct d n params X k hk1 hkd)
      else rowSoftmax (forwardPreAct d n params X k hk1 hkd) := by
  cases k with
  | zero => exact absurd hk1 (by decide)
  | succ _ => rfl

/-- For every hidden layer `1 ≤ k < d`, `H_k = reluMatrix Z_k`. -/
theorem forwardAct_eq_reluMatrix_of_lt (d : ℕ) {N : ℕ} (n : ℕ → ℕ)
    (params : (i : Fin d) → LayerWeights (n i.1) (n (i.1 + 1))) (X : Matrix (Fin N) (Fin (n 0)) ℝ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k < d) :
    forwardAct d n params X k hk.le = reluMatrix (forwardPreAct d n params X k hk1 hk.le) := by
  rw [forwardAct_eq_ite_forwardPreAct d n params X k hk1 hk.le,
    ite_eq_left_iff.mpr fun h ↦ (h hk).elim]

/-- At the output layer `k = d` (`1 ≤ d`), `H_d = rowSoftmax Z_d`. -/
theorem forwardAct_last_eq_rowSoftmax (d : ℕ) {N : ℕ} (n : ℕ → ℕ)
    (params : (i : Fin d) → LayerWeights (n i.1) (n (i.1 + 1))) (X : Matrix (Fin N) (Fin (n 0)) ℝ)
    (hd : 1 ≤ d) :
    forwardAct d n params X d le_rfl = rowSoftmax (forwardPreAct d n params X d hd le_rfl) := by
  rw [forwardAct_eq_ite_forwardPreAct d n params X d hd le_rfl,
    ite_eq_right_iff.mpr fun h ↦ (lt_irrefl d h).elim]

/-- Final network prediction matrix `Ŷ = H_d` for a depth-`d` network (`N × n_d`). -/
noncomputable def networkOutput (d : ℕ) {N : ℕ} (n : ℕ → ℕ)
    (params : (i : Fin d) → LayerWeights (n i.1) (n (i.1 + 1))) (X : Matrix (Fin N) (Fin (n 0)) ℝ) :
    Matrix (Fin N) (Fin (n d)) ℝ := forwardAct d n params X d le_rfl
/-- Unapplied definitional equation for `networkOutput`. -/
theorem networkOutput_def (d : ℕ) {N : ℕ} (n : ℕ → ℕ) :
    (networkOutput d (N := N) n) = fun params X ↦ forwardAct d n params X d le_rfl := by rfl
/-- Evaluation of `networkOutput` at parameters `params` and input matrix `X`. -/
@[simp] theorem networkOutput_apply (d : ℕ) {N : ℕ} (n : ℕ → ℕ)
    (params : (i : Fin d) → LayerWeights (n i.1) (n (i.1 + 1))) (X : Matrix (Fin N) (Fin (n 0)) ℝ) :
    networkOutput d n params X = forwardAct d n params X d le_rfl := by rfl

/-- Every entry of `Ŷ = H_d` is strictly positive when `1 ≤ d`. -/
theorem forwardAct_last_pos (d : ℕ) {N : ℕ} (n : ℕ → ℕ)
    (params : (i : Fin d) → LayerWeights (n i.1) (n (i.1 + 1))) (X : Matrix (Fin N) (Fin (n 0)) ℝ)
    (hd : 1 ≤ d) (l : Fin N) (j : Fin (n d)) : 0 < forwardAct d n params X d le_rfl l j := by
  rw [forwardAct_last_eq_rowSoftmax d n params X hd]; exact rowSoftmax_pos _ l j

/-- Every sample row of `Ŷ = H_d` sums to `1` when `1 ≤ d` and `0 < n d`. -/
theorem sum_forwardAct_last_row_eq_one (d : ℕ) {N : ℕ} (n : ℕ → ℕ)
    (params : (i : Fin d) → LayerWeights (n i.1) (n (i.1 + 1))) (X : Matrix (Fin N) (Fin (n 0)) ℝ)
    (hd : 1 ≤ d) (hnd : 0 < n d) (l : Fin N) :
    ∑ j : Fin (n d), forwardAct d n params X d le_rfl l j = 1 := by
  rw [forwardAct_last_eq_rowSoftmax d n params X hd]; exact sum_rowSoftmax_eq_one hnd _ l

/-- Predicted class label `ŷ_l ∈ argmax_j Ŷ_{l j}` for sample `l` when `0 < n_d`. -/
noncomputable def predictedClass {N n_d : ℕ} (hnd : 0 < n_d)
    (Yhat : Matrix (Fin N) (Fin n_d) ℝ) (l : Fin N) : Fin n_d :=
  (Finset.exists_max_image Finset.univ (Yhat l) ⟨⟨0, hnd⟩, Finset.mem_univ _⟩).choose

/-- `predictedClass` maximizes the predicted probability across all classes `j : Fin n_d`. -/
theorem le_predictedClass {N n_d : ℕ} (hnd : 0 < n_d)
    (Yhat : Matrix (Fin N) (Fin n_d) ℝ) (l : Fin N) (j : Fin n_d) :
    Yhat l j ≤ Yhat l (predictedClass hnd Yhat l) :=
  (Finset.exists_max_image Finset.univ (Yhat l) ⟨⟨0, hnd⟩, Finset.mem_univ _⟩).choose_spec.2
    j (Finset.mem_univ j)

/-- Empirical multiclass cross-entropy loss `-(1 / N) * ∑ i, ∑ j, Y_{i j} * log(Ŷ_{i j})`. -/
noncomputable def crossEntropyLoss {N n_d : ℕ} (Yhat Y : Matrix (Fin N) (Fin n_d) ℝ) : ℝ :=
  -(N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin n_d, Y i j * Real.log (Yhat i j)
/-- Unapplied definitional equation for `crossEntropyLoss`. -/
theorem crossEntropyLoss_def {N n_d : ℕ} : (crossEntropyLoss (N := N) (n_d := n_d)) =
    fun Yhat Y ↦ -(N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin n_d, Y i j * Real.log (Yhat i j) := by rfl
/-- Evaluation of `crossEntropyLoss` at prediction matrix `Yhat` and target matrix `Y`. -/
@[simp] theorem crossEntropyLoss_apply {N n_d : ℕ} (Yhat Y : Matrix (Fin N) (Fin n_d) ℝ) :
    crossEntropyLoss Yhat Y =
      -(N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin n_d, Y i j * Real.log (Yhat i j) := by rfl

/-- One-hot label matrix `Y : ℝ^{N × n_d}` encoding class indices `labels : Fin N → Fin n_d`. -/
def oneHotMatrix {N n_d : ℕ} (labels : Fin N → Fin n_d) : Matrix (Fin N) (Fin n_d) ℝ :=
  Matrix.of fun i j ↦ if j = labels i then 1 else 0
/-- Unapplied definitional equation for `oneHotMatrix`. -/
theorem oneHotMatrix_def {N n_d : ℕ} : (oneHotMatrix (N := N) (n_d := n_d)) =
    fun labels ↦ Matrix.of fun i j ↦ if j = labels i then 1 else 0 := by rfl
/-- Entrywise evaluation of `oneHotMatrix`. -/
@[simp] theorem oneHotMatrix_apply {N n_d : ℕ} (labels : Fin N → Fin n_d) (i : Fin N)
    (j : Fin n_d) : oneHotMatrix labels i j = if j = labels i then 1 else 0 := by rfl
/-- Entries of `oneHotMatrix labels` are nonnegative. -/
theorem oneHotMatrix_nonneg {N n_d : ℕ} (labels : Fin N → Fin n_d) (i : Fin N) (j : Fin n_d) :
    0 ≤ oneHotMatrix labels i j := by rw [oneHotMatrix_apply]; split_ifs <;> norm_num
/-- Every row of `oneHotMatrix labels` sums to `1`. -/
theorem sum_oneHotMatrix_row_eq_one {N n_d : ℕ} (labels : Fin N → Fin n_d) (i : Fin N) :
    ∑ j : Fin n_d, oneHotMatrix labels i j = 1 := by
  simp only [oneHotMatrix_apply, Finset.sum_ite_eq' Finset.univ (labels i), Finset.mem_univ,
    ↓reduceIte]

/-- For one-hot encoded labels `Y = oneHotMatrix labels`, each sample `i` contributes
`-(1 / N) * log(Ŷ_{i, labels i})` to `crossEntropyLoss`. -/
theorem crossEntropyLoss_oneHot {N n_d : ℕ} (Yhat : Matrix (Fin N) (Fin n_d) ℝ)
    (labels : Fin N → Fin n_d) : crossEntropyLoss Yhat (oneHotMatrix labels) =
      -(N : ℝ)⁻¹ * ∑ i : Fin N, Real.log (Yhat i (labels i)) := by
  rw [crossEntropyLoss_apply]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (labels i)]
  · simp only [oneHotMatrix_apply, ↓reduceIte, one_mul]
  · intro j _ hj; simp only [oneHotMatrix_apply, hj, ↓reduceIte, zero_mul]
  · intro hmem; exact (hmem (Finset.mem_univ (labels i))).elim

/-- Gibbs' inequality for `crossEntropyLoss` over probability-distribution rows. -/
theorem shannonEntropy_le_crossEntropyLoss {N n_d : ℕ} {Yhat Y : Matrix (Fin N) (Fin n_d) ℝ}
    (hY_nonneg : ∀ i j, 0 ≤ Y i j) (hY_sum : ∀ i : Fin N, ∑ j : Fin n_d, Y i j = 1)
    (hYhat_pos : ∀ i j, 0 < Yhat i j) (hYhat_sum : ∀ i : Fin N, ∑ j : Fin n_d, Yhat i j = 1) :
    -(N : ℝ)⁻¹ * (∑ i : Fin N, ∑ j : Fin n_d, Y i j * Real.log (Y i j)) ≤
      crossEntropyLoss Yhat Y := by
  rw [crossEntropyLoss_apply]
  have hrow : ∀ i : Fin N, ∑ j : Fin n_d, Y i j * Real.log (Yhat i j) ≤
      ∑ j : Fin n_d, Y i j * Real.log (Y i j) := fun i ↦ by
    have hpt : ∀ j : Fin n_d,
        Y i j * Real.log (Yhat i j) - Y i j * Real.log (Y i j) ≤ Yhat i j - Y i j := fun j ↦ by
      rcases eq_or_lt_of_le (hY_nonneg i j) with hy0 | hypos
      · rw [← hy0, zero_mul, zero_mul, sub_zero, sub_zero]; exact le_of_lt (hYhat_pos i j)
      · have hlog := Real.log_le_sub_one_of_pos (div_pos (hYhat_pos i j) hypos)
        rw [Real.log_div (ne_of_gt (hYhat_pos i j)) (ne_of_gt hypos)] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hypos)
        have h2 : Y i j * (Yhat i j / Y i j - 1) = Yhat i j - Y i j := by
          field_simp [ne_of_gt hypos]
        linarith
    have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hpt j
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hYhat_sum i, hY_sum i, sub_self] at hsum_le
    linarith
  exact mul_le_mul_of_nonpos_left (Finset.sum_le_sum fun i _ ↦ hrow i)
    (neg_nonpos.mpr (inv_nonneg.mpr (Nat.cast_nonneg N)))

/-- Nonnegativity of `crossEntropyLoss` for probability-distribution rows. -/
theorem crossEntropyLoss_nonneg {N n_d : ℕ} {Yhat Y : Matrix (Fin N) (Fin n_d) ℝ}
    (hY_nonneg : ∀ i j, 0 ≤ Y i j) (hY_sum : ∀ i : Fin N, ∑ j : Fin n_d, Y i j = 1)
    (hYhat_pos : ∀ i j, 0 < Yhat i j) (hYhat_sum : ∀ i : Fin N, ∑ j : Fin n_d, Yhat i j = 1) :
    0 ≤ crossEntropyLoss Yhat Y := by
  refine le_trans ?_ (shannonEntropy_le_crossEntropyLoss hY_nonneg hY_sum hYhat_pos hYhat_sum)
  have hsum_nonpos : ∑ i : Fin N, ∑ j : Fin n_d, Y i j * Real.log (Y i j) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ by
      rcases eq_or_lt_of_le (hY_nonneg i j) with hy0 | hypos
      · rw [← hy0, zero_mul]
      · have hle1 : Y i j ≤ 1 := by
          rw [← hY_sum i]; exact Finset.single_le_sum (fun k _ ↦ hY_nonneg i k) (Finset.mem_univ j)
        exact mul_nonpos_of_nonneg_of_nonpos hypos.le (Real.log_nonpos hypos.le hle1)
  exact mul_nonneg_of_nonpos_of_nonpos
    (neg_nonpos.mpr (inv_nonneg.mpr (Nat.cast_nonneg N))) hsum_nonpos

end ForwardAndLoss

section SoftmaxJacobian

/-- Entry `(i, j)` of the softmax Jacobian matrix `s_i * (δ_{i,j} - s_j)`. -/
def softmaxJacobianEntry {m : ℕ} (s : Fin m → ℝ) (i j : Fin m) : ℝ :=
  s i * ((if i = j then 1 else 0) - s j)
/-- Unapplied definitional equation for `softmaxJacobianEntry`. -/
theorem softmaxJacobianEntry_def {m : ℕ} :
    (softmaxJacobianEntry (m := m)) = fun s i j ↦ s i * ((if i = j then 1 else 0) - s j) := by rfl
/-- Evaluation of `softmaxJacobianEntry`. -/
@[simp] theorem softmaxJacobianEntry_apply {m : ℕ} (s : Fin m → ℝ) (i j : Fin m) :
    softmaxJacobianEntry s i j = s i * ((if i = j then 1 else 0) - s j) := by rfl
/-- Diagonal entry `s_i * (1 - s_i)` of `softmaxJacobianEntry`. -/
theorem softmaxJacobianEntry_diag {m : ℕ} (s : Fin m → ℝ) (i : Fin m) :
    softmaxJacobianEntry s i i = s i * (1 - s i) := by
  simp only [softmaxJacobianEntry_apply, ↓reduceIte]
/-- Off-diagonal entry `-s_i * s_j` of `softmaxJacobianEntry` for `i ≠ j`. -/
theorem softmaxJacobianEntry_offDiag {m : ℕ} (s : Fin m → ℝ) {i j : Fin m} (hij : i ≠ j) :
    softmaxJacobianEntry s i j = -s i * s j := by
  simp only [softmaxJacobianEntry_apply, hij, ↓reduceIte, zero_sub]; ring

/-- Continuous linear map representing the differential of `vecSoftmax` at `x : Fin m → ℝ`. -/
noncomputable def softmaxJacobianCLM {m : ℕ} (x : Fin m → ℝ) : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    ∑ j : Fin m, softmaxJacobianEntry (vecSoftmax x) i j • ContinuousLinearMap.proj j
/-- Coordinatewise evaluation of `softmaxJacobianCLM`. -/
@[simp] theorem softmaxJacobianCLM_apply {m : ℕ} (x dx : Fin m → ℝ) (i : Fin m) :
    softmaxJacobianCLM x dx i = ∑ j : Fin m, softmaxJacobianEntry (vecSoftmax x) i j * dx j := by
  simp only [softmaxJacobianCLM, ContinuousLinearMap.pi_apply, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]

/-- Full Fréchet derivative of `vecSoftmax` at `x : Fin m → ℝ`. -/
theorem hasFDerivAt_vecSoftmax {m : ℕ} (x : Fin m → ℝ) :
    HasFDerivAt vecSoftmax (softmaxJacobianCLM x) x := by
  refine hasFDerivAt_pi.mpr fun i ↦ ?_
  let S : ℝ := ∑ j : Fin m, Real.exp (x j)
  have hS_ne : S ≠ 0 := ne_of_gt (Finset.sum_pos (fun j _ ↦ Real.exp_pos (x j))
    ⟨i, Finset.mem_univ i⟩)
  have hnum : HasFDerivAt (fun y : Fin m → ℝ ↦ Real.exp (y i))
      (Real.exp (x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i) x :=
    HasDerivAt.comp_hasFDerivAt (h₂ := Real.exp) x (Real.hasDerivAt_exp (x i))
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).hasFDerivAt
  have hden : HasFDerivAt (fun y : Fin m → ℝ ↦ ∑ j : Fin m, Real.exp (y j))
      (∑ j : Fin m,
        Real.exp (x j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) x :=
    HasFDerivAt.fun_sum fun j _ ↦
      HasDerivAt.comp_hasFDerivAt (h₂ := Real.exp) x (Real.hasDerivAt_exp (x j))
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).hasFDerivAt
  have hinv : HasFDerivAt (fun y : Fin m → ℝ ↦ (∑ j : Fin m, Real.exp (y j))⁻¹)
      ((-(S ^ 2)⁻¹) • ∑ j : Fin m,
        Real.exp (x j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) x :=
    HasDerivAt.comp_hasFDerivAt (h₂ := Inv.inv) x (hasDerivAt_inv hS_ne) hden
  rw [show (fun y : Fin m → ℝ ↦ vecSoftmax y i) =
    (fun y ↦ Real.exp (y i)) * (fun y ↦ (∑ j : Fin m, Real.exp (y j))⁻¹) from
    funext fun y ↦ (vecSoftmax_eq_exp_div_sum y i).trans (div_eq_mul_inv _ _)]
  refine (hnum.mul hinv).congr_fderiv ?_
  ext dx
  simp only [add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, softmaxJacobianEntry_apply,
    vecSoftmax_eq_exp_div_sum]
  have hsplit :
      ∑ j : Fin m, Real.exp (x i) / S * ((if i = j then 1 else 0) - Real.exp (x j) / S) * dx j =
        (Real.exp (x i) / S) * (∑ j : Fin m, (if i = j then (1 : ℝ) else 0) * dx j) -
          (Real.exp (x i) / S ^ 2) * ∑ j : Fin m, Real.exp (x j) * dx j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hS_ne]
  have hdelta : ∑ j : Fin m, (if i = j then (1 : ℝ) else 0) * dx j = dx i := by
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, one_mul]
    · intro j _ hji; simp only [hji.symm, ↓reduceIte, zero_mul]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hsplit, hdelta, show (∑ j : Fin m, Real.exp (x j)) = S from rfl]; field_simp [hS_ne]; ring

/-- Coordinatewise formula for `fderiv ℝ vecSoftmax x dx i`. -/
theorem fderiv_vecSoftmax_apply {m : ℕ} (x dx : Fin m → ℝ) (i : Fin m) :
    fderiv ℝ vecSoftmax x dx i =
      ∑ j : Fin m, softmaxJacobianEntry (vecSoftmax x) i j * dx j := by
  rw [(hasFDerivAt_vecSoftmax x).fderiv, softmaxJacobianCLM_apply]

private lemma hasDerivAt_vecSoftmax_entry {m : ℕ} (x : Fin m → ℝ) (i j : Fin m) :
    HasDerivAt (fun t : ℝ ↦ vecSoftmax (Function.update x j t) i)
      (softmaxJacobianEntry (vecSoftmax x) i j) (x j) := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + (t - x j) • Pi.single j (1 : ℝ))
      (Pi.single j (1 : ℝ)) (x j) := by
    simpa only [one_smul] using
      (((hasDerivAt_id' (x j)).sub_const (x j)).smul_const (Pi.single j (1 : ℝ))).const_add x
  have hupd : HasDerivAt (fun t : ℝ ↦ Function.update x j t) (Pi.single j (1 : ℝ)) (x j) := by
    refine hline.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    ext k; by_cases hkj : k = j
    · subst hkj; simp only [Function.update_self, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
        smul_eq_mul, mul_one, add_sub_cancel]
    · simp only [Function.update_of_ne hkj, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hkj,
        smul_eq_mul, mul_zero, add_zero]
  have hf : HasFDerivAt vecSoftmax (softmaxJacobianCLM x) (Function.update x j (x j)) := by
    rw [Function.update_eq_self]; exact hasFDerivAt_vecSoftmax x
  have hcomp :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
      (x j) (hf.comp_hasDerivAt (x j) hupd)
  have hval : softmaxJacobianCLM x (Pi.single j 1) i = softmaxJacobianEntry (vecSoftmax x) i j := by
    rw [softmaxJacobianCLM_apply, Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same, mul_one]
    · intro k _ hkj; simp only [Pi.single_eq_of_ne hkj, mul_zero]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  simpa only [Function.comp_def, ContinuousLinearMap.proj_apply, hval] using hcomp

/-- Diagonal partial derivative of `vecSoftmax`: `∂s_i / ∂x_i = s_i * (1 - s_i)`. -/
theorem hasDerivAt_vecSoftmax_diag {m : ℕ} (x : Fin m → ℝ) (i : Fin m) :
    HasDerivAt (fun t : ℝ ↦ vecSoftmax (Function.update x i t) i)
      (vecSoftmax x i * (1 - vecSoftmax x i)) (x i) := by
  simpa only [softmaxJacobianEntry_diag] using hasDerivAt_vecSoftmax_entry x i i

/-- Off-diagonal partial derivative of `vecSoftmax`: `∂s_i / ∂x_j = -s_i * s_j` for `i ≠ j`. -/
theorem hasDerivAt_vecSoftmax_offDiag {m : ℕ} (x : Fin m → ℝ) {i j : Fin m} (hij : i ≠ j) :
    HasDerivAt (fun t : ℝ ↦ vecSoftmax (Function.update x j t) i)
      (-vecSoftmax x i * vecSoftmax x j) (x j) := by
  simpa only [softmaxJacobianEntry_offDiag _ hij] using hasDerivAt_vecSoftmax_entry x i j

end SoftmaxJacobian

section ReLUDistributionalDeriv

/-- Heaviside step function `r'(x) = 1` for `0 ≤ x` and `0` for `x < 0`. -/
noncomputable def reluDeriv (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0
/-- Unapplied definitional equation for `reluDeriv`. -/
theorem reluDeriv_def : reluDeriv = fun x : ℝ ↦ if 0 ≤ x then 1 else 0 := by rfl
/-- Pointwise evaluation of `reluDeriv`. -/
@[simp] theorem reluDeriv_apply (x : ℝ) : reluDeriv x = if 0 ≤ x then 1 else 0 := by rfl

/-- For `0 ≤ x`, `reluDeriv x = 1`. -/
theorem reluDeriv_of_nonneg {x : ℝ} (hx : 0 ≤ x) : reluDeriv x = 1 :=
  ite_eq_left_iff.mpr fun h ↦ (h hx).elim

/-- For `x < 0`, `reluDeriv x = 0`. -/
theorem reluDeriv_of_neg {x : ℝ} (hx : x < 0) : reluDeriv x = 0 :=
  ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hx h).elim

/-- Classical derivative of `Real.relu` at any `x > 0`. -/
theorem hasDerivAt_relu_of_pos {x : ℝ} (hx : 0 < x) : HasDerivAt Real.relu 1 x := by
  refine (hasDerivAt_id' x).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy using Real.relu_of_nonneg hy.le

/-- Classical derivative of `Real.relu` at any `x < 0`. -/
theorem hasDerivAt_relu_of_neg {x : ℝ} (hx : x < 0) : HasDerivAt Real.relu 0 x := by
  refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hx] with y hy using Real.relu_of_nonpos hy.le

/-- At any `x ≠ 0`, `Real.relu` is classically differentiable with derivative `reluDeriv x`. -/
theorem hasDerivAt_relu_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt Real.relu (reluDeriv x) x := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · rw [reluDeriv_of_neg hneg]; exact hasDerivAt_relu_of_neg hneg
  · exact (hx rfl).elim
  · rw [reluDeriv_of_nonneg hpos.le]; exact hasDerivAt_relu_of_pos hpos

/-- `Real.relu` is not classically differentiable at `0`. -/
theorem not_differentiableAt_relu_zero : ¬ DifferentiableAt ℝ Real.relu 0 := by
  intro hdiff
  have hd := (hasDerivAt_iff_tendsto_slope_zero).mp hdiff.hasDerivAt
  have hpos : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (Real.relu (0 + t) - Real.relu 0))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := tendsto_const_nhds.congr' <| by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [zero_add, Real.relu_zero, sub_zero, Real.relu_of_nonneg ht.le, smul_eq_mul,
      inv_mul_cancel₀ ht.ne']
  have hneg : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (Real.relu (0 + t) - Real.relu 0))
      (nhdsWithin 0 (Set.Iio 0)) (nhds 0) := tendsto_const_nhds.congr' <| by
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    simp only [zero_add, Real.relu_zero, sub_zero, Real.relu_of_nonpos ht.le, smul_eq_mul, mul_zero]
  have hp := tendsto_nhds_unique
    (hd.mono_left (nhdsWithin_mono 0 (s := Set.Ioi 0) fun _ hx ↦ ne_of_gt hx)) hpos
  have hn := tendsto_nhds_unique
    (hd.mono_left (nhdsWithin_mono 0 (s := Set.Iio 0) fun _ hx ↦ ne_of_lt hx)) hneg
  linarith

/-- `Real.relu` is locally integrable on `ℝ`. -/
theorem locallyIntegrableOn_relu :
    MeasureTheory.LocallyIntegrableOn Real.relu (⊤ : Opens ℝ) MeasureTheory.volume :=
  Real.continuous_relu.locallyIntegrable.locallyIntegrableOn _

/-- `reluDeriv` is locally integrable on `ℝ`. -/
theorem locallyIntegrableOn_reluDeriv :
    MeasureTheory.LocallyIntegrableOn reluDeriv (⊤ : Opens ℝ) MeasureTheory.volume := by
  rw [show reluDeriv = (Set.Ici (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) from
    funext fun x ↦ by simp only [reluDeriv_apply, Set.indicator_apply, Set.mem_Ici]]
  exact ((MeasureTheory.locallyIntegrable_const (1 : ℝ)).indicator
    measurableSet_Ici).locallyIntegrableOn _

private lemma testFunction_lineDerivCLM_one_apply (φ : 𝓓^{⊤}((⊤ : Opens ℝ), ℝ)) (x : ℝ) :
    (TestFunction.lineDerivCLM ℝ (1 : ℝ) φ : 𝓓^{⊤}((⊤ : Opens ℝ), ℝ)) x = deriv φ x := by
  rw [TestFunction.lineDerivCLM_apply_of_le le_top]
  have hdiff : DifferentiableAt ℝ φ x := (φ.contDiff.differentiable (by simp)) x
  exact (by simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
    hdiff.hasDerivAt.hasFDerivAt.hasLineDerivAt (1 : ℝ) :
    HasLineDerivAt ℝ φ (deriv φ x) x 1).lineDeriv

/-- Distributional derivative of `Real.relu`: for every test function `φ : 𝓓^{⊤}((⊤ : Opens ℝ), ℝ)`,
differentiating `ofFun Real.relu` in direction `1` agrees with `ofFun reluDeriv`. -/
theorem relu_distributional_deriv (φ : 𝓓^{⊤}((⊤ : Opens ℝ), ℝ)) :
    (Distribution.lineDerivCLM (1 : ℝ)
      (Distribution.ofFun (⊤ : Opens ℝ) Real.relu MeasureTheory.volume ⊤)) φ =
      (Distribution.ofFun (⊤ : Opens ℝ) reluDeriv MeasureTheory.volume ⊤) φ := by
  rw [Distribution.lineDerivCLM_apply, Distribution.ofFun_apply locallyIntegrableOn_relu,
    Distribution.ofFun_apply locallyIntegrableOn_reluDeriv]
  simp_rw [testFunction_lineDerivCLM_one_apply, smul_eq_mul]
  obtain ⟨r, hr⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp φ.hasCompactSupport.isCompact.isBounded
  let R : ℝ := max r 0 + 1
  have hR_pos : 0 < R := by linarith [le_max_right r 0]
  have hnot_supp : ∀ x : ℝ, R ≤ x → x ∉ tsupport φ := fun x hx hmem ↦ by
    have hball := hr hmem
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos (lt_of_lt_of_le hR_pos hx)]
      at hball; linarith [le_max_left r 0]
  have hφ_zero : ∀ x : ℝ, R ≤ x → φ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport (hnot_supp x hx)
  have hderiv_zero : ∀ x : ℝ, R ≤ x → deriv φ x = 0 := fun x hx ↦ by
    have hev : (φ : ℝ → ℝ) =ᶠ[nhds x] (fun _ : ℝ ↦ (0 : ℝ)) := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds (hnot_supp x hx)] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    rw [hev.deriv_eq, deriv_const]
  have hint1 : (∫ x : ℝ, deriv φ x * Real.relu x) = ∫ x in (0 : ℝ)..R, x • deriv φ x := by
    have hcompl : ∀ x ∉ Set.Ioc 0 R, deriv φ x * Real.relu x = 0 := fun x hx ↦ by
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with hx0 | hxR
      · rw [Real.relu_of_nonpos hx0, mul_zero]
      · rw [hderiv_zero x hxR.le, zero_mul]
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
      ← intervalIntegral.integral_of_le hR_pos.le]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦ ?_)
    rw [Set.uIoc_of_le hR_pos.le] at hx; rw [Real.relu_of_nonneg hx.1.le, smul_eq_mul, mul_comm]
  have hint2 : (∫ x : ℝ, φ x * reluDeriv x) = ∫ x in (0 : ℝ)..R, φ x := by
    let g : ℝ → ℝ := fun x ↦ if x ∈ Set.Ioc 0 R then φ x else 0
    have hae : (fun x : ℝ ↦ φ x * reluDeriv x) =ᵐ[MeasureTheory.volume] g := by
      have hsub : {x : ℝ | φ x * reluDeriv x ≠ g x} ⊆ {(0 : ℝ)} := fun x hx ↦ by
        by_contra hx0; apply hx
        rcases lt_trichotomy x 0 with hlt | heq | hgt
        · simp only [g, reluDeriv_of_neg hlt, mul_zero,
            show x ∉ Set.Ioc 0 R from fun h ↦ not_lt_of_gt hlt h.1, ↓reduceIte]
        · exact (hx0 heq).elim
        · by_cases hxR : x ≤ R
          · simp only [g, reluDeriv_of_nonneg hgt.le, mul_one,
              show x ∈ Set.Ioc 0 R from ⟨hgt, hxR⟩, ↓reduceIte]
          · simp only [g, show x ∉ Set.Ioc 0 R from fun h ↦ hxR h.2, ↓reduceIte,
              hφ_zero x (le_of_not_ge hxR), zero_mul]
      exact MeasureTheory.ae_iff.mpr
        (MeasureTheory.measure_mono_null hsub (MeasureTheory.measure_singleton (0 : ℝ)))
    rw [MeasureTheory.integral_congr_ae hae,
      ← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ (hx h).elim),
      ← intervalIntegral.integral_of_le hR_pos.le]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦ ?_)
    rw [Set.uIoc_of_le hR_pos.le] at hx; exact ite_eq_left_iff.mpr fun h ↦ (h hx).elim
  have hi1 : IntervalIntegrable (fun x : ℝ ↦ x • deriv φ x) MeasureTheory.volume 0 R :=
    (continuous_id.smul (φ.contDiff.continuous_deriv (by simp))).intervalIntegrable 0 R
  have hi2 : IntervalIntegrable φ MeasureTheory.volume 0 R := φ.continuous.intervalIntegrable 0 R
  have hibp : (∫ x in (0 : ℝ)..R, (x • deriv φ x + φ x)) = R • φ R - (0 : ℝ) • φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ x • φ x)
      (fun x _ ↦ by simpa only [one_smul] using
        (hasDerivAt_id' x).fun_smul ((φ.contDiff.differentiable (by simp) x).hasDerivAt))
      (hi1.add hi2)
  rw [intervalIntegral.integral_add hi1 hi2, hφ_zero R le_rfl, smul_zero, zero_smul,
    sub_self] at hibp
  rw [hint1, hint2]; linarith

/-- Distributional equality `∂_1 (ofFun Real.relu) = ofFun reluDeriv` in `𝓓'((⊤ : Opens ℝ), ℝ)`. -/
theorem lineDerivCLM_ofFun_relu_eq_ofFun_reluDeriv :
    (Distribution.lineDerivCLM (1 : ℝ)
      (Distribution.ofFun (⊤ : Opens ℝ) Real.relu MeasureTheory.volume ⊤) :
        𝓓'((⊤ : Opens ℝ), ℝ)) =
      Distribution.ofFun (⊤ : Opens ℝ) reluDeriv MeasureTheory.volume ⊤ := by
  ext φ; exact relu_distributional_deriv φ

end ReLUDistributionalDeriv

section Backpropagation

private noncomputable def matrixEvalCLM {N m : ℕ} (i : Fin N) (j : Fin m) :
    Matrix (Fin N) (Fin m) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
@[simp] private lemma matrixEvalCLM_apply {N m : ℕ} (i : Fin N) (j : Fin m)
    (A : Matrix (Fin N) (Fin m) ℝ) : matrixEvalCLM i j A = A i j := rfl

private noncomputable def matrixSingleCLM {N m : ℕ} (i : Fin N) (j : Fin m) :
    ℝ →L[ℝ] Matrix (Fin N) (Fin m) ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun c ↦ c • Matrix.single i j (1 : ℝ), map_add' := fun a b ↦ add_smul a b _
    map_smul' := fun a b ↦ by simp only [RingHom.id_apply, smul_eq_mul, mul_smul] }
@[simp] private lemma matrixSingleCLM_apply {N m : ℕ} (i : Fin N) (j : Fin m) (c : ℝ) :
    matrixSingleCLM i j c = c • Matrix.single i j (1 : ℝ) := rfl

private noncomputable def matrixRowCLM {N m : ℕ} (i : Fin N) :
    Matrix (Fin N) (Fin m) ℝ →L[ℝ] (Fin m → ℝ) := LinearMap.toContinuousLinearMap
  { toFun := fun A ↦ A i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
@[simp] private lemma matrixRowCLM_apply {N m : ℕ} (i : Fin N) (A : Matrix (Fin N) (Fin m) ℝ) :
    matrixRowCLM i A = A i := rfl

private noncomputable def matrixRowLiftCLM {N m : ℕ} (i : Fin N) :
    (Fin m → ℝ) →L[ℝ] Matrix (Fin N) (Fin m) ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun v ↦ Matrix.of fun l j ↦ if l = i then v j else 0
    map_add' := fun u v ↦ by
      ext l j; simp only [Matrix.of_apply, Pi.add_apply, Matrix.add_apply]; split_ifs <;> ring
    map_smul' := fun c v ↦ by
      ext l j
      simp only [Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
      split_ifs <;> ring }
@[simp] private lemma matrixRowLiftCLM_apply {N m : ℕ} (i l : Fin N) (v : Fin m → ℝ) (j : Fin m) :
    matrixRowLiftCLM i v l j = if l = i then v j else 0 := rfl

private noncomputable def matrixMulRightCLM {N n_in n_out : ℕ}
    (W : Matrix (Fin n_in) (Fin n_out) ℝ) :
    Matrix (Fin N) (Fin n_in) ℝ →L[ℝ] Matrix (Fin N) (Fin n_out) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H ↦ H * W, map_add' := fun A B ↦ Matrix.add_mul A B W
      map_smul' := fun c A ↦ Matrix.smul_mul c A W }
@[simp] private lemma matrixMulRightCLM_apply {N n_in n_out : ℕ}
    (W : Matrix (Fin n_in) (Fin n_out) ℝ) (H : Matrix (Fin N) (Fin n_in) ℝ) :
    matrixMulRightCLM W H = H * W := rfl

private noncomputable def matrixMulLeftCLM {N n_in n_out : ℕ} (H : Matrix (Fin N) (Fin n_in) ℝ) :
    Matrix (Fin n_in) (Fin n_out) ℝ →L[ℝ] Matrix (Fin N) (Fin n_out) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun W ↦ H * W, map_add' := fun A B ↦ Matrix.mul_add H A B
      map_smul' := fun c A ↦ Matrix.mul_smul H c A }
@[simp] private lemma matrixMulLeftCLM_apply {N n_in n_out : ℕ}
    (H : Matrix (Fin N) (Fin n_in) ℝ) (W : Matrix (Fin n_in) (Fin n_out) ℝ) :
    matrixMulLeftCLM H W = H * W := rfl

/-- Continuous linear map `b ↦ replicateRow b` broadcasting bias vectors across batch rows. -/
noncomputable def replicateRowCLM {N m : ℕ} : (Fin m → ℝ) →L[ℝ] Matrix (Fin N) (Fin m) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun b ↦ Matrix.replicateRow (Fin N) b, map_add' := fun _ _ ↦ by ext i j; rfl
      map_smul' := fun _ _ ↦ by ext i j; rfl }
/-- Evaluation of `replicateRowCLM`. -/
@[simp] theorem replicateRowCLM_apply {N m : ℕ} (b : Fin m → ℝ) :
    (replicateRowCLM (N := N) b) = Matrix.replicateRow (Fin N) b := by rfl

private lemma hasFDerivAt_trace_of_hasGradientAt {m n : Type*} [Fintype m] [Fintype n]
    {f : Matrix m n ℝ → ℝ} {A grad : Matrix m n ℝ} (hf : HasGradientAt f grad A) :
    HasFDerivAt f (matrixTraceStrongDualEquiv gradᵀ) A := by
  rw [hasGradientAt_iff_isLittleO] at hf
  refine HasFDerivAt.of_isLittleO (hf.congr' (Filter.Eventually.of_forall fun A' ↦ ?_)
    Filter.EventuallyEq.rfl)
  dsimp only; congr 1
  exact (frobenius_inner_eq_trace_transpose_left_mul grad (A' - A)).trans
    (matrixTraceStrongDualEquiv_apply gradᵀ (A' - A)).symm

/-- Entrywise ReLU-derivative matrix `r'(Z_i)` with `(l, j)` entry `reluDeriv (Z l j)`. -/
noncomputable def reluDerivMatrix {N m : ℕ} (Z : Matrix (Fin N) (Fin m) ℝ) :
    Matrix (Fin N) (Fin m) ℝ := Matrix.of fun l j ↦ reluDeriv (Z l j)
/-- Unapplied definitional equation for `reluDerivMatrix`. -/
theorem reluDerivMatrix_def {N m : ℕ} :
    (reluDerivMatrix (N := N) (m := m)) = fun Z ↦ Matrix.of fun l j ↦ reluDeriv (Z l j) := by rfl
/-- Entrywise evaluation of `reluDerivMatrix`. -/
@[simp] theorem reluDerivMatrix_apply {N m : ℕ} (Z : Matrix (Fin N) (Fin m) ℝ) (l : Fin N)
    (j : Fin m) : reluDerivMatrix Z l j = reluDeriv (Z l j) := by rfl

/-- Column-sum vector `(∑ l, M l j)_{j}` obtained by summing an `N × m` matrix along rows. -/
def colSum {N m : ℕ} (M : Matrix (Fin N) (Fin m) ℝ) (j : Fin m) : ℝ := ∑ l : Fin N, M l j
/-- Unapplied definitional equation for `colSum`. -/
theorem colSum_def {N m : ℕ} : (colSum (N := N) (m := m)) = fun M j ↦ ∑ l : Fin N, M l j := by rfl
/-- Coordinatewise evaluation of `colSum`. -/
@[simp] theorem colSum_apply {N m : ℕ} (M : Matrix (Fin N) (Fin m) ℝ) (j : Fin m) :
    colSum M j = ∑ l : Fin N, M l j := by rfl

/-- Continuous linear map `U ↦ R ⊙ U` given by Hadamard multiplication. -/
noncomputable def hadamardLeftCLM {N m : ℕ} (R : Matrix (Fin N) (Fin m) ℝ) :
    Matrix (Fin N) (Fin m) ℝ →L[ℝ] Matrix (Fin N) (Fin m) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun U ↦ R ⊙ U, map_add' := fun A B ↦ Matrix.hadamard_add R A B
      map_smul' := fun c A ↦ by simp only [RingHom.id_apply, Matrix.hadamard_smul] }
/-- Evaluation of `hadamardLeftCLM`. -/
@[simp] theorem hadamardLeftCLM_apply {N m : ℕ} (R U : Matrix (Fin N) (Fin m) ℝ) :
    hadamardLeftCLM R U = R ⊙ U := by rfl

/-- Block-diagonal row-wise softmax differential representing `dH_d / dZ_d`. -/
noncomputable def rowSoftmaxJacobianCLM {N n_d : ℕ} (Z : Matrix (Fin N) (Fin n_d) ℝ) :
    Matrix (Fin N) (Fin n_d) ℝ →L[ℝ] Matrix (Fin N) (Fin n_d) ℝ :=
  ∑ i : Fin N, (matrixRowLiftCLM i).comp ((softmaxJacobianCLM (Z i)).comp (matrixRowCLM i))

/-- Entrywise evaluation of `rowSoftmaxJacobianCLM`. -/
@[simp] theorem rowSoftmaxJacobianCLM_apply {N n_d : ℕ} (Z U : Matrix (Fin N) (Fin n_d) ℝ)
    (i : Fin N) (j : Fin n_d) : rowSoftmaxJacobianCLM Z U i j =
      ∑ k : Fin n_d, softmaxJacobianEntry (vecSoftmax (Z i)) j k * U i k := by
  simp only [rowSoftmaxJacobianCLM, FunLike.coe_sum, Finset.sum_apply, Matrix.sum_apply,
    ContinuousLinearMap.comp_apply, matrixRowLiftCLM_apply, matrixRowCLM_apply,
    softmaxJacobianCLM_apply]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte]
  · intro l _ hli; simp only [hli.symm, ↓reduceIte]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Fréchet derivative of `rowSoftmax` at `Z : Matrix (Fin N) (Fin n_d) ℝ`. -/
theorem hasFDerivAt_rowSoftmax {N n_d : ℕ} (Z : Matrix (Fin N) (Fin n_d) ℝ) :
    HasFDerivAt rowSoftmax (rowSoftmaxJacobianCLM Z) Z := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      HasFDerivAt (fun Z' : Matrix (Fin N) (Fin n_d) ℝ ↦ matrixRowLiftCLM i (vecSoftmax (Z' i)))
        ((matrixRowLiftCLM i).comp ((softmaxJacobianCLM (Z i)).comp (matrixRowCLM i))) Z :=
    fun i _ ↦ HasFDerivAt.comp (g := matrixRowLiftCLM i) Z (matrixRowLiftCLM i).hasFDerivAt
      (HasFDerivAt.comp (g := vecSoftmax) Z (hasFDerivAt_vecSoftmax (Z i))
        (matrixRowCLM i).hasFDerivAt)
  rw [show (rowSoftmax : Matrix (Fin N) (Fin n_d) ℝ → Matrix (Fin N) (Fin n_d) ℝ) =
      fun Z' ↦ ∑ i : Fin N, matrixRowLiftCLM i (vecSoftmax (Z' i)) from by
    funext Z'; ext l j; simp only [rowSoftmax_apply, Matrix.sum_apply, matrixRowLiftCLM_apply]
    rw [Finset.sum_eq_single l]
    · simp only [↓reduceIte]
    · intro i _ hil; simp only [hil.symm, ↓reduceIte]
    · intro hl; exact (hl (Finset.mem_univ l)).elim]
  exact HasFDerivAt.fun_sum hterm

/-- Differential `dL / dH_d` of `crossEntropyLoss · Y` at a strictly positive prediction matrix. -/
theorem hasFDerivAt_crossEntropyLoss_left {N n_d : ℕ} {Yhat : Matrix (Fin N) (Fin n_d) ℝ}
    (Y : Matrix (Fin N) (Fin n_d) ℝ) (hYhat_pos : ∀ i j, 0 < Yhat i j) :
    HasFDerivAt (fun H ↦ crossEntropyLoss H Y)
      (matrixTraceStrongDualEquiv (Matrix.of fun j i ↦ -(N : ℝ)⁻¹ * (Y i j / Yhat i j))) Yhat := by
  have hcell : ∀ p ∈ (Finset.univ : Finset (Fin N × Fin n_d)),
      HasFDerivAt (fun H : Matrix (Fin N) (Fin n_d) ℝ ↦ Y p.1 p.2 * Real.log (H p.1 p.2))
        (Y p.1 p.2 • ((Yhat p.1 p.2)⁻¹ • matrixEvalCLM p.1 p.2)) Yhat := fun p _ ↦
    (HasDerivAt.comp_hasFDerivAt (h₂ := Real.log) Yhat
      (Real.hasDerivAt_log (ne_of_gt (hYhat_pos p.1 p.2)))
      (matrixEvalCLM p.1 p.2).hasFDerivAt).const_mul (Y p.1 p.2)
  rw [show (fun H : Matrix (Fin N) (Fin n_d) ℝ ↦ crossEntropyLoss H Y) =
    fun H ↦ -(N : ℝ)⁻¹ * ∑ p : Fin N × Fin n_d, Y p.1 p.2 * Real.log (H p.1 p.2) from
    funext fun H ↦ by rw [crossEntropyLoss_apply, ← Fintype.sum_prod_type']]
  refine ((HasFDerivAt.fun_sum hcell).const_mul (-(N : ℝ)⁻¹)).congr_fderiv
    (ContinuousLinearMap.ext fun V ↦ ?_)
  let L_sum := -(N : ℝ)⁻¹ • ∑ p : Fin N × Fin n_d,
    Y p.1 p.2 • ((Yhat p.1 p.2)⁻¹ • matrixEvalCLM p.1 p.2)
  have hlhs : L_sum V =
      -(N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin n_d, Y i j * ((Yhat i j)⁻¹ * V i j) := by
    simp only [L_sum, smul_apply, FunLike.coe_sum, Finset.sum_apply, matrixEvalCLM_apply,
      smul_eq_mul, ← Fintype.sum_prod_type']
  have hrhs : matrixTraceStrongDualEquiv
      (Matrix.of fun j i ↦ -(N : ℝ)⁻¹ * (Y i j / Yhat i j)) V =
      -(N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin n_d, Y i j * ((Yhat i j)⁻¹ * V i j) := by
    rw [matrixTraceStrongDualEquiv_apply, Finset.mul_sum]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  exact hlhs.trans hrhs.symm

/-- Exact Fréchet derivative `(dL / dZ_d)(U) = tr(((1 / N) • (Ŷ - Y))ᵀ * U)` when rows of `Y` sum
to `1`. -/
theorem hasFDerivAt_crossEntropy_rowSoftmax {N n_d : ℕ} (Z Y : Matrix (Fin N) (Fin n_d) ℝ)
    (hY_sum : ∀ i : Fin N, ∑ j : Fin n_d, Y i j = 1) :
    HasFDerivAt (fun Z' ↦ crossEntropyLoss (rowSoftmax Z') Y)
      (matrixTraceStrongDualEquiv ((N : ℝ)⁻¹ • (rowSoftmax Z - Y)ᵀ)) Z := by
  refine ((hasFDerivAt_crossEntropyLoss_left Y (rowSoftmax_pos Z)).comp Z
    (hasFDerivAt_rowSoftmax Z)).congr_fderiv ?_
  ext U; refine Eq.symm ?_
  change matrixTraceStrongDualEquiv ((N : ℝ)⁻¹ • (rowSoftmax Z - Y)ᵀ) U =
    matrixTraceStrongDualEquiv (Matrix.of fun j i ↦ -(N : ℝ)⁻¹ * (Y i j / rowSoftmax Z i j))
      (rowSoftmaxJacobianCLM Z U)
  rw [matrixTraceStrongDualEquiv_apply, matrixTraceStrongDualEquiv_apply]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.smul_apply,
    Matrix.transpose_apply, Matrix.sub_apply, Matrix.of_apply, rowSoftmaxJacobianCLM_apply,
    rowSoftmax_apply, softmaxJacobianEntry_apply, smul_eq_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  conv_rhs => rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner : ∀ j : Fin n_d, -(N : ℝ)⁻¹ * (Y i j / vecSoftmax (Z i) j) *
        (∑ k : Fin n_d,
          vecSoftmax (Z i) j * ((if j = k then 1 else 0) - vecSoftmax (Z i) k) * U i k) =
      ∑ k : Fin n_d,
        -(N : ℝ)⁻¹ * Y i j * ((if j = k then 1 else 0) - vecSoftmax (Z i) k) * U i k := fun j ↦ by
    have hs_ne : vecSoftmax (Z i) j ≠ 0 := ne_of_gt (vecSoftmax_pos_of_index (Z i) j)
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by field_simp [hs_ne]
  simp_rw [hinner]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcol : ∑ j : Fin n_d,
        -(N : ℝ)⁻¹ * Y i j * ((if j = k then 1 else 0) - vecSoftmax (Z i) k) * U i k =
      (-(N : ℝ)⁻¹ * U i k) * ((∑ j : Fin n_d, Y i j * (if j = k then (1 : ℝ) else 0)) -
        (∑ j : Fin n_d, Y i j) * vecSoftmax (Z i) k) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hdelta : ∑ j : Fin n_d, Y i j * (if j = k then (1 : ℝ) else 0) = Y i k := by
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, mul_one]
    · intro j _ hjk; simp only [hjk, ↓reduceIte, mul_zero]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  rw [hcol, hdelta, hY_sum i]; ring

/-- Frobenius gradient `∇_{Z_d} L = (1 / N) • (Ŷ - Y)` of the softmax cross-entropy composite. -/
theorem hasGradientAt_crossEntropy_rowSoftmax {N n_d : ℕ} (Z Y : Matrix (Fin N) (Fin n_d) ℝ)
    (hY_sum : ∀ i : Fin N, ∑ j : Fin n_d, Y i j = 1) :
    HasGradientAt (fun Z' ↦ crossEntropyLoss (rowSoftmax Z') Y)
      ((N : ℝ)⁻¹ • (rowSoftmax Z - Y)) Z := by
  simpa only [Matrix.transpose_smul, Matrix.transpose_transpose] using
    hasGradientAt_matrix_of_trace_fderiv (hasFDerivAt_crossEntropy_rowSoftmax Z Y hY_sum)

/-- Closed-form Frobenius gradient `gradient (fun Z' ↦ crossEntropyLoss (rowSoftmax Z') Y) Z`. -/
theorem gradient_crossEntropy_rowSoftmax {N n_d : ℕ} (Z Y : Matrix (Fin N) (Fin n_d) ℝ)
    (hY_sum : ∀ i : Fin N, ∑ j : Fin n_d, Y i j = 1) :
    gradient (fun Z' ↦ crossEntropyLoss (rowSoftmax Z') Y) Z = (N : ℝ)⁻¹ • (rowSoftmax Z - Y) :=
  (hasGradientAt_crossEntropy_rowSoftmax Z Y hY_sum).gradient

private lemma hasFDerivAt_batchAffine_left {N n_in n_out : ℕ}
    (H : Matrix (Fin N) (Fin n_in) ℝ) (W : Matrix (Fin n_in) (Fin n_out) ℝ) (b : Fin n_out → ℝ) :
    HasFDerivAt (fun H' ↦ batchAffine H' W b) (matrixMulRightCLM W) H := by
  rw [show (fun H' ↦ batchAffine H' W b) = fun H' ↦ matrixMulRightCLM W H' +
    Matrix.replicateRow (Fin N) b from funext fun H' ↦ batchAffine_eq_mul_add_replicateRow H' W b]
  exact (matrixMulRightCLM W).hasFDerivAt.add_const (Matrix.replicateRow (Fin N) b)

private lemma hasFDerivAt_batchAffine_weight {N n_in n_out : ℕ}
    (H : Matrix (Fin N) (Fin n_in) ℝ) (W : Matrix (Fin n_in) (Fin n_out) ℝ) (b : Fin n_out → ℝ) :
    HasFDerivAt (fun W' ↦ batchAffine H W' b) (matrixMulLeftCLM H) W := by
  rw [show (fun W' ↦ batchAffine H W' b) = fun W' ↦ matrixMulLeftCLM H W' +
    Matrix.replicateRow (Fin N) b from funext fun W' ↦ batchAffine_eq_mul_add_replicateRow H W' b]
  exact (matrixMulLeftCLM H).hasFDerivAt.add_const (Matrix.replicateRow (Fin N) b)

private lemma hasFDerivAt_batchAffine_bias {N n_in n_out : ℕ}
    (H : Matrix (Fin N) (Fin n_in) ℝ) (W : Matrix (Fin n_in) (Fin n_out) ℝ) (b : Fin n_out → ℝ) :
    HasFDerivAt (fun b' ↦ batchAffine H W b') replicateRowCLM b := by
  rw [show (fun b' ↦ batchAffine H W b') = fun b' ↦ H * W + replicateRowCLM b' from
    funext fun b' ↦ batchAffine_eq_mul_add_replicateRow H W b']
  exact replicateRowCLM.hasFDerivAt.const_add (H * W)

/-- Exact `1 / N`-scaled Fréchet derivative of the last-layer cross-entropy loss with respect to
`W_d`. -/
theorem hasFDerivAt_lastLayer_weight {N n_prev n_d : ℕ}
    (H_prev : Matrix (Fin N) (Fin n_prev) ℝ) (W_d : Matrix (Fin n_prev) (Fin n_d) ℝ)
    (b_d : Fin n_d → ℝ) (Y : Matrix (Fin N) (Fin n_d) ℝ)
    (hY_sum : ∀ i : Fin N, ∑ j : Fin n_d, Y i j = 1) :
    HasFDerivAt (fun W ↦ crossEntropyLoss (rowSoftmax (batchAffine H_prev W b_d)) Y)
      (matrixTraceStrongDualEquiv
        ((N : ℝ)⁻¹ • (H_prevᵀ * (rowSoftmax (batchAffine H_prev W_d b_d) - Y))ᵀ)) W_d := by
  refine ((hasFDerivAt_crossEntropy_rowSoftmax (batchAffine H_prev W_d b_d) Y hY_sum).comp
    W_d (hasFDerivAt_batchAffine_weight H_prev W_d b_d)).congr_fderiv ?_
  ext U; refine Eq.symm ?_
  change matrixTraceStrongDualEquiv
      ((N : ℝ)⁻¹ • (H_prevᵀ * (rowSoftmax (batchAffine H_prev W_d b_d) - Y))ᵀ) U =
    matrixTraceStrongDualEquiv ((N : ℝ)⁻¹ • (rowSoftmax (batchAffine H_prev W_d b_d) - Y)ᵀ)
      (matrixMulLeftCLM H_prev U)
  rw [matrixTraceStrongDualEquiv_apply, matrixTraceStrongDualEquiv_apply, matrixMulLeftCLM_apply,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_assoc]

/-- Exact `1 / N`-scaled Fréchet derivative of the last-layer cross-entropy loss with respect to
`b_d`. -/
theorem hasFDerivAt_lastLayer_bias {N n_prev n_d : ℕ}
    (H_prev : Matrix (Fin N) (Fin n_prev) ℝ) (W_d : Matrix (Fin n_prev) (Fin n_d) ℝ)
    (b_d : Fin n_d → ℝ) (Y : Matrix (Fin N) (Fin n_d) ℝ)
    (hY_sum : ∀ i : Fin N, ∑ j : Fin n_d, Y i j = 1) :
    HasFDerivAt (fun b ↦ crossEntropyLoss (rowSoftmax (batchAffine H_prev W_d b)) Y)
      ((matrixTraceStrongDualEquiv
        ((N : ℝ)⁻¹ • (rowSoftmax (batchAffine H_prev W_d b_d) - Y)ᵀ)).comp replicateRowCLM) b_d :=
  (hasFDerivAt_crossEntropy_rowSoftmax (batchAffine H_prev W_d b_d) Y hY_sum).comp
    b_d (hasFDerivAt_batchAffine_bias H_prev W_d b_d)

/-- Counterexample on `N = 2, n_{d-1} = 1, n_d = 2` showing that omitting `1 / N` in
`tr((Ŷ - Y)ᵀ * H_{d-1} * U)` disagrees with `fderiv` by a factor of `2` (`-1` vs `-1 / 2`). -/
theorem backprop_lastLayer_invN_erratum_counterexample :
    let H_prev : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
    let W_d : Matrix (Fin 1) (Fin 2) ℝ := 0
    let b_d : Fin 2 → ℝ := 0
    let Y : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, 0]
    let U : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let Yhat : Matrix (Fin 2) (Fin 2) ℝ := rowSoftmax (batchAffine H_prev W_d b_d)
    (∀ i : Fin 2, ∑ j : Fin 2, Y i j = 1) ∧
      fderiv ℝ (fun W ↦ crossEntropyLoss (rowSoftmax (batchAffine H_prev W b_d)) Y) W_d U =
        -(1 / 2 : ℝ) ∧
      ((Yhat - Y)ᵀ * H_prev * U).trace = (-1 : ℝ) ∧
      ((Yhat - Y)ᵀ * H_prev * U).trace =
        2 * fderiv ℝ (fun W ↦ crossEntropyLoss (rowSoftmax (batchAffine H_prev W b_d)) Y) W_d U ∧
      fderiv ℝ (fun W ↦ crossEntropyLoss (rowSoftmax (batchAffine H_prev W b_d)) Y) W_d U ≠
        ((Yhat - Y)ᵀ * H_prev * U).trace := by
  intro H_prev W_d b_d Y U Yhat
  have hY_sum : ∀ i : Fin 2, ∑ j : Fin 2, Y i j = 1 := fun i ↦ by
    fin_cases i <;> simp [Y, Fin.sum_univ_two]
  have hYhat_entry : ∀ i j : Fin 2, Yhat i j = (1 / 2 : ℝ) := fun i j ↦ by
    have h0 : batchAffine H_prev W_d b_d i = fun _ : Fin 2 ↦ (0 : ℝ) := by
      funext k; simp [W_d, b_d, batchAffine_apply]
    rw [show Yhat i j = vecSoftmax (batchAffine H_prev W_d b_d i) j from rfl, h0, vecSoftmax_const]
    norm_num
  have htrace_unnorm : ((Yhat - Y)ᵀ * H_prev * U).trace = (-1 : ℝ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.sub_apply, Fin.sum_univ_two, Fin.sum_univ_one, hYhat_entry, H_prev, Y, U,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
  have hfderiv : fderiv ℝ (fun W ↦ crossEntropyLoss (rowSoftmax (batchAffine H_prev W b_d)) Y)
      W_d U = -(1 / 2 : ℝ) := by
    rw [(hasFDerivAt_lastLayer_weight H_prev W_d b_d Y hY_sum).fderiv,
      matrixTraceStrongDualEquiv_apply]
    have hmul : (((2 : ℝ)⁻¹ • (H_prevᵀ * (Yhat - Y))ᵀ) * U).trace =
        (2 : ℝ)⁻¹ * ((Yhat - Y)ᵀ * H_prev * U).trace := by
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.mul_assoc]
    change (((2 : ℝ)⁻¹ • (H_prevᵀ * (Yhat - Y))ᵀ) * U).trace = -(1 / 2 : ℝ)
    rw [hmul, htrace_unnorm]; norm_num
  refine ⟨hY_sum, hfderiv, htrace_unnorm, ?_, ?_⟩ <;> rw [htrace_unnorm, hfderiv] <;> norm_num

private lemma hasFDerivAt_backprop_hidden {N n_i n_next : ℕ}
    {L_Z : Matrix (Fin N) (Fin n_next) ℝ → ℝ} {H : Matrix (Fin N) (Fin n_i) ℝ}
    {W : Matrix (Fin n_i) (Fin n_next) ℝ} {b : Fin n_next → ℝ}
    {gradZ : Matrix (Fin N) (Fin n_next) ℝ} (hL : HasGradientAt L_Z gradZ (batchAffine H W b)) :
    HasFDerivAt (fun H' ↦ L_Z (batchAffine H' W b))
      (matrixTraceStrongDualEquiv (gradZ * Wᵀ)ᵀ) H := by
  refine ((hasFDerivAt_trace_of_hasGradientAt hL).comp H
    (hasFDerivAt_batchAffine_left H W b)).congr_fderiv ?_
  ext B; refine Eq.symm ?_
  change matrixTraceStrongDualEquiv (gradZ * Wᵀ)ᵀ B =
    matrixTraceStrongDualEquiv gradZᵀ (matrixMulRightCLM W B)
  rw [matrixTraceStrongDualEquiv_apply, matrixTraceStrongDualEquiv_apply, matrixMulRightCLM_apply,
    ← Matrix.mul_assoc, Matrix.trace_mul_comm (gradZᵀ * B) W, ← Matrix.mul_assoc,
    Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Gradient form of hidden-state backpropagation (`∇_{H_i} L = ∇_{Z_{i+1}} L * W_{i+1}ᵀ`). -/
theorem hasGradientAt_backprop_hidden {N n_i n_next : ℕ}
    {L_Z : Matrix (Fin N) (Fin n_next) ℝ → ℝ} {H : Matrix (Fin N) (Fin n_i) ℝ}
    {W : Matrix (Fin n_i) (Fin n_next) ℝ} {b : Fin n_next → ℝ}
    {gradZ : Matrix (Fin N) (Fin n_next) ℝ} (hL : HasGradientAt L_Z gradZ (batchAffine H W b)) :
    HasGradientAt (fun H' ↦ L_Z (batchAffine H' W b)) (gradZ * Wᵀ) H := by
  simpa only [Matrix.transpose_transpose] using
    hasGradientAt_matrix_of_trace_fderiv (hasFDerivAt_backprop_hidden hL)

/-- **Backpropagation hidden-state gradient** (`∇_{H_i} L = ∇_{Z_{i+1}} L * W_{i+1}ᵀ`). -/
theorem backprop_hidden_grad {N n_i n_next : ℕ} {L_Z : Matrix (Fin N) (Fin n_next) ℝ → ℝ}
    {H : Matrix (Fin N) (Fin n_i) ℝ} {W : Matrix (Fin n_i) (Fin n_next) ℝ} {b : Fin n_next → ℝ}
    {gradZ : Matrix (Fin N) (Fin n_next) ℝ} (hL : HasGradientAt L_Z gradZ (batchAffine H W b))
    (B : Matrix (Fin N) (Fin n_i) ℝ) :
    fderiv ℝ (fun H' ↦ L_Z (batchAffine H' W b)) H B = ((gradZ * Wᵀ)ᵀ * B).trace := by
  rw [(hasFDerivAt_backprop_hidden hL).fderiv, matrixTraceStrongDualEquiv_apply]

/-- Trace-Hadamard duality `tr(Aᵀ * (R ⊙ U)) = tr(((A ⊙ R)ᵀ) * U)`. -/
theorem trace_transpose_mul_hadamard {N m : ℕ} (A R U : Matrix (Fin N) (Fin m) ℝ) :
    (Aᵀ * (R ⊙ U)).trace = ((A ⊙ R)ᵀ * U).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.hadamard_apply]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- Fréchet derivative of `reluMatrix` at any matrix `Z` whose entries avoid `0`. -/
theorem hasFDerivAt_reluMatrix {N m : ℕ} {Z : Matrix (Fin N) (Fin m) ℝ} (hZ : ∀ l j, Z l j ≠ 0) :
    HasFDerivAt reluMatrix (hadamardLeftCLM (reluDerivMatrix Z)) Z := by
  have hcell : ∀ p ∈ (Finset.univ : Finset (Fin N × Fin m)),
      HasFDerivAt (fun Z' : Matrix (Fin N) (Fin m) ℝ ↦
          matrixSingleCLM p.1 p.2 (Real.relu (Z' p.1 p.2)))
        ((matrixSingleCLM p.1 p.2).comp (reluDeriv (Z p.1 p.2) • matrixEvalCLM p.1 p.2)) Z :=
    fun p _ ↦ HasFDerivAt.comp (g := matrixSingleCLM p.1 p.2) Z
      (matrixSingleCLM p.1 p.2).hasFDerivAt
      (HasDerivAt.comp_hasFDerivAt (h₂ := Real.relu) Z (hasDerivAt_relu_of_ne_zero (hZ p.1 p.2))
        (matrixEvalCLM p.1 p.2).hasFDerivAt)
  rw [show (reluMatrix : Matrix (Fin N) (Fin m) ℝ → Matrix (Fin N) (Fin m) ℝ) =
      fun Z' ↦ ∑ p : Fin N × Fin m, matrixSingleCLM p.1 p.2 (Real.relu (Z' p.1 p.2)) from by
    funext Z'; ext l j
    simp only [reluMatrix_apply, Matrix.sum_apply, matrixSingleCLM_apply, Matrix.smul_apply,
      Matrix.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (l, j)]
    · simp only [and_self, ↓reduceIte, mul_one]
    · intro p _ hp
      simp only [show ¬(p.1 = l ∧ p.2 = j) from fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2), ↓reduceIte,
        mul_zero]
    · intro hm; exact (hm (Finset.mem_univ (l, j))).elim]
  refine (HasFDerivAt.fun_sum hcell).congr_fderiv
    (ContinuousLinearMap.ext fun U ↦ Matrix.ext fun l j ↦ ?_)
  let L_sum := ∑ p : Fin N × Fin m,
    (matrixSingleCLM p.1 p.2).comp (reluDeriv (Z p.1 p.2) • matrixEvalCLM p.1 p.2)
  have hlhs : L_sum U l j = reluDeriv (Z l j) * U l j := by
    simp only [L_sum, FunLike.coe_sum, Finset.sum_apply, Matrix.sum_apply,
      ContinuousLinearMap.comp_apply, smul_apply, matrixSingleCLM_apply, matrixEvalCLM_apply,
      Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (l, j)]
    · simp only [and_self, ↓reduceIte, mul_one]
    · intro p _ hp
      simp only [show ¬(p.1 = l ∧ p.2 = j) from fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2), ↓reduceIte,
        mul_zero]
    · intro hm; exact (hm (Finset.mem_univ (l, j))).elim
  exact hlhs.trans rfl

/-- **Backpropagation pre-activation gradient** (`∇_{Z_i} L = ∇_{H_i} L ⊙ r'(Z_i)`). -/
theorem backprop_preAct_grad {N n_i : ℕ} {L_H : Matrix (Fin N) (Fin n_i) ℝ → ℝ}
    {Z gradH : Matrix (Fin N) (Fin n_i) ℝ} (hZ : ∀ l j, Z l j ≠ 0)
    (hL : HasGradientAt L_H gradH (reluMatrix Z)) :
    HasGradientAt (fun Z' ↦ L_H (reluMatrix Z')) (Matrix.hadamard gradH (reluDerivMatrix Z)) Z ∧
      ∀ U : Matrix (Fin N) (Fin n_i) ℝ, fderiv ℝ (fun Z' ↦ L_H (reluMatrix Z')) Z U =
        ((Matrix.hadamard gradH (reluDerivMatrix Z))ᵀ * U).trace := by
  have hcomp : HasFDerivAt (fun Z' ↦ L_H (reluMatrix Z'))
      (matrixTraceStrongDualEquiv (gradH ⊙ reluDerivMatrix Z)ᵀ) Z := by
    refine ((hasFDerivAt_trace_of_hasGradientAt hL).comp Z
      (hasFDerivAt_reluMatrix hZ)).congr_fderiv ?_
    ext U; refine Eq.symm ?_
    change matrixTraceStrongDualEquiv (gradH ⊙ reluDerivMatrix Z)ᵀ U =
      matrixTraceStrongDualEquiv gradHᵀ (hadamardLeftCLM (reluDerivMatrix Z) U)
    rw [matrixTraceStrongDualEquiv_apply, matrixTraceStrongDualEquiv_apply, hadamardLeftCLM_apply]
    exact (trace_transpose_mul_hadamard gradH (reluDerivMatrix Z) U).symm
  exact ⟨by simpa only [Matrix.transpose_transpose] using
      hasGradientAt_matrix_of_trace_fderiv hcomp,
    fun U ↦ by rw [hcomp.fderiv, matrixTraceStrongDualEquiv_apply]⟩

private lemma hasFDerivAt_backprop_weight {N n_prev n_i : ℕ} {L_Z : Matrix (Fin N) (Fin n_i) ℝ → ℝ}
    {H_prev : Matrix (Fin N) (Fin n_prev) ℝ} {W : Matrix (Fin n_prev) (Fin n_i) ℝ}
    {b : Fin n_i → ℝ} {gradZ : Matrix (Fin N) (Fin n_i) ℝ}
    (hL : HasGradientAt L_Z gradZ (batchAffine H_prev W b)) :
    HasFDerivAt (fun W' ↦ L_Z (batchAffine H_prev W' b))
      (matrixTraceStrongDualEquiv (H_prevᵀ * gradZ)ᵀ) W := by
  refine ((hasFDerivAt_trace_of_hasGradientAt hL).comp W
    (hasFDerivAt_batchAffine_weight H_prev W b)).congr_fderiv ?_
  ext U; refine Eq.symm ?_
  change matrixTraceStrongDualEquiv (H_prevᵀ * gradZ)ᵀ U =
    matrixTraceStrongDualEquiv gradZᵀ (matrixMulLeftCLM H_prev U)
  rw [matrixTraceStrongDualEquiv_apply, matrixTraceStrongDualEquiv_apply, matrixMulLeftCLM_apply,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Gradient form of weight backpropagation (`∇_{W_i} L = H_{i-1}ᵀ * ∇_{Z_i} L`). -/
theorem hasGradientAt_backprop_weight {N n_prev n_i : ℕ} {L_Z : Matrix (Fin N) (Fin n_i) ℝ → ℝ}
    {H_prev : Matrix (Fin N) (Fin n_prev) ℝ} {W : Matrix (Fin n_prev) (Fin n_i) ℝ}
    {b : Fin n_i → ℝ} {gradZ : Matrix (Fin N) (Fin n_i) ℝ}
    (hL : HasGradientAt L_Z gradZ (batchAffine H_prev W b)) :
    HasGradientAt (fun W' ↦ L_Z (batchAffine H_prev W' b)) (H_prevᵀ * gradZ) W := by
  simpa only [Matrix.transpose_transpose] using
    hasGradientAt_matrix_of_trace_fderiv (hasFDerivAt_backprop_weight hL)

/-- **Backpropagation weight gradient** (`∇_{W_i} L = H_{i-1}ᵀ * ∇_{Z_i} L`). -/
theorem backprop_weight_grad {N n_prev n_i : ℕ} {L_Z : Matrix (Fin N) (Fin n_i) ℝ → ℝ}
    {H_prev : Matrix (Fin N) (Fin n_prev) ℝ} {W : Matrix (Fin n_prev) (Fin n_i) ℝ}
    {b : Fin n_i → ℝ} {gradZ : Matrix (Fin N) (Fin n_i) ℝ}
    (hL : HasGradientAt L_Z gradZ (batchAffine H_prev W b)) (U : Matrix (Fin n_prev) (Fin n_i) ℝ) :
    fderiv ℝ (fun W' ↦ L_Z (batchAffine H_prev W' b)) W U = ((H_prevᵀ * gradZ)ᵀ * U).trace := by
  rw [(hasFDerivAt_backprop_weight hL).fderiv, matrixTraceStrongDualEquiv_apply]

/-- **Backpropagation bias gradient** (`∇_{b_i} L = colSum (∇_{Z_i} L)`). -/
theorem backprop_bias_grad {N n_prev n_i : ℕ} {L_Z : Matrix (Fin N) (Fin n_i) ℝ → ℝ}
    {H_prev : Matrix (Fin N) (Fin n_prev) ℝ} {W : Matrix (Fin n_prev) (Fin n_i) ℝ}
    {b : Fin n_i → ℝ} {gradZ : Matrix (Fin N) (Fin n_i) ℝ}
    (hL : HasGradientAt L_Z gradZ (batchAffine H_prev W b)) (v : Fin n_i → ℝ) :
    fderiv ℝ (fun b' ↦ L_Z (batchAffine H_prev W b')) b v =
      ∑ j : Fin n_i, (∑ l : Fin N, gradZ l j) * v j := by
  have hcomp : HasFDerivAt (fun b' ↦ L_Z (batchAffine H_prev W b'))
      ((matrixTraceStrongDualEquiv gradZᵀ).toContinuousLinearMap.comp replicateRowCLM) b :=
    (hasFDerivAt_trace_of_hasGradientAt hL).comp b (hasFDerivAt_batchAffine_bias H_prev W b)
  rw [hcomp.fderiv]; change matrixTraceStrongDualEquiv gradZᵀ (replicateRowCLM v) = _
  rw [matrixTraceStrongDualEquiv_apply, replicateRowCLM_apply]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.replicateRow_apply, Finset.sum_mul]

/-- End-to-end empirical cross-entropy loss of a depth-`d` network on input `X` and targets `Y`. -/
noncomputable def networkCrossEntropyLoss (d : ℕ) {N : ℕ} (n : ℕ → ℕ)
    (params : (i : Fin d) → LayerWeights (n i.1) (n (i.1 + 1)))
    (X : Matrix (Fin N) (Fin (n 0)) ℝ) (Y : Matrix (Fin N) (Fin (n d)) ℝ) : ℝ :=
  crossEntropyLoss (networkOutput d n params X) Y

/-- Unapplied definitional equation for `networkCrossEntropyLoss`. -/
theorem networkCrossEntropyLoss_def (d : ℕ) {N : ℕ} (n : ℕ → ℕ) :
    (networkCrossEntropyLoss d (N := N) n) =
      fun params X Y ↦ crossEntropyLoss (networkOutput d n params X) Y := by rfl
/-- Evaluation of `networkCrossEntropyLoss`. -/
@[simp] theorem networkCrossEntropyLoss_apply (d : ℕ) {N : ℕ} (n : ℕ → ℕ)
    (params : (i : Fin d) → LayerWeights (n i.1) (n (i.1 + 1)))
    (X : Matrix (Fin N) (Fin (n 0)) ℝ) (Y : Matrix (Fin N) (Fin (n d)) ℝ) :
    networkCrossEntropyLoss d n params X Y =
      crossEntropyLoss (networkOutput d n params X) Y := by rfl

/-- Suffix forward evaluation from pre-activation `Z_k` at layer `k` (`1 ≤ k ≤ d`) to `Ŷ = H_d`. -/
noncomputable def suffixFromPreAct (d : ℕ) {N : ℕ} (n : ℕ → ℕ)
    (params : (i : Fin d) → LayerWeights (n i.1) (n (i.1 + 1))) :
    (k : ℕ) → k ≤ d → Matrix (Fin N) (Fin (n k)) ℝ → Matrix (Fin N) (Fin (n d)) ℝ
  | k, hkd, Z =>
    if hk : k < d then suffixFromPreAct d n params (k + 1) hk
        (batchAffine (reluMatrix Z) (params ⟨k, hk⟩).W (params ⟨k, hk⟩).b)
    else (Nat.le_antisymm hkd (Nat.not_lt.mp hk)) ▸ rowSoftmax Z
termination_by k => d - k

/-- Suffix evaluation from `forwardPreAct` at layer `k` recovers `networkOutput`. -/
theorem suffixFromPreAct_forwardPreAct (d : ℕ) {N : ℕ} (n : ℕ → ℕ)
    (params : (i : Fin d) → LayerWeights (n i.1) (n (i.1 + 1)))
    (X : Matrix (Fin N) (Fin (n 0)) ℝ) : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkd : k ≤ d),
      suffixFromPreAct d n params k hkd (forwardPreAct d n params X k hk1 hkd) =
        networkOutput d n params X := by
  intro k hk1 hkd
  obtain ⟨r, hr⟩ : ∃ r, d - k = r := ⟨d - k, rfl⟩
  induction r generalizing k with
  | zero =>
    have hkeq : k = d := by omega
    subst k
    rw [suffixFromPreAct, networkOutput_apply, forwardAct_last_eq_rowSoftmax d n params X hk1]
    simp only [lt_irrefl, ↓reduceDIte]
  | succ r ih =>
    have hk : k < d := by omega
    rw [suffixFromPreAct]; simp only [hk, ↓reduceDIte]
    rw [show batchAffine (reluMatrix (forwardPreAct d n params X k hk1 hkd))
        (params ⟨k, hk⟩).W (params ⟨k, hk⟩).b = forwardPreAct d n params X (k + 1) (by omega) hk by
      rw [forwardPreAct_succ, forwardAct_eq_reluMatrix_of_lt d n params X hk1 hk]]
    exact ih (k + 1) (by omega) hk (by omega)

/-- Recursive backpropagation pre-activation gradient `∇_{Z_k} L` (`1 ≤ k ≤ d`). -/
noncomputable def backpropGradZ (d : ℕ) {N : ℕ} (n : ℕ → ℕ)
    (params : (i : Fin d) → LayerWeights (n i.1) (n (i.1 + 1)))
    (X : Matrix (Fin N) (Fin (n 0)) ℝ) (Y : Matrix (Fin N) (Fin (n d)) ℝ) :
    (k : ℕ) → 1 ≤ k → k ≤ d → Matrix (Fin N) (Fin (n k)) ℝ
  | k, hk1, hkd =>
    if hk : k < d then
      (backpropGradZ d n params X Y (k + 1) (Nat.le_add_left 1 k) hk * (params ⟨k, hk⟩).Wᵀ) ⊙
        reluDerivMatrix (forwardPreAct d n params X k hk1 hkd)
    else (Nat.le_antisymm hkd (Nat.not_lt.mp hk)) ▸ ((N : ℝ)⁻¹ • (networkOutput d n params X - Y))
termination_by k => d - k

/-- At the output layer `k = d`, `backpropGradZ` equals `(1 / N) • (Ŷ - Y)`. -/
theorem backpropGradZ_last (d : ℕ) {N : ℕ} (n : ℕ → ℕ)
    (params : (i : Fin d) → LayerWeights (n i.1) (n (i.1 + 1)))
    (X : Matrix (Fin N) (Fin (n 0)) ℝ) (Y : Matrix (Fin N) (Fin (n d)) ℝ) (hd : 1 ≤ d) :
    backpropGradZ d n params X Y d hd le_rfl = (N : ℝ)⁻¹ • (networkOutput d n params X - Y) := by
  rw [backpropGradZ]; simp only [lt_irrefl, ↓reduceDIte]

/-- For `1 ≤ k < d`, `backpropGradZ` satisfies
`∇_{Z_k} L = (∇_{Z_{k+1}} L * W_{k+1}ᵀ) ⊙ r'(Z_k)`. -/
theorem backpropGradZ_of_lt (d : ℕ) {N : ℕ} (n : ℕ → ℕ)
    (params : (i : Fin d) → LayerWeights (n i.1) (n (i.1 + 1)))
    (X : Matrix (Fin N) (Fin (n 0)) ℝ) (Y : Matrix (Fin N) (Fin (n d)) ℝ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k < d) :
    backpropGradZ d n params X Y k hk1 hk.le =
      (backpropGradZ d n params X Y (k + 1) (Nat.le_add_left 1 k) hk * (params ⟨k, hk⟩).Wᵀ) ⊙
        reluDerivMatrix (forwardPreAct d n params X k hk1 hk.le) := by
  rw [backpropGradZ]; simp only [hk, ↓reduceDIte]

/-- Recursive backpropagation weight gradient `H_iᵀ * ∇_{Z_{i+1}} L` at layer `i : Fin d`. -/
noncomputable def backpropGradW (d : ℕ) {N : ℕ} (n : ℕ → ℕ)
    (params : (i : Fin d) → LayerWeights (n i.1) (n (i.1 + 1)))
    (X : Matrix (Fin N) (Fin (n 0)) ℝ) (Y : Matrix (Fin N) (Fin (n d)) ℝ) (i : Fin d) :
    Matrix (Fin (n i.1)) (Fin (n (i.1 + 1))) ℝ :=
  (forwardAct d n params X i.1 i.isLt.le)ᵀ *
    backpropGradZ d n params X Y (i.1 + 1) (Nat.le_add_left 1 i.1) i.isLt
/-- Unapplied definitional equation for `backpropGradW`. -/
theorem backpropGradW_def (d : ℕ) {N : ℕ} (n : ℕ → ℕ) : (backpropGradW d (N := N) n) =
    fun params X Y (i : Fin d) ↦ (forwardAct d n params X i.1 i.isLt.le)ᵀ *
      backpropGradZ d n params X Y (i.1 + 1) (Nat.le_add_left 1 i.1) i.isLt := by rfl
/-- Evaluation of `backpropGradW`. -/
@[simp] theorem backpropGradW_apply (d : ℕ) {N : ℕ} (n : ℕ → ℕ)
    (params : (i : Fin d) → LayerWeights (n i.1) (n (i.1 + 1)))
    (X : Matrix (Fin N) (Fin (n 0)) ℝ) (Y : Matrix (Fin N) (Fin (n d)) ℝ) (i : Fin d) :
    backpropGradW d n params X Y i = (forwardAct d n params X i.1 i.isLt.le)ᵀ *
      backpropGradZ d n params X Y (i.1 + 1) (Nat.le_add_left 1 i.1) i.isLt := by rfl

/-- Recursive backpropagation bias gradient `colSum (∇_{Z_{i+1}} L)` at layer `i : Fin d`. -/
noncomputable def backpropGradB (d : ℕ) {N : ℕ} (n : ℕ → ℕ)
    (params : (i : Fin d) → LayerWeights (n i.1) (n (i.1 + 1)))
    (X : Matrix (Fin N) (Fin (n 0)) ℝ) (Y : Matrix (Fin N) (Fin (n d)) ℝ) (i : Fin d) :
    Fin (n (i.1 + 1)) → ℝ :=
  colSum (backpropGradZ d n params X Y (i.1 + 1) (Nat.le_add_left 1 i.1) i.isLt)
/-- Unapplied definitional equation for `backpropGradB`. -/
theorem backpropGradB_def (d : ℕ) {N : ℕ} (n : ℕ → ℕ) : (backpropGradB d (N := N) n) =
    fun params X Y (i : Fin d) ↦
      colSum (backpropGradZ d n params X Y (i.1 + 1) (Nat.le_add_left 1 i.1) i.isLt) := by rfl
/-- Evaluation of `backpropGradB`. -/
@[simp] theorem backpropGradB_apply (d : ℕ) {N : ℕ} (n : ℕ → ℕ)
    (params : (i : Fin d) → LayerWeights (n i.1) (n (i.1 + 1)))
    (X : Matrix (Fin N) (Fin (n 0)) ℝ) (Y : Matrix (Fin N) (Fin (n d)) ℝ) (i : Fin d) :
    backpropGradB d n params X Y i =
      colSum (backpropGradZ d n params X Y (i.1 + 1) (Nat.le_add_left 1 i.1) i.isLt) := by rfl

private lemma forwardAct_congr_prefix (d : ℕ) {N : ℕ} (n : ℕ → ℕ)
    {params₁ params₂ : (i : Fin d) → LayerWeights (n i.1) (n (i.1 + 1))}
    (X : Matrix (Fin N) (Fin (n 0)) ℝ) :
    ∀ (k : ℕ) (hk : k ≤ d), (∀ j : Fin d, j.1 < k → params₁ j = params₂ j) →
      forwardAct d n params₁ X k hk = forwardAct d n params₂ X k hk
  | 0, _, _ => rfl
  | m + 1, hm1, hpref => by
    have ih := forwardAct_congr_prefix d n X m (Nat.le_of_succ_le hm1)
      (fun j hj ↦ hpref j (Nat.lt_succ_of_lt hj))
    simp only [forwardAct, ih, hpref ⟨m, hm1⟩ (Nat.lt_succ_self m)]

private lemma suffixFromPreAct_congr_suffix (d : ℕ) {N : ℕ} (n : ℕ → ℕ)
    {params₁ params₂ : (i : Fin d) → LayerWeights (n i.1) (n (i.1 + 1))} :
    ∀ (k : ℕ) (hkd : k ≤ d) (Z : Matrix (Fin N) (Fin (n k)) ℝ),
      (∀ j : Fin d, k ≤ j.1 → params₁ j = params₂ j) →
      suffixFromPreAct d n params₁ k hkd Z = suffixFromPreAct d n params₂ k hkd Z := by
  intro k hkd Z hsuf
  obtain ⟨r, hr⟩ : ∃ r, d - k = r := ⟨d - k, rfl⟩
  induction r generalizing k with
  | zero =>
    have hkeq : k = d := by omega
    subst k; rw [suffixFromPreAct]; conv_rhs => rw [suffixFromPreAct]
    simp only [lt_irrefl, ↓reduceDIte]
  | succ r ih =>
    have hk : k < d := by omega
    rw [suffixFromPreAct]; conv_rhs => rw [suffixFromPreAct]
    simp only [hk, ↓reduceDIte, hsuf ⟨k, hk⟩ le_rfl]
    exact ih (k + 1) hk _ (fun j hj ↦ hsuf j (by omega)) (by omega)

private lemma networkCrossEntropyLoss_update_eq_suffix (d : ℕ) {N : ℕ} (n : ℕ → ℕ)
    (params : (i : Fin d) → LayerWeights (n i.1) (n (i.1 + 1)))
    (X : Matrix (Fin N) (Fin (n 0)) ℝ) (Y : Matrix (Fin N) (Fin (n d)) ℝ)
    (i : Fin d) (lw : LayerWeights (n i.1) (n (i.1 + 1))) :
    networkCrossEntropyLoss d n (Function.update params i lw) X Y =
      crossEntropyLoss (suffixFromPreAct d n params (i.1 + 1) i.isLt
        (batchAffine (forwardAct d n params X i.1 i.isLt.le) lw.W lw.b)) Y := by
  let params' := Function.update params i lw
  rw [networkCrossEntropyLoss_apply,
    ← suffixFromPreAct_forwardPreAct d n params' X (i.1 + 1) (Nat.le_add_left 1 i.1) i.isLt]
  congr 1
  rw [suffixFromPreAct_congr_suffix d n (params₁ := params') (params₂ := params) (i.1 + 1) i.isLt
    _ (fun j hj ↦ Function.update_of_ne (by intro h; subst h; omega) _ _), forwardPreAct_succ,
    forwardAct_congr_prefix d n (params₁ := params') (params₂ := params) X i.1 i.isLt.le
      (fun j hj ↦ Function.update_of_ne (by intro h; subst h; omega) _ _)]
  rw [show params' i = lw from Function.update_self i lw params]

/-- Downward induction proving that `backpropGradZ` is the exact Frobenius gradient of the suffix
cross-entropy loss at every layer `1 ≤ k ≤ d` when hidden pre-activations avoid `0`. -/
theorem hasGradientAt_suffixCrossEntropy_backpropGradZ (d : ℕ) {N : ℕ} (n : ℕ → ℕ)
    (params : (i : Fin d) → LayerWeights (n i.1) (n (i.1 + 1)))
    (X : Matrix (Fin N) (Fin (n 0)) ℝ) (Y : Matrix (Fin N) (Fin (n d)) ℝ)
    (hY_sum : ∀ l : Fin N, ∑ j : Fin (n d), Y l j = 1)
    (hZ_ne : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk : k < d) (l : Fin N) (j : Fin (n k)),
      forwardPreAct d n params X k hk1 hk.le l j ≠ 0) :
    ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkd : k ≤ d),
      HasGradientAt (fun Z ↦ crossEntropyLoss (suffixFromPreAct d n params k hkd Z) Y)
        (backpropGradZ d n params X Y k hk1 hkd) (forwardPreAct d n params X k hk1 hkd) := by
  intro k hk1 hkd
  obtain ⟨r, hr⟩ : ∃ r, d - k = r := ⟨d - k, rfl⟩
  induction r generalizing k with
  | zero =>
    have hkeq : k = d := by omega
    subst k
    have hfun : (fun Z ↦ crossEntropyLoss (suffixFromPreAct d n params d hkd Z) Y) =
        fun Z ↦ crossEntropyLoss (rowSoftmax Z) Y := by
      funext Z; rw [suffixFromPreAct]; simp only [lt_irrefl, ↓reduceDIte]
    rw [hfun, show hkd = le_rfl from Subsingleton.elim _ _,
      backpropGradZ_last d n params X Y hk1, networkOutput_apply,
      forwardAct_last_eq_rowSoftmax d n params X hk1]
    exact hasGradientAt_crossEntropy_rowSoftmax _ Y hY_sum
  | succ r ih =>
    have hk : k < d := by omega
    have hnext := ih (k + 1) (Nat.le_add_left 1 k) hk (by omega)
    rw [forwardPreAct_succ, forwardAct_eq_reluMatrix_of_lt d n params X hk1 hk] at hnext
    have hZ := (backprop_preAct_grad (hZ_ne k hk1 hk) (hasGradientAt_backprop_hidden hnext)).1
    have hfun : (fun Z ↦ crossEntropyLoss (suffixFromPreAct d n params k hkd Z) Y) =
        fun Z ↦ crossEntropyLoss (suffixFromPreAct d n params (k + 1) hk
          (batchAffine (reluMatrix Z) (params ⟨k, hk⟩).W (params ⟨k, hk⟩).b)) Y := by
      funext Z; conv_lhs => rw [suffixFromPreAct]
      simp only [hk, ↓reduceDIte]
    rw [hfun, backpropGradZ_of_lt d n params X Y hk1 hk]; exact hZ

/-- End-to-end weight-gradient theorem: at every layer `i : Fin d`, the Frobenius gradient of the
full `d`-layer network cross-entropy loss with respect to `W_{i+1}` equals `backpropGradW`. -/
theorem hasGradientAt_networkCrossEntropyLoss_weight (d : ℕ) {N : ℕ} (n : ℕ → ℕ)
    (params : (i : Fin d) → LayerWeights (n i.1) (n (i.1 + 1)))
    (X : Matrix (Fin N) (Fin (n 0)) ℝ) (Y : Matrix (Fin N) (Fin (n d)) ℝ)
    (hY_sum : ∀ l : Fin N, ∑ j : Fin (n d), Y l j = 1)
    (hZ_ne : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk : k < d) (l : Fin N) (j : Fin (n k)),
      forwardPreAct d n params X k hk1 hk.le l j ≠ 0) (i : Fin d) :
    HasGradientAt
      (fun W ↦ networkCrossEntropyLoss d n (Function.update params i ⟨W, (params i).b⟩) X Y)
      (backpropGradW d n params X Y i) (params i).W := by
  have hZ := hasGradientAt_suffixCrossEntropy_backpropGradZ d n params X Y hY_sum hZ_ne
    (i.1 + 1) (Nat.le_add_left 1 i.1) i.isLt
  rw [forwardPreAct_succ] at hZ; simp_rw [networkCrossEntropyLoss_update_eq_suffix]
  rw [backpropGradW_apply]; exact hasGradientAt_backprop_weight hZ

/-- End-to-end bias-differential theorem: at every layer `i : Fin d`, `fderiv` with respect to
`b_{i+1}` in direction `v` equals `∑ j, backpropGradB d n params X Y i j * v j`. -/
theorem fderiv_networkCrossEntropyLoss_bias (d : ℕ) {N : ℕ} (n : ℕ → ℕ)
    (params : (i : Fin d) → LayerWeights (n i.1) (n (i.1 + 1)))
    (X : Matrix (Fin N) (Fin (n 0)) ℝ) (Y : Matrix (Fin N) (Fin (n d)) ℝ)
    (hY_sum : ∀ l : Fin N, ∑ j : Fin (n d), Y l j = 1)
    (hZ_ne : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk : k < d) (l : Fin N) (j : Fin (n k)),
      forwardPreAct d n params X k hk1 hk.le l j ≠ 0) (i : Fin d) (v : Fin (n (i.1 + 1)) → ℝ) :
    fderiv ℝ (fun b ↦ networkCrossEntropyLoss d n
        (Function.update params i ⟨(params i).W, b⟩) X Y) (params i).b v =
      ∑ j : Fin (n (i.1 + 1)), backpropGradB d n params X Y i j * v j := by
  have hZ := hasGradientAt_suffixCrossEntropy_backpropGradZ d n params X Y hY_sum hZ_ne
    (i.1 + 1) (Nat.le_add_left 1 i.1) i.isLt
  rw [forwardPreAct_succ] at hZ; simp_rw [networkCrossEntropyLoss_update_eq_suffix]
  simpa only [backpropGradB_apply, colSum_apply] using backprop_bias_grad hZ v

end Backpropagation

section ZeroInitAndWitness

/-- **Zero weight initialization symmetry collapse**: if layers `1, ..., i` have zero weights and
biases, then for every `1 ≤ k ≤ i` and sample `l`, all neuron coordinates of `Z_k` and `H_k` are
equal; if `W_{i+1} = 0`, then `gradZ_{i+1} * W_{i+1}ᵀ = 0`. -/
theorem zero_init_symmetry_collapse (d : ℕ) {N : ℕ} (n : ℕ → ℕ)
    (params : (r : Fin d) → LayerWeights (n r.1) (n (r.1 + 1)))
    (X : Matrix (Fin N) (Fin (n 0)) ℝ) {i : ℕ} (hid : i ≤ d)
    (hW_zero : ∀ (r : Fin d), r.1 < i → (params r).W = 0)
    (hb_zero : ∀ (r : Fin d), r.1 < i → (params r).b = 0) :
    (∀ (k : ℕ) (hk1 : 1 ≤ k) (hki : k ≤ i) (l : Fin N) (j₁ j₂ : Fin (n k)),
      forwardPreAct d n params X k hk1 (Nat.le_trans hki hid) l j₁ =
        forwardPreAct d n params X k hk1 (Nat.le_trans hki hid) l j₂) ∧
    (∀ (k : ℕ) (_ : 1 ≤ k) (hki : k ≤ i) (l : Fin N) (j₁ j₂ : Fin (n k)),
      forwardAct d n params X k (Nat.le_trans hki hid) l j₁ =
        forwardAct d n params X k (Nat.le_trans hki hid) l j₂) ∧
    (∀ (hi_lt : i < d) (gradZ_next : Matrix (Fin N) (Fin (n (i + 1))) ℝ),
      (params ⟨i, hi_lt⟩).W = 0 → gradZ_next * (params ⟨i, hi_lt⟩).Wᵀ = 0) := by
  have hZ_eq_zero : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hki : k ≤ i),
      forwardPreAct d n params X k hk1 (Nat.le_trans hki hid) = 0 := fun k hk1 hki ↦ by
    cases k with
    | zero => exact absurd hk1 (by decide)
    | succ m =>
      have hmd : m + 1 ≤ d := Nat.le_trans hki hid
      rw [forwardPreAct_succ, hW_zero ⟨m, hmd⟩ (Nat.lt_of_succ_le hki),
        hb_zero ⟨m, hmd⟩ (Nat.lt_of_succ_le hki)]
      ext l j; simp only [batchAffine_apply, Matrix.mul_zero, Matrix.zero_apply, Pi.zero_apply,
        add_zero]
  refine ⟨fun k hk1 hki l j₁ j₂ ↦ by rw [hZ_eq_zero k hk1 hki]; simp only [Matrix.zero_apply],
    fun k hk1 hki l j₁ j₂ ↦ ?_,
    fun hi_lt gradZ_next hWi ↦ by rw [hWi, Matrix.transpose_zero, Matrix.mul_zero]⟩
  rw [forwardAct_eq_ite_forwardPreAct d n params X k hk1 (Nat.le_trans hki hid),
    hZ_eq_zero k hk1 hki]
  split_ifs
  · simp only [reluMatrix_zero, Matrix.zero_apply]
  · simp only [rowSoftmax_apply]
    change vecSoftmax (fun _ : Fin (n k) ↦ (0 : ℝ)) j₁ =
      vecSoftmax (fun _ : Fin (n k) ↦ (0 : ℝ)) j₂
    rw [vecSoftmax_const, vecSoftmax_const]

/-- Intended-domain witness on a two-layer ReLU–softmax network (`d = 2, N = 2, n_k = 2`): hidden
pre-activations avoid `0`, prediction rows sum to `1`, cross-entropy loss is strictly positive,
and both recursive weight gradients `∇_{W_1} L` and `∇_{W_2} L` are nonzero and exact. -/
theorem deepBackprop_twoLayer_nonvacuity :
    let n : ℕ → ℕ := fun _ ↦ 2
    let W₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]
    let b₁ : Fin 2 → ℝ := ![1, 1]
    let W₂ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]
    let b₂ : Fin 2 → ℝ := ![0, 0]
    let params : (i : Fin 2) → LayerWeights (n i.1) (n (i.1 + 1)) :=
      fun i ↦ if i.1 = 0 then ⟨W₁, b₁⟩ else ⟨W₂, b₂⟩
    let X : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]
    let Y : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    (∀ l j, forwardPreAct 2 n params X 1 le_rfl (by decide) l j ≠ 0) ∧
      (∀ l : Fin 2, ∑ j : Fin 2, networkOutput 2 n params X l j = 1) ∧
      0 < networkCrossEntropyLoss 2 n params X Y ∧
      backpropGradW 2 n params X Y 0 ≠ 0 ∧ backpropGradW 2 n params X Y 1 ≠ 0 ∧
      HasGradientAt
        (fun W ↦ networkCrossEntropyLoss 2 n (Function.update params 0 ⟨W, (params 0).b⟩) X Y)
        (backpropGradW 2 n params X Y 0) (params 0).W := by
  intro n W₁ b₁ W₂ b₂ params X Y
  have hZ1_val : ∀ l j : Fin 2,
      forwardPreAct 2 n params X 1 le_rfl (by decide) l j = if l = j then (2 : ℝ) else 1 := by
    intro l j; fin_cases l <;> fin_cases j <;>
      simp [forwardPreAct_succ, forwardAct_zero, batchAffine_apply, Matrix.mul_apply,
        Fin.sum_univ_two, params, W₁, b₁, X] <;> norm_num
  have hZ1_ne : ∀ l j : Fin 2, forwardPreAct 2 n params X 1 le_rfl (by decide) l j ≠ 0 := by
    intro l j; rw [hZ1_val l j]; split_ifs <;> norm_num
  have hZ_ne_all : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk : k < 2) (l j : Fin 2),
      forwardPreAct 2 n params X k hk1 hk.le l j ≠ 0 := fun k hk1 hk l j ↦ by
    have hkeq : k = 1 := by omega
    subst k; exact hZ1_ne l j
  have hY_sum : ∀ l : Fin 2, ∑ j : Fin 2, Y l j = 1 := fun l ↦ by
    fin_cases l <;> simp [Y, Fin.sum_univ_two]
  have hout_sum : ∀ l : Fin 2, ∑ j : Fin 2, networkOutput 2 n params X l j = 1 :=
    sum_forwardAct_last_row_eq_one 2 n params X (by decide) (by decide)
  have hout_pos : ∀ l j : Fin 2, 0 < networkOutput 2 n params X l j :=
    forwardAct_last_pos 2 n params X (by decide)
  have hloss_pos : 0 < networkCrossEntropyLoss 2 n params X Y := by
    rw [networkCrossEntropyLoss_apply, crossEntropyLoss_apply]
    have h01_lt : networkOutput 2 n params X 0 1 < 1 := by
      have hs := hout_sum 0; rw [Fin.sum_univ_two] at hs; linarith [hout_pos 0 0]
    have h10_lt : networkOutput 2 n params X 1 0 < 1 := by
      have hs := hout_sum 1; rw [Fin.sum_univ_two] at hs; linarith [hout_pos 1 1]
    have hsum_neg :
        ∑ i : Fin 2, ∑ j : Fin 2, Y i j * Real.log (networkOutput 2 n params X i j) < 0 := by
      simp only [Fin.sum_univ_two, Y, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_mul, one_mul, zero_add, add_zero]
      linarith [Real.log_neg (hout_pos 0 1) h01_lt, Real.log_neg (hout_pos 1 0) h10_lt]
    nlinarith
  have hH1_val : ∀ l j : Fin 2,
      forwardAct 2 n params X 1 (by decide) l j = if l = j then (2 : ℝ) else 1 := fun l j ↦ by
    rw [forwardAct_eq_reluMatrix_of_lt 2 n params X le_rfl (by decide : 1 < 2), reluMatrix_apply,
      hZ1_val l j]; split_ifs <;> simp [Real.relu_of_nonneg]
  have hgrad2_ne : backpropGradW 2 n params X Y 1 ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) h0
    simp only [backpropGradW_apply, Fin.val_one, backpropGradZ_last 2 n params X Y (by decide),
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.zero_apply, Fin.sum_univ_two, hH1_val, smul_eq_mul] at h00 h10
    have hY00 : Y 0 0 = 0 := rfl; have hY10 : Y 1 0 = 1 := rfl
    simp only [show ((0 : Fin 2) = 1) = False by decide, show ((1 : Fin 2) = 0) = False by decide,
      ↓reduceIte, hY00, hY10] at h00 h10; linarith [hout_pos 0 0]
  have hgrad1_ne : backpropGradW 2 n params X Y 0 ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
    have hp1 : (params ⟨1, by decide⟩).W = W₂ := rfl
    have hX00 : X 0 0 = 1 := rfl; have hX10 : X 1 0 = 0 := rfl; have hY00 : Y 0 0 = 0 := rfl
    have hW00 : W₂ 0 0 = 1 := rfl; have hW01 : W₂ 0 1 = 0 := rfl
    rw [backpropGradW_apply] at h00
    simp only [Fin.val_zero, forwardAct_zero,
      backpropGradZ_of_lt 2 n params X Y le_rfl (by decide : 1 < 2), Nat.reduceAdd, hp1,
      backpropGradZ_last 2 n params X Y (by decide), Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.hadamard_apply, reluDerivMatrix_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.zero_apply, Fin.sum_univ_two, hZ1_val, reluDeriv_apply, hX00, hX10, smul_eq_mul,
      ↓reduceIte] at h00
    rw [Fin.sum_univ_two, hY00, hW00, hW01] at h00; norm_num at h00
    linarith [forwardAct_last_pos 2 n params X (by decide) 0 0]
  exact ⟨hZ1_ne, hout_sum, hloss_pos, hgrad1_ne, hgrad2_ne,
    hasGradientAt_networkCrossEntropyLoss_weight 2 n params X Y hY_sum hZ_ne_all 0⟩

end ZeroInitAndWitness

end Papers.arxiv_2510_18862
