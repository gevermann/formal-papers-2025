module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhak Yisrael Elboher, Omri Isac, Guy
   Katz, Tobias Ladner, Haoze Wu, "Abstraction-Based Proof Production in Formal Verification of
   Neural Networks", arXiv:2506.09455, https://arxiv.org/abs/2506.09455. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_09455.Box
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Indexed

/-!
# Deep Neural Networks, Abstract Networks, and Verification Queries

This module formalizes deep neural networks (DNNs), verification queries, abstract neural networks
with Minkowski-sum bias error sets, interval bound propagation (IBP) over both concrete and
abstract networks, and the modular `abs-proof` rule from Yizhak Yisrael Elboher, Omri Isac, Guy
Katz, Tobias Ladner, and Haoze Wu, *Abstraction-Based Proof Production in Formal Verification of
Neural Networks* (`arXiv:2506.09455`), Sections 2–4 (`eq:dnn`, `eq:dnn-verification`,
`eq:unsat-dnn_vericiation`, `fig:absproofrule`, `eq:dnn-set-propagation-exact`,
`eq:bounds-computation`, `eq:rednn`, `eq:corabasecase`, `eq:unsat-rednn_vericiation`).

## Main definitions

* `Papers.arxiv_2506_09455.Layer` and `Papers.arxiv_2506_09455.DNN`: feedforward neural
  networks `f : ℝ^{n₀} → ℝ^{n_L}` (`eq:dnn`), with canonical bridge `DNN.ofMLPSpec` from
  `TauCeti.Neuromanifold.MLPSpec`.
* `Papers.arxiv_2506_09455.DNN.Sat`, `Papers.arxiv_2506_09455.DNN.Unsat`: satisfiability and
  unsatisfiability of verification queries `⟨f, P, Q⟩` (`eq:dnn-verification`,
  `eq:unsat-dnn_vericiation`).
* `Papers.arxiv_2506_09455.DNN.exactHiddenSet`, `DNN.exactOutputSet`, and `DNN.ibpHiddenBox`:
  exact set propagation (`eq:dnn-set-propagation-exact`) and IBP (`eq:bounds-computation`).
* `Papers.arxiv_2506_09455.AbstractLayer` and `Papers.arxiv_2506_09455.AbstractDNN`: abstract
  neural networks whose layers add error sets via Minkowski sum (`eq:rednn`), with trivial
  abstraction `DNN.toAbstract` (`eq:corabasecase`) and abstract query predicates
  `AbstractDNN.Sat`/`AbstractDNN.Unsat` (`eq:unsat-rednn_vericiation`).
* `Papers.arxiv_2506_09455.BoxAbstractLayer` and `Papers.arxiv_2506_09455.BoxAbstractDNN`:
  hyperrectangle-bias abstract networks used by CORA and Marabou, together with abstract IBP
  propagation `BoxAbstractDNN.ibpHiddenBox`.

## Main results

* `Papers.arxiv_2506_09455.DNN.eval_ofMLPSpec`: semantic equivalence between `DNN.ofMLPSpec` and
  `TauCeti.Neuromanifold.MLPSpec.realize`.
* `Papers.arxiv_2506_09455.DNN.exactHiddenSet_eq_image` and `DNN.exactOutputSet_eq_image`: exact
  set propagation equals the forward image of the input set.
* `Papers.arxiv_2506_09455.DNN.exactHiddenSet_subset_ibpHiddenBox` and
  `BoxAbstractDNN.evalHiddenSet_subset_ibpHiddenBox`: soundness of IBP on concrete and abstract
  networks with monotone activations.
* `Papers.arxiv_2506_09455.DNN.toAbstract_eval` and `DNN.eval_mem_toAbstract`: base case
  `f(x) ∈ f̂₀(x) = {f(x)}` (`eq:corabasecase`).
* `Papers.arxiv_2506_09455.abs_proof_sound`: soundness of the modular `abs-proof` rule
  (`fig:absproofrule`).
-/

public section

namespace Papers.arxiv_2506_09455

open Matrix
open scoped Pointwise

/-! ### Concrete DNN layers and networks (`eq:dnn`) -/

/-- A single feedforward neural network layer `h ↦ φ(W *ᵥ h + b)` from `ℝ^{nIn}` to `ℝ^{nOut}`. -/
@[ext]
structure Layer (nIn nOut : ℕ) where
  /-- Weight matrix `W ∈ ℝ^{nOut × nIn}`. -/
  weight : Matrix (Fin nOut) (Fin nIn) ℝ
  /-- Bias vector `b ∈ ℝ^{nOut}`. -/
  bias : Fin nOut → ℝ
  /-- Coordinatewise scalar activation function `φ : ℝ → ℝ`. -/
  act : ℝ → ℝ

namespace Layer

/-- Evaluate a single concrete layer on an input vector `x`. -/
def eval {nIn nOut : ℕ} (l : Layer nIn nOut) (x : Fin nIn → ℝ) : Fin nOut → ℝ :=
  applyAct l.act (l.weight *ᵥ x + l.bias)

/-- Coordinate evaluation of a concrete layer. -/
theorem eval_apply {nIn nOut : ℕ} (l : Layer nIn nOut) (x : Fin nIn → ℝ) (i : Fin nOut) :
    l.eval x i = l.act ((l.weight *ᵥ x) i + l.bias i) := by
  rw [eval, applyAct_apply, Pi.add_apply]

/-- Exact set propagation through a single concrete layer: `φ(W S + b)`. -/
def evalSet {nIn nOut : ℕ} (l : Layer nIn nOut) (S : Set (Fin nIn → ℝ)) : Set (Fin nOut → ℝ) :=
  applyAct l.act '' ((fun v ↦ l.weight *ᵥ v) '' S + {l.bias})

/-- Exact set propagation through a layer equals the image of `l.eval`. -/
theorem evalSet_eq_image {nIn nOut : ℕ} (l : Layer nIn nOut) (S : Set (Fin nIn → ℝ)) :
    l.evalSet S = l.eval '' S := by
  ext y
  simp only [evalSet, Set.mem_image, Set.mem_add, Set.mem_singleton_iff]
  constructor
  · rintro ⟨z, ⟨_, ⟨x, hx, rfl⟩, b', rfl, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨l.weight *ᵥ x + l.bias, ⟨l.weight *ᵥ x, ⟨x, hx, rfl⟩, l.bias, rfl, rfl⟩, rfl⟩

/-- One-step interval bound propagation (IBP) through a monotone concrete layer. -/
def ibpStep {nIn nOut : ℕ} (l : Layer nIn nOut) (hl : Monotone l.act) (B : Box nIn) : Box nOut :=
  (B.ibpAffine l.weight l.bias).mapMonotone l.act hl

/-- Soundness of one-step concrete layer IBP. -/
theorem eval_mem_ibpStep {nIn nOut : ℕ} (l : Layer nIn nOut) (hl : Monotone l.act)
    {B : Box nIn} {x : Fin nIn → ℝ} (hx : x ∈ B) :
    l.eval x ∈ l.ibpStep hl B :=
  Box.applyAct_mem_mapMonotone hl (Box.affine_mem_ibpAffine l.weight l.bias hx)

/-- Set-level soundness of one-step concrete layer IBP. -/
theorem evalSet_subset_ibpStep {nIn nOut : ℕ} (l : Layer nIn nOut) (hl : Monotone l.act)
    (B : Box nIn) :
    l.evalSet (B : Set (Fin nIn → ℝ)) ⊆ (l.ibpStep hl B : Set (Fin nOut → ℝ)) := by
  rw [evalSet_eq_image]
  rintro _ ⟨x, hx, rfl⟩
  exact eval_mem_ibpStep l hl hx

end Layer

/-- A feedforward Deep Neural Network (`eq:dnn`) of depth `L` mapping `ℝ^{nIn}` to `ℝ^{nOut}`. -/
inductive DNN : ℕ → ℕ → ℕ → Type
  | nil {n : ℕ} : DNN 0 n n
  | cons {L n₀ n₁ n₂ : ℕ} (layer : Layer n₀ n₁) (rest : DNN L n₁ n₂) : DNN (L + 1) n₀ n₂

namespace DNN

/-- Width of layer `k` (`0 ≤ k ≤ L`), where `k = 0` is the input dimension and `k = L` is the
output dimension. Exposed so dependent layer vector types reduce definitionally. -/
@[expose]
def width : {L nIn nOut : ℕ} → DNN L nIn nOut → Fin (L + 1) → ℕ
  | 0, n, _, .nil, _ => n
  | _ + 1, n₀, _, .cons _ rest, i => Fin.cases n₀ (fun j ↦ rest.width j) i

/-- The zeroth width of a DNN is its input dimension `nIn`. -/
@[simp]
theorem width_zero {L nIn nOut : ℕ} (f : DNN L nIn nOut) : f.width 0 = nIn := by
  cases f <;> rfl

/-- The final width of a DNN is its output dimension `nOut`. -/
@[simp]
theorem width_last {L nIn nOut : ℕ} (f : DNN L nIn nOut) : f.width (Fin.last L) = nOut := by
  induction f with
  | nil => rfl
  | cons _ rest ih =>
    rw [width, ← Fin.succ_last, Fin.cases_succ]
    exact ih

/-- Evaluate a DNN on an input vector `x ∈ ℝ^{nIn}` (`eq:dnn`). -/
def eval : {L nIn nOut : ℕ} → DNN L nIn nOut → (Fin nIn → ℝ) → Fin nOut → ℝ
  | 0, _, _, .nil, x => x
  | _ + 1, _, _, .cons l rest, x => rest.eval (l.eval x)

/-- Evaluation of a zero-layer DNN is the identity. -/
@[simp]
theorem eval_nil {n : ℕ} (x : Fin n → ℝ) : (DNN.nil (n := n)).eval x = x := by rfl

/-- Evaluation of a `cons` DNN composes the first layer with the remaining network. -/
@[simp]
theorem eval_cons {L n₀ n₁ n₂ : ℕ} (l : Layer n₀ n₁) (rest : DNN L n₁ n₂) (x : Fin n₀ → ℝ) :
    (DNN.cons l rest).eval x = rest.eval (l.eval x) := by rfl

/-- Hidden-layer evaluation `h_k(x)` for `0 ≤ k ≤ L` (`eq:dnn`). -/
def evalLayer : {L nIn nOut : ℕ} → (f : DNN L nIn nOut) → (Fin nIn → ℝ) →
    (k : Fin (L + 1)) → Fin (f.width k) → ℝ
  | 0, _, _, .nil, x, _ => x
  | _ + 1, _, _, .cons l rest, x, k =>
      Fin.cases (motive := fun j ↦ Fin ((DNN.cons l rest).width j) → ℝ)
        x (fun j ↦ rest.evalLayer (l.eval x) j) k

/-- Hidden-layer evaluation on `DNN.nil`. -/
@[simp]
theorem evalLayer_nil {n : ℕ} (x : Fin n → ℝ) (k : Fin 1) :
    (DNN.nil (n := n)).evalLayer x k = x := by rfl

/-- Hidden-layer evaluation on `DNN.cons` at index `0`. -/
@[simp]
theorem evalLayer_cons_zero {L n₀ n₁ n₂ : ℕ} (l : Layer n₀ n₁) (rest : DNN L n₁ n₂)
    (x : Fin n₀ → ℝ) :
    (DNN.cons l rest).evalLayer x 0 = x := by rfl

/-- Hidden-layer evaluation on `DNN.cons` at index `j.succ`. -/
@[simp]
theorem evalLayer_cons_succ {L n₀ n₁ n₂ : ℕ} (l : Layer n₀ n₁) (rest : DNN L n₁ n₂)
    (x : Fin n₀ → ℝ) (j : Fin (L + 1)) :
    (DNN.cons l rest).evalLayer x j.succ = rest.evalLayer (l.eval x) j := by rfl

/-- The final layer output of `evalLayer` equals `f.eval x`. -/
theorem evalLayer_last {L nIn nOut : ℕ} (f : DNN L nIn nOut) (x : Fin nIn → ℝ) :
    f.evalLayer x (Fin.last L) = f.eval x ∘ Fin.cast f.width_last := by
  induction f with
  | nil => rfl
  | cons l rest ih => exact ih (l.eval x)

/-- Exact set propagation `ℋ*_k` through layer `k` (`eq:dnn-set-propagation-exact`). -/
def exactHiddenSet : {L nIn nOut : ℕ} → (f : DNN L nIn nOut) → Set (Fin nIn → ℝ) →
    (k : Fin (L + 1)) → Set (Fin (f.width k) → ℝ)
  | 0, _, _, .nil, P, _ => P
  | _ + 1, _, _, .cons l rest, P, k =>
      Fin.cases (motive := fun j ↦ Set (Fin ((DNN.cons l rest).width j) → ℝ))
        P (fun j ↦ rest.exactHiddenSet (l.evalSet P) j) k

/-- Exact hidden set on `DNN.nil`. -/
@[simp]
theorem exactHiddenSet_nil {n : ℕ} (P : Set (Fin n → ℝ)) (k : Fin 1) :
    (DNN.nil (n := n)).exactHiddenSet P k = P := by rfl

/-- Exact hidden set on `DNN.cons` at index `0`. -/
@[simp]
theorem exactHiddenSet_cons_zero {L n₀ n₁ n₂ : ℕ} (l : Layer n₀ n₁) (rest : DNN L n₁ n₂)
    (P : Set (Fin n₀ → ℝ)) :
    (DNN.cons l rest).exactHiddenSet P 0 = P := by rfl

/-- Exact hidden set on `DNN.cons` at index `j.succ`. -/
@[simp]
theorem exactHiddenSet_cons_succ {L n₀ n₁ n₂ : ℕ} (l : Layer n₀ n₁) (rest : DNN L n₁ n₂)
    (P : Set (Fin n₀ → ℝ)) (j : Fin (L + 1)) :
    (DNN.cons l rest).exactHiddenSet P j.succ = rest.exactHiddenSet (l.evalSet P) j := by rfl

/-- Exact output set `𝒴* = f(𝒫)` (`eq:dnn-set-propagation-exact`). -/
def exactOutputSet : {L nIn nOut : ℕ} → DNN L nIn nOut → Set (Fin nIn → ℝ) → Set (Fin nOut → ℝ)
  | 0, _, _, .nil, P => P
  | _ + 1, _, _, .cons l rest, P => rest.exactOutputSet (l.evalSet P)

/-- Exact hidden set propagation at layer `k` equals the image of `P` under `evalLayer · k`. -/
theorem exactHiddenSet_eq_image {L nIn nOut : ℕ} (f : DNN L nIn nOut) (P : Set (Fin nIn → ℝ))
    (k : Fin (L + 1)) :
    f.exactHiddenSet P k = (fun x ↦ f.evalLayer x k) '' P := by
  induction f with
  | nil =>
    exact (Set.image_id P).symm
  | cons l rest ih =>
    refine Fin.cases ?_ ?_ k
    · exact (Set.image_id P).symm
    · intro j
      rw [exactHiddenSet_cons_succ, ih (l.evalSet P) j, l.evalSet_eq_image, ← Set.image_comp]
      rfl

/-- Exact output set propagation equals the forward image `f.eval '' P`. -/
theorem exactOutputSet_eq_image {L nIn nOut : ℕ} (f : DNN L nIn nOut) (P : Set (Fin nIn → ℝ)) :
    f.exactOutputSet P = f.eval '' P := by
  induction f with
  | nil => simp [exactOutputSet]
  | cons l rest ih =>
    simp only [exactOutputSet, eval_cons]
    rw [ih (l.evalSet P), l.evalSet_eq_image, ← Set.image_comp]
    rfl

/-- Predicate stating that every layer of a DNN has a monotone activation function. -/
@[expose]
def AllMonotone : {L nIn nOut : ℕ} → DNN L nIn nOut → Prop
  | 0, _, _, .nil => True
  | _ + 1, _, _, .cons l rest => Monotone l.act ∧ rest.AllMonotone

/-- Interval bound propagation (`eq:bounds-computation`) computing a hyperrectangle
over-approximating the exact hidden set `ℋ*_k` at each layer `k`. -/
def ibpHiddenBox : {L nIn nOut : ℕ} → (f : DNN L nIn nOut) → f.AllMonotone → Box nIn →
    (k : Fin (L + 1)) → Box (f.width k)
  | 0, _, _, .nil, _, P, _ => P
  | _ + 1, _, _, .cons l rest, hact, P, k =>
      Fin.cases (motive := fun j ↦ Box ((DNN.cons l rest).width j))
        P (fun j ↦ rest.ibpHiddenBox hact.2 (l.ibpStep hact.1 P) j) k

/-- IBP hidden box on `DNN.nil`. -/
@[simp]
theorem ibpHiddenBox_nil {n : ℕ} (hact : (DNN.nil (n := n)).AllMonotone) (P : Box n) (k : Fin 1) :
    (DNN.nil (n := n)).ibpHiddenBox hact P k = P := by rfl

/-- IBP hidden box on `DNN.cons` at index `0`. -/
@[simp]
theorem ibpHiddenBox_cons_zero {L n₀ n₁ n₂ : ℕ} (l : Layer n₀ n₁) (rest : DNN L n₁ n₂)
    (hact : (DNN.cons l rest).AllMonotone) (P : Box n₀) :
    (DNN.cons l rest).ibpHiddenBox hact P 0 = P := by rfl

/-- IBP hidden box on `DNN.cons` at index `j.succ`. -/
@[simp]
theorem ibpHiddenBox_cons_succ {L n₀ n₁ n₂ : ℕ} (l : Layer n₀ n₁) (rest : DNN L n₁ n₂)
    (hact : (DNN.cons l rest).AllMonotone) (P : Box n₀) (j : Fin (L + 1)) :
    (DNN.cons l rest).ibpHiddenBox hact P j.succ =
      rest.ibpHiddenBox hact.2 (l.ibpStep hact.1 P) j := by rfl

/-- Interval bound propagation output hyperrectangle over-approximating `f(P)`. -/
def ibpOutputBox : {L nIn nOut : ℕ} → (f : DNN L nIn nOut) → f.AllMonotone → Box nIn → Box nOut
  | 0, _, _, .nil, _, P => P
  | _ + 1, _, _, .cons l rest, hact, P => rest.ibpOutputBox hact.2 (l.ibpStep hact.1 P)

/-- Soundness of IBP on a concrete DNN (`eq:bounds-computation`): `ℋ*_k ⊆ ℐ_k` for every `k`. -/
theorem exactHiddenSet_subset_ibpHiddenBox {L nIn nOut : ℕ} (f : DNN L nIn nOut)
    (hact : f.AllMonotone) (P : Box nIn) (k : Fin (L + 1)) :
    f.exactHiddenSet (P : Set (Fin nIn → ℝ)) k ⊆
      (f.ibpHiddenBox hact P k : Set (Fin (f.width k) → ℝ)) := by
  induction f with
  | nil => exact Set.Subset.rfl
  | cons l rest ih =>
    refine Fin.cases ?_ ?_ k
    · exact Set.Subset.rfl
    · intro j
      rw [exactHiddenSet_cons_succ, ibpHiddenBox_cons_succ]
      have hsub : l.evalSet (P : Set _) ⊆ (l.ibpStep hact.1 P : Set _) :=
        l.evalSet_subset_ibpStep hact.1 P
      have hmono : rest.exactHiddenSet (l.evalSet (P : Set _)) j ⊆
          rest.exactHiddenSet (l.ibpStep hact.1 P : Set _) j := by
        rw [exactHiddenSet_eq_image, exactHiddenSet_eq_image]
        exact Set.image_mono hsub
      exact hmono.trans (ih hact.2 (l.ibpStep hact.1 P) j)

/-- Soundness of output IBP on a concrete DNN: `f(P) ⊆ f.ibpOutputBox hact P`. -/
theorem exactOutputSet_subset_ibpOutputBox {L nIn nOut : ℕ} (f : DNN L nIn nOut)
    (hact : f.AllMonotone) (P : Box nIn) :
    f.exactOutputSet (P : Set (Fin nIn → ℝ)) ⊆ (f.ibpOutputBox hact P : Set (Fin nOut → ℝ)) := by
  induction f with
  | nil => exact Set.Subset.rfl
  | cons l rest ih =>
    simp only [exactOutputSet, ibpOutputBox]
    have hsub : l.evalSet (P : Set _) ⊆ (l.ibpStep hact.1 P : Set _) :=
      l.evalSet_subset_ibpStep hact.1 P
    have hmono : rest.exactOutputSet (l.evalSet (P : Set _)) ⊆
        rest.exactOutputSet (l.ibpStep hact.1 P : Set _) := by
      rw [exactOutputSet_eq_image, exactOutputSet_eq_image]
      exact Set.image_mono hsub
    exact hmono.trans (ih hact.2 (l.ibpStep hact.1 P))

/-- Canonical conversion from TauCeti's `TauCeti.Neuromanifold.MLPSpec` to `DNN`. -/
def ofMLPSpec : {L : ℕ} → (A : TauCeti.Neuromanifold.MLPSpec ℝ L) → A.Parameters →
    DNN L (A.width 0) (A.width (Fin.last L))
  | 0, _, _ => .nil
  | _ + 1, A, θ =>
      let w₀ : Matrix (Fin (A.width (Fin.succ 0))) (Fin (A.width 0)) ℝ :=
        (θ 0).1.submatrix id (Fin.cast (congrArg A.width Fin.castSucc_zero.symm))
      let θTail : A.tail.Parameters :=
        fun i ↦ ((θ i.succ).1, (θ i.succ).2)
      .cons ⟨w₀, (θ 0).2, A.layerActivation 0⟩ (ofMLPSpec A.tail θTail)

/-- Helper: prefix evaluation of `A.tail` agrees with shifting the prefix of `A`. -/
private theorem evalPrefix_tail_eq {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ (L + 1))
    (θ : A.Parameters) (x : Fin (A.width 0) → ℝ) (i : Fin (L + 1)) :
    let θTail : A.tail.Parameters := fun j ↦ ((θ j.succ).1, (θ j.succ).2)
    let h₁ : Fin (A.tail.width 0) → ℝ :=
      fun j ↦ A.layerActivation 0
        (((θ 0).1.submatrix id (Fin.cast (congrArg A.width Fin.castSucc_zero.symm)) *ᵥ x) j +
          (θ 0).2 j)
    A.tail.evalPrefix θTail h₁ i = A.evalPrefix θ x i.succ := by
  intro θTail h₁
  induction i using Fin.induction with
  | zero =>
    refine Eq.trans (A.tail.evalPrefix_zero θTail h₁) ?_
    rw [A.evalPrefix_succ θ x 0]
    funext j
    dsimp only [h₁]
    congr 1
    congr 1
    have hx0 : A.evalPrefix θ x (Fin.castSucc 0) =
        x ∘ Fin.cast (congrArg A.width Fin.castSucc_zero) := by
      change A.evalPrefix θ x 0 = x
      exact A.evalPrefix_zero θ x
    simp only [mulVec, dotProduct]
    rw [hx0]
    rfl
  | succ i ih =>
    refine Eq.trans (A.tail.evalPrefix_succ θTail h₁ i) ?_
    refine Eq.trans ?_ (A.evalPrefix_succ θ x i.succ).symm
    funext j
    rw [A.layerActivation_tail i]
    congr 1
    congr 1
    have hih : A.tail.evalPrefix θTail h₁ i.castSucc = A.evalPrefix θ x i.succ.castSucc := ih
    exact congrFun (congrArg (Matrix.mulVec (θ i.succ).1) hih) j

/-- `DNN.ofMLPSpec` realizes the exact same function as `TauCeti.Neuromanifold.MLPSpec.realize`. -/
theorem eval_ofMLPSpec {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (θ : A.Parameters)
    (x : Fin (A.width 0) → ℝ) :
    (ofMLPSpec A θ).eval x = A.realize θ x := by
  induction L with
  | zero =>
    simp [ofMLPSpec, TauCeti.Neuromanifold.MLPSpec.realize_depth_zero]
  | succ L ih =>
    let w₀ : Matrix (Fin (A.width (Fin.succ 0))) (Fin (A.width 0)) ℝ :=
      (θ 0).1.submatrix id (Fin.cast (congrArg A.width Fin.castSucc_zero.symm))
    let θTail : A.tail.Parameters := fun i ↦ ((θ i.succ).1, (θ i.succ).2)
    let h₁ : Fin (A.tail.width 0) → ℝ :=
      (Layer.mk w₀ (θ 0).2 (A.layerActivation 0)).eval x
    rw [TauCeti.Neuromanifold.MLPSpec.realize_def]
    refine Eq.trans (ih A.tail θTail h₁) ?_
    refine Eq.trans ?_ (evalPrefix_tail_eq A θ x (Fin.last L))
    rw [TauCeti.Neuromanifold.MLPSpec.realize_def]
    congr 1
    funext j
    exact Layer.eval_apply _ _ j

/-! ### Concrete verification queries (`eq:dnn-verification`, `eq:unsat-dnn_vericiation`) -/

/-- Satisfiability of a concrete DNN verification query `⟨f, P, Q⟩` (`eq:dnn-verification`):
there exists `x ∈ P` with `f(x) ∈ Q`. -/
def Sat {L nIn nOut : ℕ} (f : DNN L nIn nOut) (P : Set (Fin nIn → ℝ))
    (Q : Set (Fin nOut → ℝ)) : Prop :=
  ∃ x ∈ P, f.eval x ∈ Q

/-- Unsatisfiability `unsat(⟨f, P, Q⟩)` (`eq:unsat-dnn_vericiation`):
every `x ∈ P` satisfies `f(x) ∉ Q`. -/
def Unsat {L nIn nOut : ℕ} (f : DNN L nIn nOut) (P : Set (Fin nIn → ℝ))
    (Q : Set (Fin nOut → ℝ)) : Prop :=
  ∀ x ∈ P, f.eval x ∉ Q

/-- Characterization of concrete query satisfiability. -/
theorem sat_iff {L nIn nOut : ℕ} {f : DNN L nIn nOut} {P : Set (Fin nIn → ℝ)}
    {Q : Set (Fin nOut → ℝ)} :
    f.Sat P Q ↔ ∃ x ∈ P, f.eval x ∈ Q := Iff.rfl

/-- Characterization of concrete query unsatisfiability. -/
theorem unsat_iff {L nIn nOut : ℕ} {f : DNN L nIn nOut} {P : Set (Fin nIn → ℝ)}
    {Q : Set (Fin nOut → ℝ)} :
    f.Unsat P Q ↔ ∀ x ∈ P, f.eval x ∉ Q := Iff.rfl

/-- Duality between `Unsat` and `Sat` for concrete DNN verification queries. -/
theorem unsat_iff_not_sat {L nIn nOut : ℕ} (f : DNN L nIn nOut) (P : Set (Fin nIn → ℝ))
    (Q : Set (Fin nOut → ℝ)) :
    f.Unsat P Q ↔ ¬ f.Sat P Q := by
  simp only [Unsat, Sat, not_exists, not_and]

/-- `f.Unsat P Q` holds iff the exact output set `f(P)` is disjoint from `Q`. -/
theorem unsat_iff_disjoint_exactOutputSet {L nIn nOut : ℕ} (f : DNN L nIn nOut)
    (P : Set (Fin nIn → ℝ)) (Q : Set (Fin nOut → ℝ)) :
    f.Unsat P Q ↔ f.exactOutputSet P ∩ Q = ∅ := by
  rw [exactOutputSet_eq_image, Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h y hy
    rcases hy with ⟨⟨x, hx, rfl⟩, hyQ⟩
    exact h x hx hyQ
  · intro h x hx hfxQ
    exact h (f.eval x) ⟨⟨x, hx, rfl⟩, hfxQ⟩

end DNN

/-! ### Abstract DNN layers and networks (`eq:rednn`, `eq:corabasecase`) -/

/-- An abstract neural network layer with bias-error set `errBound ⊆ ℝ^{nOut}` (`eq:rednn`). -/
@[ext]
structure AbstractLayer (nIn nOut : ℕ) where
  /-- Abstract weight matrix `Ŵ ∈ ℝ^{nOut × nIn}`. -/
  weight : Matrix (Fin nOut) (Fin nIn) ℝ
  /-- Abstract scalar bias `b̂ ∈ ℝ^{nOut}`. -/
  bias : Fin nOut → ℝ
  /-- Bias error set `Î ⊆ ℝ^{nOut}` added via Minkowski sum. -/
  errBound : Set (Fin nOut → ℝ)
  /-- Coordinatewise scalar activation function `φ : ℝ → ℝ`. -/
  act : ℝ → ℝ

namespace AbstractLayer

/-- Set-valued evaluation of an abstract layer (`eq:rednn`):
`φ(Ŵ *ᵥ S ⊕ {b̂} ⊕ Î)`. -/
def evalSet {nIn nOut : ℕ} (l : AbstractLayer nIn nOut) (S : Set (Fin nIn → ℝ)) :
    Set (Fin nOut → ℝ) :=
  applyAct l.act '' ((fun v ↦ l.weight *ᵥ v) '' S + {l.bias} + l.errBound)

/-- Explicit membership characterization of `AbstractLayer.evalSet`. -/
theorem mem_evalSet_iff {nIn nOut : ℕ} (l : AbstractLayer nIn nOut) (S : Set (Fin nIn → ℝ))
    (y : Fin nOut → ℝ) :
    y ∈ l.evalSet S ↔
      ∃ h ∈ S, ∃ e ∈ l.errBound, y = applyAct l.act (l.weight *ᵥ h + l.bias + e) := by
  simp only [evalSet, Set.mem_image, Set.mem_add, Set.mem_singleton_iff]
  constructor
  · rintro ⟨z, ⟨_, ⟨_, ⟨h, hh, rfl⟩, b', rfl, rfl⟩, e, he, rfl⟩, rfl⟩
    exact ⟨h, hh, e, he, rfl⟩
  · rintro ⟨h, hh, e, he, rfl⟩
    exact ⟨l.weight *ᵥ h + l.bias + e,
      ⟨l.weight *ᵥ h + l.bias, ⟨l.weight *ᵥ h, ⟨h, hh, rfl⟩, l.bias, rfl, rfl⟩, e, he, rfl⟩,
      rfl⟩

/-- `AbstractLayer.evalSet` is monotone with respect to input set inclusion. -/
theorem evalSet_mono {nIn nOut : ℕ} (l : AbstractLayer nIn nOut) {S₁ S₂ : Set (Fin nIn → ℝ)}
    (hS : S₁ ⊆ S₂) :
    l.evalSet S₁ ⊆ l.evalSet S₂ := by
  intro y hy
  rcases (l.mem_evalSet_iff S₁ y).mp hy with ⟨h, hh, e, he, rfl⟩
  exact (l.mem_evalSet_iff S₂ _).mpr ⟨h, hS hh, e, he, rfl⟩

/-- `AbstractLayer.evalSet` is monotone in the error bound `errBound`. -/
theorem evalSet_mono_errBound {nIn nOut : ℕ} {l₁ l₂ : AbstractLayer nIn nOut}
    (hw : l₁.weight = l₂.weight) (hb : l₁.bias = l₂.bias) (ha : l₁.act = l₂.act)
    (he : l₁.errBound ⊆ l₂.errBound) (S : Set (Fin nIn → ℝ)) :
    l₁.evalSet S ⊆ l₂.evalSet S := by
  intro y hy
  rcases (l₁.mem_evalSet_iff S y).mp hy with ⟨h, hh, e, he₁, rfl⟩
  exact (l₂.mem_evalSet_iff S _).mpr ⟨h, hh, e, he he₁, by rw [hw, hb, ha]⟩

/-- `AbstractLayer.evalSet` distributes over indexed unions. -/
theorem evalSet_biUnion {ι : Type*} {nIn nOut : ℕ} (l : AbstractLayer nIn nOut) (I : Set ι)
    (F : ι → Set (Fin nIn → ℝ)) :
    l.evalSet (⋃ i ∈ I, F i) = ⋃ i ∈ I, l.evalSet (F i) := by
  ext y
  simp only [mem_evalSet_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨h, ⟨i, hi, hh⟩, e, he, rfl⟩
    exact ⟨i, hi, h, hh, e, he, rfl⟩
  · rintro ⟨i, hi, h, hh, e, he, rfl⟩
    exact ⟨h, ⟨i, hi, hh⟩, e, he, rfl⟩

end AbstractLayer

/-- Embed a concrete layer as a trivial abstract layer with `errBound = {0}`. -/
def Layer.toAbstract {nIn nOut : ℕ} (l : Layer nIn nOut) : AbstractLayer nIn nOut where
  weight := l.weight
  bias := l.bias
  errBound := {0}
  act := l.act

/-- Weight matrix of `Layer.toAbstract`. -/
@[simp]
theorem Layer.toAbstract_weight {nIn nOut : ℕ} (l : Layer nIn nOut) :
    l.toAbstract.weight = l.weight := by rfl

/-- Bias vector of `Layer.toAbstract`. -/
@[simp]
theorem Layer.toAbstract_bias {nIn nOut : ℕ} (l : Layer nIn nOut) :
    l.toAbstract.bias = l.bias := by rfl

/-- Error bound of `Layer.toAbstract`. -/
@[simp]
theorem Layer.toAbstract_errBound {nIn nOut : ℕ} (l : Layer nIn nOut) :
    l.toAbstract.errBound = {0} := by rfl

/-- Activation of `Layer.toAbstract`. -/
@[simp]
theorem Layer.toAbstract_act {nIn nOut : ℕ} (l : Layer nIn nOut) :
    l.toAbstract.act = l.act := by rfl

/-- Evaluating a trivially abstracted layer on a set `S` equals the image `l.eval '' S`. -/
theorem Layer.toAbstract_evalSet {nIn nOut : ℕ} (l : Layer nIn nOut) (S : Set (Fin nIn → ℝ)) :
    l.toAbstract.evalSet S = l.eval '' S := by
  ext y
  rw [AbstractLayer.mem_evalSet_iff]
  simp only [toAbstract, Set.mem_singleton_iff, Set.mem_image]
  constructor
  · rintro ⟨h, hh, _, rfl, rfl⟩
    exact ⟨h, hh, by simp [Layer.eval]⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨h, hh, 0, rfl, by simp [Layer.eval]⟩

/-- Evaluating a trivially abstracted layer on `{x}` yields `{l.eval x}`. -/
@[simp]
theorem Layer.toAbstract_evalSet_singleton {nIn nOut : ℕ} (l : Layer nIn nOut)
    (x : Fin nIn → ℝ) :
    l.toAbstract.evalSet {x} = {l.eval x} := by
  rw [l.toAbstract_evalSet, Set.image_singleton]

/-- An abstract neural network (`eq:rednn`) of depth `L` mapping `ℝ^{nIn}` to subsets of
`ℝ^{nOut}`. -/
inductive AbstractDNN : ℕ → ℕ → ℕ → Type
  | nil {n : ℕ} : AbstractDNN 0 n n
  | cons {L n₀ n₁ n₂ : ℕ} (layer : AbstractLayer n₀ n₁) (rest : AbstractDNN L n₁ n₂) :
      AbstractDNN (L + 1) n₀ n₂

namespace AbstractDNN

/-- Width of layer `k` (`0 ≤ k ≤ L`) of an abstract DNN. Exposed so dependent layer vector types
reduce definitionally. -/
@[expose]
def width : {L nIn nOut : ℕ} → AbstractDNN L nIn nOut → Fin (L + 1) → ℕ
  | 0, n, _, .nil, _ => n
  | _ + 1, n₀, _, .cons _ rest, i => Fin.cases n₀ (fun j ↦ rest.width j) i

/-- The zeroth width of an abstract DNN is its input dimension `nIn`. -/
@[simp]
theorem width_zero {L nIn nOut : ℕ} (g : AbstractDNN L nIn nOut) : g.width 0 = nIn := by
  cases g <;> rfl

/-- The final width of an abstract DNN is its output dimension `nOut`. -/
@[simp]
theorem width_last {L nIn nOut : ℕ} (g : AbstractDNN L nIn nOut) :
    g.width (Fin.last L) = nOut := by
  induction g with
  | nil => rfl
  | cons _ rest ih =>
    rw [width, ← Fin.succ_last, Fin.cases_succ]
    exact ih

/-- Set-valued forward propagation of an input set `S` through an abstract DNN (`eq:rednn`). -/
def evalSet : {L nIn nOut : ℕ} → AbstractDNN L nIn nOut → Set (Fin nIn → ℝ) → Set (Fin nOut → ℝ)
  | 0, _, _, .nil, S => S
  | _ + 1, _, _, .cons l rest, S => rest.evalSet (l.evalSet S)

/-- Set-valued evaluation of a zero-layer abstract DNN is the identity. -/
@[simp]
theorem evalSet_nil {n : ℕ} (S : Set (Fin n → ℝ)) : (AbstractDNN.nil (n := n)).evalSet S = S := by
  rfl

/-- Set-valued evaluation of a `cons` abstract DNN composes the first layer with the tail. -/
@[simp]
theorem evalSet_cons {L n₀ n₁ n₂ : ℕ} (l : AbstractLayer n₀ n₁) (rest : AbstractDNN L n₁ n₂)
    (S : Set (Fin n₀ → ℝ)) :
    (AbstractDNN.cons l rest).evalSet S = rest.evalSet (l.evalSet S) := by rfl

/-- Hidden-layer reachable set `ℋ̂_k(S)` for `0 ≤ k ≤ L` (`eq:rednn`). -/
def evalHiddenSet : {L nIn nOut : ℕ} → (g : AbstractDNN L nIn nOut) → Set (Fin nIn → ℝ) →
    (k : Fin (L + 1)) → Set (Fin (g.width k) → ℝ)
  | 0, _, _, .nil, S, _ => S
  | _ + 1, _, _, .cons l rest, S, k =>
      Fin.cases (motive := fun j ↦ Set (Fin ((AbstractDNN.cons l rest).width j) → ℝ))
        S (fun j ↦ rest.evalHiddenSet (l.evalSet S) j) k

/-- Hidden-layer reachable set on `AbstractDNN.nil`. -/
@[simp]
theorem evalHiddenSet_nil {n : ℕ} (S : Set (Fin n → ℝ)) (k : Fin 1) :
    (AbstractDNN.nil (n := n)).evalHiddenSet S k = S := by rfl

/-- Hidden-layer reachable set on `AbstractDNN.cons` at index `0`. -/
@[simp]
theorem evalHiddenSet_cons_zero {L n₀ n₁ n₂ : ℕ} (l : AbstractLayer n₀ n₁)
    (rest : AbstractDNN L n₁ n₂) (S : Set (Fin n₀ → ℝ)) :
    (AbstractDNN.cons l rest).evalHiddenSet S 0 = S := by rfl

/-- Hidden-layer reachable set on `AbstractDNN.cons` at index `j.succ`. -/
@[simp]
theorem evalHiddenSet_cons_succ {L n₀ n₁ n₂ : ℕ} (l : AbstractLayer n₀ n₁)
    (rest : AbstractDNN L n₁ n₂) (S : Set (Fin n₀ → ℝ)) (j : Fin (L + 1)) :
    (AbstractDNN.cons l rest).evalHiddenSet S j.succ = rest.evalHiddenSet (l.evalSet S) j := by
  rfl

/-- Hidden-layer reachable set at the first hidden layer `(⟨0, h⟩ : Fin (L + 1)).castSucc.succ`. -/
theorem evalHiddenSet_cons_firstHidden {L n₀ n₁ n₂ n₃ : ℕ} (l₁ : AbstractLayer n₀ n₁)
    (l₂ : AbstractLayer n₁ n₂) (rest : AbstractDNN L n₂ n₃) (S : Set (Fin n₀ → ℝ))
    (h : 0 < L + 1) :
    (AbstractDNN.cons l₁ (.cons l₂ rest)).evalHiddenSet S (⟨0, h⟩ : Fin (L + 1)).castSucc.succ =
      l₁.evalSet S := by rfl

/-- Hidden-layer reachable set at a shifted hidden layer
`(⟨k + 1, hk⟩ : Fin (L + 2)).castSucc.succ`. -/
theorem evalHiddenSet_cons_shiftHidden {L n₀ n₁ n₂ n₃ : ℕ} (l₁ : AbstractLayer n₀ n₁)
    (l₂ : AbstractLayer n₁ n₂) (rest : AbstractDNN (L + 1) n₂ n₃) (S : Set (Fin n₀ → ℝ))
    (k : ℕ) (hk : k + 1 < L + 2) :
    (AbstractDNN.cons l₁ (.cons l₂ rest)).evalHiddenSet S
        (⟨k + 1, hk⟩ : Fin (L + 2)).castSucc.succ =
      (AbstractDNN.cons l₂ rest).evalHiddenSet (l₁.evalSet S)
        (⟨k, by omega⟩ : Fin (L + 1)).castSucc.succ := by rfl

/-- Pointwise evaluation `f̂(x) = ℋ̂_L({x})` of an abstract DNN on an input vector `x`
(`eq:rednn`). -/
def eval {L nIn nOut : ℕ} (g : AbstractDNN L nIn nOut) (x : Fin nIn → ℝ) : Set (Fin nOut → ℝ) :=
  g.evalSet {x}

/-- Pointwise evaluation unfolds to set evaluation on `{x}`. -/
theorem eval_eq_evalSet {L nIn nOut : ℕ} (g : AbstractDNN L nIn nOut) (x : Fin nIn → ℝ) :
    g.eval x = g.evalSet {x} := by rfl

/-- Pointwise evaluation on `AbstractDNN.nil`. -/
@[simp]
theorem eval_nil {n : ℕ} (x : Fin n → ℝ) : (AbstractDNN.nil (n := n)).eval x = {x} := by rfl

/-- Pointwise evaluation on `AbstractDNN.cons`. -/
@[simp]
theorem eval_cons {L n₀ n₁ n₂ : ℕ} (l : AbstractLayer n₀ n₁) (rest : AbstractDNN L n₁ n₂)
    (x : Fin n₀ → ℝ) :
    (AbstractDNN.cons l rest).eval x = rest.evalSet (l.evalSet {x}) := by rfl

/-- Pointwise hidden-layer set `ℋ̂_k(x) = ℋ̂_k({x})` (`eq:rednn`). -/
def evalHidden {L nIn nOut : ℕ} (g : AbstractDNN L nIn nOut) (x : Fin nIn → ℝ)
    (k : Fin (L + 1)) : Set (Fin (g.width k) → ℝ) :=
  g.evalHiddenSet {x} k

/-- `AbstractDNN.evalSet` is monotone with respect to input set inclusion. -/
theorem evalSet_mono {L nIn nOut : ℕ} (g : AbstractDNN L nIn nOut) {S₁ S₂ : Set (Fin nIn → ℝ)}
    (hS : S₁ ⊆ S₂) :
    g.evalSet S₁ ⊆ g.evalSet S₂ := by
  induction g with
  | nil => exact hS
  | cons l rest ih => exact ih (l.evalSet_mono hS)

/-- `AbstractDNN.evalHiddenSet` is monotone with respect to input set inclusion. -/
theorem evalHiddenSet_mono {L nIn nOut : ℕ} (g : AbstractDNN L nIn nOut)
    {S₁ S₂ : Set (Fin nIn → ℝ)} (hS : S₁ ⊆ S₂) (k : Fin (L + 1)) :
    g.evalHiddenSet S₁ k ⊆ g.evalHiddenSet S₂ k := by
  induction g with
  | nil => exact hS
  | cons l rest ih =>
    refine Fin.cases ?_ ?_ k
    · exact hS
    · intro j
      exact ih (l.evalSet_mono hS) j

/-- `AbstractDNN.evalSet` distributes over indexed unions. -/
theorem evalSet_biUnion {ι : Type*} {L nIn nOut : ℕ} (g : AbstractDNN L nIn nOut) (I : Set ι)
    (F : ι → Set (Fin nIn → ℝ)) :
    g.evalSet (⋃ i ∈ I, F i) = ⋃ i ∈ I, g.evalSet (F i) := by
  induction g with
  | nil => rfl
  | cons l rest ih =>
    simp only [evalSet_cons]
    rw [l.evalSet_biUnion, ih]

/-- Propagating a set `S` through `g` equals the union of `g.eval x` over `x ∈ S`. -/
theorem evalSet_eq_biUnion {L nIn nOut : ℕ} (g : AbstractDNN L nIn nOut) (S : Set (Fin nIn → ℝ)) :
    g.evalSet S = ⋃ x ∈ S, g.eval x := by
  have hS : S = ⋃ x ∈ S, ({x} : Set (Fin nIn → ℝ)) := by
    ext z
    simp
  conv_lhs => rw [hS]
  exact g.evalSet_biUnion S (fun x ↦ {x})

/-- Hidden-layer propagation of a set `S` equals the union of `g.evalHidden x k` over `x ∈ S`. -/
theorem evalHiddenSet_eq_biUnion {L nIn nOut : ℕ} (g : AbstractDNN L nIn nOut)
    (S : Set (Fin nIn → ℝ)) (k : Fin (L + 1)) :
    g.evalHiddenSet S k = ⋃ x ∈ S, g.evalHidden x k := by
  induction g with
  | nil =>
    ext z
    rw [evalHiddenSet_nil, Set.mem_iUnion₂]
    exact ⟨fun hz ↦ ⟨z, hz, rfl⟩, fun ⟨_, hx, hz⟩ ↦ by simpa [evalHidden] using hz.symm ▸ hx⟩
  | cons l rest ih =>
    refine Fin.cases ?_ ?_ k
    · ext z
      rw [evalHiddenSet_cons_zero, Set.mem_iUnion₂]
      exact ⟨fun hz ↦ ⟨z, hz, rfl⟩, fun ⟨_, hx, hz⟩ ↦ by simpa [evalHidden] using hz.symm ▸ hx⟩
    · intro j
      simp only [evalHidden, evalHiddenSet_cons_succ]
      have hS : S = ⋃ x ∈ S, ({x} : Set _) := by
        ext z
        simp
      have hl : l.evalSet S = ⋃ x ∈ S, l.evalSet {x} := by
        conv_lhs => rw [hS]
        exact l.evalSet_biUnion S (fun x ↦ {x})
      rw [hl, ih (⋃ x ∈ S, l.evalSet {x}) j]
      ext z
      change z ∈ (⋃ w ∈ ⋃ x ∈ S, l.evalSet {x}, rest.evalHidden w j) ↔
        z ∈ (⋃ x ∈ S, rest.evalHiddenSet (l.evalSet {x}) j)
      rw [Set.mem_iUnion₂, Set.mem_iUnion₂]
      constructor
      · rintro ⟨w, hw, hz⟩
        rcases Set.mem_iUnion₂.mp hw with ⟨x, hx, hwx⟩
        refine ⟨x, hx, ?_⟩
        rw [ih (l.evalSet {x}) j]
        exact Set.mem_iUnion₂.mpr ⟨w, hwx, hz⟩
      · rintro ⟨x, hx, hz⟩
        rw [ih (l.evalSet {x}) j] at hz
        rcases Set.mem_iUnion₂.mp hz with ⟨w, hwx, hzw⟩
        exact ⟨w, Set.mem_iUnion₂.mpr ⟨x, hx, hwx⟩, hzw⟩

/-! ### Abstract verification queries and over-approximation (`eq:unsat-rednn_vericiation`) -/

/-- Satisfiability of an abstract verification query `⟨f̂, P, Q⟩`: there exists `x ∈ P` such that
`f̂(x) ∩ Q` is nonempty. -/
def Sat {L nIn nOut : ℕ} (g : AbstractDNN L nIn nOut) (P : Set (Fin nIn → ℝ))
    (Q : Set (Fin nOut → ℝ)) : Prop :=
  ∃ x ∈ P, (g.eval x ∩ Q).Nonempty

/-- Unsatisfiability `unsat(⟨f̂, P, Q⟩)` (`eq:unsat-rednn_vericiation`):
for every `x ∈ P`, `f̂(x) ∩ Q = ∅`. -/
def Unsat {L nIn nOut : ℕ} (g : AbstractDNN L nIn nOut) (P : Set (Fin nIn → ℝ))
    (Q : Set (Fin nOut → ℝ)) : Prop :=
  ∀ x ∈ P, g.eval x ∩ Q = ∅

/-- Characterization of abstract query satisfiability. -/
theorem sat_iff {L nIn nOut : ℕ} {g : AbstractDNN L nIn nOut} {P : Set (Fin nIn → ℝ)}
    {Q : Set (Fin nOut → ℝ)} :
    g.Sat P Q ↔ ∃ x ∈ P, (g.eval x ∩ Q).Nonempty := Iff.rfl

/-- Characterization of abstract query unsatisfiability. -/
theorem unsat_iff {L nIn nOut : ℕ} {g : AbstractDNN L nIn nOut} {P : Set (Fin nIn → ℝ)}
    {Q : Set (Fin nOut → ℝ)} :
    g.Unsat P Q ↔ ∀ x ∈ P, g.eval x ∩ Q = ∅ := Iff.rfl

/-- Duality between `Unsat` and `Sat` for abstract DNN verification queries. -/
theorem unsat_iff_not_sat {L nIn nOut : ℕ} (g : AbstractDNN L nIn nOut) (P : Set (Fin nIn → ℝ))
    (Q : Set (Fin nOut → ℝ)) :
    g.Unsat P Q ↔ ¬ g.Sat P Q := by
  simp only [Unsat, Sat, Set.not_nonempty_iff_eq_empty, not_exists, not_and]

/-- `g.Unsat P Q` holds iff `g.evalSet P` is disjoint from `Q`. -/
theorem unsat_iff_disjoint_evalSet {L nIn nOut : ℕ} (g : AbstractDNN L nIn nOut)
    (P : Set (Fin nIn → ℝ)) (Q : Set (Fin nOut → ℝ)) :
    g.Unsat P Q ↔ g.evalSet P ∩ Q = ∅ := by
  rw [evalSet_eq_biUnion]
  constructor
  · intro h
    ext y
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨x, hx, hy⟩ hyQ
    have hempty : y ∈ g.eval x ∩ Q := ⟨hy, hyQ⟩
    rw [h x hx] at hempty
    exact hempty
  · intro h x hx
    ext y
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hy hyQ
    have hmem : y ∈ (⋃ x ∈ P, g.eval x) ∩ Q := ⟨Set.mem_iUnion₂.mpr ⟨x, hx, hy⟩, hyQ⟩
    rw [h] at hmem
    exact hmem

/-- A counterexample `x ∈ P` for an abstract network `g` is spurious (§2.3) if it witnesses
abstract satisfiability `(g.eval x ∩ Q).Nonempty` while `f.eval x ∉ Q`. -/
def IsSpuriousCounterexample {L nIn nOut : ℕ} (f : DNN L nIn nOut) (g : AbstractDNN L nIn nOut)
    (P : Set (Fin nIn → ℝ)) (Q : Set (Fin nOut → ℝ)) (x : Fin nIn → ℝ) : Prop :=
  x ∈ P ∧ (g.eval x ∩ Q).Nonempty ∧ f.eval x ∉ Q

/-- Characterization of spurious counterexamples. -/
theorem isSpuriousCounterexample_iff {L nIn nOut : ℕ} {f : DNN L nIn nOut}
    {g : AbstractDNN L nIn nOut} {P : Set (Fin nIn → ℝ)} {Q : Set (Fin nOut → ℝ)}
    {x : Fin nIn → ℝ} :
    IsSpuriousCounterexample f g P Q x ↔
      x ∈ P ∧ (g.eval x ∩ Q).Nonempty ∧ f.eval x ∉ Q := Iff.rfl

/-- The over-approximation requirement (§2.3, §3.1): `unsat(⟨f̂, P, Q⟩) → unsat(⟨f, P, Q⟩)`. -/
def OverApprox {L nIn nOut : ℕ} (f : DNN L nIn nOut) (g : AbstractDNN L nIn nOut)
    (P : Set (Fin nIn → ℝ)) (Q : Set (Fin nOut → ℝ)) : Prop :=
  g.Unsat P Q → f.Unsat P Q

/-- Characterization of the over-approximation requirement. -/
theorem overApprox_iff {L nIn nOut : ℕ} {f : DNN L nIn nOut} {g : AbstractDNN L nIn nOut}
    {P : Set (Fin nIn → ℝ)} {Q : Set (Fin nOut → ℝ)} :
    OverApprox f g P Q ↔ (g.Unsat P Q → f.Unsat P Q) := Iff.rfl

/-- Pointwise output inclusion `∀ x ∈ P, g(x) ⊆ g'(x)` implies `unsat` transfer from `g'` to `g`. -/
theorem unsat_of_subset {L nIn nOut : ℕ} {g g' : AbstractDNN L nIn nOut}
    {P : Set (Fin nIn → ℝ)} {Q : Set (Fin nOut → ℝ)}
    (hsub : ∀ x ∈ P, g.eval x ⊆ g'.eval x) (hunsat : g'.Unsat P Q) :
    g.Unsat P Q := by
  intro x hx
  exact Set.eq_empty_of_subset (Set.inter_subset_inter_left Q (hsub x hx)) (hunsat x hx)

/-- Pointwise containment `∀ x ∈ P, f(x) ∈ g(x)` implies the over-approximation requirement
`unsat(⟨g, P, Q⟩) → unsat(⟨f, P, Q⟩)`. -/
theorem overApprox_of_mem {L nIn nOut : ℕ} {f : DNN L nIn nOut} {g : AbstractDNN L nIn nOut}
    {P : Set (Fin nIn → ℝ)} {Q : Set (Fin nOut → ℝ)}
    (hmem : ∀ x ∈ P, f.eval x ∈ g.eval x) :
    OverApprox f g P Q := by
  intro hunsat x hx hfxQ
  have h : f.eval x ∈ g.eval x ∩ Q := ⟨hmem x hx, hfxQ⟩
  rw [hunsat x hx] at h
  exact h

end AbstractDNN

/-- Modular proof rule `abs-proof` (`fig:absproofrule`, §3.1): combining a proof of
over-approximation with a proof of abstract unsatisfiability yields concrete unsatisfiability. -/
theorem abs_proof_sound {L nIn nOut : ℕ} {f : DNN L nIn nOut} {g : AbstractDNN L nIn nOut}
    {P : Set (Fin nIn → ℝ)} {Q : Set (Fin nOut → ℝ)}
    (hOver : AbstractDNN.OverApprox f g P Q) (hAbs : g.Unsat P Q) :
    f.Unsat P Q :=
  hOver hAbs

/-! ### Trivial abstraction `f̂₀` (`eq:corabasecase`) -/

/-- The trivial abstraction `f̂₀` of a concrete DNN `f`, setting every bias error set to `{0}`
(`eq:corabasecase`). Exposed so `f.toAbstract.width` reduces definitionally to `f.width`. -/
@[expose]
def DNN.toAbstract : {L nIn nOut : ℕ} → DNN L nIn nOut → AbstractDNN L nIn nOut
  | 0, _, _, .nil => .nil
  | _ + 1, _, _, .cons l rest => .cons l.toAbstract rest.toAbstract

/-- Trivial abstraction of the empty network. -/
@[simp]
theorem DNN.toAbstract_nil {n : ℕ} :
    (DNN.nil (n := n)).toAbstract = .nil := by rfl

/-- Trivial abstraction of a nonempty network. -/
@[simp]
theorem DNN.toAbstract_cons {L n₀ n₁ n₂ : ℕ} (l : Layer n₀ n₁) (rest : DNN L n₁ n₂) :
    (DNN.cons l rest).toAbstract = .cons l.toAbstract rest.toAbstract := by rfl

/-- Layer widths of `f.toAbstract` equal those of `f`. -/
@[simp]
theorem DNN.toAbstract_width {L nIn nOut : ℕ} (f : DNN L nIn nOut) (k : Fin (L + 1)) :
    f.toAbstract.width k = f.width k := by
  induction f with
  | nil => rfl
  | cons _ rest ih =>
    refine Fin.cases rfl ?_ k
    intro j
    exact ih j

/-- The trivial abstraction preserves exact set propagation. -/
theorem DNN.toAbstract_evalSet {L nIn nOut : ℕ} (f : DNN L nIn nOut) (S : Set (Fin nIn → ℝ)) :
    f.toAbstract.evalSet S = f.eval '' S := by
  induction f with
  | nil => simp
  | cons l rest ih =>
    simp only [toAbstract_cons, AbstractDNN.evalSet_cons, eval_cons]
    rw [l.toAbstract_evalSet, ih, ← Set.image_comp]
    rfl

/-- Base case (`eq:corabasecase`): for every input `x`, `f̂₀(x) = {f(x)}`. -/
@[simp]
theorem DNN.toAbstract_eval {L nIn nOut : ℕ} (f : DNN L nIn nOut) (x : Fin nIn → ℝ) :
    f.toAbstract.eval x = {f.eval x} := by
  rw [AbstractDNN.eval, f.toAbstract_evalSet, Set.image_singleton]

/-- Base case membership (`eq:corabasecase`, `triv-abs`): for every `x`, `f(x) ∈ f̂₀(x)`. -/
theorem DNN.eval_mem_toAbstract {L nIn nOut : ℕ} (f : DNN L nIn nOut) (x : Fin nIn → ℝ) :
    f.eval x ∈ f.toAbstract.eval x := by
  rw [f.toAbstract_eval]
  exact Set.mem_singleton _

/-- Concrete unsatisfiability is equivalent to abstract unsatisfiability on the trivial
abstraction `f̂₀`. -/
theorem DNN.unsat_iff_toAbstract_unsat {L nIn nOut : ℕ} (f : DNN L nIn nOut)
    (P : Set (Fin nIn → ℝ)) (Q : Set (Fin nOut → ℝ)) :
    f.Unsat P Q ↔ f.toAbstract.Unsat P Q := by
  simp only [DNN.Unsat, AbstractDNN.Unsat, DNN.toAbstract_eval, Set.singleton_inter_eq_empty]

/-! ### Hyperrectangle-bias abstract networks (`BoxAbstractDNN`) -/

/-- An abstract neural network layer whose bias error set is a nonempty hyperrectangle
`errBox : Box nOut` (CORA / Marabou interval-bias form). -/
@[ext]
structure BoxAbstractLayer (nIn nOut : ℕ) where
  /-- Abstract weight matrix `Ŵ ∈ ℝ^{nOut × nIn}`. -/
  weight : Matrix (Fin nOut) (Fin nIn) ℝ
  /-- Abstract scalar bias `b̂ ∈ ℝ^{nOut}`. -/
  bias : Fin nOut → ℝ
  /-- Nonempty bias-error hyperrectangle `Î`. -/
  errBox : Box nOut
  /-- Coordinatewise scalar activation function `φ : ℝ → ℝ`. -/
  act : ℝ → ℝ

namespace BoxAbstractLayer

/-- View a hyperrectangle-bias abstract layer as a general set-valued `AbstractLayer`. -/
def toAbstractLayer {nIn nOut : ℕ} (l : BoxAbstractLayer nIn nOut) : AbstractLayer nIn nOut where
  weight := l.weight
  bias := l.bias
  errBound := (l.errBox : Set (Fin nOut → ℝ))
  act := l.act

/-- Weight matrix of `BoxAbstractLayer.toAbstractLayer`. -/
@[simp]
theorem toAbstractLayer_weight {nIn nOut : ℕ} (l : BoxAbstractLayer nIn nOut) :
    l.toAbstractLayer.weight = l.weight := by rfl

/-- Bias vector of `BoxAbstractLayer.toAbstractLayer`. -/
@[simp]
theorem toAbstractLayer_bias {nIn nOut : ℕ} (l : BoxAbstractLayer nIn nOut) :
    l.toAbstractLayer.bias = l.bias := by rfl

/-- Error bound set of `BoxAbstractLayer.toAbstractLayer`. -/
@[simp]
theorem toAbstractLayer_errBound {nIn nOut : ℕ} (l : BoxAbstractLayer nIn nOut) :
    l.toAbstractLayer.errBound = (l.errBox : Set (Fin nOut → ℝ)) := by rfl

/-- Activation of `BoxAbstractLayer.toAbstractLayer`. -/
@[simp]
theorem toAbstractLayer_act {nIn nOut : ℕ} (l : BoxAbstractLayer nIn nOut) :
    l.toAbstractLayer.act = l.act := by rfl

/-- Effective total bias hyperrectangle `b̂ ⊕ Î = [b̂ + l, b̂ + u]`. -/
def totalBiasBox {nIn nOut : ℕ} (l : BoxAbstractLayer nIn nOut) : Box nOut :=
  (Box.singleton l.bias).add l.errBox

/-- Lower bound of `BoxAbstractLayer.totalBiasBox`. -/
@[simp]
theorem totalBiasBox_lower {nIn nOut : ℕ} (l : BoxAbstractLayer nIn nOut) :
    l.totalBiasBox.lower = l.bias + l.errBox.lower := by
  rw [totalBiasBox, Box.add_lower, Box.singleton_lower]

/-- Upper bound of `BoxAbstractLayer.totalBiasBox`. -/
@[simp]
theorem totalBiasBox_upper {nIn nOut : ℕ} (l : BoxAbstractLayer nIn nOut) :
    l.totalBiasBox.upper = l.bias + l.errBox.upper := by
  rw [totalBiasBox, Box.add_upper, Box.singleton_upper]

/-- The carrier of `totalBiasBox` equals `{l.bias} + (l.errBox : Set _)`. -/
theorem coe_totalBiasBox {nIn nOut : ℕ} (l : BoxAbstractLayer nIn nOut) :
    (l.totalBiasBox : Set (Fin nOut → ℝ)) = {l.bias} + (l.errBox : Set (Fin nOut → ℝ)) := by
  rw [totalBiasBox, Box.coe_add, Box.coe_singleton]

/-- One-step interval bound propagation through a monotone hyperrectangle-bias abstract layer. -/
def ibpStep {nIn nOut : ℕ} (l : BoxAbstractLayer nIn nOut) (hl : Monotone l.act) (B : Box nIn) :
    Box nOut :=
  ((B.ibpAffine l.weight l.bias).add l.errBox).mapMonotone l.act hl

/-- Lower bound of `BoxAbstractLayer.ibpStep`. -/
@[simp]
theorem ibpStep_lower {nIn nOut : ℕ} (l : BoxAbstractLayer nIn nOut) (hl : Monotone l.act)
    (B : Box nIn) :
    (l.ibpStep hl B).lower =
      applyAct l.act ((B.ibpAffine l.weight l.bias).lower + l.errBox.lower) := by
  rw [ibpStep, Box.mapMonotone_lower, Box.add_lower]

/-- Upper bound of `BoxAbstractLayer.ibpStep`. -/
@[simp]
theorem ibpStep_upper {nIn nOut : ℕ} (l : BoxAbstractLayer nIn nOut) (hl : Monotone l.act)
    (B : Box nIn) :
    (l.ibpStep hl B).upper =
      applyAct l.act ((B.ibpAffine l.weight l.bias).upper + l.errBox.upper) := by
  rw [ibpStep, Box.mapMonotone_upper, Box.add_upper]

/-- Soundness of one-step abstract IBP: `l.toAbstractLayer.evalSet B ⊆ l.ibpStep hl B`. -/
theorem evalSet_subset_ibpStep {nIn nOut : ℕ} (l : BoxAbstractLayer nIn nOut)
    (hl : Monotone l.act) (B : Box nIn) :
    l.toAbstractLayer.evalSet (B : Set (Fin nIn → ℝ)) ⊆
      (l.ibpStep hl B : Set (Fin nOut → ℝ)) := by
  intro y hy
  rcases (l.toAbstractLayer.mem_evalSet_iff (B : Set _) y).mp hy with ⟨h, hh, e, he, rfl⟩
  have haff : l.weight *ᵥ h + l.bias ∈ B.ibpAffine l.weight l.bias :=
    Box.affine_mem_ibpAffine l.weight l.bias hh
  have hsum : l.weight *ᵥ h + l.bias + e ∈ (B.ibpAffine l.weight l.bias).add l.errBox := by
    change l.weight *ᵥ h + l.bias + e ∈ ((B.ibpAffine l.weight l.bias).add l.errBox : Set _)
    rw [Box.coe_add]
    exact Set.add_mem_add haff he
  exact Box.applyAct_mem_mapMonotone hl hsum

end BoxAbstractLayer

/-- Embed a concrete layer as a trivial `BoxAbstractLayer` with `errBox = Box.zero`. -/
def Layer.toBoxAbstract {nIn nOut : ℕ} (l : Layer nIn nOut) : BoxAbstractLayer nIn nOut where
  weight := l.weight
  bias := l.bias
  errBox := Box.zero nOut
  act := l.act

/-- Weight matrix of `Layer.toBoxAbstract`. -/
@[simp]
theorem Layer.toBoxAbstract_weight {nIn nOut : ℕ} (l : Layer nIn nOut) :
    l.toBoxAbstract.weight = l.weight := by rfl

/-- Bias vector of `Layer.toBoxAbstract`. -/
@[simp]
theorem Layer.toBoxAbstract_bias {nIn nOut : ℕ} (l : Layer nIn nOut) :
    l.toBoxAbstract.bias = l.bias := by rfl

/-- Error box of `Layer.toBoxAbstract` is `Box.zero`. -/
@[simp]
theorem Layer.toBoxAbstract_errBox {nIn nOut : ℕ} (l : Layer nIn nOut) :
    l.toBoxAbstract.errBox = Box.zero nOut := by rfl

/-- Activation of `Layer.toBoxAbstract`. -/
@[simp]
theorem Layer.toBoxAbstract_act {nIn nOut : ℕ} (l : Layer nIn nOut) :
    l.toBoxAbstract.act = l.act := by rfl

/-- `Layer.toBoxAbstract` is compatible with `Layer.toAbstract`. -/
@[simp]
theorem Layer.toBoxAbstract_toAbstractLayer {nIn nOut : ℕ} (l : Layer nIn nOut) :
    l.toBoxAbstract.toAbstractLayer = l.toAbstract := by
  ext <;> simp [toBoxAbstract, BoxAbstractLayer.toAbstractLayer, toAbstract]

/-- An abstract DNN whose bias error sets are nonempty hyperrectangles at every layer. -/
inductive BoxAbstractDNN : ℕ → ℕ → ℕ → Type
  | nil {n : ℕ} : BoxAbstractDNN 0 n n
  | cons {L n₀ n₁ n₂ : ℕ} (layer : BoxAbstractLayer n₀ n₁) (rest : BoxAbstractDNN L n₁ n₂) :
      BoxAbstractDNN (L + 1) n₀ n₂

namespace BoxAbstractDNN

/-- Width of layer `k` (`0 ≤ k ≤ L`) of a `BoxAbstractDNN`. Exposed for dependent typing. -/
@[expose]
def width : {L nIn nOut : ℕ} → BoxAbstractDNN L nIn nOut → Fin (L + 1) → ℕ
  | 0, n, _, .nil, _ => n
  | _ + 1, n₀, _, .cons _ rest, i => Fin.cases n₀ (fun j ↦ rest.width j) i

/-- Underlying set-valued `AbstractDNN` of a `BoxAbstractDNN`. Exposed so `g.toAbstractDNN.width`
reduces definitionally alongside `g.width`. -/
@[expose]
def toAbstractDNN : {L nIn nOut : ℕ} → BoxAbstractDNN L nIn nOut → AbstractDNN L nIn nOut
  | 0, _, _, .nil => .nil
  | _ + 1, _, _, .cons l rest => .cons l.toAbstractLayer rest.toAbstractDNN

/-- Underlying `AbstractDNN` of the empty `BoxAbstractDNN`. -/
@[simp]
theorem toAbstractDNN_nil {n : ℕ} :
    (BoxAbstractDNN.nil (n := n)).toAbstractDNN = .nil := by rfl

/-- Underlying `AbstractDNN` of a nonempty `BoxAbstractDNN`. -/
@[simp]
theorem toAbstractDNN_cons {L n₀ n₁ n₂ : ℕ} (l : BoxAbstractLayer n₀ n₁)
    (rest : BoxAbstractDNN L n₁ n₂) :
    (BoxAbstractDNN.cons l rest).toAbstractDNN =
      .cons l.toAbstractLayer rest.toAbstractDNN := by rfl

/-- Layer widths of `g.toAbstractDNN` agree with `g.width`. -/
@[simp]
theorem toAbstractDNN_width {L nIn nOut : ℕ} (g : BoxAbstractDNN L nIn nOut) (k : Fin (L + 1)) :
    g.toAbstractDNN.width k = g.width k := by
  induction g with
  | nil => rfl
  | cons _ rest ih =>
    refine Fin.cases rfl ?_ k
    intro j
    exact ih j

/-- Predicate stating that every layer of a `BoxAbstractDNN` has a monotone activation. -/
@[expose]
def AllMonotone : {L nIn nOut : ℕ} → BoxAbstractDNN L nIn nOut → Prop
  | 0, _, _, .nil => True
  | _ + 1, _, _, .cons l rest => Monotone l.act ∧ rest.AllMonotone

/-- Abstract IBP computing a hyperrectangle bound at every hidden layer `k`. -/
def ibpHiddenBox : {L nIn nOut : ℕ} → (g : BoxAbstractDNN L nIn nOut) → g.AllMonotone → Box nIn →
    (k : Fin (L + 1)) → Box (g.width k)
  | 0, _, _, .nil, _, P, _ => P
  | _ + 1, _, _, .cons l rest, hact, P, k =>
      Fin.cases (motive := fun j ↦ Box ((BoxAbstractDNN.cons l rest).width j))
        P (fun j ↦ rest.ibpHiddenBox hact.2 (l.ibpStep hact.1 P) j) k

/-- Abstract IBP hidden box on `BoxAbstractDNN.nil`. -/
@[simp]
theorem ibpHiddenBox_nil {n : ℕ} (hact : (BoxAbstractDNN.nil (n := n)).AllMonotone) (P : Box n)
    (k : Fin 1) :
    (BoxAbstractDNN.nil (n := n)).ibpHiddenBox hact P k = P := by rfl

/-- Abstract IBP hidden box on `BoxAbstractDNN.cons` at index `0`. -/
@[simp]
theorem ibpHiddenBox_cons_zero {L n₀ n₁ n₂ : ℕ} (l : BoxAbstractLayer n₀ n₁)
    (rest : BoxAbstractDNN L n₁ n₂) (hact : (BoxAbstractDNN.cons l rest).AllMonotone)
    (P : Box n₀) :
    (BoxAbstractDNN.cons l rest).ibpHiddenBox hact P 0 = P := by rfl

/-- Abstract IBP hidden box on `BoxAbstractDNN.cons` at index `j.succ`. -/
@[simp]
theorem ibpHiddenBox_cons_succ {L n₀ n₁ n₂ : ℕ} (l : BoxAbstractLayer n₀ n₁)
    (rest : BoxAbstractDNN L n₁ n₂) (hact : (BoxAbstractDNN.cons l rest).AllMonotone)
    (P : Box n₀) (j : Fin (L + 1)) :
    (BoxAbstractDNN.cons l rest).ibpHiddenBox hact P j.succ =
      rest.ibpHiddenBox hact.2 (l.ibpStep hact.1 P) j := by rfl

/-- Soundness of abstract IBP: for every layer `k`, `ℋ̂_k(P) ⊆ g.ibpHiddenBox hact P k` (up to the
width identity `toAbstractDNN_width`). -/
theorem evalHiddenSet_subset_ibpHiddenBox {L nIn nOut : ℕ} (g : BoxAbstractDNN L nIn nOut)
    (hact : g.AllMonotone) (P : Box nIn) (k : Fin (L + 1)) :
    ∀ v ∈ g.toAbstractDNN.evalHiddenSet (P : Set (Fin nIn → ℝ)) k,
      (fun j ↦ v (Fin.cast (g.toAbstractDNN_width k).symm j)) ∈ g.ibpHiddenBox hact P k := by
  induction g with
  | nil =>
    intro v hv
    exact hv
  | cons l rest ih =>
    refine Fin.cases ?_ ?_ k
    · intro v hv
      exact hv
    · intro j v hv
      rw [ibpHiddenBox_cons_succ]
      have hv0 : v ∈ rest.toAbstractDNN.evalHiddenSet (l.toAbstractLayer.evalSet (P : Set _)) j :=
        hv
      have hsub : l.toAbstractLayer.evalSet (P : Set _) ⊆ (l.ibpStep hact.1 P : Set _) :=
        l.evalSet_subset_ibpStep hact.1 P
      have hv' : v ∈ rest.toAbstractDNN.evalHiddenSet (l.ibpStep hact.1 P : Set _) j :=
        rest.toAbstractDNN.evalHiddenSet_mono hsub j hv0
      exact ih hact.2 (l.ibpStep hact.1 P) j v hv'

end BoxAbstractDNN

/-- Trivial `BoxAbstractDNN` of a concrete DNN `f`, setting every `errBox = Box.zero`. Exposed so
`f.toBoxAbstract.width` reduces definitionally alongside `f.width`. -/
@[expose]
def DNN.toBoxAbstract : {L nIn nOut : ℕ} → DNN L nIn nOut → BoxAbstractDNN L nIn nOut
  | 0, _, _, .nil => .nil
  | _ + 1, _, _, .cons l rest => .cons l.toBoxAbstract rest.toBoxAbstract

/-- `DNN.toBoxAbstract` agrees with `DNN.toAbstract`. -/
@[simp]
theorem DNN.toBoxAbstract_toAbstractDNN {L nIn nOut : ℕ} (f : DNN L nIn nOut) :
    f.toBoxAbstract.toAbstractDNN = f.toAbstract := by
  induction f with
  | nil => rfl
  | cons l rest ih =>
    simp [toBoxAbstract, ih]

/-- Monotonicity of activations transfers from `f` to `f.toBoxAbstract`. -/
theorem DNN.allMonotone_toBoxAbstract {L nIn nOut : ℕ} {f : DNN L nIn nOut}
    (hact : f.AllMonotone) :
    f.toBoxAbstract.AllMonotone := by
  induction f with
  | nil => trivial
  | cons l rest ih => exact ⟨hact.1, ih hact.2⟩

end Papers.arxiv_2506_09455
