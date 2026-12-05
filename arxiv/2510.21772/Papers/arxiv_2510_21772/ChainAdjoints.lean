module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinwoo Baek, "Chebyshev Moment
   Regularization (CMR): Condition-Number Control with Moment Shaping", arXiv:2510.21772 (v1),
   https://arxiv.org/abs/2510.21772. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Chain Adjoints and Reverse-Mode Backpropagation for `NeuralNetwork.ANNChain`

Layerwise feedforward realization (`realizeLayerwise`), forward pre- and post-activation traces
(`preActAt`, `postActAt`), tail network evaluation and loss functionals (`tailRealizeFrom`,
`tailLossFrom`), half squared-error loss (`sqErrorLoss`), Euclidean dot functional (`dotCLM`),
reverse-mode adjoints (`adjointAt`), and `hasFDerivAt_tailLossFrom` on canonical
`NeuralNetwork.ANNChain` networks (`standard Lean axioms`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_21772

open NeuralNetwork

/-! ### 1. Hadamard Product -/

/-- Coordinatewise Hadamard (Schur) product `(u ∘ v) j = u j * v j` on `ι → ℝ`. -/
def hadamard {ι : Type*} (u v : ι → ℝ) : ι → ℝ := fun j ↦ u j * v j

/-- Definitional unfolding of `hadamard`. -/
theorem hadamard_def {ι : Type*} (u v : ι → ℝ) : hadamard u v = fun j ↦ u j * v j := by rfl

@[simp]
theorem hadamard_apply {ι : Type*} (u v : ι → ℝ) (j : ι) : hadamard u v j = u j * v j := by rfl

/-! ### 2. Layerwise Realizations and Forward Activation Trace -/

/-- Layerwise realization of an `ANNChain` with per-layer activation schedule `σ : ℕ → ℝ → ℝ`,
applying `σ l` after layer `l` (for `0 ≤ l < c.length`). -/
def realizeLayerwise : {m n : ℕ} → ANNChain m n → (ℕ → ℝ → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)
  | _, _, ANNChain.single L, σ, x => multidimAct (σ 0) (L.eval x)
  | _, _, ANNChain.cons head tail, σ, x =>
      realizeLayerwise tail (fun k ↦ σ (k + 1)) (multidimAct (σ 0) (head.eval x))

@[simp]
theorem realizeLayerwise_single {m n : ℕ} (L : AffineLayer m n) (σ : ℕ → ℝ → ℝ)
    (x : Fin m → ℝ) :
    realizeLayerwise (ANNChain.single L) σ x = multidimAct (σ 0) (L.eval x) := by rfl

@[simp]
theorem realizeLayerwise_cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
    (σ : ℕ → ℝ → ℝ) (x : Fin m → ℝ) :
    realizeLayerwise (ANNChain.cons head tail) σ x =
      realizeLayerwise tail (fun j ↦ σ (j + 1)) (multidimAct (σ 0) (head.eval x)) := by rfl

private theorem realizeLayerwise_eq_realize {m n : ℕ} (c : ANNChain m n) (σ : ℕ → ℝ → ℝ)
    (a : ℝ → ℝ) (hhidden : ∀ k < c.length - 1, σ k = a)
    (hlast : σ (c.length - 1) = id) (x : Fin m → ℝ) :
    realizeLayerwise c σ x = c.realize a x := by
  induction c generalizing σ with
  | single L =>
    simp only [ANNChain.length_single, Nat.sub_self] at hlast
    rw [realizeLayerwise_single, hlast, multidimAct_id, ANNChain.realize_single]
  | cons head tail ih =>
    have hpos : 0 < tail.length := tail.one_le_length
    have h0 : σ 0 = a := hhidden 0 (by simpa [ANNChain.length_cons] using hpos)
    have htail_hid : ∀ k < tail.length - 1, σ (k + 1) = a := fun k hk ↦
      hhidden (k + 1) (by rw [ANNChain.length_cons]; omega)
    have htail_last : σ ((tail.length - 1) + 1) = id := by
      have hidx : (tail.length - 1) + 1 = (ANNChain.cons head tail).length - 1 := by
        rw [ANNChain.length_cons]; omega
      rwa [hidx]
    rw [realizeLayerwise_cons, h0, ANNChain.realize_cons]
    exact ih (fun k ↦ σ (k + 1)) htail_hid htail_last _

/-- Canonical layerwise activation schedule using `a` on hidden layers and `id` on the final
output layer of `c`. -/
def hiddenAct {m n : ℕ} (c : ANNChain m n) (a : ℝ → ℝ) (k : ℕ) : ℝ → ℝ :=
  if k < c.length - 1 then a else id

/-- Definitional unfolding of `hiddenAct`. -/
theorem hiddenAct_def {m n : ℕ} (c : ANNChain m n) (a : ℝ → ℝ) (k : ℕ) :
    hiddenAct c a k = if k < c.length - 1 then a else id := by rfl

@[simp]
theorem hiddenAct_of_lt {m n : ℕ} (c : ANNChain m n) (a : ℝ → ℝ) {k : ℕ}
    (hk : k < c.length - 1) : hiddenAct c a k = a := by simp [hiddenAct_def, hk]

@[simp]
theorem hiddenAct_last {m n : ℕ} (c : ANNChain m n) (a : ℝ → ℝ) :
    hiddenAct c a (c.length - 1) = id := by simp [hiddenAct_def]

@[simp]
theorem realizeLayerwise_hiddenAct {m n : ℕ} (c : ANNChain m n) (a : ℝ → ℝ) (x : Fin m → ℝ) :
    realizeLayerwise c (hiddenAct c a) x = c.realize a x :=
  realizeLayerwise_eq_realize c (hiddenAct c a) a
    (fun _ hk ↦ hiddenAct_of_lt c a hk) (hiddenAct_last c a) x

/-- Forward post-activation vector `a^l ∈ Fin (c.dimAt l) → ℝ` at layer index `l`, with
`a^0 = x` and `a^{l+1} = multidimAct (σ l) ((c.layerAt l).eval a^l)`. -/
def postActAt : {m n : ℕ} → (c : ANNChain m n) → (σ : ℕ → ℝ → ℝ) → (Fin m → ℝ) →
    (l : ℕ) → Fin (c.dimAt l) → ℝ
  | _, _, _, _, x, 0 => x
  | _, _, c, σ, x, l + 1 => multidimAct (σ l) ((c.layerAt l).eval (postActAt c σ x l))

/-- Forward pre-activation vector `z^{l+1} = (c.layerAt l).eval a^l ∈ Fin (c.dimAt (l + 1)) → ℝ`
entering layer `l`'s activation `σ l`. -/
def preActAt {m n : ℕ} (c : ANNChain m n) (σ : ℕ → ℝ → ℝ) (x : Fin m → ℝ) (l : ℕ) :
    Fin (c.dimAt (l + 1)) → ℝ :=
  (c.layerAt l).eval (postActAt c σ x l)

/-- Definitional unfolding of `preActAt`. -/
theorem preActAt_def {m n : ℕ} (c : ANNChain m n) (σ : ℕ → ℝ → ℝ) (x : Fin m → ℝ) (l : ℕ) :
    preActAt c σ x l = (c.layerAt l).eval (postActAt c σ x l) := by rfl

@[simp]
theorem postActAt_zero {m n : ℕ} (c : ANNChain m n) (σ : ℕ → ℝ → ℝ) (x : Fin m → ℝ) :
    postActAt c σ x 0 = x := by rfl

@[simp]
theorem postActAt_succ {m n : ℕ} (c : ANNChain m n) (σ : ℕ → ℝ → ℝ) (x : Fin m → ℝ) (l : ℕ) :
    postActAt c σ x (l + 1) = multidimAct (σ l) (preActAt c σ x l) := by rfl

@[simp]
theorem preActAt_single_zero {m n : ℕ} (L : AffineLayer m n) (σ : ℕ → ℝ → ℝ) (x : Fin m → ℝ) :
    preActAt (ANNChain.single L) σ x 0 = L.eval x := by rfl

private theorem postActAt_cons_succ {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
    (σ : ℕ → ℝ → ℝ) (x : Fin m → ℝ) (l : ℕ) :
    postActAt (ANNChain.cons head tail) σ x (l + 1) =
      postActAt tail (fun j ↦ σ (j + 1)) (multidimAct (σ 0) (head.eval x)) l := by
  induction l with
  | zero => rfl
  | succ l' ih =>
    change multidimAct (σ (l' + 1))
        ((tail.layerAt l').eval (postActAt (ANNChain.cons head tail) σ x (l' + 1))) =
      multidimAct (σ (l' + 1)) ((tail.layerAt l').eval
        (postActAt tail (fun j ↦ σ (j + 1)) (multidimAct (σ 0) (head.eval x)) l'))
    rw [ih]

/-- Step shift of `preActAt` across `ANNChain.cons`. -/
theorem preActAt_cons_succ {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
    (σ : ℕ → ℝ → ℝ) (x : Fin m → ℝ) (l : ℕ) :
    preActAt (ANNChain.cons head tail) σ x (l + 1) =
      preActAt tail (fun j ↦ σ (j + 1)) (multidimAct (σ 0) (head.eval x)) l := by
  change (tail.layerAt l).eval (postActAt (ANNChain.cons head tail) σ x (l + 1)) =
    (tail.layerAt l).eval
      (postActAt tail (fun j ↦ σ (j + 1)) (multidimAct (σ 0) (head.eval x)) l)
  rw [postActAt_cons_succ]

/-- At the output layer `l = c.length`, `postActAt c σ x c.length` equals `realizeLayerwise c σ x`
transported along `c.dimAt_length`. -/
theorem postActAt_length {m n : ℕ} (c : ANNChain m n) (σ : ℕ → ℝ → ℝ) (x : Fin m → ℝ) :
    postActAt c σ x c.length = castVec c.dimAt_length (realizeLayerwise c σ x) := by
  induction c generalizing σ with
  | single L => rfl
  | cons head tail ih =>
    exact (postActAt_cons_succ head tail σ x tail.length).trans
      (ih (fun j ↦ σ (j + 1)) (multidimAct (σ 0) (head.eval x)))

/-- Tail subnetwork realization mapping a level-`l` state `a ∈ Fin (c.dimAt l) → ℝ` forward
through layers `l, ..., c.length - 1` to `Fin n → ℝ`. Returns `0` for `l > c.length`. -/
def tailRealizeFrom : {m n : ℕ} → (c : ANNChain m n) → (σ : ℕ → ℝ → ℝ) → (l : ℕ) →
    (Fin (c.dimAt l) → ℝ) → (Fin n → ℝ)
  | _, _, ANNChain.single L, σ, 0, a => realizeLayerwise (ANNChain.single L) σ a
  | _, _, ANNChain.single _, _, 1, a => a
  | _, _, ANNChain.single _, _, _ + 2, _ => 0
  | _, _, ANNChain.cons head tail, σ, 0, a => realizeLayerwise (ANNChain.cons head tail) σ a
  | _, _, ANNChain.cons _ tail, σ, l + 1, a => tailRealizeFrom tail (fun k ↦ σ (k + 1)) l a

@[simp]
theorem tailRealizeFrom_zero {m n : ℕ} (c : ANNChain m n) (σ : ℕ → ℝ → ℝ) (a : Fin m → ℝ) :
    tailRealizeFrom c σ 0 a = realizeLayerwise c σ a := by cases c <;> rfl

@[simp]
theorem tailRealizeFrom_single_one {m n : ℕ} (L : AffineLayer m n) (σ : ℕ → ℝ → ℝ)
    (a : Fin n → ℝ) : tailRealizeFrom (ANNChain.single L) σ 1 a = a := by rfl

@[simp]
theorem tailRealizeFrom_cons_succ {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
    (σ : ℕ → ℝ → ℝ) (l : ℕ) (a : Fin (tail.dimAt l) → ℝ) :
    tailRealizeFrom (ANNChain.cons head tail) σ (l + 1) a =
      tailRealizeFrom tail (fun j ↦ σ (j + 1)) l a := by rfl

/-- At `l = c.length`, `tailRealizeFrom c σ c.length` is `castVec c.dimAt_length.symm`. -/
theorem tailRealizeFrom_length {m n : ℕ} (c : ANNChain m n) (σ : ℕ → ℝ → ℝ)
    (a : Fin (c.dimAt c.length) → ℝ) :
    tailRealizeFrom c σ c.length a = castVec c.dimAt_length.symm a := by
  induction c generalizing σ with
  | single L => rfl
  | cons head tail ih =>
    exact (tailRealizeFrom_cons_succ head tail σ tail.length a).trans (ih (fun j ↦ σ (j + 1)) a)

/-- One-step forward decomposition of `tailRealizeFrom` for `l < c.length`. -/
theorem tailRealizeFrom_step {m n : ℕ} (c : ANNChain m n) (σ : ℕ → ℝ → ℝ) {l : ℕ}
    (hl : l < c.length) (a : Fin (c.dimAt l) → ℝ) :
    tailRealizeFrom c σ l a =
      tailRealizeFrom c σ (l + 1) (multidimAct (σ l) ((c.layerAt l).eval a)) := by
  induction c generalizing σ l with
  | single L =>
    have hl0 : l = 0 := by simp only [ANNChain.length_single] at hl; omega
    subst hl0; rfl
  | cons head tail ih =>
    cases l with
    | zero => cases tail <;> rfl
    | succ l' =>
      have hl' : l' < tail.length := by simp only [ANNChain.length_cons] at hl; omega
      exact ih (fun j ↦ σ (j + 1)) hl' a

/-- Consistency of forward post-activations with `tailRealizeFrom` for `l ≤ c.length`. -/
theorem tailRealizeFrom_postActAt {m n : ℕ} (c : ANNChain m n) (σ : ℕ → ℝ → ℝ)
    (x : Fin m → ℝ) {l : ℕ} (hl : l ≤ c.length) :
    tailRealizeFrom c σ l (postActAt c σ x l) = realizeLayerwise c σ x := by
  induction l with
  | zero => rw [postActAt_zero, tailRealizeFrom_zero]
  | succ l' ih =>
    have hl' : l' < c.length := Nat.lt_of_succ_le hl
    rw [postActAt_succ, preActAt_def, ← tailRealizeFrom_step c σ hl', ih hl'.le]

/-! ### 3. Tail Objective, Squared-Error Loss, Dot Functional, and Adjoint Recursion -/

/-- Tail objective functional `a ↦ Φ (tailRealizeFrom c σ l a)` viewing `Φ` as a function of the
level-`l` activation vector `a ∈ Fin (c.dimAt l) → ℝ`. -/
def tailLossFrom {m n : ℕ} (c : ANNChain m n) (σ : ℕ → ℝ → ℝ) (Φ : (Fin n → ℝ) → ℝ)
    (l : ℕ) (a : Fin (c.dimAt l) → ℝ) : ℝ :=
  Φ (tailRealizeFrom c σ l a)

/-- Definitional unfolding of `tailLossFrom`. -/
theorem tailLossFrom_def {m n : ℕ} (c : ANNChain m n) (σ : ℕ → ℝ → ℝ) (Φ : (Fin n → ℝ) → ℝ)
    (l : ℕ) (a : Fin (c.dimAt l) → ℝ) :
    tailLossFrom c σ Φ l a = Φ (tailRealizeFrom c σ l a) := by rfl

@[simp]
theorem tailLossFrom_zero {m n : ℕ} (c : ANNChain m n) (σ : ℕ → ℝ → ℝ) (Φ : (Fin n → ℝ) → ℝ)
    (a : Fin m → ℝ) : tailLossFrom c σ Φ 0 a = Φ (realizeLayerwise c σ a) := by
  change Φ (tailRealizeFrom c σ 0 a) = Φ (realizeLayerwise c σ a)
  rw [tailRealizeFrom_zero]

@[simp]
theorem tailLossFrom_cons_succ {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
    (σ : ℕ → ℝ → ℝ) (Φ : (Fin n → ℝ) → ℝ) (l : ℕ) (a : Fin (tail.dimAt l) → ℝ) :
    tailLossFrom (ANNChain.cons head tail) σ Φ (l + 1) a =
      tailLossFrom tail (fun j ↦ σ (j + 1)) Φ l a := by rfl

/-- Half squared-error loss `(1 / 2) ∑ i, (a i - y i)^2` between prediction `a` and target `y`. -/
def sqErrorLoss {n : ℕ} (y a : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, (a i - y i) ^ 2

/-- Definitional unfolding of `sqErrorLoss`. -/
theorem sqErrorLoss_def {n : ℕ} (y a : Fin n → ℝ) :
    sqErrorLoss y a = (1 / 2 : ℝ) * ∑ i : Fin n, (a i - y i) ^ 2 := by rfl

/-- Continuous linear functional `h ↦ v ⬝ᵥ h` on `Fin n → ℝ`. -/
def dotCLM {n : ℕ} (v : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin n, v i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i

/-- Definitional unfolding of `dotCLM`. -/
theorem dotCLM_def {n : ℕ} (v : Fin n → ℝ) :
    dotCLM v =
      ∑ i : Fin n, v i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i := by rfl

@[simp]
theorem dotCLM_apply {n : ℕ} (v h : Fin n → ℝ) : dotCLM v h = v ⬝ᵥ h := by
  simp [dotCLM_def, dotProduct]

/-- Exact Fréchet derivative of `sqErrorLoss y` at `a`: `D (sqErrorLoss y)(a) = dotCLM (a - y)`. -/
theorem hasFDerivAt_sqErrorLoss {n : ℕ} (y a : Fin n → ℝ) :
    HasFDerivAt (sqErrorLoss y) (dotCLM (a - y)) a := by
  have hcoord : ∀ i : Fin n, HasFDerivAt (fun u : Fin n → ℝ ↦ (u i - y i) ^ 2)
      ((2 * (a i - y i)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) a := by
    intro i
    have hdiff : HasFDerivAt (fun u : Fin n → ℝ ↦ u i - y i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) a :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.sub_const
        (y i)
    simpa [pow_one, mul_assoc, smul_smul] using hdiff.pow 2
  have hsum : HasFDerivAt (fun u : Fin n → ℝ ↦ ∑ i : Fin n, (u i - y i) ^ 2)
      (∑ i : Fin n, (2 * (a i - y i)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) a :=
    HasFDerivAt.fun_sum fun i _ ↦ hcoord i
  have hscaled := hsum.const_mul (1 / 2 : ℝ)
  have hclm : (1 / 2 : ℝ) • ∑ i : Fin n, (2 * (a i - y i)) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i = dotCLM (a - y) := by
    ext h
    simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, dotCLM_apply, dotProduct, Pi.sub_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rwa [hclm] at hscaled

/-- Backward backpropagation adjoint vector `ρ^l ∈ Fin (c.dimAt l) → ℝ` at layer level `l`,
initialized at `l = c.length` by `gL (realizeLayerwise c σ x)` and propagated recursively backward
via `ρ^l = (W^{l+1})ᵀ (ρ^{l+1} ∘ σ'_l(z^{l+1}))`. Returns `0` for `l > c.length`. -/
def adjointAt : {m n : ℕ} → (c : ANNChain m n) → (σ : ℕ → ℝ → ℝ) →
    ((Fin n → ℝ) → (Fin n → ℝ)) → (Fin m → ℝ) → (l : ℕ) → Fin (c.dimAt l) → ℝ
  | _, _, ANNChain.single L, σ, gL, x, 0 =>
      L.weight.transpose.mulVec
        (hadamard (gL (multidimAct (σ 0) (L.eval x))) (fun i ↦ deriv (σ 0) (L.eval x i)))
  | _, _, ANNChain.single L, σ, gL, x, 1 => gL (multidimAct (σ 0) (L.eval x))
  | _, _, ANNChain.single _, _, _, _, _ + 2 => 0
  | _, _, ANNChain.cons head tail, σ, gL, x, 0 =>
      head.weight.transpose.mulVec
        (hadamard (adjointAt tail (fun j ↦ σ (j + 1)) gL (multidimAct (σ 0) (head.eval x)) 0)
          (fun i ↦ deriv (σ 0) (head.eval x i)))
  | _, _, ANNChain.cons head tail, σ, gL, x, l + 1 =>
      adjointAt tail (fun j ↦ σ (j + 1)) gL (multidimAct (σ 0) (head.eval x)) l

@[simp]
theorem adjointAt_single_zero {m n : ℕ} (L : AffineLayer m n) (σ : ℕ → ℝ → ℝ)
    (gL : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin m → ℝ) :
    adjointAt (ANNChain.single L) σ gL x 0 =
      L.weight.transpose.mulVec
        (hadamard (gL (multidimAct (σ 0) (L.eval x)))
          (fun i ↦ deriv (σ 0) (L.eval x i))) := by rfl

@[simp]
theorem adjointAt_single_one {m n : ℕ} (L : AffineLayer m n) (σ : ℕ → ℝ → ℝ)
    (gL : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin m → ℝ) :
    adjointAt (ANNChain.single L) σ gL x 1 = gL (multidimAct (σ 0) (L.eval x)) := by rfl

@[simp]
theorem adjointAt_cons_zero {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
    (σ : ℕ → ℝ → ℝ) (gL : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin m → ℝ) :
    adjointAt (ANNChain.cons head tail) σ gL x 0 =
      head.weight.transpose.mulVec
        (hadamard (adjointAt tail (fun j ↦ σ (j + 1)) gL (multidimAct (σ 0) (head.eval x)) 0)
          (fun i ↦ deriv (σ 0) (head.eval x i))) := by rfl

@[simp]
theorem adjointAt_cons_succ {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
    (σ : ℕ → ℝ → ℝ) (gL : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin m → ℝ) (l : ℕ) :
    adjointAt (ANNChain.cons head tail) σ gL x (l + 1) =
      adjointAt tail (fun j ↦ σ (j + 1)) gL (multidimAct (σ 0) (head.eval x)) l := by rfl

/-- Boundary condition of `adjointAt` at `l = c.length`. -/
theorem adjointAt_length {m n : ℕ} (c : ANNChain m n) (σ : ℕ → ℝ → ℝ)
    (gL : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin m → ℝ) :
    adjointAt c σ gL x c.length = castVec c.dimAt_length (gL (realizeLayerwise c σ x)) := by
  induction c generalizing σ with
  | single L => rfl
  | cons head tail ih =>
    exact (adjointAt_cons_succ head tail σ gL x tail.length).trans
      (ih (fun j ↦ σ (j + 1)) gL (multidimAct (σ 0) (head.eval x)))

/-- Recursive backpropagation step `ρ^l = (W^{l+1})ᵀ (ρ^{l+1} ∘ σ'_l(z^{l+1}))` for
`l < c.length`. -/
theorem adjointAt_lt {m n : ℕ} (c : ANNChain m n) (σ : ℕ → ℝ → ℝ)
    (gL : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin m → ℝ) {l : ℕ} (hl : l < c.length) :
    adjointAt c σ gL x l =
      (c.layerAt l).weight.transpose.mulVec
        (hadamard (adjointAt c σ gL x (l + 1)) (fun i ↦ deriv (σ l) (preActAt c σ x l i))) := by
  induction c generalizing σ l with
  | single L =>
    have hl0 : l = 0 := by simp only [ANNChain.length_single] at hl; omega
    subst hl0; rfl
  | cons head tail ih =>
    cases l with
    | zero => rfl
    | succ l' =>
      have hl' : l' < tail.length := by simp only [ANNChain.length_cons] at hl; omega
      have hpre : ∀ i : Fin (tail.dimAt (l' + 1)),
          preActAt (ANNChain.cons head tail) σ x (l' + 1) i =
            preActAt tail (fun j ↦ σ (j + 1)) (multidimAct (σ 0) (head.eval x)) l' i :=
        fun i ↦ congrFun (preActAt_cons_succ head tail σ x l') i
      change adjointAt tail (fun j ↦ σ (j + 1)) gL (multidimAct (σ 0) (head.eval x)) l' =
        (tail.layerAt l').weight.transpose.mulVec
          (hadamard (adjointAt tail (fun j ↦ σ (j + 1)) gL
            (multidimAct (σ 0) (head.eval x)) (l' + 1))
            (fun i ↦ deriv (σ (l' + 1)) (preActAt (ANNChain.cons head tail) σ x (l' + 1) i)))
      simp_rw [hpre]
      exact ih (fun j ↦ σ (j + 1)) gL (multidimAct (σ 0) (head.eval x)) hl'

/-! ### 4. Main Backpropagation Theorem -/

private def weightCLM {m n : ℕ} (L : AffineLayer m n) : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ dotCLM (L.weight i)

private theorem weightCLM_apply {m n : ℕ} (L : AffineLayer m n) (h : Fin m → ℝ) :
    weightCLM L h = L.weight.mulVec h := by
  ext i; simp [weightCLM, Matrix.mulVec]

private theorem hasFDerivAt_affineLayer_eval {m n : ℕ} (L : AffineLayer m n) (a : Fin m → ℝ) :
    HasFDerivAt L.eval (weightCLM L) a := by
  have heq : L.eval = fun u ↦ weightCLM L u + L.bias := by
    ext u i; rw [AffineLayer.eval_apply, Pi.add_apply, weightCLM_apply]
  rw [heq]
  exact (weightCLM L).hasFDerivAt.add_const L.bias

private def diagCLM {n : ℕ} (d : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    d i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i

private theorem diagCLM_apply {n : ℕ} (d h : Fin n → ℝ) : diagCLM d h = hadamard d h := by
  ext i; simp [diagCLM]

private theorem hasFDerivAt_multidimAct {n : ℕ} (s : ℝ → ℝ) (z : Fin n → ℝ)
    (hs : ∀ i : Fin n, DifferentiableAt ℝ s (z i)) :
    HasFDerivAt (multidimAct s) (diagCLM (fun i ↦ deriv s (z i))) z := by
  let p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
  refine hasFDerivAt_pi.mpr fun i ↦ ?_
  have h1 := (hasDerivAt_iff_hasFDerivAt.mp (hs i).hasDerivAt).comp z (p i).hasFDerivAt
  have hclm : (ContinuousLinearMap.toSpanSingleton ℝ (deriv s (z i))).comp (p i) =
      deriv s (z i) • p i := by
    ext h; simp [smul_eq_mul, mul_comm]
  rwa [hclm] at h1

private theorem dotProduct_hadamard_right {ι : Type*} [Fintype ι] (u v w : ι → ℝ) :
    u ⬝ᵥ hadamard v w = hadamard u v ⬝ᵥ w := by
  simp only [dotProduct, hadamard_apply, mul_assoc]

private theorem hasFDerivAt_comp_layer {p q : ℕ} (L : AffineLayer p q) (s : ℝ → ℝ)
    (Ψ : (Fin q → ℝ) → ℝ) (ρ : Fin q → ℝ) (a : Fin p → ℝ)
    (hΨ : HasFDerivAt Ψ (dotCLM ρ) (multidimAct s (L.eval a)))
    (hs : ∀ i : Fin q, DifferentiableAt ℝ s (L.eval a i)) :
    HasFDerivAt (fun u ↦ Ψ (multidimAct s (L.eval u)))
      (dotCLM (L.weight.transpose.mulVec (hadamard ρ (fun i ↦ deriv s (L.eval a i))))) a := by
  have hcomp := hΨ.comp a ((hasFDerivAt_multidimAct s (L.eval a) hs).comp a
    (hasFDerivAt_affineLayer_eval L a))
  have hclm : (dotCLM ρ).comp ((diagCLM (fun i ↦ deriv s (L.eval a i))).comp (weightCLM L)) =
      dotCLM (L.weight.transpose.mulVec (hadamard ρ (fun i ↦ deriv s (L.eval a i)))) := by
    ext h
    simp only [ContinuousLinearMap.comp_apply, dotCLM_apply, diagCLM_apply, weightCLM_apply]
    rw [dotProduct_hadamard_right, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  rwa [hclm] at hcomp

/-- **Main Backpropagation Theorem**: whenever the outer objective `Φ` has Fréchet derivative
`dotCLM (gL (realizeLayerwise c σ x))` at `realizeLayerwise c σ x` and every layer activation
`σ l` (`l < c.length`) is differentiable at `preActAt c σ x l i`, `tailLossFrom c σ Φ l` has
Fréchet derivative `dotCLM (adjointAt c σ gL x l)` at `postActAt c σ x l` for `l ≤ c.length`. -/
theorem hasFDerivAt_tailLossFrom {m n : ℕ} (c : ANNChain m n) (σ : ℕ → ℝ → ℝ)
    (Φ : (Fin n → ℝ) → ℝ) (gL : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin m → ℝ)
    (hΦ : HasFDerivAt Φ (dotCLM (gL (realizeLayerwise c σ x))) (realizeLayerwise c σ x))
    (hσ : ∀ l < c.length, ∀ i : Fin (c.dimAt (l + 1)),
      DifferentiableAt ℝ (σ l) (preActAt c σ x l i))
    {l : ℕ} (hl : l ≤ c.length) :
    HasFDerivAt (tailLossFrom c σ Φ l) (dotCLM (adjointAt c σ gL x l))
      (postActAt c σ x l) := by
  induction c generalizing σ l with
  | single L =>
    have hcases : l = 0 ∨ l = 1 := by simp only [ANNChain.length_single] at hl; omega
    rcases hcases with rfl | rfl
    · exact hasFDerivAt_comp_layer L (σ 0) Φ (gL (multidimAct (σ 0) (L.eval x))) x
        (by simpa [realizeLayerwise_single] using hΦ) (hσ 0 (by simp [ANNChain.length_single]))
    · change HasFDerivAt Φ (dotCLM (gL (multidimAct (σ 0) (L.eval x))))
        (multidimAct (σ 0) (L.eval x))
      simpa [realizeLayerwise_single] using hΦ
  | cons head tail ih =>
    let σ' : ℕ → ℝ → ℝ := fun j ↦ σ (j + 1)
    let x' : Fin _ → ℝ := multidimAct (σ 0) (head.eval x)
    have hΦ' : HasFDerivAt Φ (dotCLM (gL (realizeLayerwise tail σ' x')))
        (realizeLayerwise tail σ' x') := by simpa [realizeLayerwise_cons] using hΦ
    have hσ' : ∀ k < tail.length, ∀ i : Fin (tail.dimAt (k + 1)),
        DifferentiableAt ℝ (σ' k) (preActAt tail σ' x' k i) := fun k hk i ↦ by
      have hk' : k + 1 < (ANNChain.cons head tail).length := by rw [ANNChain.length_cons]; omega
      simpa only [preActAt_cons_succ] using hσ (k + 1) hk' i
    cases l with
    | zero =>
      have ih0 := ih σ' Φ gL x' hΦ' hσ' (Nat.zero_le _)
      rw [postActAt_zero] at ih0
      have hres := hasFDerivAt_comp_layer head (σ 0) (tailLossFrom tail σ' Φ 0)
        (adjointAt tail σ' gL x' 0) x ih0 (hσ 0 (ANNChain.length_pos _))
      have hfun : (fun u : Fin _ → ℝ ↦ tailLossFrom (ANNChain.cons head tail) σ Φ 0 u) =
          fun u ↦ tailLossFrom tail σ' Φ 0 (multidimAct (σ 0) (head.eval u)) := by
        cases tail <;> rfl
      change HasFDerivAt (fun u : Fin _ → ℝ ↦ tailLossFrom (ANNChain.cons head tail) σ Φ 0 u)
        (dotCLM (adjointAt (ANNChain.cons head tail) σ gL x 0))
        (postActAt (ANNChain.cons head tail) σ x 0)
      rw [hfun]; exact hres
    | succ l' =>
      have hl' : l' ≤ tail.length := by simp only [ANNChain.length_cons] at hl; omega
      rw [postActAt_cons_succ, adjointAt_cons_succ]
      exact ih σ' Φ gL x' hΦ' hσ' hl'

end Papers.arxiv_2510_21772

end
