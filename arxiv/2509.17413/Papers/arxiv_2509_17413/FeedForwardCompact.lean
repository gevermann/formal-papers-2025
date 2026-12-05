module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masako Kishida, "Distributionally Robust
   Safety Verification of Neural Networks via Worst-Case CVaR", arXiv:2509.17413 (v1),
   https://arxiv.org/abs/2509.17413. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_17413.Defs

import Mathlib.Tactic.Ring

/-!
# Feed-Forward Neural Network Compact Representation on `NeuralNetwork.ANN`

Formalizes the feed-forward neural network layer recursion (`\eqref{eq:NN}`), entry selector
matrices (`\eqref{eq:selector}`), stacked compact representation (`\eqref{eq:compact}`), state
uniqueness, and lifted dimension `\bar{n} = \sum_{k=0}^\ell n_k + 1` (Section III.H) directly on
`NeuralNetwork.ANN` for Masako Kishida, *"Distributionally Robust Safety Verification of Neural
Networks via Worst-Case CVaR"*, `arXiv:2509.17413v1`.

## Main declarations

* `ANN.layerState`, `ANN.layerState_zero`, `ANN.layerState_succ_of_lt`, `ANN.layerState_last`,
  `ANN.layerState_last_eq_realize`: forward layer states `x^k` and equivalence with
  `NeuralNetwork.ANN.realize`.
* `ANNStackedIdx`, `ANNHiddenIdx`, `card_annStackedIdx_add_one`, `card_annHiddenIdx`: stacked and
  hidden-layer index types and lifted SDP dimension `\bar{n} = \sum_{k=0}^\ell n_k + 1`.
* `annSelectorE`, `annSelectorE_def`, `annSelectorE_apply`, `annSelectorE_mulVec_apply`: entry
  selector matrices `E^k`.
* `ANN.stackedState`, `ANN.stackedState_def`, `ANN.stackedState_apply`,
  `ANN.selectorE_mulVec_stackedState`, `ANN.selectorE_zero_mulVec_stackedState`: stacked state
  vector `x = [x^{0⊤} ⋯ x^{ℓ⊤}]⊤` and selector extraction identities.
* `ANN.compactA`, `ANN.compactBVec`, `annCompactB`, `ANN.compactB_mulVec_stackedState`,
  `ANN.realize_eq_compact`, `ANN.eq_stackedState_of_compact`: compact matrices `(A, b, B)`,
  forward equivalence, and uniqueness of the stacked state.

## Source correspondence

* Feed-forward network equations (`2025TAC4.tex`, Section III.B, `\eqref{eq:NN}`).
* Compact representation and entry selector matrices (`2025TAC4.tex`, Section III.B,
  `\eqref{eq:compact}`, `\eqref{eq:selector}`).
* Lifted SDP dimension `\bar{n} = \sum_{k=0}^\ell n_k + 1` (`2025TAC4.tex`, Section III.H).
-/

public section

noncomputable section

open Matrix
open scoped BigOperators Matrix

namespace Papers.arxiv_2509_17413

/-! ### Forward Layer States on `NeuralNetwork.ANN` -/

section LayerStates

private def layerStateAux (Φ : NeuralNetwork.ANN) (φ : ℝ → ℝ) (x : Fin Φ.inDim → ℝ) :
    ∀ m : ℕ, Fin (Φ.dimAt m) → ℝ
  | 0 => NeuralNetwork.castVec Φ.dimAt_zero x
  | j + 1 =>
    let z := (Φ.layerAt j).eval (layerStateAux Φ φ x j)
    if j < Φ.hiddenLength then NeuralNetwork.multidimAct φ z else z

private lemma layerStateAux_cast (Φ : NeuralNetwork.ANN) (φ : ℝ → ℝ) (x : Fin Φ.inDim → ℝ)
    {m n : ℕ} (h : m = n) :
    layerStateAux Φ φ x m = NeuralNetwork.castVec (congrArg Φ.dimAt h) (layerStateAux Φ φ x n) := by
  subst h; rfl

private def chainLayerStateAux {m n : ℕ} (c : NeuralNetwork.ANNChain m n) (φ : ℝ → ℝ)
    (x : Fin m → ℝ) : ∀ k : ℕ, Fin (c.dimAt k) → ℝ
  | 0 => x
  | j + 1 =>
    let z := (c.layerAt j).eval (chainLayerStateAux c φ x j)
    if j < c.hiddenLength then NeuralNetwork.multidimAct φ z else z

private lemma layerStateAux_mk {m n : ℕ} (c : NeuralNetwork.ANNChain m n)
    (φ : ℝ → ℝ) (x : Fin m → ℝ) (k : ℕ) :
    layerStateAux ⟨m, n, c⟩ φ x k = chainLayerStateAux c φ x k := by
  induction k with
  | zero => rfl
  | succ j ih =>
    exact congrArg (fun v ↦ if j < c.hiddenLength then
      NeuralNetwork.multidimAct φ ((c.layerAt j).eval v) else (c.layerAt j).eval v) ih

private lemma chainLayerStateAux_cons_succ {m r n : ℕ} (head : NeuralNetwork.AffineLayer m r)
    (tail : NeuralNetwork.ANNChain r n) (φ : ℝ → ℝ) (x : Fin m → ℝ) (k : ℕ) :
    chainLayerStateAux (NeuralNetwork.ANNChain.cons head tail) φ x (k + 1) =
      chainLayerStateAux tail φ (NeuralNetwork.multidimAct φ (head.eval x)) k := by
  induction k with
  | zero =>
    have hpos : 0 < (NeuralNetwork.ANNChain.cons head tail).hiddenLength :=
      Nat.lt_of_lt_of_le tail.length_pos (le_refl _)
    exact ite_eq_left_iff.mpr fun hNot ↦ absurd hpos hNot
  | succ k' ih =>
    have hlt :
        (k' + 1 < (NeuralNetwork.ANNChain.cons head tail).hiddenLength) ↔
          (k' < tail.hiddenLength) := by
      have := tail.one_le_length
      rw [NeuralNetwork.ANNChain.hiddenLength_cons, NeuralNetwork.ANNChain.hiddenLength_def]
      omega
    refine (congrArg (fun v ↦
      if k' + 1 < (NeuralNetwork.ANNChain.cons head tail).hiddenLength then
        NeuralNetwork.multidimAct φ ((tail.layerAt k').eval v)
      else (tail.layerAt k').eval v) ih).trans ?_
    simp only [hlt]; rfl

private lemma chainLayerStateAux_length {m n : ℕ} (c : NeuralNetwork.ANNChain m n)
    (φ : ℝ → ℝ) (x : Fin m → ℝ) :
    chainLayerStateAux c φ x c.length = NeuralNetwork.castVec c.dimAt_length (c.realize φ x) := by
  induction c with
  | single _ => rfl
  | cons head tail ih =>
    exact (chainLayerStateAux_cons_succ head tail φ x tail.length).trans
      (ih (NeuralNetwork.multidimAct φ (head.eval x)))

/-- The `k`-th layer state `x^k ∈ ℝ^{n_k}` of `Φ` on input `x ∈ ℝ^{n_0}` (`\eqref{eq:NN}`). -/
def ANN.layerState (Φ : NeuralNetwork.ANN) (φ : ℝ → ℝ) (k : Fin (Φ.length + 1))
    (x : Fin Φ.inDim → ℝ) : Fin (Φ.dimAt k) → ℝ :=
  layerStateAux Φ φ x k.val

private lemma layerState_cast (Φ : NeuralNetwork.ANN) (φ : ℝ → ℝ) (x : Fin Φ.inDim → ℝ)
    {k₁ k₂ : Fin (Φ.length + 1)} (h : k₁ = k₂) (i : Fin (Φ.dimAt k₁)) :
    ANN.layerState Φ φ k₁ x i =
      ANN.layerState Φ φ k₂ x (i.cast (congrArg (Φ.dimAt ∘ Fin.val) h)) := by
  subst h; rfl

@[simp]
theorem ANN.layerState_zero (Φ : NeuralNetwork.ANN) (φ : ℝ → ℝ) (x : Fin Φ.inDim → ℝ) :
    ANN.layerState Φ φ 0 x = NeuralNetwork.castVec Φ.dimAt_zero x := by
  unfold ANN.layerState layerStateAux; rfl

theorem ANN.layerState_succ_of_lt (Φ : NeuralNetwork.ANN) (φ : ℝ → ℝ) (x : Fin Φ.inDim → ℝ)
    {j : Fin Φ.length} (hj : j.val < Φ.hiddenLength) :
    ANN.layerState Φ φ j.succ x =
      NeuralNetwork.multidimAct φ ((Φ.layerAt j).eval (ANN.layerState Φ φ j.castSucc x)) := by
  unfold ANN.layerState
  refine (layerStateAux_cast Φ φ x (Fin.val_succ j)).trans ?_
  have hlt :
      layerStateAux Φ φ x (j.val + 1) =
        NeuralNetwork.multidimAct φ ((Φ.layerAt j.val).eval (layerStateAux Φ φ x j.val)) :=
    ite_eq_left_iff.mpr fun hNot ↦ absurd hj hNot
  rw [hlt]; exact NeuralNetwork.castVec_rfl _

@[simp]
theorem ANN.layerState_last (Φ : NeuralNetwork.ANN) (φ : ℝ → ℝ) (x : Fin Φ.inDim → ℝ) :
    ANN.layerState Φ φ (Fin.last Φ.length) x =
      NeuralNetwork.castVec
        ((congrArg Φ.dimAt (Fin.val_last Φ.length)).trans
          (congrArg Φ.dimAt (Nat.sub_add_cancel Φ.one_le_length).symm))
        ((Φ.layerAt Φ.hiddenLength).eval
          (ANN.layerState Φ φ
            ⟨Φ.hiddenLength, show Φ.hiddenLength < Φ.length + 1 from
              Nat.lt_succ_of_le (Nat.sub_le Φ.length 1)⟩ x)) := by
  unfold ANN.layerState
  refine (layerStateAux_cast Φ φ x
    ((Fin.val_last Φ.length).trans (Nat.sub_add_cancel Φ.one_le_length).symm)).trans ?_
  exact congrArg (NeuralNetwork.castVec _)
    (ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (lt_irrefl Φ.hiddenLength))

theorem ANN.layerState_last_eq_realize (Φ : NeuralNetwork.ANN) (φ : ℝ → ℝ)
    (x : Fin Φ.inDim → ℝ) :
    ANN.layerState Φ φ (Fin.last Φ.length) x =
      NeuralNetwork.castVec Φ.dimAt_length (Φ.realize φ x) := by
  rcases Φ with ⟨m, n, c⟩
  unfold ANN.layerState
  refine (layerStateAux_cast ⟨m, n, c⟩ φ x (Fin.val_last c.length)).trans ?_
  rw [layerStateAux_mk, chainLayerStateAux_length]
  exact (NeuralNetwork.castVec_castVec _ _ _).trans rfl

end LayerStates

/-! ### Index Types, Entry Selectors, and Compact Matrix Representation -/

section CompactForm

/-- Index type for the stacked vector `x = [x^{0⊤} ⋯ x^{ℓ⊤}]⊤` (`\eqref{eq:selector}`). -/
abbrev ANNStackedIdx (Φ : NeuralNetwork.ANN) := Σ k : Fin Φ.length, Fin (Φ.dimAt k)

/-- Index type for the stacked hidden outputs `[x^{1⊤} ⋯ x^{ℓ⊤}]⊤` (`\eqref{eq:selector}`). -/
abbrev ANNHiddenIdx (Φ : NeuralNetwork.ANN) := Σ k : Fin Φ.hiddenLength, Fin (Φ.dimAt (k.val + 1))

/-- Lifted SDP dimension `\bar{n} = \sum_{k=0}^\ell n_k + 1` (Section III.H). -/
theorem card_annStackedIdx_add_one (Φ : NeuralNetwork.ANN) :
    Fintype.card (ANNStackedIdx Φ ⊕ Unit) = (∑ k : Fin Φ.length, Φ.dimAt k) + 1 := by
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Fintype.card_unit]

/-- Hidden-layer stacked dimension `\sum_{k=1}^\ell n_k` (Section III.H). -/
theorem card_annHiddenIdx (Φ : NeuralNetwork.ANN) :
    Fintype.card (ANNHiddenIdx Φ) = ∑ k : Fin Φ.hiddenLength, Φ.dimAt (k.val + 1) := by
  simp only [Fintype.card_sigma, Fintype.card_fin]

/-- Entry selector matrix `E^k ∈ ℝ^{n_k × ∑_{i=0}^ℓ n_i}` (`\eqref{eq:selector}`). -/
def annSelectorE (Φ : NeuralNetwork.ANN) (k : Fin Φ.length) :
    Matrix (Fin (Φ.dimAt k)) (ANNStackedIdx Φ) ℝ :=
  Matrix.of fun i p ↦
    if h : p.1 = k then (if p.2.cast (congrArg (Φ.dimAt ∘ Fin.val) h) = i then 1 else 0) else 0

theorem annSelectorE_def (Φ : NeuralNetwork.ANN) (k : Fin Φ.length) :
    annSelectorE Φ k = Matrix.of fun i p ↦
      if h : p.1 = k then (if p.2.cast (congrArg (Φ.dimAt ∘ Fin.val) h) = i then 1 else 0)
      else 0 := by
  unfold annSelectorE; rfl

@[simp]
theorem annSelectorE_apply (Φ : NeuralNetwork.ANN) (k : Fin Φ.length)
    (i : Fin (Φ.dimAt k)) (p : ANNStackedIdx Φ) :
    annSelectorE Φ k i p =
      if h : p.1 = k then (if p.2.cast (congrArg (Φ.dimAt ∘ Fin.val) h) = i then 1 else 0)
      else 0 := by
  unfold annSelectorE; rfl

@[simp]
theorem annSelectorE_mulVec_apply (Φ : NeuralNetwork.ANN) (k : Fin Φ.length)
    (xx : ANNStackedIdx Φ → ℝ) (i : Fin (Φ.dimAt k)) :
    (annSelectorE Φ k *ᵥ xx) i = xx ⟨k, i⟩ := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨k, i⟩]
  · rw [annSelectorE_apply]
    split_ifs with h1 h2
    exacts [one_mul _, absurd rfl h2, absurd rfl h1]
  · intro p _ hp
    rcases p with ⟨p1, p2⟩
    rw [annSelectorE_apply]
    split_ifs with h1 h2
    · subst h1; exact absurd (by subst h2; rfl) hp
    exacts [zero_mul _, zero_mul _]
  · intro hMem; exact absurd (Finset.mem_univ _) hMem

/-- Stacked layer vector `x = [x^{0⊤} ⋯ x^{ℓ⊤}]⊤` of `Φ` on input `x` (`\eqref{eq:selector}`). -/
def ANN.stackedState (Φ : NeuralNetwork.ANN) (φ : ℝ → ℝ) (x : Fin Φ.inDim → ℝ) :
    ANNStackedIdx Φ → ℝ :=
  fun p ↦ ANN.layerState Φ φ p.1.castSucc x p.2

theorem ANN.stackedState_def (Φ : NeuralNetwork.ANN) (φ : ℝ → ℝ) (x : Fin Φ.inDim → ℝ) :
    ANN.stackedState Φ φ x = fun p ↦ ANN.layerState Φ φ p.1.castSucc x p.2 := by
  unfold ANN.stackedState; rfl

@[simp]
theorem ANN.stackedState_apply (Φ : NeuralNetwork.ANN) (φ : ℝ → ℝ) (x : Fin Φ.inDim → ℝ)
    (p : ANNStackedIdx Φ) :
    ANN.stackedState Φ φ x p = ANN.layerState Φ φ p.1.castSucc x p.2 := by
  unfold ANN.stackedState; rfl

/-- Applying `E^k` to `ANN.stackedState Φ φ x` extracts the `k`-th layer state `x^k`. -/
theorem ANN.selectorE_mulVec_stackedState (Φ : NeuralNetwork.ANN) (φ : ℝ → ℝ)
    (x : Fin Φ.inDim → ℝ) (k : Fin Φ.length) :
    annSelectorE Φ k *ᵥ ANN.stackedState Φ φ x = ANN.layerState Φ φ k.castSucc x := by
  ext i; simp only [annSelectorE_mulVec_apply, ANN.stackedState_apply]

/-- Applying `E^0` to `ANN.stackedState Φ φ x` recovers the network input `x`. -/
theorem ANN.selectorE_zero_mulVec_stackedState (Φ : NeuralNetwork.ANN) (φ : ℝ → ℝ)
    (x : Fin Φ.inDim → ℝ) :
    annSelectorE Φ ⟨0, Φ.length_pos⟩ *ᵥ ANN.stackedState Φ φ x =
      NeuralNetwork.castVec Φ.dimAt_zero x := by
  rw [ANN.selectorE_mulVec_stackedState]; exact ANN.layerState_zero Φ φ x

/-- Block-diagonal compact weight matrix `A = [diag(W^0, ..., W^{ℓ-1})  0]`
(`\eqref{eq:selector}`). -/
def ANN.compactA (Φ : NeuralNetwork.ANN) :
    Matrix (ANNHiddenIdx Φ) (ANNStackedIdx Φ) ℝ :=
  Matrix.of fun r c ↦
    if h : c.1.val = r.1.val then (Φ.layerAt r.1.val).weight r.2 (c.2.cast (congrArg Φ.dimAt h))
    else 0

theorem ANN.compactA_def (Φ : NeuralNetwork.ANN) :
    ANN.compactA Φ = Matrix.of fun r c ↦
      if h : c.1.val = r.1.val then (Φ.layerAt r.1.val).weight r.2 (c.2.cast (congrArg Φ.dimAt h))
      else 0 := by
  unfold ANN.compactA; rfl

@[simp]
theorem ANN.compactA_apply (Φ : NeuralNetwork.ANN) (r : ANNHiddenIdx Φ) (c : ANNStackedIdx Φ) :
    ANN.compactA Φ r c =
      if h : c.1.val = r.1.val then (Φ.layerAt r.1.val).weight r.2 (c.2.cast (congrArg Φ.dimAt h))
      else 0 := by
  unfold ANN.compactA; rfl

@[simp]
theorem ANN.compactA_mulVec_apply (Φ : NeuralNetwork.ANN) (xx : ANNStackedIdx Φ → ℝ)
    (k : Fin Φ.hiddenLength) (i : Fin (Φ.dimAt (k.val + 1))) :
    (ANN.compactA Φ *ᵥ xx) ⟨k, i⟩ =
      ((Φ.layerAt k.val).weight *ᵥ
        fun m ↦ xx ⟨⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le Φ.length 1)⟩, m⟩) i := by
  let kIdx : Fin Φ.length := ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le Φ.length 1)⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Finset.sum_eq_single kIdx]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [ANN.compactA_apply]; split_ifs with h1; exacts [rfl, absurd rfl h1]
  · intro j _ hj
    apply Finset.sum_eq_zero; intro m _
    rw [ANN.compactA_apply]; split_ifs with h1; exacts [absurd (Fin.ext h1) hj, zero_mul _]
  · intro hMem; exact absurd (Finset.mem_univ _) hMem

/-- Stacked hidden-layer bias vector `b = [b^{0⊤} ⋯ b^{(ℓ-1)⊤}]⊤` (`\eqref{eq:selector}`). -/
def ANN.compactBVec (Φ : NeuralNetwork.ANN) : ANNHiddenIdx Φ → ℝ :=
  fun r ↦ (Φ.layerAt r.1.val).bias r.2

theorem ANN.compactBVec_def (Φ : NeuralNetwork.ANN) :
    ANN.compactBVec Φ = fun r ↦ (Φ.layerAt r.1.val).bias r.2 := by
  unfold ANN.compactBVec; rfl

@[simp]
theorem ANN.compactBVec_apply (Φ : NeuralNetwork.ANN) (r : ANNHiddenIdx Φ) :
    ANN.compactBVec Φ r = (Φ.layerAt r.1.val).bias r.2 := by
  unfold ANN.compactBVec; rfl

/-- Block selection matrix `B = [0  I_{∑_{i=1}^ℓ n_i}]` extracting layers `k = 1, ..., ℓ`
(`\eqref{eq:selector}`). -/
def annCompactB (Φ : NeuralNetwork.ANN) : Matrix (ANNHiddenIdx Φ) (ANNStackedIdx Φ) ℝ :=
  Matrix.of fun r c ↦ if h : c.1.val = r.1.val + 1 then
    (if c.2.cast (congrArg Φ.dimAt h) = r.2 then 1 else 0) else 0

theorem annCompactB_def (Φ : NeuralNetwork.ANN) :
    annCompactB Φ = Matrix.of fun r c ↦ if h : c.1.val = r.1.val + 1 then
      (if c.2.cast (congrArg Φ.dimAt h) = r.2 then 1 else 0) else 0 := by
  unfold annCompactB; rfl

@[simp]
theorem annCompactB_apply (Φ : NeuralNetwork.ANN) (r : ANNHiddenIdx Φ) (c : ANNStackedIdx Φ) :
    annCompactB Φ r c = if h : c.1.val = r.1.val + 1 then
      (if c.2.cast (congrArg Φ.dimAt h) = r.2 then 1 else 0) else 0 := by
  unfold annCompactB; rfl

@[simp]
theorem annCompactB_mulVec_apply (Φ : NeuralNetwork.ANN) (xx : ANNStackedIdx Φ → ℝ)
    (r : ANNHiddenIdx Φ) :
    (annCompactB Φ *ᵥ xx) r =
      xx ⟨⟨r.1.val + 1,
        Nat.lt_of_lt_of_le (Nat.succ_lt_succ r.1.isLt)
          (Nat.sub_add_cancel Φ.one_le_length).le⟩, r.2⟩ := by
  let idx : Fin Φ.length :=
    ⟨r.1.val + 1,
      Nat.lt_of_lt_of_le (Nat.succ_lt_succ r.1.isLt) (Nat.sub_add_cancel Φ.one_le_length).le⟩
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨idx, r.2⟩]
  · rw [annCompactB_apply]; split_ifs with h1 h2; exacts [one_mul _, absurd rfl h2, absurd rfl h1]
  · intro p _ hp
    rcases p with ⟨p1, p2⟩
    rw [annCompactB_apply]
    split_ifs with h1 h2
    · have hp1 : p1 = idx := Fin.ext h1; subst hp1
      exact absurd (congrArg (Sigma.mk idx) (Fin.ext (congrArg Fin.val h2))) hp
    exacts [zero_mul _, zero_mul _]
  · intro hMem; exact absurd (Finset.mem_univ _) hMem

/-- Compact layer relation `B x = φ(A x + b)` for `ANN.stackedState Φ φ x`
(`\eqref{eq:compact}`). -/
theorem ANN.compactB_mulVec_stackedState (Φ : NeuralNetwork.ANN) (φ : ℝ → ℝ)
    (x : Fin Φ.inDim → ℝ) :
    annCompactB Φ *ᵥ ANN.stackedState Φ φ x =
      fun p ↦ φ ((ANN.compactA Φ *ᵥ ANN.stackedState Φ φ x + ANN.compactBVec Φ) p) := by
  ext ⟨k, i⟩
  let kIdx : Fin Φ.length := ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le Φ.length 1)⟩
  have hsucc := congrFun (ANN.layerState_succ_of_lt Φ φ x (j := kIdx) k.isLt) i
  simp only [annCompactB_mulVec_apply, ANN.stackedState_apply, Pi.add_apply,
    ANN.compactA_mulVec_apply, ANN.compactBVec_apply]
  exact hsucc

/-- Compact output equation `f(x) = W^ℓ E^ℓ x + b^ℓ` for `Φ` (`\eqref{eq:compact}`). -/
theorem ANN.realize_eq_compact (Φ : NeuralNetwork.ANN) (φ : ℝ → ℝ) (x : Fin Φ.inDim → ℝ) :
    NeuralNetwork.castVec Φ.dimAt_length (Φ.realize φ x) =
      NeuralNetwork.castVec
        ((congrArg Φ.dimAt (Fin.val_last Φ.length)).trans
          (congrArg Φ.dimAt (Nat.sub_add_cancel Φ.one_le_length).symm))
        ((Φ.layerAt Φ.hiddenLength).weight *ᵥ
          (annSelectorE Φ ⟨Φ.hiddenLength, Nat.sub_lt Φ.length_pos Nat.zero_lt_one⟩ *ᵥ
            ANN.stackedState Φ φ x) +
          (Φ.layerAt Φ.hiddenLength).bias) := by
  rw [← ANN.layerState_last_eq_realize, ANN.layerState_last, ANN.selectorE_mulVec_stackedState]
  rfl

/-- Uniqueness of the stacked state: any `xx` satisfying `E^0 xx = castVec Φ.dimAt_zero x` and
`B xx = φ(A xx + b)` coincides with `ANN.stackedState Φ φ x`. -/
theorem ANN.eq_stackedState_of_compact (Φ : NeuralNetwork.ANN) (φ : ℝ → ℝ)
    (x : Fin Φ.inDim → ℝ) (xx : ANNStackedIdx Φ → ℝ)
    (h0 : annSelectorE Φ ⟨0, Φ.length_pos⟩ *ᵥ xx = NeuralNetwork.castVec Φ.dimAt_zero x)
    (hB : annCompactB Φ *ᵥ xx =
      fun p ↦ φ ((ANN.compactA Φ *ᵥ xx + ANN.compactBVec Φ) p)) :
    xx = ANN.stackedState Φ φ x := by
  ext ⟨k, i⟩
  rcases k with ⟨m, hm⟩
  revert i
  induction m with
  | zero =>
    intro i
    have hi := congrFun h0 i
    rw [annSelectorE_mulVec_apply] at hi
    refine hi.trans ((congrFun (ANN.layerState_zero Φ φ x) i).symm.trans ?_)
    exact (layerState_cast Φ φ x (Fin.ext rfl : (⟨0, hm⟩ : Fin Φ.length).castSucc = 0) i).symm
  | succ j ih =>
    intro i
    have hjLen : j < Φ.hiddenLength := by rw [Φ.hiddenLength_def]; omega
    let jHid : Fin Φ.hiddenLength := ⟨j, hjLen⟩
    let jIdx : Fin Φ.length := ⟨j, Nat.lt_of_lt_of_le hjLen (Nat.sub_le Φ.length 1)⟩
    have hj := congrFun hB ⟨jHid, i⟩
    simp only [annCompactB_mulVec_apply, ANN.compactA_mulVec_apply,
      ANN.compactBVec_apply, Pi.add_apply] at hj
    have hfun : (fun m' ↦ xx ⟨jIdx, m'⟩) = ANN.layerState Φ φ jIdx.castSucc x := by
      ext m'
      exact (ih (Nat.lt_of_succ_lt hm) m').trans (ANN.stackedState_apply Φ φ x ⟨jIdx, m'⟩)
    rw [hfun] at hj
    have hsucc := congrFun (ANN.layerState_succ_of_lt Φ φ x (j := jIdx) hjLen) i
    refine hj.trans (hsucc.symm.trans ?_)
    exact (layerState_cast Φ φ x
      (Fin.ext rfl : (⟨j + 1, hm⟩ : Fin Φ.length).castSucc = jIdx.succ) i).symm

end CompactForm

end Papers.arxiv_2509_17413

end
