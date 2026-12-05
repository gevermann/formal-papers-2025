module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danial Davarnia, Mohammadreza Kiaghadi, "A
   Graphical Global Optimization Framework for Parameter Estimation of Statistical Models with
   Nonconvex Regularization Functions", arXiv:2505.03899, https://arxiv.org/abs/2505.03899v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03899.ScaleFunction
public import Papers.arxiv_2505_03899.DecisionDiagram

import Mathlib.Tactic.Linarith

/-!
# Algorithm 1 Decision Diagram Construction and Convex Hull Relaxation

This module formalizes the top-down decision diagram (DD) construction of Algorithm 1 from Danial
Davarnia and Mohammadreza Kiaghadi, *A Graphical Global Optimization Framework for Parameter
Estimation of Statistical Models with Nonconvex Regularization Functions* (`arXiv:2505.03899v1`),
together with its convex-hull relaxation theorem and singleton-partition layer-width bounds, in
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_03899.feasibleSet`: feasible region
  $\mathcal{F} = \{ x \in \prod_{i=1}^n [l_i, u_i] \mid \eta(x) \le \beta \}$ of a norm-bounding
  scale constraint over box domains.
* `Papers.arxiv_2505_03899.stateStep`: univariate lower-bound increment on a sub-interval
  $[l_{i,j}, u_{i,j}]$ for a scale component $\eta_i$.
* `Papers.arxiv_2505_03899.algDDStateSet`, `Papers.arxiv_2505_03899.AlgDDNode`,
  `Papers.arxiv_2505_03899.AlgDDArc`, `Papers.arxiv_2505_03899.algDD`: finite layered
  decision diagram constructed by Algorithm 1, exact layer-width formulas, and hyper-rectangle
  containment of `algDD.solSet`.
* `Papers.arxiv_2505_03899.StateBoundDD`, `Papers.arxiv_2505_03899.algDDStateBoundDD`,
  `Papers.arxiv_2505_03899.prop_convexHull`, `Papers.arxiv_2505_03899.prop_convexHull_of_eq`:
  state-underestimating relaxation framework and proof that
  $\mathrm{conv}(\mathcal{F}) \subseteq \mathrm{conv}(\mathrm{Sol}(\mathcal{D}))$ whenever the
  sub-intervals cover $[l_i, u_i]$ coordinatewise.
* `Papers.arxiv_2505_03899.algDD_layerWidth_succ_le_mul`,
  `Papers.arxiv_2505_03899.algDD_layerWidth_succ_le_of_card_one`,
  `Papers.arxiv_2505_03899.algDD_layerWidth_succ_le_of_le`,
  `Papers.arxiv_2505_03899.StateBoundDD.algDD_solSet_subset`: layer-width bounds under
  $|L_k| = 1$ and solution-set inclusion for state-underestimating relaxations. (Node-merging
  relaxations, the Remark 1 index counterexample, and the Figure 1 witness live in `RelaxedDD`.)

## Source correspondence

Corresponds to `sample_paper.tex` (`arXiv:2505.03899v1`):
* Section 4.1 (`subsec:DD`), Equation `eq:F`: `feasibleSet`.
* Section 4.1, Algorithm 1 (`alg: DD`): `stateStep`, `algDDStateSet`, `AlgDDNode`, `AlgDDArc`,
  `algDD`, `algDD_layerWidth_zero`, `algDD_layerWidth_last`, `algDD_layerWidth_succ_of_lt`,
  `algDD_solSet_subset_boxSet`.
* Section 4.1, Proposition 3 (`prop:convex hull`) and Supplementary Materials (Proof of
  Proposition 3): `prop_convexHull`, `prop_convexHull_of_eq`.
* Section 4.1, Remark 1 (`rem:relaxed DD`): `algDD_layerWidth_succ_le_mul`,
  `algDD_layerWidth_succ_le_of_card_one`, `algDD_layerWidth_succ_le_of_le`, `StateBoundDD`,
  `StateBoundDD.algDD_solSet_subset`, `StateBoundDD.prop_convexHull`.

## Formalization Notes

In `arXiv:2505.03899v1`, Section 4.1, Remark 1, when the layer width
reaches $W$ at node layer $k$ ($\mathcal{U}_k$), the printed text writes $|L_{k+1}| = 1$ to
guarantee at most $W$ nodes in layer $k + 1$ ($\mathcal{U}_{k+1}$). Under Algorithm 1, transitions
from $\mathcal{U}_k$ to $\mathcal{U}_{k+1}$ branch on $L_k$ rather than $L_{k+1}$:
`algDD_layerWidth_succ_le_of_le` proves the sharp bound under $|L_k| = 1$, and
`algDD_layerWidth_succ_not_le_of_next_card_one` (in `RelaxedDD`) gives a counterexample to
$|L_{k+1}| = 1$.
-/

@[expose] public section

namespace Papers.arxiv_2505_03899

/-! ### 1. Feasible region of a norm-bounding constraint -/

section FeasibleSet

/-- Feasible region $\mathcal{F} = \{ x \in \prod_{i=1}^n [l_i, u_i] \mid \eta(x) \le \beta \}$
of a norm-bounding scale constraint over box variable domains. -/
def feasibleSet {n : ℕ} (l u : Fin n → ℝ) (η : Fin n → ℝ → ℝ) (β : ℝ) : Set (Fin n → ℝ) :=
  { x ∈ boxSet l u | scaleEval η x ≤ β }

lemma feasibleSet_def {n : ℕ} (l u : Fin n → ℝ) (η : Fin n → ℝ → ℝ) (β : ℝ) :
    feasibleSet l u η β = { x ∈ boxSet l u | scaleEval η x ≤ β } :=
  rfl

@[simp, grind =]
lemma mem_feasibleSet_iff {n : ℕ} {l u : Fin n → ℝ} {η : Fin n → ℝ → ℝ} {β : ℝ}
    {x : Fin n → ℝ} :
    x ∈ feasibleSet l u η β ↔ x ∈ boxSet l u ∧ scaleEval η x ≤ β :=
  Iff.rfl

/-- Every feasible point belongs to the ambient box `boxSet l u`. -/
theorem feasibleSet_subset_boxSet {n : ℕ} (l u : Fin n → ℝ) (η : Fin n → ℝ → ℝ) (β : ℝ) :
    feasibleSet l u η β ⊆ boxSet l u :=
  fun _ hx ↦ hx.1

/-- The feasible set for an $\ell_p$ constraint $\|x\|_p \le \beta$ ($p > 0$, $\beta \ge 0$) on
`boxSet l u` coincides with `feasibleSet l u (fun _ ↦ lpScaleComponent p) (β ^ p)`. -/
theorem lpNorm_feasibleSet_eq {n : ℕ} (l u : Fin n → ℝ) {p β : ℝ} (hp : 0 < p) (hβ : 0 ≤ β) :
    { x ∈ boxSet l u | lpNorm p x ≤ β } =
      feasibleSet l u (fun _ ↦ lpScaleComponent p) (β ^ p) := by
  ext x
  simp only [Set.mem_sep_iff, mem_feasibleSet_iff, lpNorm_le_iff_scaleEval_le hp hβ]

end FeasibleSet

/-! ### 2. Univariate state-transition step and Algorithm 1 state sets -/

section StateStep

/-- Univariate state-value increment on a sub-interval `[lo, hi]` for a scale component `f`:
`f hi` when `hi ≤ 0`, `f lo` when `hi > 0` and `0 ≤ lo`, and `0` when `lo < 0 < hi`. -/
noncomputable def stateStep (f : ℝ → ℝ) (lo hi : ℝ) : ℝ :=
  if hi ≤ 0 then f hi else if 0 ≤ lo then f lo else 0

lemma stateStep_def (f : ℝ → ℝ) (lo hi : ℝ) :
    stateStep f lo hi = if hi ≤ 0 then f hi else if 0 ≤ lo then f lo else 0 :=
  rfl

lemma stateStep_of_nonpos {f : ℝ → ℝ} {lo hi : ℝ} (hhi : hi ≤ 0) :
    stateStep f lo hi = f hi := by
  rw [stateStep_def, ite_eq_left hhi]

lemma stateStep_of_nonneg {f : ℝ → ℝ} {lo hi : ℝ} (hhi : 0 < hi) (hlo : 0 ≤ lo) :
    stateStep f lo hi = f lo := by
  rw [stateStep_def, ite_eq_right (not_le.mpr hhi), ite_eq_left hlo]

lemma stateStep_of_neg_pos {f : ℝ → ℝ} {lo hi : ℝ} (hlo : lo < 0) (hhi : 0 < hi) :
    stateStep f lo hi = 0 := by
  rw [stateStep_def, ite_eq_right (not_le.mpr hhi), ite_eq_right (not_le.mpr hlo)]

/-- For any univariate scale component `f`, `stateStep f lo hi` is nonnegative. -/
theorem stateStep_nonneg {f : ℝ → ℝ} (hf : IsUnivariateScale f) (lo hi : ℝ) :
    0 ≤ stateStep f lo hi := by
  rw [stateStep_def]
  split_ifs
  · exact hf.nonneg hi
  · exact hf.nonneg lo
  · exact le_rfl

/-- Fundamental underestimation property of `stateStep`: if `f` is a univariate scale component and
`x ∈ [lo, hi]`, then `stateStep f lo hi ≤ f x`. -/
theorem stateStep_le_of_mem_Icc {f : ℝ → ℝ} (hf : IsUnivariateScale f) {lo hi x : ℝ}
    (hx : x ∈ Set.Icc lo hi) : stateStep f lo hi ≤ f x := by
  rw [stateStep_def]
  split_ifs with hhi hlo
  · exact hf.le_of_nonpos hx.2 hhi
  · exact hf.le_of_nonneg hlo hx.1
  · exact hf.nonneg x

/-- Monotonicity of `stateStep` under sub-interval inclusion `[lo₂, hi₂] ⊆ [lo₁, hi₁]`. -/
theorem stateStep_le_of_subset {f : ℝ → ℝ} (hf : IsUnivariateScale f)
    {lo₁ hi₁ lo₂ hi₂ : ℝ} (hlo : lo₁ ≤ lo₂) (hhi : hi₂ ≤ hi₁) (hle : lo₂ ≤ hi₂) :
    stateStep f lo₁ hi₁ ≤ stateStep f lo₂ hi₂ := by
  rcases le_or_gt hi₂ 0 with hhi2 | hhi2
  · rw [stateStep_of_nonpos hhi2]
    exact stateStep_le_of_mem_Icc hf ⟨hlo.trans hle, hhi⟩
  · rcases le_or_gt 0 lo₂ with hlo2 | hlo2
    · rw [stateStep_of_nonneg hhi2 hlo2]
      exact stateStep_le_of_mem_Icc hf ⟨hlo, hle.trans hhi⟩
    · rw [stateStep_of_neg_pos (hlo.trans_lt hlo2) (hhi2.trans_le hhi),
        stateStep_of_neg_pos hlo2 hhi2]

/-- Finite set of distinct node state values generated at node layer `k` (`0 ≤ k < n`) by the
top-down decision diagram procedure. -/
noncomputable def algDDStateSet {n : ℕ} (η : Fin n → ℝ → ℝ) (L : Fin n → Type)
    [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] (lSub uSub : ∀ i, L i → ℝ) : ℕ → Finset ℝ
  | 0 => {0}
  | k + 1 =>
      if hk : k < n then
        by
          classical
          exact (algDDStateSet η L lSub uSub k).biUnion fun s ↦
            Finset.univ.image fun j : L ⟨k, hk⟩ ↦
              s + stateStep (η ⟨k, hk⟩) (lSub ⟨k, hk⟩ j) (uSub ⟨k, hk⟩ j)
      else ∅

@[simp, grind =]
lemma algDDStateSet_zero {n : ℕ} (η : Fin n → ℝ → ℝ) (L : Fin n → Type)
    [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] (lSub uSub : ∀ i, L i → ℝ) :
    algDDStateSet η L lSub uSub 0 = {0} :=
  rfl

lemma algDDStateSet_succ {n : ℕ} (η : Fin n → ℝ → ℝ) (L : Fin n → Type)
    [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] (lSub uSub : ∀ i, L i → ℝ)
    {k : ℕ} (hk : k < n) :
    algDDStateSet η L lSub uSub (k + 1) =
      let _ := Classical.decEq ℝ
      (algDDStateSet η L lSub uSub k).biUnion fun s ↦
        Finset.univ.image fun j : L ⟨k, hk⟩ ↦
          s + stateStep (η ⟨k, hk⟩) (lSub ⟨k, hk⟩ j) (uSub ⟨k, hk⟩ j) := by
  dsimp only [algDDStateSet]
  split_ifs
  congr

lemma mem_algDDStateSet_succ_iff {n : ℕ} {η : Fin n → ℝ → ℝ} {L : Fin n → Type}
    [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] {lSub uSub : ∀ i, L i → ℝ}
    {k : ℕ} (hk : k < n) {t : ℝ} :
    t ∈ algDDStateSet η L lSub uSub (k + 1) ↔
      ∃ s ∈ algDDStateSet η L lSub uSub k, ∃ j : L ⟨k, hk⟩,
        s + stateStep (η ⟨k, hk⟩) (lSub ⟨k, hk⟩ j) (uSub ⟨k, hk⟩ j) = t := by
  rw [algDDStateSet_succ η L lSub uSub hk]
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]

/-- Given a choice `j : ∀ i : Fin n, L i`, the cumulative `stateStep` prefix sum at depth
`m ≤ n` belongs to `algDDStateSet η L lSub uSub m`. -/
theorem sum_stateStep_mem_algDDStateSet {n : ℕ} (η : Fin n → ℝ → ℝ) (L : Fin n → Type)
    [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] (lSub uSub : ∀ i, L i → ℝ)
    (j : ∀ i : Fin n, L i) :
    ∀ (m : ℕ) (hm : m ≤ n),
      (∑ i : Fin m,
        stateStep (η ⟨i.1, lt_of_lt_of_le i.isLt hm⟩)
          (lSub ⟨i.1, lt_of_lt_of_le i.isLt hm⟩ (j ⟨i.1, lt_of_lt_of_le i.isLt hm⟩))
          (uSub ⟨i.1, lt_of_lt_of_le i.isLt hm⟩ (j ⟨i.1, lt_of_lt_of_le i.isLt hm⟩))) ∈
        algDDStateSet η L lSub uSub m
  | 0, _ => by simp
  | m + 1, hm => by
      have hm' : m < n := Nat.lt_of_succ_le hm
      rw [mem_algDDStateSet_succ_iff hm']
      refine ⟨_, sum_stateStep_mem_algDDStateSet η L lSub uSub j m hm'.le, j ⟨m, hm'⟩, ?_⟩
      rw [Fin.sum_univ_castSucc]; simp

end StateStep

/-! ### 3. Finite layered decision diagram of the top-down construction -/

section AlgDDConstruction

/-- Node type of the top-down decision diagram: a distinguished `root` in layer `0`,
`inner k hk s` in internal layer `k.castSucc` (`0 < k.1 < n`) indexed by
`s ∈ algDDStateSet η L lSub uSub k.1`, and a distinguished `terminal` in layer `Fin.last n`. -/
inductive AlgDDNode {n : ℕ} (η : Fin n → ℝ → ℝ) (L : Fin n → Type)
    [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] (lSub uSub : ∀ i, L i → ℝ) : Type
  | root : AlgDDNode η L lSub uSub
  | inner (k : Fin n) (hk : 0 < k.1)
      (s : { s : ℝ // s ∈ algDDStateSet η L lSub uSub k.1 }) : AlgDDNode η L lSub uSub
  | terminal : AlgDDNode η L lSub uSub

/-- Canonical equivalence decomposing `AlgDDNode` into root, layer-indexed state subtypes, and
terminal. -/
noncomputable def algDDNodeEquiv {n : ℕ} (η : Fin n → ℝ → ℝ) (L : Fin n → Type)
    [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] (lSub uSub : ∀ i, L i → ℝ) :
    AlgDDNode η L lSub uSub ≃
      Unit ⊕ (Σ k : { k : Fin n // 0 < k.1 },
        { s : ℝ // s ∈ algDDStateSet η L lSub uSub k.1.1 }) ⊕ Unit where
  toFun
    | .root => Sum.inl ()
    | .inner k hk s => Sum.inr (Sum.inl ⟨⟨k, hk⟩, s⟩)
    | .terminal => Sum.inr (Sum.inr ())
  invFun
    | Sum.inl () => .root
    | Sum.inr (Sum.inl ⟨⟨k, hk⟩, s⟩) => .inner k hk s
    | Sum.inr (Sum.inr ()) => .terminal
  left_inv u := by cases u <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨⟨⟨k, hk⟩, s⟩ | ⟨⟩⟩ <;> rfl

noncomputable instance instDecidableEqAlgDDNode {n : ℕ} (η : Fin n → ℝ → ℝ) (L : Fin n → Type)
    [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] (lSub uSub : ∀ i, L i → ℝ) :
    DecidableEq (AlgDDNode η L lSub uSub) := by
  classical
  exact Equiv.decidableEq (algDDNodeEquiv η L lSub uSub)

noncomputable instance instFintypeAlgDDNode {n : ℕ} (η : Fin n → ℝ → ℝ) (L : Fin n → Type)
    [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] (lSub uSub : ∀ i, L i → ℝ) :
    Fintype (AlgDDNode η L lSub uSub) := by
  classical
  exact Fintype.ofEquiv _ (algDDNodeEquiv η L lSub uSub).symm

/-- Layer assignment `AlgDDNode → Fin (n + 1)`. -/
def algDDNodeLayer {n : ℕ} {η : Fin n → ℝ → ℝ} {L : Fin n → Type}
    [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] {lSub uSub : ∀ i, L i → ℝ} :
    AlgDDNode η L lSub uSub → Fin (n + 1)
  | .root => 0
  | .inner k _ _ => k.castSucc
  | .terminal => Fin.last n

/-- State value $s(u)$ stored at a node of `algDD`. -/
def algDDNodeState {n : ℕ} {η : Fin n → ℝ → ℝ} {L : Fin n → Type}
    [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] {lSub uSub : ∀ i, L i → ℝ} :
    AlgDDNode η L lSub uSub → ℝ
  | .root => 0
  | .inner _ _ s => s.1
  | .terminal => 0

/-- Construct the node in layer `k.castSucc` corresponding to state `s ∈ algDDStateSet ... k.1`:
`root` when `k.1 = 0`, and `inner k _ ⟨s, hs⟩` when `0 < k.1`. -/
def algDDMkLayerNode {n : ℕ} {η : Fin n → ℝ → ℝ} {L : Fin n → Type}
    [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] {lSub uSub : ∀ i, L i → ℝ}
    (k : Fin n) (s : ℝ) (hs : s ∈ algDDStateSet η L lSub uSub k.1) :
    AlgDDNode η L lSub uSub :=
  if hk : 0 < k.1 then .inner k hk ⟨s, hs⟩ else .root

@[simp, grind =]
lemma algDDMkLayerNode_of_pos {n : ℕ} {η : Fin n → ℝ → ℝ} {L : Fin n → Type}
    [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] {lSub uSub : ∀ i, L i → ℝ}
    {k : Fin n} (hk : 0 < k.1) (s : ℝ) (hs : s ∈ algDDStateSet η L lSub uSub k.1) :
    algDDMkLayerNode k s hs = .inner k hk ⟨s, hs⟩ :=
  dite_eq_left (by omega)

@[simp, grind =]
lemma algDDMkLayerNode_of_zero {n : ℕ} {η : Fin n → ℝ → ℝ} {L : Fin n → Type}
    [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] {lSub uSub : ∀ i, L i → ℝ}
    {k : Fin n} (hk : k.1 = 0) (s : ℝ) (hs : s ∈ algDDStateSet η L lSub uSub k.1) :
    algDDMkLayerNode k s hs = .root :=
  dite_eq_right (by omega)

@[simp, grind =]
lemma algDDNodeLayer_mkLayerNode {n : ℕ} {η : Fin n → ℝ → ℝ} {L : Fin n → Type}
    [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] {lSub uSub : ∀ i, L i → ℝ}
    (k : Fin n) (s : ℝ) (hs : s ∈ algDDStateSet η L lSub uSub k.1) :
    algDDNodeLayer (algDDMkLayerNode k s hs) = k.castSucc := by
  rw [algDDMkLayerNode]
  split_ifs with hk
  · rfl
  · ext
    simp only [algDDNodeLayer, Fin.val_zero, Fin.val_castSucc]
    omega

@[simp, grind =]
lemma algDDNodeState_mkLayerNode {n : ℕ} {η : Fin n → ℝ → ℝ} {L : Fin n → Type}
    [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] {lSub uSub : ∀ i, L i → ℝ}
    (k : Fin n) (s : ℝ) (hs : s ∈ algDDStateSet η L lSub uSub k.1) :
    algDDNodeState (algDDMkLayerNode k s hs) = s := by
  rw [algDDMkLayerNode]
  split_ifs with hk
  · rfl
  · have hk0 : k.1 = 0 := by omega
    rw [hk0, algDDStateSet_zero, Finset.mem_singleton] at hs
    simp [algDDNodeState, hs]

/-- Equivalence between layer-`k.castSucc` nodes of `algDD` (when `0 < n`) and the state set
`algDDStateSet η L lSub uSub k.1`. -/
lemma algDDMkLayerNode_injective {n : ℕ} {η : Fin n → ℝ → ℝ} {L : Fin n → Type}
    [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] {lSub uSub : ∀ i, L i → ℝ}
    (k : Fin n) :
    ∀ {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ algDDStateSet η L lSub uSub k.1)
      (hs₂ : s₂ ∈ algDDStateSet η L lSub uSub k.1),
      algDDMkLayerNode k s₁ hs₁ = algDDMkLayerNode k s₂ hs₂ → s₁ = s₂ := by
  intro s₁ s₂ hs₁ hs₂ h
  have hs := congrArg algDDNodeState h
  simpa only [algDDNodeState_mkLayerNode] using hs

/-- Directed arc type of `algDD`: internal arcs `step` for `k.1 + 1 < n` and terminal arcs `term`
for `k = n - 1` guarded by `s + stateStep ≤ β`. -/
inductive AlgDDArc {n : ℕ} (η : Fin n → ℝ → ℝ) (β : ℝ) (L : Fin n → Type)
    [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] (lSub uSub : ∀ i, L i → ℝ) : Type
  | step (k : Fin n) (hk : k.1 + 1 < n)
      (s : { s : ℝ // s ∈ algDDStateSet η L lSub uSub k.1 })
      (j : L k) (isUpper : Bool) : AlgDDArc η β L lSub uSub
  | term (hn : 0 < n)
      (s : { s : ℝ // s ∈ algDDStateSet η L lSub uSub (n - 1) })
      (j : L ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) (isUpper : Bool)
      (hβ : s.1 + stateStep (η ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
        (lSub ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ j)
        (uSub ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ j) ≤ β) : AlgDDArc η β L lSub uSub

/-- Canonical equivalence decomposing `AlgDDArc` into a finite sigma-sum. -/
noncomputable def algDDArcEquiv {n : ℕ} (η : Fin n → ℝ → ℝ) (β : ℝ) (L : Fin n → Type)
    [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] (lSub uSub : ∀ i, L i → ℝ) :
    AlgDDArc η β L lSub uSub ≃
      (Σ k : { k : Fin n // k.1 + 1 < n },
        { s : ℝ // s ∈ algDDStateSet η L lSub uSub k.1.1 } × L k.1 × Bool) ⊕
      (Σ u : { _u : Unit // 0 < n },
        { p : { s : ℝ // s ∈ algDDStateSet η L lSub uSub (n - 1) } ×
            L ⟨n - 1, Nat.sub_lt u.2 zero_lt_one⟩ × Bool //
          p.1.1 + stateStep (η ⟨n - 1, Nat.sub_lt u.2 zero_lt_one⟩)
            (lSub ⟨n - 1, Nat.sub_lt u.2 zero_lt_one⟩ p.2.1)
            (uSub ⟨n - 1, Nat.sub_lt u.2 zero_lt_one⟩ p.2.1) ≤ β }) where
  toFun
    | .step k hk s j isUpper => Sum.inl ⟨⟨k, hk⟩, s, j, isUpper⟩
    | .term hn s j isUpper hβ => Sum.inr ⟨⟨(), hn⟩, ⟨(s, j, isUpper), hβ⟩⟩
  invFun
    | Sum.inl ⟨⟨k, hk⟩, s, j, isUpper⟩ => .step k hk s j isUpper
    | Sum.inr ⟨⟨(), hn⟩, ⟨(s, j, isUpper), hβ⟩⟩ => .term hn s j isUpper hβ
  left_inv a := by cases a <;> rfl
  right_inv x := by
    rcases x with ⟨⟨k, hk⟩, s, j, isUpper⟩ | ⟨⟨⟨⟩, hn⟩, ⟨⟨s, j, isUpper⟩, hβ⟩⟩ <;> rfl

noncomputable instance instDecidableEqAlgDDArc {n : ℕ} (η : Fin n → ℝ → ℝ) (β : ℝ)
    (L : Fin n → Type) [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
    (lSub uSub : ∀ i, L i → ℝ) :
    DecidableEq (AlgDDArc η β L lSub uSub) := by
  classical
  exact Equiv.decidableEq (algDDArcEquiv η β L lSub uSub)

noncomputable instance instFintypeAlgDDArc {n : ℕ} (η : Fin n → ℝ → ℝ) (β : ℝ)
    (L : Fin n → Type) [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
    (lSub uSub : ∀ i, L i → ℝ) :
    Fintype (AlgDDArc η β L lSub uSub) := by
  classical
  exact Fintype.ofEquiv _ (algDDArcEquiv η β L lSub uSub).symm

/-- Top-down layered decision diagram for scale family `η`, upper bound `β`, and sub-interval
partitions `(L, lSub, uSub)`. -/
noncomputable def algDD (n : ℕ) (η : Fin n → ℝ → ℝ) (β : ℝ) (L : Fin n → Type)
    [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] (lSub uSub : ∀ i, L i → ℝ) :
    DecisionDiagram n where
  Node := AlgDDNode η L lSub uSub
  Arc := AlgDDArc η β L lSub uSub
  nodeLayer := algDDNodeLayer
  arcLayer
    | .step k _ _ _ _ => k
    | .term hn _ _ _ _ => ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  tail
    | .step k _ s _ _ => algDDMkLayerNode k s.1 s.2
    | .term hn s _ _ _ => algDDMkLayerNode ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ s.1 s.2
  head
    | .step k hk s j _ =>
        .inner ⟨k.1 + 1, hk⟩ (Nat.succ_pos k.1)
          ⟨s.1 + stateStep (η k) (lSub k j) (uSub k j), by
            rw [mem_algDDStateSet_succ_iff k.isLt]
            exact ⟨s.1, s.2, j, rfl⟩⟩
    | .term _ _ _ _ _ => .terminal
  label
    | .step k _ _ j isUpper => if isUpper then uSub k j else lSub k j
    | .term hn _ j isUpper _ =>
        let k : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
        if isUpper then uSub k j else lSub k j
  root := .root
  terminal := .terminal
  root_layer := rfl
  terminal_layer := rfl
  tail_layer a := by
    cases a with
    | step k _ s _ _ => exact algDDNodeLayer_mkLayerNode k s.1 s.2
    | term hn s _ _ _ =>
        exact algDDNodeLayer_mkLayerNode ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ s.1 s.2
  head_layer a := by
    cases a with
    | step k hk s j _ => ext; simp [algDDNodeLayer]
    | term hn _ _ _ _ => ext; simp [algDDNodeLayer]; omega

@[simp, grind =]
lemma algDD_tail_step {n : ℕ} (η : Fin n → ℝ → ℝ) (β : ℝ) (L : Fin n → Type)
    [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] (lSub uSub : ∀ i, L i → ℝ)
    (k : Fin n) (hk : k.1 + 1 < n)
    (s : { s : ℝ // s ∈ algDDStateSet η L lSub uSub k.1 }) (j : L k) (isUpper : Bool) :
    (algDD n η β L lSub uSub).tail (.step k hk s j isUpper) =
      algDDMkLayerNode k s.1 s.2 := rfl

@[simp, grind =]
lemma algDD_tail_term {n : ℕ} (η : Fin n → ℝ → ℝ) (β : ℝ) (L : Fin n → Type)
    [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] (lSub uSub : ∀ i, L i → ℝ)
    (hn : 0 < n) (s : { s : ℝ // s ∈ algDDStateSet η L lSub uSub (n - 1) })
    (j : L ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) (isUpper : Bool)
    (hβ : s.1 + stateStep (η ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
      (lSub ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ j)
      (uSub ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ j) ≤ β) :
    (algDD n η β L lSub uSub).tail (.term hn s j isUpper hβ) =
      algDDMkLayerNode ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ s.1 s.2 := rfl

@[simp, grind =]
lemma algDD_head_step {n : ℕ} (η : Fin n → ℝ → ℝ) (β : ℝ) (L : Fin n → Type)
    [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] (lSub uSub : ∀ i, L i → ℝ)
    (k : Fin n) (hk : k.1 + 1 < n)
    (s : { s : ℝ // s ∈ algDDStateSet η L lSub uSub k.1 }) (j : L k) (isUpper : Bool) :
    (algDD n η β L lSub uSub).head (.step k hk s j isUpper) =
      .inner ⟨k.1 + 1, hk⟩ (Nat.succ_pos k.1)
        ⟨s.1 + stateStep (η k) (lSub k j) (uSub k j),
          (mem_algDDStateSet_succ_iff k.isLt).mpr ⟨s.1, s.2, j, rfl⟩⟩ := rfl

@[simp, grind =]
lemma algDD_head_term {n : ℕ} (η : Fin n → ℝ → ℝ) (β : ℝ) (L : Fin n → Type)
    [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] (lSub uSub : ∀ i, L i → ℝ)
    (hn : 0 < n) (s : { s : ℝ // s ∈ algDDStateSet η L lSub uSub (n - 1) })
    (j : L ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) (isUpper : Bool)
    (hβ : s.1 + stateStep (η ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
      (lSub ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ j)
      (uSub ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ j) ≤ β) :
    (algDD n η β L lSub uSub).head (.term hn s j isUpper hβ) = .terminal := rfl

@[simp, grind =]
lemma algDD_label_step {n : ℕ} (η : Fin n → ℝ → ℝ) (β : ℝ) (L : Fin n → Type)
    [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] (lSub uSub : ∀ i, L i → ℝ)
    (k : Fin n) (hk : k.1 + 1 < n)
    (s : { s : ℝ // s ∈ algDDStateSet η L lSub uSub k.1 }) (j : L k) (isUpper : Bool) :
    (algDD n η β L lSub uSub).label (.step k hk s j isUpper) =
      if isUpper then uSub k j else lSub k j := rfl

@[simp, grind =]
lemma algDD_label_term {n : ℕ} (η : Fin n → ℝ → ℝ) (β : ℝ) (L : Fin n → Type)
    [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] (lSub uSub : ∀ i, L i → ℝ)
    (hn : 0 < n) (s : { s : ℝ // s ∈ algDDStateSet η L lSub uSub (n - 1) })
    (j : L ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) (isUpper : Bool)
    (hβ : s.1 + stateStep (η ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
      (lSub ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ j)
      (uSub ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ j) ≤ β) :
    (algDD n η β L lSub uSub).label (.term hn s j isUpper hβ) =
      if isUpper then uSub ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ j
      else lSub ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ j := rfl

/-- For `0 < n`, the root layer `nodeLayerSet 0` of `algDD` is `{(algDD ...).root}`. -/
theorem algDD_nodeLayerSet_zero {n : ℕ} (hn : 0 < n) (η : Fin n → ℝ → ℝ) (β : ℝ)
    (L : Fin n → Type) [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
    (lSub uSub : ∀ i, L i → ℝ) :
    (algDD n η β L lSub uSub).nodeLayerSet 0 = {(algDD n η β L lSub uSub).root} := by
  ext u
  rw [DecisionDiagram.mem_nodeLayerSet_iff, Finset.mem_singleton]
  have hiff : ∀ v : AlgDDNode η L lSub uSub, algDDNodeLayer v = 0 ↔ v = .root := by
    intro v
    cases v with
    | root => simp [algDDNodeLayer]
    | inner k hk s =>
        simp only [algDDNodeLayer, Fin.ext_iff, Fin.val_castSucc, Fin.val_zero,
          reduceCtorEq, iff_false]; omega
    | terminal =>
        simp only [algDDNodeLayer, Fin.ext_iff, Fin.val_last, Fin.val_zero,
          reduceCtorEq, iff_false]; omega
  exact hiff u

/-- For `0 < n`, the terminal layer `nodeLayerSet (Fin.last n)` of `algDD` is
`{(algDD ...).terminal}`. -/
theorem algDD_nodeLayerSet_last {n : ℕ} (hn : 0 < n) (η : Fin n → ℝ → ℝ) (β : ℝ)
    (L : Fin n → Type) [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
    (lSub uSub : ∀ i, L i → ℝ) :
    (algDD n η β L lSub uSub).nodeLayerSet (Fin.last n) =
      {(algDD n η β L lSub uSub).terminal} := by
  ext u
  rw [DecisionDiagram.mem_nodeLayerSet_iff, Finset.mem_singleton]
  have hiff : ∀ v : AlgDDNode η L lSub uSub, algDDNodeLayer v = Fin.last n ↔ v = .terminal := by
    intro v
    cases v with
    | root =>
        simp only [algDDNodeLayer, Fin.ext_iff, Fin.val_zero, Fin.val_last,
          reduceCtorEq, iff_false]; omega
    | inner k hk s =>
        simp only [algDDNodeLayer, Fin.ext_iff, Fin.val_castSucc, Fin.val_last,
          reduceCtorEq, iff_false]; omega
    | terminal => simp [algDDNodeLayer]
  exact hiff u

/-- Layer `0` of `algDD` has width `1` whenever `0 < n`. -/
theorem algDD_layerWidth_zero {n : ℕ} (hn : 0 < n) (η : Fin n → ℝ → ℝ) (β : ℝ)
    (L : Fin n → Type) [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
    (lSub uSub : ∀ i, L i → ℝ) :
    (algDD n η β L lSub uSub).layerWidth 0 = 1 := by
  rw [DecisionDiagram.layerWidth_def, algDD_nodeLayerSet_zero hn]
  exact Finset.card_singleton _

/-- The terminal layer `Fin.last n` of `algDD` has width `1` whenever `0 < n`. -/
theorem algDD_layerWidth_last {n : ℕ} (hn : 0 < n) (η : Fin n → ℝ → ℝ) (β : ℝ)
    (L : Fin n → Type) [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
    (lSub uSub : ∀ i, L i → ℝ) :
    (algDD n η β L lSub uSub).layerWidth (Fin.last n) = 1 := by
  rw [DecisionDiagram.layerWidth_def, algDD_nodeLayerSet_last hn]
  exact Finset.card_singleton _

/-- Every internal layer `k + 1 < n` of `algDD` has width equal to
`(algDDStateSet ... (k + 1)).card`. -/
theorem algDD_layerWidth_succ_of_lt {n : ℕ} (η : Fin n → ℝ → ℝ) (β : ℝ) (L : Fin n → Type)
    [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] (lSub uSub : ∀ i, L i → ℝ)
    {k : ℕ} (hk : k + 1 < n) :
    (algDD n η β L lSub uSub).layerWidth ⟨k + 1, by omega⟩ =
      (algDDStateSet η L lSub uSub (k + 1)).card := by
  let i : Fin (n + 1) := ⟨k + 1, by omega⟩
  rw [DecisionDiagram.layerWidth_def]
  refine Finset.card_bij (fun (u : AlgDDNode η L lSub uSub) _ ↦ algDDNodeState u)
    (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ h ↦ ?_) (fun s hs ↦ ?_)
  · have hlay : algDDNodeLayer u = i := (DecisionDiagram.mem_nodeLayerSet_iff _).mp hu
    cases u with
    | root => have := congrArg Fin.val hlay; simp [algDDNodeLayer, i] at this
    | terminal =>
        have := congrArg Fin.val hlay
        simp only [algDDNodeLayer, Fin.val_last, i] at this; omega
    | inner k' hk' s =>
        have hval : k'.1 = k + 1 := congrArg Fin.val hlay
        simpa [algDDNodeState, hval] using s.2
  · have hlay₁ : algDDNodeLayer u₁ = i := (DecisionDiagram.mem_nodeLayerSet_iff _).mp hu₁
    have hlay₂ : algDDNodeLayer u₂ = i := (DecisionDiagram.mem_nodeLayerSet_iff _).mp hu₂
    cases u₁ with
    | root => have := congrArg Fin.val hlay₁; simp [algDDNodeLayer, i] at this
    | terminal =>
        have := congrArg Fin.val hlay₁
        simp only [algDDNodeLayer, Fin.val_last, i] at this; omega
    | inner k₁ hk₁ s₁ =>
        cases u₂ with
        | root => have := congrArg Fin.val hlay₂; simp [algDDNodeLayer, i] at this
        | terminal =>
            have := congrArg Fin.val hlay₂
            simp only [algDDNodeLayer, Fin.val_last, i] at this; omega
        | inner k₂ hk₂ s₂ =>
            have hk12 : k₁ = k₂ := Fin.ext (by
              have h1 := congrArg Fin.val hlay₁
              have h2 := congrArg Fin.val hlay₂
              simp only [algDDNodeLayer, Fin.val_castSucc] at h1 h2; omega)
            subst hk12; have hs12 : s₁ = s₂ := Subtype.ext h; subst hs12; rfl
  · let u : (algDD n η β L lSub uSub).Node :=
      AlgDDNode.inner ⟨k + 1, hk⟩ (Nat.succ_pos k) ⟨s, hs⟩
    refine ⟨u, ?_, rfl⟩
    rw [DecisionDiagram.mem_nodeLayerSet_iff]; rfl

/-- For `0 < n` and every `k : Fin n`, layer `k.castSucc` of `algDD` has width equal to
`(algDDStateSet η L lSub uSub k.1).card`. -/
theorem algDD_layerWidth_eq_card_stateSet {n : ℕ} (hn : 0 < n) (η : Fin n → ℝ → ℝ) (β : ℝ)
    (L : Fin n → Type) [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
    (lSub uSub : ∀ i, L i → ℝ) (k : Fin n) :
    (algDD n η β L lSub uSub).layerWidth k.castSucc = (algDDStateSet η L lSub uSub k.1).card := by
  rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
  · have hkf0 : k.castSucc = 0 := Fin.ext hk0
    rw [hkf0, algDD_layerWidth_zero hn, hk0, algDDStateSet_zero, Finset.card_singleton]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
    have hmk : m + 1 < n := by have := k.isLt; omega
    have hkf : k.castSucc = ⟨m + 1, by omega⟩ := Fin.ext (by simp [hm])
    rw [hkf, hm, algDD_layerWidth_succ_of_lt η β L lSub uSub hmk]

/-- Every point in `(algDD ...).solSet hn` has coordinates in `[l i, u i]` whenever every
sub-interval endpoint `lSub i j` and `uSub i j` belongs to `[l i, u i]`. -/
theorem algDD_solSet_subset_boxSet {n : ℕ} (hn : 0 < n) (η : Fin n → ℝ → ℝ) (β : ℝ)
    (L : Fin n → Type) [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
    {l u : Fin n → ℝ} {lSub uSub : ∀ i, L i → ℝ}
    (hl : ∀ i j, l i ≤ lSub i j ∧ lSub i j ≤ u i)
    (hu : ∀ i j, l i ≤ uSub i j ∧ uSub i j ≤ u i) :
    (algDD n η β L lSub uSub).solSet hn ⊆ boxSet l u := by
  rintro x ⟨p, rfl⟩ i
  rw [RTPath.point_apply]
  have hal : (algDD n η β L lSub uSub).arcLayer (p.arc i) = i := p.arcLayer_eq i
  cases ha : p.arc i with
  | step k hk s j isUpper =>
      simp only [algDD, ha] at hal; subst hal
      dsimp [algDD]; split_ifs <;> [exact hu k j; exact hl k j]
  | term hn' s j isUpper hβ =>
      simp only [algDD, ha] at hal; subst hal
      dsimp [algDD]; split_ifs <;> [exact hu _ j; exact hl _ j]

/-- Variant of `algDD_solSet_subset_boxSet` assuming nonempty sub-intervals
`lSub i j ≤ uSub i j` contained in `[l i, u i]`. -/
theorem algDD_solSet_subset_boxSet_of_Icc {n : ℕ} (hn : 0 < n) (η : Fin n → ℝ → ℝ) (β : ℝ)
    (L : Fin n → Type) [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
    {l u : Fin n → ℝ} {lSub uSub : ∀ i, L i → ℝ}
    (hle : ∀ i j, lSub i j ≤ uSub i j)
    (hsub : ∀ i j, Set.Icc (lSub i j) (uSub i j) ⊆ Set.Icc (l i) (u i)) :
    (algDD n η β L lSub uSub).solSet hn ⊆ boxSet l u :=
  algDD_solSet_subset_boxSet hn η β L
    (fun i j ↦ hsub i j ⟨le_rfl, hle i j⟩)
    (fun i j ↦ hsub i j ⟨hle i j, le_rfl⟩)

end AlgDDConstruction

/-! ### 4. State-underestimating relaxations and convex-hull inclusion -/

section PropConvexHull

private lemma fin_sum_split_last {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) :
    (∑ i : Fin (n - 1), f ⟨i.1, by omega⟩) + f ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ =
      ∑ i : Fin n, f i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Fin.sum_univ_castSucc]
  congr 1

/-- A state-underestimating relaxed decision diagram for `(η, β, L, lSub, uSub)`: a layered
decision diagram `dd` equipped with node state values `state` vanishing at `dd.root` such that
every sub-interval step `j : L k` from a node `u` in layer `k` admits lower/upper-endpoint arcs
to a successor `v` with `state v ≤ state u + stateStep (η k) (lSub k j) (uSub k j)` (or to
`dd.terminal` at layer `n - 1` whenever `state u + stateStep ≤ β`). -/
structure StateBoundDD (n : ℕ) (η : Fin n → ℝ → ℝ) (β : ℝ) (L : Fin n → Type)
    (lSub uSub : ∀ i, L i → ℝ) where
  /-- Underlying finite layered decision diagram. -/
  dd : DecisionDiagram n
  /-- Real state value $s(u)$ assigned to each node $u$. -/
  state : dd.Node → ℝ
  /-- Root node state vanishes: $s(r) = 0$. -/
  state_root : state dd.root = 0
  /-- Internal transition invariant for `k.1 + 1 < n`. -/
  step_arcs :
    ∀ (k : Fin n), k.1 + 1 < n → ∀ u : dd.Node, dd.nodeLayer u = k.castSucc → ∀ j : L k,
      ∃ (v : dd.Node) (aL aU : dd.Arc),
        dd.nodeLayer v = k.succ ∧
        state v ≤ state u + stateStep (η k) (lSub k j) (uSub k j) ∧
        dd.arcLayer aL = k ∧ dd.arcLayer aU = k ∧
        dd.tail aL = u ∧ dd.tail aU = u ∧
        dd.head aL = v ∧ dd.head aU = v ∧
        dd.label aL = lSub k j ∧ dd.label aU = uSub k j
  /-- Terminal transition invariant at layer `n - 1` whenever `0 < n`. -/
  term_arcs :
    ∀ (hn : 0 < n) (u : dd.Node),
      dd.nodeLayer u = (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n).castSucc →
      ∀ j : L ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩,
        state u + stateStep (η ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
          (lSub ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ j)
          (uSub ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ j) ≤ β →
        ∃ aL aU : dd.Arc,
          dd.arcLayer aL = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ∧
          dd.arcLayer aU = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ∧
          dd.tail aL = u ∧ dd.tail aU = u ∧
          dd.head aL = dd.terminal ∧ dd.head aU = dd.terminal ∧
          dd.label aL = lSub ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ j ∧
          dd.label aU = uSub ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ j

private lemma algDD_eq_mkLayerNode_of_nodeLayer {n : ℕ} {η : Fin n → ℝ → ℝ} {L : Fin n → Type}
    [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] {lSub uSub : ∀ i, L i → ℝ}
    {k : Fin n} {u : AlgDDNode η L lSub uSub} (hlay : algDDNodeLayer u = k.castSucc) :
    ∃ hs : algDDNodeState u ∈ algDDStateSet η L lSub uSub k.1,
      algDDMkLayerNode k (algDDNodeState u) hs = u := by
  cases u with
  | root =>
      have hk0 : k.1 = 0 := (congrArg Fin.val hlay).symm
      have hs : algDDNodeState (AlgDDNode.root : AlgDDNode η L lSub uSub) ∈
          algDDStateSet η L lSub uSub k.1 := by
        rw [hk0, algDDStateSet_zero]
        simp [algDDNodeState]
      refine ⟨hs, ?_⟩
      rw [algDDMkLayerNode]
      simp [hk0]
  | inner k' hk' s =>
      dsimp only [algDDNodeLayer] at hlay
      have hk_eq : k' = k := Fin.castSucc_injective _ hlay
      subst hk_eq
      refine ⟨s.2, ?_⟩
      simp only [algDDMkLayerNode, hk', ↓reduceDIte, algDDNodeState]
  | terminal =>
      have hval := congrArg Fin.val hlay
      simp only [algDDNodeLayer, Fin.val_last, Fin.val_castSucc] at hval
      have := k.isLt
      omega

/-- Canonical instantiation of `StateBoundDD` on `algDD`. -/
noncomputable def algDDStateBoundDD (n : ℕ) (η : Fin n → ℝ → ℝ) (β : ℝ) (L : Fin n → Type)
    [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] (lSub uSub : ∀ i, L i → ℝ) :
    StateBoundDD n η β L lSub uSub where
  dd := algDD n η β L lSub uSub
  state := algDDNodeState
  state_root := rfl
  step_arcs k hk u hlay j := by
    obtain ⟨hs, hu⟩ := algDD_eq_mkLayerNode_of_nodeLayer hlay
    let s : { r : ℝ // r ∈ algDDStateSet η L lSub uSub k.1 } := ⟨algDDNodeState u, hs⟩
    let v : AlgDDNode η L lSub uSub :=
      .inner ⟨k.1 + 1, hk⟩ (Nat.succ_pos k.1)
        ⟨s.1 + stateStep (η k) (lSub k j) (uSub k j), by
          rw [mem_algDDStateSet_succ_iff k.isLt]
          exact ⟨s.1, s.2, j, rfl⟩⟩
    refine ⟨v, .step k hk s j false, .step k hk s j true, ?_, ?_, rfl, rfl,
      hu, hu, rfl, rfl, rfl, rfl⟩
    · ext; simp [v, algDD, algDDNodeLayer]
    · simp [v, algDDNodeState, s]
  term_arcs hn u hlay j hβ := by
    obtain ⟨hs, hu⟩ := algDD_eq_mkLayerNode_of_nodeLayer hlay
    let s : { r : ℝ // r ∈ algDDStateSet η L lSub uSub (n - 1) } := ⟨algDDNodeState u, hs⟩
    refine ⟨.term hn s j false hβ, .term hn s j true hβ, rfl, rfl, hu, hu, rfl, rfl, rfl, rfl⟩

namespace StateBoundDD

private noncomputable def buildNodeChain {n : ℕ} {η : Fin n → ℝ → ℝ} {β : ℝ} {L : Fin n → Type}
    {lSub uSub : ∀ i, L i → ℝ} (rd : StateBoundDD n η β L lSub uSub)
    (j : ∀ i : Fin n, L i) (sPref : ℕ → ℝ) (hs0 : sPref 0 = 0)
    (hsStep : ∀ (k : Fin n), k.1 + 1 < n →
      sPref k.1 + stateStep (η k) (lSub k (j k)) (uSub k (j k)) = sPref (k.1 + 1)) :
    ∀ (m : ℕ) (hm : m < n),
      { u : rd.dd.Node // rd.dd.nodeLayer u = ⟨m, Nat.lt_succ_of_lt hm⟩ ∧ rd.state u ≤ sPref m }
  | 0, hm => ⟨rd.dd.root, by simp [rd.dd.root_layer], by rw [rd.state_root, hs0]⟩
  | m + 1, hm =>
      let prev := buildNodeChain rd j sPref hs0 hsStep m (Nat.lt_of_succ_lt hm)
      let kf : Fin n := ⟨m, Nat.lt_of_succ_lt hm⟩
      let hstep := rd.step_arcs kf hm prev.1 prev.2.1 (j kf)
      let v := Classical.choose hstep
      let hv := Classical.choose_spec hstep
      ⟨v, by
        rcases hv with ⟨_, _, hlay, _⟩
        rw [hlay]
        ext
        simp [kf], by
        rcases hv with ⟨_, _, _, hle, _⟩
        linarith [hle, prev.2.2, hsStep kf hm]⟩

private lemma path_from_chain {n : ℕ} {η : Fin n → ℝ → ℝ} {β : ℝ} {L : Fin n → Type}
    {lSub uSub : ∀ i, L i → ℝ} (rd : StateBoundDD n η β L lSub uSub) (hn : 0 < n)
    (j : ∀ i : Fin n, L i) (sPref : ℕ → ℝ) (hs0 : sPref 0 = 0)
    (hsStep : ∀ (k : Fin n), k.1 + 1 < n →
      sPref k.1 + stateStep (η k) (lSub k (j k)) (uSub k (j k)) = sPref (k.1 + 1))
    (hlast : sPref (n - 1) +
      stateStep (η ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
        (lSub ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ (j ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩))
        (uSub ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ (j ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)) ≤ β) :
    ∃ (v : Fin (n + 1) → rd.dd.Node) (aL aU : Fin n → rd.dd.Arc),
      v 0 = rd.dd.root ∧ v (Fin.last n) = rd.dd.terminal ∧
      (∀ k, rd.dd.arcLayer (aL k) = k) ∧ (∀ k, rd.dd.arcLayer (aU k) = k) ∧
      (∀ k, rd.dd.tail (aL k) = v k.castSucc) ∧ (∀ k, rd.dd.tail (aU k) = v k.castSucc) ∧
      (∀ k, rd.dd.head (aL k) = v k.succ) ∧ (∀ k, rd.dd.head (aU k) = v k.succ) ∧
      (∀ k, rd.dd.label (aL k) = lSub k (j k)) ∧ (∀ k, rd.dd.label (aU k) = uSub k (j k)) := by
  classical
  let chain := buildNodeChain rd j sPref hs0 hsStep
  let v : Fin (n + 1) → rd.dd.Node := fun m ↦
    if hm : m.1 < n then (chain m.1 hm).1 else rd.dd.terminal
  have hv0 : v 0 = rd.dd.root := by simp only [v, Fin.val_zero, hn, ↓reduceDIte]; rfl
  have hvn : v (Fin.last n) = rd.dd.terminal := by simp [v]
  have hstep_exists : ∀ k : Fin n, ∃ aL aU : rd.dd.Arc,
      rd.dd.arcLayer aL = k ∧ rd.dd.arcLayer aU = k ∧
      rd.dd.tail aL = v k.castSucc ∧ rd.dd.tail aU = v k.castSucc ∧
      rd.dd.head aL = v k.succ ∧ rd.dd.head aU = v k.succ ∧
      rd.dd.label aL = lSub k (j k) ∧ rd.dd.label aU = uSub k (j k) := by
    intro k
    by_cases hk : k.1 + 1 < n
    · have hspec := Classical.choose_spec
        (rd.step_arcs k hk (chain k.1 k.isLt).1 (chain k.1 k.isLt).2.1 (j k))
      rcases hspec with ⟨aL, aU, -, -, h1, h2, h3, h4, h5, h6, h7, h8⟩
      have hchain : (chain (k.1 + 1) hk).1 = Classical.choose
          (rd.step_arcs k hk (chain k.1 k.isLt).1 (chain k.1 k.isLt).2.1 (j k)) := rfl
      refine ⟨aL, aU, h1, h2, ?_, ?_, ?_, ?_, h7, h8⟩
      · simpa [v, k.isLt] using h3
      · simpa [v, k.isLt] using h4
      · simpa [v, Fin.val_succ, hk, hchain] using h5
      · simpa [v, Fin.val_succ, hk, hchain] using h6
    · have hk_eq : k = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
        ext; have := k.isLt; simp; omega
      subst hk_eq
      let klast : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
      have hstate_last : rd.state (chain (n - 1) klast.isLt).1 +
          stateStep (η klast) (lSub klast (j klast)) (uSub klast (j klast)) ≤ β := by
        linarith [(chain (n - 1) klast.isLt).2.2, hlast]
      obtain ⟨aL, aU, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
        rd.term_arcs hn (chain (n - 1) klast.isLt).1 (chain (n - 1) klast.isLt).2.1
          (j klast) hstate_last
      refine ⟨aL, aU, h1, h2, ?_, ?_, ?_, ?_, h7, h8⟩
      · simpa [v, klast, hn] using h3
      · simpa [v, klast, hn] using h4
      · simp only [v, Fin.val_succ]
        split_ifs with hk'
        · exact False.elim (hk hk')
        · exact h5
      · simp only [v, Fin.val_succ]
        split_ifs with hk'
        · exact False.elim (hk hk')
        · exact h6
  let aL : Fin n → rd.dd.Arc := fun k ↦ Classical.choose (hstep_exists k)
  let aU : Fin n → rd.dd.Arc := fun k ↦ Classical.choose (Classical.choose_spec (hstep_exists k))
  have ha_spec : ∀ k,
      rd.dd.arcLayer (aL k) = k ∧ rd.dd.arcLayer (aU k) = k ∧
      rd.dd.tail (aL k) = v k.castSucc ∧ rd.dd.tail (aU k) = v k.castSucc ∧
      rd.dd.head (aL k) = v k.succ ∧ rd.dd.head (aU k) = v k.succ ∧
      rd.dd.label (aL k) = lSub k (j k) ∧ rd.dd.label (aU k) = uSub k (j k) :=
    fun k ↦ Classical.choose_spec (Classical.choose_spec (hstep_exists k))
  exact ⟨v, aL, aU, hv0, hvn,
    fun k ↦ (ha_spec k).1, fun k ↦ (ha_spec k).2.1,
    fun k ↦ (ha_spec k).2.2.1, fun k ↦ (ha_spec k).2.2.2.1,
    fun k ↦ (ha_spec k).2.2.2.2.1, fun k ↦ (ha_spec k).2.2.2.2.2.1,
    fun k ↦ (ha_spec k).2.2.2.2.2.2.1, fun k ↦ (ha_spec k).2.2.2.2.2.2.2⟩

/-- Any sub-interval box `boxSet (fun i ↦ lSub i (j i)) (fun i ↦ uSub i (j i))` whose total
state step sum does not exceed `β` is contained in `convexHull ℝ (rd.dd.solSet hn)`. -/
theorem boxSet_subset_convexHull_of_le {n : ℕ} {η : Fin n → ℝ → ℝ} {β : ℝ} {L : Fin n → Type}
    {lSub uSub : ∀ i, L i → ℝ} (rd : StateBoundDD n η β L lSub uSub) (hn : 0 < n)
    (j : ∀ i : Fin n, L i) (hlu : ∀ i, lSub i (j i) ≤ uSub i (j i))
    (hsum : (∑ i : Fin n, stateStep (η i) (lSub i (j i)) (uSub i (j i))) ≤ β) :
    boxSet (fun i ↦ lSub i (j i)) (fun i ↦ uSub i (j i)) ⊆
      convexHull ℝ (rd.dd.solSet hn) := by
  let sPref : ℕ → ℝ := fun m ↦
    if hm : m ≤ n then
      ∑ i : Fin m, stateStep (η ⟨i.1, lt_of_lt_of_le i.isLt hm⟩)
        (lSub ⟨i.1, lt_of_lt_of_le i.isLt hm⟩ (j ⟨i.1, lt_of_lt_of_le i.isLt hm⟩))
        (uSub ⟨i.1, lt_of_lt_of_le i.isLt hm⟩ (j ⟨i.1, lt_of_lt_of_le i.isLt hm⟩))
    else 0
  have hs0 : sPref 0 = 0 := by simp [sPref]
  have hsStep : ∀ (k : Fin n), k.1 + 1 < n →
      sPref k.1 + stateStep (η k) (lSub k (j k)) (uSub k (j k)) = sPref (k.1 + 1) := by
    intro k hk
    dsimp [sPref]
    split_ifs with h1 h2
    · rw [Fin.sum_univ_castSucc]; simp
    · exact False.elim (h2 hk.le)
    · exact False.elim (h1 k.isLt.le)
    · exact False.elim (h1 k.isLt.le)
  have hlast : sPref (n - 1) +
      stateStep (η ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
        (lSub ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ (j ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩))
        (uSub ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ (j ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)) ≤ β := by
    have hsplit : sPref (n - 1) +
        stateStep (η ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
          (lSub ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ (j ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩))
          (uSub ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ (j ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)) =
        ∑ i : Fin n, stateStep (η i) (lSub i (j i)) (uSub i (j i)) := by
      dsimp [sPref]
      split_ifs with hsub
      · exact fin_sum_split_last hn (fun i ↦ stateStep (η i) (lSub i (j i)) (uSub i (j i)))
      · exact False.elim (hsub (Nat.sub_le n 1))
    linarith
  obtain ⟨v, aL, aU, hv0, hvn, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    path_from_chain rd hn j sPref hs0 hsStep hlast
  exact rd.dd.boxSet_subset_convexHull_solSet_of_nodeSeq hn hlu hv0 hvn h1 h2 h3 h4 h5 h6 h7 h8

/-- Convex-hull relaxation inclusion for any state-underestimating DD `rd : StateBoundDD`:
$\mathrm{conv}(\mathcal{F}) \subseteq \mathrm{conv}(\mathrm{Sol}(\mathcal{D}_{\mathrm{rel}}))$. -/
theorem prop_convexHull {n : ℕ} {η : Fin n → ℝ → ℝ} {β : ℝ} {L : Fin n → Type}
    {lSub uSub : ∀ i, L i → ℝ} (rd : StateBoundDD n η β L lSub uSub) (hn : 0 < n)
    (hη : IsScaleFamily η) (l u : Fin n → ℝ)
    (hcov : ∀ i, Set.Icc (l i) (u i) ⊆ ⋃ j : L i, Set.Icc (lSub i j) (uSub i j)) :
    convexHull ℝ (feasibleSet l u η β) ⊆ convexHull ℝ (rd.dd.solSet hn) := by
  refine convexHull_min (fun x ⟨hxbox, hxeta⟩ ↦ ?_) (convex_convexHull ℝ _)
  have hmem : ∀ i : Fin n, ∃ j : L i, x i ∈ Set.Icc (lSub i j) (uSub i j) := fun i ↦ by
    simpa [Set.mem_iUnion] using hcov i (hxbox i)
  choose j hj using hmem
  have hlu : ∀ i, lSub i (j i) ≤ uSub i (j i) := fun i ↦ (hj i).1.trans (hj i).2
  have hsum : (∑ i : Fin n, stateStep (η i) (lSub i (j i)) (uSub i (j i))) ≤ β := by
    calc ∑ i : Fin n, stateStep (η i) (lSub i (j i)) (uSub i (j i))
        ≤ ∑ i : Fin n, η i (x i) :=
          Finset.sum_le_sum fun i _ ↦ stateStep_le_of_mem_Icc (hη i) (hj i)
      _ = scaleEval η x := rfl
      _ ≤ β := hxeta
  exact rd.boxSet_subset_convexHull_of_le hn j hlu hsum (fun i ↦ hj i)

end StateBoundDD

/-- Convex-hull relaxation theorem for the top-down decision diagram `algDD`: for any scale
family `η` and coordinatewise sub-interval covers of `[l i, u i]`, the convex hull of
`feasibleSet l u η β` is contained in `convexHull ℝ ((algDD n η β L lSub uSub).solSet hn)`. -/
theorem prop_convexHull {n : ℕ} (hn : 0 < n) {η : Fin n → ℝ → ℝ} (hη : IsScaleFamily η)
    (l u : Fin n → ℝ) (β : ℝ) (L : Fin n → Type) [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
    (lSub uSub : ∀ i, L i → ℝ)
    (hcov : ∀ i, Set.Icc (l i) (u i) ⊆ ⋃ j : L i, Set.Icc (lSub i j) (uSub i j)) :
    convexHull ℝ (feasibleSet l u η β) ⊆ convexHull ℝ ((algDD n η β L lSub uSub).solSet hn) :=
  (algDDStateBoundDD n η β L lSub uSub).prop_convexHull hn hη l u hcov

/-- Every feasible point belongs to `convexHull ℝ ((algDD n η β L lSub uSub).solSet hn)` when
the coordinatewise sub-intervals cover `[l i, u i]`. -/
theorem feasibleSet_subset_convexHull_algDD {n : ℕ} (hn : 0 < n) {η : Fin n → ℝ → ℝ}
    (hη : IsScaleFamily η) (l u : Fin n → ℝ) (β : ℝ) (L : Fin n → Type)
    [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] (lSub uSub : ∀ i, L i → ℝ)
    (hcov : ∀ i, Set.Icc (l i) (u i) ⊆ ⋃ j : L i, Set.Icc (lSub i j) (uSub i j)) :
    feasibleSet l u η β ⊆ convexHull ℝ ((algDD n η β L lSub uSub).solSet hn) :=
  (subset_convexHull ℝ _).trans (prop_convexHull hn hη l u β L lSub uSub hcov)

/-- Exact domain-partitioning form of the convex-hull relaxation theorem matching
$\bigcup_{j \in L_i} [l^i_j, u^i_j] = [l^i, u^i]$. -/
theorem prop_convexHull_of_eq {n : ℕ} (hn : 0 < n) {η : Fin n → ℝ → ℝ} (hη : IsScaleFamily η)
    (l u : Fin n → ℝ) (β : ℝ) (L : Fin n → Type) [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
    (lSub uSub : ∀ i, L i → ℝ)
    (hcov : ∀ i, (⋃ j : L i, Set.Icc (lSub i j) (uSub i j)) = Set.Icc (l i) (u i)) :
    convexHull ℝ (feasibleSet l u η β) ⊆ convexHull ℝ ((algDD n η β L lSub uSub).solSet hn) :=
  prop_convexHull hn hη l u β L lSub uSub (fun i ↦ (hcov i).symm.subset)

end PropConvexHull

/-! ### 5. Width control and node-merging relaxations -/

section RemarkRelaxedDD

/-- Each internal node layer `k + 1 < n` of `algDD` has cardinality bounded by the previous layer
width times `Fintype.card (L k)`. -/
theorem algDD_layerWidth_succ_le_mul {n : ℕ} (hn : 0 < n) (η : Fin n → ℝ → ℝ) (β : ℝ)
    (L : Fin n → Type) [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
    (lSub uSub : ∀ i, L i → ℝ) (k : Fin n) (hk : k.1 + 1 < n) :
    (algDD n η β L lSub uSub).layerWidth ⟨k.1 + 1, by omega⟩ ≤
      (algDD n η β L lSub uSub).layerWidth k.castSucc * Fintype.card (L k) := by
  rw [algDD_layerWidth_succ_of_lt η β L lSub uSub hk,
    algDD_layerWidth_eq_card_stateSet hn η β L lSub uSub k,
    algDDStateSet_succ η L lSub uSub k.isLt]
  refine (Finset.card_biUnion_le).trans ?_
  calc ∑ _s ∈ algDDStateSet η L lSub uSub k.1,
        (Finset.univ.image fun j : L k ↦
          _s + stateStep (η k) (lSub k j) (uSub k j)).card
      ≤ ∑ _s ∈ algDDStateSet η L lSub uSub k.1, Fintype.card (L k) := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          exact Finset.card_image_le.trans (by rw [Finset.card_univ])
    _ = (algDDStateSet η L lSub uSub k.1).card * Fintype.card (L k) := by
          rw [Finset.sum_const, smul_eq_mul]

/-- If layer `k` uses a single partition sub-interval (`|L_k| = 1`), then layer `k + 1` of
`algDD` has width at most that of layer `k`. -/
theorem algDD_layerWidth_succ_le_of_card_one {n : ℕ} (hn : 0 < n) (η : Fin n → ℝ → ℝ) (β : ℝ)
    (L : Fin n → Type) [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
    (lSub uSub : ∀ i, L i → ℝ) (k : Fin n) (hk : k.1 + 1 < n)
    (hcard : Fintype.card (L k) = 1) :
    (algDD n η β L lSub uSub).layerWidth ⟨k.1 + 1, by omega⟩ ≤
      (algDD n η β L lSub uSub).layerWidth k.castSucc := by
  simpa [hcard] using algDD_layerWidth_succ_le_mul hn η β L lSub uSub k hk

/-- Width-limit preservation: if `algDD` has width at most `W` in layer `k` and `|L_k| = 1`, then
layer `k + 1` also has width at most `W`. -/
theorem algDD_layerWidth_succ_le_of_le {n : ℕ} (hn : 0 < n) (η : Fin n → ℝ → ℝ) (β : ℝ)
    (L : Fin n → Type) [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
    (lSub uSub : ∀ i, L i → ℝ) (k : Fin n) (hk : k.1 + 1 < n) {W : ℕ}
    (hW : (algDD n η β L lSub uSub).layerWidth k.castSucc ≤ W)
    (hcard : Fintype.card (L k) = 1) :
    (algDD n η β L lSub uSub).layerWidth ⟨k.1 + 1, by omega⟩ ≤ W :=
  (algDD_layerWidth_succ_le_of_card_one hn η β L lSub uSub k hk hcard).trans hW

namespace StateBoundDD

/-- Every point in `(algDD n η β L lSub uSub).solSet hn` is preserved in `rd.dd.solSet hn` for
any state-underestimating relaxation `rd : StateBoundDD n η β L lSub uSub`. -/
theorem algDD_solSet_subset {n : ℕ} {η : Fin n → ℝ → ℝ} {β : ℝ} {L : Fin n → Type}
    [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] {lSub uSub : ∀ i, L i → ℝ}
    (rd : StateBoundDD n η β L lSub uSub) (hn : 0 < n) :
    (algDD n η β L lSub uSub).solSet hn ⊆ rd.dd.solSet hn := by
  classical
  rintro x ⟨p, rfl⟩
  have harc_info : ∀ k : Fin n, ∃ (j : L k) (isUpper : Bool),
      (algDD n η β L lSub uSub).label (p.arc k) = (if isUpper then uSub k j else lSub k j) ∧
      (∀ (hk : k.1 + 1 < n), algDDNodeState (p.node k.succ) =
        algDDNodeState (p.node k.castSucc) + stateStep (η k) (lSub k j) (uSub k j)) ∧
      (¬ k.1 + 1 < n →
        algDDNodeState (p.node k.castSucc) + stateStep (η k) (lSub k j) (uSub k j) ≤ β) := by
    intro k
    have hal := p.arcLayer_eq k
    have htail := (p.node_castSucc k).symm
    have hhead := (p.node_succ k).symm
    cases ha : p.arc k with
    | step k' hk' s j isUpper =>
        simp only [algDD, ha] at hal; subst hal
        refine ⟨j, isUpper, rfl, fun _ ↦ ?_, fun hnot ↦ False.elim (hnot hk')⟩
        rw [← hhead, ← htail, ha]; simp only [algDD, algDDNodeState_mkLayerNode]; rfl
    | term hn' s j isUpper hβ =>
        simp only [algDD, ha] at hal; subst hal
        refine ⟨j, isUpper, rfl, fun hk' ↦ ?_, fun _ ↦ ?_⟩
        · have := Nat.sub_lt hn' zero_lt_one; simp at hk'; omega
        · rw [← htail, ha]; simpa [algDD, algDDNodeState_mkLayerNode] using hβ
  choose j b hlab hstep_eq hterm_le using harc_info
  let sPref : ℕ → ℝ := fun m ↦
    if hm : m < n then algDDNodeState (p.node ⟨m, Nat.lt_succ_of_lt hm⟩) else 0
  have hs0 : sPref 0 = 0 := by
    have hp0 : sPref 0 = algDDNodeState (p.node 0) := by simp only [sPref, hn, ↓reduceDIte]; rfl
    rw [hp0, p.node_zero]; rfl
  have hsStep : ∀ (k : Fin n), k.1 + 1 < n →
      sPref k.1 + stateStep (η k) (lSub k (j k)) (uSub k (j k)) = sPref (k.1 + 1) := fun k hk ↦ by
    simp only [sPref, k.isLt, hk, ↓reduceDIte]; exact (hstep_eq k hk).symm
  have hlast : sPref (n - 1) +
      stateStep (η ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
        (lSub ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ (j ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩))
        (uSub ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ (j ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)) ≤ β := by
    have hlt := Nat.sub_lt hn zero_lt_one
    have hs_eq : sPref (n - 1) = algDDNodeState (p.node (⟨n - 1, hlt⟩ : Fin n).castSucc) := by
      simp only [sPref, hlt, ↓reduceDIte]; rfl
    rw [hs_eq]; exact hterm_le ⟨n - 1, hlt⟩ (by simp; omega)
  obtain ⟨v, aL, aU, hv0, hvn, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    path_from_chain rd hn j sPref hs0 hsStep hlast
  let a : Fin n → rd.dd.Arc := fun k ↦ if b k then aU k else aL k
  have hal : ∀ k, rd.dd.arcLayer (a k) = k := fun k ↦ by dsimp [a]; split_ifs <;> simp [h1, h2]
  have htail : ∀ k, rd.dd.tail (a k) = v k.castSucc := fun k ↦ by
    dsimp [a]; split_ifs <;> simp [h3, h4]
  have hhead : ∀ k, rd.dd.head (a k) = v k.succ := fun k ↦ by dsimp [a]; split_ifs <;> simp [h5, h6]
  refine ⟨RTPath.ofNodeSeq hv0 hvn hal htail hhead, ?_⟩
  ext k; rw [RTPath.ofNodeSeq_point, RTPath.point_apply, hlab k]; dsimp [a]
  split_ifs <;> simp [h7, h8]

end StateBoundDD

end RemarkRelaxedDD

end Papers.arxiv_2505_03899
