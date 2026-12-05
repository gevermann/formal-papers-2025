module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkatesan Guruswami, Xin Lyu, Weiqiang
   Yuan, "Cell-Probe Lower Bounds via Semi-Random CSP Refutation: Simplified and the
   Odd-Locality Case", arXiv:2507.22265, https://arxiv.org/abs/2507.22265. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.CellProbe.Defs
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Probability.Fooling
public import CslibFrontier.Probability.SmallBias
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for arXiv:2507.22265

Defines the core mathematical objects from Guruswami, Lyu, and Yuan,
*Cell-Probe Lower Bounds via Semi-Random CSP Refutation: Simplified and the Odd-Locality Case*
(`arXiv:2507.22265`):

- Relative Hamming distance and sign correlation on Boolean strings (`main.tex:86`, `339`).
- Adaptive decision trees over general alphabets `α^n`, multi-output `NC^0_t` circuits, and
  static cell-probe / bit-probe data structures (`main.tex:97`, `128-132`, `197`).
- `k`-uniform multi-hypergraphs and unweighted/weighted `k`-XOR schemes and instances
  (Definitions 2.1–2.2, `main.tex:289-306`).
- Pseudorandom distribution predicates over general and Boolean alphabets (Definitions 3.1–3.4,
  `main.tex:388-401`), connected directly to `Cslib.BitString.IsSmallBias`,
  `Cslib.BitString.IsKWiseSmallBias`, and `Cslib.BitString.IsKWiseIndependent`.
-/

public section

namespace Papers.arxiv_2507_22265

open Finset Cslib Cslib.BitString Cslib.Probability.PMF
open scoped BigOperators

/-! ### Relative Hamming Distance and Sign Correlation -/

/-- Relative Hamming distance `Δ(x, y) = (1 / m) ∑ i, 1{x i ≠ y i}` between two length-`m`
Boolean strings (`main.tex:86`). -/
noncomputable def relHammingDist {m : ℕ} (x y : Fin m → Bool) : ℝ :=
  (#({i : Fin m | x i ≠ y i} : Finset (Fin m)) : ℝ) / m

/-- Normalized sign correlation `⟨x, y⟩ = (1 / m) ∑ i, signVal (x i) * signVal (y i)` between two
length-`m` Boolean strings (`main.tex:339`). -/
noncomputable def signCorr {m : ℕ} (x y : Fin m → Bool) : ℝ :=
  (∑ i : Fin m, signVal (x i) * signVal (y i)) / m

/-- Expansion of `signCorr` as the average product of sign values. -/
theorem signCorr_eq_sum_div {m : ℕ} (x y : Fin m → Bool) :
    signCorr x y = (∑ i : Fin m, signVal (x i) * signVal (y i)) / m := by
  rfl

/-- Relative Hamming distance is nonnegative. -/
theorem relHammingDist_nonneg {m : ℕ} (x y : Fin m → Bool) : 0 ≤ relHammingDist x y := by
  unfold relHammingDist
  positivity

/-- Relative Hamming distance is at most `1`. -/
theorem relHammingDist_le_one {m : ℕ} (x y : Fin m → Bool) : relHammingDist x y ≤ 1 := by
  unfold relHammingDist
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [div_le_one (by exact_mod_cast hm)]
    exact_mod_cast (card_filter_le (univ : Finset (Fin m)) _).trans_eq (by simp)

/-- Relative Hamming distance of a string to itself is zero. -/
@[simp]
theorem relHammingDist_self {m : ℕ} (x : Fin m → Bool) : relHammingDist x x = 0 := by
  simp [relHammingDist]

/-- Relative Hamming distance is symmetric. -/
theorem relHammingDist_comm {m : ℕ} (x y : Fin m → Bool) :
    relHammingDist x y = relHammingDist y x := by
  unfold relHammingDist
  have hcard : #({i : Fin m | x i ≠ y i} : Finset (Fin m)) =
      #({i : Fin m | y i ≠ x i} : Finset (Fin m)) := by
    congr 1
    ext i
    simp [ne_comm]
  rw [hcard]

/-- Sign correlation equals `1 - 2 * Δ(x, y)` whenever `0 < m` (`main.tex:339`). -/
theorem signCorr_eq_one_sub_two_mul_relHammingDist {m : ℕ} (hm : 0 < m)
    (x y : Fin m → Bool) : signCorr x y = 1 - 2 * relHammingDist x y := by
  unfold signCorr relHammingDist
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hterm : ∀ i : Fin m,
      signVal (x i) * signVal (y i) = 1 - 2 * (if x i ≠ y i then (1 : ℝ) else 0) := by
    intro i
    rw [signVal_mul_signVal]
    by_cases h : x i = y i
    · simp [h]
    · simp [h]; norm_num
  simp_rw [hterm]
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    ← mul_sum, sum_boole, sub_div, div_self hmR.ne', mul_div_assoc]

/-- `Δ(x, y) = 0` if and only if `x = y` when `0 < m`. -/
theorem relHammingDist_eq_zero_iff {m : ℕ} (hm : 0 < m) {x y : Fin m → Bool} :
    relHammingDist x y = 0 ↔ x = y := by
  unfold relHammingDist
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [div_eq_zero_iff]
  constructor
  · intro h
    rcases h with hcard | hzero
    · have h0 : #({i : Fin m | x i ≠ y i} : Finset (Fin m)) = 0 := by exact_mod_cast hcard
      rw [card_eq_zero, filter_eq_empty_iff] at h0
      funext i
      by_contra hne
      exact h0 (mem_univ i) hne
    · exact absurd hzero hmR
  · rintro rfl
    left
    simp

/-- Sign correlation equals `1` if and only if `x = y` when `0 < m`. -/
theorem signCorr_eq_one_iff {m : ℕ} (hm : 0 < m) {x y : Fin m → Bool} :
    signCorr x y = 1 ↔ x = y := by
  rw [signCorr_eq_one_sub_two_mul_relHammingDist hm]
  constructor
  · intro h
    exact (relHammingDist_eq_zero_iff hm).mp (by linarith)
  · rintro rfl
    simp

/-- Lower bound on relative Hamming distance from an upper bound on sign correlation. -/
theorem half_sub_le_relHammingDist_of_signCorr_le {m : ℕ} (hm : 0 < m) {x y : Fin m → Bool}
    {ε : ℝ} (h : signCorr x y ≤ 2 * ε) : 1 / 2 - ε ≤ relHammingDist x y := by
  rw [signCorr_eq_one_sub_two_mul_relHammingDist hm] at h
  linarith

/-- Sign correlation is at least `2 * ε` when relative Hamming distance is at most `1/2 - ε`. -/
theorem two_mul_le_signCorr_of_relHammingDist_le {m : ℕ} (hm : 0 < m) {x y : Fin m → Bool}
    {ε : ℝ} (h : relHammingDist x y ≤ 1 / 2 - ε) : 2 * ε ≤ signCorr x y := by
  rw [signCorr_eq_one_sub_two_mul_relHammingDist hm]
  linarith

/-! ### Adaptive Decision Trees over General Alphabets, `NC^0_t` Circuits, and Cell-Probe DS -/

/-- An adaptive decision tree over `n` cells storing symbols from an alphabet `α`, returning
values in `β` (`main.tex:97`, `129`). -/
inductive WordDecisionTree (n : ℕ) (α : Type*) (β : Type*) where
  /-- Output a constant value without further queries. -/
  | leaf (val : β) : WordDecisionTree n α β
  /-- Query cell `coord` and branch on its symbol in `α`. -/
  | node (coord : Fin n) (branch : α → WordDecisionTree n α β) : WordDecisionTree n α β

namespace WordDecisionTree

variable {n : ℕ} {α β : Type*}

/-- Evaluate a `WordDecisionTree` on an input array `x : Fin n → α`. -/
def eval : WordDecisionTree n α β → (Fin n → α) → β
  | leaf v, _ => v
  | node j br, x => (br (x j)).eval x

/-- Evaluation on a leaf. -/
@[simp]
theorem eval_leaf (v : β) (x : Fin n → α) : (leaf v : WordDecisionTree n α β).eval x = v := by
  rfl

/-- Evaluation on an internal query node. -/
@[simp]
theorem eval_node (j : Fin n) (br : α → WordDecisionTree n α β) (x : Fin n → α) :
    (node j br).eval x = (br (x j)).eval x := by
  rfl

/-- Predicate that a `WordDecisionTree` has query depth at most `d`. -/
def HasDepthLe : ℕ → WordDecisionTree n α β → Prop
  | _, leaf _ => True
  | 0, node _ _ => False
  | d + 1, node _ br => ∀ σ, (br σ).HasDepthLe d

/-- Every leaf has depth at most any `d`. -/
@[simp]
theorem hasDepthLe_leaf (d : ℕ) (v : β) : (leaf v : WordDecisionTree n α β).HasDepthLe d := by
  simp [HasDepthLe]

/-- An internal query node cannot have depth `0`. -/
@[simp]
theorem hasDepthLe_node_zero (j : Fin n) (br : α → WordDecisionTree n α β) :
    ¬(node j br).HasDepthLe 0 := by
  intro h
  exact h

/-- Depth bound characterization for an internal node at positive depth. -/
theorem hasDepthLe_node_succ (d : ℕ) (j : Fin n) (br : α → WordDecisionTree n α β) :
    (node j br).HasDepthLe (d + 1) ↔ ∀ σ, (br σ).HasDepthLe d := by
  rfl

/-- Monotonicity of `HasDepthLe`. -/
theorem HasDepthLe.mono {d₁ d₂ : ℕ} {T : WordDecisionTree n α β}
    (h : T.HasDepthLe d₁) (hd : d₁ ≤ d₂) : T.HasDepthLe d₂ := by
  induction T generalizing d₁ d₂ with
  | leaf v => exact hasDepthLe_leaf d₂ v
  | node j br ih =>
    cases d₁ with
    | zero => exact False.elim h
    | succ d₁ =>
      cases d₂ with
      | zero => omega
      | succ d₂ => exact fun σ ↦ ih σ (h σ) (Nat.le_of_succ_le_succ hd)

/-- Convert a Boolean `Cslib.DecisionTree (Fin n) β` into a `WordDecisionTree n Bool β`. -/
def ofBoolDecisionTree : DecisionTree (Fin n) β → WordDecisionTree n Bool β
  | .leaf v => leaf v
  | .node j t₀ t₁ => node j (fun b ↦ if b then ofBoolDecisionTree t₁ else ofBoolDecisionTree t₀)

/-- `ofBoolDecisionTree` preserves evaluation. -/
@[simp]
theorem eval_ofBoolDecisionTree (T : DecisionTree (Fin n) β) (x : Fin n → Bool) :
    (ofBoolDecisionTree T).eval x = T.eval x := by
  induction T with
  | leaf v => rfl
  | node j t₀ t₁ ih₀ ih₁ =>
    cases hx : x j <;> simp [ofBoolDecisionTree, hx, ih₀, ih₁]

/-- `ofBoolDecisionTree` preserves depth bounds. -/
theorem hasDepthLe_ofBoolDecisionTree (T : DecisionTree (Fin n) β) :
    (ofBoolDecisionTree T).HasDepthLe T.depth := by
  induction T with
  | leaf v => trivial
  | node j t₀ t₁ ih₀ ih₁ =>
    intro b
    cases b with
    | false => exact ih₀.mono (le_max_left _ _)
    | true => exact ih₁.mono (le_max_right _ _)

/-- Convert a `WordDecisionTree n Bool β` back to a `Cslib.DecisionTree (Fin n) β`. -/
def toBoolDecisionTree : WordDecisionTree n Bool β → DecisionTree (Fin n) β
  | leaf v => .leaf v
  | node j br => .node j (br false).toBoolDecisionTree (br true).toBoolDecisionTree

/-- `toBoolDecisionTree` preserves evaluation. -/
@[simp]
theorem eval_toBoolDecisionTree (T : WordDecisionTree n Bool β) (x : Fin n → Bool) :
    T.toBoolDecisionTree.eval x = T.eval x := by
  induction T with
  | leaf v => rfl
  | node j br ih =>
    cases hx : x j <;> simp [toBoolDecisionTree, hx, ih]

/-- Depth bound for `toBoolDecisionTree`. -/
theorem depth_toBoolDecisionTree_le {d : ℕ} {T : WordDecisionTree n Bool β}
    (h : T.HasDepthLe d) : T.toBoolDecisionTree.depth ≤ d := by
  induction T generalizing d with
  | leaf v => simp [toBoolDecisionTree]
  | node j br ih =>
    cases d with
    | zero => exact False.elim h
    | succ d =>
      simp only [toBoolDecisionTree, DecisionTree.depth_node]
      exact Nat.succ_le_succ (max_le (ih false (h false)) (ih true (h true)))

/-- Relabel cell symbols along an equivalence `e : α' ≃ α`. -/
def comapAlphabet {α' : Type*} (e : α' ≃ α) :
    WordDecisionTree n α β → WordDecisionTree n α' β
  | leaf v => leaf v
  | node j br => node j (fun σ' ↦ (br (e σ')).comapAlphabet e)

/-- `comapAlphabet` preserves evaluation. -/
@[simp]
theorem eval_comapAlphabet {α' : Type*} (e : α' ≃ α) (T : WordDecisionTree n α β)
    (x : Fin n → α') : (T.comapAlphabet e).eval x = T.eval (fun j ↦ e (x j)) := by
  induction T with
  | leaf v => rfl
  | node j br ih => simp [comapAlphabet, ih]

/-- `comapAlphabet` preserves depth bounds. -/
theorem hasDepthLe_comapAlphabet {α' : Type*} (e : α' ≃ α) {d : ℕ}
    {T : WordDecisionTree n α β} (h : T.HasDepthLe d) : (T.comapAlphabet e).HasDepthLe d := by
  induction T generalizing d with
  | leaf v => exact hasDepthLe_leaf d v
  | node j br ih =>
    cases d with
    | zero => exact False.elim h
    | succ d => exact fun σ' ↦ ih (e σ') (h (e σ'))

end WordDecisionTree

/-- A multi-output `t`-query adaptive decision-tree circuit `C : α^n → {0,1}^m`
(`main.tex:97`). -/
@[ext]
structure AdaptiveDTCircuit (t n m : ℕ) (α : Type*) where
  /-- Decision tree computing output bit `i`. -/
  tree : Fin m → WordDecisionTree n α Bool
  /-- Each output tree makes at most `t` adaptive queries. -/
  depth_le : ∀ i, (tree i).HasDepthLe t

/-- Evaluate an `AdaptiveDTCircuit` on an input `x : Fin n → α`. -/
def AdaptiveDTCircuit.eval {t n m : ℕ} {α : Type*} (C : AdaptiveDTCircuit t n m α)
    (x : Fin n → α) : Fin m → Bool :=
  fun i ↦ (C.tree i).eval x

/-- Coordinatewise evaluation of an `AdaptiveDTCircuit`. -/
@[simp]
theorem AdaptiveDTCircuit.eval_apply {t n m : ℕ} {α : Type*} (C : AdaptiveDTCircuit t n m α)
    (x : Fin n → α) (i : Fin m) : C.eval x i = (C.tree i).eval x := by
  rfl

/-- A multi-output `NC^0_t` (nonadaptive `t`-local) Boolean circuit `C : {0,1}^n → {0,1}^m`
where each output bit depends on at most `t` input bits (`main.tex:197`, `670`). -/
@[ext]
structure NC0Circuit (t n m : ℕ) where
  /-- Indices of the `t` input bits queried by output `i`. -/
  vars : Fin m → Fin t → Fin n
  /-- Local `t`-ary Boolean predicate computing output `i`. -/
  pred : Fin m → (Fin t → Bool) → Bool

/-- Evaluate an `NC0Circuit` on a Boolean input `x : Fin n → Bool`. -/
def NC0Circuit.eval {t n m : ℕ} (C : NC0Circuit t n m) (x : Fin n → Bool) : Fin m → Bool :=
  fun i ↦ C.pred i (fun j ↦ x (C.vars i j))

/-- Coordinatewise evaluation of an `NC0Circuit`. -/
@[simp]
theorem NC0Circuit.eval_apply {t n m : ℕ} (C : NC0Circuit t n m) (x : Fin n → Bool) (i : Fin m) :
    C.eval x i = C.pred i (fun j ↦ x (C.vars i j)) := by
  rfl

/-- A static cell-probe data structure solving `f : Fin N → Fin m → Bool` with space `S`,
adaptive query time `t`, and word length `w` (`main.tex:128-132`). Uses the canonical
`Cslib.CellProbe.Mem S w := Fin S → Fin (2 ^ w)` memory model. -/
@[ext]
structure StaticCellProbeDS {N m : ℕ} (f : Fin N → Fin m → Bool) (S t w : ℕ) where
  /-- Initialization map encoding row `i` into `S` cells of `w`-bit words. -/
  init : Fin N → Cslib.CellProbe.Mem S w
  /-- Query algorithm answering coordinate `j` with at most `t` adaptive cell probes. -/
  query : AdaptiveDTCircuit t S m (Fin (2 ^ w))
  /-- Correctness on all rows and queries. -/
  correct : ∀ i j, query.eval (init i) j = f i j

/-- A static nonadaptive bit-probe data structure solving `f : Fin N → Fin m → Bool` with
space `S` and query time `t` (`main.tex:159`, `173`). -/
@[ext]
structure StaticNonAdaptiveBitProbeDS {N m : ℕ} (f : Fin N → Fin m → Bool) (S t : ℕ) where
  /-- Initialization map encoding row `i` into `S` bits. -/
  init : Fin N → Fin S → Bool
  /-- Nonadaptive `t`-local query circuit. -/
  query : NC0Circuit t S m
  /-- Correctness on all rows and queries. -/
  correct : ∀ i j, query.eval (init i) j = f i j

/-- A static adaptive bit-probe data structure solving `f : Fin N → Fin m → Bool` with
space `S` and query time `t` (`main.tex:159`, `162`). -/
@[ext]
structure StaticAdaptiveBitProbeDS {N m : ℕ} (f : Fin N → Fin m → Bool) (S t : ℕ) where
  /-- Initialization map encoding row `i` into `S` bits. -/
  init : Fin N → Fin S → Bool
  /-- Adaptive `t`-query decision-tree query circuit. -/
  query : AdaptiveDTCircuit t S m Bool
  /-- Correctness on all rows and queries. -/
  correct : ∀ i j, query.eval (init i) j = f i j

/-! ### `k`-Uniform Multi-Hypergraphs and `k`-XOR Schemes / Instances -/

/-- A `k`-uniform multi-hypergraph `H` on vertex set `Fin n` with `m` indexed hyperedges
(`main.tex:289`). Parallel edges are naturally represented by distinct indices `c : Fin m`
sharing the same vertex subset `edges c`. -/
@[ext]
structure UniformMultiHypergraph (k n m : ℕ) where
  /-- Vertex subset `e_c` of hyperedge `c`. -/
  edges : Fin m → Finset (Fin n)
  /-- Every hyperedge has cardinality `k`. -/
  card_eq : ∀ c, (edges c).card = k

/-- A weighted `k`-XOR scheme on `n` variables with `m` constraints (`main.tex:302-306`).
Setting `weights := fun _ ↦ 1` recovers an unweighted `k`-XOR scheme (Definition 2.2). -/
@[ext]
structure WeightedKXORScheme (k n m : ℕ) where
  /-- Underlying `k`-uniform multi-hypergraph. -/
  hypergraph : UniformMultiHypergraph k n m
  /-- Deterministic real constraint weights in `[-1, 1]`. -/
  weights : Fin m → ℝ
  /-- All constraint weights have magnitude at most `1`. -/
  abs_weight_le_one : ∀ c, |weights c| ≤ 1

/-- Construct an unweighted `k`-XOR scheme from a `k`-uniform multi-hypergraph
(Definition 2.2, `main.tex:302-304`). -/
def UniformMultiHypergraph.toKXORScheme {k n m : ℕ}
    (H : UniformMultiHypergraph k n m) : WeightedKXORScheme k n m where
  hypergraph := H
  weights := fun _ ↦ 1
  abs_weight_le_one := fun _ ↦ by norm_num

/-- Evaluate the weighted `k`-XOR instance `ψ_{H, w ⊙ b}(x) = (1 / m) ∑_c w_c b_c x_{e_c}`
(Definition 2.1, `main.tex:293-298`, `306`). -/
noncomputable def WeightedKXORScheme.eval {k n m : ℕ} (ψ : WeightedKXORScheme k n m)
    (b : Fin m → Bool) (x : Fin n → Bool) : ℝ :=
  (∑ c : Fin m, ψ.weights c * signVal (b c) * chi ℝ (ψ.hypergraph.edges c) x) / m

/-- Explicit sum formula for `WeightedKXORScheme.eval`. -/
theorem WeightedKXORScheme.eval_eq_sum_div {k n m : ℕ} (ψ : WeightedKXORScheme k n m)
    (b : Fin m → Bool) (x : Fin n → Bool) :
    ψ.eval b x = (∑ c : Fin m, ψ.weights c * signVal (b c) * chi ℝ (ψ.hypergraph.edges c) x) / m :=
  by rfl

/-- Hypergraph of `UniformMultiHypergraph.toKXORScheme`. -/
@[simp]
theorem UniformMultiHypergraph.toKXORScheme_hypergraph {k n m : ℕ}
    (H : UniformMultiHypergraph k n m) : H.toKXORScheme.hypergraph = H := by
  rfl

/-- Constant unit weights of `UniformMultiHypergraph.toKXORScheme`. -/
@[simp]
theorem UniformMultiHypergraph.toKXORScheme_weights {k n m : ℕ}
    (H : UniformMultiHypergraph k n m) (c : Fin m) : H.toKXORScheme.weights c = 1 := by
  rfl

/-- Evaluate an unweighted `k`-XOR instance `ψ_{H, b}(x)` (Definition 2.1, `main.tex:294`). -/
noncomputable def UniformMultiHypergraph.xorEval {k n m : ℕ} (H : UniformMultiHypergraph k n m)
    (b : Fin m → Bool) (x : Fin n → Bool) : ℝ :=
  H.toKXORScheme.eval b x

/-- Characterization of `UniformMultiHypergraph.xorEval` via `toKXORScheme.eval`. -/
theorem UniformMultiHypergraph.xorEval_eq {k n m : ℕ} (H : UniformMultiHypergraph k n m)
    (b : Fin m → Bool) (x : Fin n → Bool) : H.xorEval b x = H.toKXORScheme.eval b x := by
  rfl

/-- The value `val(ψ_{H, w ⊙ b}) = max_{x ∈ {±1}^n} |ψ_{H, w ⊙ b}(x)|` of a weighted `k`-XOR
instance (Definition 2.1, `main.tex:296`). -/
noncomputable def WeightedKXORScheme.val {k n m : ℕ} (ψ : WeightedKXORScheme k n m)
    (b : Fin m → Bool) : ℝ :=
  (univ : Finset (Fin n → Bool)).sup' univ_nonempty (fun x ↦ |ψ.eval b x|)

/-- The value `val(ψ_{H, b})` of an unweighted `k`-XOR instance (Definition 2.1). -/
noncomputable def UniformMultiHypergraph.xorVal {k n m : ℕ}
    (H : UniformMultiHypergraph k n m) (b : Fin m → Bool) : ℝ :=
  H.toKXORScheme.val b

/-- Characterization of `UniformMultiHypergraph.xorVal` via `toKXORScheme.val`. -/
theorem UniformMultiHypergraph.xorVal_eq {k n m : ℕ} (H : UniformMultiHypergraph k n m)
    (b : Fin m → Bool) : H.xorVal b = H.toKXORScheme.val b := by
  rfl

/-- Every assignment satisfies `|ψ.eval b x| ≤ ψ.val b`. -/
theorem WeightedKXORScheme.abs_eval_le_val {k n m : ℕ} (ψ : WeightedKXORScheme k n m)
    (b : Fin m → Bool) (x : Fin n → Bool) : |ψ.eval b x| ≤ ψ.val b :=
  le_sup' (fun y : Fin n → Bool ↦ |ψ.eval b y|) (mem_univ x)

/-- `ψ.val b ≤ B` if and only if `|ψ.eval b x| ≤ B` for every assignment `x`. -/
theorem WeightedKXORScheme.val_le_iff {k n m : ℕ} (ψ : WeightedKXORScheme k n m)
    (b : Fin m → Bool) (B : ℝ) : ψ.val b ≤ B ↔ ∀ x, |ψ.eval b x| ≤ B := by
  simp [WeightedKXORScheme.val]

/-- The value of a weighted `k`-XOR instance is always nonnegative. -/
theorem WeightedKXORScheme.val_nonneg {k n m : ℕ} (ψ : WeightedKXORScheme k n m)
    (b : Fin m → Bool) : 0 ≤ ψ.val b :=
  (abs_nonneg _).trans (ψ.abs_eval_le_val b (fun _ ↦ false))

/-- The value of a weighted `k`-XOR instance is at most `1`. -/
theorem WeightedKXORScheme.val_le_one {k n m : ℕ} (ψ : WeightedKXORScheme k n m)
    (b : Fin m → Bool) : ψ.val b ≤ 1 := by
  rw [WeightedKXORScheme.val_le_iff]
  intro x
  unfold WeightedKXORScheme.eval
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    rw [abs_div, abs_of_pos hmR, div_le_one hmR]
    calc |∑ c : Fin m, ψ.weights c * signVal (b c) * chi ℝ (ψ.hypergraph.edges c) x|
        ≤ ∑ c : Fin m, |ψ.weights c * signVal (b c) * chi ℝ (ψ.hypergraph.edges c) x| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _c : Fin m, (1 : ℝ) := by
          refine sum_le_sum fun c _ ↦ ?_
          rw [abs_mul, abs_mul, abs_signVal, abs_chi, mul_one, mul_one]
          exact ψ.abs_weight_le_one c
      _ = m := by simp

/-- Flipping signs of a `k`-XOR scheme by a fixed Boolean mask `s` equals flipping `b` by `s`. -/
theorem WeightedKXORScheme.eval_xor_signs {k n m : ℕ} (ψ : WeightedKXORScheme k n m)
    (s b : Fin m → Bool) (x : Fin n → Bool) :
    (WeightedKXORScheme.mk ψ.hypergraph (fun c ↦ ψ.weights c * signVal (s c))
      (fun c ↦ by rw [abs_mul, abs_signVal, mul_one]; exact ψ.abs_weight_le_one c)).eval b x =
      ψ.eval (fun c ↦ b c ^^ s c) x := by
  unfold WeightedKXORScheme.eval
  congr 1
  refine sum_congr rfl fun c _ ↦ ?_
  rw [signVal_xor]
  ring

/-! ### Pseudorandom Distributions (Section 3, Definitions 3.1–3.4) -/

/-- A distribution `D` over `Fin n → α` is `k`-wise independent if for every coordinate subset
`I` of size at most `k` and every assignment `a : I → α`, the restricted marginal equals
`|α|^{-|I|}` (Definition 3.1, `main.tex:388-390`). -/
def IsKWiseIndepAlpha {n : ℕ} {α : Type*} [Fintype α] (k : ℕ) (D : PMF (Fin n → α)) : Prop :=
  ∀ (I : Finset (Fin n)), #I ≤ k → ∀ (a : I → α),
    ((D.map I.restrict) a).toReal = ((Fintype.card α : ℝ) ^ #I)⁻¹

/-- A distribution `D` over `Fin n → α` is `η`-almost `k`-wise independent if for every
coordinate subset `I` of size at most `k` and every `a : I → α`, the restricted marginal mass
lies in `[(1 - η) / |α|^{|I|}, (1 + η) / |α|^{|I|}]` (Definition 3.2, `main.tex:391-393`). -/
def IsAlmostKWiseIndep {n : ℕ} {α : Type*} [Fintype α] (k : ℕ) (η : ℝ)
    (D : PMF (Fin n → α)) : Prop :=
  ∀ (I : Finset (Fin n)), #I ≤ k → ∀ (a : I → α),
    (1 - η) / (Fintype.card α : ℝ) ^ #I ≤ ((D.map I.restrict) a).toReal ∧
      ((D.map I.restrict) a).toReal ≤ (1 + η) / (Fintype.card α : ℝ) ^ #I

/-- Exact `k`-wise independence is `0`-almost `k`-wise independence. -/
theorem isKWiseIndepAlpha_iff_isAlmostKWiseIndep_zero {n : ℕ} {α : Type*} [Fintype α]
    {k : ℕ} {D : PMF (Fin n → α)} :
    IsKWiseIndepAlpha k D ↔ IsAlmostKWiseIndep k 0 D := by
  constructor
  · intro h I hI a
    have ha := h I hI a
    rw [sub_zero, add_zero, one_div]
    exact ⟨ha.ge, ha.le⟩
  · intro h I hI a
    have ⟨hlo, hhi⟩ := h I hI a
    rw [sub_zero, one_div] at hlo
    rw [add_zero, one_div] at hhi
    exact le_antisymm hhi hlo

/-- On Boolean strings, `η`-almost `k`-wise independence implies `k`-wise `η`-bias
(connecting Section 3 Definitions 3.2 and 3.4 to `Cslib.BitString.IsKWiseSmallBias`). -/
theorem IsAlmostKWiseIndep.isKWiseSmallBias {n k : ℕ} {η : ℝ} {D : PMF (Fin n → Bool)}
    (hD : IsAlmostKWiseIndep k η D) : IsKWiseSmallBias k η D := by
  intro S hS hSk
  have hmap : S = (univ : Finset S).map (Function.Embedding.subtype (· ∈ S)) := by
    ext i
    simp
  have hbias := bias_map_restrict D S (univ : Finset S)
  rw [← hmap] at hbias
  rw [← hbias]
  have hzero : ∑ a : S → Bool, ((2 : ℝ) ^ #S)⁻¹ * chi ℝ (univ : Finset S) a = 0 := by
    rw [← mul_sum, sum_chi]
    have hne : (univ : Finset S) ≠ ∅ := by
      obtain ⟨i, hi⟩ := hS
      exact Finset.nonempty_iff_ne_empty.mp ⟨⟨i, hi⟩, mem_univ _⟩
    rw [ite_eq_right hne, mul_zero]
  have hdiff : bias (D.map S.restrict) univ =
      ∑ a : S → Bool, (((D.map S.restrict) a).toReal - ((2 : ℝ) ^ #S)⁻¹) *
        chi ℝ (univ : Finset S) a := by
    unfold bias
    simp_rw [sub_mul]
    rw [sum_sub_distrib, hzero, sub_zero]
  rw [hdiff]
  have hbound : ∀ a : S → Bool,
      |(((D.map S.restrict) a).toReal - ((2 : ℝ) ^ #S)⁻¹) * chi ℝ (univ : Finset S) a| ≤
        η / (2 : ℝ) ^ #S := by
    intro a
    rw [abs_mul, abs_chi, mul_one]
    have ⟨hlo, hhi⟩ := hD S hSk a
    simp only [Fintype.card_bool, Nat.cast_ofNat] at hlo hhi
    rw [abs_le]
    have h1 : (1 - η) / (2 : ℝ) ^ #S = ((2 : ℝ) ^ #S)⁻¹ - η / (2 : ℝ) ^ #S := by ring
    have h2 : (1 + η) / (2 : ℝ) ^ #S = ((2 : ℝ) ^ #S)⁻¹ + η / (2 : ℝ) ^ #S := by ring
    constructor <;> linarith
  calc |∑ a : S → Bool, (((D.map S.restrict) a).toReal - ((2 : ℝ) ^ #S)⁻¹) *
          chi ℝ (univ : Finset S) a|
      ≤ ∑ a : S → Bool, |(((D.map S.restrict) a).toReal - ((2 : ℝ) ^ #S)⁻¹) *
          chi ℝ (univ : Finset S) a| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : S → Bool, η / (2 : ℝ) ^ #S := sum_le_sum fun a _ ↦ hbound a
    _ = η := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        field_simp

/-- On Boolean strings, exact `k`-wise independence implies `Cslib.BitString.IsKWiseIndependent`. -/
theorem IsKWiseIndepAlpha.isKWiseIndependent {n k : ℕ} {D : PMF (Fin n → Bool)}
    (hD : IsKWiseIndepAlpha k D) : IsKWiseIndependent k D :=
  (isKWiseIndepAlpha_iff_isAlmostKWiseIndep_zero.mp hD).isKWiseSmallBias

/-- Equivalence of `Cslib.BitString.IsSmallBias` with the even-parity probability bounds
`(1 - η)/2 ≤ Pr[⊕_{i ∈ I} x_i = 0] ≤ (1 + η)/2` for all nonempty `I` (Definition 3.3,
`main.tex:395-397`). -/
theorem isSmallBias_iff_prob_even_parity {n : ℕ} {η : ℝ} {D : PMF (Fin n → Bool)} :
    IsSmallBias η D ↔ ∀ I : Finset (Fin n), I.Nonempty →
      (1 - η) / 2 ≤ (D.toOuterMeasure {x | parityOn I x = false}).toReal ∧
        (D.toOuterMeasure {x | parityOn I x = false}).toReal ≤ (1 + η) / 2 := by
  constructor <;> intro h I hI
  · have hb := h I hI
    rw [bias_eq_one_sub_two_mul, abs_le] at hb
    have hcomp := toOuterMeasure_toReal_add_compl D {x : Fin n → Bool | parityOn I x = true}
    have heq : {x : Fin n → Bool | parityOn I x = true}ᶜ =
        {x : Fin n → Bool | parityOn I x = false} := by
      ext x
      simp [Set.mem_compl_iff]
    rw [heq] at hcomp
    constructor <;> linarith
  · have ⟨hlo, hhi⟩ := h I hI
    have hcomp := toOuterMeasure_toReal_add_compl D {x : Fin n → Bool | parityOn I x = true}
    have heq : {x : Fin n → Bool | parityOn I x = true}ᶜ =
        {x : Fin n → Bool | parityOn I x = false} := by
      ext x
      simp [Set.mem_compl_iff]
    rw [heq] at hcomp
    rw [bias_eq_one_sub_two_mul, abs_le]
    constructor <;> linarith

/-- Equivalence of `Cslib.BitString.IsKWiseSmallBias` with the even-parity probability bounds
for all nonempty `I` with `#I ≤ k` (Definition 3.4, `main.tex:399-401`). -/
theorem isKWiseSmallBias_iff_prob_even_parity {n k : ℕ} {η : ℝ} {D : PMF (Fin n → Bool)} :
    IsKWiseSmallBias k η D ↔ ∀ I : Finset (Fin n), I.Nonempty → #I ≤ k →
      (1 - η) / 2 ≤ (D.toOuterMeasure {x | parityOn I x = false}).toReal ∧
        (D.toOuterMeasure {x | parityOn I x = false}).toReal ≤ (1 + η) / 2 := by
  constructor <;> intro h I hI hIk
  · have hb := h I hI hIk
    rw [bias_eq_one_sub_two_mul, abs_le] at hb
    have hcomp := toOuterMeasure_toReal_add_compl D {x : Fin n → Bool | parityOn I x = true}
    have heq : {x : Fin n → Bool | parityOn I x = true}ᶜ =
        {x : Fin n → Bool | parityOn I x = false} := by
      ext x
      simp [Set.mem_compl_iff]
    rw [heq] at hcomp
    constructor <;> linarith
  · have ⟨hlo, hhi⟩ := h I hI hIk
    have hcomp := toOuterMeasure_toReal_add_compl D {x : Fin n → Bool | parityOn I x = true}
    have heq : {x : Fin n → Bool | parityOn I x = true}ᶜ =
        {x : Fin n → Bool | parityOn I x = false} := by
      ext x
      simp [Set.mem_compl_iff]
    rw [heq] at hcomp
    rw [bias_eq_one_sub_two_mul, abs_le]
    constructor <;> linarith

/-- Translating a Boolean distribution by a fixed mask `s` multiplies each bias by `χ_S(s)`
and therefore preserves `|bias|` (used for absorbing negative weights, `main.tex:268`). -/
theorem bias_map_xor {n : ℕ} (D : PMF (Fin n → Bool)) (s : Fin n → Bool)
    (S : Finset (Fin n)) :
    bias (D.map (fun b c ↦ b c ^^ s c)) S = chi ℝ S s * bias D S := by
  rw [bias_map, bias, mul_sum]
  refine sum_congr rfl fun b _ ↦ ?_
  have hchi : chi ℝ S (fun c ↦ b c ^^ s c) = chi ℝ S b * chi ℝ S s := by
    simp only [chi_eq_prod_signVal, signVal_xor, prod_mul_distrib]
  rw [hchi]
  ring

/-- Fixed coordinate sign flips preserve `IsKWiseSmallBias`. -/
theorem IsKWiseSmallBias.map_xor {n k : ℕ} {η : ℝ} {D : PMF (Fin n → Bool)}
    (hD : IsKWiseSmallBias k η D) (s : Fin n → Bool) :
    IsKWiseSmallBias k η (D.map (fun b c ↦ b c ^^ s c)) := by
  intro S hS hSk
  rw [bias_map_xor, abs_mul, abs_chi, one_mul]
  exact hD S hS hSk

/-- Fixed coordinate sign flips preserve `IsSmallBias`. -/
theorem IsSmallBias.map_xor {n : ℕ} {η : ℝ} {D : PMF (Fin n → Bool)}
    (hD : IsSmallBias η D) (s : Fin n → Bool) :
    IsSmallBias η (D.map (fun b c ↦ b c ^^ s c)) := by
  intro S hS
  rw [bias_map_xor, abs_mul, abs_chi, one_mul]
  exact hD S hS

/-- Support size lower bound for `η`-almost `k`-wise independent Boolean distributions when
`η < 1` and `k ≤ m`: every pattern on the first `k` coordinates has positive probability, so
`2 ^ k ≤ D.support.ncard`. -/
theorem two_pow_le_ncard_support_of_isAlmostKWiseIndep {m k : ℕ} {η : ℝ}
    {D : PMF (Fin m → Bool)} (hD : IsAlmostKWiseIndep k η D) (hη : η < 1) (hkm : k ≤ m) :
    2 ^ k ≤ D.support.ncard := by
  classical
  let I : Finset (Fin m) := univ.filter (fun i : Fin m ↦ (i : ℕ) < k)
  have hIcard : #I = k := by
    have hbij : #I = #(Finset.range k) := by
      refine Finset.card_bij (fun i _ ↦ (i : ℕ)) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_range.mpr (mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h
        exact Fin.ext h
      · intro j hj
        have hjk : j < k := Finset.mem_range.mp hj
        exact ⟨⟨j, hjk.trans_le hkm⟩, mem_filter.mpr ⟨mem_univ _, hjk⟩, rfl⟩
    simpa using hbij
  have hsurj : ∀ a : I → Bool, ∃ b ∈ D.support, I.restrict b = a := by
    intro a
    have hpos : 0 < ((D.map I.restrict) a).toReal := by
      have hlo := (hD I hIcard.le a).1
      have hden : (0 : ℝ) < (Fintype.card Bool : ℝ) ^ #I := by positivity
      exact lt_of_lt_of_le (div_pos (by linarith) hden) hlo
    have hne : (D.map I.restrict) a ≠ 0 := by
      intro h0
      simp [h0] at hpos
    rw [← PMF.mem_support_iff, PMF.support_map] at hne
    obtain ⟨b, hb, rfl⟩ := hne
    exact ⟨b, hb, rfl⟩
  have hncard : D.support.ncard = #{b : Fin m → Bool | b ∈ D.support} := by
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext b
    simp
  rw [hncard]
  have hle : Fintype.card (I → Bool) ≤ #{b : Fin m → Bool | b ∈ D.support} := by
    have hsub : (univ : Finset (I → Bool)) ⊆
        (univ.filter (fun b : Fin m → Bool ↦ b ∈ D.support)).image I.restrict := by
      intro a _
      obtain ⟨b, hb, rfl⟩ := hsurj a
      exact mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_univ b, hb⟩, rfl⟩
    calc Fintype.card (I → Bool) = #(univ : Finset (I → Bool)) := rfl
      _ ≤ #((univ.filter (fun b : Fin m → Bool ↦ b ∈ D.support)).image I.restrict) :=
        card_le_card hsub
      _ ≤ #{b : Fin m → Bool | b ∈ D.support} := card_image_le
  simpa [Fintype.card_fun, Fintype.card_coe, hIcard] using hle

/-- If `C : (Fin S → Fin (2 ^ w)) → (Fin m → Bool)` covers `D.support`, then
`D.support.ncard ≤ (2 ^ w) ^ S`. -/
theorem ncard_support_le_of_subset_range {S w m : ℕ} {D : PMF (Fin m → Bool)}
    {C : (Fin S → Fin (2 ^ w)) → (Fin m → Bool)}
    (hcov : ∀ b ∈ D.support, ∃ x, C x = b) :
    D.support.ncard ≤ (2 ^ w) ^ S := by
  classical
  have hncard : D.support.ncard = #{b : Fin m → Bool | b ∈ D.support} := by
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext b
    simp
  rw [hncard]
  have hsub : univ.filter (fun b : Fin m → Bool ↦ b ∈ D.support) ⊆ univ.image C := by
    intro b hb
    obtain ⟨x, rfl⟩ := hcov b (mem_filter.mp hb).2
    exact mem_image.mpr ⟨x, mem_univ x, rfl⟩
  calc #{b : Fin m → Bool | b ∈ D.support}
      ≤ #(univ.image C) := card_le_card hsub
    _ ≤ #(univ : Finset (Fin S → Fin (2 ^ w))) := card_image_le
    _ = (2 ^ w) ^ S := by simp [card_univ]

/-- Information-theoretic cell-counting lower bound: if a static cell-probe data structure with
space `S` and word length `w` covers the support of an `η`-almost `k`-wise independent Boolean
distribution (`η < 1`, `k ≤ m`), then `k ≤ S * w`. -/
theorem le_space_mul_wordlen_of_isAlmostKWiseIndep {S w m k : ℕ} {η : ℝ}
    {D : PMF (Fin m → Bool)} {C : (Fin S → Fin (2 ^ w)) → (Fin m → Bool)}
    (hD : IsAlmostKWiseIndep k η D) (hη : η < 1) (hkm : k ≤ m)
    (hcov : ∀ b ∈ D.support, ∃ x, C x = b) : k ≤ S * w := by
  have h1 := two_pow_le_ncard_support_of_isAlmostKWiseIndep hD hη hkm
  have h2 := ncard_support_le_of_subset_range hcov
  have hpow : 2 ^ k ≤ 2 ^ (S * w) := by
    calc 2 ^ k ≤ (2 ^ w) ^ S := h1.trans h2
      _ = 2 ^ (w * S) := (Nat.pow_mul 2 w S).symm
      _ = 2 ^ (S * w) := by rw [Nat.mul_comm]
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow

end Papers.arxiv_2507_22265
