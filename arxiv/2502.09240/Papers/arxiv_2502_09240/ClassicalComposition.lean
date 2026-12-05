module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stacey Jeffery, "Composing Quantum
   Algorithms", arXiv:2502.09240, https://arxiv.org/abs/2502.09240, DOI:
   https://doi.org/10.1145/3710795.3710801. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
public import CslibFrontier.Computability.DecisionTree.Composition
public import CslibFrontier.Computability.QueryComplexity.Randomized.ZeroError
public import Mathlib.Basic.Real.Basic

import CslibFrontier.Foundations.Combinatorics.MajorityVote.Weighted
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Algorithm Composition (Sections 1 and 2)

This module formalizes the classical composition results from Sections 1 and 2 of
Stacey Jeffery, *"Composing Quantum Algorithms"* (`arXiv:2502.09240`):

- **Block composition** `blockCompose g h` on `{0, 1}^{m × k}` (`main.tex:134-136`).
- **Deterministic query composition** (`main.tex:137`):
  `D(g ∘ h) ≤ D(g) · D(h)`.
- **Expected running time composition** (`eq:rand-exp`, `eq:rand-avg`, `eq:quant-max`,
  `main.tex:133, 142, 186, 190, 282`) and the tree probability-flow sum identity (`main.tex:250`).
- **Zero-error randomized (Las Vegas) query composition** (`eq:R_0-comp`, `main.tex:145`):
  `R₀(g ∘ h) ≤ R₀(g) · R₀(h)`.
- **Las Vegas to Monte Carlo conversion via Markov's inequality** (`main.tex:148`):
  `R₂(f) ≤ ⌊3 · R₀(f)⌋`.
- **Majority-vote amplification and bounded-error randomized composition** (`eq:bd-comp-rand`,
  `eq:R_2-comp`, `main.tex:150-159`): `R₂(g ∘ h) ≤ O(R₂(g) · R₂(h) · log m)`.
- **Self-lowness of `P`** (`main.tex:163`, `P_oracle_P_eq_P`): `P^A = P` for every `A ∈ P`.
-/

public section

namespace Papers.arxiv_2502_09240

open Convexity Cslib Finset
open scoped BigOperators NNReal

/-! ### Block composition and deterministic query complexity -/

/-- The composed Boolean function `(g ∘ h)(x⁽¹⁾, …, x⁽ᵐ⁾) = g(h(x⁽¹⁾), …, h(x⁽ᵐ⁾))`
(`main.tex:134-136`). -/
def blockCompose {m k : ℕ} {β : Type*}
    (g : (Fin m → Bool) → β) (h : (Fin k → Bool) → Bool) :
    (Fin m × Fin k → Bool) → β :=
  fun x => g (fun i => h (fun j => x (i, j)))

/-- Reindexing equivalence between `Fin m × Fin k` and `Σ _ : Fin m, Fin k`. -/
private def prodEquivSigma (m k : ℕ) : (Fin m × Fin k) ≃ (Σ _ : Fin m, Fin k) where
  toFun p := ⟨p.1, p.2⟩
  invFun p := (p.1, p.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Deterministic query complexity is invariant under reindexing the input coordinates. -/
private theorem complexity_comp_equiv {ι κ β : Type*} [Finite ι] [Finite κ]
    (e : ι ≃ κ) (f : (κ → Bool) → β) :
    DecisionTree.complexity (fun x : ι → Bool => f (x ∘ e.symm)) ≤
      DecisionTree.complexity f := by
  obtain ⟨t, ht, hd⟩ := DecisionTree.exists_computes_depth_eq_complexity f
  refine (DecisionTree.complexity_le_depth (t := t.mapQueries e.symm) ?_).trans ?_
  · intro x
    rw [DecisionTree.eval_mapQueries, ht]
  · rw [DecisionTree.depth_mapQueries, hd]

/-- **Deterministic query complexity composition** (`main.tex:137`):
`D(g ∘ h) ≤ D(g) · D(h)`. -/
theorem deterministic_composition {m k : ℕ} {β : Type*}
    (g : (Fin m → Bool) → β) (h : (Fin k → Bool) → Bool) :
    DecisionTree.complexity (blockCompose g h) ≤
      DecisionTree.complexity g * DecisionTree.complexity h := by
  let e := prodEquivSigma m k
  have hcomp :
      blockCompose g h =
        fun x : Fin m × Fin k → Bool =>
          (fun y : (Σ _ : Fin m, Fin k) → Bool => g (fun i => h (fun j => y ⟨i, j⟩)))
            (x ∘ e.symm) := by
    funext x
    rfl
  rw [hcomp]
  exact (complexity_comp_equiv e _).trans
    (DecisionTree.complexity_blockCompose_le_mul g (fun _ => h) (fun _ => le_rfl))

/-! ### Expected cost identities and probability flow on trees -/

/-- **Expected running time with multiple subroutines** (`eq:rand-exp`, `eq:rand-avg`,
`main.tex:186, 190`): if `Q` deterministic subroutine calls select subroutine `i ∈ Fin N` with
probability `p j i` on call `j` (and subroutine `i` has expected time `tB i`), then the expected
total time equals `∑ i, (∑ j, p j i) * tB i + tL`, which is bounded above by the worst-case
maximum `Q * max_i tB i + tL` (`eq:quant-max`, `main.tex:282`). -/
theorem expected_time_avg_le_max {N Q : ℕ} (hN : 0 < N)
    (p : Fin Q → Fin N → ℝ) (hp_nonneg : ∀ j i, 0 ≤ p j i)
    (hp_sum : ∀ j, ∑ i, p j i = 1) (tB : Fin N → ℝ) (tL : ℝ) :
    ∑ i : Fin N, (∑ j : Fin Q, p j i) * tB i + tL ≤
      (Q : ℝ) * (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)) tB) +
        tL := by
  set M := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)) tB
  have hle : ∀ i : Fin N, tB i ≤ M := fun i => Finset.le_sup' tB (Finset.mem_univ i)
  have hswap :
      ∑ i : Fin N, (∑ j : Fin Q, p j i) * tB i =
        ∑ j : Fin Q, ∑ i : Fin N, p j i * tB i := by
    simp_rw [Finset.sum_mul]
    exact Finset.sum_comm
  rw [hswap]
  have hstep : ∀ j : Fin Q, ∑ i : Fin N, p j i * tB i ≤ M := fun j => by
    calc
      ∑ i : Fin N, p j i * tB i ≤ ∑ i : Fin N, p j i * M :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hle i) (hp_nonneg j i)
      _ = (∑ i : Fin N, p j i) * M := (Finset.sum_mul _ _ _).symm
      _ = M := by rw [hp_sum j, one_mul]
  have hsum : ∑ j : Fin Q, ∑ i : Fin N, p j i * tB i ≤ (Q : ℝ) * M := by
    calc
      ∑ j : Fin Q, ∑ i : Fin N, p j i * tB i ≤ ∑ _j : Fin Q, M :=
        Finset.sum_le_sum fun j _ => hstep j
      _ = (Q : ℝ) * M := by simp
  linarith

/-- The tail probability that a randomized decision tree takes strictly more than `ℓ` queries on
input `x`. -/
noncomputable def tailProb {ι β : Type*} (μ : RandomizedDecisionTree ι β)
    (x : ι → Bool) (ℓ : ℕ) : ℝ :=
  μ.weights.sum fun t w => if ℓ < t.cost x then w else 0

/-- **Tree probability-flow identity** (`main.tex:250`, footnote): summing the flow probability on
edges across all steps `ℓ < μ.depth` equals the expected query cost of `μ` on `x`. -/
theorem sum_tailProb_eq_expectedCost {ι β : Type*} (μ : RandomizedDecisionTree ι β)
    (x : ι → Bool) :
    ∑ ℓ ∈ Finset.range μ.depth, tailProb μ x ℓ = μ.expectedCost x := by
  simp only [tailProb, RandomizedDecisionTree.expectedCost_eq_sum, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hle : t.cost x ≤ μ.depth :=
    (t.cost_le_depth x).trans (RandomizedDecisionTree.depth_le_depth ht)
  have hfilter :
      (Finset.range μ.depth).filter (fun ℓ => ℓ < t.cost x) = Finset.range (t.cost x) := by
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h hle, h⟩⟩
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hfilter, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_comm]

/-! ### Product distributions on `StdSimplex` and helper lemmas -/

/-- Sum of weights over the subtype `↥μ.weights.support` equals `1`. -/
private theorem sum_support_weights {X : Type*} (μ : StdSimplex ℝ X) :
    ∑ x : μ.weights.support, μ.weights x.1 = 1 := by
  rw [Finset.sum_coe_sort μ.weights.support (fun x => μ.weights x)]
  exact μ.total

/-- Independent product of two `StdSimplex ℝ` distributions on their finite supports. -/
private noncomputable def prodSupportSimplex {X Y : Type*}
    (μ : StdSimplex ℝ X) (ν : StdSimplex ℝ Y) :
    StdSimplex ℝ (μ.weights.support × ν.weights.support) where
  weights :=
    Finsupp.equivFunOnFinite.symm fun p => μ.weights p.1.1 * ν.weights p.2.1
  nonneg p := by
    change 0 ≤ μ.weights p.1.1 * ν.weights p.2.1
    exact mul_nonneg (μ.weights_nonneg p.1.1) (ν.weights_nonneg p.2.1)
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    change ∑ p : μ.weights.support × ν.weights.support, μ.weights p.1.1 * ν.weights p.2.1 = 1
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, sum_support_weights, mul_one]
    exact sum_support_weights μ

/-- Real-weighted query cost along the execution path of a decision tree. -/
private def realWeightedCost {ι β : Type*} :
    DecisionTree ι β → (ι → ℝ) → (ι → Bool) → ℝ
  | .leaf _, _, _ => 0
  | .node i left right, w, x =>
      cond (x i) (realWeightedCost right w x) (realWeightedCost left w x) + w i

/-- Summing `weightedCost` over a finite index set with real weights commutes with `weightedCost`.
-/
private theorem sum_mul_weightedCost {ι β α : Type*} (s : Finset α) (q : α → ℝ)
    (t : DecisionTree ι β) (w : α → ι → ℕ) (y : ι → Bool) :
    ∑ a ∈ s, q a * (t.weightedCost (w a) y : ℝ) =
      realWeightedCost t (fun i => ∑ a ∈ s, q a * (w a i : ℝ)) y := by
  induction t with
  | leaf b => simp [realWeightedCost]
  | node i left right ihl ihr =>
    simp only [DecisionTree.weightedCost_node, Nat.cast_add, realWeightedCost, mul_add,
      Finset.sum_add_distrib]
    cases hy : y i <;> simp [ihl, ihr]

/-- If every coordinate weight is bounded by `c`, `realWeightedCost t w y ≤ t.cost y * c`. -/
private theorem realWeightedCost_le_cost_mul {ι β : Type*} (t : DecisionTree ι β)
    {w : ι → ℝ} {c : ℝ} (hw : ∀ i, w i ≤ c) (y : ι → Bool) :
    realWeightedCost t w y ≤ (t.cost y : ℝ) * c := by
  induction t with
  | leaf b => simp [realWeightedCost]
  | node i left right ihl ihr =>
    simp only [realWeightedCost, DecisionTree.cost_node, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul]
    cases hy : y i
    · exact add_le_add ihl (hw i)
    · exact add_le_add ihr (hw i)

/-- Composing an outer randomized decision tree `μ` with an inner randomized decision tree `ν`
via block substitution. -/
noncomputable def composeRandomized {m k : ℕ} {β : Type*}
    (μ : RandomizedDecisionTree (Fin m) β) (ν : RandomizedDecisionTree (Fin k) Bool) :
    RandomizedDecisionTree (Fin m × Fin k) β :=
  (prodSupportSimplex μ ν).map fun p =>
    p.1.1.substitute (fun i => p.2.1.mapQueries (fun j => (i, j)))

/-! ### Zero-error randomized query complexity composition (`eq:R_0-comp`) -/

/-- **Zero-error randomized query complexity composition** (`eq:R_0-comp`, `main.tex:145`):
`R₀(g ∘ h) ≤ R₀(g) · R₀(h)`. -/
theorem zeroError_composition {m k : ℕ} {β : Type*}
    (g : (Fin m → Bool) → β) (h : (Fin k → Bool) → Bool) :
    QueryComplexity.zeroErrorComplexity (blockCompose g h) ≤
      QueryComplexity.zeroErrorComplexity g * QueryComplexity.zeroErrorComplexity h := by
  have hkey : ∀ (cg ch : ℝ),
      (∃ μ : RandomizedDecisionTree (Fin m) β, μ.Computes 0 g ∧ ∀ y, μ.expectedCost y ≤ cg) →
      (∃ ν : RandomizedDecisionTree (Fin k) Bool, ν.Computes 0 h ∧ ∀ z, ν.expectedCost z ≤ ch) →
      QueryComplexity.zeroErrorComplexity (blockCompose g h) ≤ cg * ch := by
    rintro cg ch ⟨μ, hμ, hcg⟩ ⟨ν, hν, hch⟩
    refine QueryComplexity.zeroErrorComplexity_le (μ := composeRandomized μ ν) ?_ ?_
    · rw [RandomizedDecisionTree.computes_zero_iff]
      intro u hu
      classical
      obtain ⟨⟨t, s⟩, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hu)
      have ht' : t.1.Computes g := (RandomizedDecisionTree.computes_zero_iff.mp hμ) t.1 t.2
      have hs' : s.1.Computes h := (RandomizedDecisionTree.computes_zero_iff.mp hν) s.1 s.2
      exact ht'.substitute fun i x => by
        rw [DecisionTree.eval_mapQueries, hs']
        rfl
    · intro x
      rw [composeRandomized, RandomizedDecisionTree.expectedCost_map,
        Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
      change ∑ p : μ.weights.support × ν.weights.support,
          (μ.weights p.1.1 * ν.weights p.2.1) *
            ((p.1.1.substitute (fun i => p.2.1.mapQueries (fun j => (i, j)))).cost x : ℝ) ≤
        cg * ch
      rw [Fintype.sum_prod_type]
      set y : Fin m → Bool := fun i => h (fun j => x (i, j))
      have hinner : ∀ t : μ.weights.support,
          ∑ s : ν.weights.support,
            (μ.weights t.1 * ν.weights s.1) *
              ((t.1.substitute (fun i => s.1.mapQueries (fun j => (i, j)))).cost x : ℝ) ≤
          μ.weights t.1 * ((t.1.cost y : ℝ) * ch) := fun t => by
        have hcost : ∀ s : ν.weights.support,
            (t.1.substitute (fun i => s.1.mapQueries (fun j => (i, j)))).cost x =
              t.1.weightedCost (fun i => s.1.cost (fun j => x (i, j))) y := fun s => by
          have hs' : s.1.Computes h := (RandomizedDecisionTree.computes_zero_iff.mp hν) s.1 s.2
          rw [DecisionTree.cost_substitute]
          have h1 : (fun i => (s.1.mapQueries (fun j => (i, j))).cost x) =
              fun i => s.1.cost (fun j => x (i, j)) := by
            funext i; exact DecisionTree.cost_mapQueries _ _ _
          have h2 : (fun i => (s.1.mapQueries (fun j => (i, j))).eval x) = y := by
            funext i; rw [DecisionTree.eval_mapQueries, hs']; rfl
          rw [h1, h2]
        have heq_w :
            (fun i => ∑ s : ν.weights.support, ν.weights s.1 * (s.1.cost (fun j => x (i, j)) : ℝ)) =
              fun i => ν.expectedCost (fun j => x (i, j)) := by
          funext i
          rw [RandomizedDecisionTree.expectedCost_eq_sum, Finsupp.sum,
            Finset.sum_coe_sort ν.weights.support
              (fun s => ν.weights s * (s.cost (fun j => x (i, j)) : ℝ))]
        calc
          ∑ s : ν.weights.support,
              (μ.weights t.1 * ν.weights s.1) *
                ((t.1.substitute (fun i => s.1.mapQueries (fun j => (i, j)))).cost x : ℝ)
            = μ.weights t.1 * ∑ s : ν.weights.support,
                ν.weights s.1 *
                  (t.1.weightedCost (fun i => s.1.cost (fun j => x (i, j))) y : ℝ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [hcost s, mul_assoc]
          _ = μ.weights t.1 *
                realWeightedCost t.1 (fun i => ν.expectedCost (fun j => x (i, j))) y := by
              congr 1
              rw [sum_mul_weightedCost, heq_w]
          _ ≤ μ.weights t.1 * ((t.1.cost y : ℝ) * ch) := by
              refine mul_le_mul_of_nonneg_left ?_ (μ.weights_nonneg t.1)
              exact realWeightedCost_le_cost_mul t.1 (fun i => hch _) y
      have hexp_eq :
          ∑ t : μ.weights.support, μ.weights t.1 * (t.1.cost y : ℝ) = μ.expectedCost y := by
        rw [RandomizedDecisionTree.expectedCost_eq_sum, Finsupp.sum,
          Finset.sum_coe_sort μ.weights.support (fun t => μ.weights t * (t.cost y : ℝ))]
      calc
        ∑ t : μ.weights.support, ∑ s : ν.weights.support,
            (μ.weights t.1 * ν.weights s.1) *
              ((t.1.substitute (fun i => s.1.mapQueries (fun j => (i, j)))).cost x : ℝ)
          ≤ ∑ t : μ.weights.support, μ.weights t.1 * ((t.1.cost y : ℝ) * ch) :=
            Finset.sum_le_sum fun t _ => hinner t
        _ = (∑ t : μ.weights.support, μ.weights t.1 * (t.1.cost y : ℝ)) * ch := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun t _ => by ring
        _ = μ.expectedCost y * ch := by rw [hexp_eq]
        _ ≤ cg * ch := by
            have hch0 : 0 ≤ ch :=
              (RandomizedDecisionTree.expectedCost_nonneg
                (μ := ν) (x := fun _ => false)).trans (hch (fun _ => false))
            exact mul_le_mul_of_nonneg_right (hcg y) hch0
  have hR0g : 0 ≤ QueryComplexity.zeroErrorComplexity g :=
    QueryComplexity.zeroErrorComplexity_nonneg
  have hR0h : 0 ≤ QueryComplexity.zeroErrorComplexity h :=
    QueryComplexity.zeroErrorComplexity_nonneg
  by_contra hlt
  push Not at hlt
  set δ := QueryComplexity.zeroErrorComplexity (blockCompose g h) -
    QueryComplexity.zeroErrorComplexity g * QueryComplexity.zeroErrorComplexity h
  have hδ : 0 < δ := sub_pos.mpr hlt
  set ε : ℝ := min 1 (δ / (2 * (QueryComplexity.zeroErrorComplexity g +
    QueryComplexity.zeroErrorComplexity h + 1)))
  have hε_pos : 0 < ε := by
    have hden : 0 < 2 * (QueryComplexity.zeroErrorComplexity g +
        QueryComplexity.zeroErrorComplexity h + 1) := by linarith
    exact lt_min zero_lt_one (div_pos hδ hden)
  have hε_le_one : ε ≤ 1 := min_le_left _ _
  have hε_mul :
      ε * (QueryComplexity.zeroErrorComplexity g + QueryComplexity.zeroErrorComplexity h + 1) ≤
        δ / 2 := by
    have hden : 0 < QueryComplexity.zeroErrorComplexity g +
        QueryComplexity.zeroErrorComplexity h + 1 := by linarith
    have h1 : ε ≤ δ / (2 * (QueryComplexity.zeroErrorComplexity g +
        QueryComplexity.zeroErrorComplexity h + 1)) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hden.le
    have heq :
        δ / (2 * (QueryComplexity.zeroErrorComplexity g +
          QueryComplexity.zeroErrorComplexity h + 1)) *
          (QueryComplexity.zeroErrorComplexity g + QueryComplexity.zeroErrorComplexity h + 1) =
        δ / 2 := by
      field_simp
    linarith
  have hnotg : ¬ (QueryComplexity.zeroErrorComplexity g + ε ≤
      QueryComplexity.zeroErrorComplexity g) := by linarith
  have hex_g : ∃ μ : RandomizedDecisionTree (Fin m) β,
      μ.Computes 0 g ∧ ∀ y, μ.expectedCost y ≤ QueryComplexity.zeroErrorComplexity g + ε := by
    by_contra hnone
    push Not at hnone
    apply hnotg
    refine QueryComplexity.le_zeroErrorComplexity fun μ d hμ hd => ?_
    by_contra hdlt
    push Not at hdlt
    obtain ⟨y, hy⟩ := hnone μ hμ
    linarith [hd y]
  have hnoth : ¬ (QueryComplexity.zeroErrorComplexity h + ε ≤
      QueryComplexity.zeroErrorComplexity h) := by linarith
  have hex_h : ∃ ν : RandomizedDecisionTree (Fin k) Bool,
      ν.Computes 0 h ∧ ∀ z, ν.expectedCost z ≤ QueryComplexity.zeroErrorComplexity h + ε := by
    by_contra hnone
    push Not at hnone
    apply hnoth
    refine QueryComplexity.le_zeroErrorComplexity fun ν d hν hd => ?_
    by_contra hdlt
    push Not at hdlt
    obtain ⟨z, hz⟩ := hnone ν hν
    linarith [hd z]
  have hbound := hkey _ _ hex_g hex_h
  have hsq : ε * ε ≤ ε * 1 := mul_le_mul_of_nonneg_left hε_le_one hε_pos.le
  nlinarith

/-! ### Las Vegas to Monte Carlo conversion via Markov's inequality (`main.tex:148`) -/

/-- Truncate a decision tree at depth `k`, replacing deeper internal nodes by a default leaf `d`.
-/
def truncateTree {ι β : Type*} (d : β) : ℕ → DecisionTree ι β → DecisionTree ι β
  | _, .leaf b => .leaf b
  | 0, .node _ _ _ => .leaf d
  | k + 1, .node i left right => .node i (truncateTree d k left) (truncateTree d k right)

/-- The truncated tree has depth at most `k`. -/
theorem depth_truncateTree_le {ι β : Type*} (d : β) (k : ℕ) (t : DecisionTree ι β) :
    (truncateTree d k t).depth ≤ k := by
  induction k generalizing t with
  | zero =>
    cases t with
    | leaf b => simp [truncateTree]
    | node i left right => simp [truncateTree]
  | succ k ih =>
    cases t with
    | leaf b => simp [truncateTree]
    | node i left right =>
      simp only [truncateTree, DecisionTree.depth_node]
      exact Nat.add_le_add_right (max_le (ih left) (ih right)) 1

/-- If `t` makes at most `k` queries on `x`, truncation at depth `k` preserves its output on `x`.
-/
theorem eval_truncateTree_of_cost_le {ι β : Type*} (d : β) (k : ℕ) (t : DecisionTree ι β)
    {x : ι → Bool} (hcost : t.cost x ≤ k) :
    (truncateTree d k t).eval x = t.eval x := by
  induction k generalizing t with
  | zero =>
    cases t with
    | leaf b => rfl
    | node i left right =>
      simp [DecisionTree.cost_node] at hcost
  | succ k ih =>
    cases t with
    | leaf b => rfl
    | node i left right =>
      simp only [DecisionTree.cost_node] at hcost
      simp only [truncateTree, DecisionTree.eval_node]
      cases hx : x i
      · simp only [hx, Bool.cond_false] at hcost ⊢
        exact ih left (Nat.le_of_succ_le_succ hcost)
      · simp only [hx, Bool.cond_true] at hcost ⊢
        exact ih right (Nat.le_of_succ_le_succ hcost)

/-- **Las Vegas to Monte Carlo via Markov's inequality** (`main.tex:148`): stopping a zero-error
randomized algorithm after `⌊3 · R₀(f)⌋` queries yields a bounded-error randomized algorithm with
error at most `1 / 3`. -/
theorem randomizedComplexity_le_floor_three_mul_zeroError {ι β : Type*} [Finite ι] [Inhabited β]
    (f : (ι → Bool) → β) :
    QueryComplexity.randomizedComplexity (1 / 3 : ℝ≥0) f ≤
      ⌊3 * QueryComplexity.zeroErrorComplexity f⌋₊ := by
  set k := ⌊3 * QueryComplexity.zeroErrorComplexity f⌋₊
  have hlt : 3 * QueryComplexity.zeroErrorComplexity f < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  set T : ℝ := ((k : ℝ) + 1) / 3
  have hRT : QueryComplexity.zeroErrorComplexity f < T := by
    simp only [T]; linarith
  have hex : ∃ μ : RandomizedDecisionTree ι β, μ.Computes 0 f ∧ ∀ x, μ.expectedCost x ≤ T := by
    by_contra hnone
    push Not at hnone
    have : T ≤ QueryComplexity.zeroErrorComplexity f :=
      QueryComplexity.le_zeroErrorComplexity fun μ d hμ hd => by
        by_contra hdlt
        push Not at hdlt
        obtain ⟨x, hx⟩ := hnone μ hμ
        linarith [hd x]
    linarith
  obtain ⟨μ, hμ, hT⟩ := hex
  let μ' : RandomizedDecisionTree ι β := μ.mapTree (truncateTree default k)
  have hdepth : μ'.depth ≤ k := by
    rw [RandomizedDecisionTree.depth_le_iff]
    intro u hu
    obtain ⟨t, _, rfl⟩ := RandomizedDecisionTree.exists_of_mem_support_mapTree hu
    exact depth_truncateTree_le default k t
  have hcomp : μ'.Computes (1 / 3 : ℝ≥0) f := by
    classical
    intro x
    rw [RandomizedDecisionTree.errorProb_eq_sum]
    change (μ.map (truncateTree default k)).weights.sum
      (fun t w => w * if t.eval x = f x then 0 else 1) ≤ (1 / 3 : ℝ≥0)
    rw [StdSimplex.weights_map,
      Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
    have hmarkov :
        ((k : ℝ) + 1) *
          μ.weights.sum (fun t w => w * if (truncateTree default k t).eval x = f x then 0 else 1) ≤
        μ.expectedCost x := by
      rw [RandomizedDecisionTree.expectedCost_eq_sum, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun t ht => ?_
      have ht_comp : t.Computes f := (RandomizedDecisionTree.computes_zero_iff.mp hμ) t ht
      by_cases hle : t.cost x ≤ k
      · have heq : (truncateTree default k t).eval x = f x :=
          (eval_truncateTree_of_cost_le default k t hle).trans (ht_comp x)
        simp only [heq, ↓reduceIte, mul_zero]
        exact mul_nonneg (μ.weights_nonneg t) (Nat.cast_nonneg _)
      · push Not at hle
        have hcost : (k : ℝ) + 1 ≤ (t.cost x : ℝ) := by exact_mod_cast hle
        split_ifs
        · simp only [mul_zero]
          exact mul_nonneg (μ.weights_nonneg t) (Nat.cast_nonneg _)
        · rw [mul_one, mul_comm]
          exact mul_le_mul_of_nonneg_left hcost (μ.weights_nonneg t)
    have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h1 :
        ((k : ℝ) + 1) *
          μ.weights.sum (fun t w => w * if (truncateTree default k t).eval x = f x then 0 else 1) ≤
        ((k : ℝ) + 1) * (1 / 3 : ℝ) := by
      calc
        _ ≤ μ.expectedCost x := hmarkov
        _ ≤ T := hT x
        _ = ((k : ℝ) + 1) * (1 / 3 : ℝ) := by simp only [T]; ring
    have h2 :
        μ.weights.sum (fun t w => w * if (truncateTree default k t).eval x = f x then 0 else 1) ≤
        (1 / 3 : ℝ) := le_of_mul_le_mul_left h1 hkpos
    simpa using h2
  exact (QueryComplexity.randomizedComplexity_le_depth hcomp).trans hdepth

/-! ### Majority-vote amplification and bounded-error randomized composition (`eq:R_2-comp`) -/

/-- Majority vote over `2 * r` Boolean outputs: returns `true` iff strictly more than `r` outputs
are `true`. -/
def majorityBool (r : ℕ) (ans : Fin (2 * r) → Bool) : Bool :=
  decide (r < (Finset.univ.filter fun i => ans i = true).card)

/-- `2 * r`-fold majority-vote amplification of a bounded-error randomized decision tree
(`main.tex:151`). -/
noncomputable def majorityAmplify {ι : Type*} (μ : RandomizedDecisionTree ι Bool) (r : ℕ) :
    RandomizedDecisionTree ι Bool :=
  let Ω := { t : DecisionTree ι Bool // t ∈ μ.weights.support }
  let q : Ω → ℝ := fun t => μ.weights t.1
  let p : StdSimplex ℝ (Fin (2 * r) → Ω) :=
    { weights := Finsupp.equivFunOnFinite.symm fun ω => ∏ i : Fin (2 * r), q (ω i)
      nonneg := fun ω => by
        change 0 ≤ ∏ i : Fin (2 * r), q (ω i)
        exact Finset.prod_nonneg fun i _ => μ.weights_nonneg (ω i).1
      total := by
        rw [Finsupp.sum_fintype _ _ fun _ => rfl]
        change ∑ ω : Fin (2 * r) → Ω, ∏ i : Fin (2 * r), q (ω i) = 1
        rw [← Fintype.prod_sum (fun (_ : Fin (2 * r)) (t : Ω) => q t)]
        have hq1 : ∑ t : Ω, q t = 1 := sum_support_weights μ
        simp [hq1] }
  p.map fun ω => (DecisionTree.seqFin fun i => (ω i).1).map (majorityBool r)

/-- Majority amplification multiplies the depth by at most `2 * r`. -/
theorem depth_majorityAmplify_le {ι : Type*} (μ : RandomizedDecisionTree ι Bool) (r : ℕ) :
    (majorityAmplify μ r).depth ≤ 2 * r * μ.depth := by
  rw [RandomizedDecisionTree.depth_le_iff]
  intro u hu
  classical
  obtain ⟨ω, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hu)
  rw [DecisionTree.depth_map]
  exact DecisionTree.depth_seqFin_le _ fun i => RandomizedDecisionTree.depth_le_depth (ω i).2

/-- **Binomial tail bound for majority voting** (`main.tex:151`): amplifying a `1 / 3`-error
randomized decision tree with `2 * r` independent copies reduces error to at most `(8 / 9) ^ r`. -/
theorem errorProb_majorityAmplify_le {ι : Type*} {μ : RandomizedDecisionTree ι Bool}
    {f : (ι → Bool) → Bool} (hμ : μ.Computes (1 / 3 : ℝ) f) (r : ℕ) (x : ι → Bool) :
    (majorityAmplify μ r).errorProb f x ≤ (8 / 9 : ℝ) ^ r := by
  classical
  let Ω := { t : DecisionTree ι Bool // t ∈ μ.weights.support }
  let q : Ω → ℝ := fun t => μ.weights t.1
  have hq_nonneg : ∀ t : Ω, 0 ≤ q t := fun t => μ.weights_nonneg t.1
  have hq_sum : ∑ t : Ω, q t = 1 := sum_support_weights μ
  let G : Finset Ω := Finset.univ.filter fun t : Ω => t.1.eval x = f x
  have herr_eq : μ.errorProb f x = ∑ t ∈ Gᶜ, q t := by
    rw [RandomizedDecisionTree.errorProb_eq_sum, Finsupp.sum]
    have h1 :
        ∑ t ∈ μ.weights.support, μ.weights t * (if t.eval x = f x then 0 else 1) =
          ∑ t : Ω, q t * (if t.1.eval x = f x then 0 else 1) := by
      simpa [Ω, q] using
        (Finset.sum_coe_sort μ.weights.support
          (fun t => μ.weights t * (if t.eval x = f x then 0 else 1))).symm
    rw [h1]
    simp_rw [mul_ite, mul_zero, mul_one]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
    have hc : (Finset.univ.filter fun t : Ω => ¬ t.1.eval x = f x) = Gᶜ := by
      ext t; simp [G]
    rw [hc]
  have hG_sum : ∑ t ∈ G, q t = 1 - μ.errorProb f x := by
    rw [herr_eq]
    have := Finset.sum_add_sum_compl G q
    linarith
  have hG : 2 ≤ 3 * ∑ t ∈ G, q t := by
    have hle : μ.errorProb f x ≤ 1 / 3 := hμ x
    linarith
  have htail := Cslib.sum_prod_le_of_card_filter_le q hq_nonneg hq_sum G hG r
  have hlhs :
      (majorityAmplify μ r).errorProb f x ≤
        ∑ ω : Fin (2 * r) → Ω with (Finset.univ.filter fun i => ω i ∈ G).card ≤ r,
          ∏ i, q (ω i) := by
    rw [RandomizedDecisionTree.errorProb_eq_sum]
    change (StdSimplex.map _ _).weights.sum _ ≤ _
    rw [StdSimplex.weights_map,
      Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
      Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
    change ∑ ω : Fin (2 * r) → Ω,
      (∏ i, q (ω i)) *
        (if ((DecisionTree.seqFin fun i => (ω i).1).map (majorityBool r)).eval x = f x
          then 0 else 1) ≤ _
    simp_rw [mul_ite, mul_zero, mul_one]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ω _ _ => Finset.prod_nonneg fun i _ =>
      hq_nonneg (ω i))
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    rw [DecisionTree.eval_map, DecisionTree.eval_seqFin, majorityBool] at hω
    cases hfx : f x
    · rw [hfx] at hω
      have hgt : r < (Finset.univ.filter fun i => (ω i).1.eval x = true).card := by
        by_contra hle
        exact hω (by simp [hle])
      have hcompl :
          (Finset.univ.filter fun i : Fin (2 * r) => ω i ∈ G) =
            (Finset.univ.filter fun i : Fin (2 * r) => (ω i).1.eval x = true)ᶜ := by
        ext i
        simp [G, hfx]
      rw [hcompl, Finset.card_compl, Fintype.card_fin]
      omega
    · rw [hfx] at hω
      have hle : ¬ r < (Finset.univ.filter fun i => (ω i).1.eval x = true).card := by
        intro hgt
        exact hω (by simp [hgt])
      have hsame :
          (Finset.univ.filter fun i : Fin (2 * r) => ω i ∈ G) =
            (Finset.univ.filter fun i : Fin (2 * r) => (ω i).1.eval x = true) := by
        ext i
        simp [G, hfx]
      rw [hsame]
      omega
  exact hlhs.trans htail

/-- Union bound for composing an outer randomized tree `μ` with an inner randomized tree `ν`:
if every tree in `μ` queries at most `B` distinct variables on every input, then the composed
error is at most `ε_g + B · ε_h`. -/
private theorem errorProb_composeRandomized_le {m k : ℕ} {β : Type*}
    {μ : RandomizedDecisionTree (Fin m) β} {ν : RandomizedDecisionTree (Fin k) Bool}
    {g : (Fin m → Bool) → β} {h : (Fin k → Bool) → Bool}
    {εg εh : ℝ} {B : ℕ}
    (hμ : μ.Computes εg g) (hν : ν.Computes εh h) (hεh : 0 ≤ εh)
    (hB : ∀ t ∈ μ.weights.support, ∀ y, (t.queries y).card ≤ B) :
    (composeRandomized μ ν).Computes (εg + (B : ℝ) * εh) (blockCompose g h) := by
  classical
  intro x
  set y : Fin m → Bool := fun i => h (fun j => x (i, j))
  rw [composeRandomized, RandomizedDecisionTree.errorProb_eq_sum, StdSimplex.weights_map,
    Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
  change ∑ p : μ.weights.support × ν.weights.support,
      (μ.weights p.1.1 * ν.weights p.2.1) *
        (if (p.1.1.substitute (fun i => p.2.1.mapQueries (fun j => (i, j)))).eval x =
          blockCompose g h x then (0 : ℝ) else 1) ≤ εg + (B : ℝ) * εh
  rw [Fintype.sum_prod_type]
  have hpt : ∀ (t : DecisionTree (Fin m) β) (s : DecisionTree (Fin k) Bool),
      (if (t.substitute (fun i => s.mapQueries (fun j => (i, j)))).eval x =
          blockCompose g h x then (0 : ℝ) else 1) ≤
        (if t.eval y = g y then (0 : ℝ) else 1) +
          ∑ i ∈ t.queries y, if s.eval (fun j => x (i, j)) = y i then (0 : ℝ) else 1 := by
    intro t s
    by_cases hgood : ∀ i ∈ t.queries y, s.eval (fun j => x (i, j)) = y i
    · have heval : (t.substitute (fun i => s.mapQueries (fun j => (i, j)))).eval x = t.eval y := by
        rw [DecisionTree.eval_substitute]
        refine DecisionTree.eval_eq_of_forall_mem_queries t fun i hi => ?_
        rw [DecisionTree.eval_mapQueries]
        exact hgood i hi
      rw [heval]
      have hsum0 : 0 ≤ ∑ i ∈ t.queries y,
          if s.eval (fun j => x (i, j)) = y i then (0 : ℝ) else 1 :=
        Finset.sum_nonneg fun i _ => by split_ifs <;> linarith
      have hbg : blockCompose g h x = g y := rfl
      rw [hbg]
      linarith
    · push Not at hgood
      obtain ⟨i₀, hi₀, hne⟩ := hgood
      have h1 : (1 : ℝ) ≤ ∑ i ∈ t.queries y,
          if s.eval (fun j => x (i, j)) = y i then (0 : ℝ) else 1 := by
        have := Finset.single_le_sum
          (f := fun i => if s.eval (fun j => x (i, j)) = y i then (0 : ℝ) else 1)
          (fun i _ => by split_ifs <;> linarith) hi₀
        simpa [hne] using this
      have h0 : (0 : ℝ) ≤ if t.eval y = g y then 0 else 1 := by split_ifs <;> linarith
      have hlhs : (if (t.substitute (fun i => s.mapQueries (fun j => (i, j)))).eval x =
          blockCompose g h x then (0 : ℝ) else 1) ≤ 1 := by split_ifs <;> linarith
      linarith
  have hstep : ∀ t : μ.weights.support,
      ∑ s : ν.weights.support, (μ.weights t.1 * ν.weights s.1) *
        (if (t.1.substitute (fun i => s.1.mapQueries (fun j => (i, j)))).eval x =
          blockCompose g h x then (0 : ℝ) else 1) ≤
      μ.weights t.1 * (if t.1.eval y = g y then (0 : ℝ) else 1) +
        μ.weights t.1 * ((B : ℝ) * εh) := fun t => by
    have hmul :
        ∑ s : ν.weights.support, (μ.weights t.1 * ν.weights s.1) *
          (if (t.1.substitute (fun i => s.1.mapQueries (fun j => (i, j)))).eval x =
            blockCompose g h x then (0 : ℝ) else 1) ≤
        μ.weights t.1 * ∑ s : ν.weights.support, ν.weights s.1 *
          ((if t.1.eval y = g y then (0 : ℝ) else 1) +
            ∑ i ∈ t.1.queries y, if s.1.eval (fun j => x (i, j)) = y i then (0 : ℝ) else 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hpt t.1 s.1) (ν.weights_nonneg s.1)) (μ.weights_nonneg t.1)
    have hsplit :
        ∑ s : ν.weights.support, ν.weights s.1 *
          ((if t.1.eval y = g y then (0 : ℝ) else 1) +
            ∑ i ∈ t.1.queries y, if s.1.eval (fun j => x (i, j)) = y i then (0 : ℝ) else 1) =
        (if t.1.eval y = g y then (0 : ℝ) else 1) +
          ∑ i ∈ t.1.queries y, ν.errorProb h (fun j => x (i, j)) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.sum_mul, sum_support_weights, one_mul]
      · simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [RandomizedDecisionTree.errorProb_eq_sum, Finsupp.sum,
          Finset.sum_coe_sort ν.weights.support
            (fun s => ν.weights s * if s.eval (fun j => x (i, j)) = y i then 0 else 1)]
    have hqerr : ∑ i ∈ t.1.queries y, ν.errorProb h (fun j => x (i, j)) ≤ (B : ℝ) * εh := by
      calc
        ∑ i ∈ t.1.queries y, ν.errorProb h (fun j => x (i, j))
          ≤ ∑ _i ∈ t.1.queries y, εh := Finset.sum_le_sum fun i _ => hν _
        _ = ((t.1.queries y).card : ℝ) * εh := by simp
        _ ≤ (B : ℝ) * εh := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hB t.1 t.2 y)) hεh
    calc
      _ ≤ μ.weights t.1 * ((if t.1.eval y = g y then (0 : ℝ) else 1) +
            ∑ i ∈ t.1.queries y, ν.errorProb h (fun j => x (i, j))) := by
          rwa [hsplit] at hmul
      _ ≤ μ.weights t.1 * ((if t.1.eval y = g y then (0 : ℝ) else 1) + (B : ℝ) * εh) :=
          mul_le_mul_of_nonneg_left (by linarith) (μ.weights_nonneg t.1)
      _ = _ := mul_add _ _ _
  have hμerr :
      ∑ t : μ.weights.support, μ.weights t.1 * (if t.1.eval y = g y then (0 : ℝ) else 1) =
        μ.errorProb g y := by
    rw [RandomizedDecisionTree.errorProb_eq_sum, Finsupp.sum,
      Finset.sum_coe_sort μ.weights.support
        (fun t => μ.weights t * if t.eval y = g y then 0 else 1)]
  calc
    ∑ t : μ.weights.support, ∑ s : ν.weights.support,
        (μ.weights t.1 * ν.weights s.1) *
          (if (t.1.substitute (fun i => s.1.mapQueries (fun j => (i, j)))).eval x =
            blockCompose g h x then (0 : ℝ) else 1)
      ≤ ∑ t : μ.weights.support,
          (μ.weights t.1 * (if t.1.eval y = g y then (0 : ℝ) else 1) +
            μ.weights t.1 * ((B : ℝ) * εh)) := Finset.sum_le_sum fun t _ => hstep t
    _ = μ.errorProb g y + (B : ℝ) * εh := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_support_weights, one_mul, hμerr]
    _ ≤ εg + (B : ℝ) * εh := by linarith [hμ y]

/-- Depth bound for `composeRandomized μ ν`: the composed depth is at most `μ.depth * ν.depth`. -/
private theorem depth_composeRandomized_le {m k : ℕ} {β : Type*}
    (μ : RandomizedDecisionTree (Fin m) β) (ν : RandomizedDecisionTree (Fin k) Bool) :
    (composeRandomized μ ν).depth ≤ μ.depth * ν.depth := by
  rw [RandomizedDecisionTree.depth_le_iff]
  intro u hu
  classical
  obtain ⟨⟨t, s⟩, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hu)
  refine (t.1.depth_substitute_le _).trans ?_
  refine (t.1.weightedDepth_le_depth_mul (d := ν.depth) fun i => ?_).trans ?_
  · rw [DecisionTree.depth_mapQueries]
    exact RandomizedDecisionTree.depth_le_depth s.2
  · exact Nat.mul_le_mul_right _ (RandomizedDecisionTree.depth_le_depth t.2)

/-- Elementary decay bound: `(8 / 9) ^ (6 * k) ≤ (2 ^ k)⁻¹`. -/
private theorem eight_ninths_pow_six_mul_le (k : ℕ) :
    ((8 : ℝ) / 9) ^ (6 * k) ≤ ((2 : ℝ) ^ k)⁻¹ := by
  rw [pow_mul, ← inv_pow]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) k

/-- Core bounded-error composition lemma parametrized by any query-count cap `B` on the amplified
outer tree. -/
private theorem boundedError_composition_of_queryBound {m k : ℕ}
    (g : (Fin m → Bool) → Bool) (h : (Fin k → Bool) → Bool)
    (B : ℕ) (hB : ∀ t : DecisionTree (Fin m) Bool, t.depth ≤ 32 *
      QueryComplexity.randomizedComplexity (1 / 3 : ℝ≥0) g →
      ∀ y, (t.queries y).card ≤ B) :
    QueryComplexity.randomizedComplexity (1 / 3 : ℝ≥0) (blockCompose g h) ≤
      384 * QueryComplexity.randomizedComplexity (1 / 3 : ℝ≥0) g *
        QueryComplexity.randomizedComplexity (1 / 3 : ℝ≥0) h * (Nat.log 2 B + 4) := by
  obtain ⟨μ, hμ, hμd⟩ := QueryComplexity.exists_computes_depth_eq_randomizedComplexity
    (ε := (1 / 3 : ℝ≥0)) g
  obtain ⟨ν, hν, hνd⟩ := QueryComplexity.exists_computes_depth_eq_randomizedComplexity
    (ε := (1 / 3 : ℝ≥0)) h
  have hμ' : μ.Computes (1 / 3 : ℝ) g := by simpa using hμ
  have hν' : ν.Computes (1 / 3 : ℝ) h := by simpa using hν
  let μA := majorityAmplify μ 16
  have hμA_err : μA.Computes (1 / 6 : ℝ) g := fun y =>
    (errorProb_majorityAmplify_le hμ' 16 y).trans (by norm_num)
  have hμA_depth : μA.depth ≤ 32 * QueryComplexity.randomizedComplexity (1 / 3 : ℝ≥0) g := by
    have h1 := depth_majorityAmplify_le μ 16
    rw [hμd] at h1
    exact h1
  set r := 6 * (Nat.log 2 B + 4)
  let νA := majorityAmplify ν r
  have hνA_err : νA.Computes ((8 / 9 : ℝ) ^ r) h := fun z =>
    errorProb_majorityAmplify_le hν' r z
  have hνA_depth : νA.depth ≤ 12 * (Nat.log 2 B + 4) *
      QueryComplexity.randomizedComplexity (1 / 3 : ℝ≥0) h := by
    have h1 := depth_majorityAmplify_le ν r
    rw [hνd] at h1
    calc
      νA.depth ≤ 2 * r * QueryComplexity.randomizedComplexity (1 / 3 : ℝ≥0) h := h1
      _ = 12 * (Nat.log 2 B + 4) * QueryComplexity.randomizedComplexity (1 / 3 : ℝ≥0) h := by
          simp only [r]; ring
  have hcomp_err : (composeRandomized μA νA).Computes (1 / 3 : ℝ≥0) (blockCompose g h) := by
    have hc := errorProb_composeRandomized_le hμA_err hνA_err (by positivity)
      (B := B) (fun t ht y => hB t ((RandomizedDecisionTree.depth_le_depth ht).trans hμA_depth) y)
    refine hc.mono ?_
    have hB_lt : B < 2 ^ (Nat.log 2 B + 1) := Nat.lt_pow_succ_log_self (by decide) B
    have h6B : (6 : ℝ) * (B : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 B + 4) := by
      have hnat : 6 * B ≤ 2 ^ (Nat.log 2 B + 4) := by
        calc
          6 * B ≤ 6 * 2 ^ (Nat.log 2 B + 1) := Nat.mul_le_mul_left 6 hB_lt.le
          _ ≤ 8 * 2 ^ (Nat.log 2 B + 1) := Nat.mul_le_mul_right _ (by decide)
          _ = 2 ^ (Nat.log 2 B + 4) := by ring
      exact_mod_cast hnat
    have hdecay : (B : ℝ) * (8 / 9 : ℝ) ^ r ≤ 1 / 6 := by
      calc
        (B : ℝ) * (8 / 9 : ℝ) ^ r
          ≤ (B : ℝ) * ((2 : ℝ) ^ (Nat.log 2 B + 4))⁻¹ :=
            mul_le_mul_of_nonneg_left (eight_ninths_pow_six_mul_le _) (Nat.cast_nonneg _)
        _ ≤ 1 / 6 := by
            rw [mul_inv_le_iff₀ (by positivity)]
            linarith
    push_cast
    linarith
  have hcomp_depth :
      (composeRandomized μA νA).depth ≤
        384 * QueryComplexity.randomizedComplexity (1 / 3 : ℝ≥0) g *
          QueryComplexity.randomizedComplexity (1 / 3 : ℝ≥0) h * (Nat.log 2 B + 4) := by
    calc
      (composeRandomized μA νA).depth
        ≤ μA.depth * νA.depth := depth_composeRandomized_le μA νA
      _ ≤ (32 * QueryComplexity.randomizedComplexity (1 / 3 : ℝ≥0) g) *
            (12 * (Nat.log 2 B + 4) * QueryComplexity.randomizedComplexity (1 / 3 : ℝ≥0) h) :=
          Nat.mul_le_mul hμA_depth hνA_depth
      _ = 384 * QueryComplexity.randomizedComplexity (1 / 3 : ℝ≥0) g *
            QueryComplexity.randomizedComplexity (1 / 3 : ℝ≥0) h * (Nat.log 2 B + 4) := by ring
  exact (QueryComplexity.randomizedComplexity_le_depth hcomp_err).trans hcomp_depth

/-- **Bounded-error randomized query composition (`eq:R_2-comp`, `main.tex:157`)**:
`R₂(g ∘ h) ≤ O(R₂(g) · R₂(h) · log m)`. -/
theorem boundedError_composition {m k : ℕ}
    (g : (Fin m → Bool) → Bool) (h : (Fin k → Bool) → Bool) :
    QueryComplexity.randomizedComplexity (1 / 3 : ℝ≥0) (blockCompose g h) ≤
      384 * QueryComplexity.randomizedComplexity (1 / 3 : ℝ≥0) g *
        QueryComplexity.randomizedComplexity (1 / 3 : ℝ≥0) h * (Nat.log 2 m + 4) :=
  boundedError_composition_of_queryBound g h m fun t _ y => by
    calc
      (t.queries y).card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
      _ = m := Fintype.card_fin m

/-- **Bounded-error randomized composition in terms of outer queries (`eq:bd-comp-rand`,
`main.tex:153`)**: `R₂(g ∘ h) ≤ O(R₂(g) · R₂(h) · log(R₂(g) + 2))`. -/
theorem boundedError_composition_log_outer {m k : ℕ}
    (g : (Fin m → Bool) → Bool) (h : (Fin k → Bool) → Bool) :
    QueryComplexity.randomizedComplexity (1 / 3 : ℝ≥0) (blockCompose g h) ≤
      384 * QueryComplexity.randomizedComplexity (1 / 3 : ℝ≥0) g *
        QueryComplexity.randomizedComplexity (1 / 3 : ℝ≥0) h *
        (Nat.log 2 (32 * QueryComplexity.randomizedComplexity (1 / 3 : ℝ≥0) g) + 4) :=
  boundedError_composition_of_queryBound g h
    (32 * QueryComplexity.randomizedComplexity (1 / 3 : ℝ≥0) g)
    fun t ht y => (t.card_queries_le_depth y).trans ht

/-! ### Self-lowness of `P` (`main.tex:163`) -/

/-- **Self-lowness of `P`** (`main.tex:163`): `P^A = P` for every `A ∈ P`.
Recalled directly from `Cslib.Complexity.PWithOracle_eq_P`. -/
theorem P_oracle_P_eq_P {α : Type} {A : Set (List Bool)}
    (hA : A ∈ Complexity.P Turing.MultiTapeTM.encBits) (enc : α ↪ List Bool) :
    Complexity.PWithOracle A enc = Complexity.P enc :=
  Complexity.PWithOracle_eq_P hA enc

end Papers.arxiv_2502_09240
