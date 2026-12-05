module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Asadi, Léonard Brice, Krishnendu
   Chatterjee, K. S. Thejaswini, "ε-Stationary Nash Equilibria in Multi-player Stochastic Graph
   Games", arXiv:2508.15356v1, https://arxiv.org/abs/2508.15356v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15356.Defs
import Papers.arxiv_2508_15356.MarkovChainTheory
import Papers.arxiv_2508_15356.MDPOptimality
import Mathlib.Tactic

/-!
# Double-Exponentially Small Probabilities in 5-Player Stochastic Graph Games

This module formalizes Section 4 and Appendix A of Asadi, Brice, Chatterjee, and Thejaswini
(`arXiv:2508.15356`, `main.tex:875-1028, 1056-1212`):

* `SmallProbPlayer`, `SmallProbVertex`, and `smallProbGame n hn`: the 5-player DAG family
  `𝒢^n` (`1 ≤ n`, players `○, □, △, ◇, ⬠`) with affine `[0, 1]` reward normalization for
  players `△` (`(r + 1) / (n + 2)`) and `⬠` (`r / 2`).
* `smallProb_claim_beta`, `smallProb_claim_gamma`, `smallProb_claim_delta`,
  `smallProb_claim_eta`, `smallProb_alpha_eq`: the four structural claims and induction
  `α_k = 2^{-2^k}` for every NE where player `○` gets payoff `1`.
* `smallProb_doubleExpSmall` (`lem:doubleexpsmall`): every such NE plays `2^{-2^n}` at `r_n`.
* `smallProb_doubleExpNE_exists` (`lem:double_exp_NE_exists`): such a stationary NE exists.
* `thm_Gn` (`thm:Gn`): tightness lower bound matching `lem:double-exponential-patience`.
* `smallProb_epsilon_implies_simple_exp` (`lem:epsilon_implies_simple_exp`): for every `ε > 0`,
  `𝒢^n` admits a stationary `ε`-NE with payoff `1` for `○` and polynomial bit-size probabilities.
* `PolyBitApproxNEConjecture` (`conjecture:1`): the paper's open conjecture as a `Prop`.
-/

public section

namespace Papers.arxiv_2508_15356

/-- The five players of the game family `𝒢^n` (`main.tex:886`): `○, □, △, ◇, ⬠`. -/
inductive SmallProbPlayer : Type
  | circle
  | square
  | triangle
  | diamond
  | pentagon
  deriving DecidableEq, Repr

instance : Fintype SmallProbPlayer where
  elems := {.circle, .square, .triangle, .diamond, .pentagon}
  complete p := by cases p <;> simp

/-- Vertices of the 5-player DAG game `𝒢^n` (`main.tex:898-991`). For `i : Fin n`, the gadget
`mul_{i.1 + 1}` contains vertices `a i, ..., m i` and terminals `t0 i, ..., t6 i`; for
`k : Fin (n + 1)`, the gadget `def_k` contains `r k, t k, t' k`. -/
inductive SmallProbVertex (n : ℕ) : Type
  | s0
  | r (k : Fin (n + 1))
  | t (k : Fin (n + 1))
  | t' (k : Fin (n + 1))
  | a (i : Fin n)
  | b (i : Fin n)
  | c (i : Fin n)
  | d (i : Fin n)
  | e (i : Fin n)
  | f (i : Fin n)
  | g (i : Fin n)
  | h (i : Fin n)
  | j (i : Fin n)
  | k (i : Fin n)
  | l (i : Fin n)
  | m (i : Fin n)
  | t0 (i : Fin n)
  | t1 (i : Fin n)
  | t2 (i : Fin n)
  | t3 (i : Fin n)
  | t4 (i : Fin n)
  | t5 (i : Fin n)
  | t6 (i : Fin n)
  deriving DecidableEq

/-- Equivalence showing `SmallProbVertex n` is finite. -/
def smallProbVertexEquiv (n : ℕ) :
    SmallProbVertex n ≃ Unit ⊕ (Fin 3 × Fin (n + 1)) ⊕ (Fin 19 × Fin n) where
  toFun
    | .s0 => Sum.inl ()
    | .r k => Sum.inr (Sum.inl (0, k))
    | .t k => Sum.inr (Sum.inl (1, k))
    | .t' k => Sum.inr (Sum.inl (2, k))
    | .a i => Sum.inr (Sum.inr (0, i))
    | .b i => Sum.inr (Sum.inr (1, i))
    | .c i => Sum.inr (Sum.inr (2, i))
    | .d i => Sum.inr (Sum.inr (3, i))
    | .e i => Sum.inr (Sum.inr (4, i))
    | .f i => Sum.inr (Sum.inr (5, i))
    | .g i => Sum.inr (Sum.inr (6, i))
    | .h i => Sum.inr (Sum.inr (7, i))
    | .j i => Sum.inr (Sum.inr (8, i))
    | .k i => Sum.inr (Sum.inr (9, i))
    | .l i => Sum.inr (Sum.inr (10, i))
    | .m i => Sum.inr (Sum.inr (11, i))
    | .t0 i => Sum.inr (Sum.inr (12, i))
    | .t1 i => Sum.inr (Sum.inr (13, i))
    | .t2 i => Sum.inr (Sum.inr (14, i))
    | .t3 i => Sum.inr (Sum.inr (15, i))
    | .t4 i => Sum.inr (Sum.inr (16, i))
    | .t5 i => Sum.inr (Sum.inr (17, i))
    | .t6 i => Sum.inr (Sum.inr (18, i))
  invFun
    | Sum.inl () => .s0
    | Sum.inr (Sum.inl (a, k)) =>
      match a.1 with
      | 0 => .r k
      | 1 => .t k
      | _ => .t' k
    | Sum.inr (Sum.inr (a, i)) =>
      match a.1 with
      | 0 => .a i
      | 1 => .b i
      | 2 => .c i
      | 3 => .d i
      | 4 => .e i
      | 5 => .f i
      | 6 => .g i
      | 7 => .h i
      | 8 => .j i
      | 9 => .k i
      | 10 => .l i
      | 11 => .m i
      | 12 => .t0 i
      | 13 => .t1 i
      | 14 => .t2 i
      | 15 => .t3 i
      | 16 => .t4 i
      | 17 => .t5 i
      | _ => .t6 i
  left_inv v := by cases v <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · rfl
    · fin_cases a <;> rfl
    · fin_cases a <;> rfl

instance (n : ℕ) : Fintype (SmallProbVertex n) :=
  Fintype.ofEquiv _ (smallProbVertexEquiv n).symm

instance (n : ℕ) : Nonempty (SmallProbVertex n) := ⟨.s0⟩

/-- Index of `def_i` for gadget `mul_{i+1}` (i.e., `i.1 + 1` in `Fin (n + 1)`). -/
@[expose] def spHi {n : ℕ} (i : Fin n) : Fin (n + 1) := ⟨i.1 + 1, by omega⟩

theorem spHi_val {n : ℕ} (i : Fin n) : (spHi i).1 = i.1 + 1 := rfl

/-- Index of `def_{i-1}` for gadget `mul_{i+1}` (i.e., `i.1` in `Fin (n + 1)`). -/
@[expose] def spLo {n : ℕ} (i : Fin n) : Fin (n + 1) := ⟨i.1, by omega⟩

theorem spLo_val {n : ℕ} (i : Fin n) : (spLo i).1 = i.1 := rfl

/-- Vertex ownership map of `𝒢^n`. -/
@[expose] def smallProbOwner {n : ℕ} : SmallProbVertex n → Option SmallProbPlayer
  | .s0 => none
  | .r k => if k.1 = 0 then none else some .circle
  | .a _ | .e _ | .h _ => some .triangle
  | .b _ | .l _ => some .pentagon
  | .c _ | .k _ => some .diamond
  | .d _ | .g _ => some .square
  | .f _ | .j _ | .m _ => some .circle
  | .t _ | .t' _ | .t0 _ | .t1 _ | .t2 _ | .t3 _ | .t4 _ | .t5 _ | .t6 _ => none

theorem smallProbOwner_eq {n : ℕ} (v : SmallProbVertex n) :
    smallProbOwner v = match v with
      | .s0 => none
      | .r k => if k.1 = 0 then none else some .circle
      | .a _ | .e _ | .h _ => some .triangle
      | .b _ | .l _ => some .pentagon
      | .c _ | .k _ => some .diamond
      | .d _ | .g _ => some .square
      | .f _ | .j _ | .m _ => some .circle
      | .t _ | .t' _ | .t0 _ | .t1 _ | .t2 _ | .t3 _ | .t4 _ | .t5 _ | .t6 _ => none := by
  cases v <;> rfl

/-- Outgoing edge relation of `𝒢^n`. -/
@[expose] def smallProbEdges {n : ℕ} : SmallProbVertex n → Finset (SmallProbVertex n)
  | .s0 => Finset.univ.image SmallProbVertex.a
  | .r k => {.t k, .t' k}
  | .a i => {.b i, .t0 i}
  | .b i => {.c i, .t1 i}
  | .c i => {.d i, .g i}
  | .d i => {.r (spHi i), .e i}
  | .e i => {.r (spHi i), .f i}
  | .f i => {.t2 i, .t3 i}
  | .g i => {.h i, .r (spLo i)}
  | .h i => {.j i, .r (spLo i)}
  | .j i => {.k i, .t6 i}
  | .k i => {.l i, .r (spLo i)}
  | .l i => {.m i, .r (spLo i)}
  | .m i => {.t4 i, .t5 i}
  | .t _ | .t' _ | .t0 _ | .t1 _ | .t2 _ | .t3 _ | .t4 _ | .t5 _ | .t6 _ => ∅

theorem smallProbEdges_eq {n : ℕ} (v : SmallProbVertex n) :
    smallProbEdges v = match v with
      | .s0 => Finset.univ.image SmallProbVertex.a
      | .r k => {.t k, .t' k}
      | .a i => {.b i, .t0 i}
      | .b i => {.c i, .t1 i}
      | .c i => {.d i, .g i}
      | .d i => {.r (spHi i), .e i}
      | .e i => {.r (spHi i), .f i}
      | .f i => {.t2 i, .t3 i}
      | .g i => {.h i, .r (spLo i)}
      | .h i => {.j i, .r (spLo i)}
      | .j i => {.k i, .t6 i}
      | .k i => {.l i, .r (spLo i)}
      | .l i => {.m i, .r (spLo i)}
      | .m i => {.t4 i, .t5 i}
      | .t _ | .t' _ | .t0 _ | .t1 _ | .t2 _ | .t3 _ | .t4 _ | .t5 _ | .t6 _ => ∅ := by
  cases v <;> rfl

/-- Stochastic transition probabilities of `𝒢^n`. -/
@[expose] noncomputable def smallProbProb (n : ℕ) : SmallProbVertex n → SmallProbVertex n → ℝ
  | .s0, .a _ => (n : ℝ)⁻¹
  | .r k, .t k' => if k.1 = 0 ∧ k = k' then (1 : ℝ) / 2 else 0
  | .r k, .t' k' => if k.1 = 0 ∧ k = k' then (1 : ℝ) / 2 else 0
  | _, _ => 0

/-- Normalized terminal payoffs of `𝒢^n`. -/
@[expose] noncomputable def smallProbPayoff (n : ℕ) : SmallProbVertex n → SmallProbPlayer → ℝ
  | .t _, .square => 1
  | .t k, .triangle => ((n - k.1 : ℕ) : ℝ) / (n + 2 : ℝ)
  | .t _, .diamond => 1
  | .t' k, .triangle => ((n - k.1 + 1 : ℕ) : ℝ) / (n + 2 : ℝ)
  | .t' _, .pentagon => (1 : ℝ) / 2
  | .t0 i, .triangle => (((n - 1 - i.1 : ℕ) : ℝ) + 9 / 8) / (n + 2 : ℝ)
  | .t1 _, .pentagon => (11 : ℝ) / 16
  | .t2 _, .circle => 1
  | .t2 _, .square => 1
  | .t2 i, .triangle => ((n - 1 - i.1 : ℕ) : ℝ) / (n + 2 : ℝ)
  | .t2 _, .diamond => 1
  | .t2 _, .pentagon => 1
  | .t3 _, .circle => 1
  | .t3 i, .triangle => ((n - 1 - i.1 + 1 : ℕ) : ℝ) / (n + 2 : ℝ)
  | .t3 _, .pentagon => 1
  | .t4 _, .circle => 1
  | .t4 _, .square => 1
  | .t4 i, .triangle => ((n - 1 - i.1 + 1 : ℕ) : ℝ) / (n + 2 : ℝ)
  | .t4 _, .diamond => 1
  | .t5 _, .circle => 1
  | .t5 _, .square => 1
  | .t5 i, .triangle => ((n - 1 - i.1 + 1 : ℕ) : ℝ) / (n + 2 : ℝ)
  | .t5 _, .pentagon => (1 : ℝ) / 2
  | .t6 _, .circle => 1
  | .t6 i, .triangle => ((n - 1 - i.1 + 2 : ℕ) : ℝ) / (n + 2 : ℝ)
  | .t6 _, .pentagon => (1 : ℝ) / 2
  | _, _ => 0

theorem smallProbPayoff_eq (n : ℕ) (v : SmallProbVertex n) (p : SmallProbPlayer) :
    smallProbPayoff n v p = match v, p with
      | .t _, .square | .t _, .diamond | .t2 _, .circle | .t2 _, .square | .t2 _, .diamond
      | .t2 _, .pentagon | .t3 _, .circle | .t3 _, .pentagon | .t4 _, .circle | .t4 _, .square
      | .t4 _, .diamond | .t5 _, .circle | .t5 _, .square | .t6 _, .circle => 1
      | .t' _, .pentagon | .t5 _, .pentagon | .t6 _, .pentagon => (1 : ℝ) / 2
      | .t1 _, .pentagon => (11 : ℝ) / 16
      | .t k, .triangle => ((n - k.1 : ℕ) : ℝ) / (n + 2 : ℝ)
      | .t' k, .triangle => ((n - k.1 + 1 : ℕ) : ℝ) / (n + 2 : ℝ)
      | .t0 i, .triangle => (((n - 1 - i.1 : ℕ) : ℝ) + 9 / 8) / (n + 2 : ℝ)
      | .t2 i, .triangle => ((n - 1 - i.1 : ℕ) : ℝ) / (n + 2 : ℝ)
      | .t3 i, .triangle | .t4 i, .triangle | .t5 i, .triangle =>
          ((n - 1 - i.1 + 1 : ℕ) : ℝ) / (n + 2 : ℝ)
      | .t6 i, .triangle => ((n - 1 - i.1 + 2 : ℕ) : ℝ) / (n + 2 : ℝ)
      | _, _ => 0 := by
  cases v <;> cases p <;> rfl

/-- The 5-player stochastic graph game `𝒢^n` of Section 4 (`main.tex:884-991`) for `1 ≤ n`,
with player `△`'s rewards affinely normalized by `(r + 1) / (n + 2)` and player `⬠`'s by `r / 2`
so every terminal reward lies in `[0, 1]`. -/
@[expose] noncomputable def smallProbGame (n : ℕ) (hn : 1 ≤ n) :
    StochasticGame (SmallProbVertex n) SmallProbPlayer where
  init := .s0
  owner := smallProbOwner
  edges := smallProbEdges
  prob := smallProbProb n
  payoff := smallProbPayoff n
  prob_nonneg v w := by
    cases v <;> cases w <;> simp only [smallProbProb] <;> positivity
  prob_eq_zero_of_not_mem v w h := by
    cases v with
    | s0 =>
      cases w <;> simp only [smallProbProb, smallProbEdges, Finset.mem_image, Finset.mem_univ,
        true_and] at h ⊢
      exfalso; exact h ⟨_, rfl⟩
    | r k =>
      cases w with
      | t k' =>
        simp only [smallProbProb, smallProbEdges, Finset.mem_insert, Finset.mem_singleton] at h ⊢
        split_ifs with hcond
        · exfalso; exact h (Or.inl (by rw [hcond.2]))
        · rfl
      | t' k' =>
        simp only [smallProbProb, smallProbEdges, Finset.mem_insert, Finset.mem_singleton] at h ⊢
        split_ifs with hcond
        · exfalso; exact h (Or.inr (by rw [hcond.2]))
        · rfl
      | _ => rfl
    | _ => rfl
  prob_sum_eq_one v ho hne := by
    cases v with
    | s0 =>
      simp only [smallProbEdges]
      rw [Finset.sum_image (fun x _ y _ hxy => SmallProbVertex.a.inj hxy)]
      simp only [smallProbProb, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact mul_inv_cancel₀ hn0
    | r k =>
      have hk0 : k.1 = 0 := by
        by_cases h0 : k.1 = 0
        · exact h0
        · simp [smallProbOwner, h0] at ho
      simp only [smallProbEdges]
      rw [Finset.sum_pair (by intro h; cases h)]
      simp [smallProbProb, hk0]; norm_num
    | a _ | b _ | c _ | d _ | e _ | f _ | g _ | h _ | j _ | k _ | l _ | m _ =>
      simp [smallProbOwner] at ho
    | t _ | t' _ | t0 _ | t1 _ | t2 _ | t3 _ | t4 _ | t5 _ | t6 _ =>
      simp [smallProbEdges] at hne
  payoff_nonneg v p := by
    cases v <;> cases p <;> simp only [smallProbPayoff] <;> positivity
  payoff_le_one v p := by
    have hpos : (0 : ℝ) < (n + 2 : ℝ) := by positivity
    cases v with
    | t k | t' k =>
      cases p <;> simp only [smallProbPayoff]
      all_goals try norm_num
      rw [div_le_one hpos]
      have : ((n - k.1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n k.1
      linarith
    | t1 i =>
      cases p <;> simp only [smallProbPayoff] <;> norm_num
    | t0 i | t2 i | t3 i | t4 i | t5 i | t6 i =>
      cases p <;> simp only [smallProbPayoff]
      all_goals try norm_num
      rw [div_le_one hpos]
      have : ((n - 1 - i.1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Nat.sub_le (n - 1) i.1).trans (Nat.sub_le n 1)
      linarith
    | _ => cases p <;> simp [smallProbPayoff]
  payoff_eq_zero_of_nonterminal v p hne := by
    cases v <;> cases p <;> simp only [smallProbEdges, smallProbPayoff] at hne ⊢
    all_goals exact absurd hne (by simp)

private theorem smallProbGame_init {n : ℕ} (hn : 1 ≤ n) :
    (smallProbGame n hn).init = .s0 := rfl

private theorem smallProbGame_edges {n : ℕ} (hn : 1 ≤ n) (v : SmallProbVertex n) :
    (smallProbGame n hn).edges v = smallProbEdges v := rfl

private theorem smallProbGame_payoff {n : ℕ} (hn : 1 ≤ n) (v : SmallProbVertex n)
    (p : SmallProbPlayer) :
    (smallProbGame n hn).payoff v p = smallProbPayoff n v p := rfl

section SmallProbHelpers

/-- Helper: on any player-owned vertex with exactly two distinct outgoing edges `{u₁, u₂}`,
the expected payoff is the convex combination weighted by `(σ q).dist v u₁`. -/
theorem expectedPayoffFrom_two_edges {V Pl : Type*} [Fintype V] [DecidableEq V]
    [Fintype Pl] [DecidableEq Pl]
    {G : StochasticGame V Pl} (σ : G.StrategyProfile) (p q : Pl) (v u₁ u₂ : V)
    (ho : G.owner v = some q) (he : G.edges v = {u₁, u₂}) (hne : u₁ ≠ u₂) :
    G.expectedPayoffFrom σ p v =
      (σ q).dist v u₁ * G.expectedPayoffFrom σ p u₁ +
      (1 - (σ q).dist v u₁) * G.expectedPayoffFrom σ p u₂ := by
  have hnonempty : (G.edges v).Nonempty := by rw [he]; exact ⟨u₁, by simp⟩
  rw [G.expectedPayoffFrom_nonterminal_eq_sum σ p hnonempty, he, Finset.sum_pair hne]
  rw [G.transitionMatrix_player σ hnonempty ho u₁, G.transitionMatrix_player σ hnonempty ho u₂]
  have hsum : (σ q).dist v u₁ + (σ q).dist v u₂ = 1 := by
    have h1 := (σ q).sum_eq_one v ho hnonempty
    rwa [he, Finset.sum_pair hne] at h1
  have h2 : (σ q).dist v u₂ = 1 - (σ q).dist v u₁ := by linarith
  rw [h2]

/-- Single-vertex deterministic deviation for player `q` at vertex `v` toward `u ∈ G.edges v`. -/
private def updateAt {V Pl : Type*} [Fintype V] [DecidableEq V] [Fintype Pl] [DecidableEq Pl]
    (G : StochasticGame V Pl) (σ : G.StrategyProfile) (q : Pl) (v : V)
    (u : V) (hu : u ∈ G.edges v) : G.Strategy q where
  dist x y := if x = v then (if y = u then 1 else 0) else (σ q).dist x y
  nonneg x y := by
    split_ifs
    · norm_num
    · norm_num
    · exact (σ q).nonneg x y
  support_subset x y hy := by
    split_ifs with hx hyu
    · subst hx; subst hyu; exact absurd hu hy
    · rfl
    · exact (σ q).support_subset x y hy
  sum_eq_one x hox hne := by
    by_cases hx : x = v
    · subst hx
      simp only [↓reduceIte]
      rw [Finset.sum_ite_eq' (G.edges x) u (fun _ => (1 : ℝ))]
      simp [hu]
    · simp only [hx, ↓reduceIte]
      exact (σ q).sum_eq_one x hox hne

theorem expectedPayoffFrom_s0 {n : ℕ} (hn : 1 ≤ n)
    (σ : (smallProbGame n hn).StrategyProfile) (p : SmallProbPlayer) :
    (smallProbGame n hn).expectedPayoffFrom σ p .s0 =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (smallProbGame n hn).expectedPayoffFrom σ p (.a i) := by
  have hne : ((smallProbGame n hn).edges .s0).Nonempty := by
    exact ⟨.a ⟨0, by omega⟩, by simp [smallProbGame_edges, smallProbEdges]⟩
  rw [(smallProbGame n hn).expectedPayoffFrom_nonterminal_eq_sum σ p hne]
  have hedges : (smallProbGame n hn).edges .s0 = Finset.univ.image .a := rfl
  rw [hedges, Finset.sum_image (fun x _ y _ hxy => SmallProbVertex.a.inj hxy), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(smallProbGame n hn).transitionMatrix_stochastic σ hne rfl (.a i)]
  rfl

private theorem expectedPayoffFrom_r0 {n : ℕ} (hn : 1 ≤ n)
    (σ : (smallProbGame n hn).StrategyProfile) (p : SmallProbPlayer) :
    (smallProbGame n hn).expectedPayoffFrom σ p (.r ⟨0, by omega⟩) =
      (1 / 2 : ℝ) * (smallProbGame n hn).payoff (.t ⟨0, by omega⟩) p +
      (1 / 2 : ℝ) * (smallProbGame n hn).payoff (.t' ⟨0, by omega⟩) p := by
  have hne : ((smallProbGame n hn).edges (.r ⟨0, by omega⟩)).Nonempty :=
    ⟨.t ⟨0, by omega⟩, by simp [smallProbGame_edges, smallProbEdges]⟩
  rw [(smallProbGame n hn).expectedPayoffFrom_nonterminal_eq_sum σ p hne]
  have hedges : (smallProbGame n hn).edges (.r ⟨0, by omega⟩) =
      {.t ⟨0, by omega⟩, .t' ⟨0, by omega⟩} := rfl
  rw [hedges, Finset.sum_pair (by intro h; cases h)]
  have ho : (smallProbGame n hn).owner (.r ⟨0, by omega⟩) = none := by
    simp [smallProbGame, smallProbOwner]
  rw [(smallProbGame n hn).transitionMatrix_stochastic σ hne ho (.t ⟨0, by omega⟩),
    (smallProbGame n hn).transitionMatrix_stochastic σ hne ho (.t' ⟨0, by omega⟩),
    (smallProbGame n hn).expectedPayoffFrom_terminal σ p
      (show (smallProbGame n hn).isTerminal (.t ⟨0, by omega⟩) from rfl),
    (smallProbGame n hn).expectedPayoffFrom_terminal σ p
      (show (smallProbGame n hn).isTerminal (.t' ⟨0, by omega⟩) from rfl)]
  simp [smallProbGame, smallProbProb]

/-- Shorthand for `α_k` in `𝒢^n`: `1/2` for `k = 0`, and `σ_○(r_k)(t_k)` for `k > 0`. -/
@[expose] noncomputable def spAlpha {n : ℕ} (hn : 1 ≤ n)
    (σ : (smallProbGame n hn).StrategyProfile) (k : Fin (n + 1)) : ℝ :=
  if k.1 = 0 then (1 : ℝ) / 2 else (σ .circle).dist (.r k) (.t k)

theorem spAlpha_zero {n : ℕ} (hn : 1 ≤ n) (σ : (smallProbGame n hn).StrategyProfile) :
    spAlpha hn σ ⟨0, by omega⟩ = 1 / 2 := by
  simp [spAlpha]

theorem spAlpha_of_ne_zero {n : ℕ} (hn : 1 ≤ n) (σ : (smallProbGame n hn).StrategyProfile)
    {k : Fin (n + 1)} (hk : k.1 ≠ 0) :
    spAlpha hn σ k = (σ .circle).dist (.r k) (.t k) := by
  simp [spAlpha, hk]

private theorem spAlpha_mem_Icc {n : ℕ} (hn : 1 ≤ n)
    (σ : (smallProbGame n hn).StrategyProfile) (k : Fin (n + 1)) :
    0 ≤ spAlpha hn σ k ∧ spAlpha hn σ k ≤ 1 := by
  unfold spAlpha
  split_ifs with h0
  · norm_num
  · have hne : ((smallProbGame n hn).edges (.r k)).Nonempty :=
      ⟨.t k, by simp [smallProbGame_edges, smallProbEdges]⟩
    have ho : (smallProbGame n hn).owner (.r k) = some .circle := by
      simp [smallProbGame, smallProbOwner, h0]
    have hsum : (σ .circle).dist (.r k) (.t k) + (σ .circle).dist (.r k) (.t' k) = 1 := by
      have h1 := (σ .circle).sum_eq_one (.r k) ho hne
      have hedges : (smallProbGame n hn).edges (.r k) = {.t k, .t' k} := rfl
      rwa [hedges, Finset.sum_pair (by intro h; cases h)] at h1
    exact ⟨(σ .circle).nonneg _ _, by linarith [(σ .circle).nonneg (.r k) (.t' k)]⟩

private theorem expectedPayoffFrom_r {n : ℕ} (hn : 1 ≤ n)
    (σ : (smallProbGame n hn).StrategyProfile) (k : Fin (n + 1)) (p : SmallProbPlayer) :
    (smallProbGame n hn).expectedPayoffFrom σ p (.r k) =
      spAlpha hn σ k * (smallProbGame n hn).payoff (.t k) p +
      (1 - spAlpha hn σ k) * (smallProbGame n hn).payoff (.t' k) p := by
  by_cases h0 : k.1 = 0
  · have hk : k = ⟨0, by omega⟩ := Fin.ext h0
    rw [hk, expectedPayoffFrom_r0]; simp only [spAlpha, ↓reduceIte]; ring
  · have ho : (smallProbGame n hn).owner (.r k) = some .circle := by
      simp [smallProbGame, smallProbOwner, h0]
    have h := expectedPayoffFrom_two_edges σ p .circle (.r k) (.t k) (.t' k) ho rfl
      (by intro heq; cases heq)
    rw [(smallProbGame n hn).expectedPayoffFrom_terminal σ p
        (show (smallProbGame n hn).isTerminal (.t k) from rfl),
      (smallProbGame n hn).expectedPayoffFrom_terminal σ p
        (show (smallProbGame n hn).isTerminal (.t' k) from rfl)] at h
    simpa [spAlpha, h0] using h

private theorem expectedPayoffFrom_r_circle {n : ℕ} (hn : 1 ≤ n)
    (σ : (smallProbGame n hn).StrategyProfile) (k : Fin (n + 1)) :
    (smallProbGame n hn).expectedPayoffFrom σ .circle (.r k) = 0 := by
  rw [expectedPayoffFrom_r]; simp [smallProbGame, smallProbPayoff]

theorem expectedPayoffFrom_r_square {n : ℕ} (hn : 1 ≤ n)
    (σ : (smallProbGame n hn).StrategyProfile) (k : Fin (n + 1)) :
    (smallProbGame n hn).expectedPayoffFrom σ .square (.r k) = spAlpha hn σ k := by
  rw [expectedPayoffFrom_r]; simp [smallProbGame, smallProbPayoff]

theorem expectedPayoffFrom_r_diamond {n : ℕ} (hn : 1 ≤ n)
    (σ : (smallProbGame n hn).StrategyProfile) (k : Fin (n + 1)) :
    (smallProbGame n hn).expectedPayoffFrom σ .diamond (.r k) = spAlpha hn σ k := by
  rw [expectedPayoffFrom_r]; simp [smallProbGame, smallProbPayoff]

theorem expectedPayoffFrom_r_pentagon {n : ℕ} (hn : 1 ≤ n)
    (σ : (smallProbGame n hn).StrategyProfile) (k : Fin (n + 1)) :
    (smallProbGame n hn).expectedPayoffFrom σ .pentagon (.r k) = (1 - spAlpha hn σ k) / 2 := by
  rw [expectedPayoffFrom_r]; simp [smallProbGame, smallProbPayoff]; ring

theorem expectedPayoffFrom_r_triangle {n : ℕ} (hn : 1 ≤ n)
    (σ : (smallProbGame n hn).StrategyProfile) (k : Fin (n + 1)) :
    (smallProbGame n hn).expectedPayoffFrom σ .triangle (.r k) =
      (((n - k.1 : ℕ) : ℝ) + 1 - spAlpha hn σ k) / (n + 2 : ℝ) := by
  rw [expectedPayoffFrom_r]; simp only [smallProbGame, smallProbPayoff]; push_cast; ring

theorem expectedPayoffFrom_f {n : ℕ} (hn : 1 ≤ n)
    (σ : (smallProbGame n hn).StrategyProfile) (i : Fin n) (p : SmallProbPlayer) :
    (smallProbGame n hn).expectedPayoffFrom σ p (.f i) =
      (σ .circle).dist (.f i) (.t2 i) * (smallProbGame n hn).payoff (.t2 i) p +
      (1 - (σ .circle).dist (.f i) (.t2 i)) * (smallProbGame n hn).payoff (.t3 i) p := by
  have h := expectedPayoffFrom_two_edges σ p .circle (.f i) (.t2 i) (.t3 i) rfl rfl
    (by intro heq; cases heq)
  rw [(smallProbGame n hn).expectedPayoffFrom_terminal σ p
      (show (smallProbGame n hn).isTerminal (.t2 i) from rfl),
    (smallProbGame n hn).expectedPayoffFrom_terminal σ p
      (show (smallProbGame n hn).isTerminal (.t3 i) from rfl)] at h
  exact h

theorem expectedPayoffFrom_m {n : ℕ} (hn : 1 ≤ n)
    (σ : (smallProbGame n hn).StrategyProfile) (i : Fin n) (p : SmallProbPlayer) :
    (smallProbGame n hn).expectedPayoffFrom σ p (.m i) =
      (σ .circle).dist (.m i) (.t4 i) * (smallProbGame n hn).payoff (.t4 i) p +
      (1 - (σ .circle).dist (.m i) (.t4 i)) * (smallProbGame n hn).payoff (.t5 i) p := by
  have h := expectedPayoffFrom_two_edges σ p .circle (.m i) (.t4 i) (.t5 i) rfl rfl
    (by intro heq; cases heq)
  rw [(smallProbGame n hn).expectedPayoffFrom_terminal σ p
      (show (smallProbGame n hn).isTerminal (.t4 i) from rfl),
    (smallProbGame n hn).expectedPayoffFrom_terminal σ p
      (show (smallProbGame n hn).isTerminal (.t5 i) from rfl)] at h
  exact h

/-- Depth rank on `SmallProbVertex n` strictly decreasing along every edge of the DAG `𝒢^n`. -/
private def spRank {n : ℕ} : SmallProbVertex n → ℕ
  | .s0 => 10
  | .a _ => 9
  | .b _ => 8
  | .c _ => 7
  | .d _ | .g _ => 6
  | .e _ | .h _ => 5
  | .f _ | .j _ => 4
  | .k _ => 3
  | .l _ => 2
  | .m _ | .r _ => 1
  | .t _ | .t' _ | .t0 _ | .t1 _ | .t2 _ | .t3 _ | .t4 _ | .t5 _ | .t6 _ => 0

private theorem spRank_strict {n : ℕ} (hn : 1 ≤ n) {x y : SmallProbVertex n}
    (hy : y ∈ (smallProbGame n hn).edges x) : spRank y < spRank x := by
  cases x <;> simp only [smallProbGame_edges, smallProbEdges, Finset.mem_image, Finset.mem_univ,
    true_and, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] at hy
  · obtain ⟨i, hi⟩ := hy; rw [← hi]; simp [spRank]
  all_goals rcases hy with rfl | rfl <;> simp [spRank]

/-- Invariance of `expectedPayoffFrom` on any edge-closed subset `S` avoiding `v` in the DAG
`𝒢^n`, proved by strong induction on `spRank`. -/
private theorem expectedPayoffFrom_updateAt_of_not_reach {n : ℕ} (hn : 1 ≤ n)
    (σ : (smallProbGame n hn).StrategyProfile) (q : SmallProbPlayer)
    (v u : SmallProbVertex n) (hu : u ∈ (smallProbGame n hn).edges v) (p : SmallProbPlayer)
    (S : Set (SmallProbVertex n)) (hvS : v ∉ S)
    (hclosed : ∀ x ∈ S, ∀ y ∈ (smallProbGame n hn).edges x, y ∈ S) :
    ∀ x ∈ S,
      (smallProbGame n hn).expectedPayoffFrom
          (σ.update q (updateAt (smallProbGame n hn) σ q v u hu)) p x =
        (smallProbGame n hn).expectedPayoffFrom σ p x := by
  let G := smallProbGame n hn
  let σ' := σ.update q (updateAt G σ q v u hu)
  have hmat : ∀ x ∈ S, ∀ y, G.transitionMatrix σ' x y = G.transitionMatrix σ x y := by
    intro x hx y
    have hxv : x ≠ v := fun h => hvS (h ▸ hx)
    by_cases ht : G.edges x = ∅
    · rw [G.transitionMatrix_terminal σ' ht, G.transitionMatrix_terminal σ ht]
    · have hne : (G.edges x).Nonempty := Finset.nonempty_iff_ne_empty.mpr ht
      cases hox : G.owner x with
      | none =>
        rw [G.transitionMatrix_stochastic σ' hne hox, G.transitionMatrix_stochastic σ hne hox]
      | some r =>
        rw [G.transitionMatrix_player σ' hne hox, G.transitionMatrix_player σ hne hox]
        by_cases hrq : r = q
        · subst hrq; simp [σ', StochasticGame.StrategyProfile.update_self, updateAt, hxv]
        · simp [σ', StochasticGame.StrategyProfile.update_of_ne _ hrq]
  suffices h : ∀ r : ℕ, ∀ x ∈ S, spRank x ≤ r →
      G.expectedPayoffFrom σ' p x = G.expectedPayoffFrom σ p x from
    fun x hx => h (spRank x) x hx le_rfl
  intro r
  induction r with
  | zero =>
    intro x _ hr0
    have ht : G.isTerminal x := by
      cases x <;> simp only [spRank] at hr0
      all_goals first | rfl | omega
    rw [G.expectedPayoffFrom_terminal σ' p ht, G.expectedPayoffFrom_terminal σ p ht]
  | succ r ih =>
    intro x hx hr
    by_cases ht : G.edges x = ∅
    · rw [G.expectedPayoffFrom_terminal σ' p ht, G.expectedPayoffFrom_terminal σ p ht]
    · have hne : (G.edges x).Nonempty := Finset.nonempty_iff_ne_empty.mpr ht
      rw [G.expectedPayoffFrom_nonterminal_eq_sum σ' p hne,
        G.expectedPayoffFrom_nonterminal_eq_sum σ p hne]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [hmat x hx y,
        ih y (hclosed x hx y hy) (Nat.lt_succ_iff.mp ((spRank_strict hn hy).trans_le hr))]

/-- Every vertex in `smallProbGame n hn` has expected payoff at most `1`. -/
theorem smallProb_payoff_le_one {n : ℕ} (hn : 1 ≤ n)
    (σ : (smallProbGame n hn).StrategyProfile) (p : SmallProbPlayer) (v : SmallProbVertex n) :
    (smallProbGame n hn).expectedPayoffFrom σ p v ≤ 1 :=
  (smallProbGame n hn).expectedPayoffFrom_le_one σ p v

/-- Every vertex in `smallProbGame n hn` has nonnegative expected payoff. -/
theorem smallProb_payoff_nonneg {n : ℕ} (hn : 1 ≤ n)
    (σ : (smallProbGame n hn).StrategyProfile) (p : SmallProbPlayer) (v : SmallProbVertex n) :
    0 ≤ (smallProbGame n hn).expectedPayoffFrom σ p v :=
  (smallProbGame n hn).expectedPayoffFrom_nonneg σ p v

/-- Helper: strict convexity of `[0, 1]`-bounded averages. If `p * x + (1 - p) * y = 1` with
`p, x, y ∈ [0, 1]` and `0 < p`, then `x = 1`; and if `p < 1`, then `y = 1`. -/
private theorem eq_one_of_convex_eq_one {p x y : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hx1 : x ≤ 1) (hy1 : y ≤ 1) (heq : p * x + (1 - p) * y = 1) :
    (0 < p → x = 1) ∧ (p < 1 → y = 1) := by
  constructor
  · intro hp; nlinarith
  · intro hp; nlinarith

/-- Helper: if `(n : ℝ)⁻¹ * ∑ i : Fin n, f i = 1` with `f i ≤ 1` for all `i`, then `f i = 1`
for every `i : Fin n`. -/
private theorem eq_one_of_avg_eq_one {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℝ)
    (hle : ∀ i, f i ≤ 1) (havg : (n : ℝ)⁻¹ * ∑ i : Fin n, f i = 1) (i : Fin n) :
    f i = 1 := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum : ∑ j : Fin n, f j = (n : ℝ) := by
    have := congrArg ((n : ℝ) * ·) havg
    rwa [← mul_assoc, mul_inv_cancel₀ hn0.ne', one_mul, mul_one] at this
  have hdiff : ∑ j : Fin n, (1 - f j) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hsum, sub_self]
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (hle j))).mp hdiff
    i (Finset.mem_univ i)
  linarith

/-- Helper: if `v` is owned by `q` and has two edges `{u₁, u₂}` where `circle` gets `0` at `u₂`
and `≤ 1` at `u₁`, then `expectedPayoffFrom σ .circle v = 1` forces `(σ q).dist v u₁ = 1` and
`expectedPayoffFrom σ .circle u₁ = 1`. -/
private theorem det_first_of_circle_one {n : ℕ} (hn : 1 ≤ n)
    (σ : (smallProbGame n hn).StrategyProfile) (q : SmallProbPlayer) (v u₁ u₂ : SmallProbVertex n)
    (ho : (smallProbGame n hn).owner v = some q)
    (he : (smallProbGame n hn).edges v = {u₁, u₂}) (hne : u₁ ≠ u₂)
    (hv1 : (smallProbGame n hn).expectedPayoffFrom σ .circle v = 1)
    (hu₂0 : (smallProbGame n hn).expectedPayoffFrom σ .circle u₂ = 0) :
    (σ q).dist v u₁ = 1 ∧ (smallProbGame n hn).expectedPayoffFrom σ .circle u₁ = 1 := by
  have h := expectedPayoffFrom_two_edges σ .circle q v u₁ u₂ ho he hne
  rw [hv1, hu₂0, mul_zero, add_zero] at h
  have hp0 : 0 ≤ (σ q).dist v u₁ := (σ q).nonneg v u₁
  have hp1 : (σ q).dist v u₁ ≤ 1 := by
    have h1 := (σ q).sum_eq_one v ho (by rw [he]; exact ⟨u₁, by simp⟩)
    rw [he, Finset.sum_pair hne] at h1
    linarith [(σ q).nonneg v u₂]
  have hx1 : (smallProbGame n hn).expectedPayoffFrom σ .circle u₁ ≤ 1 :=
    smallProb_payoff_le_one hn σ .circle u₁
  have hx0 : 0 ≤ (smallProbGame n hn).expectedPayoffFrom σ .circle u₁ :=
    smallProb_payoff_nonneg hn σ .circle u₁
  constructor <;> nlinarith

/-- Symmetric helper when `circle` gets `0` at `u₁` (forces `(σ q).dist v u₁ = 0` and
`expectedPayoffFrom σ .circle u₂ = 1`). -/
private theorem det_second_of_circle_one {n : ℕ} (hn : 1 ≤ n)
    (σ : (smallProbGame n hn).StrategyProfile) (q : SmallProbPlayer) (v u₁ u₂ : SmallProbVertex n)
    (ho : (smallProbGame n hn).owner v = some q)
    (he : (smallProbGame n hn).edges v = {u₁, u₂}) (hne : u₁ ≠ u₂)
    (hv1 : (smallProbGame n hn).expectedPayoffFrom σ .circle v = 1)
    (hu₁0 : (smallProbGame n hn).expectedPayoffFrom σ .circle u₁ = 0) :
    (σ q).dist v u₁ = 0 ∧ (smallProbGame n hn).expectedPayoffFrom σ .circle u₂ = 1 := by
  have h := expectedPayoffFrom_two_edges σ .circle q v u₁ u₂ ho he hne
  rw [hv1, hu₁0, mul_zero, zero_add] at h
  have hp0 : 0 ≤ (σ q).dist v u₁ := (σ q).nonneg v u₁
  have hp1 : (σ q).dist v u₁ ≤ 1 := by
    have h1 := (σ q).sum_eq_one v ho (by rw [he]; exact ⟨u₁, by simp⟩)
    rw [he, Finset.sum_pair hne] at h1
    linarith [(σ q).nonneg v u₂]
  have hx1 : (smallProbGame n hn).expectedPayoffFrom σ .circle u₂ ≤ 1 :=
    smallProb_payoff_le_one hn σ .circle u₂
  have hx0 : 0 ≤ (smallProbGame n hn).expectedPayoffFrom σ .circle u₂ :=
    smallProb_payoff_nonneg hn σ .circle u₂
  constructor <;> nlinarith

/-- Every vertex strictly below `v` (by `spRank`) or in a different `mul_{i'}` gadget cannot reach
`v`, so `expectedPayoffFrom` is unchanged under `updateAt` at `v`. -/
private theorem expectedPayoffFrom_updateAt_lt_rank {n : ℕ} (hn : 1 ≤ n)
    (σ : (smallProbGame n hn).StrategyProfile) (q : SmallProbPlayer)
    (v u : SmallProbVertex n) (hu : u ∈ (smallProbGame n hn).edges v) (p : SmallProbPlayer)
    {x : SmallProbVertex n} (hr : spRank x < spRank v) :
    (smallProbGame n hn).expectedPayoffFrom
        (σ.update q (updateAt (smallProbGame n hn) σ q v u hu)) p x =
      (smallProbGame n hn).expectedPayoffFrom σ p x :=
  expectedPayoffFrom_updateAt_of_not_reach hn σ q v u hu p
    {y | spRank y < spRank v} (by simp)
    (fun _ hx _ hy => (spRank_strict hn hy).trans hx) x hr

/-- Gadget index of a `mul_i` vertex (`none` for `s0` and `def_k` vertices). -/
private def spGadget {n : ℕ} : SmallProbVertex n → Option (Fin n)
  | .a i | .b i | .c i | .d i | .e i | .f i | .g i | .h i | .j i | .k i | .l i | .m i
  | .t0 i | .t1 i | .t2 i | .t3 i | .t4 i | .t5 i | .t6 i => some i
  | .s0 | .r _ | .t _ | .t' _ => none

private theorem expectedPayoffFrom_updateAt_other_gadget {n : ℕ} (hn : 1 ≤ n)
    (σ : (smallProbGame n hn).StrategyProfile) (q : SmallProbPlayer)
    (v u : SmallProbVertex n) (hu : u ∈ (smallProbGame n hn).edges v) (p : SmallProbPlayer)
    {i j : Fin n} (hv : spGadget v = some i) (hij : j ≠ i) :
    (smallProbGame n hn).expectedPayoffFrom
        (σ.update q (updateAt (smallProbGame n hn) σ q v u hu)) p (.a j) =
      (smallProbGame n hn).expectedPayoffFrom σ p (.a j) := by
  refine expectedPayoffFrom_updateAt_of_not_reach hn σ q v u hu p
    {y | y ≠ .s0 ∧ (spGadget y = some j ∨ spGadget y = none)}
    (by simp [hv, hij.symm]) (fun x hx y hy => ?_) (.a j) ⟨by simp, Or.inl rfl⟩
  cases x <;> simp only [smallProbGame_edges, smallProbEdges, spGadget, Set.mem_ofPred_eq,
    ne_eq, not_true_eq_false, false_and, Finset.mem_insert, Finset.mem_singleton,
    Finset.notMem_empty] at hx hy
  all_goals rcases hy with rfl | rfl <;>
    refine ⟨by simp, ?_⟩ <;>
    simp only [spGadget, Option.some.injEq, reduceCtorEq, or_false, or_true] at hx ⊢ <;>
    exact hx.2

/-- Switching `q` at `v` (with `spGadget v = some i` and `G.owner v = some q`) to `u ∈ edges v`
sets the new expected payoff from `v` equal to the old expected payoff from `u`! -/
private theorem expectedPayoffFrom_updateAt_self {n : ℕ} (hn : 1 ≤ n)
    (σ : (smallProbGame n hn).StrategyProfile) (q : SmallProbPlayer)
    (v u : SmallProbVertex n) (ho : (smallProbGame n hn).owner v = some q)
    (hu : u ∈ (smallProbGame n hn).edges v) (p : SmallProbPlayer) :
    (smallProbGame n hn).expectedPayoffFrom
        (σ.update q (updateAt (smallProbGame n hn) σ q v u hu)) p v =
      (smallProbGame n hn).expectedPayoffFrom σ p u := by
  let σ' := σ.update q (updateAt (smallProbGame n hn) σ q v u hu)
  have hne : ((smallProbGame n hn).edges v).Nonempty := ⟨u, hu⟩
  rw [(smallProbGame n hn).expectedPayoffFrom_nonterminal_eq_sum σ' p hne]
  have hterm : ∀ w ∈ (smallProbGame n hn).edges v,
      (smallProbGame n hn).transitionMatrix σ' v w *
        (smallProbGame n hn).expectedPayoffFrom σ' p w =
      if w = u then (smallProbGame n hn).expectedPayoffFrom σ p u else 0 := by
    intro w hw
    rw [(smallProbGame n hn).transitionMatrix_player σ' hne ho w]
    simp only [σ', StochasticGame.StrategyProfile.update_self, updateAt, ↓reduceIte]
    split_ifs with hwu
    · subst hwu; rw [one_mul]
      exact expectedPayoffFrom_updateAt_lt_rank hn σ q v w hu p (spRank_strict hn hu)
    · rw [zero_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ u]
  simp [hu]

/-- Along any chain `a i → ... → v` inside `mul_i`, if `σ` is an NE and deviating at `v` to `u`
leaves `a i`'s payoff increased by `c * (E(u) - E(v))` with `c > 0`, then `E(u) ≤ E(v)`.
Concretely, we state the local optimality principle for each vertex in `mul_i` that is reached
with positive probability. -/
private theorem ne_local_opt_of_linear {n : ℕ} (hn : 1 ≤ n)
    (σ : (smallProbGame n hn).StrategyProfile) (hNE : (smallProbGame n hn).IsNashEquilibrium σ)
    (q : SmallProbPlayer) (i : Fin n) (v u : SmallProbVertex n)
    (hv : spGadget v = some i) (hu : u ∈ (smallProbGame n hn).edges v) (c : ℝ) (hc : 0 < c)
    (hdiff : (smallProbGame n hn).expectedPayoffFrom
        (σ.update q (updateAt (smallProbGame n hn) σ q v u hu)) q (.a i) -
      (smallProbGame n hn).expectedPayoffFrom σ q (.a i) =
      c * ((smallProbGame n hn).expectedPayoffFrom σ q u -
        (smallProbGame n hn).expectedPayoffFrom σ q v)) :
    (smallProbGame n hn).expectedPayoffFrom σ q u ≤
      (smallProbGame n hn).expectedPayoffFrom σ q v := by
  let σ' := σ.update q (updateAt (smallProbGame n hn) σ q v u hu)
  have hle := hNE q (updateAt (smallProbGame n hn) σ q v u hu)
  rw [(smallProbGame n hn).expectedPayoff_eq_init, (smallProbGame n hn).expectedPayoff_eq_init,
    smallProbGame_init, expectedPayoffFrom_s0 hn σ', expectedPayoffFrom_s0 hn σ] at hle
  have hsum_diff :
      (∑ j : Fin n, (smallProbGame n hn).expectedPayoffFrom σ' q (.a j)) -
      (∑ j : Fin n, (smallProbGame n hn).expectedPayoffFrom σ q (.a j)) =
      (smallProbGame n hn).expectedPayoffFrom σ' q (.a i) -
      (smallProbGame n hn).expectedPayoffFrom σ q (.a i) := by
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hzero : ∑ j ∈ Finset.univ.erase i,
        ((smallProbGame n hn).expectedPayoffFrom σ' q (.a j) -
          (smallProbGame n hn).expectedPayoffFrom σ q (.a j)) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        rw [expectedPayoffFrom_updateAt_other_gadget hn σ q v u hu q hv (Finset.mem_erase.mp hj).1,
          sub_self]
    rw [hzero, add_zero]
  have hn0 : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  have h0 : (n : ℝ)⁻¹ * (c * ((smallProbGame n hn).expectedPayoffFrom σ q u -
      (smallProbGame n hn).expectedPayoffFrom σ q v)) ≤ 0 := by
    rw [← hdiff, ← hsum_diff, mul_sub]; linarith
  have hnc : 0 < (n : ℝ)⁻¹ * c := mul_pos hn0 hc
  nlinarith

/-- Inside `mul_i`, if `σ` is an NE with `expectedPayoff σ .circle = 1`, then `a i` goes
deterministically to `b i` and `b i` goes deterministically to `c i`, so `E(○, c_i) = 1`. -/
private theorem smallProb_a_b_det {n : ℕ} (hn : 1 ≤ n)
    (σ : (smallProbGame n hn).StrategyProfile)
    (hcirc : (smallProbGame n hn).expectedPayoff σ .circle = 1) (i : Fin n) :
    (σ .triangle).dist (.a i) (.b i) = 1 ∧
    (σ .pentagon).dist (.b i) (.c i) = 1 ∧
    (smallProbGame n hn).expectedPayoffFrom σ .circle (.c i) = 1 := by
  rw [(smallProbGame n hn).expectedPayoff_eq_init, smallProbGame_init,
    expectedPayoffFrom_s0] at hcirc
  have ha1 : (smallProbGame n hn).expectedPayoffFrom σ .circle (.a i) = 1 :=
    eq_one_of_avg_eq_one hn _ (fun j => smallProb_payoff_le_one hn σ .circle (.a j)) hcirc i
  have ht0 : (smallProbGame n hn).expectedPayoffFrom σ .circle (.t0 i) = 0 := by
    rw [(smallProbGame n hn).expectedPayoffFrom_terminal σ .circle
      (show (smallProbGame n hn).isTerminal (.t0 i) from rfl)]; rfl
  obtain ⟨hab, hb1⟩ := det_first_of_circle_one hn σ .triangle (.a i) (.b i) (.t0 i) rfl rfl
    (by intro h; cases h) ha1 ht0
  have ht1 : (smallProbGame n hn).expectedPayoffFrom σ .circle (.t1 i) = 0 := by
    rw [(smallProbGame n hn).expectedPayoffFrom_terminal σ .circle
      (show (smallProbGame n hn).isTerminal (.t1 i) from rfl)]; rfl
  obtain ⟨hbc, hc1⟩ := det_first_of_circle_one hn σ .pentagon (.b i) (.c i) (.t1 i) rfl rfl
    (by intro h; cases h) hb1 ht1
  exact ⟨hab, hbc, hc1⟩

/-- **Claim (`claim:beta`, `main.tex:1080-1082`)**: In any stationary NE `σ` of `𝒢^n` where
player `○` achieves payoff `1`, player `◇` strictly randomizes at `c_i`: `0 < β_i < 1`. -/
theorem smallProb_claim_beta {n : ℕ} (hn : 1 ≤ n)
    (σ : (smallProbGame n hn).StrategyProfile) (hNE : (smallProbGame n hn).IsNashEquilibrium σ)
    (hcirc : (smallProbGame n hn).expectedPayoff σ .circle = 1) (i : Fin n) :
    0 < (σ .diamond).dist (.c i) (.d i) ∧ (σ .diamond).dist (.c i) (.d i) < 1 := by
  let G := smallProbGame n hn
  obtain ⟨hab, hbc, _⟩ := smallProb_a_b_det hn σ hcirc i
  have ha_eq : ∀ p, G.expectedPayoffFrom σ p (.a i) = G.expectedPayoffFrom σ p (.c i) := fun p => by
    rw [expectedPayoffFrom_two_edges σ p .triangle (.a i) (.b i)
      (.t0 i) rfl rfl (by intro h; cases h),
      hab, one_mul, sub_self, zero_mul, add_zero,
      expectedPayoffFrom_two_edges σ p .pentagon (.b i) (.c i)
        (.t1 i) rfl rfl (by intro h; cases h),
      hbc, one_mul, sub_self, zero_mul, add_zero]
  -- Deviation by `triangle` at `a i` to `t0 i` cannot be profitable
  have htri_le : G.expectedPayoffFrom σ .triangle (.t0 i) ≤
    G.expectedPayoffFrom σ .triangle (.c i) := by
    rw [← ha_eq .triangle]
    have hu_t0 : (.t0 i : SmallProbVertex n) ∈ (smallProbGame n hn).edges (.a i) := by
      simp [smallProbGame_edges, smallProbEdges]
    refine ne_local_opt_of_linear hn σ hNE .triangle i (.a i) (.t0 i) rfl hu_t0 1 one_pos ?_
    rw [expectedPayoffFrom_updateAt_self hn σ .triangle (.a i) (.t0 i) rfl hu_t0 .triangle,
      one_mul]
  -- Deviation by `pentagon` at `b i` to `t1 i` cannot be profitable
  have hpent_le : G.expectedPayoffFrom σ .pentagon (.t1 i) ≤
    G.expectedPayoffFrom σ .pentagon (.c i) := by
    have hb_eq : G.expectedPayoffFrom σ .pentagon (.b i) =
      G.expectedPayoffFrom σ .pentagon (.c i) := by
      rw [expectedPayoffFrom_two_edges σ .pentagon .pentagon (.b i) (.c i) (.t1 i) rfl rfl
        (by intro h; cases h), hbc, one_mul, sub_self, zero_mul, add_zero]
    rw [← hb_eq]
    have hu : (.t1 i : SmallProbVertex n) ∈ (smallProbGame n hn).edges (.b i) := by
      simp [smallProbGame_edges, smallProbEdges]
    refine ne_local_opt_of_linear hn σ hNE .pentagon i (.b i) (.t1 i) rfl hu 1 one_pos ?_
    let σ' := σ.update .pentagon (updateAt (smallProbGame n hn) σ .pentagon (.b i) (.t1 i) hu)
    have ha' : G.expectedPayoffFrom σ' .pentagon (.a i) =
      G.expectedPayoffFrom σ' .pentagon (.b i) := by
      rw [expectedPayoffFrom_two_edges σ' .pentagon .triangle (.a i) (.b i) (.t0 i) rfl rfl
        (by intro h; cases h)]
      have : (σ' .triangle).dist (.a i) (.b i) = 1 := by
        simpa [σ', StochasticGame.StrategyProfile.update_of_ne] using hab
      rw [this, one_mul, sub_self, zero_mul, add_zero]
    rw [ha']
    dsimp only [G, σ']
    rw [expectedPayoffFrom_updateAt_self hn σ .pentagon (.b i) (.t1 i) rfl hu .pentagon,
      ha_eq .pentagon, hb_eq, one_mul]
  -- Upper bound on `triangle` from `d i`: at most `((n - 1 - i) + 1) / (n + 2)`
  have htri_d : G.expectedPayoffFrom σ .triangle (.d i) ≤
      (((n - 1 - i.1 : ℕ) : ℝ) + 1) / (n + 2 : ℝ) := by
    have hpos : (0 : ℝ) < (n + 2 : ℝ) := by positivity
    have hr : G.expectedPayoffFrom σ .triangle (.r (spHi i)) ≤
        (((n - 1 - i.1 : ℕ) : ℝ) + 1) / (n + 2 : ℝ) := by
      rw [expectedPayoffFrom_r_triangle]
      have heq : n - (spHi i).1 = n - 1 - i.1 := by
        simp [spHi]; omega
      rw [heq]
      have hα := (spAlpha_mem_Icc hn σ (spHi i)).1
      exact div_le_div_of_nonneg_right (by linarith) hpos.le
    have hf : G.expectedPayoffFrom σ .triangle (.f i) ≤
        (((n - 1 - i.1 : ℕ) : ℝ) + 1) / (n + 2 : ℝ) := by
      rw [expectedPayoffFrom_f]; simp only [smallProbGame, smallProbPayoff]
      have hγ0 : 0 ≤ (σ .circle).dist (.f i) (.t2 i) := (σ .circle).nonneg _ _
      have hγ1 : (σ .circle).dist (.f i) (.t2 i) ≤ 1 := by
        have h1 := (σ .circle).sum_eq_one (.f i) rfl ⟨.t2 i, by simp [smallProbGame_edges,
          smallProbEdges]⟩
        have hedges : G.edges (.f i) = {.t2 i, .t3 i} := rfl
        rw [hedges, Finset.sum_pair (by intro h; cases h)] at h1
        linarith [(σ .circle).nonneg (.f i) (.t3 i)]
      push_cast
      have hle : ((n - 1 - i.1 : ℕ) : ℝ) / (n + 2 : ℝ) ≤
          (((n - 1 - i.1 : ℕ) : ℝ) + 1) / (n + 2 : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hpos.le
      nlinarith
    have he : G.expectedPayoffFrom σ .triangle (.e i) ≤
        (((n - 1 - i.1 : ℕ) : ℝ) + 1) / (n + 2 : ℝ) := by
      rw [expectedPayoffFrom_two_edges σ .triangle .triangle (.e i) (.r (spHi i)) (.f i) rfl rfl
        (by intro h; cases h)]
      have hp0 : 0 ≤ (σ .triangle).dist (.e i) (.r (spHi i)) := (σ .triangle).nonneg _ _
      have hp1 : (σ .triangle).dist (.e i) (.r (spHi i)) ≤ 1 := by
        have h1 := (σ .triangle).sum_eq_one (.e i) rfl ⟨.f i, by simp [smallProbGame_edges,
          smallProbEdges]⟩
        have hedges : G.edges (.e i) = {.r (spHi i), .f i} := rfl
        rw [hedges, Finset.sum_pair (by intro h; cases h)] at h1
        linarith [(σ .triangle).nonneg (.e i) (.f i)]
      nlinarith
    rw [expectedPayoffFrom_two_edges σ .triangle .square (.d i) (.r (spHi i)) (.e i) rfl rfl
      (by intro h; cases h)]
    have hp0 : 0 ≤ (σ .square).dist (.d i) (.r (spHi i)) := (σ .square).nonneg _ _
    have hp1 : (σ .square).dist (.d i) (.r (spHi i)) ≤ 1 := by
      have h1 := (σ .square).sum_eq_one (.d i) rfl ⟨.e i, by simp [smallProbGame_edges,
        smallProbEdges]⟩
      have hedges : G.edges (.d i) = {.r (spHi i), .e i} := rfl
      rw [hedges, Finset.sum_pair (by intro h; cases h)] at h1
      linarith [(σ .square).nonneg (.d i) (.e i)]
    nlinarith
  -- Upper bound on `pentagon` from `g i`: at most `1/2` (raw `1` normalized by `/2`)
  have hpent_g : G.expectedPayoffFrom σ .pentagon (.g i) ≤ 1 / 2 := by
    have hr : G.expectedPayoffFrom σ .pentagon (.r (spLo i)) ≤ 1 / 2 := by
      rw [expectedPayoffFrom_r_pentagon]; linarith [(spAlpha_mem_Icc hn σ (spLo i)).1]
    have hm : G.expectedPayoffFrom σ .pentagon (.m i) ≤ 1 / 2 := by
      rw [expectedPayoffFrom_m]; simp only [smallProbGame, smallProbPayoff, mul_zero, zero_add]
      linarith [(σ .circle).nonneg (.m i) (.t4 i)]
    have hl : G.expectedPayoffFrom σ .pentagon (.l i) ≤ 1 / 2 := by
      rw [expectedPayoffFrom_two_edges σ .pentagon .pentagon (.l i) (.m i) (.r (spLo i)) rfl rfl
        (by intro h; cases h)]
      have hp0 := (σ .pentagon).nonneg (.l i) (.m i)
      have hp1 : (σ .pentagon).dist (.l i) (.m i) ≤ 1 := by
        have h1 := (σ .pentagon).sum_eq_one (.l i) rfl ⟨.m i, by simp [smallProbGame_edges,
          smallProbEdges]⟩
        have hedges : G.edges (.l i) = {.m i, .r (spLo i)} := rfl
        rw [hedges, Finset.sum_pair (by intro h; cases h)] at h1
        linarith [(σ .pentagon).nonneg (.l i) (.r (spLo i))]
      nlinarith
    have hk : G.expectedPayoffFrom σ .pentagon (.k i) ≤ 1 / 2 := by
      rw [expectedPayoffFrom_two_edges σ .pentagon .diamond (.k i) (.l i) (.r (spLo i)) rfl rfl
        (by intro h; cases h)]
      have hp0 := (σ .diamond).nonneg (.k i) (.l i)
      have hp1 : (σ .diamond).dist (.k i) (.l i) ≤ 1 := by
        have h1 := (σ .diamond).sum_eq_one (.k i) rfl ⟨.l i, by simp [smallProbGame_edges,
          smallProbEdges]⟩
        have hedges : G.edges (.k i) = {.l i, .r (spLo i)} := rfl
        rw [hedges, Finset.sum_pair (by intro h; cases h)] at h1
        linarith [(σ .diamond).nonneg (.k i) (.r (spLo i))]
      nlinarith
    have hj : G.expectedPayoffFrom σ .pentagon (.j i) ≤ 1 / 2 := by
      rw [expectedPayoffFrom_two_edges σ .pentagon .circle (.j i) (.k i) (.t6 i) rfl rfl
        (by intro h; cases h),
        G.expectedPayoffFrom_terminal σ .pentagon (show G.isTerminal (.t6 i) from rfl)]
      simp only [G, smallProbGame_payoff, smallProbPayoff]
      have hp0 := (σ .circle).nonneg (.j i) (.k i)
      have hp1 : (σ .circle).dist (.j i) (.k i) ≤ 1 := by
        have h1 := (σ .circle).sum_eq_one (.j i) rfl ⟨.k i, by simp [smallProbGame_edges,
          smallProbEdges]⟩
        have hedges : G.edges (.j i) = {.k i, .t6 i} := rfl
        rw [hedges, Finset.sum_pair (by intro h; cases h)] at h1
        linarith [(σ .circle).nonneg (.j i) (.t6 i)]
      nlinarith
    have hh : G.expectedPayoffFrom σ .pentagon (.h i) ≤ 1 / 2 := by
      rw [expectedPayoffFrom_two_edges σ .pentagon .triangle (.h i) (.j i) (.r (spLo i)) rfl rfl
        (by intro h; cases h)]
      have hp0 := (σ .triangle).nonneg (.h i) (.j i)
      have hp1 : (σ .triangle).dist (.h i) (.j i) ≤ 1 := by
        have h1 := (σ .triangle).sum_eq_one (.h i) rfl ⟨.j i, by simp [smallProbGame_edges,
          smallProbEdges]⟩
        have hedges : G.edges (.h i) = {.j i, .r (spLo i)} := rfl
        rw [hedges, Finset.sum_pair (by intro h; cases h)] at h1
        linarith [(σ .triangle).nonneg (.h i) (.r (spLo i))]
      nlinarith
    rw [expectedPayoffFrom_two_edges σ .pentagon .square (.g i) (.h i) (.r (spLo i)) rfl rfl
      (by intro h; cases h)]
    have hp0 := (σ .square).nonneg (.g i) (.h i)
    have hp1 : (σ .square).dist (.g i) (.h i) ≤ 1 := by
      have h1 := (σ .square).sum_eq_one (.g i) rfl ⟨.h i, by simp [smallProbGame_edges,
        smallProbEdges]⟩
      have hedges : G.edges (.g i) = {.h i, .r (spLo i)} := rfl
      rw [hedges, Finset.sum_pair (by intro h; cases h)] at h1
      linarith [(σ .square).nonneg (.g i) (.r (spLo i))]
    nlinarith
  have hβ0 : 0 ≤ (σ .diamond).dist (.c i) (.d i) := (σ .diamond).nonneg _ _
  have hβ1 : (σ .diamond).dist (.c i) (.d i) ≤ 1 := by
    have h1 := (σ .diamond).sum_eq_one (.c i) rfl ⟨.d i, by simp [smallProbGame_edges,
      smallProbEdges]⟩
    have hedges : G.edges (.c i) = {.d i, .g i} := rfl
    rw [hedges, Finset.sum_pair (by intro h; cases h)] at h1
    linarith [(σ .diamond).nonneg (.c i) (.g i)]
  constructor
  · by_contra hle0
    have hβ_eq0 : (σ .diamond).dist (.c i) (.d i) = 0 := le_antisymm (not_lt.mp hle0) hβ0
    rw [expectedPayoffFrom_two_edges σ .pentagon .diamond (.c i) (.d i) (.g i) rfl rfl
      (by intro h; cases h), hβ_eq0, zero_mul, zero_add, sub_zero, one_mul,
      G.expectedPayoffFrom_terminal σ .pentagon (show G.isTerminal (.t1 i) from rfl)] at hpent_le
    simp only [G, smallProbGame_payoff, smallProbPayoff] at hpent_le
    linarith
  · by_contra hge1
    have hβ_eq1 : (σ .diamond).dist (.c i) (.d i) = 1 := le_antisymm hβ1 (not_lt.mp hge1)
    rw [expectedPayoffFrom_two_edges σ .triangle .diamond (.c i) (.d i) (.g i) rfl rfl
      (by intro h; cases h), hβ_eq1, one_mul, sub_self, zero_mul, add_zero,
      G.expectedPayoffFrom_terminal σ .triangle (show G.isTerminal (.t0 i) from rfl)] at htri_le
    simp only [G, smallProbGame_payoff, smallProbPayoff] at htri_le
    have hpos : (0 : ℝ) < (n + 2 : ℝ) := by positivity
    have hlt : (((n - 1 - i.1 : ℕ) : ℝ) + 1) / (n + 2 : ℝ) <
        (((n - 1 - i.1 : ℕ) : ℝ) + 9 / 8) / (n + 2 : ℝ) :=
      div_lt_div_of_pos_right (by norm_num) hpos
    linarith

/-- Helper: from `claim_beta` and `expectedPayoff σ .circle = 1`, `d_i → e_i → f_i` and
`g_i → h_i → j_i` are all deterministic. -/
private theorem smallProb_d_e_g_h_det {n : ℕ} (hn : 1 ≤ n)
    (σ : (smallProbGame n hn).StrategyProfile) (hNE : (smallProbGame n hn).IsNashEquilibrium σ)
    (hcirc : (smallProbGame n hn).expectedPayoff σ .circle = 1) (i : Fin n) :
    (σ .square).dist (.d i) (.r (spHi i)) = 0 ∧
    (σ .triangle).dist (.e i) (.r (spHi i)) = 0 ∧
    (σ .square).dist (.g i) (.h i) = 1 ∧
    (σ .triangle).dist (.h i) (.j i) = 1 ∧
    (smallProbGame n hn).expectedPayoffFrom σ .circle (.j i) = 1 := by
  obtain ⟨_, _, hc1⟩ := smallProb_a_b_det hn σ hcirc i
  obtain ⟨hβ0, hβ1⟩ := smallProb_claim_beta hn σ hNE hcirc i
  have hc_eq := expectedPayoffFrom_two_edges σ .circle .diamond (.c i) (.d i) (.g i) rfl rfl
    (by intro h; cases h)
  rw [hc1] at hc_eq
  have hβ_le : (σ .diamond).dist (.c i) (.d i) ≤ 1 := le_of_lt hβ1
  have h1 := eq_one_of_convex_eq_one hβ0.le hβ_le (smallProb_payoff_le_one hn σ .circle (.d i))
    (smallProb_payoff_le_one hn σ .circle (.g i)) hc_eq.symm
  have hd1 := h1.1 hβ0
  have hg1 := h1.2 hβ1
  obtain ⟨hd0, he1⟩ := det_second_of_circle_one hn σ .square (.d i) (.r (spHi i)) (.e i) rfl rfl
    (by intro h; cases h) hd1 (expectedPayoffFrom_r_circle hn σ _)
  obtain ⟨he0, _⟩ := det_second_of_circle_one hn σ .triangle (.e i) (.r (spHi i)) (.f i) rfl rfl
    (by intro h; cases h) he1 (expectedPayoffFrom_r_circle hn σ _)
  obtain ⟨hg_det, hh1⟩ := det_first_of_circle_one hn σ .square (.g i) (.h i) (.r (spLo i)) rfl rfl
    (by intro h; cases h) hg1 (expectedPayoffFrom_r_circle hn σ _)
  obtain ⟨hh_det, hj1⟩ := det_first_of_circle_one hn σ .triangle (.h i) (.j i) (.r (spLo i)) rfl rfl
    (by intro h; cases h) hh1 (expectedPayoffFrom_r_circle hn σ _)
  exact ⟨hd0, he0, hg_det, hh_det, hj1⟩

/-- **Claim (`claim:gamma`, `main.tex:1093-1095`)**: `γ_i = α_i`, i.e., player `○`'s probability
of playing `t_{i2}` at `f_i` equals `α_i = σ_○(r_i)(t_i)`. -/
theorem smallProb_claim_gamma {n : ℕ} (hn : 1 ≤ n)
    (σ : (smallProbGame n hn).StrategyProfile) (hNE : (smallProbGame n hn).IsNashEquilibrium σ)
    (hcirc : (smallProbGame n hn).expectedPayoff σ .circle = 1) (i : Fin n) :
    (σ .circle).dist (.f i) (.t2 i) = spAlpha hn σ (spHi i) := by
  let G := smallProbGame n hn
  obtain ⟨hab, hbc, _⟩ := smallProb_a_b_det hn σ hcirc i
  obtain ⟨hβ0, _⟩ := smallProb_claim_beta hn σ hNE hcirc i
  obtain ⟨hd0, he0, _, _, _⟩ := smallProb_d_e_g_h_det hn σ hNE hcirc i
  -- Payoff at `f_i` for `square` is `γ_i`, for `triangle` is `(d_i + 1 - γ_i) / (n + 2)`
  have hf_sq : G.expectedPayoffFrom σ .square (.f i) = (σ .circle).dist (.f i) (.t2 i) := by
    rw [expectedPayoffFrom_f]; simp [smallProbGame_payoff, smallProbPayoff]
  have hf_tri : G.expectedPayoffFrom σ .triangle (.f i) =
      (((n - 1 - i.1 : ℕ) : ℝ) + 1 - (σ .circle).dist (.f i) (.t2 i)) / (n + 2 : ℝ) := by
    rw [expectedPayoffFrom_f]; simp only [smallProbGame_payoff, smallProbPayoff]; push_cast; ring
  have hd_eq : ∀ p, G.expectedPayoffFrom σ p (.d i) = G.expectedPayoffFrom σ p (.f i) := fun p => by
    rw [expectedPayoffFrom_two_edges σ p .square (.d i) (.r (spHi i)) (.e i) rfl rfl
        (by intro h; cases h), hd0, zero_mul, zero_add, sub_zero, one_mul,
      expectedPayoffFrom_two_edges σ p .triangle (.e i) (.r (spHi i)) (.f i) rfl rfl
        (by intro h; cases h), he0, zero_mul, zero_add, sub_zero, one_mul]
  have he_eq : ∀ p, G.expectedPayoffFrom σ p (.e i) = G.expectedPayoffFrom σ p (.f i) := fun p => by
    rw [expectedPayoffFrom_two_edges σ p .triangle (.e i) (.r (spHi i)) (.f i) rfl rfl
      (by intro h; cases h), he0, zero_mul, zero_add, sub_zero, one_mul]
  -- Deviation by `square` at `d i` to `r (hiIdx i)` gives `α_i ≤ γ_i`
  have hge : spAlpha hn σ (spHi i) ≤ (σ .circle).dist (.f i) (.t2 i) := by
    rw [← expectedPayoffFrom_r_square hn σ (spHi i), ← hf_sq, ← hd_eq .square]
    have hu : (.r (spHi i) : SmallProbVertex n) ∈ (smallProbGame n hn).edges (.d i) := by
      simp [smallProbGame_edges, smallProbEdges]
    refine ne_local_opt_of_linear hn σ hNE .square i (.d i) (.r (spHi i)) rfl hu
      ((σ .diamond).dist (.c i) (.d i)) hβ0 ?_
    let σ' := σ.update .square (updateAt (smallProbGame n hn) σ .square (.d i) (.r (spHi i)) hu)
    have hdiff_a : ∀ σ₀ : G.StrategyProfile,
        (σ₀ .triangle).dist (.a i) (.b i) = 1 → (σ₀ .pentagon).dist (.b i) (.c i) = 1 →
        (σ₀ .diamond).dist (.c i) (.d i) = (σ .diamond).dist (.c i) (.d i) →
        G.expectedPayoffFrom σ₀ .square (.a i) =
          (σ .diamond).dist (.c i) (.d i) * G.expectedPayoffFrom σ₀ .square (.d i) +
          (1 - (σ .diamond).dist (.c i) (.d i)) * G.expectedPayoffFrom σ₀ .square (.g i) := by
      intro σ₀ ha₀ hb₀ hc₀
      rw [expectedPayoffFrom_two_edges σ₀ .square .triangle (.a i) (.b i) (.t0 i) rfl rfl
          (by intro h; cases h), ha₀, one_mul, sub_self, zero_mul, add_zero,
        expectedPayoffFrom_two_edges σ₀ .square .pentagon (.b i) (.c i) (.t1 i) rfl rfl
          (by intro h; cases h), hb₀, one_mul, sub_self, zero_mul, add_zero,
        expectedPayoffFrom_two_edges σ₀ .square .diamond (.c i) (.d i) (.g i) rfl rfl
          (by intro h; cases h), hc₀]
    rw [hdiff_a σ' (by simpa [σ', StochasticGame.StrategyProfile.update_of_ne] using hab)
      (by simpa [σ', StochasticGame.StrategyProfile.update_of_ne] using hbc) (by simp [σ',
        StochasticGame.StrategyProfile.update_of_ne]),
      hdiff_a σ hab hbc rfl]
    have hg_same : G.expectedPayoffFrom σ' .square (.g i) = G.expectedPayoffFrom σ .square (.g i) :=
      expectedPayoffFrom_updateAt_of_not_reach hn σ .square (.d i) (.r (spHi i)) _ .square
        {y | y = .g i ∨ spRank y < 6} (by simp [spRank])
        (fun x hx y hy => Or.inr (by
          rcases hx with rfl | hx
          · exact spRank_strict hn hy
          · exact (spRank_strict hn hy).trans hx))
        (.g i) (Or.inl rfl)
    rw [hg_same]
    dsimp only [G, σ']
    rw [expectedPayoffFrom_updateAt_self hn σ .square (.d i) (.r (spHi i)) rfl hu .square]
    ring
  -- Deviation by `triangle` at `e i` to `r (hiIdx i)` gives `γ_i ≤ α_i`
  have hle : (σ .circle).dist (.f i) (.t2 i) ≤ spAlpha hn σ (spHi i) := by
    have htri_opt : G.expectedPayoffFrom σ .triangle (.r (spHi i)) ≤
        G.expectedPayoffFrom σ .triangle (.e i) := by
      have hu : (.r (spHi i) : SmallProbVertex n) ∈ (smallProbGame n hn).edges (.e i) := by
        simp [smallProbGame_edges, smallProbEdges]
      refine ne_local_opt_of_linear hn σ hNE .triangle i (.e i) (.r (spHi i)) rfl hu
        ((σ .diamond).dist (.c i) (.d i)) hβ0 ?_
      let σ' := σ.update .triangle
        (updateAt (smallProbGame n hn) σ .triangle (.e i) (.r (spHi i)) hu)
      have ha_f : ∀ σ₀ : G.StrategyProfile, (σ₀ .triangle).dist (.a i) (.b i) = 1 →
          (σ₀ .pentagon).dist (.b i) (.c i) = 1 →
          (σ₀ .diamond).dist (.c i) (.d i) = (σ .diamond).dist (.c i) (.d i) →
          (σ₀ .square).dist (.d i) (.r (spHi i)) = 0 →
          G.expectedPayoffFrom σ₀ .triangle (.a i) =
            (σ .diamond).dist (.c i) (.d i) * G.expectedPayoffFrom σ₀ .triangle (.e i) +
            (1 - (σ .diamond).dist (.c i) (.d i)) * G.expectedPayoffFrom σ₀ .triangle (.g i) := by
        intro σ₀ ha₀ hb₀ hc₀ hd₀'
        rw [expectedPayoffFrom_two_edges σ₀ .triangle .triangle (.a i) (.b i) (.t0 i) rfl rfl
            (by intro h; cases h), ha₀, one_mul, sub_self, zero_mul, add_zero,
          expectedPayoffFrom_two_edges σ₀ .triangle .pentagon (.b i) (.c i) (.t1 i) rfl rfl
            (by intro h; cases h), hb₀, one_mul, sub_self, zero_mul, add_zero,
          expectedPayoffFrom_two_edges σ₀ .triangle .diamond (.c i) (.d i) (.g i) rfl rfl
            (by intro h; cases h), hc₀,
          expectedPayoffFrom_two_edges σ₀ .triangle .square (.d i) (.r (spHi i)) (.e i) rfl rfl
            (by intro h; cases h), hd₀', zero_mul, zero_add, sub_zero, one_mul]
      have ha' := ha_f σ' (by simpa [σ', StochasticGame.StrategyProfile.update_self, updateAt]
        using hab) (by simpa [σ', StochasticGame.StrategyProfile.update_of_ne] using hbc)
        (by simp [σ', StochasticGame.StrategyProfile.update_of_ne])
        (by simpa [σ', StochasticGame.StrategyProfile.update_of_ne] using hd0)
      have ha_old := ha_f σ hab hbc rfl hd0
      have hg_same : G.expectedPayoffFrom σ' .triangle (.g i) =
          G.expectedPayoffFrom σ .triangle (.g i) :=
        expectedPayoffFrom_updateAt_of_not_reach hn σ .triangle (.e i) (.r (spHi i)) _ .triangle
          {y | y = .g i ∨ y = .h i ∨ spRank y < 5} (by simp [spRank])
          (fun x hx y hy => by
            rcases hx with rfl | rfl | hx
            · simp only [smallProbGame_edges, smallProbEdges, Finset.mem_insert,
                Finset.mem_singleton] at hy
              rcases hy with rfl | rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (by simp [spRank]))
            · exact Or.inr (Or.inr (spRank_strict hn hy))
            · exact Or.inr (Or.inr ((spRank_strict hn hy).trans hx)))
          (.g i) (Or.inl rfl)
      rw [ha', ha_old, hg_same]
      dsimp only [G, σ']
      rw [expectedPayoffFrom_updateAt_self hn σ .triangle (.e i) (.r (spHi i)) rfl hu .triangle]
      ring
    rw [he_eq .triangle, hf_tri, expectedPayoffFrom_r_triangle] at htri_opt
    have heq : n - (spHi i).1 = n - 1 - i.1 := by
      simp [spHi]; omega
    rw [heq] at htri_opt
    have hpos : (0 : ℝ) < (n + 2 : ℝ) := by positivity
    have hmul := (div_le_div_iff_of_pos_right hpos).mp htri_opt
    linarith
  exact le_antisymm hle hge

private theorem sp_d_same {n : ℕ} (hn : 1 ≤ n) (σ : (smallProbGame n hn).StrategyProfile)
    (q p : SmallProbPlayer) (i : Fin n) (v u : SmallProbVertex n)
    (hu : u ∈ (smallProbGame n hn).edges v)
    (hv : ¬(v = .d i ∨ v = .e i ∨ v = .f i ∨ v = .r (spHi i) ∨ spRank v = 0)) :
    (smallProbGame n hn).expectedPayoffFrom (σ.update q (updateAt _ σ q v u hu)) p (.d i) =
      (smallProbGame n hn).expectedPayoffFrom σ p (.d i) :=
  expectedPayoffFrom_updateAt_of_not_reach hn σ q v u hu p
    {y | y = .d i ∨ y = .e i ∨ y = .f i ∨ y = .r (spHi i) ∨ spRank y = 0} hv
    (fun x hx y hy => by
      rcases hx with rfl | rfl | rfl | rfl | hx
      case inr.inr.inr.inr => have := spRank_strict hn hy; omega
      all_goals rcases Finset.mem_insert.mp hy with rfl | hy <;>
        first | (simp [spRank]; done) | (rw [Finset.mem_singleton.mp hy]; simp [spRank]))
    (.d i) (Or.inl rfl)

/-- **Claim (`claim:delta`, `main.tex:1106-1108`)**: Assuming `α_{i-1} > 0`, `δ_i = α_{i-1}` and
`k_i → l_i → m_i` are played deterministically. -/
theorem smallProb_claim_delta {n : ℕ} (hn : 1 ≤ n)
    (σ : (smallProbGame n hn).StrategyProfile) (hNE : (smallProbGame n hn).IsNashEquilibrium σ)
    (hcirc : (smallProbGame n hn).expectedPayoff σ .circle = 1) (i : Fin n)
    (hα_pos : 0 < spAlpha hn σ (spLo i)) :
    (σ .circle).dist (.j i) (.k i) = spAlpha hn σ (spLo i) ∧
    (σ .diamond).dist (.k i) (.l i) = 1 ∧
    (σ .pentagon).dist (.l i) (.m i) = 1 := by
  let G := smallProbGame n hn
  obtain ⟨hab, hbc, _⟩ := smallProb_a_b_det hn σ hcirc i
  obtain ⟨_, hβ1⟩ := smallProb_claim_beta hn σ hNE hcirc i
  obtain ⟨_, _, hg_det, hh_det, hj1⟩ := smallProb_d_e_g_h_det hn σ hNE hcirc i
  have h1mβ : 0 < 1 - (σ .diamond).dist (.c i) (.d i) := sub_pos.mpr hβ1
  -- First, `square` at `g i` cannot gain by deviating to `r (loIdx i)`, giving `δ_i ≥ α_{i-1}`
  have hge : spAlpha hn σ (spLo i) ≤ (σ .circle).dist (.j i) (.k i) := by
    have hg_sq : G.expectedPayoffFrom σ .square (.g i) ≤ (σ .circle).dist (.j i) (.k i) := by
      rw [expectedPayoffFrom_two_edges σ .square .square (.g i) (.h i) (.r (spLo i)) rfl rfl
          (by intro h; cases h), hg_det, one_mul, sub_self, zero_mul, add_zero,
        expectedPayoffFrom_two_edges σ .square .triangle (.h i) (.j i) (.r (spLo i)) rfl rfl
          (by intro h; cases h), hh_det, one_mul, sub_self, zero_mul, add_zero,
        expectedPayoffFrom_two_edges σ .square .circle (.j i) (.k i) (.t6 i) rfl rfl
          (by intro h; cases h),
          G.expectedPayoffFrom_terminal σ .square (show G.isTerminal (.t6 i) from rfl)]
      simp only [G, smallProbGame_payoff, smallProbPayoff, mul_zero, add_zero]
      have hk_le : G.expectedPayoffFrom σ .square (.k i) ≤ 1 :=
        smallProb_payoff_le_one hn σ .square (.k i)
      nlinarith [(σ .circle).nonneg (.j i) (.k i)]
    have hopt : G.expectedPayoffFrom σ .square (.r (spLo i)) ≤
        G.expectedPayoffFrom σ .square (.g i) := by
      have hu : (.r (spLo i) : SmallProbVertex n) ∈ (smallProbGame n hn).edges (.g i) := by
        simp [smallProbGame_edges, smallProbEdges]
      refine ne_local_opt_of_linear hn σ hNE .square i (.g i) (.r (spLo i)) rfl hu
        (1 - (σ .diamond).dist (.c i) (.d i)) h1mβ ?_
      let σ' := σ.update .square
        (updateAt (smallProbGame n hn) σ .square (.g i) (.r (spLo i)) hu)
      have ha_form : ∀ σ₀ : G.StrategyProfile,
          (σ₀ .triangle).dist (.a i) (.b i) = 1 → (σ₀ .pentagon).dist (.b i) (.c i) = 1 →
          (σ₀ .diamond).dist (.c i) (.d i) = (σ .diamond).dist (.c i) (.d i) →
          G.expectedPayoffFrom σ₀ .square (.a i) =
            (σ .diamond).dist (.c i) (.d i) * G.expectedPayoffFrom σ₀ .square (.d i) +
            (1 - (σ .diamond).dist (.c i) (.d i)) * G.expectedPayoffFrom σ₀ .square (.g i) := by
        intro σ₀ ha₀ hb₀ hc₀
        rw [expectedPayoffFrom_two_edges σ₀ .square .triangle (.a i) (.b i) (.t0 i) rfl rfl
            (by intro h; cases h), ha₀, one_mul, sub_self, zero_mul, add_zero,
          expectedPayoffFrom_two_edges σ₀ .square .pentagon (.b i) (.c i) (.t1 i) rfl rfl
            (by intro h; cases h), hb₀, one_mul, sub_self, zero_mul, add_zero,
          expectedPayoffFrom_two_edges σ₀ .square .diamond (.c i) (.d i) (.g i) rfl rfl
            (by intro h; cases h), hc₀]
      rw [ha_form σ' (by simpa [σ', StochasticGame.StrategyProfile.update_of_ne] using hab)
        (by simpa [σ', StochasticGame.StrategyProfile.update_of_ne] using hbc) (by simp [σ',
          StochasticGame.StrategyProfile.update_of_ne]),
        ha_form σ hab hbc rfl]
      have hd_same : G.expectedPayoffFrom σ' .square (.d i) =
          G.expectedPayoffFrom σ .square (.d i) :=
        sp_d_same hn σ .square .square i (.g i) (.r (spLo i)) hu (by simp [spRank])
      rw [hd_same]
      dsimp only [G, σ']
      rw [expectedPayoffFrom_updateAt_self hn σ .square (.g i) (.r (spLo i)) rfl hu .square]
      ring
    rw [expectedPayoffFrom_r_square] at hopt
    linarith
  -- Since `δ_i ≥ α_{i-1} > 0`, `k i` is reached with positive probability, so `k i → l i → m i`
  have hδ_pos : 0 < (σ .circle).dist (.j i) (.k i) := lt_of_lt_of_le hα_pos hge
  have hj_eq := expectedPayoffFrom_two_edges σ .circle .circle (.j i) (.k i) (.t6 i) rfl rfl
    (by intro h; cases h)
  rw [hj1] at hj_eq
  have hδ_le : (σ .circle).dist (.j i) (.k i) ≤ 1 := by
    have h1 := (σ .circle).sum_eq_one (.j i) rfl ⟨.k i, by simp [smallProbGame_edges,
      smallProbEdges]⟩
    have hedges : G.edges (.j i) = {.k i, .t6 i} := rfl
    rw [hedges, Finset.sum_pair (by intro h; cases h)] at h1
    linarith [(σ .circle).nonneg (.j i) (.t6 i)]
  have hk1 : G.expectedPayoffFrom σ .circle (.k i) = 1 :=
    (eq_one_of_convex_eq_one hδ_pos.le hδ_le (smallProb_payoff_le_one hn σ .circle (.k i))
      (smallProb_payoff_le_one hn σ .circle (.t6 i)) hj_eq.symm).1 hδ_pos
  obtain ⟨hk_det, hl1⟩ := det_first_of_circle_one hn σ .diamond (.k i) (.l i) (.r (spLo i))
    rfl rfl (by intro h; cases h) hk1 (expectedPayoffFrom_r_circle hn σ _)
  obtain ⟨hl_det, _⟩ := det_first_of_circle_one hn σ .pentagon (.l i) (.m i) (.r (spLo i))
    rfl rfl (by intro h; cases h) hl1 (expectedPayoffFrom_r_circle hn σ _)
  -- Now `triangle` at `h i` gets `(d_i + 1)/(n + 2)` from `k i` and `(d_i + 2)/(n + 2)` from `t6 i`
  have hm_tri : G.expectedPayoffFrom σ .triangle (.m i) =
      (((n - 1 - i.1 : ℕ) : ℝ) + 1) / (n + 2 : ℝ) := by
    rw [expectedPayoffFrom_m]; simp only [smallProbGame_payoff, smallProbPayoff]; push_cast; ring
  have hh_tri : G.expectedPayoffFrom σ .triangle (.h i) =
      (((n - 1 - i.1 : ℕ) : ℝ) + 2 - (σ .circle).dist (.j i) (.k i)) / (n + 2 : ℝ) := by
    rw [expectedPayoffFrom_two_edges σ .triangle .triangle (.h i) (.j i) (.r (spLo i)) rfl rfl
        (by intro h; cases h), hh_det, one_mul, sub_self, zero_mul, add_zero,
      expectedPayoffFrom_two_edges σ .triangle .circle (.j i) (.k i) (.t6 i) rfl rfl
        (by intro h; cases h),
      expectedPayoffFrom_two_edges σ .triangle .diamond (.k i) (.l i) (.r (spLo i)) rfl rfl
        (by intro h; cases h), hk_det, one_mul, sub_self, zero_mul, add_zero,
      expectedPayoffFrom_two_edges σ .triangle .pentagon (.l i) (.m i) (.r (spLo i)) rfl rfl
        (by intro h; cases h), hl_det, one_mul, sub_self, zero_mul, add_zero,
      hm_tri, G.expectedPayoffFrom_terminal σ .triangle (show G.isTerminal (.t6 i) from rfl)]
    simp only [G, smallProbGame_payoff, smallProbPayoff]; push_cast; ring
  have hle : (σ .circle).dist (.j i) (.k i) ≤ spAlpha hn σ (spLo i) := by
    have hopt : G.expectedPayoffFrom σ .triangle (.r (spLo i)) ≤
        G.expectedPayoffFrom σ .triangle (.h i) := by
      have hu : (.r (spLo i) : SmallProbVertex n) ∈ (smallProbGame n hn).edges (.h i) := by
        simp [smallProbGame_edges, smallProbEdges]
      refine ne_local_opt_of_linear hn σ hNE .triangle i (.h i) (.r (spLo i)) rfl hu
        (1 - (σ .diamond).dist (.c i) (.d i)) h1mβ ?_
      let σ' := σ.update .triangle
        (updateAt (smallProbGame n hn) σ .triangle (.h i) (.r (spLo i)) hu)
      have ha_form : ∀ σ₀ : G.StrategyProfile,
          (σ₀ .triangle).dist (.a i) (.b i) = 1 → (σ₀ .pentagon).dist (.b i) (.c i) = 1 →
          (σ₀ .diamond).dist (.c i) (.d i) = (σ .diamond).dist (.c i) (.d i) →
          (σ₀ .square).dist (.g i) (.h i) = 1 →
          G.expectedPayoffFrom σ₀ .triangle (.a i) =
            (σ .diamond).dist (.c i) (.d i) * G.expectedPayoffFrom σ₀ .triangle (.d i) +
            (1 - (σ .diamond).dist (.c i) (.d i)) * G.expectedPayoffFrom σ₀ .triangle (.h i) := by
        intro σ₀ ha₀ hb₀ hc₀ hg₀
        rw [expectedPayoffFrom_two_edges σ₀ .triangle .triangle (.a i) (.b i) (.t0 i) rfl rfl
            (by intro h; cases h), ha₀, one_mul, sub_self, zero_mul, add_zero,
          expectedPayoffFrom_two_edges σ₀ .triangle .pentagon (.b i) (.c i) (.t1 i) rfl rfl
            (by intro h; cases h), hb₀, one_mul, sub_self, zero_mul, add_zero,
          expectedPayoffFrom_two_edges σ₀ .triangle .diamond (.c i) (.d i) (.g i) rfl rfl
            (by intro h; cases h), hc₀,
          expectedPayoffFrom_two_edges σ₀ .triangle .square (.g i) (.h i) (.r (spLo i)) rfl rfl
            (by intro h; cases h), hg₀, one_mul, sub_self, zero_mul, add_zero]
      rw [ha_form σ' (by simpa [σ', StochasticGame.StrategyProfile.update_self, updateAt] using hab)
        (by simpa [σ', StochasticGame.StrategyProfile.update_of_ne] using hbc) (by simp [σ',
          StochasticGame.StrategyProfile.update_of_ne])
        (by simpa [σ', StochasticGame.StrategyProfile.update_of_ne] using hg_det),
        ha_form σ hab hbc rfl hg_det]
      have hd_same : G.expectedPayoffFrom σ' .triangle (.d i) =
          G.expectedPayoffFrom σ .triangle (.d i) :=
        sp_d_same hn σ .triangle .triangle i (.h i) (.r (spLo i)) hu (by simp [spRank])
      rw [hd_same]
      dsimp only [G, σ']
      rw [expectedPayoffFrom_updateAt_self hn σ .triangle (.h i) (.r (spLo i)) rfl hu .triangle]
      ring
    rw [hh_tri, expectedPayoffFrom_r_triangle] at hopt
    have heq : n - (spLo i).1 = n - 1 - i.1 + 1 := by
      simp [spLo]; omega
    rw [heq] at hopt
    push_cast at hopt
    have hpos : (0 : ℝ) < (n + 2 : ℝ) := by positivity
    have hmul := (div_le_div_iff_of_pos_right hpos).mp hopt
    linarith
  exact ⟨le_antisymm hle hge, hk_det, hl_det⟩

/-- **Claim (`claim:eta`, `main.tex:1119-1121`)**: Assuming `α_{i-1} > 0`, `η_i = α_{i-1}`. -/
theorem smallProb_claim_eta {n : ℕ} (hn : 1 ≤ n)
    (σ : (smallProbGame n hn).StrategyProfile) (hNE : (smallProbGame n hn).IsNashEquilibrium σ)
    (hcirc : (smallProbGame n hn).expectedPayoff σ .circle = 1) (i : Fin n)
    (hα_pos : 0 < spAlpha hn σ (spLo i)) :
    (σ .circle).dist (.m i) (.t4 i) = spAlpha hn σ (spLo i) := by
  let G := smallProbGame n hn
  obtain ⟨hab, hbc, _⟩ := smallProb_a_b_det hn σ hcirc i
  obtain ⟨_, hβ1⟩ := smallProb_claim_beta hn σ hNE hcirc i
  obtain ⟨_, _, hg_det, hh_det, _⟩ := smallProb_d_e_g_h_det hn σ hNE hcirc i
  obtain ⟨hδ, hk_det, hl_det⟩ := smallProb_claim_delta hn σ hNE hcirc i hα_pos
  have hc_pos : 0 < (1 - (σ .diamond).dist (.c i) (.d i)) * (σ .circle).dist (.j i) (.k i) :=
    mul_pos (sub_pos.mpr hβ1) (hδ ▸ hα_pos)
  -- Helper expressing `expectedPayoffFrom` at `a i` linearly in `k i` (and `l i`)
  have ha_k : ∀ (σ₀ : G.StrategyProfile) (p : SmallProbPlayer),
      (σ₀ .triangle).dist (.a i) (.b i) = 1 → (σ₀ .pentagon).dist (.b i) (.c i) = 1 →
      (σ₀ .diamond).dist (.c i) (.d i) = (σ .diamond).dist (.c i) (.d i) →
      (σ₀ .square).dist (.g i) (.h i) = 1 → (σ₀ .triangle).dist (.h i) (.j i) = 1 →
      (σ₀ .circle).dist (.j i) (.k i) = (σ .circle).dist (.j i) (.k i) →
      G.expectedPayoffFrom σ₀ p (.a i) =
        (σ .diamond).dist (.c i) (.d i) * G.expectedPayoffFrom σ₀ p (.d i) +
        (1 - (σ .diamond).dist (.c i) (.d i)) *
          ((σ .circle).dist (.j i) (.k i) * G.expectedPayoffFrom σ₀ p (.k i) +
           (1 - (σ .circle).dist (.j i) (.k i)) * G.payoff (.t6 i) p) := by
    intro σ₀ p ha₀ hb₀ hc₀ hg₀ hh₀ hj₀
    rw [expectedPayoffFrom_two_edges σ₀ p .triangle (.a i) (.b i) (.t0 i) rfl rfl
        (by intro h; cases h), ha₀, one_mul, sub_self, zero_mul, add_zero,
      expectedPayoffFrom_two_edges σ₀ p .pentagon (.b i) (.c i) (.t1 i) rfl rfl
        (by intro h; cases h), hb₀, one_mul, sub_self, zero_mul, add_zero,
      expectedPayoffFrom_two_edges σ₀ p .diamond (.c i) (.d i) (.g i) rfl rfl
        (by intro h; cases h), hc₀,
      expectedPayoffFrom_two_edges σ₀ p .square (.g i) (.h i) (.r (spLo i)) rfl rfl
        (by intro h; cases h), hg₀, one_mul, sub_self, zero_mul, add_zero,
      expectedPayoffFrom_two_edges σ₀ p .triangle (.h i) (.j i) (.r (spLo i)) rfl rfl
        (by intro h; cases h), hh₀, one_mul, sub_self, zero_mul, add_zero,
      expectedPayoffFrom_two_edges σ₀ p .circle (.j i) (.k i) (.t6 i) rfl rfl
        (by intro h; cases h), hj₀,
        G.expectedPayoffFrom_terminal σ₀ p (show G.isTerminal (.t6 i) from rfl)]
  -- Deviation by `diamond` at `k i` to `r (loIdx i)` gives `α_{i-1} ≤ η_i`
  have hge : spAlpha hn σ (spLo i) ≤ (σ .circle).dist (.m i) (.t4 i) := by
    have hk_dia : G.expectedPayoffFrom σ .diamond (.k i) = (σ .circle).dist (.m i) (.t4 i) := by
      rw [expectedPayoffFrom_two_edges σ .diamond .diamond (.k i) (.l i) (.r (spLo i)) rfl rfl
          (by intro h; cases h), hk_det, one_mul, sub_self, zero_mul, add_zero,
        expectedPayoffFrom_two_edges σ .diamond .pentagon (.l i) (.m i) (.r (spLo i)) rfl rfl
          (by intro h; cases h), hl_det, one_mul, sub_self, zero_mul, add_zero,
        expectedPayoffFrom_m]
      simp [smallProbGame_payoff, smallProbPayoff]
    rw [← expectedPayoffFrom_r_diamond hn σ (spLo i), ← hk_dia]
    have hu : (.r (spLo i) : SmallProbVertex n) ∈ (smallProbGame n hn).edges (.k i) := by
      simp [smallProbGame_edges, smallProbEdges]
    refine ne_local_opt_of_linear hn σ hNE .diamond i (.k i) (.r (spLo i)) rfl hu
      ((1 - (σ .diamond).dist (.c i) (.d i)) * (σ .circle).dist (.j i) (.k i)) hc_pos ?_
    let σ' := σ.update .diamond (updateAt (smallProbGame n hn) σ .diamond (.k i) (.r (spLo i)) hu)
    rw [ha_k σ' .diamond (by simpa [σ', StochasticGame.StrategyProfile.update_of_ne] using hab)
      (by simpa [σ', StochasticGame.StrategyProfile.update_of_ne] using hbc)
      (by simp [σ', StochasticGame.StrategyProfile.update_self, updateAt])
      (by simpa [σ', StochasticGame.StrategyProfile.update_of_ne] using hg_det)
      (by simpa [σ', StochasticGame.StrategyProfile.update_of_ne] using hh_det)
      (by simp [σ', StochasticGame.StrategyProfile.update_of_ne]),
      ha_k σ .diamond hab hbc rfl hg_det hh_det rfl]
    have hd_same : G.expectedPayoffFrom σ' .diamond (.d i) =
        G.expectedPayoffFrom σ .diamond (.d i) :=
      sp_d_same hn σ .diamond .diamond i (.k i) (.r (spLo i)) hu (by simp [spRank])
    rw [hd_same]
    dsimp only [G, σ']
    rw [expectedPayoffFrom_updateAt_self hn σ .diamond (.k i) (.r (spLo i)) rfl hu .diamond]
    ring
  -- Deviation by `pentagon` at `l i` to `r (loIdx i)` gives `η_i ≤ α_{i-1}`
  have hle : (σ .circle).dist (.m i) (.t4 i) ≤ spAlpha hn σ (spLo i) := by
    have hl_pent : G.expectedPayoffFrom σ .pentagon (.l i) =
        (1 - (σ .circle).dist (.m i) (.t4 i)) / 2 := by
      rw [expectedPayoffFrom_two_edges σ .pentagon .pentagon (.l i) (.m i) (.r (spLo i)) rfl rfl
          (by intro h; cases h), hl_det, one_mul, sub_self, zero_mul, add_zero,
        expectedPayoffFrom_m]
      simp [smallProbGame_payoff, smallProbPayoff]; ring
    have hopt : G.expectedPayoffFrom σ .pentagon (.r (spLo i)) ≤
        G.expectedPayoffFrom σ .pentagon (.l i) := by
      have hu : (.r (spLo i) : SmallProbVertex n) ∈ (smallProbGame n hn).edges (.l i) := by
        simp [smallProbGame_edges, smallProbEdges]
      refine ne_local_opt_of_linear hn σ hNE .pentagon i (.l i) (.r (spLo i)) rfl hu
        ((1 - (σ .diamond).dist (.c i) (.d i)) * (σ .circle).dist (.j i) (.k i)) hc_pos ?_
      let σ' := σ.update .pentagon
        (updateAt (smallProbGame n hn) σ .pentagon (.l i) (.r (spLo i)) hu)
      rw [ha_k σ' .pentagon (by simpa [σ', StochasticGame.StrategyProfile.update_of_ne] using hab)
        (by simpa [σ', StochasticGame.StrategyProfile.update_self, updateAt] using hbc)
        (by simp [σ', StochasticGame.StrategyProfile.update_of_ne])
        (by simpa [σ', StochasticGame.StrategyProfile.update_of_ne] using hg_det)
        (by simpa [σ', StochasticGame.StrategyProfile.update_of_ne] using hh_det)
        (by simp [σ', StochasticGame.StrategyProfile.update_of_ne]),
        ha_k σ .pentagon hab hbc rfl hg_det hh_det rfl]
      have hk_eq' : G.expectedPayoffFrom σ' .pentagon (.k i) =
          G.expectedPayoffFrom σ' .pentagon (.l i) := by
        rw [expectedPayoffFrom_two_edges σ' .pentagon .diamond (.k i) (.l i) (.r (spLo i)) rfl rfl
          (by intro h; cases h), show (σ' .diamond).dist (.k i) (.l i) = 1 by
            simpa [σ', StochasticGame.StrategyProfile.update_of_ne] using hk_det, one_mul, sub_self,
              zero_mul, add_zero]
      have hk_eq : G.expectedPayoffFrom σ .pentagon (.k i) =
          G.expectedPayoffFrom σ .pentagon (.l i) := by
        rw [expectedPayoffFrom_two_edges σ .pentagon .diamond (.k i) (.l i) (.r (spLo i)) rfl rfl
          (by intro h; cases h), hk_det, one_mul, sub_self, zero_mul, add_zero]
      have hd_same : G.expectedPayoffFrom σ' .pentagon (.d i) =
          G.expectedPayoffFrom σ .pentagon (.d i) :=
        sp_d_same hn σ .pentagon .pentagon i (.l i) (.r (spLo i)) hu (by simp [spRank])
      rw [hd_same, hk_eq', hk_eq]
      dsimp only [G, σ']
      rw [expectedPayoffFrom_updateAt_self hn σ .pentagon (.l i) (.r (spLo i)) rfl hu .pentagon]
      ring
    rw [hl_pent, expectedPayoffFrom_r_pentagon] at hopt
    linarith
  exact le_antisymm hle hge

/-- **Proposition (`main.tex:1067-1069`)**: In every stationary NE `σ` of `𝒢^n` where player `○`
achieves expected payoff `1`, `α_k = 1 / 2^{2^k}` for every `k ∈ {0, ..., n}`. -/
theorem smallProb_alpha_eq {n : ℕ} (hn : 1 ≤ n)
    (σ : (smallProbGame n hn).StrategyProfile) (hNE : (smallProbGame n hn).IsNashEquilibrium σ)
    (hcirc : (smallProbGame n hn).expectedPayoff σ .circle = 1) :
    ∀ k : Fin (n + 1), spAlpha hn σ k = 1 / (2 : ℝ) ^ (2 ^ k.1) := by
  intro ⟨k, hk⟩
  induction k with
  | zero => simp [spAlpha]
  | succ j ih =>
    have hj_lt : j < n := by omega
    let i : Fin n := ⟨j, hj_lt⟩
    have hprev : spAlpha hn σ (spLo i) = 1 / (2 : ℝ) ^ (2 ^ j) := ih (by omega)
    have hα_pos : 0 < spAlpha hn σ (spLo i) := by rw [hprev]; positivity
    let G := smallProbGame n hn
    obtain ⟨hab, hbc, _⟩ := smallProb_a_b_det hn σ hcirc i
    obtain ⟨hβ0, hβ1⟩ := smallProb_claim_beta hn σ hNE hcirc i
    obtain ⟨hd0, he0, hg_det, hh_det, _⟩ := smallProb_d_e_g_h_det hn σ hNE hcirc i
    have hγ := smallProb_claim_gamma hn σ hNE hcirc i
    obtain ⟨hδ, hk_det, hl_det⟩ := smallProb_claim_delta hn σ hNE hcirc i hα_pos
    have hη := smallProb_claim_eta hn σ hNE hcirc i hα_pos
    -- Payoff of `diamond` at `d i` is `α_{j+1}` and at `g i` is `α_j ^ 2`
    have hd_dia : G.expectedPayoffFrom σ .diamond (.d i) = spAlpha hn σ (spHi i) := by
      rw [expectedPayoffFrom_two_edges σ .diamond .square (.d i) (.r (spHi i)) (.e i) rfl rfl
          (by intro h; cases h), hd0, zero_mul, zero_add, sub_zero, one_mul,
        expectedPayoffFrom_two_edges σ .diamond .triangle (.e i) (.r (spHi i)) (.f i) rfl rfl
          (by intro h; cases h), he0, zero_mul, zero_add, sub_zero, one_mul,
        expectedPayoffFrom_f, hγ]
      simp [smallProbGame_payoff, smallProbPayoff]
    have hg_dia : G.expectedPayoffFrom σ .diamond (.g i) = (spAlpha hn σ (spLo i)) ^ 2 := by
      rw [expectedPayoffFrom_two_edges σ .diamond .square (.g i) (.h i) (.r (spLo i)) rfl rfl
          (by intro h; cases h), hg_det, one_mul, sub_self, zero_mul, add_zero,
        expectedPayoffFrom_two_edges σ .diamond .triangle (.h i) (.j i) (.r (spLo i)) rfl rfl
          (by intro h; cases h), hh_det, one_mul, sub_self, zero_mul, add_zero,
        expectedPayoffFrom_two_edges σ .diamond .circle (.j i) (.k i) (.t6 i) rfl rfl
          (by intro h; cases h), hδ,
          G.expectedPayoffFrom_terminal σ .diamond (show G.isTerminal (.t6 i) from rfl),
        expectedPayoffFrom_two_edges σ .diamond .diamond (.k i) (.l i) (.r (spLo i)) rfl rfl
          (by intro h; cases h), hk_det, one_mul, sub_self, zero_mul, add_zero,
        expectedPayoffFrom_two_edges σ .diamond .pentagon (.l i) (.m i) (.r (spLo i)) rfl rfl
          (by intro h; cases h), hl_det, one_mul, sub_self, zero_mul, add_zero,
        expectedPayoffFrom_m, hη]
      simp [G, smallProbGame_payoff, smallProbPayoff]; ring
    -- Since `0 < β_i < 1`, deviating to `d i` or `g i` at `c i` cannot be profitable for `diamond`
    have hc_opt : ∀ u ∈ G.edges (.c i),
        G.expectedPayoffFrom σ .diamond u ≤ G.expectedPayoffFrom σ .diamond (.c i) := by
      intro u hu
      refine ne_local_opt_of_linear hn σ hNE .diamond i (.c i) u rfl hu 1 one_pos ?_
      let σ' := σ.update .diamond (updateAt G σ .diamond (.c i) u hu)
      have ha_c : ∀ σ₀ : G.StrategyProfile,
          (σ₀ .triangle).dist (.a i) (.b i) = 1 → (σ₀ .pentagon).dist (.b i) (.c i) = 1 →
          G.expectedPayoffFrom σ₀ .diamond (.a i) = G.expectedPayoffFrom σ₀ .diamond (.c i) := by
        intro σ₀ ha₀ hb₀
        rw [expectedPayoffFrom_two_edges σ₀ .diamond .triangle (.a i) (.b i) (.t0 i) rfl rfl
            (by intro h; cases h), ha₀, one_mul, sub_self, zero_mul, add_zero,
          expectedPayoffFrom_two_edges σ₀ .diamond .pentagon (.b i) (.c i) (.t1 i) rfl rfl
            (by intro h; cases h), hb₀, one_mul, sub_self, zero_mul, add_zero]
      rw [ha_c σ' (by simpa [σ', StochasticGame.StrategyProfile.update_of_ne] using hab)
        (by simpa [σ', StochasticGame.StrategyProfile.update_of_ne] using hbc), ha_c σ hab hbc,
        expectedPayoffFrom_updateAt_self hn σ .diamond (.c i) u rfl hu .diamond, one_mul]
    have hc_eq := expectedPayoffFrom_two_edges σ .diamond .diamond (.c i) (.d i) (.g i) rfl rfl
      (by intro h; cases h)
    have hle1 := hc_opt (.d i) (by simp [G, smallProbGame_edges, smallProbEdges])
    have hle2 := hc_opt (.g i) (by simp [G, smallProbGame_edges, smallProbEdges])
    rw [hc_eq] at hle1 hle2
    have heq_dg : G.expectedPayoffFrom σ .diamond (.d i) =
        G.expectedPayoffFrom σ .diamond (.g i) := by nlinarith
    rw [hd_dia, hg_dia, hprev] at heq_dg
    have hgoal : spAlpha hn σ ⟨j + 1, hk⟩ = (1 / (2 : ℝ) ^ (2 ^ j)) ^ 2 := heq_dg
    rw [hgoal, div_pow, one_pow, ← pow_mul, ← pow_succ]

end SmallProbHelpers

end Papers.arxiv_2508_15356
