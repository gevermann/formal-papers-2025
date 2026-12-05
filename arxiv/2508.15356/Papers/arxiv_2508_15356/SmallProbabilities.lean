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

public import Papers.arxiv_2508_15356.SmallProbGame
public import Papers.arxiv_2508_15356.PolySystemBall
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Papers.arxiv_2508_15356.MDPOptimality
import Mathlib.Tactic

/-!
# Existence, Tightness (`thm:Gn`), Simple-Exponential `ε`-NEs, and Conjecture 1

This module completes Section 4 and Appendix A of Asadi, Brice, Chatterjee, and Thejaswini
(`arXiv:2508.15356`, `main.tex:875-1028, 1142-1212`) on top of `SmallProbGame`:

* `smallProb_doubleExpNE_exists` (`lem:double_exp_NE_exists`): existence of a stationary NE in
  `𝒢^n` giving player `○` expected payoff `1`.
* `thm_Gn` (`thm:Gn`): tightness lower bound matching `lem:double-exponential-patience`.
* `smallProb_epsilon_implies_simple_exp` (`lem:epsilon_implies_simple_exp`): for every `ε > 0`,
  `𝒢^n` admits a stationary `ε`-NE with payoff `1` for `○` and polynomial bit-size probabilities.
* `PolyBitApproxNEConjecture` (`conjecture:1`): the paper's open conjecture as a `Prop`.
-/

public section

namespace Papers.arxiv_2508_15356

section SmallProbExistence

/-- **Lemma (`lem:doubleexpsmall`, `main.tex:992-995`)**: In `𝒢^n`, in every stationary Nash
equilibrium where player `○` gets expected payoff `1`, player `○` plays `t_n` from `r_n` with
probability `1 / 2^{2^n}`. -/
theorem smallProb_doubleExpSmall {n : ℕ} (hn : 1 ≤ n)
    (σ : (smallProbGame n hn).StrategyProfile) (hNE : (smallProbGame n hn).IsNashEquilibrium σ)
    (hcirc : (smallProbGame n hn).expectedPayoff σ .circle = 1) :
    (σ .circle).dist (.r ⟨n, Nat.lt_succ_self n⟩) (.t ⟨n, Nat.lt_succ_self n⟩) =
      1 / (2 : ℝ) ^ (2 ^ n) := by
  have h := smallProb_alpha_eq hn σ hNE hcirc ⟨n, Nat.lt_succ_self n⟩
  have hn0 : n ≠ 0 := by omega
  rwa [spAlpha_of_ne_zero hn σ hn0] at h

private theorem sp_init {n : ℕ} (hn : 1 ≤ n) : (smallProbGame n hn).init = .s0 := rfl
private theorem sp_edges {n : ℕ} (hn : 1 ≤ n) (v : SmallProbVertex n) :
    (smallProbGame n hn).edges v = smallProbEdges v := rfl
private theorem sp_owner {n : ℕ} (hn : 1 ≤ n) (v : SmallProbVertex n) :
    (smallProbGame n hn).owner v = smallProbOwner v := rfl
private theorem sp_payoff {n : ℕ} (hn : 1 ≤ n) (v : SmallProbVertex n) (p : SmallProbPlayer) :
    (smallProbGame n hn).payoff v p = smallProbPayoff n v p := rfl

/-- Parametric strategy profile `τ_θ` on `𝒢^n` determined by a sequence `θ : Fin (n + 1) → ℝ`
with `θ 0 = 1/2` and `θ k ∈ [0, 1]`, setting `β_i = 1/2`, `α_k = θ_k`, `γ_i = θ_i`,
`δ_i = η_i = θ_{i-1}`, and deterministic main-path transitions everywhere else. -/
private noncomputable def smallProbParamProfile {n : ℕ} (hn : 1 ≤ n)
    (θ : Fin (n + 1) → ℝ) (hθ0 : ∀ k, 0 ≤ θ k) (hθ1 : ∀ k, θ k ≤ 1) :
    (smallProbGame n hn).StrategyProfile := fun p =>
  { dist := fun v w =>
      match p, v with
      | .triangle, .a i => if w = .b i then 1 else 0
      | .pentagon, .b i => if w = .c i then 1 else 0
      | .diamond, .c i => if w = .d i then (1 : ℝ) / 2 else if w = .g i then (1 : ℝ) / 2 else 0
      | .square, .d i => if w = .e i then 1 else 0
      | .triangle, .e i => if w = .f i then 1 else 0
      | .circle, .f i =>
          if w = .t2 i then θ (spHi i) else if w = .t3 i then 1 - θ (spHi i) else 0
      | .square, .g i => if w = .h i then 1 else 0
      | .triangle, .h i => if w = .j i then 1 else 0
      | .circle, .j i =>
          if w = .k i then θ (spLo i) else if w = .t6 i then 1 - θ (spLo i) else 0
      | .diamond, .k i => if w = .l i then 1 else 0
      | .pentagon, .l i => if w = .m i then 1 else 0
      | .circle, .m i =>
          if w = .t4 i then θ (spLo i) else if w = .t5 i then 1 - θ (spLo i) else 0
      | .circle, .r k =>
          if k.1 = 0 then 0 else if w = .t k then θ k else if w = .t' k then 1 - θ k else 0
      | _, _ => 0
    nonneg := fun v w => by
      cases p <;> cases v <;> dsimp only
      all_goals repeat (split_ifs)
      all_goals first
        | exact le_rfl | (norm_num; done) | exact hθ0 _ | exact sub_nonneg.mpr (hθ1 _)
    support_subset := fun v w hw => by
      cases p <;> cases v <;> dsimp only
      all_goals
        simp only [sp_edges, smallProbEdges_eq, Finset.mem_insert, Finset.mem_singleton,
          not_or] at hw; repeat (split_ifs)
        all_goals first | rfl | (exfalso; simp_all)
    sum_eq_one := fun v ho hne => by
      cases p <;> cases v <;> simp only [sp_owner, smallProbOwner_eq] at ho
      all_goals try contradiction
      all_goals try (split_ifs at ho; contradiction)
      all_goals
        simp only [sp_edges, smallProbEdges_eq]
        rw [Finset.sum_pair (by intro h; cases h)]
        simp only [↓reduceIte, one_div, reduceCtorEq]
        first | (ring; done) | (split_ifs at ho ⊢; ring) }

/-- Closed-form Bellman verification for `smallProbParamProfile` when `θ 0 = 1/2`,
`∀ k, 0 ≤ θ k ≤ 1/2`, and `∀ i : Fin n, θ (hiIdx i) ≤ 1/4`:
- Players `○, □, △, ⬠` have **zero** profitable deviation (exact best response!).
- Player `◇` has maximum deviation gain at most
  `(n : ℝ)⁻¹ * ∑ i : Fin n, (1 / 2) * |θ (loIdx i) ^ 2 - θ (hiIdx i)|`. -/
private theorem smallProbParamProfile_spec {n : ℕ} (hn : 1 ≤ n)
    (θ : Fin (n + 1) → ℝ) (hθ_zero : θ ⟨0, by omega⟩ = 1 / 2)
    (hθ0 : ∀ k, 0 ≤ θ k) (hθ_half : ∀ k, θ k ≤ 1 / 2)
    (hθ_hi : ∀ i : Fin n, θ (spHi i) ≤ 1 / 4) :
    let G := smallProbGame n hn
    let τ := smallProbParamProfile hn θ hθ0 (fun k => (hθ_half k).trans (by norm_num))
    G.expectedPayoff τ .circle = 1 ∧
    (∀ p : SmallProbPlayer, p ≠ .diamond → ∀ σ' : G.Strategy p,
      (smallProbGame n hn).expectedPayoff (τ.update p σ') p ≤
        (smallProbGame n hn).expectedPayoff τ p) ∧
    (∀ σ' : G.Strategy .diamond,
      (smallProbGame n hn).expectedPayoff (τ.update .diamond σ') .diamond ≤
        (smallProbGame n hn).expectedPayoff τ .diamond +
        (n : ℝ)⁻¹ * ∑ i : Fin n, (1 / 2 : ℝ) * |θ (spLo i) ^ 2 - θ (spHi i)|) := by
  dsimp only
  let τ := smallProbParamProfile hn θ hθ0 (fun k => (hθ_half k).trans (by norm_num))
  have hα : ∀ k : Fin (n + 1), spAlpha hn τ k = θ k := fun ⟨k, hk⟩ => by
    cases k with
    | zero => rw [spAlpha_zero, hθ_zero]
    | succ j =>
      rw [spAlpha_of_ne_zero hn τ (Nat.succ_ne_zero j)]
      simp [τ, smallProbParamProfile]
  -- Closed-form payoffs of `τ` for all 5 players on all vertices
  have hτ_f : ∀ i p, (smallProbGame n hn).expectedPayoffFrom τ p (.f i) =
      θ (spHi i) * (smallProbGame n hn).payoff (.t2 i) p +
      (1 - θ (spHi i)) * (smallProbGame n hn).payoff (.t3 i) p := fun i p => by
    rw [expectedPayoffFrom_f]; simp [τ, smallProbParamProfile]
  have hτ_e : ∀ i p, (smallProbGame n hn).expectedPayoffFrom τ p (.e i) =
      (smallProbGame n hn).expectedPayoffFrom τ p (.f i) :=
    fun i p => by
    rw [expectedPayoffFrom_two_edges τ p .triangle (.e i) (.r (spHi i)) (.f i) rfl rfl
      (by intro h; cases h)]
    simp [τ, smallProbParamProfile]
  have hτ_d : ∀ i p, (smallProbGame n hn).expectedPayoffFrom τ p (.d i) =
      (smallProbGame n hn).expectedPayoffFrom τ p (.f i) :=
    fun i p => by
    rw [expectedPayoffFrom_two_edges τ p .square (.d i) (.r (spHi i)) (.e i) rfl rfl
      (by intro h; cases h), hτ_e]
    simp [τ, smallProbParamProfile]
  have hτ_m : ∀ i p, (smallProbGame n hn).expectedPayoffFrom τ p (.m i) =
      θ (spLo i) * (smallProbGame n hn).payoff (.t4 i) p +
      (1 - θ (spLo i)) * (smallProbGame n hn).payoff (.t5 i) p := fun i p => by
    rw [expectedPayoffFrom_m]; simp [τ, smallProbParamProfile]
  have hτ_l : ∀ i p, (smallProbGame n hn).expectedPayoffFrom τ p (.l i) =
      (smallProbGame n hn).expectedPayoffFrom τ p (.m i) :=
    fun i p => by
    rw [expectedPayoffFrom_two_edges τ p .pentagon (.l i) (.m i) (.r (spLo i)) rfl rfl
      (by intro h; cases h)]
    simp [τ, smallProbParamProfile]
  have hτ_k : ∀ i p, (smallProbGame n hn).expectedPayoffFrom τ p (.k i) =
      (smallProbGame n hn).expectedPayoffFrom τ p (.m i) :=
    fun i p => by
    rw [expectedPayoffFrom_two_edges τ p .diamond (.k i) (.l i) (.r (spLo i)) rfl rfl
      (by intro h; cases h), hτ_l]
    simp [τ, smallProbParamProfile]
  have hτ_j : ∀ i p, (smallProbGame n hn).expectedPayoffFrom τ p (.j i) =
      θ (spLo i) * (smallProbGame n hn).expectedPayoffFrom τ p (.m i) +
      (1 - θ (spLo i)) * (smallProbGame n hn).payoff (.t6 i) p := fun i p => by
    rw [expectedPayoffFrom_two_edges τ p .circle (.j i) (.k i) (.t6 i) rfl rfl
      (by intro h; cases h), hτ_k,
      (smallProbGame n hn).expectedPayoffFrom_terminal τ p
        (show (smallProbGame n hn).isTerminal (.t6 i) from rfl)]
    simp [τ, smallProbParamProfile]
  have hτ_h : ∀ i p, (smallProbGame n hn).expectedPayoffFrom τ p (.h i) =
      (smallProbGame n hn).expectedPayoffFrom τ p (.j i) :=
    fun i p => by
    rw [expectedPayoffFrom_two_edges τ p .triangle (.h i) (.j i) (.r (spLo i)) rfl rfl
      (by intro h; cases h)]
    simp [τ, smallProbParamProfile]
  have hτ_g : ∀ i p, (smallProbGame n hn).expectedPayoffFrom τ p (.g i) =
      (smallProbGame n hn).expectedPayoffFrom τ p (.j i) :=
    fun i p => by
    rw [expectedPayoffFrom_two_edges τ p .square (.g i) (.h i) (.r (spLo i)) rfl rfl
      (by intro h; cases h), hτ_h]
    simp [τ, smallProbParamProfile]
  have hτ_c : ∀ i p, (smallProbGame n hn).expectedPayoffFrom τ p (.c i) =
      (1 / 2 : ℝ) * (smallProbGame n hn).expectedPayoffFrom τ p (.f i) +
      (1 / 2 : ℝ) * (smallProbGame n hn).expectedPayoffFrom τ p (.j i) := fun i p => by
    rw [expectedPayoffFrom_two_edges τ p .diamond (.c i) (.d i) (.g i) rfl rfl
      (by intro h; cases h), hτ_d, hτ_g]
    dsimp only [τ, smallProbParamProfile]
    simp only [↓reduceIte]
    ring
  have hτ_b : ∀ i p, (smallProbGame n hn).expectedPayoffFrom τ p (.b i) =
      (smallProbGame n hn).expectedPayoffFrom τ p (.c i) :=
    fun i p => by
    rw [expectedPayoffFrom_two_edges τ p .pentagon (.b i) (.c i) (.t1 i) rfl rfl
      (by intro h; cases h)]
    simp [τ, smallProbParamProfile]
  have hτ_a : ∀ i p, (smallProbGame n hn).expectedPayoffFrom τ p (.a i) =
      (smallProbGame n hn).expectedPayoffFrom τ p (.c i) :=
    fun i p => by
    rw [expectedPayoffFrom_two_edges τ p .triangle (.a i) (.b i) (.t0 i) rfl rfl
      (by intro h; cases h), hτ_b]
    simp [τ, smallProbParamProfile]
  -- 1. Player `○` gets expected payoff `1`
  have hcirc1 : (smallProbGame n hn).expectedPayoff τ .circle = 1 := by
    rw [(smallProbGame n hn).expectedPayoff_eq_init, sp_init, expectedPayoffFrom_s0]
    have ha1 : ∀ i : Fin n, (smallProbGame n hn).expectedPayoffFrom τ .circle (.a i) = 1 :=
      fun i => by
        rw [hτ_a, hτ_c, hτ_f, hτ_j, hτ_m]; simp [sp_payoff, smallProbPayoff_eq]; ring
    simp only [ha1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
  -- Helper: Bellman check for `M = expectedPayoffFrom τ p` (only player-`p` vertices need
  -- checking!)
  have hbell_self : ∀ (p : SmallProbPlayer),
      (∀ v, (smallProbGame n hn).owner v = some p → ∀ w ∈ (smallProbGame n hn).edges v,
        (smallProbGame n hn).expectedPayoffFrom τ p w ≤
          (smallProbGame n hn).expectedPayoffFrom τ p v) →
      ∀ σ' : (smallProbGame n hn).Strategy p,
        (smallProbGame n hn).expectedPayoff (τ.update p σ') p ≤
          (smallProbGame n hn).expectedPayoff τ p := by
    intro p hopt σ'
    rw [(smallProbGame n hn).expectedPayoff_eq_init, (smallProbGame n hn).expectedPayoff_eq_init]
    refine (smallProbGame n hn).expectedPayoffFrom_le_of_bellman τ p
      ((smallProbGame n hn).expectedPayoffFrom τ p)
      (fun v => smallProb_payoff_nonneg hn τ p v)
      (fun t ht => ((smallProbGame n hn).expectedPayoffFrom_terminal τ p
        (((smallProbGame n hn).mem_terminals t).mp ht)).symm.le)
      hopt (fun v _ hne => ((smallProbGame n hn).expectedPayoffFrom_nonterminal_eq_sum τ p hne).ge)
      σ' (smallProbGame n hn).init
  refine ⟨hcirc1, fun p hp σ' => ?_, fun σ' => ?_⟩
  · cases p with
    | diamond => exact absurd rfl hp
    | circle =>
      rw [hcirc1, (smallProbGame n hn).expectedPayoff_eq_init]
      exact smallProb_payoff_le_one hn _ .circle _
    | square =>
      refine hbell_self .square (fun v ho w hw => ?_) σ'
      cases v <;> simp only [sp_owner, smallProbOwner_eq] at ho
      all_goals try contradiction
      all_goals try (split_ifs at ho; contradiction)
      · -- `d i`
        simp only [sp_edges, smallProbEdges_eq, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · rw [hτ_d, hτ_f, expectedPayoffFrom_r_square, hα]; simp [sp_payoff, smallProbPayoff_eq]
        · rw [hτ_d, hτ_e]
      · -- `g i`
        simp only [sp_edges, smallProbEdges_eq, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · rw [hτ_g, hτ_h]
        · rw [hτ_g, hτ_j, hτ_m, expectedPayoffFrom_r_square, hα]
          simp [sp_payoff, smallProbPayoff_eq]
    | triangle =>
      refine hbell_self .triangle (fun v ho w hw => ?_) σ'
      have hpos : (0 : ℝ) < (n + 2 : ℝ) := by positivity
      cases v <;> simp only [sp_owner, smallProbOwner_eq] at ho
      all_goals try contradiction
      all_goals try (split_ifs at ho; contradiction)
      · -- `a i`
        simp only [sp_edges, smallProbEdges_eq, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · rw [hτ_a, hτ_b]
        · rw [hτ_a, hτ_c, hτ_f, hτ_j, hτ_m,
            (smallProbGame n hn).expectedPayoffFrom_terminal τ .triangle
              (show (smallProbGame n hn).isTerminal (.t0 _) from rfl)]
          simp only [sp_payoff, smallProbPayoff_eq]; push_cast
          have h1 := hθ_half (spLo ‹Fin n›); have h2 := hθ_hi ‹Fin n›
          have hnum : (((n - 1 - ‹Fin n›.1 : ℕ) : ℝ) + 9 / 8) ≤
              (1 / 2 : ℝ) * (θ (spHi ‹Fin n›) * ((n - 1 - ‹Fin n›.1 : ℕ) : ℝ) +
                (1 - θ (spHi ‹Fin n›)) * (((n - 1 - ‹Fin n›.1 : ℕ) : ℝ) + 1)) +
              (1 / 2 : ℝ) * (θ (spLo ‹Fin n›) * (θ (spLo ‹Fin n›) *
                (((n - 1 - ‹Fin n›.1 : ℕ) : ℝ) + 1) +
                (1 - θ (spLo ‹Fin n›)) * (((n - 1 - ‹Fin n›.1 : ℕ) : ℝ) + 1)) +
                (1 - θ (spLo ‹Fin n›)) * (((n - 1 - ‹Fin n›.1 : ℕ) : ℝ) + 2)) := by nlinarith
          have hrew : (1 / 2 : ℝ) * (θ (spHi ‹Fin n›) * (((n - 1 - ‹Fin n›.1 : ℕ) : ℝ) / (n + 2)) +
              (1 - θ (spHi ‹Fin n›)) * ((((n - 1 - ‹Fin n›.1 : ℕ) : ℝ) + 1) / (n + 2))) +
              (1 / 2 : ℝ) * (θ (spLo ‹Fin n›) * (θ (spLo ‹Fin n›) *
                ((((n - 1 - ‹Fin n›.1 : ℕ) : ℝ) + 1) / (n + 2)) +
                (1 - θ (spLo ‹Fin n›)) * ((((n - 1 - ‹Fin n›.1 : ℕ) : ℝ) + 1) / (n + 2))) +
                (1 - θ (spLo ‹Fin n›)) * ((((n - 1 - ‹Fin n›.1 : ℕ) : ℝ) + 2) / (n + 2))) =
              ((1 / 2 : ℝ) * (θ (spHi ‹Fin n›) * ((n - 1 - ‹Fin n›.1 : ℕ) : ℝ) +
                (1 - θ (spHi ‹Fin n›)) * (((n - 1 - ‹Fin n›.1 : ℕ) : ℝ) + 1)) +
              (1 / 2 : ℝ) * (θ (spLo ‹Fin n›) * (θ (spLo ‹Fin n›) *
                (((n - 1 - ‹Fin n›.1 : ℕ) : ℝ) + 1) +
                (1 - θ (spLo ‹Fin n›)) * (((n - 1 - ‹Fin n›.1 : ℕ) : ℝ) + 1)) +
                (1 - θ (spLo ‹Fin n›)) * (((n - 1 - ‹Fin n›.1 : ℕ) : ℝ) + 2))) / (n + 2) := by ring
          rw [hrew]; exact div_le_div_of_nonneg_right hnum hpos.le
      · -- `e i`
        simp only [sp_edges, smallProbEdges_eq, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · rw [hτ_e, hτ_f, expectedPayoffFrom_r_triangle, hα]
          have heq : n - (spHi ‹Fin n›).1 = n - 1 - ‹Fin n›.1 := by
            simp [spHi_val]; omega
          rw [heq]; simp only [sp_payoff, smallProbPayoff_eq]; push_cast; apply le_of_eq; ring
        · rw [hτ_e]
      · -- `h i`
        simp only [sp_edges, smallProbEdges_eq, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · rw [hτ_h]
        · rw [hτ_h, hτ_j, hτ_m, expectedPayoffFrom_r_triangle, hα]
          have heq : n - (spLo ‹Fin n›).1 = n - 1 - ‹Fin n›.1 + 1 := by
            simp [spLo_val]; omega
          rw [heq]; simp only [sp_payoff, smallProbPayoff_eq]; push_cast; apply le_of_eq; ring
    | pentagon =>
      refine hbell_self .pentagon (fun v ho w hw => ?_) σ'
      cases v <;> simp only [sp_owner, smallProbOwner_eq] at ho
      all_goals try contradiction
      all_goals try (split_ifs at ho; contradiction)
      · -- `b i`
        simp only [sp_edges, smallProbEdges_eq, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · rw [hτ_b]
        · rw [hτ_b, hτ_c, hτ_f, hτ_j, hτ_m,
            (smallProbGame n hn).expectedPayoffFrom_terminal τ .pentagon
              (show (smallProbGame n hn).isTerminal (.t1 _) from rfl)]
          simp only [sp_payoff, smallProbPayoff_eq]
          have h1 := hθ0 (spLo ‹Fin n›); have h2 := hθ_half (spLo ‹Fin n›)
          nlinarith
      · -- `l i`
        simp only [sp_edges, smallProbEdges_eq, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · rw [hτ_l]
        · rw [hτ_l, hτ_m, expectedPayoffFrom_r_pentagon, hα]
          simp only [sp_payoff, smallProbPayoff_eq]; apply le_of_eq; ring
  · -- Player `◇`: Bellman upper bound `M` increases `c i` (hence `b i, a i`) by
    -- `(1/2) * |θ (loIdx i) ^ 2 - θ (hiIdx i)|`
    let gap : Fin n → ℝ := fun i => (1 / 2 : ℝ) * |θ (spLo i) ^ 2 - θ (spHi i)|
    let M : SmallProbVertex n → ℝ := fun v =>
      match v with
      | .s0 => (smallProbGame n hn).expectedPayoffFrom τ .diamond .s0 +
        (n : ℝ)⁻¹ * ∑ i : Fin n, gap i
      | .a i | .b i | .c i => (smallProbGame n hn).expectedPayoffFrom τ .diamond (.c i) + gap i
      | _ => (smallProbGame n hn).expectedPayoffFrom τ .diamond v
    have hgap_nn : ∀ i, 0 ≤ gap i := fun i => by dsimp only [gap]; positivity
    have hcd : ∀ i, (smallProbGame n hn).expectedPayoffFrom τ .diamond (.d i) = θ (spHi i) :=
      fun i => by
      rw [hτ_d, hτ_f]; simp [sp_payoff, smallProbPayoff_eq]
    have hcg : ∀ i, (smallProbGame n hn).expectedPayoffFrom τ .diamond (.g i) = θ (spLo i) ^ 2 :=
      fun i => by
      rw [hτ_g, hτ_j, hτ_m]; simp [sp_payoff, smallProbPayoff_eq]; ring
    have hMc : ∀ i, (smallProbGame n hn).expectedPayoffFrom τ .diamond (.d i) ≤ M (.c i) ∧
        (smallProbGame n hn).expectedPayoffFrom τ .diamond (.g i) ≤ M (.c i) := fun i => by
      dsimp only [M, gap]; rw [hτ_c, ← hτ_d, ← hτ_g, hcd, hcg]
      have h1 := le_abs_self (θ (spLo i) ^ 2 - θ (spHi i))
      have h2 := neg_le_abs (θ (spLo i) ^ 2 - θ (spHi i))
      constructor <;> linarith
    rw [(smallProbGame n hn).expectedPayoff_eq_init, (smallProbGame n hn).expectedPayoff_eq_init]
    refine ((smallProbGame n hn).expectedPayoffFrom_le_of_bellman
      τ .diamond M ?_ ?_ ?_ ?_ σ' .s0).trans le_rfl
    · intro v
      cases v <;> dsimp only [M]
      all_goals first
        | exact smallProb_payoff_nonneg hn τ .diamond _
        | exact add_nonneg (smallProb_payoff_nonneg hn τ .diamond _) (hgap_nn _)
        | exact add_nonneg (smallProb_payoff_nonneg hn τ .diamond _)
            (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
              (Finset.sum_nonneg fun i _ => hgap_nn i))
    · intro t ht
      have hterm := ((smallProbGame n hn).expectedPayoffFrom_terminal τ .diamond
        (((smallProbGame n hn).mem_terminals t).mp ht)).symm.le
      cases t <;>
        simp only [StochasticGame.mem_terminals, StochasticGame.isTerminal_iff, sp_edges,
          smallProbEdges_eq] at ht
      all_goals try exact hterm
      · exfalso
        have hmem : (⟨0, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
        have h0 : SmallProbVertex.a ⟨0, by omega⟩ ∈ (∅ : Finset (SmallProbVertex n)) :=
          ht ▸ Finset.mem_image_of_mem SmallProbVertex.a hmem
        exact Finset.notMem_empty _ h0
      all_goals exfalso; simp at ht
    · intro v ho w hw
      cases v <;> simp only [sp_owner, smallProbOwner_eq] at ho
      all_goals try contradiction
      all_goals try (split_ifs at ho; contradiction)
      · -- `c i`
        simp only [sp_edges, smallProbEdges_eq, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact (hMc ‹Fin n›).1
        · exact (hMc ‹Fin n›).2
      · -- `k i`
        simp only [sp_edges, smallProbEdges_eq, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · dsimp only [M]; rw [hτ_k, hτ_l]
        · dsimp only [M]; rw [hτ_k, hτ_m, expectedPayoffFrom_r_diamond, hα]
          simp [sp_payoff, smallProbPayoff_eq]
    · intro v ho hne
      have hM_step : ∀ (u : SmallProbVertex n),
          (∀ w ∈ (smallProbGame n hn).edges u,
            M w = (smallProbGame n hn).expectedPayoffFrom τ .diamond w) →
          ((smallProbGame n hn).edges u).Nonempty →
          M u = (smallProbGame n hn).expectedPayoffFrom τ .diamond u →
          ∑ w ∈ (smallProbGame n hn).edges u,
              (smallProbGame n hn).transitionMatrix τ u w * M w ≤ M u := by
        intro u hMw hne_u hMu
        rw [Finset.sum_congr rfl (fun w hw => by rw [hMw w hw]),
          ← (smallProbGame n hn).expectedPayoffFrom_nonterminal_eq_sum τ .diamond hne_u, hMu]
      cases v with
      | s0 =>
        dsimp only [M]
        rw [expectedPayoffFrom_s0 hn τ .diamond]
        have hedges : (smallProbGame n hn).edges .s0 = Finset.univ.image SmallProbVertex.a := rfl
        rw [hedges, Finset.sum_image (fun x _ y _ hxy => SmallProbVertex.a.inj hxy)]
        have hsum : ∑ i : Fin n, (smallProbGame n hn).transitionMatrix τ .s0 (.a i) * M (.a i) =
            (n : ℝ)⁻¹ * ∑ i : Fin n, (smallProbGame n hn).expectedPayoffFrom τ .diamond (.a i) +
            (n : ℝ)⁻¹ * ∑ i : Fin n, gap i := by
          rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [(smallProbGame n hn).transitionMatrix_stochastic τ hne rfl (.a i)]
          dsimp only [M]; rw [hτ_a]; rfl
        rw [hsum]
      | a i =>
        have h1 : ∑ w ∈ (smallProbGame n hn).edges (.a i),
            (smallProbGame n hn).transitionMatrix τ (.a i) w * M w = M (.b i) := by
          have hedges : (smallProbGame n hn).edges (.a i) = {.b i, .t0 i} := rfl
          rw [hedges, Finset.sum_pair (by intro h; cases h),
            (smallProbGame n hn).transitionMatrix_player τ hne rfl (.b i),
            (smallProbGame n hn).transitionMatrix_player τ hne rfl (.t0 i)]
          simp [τ, smallProbParamProfile]
        rw [h1]
      | b i =>
        have h1 : ∑ w ∈ (smallProbGame n hn).edges (.b i),
            (smallProbGame n hn).transitionMatrix τ (.b i) w * M w = M (.c i) := by
          have hedges : (smallProbGame n hn).edges (.b i) = {.c i, .t1 i} := rfl
          rw [hedges, Finset.sum_pair (by intro h; cases h),
            (smallProbGame n hn).transitionMatrix_player τ hne rfl (.c i),
            (smallProbGame n hn).transitionMatrix_player τ hne rfl (.t1 i)]
          simp [τ, smallProbParamProfile]
        rw [h1]
      | c _ | k _ => simp [sp_owner, smallProbOwner_eq] at ho
      | d i | e i | f i | g i | h i | j i | l i | m i | r _ =>
        refine hM_step _ (fun w hw => ?_) hne rfl
        simp only [sp_edges, smallProbEdges_eq, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> rfl
      | t _ | t' _ | t0 _ | t1 _ | t2 _ | t3 _ | t4 _ | t5 _ | t6 _ =>
        simp [sp_edges, smallProbEdges_eq] at hne

/-- **Lemma (`lem:double_exp_NE_exists`, `main.tex:1001-1004`)**: For every `1 ≤ n`, the 5-player
game `𝒢^n` admits a stationary Nash equilibrium where player `○`'s expected payoff is `1`. -/
theorem smallProb_doubleExpNE_exists (n : ℕ) (hn : 1 ≤ n) :
    ∃ σ : (smallProbGame n hn).StrategyProfile,
      (smallProbGame n hn).IsNashEquilibrium σ ∧
      (smallProbGame n hn).expectedPayoff σ .circle = 1 := by
  let θ : Fin (n + 1) → ℝ := fun k => 1 / (2 : ℝ) ^ (2 ^ k.1)
  have hθ0 : ∀ k, 0 ≤ θ k := fun k => by dsimp only [θ]; positivity
  have hθ_half : ∀ k, θ k ≤ 1 / 2 := fun k => by
    dsimp only [θ]
    have h1 : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ (2 ^ k.1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.one_le_two_pow)
    rw [pow_one] at h1
    exact one_div_le_one_div_of_le (by norm_num) h1
  have hθ_hi : ∀ i : Fin n, θ (spHi i) ≤ 1 / 4 := fun i => by
    dsimp only [θ]; rw [spHi_val]
    have h2 : 2 ≤ 2 ^ (i.1 + 1) := by
      have : 1 ≤ 2 ^ i.1 := Nat.one_le_two_pow
      rw [pow_succ]; omega
    have h1 : (2 : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) ^ (2 ^ (i.1 + 1)) :=
      pow_le_pow_right₀ (by norm_num) h2
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 ^ (i.1 + 1)) := by norm_num at h1; exact h1
    exact one_div_le_one_div_of_le (by norm_num) h4
  have hspec := smallProbParamProfile_spec hn θ (by simp [θ]) hθ0 hθ_half hθ_hi
  refine ⟨smallProbParamProfile hn θ hθ0 (fun k => (hθ_half k).trans (by norm_num)),
    fun p σ' => ?_, hspec.1⟩
  by_cases hp : p = .diamond
  · subst hp
    have h0 := hspec.2.2 σ'
    have hsum0 : ∑ i : Fin n, (1 / 2 : ℝ) * |θ (spLo i) ^ 2 - θ (spHi i)| = 0 :=
      Finset.sum_eq_zero fun i _ => by
        dsimp only [θ]; rw [spLo_val, spHi_val]
        rw [div_pow, one_pow, ← pow_mul, ← pow_succ, sub_self, abs_zero, mul_zero]
    rw [hsum0, mul_zero, add_zero] at h0; exact h0
  · exact hspec.2.1 p hp σ'

/-- **Theorem (`thm:Gn`, `main.tex:879-882`)**: For every `1 ≤ n`, the 5-player stochastic graph
game `𝒢^n` and threshold vectors `x` (`x ○ = 1`, `0` else) and `y ≡ 1` admit a constrained
stationary Nash equilibrium, yet every such constrained stationary Nash equilibrium contains a
nonzero strategy probability equal to `1 / 2^{2^n}` (double-exponentially small in `n`). -/
theorem thm_Gn (n : ℕ) (hn : 1 ≤ n) :
    let G := smallProbGame n hn
    let x : SmallProbPlayer → ℝ := fun p => if p = .circle then 1 else 0
    let y : SmallProbPlayer → ℝ := fun _ => 1
    (∃ σ : G.StrategyProfile, G.IsConstrainedNashEquilibrium x y σ) ∧
    (∀ σ : G.StrategyProfile, G.IsConstrainedNashEquilibrium x y σ →
      ∃ (p : SmallProbPlayer) (u v : SmallProbVertex n),
        G.owner u = some p ∧ 0 < (σ p).dist u v ∧ (σ p).dist u v = 1 / (2 : ℝ) ^ (2 ^ n)) := by
  dsimp only
  constructor
  · obtain ⟨σ, hNE, hcirc⟩ := smallProb_doubleExpNE_exists n hn
    refine ⟨σ, hNE, fun p => ?_⟩
    cases p <;> simp only [↓reduceIte, reduceCtorEq]
    · rw [hcirc]; exact ⟨le_rfl, le_rfl⟩
    all_goals
      rw [(smallProbGame n hn).expectedPayoff_eq_init]
      exact ⟨smallProb_payoff_nonneg hn σ _ _, smallProb_payoff_le_one hn σ _ _⟩
  · intro σ hCNE
    have hcirc : (smallProbGame n hn).expectedPayoff σ .circle = 1 :=
      le_antisymm (hCNE.2 .circle).2 (by simpa using (hCNE.2 .circle).1)
    have hα := smallProb_doubleExpSmall hn σ hCNE.1 hcirc
    refine ⟨.circle, .r ⟨n, Nat.lt_succ_self n⟩, .t ⟨n, Nat.lt_succ_self n⟩, ?_, ?_, hα⟩
    · simp [sp_owner, smallProbOwner_eq, show n ≠ 0 by omega]
    · rw [hα]; positivity

/-- **Lemma (`lem:epsilon_implies_simple_exp`, `main.tex:1013-1017`)**: For every `1 ≤ n` and
`ε > 0`, `𝒢^n` admits a stationary `ε`-NE `τ` where player `○`'s expected payoff is `1`, and every
transition probability `(τ p).dist u v` is a rational `q : ℚ` whose binary representation size
`q.num.natAbs.size + q.den.size` is bounded by `4 * (Nat.clog 2 ⌈1 / ε⌉₊ + 1) + 4` (linear in
`bit(ε)`, hence polynomial in `bit(n)` and `bit(ε)`). -/
theorem smallProb_epsilon_implies_simple_exp (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (hε : 0 < ε) :
    ∃ τ : (smallProbGame n hn).StrategyProfile,
      (smallProbGame n hn).IsEpsNashEquilibrium ε τ ∧
      (smallProbGame n hn).expectedPayoff τ .circle = 1 ∧
      ∀ (p : SmallProbPlayer) (u v : SmallProbVertex n),
        ∃ q : ℚ, (q : ℝ) = (τ p).dist u v ∧
          q.num.natAbs.size + q.den.size ≤ 4 * (Nat.clog 2 ⌈1 / ε⌉₊ + 1) + 4 := by
  have hexI : ∃ I : ℕ, 1 / ((2 : ℝ) ^ (2 ^ I + 1) * (n : ℝ)) ≤ ε := by
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine ⟨k, le_trans ?_ hk.le⟩
    have hle : (k : ℝ) + 1 ≤ (2 : ℝ) ^ (2 ^ k + 1) * (n : ℝ) := by
      have h1 : k + 1 ≤ 2 ^ (2 ^ k + 1) := by
        have ha : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
        have hb : 2 ^ k + 1 ≤ 2 ^ (2 ^ k + 1) := Nat.le_of_lt Nat.lt_two_pow_self
        omega
      have h2 : (k + 1 : ℝ) ≤ (2 : ℝ) ^ (2 ^ k + 1) := by exact_mod_cast h1
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    exact one_div_le_one_div_of_le (by positivity) hle
  classical
  let I : ℕ := Nat.find hexI
  have hI_spec : 1 / ((2 : ℝ) ^ (2 ^ I + 1) * (n : ℝ)) ≤ ε := Nat.find_spec hexI
  -- Truncated sequence: `θ k = 2^{-2^k}` for `k ≤ I` and `0` for `k > I`
  let θ : Fin (n + 1) → ℝ := fun k => if k.1 ≤ I then 1 / (2 : ℝ) ^ (2 ^ k.1) else 0
  have hθ_zero : θ ⟨0, by omega⟩ = 1 / 2 := by simp [θ]
  have hθ0 : ∀ k, 0 ≤ θ k := fun k => by dsimp only [θ]; split_ifs <;> positivity
  have hθ_half : ∀ k, θ k ≤ 1 / 2 := fun k => by
    dsimp only [θ]; split_ifs
    · have h1 : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ (2 ^ k.1) :=
        pow_le_pow_right₀ (by norm_num) Nat.one_le_two_pow
      rw [pow_one] at h1; exact one_div_le_one_div_of_le (by norm_num) h1
    · norm_num
  have hθ_hi : ∀ i : Fin n, θ (spHi i) ≤ 1 / 4 := fun i => by
    dsimp only [θ]; rw [spHi_val]; split_ifs
    · have h2 : 2 ≤ 2 ^ (i.1 + 1) := by
        have := Nat.one_le_two_pow (n := i.1); rw [pow_succ]; omega
      have h1 : (2 : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) ^ (2 ^ (i.1 + 1)) :=
        pow_le_pow_right₀ (by norm_num) h2
      have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 ^ (i.1 + 1)) := by norm_num at h1; exact h1
      exact one_div_le_one_div_of_le (by norm_num) h4
    · norm_num
  let τ := smallProbParamProfile hn θ hθ0 (fun k => (hθ_half k).trans (by norm_num))
  have hspec := smallProbParamProfile_spec hn θ hθ_zero hθ0 hθ_half hθ_hi
  -- Bound `2 ^ I ≤ 2 * (Nat.clog 2 ⌈1 / ε⌉₊ + 1)` by minimality of `I`
  have h2I_le : 2 ^ I ≤ 2 * (Nat.clog 2 ⌈1 / ε⌉₊ + 1) := by
    rcases Nat.eq_zero_or_pos I with hI0 | hIpos
    · rw [hI0]; omega
    · have hlt : ¬ 1 / ((2 : ℝ) ^ (2 ^ (I - 1) + 1) * (n : ℝ)) ≤ ε :=
        Nat.find_min hexI (by omega)
      push Not at hlt
      have h1 : ε * ((2 : ℝ) ^ (2 ^ (I - 1) + 1) * (n : ℝ)) < 1 := by
        have hpos : 0 < (2 : ℝ) ^ (2 ^ (I - 1) + 1) * (n : ℝ) := by positivity
        exact (lt_div_iff₀ hpos).mp hlt
      have h2 : (2 : ℝ) ^ (2 ^ (I - 1) + 1) < 1 / ε := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ (I - 1) + 1) := by positivity
        have : ε * (2 : ℝ) ^ (2 ^ (I - 1) + 1) < 1 := by nlinarith
        exact (lt_div_iff₀ hε).mpr (by linarith)
      have hceil : (2 : ℝ) ^ (2 ^ (I - 1) + 1) < (⌈1 / ε⌉₊ : ℝ) + 1 :=
        h2.trans_le (by linarith [Nat.le_ceil (1 / ε)])
      have hnat : 2 ^ (2 ^ (I - 1) + 1) ≤ ⌈1 / ε⌉₊ := by
        have : (2 ^ (2 ^ (I - 1) + 1) : ℕ) < ⌈1 / ε⌉₊ + 1 := by exact_mod_cast hceil
        omega
      have hclog : 2 ^ (I - 1) + 1 ≤ Nat.clog 2 ⌈1 / ε⌉₊ + 1 := by
        have hle := Nat.le_pow_clog (by norm_num : 1 < 2) ⌈1 / ε⌉₊
        have hpow : 2 ^ (2 ^ (I - 1) + 1) ≤ 2 ^ Nat.clog 2 ⌈1 / ε⌉₊ := hnat.trans hle
        have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow
        omega
      have hpow_I : 2 ^ I = 2 * 2 ^ (I - 1) := by
        conv_lhs => rw [show I = (I - 1) + 1 by omega, pow_succ']
      omega
  refine ⟨τ, fun p σ' => ?_, hspec.1, fun p u v => ?_⟩
  · by_cases hp : p = .diamond
    · subst hp
      have hdia := hspec.2.2 σ'
      have hsum_le : (n : ℝ)⁻¹ * ∑ i : Fin n, (1 / 2 : ℝ) * |θ (spLo i) ^ 2 - θ (spHi i)| ≤ ε := by
        have hterm : ∀ i : Fin n,
            (1 / 2 : ℝ) * |θ (spLo i) ^ 2 - θ (spHi i)| =
            if i.1 = I then (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ (2 ^ (I + 1))) else 0 := by
          intro i
          dsimp only [θ]; rw [spLo_val, spHi_val]
          by_cases hlt : i.1 < I
          · have h1 : i.1 ≤ I := le_of_lt hlt
            have h2 : i.1 + 1 ≤ I := hlt
            have hne : i.1 ≠ I := ne_of_lt hlt
            simp only [h1, h2, hne, ↓reduceIte]
            rw [div_pow, one_pow, ← pow_mul, ← pow_succ, sub_self, abs_zero, mul_zero]
          · by_cases heq : i.1 = I
            · have h1 : i.1 ≤ I := le_of_eq heq
              have h2 : ¬ i.1 + 1 ≤ I := by omega
              simp only [h1, h2, ↓reduceIte, sub_zero]
              rw [div_pow, one_pow, ← pow_mul, ← pow_succ, abs_of_nonneg (by positivity), heq]
              simp
            · have h1 : ¬ i.1 ≤ I := by omega
              have h2 : ¬ i.1 + 1 ≤ I := by omega
              simp [h1, h2, heq]
        simp_rw [hterm]
        have hsum_bd : ∑ i : Fin n,
            (if i.1 = I then (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ (2 ^ (I + 1))) else 0) ≤
            (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ (2 ^ (I + 1))) := by
          by_cases hIn : I < n
          · rw [Finset.sum_eq_single ⟨I, hIn⟩]
            · simp
            · intro j _ hne; have : j.1 ≠ I := fun h => hne (Fin.ext h); simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Finset.sum_eq_zero (fun j _ => by
              have hj : j.1 ≠ I := by omega
              simp [hj])]
            positivity
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        calc (n : ℝ)⁻¹ * ∑ i : Fin n, _
            ≤ (n : ℝ)⁻¹ * ((1 / 2 : ℝ) * (1 / (2 : ℝ) ^ (2 ^ (I + 1)))) :=
              mul_le_mul_of_nonneg_left hsum_bd (inv_nonneg.mpr hn_pos.le)
          _ = 1 / ((2 : ℝ) ^ (2 ^ (I + 1) + 1) * (n : ℝ)) := by
              rw [pow_succ]; field_simp; ring
          _ ≤ 1 / ((2 : ℝ) ^ (2 ^ I + 1) * (n : ℝ)) := by
              refine one_div_le_one_div_of_le (by positivity) ?_
              refine mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ (by norm_num) ?_) hn_pos.le
              have : 2 ^ I ≤ 2 ^ (I + 1) := Nat.pow_le_pow_right (by omega) (by omega)
              omega
          _ ≤ ε := hI_spec
      linarith
    · linarith [hspec.2.1 p hp σ']
  · -- Rational bit-size bound on every probability in `τ`
    set B := 4 * (Nat.clog 2 ⌈1 / ε⌉₊ + 1) + 4
    have h0_rat : ∃ q : ℚ, (q : ℝ) = 0 ∧ q.num.natAbs.size + q.den.size ≤ B :=
      ⟨0, by simp, by simp [B]⟩
    have h1_rat : ∃ q : ℚ, (q : ℝ) = 1 ∧ q.num.natAbs.size + q.den.size ≤ B :=
      ⟨1, by simp, by simp [B]⟩
    have hhalf_rat : ∃ q : ℚ, (q : ℝ) = (1 : ℝ) / 2 ∧ q.num.natAbs.size + q.den.size ≤ B := by
      let q : ℚ := ⟨1, 2, by decide, by decide⟩
      refine ⟨q, ?_, ?_⟩
      · rw [Rat.cast_def]; simp [q]
      · have h1 : q.num.natAbs.size = 1 := by decide
        have h2 : q.den.size = 2 := by decide
        omega
    have hθ_rat : ∀ k : Fin (n + 1),
        (∃ q : ℚ, (q : ℝ) = θ k ∧ q.num.natAbs.size + q.den.size ≤ B) ∧
        (∃ q : ℚ, (q : ℝ) = 1 - θ k ∧ q.num.natAbs.size + q.den.size ≤ B) := by
      intro k
      dsimp only [θ]
      by_cases hk : k.1 ≤ I
      · simp only [hk, ↓reduceIte]
        let D : ℕ := 2 ^ (2 ^ k.1)
        have hD1 : 1 ≤ D := Nat.one_le_two_pow
        have h2k : 2 ^ k.1 ≤ 2 ^ I := Nat.pow_le_pow_right (by omega) hk
        have hD_size : D.size ≤ 2 ^ k.1 + 1 :=
          Nat.size_le.mpr (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _))
        have hden_le : D.size ≤ 2 * (Nat.clog 2 ⌈1 / ε⌉₊ + 1) + 1 := by omega
        constructor
        · let q : ℚ := ⟨1, D, by omega, by simp⟩
          refine ⟨q, ?_, ?_⟩
          · rw [Rat.cast_def]; simp [q, D]
          · have hns : q.num.natAbs.size = 1 := by simp [q]
            have hds : q.den.size = D.size := by simp [q]
            omega
        · have hcop : Nat.Coprime (D - 1) D := by
            have := Nat.coprime_self_sub_left hD1; simpa using this
          let q : ℚ := ⟨((D - 1 : ℕ) : ℤ), D, by omega, by simpa using hcop⟩
          refine ⟨q, ?_, ?_⟩
          · rw [Rat.cast_def]
            have hq_cast : (q.num : ℝ) / (q.den : ℝ) = ((D - 1 : ℕ) : ℝ) / (D : ℝ) := by simp [q]
            rw [hq_cast, Nat.cast_sub hD1, Nat.cast_one, sub_div,
              div_self (Nat.cast_ne_zero.mpr (by omega))]
            simp [D]
          · have hns : q.num.natAbs.size ≤ D.size := by
              simpa [q] using Nat.size_le_size (Nat.sub_le D 1)
            have hds : q.den.size = D.size := by simp [q]
            omega
      · simp only [hk, ↓reduceIte, sub_zero]; exact ⟨h0_rat, h1_rat⟩
    cases p <;> cases u <;> dsimp only [τ, smallProbParamProfile]
    all_goals repeat (split_ifs)
    all_goals first
      | exact h0_rat | exact h1_rat | exact hhalf_rat
      | exact (hθ_rat _).1 | exact (hθ_rat _).2

end SmallProbExistence

/-- **Conjecture 1 (`conjecture:1`, `main.tex:1022-1025`)**: Open conjecture that if a finite
stochastic game `G` with rational bit-size `τ` admits a stationary `ε`-NE satisfying payoff
constraints `[x, y]`, then it admits one whose transition probabilities have fixed-point binary
rational representations of bit-size bounded by a polynomial in the game size and `bit(ε)`. -/
@[expose] def PolyBitApproxNEConjecture : Prop :=
  ∃ p : Polynomial ℕ,
    ∀ (n k τ a b : ℕ), 1 ≤ n → 1 ≤ a → 1 ≤ b →
      ∀ (G : StochasticGame (Fin n) (Fin k)) (x y : Fin k → ℝ),
      HasRationalBitSize G x y τ →
      (∃ σ : G.StrategyProfile,
        G.IsEpsNashEquilibrium ((a : ℝ) / b) σ ∧ G.SatisfiesConstraints x y σ) →
      ∃ σ' : G.StrategyProfile,
        G.IsEpsNashEquilibrium ((a : ℝ) / b) σ' ∧
        G.SatisfiesConstraints x y σ' ∧
        ∀ (i : Fin k) (u v : Fin n),
          ∃ q : ℚ, (q : ℝ) = (σ' i).dist u v ∧
            q.num.natAbs.size + q.den.size ≤ p.eval (n + k + τ + a.size + b.size)

end Papers.arxiv_2508_15356
