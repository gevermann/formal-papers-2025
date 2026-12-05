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

public import Papers.arxiv_2508_15356.LowerBoundReduction
import Papers.arxiv_2508_15356.MarkovChainTheory
import Mathlib.Tactic

/-!
# Two-Player DAG Reduction of Appendix B (`main.tex:1214-1325`)

This module formalizes the two-player acyclic reduction from 3SAT in **Appendix B
(`main.tex:1214-1325`)** of arXiv:2508.15356, using the repaired `1 / 2^{n+1}` transition
probabilities on edges `(s₀, t_⊥)` and `(s₀, s₁)` (see `appB_source_prob_typo_witness` and
`README.md` `## Formalization Notes`):

* `appB_source_prob_typo_witness`: compiling witness showing that the literal `1 / 2^{n+2}` formula
  in `main.tex:1234-1235` sums to `1 / 2 - 1 / 2^{n+2} < 1 / 2` for every `n ≥ 1`, whereas
  `1 / 2^{n+1}` sums to `1 / 2` and makes `s₀` a valid probability distribution.
* `AppBVertex`, `appBGame`: the two-player (`Circle = 0`, `Box = 1`) DAG stochastic game `𝒢_B^φ`.
* `appB_prop_formulaimpliesNE` (`prop:formulaimpliesNE`, `main.tex:1215-1241`): satisfiability of
  `φ` implies existence of an exact constrained stationary NE with payoffs `(1, 1 / 2)`.
* `appB_claim_literal_dichotomy`, `appB_claim_clause_has_high_literal`,
  and `appB_prop_NEimpliesFormula` (`prop:NEimpliesFormula`, `main.tex:1243-1325`): existence of an
  `ε`-constrained stationary NE with payoffs within `ε` of `(1, 1 / 2)` for sufficiently small
  `ε > 0` implies satisfiability of `φ`.
-/

public section

namespace Papers.arxiv_2508_15356

/-! ### Geometric sum identities and witness for `main.tex:1234-1235` -/

private theorem sum_inv_two_pow_succ (n : ℕ) :
    ∑ k : Fin n, (1 : ℝ) / (2 : ℝ) ^ (k.1 + 1) = 1 - 1 / (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hpow : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ]; ring
    have hpos : (2 : ℝ) ^ n ≠ 0 := by positivity
    rw [hpow]
    field_simp
    ring

private theorem sum_inv_two_pow_add_two (n : ℕ) :
    ∑ k : Fin n, (1 : ℝ) / (2 : ℝ) ^ (k.1 + 2) = 1 / 2 - 1 / (2 : ℝ) ^ (n + 1) := by
  have h := sum_inv_two_pow_succ n
  have hmul : ∑ k : Fin n, (1 : ℝ) / (2 : ℝ) ^ (k.1 + 2) =
      (1 / 2 : ℝ) * ∑ k : Fin n, (1 : ℝ) / (2 : ℝ) ^ (k.1 + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show k.1 + 2 = (k.1 + 1) + 1 by omega, pow_succ]
    ring
  rw [hmul, h, pow_succ]
  ring

/-- **Witness for `## Formalization Notes` (`main.tex:1234-1235`)**: For every `n ≥ 1`, adding
`1 / 2^{n+2}` to `∑_{k=1}^n 1 / 2^{k+1}` yields `1 / 2 - 1 / 2^{n+2} < 1 / 2` (and leaves the
total outgoing probability from `s₀` strictly below `1`), whereas adding `1 / 2^{n+1}` yields
exactly `1 / 2`. -/
theorem appB_source_prob_typo_witness (n : ℕ) :
    (∑ k : Fin n, (1 : ℝ) / (2 : ℝ) ^ (k.1 + 2)) + 1 / (2 : ℝ) ^ (n + 2) =
      1 / 2 - 1 / (2 : ℝ) ^ (n + 2) ∧
    (∑ k : Fin n, (1 : ℝ) / (2 : ℝ) ^ (k.1 + 2)) + 1 / (2 : ℝ) ^ (n + 2) < 1 / 2 ∧
    (∑ k : Fin n, (1 : ℝ) / (2 : ℝ) ^ (k.1 + 2)) + 1 / (2 : ℝ) ^ (n + 1) = 1 / 2 := by
  rw [sum_inv_two_pow_add_two n]
  have h1 : 1 / (2 : ℝ) ^ (n + 1) = 2 * (1 / (2 : ℝ) ^ (n + 2)) := by
    rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]; ring
  have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ (n + 2) := by positivity
  refine ⟨by linarith, by linarith, by ring⟩

/-! ### Binary uniqueness lemma for Claim 3 (`main.tex:1313-1316`) -/

private theorem binary_sum_unique_one : ∀ (n : ℕ) (s : Fin n → ℕ),
    (∀ k, s k ≤ 2) →
    (∑ k : Fin n, 2 ^ (n - 1 - k.1) * s k) = 2 ^ n - 1 →
    ∀ k : Fin n, s k = 1 := by
  intro n
  induction n with
  | zero => intro _ _ _ k; exact Fin.elim0 k
  | succ n ih =>
    intro s hle hsum
    rw [Fin.sum_univ_castSucc] at hsum
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self,
      pow_zero, one_mul] at hsum
    have hsum_even : ∑ k : Fin n, 2 ^ (n - k.1) * s k.castSucc =
        2 * ∑ k : Fin n, 2 ^ (n - 1 - k.1) * s k.castSucc := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hexp : n - k.1 = (n - 1 - k.1) + 1 := by omega
      rw [hexp, pow_succ]; ring
    rw [hsum_even] at hsum
    have hpow_ge : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hlast_le : s (Fin.last n) ≤ 2 := hle (Fin.last n)
    have h2n1 : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by
      rw [pow_succ]; omega
    rw [h2n1] at hsum
    have hsn : s (Fin.last n) = 1 := by omega
    have hprev_sum : ∑ k : Fin n, 2 ^ (n - 1 - k.1) * s k.castSucc = 2 ^ n - 1 := by omega
    have hprev := ih (fun k => s k.castSucc) (fun k => hle k.castSucc) hprev_sum
    intro k
    refine Fin.lastCases hsn (fun j => hprev j) k

/-! ### Construction of the 2-player DAG game `appBGame φ hφ` -/

/-- Player `Circle` (`0`) in Appendix B. -/
@[expose] def plCircle : Fin 2 := 0

/-- Player `Box` (`1`) in Appendix B. -/
@[expose] def plBox : Fin 2 := 1

private theorem fin2_eq_circle_or_box (p : Fin 2) : p = plCircle ∨ p = plBox := by
  fin_cases p
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Vertices of the two-player DAG reduction game of Appendix B (`main.tex:1214-1325`). -/
inductive AppBVertex (φ : Norm3CNF) where
  /-- Initial stochastic vertex `s₀`. -/
  | s0
  /-- Clause-selection stochastic vertex `s₁`. -/
  | s1
  /-- Clause vertex `C_i`. -/
  | clause (i : Fin φ.clauses.length)
  /-- Literal vertex `L = (k, pos)` (`pos = true` for `x_k`, `false` for `¬x_k`). -/
  | lit (k : Fin φ.numVars) (pos : Bool)
  /-- Top vertex `⊤_L` controlled by `Circle`. -/
  | topLit (k : Fin φ.numVars) (pos : Bool)
  /-- Terminal vertex `t_⊥` with payoff `(1, 0)`. -/
  | tBot
  /-- Terminal vertex `t_⊤` with payoff `(1, 1)`. -/
  | tTop
  /-- Terminal vertex `t₁` with payoff `(0, 1)`. -/
  | t1
  /-- Terminal vertex `t₂` with payoff `(0, 0)`. -/
  | t2
  deriving DecidableEq

/-- Explicit equivalence witnessing finiteness of `AppBVertex φ`. -/
def appBVertexEquiv (φ : Norm3CNF) :
    AppBVertex φ ≃
      Unit ⊕ Unit ⊕ Fin φ.clauses.length ⊕ (Fin φ.numVars × Bool) ⊕
      (Fin φ.numVars × Bool) ⊕ Fin 4 where
  toFun
    | .s0 => Sum.inl ()
    | .s1 => Sum.inr (Sum.inl ())
    | .clause i => Sum.inr (Sum.inr (Sum.inl i))
    | .lit k b => Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, b))))
    | .topLit k b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, b)))))
    | .tBot => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr 0))))
    | .tTop => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr 1))))
    | .t1 => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr 2))))
    | .t2 => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr 3))))
  invFun
    | Sum.inl () => .s0
    | Sum.inr (Sum.inl ()) => .s1
    | Sum.inr (Sum.inr (Sum.inl i)) => .clause i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, b)))) => .lit k b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, b))))) => .topLit k b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr 0)))) => .tBot
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr 1)))) => .tTop
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr 2)))) => .t1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr 3)))) => .t2
  left_inv v := by cases v <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | ⟨⟩ | i | ⟨k, b⟩ | ⟨k, b⟩ | j
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · fin_cases j <;> rfl

instance instFintypeAppBVertex (φ : Norm3CNF) : Fintype (AppBVertex φ) :=
  Fintype.ofEquiv _ (appBVertexEquiv φ).symm

/-- The `r`-th literal of clause `i` of a valid `Norm3CNF` as a pair `(Fin φ.numVars, Bool)`. -/
def Norm3CNF.Valid.clauseLit {φ : Norm3CNF} (hφ : φ.Valid) (i : Fin φ.clauses.length) (r : Fin 3) :
    Fin φ.numVars × Bool :=
  let l := (φ.clauses.getD i.1 tautClause3).litAt r.1
  (⟨l.1, by
    have hmem : φ.clauses.getD i.1 tautClause3 ∈ φ.clauses := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2]; exact List.getElem_mem i.2
    rcases hφ.vars_lt _ hmem with ⟨h0, h1, h2⟩
    dsimp only [l]
    fin_cases r
    · rw [Clause3.litAt_zero]; exact h0
    · rw [Clause3.litAt_one]; exact h1
    · rw [Clause3.litAt_two]; exact h2⟩, l.2)

/-- The set of literal vertices occurring in clause `i`. -/
def appBClauseLits {φ : Norm3CNF} (hφ : φ.Valid) (i : Fin φ.clauses.length) :
    Finset (AppBVertex φ) :=
  Finset.univ.image fun r : Fin 3 =>
    let l := hφ.clauseLit i r
    AppBVertex.lit l.1 l.2

private theorem appB_s0_edges_sum (φ : Norm3CNF) :
    ∑ w ∈ insert AppBVertex.tBot (insert AppBVertex.s1
        (Finset.univ.image fun p : Fin φ.numVars × Bool => AppBVertex.lit p.1 p.2)),
      (match w with
        | .lit k _ => (1 : ℝ) / (2 : ℝ) ^ (k.1 + 2)
        | .tBot => 1 / (2 : ℝ) ^ (φ.numVars + 1)
        | .s1 => 1 / (2 : ℝ) ^ (φ.numVars + 1)
        | _ => 0) = 1 := by
  have ht_not : AppBVertex.tBot ∉ insert AppBVertex.s1
      (Finset.univ.image fun p : Fin φ.numVars × Bool => AppBVertex.lit p.1 p.2) := by
    simp
  have hs_not : AppBVertex.s1 ∉
      (Finset.univ.image fun p : Fin φ.numVars × Bool => AppBVertex.lit p.1 p.2) := by
    simp
  have hinj : Function.Injective
      (fun p : Fin φ.numVars × Bool => AppBVertex.lit (φ := φ) p.1 p.2) :=
    fun ⟨k1, b1⟩ ⟨k2, b2⟩ h => by cases h; rfl
  rw [Finset.sum_insert ht_not, Finset.sum_insert hs_not,
    Finset.sum_image (fun _ _ _ _ h => hinj h)]
  have hpair_sum : (∑ p : Fin φ.numVars × Bool, (1 : ℝ) / (2 : ℝ) ^ (p.1.1 + 2)) =
      ∑ k : Fin φ.numVars, (1 : ℝ) / (2 : ℝ) ^ (k.1 + 1) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Fintype.sum_bool]
    rw [show k.1 + 2 = (k.1 + 1) + 1 by omega, pow_succ]
    ring
  dsimp only
  rw [hpair_sum, sum_inv_two_pow_succ, pow_succ]
  ring

/-- The two-player DAG stochastic game `𝒢_B^φ` of Appendix B (`main.tex:1214-1325`) with the
repaired `1 / 2^{n+1}` probabilities on `(s₀, t_⊥)` and `(s₀, s₁)`. -/
noncomputable def appBGame (φ : Norm3CNF) (hφ : φ.Valid) :
    StochasticGame (AppBVertex φ) (Fin 2) where
  edges
    | .s0 => insert AppBVertex.tBot (insert AppBVertex.s1
        (Finset.univ.image fun p : Fin φ.numVars × Bool => AppBVertex.lit p.1 p.2))
    | .s1 => Finset.univ.image AppBVertex.clause
    | .clause i => insert AppBVertex.t1 (appBClauseLits hφ i)
    | .lit k b => {AppBVertex.topLit k b, AppBVertex.tBot}
    | .topLit _ _ => {AppBVertex.tTop, AppBVertex.t2}
    | .tBot | .tTop | .t1 | .t2 => ∅
  owner
    | .clause _ => some plBox
    | .lit _ _ => some plBox
    | .topLit _ _ => some plCircle
    | _ => none
  prob v w := match v, w with
    | .s0, .lit k _ => 1 / (2 : ℝ) ^ (k.1 + 2)
    | .s0, .tBot => 1 / (2 : ℝ) ^ (φ.numVars + 1)
    | .s0, .s1 => 1 / (2 : ℝ) ^ (φ.numVars + 1)
    | .s1, .clause _ => 1 / (φ.clauses.length : ℝ)
    | _, _ => 0
  prob_nonneg v w := by
    cases v <;> cases w <;> positivity
  prob_eq_zero_of_not_mem v w hw := by
    cases v <;> cases w <;> simp_all
  prob_sum_eq_one v ho hne := by
    cases v with
    | s0 =>
      refine (Finset.sum_congr rfl fun w _ => by cases w <;> rfl).trans (appB_s0_edges_sum φ)
    | s1 =>
      have hinj : Function.Injective (AppBVertex.clause (φ := φ)) := fun _ _ h => by cases h; rfl
      rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hm : (φ.clauses.length : ℝ) ≠ 0 := by
        have := hφ.clauses_ge; positivity
      exact mul_one_div_cancel hm
    | clause _ | lit _ _ | topLit _ _ => cases ho
    | tBot | tTop | t1 | t2 => exact absurd hne (by simp)
  payoff v p := match v, p.1 with
    | .tBot, 0 => 1
    | .tTop, _ => 1
    | .t1, 1 => 1
    | _, _ => 0
  payoff_nonneg v p := by
    cases v <;> fin_cases p <;> norm_num
  payoff_le_one v p := by
    cases v <;> fin_cases p <;> norm_num
  payoff_eq_zero_of_nonterminal v p hne := by
    cases v with
    | tBot | tTop | t1 | t2 => exact absurd hne (by simp)
    | s0 | s1 | clause _ | lit _ _ | topLit _ _ => fin_cases p <;> rfl
  init := AppBVertex.s0

/-- Target payoff constraint vector `(1, 1 / 2)` for `(Circle, Box)` in Appendix B. -/
@[expose] noncomputable def appBTarget : Fin 2 → ℝ := fun p =>
  if p = plCircle then 1 else 1 / 2

/-! ### Exact closed-form DAG payoff evaluation -/

private theorem appBGame_canReach_terminals {φ : Norm3CNF} (hφ : φ.Valid)
    (σ : (appBGame φ hφ).StrategyProfile) (v : AppBVertex φ) :
    CanReach ((appBGame φ hφ).transitionMatrix σ) v (appBGame φ hφ).terminals := by
  let G := appBGame φ hφ
  let P := G.transitionMatrix σ
  have hP : IsStochastic P := G.transitionMatrix_isStochastic σ
  have hterm : ∀ t : AppBVertex φ, G.edges t = ∅ → CanReach P t G.terminals := fun t ht =>
    canReach_of_mem hP ((G.mem_terminals t).mpr ht)
  have htop : ∀ k b, CanReach P (AppBVertex.topLit k b) G.terminals := by
    intro k b
    have hne : (G.edges (AppBVertex.topLit k b)).Nonempty :=
      ⟨AppBVertex.tTop, by simp [G, appBGame]⟩
    have ho : G.owner (AppBVertex.topLit k b) = some plCircle := rfl
    have hsum : ∑ w ∈ G.edges (AppBVertex.topLit k b), P (AppBVertex.topLit k b) w = 1 := by
      change ∑ w ∈ G.edges (AppBVertex.topLit k b),
        G.transitionMatrix σ (AppBVertex.topLit k b) w = 1
      simp_rw [G.transitionMatrix_player σ hne ho]
      exact (σ plCircle).sum_eq_one _ ho hne
    have hedg : G.edges (AppBVertex.topLit k b) = {AppBVertex.tTop, AppBVertex.t2} := rfl
    rw [hedg, Finset.sum_pair (by intro h; cases h)] at hsum
    by_cases h1 : 0 < P (AppBVertex.topLit k b) AppBVertex.tTop
    · exact canReach_of_step hP h1 (hterm AppBVertex.tTop rfl)
    · have h2 : 0 < P (AppBVertex.topLit k b) AppBVertex.t2 := by
        have := hP.nonneg (AppBVertex.topLit k b) AppBVertex.tTop; linarith
      exact canReach_of_step hP h2 (hterm AppBVertex.t2 rfl)
  have hlit : ∀ k b, CanReach P (AppBVertex.lit k b) G.terminals := by
    intro k b
    have hne : (G.edges (AppBVertex.lit k b)).Nonempty :=
      ⟨AppBVertex.tBot, by simp [G, appBGame]⟩
    have ho : G.owner (AppBVertex.lit k b) = some plBox := rfl
    have hsum : ∑ w ∈ G.edges (AppBVertex.lit k b), P (AppBVertex.lit k b) w = 1 := by
      change ∑ w ∈ G.edges (AppBVertex.lit k b), G.transitionMatrix σ (AppBVertex.lit k b) w = 1
      simp_rw [G.transitionMatrix_player σ hne ho]
      exact (σ plBox).sum_eq_one _ ho hne
    have hedg : G.edges (AppBVertex.lit k b) = {AppBVertex.topLit k b, AppBVertex.tBot} := rfl
    rw [hedg, Finset.sum_pair (by intro h; cases h)] at hsum
    by_cases h1 : 0 < P (AppBVertex.lit k b) (AppBVertex.topLit k b)
    · exact canReach_of_step hP h1 (htop k b)
    · have h2 : 0 < P (AppBVertex.lit k b) AppBVertex.tBot := by
        have := hP.nonneg (AppBVertex.lit k b) (AppBVertex.topLit k b); linarith
      exact canReach_of_step hP h2 (hterm AppBVertex.tBot rfl)
  have hcl : ∀ i, CanReach P (AppBVertex.clause i) G.terminals := by
    intro i
    have hne : (G.edges (AppBVertex.clause i)).Nonempty := ⟨AppBVertex.t1, by simp [G, appBGame]⟩
    have ho : G.owner (AppBVertex.clause i) = some plBox := rfl
    have hsum : ∑ w ∈ G.edges (AppBVertex.clause i), P (AppBVertex.clause i) w = 1 := by
      change ∑ w ∈ G.edges (AppBVertex.clause i), G.transitionMatrix σ (AppBVertex.clause i) w = 1
      simp_rw [G.transitionMatrix_player σ hne ho]
      exact (σ plBox).sum_eq_one _ ho hne
    obtain ⟨w, hw, hpos⟩ : ∃ w ∈ G.edges (AppBVertex.clause i), 0 < P (AppBVertex.clause i) w := by
      by_contra hall; push Not at hall
      have := Finset.sum_nonpos hall; linarith
    change w ∈ insert AppBVertex.t1 (appBClauseLits hφ i) at hw
    rcases Finset.mem_insert.mp hw with rfl | hwl
    · exact canReach_of_step hP hpos (hterm AppBVertex.t1 rfl)
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hwl
      exact canReach_of_step hP hpos (hlit _ _)
  cases v with
  | s0 =>
    have hne : (G.edges AppBVertex.s0).Nonempty := ⟨AppBVertex.tBot, by simp [G, appBGame]⟩
    have hpos : 0 < P AppBVertex.s0 AppBVertex.tBot := by
      change 0 < G.transitionMatrix σ AppBVertex.s0 AppBVertex.tBot
      rw [G.transitionMatrix_stochastic σ hne rfl]; dsimp [G, appBGame]; positivity
    exact canReach_of_step hP hpos (hterm AppBVertex.tBot rfl)
  | s1 =>
    have hm : 0 < φ.clauses.length := by have := hφ.clauses_ge; omega
    have hne : (G.edges AppBVertex.s1).Nonempty :=
      ⟨AppBVertex.clause ⟨0, hm⟩, by simp [G, appBGame]⟩
    have hpos : 0 < P AppBVertex.s1 (AppBVertex.clause ⟨0, hm⟩) := by
      change 0 < G.transitionMatrix σ AppBVertex.s1 (AppBVertex.clause ⟨0, hm⟩)
      rw [G.transitionMatrix_stochastic σ hne rfl]; dsimp [G, appBGame]; positivity
    exact canReach_of_step hP hpos (hcl ⟨0, hm⟩)
  | clause i => exact hcl i
  | lit k b => exact hlit k b
  | topLit k b => exact htop k b
  | tBot => exact hterm .tBot rfl
  | tTop => exact hterm .tTop rfl
  | t1 => exact hterm .t1 rfl
  | t2 => exact hterm .t2 rfl

private theorem appBGame_payoff_formulas {φ : Norm3CNF} (hφ : φ.Valid)
    (σ : (appBGame φ hφ).StrategyProfile) :
    let G := appBGame φ hφ
    let P := G.transitionMatrix σ
    (∀ k b,
      G.expectedPayoffFrom σ plCircle (AppBVertex.topLit k b) =
        P (AppBVertex.topLit k b) AppBVertex.tTop ∧
      G.expectedPayoffFrom σ plBox (AppBVertex.topLit k b) =
        P (AppBVertex.topLit k b) AppBVertex.tTop) ∧
    (∀ k b,
      G.expectedPayoffFrom σ plCircle (AppBVertex.lit k b) =
        1 - P (AppBVertex.lit k b) (AppBVertex.topLit k b) +
          P (AppBVertex.lit k b) (AppBVertex.topLit k b) *
            P (AppBVertex.topLit k b) AppBVertex.tTop ∧
      G.expectedPayoffFrom σ plBox (AppBVertex.lit k b) =
        P (AppBVertex.lit k b) (AppBVertex.topLit k b) *
          P (AppBVertex.topLit k b) AppBVertex.tTop) ∧
    (∀ i p, G.expectedPayoffFrom σ p (AppBVertex.clause i) =
      P (AppBVertex.clause i) AppBVertex.t1 * (if p = plBox then 1 else 0) +
      ∑ w ∈ appBClauseLits hφ i, P (AppBVertex.clause i) w * G.expectedPayoffFrom σ p w) ∧
    (∀ p, G.expectedPayoffFrom σ p AppBVertex.s1 =
      (1 / (φ.clauses.length : ℝ)) *
        ∑ i : Fin φ.clauses.length, G.expectedPayoffFrom σ p (AppBVertex.clause i)) ∧
    (G.expectedPayoffFrom σ plCircle AppBVertex.s0 =
      (∑ k : Fin φ.numVars, (1 / (2 : ℝ) ^ (k.1 + 2)) *
        (G.expectedPayoffFrom σ plCircle (AppBVertex.lit k true) +
         G.expectedPayoffFrom σ plCircle (AppBVertex.lit k false))) +
      1 / (2 : ℝ) ^ (φ.numVars + 1) +
      1 / (2 : ℝ) ^ (φ.numVars + 1) * G.expectedPayoffFrom σ plCircle AppBVertex.s1) ∧
    (G.expectedPayoffFrom σ plBox AppBVertex.s0 =
      (∑ k : Fin φ.numVars, (1 / (2 : ℝ) ^ (k.1 + 2)) *
        (G.expectedPayoffFrom σ plBox (AppBVertex.lit k true) +
         G.expectedPayoffFrom σ plBox (AppBVertex.lit k false))) +
      1 / (2 : ℝ) ^ (φ.numVars + 1) * G.expectedPayoffFrom σ plBox AppBVertex.s1) := by
  dsimp only
  let G := appBGame φ hφ
  let P := G.transitionMatrix σ
  have hP : IsStochastic P := G.transitionMatrix_isStochastic σ
  have hTabs : ∀ t ∈ G.terminals, P t t = 1 :=
    fun t ht => G.transitionMatrix_terminal_self σ ((G.mem_terminals t).mp ht)
  have hharm : ∀ p v, G.expectedPayoffFrom σ p v =
      ∑ w, P v w * G.expectedPayoffFrom σ p w := fun p v => by
    simp_rw [G.expectedPayoffFrom_eq_expectedReward]
    exact expectedReward_eq_sum hP hTabs _ v
  have hterm_val : ∀ p (t : AppBVertex φ), G.edges t = ∅ →
      G.expectedPayoffFrom σ p t = G.payoff t p := fun p t ht => by
    rw [G.expectedPayoffFrom_eq_expectedReward]
    exact expectedReward_terminal hP hTabs _ ((G.mem_terminals t).mpr ht)
  have htop : ∀ k b,
      G.expectedPayoffFrom σ plCircle (AppBVertex.topLit k b) =
        P (AppBVertex.topLit k b) AppBVertex.tTop ∧
      G.expectedPayoffFrom σ plBox (AppBVertex.topLit k b) =
        P (AppBVertex.topLit k b) AppBVertex.tTop := by
    intro k b
    have hne : (G.edges (AppBVertex.topLit k b)).Nonempty := ⟨.tTop, by simp [G, appBGame]⟩
    have ho : G.owner (AppBVertex.topLit k b) = some plCircle := rfl
    have hsub : ∀ p, ∑ w, P (AppBVertex.topLit k b) w * G.expectedPayoffFrom σ p w =
        ∑ w ∈ ({AppBVertex.tTop, AppBVertex.t2} : Finset _),
          P (AppBVertex.topLit k b) w * G.expectedPayoffFrom σ p w := fun p => by
      refine (Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_).symm
      change G.transitionMatrix σ (AppBVertex.topLit k b) w * _ = 0
      rw [G.transitionMatrix_player σ hne ho, (σ plCircle).support_subset _ _ hw, zero_mul]
    constructor
    · rw [hharm, hsub, Finset.sum_pair (by intro h; cases h),
        hterm_val _ .tTop rfl, hterm_val _ .t2 rfl]
      change P _ _ * 1 + P _ _ * 0 = _; ring
    · rw [hharm, hsub, Finset.sum_pair (by intro h; cases h),
        hterm_val _ .tTop rfl, hterm_val _ .t2 rfl]
      change P _ _ * 1 + P _ _ * 0 = _; ring
  have hlit : ∀ k b,
      G.expectedPayoffFrom σ plCircle (AppBVertex.lit k b) =
        1 - P (AppBVertex.lit k b) (AppBVertex.topLit k b) +
          P (AppBVertex.lit k b) (AppBVertex.topLit k b) *
            P (AppBVertex.topLit k b) AppBVertex.tTop ∧
      G.expectedPayoffFrom σ plBox (AppBVertex.lit k b) =
        P (AppBVertex.lit k b) (AppBVertex.topLit k b) *
          P (AppBVertex.topLit k b) AppBVertex.tTop := by
    intro k b
    have hne : (G.edges (AppBVertex.lit k b)).Nonempty := ⟨.tBot, by simp [G, appBGame]⟩
    have ho : G.owner (AppBVertex.lit k b) = some plBox := rfl
    have hsum1 : P (AppBVertex.lit k b) (AppBVertex.topLit k b) +
        P (AppBVertex.lit k b) AppBVertex.tBot = 1 := by
      have h1 : ∑ w ∈ G.edges (AppBVertex.lit k b), P (AppBVertex.lit k b) w = 1 := by
        change ∑ w ∈ G.edges (AppBVertex.lit k b), G.transitionMatrix σ (AppBVertex.lit k b) w = 1
        simp_rw [G.transitionMatrix_player σ hne ho]
        exact (σ plBox).sum_eq_one _ ho hne
      have hedg : G.edges (AppBVertex.lit k b) = {AppBVertex.topLit k b, AppBVertex.tBot} := rfl
      rw [hedg, Finset.sum_pair (by intro h; cases h)] at h1; exact h1
    have hsub : ∀ p, ∑ w, P (AppBVertex.lit k b) w * G.expectedPayoffFrom σ p w =
        ∑ w ∈ ({AppBVertex.topLit k b, AppBVertex.tBot} : Finset _),
          P (AppBVertex.lit k b) w * G.expectedPayoffFrom σ p w := fun p => by
      refine (Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_).symm
      change G.transitionMatrix σ (AppBVertex.lit k b) w * _ = 0
      rw [G.transitionMatrix_player σ hne ho, (σ plBox).support_subset _ _ hw, zero_mul]
    constructor
    · rw [hharm, hsub, Finset.sum_pair (by intro h; cases h), (htop k b).1, hterm_val _ .tBot rfl]
      change P _ _ * _ + P _ _ * 1 = _; linarith
    · rw [hharm, hsub, Finset.sum_pair (by intro h; cases h), (htop k b).2, hterm_val _ .tBot rfl]
      change P _ _ * _ + P _ _ * 0 = _; ring
  have hcl : ∀ i p, G.expectedPayoffFrom σ p (AppBVertex.clause i) =
      P (AppBVertex.clause i) AppBVertex.t1 * (if p = plBox then 1 else 0) +
      ∑ w ∈ appBClauseLits hφ i, P (AppBVertex.clause i) w * G.expectedPayoffFrom σ p w := by
    intro i p
    have hne : (G.edges (AppBVertex.clause i)).Nonempty := ⟨.t1, by simp [G, appBGame]⟩
    have ho : G.owner (AppBVertex.clause i) = some plBox := rfl
    have hsub : ∑ w, P (AppBVertex.clause i) w * G.expectedPayoffFrom σ p w =
        ∑ w ∈ insert AppBVertex.t1 (appBClauseLits hφ i),
          P (AppBVertex.clause i) w * G.expectedPayoffFrom σ p w := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_).symm
      change G.transitionMatrix σ (AppBVertex.clause i) w * _ = 0
      rw [G.transitionMatrix_player σ hne ho, (σ plBox).support_subset _ _ hw, zero_mul]
    have ht1_not : AppBVertex.t1 ∉ appBClauseLits hφ i := by
      simp [appBClauseLits]
    rw [hharm, hsub, Finset.sum_insert ht1_not, hterm_val _ .t1 rfl]
    congr 2
    fin_cases p <;> rfl
  have hs1 : ∀ p, G.expectedPayoffFrom σ p AppBVertex.s1 =
      (1 / (φ.clauses.length : ℝ)) *
        ∑ i : Fin φ.clauses.length, G.expectedPayoffFrom σ p (AppBVertex.clause i) := by
    intro p
    have hm : 0 < φ.clauses.length := by have := hφ.clauses_ge; omega
    have hne : (G.edges AppBVertex.s1).Nonempty := ⟨.clause ⟨0, hm⟩, by simp [G, appBGame]⟩
    have hsub : ∑ w, P AppBVertex.s1 w * G.expectedPayoffFrom σ p w =
        ∑ w ∈ Finset.univ.image AppBVertex.clause,
          P AppBVertex.s1 w * G.expectedPayoffFrom σ p w := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_).symm
      change G.transitionMatrix σ AppBVertex.s1 w * _ = 0
      rw [G.transitionMatrix_stochastic σ hne rfl, G.prob_eq_zero_of_not_mem _ _ hw, zero_mul]
    have hinj : Function.Injective (AppBVertex.clause (φ := φ)) := fun _ _ h => by cases h; rfl
    rw [hharm, hsub, Finset.sum_image (fun _ _ _ _ h => hinj h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change G.transitionMatrix σ AppBVertex.s1 _ * _ = _
    rw [G.transitionMatrix_stochastic σ hne rfl]; rfl
  have hs0_gen : ∀ p, G.expectedPayoffFrom σ p AppBVertex.s0 =
      (∑ k : Fin φ.numVars, (1 / (2 : ℝ) ^ (k.1 + 2)) *
        (G.expectedPayoffFrom σ p (AppBVertex.lit k true) +
         G.expectedPayoffFrom σ p (AppBVertex.lit k false))) +
      1 / (2 : ℝ) ^ (φ.numVars + 1) * G.payoff AppBVertex.tBot p +
      1 / (2 : ℝ) ^ (φ.numVars + 1) * G.expectedPayoffFrom σ p AppBVertex.s1 := by
    intro p
    have hne : (G.edges AppBVertex.s0).Nonempty := ⟨.tBot, by simp [G, appBGame]⟩
    have hsub : ∑ w, P AppBVertex.s0 w * G.expectedPayoffFrom σ p w =
        ∑ w ∈ G.edges AppBVertex.s0, P AppBVertex.s0 w * G.expectedPayoffFrom σ p w := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_).symm
      change G.transitionMatrix σ AppBVertex.s0 w * _ = 0
      rw [G.transitionMatrix_stochastic σ hne rfl, G.prob_eq_zero_of_not_mem _ _ hw, zero_mul]
    have ht_not : AppBVertex.tBot ∉ insert AppBVertex.s1
        (Finset.univ.image fun q : Fin φ.numVars × Bool => AppBVertex.lit q.1 q.2) := by simp
    have hs_not : AppBVertex.s1 ∉
        (Finset.univ.image fun q : Fin φ.numVars × Bool => AppBVertex.lit q.1 q.2) := by simp
    have hinj : Function.Injective
        (fun q : Fin φ.numVars × Bool => AppBVertex.lit (φ := φ) q.1 q.2) :=
      fun ⟨k1, b1⟩ ⟨k2, b2⟩ h => by cases h; rfl
    rw [hharm, hsub]
    change ∑ w ∈ insert AppBVertex.tBot (insert AppBVertex.s1
        (Finset.univ.image fun q : Fin φ.numVars × Bool => AppBVertex.lit q.1 q.2)),
        P AppBVertex.s0 w * G.expectedPayoffFrom σ p w = _
    rw [Finset.sum_insert ht_not, Finset.sum_insert hs_not,
      Finset.sum_image (fun _ _ _ _ h => hinj h), hterm_val p .tBot rfl]
    have hPt : P AppBVertex.s0 AppBVertex.tBot = 1 / (2 : ℝ) ^ (φ.numVars + 1) := by
      change G.transitionMatrix σ AppBVertex.s0 AppBVertex.tBot = _
      rw [G.transitionMatrix_stochastic σ hne rfl]; rfl
    have hPs : P AppBVertex.s0 AppBVertex.s1 = 1 / (2 : ℝ) ^ (φ.numVars + 1) := by
      change G.transitionMatrix σ AppBVertex.s0 AppBVertex.s1 = _
      rw [G.transitionMatrix_stochastic σ hne rfl]; rfl
    have hPlit : ∀ k b, P AppBVertex.s0 (AppBVertex.lit k b) = 1 / (2 : ℝ) ^ (k.1 + 2) := by
      intro k b
      change G.transitionMatrix σ AppBVertex.s0 (AppBVertex.lit k b) = _
      rw [G.transitionMatrix_stochastic σ hne rfl]; rfl
    have hpair : (∑ q : Fin φ.numVars × Bool,
        P AppBVertex.s0 (AppBVertex.lit q.1 q.2) *
          G.expectedPayoffFrom σ p (AppBVertex.lit q.1 q.2)) =
        ∑ k : Fin φ.numVars, (1 / (2 : ℝ) ^ (k.1 + 2)) *
          (G.expectedPayoffFrom σ p (AppBVertex.lit k true) +
           G.expectedPayoffFrom σ p (AppBVertex.lit k false)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Fintype.sum_bool, hPlit]; ring
    rw [hPt, hPs, hpair]; ring
  refine ⟨htop, hlit, hcl, hs1, ?_, ?_⟩
  · have h := hs0_gen plCircle
    have ht : G.payoff AppBVertex.tBot plCircle = 1 := rfl
    rw [ht, mul_one] at h; exact h
  · have h := hs0_gen plBox
    have ht : G.payoff AppBVertex.tBot plBox = 0 := rfl
    rw [ht, mul_zero, add_zero] at h; exact h

/-! ### Proposition `prop:formulaimpliesNE` (`main.tex:1215-1241`) -/

/-- **Proposition (`prop:formulaimpliesNE`, `main.tex:1215-1241`)**: If `φ` is satisfiable, then
the two-player DAG game `appBGame φ hφ` admits an exact constrained stationary Nash equilibrium
with expected payoffs `(1, 1 / 2)`. -/
theorem appB_prop_formulaimpliesNE {φ : Norm3CNF} (hφ : φ.Valid) (hsat : φ.Satisfiable) :
    ∃ σ, (appBGame φ hφ).IsConstrainedNashEquilibrium appBTarget appBTarget σ := by
  obtain ⟨ν, hν⟩ := hsat
  let G := appBGame φ hφ
  have hpick_ex : ∀ i : Fin φ.clauses.length,
      ∃ r : Fin 3, ν (hφ.clauseLit i r).1.1 = (hφ.clauseLit i r).2 := by
    intro i
    have hmem : φ.clauses.getD i.1 tautClause3 ∈ φ.clauses := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2]; exact List.getElem_mem i.2
    rcases hν _ hmem with h0 | h1 | h2
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
  let pick : Fin φ.clauses.length → Fin 3 := fun i => Classical.choose (hpick_ex i)
  have hpick_spec : ∀ i : Fin φ.clauses.length,
      ν (hφ.clauseLit i (pick i)).1.1 = (hφ.clauseLit i (pick i)).2 :=
    fun i => Classical.choose_spec (hpick_ex i)
  let circlePure : G.PureStrategy plCircle :=
    { choice := fun
        | .topLit k b => if ν k.1 = b then AppBVertex.tTop else AppBVertex.t2
        | v => v
      choice_mem := fun v ho _ => by
        cases v with
        | topLit k b => dsimp only; split_ifs <;> simp [G, appBGame]
        | s0 | s1 | clause _ | lit _ _ | tBot | tTop | t1 | t2 => cases ho }
  let boxPure : G.PureStrategy plBox :=
    { choice := fun
        | .clause i => AppBVertex.lit (hφ.clauseLit i (pick i)).1 (hφ.clauseLit i (pick i)).2
        | .lit k b => if ν k.1 = b then AppBVertex.topLit k b else AppBVertex.tBot
        | v => v
      choice_mem := fun v ho _ => by
        cases v with
        | clause i =>
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨pick i, Finset.mem_univ _, rfl⟩)
        | lit k b => dsimp only; split_ifs <;> simp [G, appBGame]
        | s0 | s1 | topLit _ _ | tBot | tTop | t1 | t2 => cases ho }
  let σ : G.StrategyProfile := fun p =>
    if h : p = plCircle then h ▸ circlePure.toStrategy
    else
      have hp : p = plBox := (fin2_eq_circle_or_box p).resolve_left h
      hp ▸ boxPure.toStrategy
  have hP_top : ∀ (σ' : G.StrategyProfile), σ' plCircle = σ plCircle →
      ∀ k b, G.transitionMatrix σ' (AppBVertex.topLit k b) AppBVertex.tTop =
        if ν k.1 = b then 1 else 0 := by
    intro σ' hσ' k b
    have hne : (G.edges (AppBVertex.topLit k b)).Nonempty := ⟨.tTop, by simp [G, appBGame]⟩
    have ho : G.owner (AppBVertex.topLit k b) = some plCircle := rfl
    rw [G.transitionMatrix_player σ' hne ho, hσ']
    dsimp only [σ]
    simp only [↓reduceDIte, StochasticGame.PureStrategy.toStrategy_dist, ho, hne, true_and,
      circlePure]
    by_cases h : ν k.1 = b <;> simp [h]
  have hP_lit : ∀ k b,
      G.transitionMatrix σ (AppBVertex.lit k b) (AppBVertex.topLit k b) =
        if ν k.1 = b then 1 else 0 := by
    intro k b
    have hne : (G.edges (AppBVertex.lit k b)).Nonempty := ⟨.tBot, by simp [G, appBGame]⟩
    have ho : G.owner (AppBVertex.lit k b) = some plBox := rfl
    rw [G.transitionMatrix_player σ hne ho]
    dsimp only [σ]
    have hne_p : plBox ≠ plCircle := by decide
    simp only [hne_p, ↓reduceDIte, StochasticGame.PureStrategy.toStrategy_dist, ho, hne, true_and,
      boxPure]
    by_cases h : ν k.1 = b <;> simp [h]
  have hP_cl : ∀ i w,
      G.transitionMatrix σ (AppBVertex.clause i) w =
        if w = AppBVertex.lit (hφ.clauseLit i (pick i)).1 (hφ.clauseLit i (pick i)).2
        then 1 else 0 := by
    intro i w
    have hne : (G.edges (AppBVertex.clause i)).Nonempty := ⟨.t1, by simp [G, appBGame]⟩
    have ho : G.owner (AppBVertex.clause i) = some plBox := rfl
    rw [G.transitionMatrix_player σ hne ho]
    dsimp only [σ]
    have hne_p : plBox ≠ plCircle := by decide
    simp only [hne_p, ↓reduceDIte, StochasticGame.PureStrategy.toStrategy_dist, ho, hne, true_and,
      boxPure]
  have hf := appBGame_payoff_formulas hφ σ
  have he_lit_circ : ∀ k b, G.expectedPayoffFrom σ plCircle (AppBVertex.lit k b) = 1 := by
    intro k b
    rw [(hf.2.1 k b).1, hP_lit k b, hP_top σ rfl k b]
    split_ifs <;> norm_num
  have he_lit_box : ∀ k b,
      G.expectedPayoffFrom σ plBox (AppBVertex.lit k b) = if ν k.1 = b then 1 else 0 := by
    intro k b
    rw [(hf.2.1 k b).2, hP_lit k b, hP_top σ rfl k b]
    split_ifs <;> norm_num
  have he_cl_both : ∀ i p, G.expectedPayoffFrom σ p (AppBVertex.clause i) = 1 := by
    intro i p
    rw [hf.2.2.1 i p]
    let v_pick := AppBVertex.lit (hφ.clauseLit i (pick i)).1 (hφ.clauseLit i (pick i)).2
    have hPt1 : G.transitionMatrix σ (AppBVertex.clause i) AppBVertex.t1 = 0 := by
      rw [hP_cl i]; simp
    have hvmem : v_pick ∈ appBClauseLits hφ i :=
      Finset.mem_image.mpr ⟨pick i, Finset.mem_univ _, rfl⟩
    rw [hPt1, zero_mul, zero_add, Finset.sum_eq_single v_pick]
    · rw [hP_cl i]; simp only [v_pick, ↓reduceIte, one_mul]
      rcases fin2_eq_circle_or_box p with rfl | rfl
      · exact he_lit_circ _ _
      · rw [he_lit_box]; simp [hpick_spec i]
    · intro w _ hne; rw [hP_cl i]; simp only [v_pick, hne, ↓reduceIte, zero_mul]
    · intro h; exact absurd hvmem h
  have he_s1_both : ∀ p, G.expectedPayoffFrom σ p AppBVertex.s1 = 1 := by
    intro p
    rw [hf.2.2.2.1 p]
    simp_rw [show ∀ i, (appBGame φ hφ).expectedPayoffFrom σ p (AppBVertex.clause i) = 1 from
      fun i => he_cl_both i p]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hm : (φ.clauses.length : ℝ) ≠ 0 := by have := hφ.clauses_ge; positivity
    exact one_div_mul_cancel hm
  have hpay_circ : G.expectedPayoff σ plCircle = 1 := by
    rw [G.expectedPayoff_eq_init]
    change G.expectedPayoffFrom σ plCircle AppBVertex.s0 = 1
    rw [hf.2.2.2.2.1]
    simp_rw [show ∀ k b, (appBGame φ hφ).expectedPayoffFrom σ plCircle (AppBVertex.lit k b) = 1
        from he_lit_circ,
      show (appBGame φ hφ).expectedPayoffFrom σ plCircle AppBVertex.s1 = 1 from he_s1_both plCircle]
    simp only [mul_one]
    have hsum : ∑ k : Fin φ.numVars, (1 / (2 : ℝ) ^ (k.1 + 2)) * ((1 : ℝ) + 1) =
        1 - 1 / (2 : ℝ) ^ φ.numVars := by
      rw [← sum_inv_two_pow_succ]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show k.1 + 2 = (k.1 + 1) + 1 by omega, pow_succ]; ring
    rw [hsum, pow_succ]; ring
  have hpay_box : G.expectedPayoff σ plBox = 1 / 2 := by
    rw [G.expectedPayoff_eq_init]
    change G.expectedPayoffFrom σ plBox AppBVertex.s0 = 1 / 2
    rw [hf.2.2.2.2.2]
    simp_rw [show ∀ k b, (appBGame φ hφ).expectedPayoffFrom σ plBox (AppBVertex.lit k b) =
          (if ν k.1 = b then 1 else 0) from he_lit_box,
      show (appBGame φ hφ).expectedPayoffFrom σ plBox AppBVertex.s1 = 1 from he_s1_both plBox]
    simp only [mul_one]
    have hsum : ∑ k : Fin φ.numVars, (1 / (2 : ℝ) ^ (k.1 + 2)) *
        ((if ν k.1 = true then (1 : ℝ) else 0) + (if ν k.1 = false then (1 : ℝ) else 0)) =
        1 / 2 - 1 / (2 : ℝ) ^ (φ.numVars + 1) := by
      rw [← sum_inv_two_pow_add_two]
      refine Finset.sum_congr rfl fun k _ => ?_
      cases ν k.1 <;> simp
    rw [hsum]; ring
  refine ⟨σ, ⟨fun p σ_dev => ?_, fun p => ?_⟩⟩
  · rcases fin2_eq_circle_or_box p with rfl | rfl
    · rw [hpay_circ, G.expectedPayoff_eq_init]
      exact G.expectedPayoffFrom_le_one _ _ _
    · -- Box deviates: Circle's strategy at `topLit k b` is unchanged, so at every `lit k b`
      -- Box gets `≤ if ν k = b then 1 else 0`, and at `s1` Box gets `≤ 1`!
      let σ' := σ.update plBox σ_dev
      have hf' := appBGame_payoff_formulas hφ σ'
      have hcirc_eq : σ' plCircle = σ plCircle :=
        StochasticGame.StrategyProfile.update_of_ne σ (by decide : plCircle ≠ plBox) σ_dev
      have hlit_le : ∀ k b,
          G.expectedPayoffFrom σ' plBox (AppBVertex.lit k b) ≤
            if ν k.1 = b then 1 else 0 := by
        intro k b
        rw [(hf'.2.1 k b).2, hP_top σ' hcirc_eq k b]
        split_ifs with hνb
        · rw [mul_one]; exact (G.transitionMatrix_isStochastic σ').le_one _ _
        · rw [mul_zero]
      have hs1_le : G.expectedPayoffFrom σ' plBox AppBVertex.s1 ≤ 1 :=
        G.expectedPayoffFrom_le_one σ' plBox AppBVertex.s1
      change G.expectedPayoff σ' plBox ≤ G.expectedPayoff σ plBox
      rw [hpay_box, G.expectedPayoff_eq_init]
      change G.expectedPayoffFrom σ' plBox AppBVertex.s0 ≤ 1 / 2
      rw [hf'.2.2.2.2.2]
      have hsum_le : ∑ k : Fin φ.numVars, (1 / (2 : ℝ) ^ (k.1 + 2)) *
          (G.expectedPayoffFrom σ' plBox (AppBVertex.lit k true) +
           G.expectedPayoffFrom σ' plBox (AppBVertex.lit k false)) ≤
          1 / 2 - 1 / (2 : ℝ) ^ (φ.numVars + 1) := by
        rw [← sum_inv_two_pow_add_two]
        refine Finset.sum_le_sum fun k _ => ?_
        have h1 := hlit_le k true
        have h2 := hlit_le k false
        have hsum1 : (if ν k.1 = true then (1 : ℝ) else 0) +
            (if ν k.1 = false then (1 : ℝ) else 0) = 1 := by cases ν k.1 <;> simp
        have hpos : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (k.1 + 2) := by positivity
        nlinarith
      have hpos_n : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (φ.numVars + 1) := by positivity
      nlinarith
  · rcases fin2_eq_circle_or_box p with rfl | rfl
    · change appBTarget plCircle ≤ G.expectedPayoff σ plCircle ∧
        G.expectedPayoff σ plCircle ≤ appBTarget plCircle
      simp only [appBTarget, ↓reduceIte, hpay_circ]; exact ⟨le_rfl, le_rfl⟩
    · change appBTarget plBox ≤ G.expectedPayoff σ plBox ∧
        G.expectedPayoff σ plBox ≤ appBTarget plBox
      simp only [appBTarget, show plBox ≠ plCircle by decide, ↓reduceIte, hpay_box]
      exact ⟨le_rfl, le_rfl⟩

/-! ### Proposition `prop:NEimpliesFormula` and its three Claims (`main.tex:1243-1325`) -/

/-- **Claim 1 of `prop:NEimpliesFormula` (`main.tex:1250-1285`)**: In any `ε`-constrained stationary
NE of `appBGame φ hφ` with constraints `appBTarget`, for every literal `L = (k, b)` with
`δ = 2^{k+2} · ε < 1 / 4`, Box's expected payoff from `L` satisfies either `e_□(L) ≤ δ` or
`e_□(L) ≥ 1 - 3δ`. -/
theorem appB_claim_literal_dichotomy {φ : Norm3CNF} (hφ : φ.Valid) {ε : ℝ}
    {σ : (appBGame φ hφ).StrategyProfile}
    (hCNE : (appBGame φ hφ).IsEpsConstrainedNashEquilibrium ε appBTarget appBTarget σ)
    (k : Fin φ.numVars) (b : Bool)
    (hδ : (2 : ℝ) ^ (k.1 + 2) * ε < 1 / 4) :
    let δ := (2 : ℝ) ^ (k.1 + 2) * ε
    (appBGame φ hφ).expectedPayoffFrom σ plBox (AppBVertex.lit k b) ≤ δ ∨
    1 - 3 * δ ≤ (appBGame φ hφ).expectedPayoffFrom σ plBox (AppBVertex.lit k b) := by
  dsimp only
  let G := appBGame φ hφ
  let P := G.transitionMatrix σ
  have hP : IsStochastic P := G.transitionMatrix_isStochastic σ
  let δ := (2 : ℝ) ^ (k.1 + 2) * ε
  let β := P (AppBVertex.lit k b) (AppBVertex.topLit k b)
  let γ := P (AppBVertex.topLit k b) AppBVertex.tTop
  have hβ0 : 0 ≤ β := hP.nonneg _ _
  have hβ1 : β ≤ 1 := hP.le_one _ _
  have hγ0 : 0 ≤ γ := hP.nonneg _ _
  have hγ1 : γ ≤ 1 := hP.le_one _ _
  have hf := appBGame_payoff_formulas hφ σ
  have he_circ_L : G.expectedPayoffFrom σ plCircle (AppBVertex.lit k b) = 1 - β + β * γ :=
    (hf.2.1 k b).1
  have he_box_L : G.expectedPayoffFrom σ plBox (AppBVertex.lit k b) = β * γ :=
    (hf.2.1 k b).2
  -- Eq. (3): `β - β * γ ≤ δ`, from Circle's global payoff constraint `e_○(s₀) ≥ 1 - ε`
  have heq3 : β - β * γ ≤ δ := by
    have hcirc_con : 1 - ε ≤ G.expectedPayoff σ plCircle := by
      have h := (hCNE.2 plCircle).1; simp only [appBTarget, ↓reduceIte] at h; exact h
    rw [G.expectedPayoff_eq_init] at hcirc_con
    change 1 - ε ≤ G.expectedPayoffFrom σ plCircle AppBVertex.s0 at hcirc_con
    rw [hf.2.2.2.2.1] at hcirc_con
    have hother : ∀ j : Fin φ.numVars, j ≠ k →
        (1 / (2 : ℝ) ^ (j.1 + 2)) *
          (G.expectedPayoffFrom σ plCircle (AppBVertex.lit j true) +
           G.expectedPayoffFrom σ plCircle (AppBVertex.lit j false)) ≤
        (1 / (2 : ℝ) ^ (j.1 + 2)) * 2 := fun j _ =>
      mul_le_mul_of_nonneg_left
        (by linarith [G.expectedPayoffFrom_le_one σ plCircle (AppBVertex.lit j true),
          G.expectedPayoffFrom_le_one σ plCircle (AppBVertex.lit j false)]) (by positivity)
    have hsplit : ∑ j : Fin φ.numVars, (1 / (2 : ℝ) ^ (j.1 + 2)) *
          (G.expectedPayoffFrom σ plCircle (AppBVertex.lit j true) +
           G.expectedPayoffFrom σ plCircle (AppBVertex.lit j false)) ≤
        (1 - 1 / (2 : ℝ) ^ φ.numVars) -
          (1 / (2 : ℝ) ^ (k.1 + 2)) *
            (1 - G.expectedPayoffFrom σ plCircle (AppBVertex.lit k b)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have her_le : ∑ j ∈ Finset.univ.erase k, (1 / (2 : ℝ) ^ (j.1 + 2)) *
            (G.expectedPayoffFrom σ plCircle (AppBVertex.lit j true) +
             G.expectedPayoffFrom σ plCircle (AppBVertex.lit j false)) ≤
          ∑ j ∈ Finset.univ.erase k, (1 / (2 : ℝ) ^ (j.1 + 2)) * 2 :=
        Finset.sum_le_sum fun j hj => hother j (Finset.mem_erase.mp hj).1
      have htot : ∑ j : Fin φ.numVars, (1 / (2 : ℝ) ^ (j.1 + 2)) * 2 =
          1 - 1 / (2 : ℝ) ^ φ.numVars := by
        rw [← sum_inv_two_pow_succ]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show j.1 + 2 = (j.1 + 1) + 1 by omega, pow_succ]; ring
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at htot
      have hk_bound : G.expectedPayoffFrom σ plCircle (AppBVertex.lit k true) +
          G.expectedPayoffFrom σ plCircle (AppBVertex.lit k false) ≤
          1 + G.expectedPayoffFrom σ plCircle (AppBVertex.lit k b) := by
        cases b
        · linarith [G.expectedPayoffFrom_le_one σ plCircle (AppBVertex.lit k true)]
        · linarith [G.expectedPayoffFrom_le_one σ plCircle (AppBVertex.lit k false)]
      have hk_mul := mul_le_mul_of_nonneg_left hk_bound
        (show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (k.1 + 2) by positivity)
      linarith
    have hs1_le : G.expectedPayoffFrom σ plCircle AppBVertex.s1 ≤ 1 :=
      G.expectedPayoffFrom_le_one σ plCircle AppBVertex.s1
    have hpow_n : 1 / (2 : ℝ) ^ (φ.numVars + 1) + 1 / (2 : ℝ) ^ (φ.numVars + 1) =
        1 / (2 : ℝ) ^ φ.numVars := by rw [pow_succ]; ring
    have h1 : (1 / (2 : ℝ) ^ (k.1 + 2)) * (β - β * γ) ≤ ε := by
      have hnn : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (φ.numVars + 1) := by positivity
      rw [he_circ_L] at hsplit
      nlinarith
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k.1 + 2) := by positivity
    have hmul := mul_le_mul_of_nonneg_left h1 h2pos.le
    rw [← mul_assoc, mul_one_div_cancel h2pos.ne', one_mul] at hmul
    exact hmul
  -- Eq. (4): `γ - β * γ ≤ δ`, from Box deviating deterministically to `topLit k b` at `lit k b`
  have heq4 : γ - β * γ ≤ δ := by
    let σ_dev : G.Strategy plBox :=
      { dist := fun v w =>
          if v = AppBVertex.lit k b then (if w = AppBVertex.topLit k b then 1 else 0)
          else (σ plBox).dist v w
        nonneg := fun v w => by
          split_ifs
          · norm_num
          · norm_num
          · exact (σ plBox).nonneg v w
        support_subset := fun v w hw => by
          split_ifs with hv hwt
          · subst hv hwt; exfalso; apply hw; simp [G, appBGame]
          · rfl
          · exact (σ plBox).support_subset v w hw
        sum_eq_one := fun v ho hne => by
          by_cases hv : v = AppBVertex.lit k b
          · subst hv; simp only [↓reduceIte]
            rw [Finset.sum_eq_single (AppBVertex.topLit k b)]
            · simp
            · intro w _ hne; simp [hne]
            · intro hm; exfalso; apply hm; simp [G, appBGame]
          · simp only [hv, ↓reduceIte]; exact (σ plBox).sum_eq_one v ho hne }
    let σ' := σ.update plBox σ_dev
    have hf' := appBGame_payoff_formulas hφ σ'
    have hcirc_eq : σ' plCircle = σ plCircle :=
      StochasticGame.StrategyProfile.update_of_ne σ (by decide : plCircle ≠ plBox) σ_dev
    have hP'_top : ∀ j c, G.transitionMatrix σ' (AppBVertex.topLit j c) AppBVertex.tTop =
        P (AppBVertex.topLit j c) AppBVertex.tTop := fun j c => by
      have hne : (G.edges (AppBVertex.topLit j c)).Nonempty := ⟨.tTop, by simp [G, appBGame]⟩
      change G.transitionMatrix σ' _ _ = G.transitionMatrix σ _ _
      rw [G.transitionMatrix_player σ' hne rfl, G.transitionMatrix_player σ hne rfl, hcirc_eq]
    have hP'_lit_ne : ∀ j c, (j ≠ k ∨ c ≠ b) →
        G.transitionMatrix σ' (AppBVertex.lit j c) (AppBVertex.topLit j c) =
          P (AppBVertex.lit j c) (AppBVertex.topLit j c) := fun j c hne_jc => by
      have hne : (G.edges (AppBVertex.lit j c)).Nonempty := ⟨.tBot, by simp [G, appBGame]⟩
      have hvne : AppBVertex.lit j c ≠ AppBVertex.lit k b := by
        intro h; cases h; rcases hne_jc with h | h <;> exact h rfl
      change G.transitionMatrix σ' _ _ = G.transitionMatrix σ _ _
      rw [G.transitionMatrix_player σ' hne rfl, G.transitionMatrix_player σ hne rfl]
      dsimp only [σ']
      rw [StochasticGame.StrategyProfile.update_self]
      simp [σ_dev, hvne]
    have hP'_lit_kb :
        G.transitionMatrix σ' (AppBVertex.lit k b) (AppBVertex.topLit k b) = 1 := by
      have hne : (G.edges (AppBVertex.lit k b)).Nonempty := ⟨.tBot, by simp [G, appBGame]⟩
      rw [G.transitionMatrix_player σ' hne rfl]
      dsimp only [σ']
      rw [StochasticGame.StrategyProfile.update_self]
      simp [σ_dev]
    have he'_lit_ge : ∀ j c,
        G.expectedPayoffFrom σ plBox (AppBVertex.lit j c) ≤
          G.expectedPayoffFrom σ' plBox (AppBVertex.lit j c) := by
      intro j c
      rw [(hf.2.1 j c).2, (hf'.2.1 j c).2, hP'_top j c]
      by_cases h : j = k ∧ c = b
      · rcases h with ⟨rfl, rfl⟩; rw [hP'_lit_kb, one_mul]; nlinarith
      · rw [hP'_lit_ne j c (by tauto)]
    have he'_cl_ge : ∀ i, G.expectedPayoffFrom σ plBox (AppBVertex.clause i) ≤
        G.expectedPayoffFrom σ' plBox (AppBVertex.clause i) := by
      intro i
      rw [hf.2.2.1 i plBox, hf'.2.2.1 i plBox]
      have hne : (G.edges (AppBVertex.clause i)).Nonempty := ⟨.t1, by simp [G, appBGame]⟩
      have hPcl_eq : ∀ w, G.transitionMatrix σ' (AppBVertex.clause i) w =
          P (AppBVertex.clause i) w := fun w => by
        change G.transitionMatrix σ' _ _ = G.transitionMatrix σ _ _
        rw [G.transitionMatrix_player σ' hne rfl, G.transitionMatrix_player σ hne rfl]
        dsimp only [σ']
        rw [StochasticGame.StrategyProfile.update_self]
        simp [σ_dev]
      rw [hPcl_eq AppBVertex.t1]
      refine add_le_add le_rfl (Finset.sum_le_sum fun w hw => ?_)
      rw [hPcl_eq w]
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hw
      exact mul_le_mul_of_nonneg_left (he'_lit_ge _ _) (hP.nonneg _ _)
    have he'_s1_ge : G.expectedPayoffFrom σ plBox AppBVertex.s1 ≤
        G.expectedPayoffFrom σ' plBox AppBVertex.s1 := by
      rw [hf.2.2.2.1 plBox, hf'.2.2.2.1 plBox]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => he'_cl_ge i) (by positivity)
    have hdev := hCNE.1 plBox σ_dev
    change G.expectedPayoff σ' plBox - ε ≤ G.expectedPayoff σ plBox at hdev
    rw [G.expectedPayoff_eq_init, G.expectedPayoff_eq_init] at hdev
    change G.expectedPayoffFrom σ' plBox AppBVertex.s0 - ε ≤
      G.expectedPayoffFrom σ plBox AppBVertex.s0 at hdev
    rw [hf.2.2.2.2.2, hf'.2.2.2.2.2] at hdev
    have hdiff_sum : (1 / (2 : ℝ) ^ (k.1 + 2)) * (γ - β * γ) ≤
        (∑ j : Fin φ.numVars, (1 / (2 : ℝ) ^ (j.1 + 2)) *
          (G.expectedPayoffFrom σ' plBox (AppBVertex.lit j true) +
           G.expectedPayoffFrom σ' plBox (AppBVertex.lit j false))) -
        (∑ j : Fin φ.numVars, (1 / (2 : ℝ) ^ (j.1 + 2)) *
          (G.expectedPayoffFrom σ plBox (AppBVertex.lit j true) +
           G.expectedPayoffFrom σ plBox (AppBVertex.lit j false))) := by
      rw [← Finset.sum_sub_distrib]
      have hterm_nn : ∀ j : Fin φ.numVars, 0 ≤
          (1 / (2 : ℝ) ^ (j.1 + 2)) *
            (G.expectedPayoffFrom σ' plBox (AppBVertex.lit j true) +
             G.expectedPayoffFrom σ' plBox (AppBVertex.lit j false)) -
          (1 / (2 : ℝ) ^ (j.1 + 2)) *
            (G.expectedPayoffFrom σ plBox (AppBVertex.lit j true) +
             G.expectedPayoffFrom σ plBox (AppBVertex.lit j false)) := fun j => by
        have h1 := he'_lit_ge j true
        have h2 := he'_lit_ge j false
        have hpos : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (j.1 + 2) := by positivity
        nlinarith
      have hsingle := Finset.single_le_sum (fun j _ => hterm_nn j) (Finset.mem_univ k)
      have hk_eq : G.expectedPayoffFrom σ' plBox (AppBVertex.lit k b) -
          G.expectedPayoffFrom σ plBox (AppBVertex.lit k b) = γ - β * γ := by
        rw [(hf'.2.1 k b).2, hP'_lit_kb, hP'_top k b, one_mul, he_box_L]
      have hk_other : 0 ≤ G.expectedPayoffFrom σ' plBox (AppBVertex.lit k (!b)) -
          G.expectedPayoffFrom σ plBox (AppBVertex.lit k (!b)) := by
        linarith [he'_lit_ge k (!b)]
      have hpos : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (k.1 + 2) := by positivity
      cases b <;> (simp only [Bool.not_true, Bool.not_false] at hk_other; nlinarith)
    have h1 : (1 / (2 : ℝ) ^ (k.1 + 2)) * (γ - β * γ) ≤ ε := by
      have hnn : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (φ.numVars + 1) := by positivity
      nlinarith
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k.1 + 2) := by positivity
    have hmul := mul_le_mul_of_nonneg_left h1 h2pos.le
    rw [← mul_assoc, mul_one_div_cancel h2pos.ne', one_mul] at hmul
    exact hmul
  -- Case split on `β ≤ 1 / 2` vs `β > 1 / 2`
  change G.expectedPayoffFrom σ plBox (AppBVertex.lit k b) ≤ δ ∨
    1 - 3 * δ ≤ G.expectedPayoffFrom σ plBox (AppBVertex.lit k b)
  rw [he_box_L]
  by_cases hβhalf : β ≤ 1 / 2
  · left
    have hγ_le : γ ≤ 2 * δ := by nlinarith
    nlinarith
  · right
    push Not at hβhalf
    have hγ_ge : 1 - 2 * δ ≤ γ := by nlinarith
    have h1m2δ_pos : 0 < 1 - 2 * δ := by linarith
    have hprod : (1 - 2 * δ) * (1 - β) ≤ δ := by nlinarith
    nlinarith

/-- **Claim 2 of `prop:NEimpliesFormula` (`main.tex:1290-1304`)**: Every clause `C_i` has Box payoff
`≥ 1 - 2^{n+1} · m · ε` and contains a literal `L = (k, b)` with high Box payoff
`e_□(L) ≥ 1 - 3 · 2^{k+2} · ε`. -/
theorem appB_claim_clause_has_high_literal {φ : Norm3CNF} (hφ : φ.Valid) {ε : ℝ}
    {σ : (appBGame φ hφ).StrategyProfile}
    (hCNE : (appBGame φ hφ).IsEpsConstrainedNashEquilibrium ε appBTarget appBTarget σ)
    (hε_pos : 0 < ε)
    (hε_small : (2 : ℝ) ^ (φ.numVars + 1) * (φ.clauses.length : ℝ) * ε < 1 / 8)
    (i : Fin φ.clauses.length) :
    1 - (2 : ℝ) ^ (φ.numVars + 1) * (φ.clauses.length : ℝ) * ε ≤
      (appBGame φ hφ).expectedPayoffFrom σ plBox (AppBVertex.clause i) ∧
    ∃ r : Fin 3,
      let l := hφ.clauseLit i r
      1 - 3 * ((2 : ℝ) ^ (l.1.1 + 2) * ε) ≤
        (appBGame φ hφ).expectedPayoffFrom σ plBox (AppBVertex.lit l.1 l.2) := by
  let G := appBGame φ hφ
  let P := G.transitionMatrix σ
  have hP : IsStochastic P := G.transitionMatrix_isStochastic σ
  have hf := appBGame_payoff_formulas hφ σ
  have hm_pos : (0 : ℝ) < (φ.clauses.length : ℝ) := by have := hφ.clauses_ge; positivity
  let δC := (2 : ℝ) ^ (φ.numVars + 1) * (φ.clauses.length : ℝ) * ε
  -- Step 1: From `e_○(s₀) ≥ 1 - ε`, deduce `e_○(C_i) ≥ 1 - δC`, hence `P (clause i) t1 ≤ δC`
  have hPt1_le : P (AppBVertex.clause i) AppBVertex.t1 ≤ δC := by
    have hcirc_con : 1 - ε ≤ G.expectedPayoff σ plCircle := by
      have h := (hCNE.2 plCircle).1; simp only [appBTarget, ↓reduceIte] at h; exact h
    rw [G.expectedPayoff_eq_init] at hcirc_con
    change 1 - ε ≤ G.expectedPayoffFrom σ plCircle AppBVertex.s0 at hcirc_con
    rw [hf.2.2.2.2.1] at hcirc_con
    have hsum_le : ∑ k : Fin φ.numVars, (1 / (2 : ℝ) ^ (k.1 + 2)) *
          (G.expectedPayoffFrom σ plCircle (AppBVertex.lit k true) +
           G.expectedPayoffFrom σ plCircle (AppBVertex.lit k false)) ≤
        1 - 1 / (2 : ℝ) ^ φ.numVars := by
      rw [← sum_inv_two_pow_succ]
      refine Finset.sum_le_sum fun k _ => ?_
      have h1 := G.expectedPayoffFrom_le_one σ plCircle (AppBVertex.lit k true)
      have h2 := G.expectedPayoffFrom_le_one σ plCircle (AppBVertex.lit k false)
      have hpow : (1 / (2 : ℝ) ^ (k.1 + 2)) * 2 = 1 / (2 : ℝ) ^ (k.1 + 1) := by
        rw [show k.1 + 2 = (k.1 + 1) + 1 by omega, pow_succ]; ring
      have hpos : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (k.1 + 2) := by positivity
      nlinarith
    have hs1_lb : 1 - (2 : ℝ) ^ (φ.numVars + 1) * ε ≤
        G.expectedPayoffFrom σ plCircle AppBVertex.s1 := by
      have hpow_n : 1 / (2 : ℝ) ^ (φ.numVars + 1) + 1 / (2 : ℝ) ^ (φ.numVars + 1) =
          1 / (2 : ℝ) ^ φ.numVars := by rw [pow_succ]; ring
      have h1 : (1 / (2 : ℝ) ^ (φ.numVars + 1)) *
          (1 - G.expectedPayoffFrom σ plCircle AppBVertex.s1) ≤ ε := by linarith
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (φ.numVars + 1) := by positivity
      have hmul := mul_le_mul_of_nonneg_left h1 h2pos.le
      rw [← mul_assoc, mul_one_div_cancel h2pos.ne', one_mul] at hmul
      linarith
    rw [hf.2.2.2.1 plCircle] at hs1_lb
    have hci_lb : 1 - δC ≤ G.expectedPayoffFrom σ plCircle (AppBVertex.clause i) := by
      have hsum_er : ∑ j ∈ Finset.univ.erase i,
            G.expectedPayoffFrom σ plCircle (AppBVertex.clause j) ≤
          (φ.clauses.length : ℝ) - 1 := by
        calc ∑ j ∈ Finset.univ.erase i, G.expectedPayoffFrom σ plCircle (AppBVertex.clause j)
            ≤ ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) :=
              Finset.sum_le_sum fun j _ => G.expectedPayoffFrom_le_one σ plCircle _
          _ = ((Finset.univ.erase i).card : ℝ) := by simp
          _ = (φ.clauses.length : ℝ) - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
              have hm1 : 1 ≤ φ.clauses.length := by have := hφ.clauses_ge; omega
              rw [Nat.cast_sub hm1, Nat.cast_one]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hs1_lb
      have hscaled := mul_le_mul_of_nonneg_left hs1_lb hm_pos.le
      rw [← mul_assoc, mul_one_div_cancel hm_pos.ne', one_mul] at hscaled
      dsimp only [δC]; nlinarith
    -- At `clause i`, `e_○(C_i) ≤ 1 - P(C_i, t1)`
    have hci_ub : G.expectedPayoffFrom σ plCircle (AppBVertex.clause i) ≤
        1 - P (AppBVertex.clause i) AppBVertex.t1 := by
      rw [hf.2.2.1 i plCircle]
      simp only [show plCircle ≠ plBox by decide, ↓reduceIte, mul_zero, zero_add]
      have hne : (G.edges (AppBVertex.clause i)).Nonempty := ⟨.t1, by simp [G, appBGame]⟩
      have hsum_e : P (AppBVertex.clause i) AppBVertex.t1 +
          ∑ w ∈ appBClauseLits hφ i, P (AppBVertex.clause i) w = 1 := by
        have h1 : ∑ w ∈ G.edges (AppBVertex.clause i), P (AppBVertex.clause i) w = 1 := by
          change ∑ w ∈ G.edges (AppBVertex.clause i),
            G.transitionMatrix σ (AppBVertex.clause i) w = 1
          simp_rw [G.transitionMatrix_player σ hne rfl]
          exact (σ plBox).sum_eq_one _ rfl hne
        have ht1_not : AppBVertex.t1 ∉ appBClauseLits hφ i := by simp [appBClauseLits]
        change ∑ w ∈ insert AppBVertex.t1 (appBClauseLits hφ i), P (AppBVertex.clause i) w = 1 at h1
        rw [Finset.sum_insert ht1_not] at h1; exact h1
      calc ∑ w ∈ appBClauseLits hφ i, P (AppBVertex.clause i) w * G.expectedPayoffFrom σ plCircle w
          ≤ ∑ w ∈ appBClauseLits hφ i, P (AppBVertex.clause i) w * 1 :=
            Finset.sum_le_sum fun w _ =>
              mul_le_mul_of_nonneg_left (G.expectedPayoffFrom_le_one σ plCircle w) (hP.nonneg _ _)
        _ = 1 - P (AppBVertex.clause i) AppBVertex.t1 := by simp only [mul_one]; linarith
    linarith
  -- Step 2: Box deviating deterministically to `t1` at `clause i` gives `e_□(C_i) ≥ 1 - δC`
  have hbox_ci_lb : 1 - δC ≤ G.expectedPayoffFrom σ plBox (AppBVertex.clause i) := by
    let σ_dev : G.Strategy plBox :=
      { dist := fun v w =>
          if v = AppBVertex.clause i then (if w = AppBVertex.t1 then 1 else 0)
          else (σ plBox).dist v w
        nonneg := fun v w => by
          split_ifs
          · norm_num
          · norm_num
          · exact (σ plBox).nonneg v w
        support_subset := fun v w hw => by
          split_ifs with hv hwt
          · subst hv hwt; exfalso; apply hw; simp [G, appBGame]
          · rfl
          · exact (σ plBox).support_subset v w hw
        sum_eq_one := fun v ho hne => by
          by_cases hv : v = AppBVertex.clause i
          · subst hv; simp only [↓reduceIte]
            rw [Finset.sum_eq_single AppBVertex.t1]
            · simp
            · intro w _ hne; simp [hne]
            · intro hm; exfalso; apply hm; simp [G, appBGame]
          · simp only [hv, ↓reduceIte]; exact (σ plBox).sum_eq_one v ho hne }
    let σ' := σ.update plBox σ_dev
    have hf' := appBGame_payoff_formulas hφ σ'
    have hcirc_eq : σ' plCircle = σ plCircle :=
      StochasticGame.StrategyProfile.update_of_ne σ (by decide : plCircle ≠ plBox) σ_dev
    have hlit_eq : ∀ k b, G.expectedPayoffFrom σ' plBox (AppBVertex.lit k b) =
        G.expectedPayoffFrom σ plBox (AppBVertex.lit k b) := fun k b => by
      have hne_t : (G.edges (AppBVertex.topLit k b)).Nonempty := ⟨.tTop, by simp [G, appBGame]⟩
      have hne_l : (G.edges (AppBVertex.lit k b)).Nonempty := ⟨.tBot, by simp [G, appBGame]⟩
      rw [(hf'.2.1 k b).2, (hf.2.1 k b).2,
        G.transitionMatrix_player σ' hne_l rfl, G.transitionMatrix_player σ hne_l rfl,
        G.transitionMatrix_player σ' hne_t rfl, G.transitionMatrix_player σ hne_t rfl,
        hcirc_eq]
      dsimp only [σ']
      rw [StochasticGame.StrategyProfile.update_self]
      simp [σ_dev]
    have hcl_ne : ∀ j, j ≠ i → G.expectedPayoffFrom σ' plBox (AppBVertex.clause j) =
        G.expectedPayoffFrom σ plBox (AppBVertex.clause j) := fun j hji => by
      have hne : (G.edges (AppBVertex.clause j)).Nonempty := ⟨.t1, by simp [G, appBGame]⟩
      have hvne : AppBVertex.clause j ≠ AppBVertex.clause i := fun h => hji (by cases h; rfl)
      rw [hf'.2.2.1 j plBox, hf.2.2.1 j plBox]
      have hPj : ∀ w, G.transitionMatrix σ' (AppBVertex.clause j) w = P (AppBVertex.clause j) w :=
        fun w => by
          change G.transitionMatrix σ' _ _ = G.transitionMatrix σ _ _
          rw [G.transitionMatrix_player σ' hne rfl, G.transitionMatrix_player σ hne rfl]
          dsimp only [σ']
          rw [StochasticGame.StrategyProfile.update_self]
          simp [σ_dev, hvne]
      rw [hPj AppBVertex.t1]
      congr 1
      refine Finset.sum_congr rfl fun w hw => ?_
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hw
      rw [hPj, hlit_eq]
    have hcl_i_one : G.expectedPayoffFrom σ' plBox (AppBVertex.clause i) = 1 := by
      have hne : (G.edges (AppBVertex.clause i)).Nonempty := ⟨.t1, by simp [G, appBGame]⟩
      rw [hf'.2.2.1 i plBox]
      have hPi : ∀ w, G.transitionMatrix σ' (AppBVertex.clause i) w =
          if w = AppBVertex.t1 then 1 else 0 := fun w => by
        rw [G.transitionMatrix_player σ' hne rfl]
        dsimp only [σ']
        rw [StochasticGame.StrategyProfile.update_self]
        simp [σ_dev]
      rw [hPi AppBVertex.t1]
      simp only [↓reduceIte, one_mul]
      have hzero : ∑ w ∈ appBClauseLits hφ i,
          G.transitionMatrix σ' (AppBVertex.clause i) w * G.expectedPayoffFrom σ' plBox w = 0 :=
        Finset.sum_eq_zero fun w hw => by
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hw
          rw [hPi]; simp
      rw [hzero, add_zero]
    have hdev := hCNE.1 plBox σ_dev
    change G.expectedPayoff σ' plBox - ε ≤ G.expectedPayoff σ plBox at hdev
    rw [G.expectedPayoff_eq_init, G.expectedPayoff_eq_init] at hdev
    change G.expectedPayoffFrom σ' plBox AppBVertex.s0 - ε ≤
      G.expectedPayoffFrom σ plBox AppBVertex.s0 at hdev
    rw [hf'.2.2.2.2.2, hf.2.2.2.2.2] at hdev
    have hsum_eq : (∑ k : Fin φ.numVars, (1 / (2 : ℝ) ^ (k.1 + 2)) *
          (G.expectedPayoffFrom σ' plBox (AppBVertex.lit k true) +
           G.expectedPayoffFrom σ' plBox (AppBVertex.lit k false))) =
        ∑ k : Fin φ.numVars, (1 / (2 : ℝ) ^ (k.1 + 2)) *
          (G.expectedPayoffFrom σ plBox (AppBVertex.lit k true) +
           G.expectedPayoffFrom σ plBox (AppBVertex.lit k false)) :=
      Finset.sum_congr rfl fun k _ => by rw [hlit_eq, hlit_eq]
    rw [hsum_eq, hf'.2.2.2.1 plBox, hf.2.2.2.1 plBox,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hcl_i_one] at hdev
    have her_eq : ∑ j ∈ Finset.univ.erase i, G.expectedPayoffFrom σ' plBox (AppBVertex.clause j) =
        ∑ j ∈ Finset.univ.erase i, G.expectedPayoffFrom σ plBox (AppBVertex.clause j) :=
      Finset.sum_congr rfl fun j hj => hcl_ne j (Finset.mem_erase.mp hj).1
    rw [her_eq] at hdev
    have h1 : (1 / (2 : ℝ) ^ (φ.numVars + 1)) * ((1 / (φ.clauses.length : ℝ)) *
        (1 - G.expectedPayoffFrom σ plBox (AppBVertex.clause i))) ≤ ε := by linarith
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (φ.numVars + 1) * (φ.clauses.length : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left h1 h2pos.le
    have hcancel : (2 : ℝ) ^ (φ.numVars + 1) * (φ.clauses.length : ℝ) *
        ((1 / (2 : ℝ) ^ (φ.numVars + 1)) * ((1 / (φ.clauses.length : ℝ)) *
          (1 - G.expectedPayoffFrom σ plBox (AppBVertex.clause i)))) =
        1 - G.expectedPayoffFrom σ plBox (AppBVertex.clause i) := by
      field_simp
    rw [hcancel] at hmul
    dsimp only [δC]; linarith
  -- Step 3: Pick a literal `L ∈ appBClauseLits hφ i` with `P (clause i) L ≥ 1 / 4`
  refine ⟨hbox_ci_lb, ?_⟩
  have hsum_lits : 1 - P (AppBVertex.clause i) AppBVertex.t1 =
      ∑ w ∈ appBClauseLits hφ i, P (AppBVertex.clause i) w := by
    have hne : (G.edges (AppBVertex.clause i)).Nonempty := ⟨.t1, by simp [G, appBGame]⟩
    have h1 : ∑ w ∈ G.edges (AppBVertex.clause i), P (AppBVertex.clause i) w = 1 := by
      change ∑ w ∈ G.edges (AppBVertex.clause i),
        G.transitionMatrix σ (AppBVertex.clause i) w = 1
      simp_rw [G.transitionMatrix_player σ hne rfl]
      exact (σ plBox).sum_eq_one _ rfl hne
    have ht1_not : AppBVertex.t1 ∉ appBClauseLits hφ i := by simp [appBClauseLits]
    change ∑ w ∈ insert AppBVertex.t1 (appBClauseLits hφ i), P (AppBVertex.clause i) w = 1 at h1
    rw [Finset.sum_insert ht1_not] at h1; linarith
  have hcard_le3 : (appBClauseLits hφ i).card ≤ 3 :=
    (Finset.card_image_le).trans (by simp)
  obtain ⟨w₀, hw₀, hPw₀⟩ : ∃ w ∈ appBClauseLits hφ i, (1 : ℝ) / 4 ≤ P (AppBVertex.clause i) w := by
    by_contra hall; push Not at hall
    have hlt : ∑ w ∈ appBClauseLits hφ i, P (AppBVertex.clause i) w ≤
        ((appBClauseLits hφ i).card : ℝ) * (1 / 4) := by
      calc ∑ w ∈ appBClauseLits hφ i, P (AppBVertex.clause i) w
          ≤ ∑ _w ∈ appBClauseLits hφ i, ((1 : ℝ) / 4) :=
            Finset.sum_le_sum fun w hw => le_of_lt (hall w hw)
        _ = ((appBClauseLits hφ i).card : ℝ) * (1 / 4) := by simp
    have hcard_r : ((appBClauseLits hφ i).card : ℝ) ≤ 3 := by exact_mod_cast hcard_le3
    linarith
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hw₀
  refine ⟨r, ?_⟩
  let l := hφ.clauseLit i r
  -- `e_□(lit l.1 l.2) ≥ 1 - 4 * δC`, which rules out `≤ δ_l` so Claim 1 gives `≥ 1 - 3 * δ_l`
  have hel_lb : 1 - 4 * δC ≤ G.expectedPayoffFrom σ plBox (AppBVertex.lit l.1 l.2) := by
    have hci_ub : G.expectedPayoffFrom σ plBox (AppBVertex.clause i) ≤
        1 - P (AppBVertex.clause i) (AppBVertex.lit l.1 l.2) *
          (1 - G.expectedPayoffFrom σ plBox (AppBVertex.lit l.1 l.2)) := by
      rw [hf.2.2.1 i plBox]
      simp only [↓reduceIte, mul_one, ← Finset.add_sum_erase _ _ hw₀]
      have her_ub : ∑ w ∈ (appBClauseLits hφ i).erase (AppBVertex.lit l.1 l.2),
            P (AppBVertex.clause i) w * G.expectedPayoffFrom σ plBox w ≤
          ∑ w ∈ (appBClauseLits hφ i).erase (AppBVertex.lit l.1 l.2),
            P (AppBVertex.clause i) w :=
        Finset.sum_le_sum fun w _ => by
          have := G.expectedPayoffFrom_le_one σ plBox w; have := hP.nonneg (AppBVertex.clause i) w
          nlinarith
      rw [← Finset.add_sum_erase _ _ hw₀] at hsum_lits
      nlinarith
    have hle1 := G.expectedPayoffFrom_le_one σ plBox (AppBVertex.lit l.1 l.2)
    nlinarith
  have hδl_le : (2 : ℝ) ^ (l.1.1 + 2) * ε ≤ δC := by
    have hpow : (2 : ℝ) ^ (l.1.1 + 2) ≤ (2 : ℝ) ^ (φ.numVars + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hm1 : (1 : ℝ) ≤ (φ.clauses.length : ℝ) := by
      have := hφ.clauses_ge; exact_mod_cast (by omega : 1 ≤ φ.clauses.length)
    have h1 : (2 : ℝ) ^ (l.1.1 + 2) * ε ≤ (2 : ℝ) ^ (φ.numVars + 1) * ε :=
      mul_le_mul_of_nonneg_right hpow hε_pos.le
    have h2 : (2 : ℝ) ^ (φ.numVars + 1) * ε ≤ δC := by
      dsimp only [δC]
      have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (φ.numVars + 1) * ε := by positivity
      nlinarith
    linarith
  have hδl_lt : (2 : ℝ) ^ (l.1.1 + 2) * ε < 1 / 4 := by
    dsimp only [δC] at hδl_le; linarith
  rcases appB_claim_literal_dichotomy hφ hCNE l.1 l.2 hδl_lt with hlow | hhigh
  · exfalso
    dsimp only [δC] at hel_lb hδl_le
    linarith
  · exact hhigh

/-- **Claim 3 and Proposition `prop:NEimpliesFormula` (`main.tex:1243-1325`)**: If `appBGame φ hφ`
admits an `ε`-constrained stationary NE with target payoffs `(1, 1 / 2)` for `0 < ε` satisfying
`(6n + m + 1) · ε < 1 / 2^{n+1}` and `2^{n+1} · m · ε < 1 / 8`, then opposite literals receive
distinct colors and `φ` is satisfiable. -/
theorem appB_prop_NEimpliesFormula {φ : Norm3CNF} (hφ : φ.Valid) {ε : ℝ}
    {σ : (appBGame φ hφ).StrategyProfile}
    (hCNE : (appBGame φ hφ).IsEpsConstrainedNashEquilibrium ε appBTarget appBTarget σ)
    (hε_pos : 0 < ε)
    (hε_cl : (2 : ℝ) ^ (φ.numVars + 1) * (φ.clauses.length : ℝ) * ε < 1 / 8)
    (hε_col : (6 * (φ.numVars : ℝ) + (φ.clauses.length : ℝ) + 1) * ε <
      1 / (2 : ℝ) ^ (φ.numVars + 1)) :
    φ.Satisfiable := by
  classical
  let G := appBGame φ hφ
  have hf := appBGame_payoff_formulas hφ σ
  let n := φ.numVars
  let m := φ.clauses.length
  -- Color indicator `col k b ∈ {0, 1}`: `1` iff `lit k b` is in the high band `≥ 1 - 3 δ_k`
  let isHigh : Fin n → Bool → Prop := fun k b =>
    1 - 3 * ((2 : ℝ) ^ (k.1 + 2) * ε) ≤ G.expectedPayoffFrom σ plBox (AppBVertex.lit k b)
  let col : Fin n → Bool → ℕ := fun k b => if isHigh k b then 1 else 0
  have hlit_err : ∀ k b,
      |G.expectedPayoffFrom σ plBox (AppBVertex.lit k b) - (col k b : ℝ)| ≤
        3 * ((2 : ℝ) ^ (k.1 + 2) * ε) := by
    intro k b
    have hδl_lt : (2 : ℝ) ^ (k.1 + 2) * ε < 1 / 4 := by
      have hpow : (2 : ℝ) ^ (k.1 + 2) ≤ (2 : ℝ) ^ (n + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
        have := hφ.clauses_ge; exact_mod_cast (by omega : 1 ≤ m)
      have h1 : (2 : ℝ) ^ (k.1 + 2) * ε ≤ (2 : ℝ) ^ (n + 1) * ε :=
        mul_le_mul_of_nonneg_right hpow hε_pos.le
      have h2 : (2 : ℝ) ^ (n + 1) * ε ≤ (2 : ℝ) ^ (n + 1) * (m : ℝ) * ε := by
        have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1) * ε := by positivity
        nlinarith
      linarith
    have h0 := G.expectedPayoffFrom_nonneg σ plBox (AppBVertex.lit k b)
    have h1 := G.expectedPayoffFrom_le_one σ plBox (AppBVertex.lit k b)
    by_cases hh : isHigh k b
    · simp only [col, hh, ↓reduceIte, Nat.cast_one]
      rw [abs_le]; constructor <;> linarith [hh]
    · simp only [col, hh, ↓reduceIte, Nat.cast_zero, sub_zero]
      rcases appB_claim_literal_dichotomy hφ hCNE k b hδl_lt with hlow | hhigh
      · have hpos : (0 : ℝ) < (2 : ℝ) ^ (k.1 + 2) * ε := by positivity
        change G.expectedPayoffFrom σ plBox (AppBVertex.lit k b) ≤ (2 : ℝ) ^ (k.1 + 2) * ε at hlow
        rw [abs_le]; constructor <;> linarith
      · exact absurd hhigh hh
  -- From Claim 2: `e_□(s₁) ≥ 1 - 2^{n+1} * m * ε`
  have hs1_lb : 1 - (2 : ℝ) ^ (n + 1) * (m : ℝ) * ε ≤
      G.expectedPayoffFrom σ plBox AppBVertex.s1 := by
    rw [hf.2.2.2.1 plBox]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by have := hφ.clauses_ge; positivity
    have hsum : ∑ i : Fin m, (1 - (2 : ℝ) ^ (n + 1) * (m : ℝ) * ε) ≤
        ∑ i : Fin m, G.expectedPayoffFrom σ plBox (AppBVertex.clause i) :=
      Finset.sum_le_sum fun i _ => (appB_claim_clause_has_high_literal hφ hCNE hε_pos hε_cl i).1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity)
    rw [← mul_assoc, one_div_mul_cancel hm_pos.ne', one_mul] at hmul
    exact hmul
  have hs1_err : |G.expectedPayoffFrom σ plBox AppBVertex.s1 - 1| ≤
      (2 : ℝ) ^ (n + 1) * (m : ℝ) * ε := by
    rw [abs_le]; constructor <;> linarith [G.expectedPayoffFrom_le_one σ plBox AppBVertex.s1]
  -- Discrete sum `S := ∑ k, 2^{n - 1 - k} * (col k true + col k false)`
  let S : ℕ := ∑ k : Fin n, 2 ^ (n - 1 - k.1) * (col k true + col k false)
  have hS_real : (∑ k : Fin n, (1 / (2 : ℝ) ^ (k.1 + 2)) *
        ((col k true : ℝ) + (col k false : ℝ))) + 1 / (2 : ℝ) ^ (n + 1) =
      ((S : ℝ) + 1) / (2 : ℝ) ^ (n + 1) := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
    rw [eq_div_iff h2pos.ne', add_mul, one_div_mul_cancel h2pos.ne', Finset.sum_mul]
    congr 1
    simp only [S, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hexp : n + 1 = (n - 1 - k.1) + (k.1 + 2) := by omega
    have hpow : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ (n - 1 - k.1) * (2 : ℝ) ^ (k.1 + 2) := by
      rw [hexp, pow_add]
    have hkpos : (2 : ℝ) ^ (k.1 + 2) ≠ 0 := by positivity
    rw [hpow]; field_simp
  -- Error bound `|e_□(s₀) - (S + 1) / 2^{n+1}| ≤ (6n + m) * ε`
  have htot_err : |G.expectedPayoffFrom σ plBox AppBVertex.s0 -
      ((S : ℝ) + 1) / (2 : ℝ) ^ (n + 1)| ≤ (6 * (n : ℝ) + (m : ℝ)) * ε := by
    rw [hf.2.2.2.2.2, ← hS_real]
    have hdiff :
        ((∑ k : Fin n, (1 / (2 : ℝ) ^ (k.1 + 2)) *
            (G.expectedPayoffFrom σ plBox (AppBVertex.lit k true) +
             G.expectedPayoffFrom σ plBox (AppBVertex.lit k false))) +
          1 / (2 : ℝ) ^ (n + 1) * G.expectedPayoffFrom σ plBox AppBVertex.s1) -
        ((∑ k : Fin n, (1 / (2 : ℝ) ^ (k.1 + 2)) * ((col k true : ℝ) + (col k false : ℝ))) +
          1 / (2 : ℝ) ^ (n + 1)) =
        (∑ k : Fin n, (1 / (2 : ℝ) ^ (k.1 + 2)) *
          ((G.expectedPayoffFrom σ plBox (AppBVertex.lit k true) - (col k true : ℝ)) +
           (G.expectedPayoffFrom σ plBox (AppBVertex.lit k false) - (col k false : ℝ)))) +
        1 / (2 : ℝ) ^ (n + 1) * (G.expectedPayoffFrom σ plBox AppBVertex.s1 - 1) := by
      have hsub : (∑ k : Fin n, (1 / (2 : ℝ) ^ (k.1 + 2)) *
            (G.expectedPayoffFrom σ plBox (AppBVertex.lit k true) +
             G.expectedPayoffFrom σ plBox (AppBVertex.lit k false))) -
          (∑ k : Fin n, (1 / (2 : ℝ) ^ (k.1 + 2)) * ((col k true : ℝ) + (col k false : ℝ))) =
          ∑ k : Fin n, (1 / (2 : ℝ) ^ (k.1 + 2)) *
            ((G.expectedPayoffFrom σ plBox (AppBVertex.lit k true) - (col k true : ℝ)) +
             (G.expectedPayoffFrom σ plBox (AppBVertex.lit k false) - (col k false : ℝ))) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      linarith
    rw [hdiff]
    have hsum_abs : |∑ k : Fin n, (1 / (2 : ℝ) ^ (k.1 + 2)) *
          ((G.expectedPayoffFrom σ plBox (AppBVertex.lit k true) - (col k true : ℝ)) +
           (G.expectedPayoffFrom σ plBox (AppBVertex.lit k false) - (col k false : ℝ)))| ≤
        6 * (n : ℝ) * ε := by
      calc |∑ k : Fin n, (1 / (2 : ℝ) ^ (k.1 + 2)) *
              ((G.expectedPayoffFrom σ plBox (AppBVertex.lit k true) - (col k true : ℝ)) +
               (G.expectedPayoffFrom σ plBox (AppBVertex.lit k false) - (col k false : ℝ)))|
          ≤ ∑ k : Fin n, |(1 / (2 : ℝ) ^ (k.1 + 2)) *
              ((G.expectedPayoffFrom σ plBox (AppBVertex.lit k true) - (col k true : ℝ)) +
               (G.expectedPayoffFrom σ plBox (AppBVertex.lit k false) - (col k false : ℝ)))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin n, (6 * ε) := Finset.sum_le_sum fun k _ => by
            rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (k.1 + 2) by positivity)]
            have h1 := hlit_err k true
            have h2 := hlit_err k false
            have htri := abs_add_le
              (G.expectedPayoffFrom σ plBox (AppBVertex.lit k true) - (col k true : ℝ))
              (G.expectedPayoffFrom σ plBox (AppBVertex.lit k false) - (col k false : ℝ))
            have hkpos : (0 : ℝ) < (2 : ℝ) ^ (k.1 + 2) := by positivity
            have hbound :
                |(G.expectedPayoffFrom σ plBox (AppBVertex.lit k true) - (col k true : ℝ)) +
                 (G.expectedPayoffFrom σ plBox (AppBVertex.lit k false) - (col k false : ℝ))| ≤
                6 * ((2 : ℝ) ^ (k.1 + 2) * ε) := by linarith
            calc (1 / (2 : ℝ) ^ (k.1 + 2)) * _
                ≤ (1 / (2 : ℝ) ^ (k.1 + 2)) * (6 * ((2 : ℝ) ^ (k.1 + 2) * ε)) :=
                  mul_le_mul_of_nonneg_left hbound (by positivity)
              _ = 6 * ε := by field_simp
        _ = 6 * (n : ℝ) * ε := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hs1_abs : |1 / (2 : ℝ) ^ (n + 1) * (G.expectedPayoffFrom σ plBox AppBVertex.s1 - 1)| ≤
        (m : ℝ) * ε := by
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (n + 1) by positivity)]
      calc (1 / (2 : ℝ) ^ (n + 1)) * |G.expectedPayoffFrom σ plBox AppBVertex.s1 - 1|
          ≤ (1 / (2 : ℝ) ^ (n + 1)) * ((2 : ℝ) ^ (n + 1) * (m : ℝ) * ε) :=
            mul_le_mul_of_nonneg_left hs1_err (by positivity)
        _ = (m : ℝ) * ε := by field_simp
    have htri := abs_add_le
      (∑ k : Fin n, (1 / (2 : ℝ) ^ (k.1 + 2)) *
        ((G.expectedPayoffFrom σ plBox (AppBVertex.lit k true) - (col k true : ℝ)) +
         (G.expectedPayoffFrom σ plBox (AppBVertex.lit k false) - (col k false : ℝ))))
      (1 / (2 : ℝ) ^ (n + 1) * (G.expectedPayoffFrom σ plBox AppBVertex.s1 - 1))
    linarith
  -- Combine with Box's constraint `|e_□(s₀) - 1/2| ≤ ε` to get `S + 1 = 2^n`
  have hbox_con : |G.expectedPayoffFrom σ plBox AppBVertex.s0 - 1 / 2| ≤ ε := by
    have h := hCNE.2 plBox
    simp only [appBTarget, show plBox ≠ plCircle by decide, ↓reduceIte] at h
    rw [G.expectedPayoff_eq_init] at h
    change 1 / 2 - ε ≤ G.expectedPayoffFrom σ plBox AppBVertex.s0 ∧
      G.expectedPayoffFrom σ plBox AppBVertex.s0 ≤ 1 / 2 + ε at h
    rw [abs_le]; constructor <;> linarith [h.1, h.2]
  have hS_eq : S = 2 ^ n - 1 := by
    have hdiff_lt : |((S : ℝ) + 1) / (2 : ℝ) ^ (n + 1) - 1 / 2| < 1 / (2 : ℝ) ^ (n + 1) := by
      have htri : |((S : ℝ) + 1) / (2 : ℝ) ^ (n + 1) - 1 / 2| ≤
          |G.expectedPayoffFrom σ plBox AppBVertex.s0 - ((S : ℝ) + 1) / (2 : ℝ) ^ (n + 1)| +
          |G.expectedPayoffFrom σ plBox AppBVertex.s0 - 1 / 2| := by
        rw [abs_sub_comm (G.expectedPayoffFrom σ plBox AppBVertex.s0)
          (((S : ℝ) + 1) / (2 : ℝ) ^ (n + 1))]
        exact abs_sub_le (((S : ℝ) + 1) / (2 : ℝ) ^ (n + 1))
          (G.expectedPayoffFrom σ plBox AppBVertex.s0) (1 / 2)
      linarith
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
    have hscaled : |(S : ℝ) + 1 - (2 : ℝ) ^ n| < 1 := by
      have hid : (2 : ℝ) ^ (n + 1) * (((S : ℝ) + 1) / (2 : ℝ) ^ (n + 1) - 1 / 2) =
          (S : ℝ) + 1 - (2 : ℝ) ^ n := by
        rw [pow_succ]; field_simp
      have h1 := mul_lt_mul_of_pos_left hdiff_lt h2pos
      rw [mul_one_div_cancel h2pos.ne'] at h1
      rw [← hid, abs_mul, abs_of_pos h2pos]
      exact h1
    have hcast : ((S + 1 : ℕ) : ℤ) = ((2 ^ n : ℕ) : ℤ) := by
      have hlt_z : |(((S + 1 : ℕ) : ℤ) - ((2 ^ n : ℕ) : ℤ) : ℝ)| < 1 := by
        simpa [Nat.cast_add, Nat.cast_pow] using hscaled
      have hlt_int : |((S + 1 : ℕ) : ℤ) - ((2 ^ n : ℕ) : ℤ)| < 1 := by exact_mod_cast hlt_z
      rw [abs_lt] at hlt_int
      omega
    have hnat : S + 1 = 2 ^ n := by omega
    omega
  -- By `binary_sum_unique_one`, `col k true + col k false = 1` for every `k : Fin n`
  have hcol_sum : ∀ k : Fin n, col k true + col k false = 1 :=
    binary_sum_unique_one n (fun k => col k true + col k false)
      (fun k => by dsimp only [col]; split_ifs <;> omega) hS_eq
  -- Define valuation `ν(x) = true` iff `x < n` and `isHigh ⟨x, _⟩ true`
  let ν : ℕ → Bool := fun x =>
    if hx : x < n then decide (isHigh ⟨x, hx⟩ true) else false
  refine ⟨ν, fun c hc => ?_⟩
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hc
  have hcl_eq : φ.clauses.getD idx tautClause3 = φ.clauses[idx] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; rfl
  obtain ⟨r, hr_high⟩ := (appB_claim_clause_has_high_literal hφ hCNE hε_pos hε_cl ⟨idx, hidx⟩).2
  let l := hφ.clauseLit ⟨idx, hidx⟩ r
  have hν_sat : ν l.1.1 = l.2 := by
    dsimp only [ν]
    have hlt : l.1.1 < n := l.1.2
    simp only [hlt, ↓reduceDIte]
    have hcs := hcol_sum l.1
    cases hpol : l.2
    · -- `l.2 = false`, so `isHigh l.1 false`, hence `¬ isHigh l.1 true`
      have hhf : isHigh l.1 false := by
        change 1 - 3 * ((2 : ℝ) ^ (l.1.1 + 2) * ε) ≤
          G.expectedPayoffFrom σ plBox (AppBVertex.lit l.1 l.2) at hr_high
        rwa [hpol] at hr_high
      have hnot_true : ¬ isHigh l.1 true := by
        intro ht
        dsimp only [col] at hcs
        simp only [ht, hhf, ↓reduceIte] at hcs
        omega
      exact decide_eq_false hnot_true
    · have hht : isHigh l.1 true := by
        change 1 - 3 * ((2 : ℝ) ^ (l.1.1 + 2) * ε) ≤
          G.expectedPayoffFrom σ plBox (AppBVertex.lit l.1 l.2) at hr_high
        rwa [hpol] at hr_high
      exact decide_eq_true hht
  have hlit_val : l.1.1 = (φ.clauses[idx].litAt r.1).1 ∧ l.2 = (φ.clauses[idx].litAt r.1).2 := by
    dsimp only [l, Norm3CNF.Valid.clauseLit]; rw [hcl_eq]; exact ⟨rfl, rfl⟩
  rw [hlit_val.1, hlit_val.2] at hν_sat
  fin_cases r
  · rw [Clause3.litAt_zero] at hν_sat; exact Or.inl hν_sat
  · rw [Clause3.litAt_one] at hν_sat; exact Or.inr (Or.inl hν_sat)
  · rw [Clause3.litAt_two] at hν_sat; exact Or.inr (Or.inr hν_sat)

end Papers.arxiv_2508_15356
