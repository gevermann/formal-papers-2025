module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Gregory Gutin, Xiangzhou Liu,
   Anders Yeo, Yacong Zhou, "Feedback vertex sets of digraphs with bounded maximum degree",
   arXiv:2512.01676 (v1), https://arxiv.org/abs/2512.01676. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.FeedbackVertexSet
public import PaperLib.Combinatorics.Digraph.Tournament
public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Section 4: Erdős–Moser Tournament Lower Bounds and Asymptotic Optimality

This module formalizes the Section 4 optimality discussion of `arXiv:2512.01676v1`
(`main-2.tex:1860-1879`) under standard Lean axioms, establishing:

- `fvs_lower_bound_of_acyclic_ncard_le`: bounding the feedback vertex number from below via an upper
  bound on the maximum order of an acyclic induced subdigraph.
- `exists_tournament_acyclic_ncard_le` and
  `exists_tournament_acyclic_ncard_le_two_mul_natLog_of_sq_lt`: the probabilistic union-bound
  construction (Erdős–Moser) of an `n`-vertex tournament whose acyclic subtournaments have order at
  most `⌊2 log₂ n⌋ + 1` (and at most `2 ⌊log₂ n⌋ + 1` whenever `n² < 2^(2 ⌊log₂ n⌋ + 1)`, in
  particular for `n = 2^m`).
- `erdos_moser_tournament_fvs` and `erdos_moser_pow_two_fvs`: resulting lower bounds on the
  feedback vertex ratio and on `Digraph.orientedMaxDegreeFvsSup`.
- `not_eventually_erdos_moser_ineq` and `not_eventually_erdos_moser_ineq_floor_logb`: formal
  disproof of the literal comparison inequality at `main-2.tex:1877` along `k = 2^m` (`m ≥ 3`),
  together with the sharp repairs `erdos_moser_asymptotic_ineq_infinitely_often` (along
  `k = 2^(m + 1) - 2`) and `erdos_moser_asymptotic_ineq_eventually` (for every `c > 2`).
- `asymptotic_conjecture_theta_le_two`: any constant `θ` witnessing
  `Digraph.AsymptoticOrientedMaxDegreeFvsConjecture` satisfies `θ ≤ 2`.
-/

public section

open Finset Function

namespace Papers.arxiv_2512_01676

/-! ### 1. Feedback Vertex Number Lower Bound from Acyclic Subdigraph Order -/

/-- If every acyclic induced subdigraph of a digraph `D` on `Fin n` (`n > 0`) has at most `b`
vertices, then `D.feedbackVertexNumber ≥ n - b` and
`D.feedbackVertexNumber / n ≥ 1 - b / n`. -/
theorem fvs_lower_bound_of_acyclic_ncard_le {n b : ℕ} (hn : 0 < n) (D : Digraph (Fin n))
    (h : ∀ S : Set (Fin n), (D.induce S).IsAcyclic → S.ncard ≤ b) :
    n - b ≤ D.feedbackVertexNumber ∧
      (1 : ℝ) - (b : ℝ) / (n : ℝ) ≤ (D.feedbackVertexNumber : ℝ) / (n : ℝ) := by
  obtain ⟨F, hF, hFcard⟩ := D.exists_isFeedbackVertexSet_ncard_eq
  have hFc : Fᶜ.ncard ≤ b := h Fᶜ (Digraph.isFeedbackVertexSet_iff.mp hF)
  have hsum : F.ncard + Fᶜ.ncard = n := by
    rw [← Set.ncard_union_eq disjoint_compl_right (Set.toFinite _) (Set.toFinite _),
      Set.union_compl_self, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hle_sum : n ≤ D.feedbackVertexNumber + b := by omega
  refine ⟨by omega, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hreal : (n : ℝ) - (b : ℝ) ≤ (D.feedbackVertexNumber : ℝ) := by
    have hcast : (n : ℝ) ≤ (D.feedbackVertexNumber : ℝ) + (b : ℝ) := by exact_mod_cast hle_sum
    linarith
  have hdiv : ((n : ℝ) - (b : ℝ)) / (n : ℝ) ≤ (D.feedbackVertexNumber : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right hreal hn_pos.le
  rwa [sub_div, div_self hn_pos.ne'] at hdiv

/-! ### 2. Probabilistic Union Bound for Tournaments (Erdős–Moser) -/

/-- Strictly ordered vertex pairs on `Fin n`, indexing the edges of the complete graph `K_n`. -/
private abbrev OrderedPair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- Orientations of the edges of `K_n`, parameterized as Boolean functions on `OrderedPair n`. -/
private abbrev Orient (n : ℕ) := OrderedPair n → Bool

/-- The tournament on `Fin n` determined by an edge orientation `ω : Orient n`. -/
private def tournamentOfOrient {n : ℕ} (ω : Orient n) : Digraph (Fin n) where
  Adj u v :=
    (∃ h : u < v, ω ⟨(u, v), h⟩ = true) ∨ (∃ h : v < u, ω ⟨(v, u), h⟩ = false)

/-- Every orientation `ω : Orient n` defines a tournament on `Fin n`. -/
private lemma isTournament_tournamentOfOrient {n : ℕ} (ω : Orient n) :
    (tournamentOfOrient ω).IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨fun v hv ↦ ?_, fun u v hne ↦ ?_⟩
  · rcases hv with ⟨h, _⟩ | ⟨h, _⟩ <;> exact lt_irrefl v h
  · rcases lt_or_gt_of_ne hne with h | h
    · cases hω : ω ⟨(u, v), h⟩
      · simp [tournamentOfOrient, h, lt_asymm h, hω]
      · simp [tournamentOfOrient, h, lt_asymm h, hω]
    · cases hω : ω ⟨(v, u), h⟩
      · simp [tournamentOfOrient, h, lt_asymm h, hω]
      · simp [tournamentOfOrient, h, lt_asymm h, hω]

/-- The number of strictly ordered pairs on `Fin k` is `k.choose 2`. -/
private lemma card_orderedPair (k : ℕ) : Fintype.card (OrderedPair k) = k.choose 2 := by
  induction k with
  | zero =>
    have : IsEmpty (OrderedPair 0) := ⟨fun p ↦ Fin.elim0 p.1.1⟩
    simp
  | succ k ih =>
    let e : OrderedPair (k + 1) ≃ OrderedPair k ⊕ Fin k :=
      { toFun := fun p ↦
          if h : p.1.2.val < k then
            Sum.inl ⟨(⟨p.1.1.val, lt_trans p.2 h⟩, ⟨p.1.2.val, h⟩), p.2⟩
          else
            Sum.inr ⟨p.1.1.val, by
              have hlt12 : p.1.1.val < p.1.2.val := p.2
              have hlt2 : p.1.2.val < k + 1 := p.1.2.isLt
              omega⟩
        invFun := fun s ↦
          match s with
          | Sum.inl q => ⟨(q.1.1.castSucc, q.1.2.castSucc), q.2⟩
          | Sum.inr i => ⟨(i.castSucc, Fin.last k), i.isLt⟩
        left_inv := fun p ↦ by
          dsimp only
          split_ifs with h
          · ext <;> rfl
          · refine Subtype.ext (Prod.ext rfl (Fin.ext ?_))
            have hlt : p.1.2.val < k + 1 := p.1.2.isLt
            change (Fin.last k).val = p.1.2.val
            rw [Fin.val_last]
            omega
        right_inv := fun s ↦ by
          cases s with
          | inl q =>
            dsimp only
            split_ifs with h
            · refine congrArg Sum.inl (Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl)))
            · exact (h q.1.2.isLt).elim
          | inr i =>
            dsimp only
            split_ifs with h
            · have hlt : (Fin.last k).val < k := h
              rw [Fin.val_last] at hlt
              exact (Nat.lt_irrefl k hlt).elim
            · rfl }
    rw [Fintype.card_congr e, Fintype.card_sum, ih, Fintype.card_fin, Nat.choose_succ_succ,
      Nat.choose_one_right, add_comm]

/-- Image of a pair in `OrderedPair k` as an ordered pair in `OrderedPair n` under `σ`. -/
private def pairImage {n k : ℕ} (σ : Fin k ↪ Fin n) (p : OrderedPair k) : OrderedPair n :=
  if h : σ p.1.1 < σ p.1.2 then
    ⟨(σ p.1.1, σ p.1.2), h⟩
  else
    ⟨(σ p.1.2, σ p.1.1),
      (lt_or_gt_of_ne (σ.injective.ne (ne_of_lt p.2))).resolve_left h⟩

/-- Required orientation bit on `pairImage σ p` for `σ` to be increasing in `tournamentOfOrient`.
-/
private def reqBit {n k : ℕ} (σ : Fin k ↪ Fin n) (p : OrderedPair k) : Bool :=
  decide (σ p.1.1 < σ p.1.2)

/-- `pairImage σ` is injective for every embedding `σ : Fin k ↪ Fin n`. -/
private lemma pairImage_injective {n k : ℕ} (σ : Fin k ↪ Fin n) :
    Function.Injective (pairImage σ) := by
  intro p q hpq
  dsimp only [pairImage] at hpq
  split_ifs at hpq with hp hq hq
  · have h1 : σ p.1.1 = σ q.1.1 := congrArg (fun x : OrderedPair n ↦ x.1.1) hpq
    have h2 : σ p.1.2 = σ q.1.2 := congrArg (fun x : OrderedPair n ↦ x.1.2) hpq
    exact Subtype.ext (Prod.ext (σ.injective h1) (σ.injective h2))
  · have h1 : σ p.1.1 = σ q.1.2 := congrArg (fun x : OrderedPair n ↦ x.1.1) hpq
    have h2 : σ p.1.2 = σ q.1.1 := congrArg (fun x : OrderedPair n ↦ x.1.2) hpq
    have hp12 : p.1.1 < p.1.2 := p.2
    have hq12 : q.1.1 < q.1.2 := q.2
    rw [σ.injective h1, σ.injective h2] at hp12
    exact (lt_asymm hp12 hq12).elim
  · have h1 : σ p.1.2 = σ q.1.1 := congrArg (fun x : OrderedPair n ↦ x.1.1) hpq
    have h2 : σ p.1.1 = σ q.1.2 := congrArg (fun x : OrderedPair n ↦ x.1.2) hpq
    have hp12 : p.1.1 < p.1.2 := p.2
    have hq12 : q.1.1 < q.1.2 := q.2
    rw [← σ.injective h1, ← σ.injective h2] at hq12
    exact (lt_asymm hp12 hq12).elim
  · have h1 : σ p.1.2 = σ q.1.2 := congrArg (fun x : OrderedPair n ↦ x.1.1) hpq
    have h2 : σ p.1.1 = σ q.1.1 := congrArg (fun x : OrderedPair n ↦ x.1.2) hpq
    exact Subtype.ext (Prod.ext (σ.injective h2) (σ.injective h1))

/-- An orientation `ω` directs `σ` transitively iff it matches `reqBit σ` on every
`pairImage σ p`. -/
private lemma adj_iff_reqBit {n k : ℕ} (ω : Orient n) (σ : Fin k ↪ Fin n) :
    (∀ i j : Fin k, i < j → (tournamentOfOrient ω).Adj (σ i) (σ j)) ↔
      ∀ p : OrderedPair k, ω (pairImage σ p) = reqBit σ p := by
  constructor
  · intro h p
    have hadj := h p.1.1 p.1.2 p.2
    dsimp only [pairImage, reqBit]
    split_ifs with hlt
    · rw [decide_eq_true hlt]
      rcases hadj with ⟨_, hω⟩ | ⟨hgt, _⟩
      · exact hω
      · exact (lt_asymm hlt hgt).elim
    · rw [decide_eq_false hlt]
      rcases hadj with ⟨hgt, _⟩ | ⟨_, hω⟩
      · exact (hlt hgt).elim
      · exact hω
  · intro h i j hij
    have hp := h ⟨(i, j), hij⟩
    dsimp only [pairImage, reqBit] at hp
    split_ifs at hp with hlt
    · rw [decide_eq_true hlt] at hp
      exact Or.inl ⟨hlt, hp⟩
    · rw [decide_eq_false hlt] at hp
      have hgt : σ j < σ i := (lt_or_gt_of_ne (σ.injective.ne (ne_of_lt hij))).resolve_left hlt
      exact Or.inr ⟨hgt, hp⟩

/-- The finset of orientations in which `σ` is a transitive ordering. -/
private noncomputable def realizedFinset {n k : ℕ} (σ : Fin k ↪ Fin n) : Finset (Orient n) := by
  classical
  exact Finset.univ.filter fun ω ↦ ∀ p : OrderedPair k, ω (pairImage σ p) = reqBit σ p

/-- Exactly a `2^(-k.choose 2)` fraction of all orientations realize a given transitive `k`-tuple.
-/
private lemma card_realizedFinset_mul {n k : ℕ} (σ : Fin k ↪ Fin n) :
    (realizedFinset σ).card * 2 ^ (k.choose 2) = Fintype.card (Orient n) := by
  classical
  let R : Finset (OrderedPair n) := Finset.univ.image (pairImage σ)
  have hR_card : R.card = k.choose 2 := by
    rw [Finset.card_image_of_injective _ (pairImage_injective σ), Finset.card_univ,
      card_orderedPair]
  let P : Orient n → Prop := fun ω ↦ ∀ p : OrderedPair k, ω (pairImage σ p) = reqBit σ p
  let e : {ω : Orient n // P ω} ≃ ({q : OrderedPair n // q ∉ R} → Bool) :=
    { toFun := fun ω q ↦ ω.1 q.1
      invFun := fun g ↦
        ⟨fun q ↦ if hq : q ∈ R then
            reqBit σ (Classical.choose (Finset.mem_image.mp hq))
          else
            g ⟨q, hq⟩, by
          intro p
          have hmem : pairImage σ p ∈ R := Finset.mem_image_of_mem _ (Finset.mem_univ p)
          dsimp only
          rw [dite_eq_left_of_eq_true (eq_true hmem)]
          have hchoose := (Classical.choose_spec (Finset.mem_image.mp hmem)).2
          rw [pairImage_injective σ hchoose]⟩
      left_inv := fun ω ↦ by
        ext q
        dsimp only
        split_ifs with hq
        · have hspec := (Classical.choose_spec (Finset.mem_image.mp hq)).2
          calc
            reqBit σ (Classical.choose (Finset.mem_image.mp hq))
                = ω.1 (pairImage σ (Classical.choose (Finset.mem_image.mp hq))) :=
              (ω.2 _).symm
            _ = ω.1 q := congrArg ω.1 hspec
        · rfl
      right_inv := fun g ↦ by
        ext ⟨q, hq⟩
        dsimp only
        rw [dite_eq_right_of_eq_false (eq_false hq)] }
  have hcard_real :
      (realizedFinset σ).card = Fintype.card ({q : OrderedPair n // q ∉ R} → Bool) := by
    rw [realizedFinset, ← Fintype.card_subtype]
    exact Fintype.card_congr e
  have hcard_compl : Fintype.card {q : OrderedPair n // q ∉ R} =
      Fintype.card (OrderedPair n) - R.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  rw [hcard_real, Fintype.card_fun, Fintype.card_bool, hcard_compl, ← hR_card, ← pow_add,
    Nat.sub_add_cancel (Finset.card_le_univ R), Fintype.card_fun, Fintype.card_bool]

/-- Union-bound criterion: if `n.descFactorial k < 2 ^ (k.choose 2)`, then there exists a
tournament on `Fin n` with no acyclic induced subtournament of order `k` or more. -/
private lemma exists_tournament_acyclic_ncard_lt_of_descFactorial_lt {n k : ℕ}
    (hk : n.descFactorial k < 2 ^ (k.choose 2)) :
    ∃ T : Digraph (Fin n), T.IsTournament ∧
      ∀ S : Set (Fin n), (T.induce S).IsAcyclic → S.ncard < k := by
  classical
  let bad : Finset (Orient n) := Finset.univ.biUnion fun σ : Fin k ↪ Fin n ↦ realizedFinset σ
  have hbad_mul : bad.card * 2 ^ (k.choose 2) ≤ n.descFactorial k * Fintype.card (Orient n) := by
    calc
      bad.card * 2 ^ (k.choose 2)
          ≤ (∑ σ : Fin k ↪ Fin n, (realizedFinset σ).card) * 2 ^ (k.choose 2) :=
        Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ σ : Fin k ↪ Fin n, (realizedFinset σ).card * 2 ^ (k.choose 2) :=
        Finset.sum_mul _ _ _
      _ = ∑ _σ : Fin k ↪ Fin n, Fintype.card (Orient n) := by
        refine Finset.sum_congr rfl fun σ _ ↦ card_realizedFinset_mul σ
      _ = Fintype.card (Fin k ↪ Fin n) * Fintype.card (Orient n) := by simp
      _ = n.descFactorial k * Fintype.card (Orient n) := by
        rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  have hpos_card : 0 < Fintype.card (Orient n) := by
    rw [Fintype.card_fun, Fintype.card_bool]
    positivity
  have hlt_mul : bad.card * 2 ^ (k.choose 2) < Fintype.card (Orient n) * 2 ^ (k.choose 2) := by
    calc
      bad.card * 2 ^ (k.choose 2)
          ≤ n.descFactorial k * Fintype.card (Orient n) := hbad_mul
      _ < 2 ^ (k.choose 2) * Fintype.card (Orient n) := Nat.mul_lt_mul_of_pos_right hk hpos_card
      _ = Fintype.card (Orient n) * 2 ^ (k.choose 2) := Nat.mul_comm _ _
  have hbad_lt : bad.card < (Finset.univ : Finset (Orient n)).card := by
    rw [Finset.card_univ]
    exact Nat.lt_of_mul_lt_mul_right hlt_mul
  have hex : ∃ ω : Orient n, ω ∉ bad := by
    by_contra h
    push Not at h
    have huniv : bad = Finset.univ := Finset.eq_univ_iff_forall.mpr h
    exact (lt_irrefl _ (huniv ▸ hbad_lt))
  obtain ⟨ω, hω⟩ := hex
  refine ⟨tournamentOfOrient ω, isTournament_tournamentOfOrient ω, fun S hacyc ↦ ?_⟩
  by_contra hge
  push Not at hge
  have hcardS : Fintype.card S = S.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hkS : k ≤ Fintype.card S := hcardS.symm ▸ hge
  obtain ⟨e, he⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hacyc
  have hT_S : ((tournamentOfOrient ω).induce S).IsTournament :=
    (isTournament_tournamentOfOrient ω).induce S
  let σ : Fin k ↪ Fin n :=
    ((Fin.castLEOrderEmb hkS).toEmbedding.trans e.symm.toEmbedding).trans
      (Function.Embedding.subtype (· ∈ S))
  have hσ_adj : ∀ i j : Fin k, i < j → (tournamentOfOrient ω).Adj (σ i) (σ j) := by
    intro i j hij
    let u : S := e.symm (Fin.castLE hkS i)
    let v : S := e.symm (Fin.castLE hkS j)
    have hlt_e : e u < e v := by
      simp only [u, v, Equiv.apply_symm_apply]
      exact hij
    have huv_ne : u ≠ v := fun h ↦ lt_irrefl _ (h ▸ hlt_e)
    have hnot_vu : ¬ ((tournamentOfOrient ω).induce S).Adj v u := fun hvu ↦
      lt_asymm hlt_e (he hvu)
    have huv : ((tournamentOfOrient ω).induce S).Adj u v :=
      (hT_S.adj_iff_not_adj huv_ne).mpr hnot_vu
    exact Digraph.induce_adj.mp huv
  have hω_mem : ω ∈ realizedFinset σ := by
    rw [realizedFinset, Finset.mem_filter]
    exact ⟨Finset.mem_univ ω, (adj_iff_reqBit ω σ).mp hσ_adj⟩
  exact hω (Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ σ, hω_mem⟩)

/-- `2 * k.choose 2 = k * (k - 1)` for every natural number `k`. -/
private lemma two_mul_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
    cases k with
    | zero => rfl
    | succ k =>
      simp only [Nat.add_sub_cancel]
      ring

/-- **Erdős–Moser probabilistic bound**: for every `n ≥ 1`, there exists a tournament on `Fin n`
whose largest acyclic induced subtournament has order at most `⌊2 log₂ n⌋ + 1`. -/
theorem exists_tournament_acyclic_ncard_le {n : ℕ} (hn : 0 < n) :
    ∃ T : Digraph (Fin n), T.IsTournament ∧
      ∀ S : Set (Fin n), (T.induce S).IsAcyclic →
        S.ncard ≤ Nat.floor (2 * Real.logb 2 (n : ℝ)) + 1 := by
  let k : ℕ := Nat.floor (2 * Real.logb 2 (n : ℝ)) + 2
  have hk_ge : 2 ≤ k := Nat.le_add_left 2 _
  have hdesc : n.descFactorial k < 2 ^ (k.choose 2) := by
    have hlt_floor : 2 * Real.logb 2 (n : ℝ) < ((k - 1 : ℕ) : ℝ) := by
      have hsub : k - 1 = Nat.floor (2 * Real.logb 2 (n : ℝ)) + 1 := by omega
      rw [hsub, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hmul_lt : (k : ℝ) * (2 * Real.logb 2 (n : ℝ)) < (k : ℝ) * ((k - 1 : ℕ) : ℝ) :=
      mul_lt_mul_of_pos_left hlt_floor hk_pos
    have hchoose_cast : (k : ℝ) * ((k - 1 : ℕ) : ℝ) = 2 * ((k.choose 2 : ℕ) : ℝ) := by
      exact_mod_cast (two_mul_choose_two k).symm
    have hlog_lt : Real.logb 2 ((n : ℝ) ^ k) < Real.logb 2 ((2 : ℝ) ^ (k.choose 2)) := by
      rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      linarith
    have hpow_real : ((n ^ k : ℕ) : ℝ) < ((2 ^ (k.choose 2) : ℕ) : ℝ) := by
      have hn_pow_pos : (0 : ℝ) < (n : ℝ) ^ k := by positivity
      have h2_pow_pos : (0 : ℝ) < (2 : ℝ) ^ (k.choose 2) := by positivity
      have hlt := (Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2) hn_pow_pos h2_pow_pos).mp
        hlog_lt
      simpa using hlt
    have hpow_nat : n ^ k < 2 ^ (k.choose 2) := by exact_mod_cast hpow_real
    exact lt_of_le_of_lt (Nat.descFactorial_le_pow n k) hpow_nat
  obtain ⟨T, hT, hS⟩ := exists_tournament_acyclic_ncard_lt_of_descFactorial_lt hdesc
  refine ⟨T, hT, fun S hacyc ↦ ?_⟩
  have hlt := hS S hacyc
  omega

/-- Whenever `n² < 2^(2 ⌊log₂ n⌋ + 1)` (in particular for `n = 2^m`), there exists a tournament on
`Fin n` whose largest acyclic induced subtournament has order at most `2 ⌊log₂ n⌋ + 1`. -/
theorem exists_tournament_acyclic_ncard_le_two_mul_natLog_of_sq_lt {n : ℕ} (hn : 0 < n)
    (hsq : (n : ℝ) ^ 2 < (2 : ℝ) ^ (2 * Nat.log 2 n + 1)) :
    ∃ T : Digraph (Fin n), T.IsTournament ∧
      ∀ S : Set (Fin n), (T.induce S).IsAcyclic → S.ncard ≤ 2 * Nat.log 2 n + 1 := by
  obtain ⟨T, hT, hS⟩ := exists_tournament_acyclic_ncard_le hn
  have hlog_lt : 2 * Real.logb 2 (n : ℝ) < ((2 * Nat.log 2 n + 1 : ℕ) : ℝ) := by
    have h1 : Real.logb 2 ((n : ℝ) ^ 2) < Real.logb 2 ((2 : ℝ) ^ (2 * Nat.log 2 n + 1)) :=
      (Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2) (by positivity) (by positivity)).mpr hsq
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
    simpa using h1
  have hfl : Nat.floor (2 * Real.logb 2 (n : ℝ)) ≤ 2 * Nat.log 2 n := by
    have hlt : Nat.floor (2 * Real.logb 2 (n : ℝ)) < 2 * Nat.log 2 n + 1 :=
      (Nat.floor_lt' (Nat.succ_ne_zero _)).mpr hlog_lt
    omega
  exact ⟨T, hT, fun S hacyc ↦ (hS S hacyc).trans (Nat.add_le_add_right hfl 1)⟩

/-! ### 3. Tournament Lower Bounds on `Digraph.orientedMaxDegreeFvsSup` -/

/-- Every tournament on `Fin n` (`n ≥ 1`) has maximum total degree `n - 1`. -/
private lemma maxTotalDegree_eq_sub_one_of_isTournament {n : ℕ} (hn : 0 < n) {T : Digraph (Fin n)}
    (hT : T.IsTournament) : T.maxTotalDegree = n - 1 := by
  have htot : ∀ v : Fin n, T.totalDegree v = n - 1 := fun v ↦ by
    rw [Digraph.totalDegree_def, hT.outDegree_add_inDegree v, Fintype.card_fin]
  apply le_antisymm
  · exact Digraph.maxTotalDegree_le_iff.mpr fun v ↦ (htot v).le
  · rw [← htot ⟨0, hn⟩]
    exact T.totalDegree_le_maxTotalDegree ⟨0, hn⟩

/-- For every `n ≥ 1`, there exists an `n`-vertex tournament `T` with `Δ(T) = n - 1` whose
feedback vertex ratio is at least `1 - (⌊2 log₂ n⌋ + 1) / n`, yielding a lower bound on
`Digraph.orientedMaxDegreeFvsSup (n - 1)`. -/
theorem erdos_moser_tournament_fvs {n : ℕ} (hn : 0 < n) :
    ∃ T : Digraph (Fin n),
      T.IsTournament ∧
      T.maxTotalDegree = n - 1 ∧
      (1 : ℝ) - ((Nat.floor (2 * Real.logb 2 (n : ℝ)) + 1 : ℕ) : ℝ) / (n : ℝ) ≤
        (T.feedbackVertexNumber : ℝ) / (n : ℝ) ∧
      (T.feedbackVertexNumber : ℝ) / (n : ℝ) ≤ Digraph.orientedMaxDegreeFvsSup (n - 1) := by
  obtain ⟨T, hT, hacyc⟩ := exists_tournament_acyclic_ncard_le hn
  have hdeg : T.maxTotalDegree = n - 1 := maxTotalDegree_eq_sub_one_of_isTournament hn hT
  have hfvs := (fvs_lower_bound_of_acyclic_ncard_le hn T hacyc).2
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hsup : (T.feedbackVertexNumber : ℝ) / (n : ℝ) ≤ Digraph.orientedMaxDegreeFvsSup (n - 1) := by
    simpa [Fintype.card_fin] using Digraph.le_orientedMaxDegreeFvsSup (D := T) hT.isOriented hdeg.le
  exact ⟨T, hT, hdeg, hfvs, hsup⟩

/-- Along powers of two `n = 2^m`, `Digraph.orientedMaxDegreeFvsSup (2^m - 1)` is bounded below by
`1 - (2m + 1) / 2^m`. -/
theorem erdos_moser_pow_two_fvs (m : ℕ) :
    (1 : ℝ) - (2 * (m : ℝ) + 1) / ((2 : ℝ) ^ m) ≤
      Digraph.orientedMaxDegreeFvsSup (2 ^ m - 1) := by
  have hn : 0 < 2 ^ m := pow_pos (by decide) m
  have hlog : Nat.log 2 (2 ^ m) = m := Nat.log_pow (by decide) m
  have hsq : ((2 ^ m : ℕ) : ℝ) ^ 2 < (2 : ℝ) ^ (2 * Nat.log 2 (2 ^ m) + 1) := by
    rw [hlog, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm m 2]
    exact pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) (Nat.lt_succ_self _)
  obtain ⟨T, hT, hacyc⟩ := exists_tournament_acyclic_ncard_le_two_mul_natLog_of_sq_lt hn hsq
  have hdeg : T.maxTotalDegree = 2 ^ m - 1 := maxTotalDegree_eq_sub_one_of_isTournament hn hT
  have hfvs := (fvs_lower_bound_of_acyclic_ncard_le hn T hacyc).2
  have hne : Nonempty (Fin (2 ^ m)) := ⟨⟨0, hn⟩⟩
  have hsup :
      (T.feedbackVertexNumber : ℝ) / ((2 ^ m : ℕ) : ℝ) ≤
        Digraph.orientedMaxDegreeFvsSup (2 ^ m - 1) := by
    simpa [Fintype.card_fin] using Digraph.le_orientedMaxDegreeFvsSup (D := T) hT.isOriented hdeg.le
  have hcast :
      (1 : ℝ) - (2 * (m : ℝ) + 1) / ((2 : ℝ) ^ m) =
        (1 : ℝ) - ((2 * Nat.log 2 (2 ^ m) + 1 : ℕ) : ℝ) / ((2 ^ m : ℕ) : ℝ) := by
    rw [hlog]
    push_cast
    rfl
  rw [hcast]
  exact hfvs.trans hsup

/-! ### 4. Asymptotic Inequality, Source Discrepancy (`main-2.tex:1877`), and Sharp Repairs -/

/-- For every positive natural number `m`, `⌊log₂ m⌋ = Nat.log 2 m`. -/
theorem natFloor_logb_two_eq_natLog {m : ℕ} (hm : 0 < m) :
    Nat.floor (Real.logb 2 (m : ℝ)) = Nat.log 2 m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlo : ((2 ^ Nat.log 2 m : ℕ) : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hm.ne'
  have hhi : (m : ℝ) < ((2 ^ (Nat.log 2 m + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  have hlog_lo : (Nat.log 2 m : ℝ) ≤ Real.logb 2 (m : ℝ) := by
    have h := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hm_pos).mpr hlo
    simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h
  have hlog_hi : Real.logb 2 (m : ℝ) < (Nat.log 2 m : ℝ) + 1 := by
    have h := (Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2) hm_pos (by positivity)).mpr hhi
    simpa [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h
  exact (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hlog_lo)).mpr ⟨hlog_lo, hlog_hi⟩

/-- `2 * m < 2 ^ m` for every integer `m ≥ 3`. -/
private lemma two_mul_lt_two_pow {m : ℕ} (hm : 3 ≤ m) : 2 * m < 2 ^ m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction r with
  | zero => decide
  | succ r ih =>
    have hpow : 2 ^ (3 + (r + 1)) = 2 * 2 ^ (3 + r) := by
      rw [← add_assoc, pow_succ']
    omega

/-- `Nat.log 2 (2 ^ m + 1) = m` for every integer `m ≥ 1`. -/
private lemma natLog_two_pow_add_one {m : ℕ} (hm : 1 ≤ m) : Nat.log 2 (2 ^ m + 1) = m := by
  have h1 : 2 ^ m ≤ 2 ^ m + 1 := Nat.le_succ _
  have h2 : 2 ^ m + 1 < 2 ^ (m + 1) := by
    have h2m : 2 ≤ 2 ^ m := by
      calc
        2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    rw [pow_succ']
    omega
  exact (Nat.log_eq_iff (Or.inr ⟨by decide, by positivity⟩)).mpr ⟨h1, h2⟩

/-- **Source discrepancy (`main-2.tex:1877`)**: the literal inequality
`1 - (2 * ⌊log₂(k + 1)⌋ + 1) / (k + 1) ≥ 1 - 2 * log₂(k) / k` does NOT hold for all sufficiently
large `k`; it fails strictly for every `k = 2^m` with `m ≥ 3`. -/
theorem not_eventually_erdos_moser_ineq :
    ¬ ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      (1 : ℝ) - (2 * (Nat.log 2 (k + 1) : ℝ) + 1) / ((k : ℝ) + 1) ≥
        1 - 2 * Real.logb 2 (k : ℝ) / (k : ℝ) := by
  rintro ⟨K, hK⟩
  let m : ℕ := max 3 K
  have hm3 : 3 ≤ m := le_max_left 3 K
  have hmK : K ≤ m := le_max_right 3 K
  have hk_ge : K ≤ 2 ^ m := hmK.trans (Nat.lt_two_pow_self (n := m)).le
  have hineq := hK (2 ^ m) hk_ge
  rw [natLog_two_pow_add_one (by omega : 1 ≤ m)] at hineq
  have hlog2m : Real.logb 2 ((2 ^ m : ℕ) : ℝ) = (m : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  rw [hlog2m] at hineq
  have hfrac :
      (2 * (m : ℝ) + 1) / ((2 : ℝ) ^ m + 1) ≤ 2 * (m : ℝ) / (2 : ℝ) ^ m := by
    have hcast : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m := by push_cast; rfl
    rw [hcast] at hineq
    linarith
  have hpos1 : (0 : ℝ) < (2 : ℝ) ^ m + 1 := by positivity
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hcross : (2 * (m : ℝ) + 1) * (2 : ℝ) ^ m ≤ 2 * (m : ℝ) * ((2 : ℝ) ^ m + 1) :=
    (div_le_div_iff₀ hpos1 hpos2).mp hfrac
  have hle : (2 : ℝ) ^ m ≤ 2 * (m : ℝ) := by linarith
  have hlt : 2 * (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast two_mul_lt_two_pow hm3
  linarith

/-- Equivalent formulation of `not_eventually_erdos_moser_ineq` using `Nat.floor (Real.logb 2 _)`,
matching the literal notation `⌊log₂(k + 1)⌋` in `main-2.tex:1877`. -/
theorem not_eventually_erdos_moser_ineq_floor_logb :
    ¬ ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      (1 : ℝ) - (2 * (Nat.floor (Real.logb 2 ((k : ℝ) + 1)) : ℝ) + 1) / ((k : ℝ) + 1) ≥
        1 - 2 * Real.logb 2 (k : ℝ) / (k : ℝ) := by
  rintro ⟨K, hK⟩
  apply not_eventually_erdos_moser_ineq
  refine ⟨K, fun k hk ↦ ?_⟩
  have h := hK k hk
  have hfl : Nat.floor (Real.logb 2 ((k : ℝ) + 1)) = Nat.log 2 (k + 1) := by
    simpa [Nat.cast_add, Nat.cast_one] using natFloor_logb_two_eq_natLog (Nat.succ_pos k)
  rwa [hfl] at h

/-- **Sharp repair 1 (infinitely often)**: the literal inequality
`1 - (2 * ⌊log₂(k + 1)⌋ + 1) / (k + 1) ≥ 1 - 2 * log₂(k) / k` holds for infinitely many `k`,
witnessed by `k = 2^(m + 1) - 2` for `m ≥ 3`. -/
theorem erdos_moser_asymptotic_ineq_infinitely_often :
    ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
      (1 : ℝ) - (2 * (Nat.log 2 (k + 1) : ℝ) + 1) / ((k : ℝ) + 1) ≥
        1 - 2 * Real.logb 2 (k : ℝ) / (k : ℝ) := by
  intro K
  let m : ℕ := max 3 K
  have hm3 : 3 ≤ m := le_max_left 3 K
  have hmK : K ≤ m := le_max_right 3 K
  let k : ℕ := 2 ^ (m + 1) - 2
  have h2m_ge : 8 ≤ 2 ^ m := by
    calc
      8 = 2 ^ 3 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm3
  have hk_ge_m : m ≤ k := by
    have hlt := Nat.lt_two_pow_self (n := m)
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
    omega
  have hk_pos : 0 < k := by omega
  have hk1_eq : k + 1 = 2 ^ (m + 1) - 1 := by
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
    omega
  have hlog_k1 : Nat.log 2 (k + 1) = m := by
    rw [hk1_eq]
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
    refine (Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)).mpr ⟨by omega, by omega⟩
  have hpow_lt_sq : 2 ^ (2 * m + 1) < k ^ 2 := by
    have hsub : 2 ^ (m + 1) = 4 * 2 ^ (m - 1) := by
      have hm1 : m + 1 = (m - 1) + 2 := by omega
      rw [hm1, pow_add]
      ring
    have h4 : 4 ≤ 2 ^ (m - 1) := by
      calc
        4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hk_lb : 3 * 2 ^ (m - 1) ≤ k := by omega
    have hsq1 : (3 * 2 ^ (m - 1)) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hk_lb 2
    have hsq2 : 2 ^ (2 * m + 1) = 8 * (2 ^ (m - 1)) ^ 2 := by
      rw [← pow_mul]
      have hexp : 2 * m + 1 = (m - 1) * 2 + 3 := by omega
      rw [hexp, pow_add]
      ring
    have hsq3 : (3 * 2 ^ (m - 1)) ^ 2 = 9 * (2 ^ (m - 1)) ^ 2 := by ring
    have hpos_sq : 0 < (2 ^ (m - 1)) ^ 2 := by positivity
    omega
  have hpow_lt_sq_real : (2 : ℝ) ^ (2 * m + 1) < (k : ℝ) ^ 2 := by
    exact_mod_cast hpow_lt_sq
  have hlog_gt : 2 * (m : ℝ) + 1 < 2 * Real.logb 2 (k : ℝ) := by
    have h := (Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2) (by positivity)
      (by positivity : (0 : ℝ) < (k : ℝ) ^ 2)).mpr hpow_lt_sq_real
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
    push_cast at h
    linarith
  have hk_rpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hfrac1 : (2 * (m : ℝ) + 1) / ((k : ℝ) + 1) ≤ (2 * Real.logb 2 (k : ℝ)) / ((k : ℝ) + 1) :=
    div_le_div_of_nonneg_right hlog_gt.le (by positivity)
  have hfrac2 : (2 * Real.logb 2 (k : ℝ)) / ((k : ℝ) + 1) ≤ (2 * Real.logb 2 (k : ℝ)) / (k : ℝ) :=
    div_le_div_of_nonneg_left (by linarith : 0 ≤ 2 * Real.logb 2 (k : ℝ)) hk_rpos (by linarith)
  refine ⟨k, hmK.trans hk_ge_m, ?_⟩
  rw [hlog_k1]
  linarith [hfrac1.trans hfrac2]

/-- **Sharp repair 2 (eventually for every `c > 2`)**: for every real constant `c > 2`, there
exists `K` such that for all `k ≥ K`,
`1 - (⌊2 log₂(k + 1)⌋ + 1) / (k + 1) ≥ 1 - c * log₂(k) / k`. -/
theorem erdos_moser_asymptotic_ineq_eventually {c : ℝ} (hc : 2 < c) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      (1 : ℝ) - ((Nat.floor (2 * Real.logb 2 ((k : ℝ) + 1)) + 1 : ℕ) : ℝ) / ((k : ℝ) + 1) ≥
        1 - c * Real.logb 2 (k : ℝ) / (k : ℝ) := by
  obtain ⟨M, hM⟩ := exists_nat_ge (3 / (c - 2))
  refine ⟨max 2 (2 ^ M), fun k hk ↦ ?_⟩
  have hk2 : 2 ≤ k := (le_max_left 2 (2 ^ M)).trans hk
  have hkM : 2 ^ M ≤ k := (le_max_right 2 (2 ^ M)).trans hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlog_ge_M : (M : ℝ) ≤ Real.logb 2 (k : ℝ) := by
    have hcast : ((2 ^ M : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkM
    have h := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hk_pos).mpr hcast
    simpa [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h
  have hlog_ge_one : (1 : ℝ) ≤ Real.logb 2 (k : ℝ) := by
    have h2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have h := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hk_pos).mpr h2
    simpa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h
  have hlog_k1 : Real.logb 2 ((k : ℝ) + 1) ≤ Real.logb 2 (k : ℝ) + 1 := by
    have hle : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      linarith
    have h := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity) (by positivity)).mpr
      hle
    rw [Real.logb_mul (by norm_num) hk_pos.ne', Real.logb_self_eq_one (by norm_num)] at h
    linarith
  have h3_le : (3 : ℝ) ≤ (c - 2) * Real.logb 2 (k : ℝ) := by
    have hdiv : 3 / (c - 2) ≤ Real.logb 2 (k : ℝ) := hM.trans hlog_ge_M
    exact (div_le_iff₀ (by linarith : (0 : ℝ) < c - 2)).mp hdiv |>.trans_eq (mul_comm _ _)
  have hfl_le : ((Nat.floor (2 * Real.logb 2 ((k : ℝ) + 1)) + 1 : ℕ) : ℝ) ≤
      c * Real.logb 2 (k : ℝ) := by
    have hnonneg : 0 ≤ 2 * Real.logb 2 ((k : ℝ) + 1) := by
      have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
      exact mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) h1)
    have hfl := Nat.floor_le hnonneg
    push_cast
    linarith
  have hfrac1 :
      ((Nat.floor (2 * Real.logb 2 ((k : ℝ) + 1)) + 1 : ℕ) : ℝ) / ((k : ℝ) + 1) ≤
        c * Real.logb 2 (k : ℝ) / ((k : ℝ) + 1) :=
    div_le_div_of_nonneg_right hfl_le (by positivity)
  have hfrac2 :
      c * Real.logb 2 (k : ℝ) / ((k : ℝ) + 1) ≤ c * Real.logb 2 (k : ℝ) / (k : ℝ) :=
    div_le_div_of_nonneg_left (mul_nonneg (by linarith) (by linarith)) hk_pos (by linarith)
  linarith [hfrac1.trans hfrac2]

/-- Any constant `θ` witnessing `Digraph.AsymptoticOrientedMaxDegreeFvsConjecture` must satisfy
`θ ≤ 2` (showing that the conjecture's `log₂ k / k` order of magnitude is best possible, with
leading constant at most `2`). -/
theorem asymptotic_conjecture_theta_le_two {θ : ℝ}
    (hθ : ∀ k : ℕ, 3 ≤ k →
      Digraph.orientedMaxDegreeFvsSup k ≤ 1 - θ * (Real.logb 2 (k : ℝ) / (k : ℝ))) :
    θ ≤ 2 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨M, hM⟩ := exists_nat_ge ((θ + 1) / (θ - 2) + 1)
  let m : ℕ := max 2 M
  have hm2 : 2 ≤ m := le_max_left 2 M
  have hmM : M ≤ m := le_max_right 2 M
  have hk3 : 3 ≤ 2 ^ m - 1 := by
    have h4 : 4 ≤ 2 ^ m := by
      calc
        4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm2
    omega
  have hlb := erdos_moser_pow_two_fvs m
  have hub := hθ (2 ^ m - 1) hk3
  have hcomb :
      θ * (Real.logb 2 ((2 ^ m - 1 : ℕ) : ℝ) / ((2 ^ m - 1 : ℕ) : ℝ)) ≤
        (2 * (m : ℝ) + 1) / ((2 : ℝ) ^ m) := by
    linarith
  have hk_ge_half : 2 ^ (m - 1) ≤ 2 ^ m - 1 := by
    have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
      have hm1 : m - 1 + 1 = m := by omega
      conv_lhs => rw [← hm1, pow_succ']
    have hpos : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by decide)
    omega
  have hk_rpos : (0 : ℝ) < ((2 ^ m - 1 : ℕ) : ℝ) := by positivity
  have hlog_ge : ((m - 1 : ℕ) : ℝ) ≤ Real.logb 2 ((2 ^ m - 1 : ℕ) : ℝ) := by
    have hcast : ((2 ^ (m - 1) : ℕ) : ℝ) ≤ ((2 ^ m - 1 : ℕ) : ℝ) := by exact_mod_cast hk_ge_half
    have h := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hk_rpos).mpr hcast
    simpa [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h
  have hk_le_2m : ((2 ^ m - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by
    have : 2 ^ m - 1 ≤ 2 ^ m := Nat.sub_le _ _
    exact_mod_cast this
  have hratio_ge :
      ((m - 1 : ℕ) : ℝ) / (2 : ℝ) ^ m ≤
        Real.logb 2 ((2 ^ m - 1 : ℕ) : ℝ) / ((2 ^ m - 1 : ℕ) : ℝ) := by
    calc
      ((m - 1 : ℕ) : ℝ) / (2 : ℝ) ^ m
          ≤ ((m - 1 : ℕ) : ℝ) / ((2 ^ m - 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hk_rpos hk_le_2m
      _ ≤ Real.logb 2 ((2 ^ m - 1 : ℕ) : ℝ) / ((2 ^ m - 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hlog_ge hk_rpos.le
  have hmul_le :
      θ * (((m - 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) ≤ (2 * (m : ℝ) + 1) / (2 : ℝ) ^ m :=
    (mul_le_mul_of_nonneg_left hratio_ge (by linarith)).trans hcomb
  have hlin : θ * ((m - 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) + 1 := by
    have hpos2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    rw [mul_div_assoc'] at hmul_le
    exact (div_le_div_iff_of_pos_right hpos2m).mp hmul_le
  have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  rw [hm_cast] at hlin
  have hm_gt : (θ + 1) / (θ - 2) < (m : ℝ) := by
    have hMm : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmM
    linarith
  have hcontra : θ + 1 < (θ - 2) * (m : ℝ) :=
    (div_lt_iff₀ (by linarith : (0 : ℝ) < θ - 2)).mp hm_gt |>.trans_eq (mul_comm _ _)
  linarith

end Papers.arxiv_2512_01676
