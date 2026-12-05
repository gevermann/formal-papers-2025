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

public import Papers.arxiv_2508_15356.UpperBoundOracle
import Mathlib.Tactic

/-!
# FNP^NP and NP^NP Upper Bounds for Approximate Constrained Stationary NE

This module completes the proof of **Theorem `thm:np-np-upper-bound`**
(`main.tex:577-580, 849-874`) on top of `UpperBoundOracle`:

* `profileOfFloatMat`: decodes a validated floating-point matrix `W` (`checkProfile g W = true`)
  into a genuine `StochasticGame.StrategyProfile`.
* `approxCNESearch_sound`: every witness accepted by `approxCNESearch` decodes to a genuine
  `ε`-constrained stationary Nash equilibrium (via Solan continuity + FM13 + pure stationary MDP
  best-response optimality).
* `approxCNESearch_complete`: every `yes`-instance of `approxConstrainedNEProblem` admits a
  polynomially sized witness accepted by `approxCNESearch` (via
  `exists_succinct_floatingPoint_epsConstrainedNE`).
* `approxConstrainedNE_mem_FNPWithOracle` and `approxConstrainedNE_mem_PromiseNPWithOracle`:
  the headline `FNP^NP` (search) and `promise-NP^NP` (decision) upper bounds.
-/

public section

namespace Papers.arxiv_2508_15356

open Cslib.Complexity Turing.MultiTapeTM

private theorem eps_num_pos_of_val_pos {g : GameInstance} (hε : 0 < g.eps.val) :
    0 < g.eps.num := by
  by_contra h
  have h0 : g.eps.num = 0 := by omega
  rw [BinRat.val_eq_div] at hε
  rw [h0, Nat.cast_zero, zero_div] at hε
  linarith

private theorem upperVec_eq_getD_zero {g : GameInstance} (hg : g.WellFormed)
    (p : Fin g.numPlayers) :
    g.upperVec hg p = (g.upper.getD p.1 BinRat.zero).val := by
  rw [g.upperVec_apply hg p]
  have hp : p.1 < g.upper.length := by rw [hg.upper_len]; exact p.2
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]
  rfl

/-! ### Decoding validated floating-point profiles and pure deviations -/

/-- Extract a genuine `StochasticGame.StrategyProfile` from a valid floating-point profile `W`. -/
noncomputable def profileOfFloatMat {g : GameInstance} (hg : g.WellFormed) (W : FloatMat)
    (hprof : checkProfile g W = true) : (g.toStochasticGame hg).StrategyProfile := fun i =>
  have hcheck : ∀ v : Fin g.numVertices, g.owners.getD v.1 none ≠ none →
      g.edges.getD v.1 [] ≠ [] →
      (0 < ∑ w ∈ g.edgeFinset v, (matGet W v.1 w.1).val) ∧
      (∀ w : Fin g.numVertices, w ∉ g.edgeFinset v → (matGet W v.1 w.1).mantissa = 0) := by
    intro v hown hne
    have hprof' := hprof
    rw [checkProfile_eq] at hprof'
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hprof'
    have hrv := hprof'.2 v.1 v.2
    have hskip :
        (decide (g.owners.getD v.1 none = none) || (g.edges.getD v.1 []).isEmpty) = false := by
      cases h : g.owners.getD v.1 none with
      | none => exact absurd h hown
      | some _ =>
        cases he : g.edges.getD v.1 [] with
        | nil => exact absurd he hne
        | cons _ _ => rfl
    simp only [hskip, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.any_eq_true,
      List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at hrv
    constructor
    · obtain ⟨w, hwlt, ⟨u, humem, hueq⟩, hmpos⟩ := hrv.1
      have hwmem : (⟨w, hwlt⟩ : Fin g.numVertices) ∈ g.edgeFinset v :=
        (GameInstance.mem_edgeFinset g v ⟨w, hwlt⟩).mpr (hueq ▸ humem)
      have hpos_val : 0 < (matGet W v.1 w).val := (FloatNum.val_pos_iff _).mpr hmpos
      have hle := Finset.single_le_sum (f := fun z : Fin g.numVertices => (matGet W v.1 z.1).val)
        (fun z _ => FloatNum.val_nonneg _) hwmem
      linarith
    · intro w hw
      rcases hrv.2 w.1 w.2 with ⟨u, humem, hueq⟩ | h0
      · exact absurd ((GameInstance.mem_edgeFinset g v w).mpr (hueq ▸ humem)) hw
      · exact h0
  { dist := fun v w =>
      if (g.toStochasticGame hg).owner v = some i ∧ ((g.toStochasticGame hg).edges v).Nonempty then
        (matGet W v.1 w.1).val / ∑ z ∈ g.edgeFinset v, (matGet W v.1 z.1).val
      else 0
    nonneg := fun v w => by
      split_ifs
      · exact div_nonneg (FloatNum.val_nonneg _)
          (Finset.sum_nonneg fun _ _ => FloatNum.val_nonneg _)
      · exact le_rfl
    support_subset := fun v w hw => by
      split_ifs with h
      · have hown : g.owners.getD v.1 none ≠ none := by
          intro hn
          have hnone := (GameInstance.toStochasticGame_owner_none_iff g hg v).mpr hn
          rw [h.1] at hnone
          exact Option.some_ne_none _ hnone
        have hne : g.edges.getD v.1 [] ≠ [] := by
          rw [g.toStochasticGame_edges hg v] at h
          exact (GameInstance.edgeFinset_nonempty_iff hg v).mp h.2
        have hw' : w ∉ g.edgeFinset v := by rwa [← g.toStochasticGame_edges hg v]
        have hm0 := (hcheck v hown hne).2 w hw'
        rw [(FloatNum.val_eq_zero_iff _).mpr hm0, zero_div]
      · rfl
    sum_eq_one := fun v ho hne => by
      have hown : g.owners.getD v.1 none ≠ none := by
        intro hn
        have hnone := (GameInstance.toStochasticGame_owner_none_iff g hg v).mpr hn
        rw [ho] at hnone
        exact Option.some_ne_none _ hnone
      have hne' : g.edges.getD v.1 [] ≠ [] := by
        rw [g.toStochasticGame_edges hg v] at hne
        exact (GameInstance.edgeFinset_nonempty_iff hg v).mp hne
      have hpos := (hcheck v hown hne').1
      have hsimp : ∀ w ∈ (g.toStochasticGame hg).edges v,
          (if (g.toStochasticGame hg).owner v = some i ∧ ((g.toStochasticGame hg).edges v).Nonempty
            then (matGet W v.1 w.1).val / ∑ z ∈ g.edgeFinset v, (matGet W v.1 z.1).val else 0) =
          (matGet W v.1 w.1).val / ∑ z ∈ g.edgeFinset v, (matGet W v.1 z.1).val := fun _ _ => by
        simp [ho, hne]
      rw [Finset.sum_congr rfl hsimp, ← Finset.sum_div, g.toStochasticGame_edges hg v,
        div_self hpos.ne'] }

private def gamePureOfList {g : GameInstance} (hg : g.WellFormed) (p : Fin g.numPlayers)
    (π : List ℕ)
    (hvalid : ∀ v : Fin g.numVertices, g.owners.getD v.1 none = some p.1 →
      g.edges.getD v.1 [] ≠ [] →
      π.getD v.1 0 ∈ g.edges.getD v.1 [] ∧ π.getD v.1 0 < g.numVertices) :
    (g.toStochasticGame hg).PureStrategy p where
  choice v :=
    if hlt : π.getD v.1 0 < g.numVertices then ⟨π.getD v.1 0, hlt⟩ else ⟨0, hg.numVertices_pos⟩
  choice_mem v ho hne := by
    have hown := (g.toStochasticGame_owner_some_iff hg v p).mp ho
    rw [g.toStochasticGame_edges hg v] at hne ⊢
    have hne' := (GameInstance.edgeFinset_nonempty_iff hg v).mp hne
    obtain ⟨hmem, hlt⟩ := hvalid v hown hne'
    simp only [hlt, ↓reduceDIte]
    exact (GameInstance.mem_edgeFinset g v _).mpr hmem

/-! ### Solan + FM13 payoff accuracy bounds -/

/-- Shared Solan + FM13 payoff evaluation error bound (`< g.eps.val / 1024`) for any matrix `A`
agreeing with `σ` on terminal and player rows and using `binRatToFloat (gamePrec g)` on stochastic
rows. -/
private theorem eval_error_lt_eps_div {g : GameInstance} (hg : g.WellFormed) (hε : 0 < g.eps.val)
    (σ : (g.toStochasticGame hg).StrategyProfile) (A : FloatMat) (p : Fin g.numPlayers)
    (hprec : ∀ i j : Fin g.numVertices, (matToFin A i j).IsPrec (gamePrec g))
    (hrowpos : ∀ i : Fin g.numVertices, 0 < ∑ j : Fin g.numVertices, (matToFin A i j).val)
    (hstoch : ∀ i j : Fin g.numVertices, g.owners.getD i.1 none = none →
      g.edges.getD i.1 [] ≠ [] →
      matToFin A i j = binRatToFloat (gamePrec g) ((g.probs.getD i.1 []).getD j.1 BinRat.zero))
    (hnonstoch : ∀ i j : Fin g.numVertices,
      (g.owners.getD i.1 none ≠ none ∨ g.edges.getD i.1 [] = []) →
      matOfFloat (matToFin A) i j = (g.toStochasticGame hg).transitionMatrix σ i j) :
    |(approxPayoffScaled (gamePrec g) g.numVertices A (gameIsTermList g)
        (gamePlayerPayoffs g p.1) g.init : ℝ) / (2 : ℝ) ^ (2 * gamePrec g) -
      (g.toStochasticGame hg).expectedPayoff σ p| < g.eps.val / 1024 := by
  let G := g.toStochasticGame hg
  have hn1 : 1 ≤ g.numVertices := hg.numVertices_pos
  have hℓ_ge : 1000 * g.numVertices ^ 2 + (g.eps.den.size + 10) ≤ gamePrec g := by
    rw [gamePrec_eq]; omega
  have hℓ1000 : 1000 ≤ gamePrec g := by
    have hsq : 1 ≤ g.numVertices ^ 2 := one_le_pow₀ hn1
    omega
  have hℓ2 : 2 ≤ gamePrec g := by omega
  have hTabs : ∀ t ∈ G.terminals, matOfFloat (matToFin A) t t = 1 := by
    intro t ht
    have hnil : g.edges.getD t.1 [] = [] := by
      by_contra hne
      have hne' := (GameInstance.edgeFinset_nonempty_iff hg t).mpr hne
      have ht' := (G.mem_terminals t).mp ht
      rw [StochasticGame.isTerminal_iff] at ht'
      rw [g.toStochasticGame_edges hg t] at ht'
      exact Finset.not_nonempty_empty (ht' ▸ hne')
    rw [hnonstoch t t (Or.inr hnil)]
    exact G.transitionMatrix_terminal_self σ ((G.mem_terminals t).mp ht)
  have hisTerm : ∀ x : Fin g.numVertices,
      (gameIsTermList g).getD x.1 false = decide (x ∈ G.terminals) := by
    intro x
    rw [gameIsTermList_getD x.2]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, G.mem_terminals, StochasticGame.isTerminal_iff,
      g.toStochasticGame_edges hg x, List.isEmpty_iff, ← Finset.not_nonempty_iff_eq_empty,
      ← not_ne_iff]
    exact not_iff_not.mpr (GameInstance.edgeFinset_nonempty_iff hg x).symm
  have hpay_get : ∀ x : Fin g.numVertices,
      (gamePlayerPayoffs g p.1).getD x.1 BinRat.zero =
        (g.payoffs.getD x.1 []).getD p.1 BinRat.zero := fun x =>
    gamePlayerPayoffs_getD p.1 x.2
  have hpay_valid : ∀ t ∈ G.terminals,
      0 < ((gamePlayerPayoffs g p.1).getD t.1 BinRat.zero).den ∧
      ((gamePlayerPayoffs g p.1).getD t.1 BinRat.zero).num ≤
        ((gamePlayerPayoffs g p.1).getD t.1 BinRat.zero).den := by
    intro t _
    rw [hpay_get t]
    have ht : t.1 < g.payoffs.length := by rw [hg.payoffs_len]; exact t.2
    have hrow_eq : g.payoffs.getD t.1 [] = g.payoffs[t.1] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]; rfl
    have hrow : g.payoffs[t.1] ∈ g.payoffs := List.getElem_mem ht
    have hp' : p.1 < g.payoffs[t.1].length := by rw [hg.payoffs_row_len _ hrow]; exact p.2
    rw [hrow_eq]
    have hmem : g.payoffs[t.1].getD p.1 BinRat.zero ∈ g.payoffs[t.1] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp']; exact List.getElem_mem hp'
    exact hg.payoffs_valid _ hrow _ hmem
  have hfm := approxPayoffScaled_spec (le_trans (Nat.le_add_right _ _) hℓ_ge) A G.terminals
    (gameIsTermList g) (gamePlayerPayoffs g p.1) hprec hrowpos hTabs hisTerm hpay_valid
    ⟨g.init, hg.init_lt⟩
  set δ : ℝ := 24 * (2 : ℝ) ^ (-(gamePrec g : ℤ))
  have hδ_nn : 0 ≤ δ := by positivity
  have hsmall : (6 : ℕ) * (2 : ℝ) ^ (1 - (gamePrec g : ℤ)) ≤ 1 / 2 := by
    have hle : (2 : ℝ) ^ (1 - (gamePrec g : ℤ)) ≤ (2 : ℝ) ^ (-10 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hval : (2 : ℝ) ^ (-10 : ℤ) = 1 / 1024 := by norm_num
    rw [hval] at hle; norm_num at *; linarith only [hle]
  have hrel : ∀ i j : Fin g.numVertices,
      RelClose δ (matOfFloat (matToFin A) i j) (G.transitionMatrix σ i j) := by
    intro i j
    by_cases hst : g.owners.getD i.1 none = none ∧ g.edges.getD i.1 [] ≠ []
    · have hne : (G.edges i).Nonempty := by
        rw [g.toStochasticGame_edges hg i]
        exact (GameInstance.edgeFinset_nonempty_iff hg i).mpr hst.2
      have ho : G.owner i = none := (g.toStochasticGame_owner_none_iff hg i).mpr hst.1
      rw [G.transitionMatrix_stochastic σ hne ho j, g.toStochasticGame_prob hg i j]
      simp only [hst.1, hst.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      have hq_entry : ∀ u : Fin g.numVertices,
          IsClose (gamePrec g) 3 (matToFin A i u).val
            ((g.probs.getD i.1 []).getD u.1 BinRat.zero).val := by
        intro u
        rw [hstoch i u hst.1 hst.2]
        have hi : i.1 < g.probs.length := by rw [hg.probs_len]; exact i.2
        have hrow_eq : g.probs.getD i.1 [] = g.probs[i.1] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
        have hrow : g.probs[i.1] ∈ g.probs := List.getElem_mem hi
        have hu : u.1 < g.probs[i.1].length := by rw [hg.probs_row_len _ hrow]; exact u.2
        rw [hrow_eq]
        have hmem : g.probs[i.1].getD u.1 BinRat.zero ∈ g.probs[i.1] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]; exact List.getElem_mem hu
        exact binRatToFloat_isClose hℓ2 (hg.probs_den_pos _ hrow _ hmem)
      have hsum_cl : IsClose (gamePrec g) 3 (∑ u : Fin g.numVertices, (matToFin A i u).val) 1 := by
        rw [← hg.probs_sum_one i hst.1 hst.2]
        exact IsClose.sum Finset.univ fun u _ => hq_entry u
      have hdiv_cl : IsClose (gamePrec g) 6 (matOfFloat (matToFin A) i j)
          ((g.probs.getD i.1 []).getD j.1 BinRat.zero).val := by
        rw [matOfFloat_apply]
        have h := (hq_entry j).div hℓ2 hsum_cl (hrowpos i)
        simpa [div_one] using h
      have hrc := hdiv_cl.relClose_of_small hℓ2 hsmall
      have hδ_eq : (4 : ℝ) * (6 : ℕ) * (2 : ℝ) ^ (-(gamePrec g : ℤ)) = δ := by
        dsimp only [δ]; push_cast; ring
      rwa [hδ_eq] at hrc
    · have hor : g.owners.getD i.1 none ≠ none ∨ g.edges.getD i.1 [] = [] := by tauto
      rw [hnonstoch i j hor]
      exact relClose_refl hδ_nn ((G.transitionMatrix_isStochastic σ).nonneg i j)
  have hsol := solan_continuity_expectedReward_tight
    (matOfFloat_isStochastic hrowpos) (G.transitionMatrix_isStochastic σ)
    hTabs (fun t ht => G.transitionMatrix_terminal_self σ ((G.mem_terminals t).mp ht))
    (fun x => G.payoff x p) (fun t _ => G.payoff_nonneg t p) (fun t _ => G.payoff_le_one t p)
    hδ_nn hrel ⟨g.init, hg.init_lt⟩
  have hpay_fn : (fun x : Fin g.numVertices => ((gamePlayerPayoffs g p.1).getD x.1 BinRat.zero).val)
      = fun x : Fin g.numVertices => G.payoff x p := funext fun x => by
    rw [hpay_get x, g.toStochasticGame_payoff hg x p]
  rw [hpay_fn] at hfm
  have hexp_G : expectedReward (G.transitionMatrix σ) G.terminals (fun x => G.payoff x p)
      ⟨g.init, hg.init_lt⟩ = G.expectedPayoff σ p := by
    rw [G.expectedPayoff_eq_init, G.expectedPayoffFrom_eq_expectedReward,
      g.toStochasticGame_init hg]
  rw [hexp_G] at hsol
  simp only [Fintype.card_fin] at hsol
  have htri : |(approxPayoffScaled (gamePrec g) g.numVertices A (gameIsTermList g)
        (gamePlayerPayoffs g p.1) g.init : ℝ) /
        (2 : ℝ) ^ (2 * gamePrec g) - G.expectedPayoff σ p| ≤
      83 * (g.numVertices : ℝ) ^ 5 * (2 : ℝ) ^ (-(gamePrec g : ℤ)) +
        (g.numVertices : ℝ) * (δ / 2) := by
    calc _ = |((approxPayoffScaled (gamePrec g) g.numVertices A (gameIsTermList g)
            (gamePlayerPayoffs g p.1) g.init : ℝ) / (2 : ℝ) ^ (2 * gamePrec g) -
            expectedReward (matOfFloat (matToFin A)) G.terminals (fun x => G.payoff x p)
              ⟨g.init, hg.init_lt⟩) +
            (expectedReward (matOfFloat (matToFin A)) G.terminals (fun x => G.payoff x p)
              ⟨g.init, hg.init_lt⟩ - G.expectedPayoff σ p)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hfm hsol)
  have h12_le : (g.numVertices : ℝ) * (δ / 2) ≤
      83 * (g.numVertices : ℝ) ^ 5 * (2 : ℝ) ^ (-(gamePrec g : ℤ)) := by
    have hnR : (1 : ℝ) ≤ (g.numVertices : ℝ) := by exact_mod_cast hn1
    have hn5 : (g.numVertices : ℝ) ≤ (g.numVertices : ℝ) ^ 5 := by
      calc (g.numVertices : ℝ) = (g.numVertices : ℝ) * 1 := (mul_one _).symm
        _ ≤ (g.numVertices : ℝ) * (g.numVertices : ℝ) ^ 4 :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ hnR) (by linarith only [hnR])
        _ = (g.numVertices : ℝ) ^ 5 := by ring
    have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(gamePrec g : ℤ)) := (zpow_pos (by norm_num) _).le
    dsimp only [δ]; nlinarith only [hn5, h2nn]
  have hlt_half := eightyThree_mul_pow_five_lt_half hn1 hℓ_ge
  have heps_gt : (2 : ℝ) ^ (-(g.eps.den.size : ℤ)) < g.eps.val := by
    rw [BinRat.val_eq_div]
    have hnum1 : (1 : ℝ) ≤ (g.eps.num : ℝ) := by exact_mod_cast eps_num_pos_of_val_pos hε
    have hden_lt : (g.eps.den : ℝ) < (2 : ℝ) ^ g.eps.den.size := by
      exact_mod_cast Nat.lt_size_self g.eps.den
    have hd_pos : (0 : ℝ) < (g.eps.den : ℝ) := Nat.cast_pos.mpr hg.eps_den_pos
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ g.eps.den.size := by positivity
    rw [zpow_neg, zpow_natCast, inv_eq_one_div, div_lt_div_iff₀ h2pos hd_pos]
    nlinarith only [hnum1, hden_lt, hd_pos, h2pos]
  have hpow_1024 : 2 * (2 : ℝ) ^ (-(((g.eps.den.size + 10) + 1 : ℕ) : ℤ)) =
      (2 : ℝ) ^ (-(g.eps.den.size : ℤ)) / 1024 := by
    have h1 : (2 : ℝ) ^ (-(((g.eps.den.size + 10) + 1 : ℕ) : ℤ)) =
        (2 : ℝ) ^ (-(g.eps.den.size : ℤ)) * (2 : ℝ) ^ (-11 : ℤ) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
    rw [h1]; norm_num; ring
  linarith only [htri, h12_le, hlt_half, heps_gt, hpow_1024]

private theorem checkProfile_rows {g : GameInstance} (W : FloatMat)
    (hprof : checkProfile g W = true) :
    (∀ i j : Fin g.numVertices, (matGet W i.1 j.1).IsPrec (gamePrec g)) ∧
    (∀ i : Fin g.numVertices, g.owners.getD i.1 none ≠ none → g.edges.getD i.1 [] ≠ [] →
      (0 < ∑ j : Fin g.numVertices, (matGet W i.1 j.1).val) ∧
      (∑ j ∈ g.edgeFinset i, (matGet W i.1 j.1).val =
        ∑ j : Fin g.numVertices, (matGet W i.1 j.1).val)) := by
  have hprof' := hprof
  rw [checkProfile_eq] at hprof'
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hprof'
  refine ⟨fun i j => Nat.size_le.mp (decide_eq_true_eq.mp (hprof'.1.2 i.1 i.2 j.1 j.2)),
    fun i hown hne => ?_⟩
  have hrv := hprof'.2 i.1 i.2
  have hskip :
      (decide (g.owners.getD i.1 none = none) || (g.edges.getD i.1 []).isEmpty) = false := by
    cases h : g.owners.getD i.1 none with
    | none => exact absurd h hown
    | some _ =>
      cases he : g.edges.getD i.1 [] with
      | nil => exact absurd he hne
      | cons _ _ => rfl
  simp only [hskip, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.any_eq_true,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at hrv
  constructor
  · obtain ⟨w, hwlt, _, hmpos⟩ := hrv.1
    have hpos_v : 0 < (matGet W i.1 w).val := (FloatNum.val_pos_iff _).mpr hmpos
    have hle := Finset.single_le_sum (f := fun z : Fin g.numVertices => (matGet W i.1 z.1).val)
      (fun z _ => FloatNum.val_nonneg _) (Finset.mem_univ (⟨w, hwlt⟩ : Fin g.numVertices))
    linarith
  · refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_
    rcases hrv.2 w.1 w.2 with ⟨u, humem, hueq⟩ | h0
    · exact absurd ((GameInstance.mem_edgeFinset g i w).mpr (hueq ▸ humem)) hw
    · exact (FloatNum.val_eq_zero_iff _).mpr h0

private theorem stoch_row_pos {g : GameInstance} (hg : g.WellFormed) (i : Fin g.numVertices)
    (ho : g.owners.getD i.1 none = none) (hne : g.edges.getD i.1 [] ≠ []) :
    0 < ∑ j : Fin g.numVertices,
      (binRatToFloat (gamePrec g) ((g.probs.getD i.1 []).getD j.1 BinRat.zero)).val := by
  have hℓ2 : 2 ≤ gamePrec g := by rw [gamePrec_eq]; have := hg.numVertices_pos; nlinarith
  have hcl : ∀ j : Fin g.numVertices,
      IsClose (gamePrec g) 3
        (binRatToFloat (gamePrec g) ((g.probs.getD i.1 []).getD j.1 BinRat.zero)).val
        ((g.probs.getD i.1 []).getD j.1 BinRat.zero).val := fun j => by
    have hi : i.1 < g.probs.length := by rw [hg.probs_len]; exact i.2
    have hrow_eq : g.probs.getD i.1 [] = g.probs[i.1] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    have hrow : g.probs[i.1] ∈ g.probs := List.getElem_mem hi
    have hj : j.1 < g.probs[i.1].length := by rw [hg.probs_row_len _ hrow]; exact j.2
    rw [hrow_eq]
    have hmem : g.probs[i.1].getD j.1 BinRat.zero ∈ g.probs[i.1] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem hj
    exact binRatToFloat_isClose hℓ2 (hg.probs_den_pos _ hrow _ hmem)
  have hsum_cl : IsClose (gamePrec g) 3
      (∑ j : Fin g.numVertices,
        (binRatToFloat (gamePrec g) ((g.probs.getD i.1 []).getD j.1 BinRat.zero)).val) 1 := by
    rw [← hg.probs_sum_one i ho hne]
    exact IsClose.sum Finset.univ fun j _ => hcl j
  have hne0 : ∑ j : Fin g.numVertices,
      (binRatToFloat (gamePrec g) ((g.probs.getD i.1 []).getD j.1 BinRat.zero)).val ≠ 0 := by
    intro h0; have := (hsum_cl.eq_zero_iff hℓ2).mp h0; norm_num at this
  exact lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => FloatNum.val_nonneg _) hne0.symm

private theorem gameInduceMat_eval_close {g : GameInstance} (hg : g.WellFormed)
    (hε : 0 < g.eps.val) (W : FloatMat) (hprof : checkProfile g W = true) (p : Fin g.numPlayers) :
    |(approxPayoffScaled (gamePrec g) g.numVertices (gameInduceMat g W) (gameIsTermList g)
        (gamePlayerPayoffs g p.1) g.init : ℝ) / (2 : ℝ) ^ (2 * gamePrec g) -
      (g.toStochasticGame hg).expectedPayoff (profileOfFloatMat hg W hprof) p| <
      g.eps.val / 1024 := by
  set G := g.toStochasticGame hg
  set σ := profileOfFloatMat hg W hprof
  have hn1 : 1 ≤ g.numVertices := hg.numVertices_pos
  have hprec1 : 1 < 2 ^ gamePrec g := by
    have : 2 ≤ gamePrec g := by rw [gamePrec_eq]; nlinarith
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ gamePrec g := Nat.pow_le_pow_right (by omega) (by omega)
  have hentry := gameInduceMat_matToFin (g := g) W
  obtain ⟨hW_prec, hW_rows⟩ := checkProfile_rows W hprof
  refine eval_error_lt_eps_div hg hε σ (gameInduceMat g W) p ?_ ?_ ?_ ?_
  · intro i j; rw [hentry i j]
    split_ifs
    · exact hprec1
    · exact Nat.two_pow_pos _
    · cases g.owners.getD i.1 none
      · exact binRatToFloat_isPrec (gamePrec g) _
      · exact hW_prec i j
  · intro i
    by_cases hempty : (g.edges.getD i.1 []).isEmpty = true
    · have hsum : ∑ j : Fin g.numVertices, (matToFin (gameInduceMat g W) i j).val = 1 := by
        rw [Finset.sum_eq_single i]
        · rw [hentry i i, hempty]; simp [FloatNum.val_one_zero]
        · intro j _ hji
          rw [hentry i j, hempty]; simp [Fin.val_ne_of_ne hji, FloatNum.val_zero_mantissa]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      linarith
    · have hne : g.edges.getD i.1 [] ≠ [] := fun h => hempty (by rw [h]; rfl)
      cases ho : g.owners.getD i.1 none with
      | none =>
        have hsum : ∑ j : Fin g.numVertices, (matToFin (gameInduceMat g W) i j).val =
            ∑ j : Fin g.numVertices,
              (binRatToFloat (gamePrec g) ((g.probs.getD i.1 []).getD j.1 BinRat.zero)).val :=
          Finset.sum_congr rfl fun j _ => by
            rw [hentry i j]; simp only [hempty, Bool.false_eq_true, ↓reduceIte]; rw [ho]
        rw [hsum]; exact stoch_row_pos hg i ho hne
      | some q =>
        have hsum : ∑ j : Fin g.numVertices, (matToFin (gameInduceMat g W) i j).val =
            ∑ j : Fin g.numVertices, (matGet W i.1 j.1).val :=
          Finset.sum_congr rfl fun j _ => by
            rw [hentry i j]; simp only [hempty, Bool.false_eq_true, ↓reduceIte]; rw [ho]
        rw [hsum]; exact (hW_rows i (by rw [ho]; exact Option.some_ne_none _) hne).1
  · intro i j ho hne
    have hempty : (g.edges.getD i.1 []).isEmpty = false := by
      cases h : g.edges.getD i.1 [] with
      | nil => exact absurd h hne
      | cons _ _ => rfl
    rw [hentry i j]; simp only [hempty, Bool.false_eq_true, ↓reduceIte]; rw [ho]
  · intro i j hor
    rw [matOfFloat_apply]
    by_cases hempty : (g.edges.getD i.1 []).isEmpty = true
    · have hnil : g.edges.getD i.1 [] = [] := List.isEmpty_iff.mp hempty
      have hterm : G.edges i = ∅ := by
        rw [g.toStochasticGame_edges hg i, ← Finset.not_nonempty_iff_eq_empty]
        intro hne; exact (GameInstance.edgeFinset_nonempty_iff hg i).mp hne hnil
      rw [G.transitionMatrix_terminal σ hterm j]
      have hsum : ∑ u : Fin g.numVertices, (matToFin (gameInduceMat g W) i u).val = 1 := by
        rw [Finset.sum_eq_single i]
        · rw [hentry i i, hempty]; simp [FloatNum.val_one_zero]
        · intro u _ hui
          rw [hentry i u, hempty]; simp [Fin.val_ne_of_ne hui, FloatNum.val_zero_mantissa]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsum, div_one, hentry i j]
      simp only [hempty, ↓reduceIte]
      by_cases hji : j = i
      · subst hji; simp [FloatNum.val_one_zero]
      · simp [Fin.val_ne_of_ne hji, hji, FloatNum.val_zero_mantissa]
    · have hne' : g.edges.getD i.1 [] ≠ [] := fun h => hempty (by rw [h]; rfl)
      have hown : g.owners.getD i.1 none ≠ none := hor.resolve_right hne'
      cases ho : g.owners.getD i.1 none with
      | none => exact absurd ho hown
      | some q =>
        have hi_own : i.1 < g.owners.length := by rw [hg.owners_len]; exact i.2
        have hmem : some q ∈ g.owners := by
          rw [← ho, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_own]
          exact List.getElem_mem hi_own
        have hq : q < g.numPlayers := hg.owners_lt _ hmem q rfl
        have hGo : G.owner i = some ⟨q, hq⟩ :=
          (g.toStochasticGame_owner_some_iff hg i ⟨q, hq⟩).mpr ho
        have hne : (G.edges i).Nonempty := by
          rw [g.toStochasticGame_edges hg i]
          exact (GameInstance.edgeFinset_nonempty_iff hg i).mpr hne'
        rw [G.transitionMatrix_player σ hne hGo j]
        have hnum : (matToFin (gameInduceMat g W) i j).val = (matGet W i.1 j.1).val := by
          rw [hentry i j]; simp only [hempty, Bool.false_eq_true, ↓reduceIte]; rw [ho]
        have hden : ∑ u : Fin g.numVertices, (matToFin (gameInduceMat g W) i u).val =
            ∑ u ∈ g.edgeFinset i, (matGet W i.1 u.1).val := by
          rw [(hW_rows i hown hne').2]
          exact Finset.sum_congr rfl fun u _ => by
            rw [hentry i u]; simp only [hempty, Bool.false_eq_true, ↓reduceIte]; rw [ho]
        rw [hnum, hden]
        change _ = if G.owner i = some ⟨q, hq⟩ ∧ (G.edges i).Nonempty then _ else 0
        simp only [hGo, hne, and_self, ↓reduceIte]

private theorem gameDevMat_eval_close {g : GameInstance} (hg : g.WellFormed)
    (hε : 0 < g.eps.val) (W : FloatMat) (hprof : checkProfile g W = true) (p : Fin g.numPlayers)
    (π : List ℕ)
    (hvalid : ∀ v : Fin g.numVertices, g.owners.getD v.1 none = some p.1 →
      g.edges.getD v.1 [] ≠ [] →
      π.getD v.1 0 ∈ g.edges.getD v.1 [] ∧ π.getD v.1 0 < g.numVertices) :
    |(approxPayoffScaled (gamePrec g) g.numVertices (gameDevMat g W p.1 π) (gameIsTermList g)
        (gamePlayerPayoffs g p.1) g.init : ℝ) / (2 : ℝ) ^ (2 * gamePrec g) -
      (g.toStochasticGame hg).expectedPayoff
        ((profileOfFloatMat hg W hprof).update p (gamePureOfList hg p π hvalid).toStrategy) p| <
      g.eps.val / 1024 := by
  set G := g.toStochasticGame hg
  set σ := profileOfFloatMat hg W hprof
  set πPure := gamePureOfList hg p π hvalid
  have hn1 : 1 ≤ g.numVertices := hg.numVertices_pos
  have hprec1 : 1 < 2 ^ gamePrec g := by
    have : 2 ≤ gamePrec g := by rw [gamePrec_eq]; nlinarith
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ gamePrec g := Nat.pow_le_pow_right (by omega) (by omega)
  have hentry := gameDevMat_matToFin (g := g) W p.1 π
  obtain ⟨hW_prec, hW_rows⟩ := checkProfile_rows W hprof
  refine eval_error_lt_eps_div hg hε (σ.update p πPure.toStrategy)
    (gameDevMat g W p.1 π) p ?_ ?_ ?_ ?_
  · intro i j; rw [hentry i j]
    by_cases hempty : (g.edges.getD i.1 []).isEmpty = true
    · simp only [hempty, ↓reduceIte]
      split_ifs
      · exact hprec1
      · exact Nat.two_pow_pos _
    · simp only [hempty, Bool.false_eq_true, ↓reduceIte]
      cases g.owners.getD i.1 none with
      | none => exact binRatToFloat_isPrec (gamePrec g) _
      | some q =>
        dsimp only
        split_ifs
        · exact hprec1
        · exact Nat.two_pow_pos _
        · exact hW_prec i j
  · intro i
    by_cases hempty : (g.edges.getD i.1 []).isEmpty = true
    · have hsum : ∑ j : Fin g.numVertices, (matToFin (gameDevMat g W p.1 π) i j).val = 1 := by
        rw [Finset.sum_eq_single i]
        · rw [hentry i i, hempty]; simp [FloatNum.val_one_zero]
        · intro j _ hji
          rw [hentry i j, hempty]; simp [Fin.val_ne_of_ne hji, FloatNum.val_zero_mantissa]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      linarith
    · have hne : g.edges.getD i.1 [] ≠ [] := fun h => hempty (by rw [h]; rfl)
      cases ho : g.owners.getD i.1 none with
      | none =>
        have hsum : ∑ j : Fin g.numVertices, (matToFin (gameDevMat g W p.1 π) i j).val =
            ∑ j : Fin g.numVertices,
              (binRatToFloat (gamePrec g) ((g.probs.getD i.1 []).getD j.1 BinRat.zero)).val :=
          Finset.sum_congr rfl fun j _ => by
            rw [hentry i j]; simp only [hempty, Bool.false_eq_true, ↓reduceIte]; rw [ho]
        rw [hsum]; exact stoch_row_pos hg i ho hne
      | some q =>
        by_cases hqp : q = p.1
        · subst hqp
          obtain ⟨_, hlt⟩ := hvalid i ho hne
          let tgt : Fin g.numVertices := ⟨π.getD i.1 0, hlt⟩
          have hsum : ∑ j : Fin g.numVertices, (matToFin (gameDevMat g W p.1 π) i j).val = 1 := by
            rw [Finset.sum_eq_single tgt]
            · rw [hentry i tgt]; simp only [hempty, Bool.false_eq_true, ↓reduceIte]; rw [ho]
              simp only [↓reduceIte, tgt, FloatNum.val_one_zero]
            · intro j _ hjt
              have hne_v : j.1 ≠ π.getD i.1 0 := fun h => hjt (Fin.ext h)
              rw [hentry i j]; simp only [hempty, Bool.false_eq_true, ↓reduceIte]; rw [ho]
              simp only [↓reduceIte, hne_v, FloatNum.val_zero_mantissa]
            · intro ht; exact absurd (Finset.mem_univ tgt) ht
          linarith
        · have hsum : ∑ j : Fin g.numVertices, (matToFin (gameDevMat g W p.1 π) i j).val =
              ∑ j : Fin g.numVertices, (matGet W i.1 j.1).val :=
            Finset.sum_congr rfl fun j _ => by
              rw [hentry i j]; simp only [hempty, Bool.false_eq_true, ↓reduceIte]
              rw [ho]; simp only [hqp, ↓reduceIte]
          rw [hsum]; exact (hW_rows i (by rw [ho]; exact Option.some_ne_none _) hne).1
  · intro i j ho hne
    have hempty : (g.edges.getD i.1 []).isEmpty = false := by
      cases h : g.edges.getD i.1 [] with
      | nil => exact absurd h hne
      | cons _ _ => rfl
    rw [hentry i j]; simp only [hempty, Bool.false_eq_true, ↓reduceIte]; rw [ho]
  · intro i j hor
    rw [matOfFloat_apply]
    by_cases hempty : (g.edges.getD i.1 []).isEmpty = true
    · have hnil : g.edges.getD i.1 [] = [] := List.isEmpty_iff.mp hempty
      have hterm : G.edges i = ∅ := by
        rw [g.toStochasticGame_edges hg i, ← Finset.not_nonempty_iff_eq_empty]
        intro hne; exact (GameInstance.edgeFinset_nonempty_iff hg i).mp hne hnil
      rw [G.transitionMatrix_terminal _ hterm j]
      have hsum : ∑ u : Fin g.numVertices, (matToFin (gameDevMat g W p.1 π) i u).val = 1 := by
        rw [Finset.sum_eq_single i]
        · rw [hentry i i, hempty]; simp [FloatNum.val_one_zero]
        · intro u _ hui
          rw [hentry i u, hempty]; simp [Fin.val_ne_of_ne hui, FloatNum.val_zero_mantissa]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsum, div_one, hentry i j]
      simp only [hempty, ↓reduceIte]
      by_cases hji : j = i
      · subst hji; simp [FloatNum.val_one_zero]
      · simp [Fin.val_ne_of_ne hji, hji, FloatNum.val_zero_mantissa]
    · have hne' : g.edges.getD i.1 [] ≠ [] := fun h => hempty (by rw [h]; rfl)
      have hown : g.owners.getD i.1 none ≠ none := hor.resolve_right hne'
      cases ho : g.owners.getD i.1 none with
      | none => exact absurd ho hown
      | some q =>
        have hi_own : i.1 < g.owners.length := by rw [hg.owners_len]; exact i.2
        have hmem : some q ∈ g.owners := by
          rw [← ho, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_own]
          exact List.getElem_mem hi_own
        have hq : q < g.numPlayers := hg.owners_lt _ hmem q rfl
        have hGo : G.owner i = some ⟨q, hq⟩ :=
          (g.toStochasticGame_owner_some_iff hg i ⟨q, hq⟩).mpr ho
        have hne : (G.edges i).Nonempty := by
          rw [g.toStochasticGame_edges hg i]
          exact (GameInstance.edgeFinset_nonempty_iff hg i).mpr hne'
        rw [G.transitionMatrix_player _ hne hGo j]
        by_cases hqp : q = p.1
        · have hqf : (⟨q, hq⟩ : Fin g.numPlayers) = p := Fin.ext hqp
          rw [hqf, StochasticGame.StrategyProfile.update_self]
          have hGo' : G.owner i = some p := hqf ▸ hGo
          have ho' : g.owners.getD i.1 none = some p.1 := hqp ▸ ho
          obtain ⟨_, hlt⟩ := hvalid i ho' hne'
          let tgt : Fin g.numVertices := ⟨π.getD i.1 0, hlt⟩
          have hsum : ∑ u : Fin g.numVertices, (matToFin (gameDevMat g W p.1 π) i u).val = 1 := by
            rw [Finset.sum_eq_single tgt]
            · rw [hentry i tgt]; simp only [hempty, Bool.false_eq_true, ↓reduceIte]; rw [ho]
              simp only [hqp, ↓reduceIte, tgt, FloatNum.val_one_zero]
            · intro u _ hut
              have hne_v : u.1 ≠ π.getD i.1 0 := fun h => hut (Fin.ext h)
              rw [hentry i u]; simp only [hempty, Bool.false_eq_true, ↓reduceIte]; rw [ho]
              simp only [hqp, ↓reduceIte, hne_v, FloatNum.val_zero_mantissa]
            · intro ht; exact absurd (Finset.mem_univ tgt) ht
          rw [hsum, div_one, hentry i j]
          simp only [hempty, Bool.false_eq_true, ↓reduceIte]
          rw [ho]
          simp only [hqp, ↓reduceIte,
            StochasticGame.PureStrategy.toStrategy_dist, hGo', hne, true_and, πPure,
            gamePureOfList, hlt, ↓reduceDIte]
          change (if j.1 = π.getD i.1 0 then (⟨1, 0⟩ : FloatNum) else ⟨0, 0⟩).val =
            if j = tgt then 1 else 0
          by_cases hjt : j.1 = π.getD i.1 0
          · have hjeq : j = tgt := Fin.ext hjt
            simp only [hjt, ↓reduceIte]
            simp only [hjeq, ↓reduceIte, FloatNum.val_one_zero]
          · have hjne : j ≠ tgt := fun h => hjt (congrArg Fin.val h)
            simp only [hjt, hjne, ↓reduceIte, FloatNum.val_zero_mantissa]
        · have hqf : (⟨q, hq⟩ : Fin g.numPlayers) ≠ p := fun h => hqp (congrArg Fin.val h)
          rw [StochasticGame.StrategyProfile.update_of_ne σ hqf]
          have hnum : (matToFin (gameDevMat g W p.1 π) i j).val = (matGet W i.1 j.1).val := by
            rw [hentry i j]; simp only [hempty, Bool.false_eq_true, ↓reduceIte]
            rw [ho]; simp only [hqp, ↓reduceIte]
          have hden : ∑ u : Fin g.numVertices, (matToFin (gameDevMat g W p.1 π) i u).val =
              ∑ u ∈ g.edgeFinset i, (matGet W i.1 u.1).val := by
            rw [(hW_rows i hown hne').2]
            exact Finset.sum_congr rfl fun u _ => by
              rw [hentry i u]; simp only [hempty, Bool.false_eq_true, ↓reduceIte]
              rw [ho]; simp only [hqp, ↓reduceIte]
          rw [hnum, hden]
          change _ = if G.owner i = some ⟨q, hq⟩ ∧ (G.edges i).Nonempty then _ else 0
          simp only [hGo, hne, and_self, ↓reduceIte]

/-! ### Soundness and Completeness of `approxCNESearch` -/

/-- **Soundness of `approxCNESearch`**: on any well-formed `GameInstance` with `0 < g.eps.val`,
every bit-string `w` accepted by `approxCNESearch g w` decodes to a genuine `g.eps.val`-constrained
stationary Nash equilibrium of `g.toStochasticGame hg`. -/
theorem approxCNESearch_sound {g : GameInstance} (hg : g.WellFormed) (hε : 0 < g.eps.val)
    {w : List Bool} (hw : approxCNESearch g w) :
    let G := g.toStochasticGame hg
    let W := decFloatMat.decode w
    ∃ hprof : checkProfile g W = true,
      G.IsEpsConstrainedNashEquilibrium g.eps.val (g.lowerVec hg) (g.upperVec hg)
        (profileOfFloatMat hg W hprof) := by
  have : Nonempty (Fin g.numVertices) := ⟨⟨0, hg.numVertices_pos⟩⟩
  rw [approxCNESearch_iff] at hw
  obtain ⟨_, _, hprof, hcon, hnoDev'⟩ := hw
  set W := decFloatMat.decode w
  set G := g.toStochasticGame hg
  set σ := profileOfFloatMat hg W hprof
  refine ⟨hprof, ⟨fun p σ_dev => ?_, fun p => ?_⟩⟩
  · obtain ⟨⟨πStar, hopt⟩, _, _, _, _⟩ := G.mdpValueFrom_bellman σ p
    have hdev_le_star : G.expectedPayoff (σ.update p σ_dev) p ≤
        G.expectedPayoff (σ.update p πStar.toStrategy) p := by
      rw [G.expectedPayoff_eq_init, G.expectedPayoff_eq_init, ← hopt G.init, G.mdpValueFrom_eq_iSup]
      refine le_ciSup (f := fun σ' : G.Strategy p => G.expectedPayoffFrom (σ.update p σ') p G.init)
        ⟨1, by rintro _ ⟨σ', rfl⟩; exact G.expectedPayoffFrom_le_one _ p _⟩ σ_dev
    let π : List ℕ := (List.range g.numVertices).map fun v =>
      if hv : v < g.numVertices then
        if g.owners.getD v none = some p.1 ∧ g.edges.getD v [] ≠ [] then
          (πStar.choice ⟨v, hv⟩).1
        else 0
      else 0
    have hπ_get : ∀ v : Fin g.numVertices, π.getD v.1 0 =
        if g.owners.getD v.1 none = some p.1 ∧ g.edges.getD v.1 [] ≠ [] then
          (πStar.choice v).1
        else 0 := fun v => by
      dsimp only [π]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range v.2]
      simp [v.2]
    have hvalid : ∀ v : Fin g.numVertices, g.owners.getD v.1 none = some p.1 →
        g.edges.getD v.1 [] ≠ [] →
        π.getD v.1 0 ∈ g.edges.getD v.1 [] ∧ π.getD v.1 0 < g.numVertices := by
      intro v ho hne
      rw [hπ_get v]
      simp only [ho, hne, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      have hGo : G.owner v = some p := (g.toStochasticGame_owner_some_iff hg v p).mpr ho
      have hne' : (G.edges v).Nonempty := by
        rw [g.toStochasticGame_edges hg v]
        exact (GameInstance.edgeFinset_nonempty_iff hg v).mpr hne
      have hmem := πStar.choice_mem v hGo hne'
      rw [g.toStochasticGame_edges hg v] at hmem
      exact ⟨(GameInstance.mem_edgeFinset g v _).mp hmem, (πStar.choice v).2⟩
    have hnot_prof : ¬ (2 * approxPayoffScaled (gamePrec g) g.numVertices (gameInduceMat g W)
        (gameIsTermList g) (gamePlayerPayoffs g p.1) g.init * g.eps.den +
        g.eps.num * 2 ^ (2 * gamePrec g) <
        2 * approxPayoffScaled (gamePrec g) g.numVertices (gameDevMat g W p.1 π)
        (gameIsTermList g) (gamePlayerPayoffs g p.1) g.init * g.eps.den) := by
      intro hlt
      apply hnoDev'
      refine ⟨g, W, p.1, π, rfl, ?_⟩
      rw [checkDevWitness_eq]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
      refine ⟨⟨⟨p.2, by simp [π]⟩, fun v hv => ?_⟩, hlt⟩
      split_ifs with hc
      · simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]
        have ho : g.owners.getD v none = some p.1 := hc.1
        have hne : g.edges.getD v [] ≠ [] := by
          intro hnil; have h2 := hc.2; rw [hnil] at h2; simp at h2
        obtain ⟨hmem, hltv⟩ := hvalid ⟨v, hv⟩ ho hne
        exact ⟨⟨π.getD v 0, hmem, rfl⟩, hltv⟩
      · simp only [decide_eq_true_eq]
        rw [hπ_get ⟨v, hv⟩]
        have hnot : ¬ (g.owners.getD v none = some p.1 ∧ g.edges.getD v [] ≠ []) := by
          rintro ⟨ho, hne⟩
          have hne_b : (!((g.edges.getD v []).isEmpty)) = true := by
            cases h : g.edges.getD v [] with
            | nil => exact absurd h hne
            | cons _ _ => rfl
          exact hc ⟨ho, hne_b⟩
        simp only [hnot, ↓reduceIte]
    have hbase := gameInduceMat_eval_close hg hε W hprof p
    have hdev_cl := gameDevMat_eval_close hg hε W hprof p π hvalid
    have hpure_eq :
        G.expectedPayoff (σ.update p (gamePureOfList hg p π hvalid).toStrategy) p =
        G.expectedPayoff (σ.update p πStar.toStrategy) p := by
      congr 2; ext v w
      simp only [StochasticGame.PureStrategy.toStrategy_dist]
      by_cases hc : G.owner v = some p ∧ (G.edges v).Nonempty
      · have hown := (g.toStochasticGame_owner_some_iff hg v p).mp hc.1
        have hne' : g.edges.getD v.1 [] ≠ [] := by
          rw [g.toStochasticGame_edges hg v] at hc
          exact (GameInstance.edgeFinset_nonempty_iff hg v).mp hc.2
        have hch : (gamePureOfList hg p π hvalid).choice v = πStar.choice v := by
          unfold gamePureOfList; dsimp only
          have hlt := (hvalid v hown hne').2
          simp only [hlt, ↓reduceDIte]
          apply Fin.ext
          change π.getD v.1 0 = (πStar.choice v).1
          rw [hπ_get v]
          simp only [hown, hne', ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        rw [hch]
      · split_ifs <;> tauto
    rw [hpure_eq] at hdev_cl
    set sB := approxPayoffScaled (gamePrec g) g.numVertices (gameInduceMat g W)
      (gameIsTermList g) (gamePlayerPayoffs g p.1) g.init
    set sD := approxPayoffScaled (gamePrec g) g.numVertices (gameDevMat g W p.1 π)
      (gameIsTermList g) (gamePlayerPayoffs g p.1) g.init
    have hSD_le : (sD : ℝ) / (2 : ℝ) ^ (2 * gamePrec g) ≤
        (sB : ℝ) / (2 : ℝ) ^ (2 * gamePrec g) + g.eps.val / 2 := by
      have hd : (0 : ℝ) < (g.eps.den : ℝ) := Nat.cast_pos.mpr hg.eps_den_pos
      have h2p : (0 : ℝ) < (2 : ℝ) ^ (2 * gamePrec g) := by positivity
      have hnat : 2 * sD * g.eps.den ≤ 2 * sB * g.eps.den + g.eps.num * 2 ^ (2 * gamePrec g) :=
        Nat.le_of_not_lt hnot_prof
      have hR : 2 * (sD : ℝ) * (g.eps.den : ℝ) ≤
          2 * (sB : ℝ) * (g.eps.den : ℝ) + (g.eps.num : ℝ) * (2 : ℝ) ^ (2 * gamePrec g) := by
        exact_mod_cast hnat
      rw [BinRat.val_eq_div]
      rw [show (sB : ℝ) / (2 : ℝ) ^ (2 * gamePrec g) + (g.eps.num : ℝ) / (g.eps.den : ℝ) / 2 =
        (2 * (sB : ℝ) * (g.eps.den : ℝ) + (g.eps.num : ℝ) * (2 : ℝ) ^ (2 * gamePrec g)) /
        (2 * (g.eps.den : ℝ) * (2 : ℝ) ^ (2 * gamePrec g)) by field_simp,
        div_le_div_iff₀ h2p (by positivity)]
      nlinarith only [hR, h2p]
    have hb := abs_lt.mp hbase
    have hd := abs_lt.mp hdev_cl
    linarith only [hdev_le_star, hSD_le, hb.1, hb.2, hd.1, hd.2, hε]
  · rw [checkConstraints_eq] at hcon
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hcon
    obtain ⟨hlo, hhi⟩ := hcon p.1 p.2
    have hbase := gameInduceMat_eval_close hg hε W hprof p
    have hb := abs_lt.mp hbase
    set sB := approxPayoffScaled (gamePrec g) g.numVertices (gameInduceMat g W)
      (gameIsTermList g) (gamePlayerPayoffs g p.1) g.init
    set x := g.lower.getD p.1 BinRat.zero
    set y := g.upper.getD p.1 BinRat.zero
    have hxd_pos : 0 < x.den := by
      have hp : p.1 < g.lower.length := by rw [hg.lower_len]; exact p.2
      have hmem : x ∈ g.lower := by
        dsimp only [x]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]; exact List.getElem_mem hp
      exact (hg.lower_valid _ hmem).1
    have hyd_pos : 0 < y.den := by
      have hp : p.1 < g.upper.length := by rw [hg.upper_len]; exact p.2
      have hmem : y ∈ g.upper := by
        dsimp only [y]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]; exact List.getElem_mem hp
      exact (hg.upper_valid _ hmem).1
    have hxdR : (0 : ℝ) < (x.den : ℝ) := Nat.cast_pos.mpr hxd_pos
    have hydR : (0 : ℝ) < (y.den : ℝ) := Nat.cast_pos.mpr hyd_pos
    have hedR : (0 : ℝ) < (g.eps.den : ℝ) := Nat.cast_pos.mpr hg.eps_den_pos
    have h2p : (0 : ℝ) < (2 : ℝ) ^ (2 * gamePrec g) := by positivity
    have hloR : x.val ≤ (sB : ℝ) / (2 : ℝ) ^ (2 * gamePrec g) + g.eps.val / 4 := by
      have hR : 4 * (x.num : ℝ) * (g.eps.den : ℝ) * (2 : ℝ) ^ (2 * gamePrec g) ≤
          4 * (sB : ℝ) * (x.den : ℝ) * (g.eps.den : ℝ) +
            (g.eps.num : ℝ) * (x.den : ℝ) * (2 : ℝ) ^ (2 * gamePrec g) := by exact_mod_cast hlo
      rw [BinRat.val_eq_div, BinRat.val_eq_div]
      rw [show (sB : ℝ) / (2 : ℝ) ^ (2 * gamePrec g) + (g.eps.num : ℝ) / (g.eps.den : ℝ) / 4 =
        (4 * (sB : ℝ) * (g.eps.den : ℝ) + (g.eps.num : ℝ) * (2 : ℝ) ^ (2 * gamePrec g)) /
        (4 * (g.eps.den : ℝ) * (2 : ℝ) ^ (2 * gamePrec g)) by field_simp,
        div_le_div_iff₀ hxdR (by positivity)]
      nlinarith only [hR]
    have hhiR : (sB : ℝ) / (2 : ℝ) ^ (2 * gamePrec g) ≤ y.val + g.eps.val / 4 := by
      have hR : 4 * (sB : ℝ) * (y.den : ℝ) * (g.eps.den : ℝ) ≤
          4 * (y.num : ℝ) * (g.eps.den : ℝ) * (2 : ℝ) ^ (2 * gamePrec g) +
            (g.eps.num : ℝ) * (y.den : ℝ) * (2 : ℝ) ^ (2 * gamePrec g) := by exact_mod_cast hhi
      rw [BinRat.val_eq_div, BinRat.val_eq_div]
      rw [show (y.num : ℝ) / (y.den : ℝ) + (g.eps.num : ℝ) / (g.eps.den : ℝ) / 4 =
        (4 * (y.num : ℝ) * (g.eps.den : ℝ) + (g.eps.num : ℝ) * (y.den : ℝ)) /
        (4 * (y.den : ℝ) * (g.eps.den : ℝ)) by field_simp,
        div_le_div_iff₀ h2p (by positivity)]
      nlinarith only [hR]
    dsimp only
    rw [g.lowerVec_apply hg p, upperVec_eq_getD_zero hg p]
    exact ⟨by linarith only [hloR, hb.1, hb.2, hε], by linarith only [hhiR, hb.1, hb.2, hε]⟩

/-- **Completeness of `approxCNESearch`**: every `yes`-instance of `approxConstrainedNEProblem`
(admitting an exact constrained stationary NE) has a witness `w` accepted by
`approxCNESearch g w`. -/
theorem approxCNESearch_complete {g : GameInstance} (hyes : g ∈ approxConstrainedNEProblem.yes) :
    ∃ w : List Bool, approxCNESearch g w := by
  obtain ⟨hg, hε, hex⟩ := hyes
  have : Nonempty (Fin g.numVertices) := ⟨⟨0, hg.numVertices_pos⟩⟩
  set G := g.toStochasticGame hg
  set L := (encGameInstance g).length
  have hτ := g.hasRationalBitSize hg
  have hL1 : 1 ≤ L := hτ.1
  have hnL : g.numVertices ≤ L := g.game_numVertices_le_encLen
  have hkL : g.numPlayers ≤ L := g.game_numPlayers_le_encLen
  have hepsL : g.eps.den.size ≤ L := g.game_eps_den_size_le_encLen
  have hℓ_ge : 1000 * Fintype.card (Fin g.numVertices) ^ 2 ≤ gamePrec g := by
    simp only [Fintype.card_fin]; rw [gamePrec_eq]; omega
  obtain ⟨σ', wMat, hεCNE, hfl⟩ := exists_succinct_floatingPoint_epsConstrainedNE G
    (g.lowerVec hg) (g.upperVec hg) L (gamePrec g) hτ hℓ_ge hex
  let W : FloatMat := (List.range g.numVertices).map fun v =>
    (List.range g.numVertices).map fun u =>
      if hv : v < g.numVertices then
        if hu : u < g.numVertices then
          if G.owner ⟨v, hv⟩ ≠ none ∧ ⟨u, hu⟩ ∈ G.edges ⟨v, hv⟩ then
            wMat ⟨v, hv⟩ ⟨u, hu⟩
          else ⟨0, 0⟩
        else ⟨0, 0⟩
      else ⟨0, 0⟩
  have hW_get : ∀ i j : Fin g.numVertices, matGet W i.1 j.1 =
      if G.owner i ≠ none ∧ j ∈ G.edges i then wMat i j else ⟨0, 0⟩ := fun i j => by
    rw [matGet_eq]; dsimp only [W]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.2,
      List.getElem?_range j.2, Option.map_some, Option.getD_some, i.2, j.2, ↓reduceDIte]
  have hW_len : (encFloatMat W).length ≤ approxCNEWitPoly.eval L := by
    have hL2 : L ≤ L ^ 2 := by
      calc L = L * 1 := (mul_one L).symm
        _ ≤ L * L := Nat.mul_le_mul_left L hL1
        _ = L ^ 2 := (sq L).symm
    have hL23 : L ^ 2 ≤ L ^ 3 := by
      calc L ^ 2 = L ^ 2 * 1 := (mul_one _).symm
        _ ≤ L ^ 2 * L := Nat.mul_le_mul_left _ hL1
        _ = L ^ 3 := by ring
    have hL13 : L ≤ L ^ 3 := hL2.trans hL23
    have h13 : 1 ≤ L ^ 3 := one_le_pow₀ hL1
    have h12 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
    have hℓ_le : gamePrec g ≤ 1011 * L ^ 2 := by
      rw [gamePrec_eq]
      have hn2 : g.numVertices ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left hnL 2
      omega
    have hm_le : G.numEdges ≤ g.numVertices ^ 2 := by
      simpa [Fintype.card_fin] using G.numEdges_le_card_sq
    have hmk_le : G.numEdges * Fintype.card (Fin g.numPlayers) ≤ L ^ 3 := by
      simp only [Fintype.card_fin]
      calc G.numEdges * g.numPlayers ≤ g.numVertices ^ 2 * g.numPlayers :=
            Nat.mul_le_mul_right _ hm_le
        _ ≤ L ^ 2 * L := Nat.mul_le_mul (Nat.pow_le_pow_left hnL 2) hkL
        _ = L ^ 3 := by ring
    have hent_len : ∀ r ∈ W, ∀ x ∈ r, (encFloatNum x).length ≤ 3224 * L ^ 3 := by
      intro r hr x hx
      dsimp only [W] at hr
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      have hv' : v < g.numVertices := List.mem_range.mp hv
      have hu' : u < g.numVertices := List.mem_range.mp hu
      simp only [hv', hu', ↓reduceDIte]
      split_ifs with hc
      · cases ho : G.owner ⟨v, hv'⟩ with
        | none => exact absurd ho hc.1
        | some i =>
          have hne : (G.edges ⟨v, hv'⟩).Nonempty := ⟨⟨u, hu'⟩, hc.2⟩
          obtain ⟨hprec, hexp⟩ := (hfl i ⟨v, hv'⟩ ho hne).2.1 ⟨u, hu'⟩ hc.2
          rw [length_encFloatNum]
          have hm_sz : (wMat ⟨v, hv'⟩ ⟨u, hu'⟩).mantissa.size ≤ gamePrec g := Nat.size_le.mpr hprec
          have hE_lt : (wMat ⟨v, hv'⟩ ⟨u, hu'⟩).exp.natAbs < 2 ^ (1200 * L ^ 3) := by
            have hL_lt : L < 2 ^ L := Nat.lt_two_pow_self
            have hℓ_lt : gamePrec g < 2 ^ gamePrec g := Nat.lt_two_pow_self
            have h1 : L * 2 ^ (80 * (G.numEdges * Fintype.card (Fin g.numPlayers) + 1)) <
                2 ^ (L + 80 * (L ^ 3 + 1)) := by
              calc L * 2 ^ (80 * (G.numEdges * Fintype.card (Fin g.numPlayers) + 1))
                  < 2 ^ L * 2 ^ (80 * (G.numEdges * Fintype.card (Fin g.numPlayers) + 1)) :=
                    Nat.mul_lt_mul_of_pos_right hL_lt (Nat.two_pow_pos _)
                _ ≤ 2 ^ L * 2 ^ (80 * (L ^ 3 + 1)) :=
                    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
                _ = 2 ^ (L + 80 * (L ^ 3 + 1)) := (pow_add 2 _ _).symm
            have hA : L + 80 * (L ^ 3 + 1) ≤ 1200 * L ^ 3 - 1 := by omega
            have hB : gamePrec g ≤ 1200 * L ^ 3 - 1 := by
              have h1011 : 1011 * L ^ 2 ≤ 1011 * L ^ 3 := Nat.mul_le_mul_left 1011 hL23
              omega
            have h1' : L * 2 ^ (80 * (G.numEdges * Fintype.card (Fin g.numPlayers) + 1)) <
                2 ^ (1200 * L ^ 3 - 1) :=
              h1.trans_le (Nat.pow_le_pow_right (by omega) hA)
            have h2' : gamePrec g < 2 ^ (1200 * L ^ 3 - 1) :=
              hℓ_lt.trans_le (Nat.pow_le_pow_right (by omega) hB)
            calc (wMat ⟨v, hv'⟩ ⟨u, hu'⟩).exp.natAbs
                ≤ L * 2 ^ (80 * (G.numEdges * Fintype.card (Fin g.numPlayers) + 1)) + gamePrec g :=
                  hexp
              _ < 2 ^ (1200 * L ^ 3 - 1) + 2 ^ (1200 * L ^ 3 - 1) := Nat.add_lt_add h1' h2'
              _ = 2 ^ (1200 * L ^ 3) := by rw [← two_mul, ← pow_succ']; congr 1; omega
          have he_sz : (wMat ⟨v, hv'⟩ ⟨u, hu'⟩).exp.natAbs.size ≤ 1200 * L ^ 3 :=
            Nat.size_le.mpr hE_lt
          have h2022 : 2 * (1011 * L ^ 2) ≤ 2022 * L ^ 3 := by
            have := Nat.mul_le_mul_left 2022 hL23; omega
          omega
      · rw [length_encFloatNum]; simp; omega
    have hrow_len : ∀ r ∈ W, (encList encFloatNum r).length ≤ 6449 * L ^ 4 := by
      intro r hr
      have hrl : r.length = g.numVertices := by
        dsimp only [W] at hr; obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr; simp
      have h := length_encList_le_of_forall encFloatNum (hent_len r hr)
      rw [hrl] at h
      have h1 : g.numVertices * (2 * (3224 * L ^ 3) + 1) ≤ L * (2 * (3224 * L ^ 3) + 1) :=
        Nat.mul_le_mul_right _ hnL
      have hL4 : L ≤ L ^ 4 := by
        calc L = L * 1 := (mul_one L).symm
          _ ≤ L * L ^ 3 := Nat.mul_le_mul_left L h13
          _ = L ^ 4 := by ring
      calc (encList encFloatNum r).length ≤ L * (2 * (3224 * L ^ 3) + 1) := h.trans h1
        _ = 6448 * L ^ 4 + L := by ring
        _ ≤ 6449 * L ^ 4 := by omega
    have hmat := length_encList_le_of_forall (encList encFloatNum) hrow_len
    have hWl : W.length = g.numVertices := by simp [W]
    rw [hWl] at hmat
    have h1 : g.numVertices * (2 * (6449 * L ^ 4) + 1) ≤ L * (2 * (6449 * L ^ 4) + 1) :=
      Nat.mul_le_mul_right _ hnL
    have hL5 : L ≤ L ^ 5 := by
      calc L = L * 1 := (mul_one L).symm
        _ ≤ L * L ^ 4 := Nat.mul_le_mul_left L (one_le_pow₀ hL1)
        _ = L ^ 5 := by ring
    rw [approxCNEWitPoly_eval]
    calc (encFloatMat W).length ≤ L * (2 * (6449 * L ^ 4) + 1) := hmat.trans h1
      _ = 12898 * L ^ 5 + L := by ring
      _ ≤ 13000 * L ^ 5 + 100 := by omega
  have hprof : checkProfile g W = true := by
    rw [checkProfile_eq]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    refine ⟨⟨⟨by simp [W], fun r hr => ?_⟩, fun v hv w hw => ?_⟩, fun v hv => ?_⟩
    · dsimp only [W] at hr; obtain ⟨i, -, rfl⟩ := List.mem_map.mp hr; simp
    · rw [hW_get ⟨v, hv⟩ ⟨w, hw⟩]
      split_ifs with hc
      · cases ho : G.owner ⟨v, hv⟩ with
        | none => exact absurd ho hc.1
        | some i =>
          exact Nat.size_le.mpr ((hfl i ⟨v, hv⟩ ho ⟨⟨w, hw⟩, hc.2⟩).2.1 ⟨w, hw⟩ hc.2).1
      · simp
    · split_ifs with hskip
      · rfl
      · simp only [Bool.or_eq_true, decide_eq_true_eq, List.isEmpty_iff, not_or] at hskip
        have hown : g.owners.getD v none ≠ none := hskip.1
        have hne' : g.edges.getD v [] ≠ [] := hskip.2
        have hne : (G.edges ⟨v, hv⟩).Nonempty := by
          rw [g.toStochasticGame_edges hg ⟨v, hv⟩]
          exact (GameInstance.edgeFinset_nonempty_iff hg ⟨v, hv⟩).mpr hne'
        have hGo_ne : G.owner ⟨v, hv⟩ ≠ none := by
          intro h0; exact hown ((g.toStochasticGame_owner_none_iff hg ⟨v, hv⟩).mp h0)
        cases ho : G.owner ⟨v, hv⟩ with
        | none => exact absurd ho hGo_ne
        | some i =>
          have hpos_sum := (hfl i ⟨v, hv⟩ ho hne).2.2.1
          obtain ⟨u, humem, hupos⟩ : ∃ u ∈ G.edges ⟨v, hv⟩, 0 < (wMat ⟨v, hv⟩ u).val := by
            by_contra hall
            push Not at hall
            have h0 : ∑ u ∈ G.edges ⟨v, hv⟩, (wMat ⟨v, hv⟩ u).val ≤ 0 :=
              Finset.sum_nonpos fun u hu => hall u hu
            linarith
          simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range,
            Bool.or_eq_true, decide_eq_true_eq]
          refine ⟨⟨u.1, u.2, ⟨u.1, ?_, rfl⟩, ?_⟩, fun w hw => ?_⟩
          · rw [g.toStochasticGame_edges hg ⟨v, hv⟩] at humem
            exact (GameInstance.mem_edgeFinset g ⟨v, hv⟩ u).mp humem
          · rw [hW_get ⟨v, hv⟩ u]; simp only [hGo_ne, humem, ne_eq, not_false_eq_true, and_self,
              ↓reduceIte]
            exact (FloatNum.val_pos_iff _).mp hupos
          · by_cases hwmem : (⟨w, hw⟩ : Fin g.numVertices) ∈ G.edges ⟨v, hv⟩
            · left
              rw [g.toStochasticGame_edges hg ⟨v, hv⟩] at hwmem
              exact ⟨w, (GameInstance.mem_edgeFinset g ⟨v, hv⟩ ⟨w, hw⟩).mp hwmem, rfl⟩
            · right
              rw [hW_get ⟨v, hv⟩ ⟨w, hw⟩]
              have hnot : ¬ (G.owner ⟨v, hv⟩ ≠ none ∧
                  (⟨w, hw⟩ : Fin g.numVertices) ∈ G.edges ⟨v, hv⟩) :=
                fun hc => hwmem hc.2
              simp only [hnot, ↓reduceIte]
  set σ := profileOfFloatMat hg W hprof
  have hdist_owned : ∀ (i : Fin g.numPlayers) (v w : Fin g.numVertices),
      G.owner v = some i → (G.edges v).Nonempty →
      (σ i).dist v w = (σ' i).dist v w := by
    intro i v w ho hne
    change (if G.owner v = some i ∧ (G.edges v).Nonempty then _ else 0) = (σ' i).dist v w
    simp only [ho, hne, and_self, ↓reduceIte]
    by_cases hw : w ∈ G.edges v
    · have hGo_ne : G.owner v ≠ none := by rw [ho]; exact Option.some_ne_none _
      have hnum : (matGet W v.1 w.1).val = (wMat v w).val := by
        rw [hW_get v w]; simp only [hGo_ne, hw, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      have hden : ∑ z ∈ g.edgeFinset v, (matGet W v.1 z.1).val =
          ∑ z ∈ G.edges v, (wMat v z).val := by
        rw [g.toStochasticGame_edges hg v]
        exact Finset.sum_congr rfl fun z hz => by
          rw [hW_get v z]
          have hz' : z ∈ G.edges v := by rwa [g.toStochasticGame_edges hg v]
          simp only [hGo_ne, hz', ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      rw [hnum, hden]
      exact ((hfl i v ho hne).2.2.2 w hw).symm
    · rw [hW_get v w]
      have hnot : ¬ (G.owner v ≠ none ∧ w ∈ G.edges v) := fun h => hw h.2
      simp only [hnot, ↓reduceIte, FloatNum.val_zero_mantissa, zero_div]
      exact ((σ' i).support_subset v w hw).symm
  have htm_eq : G.transitionMatrix σ = G.transitionMatrix σ' := by
    funext v w
    by_cases ht : G.edges v = ∅
    · rw [G.transitionMatrix_terminal σ ht w, G.transitionMatrix_terminal σ' ht w]
    · have hne : (G.edges v).Nonempty := Finset.nonempty_iff_ne_empty.mpr ht
      cases ho : G.owner v with
      | none =>
        rw [G.transitionMatrix_stochastic σ hne ho w, G.transitionMatrix_stochastic σ' hne ho w]
      | some i =>
        rw [G.transitionMatrix_player σ hne ho w, G.transitionMatrix_player σ' hne ho w]
        exact hdist_owned i v w ho hne
  have hexp_eq : ∀ p : Fin g.numPlayers, G.expectedPayoff σ p = G.expectedPayoff σ' p := fun p => by
    rw [G.expectedPayoff_eq_init, G.expectedPayoff_eq_init,
      G.expectedPayoffFrom_eq_expectedReward, G.expectedPayoffFrom_eq_expectedReward, htm_eq]
  have htm_upd_eq : ∀ (p : Fin g.numPlayers) (σ_dev : G.Strategy p),
      G.transitionMatrix (σ.update p σ_dev) = G.transitionMatrix (σ'.update p σ_dev) := by
    intro p σ_dev; funext v w
    by_cases ht : G.edges v = ∅
    · rw [G.transitionMatrix_terminal _ ht w, G.transitionMatrix_terminal _ ht w]
    · have hne : (G.edges v).Nonempty := Finset.nonempty_iff_ne_empty.mpr ht
      cases ho : G.owner v with
      | none =>
        rw [G.transitionMatrix_stochastic _ hne ho w, G.transitionMatrix_stochastic _ hne ho w]
      | some i =>
        rw [G.transitionMatrix_player _ hne ho w, G.transitionMatrix_player _ hne ho w]
        by_cases hip : i = p
        · subst hip
          rw [StochasticGame.StrategyProfile.update_self,
            StochasticGame.StrategyProfile.update_self]
        · rw [StochasticGame.StrategyProfile.update_of_ne σ hip,
            StochasticGame.StrategyProfile.update_of_ne σ' hip]
          exact hdist_owned i v w ho hne
  have hexp_upd_eq : ∀ (p : Fin g.numPlayers) (σ_dev : G.Strategy p),
      G.expectedPayoff (σ.update p σ_dev) p = G.expectedPayoff (σ'.update p σ_dev) p := by
    intro p σ_dev
    rw [G.expectedPayoff_eq_init, G.expectedPayoff_eq_init,
      G.expectedPayoffFrom_eq_expectedReward, G.expectedPayoffFrom_eq_expectedReward,
      htm_upd_eq p σ_dev]
  have h32_lt : 32 * (Fintype.card (Fin g.numVertices) : ℝ) ^ 2 *
      (2 : ℝ) ^ (-(gamePrec g : ℤ)) < g.eps.val / 1024 := by
    simp only [Fintype.card_fin]
    have hn1 : 1 ≤ g.numVertices := hg.numVertices_pos
    have hℓ_ge' : 1000 * g.numVertices ^ 2 + (g.eps.den.size + 10) ≤ gamePrec g := by
      rw [gamePrec_eq]; omega
    have hlt_half := eightyThree_mul_pow_five_lt_half hn1 hℓ_ge'
    have hnR : (1 : ℝ) ≤ (g.numVertices : ℝ) := by exact_mod_cast hn1
    have hn25 : (g.numVertices : ℝ) ^ 2 ≤ (g.numVertices : ℝ) ^ 5 := by
      calc (g.numVertices : ℝ) ^ 2 = (g.numVertices : ℝ) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (g.numVertices : ℝ) ^ 2 * (g.numVertices : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ hnR) (sq_nonneg _)
        _ = (g.numVertices : ℝ) ^ 5 := by ring
    have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(gamePrec g : ℤ)) := (zpow_pos (by norm_num) _).le
    have h32_le : 32 * (g.numVertices : ℝ) ^ 2 * (2 : ℝ) ^ (-(gamePrec g : ℤ)) ≤
        83 * (g.numVertices : ℝ) ^ 5 * (2 : ℝ) ^ (-(gamePrec g : ℤ)) := by
      nlinarith only [hn25, h2nn]
    have heps_gt : (2 : ℝ) ^ (-(g.eps.den.size : ℤ)) < g.eps.val := by
      rw [BinRat.val_eq_div]
      have hnum1 : (1 : ℝ) ≤ (g.eps.num : ℝ) := by exact_mod_cast eps_num_pos_of_val_pos hε
      have hden_lt : (g.eps.den : ℝ) < (2 : ℝ) ^ g.eps.den.size := by
        exact_mod_cast Nat.lt_size_self g.eps.den
      have hd_pos : (0 : ℝ) < (g.eps.den : ℝ) := Nat.cast_pos.mpr hg.eps_den_pos
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ g.eps.den.size := by positivity
      rw [zpow_neg, zpow_natCast, inv_eq_one_div, div_lt_div_iff₀ h2pos hd_pos]
      nlinarith only [hnum1, hden_lt, hd_pos, h2pos]
    have hpow_2048 : (2 : ℝ) ^ (-(((g.eps.den.size + 10) + 1 : ℕ) : ℤ)) =
        (2 : ℝ) ^ (-(g.eps.den.size : ℤ)) / 2048 := by
      have h1 : (2 : ℝ) ^ (-(((g.eps.den.size + 10) + 1 : ℕ) : ℤ)) =
          (2 : ℝ) ^ (-(g.eps.den.size : ℤ)) * (2 : ℝ) ^ (-11 : ℤ) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
      rw [h1]; norm_num; ring
    linarith only [h32_le, hlt_half, heps_gt, hpow_2048, hε]
  have hcon : checkConstraints g W = true := by
    rw [checkConstraints_eq]
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    intro p hp
    let pf : Fin g.numPlayers := ⟨p, hp⟩
    have hbase := gameInduceMat_eval_close hg hε W hprof pf
    have hb := abs_lt.mp hbase
    have hc := hεCNE.2 pf
    dsimp only at hc
    rw [← hexp_eq pf, g.lowerVec_apply hg pf, upperVec_eq_getD_zero hg pf] at hc
    set sB := approxPayoffScaled (gamePrec g) g.numVertices (gameInduceMat g W) (gameIsTermList g)
      (gamePlayerPayoffs g p) g.init
    set x := g.lower.getD p BinRat.zero
    set y := g.upper.getD p BinRat.zero
    have hxd_pos : 0 < x.den := by
      have hpl : p < g.lower.length := by rw [hg.lower_len]; exact hp
      have hmem : x ∈ g.lower := by
        dsimp only [x]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpl]; exact List.getElem_mem hpl
      exact (hg.lower_valid _ hmem).1
    have hyd_pos : 0 < y.den := by
      have hpu : p < g.upper.length := by rw [hg.upper_len]; exact hp
      have hmem : y ∈ g.upper := by
        dsimp only [y]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpu]; exact List.getElem_mem hpu
      exact (hg.upper_valid _ hmem).1
    have hxdR : (0 : ℝ) < (x.den : ℝ) := Nat.cast_pos.mpr hxd_pos
    have hydR : (0 : ℝ) < (y.den : ℝ) := Nat.cast_pos.mpr hyd_pos
    have hedR : (0 : ℝ) < (g.eps.den : ℝ) := Nat.cast_pos.mpr hg.eps_den_pos
    have h2p : (0 : ℝ) < (2 : ℝ) ^ (2 * gamePrec g) := by positivity
    have hloR : x.val ≤ (sB : ℝ) / (2 : ℝ) ^ (2 * gamePrec g) + g.eps.val / 4 := by
      linarith only [hc.1, hb.1, hb.2, h32_lt, hε]
    have hhiR : (sB : ℝ) / (2 : ℝ) ^ (2 * gamePrec g) ≤ y.val + g.eps.val / 4 := by
      linarith only [hc.2, hb.1, hb.2, h32_lt, hε]
    constructor
    · rw [BinRat.val_eq_div, BinRat.val_eq_div] at hloR
      rw [show (sB : ℝ) / (2 : ℝ) ^ (2 * gamePrec g) + (g.eps.num : ℝ) / (g.eps.den : ℝ) / 4 =
        (4 * (sB : ℝ) * (g.eps.den : ℝ) + (g.eps.num : ℝ) * (2 : ℝ) ^ (2 * gamePrec g)) /
        (4 * (g.eps.den : ℝ) * (2 : ℝ) ^ (2 * gamePrec g)) by field_simp,
        div_le_div_iff₀ hxdR (by positivity)] at hloR
      have hcast : 4 * (x.num : ℝ) * (g.eps.den : ℝ) * (2 : ℝ) ^ (2 * gamePrec g) ≤
          4 * (sB : ℝ) * (x.den : ℝ) * (g.eps.den : ℝ) +
            (g.eps.num : ℝ) * (x.den : ℝ) * (2 : ℝ) ^ (2 * gamePrec g) := by
        nlinarith only [hloR]
      exact_mod_cast hcast
    · rw [BinRat.val_eq_div, BinRat.val_eq_div] at hhiR
      rw [show (y.num : ℝ) / (y.den : ℝ) + (g.eps.num : ℝ) / (g.eps.den : ℝ) / 4 =
        (4 * (y.num : ℝ) * (g.eps.den : ℝ) + (g.eps.num : ℝ) * (y.den : ℝ)) /
        (4 * (y.den : ℝ) * (g.eps.den : ℝ)) by field_simp,
        div_le_div_iff₀ h2p (by positivity)] at hhiR
      have hcast : 4 * (sB : ℝ) * (y.den : ℝ) * (g.eps.den : ℝ) ≤
          4 * (y.num : ℝ) * (g.eps.den : ℝ) * (2 : ℝ) ^ (2 * gamePrec g) +
            (g.eps.num : ℝ) * (y.den : ℝ) * (2 : ℝ) ^ (2 * gamePrec g) := by
        nlinarith only [hhiR]
      exact_mod_cast hcast
  have hnoDev : encDevQuery (g, W) ∉ devOracle := by
    rintro ⟨g', W', p, π, heq, hdev⟩
    have hpair := encDevQuery.injective heq
    have hg_eq : g' = g := (congrArg Prod.fst hpair).symm
    have hW_eq : W' = W := (congrArg Prod.snd hpair).symm
    rw [hg_eq, hW_eq] at hdev
    rw [checkDevWitness_eq] at hdev
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hdev
    obtain ⟨⟨⟨hp, _⟩, hchoices⟩, hprof_lt⟩ := hdev
    let pf : Fin g.numPlayers := ⟨p, hp⟩
    have hvalid : ∀ v : Fin g.numVertices, g.owners.getD v.1 none = some p →
        g.edges.getD v.1 [] ≠ [] →
        π.getD v.1 0 ∈ g.edges.getD v.1 [] ∧ π.getD v.1 0 < g.numVertices := by
      intro v ho hne
      have hcv := hchoices v.1 v.2
      have hne_b : (!((g.edges.getD v.1 []).isEmpty)) = true := by
        cases h : g.edges.getD v.1 [] with
        | nil => exact absurd h hne
        | cons _ _ => rfl
      simp only [ho, hne_b, and_self, ↓reduceIte, Bool.and_eq_true, List.any_eq_true,
        decide_eq_true_eq] at hcv
      obtain ⟨⟨u, humem, hueq⟩, hlt⟩ := hcv
      exact ⟨hueq ▸ humem, hlt⟩
    have hbase := gameInduceMat_eval_close hg hε W hprof pf
    have hdev_cl := gameDevMat_eval_close hg hε W hprof pf π hvalid
    have hNE := hεCNE.1 pf (gamePureOfList hg pf π hvalid).toStrategy
    rw [← hexp_eq pf, ← hexp_upd_eq pf] at hNE
    set sB := approxPayoffScaled (gamePrec g) g.numVertices (gameInduceMat g W) (gameIsTermList g)
      (gamePlayerPayoffs g p) g.init
    set sD := approxPayoffScaled (gamePrec g) g.numVertices (gameDevMat g W p π) (gameIsTermList g)
      (gamePlayerPayoffs g p) g.init
    have hSD_gt : (sB : ℝ) / (2 : ℝ) ^ (2 * gamePrec g) + g.eps.val / 2 <
        (sD : ℝ) / (2 : ℝ) ^ (2 * gamePrec g) := by
      have hedR : (0 : ℝ) < (g.eps.den : ℝ) := Nat.cast_pos.mpr hg.eps_den_pos
      have h2p : (0 : ℝ) < (2 : ℝ) ^ (2 * gamePrec g) := by positivity
      have hR : 2 * (sB : ℝ) * (g.eps.den : ℝ) + (g.eps.num : ℝ) * (2 : ℝ) ^ (2 * gamePrec g) <
          2 * (sD : ℝ) * (g.eps.den : ℝ) := by exact_mod_cast hprof_lt
      rw [BinRat.val_eq_div]
      rw [show (sB : ℝ) / (2 : ℝ) ^ (2 * gamePrec g) + (g.eps.num : ℝ) / (g.eps.den : ℝ) / 2 =
        (2 * (sB : ℝ) * (g.eps.den : ℝ) + (g.eps.num : ℝ) * (2 : ℝ) ^ (2 * gamePrec g)) /
        (2 * (g.eps.den : ℝ) * (2 : ℝ) ^ (2 * gamePrec g)) by field_simp,
        div_lt_div_iff₀ (by positivity) h2p]
      nlinarith only [hR, h2p]
    have hb := abs_lt.mp hbase
    have hd := abs_lt.mp hdev_cl
    linarith only [hNE, hSD_gt, hb.1, hb.2, hd.1, hd.2, h32_lt, hε]
  refine ⟨encFloatMat W, (approxCNESearch_iff g (encFloatMat W)).mpr ?_⟩
  dsimp only [L] at hW_len
  rw [decFloatMat.decode_enc]
  exact ⟨hW_len, rfl, hprof, hcon, hnoDev⟩

/-! ### Main Upper Bound Theorems (`thm:np-np-upper-bound`) -/

/-- **Functional `FNP^NP` upper bound (`thm:np-np-upper-bound`, `main.tex:577-580, 849-874`)**:
`approxCNESearch` belongs to `FNP^{devOracle}` where `devOracle ∈ NP`, is sound on all well-formed
games with `0 < g.eps.val` (every witness decodes to a genuine `ε`-constrained stationary NE), and
is complete on all `yes`-instances of `approxConstrainedNEProblem`. -/
theorem approxConstrainedNE_mem_FNPWithOracle :
    devOracle ∈ NP encBits ∧
    approxCNESearch ∈ FNPWithOracle devOracle encGameInstance ∧
    (∀ {g : GameInstance} (hg : g.WellFormed) (_hε : 0 < g.eps.val) {w : List Bool},
      approxCNESearch g w →
      ∃ hprof : checkProfile g (decFloatMat.decode w) = true,
        (g.toStochasticGame hg).IsEpsConstrainedNashEquilibrium g.eps.val
          (g.lowerVec hg) (g.upperVec hg)
          (profileOfFloatMat hg (decFloatMat.decode w) hprof)) ∧
    (∀ {g : GameInstance}, g ∈ approxConstrainedNEProblem.yes → ∃ w, approxCNESearch g w) := by
  refine ⟨devOracle_mem_NP, ⟨⟨approxCNEWitPoly, fun g w h => ?_⟩, verifyApproxCNE,
    computableInPolyTimeWithOracle_verifyApproxCNE, fun _ _ => Iff.rfl⟩,
    fun {_} hg hε {_} hw => approxCNESearch_sound hg hε hw,
    fun hyes => approxCNESearch_complete hyes⟩
  exact ((approxCNESearch_iff g w).mp h).1

/-- **Decision `NP^NP` upper bound (`thm:np-np-upper-bound`, `main.tex:577-580, 849-874`)**:
The approximate constrained stationary Nash equilibrium promise problem
`approxConstrainedNEProblem` belongs to `promise-NP^{devOracle}` with `devOracle ∈ NP`. -/
theorem approxConstrainedNE_mem_PromiseNPWithOracle :
    devOracle ∈ NP encBits ∧
    approxConstrainedNEProblem ∈ promiseClass (NPWithOracle devOracle encGameInstance) := by
  refine ⟨devOracle_mem_NP, searchDomain approxCNESearch,
    searchDomain_mem_NPWithOracle approxConstrainedNE_mem_FNPWithOracle.2.1, ?_, ?_⟩
  · intro g hyes
    exact approxCNESearch_complete hyes
  · refine Set.disjoint_left.mpr fun g ⟨w, hw⟩ ⟨hg, hε, hno⟩ => ?_
    obtain ⟨hprof, hεCNE⟩ := approxCNESearch_sound hg hε hw
    exact hno (profileOfFloatMat hg (decFloatMat.decode w) hprof) hεCNE

end Papers.arxiv_2508_15356
