module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumou Fei, Dor Minzer, Shuo Wang,
   "Multi-Pass Streaming Lower Bounds for Approximating Max-Cut", arXiv:2503.23404,
   https://arxiv.org/abs/2503.23404. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23404.GlobalRectangle
public import Papers.arxiv_2503_23404.LowCycleProbability
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analysis of Global Protocols and Communication Lower Bound for DIHP

This module formalizes Lemma 2.12 and Theorem 1.5 of *Multi-Pass Streaming Lower Bounds for
Approximating Max-Cut* (`arXiv:2503.23404`, `structure_vs_randomness.tex:311-467`,
`introduction.tex:178-180`):

* **Lemma 2.12** (`analysis_of_global_protocols`, `lem:analysis_of_global_protocols`): any
  `GlobalProtocol` for `DIHP(n, α, K)` with at most `10⁻¹⁰ n^{1/3} / K²` rounds has advantage
  strictly less than `0.1`.
* **Theorem 1.5** (`dihp_communication_lower_bound_det`, `dihp_communication_lower_bound`,
  `thm:main`): any deterministic or public-coin NIH protocol for `DIHP(n, α, K)` achieving
  advantage at least `0.1` requires more than `10⁻¹⁰ n^{1/3} / K²` bits of communication.
-/

public section

namespace Papers.arxiv_2503_23404

open Finset
open scoped BigOperators

/-! ### Lemma 2.12 and Theorem 1.5 (`structure_vs_randomness.tex:313-467`) -/

section GlobalProtocolBound

/-- Elementary exponential bound: `exp (11 / 10000) - 1 ≤ 0.01`. -/
private theorem exp_eleven_ten_thousandths_sub_one_le :
    Real.exp (11 / 10000 : ℝ) - 1 ≤ (1 / 100 : ℝ) := by
  have h1 : (1 : ℝ) - 11 / 10000 ≤ Real.exp (-(11 / 10000 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(11 / 10000 : ℝ))]
  rw [Real.exp_neg] at h1
  have hexp_pos : 0 < Real.exp (11 / 10000 : ℝ) := Real.exp_pos _
  have hmul : (1 - 11 / 10000 : ℝ) * Real.exp (11 / 10000 : ℝ) ≤ 1 := by
    calc (1 - 11 / 10000 : ℝ) * Real.exp (11 / 10000 : ℝ)
        ≤ (Real.exp (11 / 10000 : ℝ))⁻¹ * Real.exp (11 / 10000 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 hexp_pos.le
      _ = 1 := inv_mul_cancel₀ hexp_pos.ne'
  linarith

/-- **Lemma 2.12** (`structure_vs_randomness.tex:313-458`, `lem:analysis_of_global_protocols`):
for every `α > 0` and `K ≥ 1`, there exists `N₀` such that for all `n ≥ N₀` and `m` with
`(α/2) n ≤ m` and `10⁷ m ≤ n`, every `GlobalProtocol` starting from `(0, Ω^K)` with at most
`10⁻¹⁰ n^{1/3} / K²` rounds satisfies `globalAdv (distYes n m K) (distNo n m K) gp < 0.1`. -/
theorem analysis_of_global_protocols {α : ℝ} (hα0 : 0 < α) {K : ℕ} (hK : 1 ≤ K) :
    ∃ N₀ : ℕ, ∀ (n m : ℕ), N₀ ≤ n →
      (α / 2) * (n : ℝ) ≤ (m : ℝ) → 10 ^ 7 * m ≤ n →
      ∀ [Nonempty (LabeledMatching (Fin n) m)]
        [Nonempty {M : Finset (Edge (Fin n)) // M ∈ matchings (Fin n) m}]
        (gp : GlobalProtocol (Fin n) m K (fun _ => zeroConstraint (Fin n)) (fun _ => univ)),
        (gp.rounds : ℝ) ≤ 10 ^ (-(10 : ℤ)) * (n : ℝ) ^ (1 / 3 : ℝ) / (K : ℝ) ^ 2 →
        globalAdv (distYes n m K) (distNo n m K) gp < (1 / 10 : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  set γ : ℝ := (10 : ℝ) ^ (-(7 : ℤ)) / (K : ℝ) ^ 2
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ < 1 / 10 := by
    have hK2 : (1 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
    have h1 : γ ≤ (10 : ℝ) ^ (-(7 : ℤ)) := div_le_self (by positivity) hK2
    have h2 : (10 : ℝ) ^ (-(7 : ℤ)) < 1 / 10 := by norm_num
    exact h1.trans_lt h2
  obtain ⟨N₁, hN₁⟩ := discrepancy_bound hα0 hK hγ0 hγ1 hγ0 hγ1 (ε := (1 / 10000 : ℝ)) (by norm_num)
  refine ⟨max N₁ 6, fun n m hn hm_lb hnm _ _ gp hrounds => ?_⟩
  classical
  have hn6 : 6 ≤ n := le_trans (le_max_right _ _) hn
  have hnN₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hmn : 2 * m ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hm_alpha0 : (m : ℝ) ≤ (10 : ℝ) ^ (-(7 : ℤ)) * (n : ℝ) := by
    have hnmR : (10 ^ 7 : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnm
    have : (10 : ℝ) ^ (-(7 : ℤ)) = (10 ^ 7 : ℝ)⁻¹ := by norm_num
    rw [this]; linarith
  -- Potential threshold `T = γ n^{1/3} = 10⁻⁷ n^{1/3} / K²`
  set T : ℝ := γ * (n : ℝ) ^ (1 / 3 : ℝ)
  have hT_pos : 0 < T := mul_pos hγ0 (Real.rpow_pos_of_pos hn_pos _)
  -- Helper: `Dno(rectSet R) = |rectSet R| / |Ω|^K`
  have hDno_eval (S : Finset (Fin K → LabeledMatching (Fin n) m)) :
      ((distNo n m K).toOuterMeasure (S : Set _)).toReal =
        (S.card : ℝ) / ((Fintype.card (LabeledMatching (Fin n) m) : ℝ) ^ K) := by
    rw [distNo_eq, PMF.toOuterMeasure_apply_finset]
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, sum_const, nsmul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, div_eq_mul_inv]
  have hrect_univ : rectSet (fun _ : Fin K => (univ : Finset (LabeledMatching (Fin n) m))) =
    univ := by
    ext y; simp
  have hroot_card :
      ((rectSet (fun _ : Fin K => (univ : Finset (LabeledMatching (Fin n) m)))).card : ℝ) =
      (Fintype.card (LabeledMatching (Fin n) m) : ℝ) ^ K := by
    rw [hrect_univ, card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have hroot_pot : potential (fun _ : Fin K => zeroConstraint (Fin n))
      (fun _ : Fin K => (univ : Finset (LabeledMatching (Fin n) m))) = 0 := by
    rw [potential_eq]
    refine sum_eq_zero fun i _ => ?_
    rw [supp_zeroConstraint, card_empty, Nat.cast_zero, zero_add, restrictedSpace_zeroConstraint,
      div_self (Nat.cast_pos.mpr Fintype.card_pos).ne', Real.logb_one]
  -- Partition `gp.leaves` into `R1`, `R21 = R2 \ R1`, `R3`
  let p1 (L : GlobalLeaf (Fin n) m K) : Bool := decide (T ≤ potential L.zeta L.rect)
  let p2 (L : GlobalLeaf (Fin n) m K) : Bool := decide (hasBadRestriction L.zeta)
  let R1 := gp.leaves.filter fun L => p1 L
  let R21 := gp.leaves.filter fun L => !p1 L && p2 L
  let R3 := gp.leaves.filter fun L => !p1 L && !p2 L
  -- (1) Bound on `R1` via Markov's inequality on `weighted_potential_le`
  have hR1_le : (R1.map fun L =>
      ((distNo n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal).sum ≤ (1 / 100 : ℝ) := by
    have hw := weighted_potential_le gp
    rw [hroot_pot, zero_add] at hw
    have hrew : (gp.leaves.map fun L =>
          (((rectSet L.rect).card : ℝ) /
            ((rectSet (fun _ : Fin K => (univ : Finset (LabeledMatching (Fin n) m)))).card : ℝ)) *
            potential L.zeta L.rect).sum =
        (gp.leaves.map fun L =>
          ((distNo n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal *
            potential L.zeta L.rect).sum := by
      congr 1; refine List.map_congr_left fun L _ => by rw [hDno_eval, hroot_card]
    rw [hrew] at hw
    have hmarkov : ∀ (Ls : List (GlobalLeaf (Fin n) m K)),
        T * ((Ls.filter fun L => p1 L).map fun L =>
          ((distNo n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal).sum ≤
        (Ls.map fun L =>
          ((distNo n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal *
            potential L.zeta L.rect).sum := by
      intro Ls
      induction Ls with
      | nil => simp
      | cons L t iht =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        have hpot0 : 0 ≤ potential L.zeta L.rect := potential_nonneg L.isGlobal L.nonempty
        by_cases h1 : p1 L = true
        · simp only [h1, ↓reduceIte, List.map_cons, List.sum_cons, mul_add]
          have hTle : T ≤ potential L.zeta L.rect := of_decide_eq_true h1
          have hhead : T * ((distNo n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal ≤
              ((distNo n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal *
                potential L.zeta L.rect := by
            rw [mul_comm T]; exact mul_le_mul_of_nonneg_left hTle ENNReal.toReal_nonneg
          linarith
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          have hhead : 0 ≤ ((distNo n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal *
              potential L.zeta L.rect := mul_nonneg ENNReal.toReal_nonneg hpot0
          linarith
    have h1 := (hmarkov gp.leaves).trans hw
    have h3r : 3 * (gp.rounds : ℝ) ≤ (1 / 100 : ℝ) * T := by
      have hconst : (3 : ℝ) * (10 : ℝ) ^ (-(10 : ℤ)) ≤ (1 / 100 : ℝ) * (10 : ℝ) ^ (-(7 : ℤ)) := by
        norm_num
      calc 3 * (gp.rounds : ℝ)
          ≤ 3 * ((10 : ℝ) ^ (-(10 : ℤ)) * (n : ℝ) ^ (1 / 3 : ℝ) / (K : ℝ) ^ 2) := by linarith
        _ = (3 * (10 : ℝ) ^ (-(10 : ℤ))) * ((n : ℝ) ^ (1 / 3 : ℝ) / (K : ℝ) ^ 2) := by ring
        _ ≤ ((1 / 100 : ℝ) * (10 : ℝ) ^ (-(7 : ℤ))) * ((n : ℝ) ^ (1 / 3 : ℝ) / (K : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hconst (by positivity)
        _ = (1 / 100 : ℝ) * T := by simp only [T, γ]; ring
    have hmul : T * (R1.map fun L =>
          ((distNo n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal).sum ≤
        T * (1 / 100 : ℝ) := by linarith
    exact le_of_mul_le_mul_left hmul hT_pos
  -- (2) Bound on `R21 = R2 \ R1` via Claim 2.13 + Lemma 2.10
  have hR21_le : (R21.map fun L =>
      ((distNo n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal).sum ≤ (1 / 100 : ℝ) := by
    have hroot_good : ¬hasBadRestriction (fun _ : Fin K => zeroConstraint (Fin n)) := by
      rw [hasBadRestriction_iff]
      push Not
      refine ⟨fun i j _ => by simp [supp_zeroConstraint], ?_⟩
      intro v c hc
      cases c with
      | nil => exact hc.ne_nil rfl
      | cons hadj _ =>
        have := hadj.2
        simp [supp_zeroConstraint] at this
    -- Union of `R21` rectangles is contained in union of `badEvent N.zeta N.rect` over good
    -- internal nodes
    let goodNodes (d : ℕ) : List (GlobalNode (Fin n) m K) :=
      (gp.internalNodesAt d).filter fun N => decide ((restrictionSize N.zeta : ℝ) ≤ T)
    let U_R21 : Finset (Fin K → LabeledMatching (Fin n) m) :=
      R21.foldr (fun L acc => rectSet L.rect ∪ acc) ∅
    let U_bad : Finset (Fin K → LabeledMatching (Fin n) m) :=
      (range gp.rounds).biUnion fun d =>
        (goodNodes d).foldr (fun N acc => badEvent N.zeta N.rect ∪ acc) ∅
    have hmem_fold_L (M : List (GlobalLeaf (Fin n) m K)) (y : Fin K → LabeledMatching (Fin n) m) :
        y ∈ M.foldr (fun L acc => rectSet L.rect ∪ acc) ∅ ↔ ∃ L ∈ M, y ∈ rectSet L.rect := by
      induction M with
      | nil => simp
      | cons a t ih => simp only [List.foldr_cons, mem_union, ih, List.mem_cons, exists_eq_or_imp]
    have hmem_fold_N (M : List (GlobalNode (Fin n) m K)) (y : Fin K → LabeledMatching (Fin n) m) :
        y ∈ M.foldr (fun N acc => badEvent N.zeta N.rect ∪ acc) ∅ ↔
          ∃ N ∈ M, y ∈ badEvent N.zeta N.rect := by
      induction M with
      | nil => simp
      | cons a t ih => simp only [List.foldr_cons, mem_union, ih, List.mem_cons, exists_eq_or_imp]
    have hU_sub : U_R21 ⊆ U_bad := by
      intro y hy
      obtain ⟨L, hL21, hyL⟩ := (hmem_fold_L R21 y).mp hy
      rcases List.mem_filter.mp hL21 with ⟨hL, hcond⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true', p1, p2, decide_eq_false_iff_not,
        decide_eq_true_eq] at hcond
      have hpot_lt : potential L.zeta L.rect < T := not_le.mp hcond.1
      have hsz_L : (restrictionSize L.zeta : ℝ) ≤ potential L.zeta L.rect := by
        rw [restrictionSize_eq, potential_eq, Nat.cast_sum]
        refine sum_le_sum fun i _ => ?_
        have hsub : L.rect i ⊆ restrictedSpace m (L.zeta i) :=
          (isGlobalSet_iff.mp ((isGlobalRect_iff.mp L.isGlobal) i)).1
        have hlog0 : 0 ≤
          Real.logb 2 (((restrictedSpace m (L.zeta i)).card : ℝ) / ((L.rect i).card : ℝ)) :=
          Real.logb_nonneg (by norm_num)
            ((one_le_div (Nat.cast_pos.mpr (L.nonempty i).card_pos)).mpr
              (Nat.cast_le.mpr (card_le_card hsub)))
        linarith
      obtain ⟨d, hd, N, hN, hszN, hsub_bad⟩ :=
        cycle_ancestor_bad_event gp hroot_good L hL hcond.2
      have hszN_T : (restrictionSize N.zeta : ℝ) ≤ T := by
        have : (restrictionSize N.zeta : ℝ) ≤ (restrictionSize L.zeta : ℝ) := by exact_mod_cast hszN
        linarith
      refine mem_biUnion.mpr ⟨d, mem_range.mpr hd, (hmem_fold_N (goodNodes d) y).mpr ?_⟩
      exact ⟨N, List.mem_filter.mpr ⟨hN, decide_eq_true hszN_T⟩, hsub_bad hyL⟩
    -- Disjointness of `R21` gives exact sum for `U_R21`
    have hDno_R21 : (R21.map fun L =>
          ((distNo n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal).sum =
        ((distNo n m K).toOuterMeasure (U_R21 : Set _)).toReal := by
      have hdisj_R21 : R21.Pairwise fun L₁ L₂ => Disjoint (rectSet L₁.rect) (rectSet L₂.rect) :=
        gp.leaves_spec.2.2.1.filter _
      have haux : ∀ (M : List (GlobalLeaf (Fin n) m K)),
          (M.Pairwise fun L₁ L₂ => Disjoint (rectSet L₁.rect) (rectSet L₂.rect)) →
          (M.map fun L => ((distNo n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal).sum =
            ((distNo n m K).toOuterMeasure
              ((M.foldr (fun L acc => rectSet L.rect ∪ acc) ∅ : Finset _) : Set _)).toReal := by
        intro M hM
        induction M with
        | nil => simp
        | cons a t iht =>
          rw [List.pairwise_cons] at hM
          have hda : Disjoint (rectSet a.rect) (t.foldr (fun L acc => rectSet L.rect ∪ acc) ∅) := by
            rw [Finset.disjoint_left]; intro y hya hyt
            obtain ⟨L, hLt, hyL⟩ := (hmem_fold_L t y).mp hyt
            exact Finset.disjoint_left.mp (hM.1 L hLt) hya hyL
          simp only [List.map_cons, List.sum_cons, List.foldr_cons]
          rw [iht hM.2, ← ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
          congr 1
          rw [PMF.toOuterMeasure_apply_finset, PMF.toOuterMeasure_apply_finset,
            PMF.toOuterMeasure_apply_finset, Finset.sum_union hda]
      exact haux R21 hdisj_R21
    -- Union bound on `U_bad`
    have hDno_sub : ((distNo n m K).toOuterMeasure (U_R21 : Set _)).toReal ≤
        ∑ d ∈ range gp.rounds, ((goodNodes d).map fun N =>
          ((distNo n m K).toOuterMeasure (badEvent N.zeta N.rect : Set _)).toReal).sum := by
      have hmono : ((distNo n m K).toOuterMeasure (U_R21 : Set _)).toReal ≤
          ((distNo n m K).toOuterMeasure (U_bad : Set _)).toReal :=
        ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          ((distNo n m K).toOuterMeasure.mono (Finset.coe_subset.mpr hU_sub))
      have hcard_fold : ∀ (M : List (GlobalNode (Fin n) m K)),
          ((M.foldr (fun N acc => badEvent N.zeta N.rect ∪ acc) ∅).card : ℝ) ≤
            (M.map fun N => ((badEvent N.zeta N.rect).card : ℝ)).sum := by
        intro M
        induction M with
        | nil => simp
        | cons a t iht =>
          simp only [List.foldr_cons, List.map_cons, List.sum_cons]
          have h1 : ((badEvent a.zeta a.rect ∪
              t.foldr (fun N acc => badEvent N.zeta N.rect ∪ acc) ∅).card : ℝ) ≤
              ((badEvent a.zeta a.rect).card : ℝ) +
                ((t.foldr (fun N acc => badEvent N.zeta N.rect ∪ acc) ∅).card : ℝ) := by
            exact_mod_cast card_union_le _ _
          linarith
      have hDno_fold (M : List (GlobalNode (Fin n) m K)) :
          ((distNo n m K).toOuterMeasure
              ((M.foldr (fun N acc => badEvent N.zeta N.rect ∪ acc) ∅ : Finset _) : Set _)).toReal ≤
            (M.map fun N =>
              ((distNo n m K).toOuterMeasure (badEvent N.zeta N.rect : Set _)).toReal).sum := by
        rw [hDno_eval]
        have hrew : (M.map fun N =>
              ((distNo n m K).toOuterMeasure (badEvent N.zeta N.rect : Set _)).toReal).sum =
            (M.map fun N => ((badEvent N.zeta N.rect).card : ℝ)).sum /
              (Fintype.card (LabeledMatching (Fin n) m) : ℝ) ^ K := by
          have hdiv_list : ∀ (Ls : List (GlobalNode (Fin n) m K)) (c : ℝ),
              (Ls.map fun N => ((badEvent N.zeta N.rect).card : ℝ) / c).sum =
                (Ls.map fun N => ((badEvent N.zeta N.rect).card : ℝ)).sum / c := by
            intro Ls c; induction Ls with | nil => simp | cons a t iht => simp [iht, add_div]
          simp_rw [hDno_eval]; exact hdiv_list M _
        rw [hrew]
        exact div_le_div_of_nonneg_right (hcard_fold M) (by positivity)
      have hbiUnion_le : ((distNo n m K).toOuterMeasure (U_bad : Set _)).toReal ≤
          ∑ d ∈ range gp.rounds, ((distNo n m K).toOuterMeasure
            (((goodNodes d).foldr (fun N acc => badEvent N.zeta N.rect ∪ acc) ∅ : Finset _)
              : Set _)).toReal := by
        rw [hDno_eval]
        simp_rw [hDno_eval, ← Finset.sum_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact_mod_cast card_biUnion_le
      exact hmono.trans (hbiUnion_le.trans (sum_le_sum fun d _ => hDno_fold (goodNodes d)))
    -- Bound each depth `d` using Lemma 2.10 and disjointness of `internalNodesAt d`
    have hdepth_le (d : ℕ) :
        ((goodNodes d).map fun N =>
          ((distNo n m K).toOuterMeasure (badEvent N.zeta N.rect : Set _)).toReal).sum ≤
          2 * T ^ 2 * (8 * (10 : ℝ) ^ (-(7 : ℤ)) * (K : ℝ) / (n : ℝ)) := by
      have hsum_le1 : ((goodNodes d).map fun N =>
            ((distNo n m K).toOuterMeasure (rectSet N.rect : Set _)).toReal).sum ≤ 1 := by
        have hdisj_g : (goodNodes d).Pairwise fun N₁ N₂ => Disjoint (rectSet N₁.rect)
          (rectSet N₂.rect) :=
          (gp.internalNodesAt_spec d).2.filter _
        have hmem_f (M : List (GlobalNode (Fin n) m K)) (y : Fin K → LabeledMatching (Fin n) m) :
            y ∈ M.foldr (fun N acc => rectSet N.rect ∪ acc) ∅ ↔ ∃ N ∈ M, y ∈ rectSet N.rect := by
          induction M with
          | nil => simp
          | cons a t ih => simp only [List.foldr_cons, mem_union, ih, List.mem_cons,
            exists_eq_or_imp]
        have heq : ∀ (M : List (GlobalNode (Fin n) m K)),
            (M.Pairwise fun N₁ N₂ => Disjoint (rectSet N₁.rect) (rectSet N₂.rect)) →
            (M.map fun N => ((distNo n m K).toOuterMeasure (rectSet N.rect : Set _)).toReal).sum =
              ((distNo n m K).toOuterMeasure
                ((M.foldr (fun N acc => rectSet N.rect ∪ acc) ∅ : Finset _) : Set _)).toReal := by
          intro M hM
          induction M with
          | nil => simp
          | cons a t iht =>
            rw [List.pairwise_cons] at hM
            have hda : Disjoint (rectSet a.rect) (t.foldr (fun N acc => rectSet N.rect ∪ acc) ∅)
              := by
              rw [Finset.disjoint_left]; intro y hya hyt
              obtain ⟨N, hNt, hyN⟩ := (hmem_f t y).mp hyt
              exact Finset.disjoint_left.mp (hM.1 N hNt) hya hyN
            simp only [List.map_cons, List.sum_cons, List.foldr_cons]
            rw [iht hM.2, ← ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
              (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
            congr 1
            rw [PMF.toOuterMeasure_apply_finset, PMF.toOuterMeasure_apply_finset,
              PMF.toOuterMeasure_apply_finset, Finset.sum_union hda]
        rw [heq (goodNodes d) hdisj_g]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by simpa using Cslib.Probability.PMF.toOuterMeasure_le_one (distNo n m K) _)
      have hterm (N : GlobalNode (Fin n) m K) (hN : N ∈ goodNodes d) :
          ((distNo n m K).toOuterMeasure (badEvent N.zeta N.rect : Set _)).toReal ≤
            ((distNo n m K).toOuterMeasure (rectSet N.rect : Set _)).toReal *
              (2 * T ^ 2 * (8 * (10 : ℝ) ^ (-(7 : ℤ)) * (K : ℝ) / (n : ℝ))) := by
        have hszT : (restrictionSize N.zeta : ℝ) ≤ T :=
          of_decide_eq_true (List.mem_filter.mp hN).2
        have hn13_le : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) := by
          calc (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le h1n (by norm_num)
            _ = (n : ℝ) := Real.rpow_one _
        have hsz_n : 10 * restrictionSize N.zeta ≤ n := by
          have h1 : (10 * restrictionSize N.zeta : ℝ) ≤ (n : ℝ) := by
            have hT_le : T ≤ (1 / 10 : ℝ) * (n : ℝ) := by
              calc T = γ * (n : ℝ) ^ (1 / 3 : ℝ) := rfl
                _ ≤ (1 / 10 : ℝ) * (n : ℝ) :=
                    mul_le_mul hγ1.le hn13_le (by positivity) (by norm_num)
            linarith
          exact_mod_cast h1
        have hbd := low_cycle_probability hn6 hmn hm_alpha0 N.isGlobal
          (isRestriction_of_isGlobalRect_nonempty N.isGlobal N.nonempty) hsz_n
        have hch_le : (((2 * restrictionSize N.zeta).choose 2 : ℕ) : ℝ) ≤ 2 * T ^ 2 := by
          have hnat : 2 * (2 * restrictionSize N.zeta).choose 2 ≤
            (2 * restrictionSize N.zeta) ^ 2 := by
            rw [Nat.choose_two_right,
              Nat.mul_div_cancel' (Nat.even_mul_pred_self (2 * restrictionSize N.zeta)).two_dvd, sq]
            exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
          have hreal : 2 * (((2 * restrictionSize N.zeta).choose 2 : ℕ) : ℝ) ≤
              (2 * (restrictionSize N.zeta : ℝ)) ^ 2 := by exact_mod_cast hnat
          nlinarith
        calc ((distNo n m K).toOuterMeasure (badEvent N.zeta N.rect : Set _)).toReal
            ≤ ((distNo n m K).toOuterMeasure (rectSet N.rect : Set _)).toReal *
                (((2 * restrictionSize N.zeta).choose 2 : ℕ) : ℝ) *
                  (8 * (10 : ℝ) ^ (-(7 : ℤ)) * (K : ℝ) / (n : ℝ)) := hbd
          _ ≤ ((distNo n m K).toOuterMeasure (rectSet N.rect : Set _)).toReal *
                (2 * T ^ 2) * (8 * (10 : ℝ) ^ (-(7 : ℤ)) * (K : ℝ) / (n : ℝ)) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hch_le ENNReal.toReal_nonneg) (by positivity)
          _ = _ := by ring
      have hlist_le : ∀ (Ls : List (GlobalNode (Fin n) m K)) (c : ℝ),
          (∀ N ∈ Ls, ((distNo n m K).toOuterMeasure (badEvent N.zeta N.rect : Set _)).toReal ≤
            ((distNo n m K).toOuterMeasure (rectSet N.rect : Set _)).toReal * c) →
          (Ls.map fun N =>
              ((distNo n m K).toOuterMeasure (badEvent N.zeta N.rect : Set _)).toReal).sum ≤
            (Ls.map fun N =>
              ((distNo n m K).toOuterMeasure (rectSet N.rect : Set _)).toReal).sum * c := by
        intro Ls c hLs
        induction Ls with
        | nil => simp
        | cons a t iht =>
          simp only [List.map_cons, List.sum_cons, add_mul]
          exact add_le_add (hLs a (List.mem_cons_self ..))
            (iht fun N hN => hLs N (List.mem_cons_of_mem _ hN))
      have hc0 : 0 ≤ 2 * T ^ 2 * (8 * (10 : ℝ) ^ (-(7 : ℤ)) * (K : ℝ) / (n : ℝ)) := by positivity
      calc ((goodNodes d).map fun N =>
              ((distNo n m K).toOuterMeasure (badEvent N.zeta N.rect : Set _)).toReal).sum
          ≤ ((goodNodes d).map fun N =>
              ((distNo n m K).toOuterMeasure (rectSet N.rect : Set _)).toReal).sum *
              (2 * T ^ 2 * (8 * (10 : ℝ) ^ (-(7 : ℤ)) * (K : ℝ) / (n : ℝ))) :=
            hlist_le (goodNodes d) _ hterm
        _ ≤ 1 * (2 * T ^ 2 * (8 * (10 : ℝ) ^ (-(7 : ℤ)) * (K : ℝ) / (n : ℝ))) :=
            mul_le_mul_of_nonneg_right hsum_le1 hc0
        _ = _ := one_mul _
    rw [hDno_R21]
    have hpow_n : (n : ℝ) ^ (1 / 3 : ℝ) * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = (n : ℝ) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_add hn_pos]
      norm_num
    calc ((distNo n m K).toOuterMeasure (U_R21 : Set _)).toReal
        ≤ ∑ d ∈ range gp.rounds, ((goodNodes d).map fun N =>
            ((distNo n m K).toOuterMeasure (badEvent N.zeta N.rect : Set _)).toReal).sum := hDno_sub
      _ ≤ ∑ _d ∈ range gp.rounds, 2 * T ^ 2 * (8 * (10 : ℝ) ^ (-(7 : ℤ)) * (K : ℝ) / (n : ℝ)) :=
          sum_le_sum fun d _ => hdepth_le d
      _ = (gp.rounds : ℝ) * (2 * T ^ 2 * (8 * (10 : ℝ) ^ (-(7 : ℤ)) * (K : ℝ) / (n : ℝ))) := by
          rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ (10 ^ (-(10 : ℤ)) * (n : ℝ) ^ (1 / 3 : ℝ) / (K : ℝ) ^ 2) *
            (2 * T ^ 2 * (8 * (10 : ℝ) ^ (-(7 : ℤ)) * (K : ℝ) / (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hrounds (by positivity)
      _ = (16 * (10 : ℝ) ^ (-(31 : ℤ)) / (K : ℝ) ^ 5) *
            (((n : ℝ) ^ (1 / 3 : ℝ) * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2) / (n : ℝ)) := by
          simp only [T, γ, mul_pow, div_pow]
          have h10 : (10 : ℝ) ^ (-(10 : ℤ)) * ((10 : ℝ) ^ (-(7 : ℤ))) ^ 2 * (10 : ℝ) ^ (-(7 : ℤ)) =
              (10 : ℝ) ^ (-(31 : ℤ)) := by norm_num
          field_simp
          linarith [h10]
      _ = 16 * (10 : ℝ) ^ (-(31 : ℤ)) / (K : ℝ) ^ 5 := by
          rw [hpow_n, div_self hn_pos.ne', mul_one]
      _ ≤ 16 * (10 : ℝ) ^ (-(31 : ℤ)) := div_le_self (by positivity) (by
          have : (1 : ℝ) ≤ (K : ℝ) ^ 5 := one_le_pow₀ hK1; exact this)
      _ ≤ 1 / 100 := by norm_num
  -- (3) Bound on every leaf `L ∈ R3` via Lemma 2.11 (`discrepancy_bound`)
  have hR3_each (L : GlobalLeaf (Fin n) m K) (hL : L ∈ R3) :
      |((distYes n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal -
        ((distNo n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal| ≤
        (1 / 100 : ℝ) * ((distNo n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal := by
    rcases List.mem_filter.mp hL with ⟨_, hcond⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', p1, p2, decide_eq_false_iff_not] at hcond
    have hpot_le : potential L.zeta L.rect ≤ T := (not_le.mp hcond.1).le
    have hgoodL := hcond.2
    rw [hasBadRestriction_iff] at hgoodL
    push Not at hgoodL
    rcases hgoodL with ⟨hdisjL, hacycL⟩
    have hrestL := isRestriction_of_isGlobalRect_nonempty L.isGlobal L.nonempty
    have hszL : (restrictionSize L.zeta : ℝ) ≤ γ * (n : ℝ) ^ (1 / 3 : ℝ) := by
      have h1 : (restrictionSize L.zeta : ℝ) ≤ potential L.zeta L.rect := by
        rw [restrictionSize_eq, potential_eq, Nat.cast_sum]
        refine sum_le_sum fun i _ => ?_
        have hsub : L.rect i ⊆ restrictedSpace m (L.zeta i) :=
          (isGlobalSet_iff.mp ((isGlobalRect_iff.mp L.isGlobal) i)).1
        have hlog0 : 0 ≤
          Real.logb 2 (((restrictedSpace m (L.zeta i)).card : ℝ) / ((L.rect i).card : ℝ)) :=
          Real.logb_nonneg (by norm_num)
            ((one_le_div (Nat.cast_pos.mpr (L.nonempty i).card_pos)).mpr
              (Nat.cast_le.mpr (card_le_card hsub)))
        linarith
      exact h1.trans hpot_le
    have hdensL (i : Fin K) :
        (2 : ℝ) ^ (-(γ * (n : ℝ) ^ (1 / 3 : ℝ))) ≤
          ((L.rect i).card : ℝ) / ((restrictedSpace m (L.zeta i)).card : ℝ) := by
      have hterm_le :
          Real.logb 2 (((restrictedSpace m (L.zeta i)).card : ℝ) / ((L.rect i).card : ℝ)) ≤
          potential L.zeta L.rect := by
        rw [potential_eq]
        have hsingle := Finset.single_le_sum (s := univ)
          (f := fun j : Fin K => (((supp (L.zeta j)).card : ℝ) +
            Real.logb 2 (((restrictedSpace m (L.zeta j)).card : ℝ) / ((L.rect j).card : ℝ))))
          (fun j _ => add_nonneg (by positivity) (Real.logb_nonneg (by norm_num)
            ((one_le_div (Nat.cast_pos.mpr (L.nonempty j).card_pos)).mpr
              (Nat.cast_le.mpr (card_le_card
                (isGlobalSet_iff.mp ((isGlobalRect_iff.mp L.isGlobal) j)).1))))) (mem_univ i)
        linarith [show (0 : ℝ) ≤ ((supp (L.zeta i)).card : ℝ) by positivity]
      have hlog_le :
          Real.logb 2 (((restrictedSpace m (L.zeta i)).card : ℝ) / ((L.rect i).card : ℝ)) ≤ T :=
        hterm_le.trans hpot_le
      have hRpos : (0 : ℝ) < ((L.rect i).card : ℝ) := Nat.cast_pos.mpr (L.nonempty i).card_pos
      have hsp_pos : (0 : ℝ) < ((restrictedSpace m (L.zeta i)).card : ℝ) :=
        Nat.cast_pos.mpr (hrestL i).card_pos
      have hr_le : ((restrictedSpace m (L.zeta i)).card : ℝ) / ((L.rect i).card : ℝ) ≤
        (2 : ℝ) ^ T := by
        rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) (div_pos hsp_pos hRpos)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_le
      rw [Real.rpow_neg (by norm_num), ← one_div]
      calc 1 / (2 : ℝ) ^ T
          ≤ 1 / (((restrictedSpace m (L.zeta i)).card : ℝ) / ((L.rect i).card : ℝ)) :=
            one_div_le_one_div_of_le (div_pos hsp_pos hRpos) hr_le
        _ = ((L.rect i).card : ℝ) / ((restrictedSpace m (L.zeta i)).card : ℝ) := one_div_div _ _
    have hbd := hN₁ n m hnN₁ hm_lb hnm L.zeta L.rect L.isGlobal hrestL hdisjL hacycL hszL hdensL
    have hDno_pos : 0 < ((distNo n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal := by
      rw [distNo_rectSet]
      exact Finset.prod_pos fun i _ => div_pos (Nat.cast_pos.mpr (L.nonempty i).card_pos)
        (Nat.cast_pos.mpr Fintype.card_pos)
    have hexp_arg : (K : ℝ) * Real.sqrt (4 * γ * γ ^ 2 * (K : ℝ) ^ 2 + 4 * γ + 2 * γ) + 1 / 10000 ≤
        11 / 10000 := by
      have hinside : 4 * γ * γ ^ 2 * (K : ℝ) ^ 2 + 4 * γ + 2 * γ ≤
        ((10 : ℝ) ^ (-(3 : ℤ)) / (K : ℝ)) ^ 2 := by
        have hK4 : (1 : ℝ) ≤ (K : ℝ) ^ 4 := one_le_pow₀ hK1
        have hterm1 : 4 * γ * γ ^ 2 * (K : ℝ) ^ 2 = 4 * (10 : ℝ) ^ (-(21 : ℤ)) / (K : ℝ) ^ 4 := by
          simp only [γ]; field_simp
        have hterm2 : 4 * γ + 2 * γ = 6 * (10 : ℝ) ^ (-(7 : ℤ)) / (K : ℝ) ^ 2 := by
          simp only [γ]; ring
        have hK2_le : (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 4 := by nlinarith [sq_nonneg ((K : ℝ) ^ 2 - 1)]
        have h1 : 4 * (10 : ℝ) ^ (-(21 : ℤ)) / (K : ℝ) ^ 4 ≤
          4 * (10 : ℝ) ^ (-(21 : ℤ)) / (K : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hK2_le
        have hnum : (4 * (10 : ℝ) ^ (-(21 : ℤ)) + 6 * (10 : ℝ) ^ (-(7 : ℤ))) ≤
            ((10 : ℝ) ^ (-(3 : ℤ))) ^ 2 := by norm_num
        rw [add_assoc, hterm1, hterm2, div_pow]
        calc 4 * (10 : ℝ) ^ (-(21 : ℤ)) / (K : ℝ) ^ 4 + 6 * (10 : ℝ) ^ (-(7 : ℤ)) / (K : ℝ) ^ 2
            ≤ 4 * (10 : ℝ) ^ (-(21 : ℤ)) / (K : ℝ) ^ 2 +
              6 * (10 : ℝ) ^ (-(7 : ℤ)) / (K : ℝ) ^ 2 := by
              linarith
          _ = (4 * (10 : ℝ) ^ (-(21 : ℤ)) + 6 * (10 : ℝ) ^ (-(7 : ℤ))) / (K : ℝ) ^ 2 := by ring
          _ ≤ ((10 : ℝ) ^ (-(3 : ℤ))) ^ 2 / (K : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right hnum (by positivity)
      have hsqrt : Real.sqrt (4 * γ * γ ^ 2 * (K : ℝ) ^ 2 + 4 * γ + 2 * γ) ≤
          (10 : ℝ) ^ (-(3 : ℤ)) / (K : ℝ) := by
        calc Real.sqrt (4 * γ * γ ^ 2 * (K : ℝ) ^ 2 + 4 * γ + 2 * γ)
            ≤ Real.sqrt (((10 : ℝ) ^ (-(3 : ℤ)) / (K : ℝ)) ^ 2) := Real.sqrt_le_sqrt hinside
          _ = (10 : ℝ) ^ (-(3 : ℤ)) / (K : ℝ) := Real.sqrt_sq (by positivity)
      have hKmul : (K : ℝ) * Real.sqrt (4 * γ * γ ^ 2 * (K : ℝ) ^ 2 + 4 * γ + 2 * γ) ≤
          (10 : ℝ) ^ (-(3 : ℤ)) := by
        calc (K : ℝ) * Real.sqrt (4 * γ * γ ^ 2 * (K : ℝ) ^ 2 + 4 * γ + 2 * γ)
            ≤ (K : ℝ) * ((10 : ℝ) ^ (-(3 : ℤ)) / (K : ℝ)) :=
              mul_le_mul_of_nonneg_left hsqrt hKpos.le
          _ = (10 : ℝ) ^ (-(3 : ℤ)) := mul_div_cancel₀ _ hKpos.ne'
      norm_num at hKmul ⊢; linarith
    have hrat_le : |((distYes n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal -
          ((distNo n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal| /
        ((distNo n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal ≤ (1 / 100 : ℝ) := by
      rw [abs_sub_comm]
      exact hbd.trans ((sub_le_sub_right (Real.exp_le_exp.mpr hexp_arg) 1).trans
        exp_eleven_ten_thousandths_sub_one_le)
    exact (div_le_iff₀ hDno_pos).mp hrat_le
  -- Combine `R1`, `R21`, `R3` via Lemma 1.6 (`discrepancy_of_partition`)
  rcases gp.leaves_spec with ⟨hcov, _, hdisj_L, hrun_L⟩
  let L_part := gp.leaves.map fun L => (rectSet L.rect, L.ans)
  have hdisc := discrepancy_of_partition (distYes n m K) (distNo n m K) gp.run L_part
    (fun y => by
      obtain ⟨L, hL, hyL⟩ := hcov y (hrect_univ ▸ mem_univ y)
      exact ⟨(rectSet L.rect, L.ans), List.mem_map.mpr ⟨L, hL, rfl⟩, hyL⟩)
    (by rw [List.pairwise_map]; exact hdisj_L)
    (fun q hq y hyq => by rcases List.mem_map.mp hq with ⟨L, hL, rfl⟩; exact hrun_L L hL y hyq)
  simp only [L_part, List.map_map, Function.comp_def] at hdisc
  -- Helper: split any list sum over `gp.leaves` into `R1 + R21 + R3`
  have hsplit3 (g : GlobalLeaf (Fin n) m K → ℝ) :
      (gp.leaves.map g).sum = (R1.map g).sum + (R21.map g).sum + (R3.map g).sum := by
    have haux (M : List (GlobalLeaf (Fin n) m K)) :
        (M.map g).sum =
          ((M.filter fun L => p1 L).map g).sum +
            ((M.filter fun L => !p1 L && p2 L).map g).sum +
            ((M.filter fun L => !p1 L && !p2 L).map g).sum := by
      induction M with
      | nil => simp
      | cons L t iht =>
        cases h1 : p1 L <;> cases h2 : p2 L <;> simp [h1, h2, iht] <;> ring
    exact haux gp.leaves
  -- Total probability over `gp.leaves` equals `1` for both `distYes` and `distNo`
  have hsum_prob (D : PMF (Fin K → LabeledMatching (Fin n) m)) :
      (gp.leaves.map fun L => (D.toOuterMeasure (rectSet L.rect : Set _)).toReal).sum = 1 := by
    have hmem_f (M : List (GlobalLeaf (Fin n) m K)) (y : Fin K → LabeledMatching (Fin n) m) :
        y ∈ M.foldr (fun L acc => rectSet L.rect ∪ acc) ∅ ↔ ∃ L ∈ M, y ∈ rectSet L.rect := by
      induction M with
      | nil => simp
      | cons a t ih => simp only [List.foldr_cons, mem_union, ih, List.mem_cons, exists_eq_or_imp]
    have haux : ∀ (M : List (GlobalLeaf (Fin n) m K)),
        (M.Pairwise fun L₁ L₂ => Disjoint (rectSet L₁.rect) (rectSet L₂.rect)) →
        (M.map fun L => (D.toOuterMeasure (rectSet L.rect : Set _)).toReal).sum =
          (D.toOuterMeasure
            ((M.foldr (fun L acc => rectSet L.rect ∪ acc) ∅ : Finset _) : Set _)).toReal := by
      intro M hM
      induction M with
      | nil => simp
      | cons a t iht =>
        rw [List.pairwise_cons] at hM
        have hda : Disjoint (rectSet a.rect) (t.foldr (fun L acc => rectSet L.rect ∪ acc) ∅) := by
          rw [Finset.disjoint_left]; intro y hya hyt
          obtain ⟨L, hLt, hyL⟩ := (hmem_f t y).mp hyt
          exact Finset.disjoint_left.mp (hM.1 L hLt) hya hyL
        simp only [List.map_cons, List.sum_cons, List.foldr_cons]
        rw [iht hM.2, ← ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
        congr 1
        rw [PMF.toOuterMeasure_apply_finset, PMF.toOuterMeasure_apply_finset,
          PMF.toOuterMeasure_apply_finset, Finset.sum_union hda]
    have huniv_eq :
        (↑(gp.leaves.foldr (fun L acc => rectSet L.rect ∪ acc) ∅) :
          Set (Fin K → LabeledMatching (Fin n) m)) = Set.univ := by
      ext y; simp only [Finset.mem_coe, hmem_f, Set.mem_univ, iff_true]
      exact hcov y (hrect_univ ▸ mem_univ y)
    have h1 : D.toOuterMeasure Set.univ = 1 := by
      rw [PMF.toOuterMeasure_apply_eq_one_iff]; exact Set.subset_univ _
    rw [haux gp.leaves hdisj_L, huniv_eq, h1, ENNReal.toReal_one]
  -- Triangle inequality on `R1` and `R21`, and `hR3_each` on `R3`
  have htri (M : List (GlobalLeaf (Fin n) m K)) :
      (M.map fun L => |((distYes n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal -
          ((distNo n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal|).sum ≤
        (M.map fun L => ((distYes n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal).sum +
          (M.map fun L => ((distNo n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal).sum := by
    induction M with
    | nil => simp
    | cons L t iht =>
      simp only [List.map_cons, List.sum_cons]
      have h1 : |((distYes n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal -
            ((distNo n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal| ≤
          ((distYes n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal +
            ((distNo n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal := by
        exact (abs_sub _ _).trans (by
          rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg])
      linarith
  have hR3_diff : (R3.map fun L =>
        ((distNo n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal).sum -
      (R3.map fun L =>
        ((distYes n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal).sum ≤
      (R3.map fun L => |((distYes n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal -
        ((distNo n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal|).sum := by
    have haux (M : List (GlobalLeaf (Fin n) m K)) :
        (M.map fun L => ((distNo n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal).sum -
          (M.map fun L => ((distYes n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal).sum ≤
          (M.map fun L => |((distYes n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal -
            ((distNo n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal|).sum := by
      induction M with
      | nil => simp
      | cons L t iht =>
        simp only [List.map_cons, List.sum_cons]
        have h1 : ((distNo n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal -
              ((distYes n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal ≤
            |((distYes n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal -
              ((distNo n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal| := by
          rw [abs_sub_comm]; exact le_abs_self _
        linarith
    exact haux R3
  have hR3_sum :
      (R3.map fun L => |((distYes n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal -
        ((distNo n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal|).sum ≤
      (1 / 100 : ℝ) * (R3.map fun L =>
        ((distNo n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal).sum := by
    have haux (M : List (GlobalLeaf (Fin n) m K))
        (hM : ∀ L ∈ M, |((distYes n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal -
          ((distNo n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal| ≤
            (1 / 100 : ℝ) * ((distNo n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal) :
        (M.map fun L => |((distYes n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal -
          ((distNo n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal|).sum ≤
          (1 / 100 : ℝ) * (M.map fun L =>
            ((distNo n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal).sum := by
      induction M with
      | nil => simp
      | cons L t iht =>
        simp only [List.map_cons, List.sum_cons, mul_add]
        exact add_le_add (hM L (List.mem_cons_self ..))
          (iht fun L' hL' => hM L' (List.mem_cons_of_mem _ hL'))
    exact haux R3 hR3_each
  have hR3_no_le1 : (R3.map fun L =>
        ((distNo n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal).sum ≤ 1 := by
    have hno := hsum_prob (distNo n m K)
    rw [hsplit3] at hno
    have hnonneg (M : List (GlobalLeaf (Fin n) m K)) :
        0 ≤ (M.map fun L => ((distNo n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal).sum :=
      List.sum_nonneg fun r hr => by
        rcases List.mem_map.mp hr with ⟨_, _, rfl⟩; exact ENNReal.toReal_nonneg
    linarith [hnonneg R1, hnonneg R21]
  have hyes_tot := hsum_prob (distYes n m K)
  have hno_tot := hsum_prob (distNo n m K)
  rw [hsplit3] at hyes_tot hno_tot
  rw [globalAdv_eq]
  have hsplit_abs := hsplit3 (fun L =>
    |((distYes n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal -
      ((distNo n m K).toOuterMeasure (rectSet L.rect : Set _)).toReal|)
  have htri1 := htri R1
  have htri2 := htri R21
  linarith

/-- **Theorem 1.5 (Deterministic)** (`introduction.tex:178-180`, `thm:main`):
for every `α > 0` and `K ≥ 1`, there exists `N₀` such that for all `n ≥ N₀` and `m` with
`(α/2) n ≤ m` and `10⁷ m ≤ n`, any deterministic `NIHProtocol` for `DIHP(n, α, K)` with advantage
at least `0.1` has communication depth strictly greater than `10⁻¹⁰ n^{1/3} / K²`. -/
theorem dihp_communication_lower_bound_det {α : ℝ} (hα0 : 0 < α) {K : ℕ} (hK : 1 ≤ K) :
    ∃ N₀ : ℕ, ∀ (n m : ℕ), N₀ ≤ n →
      (α / 2) * (n : ℝ) ≤ (m : ℝ) → 10 ^ 7 * m ≤ n →
      ∀ [Nonempty (LabeledMatching (Fin n) m)]
        [Nonempty {M : Finset (Edge (Fin n)) // M ∈ matchings (Fin n) m}]
        (prot : NIHProtocol (fun _ : Fin K => LabeledMatching (Fin n) m) Bool),
        (1 / 10 : ℝ) ≤ detAdv (distYes n m K) (distNo n m K) prot →
        10 ^ (-(10 : ℤ)) * (n : ℝ) ^ (1 / 3 : ℝ) / (K : ℝ) ^ 2 < (prot.depth : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := analysis_of_global_protocols hα0 hK
  refine ⟨N₀, fun n m hn hm_lb hnm _ _ prot hadv => ?_⟩
  by_contra hle
  push Not at hle
  obtain ⟨gp, hrounds, hgp_adv⟩ := arbitrary_to_global (by simpa using (show 2 * m ≤ n by omega))
    (distYes n m K) (distNo n m K) prot
  have hlt := hN₀ n m hn hm_lb hnm gp ((Nat.cast_le.mpr hrounds).trans hle)
  linarith

/-- **Theorem 1.5 (Randomized / Public-Coin)** (`introduction.tex:178-180`, `thm:main`):
for every `α > 0` and `K ≥ 1`, there exists `N₀` such that for all `n ≥ N₀` and `m` with
`(α/2) n ≤ m` and `10⁷ m ≤ n`, any public-coin `RandNIHProtocol` for `DIHP(n, α, K)` with
`CostLE c` and advantage at least `0.1` satisfies `10⁻¹⁰ n^{1/3} / K² < c`. -/
theorem dihp_communication_lower_bound {α : ℝ} (hα0 : 0 < α) {K : ℕ} (hK : 1 ≤ K) :
    ∃ N₀ : ℕ, ∀ (n m : ℕ), N₀ ≤ n →
      (α / 2) * (n : ℝ) ≤ (m : ℝ) → 10 ^ 7 * m ≤ n →
      ∀ [Nonempty (LabeledMatching (Fin n) m)]
        [Nonempty {M : Finset (Edge (Fin n)) // M ∈ matchings (Fin n) m}]
        (μ : RandNIHProtocol (fun _ : Fin K => LabeledMatching (Fin n) m) Bool) (c : ℕ),
        μ.CostLE c →
        (1 / 10 : ℝ) ≤ randAdv (distYes n m K) (distNo n m K) μ →
        10 ^ (-(10 : ℤ)) * (n : ℝ) ^ (1 / 3 : ℝ) / (K : ℝ) ^ 2 < (c : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := dihp_communication_lower_bound_det hα0 hK
  refine ⟨N₀, fun n m hn hm_lb hnm _ _ μ c hcost hadv => ?_⟩
  obtain ⟨prot, hdepth, hprot_adv⟩ :=
    exists_det_protocol_adv_ge (distYes n m K) (distNo n m K) μ hcost
  have hlt := hN₀ n m hn hm_lb hnm prot (hadv.trans hprot_adv)
  exact lt_of_lt_of_le hlt (Nat.cast_le.mpr hdepth)

end GlobalProtocolBound

end Papers.arxiv_2503_23404
