module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Feldman, Simon Mauras, Divyarthi
   Mohan, Rebecca Reiffenhäuser, "Online Combinatorial Allocation with Interdependent Values",
   arXiv:2507.23500, https://arxiv.org/abs/2507.23500, DOI:
   https://doi.org/10.1145/3736252.3742518. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_23500.Defs
public import Papers.arxiv_2507_23500.PermutationProb

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Random Sampling Lemma and Black-Box `4α`-Competitive Framework

This module formalizes Lemma 2 (`lem:4-approx-random-sampling`, Appendix proof lines 1143–1156)
and the Section 3.3 black-box `4α`-competitive framework (`sec:framework`, Algorithm 3, lines
522–548) of Feldman, Mauras, Mohan, and Reiffenhäuser, *Online Combinatorial Allocation with
Interdependent Values* (`arXiv:2507.23500`).

## Main definitions

* `Papers.arxiv_2507_23500.proxyVal`: proxy valuation `w_i(X) = v_i(X, s_{\hat A ∪ {i}})`
  used in Algorithm 3 (`sec:framework`), Algorithm 4 (`alg:secretary-mechanism`), and the proof of
  Lemma 2 (`lem:4-approx-random-sampling`).
* `Papers.arxiv_2507_23500.ClassicSecretaryAlg`: black-box classic (non-interdependent) online
  secretary algorithm and `ClassicSecretaryAlg.IsCompetitive`.
* `Papers.arxiv_2507_23500.frameworkAlloc`, `frameworkExpectedWelfare`: Algorithm 3 two-phase
  random-sampling reduction and its expected true social welfare.

## Main results

* `Papers.arxiv_2507_23500.lem_4_approx_random_sampling`: Lemma 2
  (`lem:4-approx-random-sampling`) for all `n ≥ 1`.
* `Papers.arxiv_2507_23500.counterexample_lem_4_approx_without_self_signal`: counterexample
  witness for the `main.tex` line 605 omission of `∪ {i}` in the proxy valuation formula.
* `Papers.arxiv_2507_23500.framework_4alpha_competitive`: Section 3.3 `4α`-competitive reduction
  for subadditive-over-signals interdependent valuations.
-/

public section

namespace Papers.arxiv_2507_23500

open Finset
open Cslib.GameTheory.CombinatorialAuction

section RandomSamplingAndFramework

variable {n m : ℕ}

/-- Proxy valuation `w_i(X) = v_i(X, s_{\hat A ∪ {i}})` defined after sampling `\hat A`
(`main.tex`, Algorithm 3 line 533, Algorithm 4 line 615, Appendix proof line 1146). -/
@[expose] def proxyVal (inst : InterdependentInstance (Fin n) (Fin m))
    (Ahat : Finset (Fin n)) : Fin n → Finset (Fin m) → ℝ :=
  fun i X => inst.val i X (restrictSignal inst.signal (insert i Ahat))

/-- **Lemma 2 (`lem:4-approx-random-sampling`, `main.tex`, lines 600–606, proof lines 1143–1156)**
(with the proxy valuation `w_i(X) = v_i(X, s_{\hat A ∪ {i}})` of lines 533, 615, and 1146):
for all `n ≥ 1`, if valuations are monotone and subadditive over signals, then for a uniformly
random subset `\hat A ⊆ [n]` of size `⌊n / 2⌋`,
`E_{\hat A}[OPT([n] \ \hat A, w; [m])] ≥ OPT / 4`. -/
theorem lem_4_approx_random_sampling {n m : ℕ} (hn : 1 ≤ n)
    (inst : InterdependentInstance (Fin n) (Fin m))
    (hsub_sig : ∀ i X, IsSubadditiveOverSignals (inst.val i X)) :
    let k₁ := n / 2
    inst.opt / 4 ≤
      ((n.choose k₁ : ℝ)⁻¹) *
        ∑ Ahat ∈ (Finset.univ : Finset (Fin n)).powersetCard k₁,
          optWelfare (Finset.univ \ Ahat) (proxyVal inst Ahat) Finset.univ := by
  intro k₁
  obtain ⟨optAlloc, hopt⟩ :=
    exists_isOptimalAllocation Finset.univ (fun i X => inst.val i X inst.signal) Finset.univ
  have hopt_eq : inst.opt = ∑ i : Fin n, inst.val i (optAlloc.bundle i) inst.signal := by
    rw [InterdependentInstance.opt_eq, optWelfare_eq_of_isOptimal hopt, welfareOn_eq_sum]
  -- Step 1: Lower bound `OPT(univ \ Ahat, w; univ)` by restricting `optAlloc` to `univ \ Ahat`.
  have hrestrict : ∀ Ahat ∈ (Finset.univ : Finset (Fin n)).powersetCard k₁,
      ∑ i ∈ Finset.univ \ Ahat, proxyVal inst Ahat i (optAlloc.bundle i) ≤
        optWelfare (Finset.univ \ Ahat) (proxyVal inst Ahat) Finset.univ := by
    intro Ahat _
    let a := restrictAllocation optAlloc (Finset.univ \ Ahat) Finset.univ
    have hfeas : IsFeasibleOn (Finset.univ \ Ahat) Finset.univ a :=
      restrictAllocation_isFeasibleOn _ _ _
    have hw : welfareOn (Finset.univ \ Ahat) (proxyVal inst Ahat) a =
        ∑ i ∈ Finset.univ \ Ahat, proxyVal inst Ahat i (optAlloc.bundle i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hnot : i ∉ Ahat := (Finset.mem_sdiff.1 hi).2
      simp [a, hnot]
    rw [← hw]
    exact welfareOn_le_optWelfare hfeas
  have hsum1 : ∑ Ahat ∈ (Finset.univ : Finset (Fin n)).powersetCard k₁,
      ∑ i ∈ Finset.univ \ Ahat, proxyVal inst Ahat i (optAlloc.bundle i) ≤
      ∑ Ahat ∈ (Finset.univ : Finset (Fin n)).powersetCard k₁,
        optWelfare (Finset.univ \ Ahat) (proxyVal inst Ahat) Finset.univ :=
    Finset.sum_le_sum hrestrict
  -- Step 2: Swap sums over `Ahat` and `i ∉ Ahat`.
  have hswap : ∑ Ahat ∈ (Finset.univ : Finset (Fin n)).powersetCard k₁,
      ∑ i ∈ Finset.univ \ Ahat, proxyVal inst Ahat i (optAlloc.bundle i) =
      ∑ i : Fin n, ∑ Ahat ∈ (Finset.univ.erase i).powersetCard k₁,
        proxyVal inst Ahat i (optAlloc.bundle i) := by
    have hL : ∀ Ahat ∈ (Finset.univ : Finset (Fin n)).powersetCard k₁,
        ∑ i ∈ Finset.univ \ Ahat, proxyVal inst Ahat i (optAlloc.bundle i) =
          ∑ i : Fin n, if i ∉ Ahat then proxyVal inst Ahat i (optAlloc.bundle i) else 0 := by
      intro Ahat _
      rw [← Finset.sum_filter]
      congr 1
      ext i; simp
    rw [Finset.sum_congr rfl hL, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter]
    congr 1
    ext Ahat
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.subset_erase, and_comm]
  -- Step 3: For each `i`, average over `Ahat ∈ (univ.erase i).powersetCard k₁` is `≥ OPT_i / 2`,
  -- because `|(univ.erase i) \ Ahat| = n - 1 - k₁ ≤ k₁`.
  have hper_i : ∀ i : Fin n,
      ((n - 1).choose k₁ : ℝ) * (inst.val i (optAlloc.bundle i) inst.signal / 2) ≤
        ∑ Ahat ∈ (Finset.univ.erase i).powersetCard k₁,
          proxyVal inst Ahat i (optAlloc.bundle i) := by
    intro i
    have hcard_er : (Finset.univ.erase i).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    have hcomp_le : n - 1 - k₁ ≤ k₁ := by omega
    have hmono_i : Monotone (fun B : Finset (Fin n) =>
        inst.val i (optAlloc.bundle i) (restrictSignal inst.signal (insert i B))) := by
      intro B₁ B₂ hB
      exact inst.val_mono_signal i (optAlloc.bundle i) _ _
        (restrictSignal_nonneg inst.signal_nonneg _)
        (restrictSignal_mono inst.signal_nonneg (Finset.insert_subset_insert i hB))
    have havg_mono := average_powersetCard_mono_le (Finset.univ.erase i)
      (r₁ := n - 1 - k₁) (r₂ := k₁) hcomp_le (by rw [hcard_er]; omega) hmono_i
    rw [hcard_er] at havg_mono
    have hchoose_symm : (n - 1).choose (n - 1 - k₁) = (n - 1).choose k₁ :=
      Nat.choose_symm (by omega)
    rw [hchoose_symm] at havg_mono
    have hch_pos : (0 : ℝ) < ((n - 1).choose k₁ : ℝ) :=
      Nat.cast_pos.2 (Nat.choose_pos (by omega))
    have hsum_mono : ∑ B ∈ (Finset.univ.erase i).powersetCard (n - 1 - k₁),
        inst.val i (optAlloc.bundle i) (restrictSignal inst.signal (insert i B)) ≤
        ∑ Ahat ∈ (Finset.univ.erase i).powersetCard k₁,
          inst.val i (optAlloc.bundle i) (restrictSignal inst.signal (insert i Ahat)) :=
      le_of_mul_le_mul_left havg_mono (inv_pos.2 hch_pos)
    -- Rewrite the `(n - 1 - k₁)`-subset sum via complement `Ahat ↦ (univ.erase i) \ Ahat`.
    have hbij : ∑ B ∈ (Finset.univ.erase i).powersetCard (n - 1 - k₁),
        inst.val i (optAlloc.bundle i) (restrictSignal inst.signal (insert i B)) =
        ∑ Ahat ∈ (Finset.univ.erase i).powersetCard k₁,
          inst.val i (optAlloc.bundle i)
            (restrictSignal inst.signal (insert i ((Finset.univ.erase i) \ Ahat))) := by
      refine Finset.sum_bij (fun B _ => (Finset.univ.erase i) \ B) ?_ ?_ ?_ ?_
      · intro B hB
        obtain ⟨hBsub, hBcard⟩ := Finset.mem_powersetCard.1 hB
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.sdiff_subset, ?_⟩
        rw [Finset.card_sdiff_of_subset hBsub, hcard_er, hBcard]; omega
      · intro B₁ h1 B₂ h2 heq
        have h1s := (Finset.mem_powersetCard.1 h1).1
        have h2s := (Finset.mem_powersetCard.1 h2).1
        have := congrArg (fun S => (Finset.univ.erase i) \ S) heq
        simpa [Finset.sdiff_sdiff_eq_self h1s, Finset.sdiff_sdiff_eq_self h2s] using this
      · intro Ahat hA
        obtain ⟨hAsub, hAcard⟩ := Finset.mem_powersetCard.1 hA
        refine ⟨(Finset.univ.erase i) \ Ahat, ?_, Finset.sdiff_sdiff_eq_self hAsub⟩
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.sdiff_subset, ?_⟩
        rw [Finset.card_sdiff_of_subset hAsub, hcard_er, hAcard]
      · intro B hB
        rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.1 hB).1]
    rw [hbij] at hsum_mono
    -- Pointwise subadditivity for every `Ahat ∈ (univ.erase i).powersetCard k₁`.
    have hpoint : ∀ Ahat ∈ (Finset.univ.erase i).powersetCard k₁,
        inst.val i (optAlloc.bundle i) inst.signal ≤
          inst.val i (optAlloc.bundle i) (restrictSignal inst.signal (insert i Ahat)) +
          inst.val i (optAlloc.bundle i)
            (restrictSignal inst.signal (insert i ((Finset.univ.erase i) \ Ahat))) := by
      intro Ahat _
      have h1 := hsub_sig i (optAlloc.bundle i) inst.signal inst.signal_nonneg (insert i Ahat)
      have hcompl_sub : Finset.univ \ insert i Ahat ⊆ insert i ((Finset.univ.erase i) \ Ahat) := by
        intro x hx
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, not_or, true_and,
          Finset.mem_erase] at hx ⊢
        exact Or.inr ⟨⟨hx.1, trivial⟩, hx.2⟩
      have h2 := inst.val_mono_signal i (optAlloc.bundle i) _ _
        (restrictSignal_nonneg inst.signal_nonneg _)
        (restrictSignal_mono inst.signal_nonneg hcompl_sub)
      linarith
    have hsum_pt := Finset.sum_le_sum hpoint
    rw [Finset.sum_const, Finset.card_powersetCard, hcard_er, nsmul_eq_mul,
      Finset.sum_add_distrib] at hsum_pt
    change ((n - 1).choose k₁ : ℝ) * (inst.val i (optAlloc.bundle i) inst.signal / 2) ≤
      ∑ Ahat ∈ (Finset.univ.erase i).powersetCard k₁,
        inst.val i (optAlloc.bundle i) (restrictSignal inst.signal (insert i Ahat))
    linarith
  -- Step 4: Combine with `(n - 1).choose k₁ / n.choose k₁ = (n - k₁) / n ≥ 1 / 2`.
  have hsum_all := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hper_i i
  rw [← Finset.mul_sum, ← Finset.sum_div, ← hopt_eq] at hsum_all
  have hch_pos : (0 : ℝ) < (n.choose k₁ : ℝ) :=
    Nat.cast_pos.2 (Nat.choose_pos (by omega))
  have hch_rel : (n - k₁) * n.choose k₁ = n * (n - 1).choose k₁ := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : k₁ ≤ n)
    have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : k₁ ≤ n - 1)
    have hsub : n - k₁ = (n - 1 - k₁) + 1 := by omega
    have hfact1 : (n - k₁).factorial = (n - k₁) * (n - 1 - k₁).factorial := by
      rw [hsub, Nat.factorial_succ]
    have hfact2 : n.factorial = n * (n - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
    have hmul : (n - k₁) * n.choose k₁ * (k₁.factorial * (n - 1 - k₁).factorial) =
        n * (n - 1).choose k₁ * (k₁.factorial * (n - 1 - k₁).factorial) := by
      calc
        (n - k₁) * n.choose k₁ * (k₁.factorial * (n - 1 - k₁).factorial)
            = n.choose k₁ * k₁.factorial * ((n - k₁) * (n - 1 - k₁).factorial) := by ring
        _ = n.choose k₁ * k₁.factorial * (n - k₁).factorial := by rw [← hfact1]
        _ = n.factorial := h1
        _ = n * (n - 1).factorial := hfact2
        _ = n * ((n - 1).choose k₁ * k₁.factorial * (n - 1 - k₁).factorial) := by rw [← h2]
        _ = n * (n - 1).choose k₁ * (k₁.factorial * (n - 1 - k₁).factorial) := by ring
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) hmul
  have hhalf : (1 / 2 : ℝ) * (n.choose k₁ : ℝ) ≤ ((n - 1).choose k₁ : ℝ) := by
    have hnat : n.choose k₁ ≤ 2 * (n - 1).choose k₁ := by
      have hnk : n ≤ 2 * (n - k₁) := by omega
      have h1 : n * n.choose k₁ ≤ 2 * ((n - k₁) * n.choose k₁) := by
        calc
          n * n.choose k₁ ≤ (2 * (n - k₁)) * n.choose k₁ := Nat.mul_le_mul_right _ hnk
          _ = 2 * ((n - k₁) * n.choose k₁) := by ring
      rw [hch_rel] at h1
      have h2 : n * n.choose k₁ ≤ n * (2 * (n - 1).choose k₁) := by linarith
      exact Nat.le_of_mul_le_mul_left h2 (by omega)
    have hr : (n.choose k₁ : ℝ) ≤ 2 * ((n - 1).choose k₁ : ℝ) := by exact_mod_cast hnat
    linarith
  have hopt_nn : 0 ≤ inst.opt := inst.opt_nonneg
  have hstep_comb : (n.choose k₁ : ℝ) * (inst.opt / 4) ≤
      ∑ Ahat ∈ (Finset.univ : Finset (Fin n)).powersetCard k₁,
        optWelfare (Finset.univ \ Ahat) (proxyVal inst Ahat) Finset.univ := by
    have h1 : (n.choose k₁ : ℝ) * (inst.opt / 4) ≤ ((n - 1).choose k₁ : ℝ) * (inst.opt / 2) := by
      nlinarith
    linarith [h1, hsum_all, hswap, hsum1]
  have hmul := mul_le_mul_of_nonneg_left hstep_comb (inv_nonneg.2 hch_pos.le)
  have hlhs : ((n.choose k₁ : ℝ)⁻¹) * ((n.choose k₁ : ℝ) * (inst.opt / 4)) = inst.opt / 4 := by
    field_simp [hch_pos.ne']
  linarith

/-- Witness for `## Formalization Notes`: the literal line 605 expression
`w_i(X) = v_i(X, s_{\hat A})` (omitting `∪ {i}` from the proxy signal set) fails Lemma 2
(`lem:4-approx-random-sampling`) even on a 2-agent, 1-item instance with purely private
(non-interdependent) additive valuations, where `OPT = 1` yet `w_i(X) = 0` for all `i ∉ \hat A`. -/
theorem counterexample_lem_4_approx_without_self_signal :
    ∃ inst : InterdependentInstance (Fin 2) (Fin 1),
      (∀ i X, IsSubadditiveOverSignals (inst.val i X)) ∧
      ((2 : ℕ).choose 1 : ℝ)⁻¹ *
        ∑ Ahat ∈ (Finset.univ : Finset (Fin 2)).powersetCard 1,
          optWelfare (Finset.univ \ Ahat)
            (fun i X => inst.val i X (restrictSignal inst.signal Ahat)) Finset.univ <
        inst.opt / 4 := by
  -- Purely private valuation: `v_i(X, s) = s_i` if item 0 ∈ X else 0; `s = (1, 1)`.
  let v : Fin 2 → Finset (Fin 1) → (Fin 2 → ℝ) → ℝ :=
    fun i X s => if (0 : Fin 1) ∈ X then s i else 0
  let inst : InterdependentInstance (Fin 2) (Fin 1) :=
    { val := v
      signal := fun _ => 1
      signal_nonneg := fun _ => by norm_num
      val_nonneg := fun i X s hs => by
        dsimp only [v]
        split_ifs
        · exact hs i
        · exact le_rfl
      val_mono_bundle := fun i s hs X Y hXY => by
        dsimp only [v]
        by_cases hX : (0 : Fin 1) ∈ X
        · simp [hX, hXY hX]
        · simp only [hX, ↓reduceIte]
          split_ifs
          · exact hs i
          · exact le_rfl
      val_mono_signal := fun i X s s' _ hss' => by
        dsimp only [v]
        split_ifs
        · exact hss' i
        · exact le_rfl }
  refine ⟨inst, ?_, ?_⟩
  · intro i X s hs S
    dsimp only [inst, v]
    by_cases hX : (0 : Fin 1) ∈ X
    · simp only [hX, ↓reduceIte]
      by_cases hi : i ∈ S <;> simp [hi]
    · simp [hX]
  · -- For every `Ahat` and `i ∈ univ \ Ahat`, `restrictSignal s Ahat i = 0`, so `optWelfare = 0`.
    have hzero : ∀ Ahat ∈ (Finset.univ : Finset (Fin 2)).powersetCard 1,
        optWelfare (Finset.univ \ Ahat)
          (fun i X => inst.val i X (restrictSignal inst.signal Ahat)) Finset.univ = 0 := by
      intro Ahat _
      have heq : optWelfare (Finset.univ \ Ahat)
          (fun i X => inst.val i X (restrictSignal inst.signal Ahat)) Finset.univ =
          optWelfare (Finset.univ \ Ahat)
            (fun (_ : Fin 2) (_ : Finset (Fin 1)) => (0 : ℝ)) Finset.univ := by
        apply optWelfare_congr_weights
        intro i hi B _
        have hnot : i ∉ Ahat := (Finset.mem_sdiff.1 hi).2
        simp [inst, v, hnot]
      rw [heq]
      have hopt0 : IsOptimalAllocation (Finset.univ \ Ahat)
          (fun (_ : Fin 2) (_ : Finset (Fin 1)) => (0 : ℝ)) Finset.univ
          (emptyAllocation (N := Fin 2) (M := Fin 1)) :=
        ⟨emptyAllocation_isFeasibleOn _ _, fun _ _ => by simp [welfareOn_eq_sum]⟩
      rw [optWelfare_eq_of_isOptimal hopt0]
      simp [welfareOn_eq_sum]
    rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, mul_zero]
    -- Meanwhile `OPT ≥ 1` (allocate `{0}` to agent `0`).
    have hopt_ge : (1 : ℝ) ≤ inst.opt := by
      let a0 : Allocation (Fin 2) (Fin 1) :=
        { bundle := fun i => if i = 0 then {0} else ∅
          disjoint := fun i j hij => by
            dsimp only [Function.onFun]
            fin_cases i <;> fin_cases j <;> simp_all }
      have hfeas : IsFeasibleOn Finset.univ Finset.univ a0 :=
        ⟨fun _ _ => Finset.subset_univ _, fun _ h => (h (Finset.mem_univ _)).elim⟩
      have hw : welfareOn Finset.univ (fun i X => inst.val i X inst.signal) a0 = 1 := by
        rw [welfareOn_eq_sum, Fin.sum_univ_two]
        simp [a0, inst, v]
      rw [← hw, InterdependentInstance.opt_eq]
      exact welfareOn_le_optWelfare hfeas
    linarith

/-- A classic (non-interdependent) online secretary algorithm on `r` agents and `m` items:
given non-interdependent valuations `w : Fin r → Finset (Fin m) → ℝ` and an arrival order
`π : Equiv.Perm (Fin r)`, it outputs an allocation of items to agents. -/
structure ClassicSecretaryAlg (r m : ℕ) where
  /-- Allocation produced for valuations `w` and arrival order `π`. -/
  run : (Fin r → Finset (Fin m) → ℝ) → Equiv.Perm (Fin r) → Allocation (Fin r) (Fin m)

/-- A classic secretary algorithm is `α`-competitive on a class of valuation profiles `P` if for
every profile `w` satisfying `P`, its expected welfare over uniform random arrival orders is at
least `OPT(w) / α`. -/
@[expose] def ClassicSecretaryAlg.IsCompetitive {r m : ℕ} (alg : ClassicSecretaryAlg r m)
    (P : (Fin r → Finset (Fin m) → ℝ) → Prop) (α : ℝ) : Prop :=
  ∀ w, P w →
    optWelfare Finset.univ w Finset.univ / α ≤
      expectPerm fun π => welfare w (alg.run w π)

/-- Canonical bijection between `Fin (n - k)` and `{x : Fin n // x ∉ A}` for `A.card = k`. -/
private noncomputable def complementEquiv {n k : ℕ} (A : Finset (Fin n)) (hA : A.card = k) :
    Fin (n - k) ≃ { x : Fin n // x ∉ A } :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hA])

/-- Algorithm 3 (`sec:framework`, `main.tex`, lines 527–540): given a classic secretary algorithm
`alg` on `n - ⌊n / 2⌋` agents, skip the first `k₁ = ⌊n / 2⌋` agents `\hat A`, form proxy
valuations `w_i(X) = v_i(X, s_{\hat A ∪ {i}})` for the remaining agents, and run `alg` on the
remaining agents in their arrival order. -/
noncomputable def frameworkAlloc {n m : ℕ}
    (inst : InterdependentInstance (Fin n) (Fin m))
    (alg : ClassicSecretaryAlg (n - n / 2) m) (σ : Equiv.Perm (Fin n)) :
    Allocation (Fin n) (Fin m) :=
  let k₁ := n / 2
  let Ahat := arrivedSet σ k₁
  have hA : Ahat.card = k₁ := card_arrivedSet σ (Nat.div_le_self n 2)
  let e₂ : Fin (n - k₁) ≃ { x : Fin n // x ∉ Ahat } := (permPrefixEquiv Ahat hA ⟨σ, rfl⟩).2
  let idx : Fin (n - k₁) ≃ { x : Fin n // x ∉ Ahat } := complementEquiv Ahat hA
  let w : Fin (n - k₁) → Finset (Fin m) → ℝ := fun j X => proxyVal inst Ahat (idx j).1 X
  let π : Equiv.Perm (Fin (n - k₁)) := e₂.trans idx.symm
  let out := alg.run w π
  { bundle := fun i =>
      if hi : i ∉ Ahat then out.bundle (idx.symm ⟨i, hi⟩) else ∅
    disjoint := by
      intro i₁ i₂ hne
      dsimp only [Function.onFun]
      by_cases h1 : i₁ ∈ Ahat <;> by_cases h2 : i₂ ∈ Ahat
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp only [h1, h2, not_false_eq_true, ↓reduceDIte]
        refine out.disjoint fun h => hne ?_
        exact congrArg Subtype.val (idx.symm.injective h) }

/-- Expected true social welfare of the Algorithm 3 `4α`-competitive framework. -/
noncomputable def frameworkExpectedWelfare {n m : ℕ}
    (inst : InterdependentInstance (Fin n) (Fin m))
    (alg : ClassicSecretaryAlg (n - n / 2) m) : ℝ :=
  expectPerm fun σ =>
    welfare (fun i X => inst.val i X inst.signal) (frameworkAlloc inst alg σ)

private theorem framework_proxy_congr {n m : ℕ}
    (inst : InterdependentInstance (Fin n) (Fin m))
    (alg : ClassicSecretaryAlg (n - n / 2) m)
    {A B : Finset (Fin n)} (hAB : A = B) (hA : A.card = n / 2) (hB : B.card = n / 2)
    (σ : Equiv.Perm (Fin n)) (hσA : arrivedSet σ (n / 2) = A) (hσB : arrivedSet σ (n / 2) = B) :
    (let idx := complementEquiv A hA
     let e₂ := (permPrefixEquiv A hA ⟨σ, hσA⟩).2
     let w : Fin (n - n / 2) → Finset (Fin m) → ℝ := fun j X => proxyVal inst A (idx j).1 X
     welfare w (alg.run w (e₂.trans idx.symm))) =
    (let idx := complementEquiv B hB
     let e₂ := (permPrefixEquiv B hB ⟨σ, hσB⟩).2
     let w : Fin (n - n / 2) → Finset (Fin m) → ℝ := fun j X => proxyVal inst B (idx j).1 X
     welfare w (alg.run w (e₂.trans idx.symm))) := by
  subst hAB
  rfl

/-- **Section 3.3 Framework (`sec:framework`, `main.tex`, lines 522–548)**: lifting any
`α`-competitive classic secretary algorithm (`α > 0`) via the 2-phase random-sampling framework
yields a `4α`-competitive algorithm for interdependent valuations that are subadditive over
signals. -/
theorem framework_4alpha_competitive {n m : ℕ} (hn : 1 ≤ n)
    (inst : InterdependentInstance (Fin n) (Fin m))
    (hsub_sig : ∀ i X, IsSubadditiveOverSignals (inst.val i X))
    (alg : ClassicSecretaryAlg (n - n / 2) m)
    (P : (Fin (n - n / 2) → Finset (Fin m) → ℝ) → Prop)
    {α : ℝ} (hα : 0 < α)
    (halg : alg.IsCompetitive P α)
    (hP : ∀ (Ahat : Finset (Fin n)) (e : Fin (n - n / 2) ≃ { x : Fin n // x ∉ Ahat }),
      P (fun j X => proxyVal inst Ahat (e j).1 X)) :
    inst.opt / (4 * α) ≤ frameworkExpectedWelfare inst alg := by
  let k₁ := n / 2
  have hk₁ : k₁ ≤ n := Nat.div_le_self n 2
  -- Step 1: Lower bound true welfare pointwise by proxy welfare on `univ \ Ahat`.
  have hmono_pt : ∀ σ : Equiv.Perm (Fin n),
      let Ahat := arrivedSet σ k₁
      have hA : Ahat.card = k₁ := card_arrivedSet σ hk₁
      let idx := complementEquiv Ahat hA
      let e₂ := (permPrefixEquiv Ahat hA ⟨σ, rfl⟩).2
      let w : Fin (n - k₁) → Finset (Fin m) → ℝ := fun j X => proxyVal inst Ahat (idx j).1 X
      welfare w (alg.run w (e₂.trans idx.symm)) ≤
        welfare (fun i X => inst.val i X inst.signal) (frameworkAlloc inst alg σ) := by
    intro σ
    dsimp only
    let Ahat := arrivedSet σ k₁
    have hA : Ahat.card = k₁ := card_arrivedSet σ hk₁
    let idx := complementEquiv Ahat hA
    let e₂ := (permPrefixEquiv Ahat hA ⟨σ, rfl⟩).2
    let w : Fin (n - k₁) → Finset (Fin m) → ℝ := fun j X => proxyVal inst Ahat (idx j).1 X
    let out := alg.run w (e₂.trans idx.symm)
    -- Map the sum over `Fin (n - k₁)` via `idx` to `Finset.univ \ Ahat`.
    have hsum_eq : welfare w out =
        ∑ i ∈ Finset.univ \ Ahat, proxyVal inst Ahat i ((frameworkAlloc inst alg σ).bundle i) := by
      unfold welfare
      refine Finset.sum_bij (fun j _ => (idx j).1) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, (idx j).2⟩
      · intro j₁ _ j₂ _ h; exact idx.injective (Subtype.ext h)
      · intro i hi
        have hnot : i ∉ Ahat := (Finset.mem_sdiff.1 hi).2
        refine ⟨idx.symm ⟨i, hnot⟩, Finset.mem_univ _, by simp⟩
      · intro j _
        have hnot : (idx j).1 ∉ Ahat := (idx j).2
        have hbd : (frameworkAlloc inst alg σ).bundle (idx j).1 = out.bundle j := by
          change (if hi : (idx j).1 ∉ Ahat then out.bundle (idx.symm ⟨(idx j).1, hi⟩) else ∅) =
            out.bundle j
          rw [dite_eq_left_of_eq_true (eq_true hnot)]
          congr 1
          exact idx.symm_apply_apply j
        rw [hbd]
    rw [hsum_eq]
    refine (Finset.sum_le_sum fun i _ => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
        inst.val_nonneg i _ _ inst.signal_nonneg)
    exact inst.val_mono_signal i _ _ _ (restrictSignal_nonneg inst.signal_nonneg _)
      (restrictSignal_le_self inst.signal_nonneg _)
  -- Step 2: Apply `expectPerm_two_phase` to the proxy welfare lower bound.
  let g : (Ahat : Finset (Fin n)) → (Fin (n - k₁) ≃ { x : Fin n // x ∉ Ahat }) → ℝ :=
    fun Ahat e₂ =>
      if hA : Ahat.card = k₁ then
        let idx := complementEquiv Ahat hA
        let w : Fin (n - k₁) → Finset (Fin m) → ℝ := fun j X => proxyVal inst Ahat (idx j).1 X
        welfare w (alg.run w (e₂.trans idx.symm))
      else 0
  have htwo := expectPerm_two_phase hk₁
    (fun σ =>
      let Ahat := arrivedSet σ k₁
      have hA : Ahat.card = k₁ := card_arrivedSet σ hk₁
      let idx := complementEquiv Ahat hA
      let e₂ := (permPrefixEquiv Ahat hA ⟨σ, rfl⟩).2
      let w : Fin (n - k₁) → Finset (Fin m) → ℝ := fun j X => proxyVal inst Ahat (idx j).1 X
      welfare w (alg.run w (e₂.trans idx.symm)))
    g
    (fun A hA e₁ e₂ => by
      let σSub := (permPrefixEquiv A hA).symm (e₁, e₂)
      have h1 : arrivedSet σSub.1 k₁ = A := σSub.2
      have h2 : (permPrefixEquiv A hA σSub).2 = e₂ := by simp [σSub]
      simp only [g, hA, ↓reduceDIte]
      have hcongr := framework_proxy_congr inst alg h1 (card_arrivedSet σSub.1 hk₁) hA σSub.1 rfl h1
      dsimp only at hcongr ⊢
      rw [hcongr]
      have hsub : (⟨σSub.1, h1⟩ : { σ : Equiv.Perm (Fin n) // arrivedSet σ k₁ = A }) = σSub := rfl
      rw [hsub, h2])
  have hexp_ge : ((n.choose k₁ : ℝ)⁻¹) *
      ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k₁,
        (((n - k₁).factorial : ℝ)⁻¹) *
          ∑ e₂ : Fin (n - k₁) ≃ { x : Fin n // x ∉ A }, g A e₂ ≤
      frameworkExpectedWelfare inst alg := by
    rw [← htwo]
    exact expectPerm_mono hmono_pt
  -- Step 3: For each `Ahat` of size `k₁`, the inner average over `e₂` equals `expectPerm` over
  -- `π : Equiv.Perm (Fin (n - k₁))`, hence `≥ OPT(univ \ Ahat, proxyVal inst Ahat; univ) / α`.
  have hinner : ∀ Ahat ∈ (Finset.univ : Finset (Fin n)).powersetCard k₁,
      optWelfare (Finset.univ \ Ahat) (proxyVal inst Ahat) Finset.univ / α ≤
        (((n - k₁).factorial : ℝ)⁻¹) *
          ∑ e₂ : Fin (n - k₁) ≃ { x : Fin n // x ∉ Ahat }, g Ahat e₂ := by
    intro Ahat hAhat
    have hA : Ahat.card = k₁ := (Finset.mem_powersetCard.1 hAhat).2
    let idx := complementEquiv Ahat hA
    let w : Fin (n - k₁) → Finset (Fin m) → ℝ := fun j X => proxyVal inst Ahat (idx j).1 X
    have hcomp := halg w (hP Ahat idx)
    let equivE : (Fin (n - k₁) ≃ { x : Fin n // x ∉ Ahat }) ≃ Equiv.Perm (Fin (n - k₁)) :=
      Equiv.equivCongr (Equiv.refl _) idx.symm
    have hsum_eq : ∑ e₂ : Fin (n - k₁) ≃ { x : Fin n // x ∉ Ahat }, g Ahat e₂ =
        ∑ π : Equiv.Perm (Fin (n - k₁)), welfare w (alg.run w π) := by
      have h1 : ∀ e₂, g Ahat e₂ = welfare w (alg.run w (equivE e₂)) := fun e₂ => by
        have heq : equivE e₂ = e₂.trans idx.symm := Equiv.ext fun _ => rfl
        simp [g, hA, idx, w, heq]
      simp_rw [h1]
      exact Fintype.sum_equiv equivE _ _ (fun _ => rfl)
    have hcard_p : (Fintype.card (Equiv.Perm (Fin (n - k₁))) : ℝ) = ((n - k₁).factorial : ℝ) := by
      rw [Fintype.card_perm, Fintype.card_fin]
    rw [hsum_eq, ← hcard_p]
    have hopt_eq : optWelfare (Finset.univ \ Ahat) (proxyVal inst Ahat) Finset.univ =
        optWelfare Finset.univ w Finset.univ := by
      refine le_antisymm ?_ ?_
      · obtain ⟨a, ha⟩ := exists_isOptimalAllocation (Finset.univ \ Ahat) (proxyVal inst Ahat)
          Finset.univ
        rw [optWelfare_eq_of_isOptimal ha]
        let b : Allocation (Fin (n - k₁)) (Fin m) :=
          { bundle := fun j => a.bundle (idx j).1
            disjoint := fun j₁ j₂ hne => a.disjoint fun h => hne (idx.injective (Subtype.ext h)) }
        have hb : IsFeasibleOn Finset.univ Finset.univ b :=
          ⟨fun _ _ => Finset.subset_univ _, fun _ h => (h (Finset.mem_univ _)).elim⟩
        have hw : welfareOn (Finset.univ \ Ahat) (proxyVal inst Ahat) a =
            welfareOn Finset.univ w b := by
          rw [welfareOn_eq_sum, welfareOn_eq_sum]
          symm
          refine Finset.sum_bij (fun j _ => (idx j).1) ?_ ?_ ?_ ?_
          · intro j _; exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, (idx j).2⟩
          · intro j₁ _ j₂ _ h; exact idx.injective (Subtype.ext h)
          · intro i hi
            have hnot : i ∉ Ahat := (Finset.mem_sdiff.1 hi).2
            exact ⟨idx.symm ⟨i, hnot⟩, Finset.mem_univ _, by simp⟩
          · intro _ _; rfl
        rw [hw]
        exact welfareOn_le_optWelfare hb
      · obtain ⟨b, hb⟩ := exists_isOptimalAllocation Finset.univ w Finset.univ
        rw [optWelfare_eq_of_isOptimal hb]
        let a : Allocation (Fin n) (Fin m) :=
          { bundle := fun i => if hi : i ∉ Ahat then b.bundle (idx.symm ⟨i, hi⟩) else ∅
            disjoint := by
              intro i₁ i₂ hne
              dsimp only [Function.onFun]
              by_cases h1 : i₁ ∈ Ahat <;> by_cases h2 : i₂ ∈ Ahat
              · simp [h1, h2]
              · simp [h1, h2]
              · simp [h1, h2]
              · simp only [h1, h2, not_false_eq_true, ↓reduceDIte]
                exact b.disjoint fun h => hne (congrArg Subtype.val (idx.symm.injective h)) }
        have ha : IsFeasibleOn (Finset.univ \ Ahat) Finset.univ a := by
          refine ⟨fun _ _ => Finset.subset_univ _, fun i hi => ?_⟩
          have hmem : i ∈ Ahat := by simpa [Finset.mem_sdiff] using hi
          simp [a, hmem]
        have hw : welfareOn Finset.univ w b =
            welfareOn (Finset.univ \ Ahat) (proxyVal inst Ahat) a := by
          rw [welfareOn_eq_sum, welfareOn_eq_sum]
          refine Finset.sum_bij (fun j _ => (idx j).1) ?_ ?_ ?_ ?_
          · intro j _; exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, (idx j).2⟩
          · intro j₁ _ j₂ _ h; exact idx.injective (Subtype.ext h)
          · intro i hi
            have hnot : i ∉ Ahat := (Finset.mem_sdiff.1 hi).2
            exact ⟨idx.symm ⟨i, hnot⟩, Finset.mem_univ _, by simp⟩
          · intro j _
            have hnot : (idx j).1 ∉ Ahat := (idx j).2
            have hbd : a.bundle (idx j).1 = b.bundle j := by
              change (if hi : (idx j).1 ∉ Ahat then b.bundle (idx.symm ⟨(idx j).1, hi⟩) else ∅) =
                b.bundle j
              rw [dite_eq_left_of_eq_true (eq_true hnot)]
              congr 1
              exact idx.symm_apply_apply j
            rw [hbd]
        rw [hw]
        exact welfareOn_le_optWelfare ha
    rw [hopt_eq]
    exact hcomp
  -- Step 4: Average `hinner` over `Ahat` and apply Lemma 2 (`lem_4_approx_random_sampling`).
  have hsum_in := Finset.sum_le_sum hinner
  rw [← Finset.sum_div] at hsum_in
  have hch_nn : 0 ≤ ((n.choose k₁ : ℝ)⁻¹) := inv_nonneg.2 (Nat.cast_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hsum_in hch_nn
  have hlem2 := lem_4_approx_random_sampling hn inst hsub_sig
  have hdiv_lem2 := div_le_div_of_nonneg_right hlem2 hα.le
  have hrearr : inst.opt / (4 * α) = inst.opt / 4 / α := by ring
  have hrearr2 : ((n.choose k₁ : ℝ)⁻¹) *
      ((∑ Ahat ∈ (Finset.univ : Finset (Fin n)).powersetCard k₁,
          optWelfare (Finset.univ \ Ahat) (proxyVal inst Ahat) Finset.univ) / α) =
      (((n.choose k₁ : ℝ)⁻¹) *
        ∑ Ahat ∈ (Finset.univ : Finset (Fin n)).powersetCard k₁,
          optWelfare (Finset.univ \ Ahat) (proxyVal inst Ahat) Finset.univ) / α := by ring
  rw [hrearr]
  rw [hrearr2] at hmul
  exact hdiv_lem2.trans (hmul.trans hexp_ge)

end RandomSamplingAndFramework

end Papers.arxiv_2507_23500
