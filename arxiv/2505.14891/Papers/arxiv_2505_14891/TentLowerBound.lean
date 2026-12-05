module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirza Ahad Baig, Krzysztof Pietrzak, "On
   the (in)security of Proofs-of-Space based Longest-Chain Blockchains", arXiv:2505.14891,
   https://arxiv.org/abs/2505.14891. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_14891.ExistingRules
public import Papers.arxiv_2505_14891.Impossibility

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tent Chain Selection Rule Lower Bound

Formalization of Theorem 2 (`thm:lowerBound`) from Section 2.6 and Appendix A.2 of
Mirza Ahad Baig and Krzysztof Pietrzak, *On the (in)security of Proofs-of-Space based
Longest-Chain Blockchains* (`arXiv:2505.14891`), together with concrete intended-domain
non-vacuity witnesses.

## Main definitions

- `tentLowerBound`: the lower bound `ρ · (φ · (1 + ε) · ((1 - 1 / φ) / ε) - ⌈log φ / log(1 + ε)⌉₊)`
  of Theorem 2 (`thm:lowerBound`).

## Main results

- `tentRuleLiberal_lowerBound`: lower bound under the liberal tent rule (ties awarded to the
  adversary).
- `tentRule_lowerBound`: lower bound under the order-independent, strictly antisymmetric tent
  rule `tentRule ε`.
- `tentRulePaper_lowerBound`: lower bound under the paper's literal tent rule `tentRulePaper ε`.
- `exists_chainSelectionRule_lowerBound`: exact existential statement of Theorem 2
  (`thm:lowerBound`).
- `nonvacuity_tentLowerBound_pos`, `nonvacuity_small_eps_highestWeightRule`: concrete
  intended-domain non-vacuity witnesses on `(φ = 2, ε = 1/10, ρ = 2)` and Figure 1's parameters
  `(φ = 2, ε = 1/100, ρ = 4)`.
-/

public section

namespace Papers.arxiv_2505_14891

/-! ### Theorem 2 Lower-Bound Expression and Core Lemmas -/

/-- Fork-length lower bound of Theorem 2 (`thm:lowerBound`, §2.6 & Appendix A.2):
`ρ · (φ · (1 + ε) · ((1 - 1 / φ) / ε) - ⌈log φ / log (1 + ε)⌉₊)`. -/
noncomputable def tentLowerBound (φ ε : ℝ) (ρ : ℕ) : ℝ :=
  (ρ : ℝ) * (φ * (1 + ε) * ((1 - 1 / φ) / ε) - (tentHalfWidth φ ε : ℝ))

/-- Every honest block in the post-fork suffix `[forkBase, round)` has space at most the
honest chain's maximal fork tent size `μ = forkTentSize ε honestChain advPrefix`. -/
theorem honest_space_le_forkTentSize {φ ε : ℝ} {ρ : ℕ} (hε : 0 < ε) (hρ : 1 ≤ ρ)
    {st : GameState} (hr : Reachable φ ε ρ st)
    (hcp : st.honestChain.commonPrefixLen st.advPrefix = st.forkBase)
    (hfb_lt : st.forkBase < st.round)
    {t : ℕ} (ht : t < st.honestChain.blocks.length) (hge : st.forkBase ≤ t) :
    (st.honestChain.blocks[t]'ht).space ≤ forkTentSize ε st.honestChain st.advPrefix := by
  have inv := hr.invariant hρ
  have hhon_len : st.honestChain.blocks.length = st.round := inv.honest_len
  let prof := st.honestChain.forkSuffix st.advPrefix
  have hprof_len : prof.length = st.round - st.forkBase := by
    simp only [prof, Chain.length_forkSuffix, Chain.forkLength_eq, hcp, inv.honest_len]
  have hprof_pos : 0 < prof.length := by omega
  have hprof_get : ∀ i : Fin prof.length,
      prof[i.val]'i.isLt = (st.honestChain.blocks[st.forkBase + i.val]'(by omega)).space := by
    intro i
    simp [prof, Chain.forkSuffix_eq, hcp, List.getElem_map]
  rw [forkTentSize_eq, le_maxTentSize_iff hε hprof_pos]
  refine ⟨⟨t - st.forkBase, by omega⟩, CoversTent.of_forall fun i => ?_⟩
  rw [hprof_get i, tentValue_eq]
  have hdist_eq : Nat.dist (st.forkBase + i.val) t = Nat.dist i.val (t - st.forkBase) := by
    simp only [Nat.dist]
    omega
  have hlip := hr.honest_space_le_mul_pow_dist hε hρ (x := t) (i := st.forkBase + i.val) ht
    (by omega)
  rw [hdist_eq] at hlip
  have hpow : 0 < (1 + ε) ^ Nat.dist i.val (t - st.forkBase) := pow_pos (by linarith) _
  exact (div_le_iff₀ hpow).mpr hlip

/-- Geometric lower bound from Appendix A.2:
`φ · (1 + ε) · ((1 - 1 / φ) / ε) - k ≤ ∑_{i=0}^{k-1} (φ / (1 + ε)^i - 1)`. -/
theorem tent_replot_sum_ge {φ ε : ℝ} (hφ : 1 < φ) (hε : 0 < ε) :
    φ * (1 + ε) * ((1 - 1 / φ) / ε) - (tentHalfWidth φ ε : ℝ) ≤
      ∑ i ∈ Finset.range (tentHalfWidth φ ε), (φ / (1 + ε) ^ i - 1) := by
  let k := tentHalfWidth φ ε
  have hφpos : 0 < φ := by linarith
  have h1e : 0 < 1 + ε := by linarith
  have hsum :
      ∑ i ∈ Finset.range k, (φ / (1 + ε) ^ i - 1) =
        φ * (((1 + ε) / ε) * (1 - ((1 + ε) ^ k)⁻¹)) - (k : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    congr 1
    have hfactor : ∀ i ∈ Finset.range k, φ / (1 + ε) ^ i = φ * ((1 + ε)⁻¹) ^ i := by
      intro i _
      rw [inv_pow, div_eq_mul_inv]
    rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum, geom_sum_inv_one_add hε k]
  rw [hsum]
  have hpeak : φ ≤ (1 + ε) ^ k := le_one_add_pow_tentHalfWidth hφ hε
  have hinv_le : ((1 + ε) ^ k)⁻¹ ≤ 1 / φ := by
    rw [one_div]
    exact inv_anti₀ hφpos hpeak
  have hsub : 1 - 1 / φ ≤ 1 - ((1 + ε) ^ k)⁻¹ := by linarith
  have hmul : φ * ((1 + ε) / ε) * (1 - 1 / φ) ≤ φ * ((1 + ε) / ε) * (1 - ((1 + ε) ^ k)⁻¹) :=
    mul_le_mul_of_nonneg_left hsub (by positivity)
  have hrew1 : φ * (1 + ε) * ((1 - 1 / φ) / ε) = φ * ((1 + ε) / ε) * (1 - 1 / φ) := by ring
  have hrew2 : φ * (((1 + ε) / ε) * (1 - ((1 + ε) ^ k)⁻¹)) =
      φ * ((1 + ε) / ε) * (1 - ((1 + ε) ^ k)⁻¹) := by ring
  linarith

/-- Sum of `replots[f i]` over an injective map `f : Fin k → Fin replots.length` is bounded by
`replots.sum`. -/
private theorem sum_getElem_le_list_sum {replots : List ℕ} {k : ℕ}
    (f : ℕ → Fin replots.length)
    (hinj : ∀ i₁ ∈ Finset.range k, ∀ i₂ ∈ Finset.range k, f i₁ = f i₂ → i₁ = i₂) :
    (∑ i ∈ Finset.range k, replots[(f i).val]'(f i).isLt) ≤ replots.sum := by
  have hsum_all : ∀ l : List ℕ, (∑ j : Fin l.length, l[j.val]'j.isLt) = l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.length_cons, Fin.sum_univ_succ, List.getElem_cons_zero,
        List.getElem_cons_succ, List.sum_cons, Fin.val_zero, Fin.val_succ]
      rw [ih]
  rw [← hsum_all replots]
  classical
  have himg :
      ∑ j ∈ (Finset.range k).image f, replots[j.val]'j.isLt =
        ∑ i ∈ Finset.range k, replots[(f i).val]'(f i).isLt := by
    exact Finset.sum_image (fun a ha b hb h => hinj a ha b hb h)
  rw [← himg]
  exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

/-! ### Theorem 2 (`thm:lowerBound`): Security Lower Bound for `Λ_tent` -/

/-- Strong form of Theorem 2 (`thm:lowerBound`, Appendix A.2): even under `tentRuleLiberal ε`
(which awards ties between distinct chains to the adversary), any `ℓ`-winning play of the
`(φ, ε, ρ, Λ_tent)`-forking game with `ρ ≥ 2` satisfies `tentLowerBound φ ε ρ ≤ ℓ`. -/
theorem tentRuleLiberal_lowerBound {φ ε : ℝ} {ρ ℓ : ℕ} (hφ : 1 < φ) (hε : 0 < ε) (hρ : 2 ≤ ρ)
    (hwin : CanWin φ ε ρ (tentRuleLiberal ε) ℓ) :
    tentLowerBound φ ε ρ ≤ (ℓ : ℝ) := by
  rw [canWin_iff] at hwin
  rcases hwin with ⟨st, ⟨hr, _, hlock, hlen_adv, hcp, hfb_lt, hrule, hfl⟩⟩
  have hρ1 : 1 ≤ ρ := by omega
  have inv := hr.invariant hρ1
  have hφpos : 0 < φ := by linarith
  have h1e : 0 < 1 + ε := by linarith
  have hhon_len : st.honestChain.blocks.length = st.round := inv.honest_len
  have hfl_eq : st.round - st.forkBase = ℓ := by
    have : st.honestChain.forkLength st.advPrefix = st.round - st.forkBase := by
      rw [Chain.forkLength_eq, hcp, inv.honest_len]
    omega
  have hℓpos : 0 < ℓ := by omega
  have hadv_suff_len : ℓ ≤ st.advSuffix.length := by
    rw [GameState.advChain_length, inv.honest_len, min_eq_left inv.forkBase_le] at hlen_adv
    omega
  -- Extract tent heights `μ ≤ μ̃` from `tentRuleLiberal = true`.
  rw [tentRuleLiberal_eq_true_iff] at hrule
  rcases hrule with ⟨_, hμ_le⟩
  let μ : ℝ := forkTentSize ε st.honestChain st.advPrefix
  let μTilde : ℝ := forkTentSize ε st.advPrefix st.honestChain
  have hμ_pos : 0 < μ := by
    have hfirst := honest_space_le_forkTentSize hε hρ1 hr hcp hfb_lt
      (t := st.forkBase) (by omega) le_rfl
    exact lt_of_lt_of_le (st.honestChain.blocks[st.forkBase]'(by omega)).space_pos hfirst
  -- Apply replot accounting with `M = μ / φ`.
  rcases inv.replot_accounting with ⟨replots, hrl, hrsum, hrbound⟩
  rw [hlock, add_zero, hfl_eq] at hrsum
  have hM_bound : ∀ t : ℕ, ∀ ht : t < st.honestChain.blocks.length, st.forkBase ≤ t →
      (st.honestChain.blocks[t]'ht).space ≤ (μ / φ) * φ := by
    intro t ht hge
    rw [div_mul_cancel₀ _ (ne_of_gt hφpos)]
    exact honest_space_le_forkTentSize hε hρ1 hr hcp hfb_lt ht hge
  -- Identify the adversarial fork suffix with `(st.advSuffix.take ℓ).map Block.space`.
  have hadv_pref_eq : st.advPrefix.blocks =
      st.honestChain.blocks.take st.forkBase ++ st.advSuffix.take ℓ := by
    simp only [GameState.advPrefix_blocks]
    rw [List.take_append]
    have htake_len : (st.honestChain.blocks.take st.forkBase).length = st.forkBase := by
      rw [List.length_take, hhon_len]; exact min_eq_left inv.forkBase_le
    rw [htake_len, hfl_eq]
    congr 1
    rw [List.take_of_length_le (by omega)]
  have hadv_cp : st.advPrefix.commonPrefixLen st.honestChain = st.forkBase := by
    rw [Chain.commonPrefixLen_comm]; exact hcp
  let advFork : List ℝ := st.advPrefix.forkSuffix st.honestChain
  have hadvFork_eq : advFork = (st.advSuffix.take ℓ).map Block.space := by
    simp only [advFork, Chain.forkSuffix_eq, hadv_cp, hadv_pref_eq]
    rw [List.drop_append]
    have htake_len : (st.honestChain.blocks.take st.forkBase).length = st.forkBase := by
      rw [List.length_take, hhon_len]; exact min_eq_left inv.forkBase_le
    simp [htake_len]
  have hadvFork_len : advFork.length = ℓ := by
    rw [hadvFork_eq, List.length_map, List.length_take]
    exact min_eq_left hadv_suff_len
  have hadvFork_pos : 0 < advFork.length := by omega
  -- Extract the center `xTilde : Fin advFork.length` attaining `μTilde`, hence covering `μ`.
  obtain ⟨xTilde, hxTilde_big⟩ := exists_coversTent_maxTentSize hε hadvFork_pos
  have hμ_le_max : μ ≤ maxTentSize ε advFork := by
    simpa [μ, advFork, forkTentSize_eq] using hμ_le
  have hxTilde : CoversTent ε advFork xTilde.val μ :=
    hxTilde_big.mono hε hμ_le_max
  -- Pointwise lower bound on each adversarial block's replot count `replots[j]`.
  have hrep_ge : ∀ j : Fin ℓ,
      φ / (1 + ε) ^ Nat.dist j.val xTilde.val - 1 ≤ (replots[j.val]'(by omega) : ℝ) := by
    intro j
    have hj_fork : j.val < advFork.length := by omega
    have hj_suff : j.val < st.advSuffix.length := by omega
    have hcov := hxTilde.le_at ⟨j.val, hj_fork⟩
    have hget_fork : advFork[j.val]'hj_fork = (st.advSuffix[j.val]'hj_suff).space := by
      have h1 : advFork[j.val]'hj_fork =
          ((st.advSuffix.take ℓ).map Block.space)[j.val]'(by
            rw [← hadvFork_eq]; exact hj_fork) := by
        simp only [hadvFork_eq]
      rw [h1, List.getElem_map, List.getElem_take]
    rw [hget_fork] at hcov
    have hup := hrbound (μ / φ) hM_bound j.val hj_suff
    have htrans : tentValue ε xTilde.val μ j.val ≤
        (1 + (replots[j.val]'(by omega) : ℝ)) * (μ / φ) := le_trans hcov hup
    rw [tentValue_eq] at htrans
    have hMpos : 0 < μ / φ := div_pos hμ_pos hφpos
    have hpow : (1 + ε) ^ Nat.dist j.val xTilde.val ≠ 0 := ne_of_gt (pow_pos h1e _)
    have hdiv : μ / (1 + ε) ^ Nat.dist j.val xTilde.val / (μ / φ) ≤
        1 + (replots[j.val]'(by omega) : ℝ) := (div_le_iff₀ hMpos).mpr htrans
    have hsimp : μ / (1 + ε) ^ Nat.dist j.val xTilde.val / (μ / φ) =
        φ / (1 + ε) ^ Nat.dist j.val xTilde.val := by
      field_simp [ne_of_gt hμ_pos, ne_of_gt hφpos, hpow]
    linarith
  -- Case split following Appendix A.2 on whether the tent has a full arm of length `k` inside `ℓ`.
  let k := tentHalfWidth φ ε
  have hk1 : 1 ≤ k := tentHalfWidth_pos hφ hε
  by_cases hleft : k - 1 ≤ xTilde.val
  · -- Case 1a: left arm `xTilde - 0, xTilde - 1, ..., xTilde - (k - 1)` lies in `[0, ℓ)`.
    let f : ℕ → Fin replots.length := fun i =>
      if h : i < k then ⟨xTilde.val - i, by omega⟩ else ⟨0, by omega⟩
    have hsum_le : (∑ i ∈ Finset.range k, replots[(f i).val]'(f i).isLt) ≤ replots.sum := by
      refine sum_getElem_le_list_sum f fun i₁ hi₁ i₂ hi₂ heq => ?_
      have h1 : i₁ < k := Finset.mem_range.mp hi₁
      have h2 : i₂ < k := Finset.mem_range.mp hi₂
      have hval : (f i₁).val = (f i₂).val := congrArg Fin.val heq
      simp only [f, h1, h2, ↓reduceDIte] at hval
      omega
    have hsum_ge :
        ∑ i ∈ Finset.range k, (φ / (1 + ε) ^ i - 1) ≤ (replots.sum : ℝ) := by
      calc
        ∑ i ∈ Finset.range k, (φ / (1 + ε) ^ i - 1)
            ≤ ∑ i ∈ Finset.range k, (replots[(f i).val]'(f i).isLt : ℝ) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hik : i < k := Finset.mem_range.mp hi
              have hdist : Nat.dist (xTilde.val - i) xTilde.val = i := by
                have hle : xTilde.val - i ≤ xTilde.val := Nat.sub_le _ _
                rw [Nat.dist_eq_sub_of_le hle]
                omega
              have hr_i := hrep_ge ⟨xTilde.val - i, by omega⟩
              rw [hdist] at hr_i
              simpa [f, hik] using hr_i
        _ = ((∑ i ∈ Finset.range k, replots[(f i).val]'(f i).isLt : ℕ) : ℝ) := by
              rw [Nat.cast_sum]
        _ ≤ (replots.sum : ℝ) := by exact_mod_cast hsum_le
    have hgeom := tent_replot_sum_ge hφ hε
    have hreal_hrsum : (ρ : ℝ) * (replots.sum : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hrsum
    unfold tentLowerBound
    have h1 : (ρ : ℝ) * (φ * (1 + ε) * ((1 - 1 / φ) / ε) - (k : ℝ)) ≤
        (ρ : ℝ) * (replots.sum : ℝ) :=
      mul_le_mul_of_nonneg_left (le_trans hgeom hsum_ge) (Nat.cast_nonneg ρ)
    exact le_trans h1 hreal_hrsum
  · by_cases hright : xTilde.val + (k - 1) < ℓ
    · -- Case 1b: right arm `xTilde + 0, xTilde + 1, ..., xTilde + (k - 1)` lies in `[0, ℓ)`.
      let f : ℕ → Fin replots.length := fun i =>
        if h : i < k then ⟨xTilde.val + i, by omega⟩ else ⟨0, by omega⟩
      have hsum_le : (∑ i ∈ Finset.range k, replots[(f i).val]'(f i).isLt) ≤ replots.sum := by
        refine sum_getElem_le_list_sum f fun i₁ hi₁ i₂ hi₂ heq => ?_
        have h1 : i₁ < k := Finset.mem_range.mp hi₁
        have h2 : i₂ < k := Finset.mem_range.mp hi₂
        have hval : (f i₁).val = (f i₂).val := congrArg Fin.val heq
        simp only [f, h1, h2, ↓reduceDIte] at hval
        omega
      have hsum_ge :
          ∑ i ∈ Finset.range k, (φ / (1 + ε) ^ i - 1) ≤ (replots.sum : ℝ) := by
        calc
          ∑ i ∈ Finset.range k, (φ / (1 + ε) ^ i - 1)
              ≤ ∑ i ∈ Finset.range k, (replots[(f i).val]'(f i).isLt : ℝ) := by
                refine Finset.sum_le_sum fun i hi => ?_
                have hik : i < k := Finset.mem_range.mp hi
                have hdist : Nat.dist (xTilde.val + i) xTilde.val = i := by
                  have hle : xTilde.val ≤ xTilde.val + i := Nat.le_add_right _ _
                  rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hle]
                  omega
                have hr_i := hrep_ge ⟨xTilde.val + i, by omega⟩
                rw [hdist] at hr_i
                simpa [f, hik] using hr_i
          _ = ((∑ i ∈ Finset.range k, replots[(f i).val]'(f i).isLt : ℕ) : ℝ) := by
                rw [Nat.cast_sum]
          _ ≤ (replots.sum : ℝ) := by exact_mod_cast hsum_le
      have hgeom := tent_replot_sum_ge hφ hε
      have hreal_hrsum : (ρ : ℝ) * (replots.sum : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hrsum
      unfold tentLowerBound
      have h1 : (ρ : ℝ) * (φ * (1 + ε) * ((1 - 1 / φ) / ε) - (k : ℝ)) ≤
          (ρ : ℝ) * (replots.sum : ℝ) :=
        mul_le_mul_of_nonneg_left (le_trans hgeom hsum_ge) (Nat.cast_nonneg ρ)
      exact le_trans h1 hreal_hrsum
    · -- Case 2: both arms have length `< k - 1`, so every block in `[0, ℓ)` exceeds `μ / φ`
      -- and requires at least `1` replot, contradicting `2 * ℓ ≤ ρ * ℓ ≤ ρ * replots.sum ≤ ℓ`.
      have hevery_ge1 : ∀ j : Fin ℓ, 1 ≤ replots[j.val]'(by omega) := by
        intro j
        have hdist_le : Nat.dist j.val xTilde.val ≤ k - 1 := by
          simp only [Nat.dist]
          omega
        have hpow_le : (1 + ε) ^ Nat.dist j.val xTilde.val ≤ (1 + ε) ^ (k - 1) :=
          pow_le_pow_right₀ (by linarith) hdist_le
        have hpow_lt : (1 + ε) ^ Nat.dist j.val xTilde.val < φ :=
          lt_of_le_of_lt hpow_le (one_add_pow_tentHalfWidth_sub_one_lt hφ hε)
        have hpow_pos : 0 < (1 + ε) ^ Nat.dist j.val xTilde.val := pow_pos h1e _
        have hgt1 : 1 < φ / (1 + ε) ^ Nat.dist j.val xTilde.val := (one_lt_div hpow_pos).mpr hpow_lt
        have hrj := hrep_ge j
        have hr_pos : (0 : ℝ) < (replots[j.val]'(by omega) : ℝ) := by linarith
        have : 0 < replots[j.val]'(by omega) := by exact_mod_cast hr_pos
        omega
      let g : ℕ → Fin replots.length := fun i =>
        if h : i < ℓ then ⟨i, by omega⟩ else ⟨0, by omega⟩
      have hsum_le : (∑ i ∈ Finset.range ℓ, replots[(g i).val]'(g i).isLt) ≤ replots.sum := by
        refine sum_getElem_le_list_sum g fun i₁ hi₁ i₂ hi₂ heq => ?_
        have h1 : i₁ < ℓ := Finset.mem_range.mp hi₁
        have h2 : i₂ < ℓ := Finset.mem_range.mp hi₂
        have hval : (g i₁).val = (g i₂).val := congrArg Fin.val heq
        simp only [g, h1, h2, ↓reduceDIte] at hval
        exact hval
      have hℓ_le_sum : ℓ ≤ replots.sum := by
        calc
          ℓ = ∑ _i ∈ Finset.range ℓ, 1 := by simp
          _ ≤ ∑ i ∈ Finset.range ℓ, replots[(g i).val]'(g i).isLt := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hiℓ : i < ℓ := Finset.mem_range.mp hi
              simpa [g, hiℓ] using hevery_ge1 ⟨i, hiℓ⟩
          _ ≤ replots.sum := hsum_le
      have hcontra : 2 * ℓ ≤ ℓ := by
        calc
          2 * ℓ ≤ ρ * ℓ := Nat.mul_le_mul_right ℓ hρ
          _ ≤ ρ * replots.sum := Nat.mul_le_mul_left ρ hℓ_le_sum
          _ ≤ ℓ := hrsum
      omega

/-- Theorem 2 (`thm:lowerBound`) for the order-independent, strictly antisymmetric tent chain
selection rule `tentRule ε`: any `ℓ`-winning play requires `ℓ ≥ tentLowerBound φ ε ρ`. -/
theorem tentRule_lowerBound {φ ε : ℝ} {ρ ℓ : ℕ} (hφ : 1 < φ) (hε : 0 < ε) (hρ : 2 ≤ ρ)
    (hwin : CanWin φ ε ρ (tentRule ε) ℓ) :
    tentLowerBound φ ε ρ ≤ (ℓ : ℝ) := by
  apply tentRuleLiberal_lowerBound hφ hε hρ
  rw [canWin_iff] at hwin ⊢
  rcases hwin with ⟨st, h⟩
  exact ⟨st, ⟨h.reachable, h.forking, h.lock_zero, h.adv_len_ge, h.common_prefix, h.forkBase_lt,
    tentRuleLiberal_of_tentRule h.rule_wins, h.fork_len⟩⟩

/-- Theorem 2 (`thm:lowerBound`) for the paper's literal tent rule `tentRulePaper ε`
(`Λ_tent(C, C̃) = 0 ↔ μ ≥ μ̃`): any `ℓ`-winning play requires `ℓ ≥ tentLowerBound φ ε ρ`. -/
theorem tentRulePaper_lowerBound {φ ε : ℝ} {ρ ℓ : ℕ} (hφ : 1 < φ) (hε : 0 < ε) (hρ : 2 ≤ ρ)
    (hwin : CanWin φ ε ρ (tentRulePaper ε) ℓ) :
    tentLowerBound φ ε ρ ≤ (ℓ : ℝ) := by
  apply tentRule_lowerBound hφ hε hρ
  rw [canWin_iff] at hwin ⊢
  rcases hwin with ⟨st, h⟩
  exact ⟨st, ⟨h.reachable, h.forking, h.lock_zero, h.adv_len_ge, h.common_prefix, h.forkBase_lt,
    tentRule_of_tentRulePaper h.rule_wins, h.fork_len⟩⟩

/-- Theorem 2 (`thm:lowerBound`, §2.6 & Appendix A.2): for any `φ > 1`, `ε > 0`, `ρ ≥ 2`, there
exists an order-independent, strictly antisymmetric chain selection rule `Λ_tent` for which no
adversary can win the `(φ, ε, ρ, Λ_tent)`-forking game in fewer than `tentLowerBound φ ε ρ`
steps. -/
theorem exists_chainSelectionRule_lowerBound {φ ε : ℝ} {ρ : ℕ}
    (hφ : 1 < φ) (hε : 0 < ε) (hρ : 2 ≤ ρ) :
    ∃ Λ : ChainSelectionRule,
      IsOrderIndependent Λ ∧ IsAntisymmetricRule Λ ∧
      ∀ ℓ : ℕ, (ℓ : ℝ) < tentLowerBound φ ε ρ → ¬ CanWin φ ε ρ Λ ℓ := by
  refine ⟨tentRule ε, tentRule_isOrderIndependent ε, tentRule_isAntisymmetric ε, ?_⟩
  intro ℓ hlt hwin
  have hge := tentRule_lowerBound hφ hε hρ hwin
  linarith

/-! ### Concrete Intended-Domain Non-Vacuity Witnesses -/

/-- Non-vacuity witness for Theorems 1 and 2 on intended-domain parameters `(2, 1/10, 2)`:
`tentLowerBound 2 (1/10) 2 ≥ 6 > 0`, so `tentRule (1/10)` genuinely blocks forks of length `5`
while Theorem 1 guarantees an attack at `impossibilityForkLength 2 (1/10) 2`. -/
theorem nonvacuity_tentLowerBound_pos :
    (6 : ℝ) ≤ tentLowerBound 2 (1 / 10) 2 ∧
      ¬ CanWin 2 (1 / 10) 2 (tentRule (1 / 10)) 5 ∧
      CanWin 2 (1 / 10) 2 (tentRule (1 / 10)) (impossibilityForkLength 2 (1 / 10) 2) := by
  have hk_le : tentHalfWidth 2 (1 / 10) ≤ 8 :=
    tentHalfWidth_le_of_le_pow (by norm_num) (by norm_num) (by norm_num)
  have hlb : (6 : ℝ) ≤ tentLowerBound 2 (1 / 10) 2 := by
    unfold tentLowerBound
    have hk_real : (tentHalfWidth 2 (1 / 10) : ℝ) ≤ 8 := by exact_mod_cast hk_le
    linarith
  refine ⟨hlb, ?_, ?_⟩
  · intro hwin
    have hge := tentRule_lowerBound (φ := 2) (ε := 1 / 10) (ρ := 2) (by norm_num) (by norm_num)
      (by omega) hwin
    linarith
  · exact impossibility_result (by norm_num) (by norm_num) (by omega)
      (tentRule (1 / 10)) (tentRule_isOrderIndependent (1 / 10))

/-- Non-vacuity witness recovering the paper's literal Lemma 1 fork length `⌈φ / ε⌉₊ = 200` on
Figure 1's parameters `(φ = 2, ε = 1/100, ρ = 4)`. -/
theorem nonvacuity_small_eps_highestWeightRule :
    ⌈(2 : ℝ) / (1 / 100)⌉₊ = 200 ∧
      CanWin (2 : ℝ) (1 / 100) 4 highestWeightRule ⌈(2 : ℝ) / (1 / 100)⌉₊ := by
  have hceil : ⌈(2 : ℝ) / (1 / 100)⌉₊ = 200 := by norm_num
  refine ⟨hceil, ?_⟩
  apply highestWeightRule_canWin_literal_of_small_eps (by norm_num) (by norm_num)
  rw [hceil]
  have hpow_le : (1 + (1 / 100 : ℝ)) ^ 200 ≤ 101 := by
    have h1 : (1 + (1 / 100 : ℝ)) ≤ Real.exp (1 / 100) := by
      linarith [Real.add_one_le_exp (1 / 100 : ℝ)]
    have h2 : (1 + (1 / 100 : ℝ)) ^ 200 ≤ (Real.exp (1 / 100)) ^ 200 :=
      pow_le_pow_left₀ (by norm_num) h1 200
    have h3 : (Real.exp (1 / 100)) ^ 200 = Real.exp 1 ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      norm_num
    have h4 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h5 : Real.exp 1 ^ 2 < 9 := by nlinarith [Real.exp_pos 1]
    linarith
  have hinv_ge : (101 : ℝ)⁻¹ ≤ ((1 + (1 / 100 : ℝ)) ^ 200)⁻¹ :=
    inv_anti₀ (by positivity) hpow_le
  nlinarith

end Papers.arxiv_2505_14891
