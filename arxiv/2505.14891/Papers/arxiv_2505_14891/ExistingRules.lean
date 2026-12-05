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

public import Papers.arxiv_2505_14891.ForkingGame
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Forking Existing Chain Selection Rules

Formalization of Section 2.5 ("Forking Existing Rules") of
Mirza Ahad Baig and Krzysztof Pietrzak, *On the (in)security of Proofs-of-Space based
Longest-Chain Blockchains* (`arXiv:2505.14891`).

## Main results

- `highestWeightRule_not_canWin_of_lt`, `highestWeightRule_literal_counterexample`: disproof
  of the literal Lemma 1 fork length `⌈φ / ε⌉₊` under the step-by-step game rules (for instance
  at `φ = 2, ε = 1, ρ = 3`, where `⌈φ / ε⌉₊ = 2` is unwinnable).
- `highestWeightRule_canWin_of_ge`, `highestWeightRule_canWin`,
  `highestWeightRule_canWin_literal_of_small_eps`: exact characterization for `ℓ < ρ`, the
  universal repaired bound `⌈φ * (1 + ε) / ε⌉₊`, and recovery of the paper's `⌈φ / ε⌉₊` bound
  in the small-`ε` regime.
- `genesisRule_canWin`: Lemma 2 (`lem:genesis`), showing the `(φ, ε, ρ, Λ_genesis^k)`-game
  can be `ℓ`-won for `ℓ = ⌈φ⌉₊ * k * ρ`.
-/

public section

namespace Papers.arxiv_2505_14891

/-! ### Geometric Series Helpers -/

/-- Closed form for the geometric series of `(1 + ε)⁻¹`:
`∑_{t=0}^{n-1} ((1 + ε)⁻¹)^t = ((1 + ε) / ε) * (1 - ((1 + ε)^n)⁻¹)`. -/
theorem geom_sum_inv_one_add {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∑ t ∈ Finset.range n, ((1 + ε)⁻¹) ^ t = ((1 + ε) / ε) * (1 - ((1 + ε) ^ n)⁻¹) := by
  have h1e_ne : (1 + ε : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hε_ne : ε ≠ 0 := ne_of_gt hε
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ, inv_pow]
    field_simp [h1e_ne, hε_ne]
    ring

private theorem list_sum_map_range (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ t ∈ Finset.range n, f t := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, Finset.sum_range_succ, ih]

/-- For any pivot `x* < n`, the two-sided distance sum `∑_{x=0}^{n-1} ((1 + ε)⁻¹)^{|x - x*|}`
is bounded below by the one-sided geometric sum `∑_{r=0}^{n-1} ((1 + ε)⁻¹)^r`. -/
private theorem sum_inv_pow_dist_ge_geom {ε : ℝ} (hε : 0 < ε) {n : ℕ} (xstar : Fin n) :
    ∑ r ∈ Finset.range n, ((1 + ε)⁻¹) ^ r ≤
      ∑ x : Fin n, ((1 + ε)⁻¹) ^ Nat.dist x.val xstar.val := by
  have hr_pos : 0 < (1 + ε)⁻¹ := inv_pos.mpr (by linarith)
  have hr_le : (1 + ε)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  let r : ℝ := (1 + ε)⁻¹
  let a : ℕ := xstar.val
  let b : ℕ := n - 1 - a
  have hab : (a + 1) + b = n := by omega
  have hsplit_lhs : ∑ t ∈ Finset.range n, r ^ t =
      (∑ t ∈ Finset.range (a + 1), r ^ t) + ∑ j ∈ Finset.range b, r ^ (a + 1 + j) := by
    rw [← hab, Finset.sum_range_add]
  have hsplit_rhs : ∑ x : Fin n, r ^ Nat.dist x.val a =
      (∑ t ∈ Finset.range (a + 1), r ^ (a - t)) + ∑ j ∈ Finset.range b, r ^ (j + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun x => r ^ Nat.dist x a), ← hab, Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl fun t ht => ?_
      have hta : t ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      rw [Nat.dist_eq_sub_of_le hta]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hge : a ≤ a + 1 + j := by omega
      rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hge]
      congr 1
      omega
  have hleft_eq : ∑ t ∈ Finset.range (a + 1), r ^ (a - t) = ∑ t ∈ Finset.range (a + 1), r ^ t := by
    simpa [Nat.succ_sub_succ_eq_sub] using Finset.sum_range_reflect (fun t => r ^ t) (a + 1)
  have hright_le : ∑ j ∈ Finset.range b, r ^ (a + 1 + j) ≤ ∑ j ∈ Finset.range b, r ^ (j + 1) := by
    refine Finset.sum_le_sum fun j _ => ?_
    exact pow_le_pow_of_le_one (le_of_lt hr_pos) hr_le (by omega)
  change ∑ t ∈ Finset.range n, r ^ t ≤ ∑ x : Fin n, r ^ Nat.dist x.val a
  rw [hsplit_lhs, hsplit_rhs, hleft_eq]
  linarith

/-! ### Lemma 1: Highest-Weight Rule `Λ_w` (§2.5) -/

/-- Advance `n` rounds while decreasing space by the maximal factor `(1 + ε)⁻¹` in each round
and leaving `advSuffix` unchanged. -/
private theorem reach_decreasing_idle {φ ε : ℝ} {ρ : ℕ} (hφ : 1 < φ) (hε : 0 < ε) (n : ℕ)
    {st : GameState} (hr : Reachable φ ε ρ st) (hlock : st.lock = 0)
    (hfork : st.forking = true) :
    Reachable φ ε ρ
      { round := st.round + n
        lock := 0
        advSpace := st.advSpace * ((1 + ε)⁻¹) ^ n
        advSpace_pos := mul_pos st.advSpace_pos (pow_pos (inv_pos.mpr (by linarith)) n)
        honestChain := ⟨st.honestChain.blocks ++
          (List.range n).map (fun t =>
            ⟨st.advSpace * ((1 + ε)⁻¹) ^ (t + 1) * φ,
              mul_pos (mul_pos st.advSpace_pos (pow_pos (inv_pos.mpr (by linarith)) (t + 1)))
                (by linarith), 0⟩)⟩
        forkBase := st.forkBase
        advSuffix := st.advSuffix
        forking := true } := by
  induction n with
  | zero =>
    have heq :
        ({ round := st.round + 0
           lock := 0
           advSpace := st.advSpace * ((1 + ε)⁻¹) ^ 0
           advSpace_pos := mul_pos st.advSpace_pos (pow_pos (inv_pos.mpr (by linarith)) 0)
           honestChain := ⟨st.honestChain.blocks ++
             (List.range 0).map (fun t =>
               ⟨st.advSpace * ((1 + ε)⁻¹) ^ (t + 1) * φ,
                 mul_pos (mul_pos st.advSpace_pos (pow_pos (inv_pos.mpr (by linarith)) (t + 1)))
                   (by linarith), 0⟩)⟩
           forkBase := st.forkBase
           advSuffix := st.advSuffix
           forking := true } : GameState) = st := by
      cases st
      simp_all
    rw [heq]
    exact hr
  | succ m ih =>
    have h1e : 0 < 1 + ε := by linarith
    have hlo : (1 + ε)⁻¹ ≤ (1 + ε)⁻¹ := le_rfl
    have hhi : (1 + ε)⁻¹ ≤ 1 + ε :=
      le_trans (inv_le_one_of_one_le₀ (by linarith)) (by linarith)
    let stMid : GameState :=
      { round := st.round + m
        lock := 0
        advSpace := st.advSpace * ((1 + ε)⁻¹) ^ m
        advSpace_pos := mul_pos st.advSpace_pos (pow_pos (inv_pos.mpr h1e) m)
        honestChain := ⟨st.honestChain.blocks ++
          (List.range m).map (fun t =>
            ⟨st.advSpace * ((1 + ε)⁻¹) ^ (t + 1) * φ,
              mul_pos (mul_pos st.advSpace_pos (pow_pos (inv_pos.mpr h1e) (t + 1)))
                (by linarith), 0⟩)⟩
        forkBase := st.forkBase
        advSuffix := st.advSuffix
        forking := true }
    have hst := GameStep.bootstrap (st := stMid) (ρ := ρ) hφ hε (1 + ε)⁻¹ hlo hhi rfl [] (by simp)
    have hr' := Reachable.step ih hst
    convert hr' using 1
    refine GameState.ext (by simp [stMid]; omega) (by simp) ?_ ?_ (by simp [stMid])
      (by simp [stMid]) (by simp)
    · simp only [stMid, pow_succ]
      ring
    · apply Chain.ext
      simp only [stMid, advanceHonest_blocks, List.range_succ, List.map_append, List.map_singleton,
        List.append_assoc]
      congr 3
      apply Block.ext
      · simp only [pow_succ]
        ring
      · rfl

/-- Sharp sufficient condition for winning the `(φ, ε, ρ, Λ_w)`-game in `ℓ ≥ 1` steps:
whenever `φ * ((1 + ε) / ε) * (1 - ((1 + ε)^ℓ)⁻¹) ≤ ℓ`, bootstrapping `ℓ` blocks at round `1`
and then decreasing honest space maximally wins the highest-weight rule `Λ_w`. -/
theorem highestWeightRule_canWin_of_ge {φ ε : ℝ} {ρ ℓ : ℕ} (hφ : 1 < φ) (hε : 0 < ε)
    (hℓ : 1 ≤ ℓ) (hbound : φ * ((1 + ε) / ε) * (1 - ((1 + ε) ^ ℓ)⁻¹) ≤ (ℓ : ℝ)) :
    CanWin φ ε ρ highestWeightRule ℓ := by
  have hφpos : 0 < φ := by linarith
  have hsA0 : 0 < (1 : ℝ) / φ := div_pos zero_lt_one hφpos
  have hr0 : Reachable φ ε ρ (GameState.init (1 / φ) hsA0) := Reachable.init (1 / φ) hsA0
  let advBlk : Block := ⟨1 / φ, hsA0, 0⟩
  let honBlk0 : Block := ⟨1, zero_lt_one, 0⟩
  have h1lo : (1 + ε)⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (by linarith)
  have h1hi : (1 : ℝ) ≤ 1 + ε := by linarith
  have hst1 := GameStep.bootstrap (st := GameState.init (1 / φ) hsA0) (ρ := ρ)
    hφ hε 1 h1lo h1hi (GameState.init_lock _ _) (List.replicate ℓ advBlk) (by
      intro b hb
      rcases List.mem_replicate.mp hb with ⟨_, rfl⟩
      simp [advBlk])
  have hr1 := Reachable.step hr0 hst1
  have hr2 := reach_decreasing_idle hφ hε (ℓ - 1) hr1 rfl rfl
  let stEnd : GameState :=
    { round := ℓ
      lock := 0
      advSpace := (1 / φ) * ((1 + ε)⁻¹) ^ (ℓ - 1)
      advSpace_pos := mul_pos hsA0 (pow_pos (inv_pos.mpr (by linarith)) (ℓ - 1))
      honestChain := ⟨honBlk0 ::
        (List.range (ℓ - 1)).map (fun t =>
          ⟨((1 + ε)⁻¹) ^ (t + 1), pow_pos (inv_pos.mpr (by linarith)) (t + 1), 0⟩)⟩
      forkBase := 0
      advSuffix := List.replicate ℓ advBlk
      forking := true }
  have hreach_end : Reachable φ ε ρ stEnd := by
    convert hr2 using 1
    refine GameState.ext (by simp [stEnd]; omega) rfl (by simp [stEnd]) ?_
      (by simp [stEnd]) (by simp [stEnd]) rfl
    apply Chain.ext
    simp only [stEnd, advanceHonest_blocks, GameState.init_honestChain, Chain.genesis_blocks,
      List.nil_append, List.singleton_append, GameState.init_advSpace]
    congr 1
    · apply Block.ext
      · simp only [honBlk0]
        field_simp [ne_of_gt hφpos]
      · rfl
    · refine List.map_congr_left fun t _ => ?_
      apply Block.ext
      · field_simp [ne_of_gt hφpos]
      · rfl
  have hne : honBlk0 ≠ advBlk := by
    intro h
    have hs := congrArg Block.space h
    simp only [honBlk0, advBlk] at hs
    have hmul : φ * 1 = φ * (1 / φ) := congrArg (φ * ·) hs
    have : φ = 1 := by
      have h1 : φ * (1 / φ) = 1 := by field_simp [ne_of_gt hφpos]
      linarith
    linarith
  have hadv_pref : stEnd.advPrefix.blocks = List.replicate ℓ advBlk := by
    simp only [GameState.advPrefix_blocks, stEnd, List.take_zero, List.nil_append]
    rw [List.take_of_length_le (by simp)]
  have hcp0 : stEnd.honestChain.commonPrefixLen stEnd.advPrefix = 0 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0)
    have h2 : stEnd.advPrefix.blocks = advBlk :: List.replicate m advBlk := by
      rw [hadv_pref, hm, List.replicate_succ]
    exact Chain.commonPrefixLen_eq_zero_of_cons_ne rfl h2 hne
  rw [canWin_iff]
  refine ⟨stEnd, ⟨hreach_end, rfl, rfl, ?_, hcp0, by simp [stEnd]; omega, ?_, ?_⟩⟩
  · simp [stEnd]
  · rw [highestWeightRule_eq_true_iff, Chain.totalWeight_eq_one_add_list_sum,
      Chain.totalWeight_eq_one_add_list_sum, hadv_pref]
    have hhon_sum : (stEnd.honestChain.blocks.map Block.space).sum =
        ∑ t ∈ Finset.range ℓ, ((1 + ε)⁻¹) ^ t := by
      change ((honBlk0 ::
        (List.range (ℓ - 1)).map (fun t =>
          ⟨((1 + ε)⁻¹) ^ (t + 1), pow_pos (inv_pos.mpr (by linarith)) (t + 1), 0⟩)).map
        Block.space).sum = ∑ t ∈ Finset.range ℓ, ((1 + ε)⁻¹) ^ t
      simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, honBlk0,
        list_sum_map_range]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0)
      simp only [Nat.succ_sub_one]
      rw [Finset.sum_range_succ']
      ring
    rw [hhon_sum, geom_sum_inv_one_add hε ℓ]
    have hadv_sum : ((List.replicate ℓ advBlk).map Block.space).sum = (ℓ : ℝ) / φ := by
      simp [advBlk, List.map_replicate, List.sum_replicate, nsmul_eq_mul, div_eq_mul_inv]
    rw [hadv_sum]
    have hdiv : ((1 + ε) / ε) * (1 - ((1 + ε) ^ ℓ)⁻¹) ≤ (ℓ : ℝ) / φ := by
      rw [le_div_iff₀ hφpos]
      linarith
    linarith
  · rw [Chain.forkLength_eq, hcp0, Nat.sub_zero]
    simp only [stEnd, Chain.length_mk, List.length_cons, List.length_map, List.length_range]
    omega

/-- Repaired Lemma 1 (§2.5): for all `φ > 1`, `ε > 0`, `ρ ≥ 1`, the `(φ, ε, ρ, Λ_w)`-game can
be `ℓ`-won for `ℓ = ⌈φ * (1 + ε) / ε⌉₊`. -/
theorem highestWeightRule_canWin {φ ε : ℝ} {ρ : ℕ} (hφ : 1 < φ) (hε : 0 < ε) :
    CanWin φ ε ρ highestWeightRule ⌈φ * (1 + ε) / ε⌉₊ := by
  have hpos : 0 < φ * (1 + ε) / ε := by positivity
  have hℓ1 : 1 ≤ ⌈φ * (1 + ε) / ε⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    intro h
    have := Nat.ceil_eq_zero.mp h
    linarith)
  refine highestWeightRule_canWin_of_ge hφ hε hℓ1 ?_
  have hceil : φ * (1 + ε) / ε ≤ (⌈φ * (1 + ε) / ε⌉₊ : ℝ) := Nat.le_ceil _
  have hinv_pos : 0 < ((1 + ε) ^ ⌈φ * (1 + ε) / ε⌉₊)⁻¹ :=
    inv_pos.mpr (pow_pos (by linarith) _)
  have hfactor : 1 - ((1 + ε) ^ ⌈φ * (1 + ε) / ε⌉₊)⁻¹ ≤ 1 := by linarith
  calc
    φ * ((1 + ε) / ε) * (1 - ((1 + ε) ^ ⌈φ * (1 + ε) / ε⌉₊)⁻¹)
        ≤ φ * ((1 + ε) / ε) * 1 :=
          mul_le_mul_of_nonneg_left hfactor (by positivity)
    _ = φ * (1 + ε) / ε := by ring
    _ ≤ (⌈φ * (1 + ε) / ε⌉₊ : ℝ) := hceil

/-- Small-`ε` recovery of the paper's literal Lemma 1 bound `ℓ = ⌈φ / ε⌉₊`: whenever
`(1 + ε) * (1 - ((1 + ε) ^ ⌈φ / ε⌉₊)⁻¹) ≤ 1`, the `(φ, ε, ρ, Λ_w)`-game can be `⌈φ / ε⌉₊`-won. -/
theorem highestWeightRule_canWin_literal_of_small_eps {φ ε : ℝ} {ρ : ℕ} (hφ : 1 < φ) (hε : 0 < ε)
    (hsmall : (1 + ε) * (1 - ((1 + ε) ^ ⌈φ / ε⌉₊)⁻¹) ≤ 1) :
    CanWin φ ε ρ highestWeightRule ⌈φ / ε⌉₊ := by
  have hpos : 0 < φ / ε := div_pos (by linarith) hε
  have hℓ1 : 1 ≤ ⌈φ / ε⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    intro h
    have := Nat.ceil_eq_zero.mp h
    linarith)
  refine highestWeightRule_canWin_of_ge hφ hε hℓ1 ?_
  have hceil : φ / ε ≤ (⌈φ / ε⌉₊ : ℝ) := Nat.le_ceil _
  calc
    φ * ((1 + ε) / ε) * (1 - ((1 + ε) ^ ⌈φ / ε⌉₊)⁻¹)
        = (φ / ε) * ((1 + ε) * (1 - ((1 + ε) ^ ⌈φ / ε⌉₊)⁻¹)) := by ring
    _ ≤ (φ / ε) * 1 := mul_le_mul_of_nonneg_left hsmall (le_of_lt hpos)
    _ = φ / ε := mul_one _
    _ ≤ (⌈φ / ε⌉₊ : ℝ) := hceil

/-- General impossibility for `highestWeightRule` when `ℓ < ρ`: if no replot can finish within
`ℓ` rounds and `ℓ < φ * ((1 + ε) / ε) * (1 - ((1 + ε)^ℓ)⁻¹)`, no adversary can `ℓ`-win. -/
theorem highestWeightRule_not_canWin_of_lt {φ ε : ℝ} {ρ ℓ : ℕ} (hφ : 1 < φ) (hε : 0 < ε)
    (hρ : 1 ≤ ρ) (hℓρ : ℓ < ρ)
    (hlt : (ℓ : ℝ) < φ * ((1 + ε) / ε) * (1 - ((1 + ε) ^ ℓ)⁻¹)) :
    ¬ CanWin φ ε ρ highestWeightRule ℓ := by
  rw [canWin_iff]
  rintro ⟨st, ⟨hr, _, hlock, hlen_adv, hcp, hfb_lt, hwin, hfl⟩⟩
  have inv := hr.invariant hρ
  have hφpos : 0 < φ := by linarith
  have hfl_eq : st.round - st.forkBase = ℓ := by
    have : st.honestChain.forkLength st.advPrefix = st.round - st.forkBase := by
      rw [Chain.forkLength_eq, hcp, inv.honest_len]
    omega
  have hℓpos : 0 < ℓ := by omega
  rcases inv.replot_accounting with ⟨replots, hrl, hrsum, hrbound⟩
  rw [hlock, add_zero, hfl_eq] at hrsum
  have hsum0 : replots.sum = 0 := by
    by_contra hne
    have hge1 : 1 ≤ replots.sum := Nat.pos_of_ne_zero hne
    have : ρ ≤ ρ * replots.sum := Nat.le_mul_of_pos_right ρ hge1
    omega
  have hrep0 : ∀ k : ℕ, ∀ hk : k < replots.length, replots[k]'hk = 0 := by
    intro k hk
    have hle : replots[k]'hk ≤ replots.sum := List.le_sum_of_mem (List.getElem_mem hk)
    omega
  -- Pick the index `xstar : Fin ℓ` maximizing honest block space in `[forkBase, round)`.
  have hhon_len : st.honestChain.blocks.length = st.round := inv.honest_len
  let honSpace : Fin ℓ → ℝ := fun x =>
    (st.honestChain.blocks[st.forkBase + x.val]'(by omega)).space
  have huniv : (Finset.univ : Finset (Fin ℓ)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hℓpos⟩⟩
  obtain ⟨xstar, _, hmax⟩ := Finset.exists_max_image Finset.univ honSpace huniv
  let Hmax : ℝ := honSpace xstar
  have hHmax_pos : 0 < Hmax := (st.honestChain.blocks[st.forkBase + xstar.val]'(by omega)).space_pos
  let M : ℝ := Hmax / φ
  have hM_pos : 0 < M := div_pos hHmax_pos hφpos
  have hM_bound : ∀ t : ℕ, ∀ ht : t < st.honestChain.blocks.length, st.forkBase ≤ t →
      (st.honestChain.blocks[t]'ht).space ≤ M * φ := by
    intro t ht hge
    have htf : t - st.forkBase < ℓ := by omega
    have hidx : st.forkBase + (t - st.forkBase) = t := by omega
    have hle := hmax ⟨t - st.forkBase, htf⟩ (Finset.mem_univ _)
    simp only [M, div_mul_cancel₀ _ (ne_of_gt hφpos)]
    simpa [honSpace, hidx] using hle
  -- Bound each post-fork adversarial block by `M` using zero replots.
  have hadv_suff_len : ℓ ≤ st.advSuffix.length := by
    rw [GameState.advChain_length, inv.honest_len, min_eq_left inv.forkBase_le] at hlen_adv
    omega
  -- Compare post-fork sums of honest and adversarial chains.
  have hhon_drop_sum :
      ((st.honestChain.blocks.drop st.forkBase).map Block.space).sum ≥
        Hmax * ((1 + ε) / ε) * (1 - ((1 + ε) ^ ℓ)⁻¹) := by
    have hdrop_len : (st.honestChain.blocks.drop st.forkBase).length = ℓ := by
      simp [hhon_len]; omega
    have hsum_eq :
        ((st.honestChain.blocks.drop st.forkBase).map Block.space).sum =
          ∑ x : Fin ℓ, honSpace x := by
      have haux : ∀ (bs : List Block),
          (bs.map Block.space).sum = ∑ i : Fin bs.length, (bs[i.val]'i.isLt).space := by
        intro bs
        induction bs with
        | nil => simp
        | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
            List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero, Fin.val_succ]
          rw [ih]
      rw [haux]
      refine Finset.sum_equiv (finCongr hdrop_len) (fun _ => by simp) fun i _ => ?_
      simp [honSpace, List.getElem_drop]
    rw [hsum_eq]
    have hpointwise : ∀ x : Fin ℓ,
        Hmax * ((1 + ε)⁻¹) ^ Nat.dist x.val xstar.val ≤ honSpace x := by
      intro x
      have hdist_eq : Nat.dist (st.forkBase + x.val) (st.forkBase + xstar.val) =
          Nat.dist x.val xstar.val := by
        simp only [Nat.dist]
        omega
      have hlip := hr.honest_space_le_mul_pow_dist hε hρ
        (x := st.forkBase + xstar.val) (i := st.forkBase + x.val) (by omega) (by omega)
      rw [hdist_eq] at hlip
      have hpow : 0 < (1 + ε) ^ Nat.dist x.val xstar.val := pow_pos (by linarith) _
      rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ hpow]
      exact hlip
    calc
      Hmax * ((1 + ε) / ε) * (1 - ((1 + ε) ^ ℓ)⁻¹)
          = Hmax * (((1 + ε) / ε) * (1 - ((1 + ε) ^ ℓ)⁻¹)) := by ring
      _ = Hmax * ∑ r ∈ Finset.range ℓ, ((1 + ε)⁻¹) ^ r := by rw [geom_sum_inv_one_add hε ℓ]
      _ ≤ Hmax * ∑ x : Fin ℓ, ((1 + ε)⁻¹) ^ Nat.dist x.val xstar.val :=
          mul_le_mul_of_nonneg_left (sum_inv_pow_dist_ge_geom hε xstar) (le_of_lt hHmax_pos)
      _ = ∑ x : Fin ℓ, Hmax * ((1 + ε)⁻¹) ^ Nat.dist x.val xstar.val := by
          rw [Finset.mul_sum]
      _ ≤ ∑ x : Fin ℓ, honSpace x := Finset.sum_le_sum fun x _ => hpointwise x
  have hadv_drop_sum :
      ((st.advSuffix.take ℓ).map Block.space).sum ≤ (ℓ : ℝ) * M := by
    have htake_len : (st.advSuffix.take ℓ).length = ℓ := by
      rw [List.length_take]; exact min_eq_left hadv_suff_len
    have haux : ∀ (bs : List Block),
        (bs.map Block.space).sum = ∑ i : Fin bs.length, (bs[i.val]'i.isLt).space := by
      intro bs
      induction bs with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
          List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero, Fin.val_succ]
        rw [ih]
    rw [haux]
    calc
      ∑ i : Fin (st.advSuffix.take ℓ).length, ((st.advSuffix.take ℓ)[i.val]'i.isLt).space
          ≤ ∑ _i : Fin (st.advSuffix.take ℓ).length, M := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hi : i.val < st.advSuffix.length := by omega
            have hget : (st.advSuffix.take ℓ)[i.val]'i.isLt = st.advSuffix[i.val]'hi :=
              List.getElem_take
            rw [hget]
            have hbi := hrbound M hM_bound i.val hi
            have hr0' : replots[i.val]'(by omega) = 0 := hrep0 i.val (by omega)
            rw [hr0'] at hbi
            simpa using hbi
      _ = (ℓ : ℝ) * M := by simp [htake_len]
  -- Combine prefix + suffix weights to contradict `highestWeightRule = true`.
  have hpref_split : st.honestChain.blocks =
      st.honestChain.blocks.take st.forkBase ++ st.honestChain.blocks.drop st.forkBase :=
    (List.take_append_drop st.forkBase st.honestChain.blocks).symm
  have hadv_pref_eq : st.advPrefix.blocks =
      st.honestChain.blocks.take st.forkBase ++ st.advSuffix.take ℓ := by
    simp only [GameState.advPrefix_blocks]
    rw [List.take_append]
    have htake_len : (st.honestChain.blocks.take st.forkBase).length = st.forkBase := by
      rw [List.length_take, hhon_len]; exact min_eq_left inv.forkBase_le
    rw [htake_len, hfl_eq]
    congr 1
    rw [List.take_of_length_le (by omega)]
  rw [highestWeightRule_eq_true_iff, Chain.totalWeight_eq_one_add_list_sum,
    Chain.totalWeight_eq_one_add_list_sum] at hwin
  rw [hadv_pref_eq] at hwin
  conv_lhs at hwin => rw [hpref_split]
  simp only [List.map_append, List.sum_append] at hwin
  have hstrict : (ℓ : ℝ) * M < Hmax * ((1 + ε) / ε) * (1 - ((1 + ε) ^ ℓ)⁻¹) := by
    have h1 : (ℓ : ℝ) * M < (φ * ((1 + ε) / ε) * (1 - ((1 + ε) ^ ℓ)⁻¹)) * M :=
      mul_lt_mul_of_pos_right hlt hM_pos
    have h2 : (φ * ((1 + ε) / ε) * (1 - ((1 + ε) ^ ℓ)⁻¹)) * M =
        Hmax * ((1 + ε) / ε) * (1 - ((1 + ε) ^ ℓ)⁻¹) := by
      simp only [M]
      field_simp [ne_of_gt hφpos]
    linarith
  linarith

/-- Concrete counterexample to the literal Lemma 1 fork length `⌈φ / ε⌉₊` (§2.5):
at `φ = 2`, `ε = 1`, `ρ = 3`, we have `⌈φ / ε⌉₊ = 2`, and no adversary can `2`-win the
`(2, 1, 3, Λ_w)`-forking game. -/
theorem highestWeightRule_literal_counterexample :
    ⌈(2 : ℝ) / 1⌉₊ = 2 ∧ ¬ CanWin (2 : ℝ) (1 : ℝ) 3 highestWeightRule ⌈(2 : ℝ) / 1⌉₊ := by
  have hceil : ⌈(2 : ℝ) / 1⌉₊ = 2 := by norm_num
  refine ⟨hceil, ?_⟩
  rw [hceil]
  exact highestWeightRule_not_canWin_of_lt (by norm_num) (by norm_num) (by omega) (by omega)
    (by norm_num)

/-! ### Lemma 2 (`lem:genesis`): Ouroboros Genesis Rule `Λ_genesis^k` (§2.5) -/

/-- Lemma 2 (`lem:genesis`, §2.5): for all `φ > 1`, `ε > 0`, `ρ ≥ 1`, and window size `k ≥ 1`,
the `(φ, ε, ρ, Λ_genesis^k)`-forking game can be `ℓ`-won for `ℓ = ⌈φ⌉₊ * k * ρ`. -/
theorem genesisRule_canWin {φ ε : ℝ} {ρ k : ℕ} (hφ : 1 < φ) (hε : 0 < ε) (hρ : 1 ≤ ρ)
    (hk : 1 ≤ k) : CanWin φ ε ρ (genesisRule k) (⌈φ⌉₊ * k * ρ) := by
  have hφpos : 0 < φ := by linarith
  have hsA0 : 0 < (1 : ℝ) / φ := div_pos zero_lt_one hφpos
  let m : ℕ := ⌈φ⌉₊
  have hm_ge2 : 2 ≤ m := by
    have h1lt : (1 : ℝ) < (m : ℝ) := lt_of_lt_of_le hφ (Nat.le_ceil φ)
    have : 1 < m := by exact_mod_cast h1lt
    omega
  have hm1_pos : 1 ≤ m - 1 := by omega
  let ℓ : ℕ := m * k * ρ
  have hk_le_ℓ : k ≤ ℓ := by
    have : 1 * k * 1 ≤ m * k * ρ :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) hρ
    simpa [ℓ] using this
  let heavyBlk : Block := ⟨(m : ℝ) / φ, div_pos (by positivity) hφpos, 1⟩
  let tailBlk : Block := ⟨1 / φ, hsA0, 1⟩
  let honBlk : Block := ⟨1, zero_lt_one, 0⟩
  have h1lo : (1 + ε)⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (by linarith)
  have h1hi : (1 : ℝ) ≤ 1 + ε := by linarith
  have hr0 : Reachable φ ε ρ (GameState.init (1 / φ) hsA0) := Reachable.init (1 / φ) hsA0
  let buildList : List (Block × ℕ) := List.replicate k (heavyBlk, m - 1)
  have hbuild_ne : buildList ≠ [] := by
    simp [buildList]; omega
  have hbuild_sum : (buildList.map Prod.snd).sum = k * (m - 1) := by
    simp [buildList, List.map_replicate, List.sum_replicate, smul_eq_mul]
  have hbuild_fst : buildList.map Prod.fst = List.replicate k heavyBlk := by
    simp [buildList, List.map_replicate]
  have hr1_raw := reach_build_blocks_by_replot hφ hε hρ buildList
    (fun p hp => by
      rcases List.mem_replicate.mp hp with ⟨_, rfl⟩
      exact hm1_pos)
    hr0 (GameState.init_lock _ _) (fun h => False.elim (hbuild_ne h))
    (fun p hp => by
      rcases List.mem_replicate.mp hp with ⟨_, rfl⟩
      simp only [heavyBlk, GameState.init_advSpace]
      have hm_cast : (1 + ((m - 1 : ℕ) : ℝ)) = (m : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        ring
      rw [hm_cast]
      ring_nf
      exact le_rfl)
  let st1 : GameState :=
    { round := k * (m - 1) * ρ
      lock := 0
      advSpace := 1 / φ
      advSpace_pos := hsA0
      honestChain := ⟨List.replicate (k * (m - 1) * ρ) honBlk⟩
      forkBase := 0
      advSuffix := List.replicate k heavyBlk
      forking := true }
  have hr1 : Reachable φ ε ρ st1 := by
    convert hr1_raw using 1
    refine GameState.ext (by simp [st1, hbuild_sum]) rfl (by simp [st1]) ?_
      (by simp [st1]) (by simp [st1, hbuild_fst]) rfl
    apply Chain.ext
    simp only [st1, GameState.init_honestChain, Chain.genesis_blocks, List.nil_append,
      GameState.init_advSpace, hbuild_sum]
    congr 1
    apply Block.ext
    · simp only [honBlk]
      field_simp [ne_of_gt hφpos]
    · rfl
  have hst2 := GameStep.bootstrap (st := st1) (ρ := ρ) hφ hε 1 h1lo h1hi rfl
    (List.replicate (ℓ - k) tailBlk) (by
      intro b hb
      rcases List.mem_replicate.mp hb with ⟨_, rfl⟩
      simp [tailBlk, st1])
  have hr2 := Reachable.step hr1 hst2
  have hrem_ge1 : 1 ≤ k * ρ := Nat.mul_pos (by omega) (by omega)
  have hr3 := reach_const_idle hφ hε (k * ρ - 1) hr2 rfl (fun _ => rfl)
  have hround_eq : k * (m - 1) * ρ + 1 + (k * ρ - 1) = ℓ := by
    have hmul : k * (m - 1) * ρ + k * ρ = m * k * ρ := by
      have h1 : (m - 1) + 1 = m := by omega
      calc
        k * (m - 1) * ρ + k * ρ = ((m - 1) + 1) * k * ρ := by ring
        _ = m * k * ρ := by rw [h1]
    omega
  let stEnd : GameState :=
    { round := ℓ
      lock := 0
      advSpace := 1 / φ
      advSpace_pos := hsA0
      honestChain := ⟨List.replicate ℓ honBlk⟩
      forkBase := 0
      advSuffix := List.replicate k heavyBlk ++ List.replicate (ℓ - k) tailBlk
      forking := true }
  have hreach_end : Reachable φ ε ρ stEnd := by
    convert hr3 using 1
    refine GameState.ext (by simp [stEnd, st1, hround_eq]) rfl (by simp [stEnd, st1]) ?_
      rfl (by simp [stEnd, st1]) rfl
    apply Chain.ext
    simp only [stEnd, st1, advanceHonest_blocks, mul_one, List.append_assoc]
    have hblk_eq :
        (⟨1 / φ * φ, mul_pos hsA0 hφpos, 0⟩ : Block) = honBlk := by
      apply Block.ext
      · simp only [honBlk]
        field_simp [ne_of_gt hφpos]
      · rfl
    rw [hblk_eq, ← List.replicate_one, ← List.replicate_add, ← List.replicate_add]
    congr 1
    omega
  have hadv_len : stEnd.advSuffix.length = ℓ := by
    simp [stEnd]; omega
  have hadv_pref :
      stEnd.advPrefix = ⟨List.replicate k heavyBlk ++ List.replicate (ℓ - k) tailBlk⟩ := by
    apply Chain.ext
    simp only [GameState.advPrefix_blocks, stEnd, List.take_zero, List.nil_append]
    rw [List.take_of_length_le (by simp; omega)]
  have hcp0 : stEnd.honestChain.commonPrefixLen stEnd.advPrefix = 0 := by
    have hne : honBlk ≠ heavyBlk := by
      intro h
      have := congrArg Block.id h
      simp [honBlk, heavyBlk] at this
    obtain ⟨ℓ', hℓ'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0)
    obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have h1 : stEnd.honestChain.blocks = honBlk :: List.replicate ℓ' honBlk := by
      simp [stEnd, hℓ', List.replicate_succ]
    have h2 : stEnd.advPrefix.blocks =
        heavyBlk :: (List.replicate k' heavyBlk ++ List.replicate (ℓ - k) tailBlk) := by
      rw [hadv_pref, hk', List.replicate_succ, List.cons_append]
    exact Chain.commonPrefixLen_eq_zero_of_cons_ne h1 h2 hne
  rw [canWin_iff]
  refine ⟨stEnd, ⟨hreach_end, rfl, rfl, ?_, hcp0, by simp [stEnd]; omega, ?_, ?_⟩⟩
  · simp [stEnd, hadv_len]
  · rw [genesisRule_eq_true_iff, hcp0, genesisWindowWeight_eq, genesisWindowWeight_eq, hadv_pref]
    have hmin1 : min stEnd.honestChain.length (0 + k) = k := by
      simp [stEnd]; omega
    have hmin2 :
        min (⟨List.replicate k heavyBlk ++ List.replicate (ℓ - k) tailBlk⟩ : Chain).length (0 + k) =
          k := by
      simp
    rw [hmin1, hmin2]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
    have hsucc : i = (i - 1) + 1 := by omega
    rw [hsucc]
    have hhon_ch : stEnd.honestChain = ⟨List.replicate ℓ honBlk⟩ := rfl
    rw [hhon_ch]
    have hlt1 : i - 1 < (List.replicate ℓ honBlk).length := by simp; omega
    have hlt2 : i - 1 < (List.replicate k heavyBlk ++ List.replicate (ℓ - k) tailBlk).length := by
      simp; omega
    rw [Chain.spaceAt_succ_of_lt (⟨List.replicate ℓ honBlk⟩ : Chain) hlt1,
      Chain.spaceAt_succ_of_lt (⟨List.replicate k heavyBlk ++ List.replicate (ℓ - k) tailBlk⟩ :
        Chain) hlt2]
    dsimp only
    rw [List.getElem_append_left (by simp; omega)]
    simp only [List.getElem_replicate, honBlk, heavyBlk]
    rw [one_le_div hφpos]
    exact Nat.le_ceil φ
  · rw [Chain.forkLength_eq, hcp0, Nat.sub_zero]
    simp [stEnd, ℓ, m]

end Papers.arxiv_2505_14891
