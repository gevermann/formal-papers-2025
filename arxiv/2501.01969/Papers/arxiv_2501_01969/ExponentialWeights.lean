module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kozachinskiy, Alexander Shen,
   Tomasz Steifer, "Optimal bounds for dissatisfaction in perpetual voting", arXiv:2501.01969,
   https://arxiv.org/abs/2501.01969. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01969.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Exponential Weights Strategy and Proof of Theorem 2

Formalizes Section 3 (, `main.tex:343-408`) and **Theorem 2**
(, `main.tex:315-319`) of Alexander Kozachinskiy, Alexander Shen, and
Tomasz Steifer, *Optimal bounds for dissatisfaction in perpetual voting* (`arXiv:2501.01969`).

## Main definitions

* `Papers.arxiv_2501_01969.expWeightsStrategy`: the Exponential Weights perpetual voting
  strategy with parameter `ε > 0`, multiplying each dissatisfied agent's weight by `1 + ε`
  and choosing an option minimizing the total weight of dissatisfied agents.

## Main results

* `Papers.arxiv_2501_01969.thm_combi`: **Theorem 2** (`main.tex:315-319`, ),
  with explicit absolute constant `20`: for all `k ≥ 1`, `N ≥ 2`, `T`, and `C`, there is a
  strategy guaranteeing dissatisfaction at most
  `20 * T ^ (1 - 1 / (k + 1)) * (C * k * Real.log N) ^ (1 / (k + 1))` in `C`-conflict
  perpetual voting.
* `Papers.arxiv_2501_01969.thm_combi_all`: smoothed-logarithm variant valid for all `N ≥ 1`
  using `Real.log (N + 1)`.
-/

public section

namespace Papers.arxiv_2501_01969

/-- Weight of agent `i` after history `hist` under the Exponential Weights rule with parameter
`ε`: `(1 + ε) ^ d_i`, where `d_i` is agent `i`'s current dissatisfaction (`main.tex:346`). -/
def agentWeight {k N : ℕ} (ε : ℝ) (hist : List (Profile k N × Fin k)) (i : Fin N) : ℝ :=
  (1 + ε) ^ histDissatisfaction hist i

/-- Total weight of all agents disapproving option `θ` in profile `p` after history `hist`. -/
def disapprovingWeight {k N : ℕ} (ε : ℝ) (hist : List (Profile k N × Fin k))
    (p : Profile k N) (θ : Fin k) : ℝ :=
  ∑ i : Fin N, if θ ∉ p i then agentWeight ε hist i else 0

/-- The Exponential Weights Decision Maker strategy (`main.tex:346`): in each round, selects an
option `θ : Fin k` minimizing the total weight of agents disapproving `θ` (equivalently,
minimizing the increase in total weight). -/
noncomputable def expWeightsStrategy (k N : ℕ) (hk : 0 < k) (ε : ℝ) : DMStrategy k N :=
  fun hist p ↦
    let hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    (Finset.exists_min_image Finset.univ (disapprovingWeight ε hist p) hne).choose

private theorem expWeightsStrategy_min {k N : ℕ} (hk : 0 < k) (ε : ℝ)
    (hist : List (Profile k N × Fin k)) (p : Profile k N) (θ : Fin k) :
    disapprovingWeight ε hist p (expWeightsStrategy k N hk ε hist p) ≤
      disapprovingWeight ε hist p θ := by
  have hspec :=
    (Finset.exists_min_image (Finset.univ : Finset (Fin k))
      (disapprovingWeight ε hist p) ⟨⟨0, hk⟩, Finset.mem_univ _⟩).choose_spec
  exact hspec.2 θ (Finset.mem_univ θ)

/-! ### Weight and Probability Analysis (`main.tex:350-408`) -/

private theorem totalWeight_pos {k N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 ≤ ε)
    (hist : List (Profile k N × Fin k)) :
    0 < ∑ i : Fin N, agentWeight ε hist i := by
  refine Finset.sum_pos (fun i _ ↦ ?_) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  unfold agentWeight
  positivity

private theorem totalWeight_step {k N : ℕ} (ε : ℝ) (hist : List (Profile k N × Fin k))
    (p : Profile k N) (θ : Fin k) :
    (∑ i : Fin N, agentWeight ε (hist ++ [(p, θ)]) i) =
      (∑ i : Fin N, agentWeight ε hist i) + ε * disapprovingWeight ε hist p θ := by
  unfold agentWeight disapprovingWeight
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [histDissatisfaction_append, histDissatisfaction_singleton]
  by_cases h : θ ∉ p i
  · simp [h, agentWeight, pow_succ]
    ring
  · simp [h]

private theorem log_one_add_ge_half {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ε / 2 ≤ Real.log (1 + ε) := by
  have h1 : 0 < 1 + ε := by linarith
  have h2 : 1 - (1 + ε)⁻¹ ≤ Real.log (1 + ε) := Real.one_sub_inv_le_log_of_pos h1
  have h3 : ε / 2 ≤ 1 - (1 + ε)⁻¹ := by
    have hinv : 1 - (1 + ε)⁻¹ = ε / (1 + ε) := by
      field_simp [h1.ne']
      ring
    rw [hinv, div_le_div_iff₀ (by norm_num) h1]
    nlinarith
  linarith

private theorem sum_pow_le_card_mul_sum_pow {T k : ℕ} (hT : 0 < T) (hk : 0 < k)
    (f : Fin T → ℝ) (hf : ∀ r, 0 ≤ f r) :
    (∑ r : Fin T, f r) ^ k ≤ (T : ℝ) ^ (k - 1) * ∑ r : Fin T, f r ^ k := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hw_nn : ∀ r ∈ (Finset.univ : Finset (Fin T)), (0 : ℝ) ≤ 1 / (T : ℝ) := fun _ _ ↦ by
    positivity
  have hw_sum : ∑ _r ∈ (Finset.univ : Finset (Fin T)), (1 : ℝ) / (T : ℝ) = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, hTpos.ne']
  have hj := Real.pow_arith_mean_le_arith_mean_pow (s := Finset.univ)
    (w := fun _ : Fin T ↦ 1 / (T : ℝ)) (z := f) hw_nn hw_sum (fun r _ ↦ hf r) k
  simp only [← Finset.mul_sum] at hj
  rw [mul_pow, one_div_pow] at hj
  have hTpow : (0 : ℝ) < (T : ℝ) ^ k := pow_pos hTpos k
  have hmul : (T : ℝ) ^ k * ((1 / (T : ℝ) ^ k) * (∑ r : Fin T, f r) ^ k) ≤
      (T : ℝ) ^ k * ((1 / (T : ℝ)) * ∑ r : Fin T, f r ^ k) :=
    mul_le_mul_of_nonneg_left hj hTpow.le
  rw [← mul_assoc, mul_one_div_cancel hTpow.ne', one_mul] at hmul
  have hpow_simp : (T : ℝ) ^ k * (1 / (T : ℝ)) = (T : ℝ) ^ (k - 1) := by
    have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    conv_lhs => rw [hk1, pow_succ]
    field_simp [hTpos.ne']
  rw [← mul_assoc, hpow_simp] at hmul
  exact hmul

private theorem prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι)
    {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
      have hps : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have ih' := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
      exact mul_le_mul hga ih' hps (hfa.trans hga)

/-- Core Exponential Weights bound when `0 < ε ≤ 1`. -/
private theorem expWeights_core_bound {k N T C : ℕ} (hk : 0 < k) (hN : 0 < N) (hT : 0 < T)
    {ε : ℝ} (hεpos : 0 < ε) (hε1 : ε ≤ 1)
    (S : Fin T → Profile k N) (hC : tupleConflictNumber S ≤ C) (i : Fin N) :
    (dissatisfaction (playOfProfiles (expWeightsStrategy k N hk ε) S) i : ℝ) ≤
      2 * Real.log (N : ℝ) / ε +
        2 * ((T : ℝ) ^ (1 - 1 / (k : ℝ)) *
          ((Real.exp 1 * (C : ℝ) * ((T : ℝ) * ((k : ℝ) * ε) + 1)) ^ (1 / (k : ℝ)))) := by
  let σ := expWeightsStrategy k N hk ε
  let hist : (t : ℕ) → t ≤ T → List (Profile k N × Fin k) := historyOfProfiles σ S
  let W : (t : ℕ) → t ≤ T → ℝ := fun t ht ↦ ∑ j : Fin N, agentWeight ε (hist t ht) j
  have hWpos : ∀ t (ht : t ≤ T), 0 < W t ht :=
    fun t ht ↦ totalWeight_pos hN hεpos.le (hist t ht)
  let P : Fin T → Fin N → ℝ :=
    fun r j ↦ agentWeight ε (hist r.val (Nat.le_of_lt r.isLt)) j / W r.val (Nat.le_of_lt r.isLt)
  let δθ : Fin T → Fin k → ℝ :=
    fun r θ ↦ disapprovingWeight ε (hist r.val (Nat.le_of_lt r.isLt)) (S r) θ /
      W r.val (Nat.le_of_lt r.isLt)
  let δ : Fin T → ℝ := fun r ↦ δθ r ((playOfProfiles σ S).choices r)
  -- Step 1: Total weight recurrence and logarithmic dissatisfaction bound (`eq_D`)
  have hW_step : ∀ (t : ℕ) (ht : t + 1 ≤ T),
      W (t + 1) ht = W t (Nat.le_of_succ_le ht) * (1 + ε * δ ⟨t, ht⟩) := by
    intro t ht
    have hWt : 0 < W t (Nat.le_of_succ_le ht) := hWpos t (Nat.le_of_succ_le ht)
    have hWdef : W t (Nat.le_of_succ_le ht) =
        ∑ j : Fin N, agentWeight ε (hist t (Nat.le_of_succ_le ht)) j := rfl
    simp only [W, hist, historyOfProfiles_succ]
    rw [totalWeight_step]
    simp only [δ, δθ, playOfProfiles_choices, hist]
    rw [← hWdef]
    field_simp [hWt.ne']
  have hW_prod : ∀ (t : ℕ) (ht : t ≤ T),
      W t ht = (N : ℝ) * ∏ r : Fin t, (1 + ε * δ ⟨r.val, lt_of_lt_of_le r.isLt ht⟩) := by
    intro t
    induction t with
    | zero =>
        intro ht
        simp [W, hist, agentWeight]
    | succ t ih =>
        intro ht
        rw [hW_step t ht, ih (Nat.le_of_succ_le ht), Fin.prod_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        ring
  have hδ_nn : ∀ r : Fin T, 0 ≤ δ r := by
    intro r
    have hWt := hWpos r.val (Nat.le_of_lt r.isLt)
    have hdis_nn : 0 ≤ disapprovingWeight ε (hist r.val (Nat.le_of_lt r.isLt)) (S r)
        ((playOfProfiles σ S).choices r) := by
      unfold disapprovingWeight agentWeight
      refine Finset.sum_nonneg fun j _ ↦ ?_
      split_ifs <;> positivity
    exact div_nonneg hdis_nn hWt.le
  have hδ_le : ∀ r : Fin T, ∀ θ : Fin k, δ r ≤ δθ r θ := by
    intro r θ
    have hWt := hWpos r.val (Nat.le_of_lt r.isLt)
    simp only [δ, δθ, playOfProfiles_choices]
    exact div_le_div_of_nonneg_right
      (expWeightsStrategy_min hk ε (hist r.val (Nat.le_of_lt r.isLt)) (S r) θ) hWt.le
  have hD_log :
      (dissatisfaction (playOfProfiles σ S) i : ℝ) ≤
        2 * Real.log (N : ℝ) / ε + 2 * ∑ r : Fin T, δ r := by
    have hpow_le : (1 + ε) ^ dissatisfaction (playOfProfiles σ S) i ≤ W T le_rfl := by
      rw [← histDissatisfaction_historyOfProfiles σ S i]
      exact Finset.single_le_sum (f := fun j ↦ agentWeight ε (hist T le_rfl) j)
        (fun j _ ↦ by unfold agentWeight; positivity) (Finset.mem_univ i)
    rw [hW_prod T le_rfl] at hpow_le
    have h1ε : 0 < 1 + ε := by linarith
    have hpow_pos : 0 < (1 + ε) ^ dissatisfaction (playOfProfiles σ S) i := pow_pos h1ε _
    have hprod_pos : 0 < ∏ r : Fin T, (1 + ε * δ r) :=
      Finset.prod_pos fun r _ ↦ by have := hδ_nn r; nlinarith
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hlog_le := Real.log_le_log hpow_pos hpow_le
    rw [Real.log_pow, Real.log_mul hNpos.ne' hprod_pos.ne',
      Real.log_prod (fun r _ ↦ by have := hδ_nn r; nlinarith)] at hlog_le
    have hsum_log : ∑ r : Fin T, Real.log (1 + ε * δ r) ≤ ε * ∑ r : Fin T, δ r := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      have hpos : 0 < 1 + ε * δ r := by have := hδ_nn r; nlinarith
      linarith [Real.log_le_sub_one_of_pos hpos]
    have hlog1ε : ε / 2 ≤ Real.log (1 + ε) := log_one_add_ge_half hεpos.le hε1
    have hD_nn : (0 : ℝ) ≤ (dissatisfaction (playOfProfiles σ S) i : ℝ) := Nat.cast_nonneg _
    have hmul_le : (dissatisfaction (playOfProfiles σ S) i : ℝ) * (ε / 2) ≤
        Real.log (N : ℝ) + ε * ∑ r : Fin T, δ r := by
      calc
        (dissatisfaction (playOfProfiles σ S) i : ℝ) * (ε / 2)
            ≤ (dissatisfaction (playOfProfiles σ S) i : ℝ) * Real.log (1 + ε) :=
              mul_le_mul_of_nonneg_left hlog1ε hD_nn
        _ ≤ Real.log (N : ℝ) + ∑ r : Fin T, Real.log (1 + ε * δ r) := hlog_le
        _ ≤ Real.log (N : ℝ) + ε * ∑ r : Fin T, δ r := by linarith
    have hdiv : (dissatisfaction (playOfProfiles σ S) i : ℝ) ≤
        (Real.log (N : ℝ) + ε * ∑ r : Fin T, δ r) / (ε / 2) := by
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < ε / 2)]
      exact hmul_le
    calc
      (dissatisfaction (playOfProfiles σ S) i : ℝ)
          ≤ (Real.log (N : ℝ) + ε * ∑ r : Fin T, δ r) / (ε / 2) := hdiv
      _ = 2 * Real.log (N : ℝ) / ε + 2 * ∑ r : Fin T, δ r := by
          field_simp [hεpos.ne']
  -- Step 2: Product distribution rewrite `δ_r^k ≤ P_r^{⊗ k}(C_r)`
  let prodP : Fin T → ℝ :=
    fun r ↦ ∑ a : Fin k → Fin N,
      if TupleInConflict (S r) a then ∏ θ : Fin k, P r (a θ) else 0
  have hP_nn : ∀ r j, 0 ≤ P r j := fun r j ↦ by
    unfold P agentWeight
    exact div_nonneg (by positivity) (hWpos r.val (Nat.le_of_lt r.isLt)).le
  have hP_sum : ∀ r : Fin T, ∑ j : Fin N, P r j = 1 := by
    intro r
    have hWt := hWpos r.val (Nat.le_of_lt r.isLt)
    simp only [P, ← Finset.sum_div, W, div_self hWt.ne']
  have hδ_pow_le : ∀ r : Fin T, δ r ^ k ≤ prodP r := by
    intro r
    have h1 : δ r ^ k ≤ ∏ θ : Fin k, δθ r θ := by
      calc
        δ r ^ k = ∏ _θ : Fin k, δ r := by simp
        _ ≤ ∏ θ : Fin k, δθ r θ :=
            prod_le_prod_of_nonneg Finset.univ (fun _ _ ↦ hδ_nn r) (fun θ _ ↦ hδ_le r θ)
    have h2 : ∏ θ : Fin k, δθ r θ = prodP r := by
      have hδθ_eq : ∀ θ : Fin k,
          δθ r θ = ∑ j : Fin N, if θ ∉ S r j then P r j else 0 := by
        intro θ
        simp only [δθ, disapprovingWeight, P, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> simp
      simp_rw [hδθ_eq]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases hc : TupleInConflict (S r) a
      · simp only [hc, ↓reduceIte]
        refine Finset.prod_congr rfl fun θ _ ↦ ?_
        have hcθ : θ ∉ S r (a θ) := hc θ
        simp [hcθ]
      · simp only [hc, ↓reduceIte]
        rw [tupleInConflict_iff] at hc
        push Not at hc
        obtain ⟨θ₀, hθ₀⟩ := hc
        exact Finset.prod_eq_zero (Finset.mem_univ θ₀) (by simp [hθ₀])
    exact h1.trans_eq h2
  -- Step 3: Slow-change of `P_r` between consecutive rounds (`main.tex:389-394`)
  have hP_step : ∀ (r₁ r₂ : Fin T) (h : r₁.val + 1 = r₂.val) (j : Fin N),
      P r₂ j ≤ (1 + ε) * P r₁ j := by
    intro r₁ r₂ h j
    have hW1 := hWpos r₁.val (Nat.le_of_lt r₁.isLt)
    have hW2 := hWpos r₂.val (Nat.le_of_lt r₂.isLt)
    have hW_mono : W r₁.val (Nat.le_of_lt r₁.isLt) ≤ W r₂.val (Nat.le_of_lt r₂.isLt) := by
      have hWstep := hW_step r₁.val (by omega)
      have hWeq : W r₂.val (Nat.le_of_lt r₂.isLt) = W (r₁.val + 1) (by omega) := by
        congr 1; exact h.symm
      rw [hWeq, hWstep]
      have hδ1 : 0 ≤ δ ⟨r₁.val, by omega⟩ := hδ_nn ⟨r₁.val, by omega⟩
      have hεδ : 0 ≤ ε * δ ⟨r₁.val, by omega⟩ := mul_nonneg hεpos.le hδ1
      nlinarith
    have hnum_le : agentWeight ε (hist r₂.val (Nat.le_of_lt r₂.isLt)) j ≤
        (1 + ε) * agentWeight ε (hist r₁.val (Nat.le_of_lt r₁.isLt)) j := by
      have hheq : hist r₂.val (Nat.le_of_lt r₂.isLt) =
          hist r₁.val (Nat.le_of_lt r₁.isLt) ++
            [(S r₁, σ (hist r₁.val (Nat.le_of_lt r₁.isLt)) (S r₁))] := by
        have hstep : hist (r₁.val + 1) (by omega) =
            hist r₁.val (Nat.le_of_lt r₁.isLt) ++
              [(S r₁, σ (hist r₁.val (Nat.le_of_lt r₁.isLt)) (S r₁))] :=
          historyOfProfiles_succ σ S r₁.val (by omega)
        rw [← hstep]
        congr 1; exact h.symm
      rw [hheq]
      unfold agentWeight
      rw [histDissatisfaction_append, histDissatisfaction_singleton]
      by_cases hmem : σ (hist r₁.val (Nat.le_of_lt r₁.isLt)) (S r₁) ∉ S r₁ j
      · simp [hmem, pow_succ']
      · simp only [hmem, ↓reduceIte, Nat.add_zero]
        have hpow_nn : 0 ≤ (1 + ε) ^ histDissatisfaction (hist r₁.val (Nat.le_of_lt r₁.isLt)) j :=
          by positivity
        nlinarith
    calc
      P r₂ j = agentWeight ε (hist r₂.val (Nat.le_of_lt r₂.isLt)) j /
          W r₂.val (Nat.le_of_lt r₂.isLt) := rfl
      _ ≤ ((1 + ε) * agentWeight ε (hist r₁.val (Nat.le_of_lt r₁.isLt)) j) /
          W r₁.val (Nat.le_of_lt r₁.isLt) :=
          div_le_div₀ (by unfold agentWeight; positivity) hnum_le hW1 hW_mono
      _ = (1 + ε) * P r₁ j := by ring
  have hP_diff : ∀ (d : ℕ) (r₀ r : Fin T), r.val = r₀.val + d →
      ∀ j : Fin N, P r j ≤ (1 + ε) ^ d * P r₀ j := by
    intro d
    induction d with
    | zero =>
        intro r₀ r h j
        have heq : r = r₀ := Fin.ext (by omega)
        subst heq
        simp
    | succ d ih =>
        intro r₀ r h j
        let r' : Fin T := ⟨r₀.val + d, by omega⟩
        have h1 : P r j ≤ (1 + ε) * P r' j := hP_step r' r (by simp [r']; omega) j
        have h2 : P r' j ≤ (1 + ε) ^ d * P r₀ j := ih r₀ r' rfl j
        calc
          P r j ≤ (1 + ε) * P r' j := h1
          _ ≤ (1 + ε) * ((1 + ε) ^ d * P r₀ j) := mul_le_mul_of_nonneg_left h2 (by linarith)
          _ = (1 + ε) ^ (d + 1) * P r₀ j := by rw [pow_succ']; ring
  -- Step 4: Block decomposition of length `ℓ = ⌊1 / (k * ε)⌋ + 1` (`main.tex:393-401`)
  let ℓ : ℕ := Nat.floor (1 / ((k : ℝ) * ε)) + 1
  have hℓ_pos : 0 < ℓ := Nat.succ_pos _
  have hℓ_gt : 1 / ((k : ℝ) * ε) < (ℓ : ℝ) := by
    simp only [ℓ, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hℓ_sub_le : ((ℓ - 1 : ℕ) : ℝ) * ((k : ℝ) * ε) ≤ 1 := by
    have hkε_pos : 0 < (k : ℝ) * ε := by positivity
    have hfl : ((ℓ - 1 : ℕ) : ℝ) ≤ 1 / ((k : ℝ) * ε) := by
      simp only [ℓ, Nat.add_sub_cancel]
      exact Nat.floor_le (by positivity)
    calc
      ((ℓ - 1 : ℕ) : ℝ) * ((k : ℝ) * ε) ≤ (1 / ((k : ℝ) * ε)) * ((k : ℝ) * ε) :=
        mul_le_mul_of_nonneg_right hfl hkε_pos.le
      _ = 1 := one_div_mul_cancel hkε_pos.ne'
  let m : ℕ := (T + ℓ - 1) / ℓ
  have hm_bound : ∀ r : Fin T, r.val / ℓ < m := by
    intro r
    have h1 : T ≤ ℓ * m := by
      have hmod := Nat.mod_lt (T + ℓ - 1) hℓ_pos
      have hdm := Nat.div_add_mod (T + ℓ - 1) ℓ
      change ℓ * m + (T + ℓ - 1) % ℓ = T + ℓ - 1 at hdm
      omega
    exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le r.isLt h1)
  have hblock_sum : ∀ b : Fin m,
      ∑ r ∈ Finset.univ.filter (fun r : Fin T ↦ r.val / ℓ = b.val), prodP r ≤
        Real.exp 1 * (C : ℝ) := by
    intro b
    let B := Finset.univ.filter (fun r : Fin T ↦ r.val / ℓ = b.val)
    by_cases hB : B.Nonempty
    · have hbℓ : b.val * ℓ < T := by
        rcases hB with ⟨r, hr⟩
        rw [Finset.mem_filter] at hr
        have hle : b.val * ℓ ≤ r.val := by
          rw [← hr.2]
          exact Nat.div_mul_le_self r.val ℓ
        omega
      let r₀ : Fin T := ⟨b.val * ℓ, hbℓ⟩
      have hterm : ∀ r ∈ B,
          prodP r ≤ Real.exp 1 *
            ∑ a : Fin k → Fin N,
              if TupleInConflict (S r) a then ∏ θ : Fin k, P r₀ (a θ) else 0 := by
        intro r hr
        rw [Finset.mem_filter] at hr
        have hr_ge : r₀.val ≤ r.val := by
          simp only [r₀, ← hr.2]
          exact Nat.div_mul_le_self r.val ℓ
        have hr_lt : r.val - r₀.val ≤ ℓ - 1 := by
          have hdm := Nat.div_add_mod r.val ℓ
          have hmod := Nat.mod_lt r.val hℓ_pos
          have hmul : r.val / ℓ * ℓ = ℓ * (r.val / ℓ) := Nat.mul_comm _ _
          simp only [r₀, ← hr.2]
          omega
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ ↦ ?_
        split_ifs
        · have hfac : (1 + ε) ^ ((r.val - r₀.val) * k) ≤ Real.exp 1 := by
            have h1 : (1 + ε) ^ ((r.val - r₀.val) * k) ≤
                Real.exp (ε * (((r.val - r₀.val) * k : ℕ) : ℝ)) := by
              calc
                (1 + ε) ^ ((r.val - r₀.val) * k)
                    ≤ (Real.exp ε) ^ ((r.val - r₀.val) * k) :=
                      pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp ε]) _
                _ = Real.exp ((((r.val - r₀.val) * k : ℕ) : ℝ) * ε) :=
                      (Real.exp_nat_mul ε _).symm
                _ = Real.exp (ε * (((r.val - r₀.val) * k : ℕ) : ℝ)) := by ring_nf
            have h2 : ε * (((r.val - r₀.val) * k : ℕ) : ℝ) ≤ 1 := by
              have hd_le : ((r.val - r₀.val : ℕ) : ℝ) ≤ ((ℓ - 1 : ℕ) : ℝ) :=
                Nat.cast_le.mpr hr_lt
              calc
                ε * (((r.val - r₀.val) * k : ℕ) : ℝ)
                    = ((r.val - r₀.val : ℕ) : ℝ) * ((k : ℝ) * ε) := by
                        rw [Nat.cast_mul]; ring
                _ ≤ ((ℓ - 1 : ℕ) : ℝ) * ((k : ℝ) * ε) :=
                    mul_le_mul_of_nonneg_right hd_le (by positivity)
                _ ≤ 1 := hℓ_sub_le
            exact h1.trans (Real.exp_le_exp.mpr h2)
          have hprod_le : ∏ θ : Fin k, P r (a θ) ≤
              (1 + ε) ^ ((r.val - r₀.val) * k) * ∏ θ : Fin k, P r₀ (a θ) := by
            have hd_eq : r.val = r₀.val + (r.val - r₀.val) := (Nat.add_sub_of_le hr_ge).symm
            calc
              ∏ θ : Fin k, P r (a θ)
                  ≤ ∏ θ : Fin k, ((1 + ε) ^ (r.val - r₀.val) * P r₀ (a θ)) :=
                    prod_le_prod_of_nonneg Finset.univ (fun θ _ ↦ hP_nn r (a θ))
                      (fun θ _ ↦ hP_diff (r.val - r₀.val) r₀ r hd_eq (a θ))
              _ = (∏ _θ : Fin k, (1 + ε) ^ (r.val - r₀.val)) * ∏ θ : Fin k, P r₀ (a θ) :=
                    Finset.prod_mul_distrib
              _ = (1 + ε) ^ ((r.val - r₀.val) * k) * ∏ θ : Fin k, P r₀ (a θ) := by
                    simp [pow_mul]
          have hP0_nn : 0 ≤ ∏ θ : Fin k, P r₀ (a θ) :=
            Finset.prod_nonneg fun θ _ ↦ hP_nn r₀ (a θ)
          exact hprod_le.trans (mul_le_mul_of_nonneg_right hfac hP0_nn)
        · simp
      calc
        ∑ r ∈ B, prodP r
            ≤ ∑ r ∈ B, Real.exp 1 *
                ∑ a : Fin k → Fin N,
                  if TupleInConflict (S r) a then ∏ θ : Fin k, P r₀ (a θ) else 0 :=
              Finset.sum_le_sum hterm
        _ = Real.exp 1 *
              ∑ a : Fin k → Fin N,
                ∑ r ∈ B, if TupleInConflict (S r) a then ∏ θ : Fin k, P r₀ (a θ) else 0 := by
              rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ Real.exp 1 * ∑ a : Fin k → Fin N, (C : ℝ) * ∏ θ : Fin k, P r₀ (a θ) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ ?_)
                (Real.exp_pos 1).le
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              have hcnt : (B.filter fun r ↦ TupleInConflict (S r) a).card ≤ C := by
                have hsub : B.filter (fun r ↦ TupleInConflict (S r) a) ⊆
                    Finset.univ.filter (fun r ↦ TupleInConflict (S r) a) :=
                  Finset.filter_subset_filter _ (Finset.subset_univ B)
                have hcard_eq : (Finset.univ.filter (fun r ↦ TupleInConflict (S r) a)).card =
                    tupleConflictCount S a := (tupleConflictCount_eq_card S a).symm
                exact (Finset.card_le_card hsub).trans
                  (hcard_eq.le.trans ((tupleConflictCount_le_tupleConflictNumber S a).trans hC))
              exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcnt)
                (Finset.prod_nonneg fun θ _ ↦ hP_nn r₀ (a θ))
        _ = Real.exp 1 * (C : ℝ) * ∑ a : Fin k → Fin N, ∏ θ : Fin k, P r₀ (a θ) := by
              rw [← Finset.mul_sum]; ring
        _ = Real.exp 1 * (C : ℝ) := by
              have hsum1 : (∑ a : Fin k → Fin N, ∏ θ : Fin k, P r₀ (a θ)) = 1 := by
                rw [← Fintype.prod_sum]
                simp [hP_sum r₀]
              rw [hsum1, mul_one]
    · change ∑ r ∈ B, prodP r ≤ Real.exp 1 * (C : ℝ)
      rw [Finset.not_nonempty_iff_eq_empty.mp hB, Finset.sum_empty]
      positivity
  have hsum_prodP : ∑ r : Fin T, prodP r ≤
      Real.exp 1 * (C : ℝ) * ((T : ℝ) * ((k : ℝ) * ε) + 1) := by
    have hpart :
        ∑ r : Fin T, prodP r =
          ∑ b : Fin m, ∑ r ∈ Finset.univ.filter (fun r : Fin T ↦ r.val / ℓ = b.val), prodP r := by
      rw [← Finset.sum_biUnion]
      · congr 1
        ext r
        simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
        exact ⟨⟨r.val / ℓ, hm_bound r⟩, rfl⟩
      · intro b₁ _ b₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro r hr₁ hr₂
        rw [Finset.mem_filter] at hr₁ hr₂
        exact hne (Fin.ext (hr₁.2.symm.trans hr₂.2))
    have hm_le : (m : ℝ) ≤ (T : ℝ) * ((k : ℝ) * ε) + 1 := by
      have hm_nat : m ≤ T / ℓ + 1 := by
        have : T + ℓ - 1 ≤ T + ℓ := by omega
        have h1 : (T + ℓ - 1) / ℓ ≤ (T + ℓ) / ℓ := Nat.div_le_div_right this
        rw [Nat.add_div_right T hℓ_pos] at h1
        exact h1
      have hdiv_le : ((T / ℓ : ℕ) : ℝ) ≤ (T : ℝ) / (ℓ : ℝ) := Nat.cast_div_le
      have hT_div : (T : ℝ) / (ℓ : ℝ) ≤ (T : ℝ) * ((k : ℝ) * ε) := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hℓ_pos)]
        have h1 : 1 ≤ (ℓ : ℝ) * ((k : ℝ) * ε) := by
          have hkε_pos : 0 < (k : ℝ) * ε := by positivity
          have := mul_lt_mul_of_pos_right hℓ_gt hkε_pos
          rw [one_div_mul_cancel hkε_pos.ne'] at this
          exact this.le
        calc
          (T : ℝ) = (T : ℝ) * 1 := (mul_one _).symm
          _ ≤ (T : ℝ) * ((ℓ : ℝ) * ((k : ℝ) * ε)) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg T)
          _ = (T : ℝ) * ((k : ℝ) * ε) * (ℓ : ℝ) := by ring
      calc
        (m : ℝ) ≤ ((T / ℓ + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hm_nat
        _ = ((T / ℓ : ℕ) : ℝ) + 1 := by rw [Nat.cast_add, Nat.cast_one]
        _ ≤ (T : ℝ) / (ℓ : ℝ) + 1 := by linarith
        _ ≤ (T : ℝ) * ((k : ℝ) * ε) + 1 := by linarith
    calc
      ∑ r : Fin T, prodP r
          = ∑ b : Fin m,
              ∑ r ∈ Finset.univ.filter (fun r : Fin T ↦ r.val / ℓ = b.val), prodP r := hpart
      _ ≤ ∑ _b : Fin m, Real.exp 1 * (C : ℝ) := Finset.sum_le_sum fun b _ ↦ hblock_sum b
      _ = Real.exp 1 * (C : ℝ) * (m : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ Real.exp 1 * (C : ℝ) * ((T : ℝ) * ((k : ℝ) * ε) + 1) :=
            mul_le_mul_of_nonneg_left hm_le (by positivity)
  -- Step 5: Power-mean inequality (`eq_prod2`) and combine
  have hsum_δ :
      ∑ r : Fin T, δ r ≤
        (T : ℝ) ^ (1 - 1 / (k : ℝ)) *
          ((Real.exp 1 * (C : ℝ) * ((T : ℝ) * ((k : ℝ) * ε) + 1)) ^ (1 / (k : ℝ))) := by
    have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hT_posR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have hsum_nn : 0 ≤ ∑ r : Fin T, δ r := Finset.sum_nonneg fun r _ ↦ hδ_nn r
    have hrhs_nn : 0 ≤ Real.exp 1 * (C : ℝ) * ((T : ℝ) * ((k : ℝ) * ε) + 1) := by positivity
    have hpow : (∑ r : Fin T, δ r) ^ k ≤
        (T : ℝ) ^ (k - 1) * (Real.exp 1 * (C : ℝ) * ((T : ℝ) * ((k : ℝ) * ε) + 1)) := by
      calc
        (∑ r : Fin T, δ r) ^ k
            ≤ (T : ℝ) ^ (k - 1) * ∑ r : Fin T, δ r ^ k :=
              sum_pow_le_card_mul_sum_pow hT hk δ hδ_nn
        _ ≤ (T : ℝ) ^ (k - 1) * ∑ r : Fin T, prodP r :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ hδ_pow_le r) (by positivity)
        _ ≤ (T : ℝ) ^ (k - 1) * (Real.exp 1 * (C : ℝ) * ((T : ℝ) * ((k : ℝ) * ε) + 1)) :=
              mul_le_mul_of_nonneg_left hsum_prodP (by positivity)
    have hrpow := Real.rpow_le_rpow (pow_nonneg hsum_nn k) hpow (by positivity : (0 : ℝ) ≤ 1 / k)
    rw [← Real.rpow_natCast (∑ r : Fin T, δ r) k, ← Real.rpow_mul hsum_nn,
      mul_one_div_cancel hk_posR.ne', Real.rpow_one] at hrpow
    rw [Real.mul_rpow (by positivity) hrhs_nn, ← Real.rpow_natCast (T : ℝ) (k - 1),
      ← Real.rpow_mul hT_posR.le] at hrpow
    have hexp : ((k - 1 : ℕ) : ℝ) * (1 / (k : ℝ)) = 1 - 1 / (k : ℝ) := by
      rw [Nat.cast_sub (Nat.succ_le_of_lt hk), Nat.cast_one]
      field_simp [hk_posR.ne']
    rw [hexp] at hrpow
    exact hrpow
  linarith

/-- **Theorem 2** (`main.tex:315-319`, Section 3, ):
For any `k ≥ 1`, `N ≥ 2`, `T`, and `C`, there is a strategy of the Decision Maker guaranteeing
that all agents are dissatisfied at most
`20 * T ^ (1 - 1 / (k + 1)) * (C * k * Real.log N) ^ (1 / (k + 1))`
times in tuple `C`-conflict (and hence `C`-conflict) perpetual voting with `k` options, `N`
agents, and `T` rounds. -/
theorem thm_combi_tuple {k N T C : ℕ} (hk : 0 < k) (hN : 2 ≤ N) :
    ∃ σ : DMStrategy k N, TupleGuaranteesDissatisfaction σ T C
      (20 * (T : ℝ) ^ (1 - 1 / ((k : ℝ) + 1)) *
        ((C : ℝ) * (k : ℝ) * Real.log (N : ℝ)) ^ (1 / ((k : ℝ) + 1))) := by
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hNpos : 0 < N := by omega
  have hlogN_ge_half : (1 : ℝ) / 2 ≤ Real.log (N : ℝ) := by
    have h2le : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hexp : Real.exp (1 / 2) ≤ 2 := by
      have hsq : (Real.exp (1 / 2)) ^ 2 ≤ 2 ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
        linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2)]
    calc
      (1 : ℝ) / 2 = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos _) (hexp.trans h2le)
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  -- Edge case `T = 0`
  by_cases hT0 : T = 0
  · subst hT0
    refine ⟨fun _ _ ↦ ⟨0, hk⟩, ?_⟩
    rw [tupleGuaranteesDissatisfaction_iff]
    intro S _ i
    have h0 : dissatisfaction (playOfProfiles (fun _ _ ↦ ⟨0, hk⟩) S) i = 0 :=
      Nat.eq_zero_of_le_zero (dissatisfaction_le_rounds _ i)
    rw [h0, Nat.cast_zero]
    positivity
  have hT : 0 < T := Nat.pos_of_ne_zero hT0
  -- Edge case `C = 0`
  by_cases hC0 : C = 0
  · subst hC0
    obtain ⟨σ, hσ⟩ := exists_strategy_zero_conflict (N := N) (T := T) hk
    rw [tupleGuaranteesDissatisfaction_iff] at hσ
    refine ⟨σ, ?_⟩
    rw [tupleGuaranteesDissatisfaction_iff]
    intro S hS i
    exact (hσ S hS i).trans (by positivity)
  have hC : 0 < C := Nat.pos_of_ne_zero hC0
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hCpos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  -- Case 1: `T < C * k * ln N` (trivial bound `D_i ≤ T`)
  by_cases hsmall : (T : ℝ) < (C : ℝ) * (k : ℝ) * Real.log (N : ℝ)
  · refine ⟨fun _ _ ↦ ⟨0, hk⟩, ?_⟩
    rw [tupleGuaranteesDissatisfaction_iff]
    intro S _ i
    have hDleT : (dissatisfaction (playOfProfiles (fun _ _ ↦ ⟨0, hk⟩) S) i : ℝ) ≤ (T : ℝ) :=
      Nat.cast_le.mpr (dissatisfaction_le_rounds _ i)
    have hTrhs :
        (T : ℝ) ≤ (T : ℝ) ^ (1 - 1 / ((k : ℝ) + 1)) *
          ((C : ℝ) * (k : ℝ) * Real.log (N : ℝ)) ^ (1 / ((k : ℝ) + 1)) := by
      calc
        (T : ℝ) = (T : ℝ) ^ (1 - 1 / ((k : ℝ) + 1)) * (T : ℝ) ^ (1 / ((k : ℝ) + 1)) := by
            rw [← Real.rpow_add hTpos]; simp
        _ ≤ (T : ℝ) ^ (1 - 1 / ((k : ℝ) + 1)) *
              ((C : ℝ) * (k : ℝ) * Real.log (N : ℝ)) ^ (1 / ((k : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hTpos.le hsmall.le (by positivity)) (by positivity)
    linarith [hDleT, hTrhs, show (0 : ℝ) ≤ (T : ℝ) ^ (1 - 1 / ((k : ℝ) + 1)) *
      ((C : ℝ) * (k : ℝ) * Real.log (N : ℝ)) ^ (1 / ((k : ℝ) + 1)) by positivity]
  -- Case 2: `C * k * ln N ≤ T`
  push Not at hsmall
  let ε : ℝ := (Real.log (N : ℝ) / (T : ℝ)) ^ (1 - 1 / ((k : ℝ) + 1)) *
    (1 / ((C : ℝ) * (k : ℝ))) ^ (1 / ((k : ℝ) + 1))
  have hεpos : 0 < ε := by positivity
  have hCk_ge1 : (1 : ℝ) ≤ (C : ℝ) * (k : ℝ) := by
    have hC1 : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hε_le_inv : ε ≤ 1 / ((C : ℝ) * (k : ℝ)) := by
    have hratio : Real.log (N : ℝ) / (T : ℝ) ≤ 1 / ((C : ℝ) * (k : ℝ)) := by
      rw [div_le_div_iff₀ hTpos (by positivity)]
      linarith
    have hexp_nn : (0 : ℝ) ≤ 1 - 1 / ((k : ℝ) + 1) := by
      have : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) hk1_pos.le
      linarith
    calc
      ε ≤ (1 / ((C : ℝ) * (k : ℝ))) ^ (1 - 1 / ((k : ℝ) + 1)) *
            (1 / ((C : ℝ) * (k : ℝ))) ^ (1 / ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (by positivity) hratio hexp_nn) (by positivity)
      _ = 1 / ((C : ℝ) * (k : ℝ)) := by
          rw [← Real.rpow_add (by positivity)]; simp
  have hε1 : ε ≤ 1 := hε_le_inv.trans (div_le_one_of_le₀ hCk_ge1 (by positivity))
  refine ⟨expWeightsStrategy k N hk ε, ?_⟩
  rw [tupleGuaranteesDissatisfaction_iff]
  intro S hS i
  have hcore := expWeights_core_bound hk hNpos hT hεpos hε1 S hS i
  let B : ℝ := (T : ℝ) ^ (1 - 1 / ((k : ℝ) + 1)) *
    ((C : ℝ) * (k : ℝ) * Real.log (N : ℝ)) ^ (1 / ((k : ℝ) + 1))
  have hBpos : 0 < B := by positivity
  -- Algebraic simplification of the two terms in `hcore`
  have hterm1 : Real.log (N : ℝ) / ε = B := by
    have h1 : 1 - 1 / ((k : ℝ) + 1) = (k : ℝ) / ((k : ℝ) + 1) := by
      field_simp [hk1_pos.ne']; ring
    have hlog_eq : Real.log (N : ℝ) =
        Real.log (N : ℝ) ^ ((k : ℝ) / ((k : ℝ) + 1)) *
          Real.log (N : ℝ) ^ (1 / ((k : ℝ) + 1)) := by
      rw [← Real.rpow_add hlogN_pos]
      have : (k : ℝ) / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) = 1 := by
        field_simp [hk1_pos.ne']
      rw [this, Real.rpow_one]
    have hLpos : 0 < Real.log (N : ℝ) ^ ((k : ℝ) / ((k : ℝ) + 1)) := by positivity
    have hTpowpos : 0 < (T : ℝ) ^ ((k : ℝ) / ((k : ℝ) + 1)) := by positivity
    have hCkpowpos : 0 < ((C : ℝ) * (k : ℝ)) ^ (1 / ((k : ℝ) + 1)) := by positivity
    calc
      Real.log (N : ℝ) / ε
          = (Real.log (N : ℝ) ^ ((k : ℝ) / ((k : ℝ) + 1)) *
              Real.log (N : ℝ) ^ (1 / ((k : ℝ) + 1))) /
            ((Real.log (N : ℝ) ^ ((k : ℝ) / ((k : ℝ) + 1)) /
              (T : ℝ) ^ ((k : ℝ) / ((k : ℝ) + 1))) *
              (1 / ((C : ℝ) * (k : ℝ)) ^ (1 / ((k : ℝ) + 1)))) := by
            simp only [ε, h1]
            rw [Real.div_rpow hlogN_pos.le hTpos.le, Real.div_rpow zero_le_one (by positivity),
              Real.one_rpow]
            congr 1
      _ = (T : ℝ) ^ ((k : ℝ) / ((k : ℝ) + 1)) *
            (((C : ℝ) * (k : ℝ)) ^ (1 / ((k : ℝ) + 1)) *
              Real.log (N : ℝ) ^ (1 / ((k : ℝ) + 1))) := by
            field_simp [hLpos.ne', hTpowpos.ne', hCkpowpos.ne']
      _ = B := by
            simp only [B, h1]
            rw [Real.mul_rpow (by positivity) hlogN_pos.le]
  -- Lower bound `k * T * ε ≥ 1 / 2` so `T * (k * ε) + 1 ≤ 3 * (T * k * ε)`
  have hkTε_ge : (1 : ℝ) / 2 ≤ (T : ℝ) * ((k : ℝ) * ε) := by
    have hpow : ((T : ℝ) * ((k : ℝ) * ε)) ^ ((k : ℝ) + 1) ≥ (Real.log (N : ℝ)) ^ ((k : ℝ) + 1) := by
      have h1 : 1 - 1 / ((k : ℝ) + 1) = (k : ℝ) / ((k : ℝ) + 1) := by
        field_simp [hk1_pos.ne']; ring
      have hTk : 0 < (T : ℝ) * (k : ℝ) := by positivity
      have hε_eq : (T : ℝ) * ((k : ℝ) * ε) =
          ((T : ℝ) * (k : ℝ)) *
            ((Real.log (N : ℝ) / (T : ℝ)) ^ ((k : ℝ) / ((k : ℝ) + 1)) *
              (1 / ((C : ℝ) * (k : ℝ))) ^ (1 / ((k : ℝ) + 1))) := by
        simp only [ε, h1]; ring
      rw [hε_eq, Real.mul_rpow hTk.le (by positivity),
        Real.mul_rpow hTpos.le hkpos.le,
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
        div_mul_cancel₀ _ hk1_pos.ne', one_div_mul_cancel hk1_pos.ne', Real.rpow_one,
        Real.div_rpow hlogN_pos.le hTpos.le,
        Real.rpow_add hTpos, Real.rpow_one, Real.rpow_add hkpos, Real.rpow_one]
      have hTpow : (T : ℝ) ^ (k : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hTpos _).ne'
      have hsimp : (T : ℝ) ^ (k : ℝ) * (T : ℝ) * ((k : ℝ) ^ (k : ℝ) * (k : ℝ)) *
          (Real.log (N : ℝ) ^ (k : ℝ) / (T : ℝ) ^ (k : ℝ) * (1 / ((C : ℝ) * (k : ℝ)))) =
          ((T : ℝ) / ((C : ℝ) * (k : ℝ))) * (k : ℝ) ^ ((k : ℝ) + 1) *
            Real.log (N : ℝ) ^ (k : ℝ) := by
        rw [Real.rpow_add hkpos, Real.rpow_one]
        field_simp [hTpow, hCpos.ne', hkpos.ne']
      rw [hsimp, Real.rpow_add hlogN_pos, Real.rpow_one]
      have hratio : Real.log (N : ℝ) ≤ (T : ℝ) / ((C : ℝ) * (k : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ ((k : ℝ) + 1) :=
        Real.one_le_rpow (by exact_mod_cast hk) hk1_pos.le
      calc
        Real.log (N : ℝ) ^ (k : ℝ) * Real.log (N : ℝ)
            = Real.log (N : ℝ) * 1 * Real.log (N : ℝ) ^ (k : ℝ) := by ring
        _ ≤ ((T : ℝ) / ((C : ℝ) * (k : ℝ))) * (k : ℝ) ^ ((k : ℝ) + 1) *
              Real.log (N : ℝ) ^ (k : ℝ) := by
            gcongr
    have hle := Real.rpow_le_rpow (by positivity) hpow (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1))
    rw [← Real.rpow_mul hlogN_pos.le, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hk1_pos.ne', Real.rpow_one, Real.rpow_one] at hle
    linarith
  -- Bound the second term by `9 * B`
  have hterm2 :
      (T : ℝ) ^ (1 - 1 / (k : ℝ)) *
        ((Real.exp 1 * (C : ℝ) * ((T : ℝ) * ((k : ℝ) * ε) + 1)) ^ (1 / (k : ℝ))) ≤
        9 * B := by
    have hexp_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hinner :
        Real.exp 1 * (C : ℝ) * ((T : ℝ) * ((k : ℝ) * ε) + 1) ≤
          9 * ((C : ℝ) * (k : ℝ) * (T : ℝ) * ε) := by
      have h1 : (T : ℝ) * ((k : ℝ) * ε) + 1 ≤ 3 * ((T : ℝ) * ((k : ℝ) * ε)) := by linarith
      have h2 : Real.exp 1 * ((T : ℝ) * ((k : ℝ) * ε) + 1) ≤
          9 * ((T : ℝ) * ((k : ℝ) * ε)) := by nlinarith
      have h3 : Real.exp 1 * (C : ℝ) * ((T : ℝ) * ((k : ℝ) * ε) + 1) ≤
          9 * (C : ℝ) * ((T : ℝ) * ((k : ℝ) * ε)) := by nlinarith
      linarith
    have h9le : (9 : ℝ) ^ (1 / (k : ℝ)) ≤ 9 := by
      have hinv : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) hkpos.le
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 9) hinv).trans_eq
        (Real.rpow_one 9)
    have hprod_eq :
        (T : ℝ) ^ (1 - 1 / (k : ℝ)) *
          ((C : ℝ) * (k : ℝ) * (T : ℝ) * ε) ^ (1 / (k : ℝ)) = B := by
      have h1 : 1 - 1 / ((k : ℝ) + 1) = (k : ℝ) / ((k : ℝ) + 1) := by
        field_simp [hk1_pos.ne']; ring
      have hCkT : (C : ℝ) * (k : ℝ) * (T : ℝ) * ε =
          (T : ℝ) * ((C : ℝ) * (k : ℝ) * ε) := by ring
      rw [hCkT, Real.mul_rpow hTpos.le (by positivity), ← mul_assoc,
        ← Real.rpow_add hTpos]
      have hT1 : 1 - 1 / (k : ℝ) + 1 / (k : ℝ) = 1 := by ring
      rw [hT1, Real.rpow_one]
      have hCkε : (C : ℝ) * (k : ℝ) * ε =
          ((C : ℝ) * (k : ℝ)) ^ ((k : ℝ) / ((k : ℝ) + 1)) *
            (Real.log (N : ℝ) / (T : ℝ)) ^ ((k : ℝ) / ((k : ℝ) + 1)) := by
        have hCk_split : (C : ℝ) * (k : ℝ) =
            ((C : ℝ) * (k : ℝ)) ^ ((k : ℝ) / ((k : ℝ) + 1)) *
              ((C : ℝ) * (k : ℝ)) ^ (1 / ((k : ℝ) + 1)) := by
          rw [← Real.rpow_add (by positivity)]
          have : (k : ℝ) / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) = 1 := by
            field_simp [hk1_pos.ne']
          rw [this, Real.rpow_one]
        have hCkpow : ((C : ℝ) * (k : ℝ)) ^ (1 / ((k : ℝ) + 1)) ≠ 0 := by positivity
        calc
          (C : ℝ) * (k : ℝ) * ε
              = (((C : ℝ) * (k : ℝ)) ^ ((k : ℝ) / ((k : ℝ) + 1)) *
                  ((C : ℝ) * (k : ℝ)) ^ (1 / ((k : ℝ) + 1))) *
                ((Real.log (N : ℝ) / (T : ℝ)) ^ ((k : ℝ) / ((k : ℝ) + 1)) *
                  (1 / ((C : ℝ) * (k : ℝ)) ^ (1 / ((k : ℝ) + 1)))) := by
                simp only [ε, h1]
                rw [Real.div_rpow zero_le_one (by positivity), Real.one_rpow]
                congr 1
          _ = ((C : ℝ) * (k : ℝ)) ^ ((k : ℝ) / ((k : ℝ) + 1)) *
                (Real.log (N : ℝ) / (T : ℝ)) ^ ((k : ℝ) / ((k : ℝ) + 1)) := by
                field_simp [hCkpow]
      rw [hCkε, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
      have hexp_k : (k : ℝ) / ((k : ℝ) + 1) * (1 / (k : ℝ)) = 1 / ((k : ℝ) + 1) := by
        field_simp [hkpos.ne', hk1_pos.ne']
      rw [hexp_k, Real.div_rpow hlogN_pos.le hTpos.le]
      simp only [B, h1]
      rw [Real.mul_rpow (by positivity) hlogN_pos.le]
      have hT_split : (T : ℝ) =
          (T : ℝ) ^ ((k : ℝ) / ((k : ℝ) + 1)) * (T : ℝ) ^ (1 / ((k : ℝ) + 1)) := by
        rw [← Real.rpow_add hTpos]
        have : (k : ℝ) / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) = 1 := by
          field_simp [hk1_pos.ne']
        rw [this, Real.rpow_one]
      have hTpow : (T : ℝ) ^ (1 / ((k : ℝ) + 1)) ≠ 0 := by positivity
      calc
        (T : ℝ) * (((C : ℝ) * (k : ℝ)) ^ (1 / ((k : ℝ) + 1)) *
            (Real.log (N : ℝ) ^ (1 / ((k : ℝ) + 1)) / (T : ℝ) ^ (1 / ((k : ℝ) + 1))))
            = ((T : ℝ) ^ ((k : ℝ) / ((k : ℝ) + 1)) * (T : ℝ) ^ (1 / ((k : ℝ) + 1))) *
                (((C : ℝ) * (k : ℝ)) ^ (1 / ((k : ℝ) + 1)) *
                  (Real.log (N : ℝ) ^ (1 / ((k : ℝ) + 1)) / (T : ℝ) ^ (1 / ((k : ℝ) + 1)))) := by
              rw [← hT_split]
        _ = (T : ℝ) ^ ((k : ℝ) / ((k : ℝ) + 1)) *
              (((C : ℝ) * (k : ℝ)) ^ (1 / ((k : ℝ) + 1)) * Real.log (N : ℝ) ^ (1 / ((k : ℝ) + 1)))
              := by field_simp [hTpow]
    calc
      (T : ℝ) ^ (1 - 1 / (k : ℝ)) *
          ((Real.exp 1 * (C : ℝ) * ((T : ℝ) * ((k : ℝ) * ε) + 1)) ^ (1 / (k : ℝ)))
          ≤ (T : ℝ) ^ (1 - 1 / (k : ℝ)) *
              ((9 * ((C : ℝ) * (k : ℝ) * (T : ℝ) * ε)) ^ (1 / (k : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) hinner (by positivity)) (by positivity)
      _ = (9 : ℝ) ^ (1 / (k : ℝ)) *
            ((T : ℝ) ^ (1 - 1 / (k : ℝ)) *
              ((C : ℝ) * (k : ℝ) * (T : ℝ) * ε) ^ (1 / (k : ℝ))) := by
            rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
      _ = (9 : ℝ) ^ (1 / (k : ℝ)) * B := by rw [hprod_eq]
      _ ≤ 9 * B := mul_le_mul_of_nonneg_right h9le hBpos.le
  calc
    (dissatisfaction (playOfProfiles (expWeightsStrategy k N hk ε) S) i : ℝ)
        ≤ 2 * Real.log (N : ℝ) / ε +
            2 * ((T : ℝ) ^ (1 - 1 / (k : ℝ)) *
              ((Real.exp 1 * (C : ℝ) * ((T : ℝ) * ((k : ℝ) * ε) + 1)) ^ (1 / (k : ℝ)))) :=
          hcore
    _ = 2 * B +
          2 * ((T : ℝ) ^ (1 - 1 / (k : ℝ)) *
            ((Real.exp 1 * (C : ℝ) * ((T : ℝ) * ((k : ℝ) * ε) + 1)) ^ (1 / (k : ℝ)))) := by
          rw [mul_div_assoc, hterm1]
    _ ≤ 2 * B + 2 * (9 * B) := by linarith
    _ = 20 * (T : ℝ) ^ (1 - 1 / ((k : ℝ) + 1)) *
          ((C : ℝ) * (k : ℝ) * Real.log (N : ℝ)) ^ (1 / ((k : ℝ) + 1)) := by
          simp only [B]; ring

/-- **Theorem 2** (`main.tex:315-319`, Section 3, ):
There exists an absolute constant `A > 0` (explicitly `A = 20`) such that for all `k ≥ 1`,
`N ≥ 2`, `T`, and `C`, there is a strategy of the Decision Maker guaranteeing dissatisfaction at
most `A * T ^ (1 - 1 / (k + 1)) * (C * k * Real.log N) ^ (1 / (k + 1))` in `C`-conflict
perpetual voting with `k` options, `N` agents, and `T` rounds. -/
theorem thm_combi :
    ∃ A : ℝ, 0 < A ∧ ∀ {k N T C : ℕ}, 0 < k → 2 ≤ N →
      ∃ σ : DMStrategy k N, GuaranteesDissatisfaction σ T C
        (A * (T : ℝ) ^ (1 - 1 / ((k : ℝ) + 1)) *
          ((C : ℝ) * (k : ℝ) * Real.log (N : ℝ)) ^ (1 / ((k : ℝ) + 1))) := by
  refine ⟨20, by norm_num, fun hk hN ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := thm_combi_tuple hk hN
  exact ⟨σ, guaranteesDissatisfaction_of_tuple hσ⟩

/-- All-`N` smoothed-logarithm version of Theorem 2 valid for every `N ≥ 1` (including `N = 1`)
by padding `N` agents to `N + 1 ≥ 2` agents. -/
theorem thm_combi_all :
    ∃ A : ℝ, 0 < A ∧ ∀ {k N T C : ℕ}, 0 < k → 1 ≤ N →
      ∃ σ : DMStrategy k N, GuaranteesDissatisfaction σ T C
        (A * (T : ℝ) ^ (1 - 1 / ((k : ℝ) + 1)) *
          ((C : ℝ) * (k : ℝ) * Real.log ((N + 1 : ℕ) : ℝ)) ^ (1 / ((k : ℝ) + 1))) := by
  refine ⟨20, by norm_num, fun {k N T C} hk hN ↦ ?_⟩
  obtain ⟨σ', hσ'⟩ := thm_combi_tuple (k := k) (N := N + 1) (T := T) (C := C) hk (by omega)
  rw [tupleGuaranteesDissatisfaction_iff] at hσ'
  let liftProf : Profile k N → Profile k (N + 1) :=
    fun p i ↦ if hi : i.val < N then p ⟨i.val, hi⟩ else Finset.univ
  let σ : DMStrategy k N :=
    fun hist p ↦ σ' (hist.map fun rc ↦ (liftProf rc.1, rc.2)) (liftProf p)
  refine ⟨σ, ?_⟩
  rw [guaranteesDissatisfaction_iff]
  intro S hS i
  let S' : Fin T → Profile k (N + 1) := fun r ↦ liftProf (S r)
  have hhist : ∀ (t : ℕ) (ht : t ≤ T),
      historyOfProfiles σ' S' t ht =
        (historyOfProfiles σ S t ht).map fun rc ↦ (liftProf rc.1, rc.2) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
        intro ht
        simp only [historyOfProfiles_succ, List.map_append, List.map_cons, List.map_nil]
        rw [ih (Nat.le_of_succ_le ht)]
  have hchoices : ∀ r : Fin T, (playOfProfiles σ S).choices r = (playOfProfiles σ' S').choices r :=
    fun r ↦ by
      simp only [playOfProfiles_choices, σ, S']
      rw [hhist r.val (Nat.le_of_lt r.isLt)]
  have hdis_eq : dissatisfaction (playOfProfiles σ S) i =
      dissatisfaction (playOfProfiles σ' S') ⟨i.val, by omega⟩ := by
    simp_rw [dissatisfaction_eq_card]
    congr 1
    ext r
    simp [hchoices r, S', liftProf, i.isLt]
  have hconf' : tupleConflictNumber S' ≤ C := by
    rw [tupleConflictNumber_le_iff]
    intro a
    by_cases hall : ∀ θ : Fin k, (a θ).val < N
    · let a' : Fin k → Fin N := fun θ ↦ ⟨(a θ).val, hall θ⟩
      have hcnt : tupleConflictCount S' a = tupleConflictCount S a' := by
        simp_rw [tupleConflictCount_eq_card]
        congr 1
        ext r
        rw [Finset.mem_filter, Finset.mem_filter]
        refine and_congr_right fun _ ↦ forall_congr' fun θ ↦ ?_
        simp [S', liftProf, a', hall θ]
      rw [hcnt]
      exact (tupleConflictCount_le_tupleConflictNumber S a').trans
        ((lemma_numbers S).trans hS)
    · push Not at hall
      obtain ⟨θ₀, hθ₀⟩ := hall
      have hzero : tupleConflictCount S' a = 0 := by
        rw [tupleConflictCount_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro r _ hc
        have hni := hc θ₀
        simp only [S', liftProf] at hni
        have hnotlt : ¬ (a θ₀).val < N := by omega
        simp [hnotlt] at hni
      omega
  rw [hdis_eq]
  exact hσ' S' hconf' ⟨i.val, by omega⟩

end Papers.arxiv_2501_01969
