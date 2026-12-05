module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jabari Hastings, Prasanna Ramakrishnan,
   "Fair metric distortion for matching with preferences", arXiv:2510.05460,
   https://arxiv.org/abs/2510.05460. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.RandomAssignment.RandomSerialDictatorship
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2510_05460.Defs

import Mathlib.Basic.ENNReal.Inv
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Max-Distortion Lower Bounds for Other Deterministic Mechanisms (Appendix D)

Formalization of Appendix D (`main.tex:794-835`) of *Fair metric distortion for matching with
preferences* (`arXiv:2510.05460`), proving exponential worst-case max-distortion lower bounds
for Serial Dictatorship (reusing `Cslib.GameTheory.RandomAssignment.serialDictatorship`) and
the Boston (Immediate Acceptance) mechanism.

## Main definitions

* `Papers.arxiv_2510_05460.bostonStep`, `Papers.arxiv_2510_05460.bostonMechanism`:
  round-by-round Immediate Acceptance (Boston) matching mechanism with fixed agent priority
  order `τ : Equiv.Perm (Fin n)`.

## Main results

* `Papers.arxiv_2510_05460.serialDictatorship_maxDistortion_lower_bound`
  (`prop:serial-dictator-lb`, `main.tex:799-813`): for every `n ≥ 2` and every fixed priority
  order `τ`, Serial Dictatorship has worst-case max-distortion at least `2 ^ (n - 1)` (`Ω(2^n)`).
* `Papers.arxiv_2510_05460.bostonMechanism_maxDistortion_lower_bound`
  (`prop:boston-mechanism-lb`, `main.tex:823-834`): for every `k ≥ 2` (`n = 1 + k * (k - 1) / 2`)
  and every fixed priority order `τ`, the Boston mechanism has worst-case max-distortion at
  least `2 ^ (k - 1) ≥ (1 / 2) * 2 ^ √n` (`Ω(2^{√n})`).
-/

public section

namespace Papers.arxiv_2510_05460

open Finset
open scoped ENNReal

/-! ### Agent-relabeling invariance for worst-case max-distortion -/

/-- Relabeling agents by `τ : Equiv.Perm (Fin n)` preserves worst-case max-distortion. -/
private theorem worstCaseTopKDistortion_one_relabel_ge {n : ℕ} (hn : 1 ≤ n)
    (σ : Profile n) (M τ : Equiv.Perm (Fin n)) :
    worstCaseTopKDistortion 1 M σ ≤
      worstCaseTopKDistortion 1 (τ.symm.trans M) (σ ∘ τ.symm) := by
  rw [worstCaseTopKDistortion_le_iff]
  intro d hd
  let d' : PseudoMetricSpace (Fin n ⊕ Fin n) :=
    PseudoMetricSpace.induced (Equiv.sumCongr τ.symm (Equiv.refl (Fin n))) d
  have hd'_dist : ∀ a b : Fin n, agentDist d' a b = agentDist d (τ.symm a) b := by
    intro a b
    rw [agentDist_eq_dist, agentDist_eq_dist]
    rfl
  have hd'_cons : IsConsistent d' (σ ∘ τ.symm) := by
    rw [isConsistent_iff] at hd ⊢
    intro a b c hlt
    rw [hd'_dist, hd'_dist]
    exact hd (τ.symm a) b c hlt
  have hcost_eq : ∀ M' : Equiv.Perm (Fin n), topKCost 1 d' M' = topKCost 1 d (τ.trans M') := by
    intro M'
    apply le_antisymm
    · rw [topKCost_one_le_iff hn]
      intro a
      rw [hd'_dist]
      have hle := agentDist_le_topKCost_one hn d (τ.trans M') (τ.symm a)
      simpa using hle
    · rw [topKCost_one_le_iff hn]
      intro a
      have hle := agentDist_le_topKCost_one hn d' M' (τ a)
      rw [hd'_dist] at hle
      simpa using hle
  have hopt_eq : optTopKCost 1 d' = optTopKCost 1 d := by
    apply le_antisymm
    · rw [le_optTopKCost_iff]
      intro M'
      have hcomp : τ.trans (τ.symm.trans M') = M' := by ext a; simp
      rw [← hcomp, ← hcost_eq (τ.symm.trans M')]
      exact optTopKCost_le 1 d' (τ.symm.trans M')
    · rw [le_optTopKCost_iff]
      intro M'
      rw [hcost_eq M']
      exact optTopKCost_le 1 d (τ.trans M')
  have hM_cost : topKCost 1 d' (τ.symm.trans M) = topKCost 1 d M := by
    rw [hcost_eq]
    have hcomp : τ.trans (τ.symm.trans M) = M := by ext a; simp
    rw [hcomp]
  have hdist_le : topKDistortion 1 M d ≤ topKDistortion 1 (τ.symm.trans M) d' := by
    by_cases htop : topKDistortion 1 (τ.symm.trans M) d' = ⊤
    · rw [htop]; exact le_top
    · set c : ℝ := (topKDistortion 1 (τ.symm.trans M) d').toReal
      have hc : 0 ≤ c := ENNReal.toReal_nonneg
      have hc_eq : ENNReal.ofReal c = topKDistortion 1 (τ.symm.trans M) d' :=
        ENNReal.ofReal_toReal htop
      rw [← hc_eq, topKDistortion_le_ofReal_iff hc]
      have hle' : topKCost 1 d' (τ.symm.trans M) ≤ c * optTopKCost 1 d' :=
        (topKDistortion_le_ofReal_iff hc).mp hc_eq.symm.le
      rwa [hM_cost, hopt_eq] at hle'
  exact hdist_le.trans (le_worstCaseTopKDistortion hd'_cons)

/-- Elementary supremum helper: if `ENNReal.ofReal ((A + ε) / (1 + ε)) ≤ X` for all
`0 < ε < 1`, then `ENNReal.ofReal A ≤ X`. -/
private theorem ofReal_le_of_forall_eps {A : ℝ} {X : ℝ≥0∞}
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 → ENNReal.ofReal ((A + ε) / (1 + ε)) ≤ X) :
    ENNReal.ofReal A ≤ X := by
  by_cases htop : X = ⊤
  · rw [htop]; exact le_top
  · set x : ℝ := X.toReal
    have hx : 0 ≤ x := ENNReal.toReal_nonneg
    have hX : ENNReal.ofReal x = X := ENNReal.ofReal_toReal htop
    rw [← hX, ENNReal.ofReal_le_ofReal_iff hx]
    by_contra hlt
    push Not at hlt
    set δ : ℝ := A - x
    have hδ : 0 < δ := by linarith
    set ε : ℝ := min (1 / 2) (δ / (2 * (x + 1)))
    have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hδ (by linarith))
    have hε_lt1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hle := h ε hε_pos hε_lt1
    rw [← hX, ENNReal.ofReal_le_ofReal_iff hx] at hle
    have h1ε : 0 < 1 + ε := by linarith
    have hmul : A + ε ≤ x * (1 + ε) := (div_le_iff₀ h1ε).mp hle
    have hε_le : ε ≤ δ / (2 * (x + 1)) := min_le_right _ _
    have hεx : ε * (x + 1) ≤ δ / 2 := by
      have hx1 : 0 < x + 1 := by linarith
      have h1 := mul_le_mul_of_nonneg_right hε_le hx1.le
      have h2 : δ / (2 * (x + 1)) * (x + 1) = δ / 2 := by
        field_simp
      linarith
    have hε_bound : x * ε ≤ δ / 2 := by nlinarith
    linarith

/-- Shared integrality lemma: when an agent sits at a positive integer `a : ℤ` and item `0` sits
at `-ε` (`0 < ε < 1`) while all other items sit at integers, changing `ε` from `1 / 2` to any
`0 < ε < 1` preserves the pairwise distance order from `a`. -/
private theorem dist_order_invariant_int {a : ℤ} (ha : 0 < a) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {b₁ b₂ : Bool} {m₁ m₂ : ℤ}
    (hle : |(a : ℝ) - (if b₁ then -(1 / 2 : ℝ) else (m₁ : ℝ))| ≤
      |(a : ℝ) - (if b₂ then -(1 / 2 : ℝ) else (m₂ : ℝ))|) :
    |(a : ℝ) - (if b₁ then -ε else (m₁ : ℝ))| ≤
      |(a : ℝ) - (if b₂ then -ε else (m₂ : ℝ))| := by
  have haR : (0 : ℝ) < (a : ℝ) := Int.cast_pos.mpr ha
  cases b₁ <;> cases b₂
  · simpa using hle
  · simp only [Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add] at hle ⊢
    rw [abs_of_pos (show (0 : ℝ) < (a : ℝ) + 1 / 2 by linarith)] at hle
    rw [abs_of_pos (show (0 : ℝ) < (a : ℝ) + ε by linarith)]
    have hdiff : ∃ d : ℤ, |(a : ℝ) - (m₁ : ℝ)| = (d : ℝ) :=
      ⟨|a - m₁|, by push_cast; rfl⟩
    rcases hdiff with ⟨d, hd⟩
    rw [hd] at hle ⊢
    have hle_int : d ≤ a := by
      by_contra hgt; push Not at hgt
      have : (a : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
      linarith
    have : (d : ℝ) ≤ (a : ℝ) := Int.cast_le.mpr hle_int
    linarith
  · simp only [Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add] at hle ⊢
    rw [abs_of_pos (show (0 : ℝ) < (a : ℝ) + 1 / 2 by linarith)] at hle
    rw [abs_of_pos (show (0 : ℝ) < (a : ℝ) + ε by linarith)]
    have hdiff : ∃ d : ℤ, |(a : ℝ) - (m₂ : ℝ)| = (d : ℝ) :=
      ⟨|a - m₂|, by push_cast; rfl⟩
    rcases hdiff with ⟨d, hd⟩
    rw [hd] at hle ⊢
    have hlt_int : a < d := by
      by_contra hge; push Not at hge
      have : (d : ℝ) ≤ (a : ℝ) := Int.cast_le.mpr hge
      linarith
    have : (a : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt_int
    linarith
  · simp only [↓reduceIte, sub_neg_eq_add, le_refl]

/-! ### Proposition D.1: Serial Dictatorship (`prop:serial-dictator-lb`, `main.tex:799-813`) -/

/-- Agent position in the Serial Dictatorship lower-bound instance (`main.tex:804-806`). -/
private def sdAgentPos {n : ℕ} (i : Fin n) : ℝ :=
  if i.val = 0 then 1 else (2 : ℝ) ^ i.val

/-- Item position parameterized by `0 < ε < 1` (`main.tex:808-810`). -/
private def sdItemPos {n : ℕ} (ε : ℝ) (j : Fin n) : ℝ :=
  if j.val = 0 then -ε else (2 : ℝ) ^ j.val

@[instance_reducible]
private def sdMetric (n : ℕ) (ε : ℝ) : PseudoMetricSpace (Fin n ⊕ Fin n) :=
  linePseudoMetric (Sum.elim sdAgentPos (sdItemPos ε))

private noncomputable def sdKey {n : ℕ} (i j : Fin n) : ℝ ×ₗ ℕ :=
  toLex (|sdAgentPos i - sdItemPos (1 / 2) j|, j.val)

private noncomputable def sdProfile (n : ℕ) : Profile n :=
  fun i ↦ Tuple.sort (sdKey i)

/-- Distance ordering invariance across all `0 < ε < 1` in the Serial Dictatorship instance. -/
private theorem sd_dist_order_invariant {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (i j₁ j₂ : Fin n)
    (hle : |sdAgentPos i - sdItemPos (1 / 2) j₁| ≤ |sdAgentPos i - sdItemPos (1 / 2) j₂|) :
    |sdAgentPos i - sdItemPos ε j₁| ≤ |sdAgentPos i - sdItemPos ε j₂| := by
  let a : ℤ := if i.val = 0 then 1 else (2 ^ i.val : ℕ)
  have ha_pos : 0 < a := by dsimp only [a]; split_ifs <;> positivity
  have ha_eq : sdAgentPos i = (a : ℝ) := by
    unfold sdAgentPos; dsimp only [a]; split_ifs <;> simp
  have hitem : ∀ δ : ℝ, ∀ j : Fin n,
      sdItemPos δ j = if decide (j.val = 0) then -δ else (((2 ^ j.val : ℕ) : ℤ) : ℝ) := by
    intro δ j; unfold sdItemPos; by_cases hj : j.val = 0 <;> simp [hj]
  rw [ha_eq, hitem ε j₁, hitem ε j₂]
  rw [ha_eq, hitem (1 / 2) j₁, hitem (1 / 2) j₂] at hle
  exact dist_order_invariant_int ha_pos hε0 hε1 hle

private theorem isConsistent_sdMetric {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsConsistent (sdMetric n ε) (sdProfile n) := by
  rw [isConsistent_iff_monotone]
  intro a r₁ r₂ hr
  have hmono := Tuple.monotone_sort (sdKey a) hr
  have hfst : |sdAgentPos a - sdItemPos (1 / 2) (sdProfile n a r₁)| ≤
      |sdAgentPos a - sdItemPos (1 / 2) (sdProfile n a r₂)| := by
    rcases eq_or_lt_of_le hmono with heq | hlt
    · exact le_of_eq (congrArg (fun x ↦ (ofLex x).1) heq)
    · dsimp only [Function.comp_apply, sdKey] at hlt
      rw [Prod.Lex.toLex_lt_toLex] at hlt
      rcases hlt with h1 | ⟨h1, _⟩
      · exact h1.le
      · exact le_of_eq h1
  dsimp only [sdMetric]
  rw [agentDist_linePseudoMetric, agentDist_linePseudoMetric]
  exact sd_dist_order_invariant hε0 hε1 a _ _ hfst

/-- Strict preference facts for `sdProfile n`: for `t < n - 1`, item `t + 1` is strictly
preferred by agent `t` over every item `b` with `b = 0` or `t + 1 < b`. -/
private theorem sdKey_lt_of_remaining {n : ℕ} {t b : Fin n} (ht : t.val + 1 < n)
    (hb : b.val = 0 ∨ t.val + 1 < b.val) :
    sdKey t ⟨t.val + 1, ht⟩ < sdKey t b := by
  rw [sdKey, sdKey, Prod.Lex.toLex_lt_toLex]
  left
  have hd_next : |sdAgentPos t - sdItemPos (1 / 2) ⟨t.val + 1, ht⟩| = sdAgentPos t := by
    unfold sdAgentPos sdItemPos
    by_cases ht0 : t.val = 0
    · simp only [ht0, ↓reduceIte, zero_add, one_ne_zero, pow_one]
      norm_num
    · have hne : t.val + 1 ≠ 0 := Nat.succ_ne_zero _
      simp only [ht0, hne, ↓reduceIte, pow_succ']
      have hdiff : (2 : ℝ) ^ t.val - 2 * (2 : ℝ) ^ t.val = -(2 : ℝ) ^ t.val := by ring
      rw [hdiff, abs_neg, abs_of_pos (by positivity)]
  rw [hd_next]
  rcases hb with hb0 | hbgt
  · simp only [sdItemPos, hb0, ↓reduceIte, sub_neg_eq_add]
    have ha : 0 < sdAgentPos t := by unfold sdAgentPos; split_ifs <;> positivity
    rw [abs_of_pos (by linarith)]
    linarith
  · have hbne : b.val ≠ 0 := by omega
    simp only [sdItemPos, hbne, ↓reduceIte]
    have hpow : (2 : ℝ) ^ (t.val + 2) ≤ (2 : ℝ) ^ b.val :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have ha_le : sdAgentPos t ≤ (2 : ℝ) ^ t.val := by
      unfold sdAgentPos
      split_ifs with ht0
      · rw [ht0, pow_zero]
      · exact le_rfl
    have h4 : 4 * (2 : ℝ) ^ t.val = (2 : ℝ) ^ (t.val + 2) := by
      rw [pow_add]; ring
    have ha_pos : 0 < sdAgentPos t := by unfold sdAgentPos; split_ifs <;> positivity
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ t.val := by positivity
    rw [abs_of_neg (by linarith)]
    linarith

/-- On `sdProfile n` with identity agent order `1`, Serial Dictatorship assigns each agent
`t < n - 1` to item `t + 1` and agent `n - 1` to item `0`. -/
private theorem serialDictatorship_sdProfile_step {n : ℕ} :
    ∀ t : Fin n, (ht : t.val + 1 < n) →
      Cslib.GameTheory.RandomAssignment.serialDictatorship (sdProfile n) 1 t =
        ⟨t.val + 1, ht⟩ := by
  let M := Cslib.GameTheory.RandomAssignment.serialDictatorship (sdProfile n) 1
  intro t
  induction hval : t.val using Nat.strong_induction_on generalizing t with
  | _ m ih =>
    intro ht
    have ht' : t.val + 1 < n := hval.symm ▸ ht
    let o : Fin n := ⟨t.val + 1, ht'⟩
    have hprev : ∀ s : Fin n, (hs : s.val < t.val) → M s = ⟨s.val + 1, by omega⟩ := fun s hs ↦
      ih s.val (by omega) s rfl (by omega)
    -- `M t` cannot be strictly less preferred than `o`, because `o` was not taken before `t`.
    have hnot_gt : ¬ ((sdProfile n t).symm o < (sdProfile n t).symm (M t)) := by
      intro hlt
      obtain ⟨j, hjlt, hj_eq⟩ :=
        Cslib.GameTheory.RandomAssignment.serialDictatorship_taken_before (sdProfile n) 1 hlt
      have hjlt' : j.val < t.val := hjlt
      have hj_val := hprev j hjlt'
      have heq : (⟨j.val + 1, by omega⟩ : Fin n) = o := hj_val.symm.trans hj_eq
      have : j.val + 1 = t.val + 1 := congrArg Fin.val heq
      omega
    -- `M t` cannot be strictly preferred over `o`, because every such item is in `{1, ..., t}`
    -- and was already taken by some `s < t`.
    have hnot_lt : ¬ ((sdProfile n t).symm (M t) < (sdProfile n t).symm o) := by
      intro hlt
      have hkey_le : sdKey t (M t) ≤ sdKey t o := by
        have hmono := Tuple.monotone_sort (sdKey t) hlt.le
        simpa [sdProfile] using hmono
      have hMt_range : 1 ≤ (M t).val ∧ (M t).val ≤ t.val := by
        by_contra hnot
        have hor : (M t).val = 0 ∨ t.val + 1 < (M t).val ∨ (M t).val = t.val + 1 := by omega
        rcases hor with h0 | hgt | heq
        · exact hkey_le.not_gt (sdKey_lt_of_remaining ht' (Or.inl h0))
        · exact hkey_le.not_gt (sdKey_lt_of_remaining ht' (Or.inr hgt))
        · have hMto : M t = o := Fin.ext heq
          exact lt_irrefl _ (hMto ▸ hlt)
      let s : Fin n := ⟨(M t).val - 1, by omega⟩
      have hs_lt : s.val < t.val := by simp only [s]; omega
      have hMs : M s = M t := by
        rw [hprev s hs_lt]
        ext
        simp only [s]
        omega
      have hst : s = t := M.injective hMs
      omega
    have hrank_eq : (sdProfile n t).symm (M t) = (sdProfile n t).symm o :=
      le_antisymm (not_lt.mp hnot_gt) (not_lt.mp hnot_lt)
    have hres : M t = o := (sdProfile n t).symm.injective hrank_eq
    simpa [o, hval] using hres

private theorem serialDictatorship_sdProfile_last {n : ℕ} (hn : 2 ≤ n) :
    Cslib.GameTheory.RandomAssignment.serialDictatorship (sdProfile n) 1 ⟨n - 1, by omega⟩ =
      ⟨0, by omega⟩ := by
  let M := Cslib.GameTheory.RandomAssignment.serialDictatorship (sdProfile n) 1
  by_contra hne
  have hpos : 0 < (M ⟨n - 1, by omega⟩).val :=
    Nat.pos_of_ne_zero (fun h0 ↦ hne (Fin.ext h0))
  let s : Fin n := ⟨(M ⟨n - 1, by omega⟩).val - 1, by omega⟩
  have hs_lt : s.val + 1 < n := by
    have := (M ⟨n - 1, by omega⟩).isLt
    simp only [s]; omega
  have hMs : M s = M ⟨n - 1, by omega⟩ := by
    rw [serialDictatorship_sdProfile_step s hs_lt]
    ext
    simp only [s]
    omega
  have hseq : s = ⟨n - 1, by omega⟩ := M.injective hMs
  have : s.val = n - 1 := congrArg Fin.val hseq
  omega

/-- **Proposition D.1 (`prop:serial-dictator-lb`, `main.tex:799-813`)**:
for every `n ≥ 2` and every fixed priority order `τ : Equiv.Perm (Fin n)`, Serial Dictatorship
(`Cslib.GameTheory.RandomAssignment.serialDictatorship`) has worst-case max-distortion at least
`2 ^ (n - 1)` (`Ω(2^n)`). -/
theorem serialDictatorship_maxDistortion_lower_bound {n : ℕ} (hn : 2 ≤ n)
    (τ : Equiv.Perm (Fin n)) :
    ∃ σ : Profile n,
      ENNReal.ofReal ((2 : ℝ) ^ (n - 1)) ≤
        worstCaseTopKDistortion 1
          (Cslib.GameTheory.RandomAssignment.serialDictatorship σ τ) σ := by
  have hn1 : 1 ≤ n := by omega
  let σ₀ := sdProfile n
  let M₀ := Cslib.GameTheory.RandomAssignment.serialDictatorship σ₀ 1
  have hbase : ENNReal.ofReal ((2 : ℝ) ^ (n - 1)) ≤ worstCaseTopKDistortion 1 M₀ σ₀ := by
    refine ofReal_le_of_forall_eps (fun ε hε0 hε1 ↦ ?_)
    refine le_trans ?_ (le_worstCaseTopKDistortion (isConsistent_sdMetric hε0 hε1))
    have hopt : optTopKCost 1 (sdMetric n ε) ≤ 1 + ε := by
      refine (optTopKCost_le 1 (sdMetric n ε) 1).trans ?_
      rw [topKCost_one_le_iff hn1]
      intro a
      rw [Equiv.Perm.coe_one, id_eq]
      dsimp only [sdMetric]
      rw [agentDist_linePseudoMetric]
      simp only [Sum.elim_inl, Sum.elim_inr]
      by_cases ha0 : a.val = 0
      · simp only [sdAgentPos, sdItemPos, ha0, ↓reduceIte, sub_neg_eq_add]
        rw [abs_of_pos (by linarith)]
      · simp only [sdAgentPos, sdItemPos, ha0, ↓reduceIte, sub_self, abs_zero]
        linarith
    have hcost : (2 : ℝ) ^ (n - 1) + ε ≤ topKCost 1 (sdMetric n ε) M₀ := by
      refine le_trans ?_ (agentDist_le_topKCost_one hn1 (sdMetric n ε) M₀ ⟨n - 1, by omega⟩)
      rw [show M₀ ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ from serialDictatorship_sdProfile_last hn]
      dsimp only [sdMetric]
      rw [agentDist_linePseudoMetric]
      simp only [Sum.elim_inl, Sum.elim_inr]
      have hne0 : n - 1 ≠ 0 := by omega
      simp only [sdAgentPos, sdItemPos, hne0, ↓reduceIte, sub_neg_eq_add]
      rw [abs_of_pos (by positivity)]
    exact ofReal_div_le_topKDistortion (k := 1) (M := M₀) (d := sdMetric n ε)
      (by linarith) hcost hopt
  refine ⟨σ₀ ∘ τ.symm, ?_⟩
  have hcomp : Cslib.GameTheory.RandomAssignment.serialDictatorship (σ₀ ∘ τ.symm) τ =
      τ.symm.trans M₀ := by
    refine Equiv.ext (fun i ↦ ?_)
    have h := Cslib.GameTheory.RandomAssignment.serialDictatorship_comp σ₀ τ.symm 1 i
    have hinv : (τ.symm)⁻¹ = τ := Equiv.Perm.inv_def τ.symm ▸ Equiv.symm_symm τ
    simpa [M₀, hinv] using h
  rw [hcomp]
  exact hbase.trans (worstCaseTopKDistortion_one_relabel_ge hn1 σ₀ M₀ τ)

/-! ### Proposition D.2: Boston Mechanism (`prop:boston-mechanism-lb`, `main.tex:820-834`) -/

/-- Set of items not yet matched in partial assignment `matched : Fin n → Option (Fin n)`. -/
private def bostonUnmatchedItems {n : ℕ} (matched : Fin n → Option (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun b : Fin n ↦ ∀ a : Fin n, matched a ≠ some b)

/-- Agent `a`'s favorite item in a nonempty set `U ⊆ Fin n` under profile `σ`. -/
private def favIn {n : ℕ} (σ : Profile n) (a : Fin n) (U : Finset (Fin n)) (hU : U.Nonempty) :
    Fin n :=
  σ a (U.inf' hU (fun b ↦ (σ a).symm b))

private theorem favIn_mem {n : ℕ} (σ : Profile n) (a : Fin n)
    {U : Finset (Fin n)} (hU : U.Nonempty) :
    favIn σ a U hU ∈ U := by
  obtain ⟨b, hbU, hbeq⟩ := Finset.exists_mem_eq_inf' hU (fun x ↦ (σ a).symm x)
  unfold favIn
  rw [hbeq, Equiv.apply_symm_apply]
  exact hbU

private theorem favIn_rank_le {n : ℕ} (σ : Profile n) (a : Fin n)
    {U : Finset (Fin n)} (hU : U.Nonempty) {b : Fin n} (hb : b ∈ U) :
    (σ a).symm (favIn σ a U hU) ≤ (σ a).symm b := by
  unfold favIn
  rw [Equiv.symm_apply_apply]
  exact Finset.inf'_le (fun x ↦ (σ a).symm x) hb

private theorem favIn_eq_of_min {n : ℕ} (σ : Profile n) (a : Fin n)
    {U : Finset (Fin n)} (hU : U.Nonempty) {b : Fin n} (hb : b ∈ U)
    (hmin : ∀ x ∈ U, (σ a).symm b ≤ (σ a).symm x) :
    favIn σ a U hU = b := by
  apply (σ a).symm.injective
  exact le_antisymm (favIn_rank_le σ a hU hb) (hmin _ (favIn_mem σ a hU))

/-- One round of the Boston (Immediate Acceptance) mechanism (`main.tex:820`):
every unmatched agent proposes to her favorite unmatched item, and each item receiving
proposals is irrevocably matched to its highest-priority proposer under `τ`. -/
def bostonStep {n : ℕ} (σ : Profile n) (τ : Equiv.Perm (Fin n))
    (matched : Fin n → Option (Fin n)) : Fin n → Option (Fin n) :=
  let U := bostonUnmatchedItems matched
  if hU : U.Nonempty then
    fun a ↦
      match matched a with
      | some b => some b
      | none =>
        let b := favIn σ a U hU
        if ∀ a' : Fin n, matched a' = none → favIn σ a' U hU = b →
            τ.symm a ≤ τ.symm a' then
          some b
        else
          none
  else
    matched

private def IsPartialMatching {n : ℕ} (matched : Fin n → Option (Fin n)) : Prop :=
  ∀ a₁ a₂ b, matched a₁ = some b → matched a₂ = some b → a₁ = a₂

private theorem bostonStep_preserves_some {n : ℕ} (σ : Profile n) (τ : Equiv.Perm (Fin n))
    {matched : Fin n → Option (Fin n)} {a b : Fin n} (h : matched a = some b) :
    bostonStep σ τ matched a = some b := by
  unfold bostonStep
  split_ifs
  · simp [h]
  · exact h

private theorem bostonStep_apply_none {n : ℕ} (σ : Profile n) (τ : Equiv.Perm (Fin n))
    {matched : Fin n → Option (Fin n)} {a : Fin n}
    (hU : (bostonUnmatchedItems matched).Nonempty) (ha : matched a = none) :
    bostonStep σ τ matched a =
      if ∀ a' : Fin n, matched a' = none →
          favIn σ a' (bostonUnmatchedItems matched) hU =
            favIn σ a (bostonUnmatchedItems matched) hU →
          τ.symm a ≤ τ.symm a' then
        some (favIn σ a (bostonUnmatchedItems matched) hU)
      else none := by
  unfold bostonStep
  rw [dite_eq_left_of_eq_true (eq_true hU)]
  simp [ha]

private theorem bostonStep_isPartialMatching {n : ℕ} (σ : Profile n) (τ : Equiv.Perm (Fin n))
    {matched : Fin n → Option (Fin n)} (hpm : IsPartialMatching matched) :
    IsPartialMatching (bostonStep σ τ matched) := by
  intro a₁ a₂ b h1 h2
  unfold bostonStep at h1 h2
  split_ifs at h1 h2 with hU
  · cases hm1 : matched a₁ with
    | some b₁ =>
      cases hm2 : matched a₂ with
      | some b₂ =>
        simp only [hm1] at h1
        simp only [hm2] at h2
        have hb1 : b₁ = b := Option.some.inj h1
        have hb2 : b₂ = b := Option.some.inj h2
        exact hpm a₁ a₂ b (hb1 ▸ hm1) (hb2 ▸ hm2)
      | none =>
        simp only [hm1] at h1
        simp only [hm2] at h2
        have hb1 : b₁ = b := Option.some.inj h1
        split_ifs at h2 with hwin2
        have hb2 : favIn σ a₂ (bostonUnmatchedItems matched) hU = b := Option.some.inj h2
        have hmem : b ∈ bostonUnmatchedItems matched := hb2 ▸ favIn_mem σ a₂ hU
        simp only [bostonUnmatchedItems, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact absurd (hb1 ▸ hm1) (hmem a₁)
    | none =>
      cases hm2 : matched a₂ with
      | some b₂ =>
        simp only [hm1] at h1
        simp only [hm2] at h2
        have hb2 : b₂ = b := Option.some.inj h2
        split_ifs at h1 with hwin1
        have hb1 : favIn σ a₁ (bostonUnmatchedItems matched) hU = b := Option.some.inj h1
        have hmem : b ∈ bostonUnmatchedItems matched := hb1 ▸ favIn_mem σ a₁ hU
        simp only [bostonUnmatchedItems, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact absurd (hb2 ▸ hm2) (hmem a₂)
      | none =>
        simp only [hm1] at h1
        simp only [hm2] at h2
        split_ifs at h1 with hwin1
        split_ifs at h2 with hwin2
        have hb1 : favIn σ a₁ (bostonUnmatchedItems matched) hU = b := Option.some.inj h1
        have hb2 : favIn σ a₂ (bostonUnmatchedItems matched) hU = b := Option.some.inj h2
        have hle1 : τ.symm a₁ ≤ τ.symm a₂ := hwin1 a₂ hm2 (hb2.trans hb1.symm)
        have hle2 : τ.symm a₂ ≤ τ.symm a₁ := hwin2 a₁ hm1 (hb1.trans hb2.symm)
        exact τ.symm.injective (le_antisymm hle1 hle2)
  · exact hpm a₁ a₂ b h1 h2

private theorem bostonUnmatchedItems_nonempty_of_exists_none {n : ℕ}
    {matched : Fin n → Option (Fin n)} {a₀ : Fin n} (ha₀ : matched a₀ = none) :
    (bostonUnmatchedItems matched).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hsurj : ∀ b : Fin n, ∃ a : Fin n, matched a = some b := by
    intro b
    have hnot : b ∉ bostonUnmatchedItems matched := hemp ▸ Finset.notMem_empty b
    simp only [bostonUnmatchedItems, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    push Not at hnot
    exact hnot
  let g : Fin n → Fin n := fun b ↦ (hsurj b).choose
  have hg_spec : ∀ b : Fin n, matched (g b) = some b := fun b ↦ (hsurj b).choose_spec
  have hg_inj : Function.Injective g := by
    intro b₁ b₂ heq
    have h1 := hg_spec b₁
    have h2 := hg_spec b₂
    rw [heq] at h1
    exact Option.some.inj (h1.symm.trans h2)
  have hg_surj : Function.Surjective g := (Finite.injective_iff_surjective.mp hg_inj)
  obtain ⟨b, hb⟩ := hg_surj a₀
  have h1 := hg_spec b
  rw [hb, ha₀] at h1
  exact absurd h1 (by simp)

private theorem bostonStep_progress {n : ℕ} (σ : Profile n) (τ : Equiv.Perm (Fin n))
    {matched : Fin n → Option (Fin n)}
    (hnone : ∃ a : Fin n, matched a = none) :
    (Finset.univ.filter (fun a : Fin n ↦ (matched a).isSome)).card + 1 ≤
      (Finset.univ.filter (fun a : Fin n ↦ (bostonStep σ τ matched a).isSome)).card := by
  obtain ⟨a₀, ha₀⟩ := hnone
  have hU : (bostonUnmatchedItems matched).Nonempty :=
    bostonUnmatchedItems_nonempty_of_exists_none ha₀
  let b₀ := favIn σ a₀ (bostonUnmatchedItems matched) hU
  let P : Finset (Fin n) :=
    Finset.univ.filter (fun a : Fin n ↦
      matched a = none ∧ favIn σ a (bostonUnmatchedItems matched) hU = b₀)
  have hP_ne : P.Nonempty := ⟨a₀, by simp [P, ha₀, b₀]⟩
  obtain ⟨a_win, ha_win_mem, ha_win_eq⟩ := Finset.exists_mem_eq_inf' hP_ne (fun a ↦ τ.symm a)
  simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at ha_win_mem
  have hwin_some : (bostonStep σ τ matched a_win).isSome = true := by
    rw [bostonStep_apply_none σ τ hU ha_win_mem.1]
    have hmin : ∀ a' : Fin n, matched a' = none →
        favIn σ a' (bostonUnmatchedItems matched) hU =
          favIn σ a_win (bostonUnmatchedItems matched) hU →
        τ.symm a_win ≤ τ.symm a' := by
      intro a' ha' hfav'
      rw [← ha_win_eq]
      exact Finset.inf'_le (fun a ↦ τ.symm a) (by simp [P, ha', hfav', ha_win_mem.2])
    split_ifs
    rfl
  have hsub :
      insert a_win (Finset.univ.filter (fun a : Fin n ↦ (matched a).isSome)) ⊆
        Finset.univ.filter (fun a : Fin n ↦ (bostonStep σ τ matched a).isSome) := by
    intro a ha
    rw [Finset.mem_insert] at ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases ha with rfl | hmem
    · exact hwin_some
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists] at hmem
      rcases hmem with ⟨b, hb⟩
      rw [bostonStep_preserves_some σ τ hb]
      rfl
  have hnotmem : a_win ∉ Finset.univ.filter (fun a : Fin n ↦ (matched a).isSome) := by
    simp [ha_win_mem.1]
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnotmem] at hle
  exact hle

private theorem bostonRun_isPartialMatching {n : ℕ} (σ : Profile n) (τ : Equiv.Perm (Fin n))
    (r : ℕ) : IsPartialMatching ((bostonStep σ τ)^[r] (fun _ ↦ none)) := by
  induction r with
  | zero =>
    intro a₁ a₂ b h1
    simp at h1
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact bostonStep_isPartialMatching σ τ ih

private theorem bostonRun_preserves_some {n : ℕ} (σ : Profile n) (τ : Equiv.Perm (Fin n))
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {a b : Fin n}
    (h : (bostonStep σ τ)^[r₁] (fun _ ↦ none) a = some b) :
    (bostonStep σ τ)^[r₂] (fun _ ↦ none) a = some b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction d with
  | zero => exact h
  | succ d ih =>
    rw [← add_assoc, Function.iterate_succ_apply']
    exact bostonStep_preserves_some σ τ ih

private theorem bostonRun_card_ge {n : ℕ} (σ : Profile n) (τ : Equiv.Perm (Fin n)) (r : ℕ) :
    min r n ≤ (Finset.univ.filter
      (fun a : Fin n ↦ ((bostonStep σ τ)^[r] (fun _ ↦ none) a).isSome)).card := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    by_cases hall : ∀ a : Fin n, ((bostonStep σ τ)^[r] (fun _ ↦ none) a).isSome = true
    · have hfull' : Finset.univ.filter
          (fun a : Fin n ↦ (bostonStep σ τ ((bostonStep σ τ)^[r] (fun _ ↦ none)) a).isSome) =
            Finset.univ := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hall a)
        rw [bostonStep_preserves_some σ τ hb]
        simp
      rw [hfull', Finset.card_univ, Fintype.card_fin]
      exact min_le_right _ _
    · push Not at hall
      rcases hall with ⟨a, ha⟩
      have ha_none : (bostonStep σ τ)^[r] (fun _ ↦ none) a = none := by
        cases h : (bostonStep σ τ)^[r] (fun _ ↦ none) a with
        | none => rfl
        | some b => simp [h] at ha
      have hprog := bostonStep_progress σ τ ⟨a, ha_none⟩
      have hcard_lt :
          (Finset.univ.filter (fun a : Fin n ↦
            ((bostonStep σ τ)^[r] (fun _ ↦ none) a).isSome)).card < n := by
        have hss : Finset.univ.filter
            (fun a : Fin n ↦ ((bostonStep σ τ)^[r] (fun _ ↦ none) a).isSome) ⊂ Finset.univ := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.subset_univ _, fun heq ↦ ?_⟩
          have : a ∈ Finset.univ.filter
              (fun a : Fin n ↦ ((bostonStep σ τ)^[r] (fun _ ↦ none) a).isSome) := by
            rw [heq]; exact Finset.mem_univ a
          simp [ha_none] at this
        simpa using Finset.card_lt_card hss
      have hr_lt : r < n := by omega
      have hmin1 : min r n = r := min_eq_left hr_lt.le
      have hmin2 : min (r + 1) n = r + 1 := min_eq_left hr_lt
      rw [hmin2]
      rw [hmin1] at ih
      omega

private theorem bostonRun_all_some {n : ℕ} (σ : Profile n) (τ : Equiv.Perm (Fin n)) (a : Fin n) :
    ((bostonStep σ τ)^[n] (fun _ ↦ none) a).isSome = true := by
  have hge := bostonRun_card_ge σ τ n
  rw [min_self] at hge
  let S : Finset (Fin n) :=
    Finset.univ.filter (fun a : Fin n ↦ ((bostonStep σ τ)^[n] (fun _ ↦ none) a).isSome)
  have hcard : S.card = Fintype.card (Fin n) :=
    le_antisymm (Finset.card_le_univ S) (by simpa [S] using hge)
  have heq : S = Finset.univ := Finset.eq_univ_of_card S hcard
  have hmem : a ∈ S := heq ▸ Finset.mem_univ a
  simpa [S] using hmem

/-- The Boston (Immediate Acceptance) mechanism (`main.tex:820`), returning the perfect matching
obtained after `n` rounds of immediate acceptance with fixed agent priority order `τ`. -/
noncomputable def bostonMechanism {n : ℕ} (σ : Profile n) (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) :=
  let f : Fin n → Fin n := fun a ↦
    ((bostonStep σ τ)^[n] (fun _ ↦ none) a).get (bostonRun_all_some σ τ a)
  have hf_inj : Function.Injective f := by
    intro a₁ a₂ heq
    have h1 : (bostonStep σ τ)^[n] (fun _ ↦ none) a₁ = some (f a₁) :=
      (Option.some_get (bostonRun_all_some σ τ a₁)).symm
    have h2 : (bostonStep σ τ)^[n] (fun _ ↦ none) a₂ = some (f a₂) :=
      (Option.some_get (bostonRun_all_some σ τ a₂)).symm
    exact bostonRun_isPartialMatching σ τ n a₁ a₂ (f a₁) h1 (heq ▸ h2)
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)

private theorem bostonMechanism_eq_of_run_eq {n : ℕ} {σ : Profile n} {τ : Equiv.Perm (Fin n)}
    {r : ℕ} (hr : r ≤ n) {a b : Fin n}
    (h : (bostonStep σ τ)^[r] (fun _ ↦ none) a = some b) :
    bostonMechanism σ τ a = b := by
  have hn := bostonRun_preserves_some σ τ hr h
  have hget : bostonMechanism σ τ a =
      ((bostonStep σ τ)^[n] (fun _ ↦ none) a).get (bostonRun_all_some σ τ a) := rfl
  rw [hget]
  exact Option.some.inj ((Option.some_get _).trans hn)

private theorem bostonStep_comp {n : ℕ} (σ : Profile n) (τ : Equiv.Perm (Fin n))
    (matched : Fin n → Option (Fin n)) :
    bostonStep (σ ∘ τ.symm) τ (matched ∘ τ.symm) = (bostonStep σ 1 matched) ∘ τ.symm := by
  have hU_eq : bostonUnmatchedItems (matched ∘ τ.symm) = bostonUnmatchedItems matched := by
    ext b
    simp only [bostonUnmatchedItems, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.comp_apply]
    exact ⟨fun h a ↦ by simpa using h (τ a), fun h a ↦ h (τ.symm a)⟩
  funext a
  simp only [Function.comp_apply]
  cases hm : matched (τ.symm a) with
  | some b =>
    rw [bostonStep_preserves_some (σ ∘ τ.symm) τ (show (matched ∘ τ.symm) a = some b from hm),
      bostonStep_preserves_some σ 1 hm]
  | none =>
    by_cases hU : (bostonUnmatchedItems matched).Nonempty
    · have hU' : (bostonUnmatchedItems (matched ∘ τ.symm)).Nonempty := hU_eq.symm ▸ hU
      rw [bostonStep_apply_none (σ ∘ τ.symm) τ hU' hm, bostonStep_apply_none σ 1 hU hm]
      have hfav_eq : ∀ x : Fin n,
          favIn (σ ∘ τ.symm) x (bostonUnmatchedItems (matched ∘ τ.symm)) hU' =
            favIn σ (τ.symm x) (bostonUnmatchedItems matched) hU := fun x ↦ by
        simp [favIn, hU_eq]
      have hone : ∀ x : Fin n, (1 : Equiv.Perm (Fin n)).symm x = x := fun _ ↦ rfl
      simp only [hfav_eq, hone, Function.comp_apply]
      congr 1
      apply propext
      exact ⟨fun h a' ha' hfav ↦ by simpa using h (τ a') (by simpa using ha') (by simpa using hfav),
        fun h a' ha' hfav ↦ h (τ.symm a') ha' hfav⟩
    · have hU' : ¬ (bostonUnmatchedItems (matched ∘ τ.symm)).Nonempty := hU_eq ▸ hU
      unfold bostonStep
      rw [dite_eq_right_of_eq_false (eq_false hU'), dite_eq_right_of_eq_false (eq_false hU)]
      rfl

private theorem bostonMechanism_comp {n : ℕ} (σ : Profile n) (τ : Equiv.Perm (Fin n)) :
    bostonMechanism (σ ∘ τ.symm) τ = τ.symm.trans (bostonMechanism σ 1) := by
  have hiter : ∀ r : ℕ,
      (bostonStep (σ ∘ τ.symm) τ)^[r] (fun _ ↦ none) =
        ((bostonStep σ 1)^[r] (fun _ ↦ none)) ∘ τ.symm := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, bostonStep_comp]
  refine Equiv.ext (fun a ↦ ?_)
  have h1 : (bostonStep (σ ∘ τ.symm) τ)^[n] (fun _ ↦ none) a =
      some (bostonMechanism (σ ∘ τ.symm) τ a) :=
    (Option.some_get (bostonRun_all_some (σ ∘ τ.symm) τ a)).symm
  have h2 : (bostonStep σ 1)^[n] (fun _ ↦ none) (τ.symm a) =
      some (bostonMechanism σ 1 (τ.symm a)) :=
    (Option.some_get (bostonRun_all_some σ 1 (τ.symm a))).symm
  rw [hiter n] at h1
  exact Option.some.inj (h1.symm.trans h2)

/-! ### Triangular indexing for the Boston lower-bound instance (`main.tex:827-834`) -/

/-- Triangular number `t * (t - 1) / 2`. -/
private def tri (t : ℕ) : ℕ := t * (t - 1) / 2

private theorem tri_zero : tri 0 = 0 := rfl

private theorem tri_one : tri 1 = 0 := rfl

private theorem tri_succ (t : ℕ) : tri (t + 1) = tri t + t := by
  unfold tri
  cases t with
  | zero => rfl
  | succ m =>
    have heven : 2 ∣ (m + 1) * m := by
      rcases Nat.even_or_odd m with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · exact ⟨(c + c + 1) * c, by ring⟩
      · exact ⟨(c + 1) * (2 * c + 1), by ring⟩
    have h1 : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
    simp only [Nat.add_sub_cancel]
    rw [h1, Nat.add_mul_div_left _ _ (by norm_num)]

private theorem tri_mono : Monotone tri := by
  refine monotone_nat_of_le_succ (fun t ↦ ?_)
  rw [tri_succ]
  omega

/-- Number of agents/items in the `k`-level Boston lower-bound instance: `1 + k * (k - 1) / 2`. -/
def bostonSize (k : ℕ) : ℕ := 1 + tri k

/-- Group index `t ∈ {0, 1, ..., k - 1}` of `m < bostonSize k`:
`0 ↦ 0`, and `m ∈ [1 + tri t, 1 + tri (t + 1)) ↦ t`. -/
private def bostonGroupOf (k m : ℕ) : ℕ :=
  if m = 0 then 0
  else (Finset.range k).sup (fun t ↦ if 1 + tri t ≤ m then t else 0)

private theorem bostonGroupOf_zero (k : ℕ) : bostonGroupOf k 0 = 0 := rfl

private theorem bostonGroupOf_eq {k t j : ℕ} (htk : t < k) (hj : j < t) :
    bostonGroupOf k (1 + tri t + j) = t := by
  have hne : 1 + tri t + j ≠ 0 := by omega
  unfold bostonGroupOf
  simp only [hne, ↓reduceIte]
  apply le_antisymm
  · rw [Finset.sup_le_iff]
    intro s hs
    split_ifs with hle
    · by_contra hgt
      push Not at hgt
      have htri_le : tri (t + 1) ≤ tri s := tri_mono (by omega)
      rw [tri_succ] at htri_le
      omega
    · exact Nat.zero_le t
  · refine Finset.le_sup (f := fun s ↦ if 1 + tri s ≤ 1 + tri t + j then s else 0)
      (Finset.mem_range.mpr htk) |> le_trans ?_
    simp

/-- Offset `j ∈ [0, t)` inside group `t` for an index `m` in group `t ≥ 1`. -/
private def bostonOffset (k m : ℕ) : ℕ :=
  m - (1 + tri (bostonGroupOf k m))

/-- Canonical index of `(t, j)` (`1 ≤ t < k`, `j < t`) in `Fin (bostonSize k)`. -/
private def bostonIdx {k : ℕ} (t j : ℕ) (htk : t < k) (hj : j < t) : Fin (bostonSize k) :=
  ⟨1 + tri t + j, by
    have hle : tri (t + 1) ≤ tri k := tri_mono (by omega)
    rw [tri_succ] at hle
    unfold bostonSize
    omega⟩

private theorem bostonIdx_val_ne_zero {k t j : ℕ} (htk : t < k) (hj : j < t) :
    (bostonIdx (k := k) t j htk hj).val ≠ 0 := by
  simp [bostonIdx]

private theorem bostonGroupOf_bostonIdx {k t j : ℕ} (htk : t < k) (hj : j < t) :
    bostonGroupOf k (bostonIdx (k := k) t j htk hj).val = t :=
  bostonGroupOf_eq htk hj

private theorem bostonOffset_bostonIdx {k t j : ℕ} (htk : t < k) (hj : j < t) :
    bostonOffset k (bostonIdx (k := k) t j htk hj).val = j := by
  unfold bostonOffset
  rw [bostonGroupOf_bostonIdx htk hj]
  simp only [bostonIdx]
  omega

private theorem bostonIdx_decomp {k : ℕ} (i : Fin (bostonSize k)) (hi0 : i.val ≠ 0) :
    1 ≤ bostonGroupOf k i.val ∧ bostonGroupOf k i.val < k ∧
    bostonOffset k i.val < bostonGroupOf k i.val ∧
    i.val = 1 + tri (bostonGroupOf k i.val) + bostonOffset k i.val := by
  have hmem_ex : ∃ t < k, 1 ≤ t ∧ 1 + tri t ≤ i.val ∧ i.val < 1 + tri (t + 1) := by
    have hlt_k : i.val < 1 + tri k := i.isLt
    have h1 : 1 + tri 1 ≤ i.val := by simp [tri_one]; omega
    -- Find largest `t < k` with `1 + tri t ≤ i.val`.
    let S := (Finset.range k).filter (fun t ↦ 1 ≤ t ∧ 1 + tri t ≤ i.val)
    have hS : S.Nonempty := by
      have hk2 : 1 < k := by
        by_contra hle
        push Not at hle
        have : tri k = 0 := by
          cases k with
          | zero => rfl
          | succ m =>
            have : m = 0 := by omega
            subst this; rfl
        omega
      exact ⟨1, by simp [S, hk2, h1]⟩
    let t := S.max' hS
    have ht_mem : t ∈ S := Finset.max'_mem S hS
    simp only [S, Finset.mem_filter, Finset.mem_range] at ht_mem
    refine ⟨t, ht_mem.1, ht_mem.2.1, ht_mem.2.2, ?_⟩
    by_contra hge
    push Not at hge
    by_cases htk1 : t + 1 < k
    · have ht1_mem : t + 1 ∈ S := by simp [S, htk1, hge]
      have hle := Finset.le_max' S (t + 1) ht1_mem
      omega
    · have heq : t + 1 = k := by omega
      rw [heq] at hge
      omega
  rcases hmem_ex with ⟨t, htk, ht1, hge, hlt⟩
  rw [tri_succ] at hlt
  let j := i.val - (1 + tri t)
  have hj : j < t := by omega
  have hi_eq : i.val = 1 + tri t + j := by omega
  have hgrp : bostonGroupOf k i.val = t := by
    rw [hi_eq]; exact bostonGroupOf_eq htk hj
  refine ⟨by omega, by omega, ?_, ?_⟩
  · simp only [bostonOffset, hgrp]; omega
  · simp only [bostonOffset, hgrp]; omega

private def bostonAgentPos {k : ℕ} (i : Fin (bostonSize k)) : ℝ :=
  if i.val = 0 then 1 else (2 : ℝ) ^ (bostonGroupOf k i.val)

private def bostonItemPos {k : ℕ} (ε : ℝ) (j : Fin (bostonSize k)) : ℝ :=
  if j.val = 0 then -ε else (2 : ℝ) ^ (bostonGroupOf k j.val)

@[instance_reducible]
private def bostonMetric (k : ℕ) (ε : ℝ) :
    PseudoMetricSpace (Fin (bostonSize k) ⊕ Fin (bostonSize k)) :=
  linePseudoMetric (Sum.elim bostonAgentPos (bostonItemPos ε))

private noncomputable def bostonKey {k : ℕ} (i j : Fin (bostonSize k)) : ℝ ×ₗ ℕ :=
  toLex (|bostonAgentPos i - bostonItemPos (1 / 2) j|, j.val)

private noncomputable def bostonProfile (k : ℕ) : Profile (bostonSize k) :=
  fun i ↦ Tuple.sort (bostonKey i)

private theorem bostonKey_injective {k : ℕ} (i : Fin (bostonSize k)) :
    Function.Injective (bostonKey i) := by
  intro j₁ j₂ h
  exact Fin.ext (congrArg (fun x ↦ (ofLex x).2) h)

private theorem bostonRank_le_iff {k : ℕ} (i j₁ j₂ : Fin (bostonSize k)) :
    (bostonProfile k i).symm j₁ ≤ (bostonProfile k i).symm j₂ ↔
      bostonKey i j₁ ≤ bostonKey i j₂ := by
  let π := Tuple.sort (bostonKey i)
  have hstrict : StrictMono (bostonKey i ∘ π) :=
    (Tuple.monotone_sort (bostonKey i)).strictMono_of_injective
      ((bostonKey_injective i).comp π.injective)
  have hle := hstrict.le_iff_le (a := π.symm j₁) (b := π.symm j₂)
  simpa [bostonProfile, π] using hle.symm

private theorem isConsistent_bostonMetric {k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsConsistent (bostonMetric k ε) (bostonProfile k) := by
  rw [isConsistent_iff_monotone]
  intro a r₁ r₂ hr
  have hmono := Tuple.monotone_sort (bostonKey a) hr
  have hfst : |bostonAgentPos a - bostonItemPos (1 / 2) (bostonProfile k a r₁)| ≤
      |bostonAgentPos a - bostonItemPos (1 / 2) (bostonProfile k a r₂)| := by
    rcases eq_or_lt_of_le hmono with heq | hlt
    · exact le_of_eq (congrArg (fun x ↦ (ofLex x).1) heq)
    · dsimp only [Function.comp_apply, bostonKey] at hlt
      rw [Prod.Lex.toLex_lt_toLex] at hlt
      rcases hlt with h1 | ⟨h1, _⟩
      · exact h1.le
      · exact le_of_eq h1
  dsimp only [bostonMetric]
  rw [agentDist_linePseudoMetric, agentDist_linePseudoMetric]
  simp only [Sum.elim_inl, Sum.elim_inr]
  let c : ℤ := if a.val = 0 then 1 else (2 ^ bostonGroupOf k a.val : ℕ)
  have hc_pos : 0 < c := by dsimp only [c]; split_ifs <;> positivity
  have hc_eq : bostonAgentPos a = (c : ℝ) := by
    unfold bostonAgentPos; dsimp only [c]; split_ifs <;> simp
  have hitem : ∀ δ : ℝ, ∀ j : Fin (bostonSize k),
      bostonItemPos δ j =
        if decide (j.val = 0) then -δ else (((2 ^ bostonGroupOf k j.val : ℕ) : ℤ) : ℝ) := by
    intro δ j; unfold bostonItemPos; by_cases hj : j.val = 0 <;> simp [hj]
  rw [hc_eq, hitem ε _, hitem ε _]
  rw [hc_eq, hitem (1 / 2) _, hitem (1 / 2) _] at hfst
  exact dist_order_invariant_int hc_pos hε0 hε1 hfst

/-- Exact state after `r` rounds (`0 ≤ r ≤ k - 1`) of the Boston mechanism on `bostonProfile k`
with identity agent priority order `1`. -/
private def bostonStateSpec {k : ℕ} (hk : 2 ≤ k) (r : ℕ) (hr : r ≤ k - 1)
    (a : Fin (bostonSize k)) : Option (Fin (bostonSize k)) :=
  if h0 : a.val = 0 then
    if 0 < r then some (bostonIdx 1 0 (by omega) (by norm_num)) else none
  else
    let t := bostonGroupOf k a.val
    let j := bostonOffset k a.val
    if ht_le : t ≤ r then
      if hj_lt : j < t - 1 then
        some a
      else if ht_lt : t < r then
        some (bostonIdx (t + 1) t (by
          have hdec := bostonIdx_decomp a h0
          omega) (by omega))
      else
        none
    else if j < r then
      some a
    else
      none

/-- Leftover agent after `r` rounds (`0 ≤ r ≤ k - 1`): agent `0` for `r = 0`, and agent
`bostonIdx r (r - 1)` for `1 ≤ r ≤ k - 1`. -/
private def bostonLeftover {k : ℕ} (hk : 2 ≤ k) (r : ℕ) (hr : r ≤ k - 1) :
    Fin (bostonSize k) :=
  if hr0 : r = 0 then ⟨0, by unfold bostonSize; omega⟩
  else bostonIdx r (r - 1) (by omega) (by omega)

private theorem bostonLeftover_props {k : ℕ} (hk : 2 ≤ k) {r : ℕ} (hr : r ≤ k - 1)
    (hr0 : r ≠ 0) :
    (bostonLeftover hk r hr).val ≠ 0 ∧
    bostonGroupOf k (bostonLeftover hk r hr).val = r ∧
    bostonOffset k (bostonLeftover hk r hr).val = r - 1 := by
  simp only [bostonLeftover, hr0, ↓reduceDIte]
  exact ⟨bostonIdx_val_ne_zero _ _, bostonGroupOf_bostonIdx _ _, bostonOffset_bostonIdx _ _⟩

/-- Characterization of unmatched items in `bostonStateSpec hk r hr`:
an item `b` is unmatched iff `b.val = 0`, or (`r < group(b)` and `r ≤ offset(b)`). -/
private theorem mem_bostonUnmatchedItems_spec {k : ℕ} (hk : 2 ≤ k) {r : ℕ} (hr : r ≤ k - 1)
    (b : Fin (bostonSize k)) :
    b ∈ bostonUnmatchedItems (bostonStateSpec hk r hr) ↔
      b.val = 0 ∨ (r < bostonGroupOf k b.val ∧ r ≤ bostonOffset k b.val) := by
  simp only [bostonUnmatchedItems, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    by_cases hb0 : b.val = 0
    · exact Or.inl hb0
    · right
      have hdec := bostonIdx_decomp b hb0
      set tb := bostonGroupOf k b.val
      set jb := bostonOffset k b.val
      by_cases htb : tb ≤ r
      · -- Show `b` IS matched to some agent, contradicting `h`!
        exfalso
        by_cases hjb : jb < tb - 1
        · have := h b
          simp only [bostonStateSpec, hb0, ↓reduceDIte, tb, jb, htb, hjb] at this
          exact this rfl
        · have hjb_eq : jb = tb - 1 := by omega
          by_cases htb1 : tb = 1
          · have hb_eq : b = bostonIdx 1 0 (by omega) (by norm_num) := by
              ext; simp only [bostonIdx]; rw [hdec.2.2.2, hjb_eq, htb1]
            have := h ⟨0, by unfold bostonSize; omega⟩
            have hrpos : 0 < r := by omega
            simp only [bostonStateSpec, ↓reduceDIte, hrpos, ↓reduceIte, hb_eq] at this
            exact this rfl
          · let a_prev : Fin (bostonSize k) := bostonIdx (tb - 1) (tb - 2) (by omega) (by omega)
            have ha0 : a_prev.val ≠ 0 := bostonIdx_val_ne_zero _ _
            have hga : bostonGroupOf k a_prev.val = tb - 1 := bostonGroupOf_bostonIdx _ _
            have hoa : bostonOffset k a_prev.val = tb - 2 := bostonOffset_bostonIdx _ _
            have hb_eq : b = bostonIdx (tb - 1 + 1) (tb - 1) (by omega) (by omega) := by
              ext
              simp only [bostonIdx]
              rw [hdec.2.2.2]
              have h1 : tb - 1 + 1 = tb := by omega
              rw [h1, hjb_eq]
            have := h a_prev
            simp only [bostonStateSpec, ha0, ↓reduceDIte, hga, hoa] at this
            have h1 : tb - 1 ≤ r := by omega
            have h2 : ¬ (tb - 2 < tb - 1 - 1) := by omega
            have h3 : tb - 1 < r := by omega
            simp only [h1, h2, h3, ↓reduceDIte, hb_eq] at this
            exact this rfl
      · push Not at htb
        refine ⟨htb, ?_⟩
        by_contra hlt
        push Not at hlt
        have := h b
        have hnot : ¬ (tb ≤ r) := not_le.mpr htb
        simp only [bostonStateSpec, hb0, ↓reduceDIte, tb, jb, hnot, hlt, ↓reduceIte] at this
        exact this rfl
  · rintro (hb0 | ⟨htb_gt, hjb_ge⟩) a heq
    · unfold bostonStateSpec at heq
      dsimp only at heq
      split_ifs at heq with ha0 hr0 htl hjl htl2 hjr
      · have hval := congrArg Fin.val (Option.some.inj heq)
        simp [bostonIdx, hb0] at hval
      · have hval := congrArg Fin.val (Option.some.inj heq)
        exact ha0 (hval.trans hb0)
      · have hval := congrArg Fin.val (Option.some.inj heq)
        simp [bostonIdx, hb0] at hval
      · have hval := congrArg Fin.val (Option.some.inj heq)
        exact ha0 (hval.trans hb0)
    · unfold bostonStateSpec at heq
      dsimp only at heq
      split_ifs at heq with ha0 hr0 htl hjl htl2 hjr
      · have hb_eq : b = bostonIdx 1 0 (by omega) (by norm_num) := (Option.some.inj heq).symm
        have hgb : bostonGroupOf k b.val = 1 := hb_eq ▸ bostonGroupOf_bostonIdx _ _
        omega
      · have hba : a = b := Option.some.inj heq
        subst hba
        omega
      · have hb_eq : b = bostonIdx (bostonGroupOf k a.val + 1) (bostonGroupOf k a.val)
            (by have := bostonIdx_decomp a ha0; omega) (by omega) := (Option.some.inj heq).symm
        have hgb : bostonGroupOf k b.val = bostonGroupOf k a.val + 1 :=
          hb_eq ▸ bostonGroupOf_bostonIdx _ _
        omega
      · have hba : a = b := Option.some.inj heq
        subst hba
        omega

/-- Round-by-round transition lemma: `bostonStep` maps `bostonStateSpec hk r` to
`bostonStateSpec hk (r + 1)` for every `r < k - 1`. -/
private theorem bostonStep_spec_succ {k : ℕ} (hk : 2 ≤ k) {r : ℕ} (hr : r + 1 ≤ k - 1) :
    bostonStep (bostonProfile k) 1 (bostonStateSpec hk r (by omega)) =
      bostonStateSpec hk (r + 1) hr := by
  let st := bostonStateSpec hk r (by omega)
  let U := bostonUnmatchedItems st
  have hU_mem : ∀ b, b ∈ U ↔ b.val = 0 ∨ (r < bostonGroupOf k b.val ∧ r ≤ bostonOffset k b.val) :=
    mem_bostonUnmatchedItems_spec hk (by omega)
  have hU : U.Nonempty := ⟨⟨0, by unfold bostonSize; omega⟩, (hU_mem _).mpr (Or.inl rfl)⟩
  let b_next : Fin (bostonSize k) := bostonIdx (r + 1) r (by omega) (by omega)
  have hb_next_grp : bostonGroupOf k b_next.val = r + 1 := bostonGroupOf_bostonIdx _ _
  have hb_next_off : bostonOffset k b_next.val = r := bostonOffset_bostonIdx _ _
  have hb_next_mem : b_next ∈ U := (hU_mem b_next).mpr (Or.inr ⟨by omega, by omega⟩)
  -- Helper: favorite unmatched item of `bostonLeftover hk r` is `b_next`.
  let a_left := bostonLeftover hk r (by omega)
  have ha_left_pos : bostonAgentPos a_left = (2 : ℝ) ^ r := by
    dsimp only [a_left]
    unfold bostonLeftover bostonAgentPos
    by_cases hr0 : r = 0
    · simp [hr0]
    · have hne : (bostonIdx (k := k) r (r - 1) (by omega) (by omega)).val ≠ 0 :=
        bostonIdx_val_ne_zero _ _
      have hgrp : bostonGroupOf k (bostonIdx (k := k) r (r - 1) (by omega) (by omega)).val = r :=
        bostonGroupOf_bostonIdx _ _
      simp [hr0, hne, hgrp]
  have hfav_left : favIn (bostonProfile k) a_left U hU = b_next := by
    refine favIn_eq_of_min (bostonProfile k) a_left hU hb_next_mem (fun x hx ↦ ?_)
    rw [bostonRank_le_iff]
    by_cases hx_eq : x = b_next
    · rw [hx_eq]
    · apply le_of_lt
      dsimp only [bostonKey]
      rw [Prod.Lex.toLex_lt_toLex]
      left
      have hbn_ne : b_next.val ≠ 0 := bostonIdx_val_ne_zero _ _
      have hdn : |bostonAgentPos a_left - bostonItemPos (1 / 2) b_next| = (2 : ℝ) ^ r := by
        rw [ha_left_pos]
        simp only [bostonItemPos, hbn_ne, ↓reduceIte, hb_next_grp, pow_succ']
        have hsub : (2 : ℝ) ^ r - 2 * (2 : ℝ) ^ r = -(2 : ℝ) ^ r := by ring
        rw [hsub, abs_neg, abs_of_pos (by positivity)]
      rw [hdn]
      rcases (hU_mem x).mp hx with hx0 | ⟨hxg, hxo⟩
      · rw [ha_left_pos]
        simp only [bostonItemPos, hx0, ↓reduceIte, sub_neg_eq_add]
        rw [abs_of_pos (by positivity)]
        linarith
      · have hxne : x.val ≠ 0 := by
          intro h0; rw [h0, bostonGroupOf_zero] at hxg; omega
        have hxg_gt : r + 1 < bostonGroupOf k x.val := by
          by_contra hle
          push Not at hle
          have hgx_eq : bostonGroupOf k x.val = r + 1 := by omega
          have hdec := bostonIdx_decomp x hxne
          have hxo_eq : bostonOffset k x.val = r := by omega
          apply hx_eq
          ext
          dsimp only [b_next, bostonIdx]
          rw [hdec.2.2.2, hgx_eq, hxo_eq]
        rw [ha_left_pos]
        simp only [bostonItemPos, hxne, ↓reduceIte]
        have hpow : (2 : ℝ) ^ (r + 2) ≤ (2 : ℝ) ^ (bostonGroupOf k x.val) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have h4 : 4 * (2 : ℝ) ^ r = (2 : ℝ) ^ (r + 2) := by rw [pow_add]; ring
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
        rw [abs_of_neg (by linarith)]
        linarith
  -- Helper: for any unmatched agent `a` with `t = group(a) > r`, its favorite in `U` is
  -- `bostonIdx t r`.
  have hfav_group : ∀ a : Fin (bostonSize k), ∀ ha0 : a.val ≠ 0,
      ∀ hgt : r < bostonGroupOf k a.val,
      favIn (bostonProfile k) a U hU =
        bostonIdx (bostonGroupOf k a.val) r (bostonIdx_decomp a ha0).2.1 hgt := by
    intro a ha0 hgt
    have hdec := bostonIdx_decomp a ha0
    set t := bostonGroupOf k a.val
    let b_t : Fin (bostonSize k) := bostonIdx t r hdec.2.1 hgt
    have hbt_grp : bostonGroupOf k b_t.val = t := bostonGroupOf_bostonIdx _ _
    have hbt_off : bostonOffset k b_t.val = r := bostonOffset_bostonIdx _ _
    have hbt_mem : b_t ∈ U := (hU_mem b_t).mpr (Or.inr ⟨by omega, by omega⟩)
    refine favIn_eq_of_min (bostonProfile k) a hU hbt_mem (fun x hx ↦ ?_)
    rw [bostonRank_le_iff]
    dsimp only [bostonKey]
    have hbt_ne : b_t.val ≠ 0 := bostonIdx_val_ne_zero _ _
    have hdt : |bostonAgentPos a - bostonItemPos (1 / 2) b_t| = 0 := by
      simp [bostonAgentPos, bostonItemPos, ha0, hbt_ne, hbt_grp, t]
    rw [hdt]
    rcases eq_or_lt_of_le (abs_nonneg (bostonAgentPos a - bostonItemPos (1 / 2) x)) with h0 | hpos
    · rw [← h0]
      have hx_ne : x.val ≠ 0 := by
        intro hx0
        simp only [bostonAgentPos, bostonItemPos, ha0, hx0, ↓reduceIte, sub_neg_eq_add] at h0
        have hpos' : (0 : ℝ) < (2 : ℝ) ^ t + 1 / 2 := by positivity
        linarith [abs_of_pos hpos']
      have hgx : bostonGroupOf k x.val = t := by
        simp only [bostonAgentPos, bostonItemPos, ha0, hx_ne, ↓reduceIte] at h0
        have heq : (2 : ℝ) ^ t = (2 : ℝ) ^ (bostonGroupOf k x.val) := by
          have := abs_eq_zero.mp h0.symm
          linarith
        have heqn : 2 ^ t = 2 ^ bostonGroupOf k x.val := by exact_mod_cast heq
        exact (Nat.pow_right_injective (by norm_num) heqn).symm
      have hdecx := bostonIdx_decomp x hx_ne
      rcases (hU_mem x).mp hx with hx0 | ⟨_, hxo⟩
      · exact absurd hx0 hx_ne
      · have hval_le : b_t.val ≤ x.val := by
          dsimp only [b_t, bostonIdx]
          rw [hdecx.2.2.2, hgx]
          omega
        exact Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl, hval_le⟩)
    · exact Prod.Lex.toLex_le_toLex.mpr (Or.inl hpos)
  -- Unmatched agents in `st`: `a = a_left` or (`r < group(a)` and `r ≤ off(a)`).
  have hst_none : ∀ a : Fin (bostonSize k),
      st a = none ↔
        a = a_left ∨ (a.val ≠ 0 ∧ r < bostonGroupOf k a.val ∧ r ≤ bostonOffset k a.val) := by
    intro a
    by_cases ha0 : a.val = 0
    · constructor
      · intro h
        left
        have hr0 : r = 0 := by
          by_contra hrp
          have hpos : 0 < r := Nat.pos_of_ne_zero hrp
          simp [st, bostonStateSpec, ha0, hpos] at h
        ext
        simp [a_left, bostonLeftover, hr0, ha0]
      · rintro (rfl | ⟨hne, _⟩)
        · by_cases hr0 : r = 0
          · simp [st, bostonStateSpec, ha0, hr0]
          · exfalso
            simp [a_left, bostonLeftover, hr0, bostonIdx] at ha0
        · exact absurd ha0 hne
    · have hdec := bostonIdx_decomp a ha0
      set t := bostonGroupOf k a.val
      set j := bostonOffset k a.val
      constructor
      · intro h
        by_cases htr : t ≤ r
        · left
          have hjt : ¬ (j < t - 1) := by
            intro hlt; simp [st, bostonStateSpec, ha0, t, j, htr, hlt] at h
          have htlt : ¬ (t < r) := by
            intro hlt; simp [st, bostonStateSpec, ha0, t, j, htr, hjt, hlt] at h
          have hteq : t = r := by omega
          have hjeq : j = r - 1 := by omega
          have hrne : r ≠ 0 := by omega
          ext
          simp only [a_left, bostonLeftover, hrne, ↓reduceDIte, bostonIdx]
          rw [hdec.2.2.2, hteq, hjeq]
        · right
          have hge : r ≤ j := by
            by_contra hlt; push Not at hlt
            simp [st, bostonStateSpec, ha0, t, j, htr, hlt] at h
          exact ⟨ha0, by omega, hge⟩
      · rintro (rfl | ⟨_, hgt, hge⟩)
        · have hrne : r ≠ 0 := fun hr0 ↦ by simp [a_left, bostonLeftover, hr0] at ha0
          obtain ⟨_, hga, hoa⟩ := bostonLeftover_props hk (by omega : r ≤ k - 1) hrne
          simp only [st, bostonStateSpec, ha0, ↓reduceDIte, a_left, hga, hoa, le_refl, lt_irrefl]
        · have hnot1 : ¬ (t ≤ r) := by omega
          have hnot2 : ¬ (j < r) := by omega
          simp [st, bostonStateSpec, ha0, t, j, hnot1, hnot2]
  -- Now compare `bostonStep (bostonProfile k) 1 st a` with `bostonStateSpec hk (r + 1) hr a`
  -- for every agent `a`.
  have ha_left_lt : a_left.val < 1 + tri (r + 1) := by
    unfold a_left bostonLeftover
    split_ifs with hr0
    · simp [hr0, tri_one]
    · simp only [bostonIdx, tri_succ]; omega
  funext a
  by_cases hst : st a = none
  · rw [bostonStep_apply_none (bostonProfile k) 1 hU hst]
    have hone_symm : ∀ x : Fin (bostonSize k), (1 : Equiv.Perm (Fin (bostonSize k))).symm x = x :=
      fun _ ↦ rfl
    simp only [hone_symm]
    rcases (hst_none a).mp hst with rfl | ⟨ha0, hgt, hge⟩
    · -- Case 1: `a = a_left` proposes to `b_next` and wins!
      rw [hfav_left]
      have hwin : ∀ a' : Fin (bostonSize k), st a' = none →
          favIn (bostonProfile k) a' U hU = b_next → a_left ≤ a' := by
        intro a' ha' hfav'
        rcases (hst_none a').mp ha' with rfl | ⟨ha'0, hgt', hge'⟩
        · exact le_rfl
        · rw [Fin.le_def]
          have hdec' := bostonIdx_decomp a' ha'0
          have htri_le : tri (r + 1) ≤ tri (bostonGroupOf k a'.val) := tri_mono (by omega)
          omega
      split_ifs with hc
      · by_cases hr0 : r = 0
        · subst hr0
          have ha0 : a_left.val = 0 := by simp [a_left, bostonLeftover]
          simp [bostonStateSpec, ha0, b_next]
        · obtain ⟨ha0, hga, hoa⟩ := bostonLeftover_props hk (by omega : r ≤ k - 1) hr0
          simp only [bostonStateSpec, a_left, ha0, ↓reduceDIte, hga, hoa]
          have h1 : r ≤ r + 1 := by omega
          have h3 : r < r + 1 := by omega
          simp [h1, h3, b_next]
      · exact absurd hwin hc
    · -- Case 2: `a` has `t = group(a) > r` and `j = off(a) ≥ r`.
      have hdec := bostonIdx_decomp a ha0
      set t := bostonGroupOf k a.val
      set j := bostonOffset k a.val
      rw [hfav_group a ha0 hgt]
      by_cases ht1 : t = r + 1
      · -- `a = (r + 1, r)`: proposes to `b_next`, loses to `a_left < a`!
        have hj_eq : j = r := by omega
        have hbn_eq : bostonIdx t r hdec.2.1 hgt = b_next := by
          ext; simp [b_next, bostonIdx, ht1]
        rw [hbn_eq]
        have hnotwin : ¬ (∀ a' : Fin (bostonSize k), st a' = none →
            favIn (bostonProfile k) a' U hU = b_next → a ≤ a') := by
          intro h
          have hle_val : a.val ≤ a_left.val :=
            h a_left ((hst_none a_left).mpr (Or.inl rfl)) hfav_left
          have ha_ge : 1 + tri (r + 1) ≤ a.val := by rw [hdec.2.2.2, ht1]; omega
          omega
        split_ifs with hc
        · exact absurd hc hnotwin
        · simp only [bostonStateSpec, ha0, ↓reduceDIte, t, j, ht1, le_refl, lt_irrefl, hj_eq]
          simp
      · -- `t > r + 1`: `a` proposes to `(t, r)`, wins iff `j = r`!
        have ht_gt : r + 1 < t := by omega
        by_cases hjr : j = r
        · have ha_eq : bostonIdx t r hdec.2.1 hgt = a := by
            ext; dsimp only [bostonIdx]; rw [hdec.2.2.2, hjr]
          have hwin : ∀ a' : Fin (bostonSize k), st a' = none →
              favIn (bostonProfile k) a' U hU = bostonIdx t r hdec.2.1 hgt → a ≤ a' := by
            intro a' ha' hfav'
            rcases (hst_none a').mp ha' with rfl | ⟨ha'0, hgt', hge'⟩
            · rw [hfav_left] at hfav'
              have hgb := congrArg (fun x : Fin (bostonSize k) ↦ bostonGroupOf k x.val) hfav'
              rw [hb_next_grp, bostonGroupOf_bostonIdx] at hgb
              omega
            · rw [hfav_group a' ha'0 hgt'] at hfav'
              have hdec' := bostonIdx_decomp a' ha'0
              have hgb := congrArg (fun x : Fin (bostonSize k) ↦ bostonGroupOf k x.val) hfav'
              rw [bostonGroupOf_bostonIdx, bostonGroupOf_bostonIdx] at hgb
              rw [Fin.le_def]
              rw [hdec.2.2.2, hdec'.2.2.2, hgb]
              omega
          split_ifs with hc
          · rw [ha_eq]
            have hnotle : ¬ (t ≤ r + 1) := by omega
            have hjlt : j < r + 1 := by omega
            simp [bostonStateSpec, ha0, t, j, hnotle, hjlt]
          · exact absurd hwin hc
        · have hnotwin : ¬ (∀ a' : Fin (bostonSize k), st a' = none →
              favIn (bostonProfile k) a' U hU = bostonIdx t r hdec.2.1 hgt → a ≤ a') := by
            intro h
            let a_r : Fin (bostonSize k) := bostonIdx t r hdec.2.1 hgt
            have ha_r0 : a_r.val ≠ 0 := bostonIdx_val_ne_zero _ _
            have hga_r : bostonGroupOf k a_r.val = t := bostonGroupOf_bostonIdx _ _
            have hoa_r : bostonOffset k a_r.val = r := bostonOffset_bostonIdx _ _
            have ha_r_none : st a_r = none :=
              (hst_none a_r).mpr (Or.inr ⟨ha_r0, by omega, by omega⟩)
            have hfav_ar : favIn (bostonProfile k) a_r U hU = bostonIdx t r hdec.2.1 hgt := by
              rw [hfav_group a_r ha_r0 (by omega)]
              ext; simp [bostonIdx, hga_r]
            have hle : a.val ≤ a_r.val := h a_r ha_r_none hfav_ar
            simp only [a_r, bostonIdx] at hle
            omega
          split_ifs with hc
          · exact absurd hc hnotwin
          · have hnotle : ¬ (t ≤ r + 1) := by omega
            have hnotlt : ¬ (j < r + 1) := by omega
            simp [bostonStateSpec, ha0, t, j, hnotle, hnotlt]
  · -- Already matched in `st`: preserved unchanged by both `bostonStep` and `bostonStateSpec`.
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hst
    rw [bostonStep_preserves_some (bostonProfile k) 1 hb]
    symm
    by_cases ha0 : a.val = 0
    · have hr0 : 0 < r := by
        by_contra hle; push Not at hle
        have : r = 0 := by omega
        simp [st, bostonStateSpec, ha0, this] at hb
      have hr1 : 0 < r + 1 := by omega
      simp only [st, bostonStateSpec, ha0, ↓reduceDIte, hr0, ↓reduceIte] at hb
      simp only [bostonStateSpec, ha0, ↓reduceDIte, hr1, ↓reduceIte, ← hb]
    · simp only [st, bostonStateSpec, ha0, ↓reduceDIte] at hb
      simp only [bostonStateSpec, ha0, ↓reduceDIte]
      split_ifs at hb with htl hjl htl2 hjr
      · have htl' : bostonGroupOf k a.val ≤ r + 1 := by omega
        simp [htl', hjl, hb]
      · have htl' : bostonGroupOf k a.val ≤ r + 1 := by omega
        have htl2' : bostonGroupOf k a.val < r + 1 := by omega
        simp [htl', hjl, htl2', hb]
      · by_cases htl' : bostonGroupOf k a.val ≤ r + 1
        · have hteq : bostonGroupOf k a.val = r + 1 := by omega
          have hjl' : bostonOffset k a.val < bostonGroupOf k a.val - 1 := by omega
          simp [htl', hjl', hb]
        · have hjr' : bostonOffset k a.val < r + 1 := by omega
          simp [htl', hjr', hb]

private theorem bostonRun_eq_spec {k : ℕ} (hk : 2 ≤ k) (r : ℕ) (hr : r ≤ k - 1) :
    (bostonStep (bostonProfile k) 1)^[r] (fun _ ↦ none) = bostonStateSpec hk r hr := by
  induction r with
  | zero =>
    funext a
    simp only [Function.iterate_zero, id_eq, bostonStateSpec]
    split_ifs with ha0 hr0 htl hjl htl2 hjr
    · omega
    · rfl
    · have hdec := bostonIdx_decomp a ha0
      omega
    · have hdec := bostonIdx_decomp a ha0
      omega
    · rfl
    · omega
    · rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    exact bostonStep_spec_succ hk hr

/-- At the end of the Boston mechanism on `bostonProfile k` (with identity priority `1`),
the final agent `bostonLeftover hk (k - 1)` (at `2 ^ (k - 1)`) is matched to item `0` (`-ε`). -/
private theorem bostonMechanism_bostonProfile_last {k : ℕ} (hk : 2 ≤ k) :
    bostonMechanism (bostonProfile k) 1 (bostonLeftover hk (k - 1) le_rfl) =
      ⟨0, by unfold bostonSize; omega⟩ := by
  have hrun := bostonRun_eq_spec hk (k - 1) le_rfl
  have hk_le : k - 1 ≤ bostonSize k := by
    have h1 : k - 1 ≤ tri k := by
      have : k - 1 ≤ k * (k - 1) / 2 := by
        have hmul : 2 * (k - 1) ≤ k * (k - 1) := Nat.mul_le_mul_right (k - 1) hk
        exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
      exact this
    unfold bostonSize; omega
  let a_last := bostonLeftover hk (k - 1) le_rfl
  let M := bostonMechanism (bostonProfile k) 1
  -- Every item `b ≠ 0` is already matched to some agent `a ≠ a_last` by round `k - 1`.
  have hb_taken : ∀ b : Fin (bostonSize k), b.val ≠ 0 →
      ∃ a : Fin (bostonSize k), a ≠ a_last ∧ M a = b := by
    intro b hb0
    have hnotU : b ∉ bostonUnmatchedItems (bostonStateSpec hk (k - 1) le_rfl) := by
      rw [mem_bostonUnmatchedItems_spec hk le_rfl]
      push Not
      have hdec := bostonIdx_decomp b hb0
      exact ⟨hb0, fun hgt ↦ by omega⟩
    simp only [bostonUnmatchedItems, Finset.mem_filter, Finset.mem_univ, true_and] at hnotU
    push Not at hnotU
    rcases hnotU with ⟨a, ha⟩
    have ha_ne : a ≠ a_last := by
      rintro rfl
      obtain ⟨hne0, hga, hoa⟩ := bostonLeftover_props hk le_rfl (by omega : k - 1 ≠ 0)
      simp only [bostonStateSpec, a_last, hne0, ↓reduceDIte, hga, hoa, le_refl, lt_irrefl] at ha
      simp at ha
    refine ⟨a, ha_ne, bostonMechanism_eq_of_run_eq hk_le ?_⟩
    rw [hrun]
    exact ha
  by_contra hne
  have hpos : (M a_last).val ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
  obtain ⟨a, ha_ne, hMa⟩ := hb_taken (M a_last) hpos
  exact ha_ne (M.injective hMa)

/-- **Proposition D.2 (`prop:boston-mechanism-lb`, `main.tex:823-834`)**:
for every `k ≥ 2` (`n = bostonSize k = 1 + k * (k - 1) / 2`) and every fixed priority order
`τ : Equiv.Perm (Fin n)`, the Boston mechanism has worst-case max-distortion at least
`2 ^ (k - 1)` and at least `(1 / 2) * 2 ^ √n` (`Ω(2^{√n})`). -/
theorem bostonMechanism_maxDistortion_lower_bound {k : ℕ} (hk : 2 ≤ k)
    (τ : Equiv.Perm (Fin (bostonSize k))) :
    ∃ σ : Profile (bostonSize k),
      ENNReal.ofReal ((2 : ℝ) ^ (k - 1)) ≤
        worstCaseTopKDistortion 1 (bostonMechanism σ τ) σ ∧
      ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ) ^ Real.sqrt (bostonSize k : ℝ)) ≤
        worstCaseTopKDistortion 1 (bostonMechanism σ τ) σ := by
  have hn1 : 1 ≤ bostonSize k := by unfold bostonSize; omega
  let σ₀ := bostonProfile k
  let M₀ := bostonMechanism σ₀ 1
  have hbase : ENNReal.ofReal ((2 : ℝ) ^ (k - 1)) ≤ worstCaseTopKDistortion 1 M₀ σ₀ := by
    refine ofReal_le_of_forall_eps (fun ε hε0 hε1 ↦ ?_)
    refine le_trans ?_ (le_worstCaseTopKDistortion (isConsistent_bostonMetric hε0 hε1))
    have hopt : optTopKCost 1 (bostonMetric k ε) ≤ 1 + ε := by
      refine (optTopKCost_le 1 (bostonMetric k ε) 1).trans ?_
      rw [topKCost_one_le_iff hn1]
      intro a
      rw [Equiv.Perm.coe_one, id_eq]
      dsimp only [bostonMetric]
      rw [agentDist_linePseudoMetric]
      simp only [Sum.elim_inl, Sum.elim_inr]
      by_cases ha0 : a.val = 0
      · simp only [bostonAgentPos, bostonItemPos, ha0, ↓reduceIte, sub_neg_eq_add]
        rw [abs_of_pos (by linarith)]
      · simp only [bostonAgentPos, bostonItemPos, ha0, ↓reduceIte, sub_self, abs_zero]
        linarith
    have hcost : (2 : ℝ) ^ (k - 1) + ε ≤ topKCost 1 (bostonMetric k ε) M₀ := by
      let a_last := bostonLeftover hk (k - 1) le_rfl
      refine le_trans ?_ (agentDist_le_topKCost_one hn1 (bostonMetric k ε) M₀ a_last)
      rw [show M₀ a_last = ⟨0, by unfold bostonSize; omega⟩ from
        bostonMechanism_bostonProfile_last hk]
      dsimp only [bostonMetric]
      rw [agentDist_linePseudoMetric]
      simp only [Sum.elim_inl, Sum.elim_inr]
      obtain ⟨ha0, hga, _⟩ := bostonLeftover_props hk le_rfl (by omega : k - 1 ≠ 0)
      simp only [bostonAgentPos, bostonItemPos, a_last, ha0, ↓reduceIte, hga, sub_neg_eq_add]
      rw [abs_of_pos (by positivity)]
    exact ofReal_div_le_topKDistortion (k := 1) (M := M₀) (d := bostonMetric k ε)
      (by linarith) hcost hopt
  have hsqrt_le : (1 / 2 : ℝ) * (2 : ℝ) ^ Real.sqrt (bostonSize k : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
    have hnk2 : bostonSize k ≤ k * k := by
      unfold bostonSize tri
      have h1 : k * (k - 1) / 2 ≤ k * (k - 1) := Nat.div_le_self _ _
      have hmul : k * (k - 1) + k = k * k := by
        cases k with
        | zero => omega
        | succ m => simp only [Nat.add_sub_cancel]; ring
      omega
    have hsqrt_k : Real.sqrt (bostonSize k : ℝ) ≤ (k : ℝ) := by
      rw [Real.sqrt_le_left (Nat.cast_nonneg k)]
      have : (bostonSize k : ℝ) ≤ ((k * k : ℕ) : ℝ) := Nat.cast_le.mpr hnk2
      push_cast at this
      linarith
    have hpow : (2 : ℝ) ^ Real.sqrt (bostonSize k : ℝ) ≤ (2 : ℝ) ^ (k : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hsqrt_k
    have h2k : (2 : ℝ) ^ (k : ℝ) = 2 * (2 : ℝ) ^ (k - 1) := by
      rw [Real.rpow_natCast]
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    linarith
  refine ⟨σ₀ ∘ τ.symm, ?_, ?_⟩
  · rw [bostonMechanism_comp]
    exact hbase.trans (worstCaseTopKDistortion_one_relabel_ge hn1 σ₀ M₀ τ)
  · rw [bostonMechanism_comp]
    exact (ENNReal.ofReal_le_ofReal hsqrt_le).trans
      (hbase.trans (worstCaseTopKDistortion_one_relabel_ge hn1 σ₀ M₀ τ))

end Papers.arxiv_2510_05460
