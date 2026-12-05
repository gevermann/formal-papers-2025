module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruki Umezaki, Hiroki Shibata, Dominik
   Köppl, Yuto Nakashima, Shunsuke Inenaga, Hideo Bannai, "Counting Distinct (Non-)Crossing
   Substrings in Optimal Time", arXiv:2506.22728, https://arxiv.org/abs/2506.22728. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2506_22728.Defs
public import Papers.arxiv_2506_22728.PeriodicityRuns

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Computing `CC(w, k)` for All Positions from Runs (Section 3)

This module formalizes Section 3 of Umezaki et al. (`arXiv:2506.22728`):

## Main definitions

* `chargedPairs` (`P(r, k)`) and `dup` (`dup(r, k) = |P(r, k)|`) (`main.tex:467-483`).
* `runStart` (`s_r = i + p`), `runEnd` (`t_r = j - p`), `runWidth` (`b_r = j - i - 2p + 1`),
  and `numSeq` (`num_r[a]`) (`main.tex:555-562`).
* `activeRuns` (`R_k`), `stayRuns`, `outRuns`, `inRuns`, `activeCount` (`m_k`),
  `activeWidthSum` (`f_k`), `activeOffsetSum` (`d_k`), `endingWidthSum` (`e_k`)
  (`main.tex:600-636`).
* `allCrossingCounts`: the list `[CC(w, 1), ..., CC(w, n)]`.
* `computeCrossingFromRunsM`: Algorithm 1 (`alg:C`, `main.tex:658-686`) in `TimeM ℕ`.
* `IsValidRunsAlg`, `computeCrossingViaRunsM`: parameterized `T_runs(n) + O(n)` composition.

## Main results

* `dup_eq_zero_left`, `dup_eq_mul_mid`, `dup_eq_zero_right`: the 3-case formula
  (`main.tex:479-483`).
* `dupCount_eq_sum_runsCrossing`: Lemma `lemma_numseq` (`main.tex:499-539`).
* `numSeq_eq`, `numSeq_diff_eq`, `numSeq_diff_step`: Lemma `lem:num_seq_diff`
  (`main.tex:554-588`).
* `dupCount_recurrence`: the one-step sweep recurrence
  `D(w, k) = D(w, k - 1) + f_k - e_{k-1} - 2 d_k` (`main.tex:638`).
* `computeCrossingFromRunsM_ret`, `computeCrossingFromRunsM_time_le`, `theo_C_from_runs`,
  `theo_C_from_runs_param`: Theorem `theo:C_from_runs` (`main.tex:705-713`).
-/

public section

namespace Papers.arxiv_2506_22728

open Finset Cslib.Algorithms.Lean

/-! ### Charged pairs `P(r, k)` and duplicate contribution `dup(r, k)` -/

/-- The set `P(r, k) = {(g, h) | r.i ≤ g ≤ k - r.p, k ≤ h ≤ r.j - r.p}` of charged pairs for a run
`r` at position `k` (`main.tex:467-468`). -/
def chargedPairs (r : Run) (k : ℕ) : Finset (ℕ × ℕ) :=
  if r.i + r.p ≤ k ∧ k + r.p ≤ r.j then
    Finset.Icc r.i (k - r.p) ×ˢ Finset.Icc k (r.j - r.p)
  else
    ∅

theorem mem_chargedPairs {r : Run} {k : ℕ} {q : ℕ × ℕ} :
    q ∈ chargedPairs r k ↔ r.i ≤ q.1 ∧ q.1 + r.p ≤ k ∧ k ≤ q.2 ∧ q.2 + r.p ≤ r.j := by
  unfold chargedPairs
  split_ifs with h
  · simp only [mem_product, mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact ⟨h1, by omega, h3, by omega⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨h1, by omega⟩, ⟨h3, by omega⟩⟩
  · simp only [notMem_empty, false_iff]
    rintro ⟨h1, h2, h3, h4⟩
    exact h ⟨by omega, by omega⟩

/-- The duplicate contribution `dup(r, k) = |P(r, k)|` of a run `r` at position `k`
(`main.tex:475`). -/
def dup (r : Run) (k : ℕ) : ℕ :=
  (chargedPairs r k).card

theorem dup_eq_card_chargedPairs (r : Run) (k : ℕ) :
    dup r k = (chargedPairs r k).card := by
  unfold dup; rfl

/-- Case (1) of `dup` (`main.tex:480`): `dup(r, k) = 0` when `k < r.i + r.p`. -/
theorem dup_eq_zero_left {r : Run} {k : ℕ} (hk : k < r.i + r.p) : dup r k = 0 := by
  unfold dup chargedPairs
  simp only [show ¬ (r.i + r.p ≤ k ∧ k + r.p ≤ r.j) by omega, ↓reduceIte, card_empty]

/-- Case (2) of `dup` (`dupequation`, `main.tex:481`):
`dup(r, k) = (k - r.i - r.p + 1) * (r.j - r.p + 1 - k)` when `r.i + r.p ≤ k ≤ r.j - r.p`. -/
theorem dup_eq_mul_mid {r : Run} {k : ℕ} (h1 : r.i + r.p ≤ k) (h2 : k + r.p ≤ r.j) :
    dup r k = (k - r.i - r.p + 1) * (r.j - r.p + 1 - k) := by
  unfold dup chargedPairs
  simp only [h1, h2, and_self, ↓reduceIte, card_product, Nat.card_Icc]
  congr 1; omega

/-- Case (3) of `dup` (`main.tex:482`): `dup(r, k) = 0` when `r.j < k + r.p`. -/
theorem dup_eq_zero_right {r : Run} {k : ℕ} (hk : r.j < k + r.p) : dup r k = 0 := by
  unfold dup chargedPairs
  simp only [show ¬ (r.i + r.p ≤ k ∧ k + r.p ≤ r.j) by omega, ↓reduceIte, card_empty]

theorem dup_eq_zero_of_not_mid {r : Run} {k : ℕ} (h : ¬ (r.i + r.p ≤ k ∧ k + r.p ≤ r.j)) :
    dup r k = 0 := by
  unfold dup chargedPairs
  simp only [h, ↓reduceIte, card_empty]

/-! ### Lemma `lemma_numseq`: `D(w, k) = ∑_{r ∈ Runs(w, k)} dup(r, k)` -/

/-- Consecutive pairs `(a, b)` in a finite set of natural numbers `S`. -/
private def consecPairs (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ S).filter fun p => p.1 < p.2 ∧ ∀ t ∈ S, ¬ (p.1 < t ∧ t < p.2)

private theorem mem_consecPairs {S : Finset ℕ} {p : ℕ × ℕ} :
    p ∈ consecPairs S ↔ p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 < p.2 ∧ ∀ t ∈ S, ¬ (p.1 < t ∧ t < p.2) := by
  simp only [consecPairs, mem_filter, mem_product, and_assoc]

private theorem card_consecPairs (S : Finset ℕ) : (consecPairs S).card = S.card - 1 := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases hle1 : n ≤ 1
    · have hempty : consecPairs S = ∅ := by
        ext p
        simp only [mem_consecPairs, notMem_empty, iff_false]
        rintro ⟨h1, h2, hlt, _⟩
        have heq := Finset.card_le_one.mp (by omega : S.card ≤ 1) p.1 h1 p.2 h2
        omega
      rw [hempty, card_empty]
      omega
    · have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      set m := S.min' hne
      have hm_mem : m ∈ S := Finset.min'_mem S hne
      set S' := S.erase m
      have hS'_card : S'.card = n - 1 := by rw [Finset.card_erase_of_mem hm_mem, hn]
      have hne' : S'.Nonempty := Finset.card_pos.mp (by omega)
      set m' := S'.min' hne'
      have hm'_mem' : m' ∈ S' := Finset.min'_mem S' hne'
      have hm'_mem : m' ∈ S := Finset.mem_of_mem_erase hm'_mem'
      have hm'_ne : m' ≠ m := Finset.ne_of_mem_erase hm'_mem'
      have hm_lt_m' : m < m' := lt_of_le_of_ne (Finset.min'_le S m' hm'_mem) hm'_ne.symm
      have hins : consecPairs S = insert (m, m') (consecPairs S') := by
        ext ⟨a, b⟩
        simp only [mem_insert, mem_consecPairs, Prod.mk.injEq]
        constructor
        · rintro ⟨ha, hb, hab, hnone⟩
          by_cases ham : a = m
          · left
            refine ⟨ham, ?_⟩
            subst ham
            have hb' : b ∈ S' := Finset.mem_erase.mpr ⟨by omega, hb⟩
            have hm'_le_b : m' ≤ b := Finset.min'_le S' b hb'
            by_contra hne_b
            exact hnone m' hm'_mem ⟨hm_lt_m', lt_of_le_of_ne hm'_le_b (Ne.symm hne_b)⟩
          · right
            have ha' : a ∈ S' := Finset.mem_erase.mpr ⟨ham, ha⟩
            have hma : m ≤ a := Finset.min'_le S a ha
            have hb' : b ∈ S' := Finset.mem_erase.mpr ⟨by omega, hb⟩
            exact ⟨ha', hb', hab, fun t ht => hnone t (Finset.mem_of_mem_erase ht)⟩
        · rintro (⟨rfl, rfl⟩ | ⟨ha', hb', hab, hnone⟩)
          · refine ⟨hm_mem, hm'_mem, hm_lt_m', fun t ht ⟨hmt, htm'⟩ => ?_⟩
            have ht' : t ∈ S' := Finset.mem_erase.mpr ⟨by omega, ht⟩
            have := Finset.min'_le S' t ht'
            omega
          · have ha : a ∈ S := Finset.mem_of_mem_erase ha'
            have hb : b ∈ S := Finset.mem_of_mem_erase hb'
            have hma : m ≤ a := Finset.min'_le S a ha
            refine ⟨ha, hb, hab, fun t ht ⟨hat, htb⟩ => ?_⟩
            exact hnone t (Finset.mem_erase.mpr ⟨by omega, ht⟩) ⟨hat, htb⟩
      have hnotmem : (m, m') ∉ consecPairs S' := by
        rw [mem_consecPairs]
        rintro ⟨hm', _⟩
        exact (Finset.notMem_erase m S) hm'
      rw [hins, Finset.card_insert_of_notMem hnotmem, ih (n - 1) (by omega) S' hS'_card]
      omega

/-- Concrete finset of duplicate-unit triples `(a, h, d)` at position `k`, representing consecutive
crossing occurrences starting at `a` and `a + d` of `x = slice w a h`. -/
private def dupUnitTriples {α : Type*} [DecidableEq α] (w : List α) (k : ℕ) :
    Finset (ℕ × ℕ × ℕ) :=
  (Finset.Icc 1 w.length ×ˢ (Finset.Icc 1 w.length ×ˢ Finset.Icc 1 w.length)).filter fun t =>
    t.1 ≤ k ∧ k ≤ t.2.1 ∧
    t.1 + t.2.2 ∈ cocc k (slice w t.1 t.2.1) w ∧
    ∀ u ∈ cocc k (slice w t.1 t.2.1) w, ¬ (t.1 < u ∧ u < t.1 + t.2.2)

private theorem mem_dupUnitTriples {α : Type*} [DecidableEq α] {w : List α} {k : ℕ}
    {t : ℕ × ℕ × ℕ} :
    t ∈ dupUnitTriples w k ↔
      1 ≤ t.1 ∧ t.1 ≤ k ∧ k ≤ t.2.1 ∧ t.2.1 ≤ w.length ∧ 1 ≤ t.2.2 ∧ t.2.2 ≤ w.length ∧
      t.1 + t.2.2 ∈ cocc k (slice w t.1 t.2.1) w ∧
      ∀ u ∈ cocc k (slice w t.1 t.2.1) w, ¬ (t.1 < u ∧ u < t.1 + t.2.2) := by
  simp only [dupUnitTriples, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, _⟩, ⟨⟨_, h4⟩, ⟨h5, h6⟩⟩⟩, h2, h3, hmem, hnone⟩
    exact ⟨h1, h2, h3, h4, h5, h6, hmem, hnone⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, hmem, hnone⟩
    exact ⟨⟨⟨h1, by omega⟩, ⟨⟨by omega, h4⟩, ⟨h5, h6⟩⟩⟩, h2, h3, hmem, hnone⟩

private theorem dupCount_eq_card_dupUnitTriples {α : Type*} [DecidableEq α] (w : List α) (k : ℕ) :
    dupCount w k = (dupUnitTriples w k).card := by
  rw [dupCount_eq_sum]
  have hsum :
      ∑ x ∈ crossingSet w k, ((cocc k x w).card - 1) =
        ((crossingSet w k).sigma fun x => consecPairs (cocc k x w)).card := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun x _ => (card_consecPairs (cocc k x w)).symm
  rw [hsum]
  refine Finset.card_bij
    (fun s _ => (s.2.1, s.2.1 + s.1.length - 1, s.2.2 - s.2.1))
    (fun s hs => ?_) (fun s₁ hs₁ s₂ hs₂ heq => ?_) (fun t ht => ?_)
  · rcases s with ⟨x, ⟨a, b⟩⟩
    rw [mem_sigma] at hs
    dsimp only at hs ⊢
    rcases hs with ⟨_, hp⟩
    rw [mem_consecPairs] at hp
    rcases hp with ⟨ha, hb, hab, hnone⟩
    rw [mem_cocc_iff, mem_occ_iff] at ha hb
    have hsl : 1 ≤ x.length := Nat.pos_of_ne_zero (List.length_pos_iff.mpr ha.1.1).ne'
    have hslice : slice w a (a + x.length - 1) = x := ha.1.2.2.2
    rw [mem_dupUnitTriples]
    dsimp only
    rw [hslice]
    have hadd : a + (b - a) = b := by omega
    rw [hadd]
    refine ⟨ha.1.2.1, ha.2.1, ha.2.2, ha.1.2.2.1, by omega, by omega,
      mem_cocc_iff.mpr ⟨mem_occ_iff.mpr hb.1, hb.2⟩, hnone⟩
  · rcases s₁ with ⟨x₁, ⟨a₁, b₁⟩⟩
    rcases s₂ with ⟨x₂, ⟨a₂, b₂⟩⟩
    rw [mem_sigma] at hs₁ hs₂
    dsimp only at hs₁ hs₂ heq
    have ha_eq : a₁ = a₂ := congrArg Prod.fst heq
    have hh_eq : a₁ + x₁.length - 1 = a₂ + x₂.length - 1 := congrArg (fun p => p.2.1) heq
    have hd_eq : b₁ - a₁ = b₂ - a₂ := congrArg (fun p => p.2.2) heq
    have hp₁ := mem_consecPairs.mp hs₁.2
    have hp₂ := mem_consecPairs.mp hs₂.2
    have hocc₁ := mem_occ_iff.mp (mem_cocc_iff.mp hp₁.1).1
    have hocc₂ := mem_occ_iff.mp (mem_cocc_iff.mp hp₂.1).1
    have hx_eq : x₁ = x₂ := by
      rw [← hocc₁.2.2.2, ← hocc₂.2.2.2, hh_eq, ha_eq]
    have hb_eq : b₁ = b₂ := by omega
    subst ha_eq; subst hb_eq; subst hx_eq
    rfl
  · rcases t with ⟨a, h, d⟩
    rw [mem_dupUnitTriples] at ht
    dsimp only at ht
    rcases ht with ⟨ha1, hak, hkh, hhw, hd1, hdw, hbd_mem, hnone⟩
    set x := slice w a h
    have hxlen : x.length = h + 1 - a := length_slice w ha1 (by omega) hhw
    have ha_cocc : a ∈ cocc k x w := by
      rw [mem_cocc_iff, mem_occ_iff]
      refine ⟨⟨slice_ne_nil w ha1 (by omega) hhw, ha1, by omega, ?_⟩, hak, by omega⟩
      have : a + x.length - 1 = h := by omega
      rw [this]
    refine ⟨⟨x, (a, a + d)⟩, ?_, ?_⟩
    · rw [mem_sigma]
      dsimp only
      refine ⟨mem_crossingSet_iff.mpr ⟨a, ha_cocc⟩, mem_consecPairs.mpr ⟨ha_cocc, hbd_mem,
        by omega, hnone⟩⟩
    · dsimp only
      ext <;> dsimp only <;> omega

/-- **Lemma `lemma_numseq`** (`main.tex:499-539`): the duplicate crossing count `D(w, k)` equals
the sum of `dup(r, k)` over all runs `r ∈ Runs(w, k)` crossing position `k`. -/
theorem dupCount_eq_sum_runsCrossing {α : Type*} [DecidableEq α] (w : List α) (k : ℕ) :
    dupCount w k = ∑ r ∈ runsCrossing w k, dup r k := by
  rw [dupCount_eq_card_dupUnitTriples w k]
  have hsum :
      ∑ r ∈ runsCrossing w k, dup r k =
        ((runsCrossing w k).sigma fun r => chargedPairs r k).card := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun r _ => dup_eq_card_chargedPairs r k
  rw [hsum]
  symm
  refine Finset.card_bij
    (fun s _ => (s.2.1, s.2.2, s.1.p))
    (fun s hs => ?_) (fun s₁ hs₁ s₂ hs₂ heq => ?_) (fun t ht => ?_)
  · rcases s with ⟨r, ⟨g, h⟩⟩
    rw [mem_sigma, mem_runsCrossing_iff, mem_chargedPairs] at hs
    dsimp only at hs ⊢
    rcases hs with ⟨⟨hr, _, _⟩, hrg, hgp, hkh, hhp⟩
    have hp1 : 1 ≤ r.p := hr.period_pos
    have hg1 : 1 ≤ g := by have := hr.i_pos; omega
    have hhw : h ≤ w.length := by have := hr.j_le_length; omega
    have hhpw : h + r.p ≤ w.length := by have := hr.j_le_length; omega
    set x := slice w g h
    have hxlen : x.length = h + 1 - g := length_slice w hg1 (by omega) hhw
    have hshift_eq : slice w (g + r.p) (h + r.p) = x := by
      rw [slice_eq_iff w (by omega) (by omega) hhpw hg1 (by omega) hhw]
      refine ⟨by omega, fun t ht1 ht2 => ?_⟩
      symm
      have hpe := hr.period_eq_at (t := g + t) (by omega) (by omega)
      convert hpe using 2 <;> omega
    have hgp_cocc : g + r.p ∈ cocc k x w := by
      rw [mem_cocc_iff, mem_occ_iff]
      refine ⟨⟨slice_ne_nil w hg1 (by omega) hhw, by omega, by omega, ?_⟩, hgp, by omega⟩
      have : g + r.p + x.length - 1 = h + r.p := by omega
      rwa [this]
    have hnone : ∀ u ∈ cocc k x w, ¬ (g < u ∧ u < g + r.p) := by
      intro u hu ⟨hgu, hugp⟩
      have hex : ∃ t, g < t ∧ t < g + r.p ∧ t ∈ occ x w :=
        ⟨u, hgu, hugp, (mem_cocc_iff.mp hu).1⟩
      classical
      set t₀ := Nat.find hex
      have ht₀ := Nat.find_spec hex
      have hconsec : ∀ v, g < v → v < t₀ → v ∉ occ x w := by
        intro v hgv hvt hv_occ
        exact Nat.find_min hex hvt ⟨hgv, by omega, hv_occ⟩
      have hg_occ : g ∈ occ x w := by
        rw [mem_occ_iff]
        refine ⟨slice_ne_nil w hg1 (by omega) hhw, hg1, by omega, ?_⟩
        have : g + x.length - 1 = h := by omega
        rw [this]
      have hdist := equidistant_occurrences hr (by omega) hg_occ ht₀.2.2 hrg ht₀.1
        (by omega) hconsec
      omega
    rw [mem_dupUnitTriples]
    dsimp only
    exact ⟨hg1, by omega, hkh, hhw, hp1, by have := hr.j_le_length; omega, hgp_cocc, hnone⟩
  · rcases s₁ with ⟨r₁, ⟨g₁, h₁⟩⟩
    rcases s₂ with ⟨r₂, ⟨g₂, h₂⟩⟩
    rw [mem_sigma, mem_runsCrossing_iff, mem_chargedPairs] at hs₁ hs₂
    dsimp only at hs₁ hs₂ heq
    have hg_eq : g₁ = g₂ := congrArg Prod.fst heq
    have hh_eq : h₁ = h₂ := congrArg (fun p => p.2.1) heq
    have hp_eq : r₁.p = r₂.p := congrArg (fun p => p.2.2) heq
    subst hg_eq; subst hh_eq
    have hr_eq : r₁ = r₂ :=
      run_eq_of_same_period_overlap hs₁.1.1 hs₂.1.1 hp_eq hs₁.2.1 (by omega) hs₂.2.1 (by omega)
    subst hr_eq
    rfl
  · rcases t with ⟨a, h, d⟩
    rw [mem_dupUnitTriples] at ht
    dsimp only at ht
    rcases ht with ⟨ha1, hak, hkh, hhw, hd1, hdw, hbd_mem, hnone⟩
    set x := slice w a h
    have hxlen : x.length = h + 1 - a := length_slice w ha1 (by omega) hhw
    have hbd_cocc := mem_cocc_iff.mp hbd_mem
    have hbd_occ := mem_occ_iff.mp hbd_cocc.1
    have hbd_le_k : a + d ≤ k := hbd_cocc.2.1
    have hhd_le : h + d ≤ w.length := by omega
    have hper_d : HasPeriod (slice w a (h + d)) d := by
      refine ⟨hd1, by rw [length_slice w ha1 (by omega) hhd_le]; omega, fun t ht => ?_⟩
      rw [length_slice w ha1 (by omega) hhd_le] at ht
      rw [getElem_slice w ha1 (by omega) hhd_le
          (by rw [length_slice w ha1 (by omega) hhd_le]; omega),
        getElem_slice w ha1 (by omega) hhd_le
          (by rw [length_slice w ha1 (by omega) hhd_le]; omega)]
      have h1 : t < (slice w a h).length := by rw [hxlen]; omega
      have h2 : t < (slice w (a + d) (h + d)).length := by
        rw [length_slice w (by omega) (by omega) hhd_le]; omega
      have hslice_ad : slice w (a + d) (h + d) = slice w a h := by
        have hlen_ad : a + d + x.length - 1 = h + d := by omega
        simpa only [hlen_ad] using hbd_occ.2.2.2
      have hget : (slice w a h)[t]'h1 = (slice w (a + d) (h + d))[t]'h2 := by
        simp only [hslice_ad]
      rw [getElem_slice w ha1 (by omega) hhw h1,
        getElem_slice w (by omega) (by omega) hhd_le h2] at hget
      convert hget using 2
      omega
    obtain ⟨i, j, hi1, hia, hhdj, hjl, hper_ij, hmaxL, hmaxR⟩ :=
      exists_maximal_periodic_extension w ha1 (by omega) hhd_le hper_d
    have hsp : IsSmallestPeriod (slice w i j) d := by
      refine ⟨hper_ij, fun q hq => ?_⟩
      by_contra hlt
      have hq_lt_d : q < d := Nat.lt_of_not_le hlt
      have hq1 : 1 ≤ q := hq.pos
      have haq_cocc : a + q ∈ cocc k x w := by
        rw [mem_cocc_iff, mem_occ_iff]
        refine ⟨⟨slice_ne_nil w ha1 (by omega) hhw, by omega, by omega, ?_⟩, by omega, by omega⟩
        have : a + q + x.length - 1 = h + q := by omega
        rw [this]
        rw [slice_eq_iff w (by omega) (by omega) (by omega) ha1 (by omega) hhw]
        refine ⟨by omega, fun t ht1 ht2 => ?_⟩
        symm
        have hpe := hq.isPeriod (a + t - i) (by rw [length_slice w hi1 (by omega) hjl]; omega)
        rw [getElem_slice w hi1 (by omega) hjl, getElem_slice w hi1 (by omega) hjl] at hpe
        convert hpe using 2 <;> omega
      exact hnone (a + q) haq_cocc ⟨by omega, by omega⟩
    let r : Run := ⟨i, j, d⟩
    have hr : IsRun w r :=
      ⟨hi1, by dsimp only [r]; omega, hjl, by dsimp only [r]; omega, hsp, hmaxL, hmaxR⟩
    refine ⟨⟨r, (a, h)⟩, ?_, rfl⟩
    rw [mem_sigma, mem_runsCrossing_iff, mem_chargedPairs]
    exact ⟨⟨hr, by dsimp only [r]; omega, by dsimp only [r]; omega⟩,
      hia, hbd_le_k, hkh, hhdj⟩

/-! ### Lemma `lem:num_seq_diff`: quadratic profile & arithmetic-progression differences -/

/-- Run-interval start `s_r = r.i + r.p` (`main.tex:556`). -/
def runStart (r : Run) : ℕ := r.i + r.p

/-- Run-interval end `t_r = r.j - r.p` (`main.tex:556`). -/
def runEnd (r : Run) : ℕ := r.j - r.p

/-- Run-interval length `b_r = j - i - 2p + 1` (`main.tex:556`). -/
def runWidth (r : Run) : ℕ := r.j + 1 - r.i - 2 * r.p

theorem runStart_eq (r : Run) : runStart r = r.i + r.p := by unfold runStart; rfl
theorem runEnd_eq (r : Run) : runEnd r = r.j - r.p := by unfold runEnd; rfl
theorem runWidth_eq (r : Run) : runWidth r = r.j + 1 - r.i - 2 * r.p := by unfold runWidth; rfl

/-- The sequence `num_r[a] = dup(r, s_r + a - 1)` for `a = 1, ..., b_r` (`main.tex:559-562`). -/
def numSeq (r : Run) (a : ℕ) : ℕ :=
  dup r (runStart r + a - 1)

/-- **Lemma `lem:num_seq_diff` (part 1)** (`main.tex:562`):
`num_r[a] = a * (b_r + 1 - a)` for `1 ≤ a ≤ b_r`. -/
theorem numSeq_eq {r : Run} {a : ℕ} (ha1 : 1 ≤ a) (hab : a ≤ runWidth r) :
    numSeq r a = a * (runWidth r + 1 - a) := by
  unfold runWidth at hab
  unfold numSeq runStart runWidth
  rw [dup_eq_mul_mid (by omega) (by omega)]
  congr 1 <;> omega

/-- **Lemma `lem:num_seq_diff` (part 2)** (`main.tex:565`):
`num_r[a + 1] - num_r[a] = b_r - 2a` in `ℤ` for `1 ≤ a < b_r`. -/
theorem numSeq_diff_eq {r : Run} {a : ℕ} (ha1 : 1 ≤ a) (hab : a < runWidth r) :
    (numSeq r (a + 1) : ℤ) - (numSeq r a : ℤ) = (runWidth r : ℤ) - 2 * (a : ℤ) := by
  rw [numSeq_eq (by omega) (by omega), numSeq_eq ha1 (by omega),
    show runWidth r + 1 - (a + 1) = runWidth r - a by omega]
  have h1 : a ≤ runWidth r + 1 := by omega
  have h2 : a ≤ runWidth r := by omega
  push_cast [h1, h2]
  ring

/-- **Lemma `lem:num_seq_diff` (arithmetic progression step)** (`main.tex:567-572`):
for `2 ≤ b_r`, the consecutive differences of `num_r` start at `b_r - 2`, end at `2 - b_r`, and
decrease by `2` at each step. -/
theorem numSeq_diff_arithmetic_progression {r : Run} (hb : 2 ≤ runWidth r) :
    ((numSeq r 2 : ℤ) - (numSeq r 1 : ℤ) = (runWidth r : ℤ) - 2) ∧
    ((numSeq r (runWidth r) : ℤ) - (numSeq r (runWidth r - 1) : ℤ) = 2 - (runWidth r : ℤ)) ∧
    (∀ a, 1 ≤ a → a + 1 < runWidth r →
      ((numSeq r (a + 2) : ℤ) - (numSeq r (a + 1) : ℤ)) -
        ((numSeq r (a + 1) : ℤ) - (numSeq r a : ℤ)) = -2) := by
  refine ⟨?_, ?_, fun a ha1 ha2 => ?_⟩
  · simpa using numSeq_diff_eq (r := r) (a := 1) le_rfl (by omega)
  · have h := numSeq_diff_eq (r := r) (a := runWidth r - 1) (by omega) (by omega)
    rw [show runWidth r - 1 + 1 = runWidth r by omega] at h
    rw [h]
    have h1 : 1 ≤ runWidth r := by omega
    push_cast [h1]
    ring
  · rw [numSeq_diff_eq (by omega) (by omega), numSeq_diff_eq ha1 (by omega)]
    push_cast
    ring

/-! ### Active runs `R_k`, stay/out/in partition, and sweep recurrence -/

/-- Active runs `R_k = {r ∈ Runs(w) | r.i + r.p ≤ k ≤ r.j - r.p}` contributing positively to
`D(w, k)` (`main.tex:602`). -/
def activeRuns {α : Type*} [DecidableEq α] (w : List α) (k : ℕ) : Finset Run :=
  (runs w).filter fun r => r.i + r.p ≤ k ∧ k + r.p ≤ r.j

theorem mem_activeRuns_iff {α : Type*} [DecidableEq α] {w : List α} {k : ℕ} {r : Run} :
    r ∈ activeRuns w k ↔ IsRun w r ∧ r.i + r.p ≤ k ∧ k + r.p ≤ r.j := by
  simp only [activeRuns, mem_filter, mem_runs_iff]

theorem activeRuns_zero {α : Type*} [DecidableEq α] (w : List α) : activeRuns w 0 = ∅ := by
  ext r
  simp only [mem_activeRuns_iff, notMem_empty, iff_false]
  rintro ⟨hr, h1, _⟩
  have := hr.i_pos
  have := hr.period_pos
  omega

theorem dupCount_zero {α : Type*} [DecidableEq α] (w : List α) : dupCount w 0 = 0 := by
  rw [dupCount_eq_sum_runsCrossing]
  refine Finset.sum_eq_zero fun r hr => ?_
  rw [mem_runsCrossing_iff] at hr
  have := hr.1.i_pos
  omega

theorem dupCount_eq_sum_activeRuns {α : Type*} [DecidableEq α] (w : List α) (k : ℕ) :
    dupCount w k = ∑ r ∈ activeRuns w k, dup r k := by
  rw [dupCount_eq_sum_runsCrossing]
  symm
  refine Finset.sum_subset (fun r hr => ?_) (fun r _ hnot => ?_)
  · rw [mem_activeRuns_iff] at hr
    rw [mem_runsCrossing_iff]
    exact ⟨hr.1, by omega, by omega⟩
  · rw [mem_activeRuns_iff] at hnot
    exact dup_eq_zero_of_not_mid fun h => hnot ⟨(mem_runsCrossing_iff.mp ‹_›).1, h⟩

/-- Runs staying active from `k - 1` to `k`: `R_k^{stay} = R_{k-1} ∩ R_k` (`main.tex:610`). -/
def stayRuns {α : Type*} [DecidableEq α] (w : List α) (k : ℕ) : Finset Run :=
  activeRuns w (k - 1) ∩ activeRuns w k

/-- Runs leaving after `k - 1`: `R_k^{out} = R_{k-1} \ R_k` (`main.tex:611`). -/
def outRuns {α : Type*} [DecidableEq α] (w : List α) (k : ℕ) : Finset Run :=
  activeRuns w (k - 1) \ activeRuns w k

/-- Runs entering at `k`: `R_k^{in} = R_k \ R_{k-1}` (`main.tex:612`). -/
def inRuns {α : Type*} [DecidableEq α] (w : List α) (k : ℕ) : Finset Run :=
  activeRuns w k \ activeRuns w (k - 1)

/-- `m_k = |R_k|` (`main.tex:654`). -/
def activeCount {α : Type*} [DecidableEq α] (w : List α) (k : ℕ) : ℕ :=
  (activeRuns w k).card

/-- `f_k = ∑_{r ∈ R_k} b_r` (`main.tex:632`). -/
def activeWidthSum {α : Type*} [DecidableEq α] (w : List α) (k : ℕ) : ℕ :=
  ∑ r ∈ activeRuns w k, runWidth r

/-- `d_k = ∑_{r ∈ R_k} (k - s_r)` (`main.tex:633`). -/
def activeOffsetSum {α : Type*} [DecidableEq α] (w : List α) (k : ℕ) : ℕ :=
  ∑ r ∈ activeRuns w k, (k - runStart r)

/-- `e_k = ∑_{t_r = k} b_r` (`main.tex:635`). -/
def endingWidthSum {α : Type*} [DecidableEq α] (w : List α) (k : ℕ) : ℕ :=
  ∑ r ∈ (runs w).filter (fun r => runEnd r = k), runWidth r

private theorem mem_outRuns_iff {α : Type*} [DecidableEq α] {w : List α} {k : ℕ} (hk : 1 ≤ k)
    {r : Run} :
    r ∈ outRuns w k ↔ IsRun w r ∧ runEnd r = k - 1 ∧ 0 < runWidth r := by
  simp only [outRuns, mem_sdiff, mem_activeRuns_iff, runEnd_eq, runWidth_eq]
  constructor
  · rintro ⟨⟨hr, h1, h2⟩, hnot⟩
    have h2p := hr.two_mul_p_le
    have hp := hr.period_pos
    refine ⟨hr, ?_, by omega⟩
    by_contra hne
    exact hnot ⟨hr, by omega, by omega⟩
  · rintro ⟨hr, hend, hpos⟩
    have hp := hr.period_pos
    refine ⟨⟨hr, by omega, by omega⟩, ?_⟩
    rintro ⟨_, _, h2⟩
    omega

private theorem mem_inRuns_iff {α : Type*} [DecidableEq α] {w : List α} {k : ℕ} (hk : 1 ≤ k)
    {r : Run} :
    r ∈ inRuns w k ↔ IsRun w r ∧ runStart r = k ∧ 0 < runWidth r := by
  simp only [inRuns, mem_sdiff, mem_activeRuns_iff, runStart_eq, runWidth_eq]
  constructor
  · rintro ⟨⟨hr, h1, h2⟩, hnot⟩
    have hp := hr.period_pos
    refine ⟨hr, ?_, by omega⟩
    by_contra hne
    exact hnot ⟨hr, by omega, by omega⟩
  · rintro ⟨hr, hst, hpos⟩
    have hp := hr.period_pos
    refine ⟨⟨hr, by omega, by omega⟩, ?_⟩
    rintro ⟨_, h1, _⟩
    omega

private theorem sum_outRuns_runWidth {α : Type*} [DecidableEq α] (w : List α) {k : ℕ}
    (hk : 1 ≤ k) :
    ∑ r ∈ outRuns w k, runWidth r = endingWidthSum w (k - 1) := by
  unfold endingWidthSum
  refine Finset.sum_subset (fun r hr => ?_) (fun r hr hnot => ?_)
  · rw [mem_outRuns_iff hk] at hr
    rw [mem_filter, mem_runs_iff]
    exact ⟨hr.1, hr.2.1⟩
  · rw [mem_filter, mem_runs_iff] at hr
    rw [mem_outRuns_iff hk] at hnot
    by_contra hne
    exact hnot ⟨hr.1, hr.2, Nat.pos_of_ne_zero hne⟩

/-- **One-step sweep recurrence** (`main.tex:638`):
`D(w, k) = D(w, k - 1) + f_k - e_{k-1} - 2 d_k` in `ℤ` for all `k ≥ 1`. -/
theorem dupCount_recurrence {α : Type*} [DecidableEq α] (w : List α) {k : ℕ} (hk : 1 ≤ k) :
    (dupCount w k : ℤ) =
      (dupCount w (k - 1) : ℤ) + (activeWidthSum w k : ℤ) -
        (endingWidthSum w (k - 1) : ℤ) - 2 * (activeOffsetSum w k : ℤ) := by
  have hpart_k : activeRuns w k = stayRuns w k ∪ inRuns w k := by
    ext r; simp only [stayRuns, inRuns, mem_union, mem_inter, mem_sdiff]; tauto
  have hdisj_k : Disjoint (stayRuns w k) (inRuns w k) := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    exact (mem_sdiff.mp h2).2 (mem_inter.mp h1).1
  have hpart_prev : activeRuns w (k - 1) = stayRuns w k ∪ outRuns w k := by
    ext r; simp only [stayRuns, outRuns, mem_union, mem_inter, mem_sdiff]; tauto
  have hdisj_prev : Disjoint (stayRuns w k) (outRuns w k) := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    exact (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
  have hD_k : (dupCount w k : ℤ) =
      (∑ r ∈ stayRuns w k, (dup r k : ℤ)) + ∑ r ∈ inRuns w k, (dup r k : ℤ) := by
    rw [dupCount_eq_sum_activeRuns, hpart_k, Finset.sum_union hdisj_k, Nat.cast_add,
      Nat.cast_sum, Nat.cast_sum]
  have hD_prev : (dupCount w (k - 1) : ℤ) =
      (∑ r ∈ stayRuns w k, (dup r (k - 1) : ℤ)) + ∑ r ∈ outRuns w k, (dup r (k - 1) : ℤ) := by
    rw [dupCount_eq_sum_activeRuns, hpart_prev, Finset.sum_union hdisj_prev, Nat.cast_add,
      Nat.cast_sum, Nat.cast_sum]
  have hf_k : (activeWidthSum w k : ℤ) =
      (∑ r ∈ stayRuns w k, (runWidth r : ℤ)) + ∑ r ∈ inRuns w k, (runWidth r : ℤ) := by
    unfold activeWidthSum
    rw [hpart_k, Finset.sum_union hdisj_k, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
  have hd_k : (activeOffsetSum w k : ℤ) =
      ∑ r ∈ stayRuns w k, ((k - runStart r : ℕ) : ℤ) := by
    unfold activeOffsetSum
    rw [hpart_k, Finset.sum_union hdisj_k, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
    have hzero : ∑ r ∈ inRuns w k, ((k - runStart r : ℕ) : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [(mem_inRuns_iff hk).mp hr |>.2.1, Nat.sub_self, Nat.cast_zero]
    rw [hzero, add_zero]
  have he_prev : (endingWidthSum w (k - 1) : ℤ) = ∑ r ∈ outRuns w k, (runWidth r : ℤ) := by
    rw [← sum_outRuns_runWidth w hk, Nat.cast_sum]
  have hstay :
      (∑ r ∈ stayRuns w k, (dup r k : ℤ)) - (∑ r ∈ stayRuns w k, (dup r (k - 1) : ℤ)) =
        (∑ r ∈ stayRuns w k, (runWidth r : ℤ)) -
          2 * ∑ r ∈ stayRuns w k, ((k - runStart r : ℕ) : ℤ) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [stayRuns, mem_inter, mem_activeRuns_iff, mem_activeRuns_iff] at hr
    set a := k - runStart r
    have hst : runStart r = r.i + r.p := runStart_eq r
    have hwd : runWidth r = r.j + 1 - r.i - 2 * r.p := runWidth_eq r
    have ha1 : 1 ≤ a := by omega
    have hab : a < runWidth r := by omega
    have hdiff := numSeq_diff_eq (r := r) ha1 hab
    have h1 : runStart r + (a + 1) - 1 = k := by omega
    have h2 : runStart r + a - 1 = k - 1 := by omega
    simpa only [numSeq, h1, h2] using hdiff
  have hin : ∑ r ∈ inRuns w k, (dup r k : ℤ) = ∑ r ∈ inRuns w k, (runWidth r : ℤ) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    rcases (mem_inRuns_iff hk).mp hr with ⟨_, hst, hpos⟩
    have h := numSeq_eq (r := r) (a := 1) le_rfl (by omega)
    have hk_eq : runStart r + 1 - 1 = k := by omega
    have hval : 1 * (runWidth r + 1 - 1) = runWidth r := by omega
    unfold numSeq at h
    rw [hk_eq, hval] at h
    exact_mod_cast h
  have hout : ∑ r ∈ outRuns w k, (dup r (k - 1) : ℤ) = ∑ r ∈ outRuns w k, (runWidth r : ℤ) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    rcases (mem_outRuns_iff hk).mp hr with ⟨hr_run, hend, hpos⟩
    have h := numSeq_eq (r := r) (a := runWidth r) (by omega) le_rfl
    have hk_eq : runStart r + runWidth r - 1 = k - 1 := by
      rw [runStart_eq, runWidth_eq]
      rw [runEnd_eq] at hend
      rw [runWidth_eq] at hpos
      have := hr_run.two_mul_p_le
      have := hr_run.period_pos
      omega
    have hval : runWidth r * (runWidth r + 1 - runWidth r) = runWidth r := by
      rw [show runWidth r + 1 - runWidth r = 1 by omega, Nat.mul_one]
    unfold numSeq at h
    rw [hk_eq, hval] at h
    exact_mod_cast h
  linarith

/-! ### Algorithm 1 (`alg:C`) and Theorem `theo:C_from_runs` -/

/-- The array/list `[CC(w, 1), ..., CC(w, n)]` of all distinct crossing substring counts. -/
def allCrossingCounts {α : Type*} [DecidableEq α] (w : List α) : List ℕ :=
  (List.range w.length).map fun i => crossingCount w (i + 1)

@[simp]
theorem length_allCrossingCounts {α : Type*} [DecidableEq α] (w : List α) :
    (allCrossingCounts w).length = w.length := by
  simp only [allCrossingCounts, List.length_map, List.length_range]

theorem getElem_allCrossingCounts {α : Type*} [DecidableEq α] (w : List α) {i : ℕ}
    (hi : i < (allCrossingCounts w).length) :
    (allCrossingCounts w)[i]'hi = crossingCount w (i + 1) := by
  simp only [allCrossingCounts, List.getElem_map, List.getElem_range]

/-- Bucket-building loop for Algorithm 1 lines 2–5 (`main.tex:663-666`): inserts each run `r` with
`b = runWidth r` into `Beg[i + p]` and `End[j - p]`. -/
private def buildBucketsM :
    List Run → Array (List (Run × ℕ)) → Array (List (Run × ℕ)) →
      TimeM ℕ (Array (List (Run × ℕ)) × Array (List (Run × ℕ)))
  | [], begB, endB => pure (begB, endB)
  | r :: rs, begB, endB =>
    let b := runWidth r
    let s := runStart r
    let t := runEnd r
    let begB' := if h : s < begB.size then begB.set s ((r, b) :: begB[s]'h) h else begB
    let endB' := if h : t < endB.size then endB.set t ((r, b) :: endB[t]'h) h else endB
    TimeM.tick 1 >>= fun _ => buildBucketsM rs begB' endB'

/-- Process one bucket `End[k - 1]` (Algorithm 1 lines 9–14, `main.tex:671-676`). -/
private def processEndM : List (Run × ℕ) → ℤ → ℤ → ℤ → ℤ → TimeM ℕ (ℤ × ℤ × ℤ × ℤ)
  | [], m, d, f, e => pure (m, d, f, e)
  | (_, b) :: rest, m, d, f, e =>
    TimeM.tick 1 >>= fun _ =>
      processEndM rest (m - 1) (d - (b : ℤ)) (f - (b : ℤ)) (e + (b : ℤ))

/-- Process one bucket `Beg[k]` (Algorithm 1 lines 15–18, `main.tex:677-680`). -/
private def processBegM : List (Run × ℕ) → ℤ → ℤ → TimeM ℕ (ℤ × ℤ)
  | [], m, f => pure (m, f)
  | (_, b) :: rest, m, f =>
    TimeM.tick 1 >>= fun _ =>
      processBegM rest (m + 1) (f + (b : ℤ))

/-- Main sweep loop `k = 1..n` of Algorithm 1 (`main.tex:668-683`), using signed `ℤ` accumulators
so exact-square runs (`b = 0`) are handled identically to the paper's pseudocode without `ℕ`
underflow. -/
private def sweepCrossingM (n : ℕ) (begB endB : Array (List (Run × ℕ)))
    (k : ℕ) (m d f dupCur : ℤ) (acc : Array ℕ) : TimeM ℕ (Array ℕ) :=
  if k ≤ n then
    TimeM.tick 1 >>= fun _ =>
      processEndM (endB.getD (k - 1) []) m (d + m) f 0 >>= fun st1 =>
        processBegM (begB.getD k []) st1.1 st1.2.2.1 >>= fun st2 =>
          let dupNext : ℤ := dupCur + st2.2 - st1.2.2.2 - 2 * st1.2.1
          let cc : ℕ := k * (n - k + 1) - dupNext.toNat
          sweepCrossingM n begB endB (k + 1) st2.1 st1.2.1 st2.2 dupNext (acc.push cc)
  else
    pure acc
termination_by n + 1 - k

/-- **Algorithm 1** (`alg:C`, `main.tex:658-686`): given `n = |w|` and the list `runList` of all
runs of `w`, computes `[CC(w, 1), ..., CC(w, n)]` in `O(n)` additional time and space. -/
def computeCrossingFromRunsM (n : ℕ) (runList : List Run) : TimeM ℕ (Array ℕ) :=
  TimeM.tick (n + 1) >>= fun _ =>
    buildBucketsM runList (Array.replicate (n + 1) []) (Array.replicate (n + 1) []) >>=
      fun buckets =>
        sweepCrossingM n buckets.1 buckets.2 1 0 0 0 0 #[]

/-! ### Correctness and linear-time analysis of Algorithm 1 -/

private theorem buildBucketsM_spec (rs : List Run) (begB endB : Array (List (Run × ℕ))) :
    let res := (buildBucketsM rs begB endB).ret
    res.1.size = begB.size ∧
    res.2.size = endB.size ∧
    (buildBucketsM rs begB endB).time = rs.length ∧
    (∀ k, k < begB.size →
      (res.1.getD k []).Perm
        (((rs.filter fun r => runStart r = k).map fun r => (r, runWidth r)) ++ begB.getD k [])) ∧
    (∀ k, k < endB.size →
      (res.2.getD k []).Perm
        (((rs.filter fun r => runEnd r = k).map fun r => (r, runWidth r)) ++ endB.getD k [])) := by
  induction rs generalizing begB endB with
  | nil =>
    simp [buildBucketsM]
  | cons r rs ih =>
    unfold buildBucketsM
    dsimp only
    rw [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
    set begB' := if h : runStart r < begB.size then
      begB.set (runStart r) ((r, runWidth r) :: begB[runStart r]'h) h else begB
    set endB' := if h : runEnd r < endB.size then
      endB.set (runEnd r) ((r, runWidth r) :: endB[runEnd r]'h) h else endB
    have hsz1 : begB'.size = begB.size := by
      dsimp only [begB']; split_ifs <;> simp [Array.size_set]
    have hsz2 : endB'.size = endB.size := by
      dsimp only [endB']; split_ifs <;> simp [Array.size_set]
    obtain ⟨hr1, hr2, htime, hperm1, hperm2⟩ := ih begB' endB'
    refine ⟨by rw [hr1, hsz1], by rw [hr2, hsz2], by rw [htime]; simp; omega, ?_, ?_⟩
    · intro k hk
      have hp := hperm1 k (hsz1.symm ▸ hk)
      have hget : begB'.getD k [] =
          if runStart r = k then (r, runWidth r) :: begB.getD k [] else begB.getD k [] := by
        have hbase : begB.getD k [] = begB[k]'hk := by
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk, Option.getD_some]
        rw [hbase]
        dsimp only [begB']
        by_cases hlt : runStart r < begB.size
        · simp only [hlt, ↓reduceDIte]
          rw [Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem (by rw [Array.size_set]; exact hk), Option.getD_some,
            Array.getElem_set]
          split_ifs with heq
          · subst heq; rfl
          · rfl
        · have hne : runStart r ≠ k := fun h => hlt (h ▸ hk)
          simp only [hlt, hne, ↓reduceDIte, ↓reduceIte, hbase]
      rw [hget] at hp
      simp only [List.filter_cons]
      by_cases heq : runStart r = k
      · simp only [heq, decide_true, ↓reduceIte, List.map_cons, List.cons_append] at hp ⊢
        exact hp.trans List.perm_middle
      · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte] at hp ⊢
        exact hp
    · intro k hk
      have hp := hperm2 k (hsz2.symm ▸ hk)
      have hget : endB'.getD k [] =
          if runEnd r = k then (r, runWidth r) :: endB.getD k [] else endB.getD k [] := by
        have hbase : endB.getD k [] = endB[k]'hk := by
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk, Option.getD_some]
        rw [hbase]
        dsimp only [endB']
        by_cases hlt : runEnd r < endB.size
        · simp only [hlt, ↓reduceDIte]
          rw [Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem (by rw [Array.size_set]; exact hk), Option.getD_some,
            Array.getElem_set]
          split_ifs with heq
          · subst heq; rfl
          · rfl
        · have hne : runEnd r ≠ k := fun h => hlt (h ▸ hk)
          simp only [hlt, hne, ↓reduceDIte, ↓reduceIte, hbase]
      rw [hget] at hp
      simp only [List.filter_cons]
      by_cases heq : runEnd r = k
      · simp only [heq, decide_true, ↓reduceIte, List.map_cons, List.cons_append] at hp ⊢
        exact hp.trans List.perm_middle
      · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte] at hp ⊢
        exact hp

private theorem processEndM_spec (l : List (Run × ℕ)) (m d f e : ℤ) :
    let st := (processEndM l m d f e).ret
    st = (m - (l.length : ℤ),
          d - ((l.map Prod.snd).sum : ℤ),
          f - ((l.map Prod.snd).sum : ℤ),
          e + ((l.map Prod.snd).sum : ℤ)) ∧
    (processEndM l m d f e).time = l.length := by
  induction l generalizing m d f e with
  | nil => simp [processEndM]
  | cons p rest ih =>
    rcases p with ⟨r, b⟩
    unfold processEndM
    rw [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
    obtain ⟨hret, htime⟩ := ih (m - 1) (d - (b : ℤ)) (f - (b : ℤ)) (e + (b : ℤ))
    refine ⟨?_, by simp [htime]; omega⟩
    rw [hret]
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    ext <;> dsimp only <;> ring

private theorem processBegM_spec (l : List (Run × ℕ)) (m f : ℤ) :
    let st := (processBegM l m f).ret
    st = (m + (l.length : ℤ), f + ((l.map Prod.snd).sum : ℤ)) ∧
    (processBegM l m f).time = l.length := by
  induction l generalizing m f with
  | nil => simp [processBegM]
  | cons p rest ih =>
    rcases p with ⟨r, b⟩
    unfold processBegM
    rw [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
    obtain ⟨hret, htime⟩ := ih (m + 1) (f + (b : ℤ))
    refine ⟨?_, by simp [htime]; omega⟩
    rw [hret]
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    ext <;> dsimp only <;> ring

private theorem filter_zero_width_eq {α : Type*} [DecidableEq α] (w : List α) {k : ℕ}
    (hk : 1 ≤ k) :
    (runs w).filter (fun r => runEnd r = k - 1 ∧ runWidth r = 0) =
      (runs w).filter (fun r => runStart r = k ∧ runWidth r = 0) := by
  ext r
  simp only [mem_filter, mem_runs_iff, runEnd_eq, runStart_eq, runWidth_eq]
  constructor <;> rintro ⟨hr, h1, h2⟩ <;>
    exact ⟨hr, by have := hr.two_mul_p_le; have := hr.period_pos; omega, h2⟩

private theorem active_state_step {α : Type*} [DecidableEq α] (w : List α) {k : ℕ}
    (hk : 1 ≤ k) :
    let endS := (runs w).filter fun r => runEnd r = k - 1
    let begS := (runs w).filter fun r => runStart r = k
    ((activeCount w (k - 1) : ℤ) - (endS.card : ℤ) + (begS.card : ℤ) = (activeCount w k : ℤ)) ∧
    ((activeWidthSum w (k - 1) : ℤ) - ((∑ r ∈ endS, runWidth r : ℕ) : ℤ) +
      ((∑ r ∈ begS, runWidth r : ℕ) : ℤ) = (activeWidthSum w k : ℤ)) ∧
    ((activeOffsetSum w (k - 1) : ℤ) + (activeCount w (k - 1) : ℤ) -
      ((∑ r ∈ endS, runWidth r : ℕ) : ℤ) = (activeOffsetSum w k : ℤ)) ∧
    ((∑ r ∈ endS, runWidth r : ℕ) = endingWidthSum w (k - 1)) := by
  intro endS begS
  have hend_split :
      endS = outRuns w k ∪ (runs w).filter (fun r => runEnd r = k - 1 ∧ runWidth r = 0) := by
    ext r
    simp only [endS, mem_union, mem_filter, mem_runs_iff, mem_outRuns_iff hk]
    constructor
    · rintro ⟨hr, hend⟩
      by_cases h0 : runWidth r = 0
      · exact Or.inr ⟨hr, hend, h0⟩
      · exact Or.inl ⟨hr, hend, Nat.pos_of_ne_zero h0⟩
    · rintro (⟨hr, hend, _⟩ | ⟨hr, hend, _⟩) <;> exact ⟨hr, hend⟩
  have hbeg_split :
      begS = inRuns w k ∪ (runs w).filter (fun r => runStart r = k ∧ runWidth r = 0) := by
    ext r
    simp only [begS, mem_union, mem_filter, mem_runs_iff, mem_inRuns_iff hk]
    constructor
    · rintro ⟨hr, hst⟩
      by_cases h0 : runWidth r = 0
      · exact Or.inr ⟨hr, hst, h0⟩
      · exact Or.inl ⟨hr, hst, Nat.pos_of_ne_zero h0⟩
    · rintro (⟨hr, hst, _⟩ | ⟨hr, hst, _⟩) <;> exact ⟨hr, hst⟩
  have hdisj_end : Disjoint (outRuns w k)
      ((runs w).filter fun r => runEnd r = k - 1 ∧ runWidth r = 0) := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    rw [mem_outRuns_iff hk] at h1
    rw [mem_filter] at h2
    omega
  have hdisj_beg : Disjoint (inRuns w k)
      ((runs w).filter fun r => runStart r = k ∧ runWidth r = 0) := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    rw [mem_inRuns_iff hk] at h1
    rw [mem_filter] at h2
    omega
  have hpart_k : activeRuns w k = stayRuns w k ∪ inRuns w k := by
    ext r; simp only [stayRuns, inRuns, mem_union, mem_inter, mem_sdiff]; tauto
  have hdisj_k : Disjoint (stayRuns w k) (inRuns w k) := by
    rw [Finset.disjoint_left]
    intro r h1 h2; exact (mem_sdiff.mp h2).2 (mem_inter.mp h1).1
  have hpart_prev : activeRuns w (k - 1) = stayRuns w k ∪ outRuns w k := by
    ext r; simp only [stayRuns, outRuns, mem_union, mem_inter, mem_sdiff]; tauto
  have hdisj_prev : Disjoint (stayRuns w k) (outRuns w k) := by
    rw [Finset.disjoint_left]
    intro r h1 h2; exact (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
  have hzero_eq := filter_zero_width_eq w hk
  have hsum_end : ∑ r ∈ endS, runWidth r = ∑ r ∈ outRuns w k, runWidth r := by
    rw [hend_split, Finset.sum_union hdisj_end]
    have hz : ∑ r ∈ (runs w).filter (fun r => runEnd r = k - 1 ∧ runWidth r = 0), runWidth r = 0 :=
      Finset.sum_eq_zero fun r hr => (mem_filter.mp hr).2.2
    rw [hz, Nat.add_zero]
  have hsum_beg : ∑ r ∈ begS, runWidth r = ∑ r ∈ inRuns w k, runWidth r := by
    rw [hbeg_split, Finset.sum_union hdisj_beg]
    have hz : ∑ r ∈ (runs w).filter (fun r => runStart r = k ∧ runWidth r = 0), runWidth r = 0 :=
      Finset.sum_eq_zero fun r hr => (mem_filter.mp hr).2.2
    rw [hz, Nat.add_zero]
  refine ⟨?_, ?_, ?_, rfl⟩
  · unfold activeCount
    rw [hpart_prev, hpart_k, Finset.card_union_of_disjoint hdisj_prev,
      Finset.card_union_of_disjoint hdisj_k, hend_split, hbeg_split,
      Finset.card_union_of_disjoint hdisj_end, Finset.card_union_of_disjoint hdisj_beg, hzero_eq]
    push_cast
    ring
  · unfold activeWidthSum
    rw [hpart_prev, hpart_k, Finset.sum_union hdisj_prev, Finset.sum_union hdisj_k,
      hsum_end, hsum_beg]
    push_cast
    ring
  · unfold activeOffsetSum activeCount
    have hadd_one :
        (∑ r ∈ activeRuns w (k - 1), (k - 1 - runStart r)) + (activeRuns w (k - 1)).card =
          ∑ r ∈ activeRuns w (k - 1), (k - runStart r) := by
      have hcard_eq : (activeRuns w (k - 1)).card = ∑ _r ∈ activeRuns w (k - 1), 1 := by simp
      rw [hcard_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [mem_activeRuns_iff] at hr
      rw [runStart_eq]
      omega
    have hsplit_off :
        ∑ r ∈ activeRuns w (k - 1), (k - runStart r) =
          (∑ r ∈ stayRuns w k, (k - runStart r)) + ∑ r ∈ outRuns w k, runWidth r := by
      rw [hpart_prev, Finset.sum_union hdisj_prev]
      congr 1
      refine Finset.sum_congr rfl fun r hr => ?_
      rcases (mem_outRuns_iff hk).mp hr with ⟨hr_run, hend, _⟩
      rw [runStart_eq, runWidth_eq]; rw [runEnd_eq] at hend
      have := hr_run.two_mul_p_le
      omega
    have hsplit_k :
        ∑ r ∈ activeRuns w k, (k - runStart r) = ∑ r ∈ stayRuns w k, (k - runStart r) := by
      rw [hpart_k, Finset.sum_union hdisj_k]
      have hz : ∑ r ∈ inRuns w k, (k - runStart r) = 0 :=
        Finset.sum_eq_zero fun r hr => by rw [(mem_inRuns_iff hk).mp hr |>.2.1, Nat.sub_self]
      rw [hz, Nat.add_zero]
    rw [hsum_end, hsplit_k]
    have hnat : (∑ r ∈ activeRuns w (k - 1), (k - 1 - runStart r)) + (activeRuns w (k - 1)).card =
        (∑ r ∈ stayRuns w k, (k - runStart r)) + ∑ r ∈ outRuns w k, runWidth r := by
      rw [hadd_one, hsplit_off]
    omega

private theorem sweepCrossingM_spec {α : Type*} [DecidableEq α] (w : List α)
    (begB endB : Array (List (Run × ℕ)))
    (hbeg : ∀ k ≤ w.length,
      (begB.getD k []).Perm
        ((((runs w).filter fun r => runStart r = k).toList).map fun r => (r, runWidth r)))
    (hend : ∀ k ≤ w.length,
      (endB.getD k []).Perm
        ((((runs w).filter fun r => runEnd r = k).toList).map fun r => (r, runWidth r)))
    (k : ℕ) (m d f dupCur : ℤ) (acc : Array ℕ)
    (hk1 : 1 ≤ k) (hkn : k ≤ w.length + 1)
    (hm : m = (activeCount w (k - 1) : ℤ))
    (hd : d = (activeOffsetSum w (k - 1) : ℤ))
    (hf : f = (activeWidthSum w (k - 1) : ℤ))
    (hdup : dupCur = (dupCount w (k - 1) : ℤ))
    (hacc : acc.toList = (allCrossingCounts w).take (k - 1)) :
    (sweepCrossingM w.length begB endB k m d f dupCur acc).ret.toList =
      allCrossingCounts w ∧
    (sweepCrossingM w.length begB endB k m d f dupCur acc).time =
      (w.length + 1 - k) +
      ∑ j ∈ Finset.Icc k w.length, ((endB.getD (j - 1) []).length + (begB.getD j []).length) := by
  fun_induction sweepCrossingM w.length begB endB k m d f dupCur acc with
  | case2 k m d f dupCur acc hnk =>
    have hkeq : k = w.length + 1 := by omega
    subst hkeq
    rw [TimeM.ret_pure, TimeM.time_pure]
    refine ⟨?_, ?_⟩
    · rw [hacc, Nat.add_sub_cancel, ← length_allCrossingCounts w, List.take_length]
    · have hempty : Finset.Icc (w.length + 1) w.length = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty, Nat.sub_self, Nat.add_zero]
  | case1 k m d f dupCur acc hkle ih =>
    rw [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind, TimeM.time_bind,
      TimeM.ret_bind, TimeM.time_bind]
    have hEnd := processEndM_spec (endB.getD (k - 1) []) m (d + m) f 0
    have hBeg := processBegM_spec (begB.getD k [])
      (processEndM (endB.getD (k - 1) []) m (d + m) f 0).ret.1
      (processEndM (endB.getD (k - 1) []) m (d + m) f 0).ret.2.2.1
    set endS := (runs w).filter fun r => runEnd r = k - 1
    set begS := (runs w).filter fun r => runStart r = k
    have hpermE := hend (k - 1) (by omega)
    have hpermB := hbeg k hkle
    have hlenE : (endB.getD (k - 1) []).length = endS.card := by
      rw [hpermE.length_eq, List.length_map, Finset.length_toList]
    have hlenB : (begB.getD k []).length = begS.card := by
      rw [hpermB.length_eq, List.length_map, Finset.length_toList]
    have hsumE : ((endB.getD (k - 1) []).map Prod.snd).sum = ∑ r ∈ endS, runWidth r := by
      rw [(hpermE.map Prod.snd).sum_eq, List.map_map]
      have hcomp : Prod.snd ∘ (fun r : Run => (r, runWidth r)) = runWidth := rfl
      rw [hcomp, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    have hsumB : ((begB.getD k []).map Prod.snd).sum = ∑ r ∈ begS, runWidth r := by
      rw [(hpermB.map Prod.snd).sum_eq, List.map_map]
      have hcomp : Prod.snd ∘ (fun r : Run => (r, runWidth r)) = runWidth := rfl
      rw [hcomp, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    obtain ⟨hm_step, hf_step, hd_step, he_step⟩ := active_state_step w hk1
    have hst1 := hEnd.1
    have hst2 := hBeg.1
    set st1 := (processEndM (endB.getD (k - 1) []) m (d + m) f 0).ret
    set st2 := (processBegM (begB.getD k []) st1.1 st1.2.2.1).ret
    have hst1_1 : st1.1 = m - (endS.card : ℤ) := by rw [hst1, hlenE]
    have hst1_d : st1.2.1 = d + m - ((∑ r ∈ endS, runWidth r : ℕ) : ℤ) := by rw [hst1, hsumE]
    have hst1_f : st1.2.2.1 = f - ((∑ r ∈ endS, runWidth r : ℕ) : ℤ) := by rw [hst1, hsumE]
    have hst1_e : st1.2.2.2 = ((∑ r ∈ endS, runWidth r : ℕ) : ℤ) := by rw [hst1, hsumE, zero_add]
    have hst2_m : st2.1 = (activeCount w k : ℤ) := by
      rw [hst2, hst1_1, hlenB, hm]; exact hm_step
    have hst2_f : st2.2 = (activeWidthSum w k : ℤ) := by
      rw [hst2, hst1_f, hsumB, hf]; exact hf_step
    have hst1_d' : st1.2.1 = (activeOffsetSum w k : ℤ) := by
      rw [hst1_d, hd, hm]; exact hd_step
    have hdupNext : dupCur + st2.2 - st1.2.2.2 - 2 * st1.2.1 = (dupCount w k : ℤ) := by
      rw [hdup, hst2_f, hst1_e, he_step, hst1_d']
      exact (dupCount_recurrence w hk1).symm
    have hcc : k * (w.length - k + 1) - (dupCur + st2.2 - st1.2.2.2 - 2 * st1.2.1).toNat =
        crossingCount w k := by
      rw [hdupNext, Int.toNat_natCast, crossingCount_eq_sub_dupCount w hk1 hkle,
        crossingMultisetCard_eq]
    have hacc' :
        (acc.push (k * (w.length - k + 1) -
            (dupCur + st2.2 - st1.2.2.2 - 2 * st1.2.1).toNat)).toList =
          (allCrossingCounts w).take k := by
      rw [hcc, Array.toList_push, hacc, show k = (k - 1) + 1 by omega, List.take_add_one,
        List.getElem?_eq_getElem (by rw [length_allCrossingCounts]; omega), Option.toList_some,
        getElem_allCrossingCounts, show k - 1 + 1 = k by omega]
    obtain ⟨hret_ih, htime_ih⟩ := ih st1 st2 (by omega) (by omega) hst2_m hst1_d' hst2_f hdupNext
      (by simpa only [Nat.add_sub_cancel] using hacc')
    refine ⟨hret_ih, ?_⟩
    rw [hEnd.2, hBeg.2, htime_ih]
    have hIcc : Finset.Icc k w.length = insert k (Finset.Icc (k + 1) w.length) := by
      ext j; simp only [mem_insert, mem_Icc]; omega
    have hk_notmem : k ∉ Finset.Icc (k + 1) w.length := by simp
    rw [hIcc, Finset.sum_insert hk_notmem]
    omega

/-- **Theorem `theo:C_from_runs` (correctness)** (`main.tex:705-712`): given any duplicate-free list
`runList` representing `Runs(w)`, Algorithm 1 returns `[CC(w, 1), ..., CC(w, n)]`. -/
theorem computeCrossingFromRunsM_ret {α : Type*} [DecidableEq α] (w : List α)
    (runList : List Run) (hnd : runList.Nodup) (hmem : ∀ r, r ∈ runList ↔ r ∈ runs w) :
    (computeCrossingFromRunsM w.length runList).ret.toList = allCrossingCounts w := by
  unfold computeCrossingFromRunsM
  rw [TimeM.ret_bind, TimeM.ret_bind]
  have hB := buildBucketsM_spec runList (Array.replicate (w.length + 1) [])
    (Array.replicate (w.length + 1) [])
  have hperm_runs : runList.Perm (runs w).toList := by
    refine (List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList _)).mpr fun r => ?_
    rw [Finset.mem_toList, hmem]
  have hget_rep : ∀ k < w.length + 1,
      (Array.replicate (w.length + 1) ([] : List (Run × ℕ))).getD k [] = [] := by
    intro k hk
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hk),
      Option.getD_some, Array.getElem_replicate]
  have hbeg : ∀ k ≤ w.length,
      ((buildBucketsM runList (Array.replicate (w.length + 1) [])
        (Array.replicate (w.length + 1) [])).ret.1.getD k []).Perm
          ((((runs w).filter fun r => runStart r = k).toList).map fun r => (r, runWidth r)) := by
    intro k hk
    have hp := hB.2.2.2.1 k (by simp; omega)
    rw [hget_rep k (by omega), List.append_nil] at hp
    refine hp.trans (List.Perm.map _ ?_)
    have hflt : (runList.filter fun r => decide (runStart r = k)).Perm
        (((runs w).toList).filter fun r => decide (runStart r = k)) := hperm_runs.filter _
    refine hflt.trans ?_
    refine (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).filter _)
      (Finset.nodup_toList _)).mpr fun r => ?_
    simp only [List.mem_filter, Finset.mem_toList, decide_eq_true_eq, mem_filter]
  have hend : ∀ k ≤ w.length,
      ((buildBucketsM runList (Array.replicate (w.length + 1) [])
        (Array.replicate (w.length + 1) [])).ret.2.getD k []).Perm
          ((((runs w).filter fun r => runEnd r = k).toList).map fun r => (r, runWidth r)) := by
    intro k hk
    have hp := hB.2.2.2.2 k (by simp; omega)
    rw [hget_rep k (by omega), List.append_nil] at hp
    refine hp.trans (List.Perm.map _ ?_)
    have hflt : (runList.filter fun r => decide (runEnd r = k)).Perm
        (((runs w).toList).filter fun r => decide (runEnd r = k)) := hperm_runs.filter _
    refine hflt.trans ?_
    refine (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).filter _)
      (Finset.nodup_toList _)).mpr fun r => ?_
    simp only [List.mem_filter, Finset.mem_toList, decide_eq_true_eq, mem_filter]
  have hsw := sweepCrossingM_spec w _ _ hbeg hend 1 0 0 0 0 #[] le_rfl (by omega)
    (by simp [activeCount, activeRuns_zero])
    (by simp [activeOffsetSum, activeRuns_zero])
    (by simp [activeWidthSum, activeRuns_zero])
    (by simp [dupCount_zero])
    (by simp)
  exact hsw.1

/-- **Theorem `theo:C_from_runs` (linear time)** (`main.tex:705-712`): Algorithm 1 runs in at most
`5 * n + 1` steps using `|Runs(w)| ≤ n` (Theorem `theo:runs_theorem`). -/
theorem computeCrossingFromRunsM_time_le {α : Type*} [DecidableEq α] (w : List α)
    (runList : List Run) (hnd : runList.Nodup) (hmem : ∀ r, r ∈ runList ↔ r ∈ runs w) :
    (computeCrossingFromRunsM w.length runList).time ≤ 5 * w.length + 1 := by
  unfold computeCrossingFromRunsM
  rw [TimeM.time_bind, TimeM.time_tick, TimeM.time_bind]
  have hB := buildBucketsM_spec runList (Array.replicate (w.length + 1) [])
    (Array.replicate (w.length + 1) [])
  have hperm_runs : runList.Perm (runs w).toList := by
    refine (List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList _)).mpr fun r => ?_
    rw [Finset.mem_toList, hmem]
  have hlen_runs : runList.length ≤ w.length := by
    rw [hperm_runs.length_eq, Finset.length_toList]
    exact card_runs_le w
  have hget_rep : ∀ k < w.length + 1,
      (Array.replicate (w.length + 1) ([] : List (Run × ℕ))).getD k [] = [] := by
    intro k hk
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hk),
      Option.getD_some, Array.getElem_replicate]
  set begB := (buildBucketsM runList (Array.replicate (w.length + 1) [])
    (Array.replicate (w.length + 1) [])).ret.1
  set endB := (buildBucketsM runList (Array.replicate (w.length + 1) [])
    (Array.replicate (w.length + 1) [])).ret.2
  have hbeg : ∀ k ≤ w.length,
      (begB.getD k []).Perm
        ((((runs w).filter fun r => runStart r = k).toList).map fun r => (r, runWidth r)) := by
    intro k hk
    have hp := hB.2.2.2.1 k (by simp; omega)
    rw [hget_rep k (by omega), List.append_nil] at hp
    refine hp.trans (List.Perm.map _ ?_)
    have hflt : (runList.filter fun r => decide (runStart r = k)).Perm
        (((runs w).toList).filter fun r => decide (runStart r = k)) := hperm_runs.filter _
    refine hflt.trans ?_
    refine (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).filter _)
      (Finset.nodup_toList _)).mpr fun r => ?_
    simp only [List.mem_filter, Finset.mem_toList, decide_eq_true_eq, mem_filter]
  have hend : ∀ k ≤ w.length,
      (endB.getD k []).Perm
        ((((runs w).filter fun r => runEnd r = k).toList).map fun r => (r, runWidth r)) := by
    intro k hk
    have hp := hB.2.2.2.2 k (by simp; omega)
    rw [hget_rep k (by omega), List.append_nil] at hp
    refine hp.trans (List.Perm.map _ ?_)
    have hflt : (runList.filter fun r => decide (runEnd r = k)).Perm
        (((runs w).toList).filter fun r => decide (runEnd r = k)) := hperm_runs.filter _
    refine hflt.trans ?_
    refine (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).filter _)
      (Finset.nodup_toList _)).mpr fun r => ?_
    simp only [List.mem_filter, Finset.mem_toList, decide_eq_true_eq, mem_filter]
  have hsw := sweepCrossingM_spec w begB endB hbeg hend 1 0 0 0 0 #[] le_rfl (by omega)
    (by simp [activeCount, activeRuns_zero])
    (by simp [activeOffsetSum, activeRuns_zero])
    (by simp [activeWidthSum, activeRuns_zero])
    (by simp [dupCount_zero])
    (by simp)
  have hsum_beg : ∑ j ∈ Finset.Icc 1 w.length, (begB.getD j []).length ≤ (runs w).card := by
    have h1 : ∑ j ∈ Finset.Icc 1 w.length, (begB.getD j []).length =
        ∑ j ∈ Finset.Icc 1 w.length, ((runs w).filter fun r => runStart r = j).card := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [(hbeg j (mem_Icc.mp hj).2).length_eq, List.length_map, Finset.length_toList]
    rw [h1, ← Finset.card_biUnion]
    · exact Finset.card_le_card fun r hr => by
        rw [Finset.mem_biUnion] at hr
        rcases hr with ⟨_, _, hr'⟩
        exact (mem_filter.mp hr').1
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro r h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hsum_end : ∑ j ∈ Finset.Icc 1 w.length, (endB.getD (j - 1) []).length ≤ (runs w).card := by
    have h1 : ∑ j ∈ Finset.Icc 1 w.length, (endB.getD (j - 1) []).length =
        ∑ j ∈ Finset.Icc 1 w.length, ((runs w).filter fun r => runEnd r = j - 1).card := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have := mem_Icc.mp hj
      rw [(hend (j - 1) (by omega)).length_eq, List.length_map, Finset.length_toList]
    rw [h1, ← Finset.card_biUnion]
    · exact Finset.card_le_card fun r hr => by
        rw [Finset.mem_biUnion] at hr
        rcases hr with ⟨_, _, hr'⟩
        exact (mem_filter.mp hr').1
    · intro j₁ hj₁ j₂ hj₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro r h1 h2
      have := mem_Icc.mp hj₁
      have := mem_Icc.mp hj₂
      have h1' := (mem_filter.mp h1).2
      have h2' := (mem_filter.mp h2).2
      omega
  have hcard_runs : (runs w).card ≤ w.length := card_runs_le w
  rw [hB.2.2.1, hsw.2, Finset.sum_add_distrib]
  omega

/-- Specification for a run-reporting algorithm running in `T(n)` time (`main.tex:713`). -/
@[expose] def IsValidRunsAlg {α : Type*} [DecidableEq α]
    (runsAlg : List α → TimeM ℕ (List Run)) (T : ℕ → ℕ) : Prop :=
  ∀ w : List α,
    (runsAlg w).ret.Nodup ∧
    (∀ r, r ∈ (runsAlg w).ret ↔ r ∈ runs w) ∧
    (runsAlg w).time ≤ T w.length

/-- Parameterized algorithm computing all `CC(w, k)` by first reporting `Runs(w)` and then running
Algorithm 1 (`main.tex:713`). -/
def computeCrossingViaRunsM {α : Type*} (runsAlg : List α → TimeM ℕ (List Run)) (w : List α) :
    TimeM ℕ (Array ℕ) :=
  runsAlg w >>= fun runList => computeCrossingFromRunsM w.length runList

/-- **Theorem `theo:C_from_runs` (parameterized total time)** (`main.tex:713-718`):
if `Runs(w)` is reported in `T_runs(n)` time, then all values `CC(w, k)` (`1 ≤ k ≤ n`) are
computed in `T_runs(n) + O(n)` (`≤ T_runs(n) + 5 * n + 1`) time and `O(n)` space. -/
theorem theo_C_from_runs {α : Type*} [DecidableEq α]
    {runsAlg : List α → TimeM ℕ (List Run)} {T : ℕ → ℕ}
    (hruns : IsValidRunsAlg runsAlg T) (w : List α) :
    (computeCrossingViaRunsM runsAlg w).ret.toList = allCrossingCounts w ∧
    (computeCrossingViaRunsM runsAlg w).time ≤ T w.length + 5 * w.length + 1 := by
  obtain ⟨hnd, hmem, htime⟩ := hruns w
  unfold computeCrossingViaRunsM
  refine ⟨?_, ?_⟩
  · rw [TimeM.ret_bind]
    exact computeCrossingFromRunsM_ret w _ hnd hmem
  · rw [TimeM.time_bind]
    have hstep := computeCrossingFromRunsM_time_le w _ hnd hmem
    omega

end Papers.arxiv_2506_22728
