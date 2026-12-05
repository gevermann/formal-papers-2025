module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Yankovskiy, "Positional
   queuetions", arXiv:2512.11185 (v1), https://arxiv.org/abs/2512.11185. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11185.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimal Customer Sorting in Positional Queuetions

This module formalizes Section 3 (Lemma 1) of Vladimir Yankovskiy, *"Positional queuetions"*
(`arXiv:2512.11185v1`, `main.tex`, lines 87–98):

- **Adjacent-slot swap identity (`totalWaitingLoss_mul_swap_adj`)**: swapping adjacent queue slots
  $k$ and $k + 1$ changes aggregate waiting loss by
  $w_{\sigma(k)} t_{\sigma(k+1)} - w_{\sigma(k+1)} t_{\sigma(k)}$.
- **Proof step of Lemma 1 (`totalWaitingLoss_mul_swap_lt_of_timeValueRatio_lt`)**: when
  $v_{\sigma(k)} < v_{\sigma(k+1)}$ and $t > 0$, swapping adjacent slots $k$ and $k + 1$ strictly
  decreases total waiting loss.
- **Global optimality of Smith's rule (`totalWaitingLoss_le_of_antitone_timeValueRatio`,
  `exists_antitone_timeValueRatio_and_isMin`)**: when $t_i > 0$ for all $i$, sorting participants
  in non-ascending order of $v_i = w_i / t_i$ minimizes total waiting loss over all permutations
  $\tau \in S_N$.

## Main declarations

- `Papers.«arxiv-2512.11185».totalWaitingLoss_mul_swap_adj`,
  `Papers.«arxiv-2512.11185».totalWaitingLoss_mul_swap_lt_of_timeValueRatio_lt`: adjacent swap
  variation and strict improvement when $v_{\sigma(k)} < v_{\sigma(k+1)}$ (`main.tex:94-98`).
- `Papers.«arxiv-2512.11185».totalWaitingLoss_le_of_antitone_timeValueRatio`,
  `Papers.«arxiv-2512.11185».exists_antitone_timeValueRatio_and_isMin`: Lemma 1 on optimal
  non-ascending $v_i = w_i / t_i$ customer sorting (`main.tex:89-92`).

## Source correspondence

- `main.tex`, lines 89–98 (Section 3, Lemma 1 and proof):
  `totalWaitingLoss_mul_swap_adj`, `totalWaitingLoss_mul_swap_lt_of_timeValueRatio_lt`,
  `totalWaitingLoss_le_of_antitone_timeValueRatio`, `exists_antitone_timeValueRatio_and_isMin`.
  (In line 95 of the proof of Lemma 1, the summand of the total waiting loss is written in
  shorthand as $v_{\sigma(i)} t_{\sigma(j)}$ before line 97 computes the swap difference using the
  Section 2 definition $w_{\sigma(i)} t_{\sigma(j)} = t_{\sigma(i)} v_{\sigma(i)} t_{\sigma(j)}$.)
-/

public section

namespace Papers.arxiv_2512_11185

open Finset

variable {N : ℕ}

/-! ### Adjacent-Slot Transposition Analysis -/

/-- For adjacent indices $k, k' \in \mathrm{Fin}\, N$ with $k.1 + 1 = k'.1$ and any index
$m \notin \{k, k'\}$, `Equiv.swap k k'` maps $\{j \mid j < m\}$ bijectively onto itself. -/
private lemma waitingTime_mul_swap_of_ne (t : Fin N → ℝ) (σ : Equiv.Perm (Fin N))
    {k k' m : Fin N} (hadj : k.1 + 1 = k'.1) (hmk : m ≠ k) (hmk' : m ≠ k') :
    waitingTime t (σ * Equiv.swap k k') m = waitingTime t σ m := by
  simp only [waitingTime_apply]
  refine Finset.sum_equiv (Equiv.swap k k') (fun j ↦ ?_) (fun j _ ↦ by simp)
  simp only [mem_filter, mem_univ, true_and]
  by_cases hjk : j = k
  · subst hjk
    simp only [Equiv.swap_apply_left, Fin.lt_def]
    omega
  · by_cases hjk' : j = k'
    · subst hjk'
      simp only [Equiv.swap_apply_right, Fin.lt_def]
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne hjk hjk']

/-- Waiting time at slot $k$ is invariant under swapping adjacent slots $k$ and $k'$ with
$k.1 + 1 = k'.1$. -/
private lemma waitingTime_mul_swap_left (t : Fin N → ℝ) (σ : Equiv.Perm (Fin N))
    {k k' : Fin N} (hadj : k.1 + 1 = k'.1) :
    waitingTime t (σ * Equiv.swap k k') k = waitingTime t σ k := by
  simp only [waitingTime_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hlt : j < k := (mem_filter.mp hj).2
  have hjk : j ≠ k := ne_of_lt hlt
  have hjk' : j ≠ k' := by
    intro h
    subst h
    exact Nat.not_lt.mpr (by omega) hlt
  simp [Equiv.swap_apply_of_ne_of_ne hjk hjk']

/-- Waiting time at slot $k'$ splits as the waiting time at adjacent predecessor slot $k$ plus
$t_{\sigma(k)}$. -/
private lemma waitingTime_adj_right (t : Fin N → ℝ) (σ : Equiv.Perm (Fin N))
    {k k' : Fin N} (hadj : k.1 + 1 = k'.1) :
    waitingTime t σ k' = waitingTime t σ k + t (σ k) := by
  simp only [waitingTime_apply]
  have hset : ({j : Fin N | j < k'} : Finset (Fin N)) =
      insert k ({j : Fin N | j < k} : Finset (Fin N)) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, Fin.lt_def]
    omega
  have hnotmem : k ∉ ({j : Fin N | j < k} : Finset (Fin N)) := by simp
  rw [hset, sum_insert hnotmem, add_comm]

/-- **Adjacent-slot swap identity**: for adjacent queue slots $k, k' \in \mathrm{Fin}\, N$ with
$k.1 + 1 = k'.1$, swapping the participants in slots $k$ and $k'$ changes the aggregate waiting loss
by $w_{\sigma(k)} t_{\sigma(k')} - w_{\sigma(k')} t_{\sigma(k)}$. -/
theorem totalWaitingLoss_mul_swap_adj (t w : Fin N → ℝ) (σ : Equiv.Perm (Fin N))
    {k k' : Fin N} (hadj : k.1 + 1 = k'.1) :
    totalWaitingLoss t w (σ * Equiv.swap k k') - totalWaitingLoss t w σ =
      w (σ k) * t (σ k') - w (σ k') * t (σ k) := by
  have hk_ne : k ≠ k' := by
    intro h
    rw [Fin.ext_iff] at h
    omega
  rw [totalWaitingLoss_def, totalWaitingLoss_def, ← sum_sub_distrib]
  have hsub : ({k, k'} : Finset (Fin N)) ⊆ univ := subset_univ _
  rw [← sum_subset hsub]
  · rw [sum_pair hk_ne]
    have hwk : waitingLoss t w (σ * Equiv.swap k k') k =
        w (σ k') * waitingTime t σ k := by
      rw [waitingLoss_def, waitingTime_mul_swap_left t σ hadj]
      simp
    have hwk' : waitingLoss t w (σ * Equiv.swap k k') k' =
        w (σ k) * (waitingTime t σ k + t (σ k')) := by
      rw [waitingLoss_def, waitingTime_adj_right t (σ * Equiv.swap k k') hadj,
        waitingTime_mul_swap_left t σ hadj]
      simp
    have hok : waitingLoss t w σ k = w (σ k) * waitingTime t σ k := waitingLoss_def t w σ k
    have hok' : waitingLoss t w σ k' = w (σ k') * (waitingTime t σ k + t (σ k)) := by
      rw [waitingLoss_def, waitingTime_adj_right t σ hadj]
    rw [hwk, hwk', hok, hok']
    ring
  · intro m _ hm
    simp only [mem_insert, mem_singleton, not_or] at hm
    have hloss : waitingLoss t w (σ * Equiv.swap k k') m = waitingLoss t w σ m := by
      rw [waitingLoss_def, waitingLoss_def, waitingTime_mul_swap_of_ne t σ hadj hm.1 hm.2]
      simp [Equiv.swap_apply_of_ne_of_ne hm.1 hm.2]
    linarith

/-- **Proof step of Lemma 1 (`main.tex:97`)**: if adjacent slots $k, k'$ ($k.1 + 1 = k'.1$) satisfy
$v_{\sigma(k)} < v_{\sigma(k')}$ with positive service times, swapping slots $k$ and $k'$ strictly
decreases the total waiting loss. -/
theorem totalWaitingLoss_mul_swap_lt_of_timeValueRatio_lt (t w : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) {k k' : Fin N} (hadj : k.1 + 1 = k'.1)
    (htk : 0 < t (σ k)) (htk' : 0 < t (σ k'))
    (hv : timeValueRatio t w (σ k) < timeValueRatio t w (σ k')) :
    totalWaitingLoss t w (σ * Equiv.swap k k') < totalWaitingLoss t w σ := by
  have hcross := cross_lt_of_timeValueRatio_lt htk htk' hv
  have hdiff := totalWaitingLoss_mul_swap_adj t w σ hadj
  linarith

/-- Weak adjacent swap inequality: if adjacent slots $k, k'$ ($k.1 + 1 = k'.1$) satisfy
$v_{\sigma(k)} \le v_{\sigma(k')}$ with positive service times, swapping slots $k$ and $k'$ does
not increase the total waiting loss. -/
theorem totalWaitingLoss_mul_swap_le_of_timeValueRatio_le (t w : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) {k k' : Fin N} (hadj : k.1 + 1 = k'.1)
    (htk : 0 < t (σ k)) (htk' : 0 < t (σ k'))
    (hv : timeValueRatio t w (σ k) ≤ timeValueRatio t w (σ k')) :
    totalWaitingLoss t w (σ * Equiv.swap k k') ≤ totalWaitingLoss t w σ := by
  have hcross := (cross_le_iff_timeValueRatio_le htk htk').mpr hv
  have hdiff := totalWaitingLoss_mul_swap_adj t w σ hadj
  linarith

/-! ### Inversion-Count Descent and Proof of Lemma 1 -/

/-- The finite set of inversions $\{(i, j) \in \mathrm{Fin}\, N \times \mathrm{Fin}\, N \mid
i < j \wedge \rho(j) < \rho(i)\}$ of a permutation $\rho \in S_N$. -/
private def invFinset (ρ : Equiv.Perm (Fin N)) : Finset (Fin N × Fin N) :=
  univ.filter fun p ↦ p.1 < p.2 ∧ ρ p.2 < ρ p.1

/-- Inversion count of a permutation $\rho \in S_N$. -/
private def invCount (ρ : Equiv.Perm (Fin N)) : ℕ :=
  (invFinset ρ).card

/-- A permutation on `Fin N` with zero inversions is monotone. -/
private lemma monotone_of_invCount_eq_zero {ρ : Equiv.Perm (Fin N)} (h0 : invCount ρ = 0) :
    Monotone ρ := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · by_contra hnot
    have hmem : (i, j) ∈ invFinset ρ := by simp [invFinset, hlt, not_le.mp hnot]
    have hpos : 0 < invCount ρ := card_pos.mpr ⟨(i, j), hmem⟩
    omega

/-- If a function $f : \mathrm{Fin}\, N \to \alpha$ into a preorder satisfies $f(k) \le f(k')$ for
all adjacent indices $k.1 + 1 = k'.1$, then $f$ is monotone. -/
private lemma monotone_of_adj_le {α : Type*} [Preorder α] {f : Fin N → α}
    (hadj : ∀ k k' : Fin N, k.1 + 1 = k'.1 → f k ≤ f k') :
    Monotone f := by
  intro i j hij
  obtain ⟨d, hd⟩ : ∃ d : ℕ, j.1 = i.1 + d := Nat.exists_eq_add_of_le hij
  induction d generalizing j with
  | zero =>
    have hij_eq : i = j := Fin.ext (by omega)
    subst hij_eq
    exact le_rfl
  | succ d ih =>
    let j' : Fin N := ⟨i.1 + d, by omega⟩
    have hj'_le : i ≤ j' := Fin.le_def.mpr (Nat.le_add_right i.1 d)
    exact (ih hj'_le rfl).trans (hadj j' j (by dsimp [j']; omega))

/-- Every permutation $\rho \in S_N$ with positive inversion count admits an adjacent inversion
$k.1 + 1 = k'.1$ with $\rho(k') < \rho(k)$. -/
private lemma exists_adj_inversion_of_invCount_pos {ρ : Equiv.Perm (Fin N)}
    (hpos : 0 < invCount ρ) :
    ∃ k k' : Fin N, k.1 + 1 = k'.1 ∧ ρ k' < ρ k := by
  by_contra hno
  push Not at hno
  have hmono : Monotone ρ := monotone_of_adj_le hno
  obtain ⟨⟨i, j⟩, hij⟩ := card_pos.mp hpos
  simp only [invFinset, mem_filter, mem_univ, true_and] at hij
  exact not_le_of_gt hij.2 (hmono (le_of_lt hij.1))

/-- Swapping an adjacent inversion $k.1 + 1 = k'.1$ with $\rho(k') < \rho(k)$ strictly decreases
the inversion count of $\rho$. -/
private lemma invCount_mul_swap_lt {ρ : Equiv.Perm (Fin N)} {k k' : Fin N}
    (hadj : k.1 + 1 = k'.1) (hinv : ρ k' < ρ k) :
    invCount (ρ * Equiv.swap k k') < invCount ρ := by
  let φ : Fin N × Fin N → Fin N × Fin N :=
    fun p ↦ (Equiv.swap k k' p.1, Equiv.swap k k' p.2)
  have hφ_inj : Function.Injective φ := fun p₁ p₂ h ↦
    Prod.ext ((Equiv.swap k k').injective (congrArg Prod.fst h))
      ((Equiv.swap k k').injective (congrArg Prod.snd h))
  have hsub : (invFinset (ρ * Equiv.swap k k')).image φ ⊆ invFinset ρ := by
    intro p hp
    rcases mem_image.mp hp with ⟨⟨a, b⟩, hab, rfl⟩
    rw [invFinset, mem_filter] at hab ⊢
    rcases hab with ⟨_, hab1, hab2⟩
    simp only [Equiv.Perm.coe_mul, Function.comp_apply] at hab2
    refine ⟨mem_univ _, ?_, hab2⟩
    dsimp [φ]
    have hne : (a, b) ≠ (k, k') := by
      rintro ⟨rfl, rfl⟩
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at hab2
      exact lt_asymm hinv hab2
    have hab_lt : a.1 < b.1 := hab1
    by_cases hak : a = k
    · have hbk' : b ≠ k' := fun h ↦ hne (Prod.ext hak h)
      have hbk : b ≠ k := hak ▸ ne_of_gt hab1
      rw [hak, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hbk hbk', Fin.lt_def]
      have hka_val : a.1 = k.1 := congrArg Fin.val hak
      have hne_val : b.1 ≠ k'.1 := fun h ↦ hbk' (Fin.ext h)
      omega
    · by_cases hak' : a = k'
      · have hak'_val : a.1 = k'.1 := congrArg Fin.val hak'
        have hbk : b ≠ k := by
          intro h; have : b.1 = k.1 := congrArg Fin.val h; omega
        have hbk' : b ≠ k' := hak' ▸ ne_of_gt hab1
        rw [hak', Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hbk hbk', Fin.lt_def]
        omega
      · rw [Equiv.swap_apply_of_ne_of_ne hak hak']
        by_cases hbk : b = k
        · have hbk_val : b.1 = k.1 := congrArg Fin.val hbk
          rw [hbk, Equiv.swap_apply_left, Fin.lt_def]
          omega
        · by_cases hbk' : b = k'
          · have hbk'_val : b.1 = k'.1 := congrArg Fin.val hbk'
            have hne_val : a.1 ≠ k.1 := fun h ↦ hak (Fin.ext h)
            rw [hbk', Equiv.swap_apply_right, Fin.lt_def]
            omega
          · rw [Equiv.swap_apply_of_ne_of_ne hbk hbk']
            exact hab1
  have hkk'_in : (k, k') ∈ invFinset ρ := by
    rw [invFinset, mem_filter]
    exact ⟨mem_univ _, Fin.lt_def.mpr (by dsimp; omega), hinv⟩
  have hkk'_out : (k, k') ∉ (invFinset (ρ * Equiv.swap k k')).image φ := by
    intro hmem
    rcases mem_image.mp hmem with ⟨⟨a, b⟩, hab, heq⟩
    have ha : a = k' := by
      have := congrArg (fun p : Fin N × Fin N ↦ Equiv.swap k k' p.1) heq
      simpa [φ] using this
    have hb : b = k := by
      have := congrArg (fun p : Fin N × Fin N ↦ Equiv.swap k k' p.2) heq
      simpa [φ] using this
    rw [ha, hb, invFinset, mem_filter] at hab
    have hlt_ab : k'.1 < k.1 := hab.2.1
    omega
  have hlt : ((invFinset (ρ * Equiv.swap k k')).image φ).card < (invFinset ρ).card :=
    card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hkk'_out (heq ▸ hkk'_in)⟩)
  rwa [card_image_of_injective _ hφ_inj] at hlt

/-- Auxiliary induction on the inversion count $m = \mathrm{invCount}(\rho)$ showing
$\mathrm{totalWaitingLoss}(t, w, \sigma) \le \mathrm{totalWaitingLoss}(t, w, \sigma \circ \rho)$
whenever $v \circ \sigma$ is antitone and $t > 0$. -/
private lemma totalWaitingLoss_le_mul_of_antitone_aux {t w : Fin N → ℝ} (ht : ∀ i, 0 < t i)
    {σ : Equiv.Perm (Fin N)} (hσ : Antitone (timeValueRatio t w ∘ σ)) :
    ∀ (m : ℕ) (ρ : Equiv.Perm (Fin N)), invCount ρ = m →
      totalWaitingLoss t w σ ≤ totalWaitingLoss t w (σ * ρ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro ρ hρ
    by_cases h0 : m = 0
    · subst h0
      have h1 : ρ = 1 := (Equiv.Perm.monotone_iff ρ).mp (monotone_of_invCount_eq_zero hρ)
      rw [h1, mul_one]
    · have hpos : 0 < invCount ρ := by omega
      obtain ⟨k, k', hadj, hinv⟩ := exists_adj_inversion_of_invCount_pos hpos
      have hlt : invCount (ρ * Equiv.swap k k') < m := by
        rw [← hρ]
        exact invCount_mul_swap_lt hadj hinv
      have hih := ih (invCount (ρ * Equiv.swap k k')) hlt (ρ * Equiv.swap k k') rfl
      have hv : timeValueRatio t w ((σ * ρ) k) ≤ timeValueRatio t w ((σ * ρ) k') :=
        hσ (le_of_lt hinv)
      have hswap := totalWaitingLoss_mul_swap_le_of_timeValueRatio_le t w (σ * ρ) hadj
        (ht ((σ * ρ) k)) (ht ((σ * ρ) k')) hv
      rw [mul_assoc] at hswap
      exact hih.trans hswap

/-- **Lemma 1 (`main.tex:89-92`, Smith's rule for queue waiting loss)**: if all service times are
strictly positive ($t_i > 0$) and $\sigma \in S_N$ sorts the participants in non-ascending order of
$v_i = w_i / t_i$ (`Antitone (timeValueRatio t w ∘ σ)`), then $\sigma$ achieves the minimum total
waiting loss over all queue permutations $\tau \in S_N$. -/
theorem totalWaitingLoss_le_of_antitone_timeValueRatio {t w : Fin N → ℝ} (ht : ∀ i, 0 < t i)
    {σ : Equiv.Perm (Fin N)} (hσ : Antitone (timeValueRatio t w ∘ σ))
    (τ : Equiv.Perm (Fin N)) :
    totalWaitingLoss t w σ ≤ totalWaitingLoss t w τ := by
  have h := totalWaitingLoss_le_mul_of_antitone_aux ht hσ (invCount (σ⁻¹ * τ)) (σ⁻¹ * τ) rfl
  simpa [mul_inv_cancel_left] using h

/-- For any service-time vector $t$ and value vector $w$ on `Fin N`, `Tuple.sortDesc` sorts
$v_i = w_i / t_i$ in non-ascending order. -/
theorem exists_antitone_timeValueRatio (t w : Fin N → ℝ) :
    ∃ σ : Equiv.Perm (Fin N), Antitone (timeValueRatio t w ∘ σ) :=
  ⟨Tuple.sortDesc (timeValueRatio t w), Tuple.antitone_sortDesc (timeValueRatio t w)⟩

/-- **Existence and optimality of non-ascending $v_i = w_i / t_i$ sorting (Lemma 1)**: when
$t_i > 0$ for all $i$, there exists a queue permutation $\sigma \in S_N$ that sorts participants in
non-ascending order of $v_i = w_i / t_i$ and minimizes `totalWaitingLoss t w` across all
$\tau \in S_N$. -/
theorem exists_antitone_timeValueRatio_and_isMin {t w : Fin N → ℝ} (ht : ∀ i, 0 < t i) :
    ∃ σ : Equiv.Perm (Fin N),
      Antitone (timeValueRatio t w ∘ σ) ∧
        ∀ τ : Equiv.Perm (Fin N), totalWaitingLoss t w σ ≤ totalWaitingLoss t w τ := by
  obtain ⟨σ, hσ⟩ := exists_antitone_timeValueRatio t w
  exact ⟨σ, hσ, totalWaitingLoss_le_of_antitone_timeValueRatio ht hσ⟩

/-- Intended-domain non-vacuity and strict separation witness for Lemma 1 on $N = 2$ participants
with $t = (1, 1)$ and $w = (2, 1)$ ($v = (2, 1)$): the sorted queue $\sigma = 1$ achieves total
waiting loss $1$, whereas the reversed queue $\tau = \mathrm{swap}(0, 1)$ incurs total waiting loss
$2 > 1$. -/
theorem exists_two_participant_strict_sorting_gain :
    ∃ (t w : Fin 2 → ℝ) (σ τ : Equiv.Perm (Fin 2)),
      (∀ i, 0 < t i) ∧ (∀ i, 0 < w i) ∧
        Antitone (timeValueRatio t w ∘ σ) ∧
        totalWaitingLoss t w σ = 1 ∧
        totalWaitingLoss t w τ = 2 ∧
        totalWaitingLoss t w σ < totalWaitingLoss t w τ := by
  let t : Fin 2 → ℝ := ![1, 1]
  let w : Fin 2 → ℝ := ![2, 1]
  have h0 : waitingTime t 1 0 = 0 := by
    rw [waitingTime_apply]
    refine sum_eq_zero fun j hj ↦ ?_
    exact (Nat.not_lt_zero j.1 (mem_filter.mp hj).2).elim
  have h1 : waitingTime t 1 1 = 1 := by
    have hadj := waitingTime_adj_right t 1 (k := 0) (k' := 1) rfl
    rw [h0] at hadj
    simpa [t] using hadj
  have hloss1 : totalWaitingLoss t w 1 = 1 := by
    rw [totalWaitingLoss_def, Fin.sum_univ_two, waitingLoss_def, waitingLoss_def, h0, h1]
    norm_num [w]
  have hloss2 : totalWaitingLoss t w (Equiv.swap 0 1) = 2 := by
    have hswap := totalWaitingLoss_mul_swap_adj t w 1 (k := 0) (k' := 1) rfl
    rw [one_mul, hloss1] at hswap
    dsimp [t, w] at hswap
    linarith
  refine ⟨t, w, 1, Equiv.swap 0 1, ?_, ?_, ?_, hloss1, hloss2, by linarith⟩
  · intro i; fin_cases i <;> norm_num [t]
  · intro i; fin_cases i <;> norm_num [w]
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [t, w, timeValueRatio_apply]

end Papers.arxiv_2512_11185
