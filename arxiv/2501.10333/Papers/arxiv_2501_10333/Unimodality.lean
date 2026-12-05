module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, "Resolution of Erd\H{o}s'
   problems about unimodularity", arXiv:2501.10333, https://arxiv.org/abs/2501.10333. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Monotone.UnimodalSequence
public import Mathlib.Data.Set.Card

import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

/-!
# Modes, Unimodality, and Plateau Local Maxima of Infinite Sequences

This module formalizes sequence modes, unimodality, and plateau-aware local maxima for infinite
sequences `ℕ → α`, used throughout Stijn Cambie's *Resolution of Erdős' problems about
unimodularity* (`arXiv:2501.10333`):

- `IsSeqMode` and `IsSeqUnimodal`: mode and unimodality predicates for infinite sequences,
  adjacent-step characterizations (`isSeqMode_iff_adjacent`, `IsSeqMode.of_adjacent`),
  antitone unimodality (`IsSeqUnimodal.of_antitone`), finite-prefix transfer to `IsUnimodalFin`
  (`IsSeqUnimodal.isUnimodalFin_prefix`), and tail-gluing (`isSeqUnimodal_of_mode_le_and_antitone`).
- `IsSeqPlateauPeak`: maximal flat plateau local maxima, uniqueness of plateau local maxima on
  unimodal sequences (`IsSeqUnimodal.subsingleton_peaks`, `IsSeqUnimodal.ncard_peaks_le_one`),
  strict valley obstruction (`not_isSeqUnimodal_of_valley`), bracket peak extraction
  (`exists_isSeqPlateauPeak_Icc`), and finiteness of plateau peaks on eventually antitone sequences
  (`finite_peaks_of_antitoneOn_Ici`).

## Main declarations

- `Papers.arxiv_2501_10333.IsSeqMode`, `Papers.arxiv_2501_10333.IsSeqUnimodal`,
  `Papers.arxiv_2501_10333.IsSeqPlateauPeak`
- `Papers.arxiv_2501_10333.isSeqMode_iff_adjacent`,
  `Papers.arxiv_2501_10333.IsSeqUnimodal.of_antitone`,
  `Papers.arxiv_2501_10333.isSeqUnimodal_of_mode_le_and_antitone`
- `Papers.arxiv_2501_10333.not_isSeqUnimodal_of_valley`,
  `Papers.arxiv_2501_10333.IsSeqUnimodal.subsingleton_peaks`,
  `Papers.arxiv_2501_10333.IsSeqUnimodal.ncard_peaks_le_one`
- `Papers.arxiv_2501_10333.exists_isSeqPlateauPeak_Icc`,
  `Papers.arxiv_2501_10333.finite_peaks_of_antitoneOn_Ici`

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (`\label{sec:intro}`, lines 90–91, 102, 108): unimodularity ("at most one local
  maximum") and valley obstruction.
- Section 2 (`\label{sec:main}`, lines 121, 177, 202–206): antitone unimodality and extraction
  of distinct local maxima from rise-drop prime brackets.
- Section 3 (`\label{sec:main690}`, lines 232–233, 257–269): unimodality from a finite prefix
  and an antitone tail, and disproof of unimodality via strict valleys.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_10333

section SeqPreorder

variable {α : Type*} [Preorder α]

/-- An index $m \in \mathbb{N}$ is a mode of an infinite sequence $a : \mathbb{N} \to \alpha$ if
$a$ is non-decreasing on $\{0, \dots, m\}$ and non-increasing on $\{m, m + 1, \dots\}$. -/
def IsSeqMode (a : ℕ → α) (m : ℕ) : Prop :=
  (∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ m → a i ≤ a j) ∧
    (∀ ⦃i j : ℕ⦄, m ≤ i → i ≤ j → a j ≤ a i)

/-- Definitional unfolding for `IsSeqMode`. -/
lemma isSeqMode_def (a : ℕ → α) (m : ℕ) :
    IsSeqMode a m =
      ((∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ m → a i ≤ a j) ∧
        (∀ ⦃i j : ℕ⦄, m ≤ i → i ≤ j → a j ≤ a i)) :=
  rfl

/-- Unfolding characterization of `IsSeqMode`. -/
@[simp, grind =]
lemma isSeqMode_iff {a : ℕ → α} {m : ℕ} :
    IsSeqMode a m ↔
      (∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ m → a i ≤ a j) ∧
        (∀ ⦃i j : ℕ⦄, m ≤ i → i ≤ j → a j ≤ a i) :=
  Iff.rfl

/-- If $m$ is a mode of $a : \mathbb{N} \to \alpha$, then $a$ is non-decreasing up to $m$. -/
lemma IsSeqMode.mono_left {a : ℕ → α} {m : ℕ} (h : IsSeqMode a m) {i j : ℕ}
    (hij : i ≤ j) (hjm : j ≤ m) : a i ≤ a j :=
  h.1 hij hjm

/-- If $m$ is a mode of $a : \mathbb{N} \to \alpha$, then $a$ is non-increasing from $m$
onwards. -/
lemma IsSeqMode.anti_right {a : ℕ → α} {m : ℕ} (h : IsSeqMode a m) {i j : ℕ}
    (hmi : m ≤ i) (hij : i ≤ j) : a j ≤ a i :=
  h.2 hmi hij

/-- If $m$ is a mode of $a : \mathbb{N} \to \alpha$, then $a_m$ is a global upper bound of $a$. -/
theorem IsSeqMode.le_mode {a : ℕ → α} {m : ℕ} (h : IsSeqMode a m) (i : ℕ) : a i ≤ a m := by
  rcases le_total i m with him | hmi
  · exact h.mono_left him le_rfl
  · exact h.anti_right le_rfl hmi

/-- Characterization of `IsSeqMode` via adjacent step inequalities. -/
theorem isSeqMode_iff_adjacent {a : ℕ → α} {m : ℕ} :
    IsSeqMode a m ↔
      (∀ i < m, a i ≤ a (i + 1)) ∧ (∀ j ≥ m, a (j + 1) ≤ a j) := by
  refine ⟨fun h ↦ ⟨fun i hi ↦ h.mono_left (Nat.le_succ i) hi,
      fun j hj ↦ h.anti_right hj (Nat.le_succ j)⟩,
    fun ⟨hleft, hright⟩ ↦ ⟨fun i j hij hjm ↦ ?_, fun i j hmi hij ↦ ?_⟩⟩
  · induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih =>
      exact le_trans (ih (Nat.le_of_succ_le hjm)) (hleft k hjm)
  · induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ k hik ih =>
      exact le_trans (hright k (le_trans hmi hik)) ih

/-- Constructor for `IsSeqMode` from adjacent step inequalities. -/
lemma IsSeqMode.of_adjacent {a : ℕ → α} {m : ℕ}
    (hleft : ∀ i < m, a i ≤ a (i + 1)) (hright : ∀ j ≥ m, a (j + 1) ≤ a j) :
    IsSeqMode a m :=
  isSeqMode_iff_adjacent.mpr ⟨hleft, hright⟩

/-- An infinite sequence $a : \mathbb{N} \to \alpha$ is unimodal if it admits at least one mode
$m \in \mathbb{N}$. -/
def IsSeqUnimodal (a : ℕ → α) : Prop :=
  ∃ m : ℕ, IsSeqMode a m

/-- Definitional unfolding for `IsSeqUnimodal`. -/
lemma isSeqUnimodal_def (a : ℕ → α) :
    IsSeqUnimodal a = (∃ m : ℕ, IsSeqMode a m) :=
  rfl

/-- Unfolding characterization of `IsSeqUnimodal`. -/
@[simp, grind =]
lemma isSeqUnimodal_iff {a : ℕ → α} :
    IsSeqUnimodal a ↔ ∃ m : ℕ, IsSeqMode a m :=
  Iff.rfl

/-- Every antitone sequence $a : \mathbb{N} \to \alpha$ is unimodal (with mode $0$). -/
theorem IsSeqUnimodal.of_antitone {a : ℕ → α} (ha : Antitone a) : IsSeqUnimodal a :=
  ⟨0, fun i j hij hjm ↦ by
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hjm
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hij
    exact le_rfl,
    fun _ _ _ hij ↦ ha hij⟩

/-- If $a : \mathbb{N} \to \alpha$ is non-decreasing up to $m$, non-increasing on $[m, M]$, and
antitone on $[M, \infty)$, then $a$ is unimodal with mode $m$. -/
theorem isSeqUnimodal_of_mode_le_and_antitone {a : ℕ → α} {m M : ℕ}
    (hleft : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ m → a i ≤ a j)
    (hmid : ∀ ⦃i j : ℕ⦄, m ≤ i → i ≤ j → j ≤ M → a j ≤ a i)
    (htail : AntitoneOn a (Set.Ici M)) :
    IsSeqUnimodal a := by
  refine ⟨m, hleft, fun i j hmi hij ↦ ?_⟩
  rcases le_or_gt j M with hjM | hMj
  · exact hmid hmi hij hjM
  · rcases le_or_gt M i with hMi | hiM
    · exact htail (Set.mem_Ici.mpr hMi) (Set.mem_Ici.mpr (le_trans hMi hij)) hij
    · have hjM : a j ≤ a M :=
        htail (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hMj.le) hMj.le
      have hMi : a M ≤ a i := hmid hmi hiM.le le_rfl
      exact le_trans hjM hMi

/-- Every finite prefix `Fin (n + 1) → α` of an infinite unimodal sequence is finite-unimodal. -/
theorem IsSeqUnimodal.isUnimodalFin_prefix {a : ℕ → α} (h : IsSeqUnimodal a) (n : ℕ) :
    IsUnimodalFin (fun i : Fin (n + 1) ↦ a i.1) := by
  obtain ⟨m, hm⟩ := h
  rcases le_or_gt m n with hmn | hnm
  · refine ⟨⟨m, Nat.lt_succ_of_le hmn⟩, ?_, ?_⟩
    · intro i j hij hjm
      exact hm.mono_left hij hjm
    · intro i j hmi hij
      exact hm.anti_right hmi hij
  · refine IsUnimodalFin.of_monotone fun i j hij ↦ ?_
    exact hm.mono_left hij (Nat.le_trans (Nat.lt_succ_iff.mp j.2) hnm.le)

/-- A discrete plateau-aware local maximum of $a : \mathbb{N} \to \alpha$ at $k \in \mathbb{N}$:
the left endpoint $k$ of a maximal finite flat peak $\{k, \dots, v\}$ strictly exceeding its
immediate neighbours (when present). -/
def IsSeqPlateauPeak (a : ℕ → α) (k : ℕ) : Prop :=
  ∃ v : ℕ, k ≤ v ∧ (∀ j : ℕ, k ≤ j → j ≤ v → a j = a k) ∧
    (k = 0 ∨ a (k - 1) < a k) ∧ a (v + 1) < a k

/-- Definitional unfolding for `IsSeqPlateauPeak`. -/
lemma isSeqPlateauPeak_def (a : ℕ → α) (k : ℕ) :
    IsSeqPlateauPeak a k =
      (∃ v : ℕ, k ≤ v ∧ (∀ j : ℕ, k ≤ j → j ≤ v → a j = a k) ∧
        (k = 0 ∨ a (k - 1) < a k) ∧ a (v + 1) < a k) :=
  rfl

/-- Unfolding characterization of `IsSeqPlateauPeak`. -/
@[simp, grind =]
lemma isSeqPlateauPeak_iff {a : ℕ → α} {k : ℕ} :
    IsSeqPlateauPeak a k ↔
      ∃ v : ℕ, k ≤ v ∧ (∀ j : ℕ, k ≤ j → j ≤ v → a j = a k) ∧
        (k = 0 ∨ a (k - 1) < a k) ∧ a (v + 1) < a k :=
  Iff.rfl

/-- Every strict interior local maximum ($k \ge 1$ with $a_{k-1} < a_k$ and $a_{k+1} < a_k$) is a
plateau peak at $k$. -/
theorem isSeqPlateauPeak_of_strict {a : ℕ → α} {k : ℕ} :
    1 ≤ k → a (k - 1) < a k → a (k + 1) < a k → IsSeqPlateauPeak a k :=
  fun _ hleft hright ↦
    ⟨k, le_rfl, fun j hkj hjk ↦ by rw [Nat.le_antisymm hjk hkj], Or.inr hleft, hright⟩

/-- If $a : \mathbb{N} \to \alpha$ is antitone on $\{M, M + 1, \dots\}$, then it has only finitely
many plateau peaks. -/
theorem finite_peaks_of_antitoneOn_Ici {a : ℕ → α} {M : ℕ}
    (hanti : AntitoneOn a (Set.Ici M)) :
    {k : ℕ | IsSeqPlateauPeak a k}.Finite := by
  refine (Set.finite_Iic M).subset fun k hk ↦ ?_
  rw [Set.mem_Iic]
  by_contra! hMk
  obtain ⟨_, _, _, hrise, _⟩ := hk
  have hne : k ≠ 0 := by omega
  have hlt : a (k - 1) < a k := hrise.resolve_left hne
  have hle : a k ≤ a (k - 1) :=
    hanti (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (Nat.sub_le k 1)
  exact not_lt_of_ge hle hlt

end SeqPreorder

section SeqLinearOrder

variable {α : Type*} [LinearOrder α]

/-- Valley inequality for unimodal sequences: for $i \le j \le k$, $\min(a_i, a_k) \le a_j$. -/
theorem IsSeqUnimodal.min_le {a : ℕ → α} (h : IsSeqUnimodal a) ⦃i j k : ℕ⦄
    (hij : i ≤ j) (hjk : j ≤ k) : min (a i) (a k) ≤ a j := by
  obtain ⟨m, hm⟩ := h
  rcases le_total j m with hjm | hmj
  · exact min_le_of_left_le (hm.mono_left hij hjm)
  · exact min_le_of_right_le (hm.anti_right hmj hjk)

/-- Any strict valley $a_j < a_i, a_k$ with $i < j < k$ witnesses non-unimodality. -/
theorem not_isSeqUnimodal_of_valley {a : ℕ → α} {i j k : ℕ}
    (hij : i < j) (hjk : j < k) (hji : a j < a i) (hjk_lt : a j < a k) :
    ¬ IsSeqUnimodal a := by
  intro h
  have hle := h.min_le hij.le hjk.le
  exact not_lt_of_ge hle (lt_min hji hjk_lt)

/-- Two distinct plateau peaks obstruct unimodality. -/
theorem not_isSeqUnimodal_of_two_peaks {a : ℕ → α} {k₁ k₂ : ℕ} (hk : k₁ < k₂)
    (h₁ : IsSeqPlateauPeak a k₁) (h₂ : IsSeqPlateauPeak a k₂) :
    ¬ IsSeqUnimodal a := by
  obtain ⟨v₁, hk₁v₁, hplat₁, _, hdrop₁⟩ := h₁
  obtain ⟨_, _, _, hrise₂, _⟩ := h₂
  have hne : k₂ ≠ 0 := by omega
  have hk₂_rise : a (k₂ - 1) < a k₂ := hrise₂.resolve_left hne
  have hv₁_lt : v₁ + 1 < k₂ := by
    by_contra! hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hkm1 : a (k₂ - 1) = a k₁ := hplat₁ (k₂ - 1) (by omega) (by omega)
      have hk2 : a k₂ = a k₁ := hplat₁ k₂ (by omega) (by omega)
      rw [hkm1, hk2] at hk₂_rise
      exact lt_irrefl _ hk₂_rise
    · have hk2m1 : k₂ - 1 = v₁ := by omega
      have hv1eq : a v₁ = a k₁ := hplat₁ v₁ hk₁v₁ le_rfl
      rw [hk2m1, hv1eq] at hk₂_rise
      rw [heq] at hk₂_rise
      exact lt_asymm hdrop₁ hk₂_rise
  let S : Finset ℕ := Finset.Icc (v₁ + 1) (k₂ - 1)
  have hS : S.Nonempty := ⟨v₁ + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨j, hjS, hjmin⟩ := S.exists_min_image a hS
  have hjmem := Finset.mem_Icc.mp hjS
  have hjv1 : a j ≤ a (v₁ + 1) := hjmin (v₁ + 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hjk2 : a j ≤ a (k₂ - 1) := hjmin (k₂ - 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  exact not_isSeqUnimodal_of_valley (a := a) (i := k₁) (j := j) (k := k₂)
    (by omega) (by omega) (lt_of_le_of_lt hjv1 hdrop₁) (lt_of_le_of_lt hjk2 hk₂_rise)

/-- A unimodal sequence valued in a linear order has at most one plateau peak. -/
theorem IsSeqUnimodal.subsingleton_peaks {a : ℕ → α} (h : IsSeqUnimodal a) :
    {k : ℕ | IsSeqPlateauPeak a k}.Subsingleton := by
  intro k₁ hk₁ k₂ hk₂
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact absurd h (not_isSeqUnimodal_of_two_peaks hlt hk₁ hk₂)
  · rfl
  · exact absurd h (not_isSeqUnimodal_of_two_peaks hgt hk₂ hk₁)

/-- A unimodal sequence valued in a linear order has plateau-peak cardinality at most $1$. -/
theorem IsSeqUnimodal.ncard_peaks_le_one {a : ℕ → α} (h : IsSeqUnimodal a) :
    {k : ℕ | IsSeqPlateauPeak a k}.ncard ≤ 1 :=
  (Set.ncard_le_one h.subsingleton_peaks.finite).mpr h.subsingleton_peaks

/-- Every interior rise-drop bracket ($1 \le u \le v$, $a_{u-1} < a_u$, $a_{v+1} < a_v$)
contains a plateau peak $k \in [u, v]$. -/
theorem exists_isSeqPlateauPeak_Icc {a : ℕ → α} {u v : ℕ} (hu : 1 ≤ u) (huv : u ≤ v)
    (hrise : a (u - 1) < a u) (hdrop : a (v + 1) < a v) :
    ∃ k ∈ Set.Icc u v, IsSeqPlateauPeak a k := by
  let I : Finset ℕ := Finset.Icc (u - 1) (v + 1)
  have huI : u ∈ I := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hvI : v ∈ I := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  obtain ⟨m₀, hm₀I, hm₀max⟩ := I.exists_max_image a ⟨u, huI⟩
  have hm₀_mem := Finset.mem_Icc.mp hm₀I
  have hm₀_ne_left : m₀ ≠ u - 1 := by
    intro heq
    have hle : a u ≤ a m₀ := hm₀max u huI
    rw [heq] at hle
    exact not_lt_of_ge hle hrise
  have hm₀_ne_right : m₀ ≠ v + 1 := by
    intro heq
    have hle : a v ≤ a m₀ := hm₀max v hvI
    rw [heq] at hle
    exact not_lt_of_ge hle hdrop
  let S : Finset ℕ := (Finset.Icc u v).filter (fun j ↦ a j = a m₀)
  have hS : S.Nonempty := ⟨m₀, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩⟩
  let k : ℕ := S.min' hS
  have hkS := Finset.min'_mem S hS
  rw [Finset.mem_filter, Finset.mem_Icc] at hkS
  rcases hkS with ⟨⟨huk, hkv⟩, hak⟩
  have hkm1_lt : a (k - 1) < a k := by
    have hkm1I : k - 1 ∈ I := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hle : a (k - 1) ≤ a k := hak ▸ hm₀max (k - 1) hkm1I
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    rcases eq_or_lt_of_le huk with heqk | huk_lt
    · dsimp only [k] at heq
      rw [← heqk] at heq
      exact ne_of_lt hrise heq
    · have hkm1S : k - 1 ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, heq.trans hak⟩
      have hk_le : k ≤ k - 1 := S.min'_le (k - 1) hkm1S
      omega
  let T : Finset ℕ := (Finset.Icc (k + 1) (v + 1)).filter (fun j ↦ a j ≠ a m₀)
  have hv1T : v + 1 ∈ T := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩
    exact ne_of_lt (lt_of_lt_of_le hdrop (hm₀max v hvI))
  let t : ℕ := T.min' ⟨v + 1, hv1T⟩
  have htT := Finset.min'_mem T ⟨v + 1, hv1T⟩
  rw [Finset.mem_filter, Finset.mem_Icc] at htT
  rcases htT with ⟨⟨hk1t, htv1⟩, hat⟩
  let w : ℕ := t - 1
  refine ⟨k, ⟨huk, hkv⟩, w, by omega, fun j hkj hjw ↦ ?_, Or.inr hkm1_lt, ?_⟩
  · rcases eq_or_lt_of_le hkj with rfl | hkj_lt
    · rfl
    · by_contra hne
      have hjT : j ∈ T := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hak ▸ hne⟩
      have ht_le : t ≤ j := T.min'_le j hjT
      omega
  · have htI : t ∈ I := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hw1eq : w + 1 = t := by omega
    rw [hw1eq]
    exact lt_of_le_of_ne (hak ▸ hm₀max t htI) (hak ▸ hat)

end SeqLinearOrder

end Papers.arxiv_2501_10333
