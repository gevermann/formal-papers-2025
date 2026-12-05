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

public import Papers.arxiv_2506_22728.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Lex
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Periodicity, Fine–Wilf, the Runs Theorem, and Equidistant Occurrences

This module proves the foundational periodicity and run-structure results used in Sections 2 and 3
of Umezaki et al. (`arXiv:2506.22728`), all unconditionally under standard Lean axioms:

## Main results

* `fine_wilf`, `weak_periodicity_lemma`: Fine–Wilf periodicity lemma (`lem:fine-wilf`,
  Fine & Wilf 1965).
* `hasPeriod_of_divisor_on_subinterval`: propagation of a divisor period along a periodic string.
* `exists_run_extending`: every periodic interval extends to a run whose period is the interval's
  smallest period.
* `card_runs_lt`, `card_runs_le`: the Runs Theorem `|Runs(w)| < |w|` for non-empty `w`
  (`theo:runs_theorem`, Bannai et al. 2017), proved via Lyndon roots under opposite orders.
* `exists_run_of_two_le_card_cocc`: Observation 1 (`observation1`).
* `equidistant_occurrences`: Lemma `lemma:equidistant_occurrences` (consecutive occurrences of
  `x` with `|x| ≥ p` inside a run `⟨i, j, p⟩` are at distance `p`).
-/

public section

namespace Papers.arxiv_2506_22728

open Finset

/-! ### Period arithmetic and Fine–Wilf periodicity lemma (`lem:fine-wilf`) -/

private theorem dvd_sub_of_mod_eq {p a b : ℕ} (hab : a ≤ b) (hmod : a % p = b % p) :
    p ∣ b - a := by
  have ha := Nat.div_add_mod a p
  have hb := Nat.div_add_mod b p
  refine ⟨b / p - a / p, ?_⟩
  have hle : a / p ≤ b / p := Nat.div_le_div_right hab
  rw [Nat.mul_sub_left_distrib]
  omega

/-- Characters at indices differing by a multiple of a period `p` are equal. -/
theorem HasPeriod.getElem_eq_of_dvd_sub {α : Type*} {s : List α} {p a b : ℕ}
    (hp : HasPeriod s p) (hab : a ≤ b) (hb : b < s.length) (hdvd : p ∣ b - a) :
    s[a]'(by omega) = s[b]'hb := by
  rcases hdvd with ⟨k, hk⟩
  have hba : b = a + k * p := by rw [Nat.mul_comm] at hk; omega
  have hstep : ∀ m (hm : a + m * p < s.length), s[a]'(by omega) = s[a + m * p]'hm := by
    intro m
    induction m with
    | zero => intro _; simp only [Nat.zero_mul, Nat.add_zero]
    | succ m ih =>
      intro hm
      have h1 : s[a]'(by omega) = s[a + m * p]'(by nlinarith [hp.pos]) :=
        ih (by nlinarith [hp.pos])
      have h2 : s[a + m * p]'(by nlinarith [hp.pos]) = s[a + m * p + p]'(by nlinarith [hp.pos]) :=
        hp.isPeriod (a + m * p) (by nlinarith [hp.pos])
      rw [h1, h2]
      congr 1
      ring
  subst hba
  exact hstep k hb

/-- Characters at congruent indices modulo a period `p` are equal. -/
theorem HasPeriod.getElem_eq_of_mod_eq {α : Type*} {s : List α} {p a b : ℕ}
    (hp : HasPeriod s p) (ha : a < s.length) (hb : b < s.length) (hmod : a % p = b % p) :
    s[a]'ha = s[b]'hb := by
  rcases le_total a b with hab | hba
  · exact hp.getElem_eq_of_dvd_sub hab hb (dvd_sub_of_mod_eq hab hmod)
  · exact (hp.getElem_eq_of_dvd_sub hba ha (dvd_sub_of_mod_eq hba hmod.symm)).symm

/-- **Fine–Wilf periodicity lemma**: if `s` has periods `p` and `q` and length at least
`p + q - gcd(p, q)`, then `gcd(p, q)` is also a period of `s`. -/
theorem fine_wilf {α : Type*} {s : List α} {p q : ℕ}
    (hp : HasPeriod s p) (hq : HasPeriod s q) (hlen : p + q - Nat.gcd p q ≤ s.length) :
    HasPeriod s (Nat.gcd p q) := by
  suffices hmain : ∀ m (s : List α) (p q : ℕ), p + q = m →
      HasPeriod s p → HasPeriod s q → p + q - Nat.gcd p q ≤ s.length →
      HasPeriod s (Nat.gcd p q) from
    hmain (p + q) s p q rfl hp hq hlen
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro s p q hsum hp hq hlen
    wlog hpq : p ≤ q generalizing p q
    · rw [Nat.gcd_comm]
      exact this q p (by omega) hq hp (by rwa [Nat.gcd_comm, Nat.add_comm]) (by omega)
    have hp1 : 1 ≤ p := hp.pos
    have hq1 : 1 ≤ q := hq.pos
    by_cases heq : p = q
    · subst heq
      rwa [Nat.gcd_self]
    · have hlt : p < q := lt_of_le_of_ne hpq heq
      set q' := q - p
      set g := Nat.gcd p q
      have hg_eq : Nat.gcd p q' = g := by
        dsimp only [g, q']
        rw [Nat.gcd_sub_self_right hpq]
      have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left q hp1
      have hgdp : g ∣ p := Nat.gcd_dvd_left p q
      have hgdq : g ∣ q := Nat.gcd_dvd_right p q
      have hg_le_p : g ≤ p := Nat.le_of_dvd hp1 hgdp
      have hp_add_g_le_q : p + g ≤ q := by
        rcases hgdp with ⟨a, ha⟩
        rcases hgdq with ⟨b, hb⟩
        have hab : a < b := by nlinarith
        nlinarith
      have h2p_le : 2 * p ≤ s.length := by omega
      set s' := s.drop p
      have hs'len : s'.length = s.length - p := List.length_drop
      have hlen' : p + q' - Nat.gcd p q' ≤ s'.length := by
        rw [hg_eq, hs'len]
        omega
      have hp' : HasPeriod s' p := by
        refine ⟨hp1, by omega, fun i hi => ?_⟩
        simp only [s', List.getElem_drop]
        have hpe := hp.isPeriod (p + i) (by rw [hs'len] at hi; omega)
        convert hpe using 2
        omega
      have hq' : HasPeriod s' q' := by
        refine ⟨by omega, by omega, fun i hi => ?_⟩
        rw [hs'len] at hi
        simp only [s', List.getElem_drop]
        have h1 : s[i]'(by omega) = s[i + p]'(by omega) := hp.isPeriod i (by omega)
        have h2 : s[i]'(by omega) = s[i + q]'(by omega) := hq.isPeriod i (by omega)
        have hidx1 : p + i = i + p := by omega
        have hidx2 : p + (i + q') = i + q := by omega
        simp only [hidx1, hidx2]
        rw [← h1, h2]
      have hg' : HasPeriod s' g := by
        rw [← hg_eq]
        exact ih (p + q') (by omega) s' p q' rfl hp' hq' hlen'
      refine ⟨hg1, by omega, fun i hi => ?_⟩
      by_cases hip : p ≤ i
      · have h1 : s'[i - p]'(by omega) = s'[i - p + g]'(by omega) :=
          hg'.isPeriod (i - p) (by omega)
        simp only [s', List.getElem_drop] at h1
        convert h1 using 2 <;> omega
      · have hip' : i < p := by omega
        have hstep_i : s[i]'(by omega) = s'[i]'(by omega) := by
          simp only [s', List.getElem_drop]
          have := hp.isPeriod i (by omega)
          convert this using 2
          omega
        by_cases higp : i + g < p
        · have hstep_ig : s[i + g]'(by omega) = s'[i + g]'(by omega) := by
            simp only [s', List.getElem_drop]
            have := hp.isPeriod (i + g) (by omega)
            convert this using 2
            omega
          rw [hstep_i, hstep_ig]
          exact hg'.isPeriod i (by omega)
        · have hstep_ig : s[i + g]'hi = s'[i + g - p]'(by omega) := by
            simp only [s', List.getElem_drop]
            congr 1
            omega
          rw [hstep_i, hstep_ig]
          symm
          apply hg'.getElem_eq_of_dvd_sub (by omega) (by omega)
          have hsub : i - (i + g - p) = p - g := by omega
          rw [hsub]
          exact Nat.dvd_sub hgdp (dvd_refl g)

/-- **Weak periodicity lemma** (`lem:fine-wilf`, `main.tex:439-442`): if a string of length at least
`p + q` has periods `p` and `q`, then `gcd(p, q)` is also a period. -/
theorem weak_periodicity_lemma {α : Type*} {s : List α} {p q : ℕ}
    (hp : HasPeriod s p) (hq : HasPeriod s q) (hlen : p + q ≤ s.length) :
    HasPeriod s (Nat.gcd p q) :=
  fine_wilf hp hq (by omega)

/-- If `s` has period `p`, `g ∣ p` with `1 ≤ g`, and some contiguous subinterval of length `p` in
`s` has period `g`, then `s` itself has period `g`. -/
theorem hasPeriod_of_divisor_on_subinterval {α : Type*} {s : List α} {p g a : ℕ}
    (hp : HasPeriod s p) (hg1 : 1 ≤ g) (hdvd : g ∣ p)
    (ha : 1 ≤ a) (hap : a + p - 1 ≤ s.length)
    (hg : HasPeriod (slice s a (a + p - 1)) g) :
    HasPeriod s g := by
  have hp1 : 1 ≤ p := hp.pos
  have hg_le_p : g ≤ p := Nat.le_of_dvd hp1 hdvd
  have hsublen : (slice s a (a + p - 1)).length = p := by
    rw [length_slice s ha (by omega) hap]
    omega
  refine ⟨hg1, by omega, fun t ht => ?_⟩
  have hrep : ∀ u, u < s.length → ∃ r < p, (a - 1 + r) % p = u % p := by
    intro u _
    refine ⟨(u + p - (a - 1) % p) % p, Nat.mod_lt _ hp1, ?_⟩
    have hmod_le : (a - 1) % p < p := Nat.mod_lt _ hp1
    rw [Nat.add_mod_mod, ← Nat.mod_add_mod,
      show (a - 1) % p + (u + p - (a - 1) % p) = u + p by omega, Nat.add_mod_right]
  obtain ⟨r₁, hr₁, hmod₁⟩ := hrep t (by omega)
  obtain ⟨r₂, hr₂, hmod₂⟩ := hrep (t + g) ht
  have heq₁ : s[t]'(by omega) = s[a - 1 + r₁]'(by omega) :=
    hp.getElem_eq_of_mod_eq (by omega) (by omega) hmod₁.symm
  have heq₂ : s[t + g]'ht = s[a - 1 + r₂]'(by omega) :=
    hp.getElem_eq_of_mod_eq ht (by omega) hmod₂.symm
  rw [heq₁, heq₂]
  have hmod_g : (a - 1 + r₁) % g = (a - 1 + r₂) % g := by
    have h1 : (a - 1 + r₁) % g = ((a - 1 + r₁) % p) % g := (Nat.mod_mod_of_dvd _ hdvd).symm
    have h2 : (a - 1 + r₂) % g = ((a - 1 + r₂) % p) % g := (Nat.mod_mod_of_dvd _ hdvd).symm
    rw [h1, h2, hmod₁, hmod₂, Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd,
      Nat.add_mod_right]
  have hr_mod : r₁ % g = r₂ % g := by
    rcases le_total r₁ r₂ with hle | hle
    · have hsub_dvd : g ∣ (a - 1 + r₂) - (a - 1 + r₁) :=
        dvd_sub_of_mod_eq (by omega) hmod_g
      have hdiff : (a - 1 + r₂) - (a - 1 + r₁) = r₂ - r₁ := by omega
      rw [hdiff] at hsub_dvd
      rcases hsub_dvd with ⟨k, hk⟩
      have hr2 : r₂ = r₁ + g * k := by omega
      rw [hr2, Nat.add_mul_mod_self_left]
    · have hsub_dvd : g ∣ (a - 1 + r₁) - (a - 1 + r₂) :=
        dvd_sub_of_mod_eq (by omega) hmod_g.symm
      have hdiff : (a - 1 + r₁) - (a - 1 + r₂) = r₁ - r₂ := by omega
      rw [hdiff] at hsub_dvd
      rcases hsub_dvd with ⟨k, hk⟩
      have hr1 : r₁ = r₂ + g * k := by omega
      rw [hr1, Nat.add_mul_mod_self_left]
  have hslice_eq := hg.getElem_eq_of_mod_eq (by omega : r₁ < (slice s a (a + p - 1)).length)
    (by omega : r₂ < (slice s a (a + p - 1)).length) hr_mod
  rwa [getElem_slice s ha (by omega) hap, getElem_slice s ha (by omega) hap] at hslice_eq

/-! ### Maximal periodic extension into a run -/

/-- Extend a `p`-periodic interval `[a, b]` maximally to the left and right while preserving
period `p`. -/
theorem exists_maximal_periodic_extension {α : Type*} (w : List α) {a b p : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ w.length)
    (hp : HasPeriod (slice w a b) p) :
    ∃ i j, 1 ≤ i ∧ i ≤ a ∧ b ≤ j ∧ j ≤ w.length ∧
      HasPeriod (slice w i j) p ∧
      (i = 1 ∨ ∀ (h1 : i - 2 < w.length) (h2 : i - 2 + p < w.length),
        w[i - 2]'h1 ≠ w[i - 2 + p]'h2) ∧
      (j = w.length ∨ ∀ (h1 : j < w.length) (h2 : j - p < w.length),
        w[j]'h1 ≠ w[j - p]'h2) := by
  classical
  have hp1 : 1 ≤ p := hp.pos
  have hplen : p ≤ b + 1 - a := by
    have := hp.le_length
    rw [length_slice w ha hab hb] at this
    exact this
  have hleft : ∃ i, 1 ≤ i ∧ i ≤ a ∧ HasPeriod (slice w i b) p ∧
      (i = 1 ∨ ∀ (h1 : i - 2 < w.length) (h2 : i - 2 + p < w.length),
        w[i - 2]'h1 ≠ w[i - 2 + p]'h2) := by
    have hex : ∃ i, 1 ≤ i ∧ i ≤ a ∧ HasPeriod (slice w i b) p := ⟨a, ha, le_rfl, hp⟩
    set i := Nat.find hex
    have hi_spec : 1 ≤ i ∧ i ≤ a ∧ HasPeriod (slice w i b) p := Nat.find_spec hex
    refine ⟨i, hi_spec.1, hi_spec.2.1, hi_spec.2.2, ?_⟩
    by_cases hi1 : i = 1
    · exact Or.inl hi1
    · right
      intro h1 h2 heq
      have hlt : i - 1 < i := by omega
      have hnot : ¬ (1 ≤ i - 1 ∧ i - 1 ≤ a ∧ HasPeriod (slice w (i - 1) b) p) :=
        Nat.find_min hex hlt
      apply hnot
      refine ⟨by omega, by omega, hp1, by rw [length_slice w (by omega) (by omega) hb]; omega,
        fun t ht => ?_⟩
      rw [length_slice w (by omega) (by omega) hb] at ht
      rw [getElem_slice w (by omega) (by omega) hb
          (by rw [length_slice w (by omega) (by omega) hb]; omega),
        getElem_slice w (by omega) (by omega) hb
          (by rw [length_slice w (by omega) (by omega) hb]; omega)]
      by_cases ht0 : t = 0
      · subst ht0
        convert heq using 2; omega
      · have hper := hi_spec.2.2.isPeriod (t - 1)
          (by rw [length_slice w hi_spec.1 (by omega) hb]; omega)
        rw [getElem_slice w hi_spec.1 (by omega) hb,
          getElem_slice w hi_spec.1 (by omega) hb] at hper
        convert hper using 2 <;> omega
  obtain ⟨i, hi1, hia, hpi, hmaxL⟩ := hleft
  have hexR : ∃ d, d ≤ w.length - b ∧ HasPeriod (slice w i (w.length - d)) p :=
    ⟨w.length - b, le_rfl, by rwa [Nat.sub_sub_self hb]⟩
  set d := Nat.find hexR
  have hd_spec : d ≤ w.length - b ∧ HasPeriod (slice w i (w.length - d)) p := Nat.find_spec hexR
  set j := w.length - d
  refine ⟨i, j, hi1, hia, by omega, by omega, hd_spec.2, hmaxL, ?_⟩
  by_cases hj : j = w.length
  · exact Or.inl hj
  · right
    intro h1 h2 heq
    have hd_pos : 0 < d := by omega
    have hnot : ¬ (d - 1 ≤ w.length - b ∧ HasPeriod (slice w i (w.length - (d - 1))) p) :=
      Nat.find_min hexR (by omega)
    apply hnot
    have hj_succ : w.length - (d - 1) = j + 1 := by omega
    rw [hj_succ]
    refine ⟨by omega, hp1, by rw [length_slice w hi1 (by omega) (by omega)]; omega, fun t ht => ?_⟩
    rw [length_slice w hi1 (by omega) (by omega)] at ht
    rw [getElem_slice w hi1 (by omega) (by omega)
        (by rw [length_slice w hi1 (by omega) (by omega)]; omega),
      getElem_slice w hi1 (by omega) (by omega)
        (by rw [length_slice w hi1 (by omega) (by omega)]; omega)]
    by_cases hlast : i - 1 + (t + p) = j
    · symm
      convert heq using 2; omega
    · have hper := hd_spec.2.isPeriod t (by rw [length_slice w hi1 (by omega) (by omega)]; omega)
      rw [getElem_slice w hi1 (by omega) (by omega),
        getElem_slice w hi1 (by omega) (by omega)] at hper
      exact hper

/-- Every periodic interval `[a, b]` with smallest period `p` (`2 * p ≤ b + 1 - a`) extends to a
run `r = ⟨i, j, p⟩` of `w` covering `[a, b]`. -/
theorem exists_run_extending {α : Type*} (w : List α) {a b p : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ w.length)
    (h2p : 2 * p ≤ b + 1 - a) (hsp : IsSmallestPeriod (slice w a b) p) :
    ∃ r : Run, IsRun w r ∧ r.i ≤ a ∧ b ≤ r.j ∧ r.p = p := by
  obtain ⟨i, j, hi1, hia, hbj, hjl, hper, hmaxL, hmaxR⟩ :=
    exists_maximal_periodic_extension w ha hab hb hsp.hasPeriod
  refine ⟨⟨i, j, p⟩, ?_, hia, hbj, rfl⟩
  refine ⟨hi1, by dsimp only; omega, hjl, by dsimp only; omega,
    ⟨hper, fun q hq => ?_⟩, hmaxL, hmaxR⟩
  by_cases hq_le : q ≤ b + 1 - a
  · exact hsp.min q (hq.slice_sub hi1 (by omega) hjl hia hab hbj hq_le)
  · dsimp only; omega

/-! ### Observation 1 (`observation1`) and Lemma `lemma:equidistant_occurrences` -/

/-- **Observation 1** (`observation1`, `main.tex:432-436`): if a substring `x` has at least two
occurrences crossing position `k` in `w`, then `x` is a substring of a run of `w` with smallest
period `p < |x|`. -/
theorem exists_run_of_two_le_card_cocc {α : Type*} [DecidableEq α] {w x : List α} {k : ℕ}
    (h2 : 2 ≤ (cocc k x w).card) :
    ∃ r ∈ runs w, x ∈ nonemptySubstr (slice w r.i r.j) ∧ r.p < x.length := by
  obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (cocc k x w).card)
  wlog hab : a < b generalizing a b
  · exact this b hb a ha hne.symm (lt_of_le_of_ne (not_lt.mp hab) hne.symm)
  rw [mem_cocc_iff, mem_occ_iff] at ha hb
  rcases ha with ⟨⟨hxne, ha1, hale, haeq⟩, hak, hka⟩
  rcases hb with ⟨⟨_, hb1, hble, hbeq⟩, hbk, hkb⟩
  set d := b - a
  have hd1 : 1 ≤ d := by omega
  have hd_lt : d < x.length := by omega
  have hper_d : HasPeriod (slice w a (b + x.length - 1)) d := by
    refine ⟨hd1, by rw [length_slice w ha1 (by omega) hble]; omega, fun t ht => ?_⟩
    rw [length_slice w ha1 (by omega) hble] at ht
    rw [getElem_slice w ha1 (by omega) hble (by rw [length_slice w ha1 (by omega) hble]; omega),
      getElem_slice w ha1 (by omega) hble (by rw [length_slice w ha1 (by omega) hble]; omega)]
    have h1 : t < (slice w a (a + x.length - 1)).length := by
      rw [length_slice w ha1 (by omega) hale]; omega
    have h2' : t < (slice w b (b + x.length - 1)).length := by
      rw [length_slice w hb1 (by omega) hble]; omega
    have hget : (slice w a (a + x.length - 1))[t]'h1 = (slice w b (b + x.length - 1))[t]'h2' := by
      simp only [haeq, hbeq]
    rw [getElem_slice w ha1 (by omega) hale h1, getElem_slice w hb1 (by omega) hble h2'] at hget
    convert hget using 2
    omega
  obtain ⟨p, hsp⟩ := exists_isSmallestPeriod
    (s := slice w a (b + x.length - 1)) (by rw [length_slice w ha1 (by omega) hble]; omega)
  have hp_le_d : p ≤ d := hsp.min d hper_d
  have h2p : 2 * p ≤ b + x.length - 1 + 1 - a := by omega
  obtain ⟨r, hrun, hria, hbrj, hrp⟩ :=
    exists_run_extending w ha1 (by omega) hble h2p hsp
  refine ⟨r, mem_runs_iff.mpr hrun, ?_, by omega⟩
  rw [mem_nonemptySubstr_iff]
  refine ⟨a + 1 - r.i, a + x.length - r.i, by omega, by omega,
    by rw [length_slice w hrun.i_pos hrun.i_le_j hrun.j_le_length]; omega, ?_⟩
  rw [slice_slice w hrun.i_pos hrun.i_le_j hrun.j_le_length (by omega) (by omega) (by omega)]
  have h1 : r.i + (a + 1 - r.i) - 1 = a := by omega
  have h2' : r.i + (a + x.length - r.i) - 1 = a + x.length - 1 := by omega
  rw [h1, h2', haeq]

/-- **Lemma `lemma:equidistant_occurrences`** (`main.tex:444-448`): for a run `r = ⟨i, j, p⟩` of
`w`, the distance `d` between any two consecutive occurrences `s < s'` of a substring `x` inside
`r` with `|x| ≥ p` must equal `p`. -/
theorem equidistant_occurrences {α : Type*} [DecidableEq α] {w x : List α} {r : Run}
    (hr : IsRun w r) (hx : r.p ≤ x.length) {s s' : ℕ}
    (hs_occ : s ∈ occ x w) (hs'_occ : s' ∈ occ x w)
    (hsi : r.i ≤ s) (hss' : s < s') (hs'j : s' + x.length - 1 ≤ r.j)
    (hconsec : ∀ t, s < t → t < s' → t ∉ occ x w) :
    s' - s = r.p := by
  have hp1 : 1 ≤ r.p := hr.period_pos
  have hxl : 1 ≤ x.length := by omega
  have hs_mem := mem_occ_iff.mp hs_occ
  have hs'_mem := mem_occ_iff.mp hs'_occ
  set d := s' - s
  have hd_le_p : d ≤ r.p := by
    by_contra hgt
    have hlt : r.p < d := Nat.lt_of_not_le hgt
    apply hconsec (s + r.p) (by omega) (by omega)
    refine mem_occ_iff.mpr ⟨hs_mem.1, by omega, by have := hr.j_le_length; omega, ?_⟩
    refine Eq.trans ?_ hs_mem.2.2.2
    rw [slice_eq_iff w (by omega) (by omega) (by have := hr.j_le_length; omega)
      hs_mem.2.1 (by omega) hs_mem.2.2.1]
    refine ⟨by omega, fun t ht1 ht2 => ?_⟩
    symm
    have hpe := hr.period_eq_at (t := s + t) (by omega) (by omega)
    convert hpe using 2 <;> omega
  by_contra hne
  have hd_lt_p : d < r.p := lt_of_le_of_ne hd_le_p hne
  have hper_d : HasPeriod (slice w s (s' + x.length - 1)) d := by
    refine ⟨by omega,
      by rw [length_slice w (by omega) (by omega) (by have := hr.j_le_length; omega)]; omega,
      fun t ht => ?_⟩
    rw [length_slice w (by omega) (by omega) (by have := hr.j_le_length; omega)] at ht
    rw [getElem_slice w (by omega) (by omega) (by have := hr.j_le_length; omega)
        (by rw [length_slice w (by omega) (by omega) (by have := hr.j_le_length; omega)]; omega),
      getElem_slice w (by omega) (by omega) (by have := hr.j_le_length; omega)
        (by rw [length_slice w (by omega) (by omega) (by have := hr.j_le_length; omega)]; omega)]
    have h1 : t < (slice w s (s + x.length - 1)).length := by
      rw [length_slice w hs_mem.2.1 (by omega) hs_mem.2.2.1]; omega
    have h2 : t < (slice w s' (s' + x.length - 1)).length := by
      rw [length_slice w hs'_mem.2.1 (by omega) hs'_mem.2.2.1]; omega
    have hget : (slice w s (s + x.length - 1))[t]'h1 = (slice w s' (s' + x.length - 1))[t]'h2 := by
      simp only [hs_mem.2.2.2, hs'_mem.2.2.2]
    rw [getElem_slice w hs_mem.2.1 (by omega) hs_mem.2.2.1 h1,
      getElem_slice w hs'_mem.2.1 (by omega) hs'_mem.2.2.1 h2] at hget
    convert hget using 2
    omega
  have hper_p : HasPeriod (slice w s (s' + x.length - 1)) r.p :=
    hr.hasPeriod.slice_sub hr.i_pos hr.i_le_j hr.j_le_length hsi (by omega) hs'j (by omega)
  have hylen : d + r.p ≤ (slice w s (s' + x.length - 1)).length := by
    rw [length_slice w (by omega) (by omega) (by have := hr.j_le_length; omega)]
    omega
  have hper_g : HasPeriod (slice w s (s' + x.length - 1)) (Nat.gcd d r.p) :=
    weak_periodicity_lemma hper_d hper_p hylen
  set g := Nat.gcd d r.p
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_right d hp1
  have hg_lt_p : g < r.p := lt_of_le_of_lt (Nat.gcd_le_left r.p (by omega)) hd_lt_p
  have hsub_g : HasPeriod (slice (slice w r.i r.j) (s + 1 - r.i) (s + 1 - r.i + r.p - 1)) g := by
    rw [slice_slice w hr.i_pos hr.i_le_j hr.j_le_length (by omega) (by omega) (by omega)]
    have h1 : r.i + (s + 1 - r.i) - 1 = s := by omega
    have h2 : r.i + (s + 1 - r.i + r.p - 1) - 1 = s + r.p - 1 := by omega
    rw [h1, h2]
    exact hper_g.slice_sub (by omega) (by omega) (by have := hr.j_le_length; omega)
      le_rfl (by omega) (by omega) (by omega)
  have hrun_g : HasPeriod (slice w r.i r.j) g :=
    hasPeriod_of_divisor_on_subinterval hr.hasPeriod hg1 (Nat.gcd_dvd_right d r.p)
      (by omega) (by rw [length_slice w hr.i_pos hr.i_le_j hr.j_le_length]; omega) hsub_g
  have hmin := hr.smallestPeriod.min g hrun_g
  omega

/-! ### The Runs Theorem (`theo:runs_theorem`, Bannai et al. 2017) via Lyndon roots -/

private def IsLyndonBy (lt : ℕ → ℕ → Prop) (u : List ℕ) : Prop :=
  u ≠ [] ∧ ∀ k, 1 ≤ k → k < u.length → List.Lex lt u (u.drop k)

private theorem lex_irrefl {lt : ℕ → ℕ → Prop} (hirr : ∀ a, ¬ lt a a) :
    ∀ u : List ℕ, ¬ List.Lex lt u u
  | [], h => by cases h
  | a :: u, h => by
    cases h with
    | rel hlt => exact hirr a hlt
    | cons htail => exact lex_irrefl hirr u htail

private theorem lex_trans {lt : ℕ → ℕ → Prop}
    (htrans : ∀ a b c, lt a b → lt b c → lt a c) :
    ∀ {u v w : List ℕ}, List.Lex lt u v → List.Lex lt v w → List.Lex lt u w
  | [], _ :: _, _ :: _, .nil, .rel _ => .nil
  | [], _ :: _, _ :: _, .nil, .cons _ => .nil
  | _ :: _, _ :: _, _ :: _, .rel h1, .rel h2 => .rel (htrans _ _ _ h1 h2)
  | _ :: _, _ :: _, _ :: _, .rel h1, .cons _ => .rel h1
  | _ :: _, _ :: _, _ :: _, .cons _, .rel h2 => .rel h2
  | _ :: _, _ :: _, _ :: _, .cons h1, .cons h2 => .cons (lex_trans htrans h1 h2)

private theorem lex_trichotomous {lt : ℕ → ℕ → Prop}
    (htri : ∀ a b, lt a b ∨ a = b ∨ lt b a) :
    ∀ u v : List ℕ, List.Lex lt u v ∨ u = v ∨ List.Lex lt v u
  | [], [] => Or.inr (Or.inl rfl)
  | [], _ :: _ => Or.inl .nil
  | _ :: _, [] => Or.inr (Or.inr .nil)
  | a :: u, b :: v => by
    rcases htri a b with h | rfl | h
    · exact Or.inl (.rel h)
    · rcases lex_trichotomous htri u v with h' | rfl | h'
      · exact Or.inl (.cons h')
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (.cons h'))
    · exact Or.inr (Or.inr (.rel h))

private theorem lex_append_left {lt : ℕ → ℕ → Prop} :
    ∀ (p : List ℕ) {u v : List ℕ}, List.Lex lt u v → List.Lex lt (p ++ u) (p ++ v)
  | [], _, _, h => h
  | _ :: p, _, _, h => .cons (lex_append_left p h)

private theorem lex_append_left_cancel {lt : ℕ → ℕ → Prop} (hirr : ∀ a, ¬ lt a a) :
    ∀ (p : List ℕ) {u v : List ℕ}, List.Lex lt (p ++ u) (p ++ v) → List.Lex lt u v
  | [], _, _, h => h
  | a :: p, _, _, h => by
    cases h with
    | rel hlt => exact (hirr a hlt).elim
    | cons htail => exact lex_append_left_cancel hirr p htail

private theorem lex_append_right_of_length_eq {lt : ℕ → ℕ → Prop} :
    ∀ {u v : List ℕ} (w₁ w₂ : List ℕ), u.length = v.length →
      List.Lex lt u v → List.Lex lt (u ++ w₁) (v ++ w₂)
  | [], [], _, _, _, h => by cases h
  | _ :: _, _ :: _, _, _, _, .rel hlt => .rel hlt
  | _ :: _, _ :: _, w₁, w₂, hlen, .cons htail =>
      .cons (lex_append_right_of_length_eq w₁ w₂ (by simpa using hlen) htail)

private theorem lex_of_proper_prefix {lt : ℕ → ℕ → Prop} {u v : List ℕ}
    (hpref : u <+: v) (hne : u ≠ v) : List.Lex lt u v := by
  rcases hpref with ⟨t, rfl⟩
  cases t with
  | nil => simp at hne
  | cons a t =>
    simpa only [List.append_nil] using lex_append_left (lt := lt) u (.nil (a := a) (l := t))

private theorem lex_of_first_diff {lt : ℕ → ℕ → Prop} {u v : List ℕ} {t : ℕ}
    (hu : t < u.length) (hv : t < v.length)
    (heq : ∀ (j : ℕ) (hj : j < t), u[j]'(by omega) = v[j]'(by omega))
    (hlt : lt (u[t]'hu) (v[t]'hv)) :
    List.Lex lt u v := by
  induction t generalizing u v with
  | zero =>
    cases u with
    | nil => simp at hu
    | cons a u =>
      cases v with
      | nil => simp at hv
      | cons b v => exact .rel hlt
  | succ t ih =>
    cases u with
    | nil => simp at hu
    | cons a u =>
      cases v with
      | nil => simp at hv
      | cons b v =>
        have hab : a = b := heq 0 (Nat.zero_lt_succ t)
        subst hab
        refine .cons (ih (by simpa using hu) (by simpa using hv) (fun j hj => ?_) hlt)
        exact heq (j + 1) (Nat.succ_lt_succ hj)

private theorem lex_first_diff_or_prefix {lt : ℕ → ℕ → Prop} :
    ∀ {u v : List ℕ}, List.Lex lt u v →
      (u <+: v ∧ u ≠ v) ∨
      ∃ (t : ℕ) (hu : t < u.length) (hv : t < v.length),
        (∀ (j : ℕ) (hj : j < t), u[j]'(by omega) = v[j]'(by omega)) ∧ lt (u[t]'hu) (v[t]'hv)
  | [], a :: v, .nil => Or.inl ⟨List.nil_prefix, by simp⟩
  | a :: u, b :: v, .rel hlt =>
      Or.inr ⟨0, by simp, by simp, fun j hj => by omega, hlt⟩
  | a :: u, _ :: v, .cons htail => by
      rcases lex_first_diff_or_prefix htail with ⟨⟨t, rfl⟩, hne⟩ | ⟨t, hu, hv, heq, hlt⟩
      · exact Or.inl ⟨⟨t, rfl⟩, fun h => hne (by simpa using h)⟩
      · refine Or.inr ⟨t + 1, by simpa using hu, by simpa using hv, fun j hj => ?_, hlt⟩
        cases j with
        | zero => rfl
        | succ j => exact heq j (Nat.lt_of_succ_lt_succ hj)

private theorem isLyndonBy_no_border {lt : ℕ → ℕ → Prop}
    (hirr : ∀ a, ¬ lt a a) (htrans : ∀ a b c, lt a b → lt b c → lt a c)
    {u : List ℕ} (hlyn : IsLyndonBy lt u) {k : ℕ} (hk1 : 1 ≤ k) (hkl : k < u.length) :
    u.take k ≠ u.drop (u.length - k) := by
  intro heq
  have h1 : List.Lex lt (u.take k) u :=
    lex_of_proper_prefix (List.take_prefix k u) (fun h => by
      have := congrArg List.length h
      rw [List.length_take, Nat.min_eq_left hkl.le] at this
      omega)
  have h2 : List.Lex lt u (u.drop (u.length - k)) := hlyn.2 (u.length - k) (by omega) (by omega)
  rw [← heq] at h2
  exact lex_irrefl hirr _ (lex_trans htrans h1 h2)

private theorem lex_cons_head_lt {lt : ℕ → ℕ → Prop} {a b : ℕ} {u v : List ℕ}
    (h : List.Lex lt (a :: u) (b :: v)) (hne : b ≠ a) : lt a b := by
  cases h with
  | rel hlt => exact hlt
  | cons _ => exact (hne rfl).elim

private theorem isLyndonBy_first_diff_lt {lt : ℕ → ℕ → Prop}
    (hirr : ∀ a, ¬ lt a a) (htrans : ∀ a b c, lt a b → lt b c → lt a c)
    {u : List ℕ} (hlyn : IsLyndonBy lt u) (hu2 : 2 ≤ u.length) :
    ∃ (c : ℕ) (hc : c < u.length), 1 ≤ c ∧
      (∀ (j : ℕ) (hj : j < c), u[j]'(by omega) = u[0]'(by omega)) ∧
      lt (u[0]'(by omega)) (u[c]'hc) := by
  have hex : ∃ c, ∃ (hc : c < u.length), u[c]'hc ≠ u[0]'(by omega) := by
    by_contra hall
    push Not at hall
    have hborder : u.take 1 = u.drop (u.length - 1) := by
      refine List.ext_getElem (by simp [List.length_take, List.length_drop]; omega)
        fun j hj1 hj2 => ?_
      simp only [List.getElem_take, List.getElem_drop]
      rw [hall j (by simp [List.length_take] at hj1; omega),
        hall (u.length - 1 + j) (by simp [List.length_drop] at hj2; omega)]
    exact isLyndonBy_no_border hirr htrans hlyn le_rfl (by omega) hborder
  classical
  set c := Nat.find hex
  obtain ⟨hc_lt, hc_ne⟩ := Nat.find_spec hex
  have hc1 : 1 ≤ c := by
    by_contra hc0
    have h0 : Nat.find hex = 0 := by omega
    apply hc_ne
    simp only [h0]
  have hprev : ∀ (j : ℕ) (hj : j < c), u[j]'(by omega) = u[0]'(by omega) := by
    intro j hj
    by_contra hne
    exact Nat.find_min hex hj ⟨by omega, hne⟩
  have hlex : List.Lex lt u (u.drop c) := hlyn.2 c hc1 hc_lt
  have hlt0 : lt (u[0]'(by omega)) (u[c]'hc_lt) := by
    have hcons : u = (u[0]'(by omega)) :: u.drop 1 := by
      simpa only [List.drop_zero] using List.drop_eq_getElem_cons (l := u) (i := 0) (by omega)
    have hdrop : u.drop c = (u[c]'hc_lt) :: u.drop (c + 1) := List.drop_eq_getElem_cons hc_lt
    rw [hdrop] at hlex
    conv_lhs at hlex => rw [hcons]
    exact lex_cons_head_lt hlex hc_ne
  exact ⟨c, hc_lt, hc1, hprev, hlt0⟩

private theorem rotate_eq_rotate_mod (l : List ℕ) (n : ℕ) :
    l.rotate n = l.rotate (n % l.length) := by
  by_cases hl : l.length = 0
  · have hnil : l = [] := List.eq_nil_of_length_eq_zero hl
    subst hnil
    simp
  · have hq : ∀ q, l.rotate (l.length * q + n % l.length) = l.rotate (n % l.length) := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, Nat.add_right_comm, ← List.rotate_rotate, ih]
        conv_lhs => arg 2; rw [← List.length_rotate l (n % l.length)]
        exact List.rotate_length _
    conv_lhs => rw [← Nat.div_add_mod n l.length]
    exact hq (n / l.length)

private theorem lex_min_rotation_isLyndon {lt : ℕ → ℕ → Prop}
    (hirr : ∀ a, ¬ lt a a) (htrans : ∀ a b c, lt a b → lt b c → lt a c)
    (htri : ∀ a b, lt a b ∨ a = b ∨ lt b a)
    {x : List ℕ} (hx : 1 ≤ x.length)
    (hprim : ∀ k, 1 ≤ k → k < x.length → x.rotate k ≠ x) :
    ∃ k < x.length, IsLyndonBy lt (x.rotate k) := by
  have hex_min : ∃ k < x.length, ∀ k' < x.length,
      x.rotate k = x.rotate k' ∨ List.Lex lt (x.rotate k) (x.rotate k') := by
    suffices ∀ m, 1 ≤ m → m ≤ x.length → ∃ k < m, ∀ k' < m,
        x.rotate k = x.rotate k' ∨ List.Lex lt (x.rotate k) (x.rotate k') from
      this x.length hx le_rfl
    intro m hm1 hmle
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        exact ⟨0, Nat.zero_lt_one, fun k' hk' => Or.inl (by rw [show k' = 0 by omega])⟩
      · obtain ⟨k, hkm, hmin⟩ := ih (by omega) (by omega)
        rcases lex_trichotomous htri (x.rotate k) (x.rotate m) with hlt | heq | hgt
        · refine ⟨k, by omega, fun k' hk' => ?_⟩
          by_cases hk'm : k' < m
          · exact hmin k' hk'm
          · rw [show k' = m by omega]; exact Or.inr hlt
        · refine ⟨k, by omega, fun k' hk' => ?_⟩
          by_cases hk'm : k' < m
          · exact hmin k' hk'm
          · rw [show k' = m by omega]; exact Or.inl heq
        · refine ⟨m, Nat.lt_succ_self m, fun k' hk' => ?_⟩
          by_cases hk'm : k' < m
          · rcases hmin k' hk'm with heq' | hlt'
            · exact Or.inr (heq' ▸ hgt)
            · exact Or.inr (lex_trans htrans hgt hlt')
          · rw [show k' = m by omega]; exact Or.inl rfl
  obtain ⟨k, hkl, hmin⟩ := hex_min
  set rot := x.rotate k
  have hrot_len : rot.length = x.length := List.length_rotate x k
  have hrot_ne : rot ≠ [] := fun h => by rw [h, List.length_nil] at hrot_len; omega
  have hrot_prim : ∀ d, 1 ≤ d → d < rot.length → rot.rotate d ≠ rot := by
    intro d hd1 hdl heq
    apply hprim d hd1 (by omega)
    have h1 : x.rotate (k + d) = x.rotate k := by
      simpa only [rot, List.rotate_rotate] using heq
    have h2 := congrArg (fun l => l.rotate (x.length - k)) h1
    simp only [List.rotate_rotate] at h2
    have hk1 : k + d + (x.length - k) = d + x.length := by omega
    have hk2 : k + (x.length - k) = x.length := by omega
    rw [hk1, hk2, List.rotate_length] at h2
    have h3 : x.rotate (d + x.length) = x.rotate d := by
      rw [← List.rotate_rotate, ← List.length_rotate x d, List.rotate_length]
    rwa [h3] at h2
  have hrot_min : ∀ d, 1 ≤ d → d < rot.length → List.Lex lt rot (rot.rotate d) := by
    intro d hd1 hdl
    have hne : rot.rotate d ≠ rot := hrot_prim d hd1 hdl
    have hrot_eq : rot.rotate d = x.rotate ((k + d) % x.length) := by
      rw [show rot = x.rotate k from rfl, List.rotate_rotate, rotate_eq_rotate_mod]
    rw [hrot_eq] at hne ⊢
    rcases hmin ((k + d) % x.length) (Nat.mod_lt _ hx) with heq | hlt
    · exact (hne heq.symm).elim
    · exact hlt
  refine ⟨k, hkl, hrot_ne, fun d hd1 hdl => ?_⟩
  rcases lex_trichotomous htri rot (rot.drop d) with hlt | heq | hgt
  · exact hlt
  · exfalso
    have := congrArg List.length heq
    rw [List.length_drop] at this
    omega
  · exfalso
    set a := rot.take d
    set b := rot.drop d
    have hab : a ++ b = rot := List.take_append_drop d rot
    have hba : b ++ a = rot.rotate d := by
      rw [List.rotate_eq_drop_append_take hdl.le]
    rcases lex_first_diff_or_prefix hgt with ⟨⟨c, hc⟩, _⟩ | ⟨t, hb_t, hrot_t, hprefix, hlt_t⟩
    · have hclen : c.length = a.length := by
        have h1 := congrArg List.length hc
        have h2 := congrArg List.length hab
        rw [List.length_append] at h1 h2
        omega
      have hmin_ba : List.Lex lt (b ++ c) (b ++ a) := by
        rw [hc, hba]
        exact hrot_min d hd1 hdl
      have hca : List.Lex lt c a := lex_append_left_cancel hirr b hmin_ba
      have hcb_lt : List.Lex lt (c ++ b) rot := by
        rw [← hab]
        exact lex_append_right_of_length_eq b b hclen hca
      have hcb_rot : c ++ b = rot.rotate b.length := by
        have hbl : b.length ≤ rot.length := by rw [← hc, List.length_append]; omega
        rw [List.rotate_eq_drop_append_take hbl, ← hc, List.drop_left' rfl, List.take_left' rfl]
      have hmin_cb : List.Lex lt rot (c ++ b) := by
        rw [hcb_rot]
        have hlen_b : b.length = rot.length - d := List.length_drop
        exact hrot_min b.length (hlen_b ▸ Nat.sub_pos_of_lt hdl)
          (hlen_b ▸ Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_one (hd1.trans hdl.le)) hd1)
      exact lex_irrefl hirr rot (lex_trans htrans hmin_cb hcb_lt)
    · have hba_lt : List.Lex lt (b ++ a) rot := by
        refine lex_of_first_diff (t := t) (by rw [List.length_append]; omega) hrot_t
          (fun j hj => ?_) (by rw [List.getElem_append_left (by omega)]; exact hlt_t)
        rw [List.getElem_append_left (by omega)]
        exact hprefix j hj
      rw [hba] at hba_lt
      exact lex_irrefl hirr rot (lex_trans htrans (hrot_min d hd1 hdl) hba_lt)

private theorem run_root_primitive {w : List ℕ} {r : Run} (hr : IsRun w r) :
    ∀ k, 1 ≤ k → k < r.p →
      (slice w r.i (r.i + r.p - 1)).rotate k ≠ slice w r.i (r.i + r.p - 1) := by
  intro k hk1 hkp heq
  have hp1 : 1 ≤ r.p := hr.period_pos
  have h2p := hr.two_mul_p_le
  have hlenx : (slice w r.i (r.i + r.p - 1)).length = r.p := by
    rw [length_slice w hr.i_pos (by omega) (by have := hr.j_le_length; omega)]; omega
  have hper_2p_k : HasPeriod (slice w r.i (r.i + 2 * r.p - 1)) k := by
    refine ⟨hk1,
      by rw [length_slice w hr.i_pos (by omega) (by have := hr.j_le_length; omega)]; omega,
      fun t ht => ?_⟩
    rw [length_slice w hr.i_pos (by omega) (by have := hr.j_le_length; omega)] at ht
    rw [getElem_slice w hr.i_pos (by omega) (by have := hr.j_le_length; omega)
        (by rw [length_slice w hr.i_pos (by omega) (by have := hr.j_le_length; omega)]; omega),
      getElem_slice w hr.i_pos (by omega) (by have := hr.j_le_length; omega)
        (by rw [length_slice w hr.i_pos (by omega) (by have := hr.j_le_length; omega)]; omega)]
    have h1 : w[r.i - 1 + t]'(by have := hr.j_le_length; omega) =
        w[r.i - 1 + (t % r.p)]'(by have := hr.j_le_length; have := Nat.mod_lt t hp1; omega) := by
      have hpm := hr.hasPeriod.getElem_eq_of_mod_eq
        (a := t) (b := t % r.p)
        (by rw [length_slice w hr.i_pos hr.i_le_j hr.j_le_length]; omega)
        (by rw [length_slice w hr.i_pos hr.i_le_j hr.j_le_length]; have := Nat.mod_lt t hp1; omega)
        (by simp)
      rwa [getElem_slice w hr.i_pos hr.i_le_j hr.j_le_length,
        getElem_slice w hr.i_pos hr.i_le_j hr.j_le_length] at hpm
    have h2 : w[r.i - 1 + (t + k)]'(by have := hr.i_pos; have := hr.j_le_length; omega) =
        w[r.i - 1 + ((t + k) % r.p)]'(by
          have := hr.i_pos; have := hr.j_le_length; have := Nat.mod_lt (t + k) hp1; omega) := by
      have hpm := hr.hasPeriod.getElem_eq_of_mod_eq
        (a := t + k) (b := (t + k) % r.p)
        (by rw [length_slice w hr.i_pos hr.i_le_j hr.j_le_length]; omega)
        (by rw [length_slice w hr.i_pos hr.i_le_j hr.j_le_length]
            have := Nat.mod_lt (t + k) hp1; omega)
        (by simp)
      rwa [getElem_slice w hr.i_pos hr.i_le_j hr.j_le_length,
        getElem_slice w hr.i_pos hr.i_le_j hr.j_le_length] at hpm
    rw [h1, h2]
    have hrot_get :
        ((slice w r.i (r.i + r.p - 1)).rotate k)[t % r.p]'(by
          rw [List.length_rotate, hlenx]; exact Nat.mod_lt t hp1) =
        (slice w r.i (r.i + r.p - 1))[t % r.p]'(by rw [hlenx]; exact Nat.mod_lt t hp1) := by
      simp only [heq]
    rw [List.getElem_rotate,
      getElem_slice w hr.i_pos (by omega) (by have := hr.j_le_length; omega),
      getElem_slice w hr.i_pos (by omega) (by have := hr.j_le_length; omega)] at hrot_get
    have hmod_eq : (t % r.p + k) % (slice w r.i (r.i + r.p - 1)).length = (t + k) % r.p := by
      rw [hlenx, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    convert hrot_get.symm using 2
    omega
  have hper_2p_p : HasPeriod (slice w r.i (r.i + 2 * r.p - 1)) r.p :=
    hr.hasPeriod.slice_sub hr.i_pos hr.i_le_j hr.j_le_length le_rfl (by omega) (by omega) (by omega)
  have hper_g : HasPeriod (slice w r.i (r.i + 2 * r.p - 1)) (Nat.gcd k r.p) :=
    weak_periodicity_lemma hper_2p_k hper_2p_p
      (by rw [length_slice w hr.i_pos (by omega) (by have := hr.j_le_length; omega)]; omega)
  set g := Nat.gcd k r.p
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_right k hp1
  have hg_lt : g < r.p := lt_of_le_of_lt (Nat.gcd_le_left r.p hk1) hkp
  have hsub : HasPeriod (slice (slice w r.i r.j) 1 (1 + r.p - 1)) g := by
    rw [slice_slice w hr.i_pos hr.i_le_j hr.j_le_length le_rfl (by omega) (by omega)]
    have h1 : r.i + 1 - 1 = r.i := by omega
    have h2 : r.i + (1 + r.p - 1) - 1 = r.i + r.p - 1 := by omega
    rw [h1, h2]
    exact hper_g.slice_sub hr.i_pos (by omega) (by have := hr.j_le_length; omega)
      le_rfl (by omega) (by omega) (by omega)
  have hrun_g := hasPeriod_of_divisor_on_subinterval hr.hasPeriod hg1 (Nat.gcd_dvd_right k r.p)
    le_rfl (by rw [length_slice w hr.i_pos hr.i_le_j hr.j_le_length]; omega) hsub
  have hmin := hr.smallestPeriod.min g hrun_g
  omega

/-- Two runs of `w` with the same period `p` overlapping on a block of length `p` are equal. -/
theorem run_eq_of_same_period_overlap {α : Type*} {w : List α} {r₁ r₂ : Run}
    (hr₁ : IsRun w r₁) (hr₂ : IsRun w r₂) (hp : r₁.p = r₂.p)
    {b : ℕ} (hb₁ : r₁.i ≤ b) (hb₁' : b + r₁.p - 1 ≤ r₁.j)
    (hb₂ : r₂.i ≤ b) (hb₂' : b + r₂.p - 1 ≤ r₂.j) :
    r₁ = r₂ := by
  set p := r₁.p
  have hp1 : 1 ≤ p := hr₁.period_pos
  have hmin1 : 1 ≤ min r₁.i r₂.i := le_min hr₁.i_pos hr₂.i_pos
  have hminmax : min r₁.i r₂.i ≤ max r₁.j r₂.j :=
    (min_le_left _ _).trans (hr₁.i_le_j.trans (le_max_left _ _))
  have hmaxl : max r₁.j r₂.j ≤ w.length := max_le hr₁.j_le_length hr₂.j_le_length
  have hper_union : HasPeriod (slice w (min r₁.i r₂.i) (max r₁.j r₂.j)) p := by
    refine ⟨hp1, by rw [length_slice w hmin1 hminmax hmaxl]; omega, fun t ht => ?_⟩
    rw [length_slice w hmin1 hminmax hmaxl] at ht
    rw [getElem_slice w hmin1 hminmax hmaxl (by rw [length_slice w hmin1 hminmax hmaxl]; omega),
      getElem_slice w hmin1 hminmax hmaxl (by rw [length_slice w hmin1 hminmax hmaxl]; omega)]
    set pos := min r₁.i r₂.i + t
    by_cases hpos_lt : pos < b
    · rcases le_total r₁.i r₂.i with hle | hle
      · have hpe := hr₁.period_eq_at (t := pos) (by omega) (by omega)
        convert hpe using 2 <;> omega
      · have hpe := hr₂.period_eq_at (t := pos) (by omega) (by omega)
        convert hpe using 2 <;> omega
    · rcases le_total r₁.j r₂.j with hle | hle
      · have hpe := hr₂.period_eq_at (t := pos) (by omega) (by omega)
        convert hpe using 2 <;> omega
      · have hpe := hr₁.period_eq_at (t := pos) (by omega) (by omega)
        convert hpe using 2 <;> omega
  have hi_eq : r₁.i = r₂.i := by
    rcases lt_trichotomy r₁.i r₂.i with hlt | heq | hgt
    · exfalso
      have hrm := hr₂.left_maximal (by have := hr₁.i_pos; omega)
      have hpe := hper_union.isPeriod (r₂.i - 1 - min r₁.i r₂.i)
        (by rw [length_slice w hmin1 hminmax hmaxl]; omega)
      rw [getElem_slice w hmin1 hminmax hmaxl, getElem_slice w hmin1 hminmax hmaxl] at hpe
      apply hrm
      convert hpe using 2 <;> omega
    · exact heq
    · exfalso
      have hrm := hr₁.left_maximal (by have := hr₂.i_pos; omega)
      have hpe := hper_union.isPeriod (r₁.i - 1 - min r₁.i r₂.i)
        (by rw [length_slice w hmin1 hminmax hmaxl]; omega)
      rw [getElem_slice w hmin1 hminmax hmaxl, getElem_slice w hmin1 hminmax hmaxl] at hpe
      apply hrm
      convert hpe using 2 <;> omega
  have hj_eq : r₁.j = r₂.j := by
    rcases lt_trichotomy r₁.j r₂.j with hlt | heq | hgt
    · exfalso
      have hrm := hr₁.right_maximal (by have := hr₂.j_le_length; omega)
      have hpe := hper_union.isPeriod (r₁.j + 1 - p - min r₁.i r₂.i)
        (by rw [length_slice w hmin1 hminmax hmaxl]; omega)
      rw [getElem_slice w hmin1 hminmax hmaxl, getElem_slice w hmin1 hminmax hmaxl] at hpe
      apply hrm
      symm
      convert hpe using 2 <;> omega
    · exact heq
    · exfalso
      have hrm := hr₂.right_maximal (by have := hr₁.j_le_length; omega)
      have hpe := hper_union.isPeriod (r₂.j + 1 - p - min r₁.i r₂.i)
        (by rw [length_slice w hmin1 hminmax hmaxl]; omega)
      rw [getElem_slice w hmin1 hminmax hmaxl, getElem_slice w hmin1 hminmax hmaxl] at hpe
      apply hrm
      symm
      convert hpe using 2 <;> omega
  exact Run.ext hi_eq hj_eq hp

private theorem card_runs_lt_nat {w : List ℕ} (hw : 0 < w.length) :
    (runs w).card < w.length := by
  classical
  let ltOf : Bool → ℕ → ℕ → Prop := fun dir a b => if dir then a < b else b < a
  have hirr : ∀ dir a, ¬ ltOf dir a a := by
    intro dir a; cases dir <;> simp [ltOf]
  have htrans : ∀ dir a b c, ltOf dir a b → ltOf dir b c → ltOf dir a c := by
    intro dir a b c; cases dir <;> simp only [ltOf, ↓reduceIte, Bool.false_eq_true] <;> omega
  have htri : ∀ dir a b, ltOf dir a b ∨ a = b ∨ ltOf dir b a := by
    intro dir a b; cases dir <;> simp only [ltOf, ↓reduceIte, Bool.false_eq_true] <;> omega
  have hex_root : ∀ r (hr_mem : r ∈ runs w), ∃ (dir : Bool) (b : ℕ),
      r.i < b ∧ b + r.p - 1 ≤ r.j ∧
      (∀ (hj : r.j < w.length),
        ltOf dir (w[r.j]'hj) (w[r.j - r.p]'(by
          have := (mem_runs_iff.mp hr_mem).j_le_length; omega))) ∧
      IsLyndonBy (ltOf dir) (slice w b (b + r.p - 1)) ∧
      (∀ e, b + r.p ≤ e → e ≤ w.length → ¬ IsLyndonBy (ltOf dir) (slice w b e)) := by
    intro r hr_mem
    have hr := mem_runs_iff.mp hr_mem
    have hp1 : 1 ≤ r.p := hr.period_pos
    have h2p := hr.two_mul_p_le
    let dir : Bool :=
      if hj : r.j < w.length then
        decide (w[r.j]'hj < w[r.j - r.p]'(by omega))
      else true
    have hdir_lt : ∀ (hj : r.j < w.length),
        ltOf dir (w[r.j]'hj) (w[r.j - r.p]'(by omega)) := by
      intro hj
      have hne := hr.right_maximal hj
      dsimp only [dir]
      simp only [hj, ↓reduceDIte]
      by_cases hlt : w[r.j]'hj < w[r.j - r.p]'(by omega)
      · simp [ltOf, hlt]
      · have hgt : w[r.j - r.p]'(by omega) < w[r.j]'hj := by omega
        simp [ltOf, hlt, hgt]
    have hlenx : (slice w r.i (r.i + r.p - 1)).length = r.p := by
      rw [length_slice w hr.i_pos (by omega) (by have := hr.j_le_length; omega)]; omega
    obtain ⟨k, hkl, hlyn⟩ := lex_min_rotation_isLyndon (hirr dir) (htrans dir) (htri dir)
      (by omega : 1 ≤ (slice w r.i (r.i + r.p - 1)).length)
      (fun k hk1 hkl => run_root_primitive hr k hk1 (hlenx ▸ hkl))
    rw [hlenx] at hkl
    set b := if k = 0 then r.i + r.p else r.i + k
    have hb_gt : r.i < b := by dsimp only [b]; split_ifs <;> omega
    have hb_le : b + r.p - 1 ≤ r.j := by dsimp only [b]; split_ifs <;> omega
    have hslice_eq : slice w b (b + r.p - 1) = (slice w r.i (r.i + r.p - 1)).rotate k := by
      refine List.ext_getElem ?_ fun t ht₁ ht₂ => ?_
      · rw [length_slice w (by have := hr.i_pos; omega) (by omega)
          (by have := hr.j_le_length; omega), List.length_rotate, hlenx]; omega
      · rw [getElem_slice w (by have := hr.i_pos; omega) (by omega)
          (by have := hr.j_le_length; omega) ht₁, List.getElem_rotate,
          getElem_slice w hr.i_pos (by omega) (by have := hr.j_le_length; omega)]
        have ht_lt : t < r.p := by
          rw [length_slice w (by have := hr.i_pos; omega) (by omega)
            (by have := hr.j_le_length; omega)] at ht₁; omega
        have hmod : (b - r.i + t) % r.p = (t + k) % r.p := by
          dsimp only [b]
          split_ifs with hk0
          · subst hk0
            rw [show r.i + r.p - r.i + t = t + r.p by omega, Nat.add_mod_right, Nat.add_zero]
          · congr 1; omega
        have hpm := hr.hasPeriod.getElem_eq_of_mod_eq
          (a := b - r.i + t) (b := (t + k) % r.p)
          (by rw [length_slice w hr.i_pos hr.i_le_j hr.j_le_length]; omega)
          (by rw [length_slice w hr.i_pos hr.i_le_j hr.j_le_length]
              have := Nat.mod_lt (t + k) hp1; omega)
          (by rw [hmod, Nat.mod_mod])
        rw [getElem_slice w hr.i_pos hr.i_le_j hr.j_le_length,
          getElem_slice w hr.i_pos hr.i_le_j hr.j_le_length] at hpm
        convert hpm using 2
        · have := hr.i_pos; omega
        · rw [hlenx]
    refine ⟨dir, b, hb_gt, hb_le, hdir_lt, hslice_eq.symm ▸ hlyn, fun e he_ge he_le hlyn_e => ?_⟩
    have hb1 : 1 ≤ b := by have := hr.i_pos; omega
    by_cases he_j : e ≤ r.j
    · set len := e + 1 - (b + r.p)
      have hlen1 : 1 ≤ len := by omega
      have hlen_lt : len < (slice w b e).length := by
        rw [length_slice w hb1 (by omega) he_le]; omega
      apply isLyndonBy_no_border (hirr dir) (htrans dir) hlyn_e hlen1 hlen_lt
      refine List.ext_getElem ?_ fun t ht₁ ht₂ => ?_
      · rw [List.length_take, List.length_drop, length_slice w hb1 (by omega) he_le]; omega
      · simp only [List.getElem_take, List.getElem_drop]
        rw [getElem_slice w hb1 (by omega) he_le, getElem_slice w hb1 (by omega) he_le]
        rw [List.length_take, length_slice w hb1 (by omega) he_le] at ht₁
        have hsub : (slice w b e).length - len = r.p := by
          rw [length_slice w hb1 (by omega) he_le]; omega
        have hpe := hr.period_eq_at (t := b + t) (by omega) (by omega)
        convert hpe using 2 <;> omega
    · have hj_lt : r.j < w.length := by omega
      have hlex_suf : List.Lex (ltOf dir) (slice w b e) ((slice w b e).drop r.p) :=
        hlyn_e.2 r.p hp1 (by rw [length_slice w hb1 (by omega) he_le]; omega)
      set t₀ := r.j + 1 - (b + r.p)
      have hlex_rev : List.Lex (ltOf dir) ((slice w b e).drop r.p) (slice w b e) := by
        refine lex_of_first_diff (t := t₀)
          (by rw [List.length_drop, length_slice w hb1 (by omega) he_le]; omega)
          (by rw [length_slice w hb1 (by omega) he_le]; omega)
          (fun t ht => ?_) ?_
        · simp only [List.getElem_drop]
          rw [getElem_slice w hb1 (by omega) he_le, getElem_slice w hb1 (by omega) he_le]
          symm
          have hpe := hr.period_eq_at (t := b + t) (by omega) (by omega)
          convert hpe using 2 <;> omega
        · simp only [List.getElem_drop]
          rw [getElem_slice w hb1 (by omega) he_le, getElem_slice w hb1 (by omega) he_le]
          have h1 : b - 1 + (r.p + t₀) = r.j := by omega
          have h2 : b - 1 + t₀ = r.j - r.p := by omega
          convert hdir_lt hj_lt using 2
      exact lex_irrefl (hirr dir) _ (lex_trans (htrans dir) hlex_suf hlex_rev)
  let chosenB : ∀ r ∈ runs w, ℕ := fun r hr => (hex_root r hr).choose_spec.choose
  have hchosen_spec : ∀ (r : Run) (hr : r ∈ runs w),
      let dir := (hex_root r hr).choose
      let b := chosenB r hr
      r.i < b ∧ b + r.p - 1 ≤ r.j ∧
      IsLyndonBy (ltOf dir) (slice w b (b + r.p - 1)) ∧
      (∀ e, b + r.p ≤ e → e ≤ w.length → ¬ IsLyndonBy (ltOf dir) (slice w b e)) := by
    intro r hr
    have hs := (hex_root r hr).choose_spec.choose_spec
    exact ⟨hs.1, hs.2.1, hs.2.2.2.1, hs.2.2.2.2⟩
  have hcard_le : (runs w).card ≤ (Finset.Icc 2 w.length).card := by
    refine Finset.card_le_card_of_injOn
      (fun r => if hr : r ∈ runs w then chosenB r hr else 0) ?_ ?_
    · intro r hr
      rw [mem_coe] at hr
      simp only [hr, ↓reduceDIte, mem_coe, mem_Icc]
      have hspec := hchosen_spec r hr
      have hrun := mem_runs_iff.mp hr
      have := hspec.1
      have := hspec.2.1
      have := hrun.i_pos
      have := hrun.j_le_length
      have := hrun.period_pos
      omega
    · intro r₁ hr₁ r₂ hr₂ heq
      rw [mem_coe] at hr₁ hr₂
      simp only [hr₁, hr₂, ↓reduceDIte] at heq
      set dir₁ := (hex_root r₁ hr₁).choose
      set dir₂ := (hex_root r₂ hr₂).choose
      set b := chosenB r₁ hr₁
      have h1 := hchosen_spec r₁ hr₁
      have h2 := hchosen_spec r₂ hr₂
      rw [← heq] at h2
      rcases h1 with ⟨h1_ib, h1_bj, h1_lyn, h1_max⟩
      rcases h2 with ⟨h2_ib, h2_bj, h2_lyn, h2_max⟩
      change r₁.i < b at h1_ib
      change b + r₁.p - 1 ≤ r₁.j at h1_bj
      change IsLyndonBy (ltOf dir₁) (slice w b (b + r₁.p - 1)) at h1_lyn
      change ∀ e, b + r₁.p ≤ e → e ≤ w.length → ¬ IsLyndonBy (ltOf dir₁) (slice w b e) at h1_max
      change r₂.i < b at h2_ib
      change b + r₂.p - 1 ≤ r₂.j at h2_bj
      change IsLyndonBy (ltOf dir₂) (slice w b (b + r₂.p - 1)) at h2_lyn
      change ∀ e, b + r₂.p ≤ e → e ≤ w.length → ¬ IsLyndonBy (ltOf dir₂) (slice w b e) at h2_max
      have hrun₁ := mem_runs_iff.mp hr₁
      have hrun₂ := mem_runs_iff.mp hr₂
      have hp₁ := hrun₁.period_pos
      have hp₂ := hrun₂.period_pos
      have hb2 : 2 ≤ b := by have := hrun₁.i_pos; omega
      by_cases hdir : dir₁ = dir₂
      · have hp_eq : r₁.p = r₂.p := by
          rcases lt_trichotomy r₁.p r₂.p with hlt | hpeq | hgt
          · exfalso
            have hlyn₂ : IsLyndonBy (ltOf dir₁) (slice w b (b + r₂.p - 1)) := hdir ▸ h2_lyn
            exact h1_max (b + r₂.p - 1) (by omega) (by have := hrun₂.j_le_length; omega) hlyn₂
          · exact hpeq
          · exfalso
            have hlyn₁ : IsLyndonBy (ltOf dir₂) (slice w b (b + r₁.p - 1)) := hdir ▸ h1_lyn
            exact h2_max (b + r₁.p - 1) (by omega) (by have := hrun₁.j_le_length; omega) hlyn₁
        exact run_eq_of_same_period_overlap hrun₁ hrun₂ hp_eq h1_ib.le h1_bj h2_ib.le h2_bj
      · by_cases hp1_one : r₁.p = 1
        · by_cases hp2_one : r₂.p = 1
          · exact run_eq_of_same_period_overlap hrun₁ hrun₂ (by omega)
              h1_ib.le h1_bj h2_ib.le h2_bj
          · exfalso
            have heq_prev : w[b - 2]'(by have := hrun₁.i_pos; have := hrun₁.j_le_length; omega) =
                w[b - 1]'(by have := hrun₁.i_pos; have := hrun₁.j_le_length; omega) := by
              have hpe := hrun₁.period_eq_at (t := b - 1) (by omega) (by omega)
              convert hpe using 2; omega
            have heq_last : w[b - 2]'(by have := hrun₂.i_pos; have := hrun₂.j_le_length; omega) =
                w[b - 2 + r₂.p]'(by have := hrun₂.i_pos; have := hrun₂.j_le_length; omega) := by
              have hpe := hrun₂.period_eq_at (t := b - 1) (by omega) (by omega)
              convert hpe using 2
            have hlen₂ : (slice w b (b + r₂.p - 1)).length = r₂.p := by
              rw [length_slice w (by have := hrun₂.i_pos; omega) (by omega)
                (by have := hrun₂.j_le_length; omega)]; omega
            apply isLyndonBy_no_border (hirr dir₂) (htrans dir₂) h2_lyn le_rfl (by omega)
            refine List.ext_getElem (by simp [List.length_take, List.length_drop, hlen₂]; omega)
              fun t ht₁ ht₂ => ?_
            simp only [List.length_take, hlen₂] at ht₁
            have ht0 : t = 0 := by omega
            subst ht0
            simp only [List.getElem_take, List.getElem_drop, hlen₂]
            rw [getElem_slice w (by have := hrun₂.i_pos; omega) (by omega)
                (by have := hrun₂.j_le_length; omega),
              getElem_slice w (by have := hrun₂.i_pos; omega) (by omega)
                (by have := hrun₂.j_le_length; omega)]
            simp only [Nat.add_zero]
            rw [← heq_prev]
            convert heq_last using 2
            omega
        · by_cases hp2_one : r₂.p = 1
          · exfalso
            have heq_prev : w[b - 2]'(by have := hrun₂.i_pos; have := hrun₂.j_le_length; omega) =
                w[b - 1]'(by have := hrun₂.i_pos; have := hrun₂.j_le_length; omega) := by
              have hpe := hrun₂.period_eq_at (t := b - 1) (by omega) (by omega)
              convert hpe using 2; omega
            have heq_last : w[b - 2]'(by have := hrun₁.i_pos; have := hrun₁.j_le_length; omega) =
                w[b - 2 + r₁.p]'(by have := hrun₁.i_pos; have := hrun₁.j_le_length; omega) := by
              have hpe := hrun₁.period_eq_at (t := b - 1) (by omega) (by omega)
              convert hpe using 2
            have hlen₁ : (slice w b (b + r₁.p - 1)).length = r₁.p := by
              rw [length_slice w (by have := hrun₁.i_pos; omega) (by omega)
                (by have := hrun₁.j_le_length; omega)]; omega
            apply isLyndonBy_no_border (hirr dir₁) (htrans dir₁) h1_lyn le_rfl (by omega)
            refine List.ext_getElem (by simp [List.length_take, List.length_drop, hlen₁]; omega)
              fun t ht₁ ht₂ => ?_
            simp only [List.length_take, hlen₁] at ht₁
            have ht0 : t = 0 := by omega
            subst ht0
            simp only [List.getElem_take, List.getElem_drop, hlen₁]
            rw [getElem_slice w (by have := hrun₁.i_pos; omega) (by omega)
                (by have := hrun₁.j_le_length; omega),
              getElem_slice w (by have := hrun₁.i_pos; omega) (by omega)
                (by have := hrun₁.j_le_length; omega)]
            simp only [Nat.add_zero]
            rw [← heq_prev]
            convert heq_last using 2
            omega
          · exfalso
            have hlen₁ : (slice w b (b + r₁.p - 1)).length = r₁.p := by
              rw [length_slice w (by have := hrun₁.i_pos; omega) (by omega)
                (by have := hrun₁.j_le_length; omega)]; omega
            have hlen₂ : (slice w b (b + r₂.p - 1)).length = r₂.p := by
              rw [length_slice w (by have := hrun₂.i_pos; omega) (by omega)
                (by have := hrun₂.j_le_length; omega)]; omega
            obtain ⟨c₁, hc₁, hc₁1, hprev₁, hlt₁⟩ :=
              isLyndonBy_first_diff_lt (hirr dir₁) (htrans dir₁) h1_lyn (by omega)
            obtain ⟨c₂, hc₂, hc₂1, hprev₂, hlt₂⟩ :=
              isLyndonBy_first_diff_lt (hirr dir₂) (htrans dir₂) h2_lyn (by omega)
            have hget₁ : ∀ j, (hj : j < r₁.p) →
                (slice w b (b + r₁.p - 1))[j]'(by omega) =
                  w[b - 1 + j]'(by have := hrun₁.i_pos; have := hrun₁.j_le_length; omega) :=
              fun j hj => getElem_slice w (by have := hrun₁.i_pos; omega) (by omega)
                (by have := hrun₁.j_le_length; omega) (by omega)
            have hget₂ : ∀ j, (hj : j < r₂.p) →
                (slice w b (b + r₂.p - 1))[j]'(by omega) =
                  w[b - 1 + j]'(by have := hrun₂.i_pos; have := hrun₂.j_le_length; omega) :=
              fun j hj => getElem_slice w (by have := hrun₂.i_pos; omega) (by omega)
                (by have := hrun₂.j_le_length; omega) (by omega)
            have hc_eq : c₁ = c₂ := by
              rcases lt_trichotomy c₁ c₂ with hlt | heq' | hgt
              · exfalso
                have heq0 := hprev₂ c₁ hlt
                rw [hget₂ c₁ (by omega), hget₂ 0 (by omega)] at heq0
                rw [hget₁ c₁ (by omega), hget₁ 0 (by omega)] at hlt₁
                rw [heq0] at hlt₁
                exact hirr dir₁ _ hlt₁
              · exact heq'
              · exfalso
                have heq0 := hprev₁ c₂ hgt
                rw [hget₁ c₂ (by omega), hget₁ 0 (by omega)] at heq0
                rw [hget₂ c₂ (by omega), hget₂ 0 (by omega)] at hlt₂
                rw [heq0] at hlt₂
                exact hirr dir₂ _ hlt₂
            subst hc_eq
            rw [hget₁ c₁ (by omega), hget₁ 0 (by omega)] at hlt₁
            rw [hget₂ c₁ (by omega), hget₂ 0 (by omega)] at hlt₂
            rcases Bool.eq_false_or_eq_true dir₁ with hd₁ | hd₁ <;>
              rcases Bool.eq_false_or_eq_true dir₂ with hd₂ | hd₂
            · exact hdir (hd₁.trans hd₂.symm)
            · simp only [hd₁, hd₂, ltOf, ↓reduceIte, Bool.false_eq_true] at hlt₁ hlt₂; omega
            · simp only [hd₁, hd₂, ltOf, ↓reduceIte, Bool.false_eq_true] at hlt₁ hlt₂; omega
            · exact hdir (hd₁.trans hd₂.symm)
  rw [Nat.card_Icc] at hcard_le
  omega

/-- **The Runs Theorem** (`theo:runs_theorem`, Bannai et al. 2017, `main.tex:334-336`):
for every non-empty string `w` of length `n`, `|Runs(w)| < n`. -/
theorem card_runs_lt {α : Type*} [DecidableEq α] {w : List α} (hw : 0 < w.length) :
    (runs w).card < w.length := by
  let w' : List ℕ := w.map (fun a => w.idxOf a)
  have hlen : w.length = w'.length := by simp [w']
  have hrel : ∀ (i j : ℕ) (hi : i < w.length) (hj : j < w.length),
      w[i]'hi = w[j]'hj ↔ w'[i]'(hlen ▸ hi) = w'[j]'(hlen ▸ hj) := by
    intro i j hi hj
    simp only [w', List.getElem_map]
    exact (List.idxOf_inj (List.getElem_mem hi)).symm
  have hruns_eq : runs w = runs w' := by
    ext r
    simp only [mem_runs_iff]
    exact isRun_iff_of_eq_rel hlen hrel r
  rw [hruns_eq, hlen]
  exact card_runs_lt_nat (hlen ▸ hw)

/-- Totalized form `|Runs(w)| ≤ |w|` valid for all strings including the empty string. -/
theorem card_runs_le {α : Type*} [DecidableEq α] (w : List α) :
    (runs w).card ≤ w.length := by
  by_cases hw : 0 < w.length
  · exact (card_runs_lt hw).le
  · have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hw0
    have hempty : runs ([] : List α) = ∅ := by
      ext r
      simp only [mem_runs_iff, isRun_iff, List.length_nil, notMem_empty, iff_false]
      omega
    rw [hempty, card_empty]
    exact Nat.zero_le _

end Papers.arxiv_2506_22728
