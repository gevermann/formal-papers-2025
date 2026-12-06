module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vsevolod Lev, Máté Matolcsi, Péter Pál Pach,
   Dániel Varga, "On the density of Kravitz sets", arXiv:2510.16522,
   https://arxiv.org/abs/2510.16522. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16522.Basic
public import Mathlib.Data.Int.Interval

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2510_16522.LinearProgram

/-!
# Combinatorial Proof of the 2/7 Density Bound

This module formalizes Section 3 of *On the density of Kravitz sets* (`arXiv:2510.16522`):

1. **Local extremal parameters**: We define the modular local maximum `localMaxMod`
   ($\Delta_{d,n}(Y)$), prove its translation invariance (`localMaxMod_vadd`), the averaging
   inequality `#A * #Y ≤ n * localMaxMod d Y` (`card_mul_card_le_card_mul_localMaxMod`,
   `density_le_localMaxMod_div`), and the subset characterization (`localMaxMod_eq_sSup_subset`).
2. **Integer analogue and bridge**: We define `kravitzSumsetInt` and `localMaxInt`
   ($\Delta_{d,0}(Y)$), prove the injection bridge `localMaxMod_image_cast_le_localMaxInt`, and
   specialize it to intervals `[0, m]` in `ZMod n` (`injOn_cast_Icc_zero`).
3. **Exact value $\Delta_{6,0}([0, 41]) = 12$ and Theorem 1**: Using the mod-3 residue
   decomposition from Section 3 together with the periodic mod-7 witness
   `{0, 2, 7, 9, 14, 16, 21, 23, 28, 30, 35, 37}`, we prove `localMaxInt_six_Icc_41`
   (`Δ_{6,0}([0, 41]) = 12`), deduce `main_combinatorial_gt_41` for primes `p > 41`, combine with
   `main_lp` on `3 < p ≤ 41` to obtain `main_combinatorial`, and establish the periodic
   composite-modulus construction (`exists_avoidSet_of_dvd`).

## Main declarations

- `Papers.arxiv_2510_16522.localMaxMod`
- `Papers.arxiv_2510_16522.localMaxMod_vadd`
- `Papers.arxiv_2510_16522.card_mul_card_le_card_mul_localMaxMod`
- `Papers.arxiv_2510_16522.density_le_localMaxMod_div`
- `Papers.arxiv_2510_16522.localMaxMod_eq_sSup_subset`
- `Papers.arxiv_2510_16522.kravitzSumsetInt`
- `Papers.arxiv_2510_16522.localMaxInt`
- `Papers.arxiv_2510_16522.localMaxMod_image_cast_le_localMaxInt`
- `Papers.arxiv_2510_16522.localMaxInt_six_Icc_41`
- `Papers.arxiv_2510_16522.main_combinatorial_gt_41`
- `Papers.arxiv_2510_16522.main_combinatorial`
- `Papers.arxiv_2510_16522.localMaxInt42Conjecture`
- `Papers.arxiv_2510_16522.density_le_three_elevenths_of_localMaxInt_42`
- `Papers.arxiv_2510_16522.exists_avoidSet_of_dvd`

## Source correspondence

- `main.tex:303-315` (Section 3, Eq. (7)): `localMaxMod`, `localMaxMod_vadd`,
  `card_mul_card_le_card_mul_localMaxMod`, `density_le_localMaxMod_div`,
  `localMaxMod_eq_sSup_subset`
- `main.tex:316-322`: `kravitzSumsetInt`, `localMaxInt`,
  `localMaxMod_image_cast_le_localMaxInt`, `density_le_localMaxInt_div`
- `main.tex:324-331`: `localMaxInt_six_Icc_41`, `main_combinatorial_gt_41`,
  `main_combinatorial_gt_41_real`, `main_combinatorial`, `main_combinatorial_real`
- `main.tex:339`: `localMaxInt42Conjecture`, `density_le_three_elevenths_of_localMaxInt_42`
- `main.tex:341`: `exists_avoidSet_of_dvd`

## Formalization Notes

- `main.tex:341` (`exists_avoidSet_of_dvd`): the text writes that density `(q + 1) / 4` can be
  achieved in `ZMod m` for `q ∣ m` (`q ≡ 3 (mod 4)`), omitting `q` in the denominator; at
  `q = 7, m = 21`, `density A ≤ 1 < (7 + 1) / 4` (`erratum_composite_density_counterexample`).
  `exists_avoidSet_of_dvd` proves the intended density `(q + 1) / (4 * q)`.
-/

public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_2510_16522

/-! ### 1. Modular and Integer Local Extremal Functions -/

section LocalExtremal

/-- The modular local maximum `\Delta_{d,n}(Y)`: the maximum size of `A ∩ Y` over subsets
`A ⊆ ZMod n` avoiding `d ∈ A + A - 2A`. -/
@[expose, nolint defsWithUnderscore] noncomputable def localMaxMod {n : ℕ} (d : ZMod n)
    (Y : Finset (ZMod n)) : ℕ :=
  sSup { k : ℕ | ∃ A : Finset (ZMod n), d ∉ kravitzSumset A ∧ #(A ∩ Y) = k }

/-- Definitional unfolding of `localMaxMod`. -/
theorem localMaxMod_def {n : ℕ} (d : ZMod n) (Y : Finset (ZMod n)) :
    localMaxMod d Y =
      sSup { k : ℕ | ∃ A : Finset (ZMod n), d ∉ kravitzSumset A ∧ #(A ∩ Y) = k } :=
  rfl

private lemma localMaxModSet_bddAbove {n : ℕ} (d : ZMod n) (Y : Finset (ZMod n)) :
    BddAbove { k : ℕ | ∃ A : Finset (ZMod n), d ∉ kravitzSumset A ∧ #(A ∩ Y) = k } :=
  ⟨#Y, fun _ ⟨_, _, hk⟩ ↦ hk ▸ Finset.card_le_card Finset.inter_subset_right⟩

private lemma localMaxModSet_nonempty {n : ℕ} (d : ZMod n) (Y : Finset (ZMod n)) :
    { k : ℕ | ∃ A : Finset (ZMod n), d ∉ kravitzSumset A ∧ #(A ∩ Y) = k }.Nonempty :=
  ⟨0, ∅, by simp [kravitzSumset_def], by simp⟩

theorem card_inter_le_localMaxMod {n : ℕ} {d : ZMod n} {A Y : Finset (ZMod n)}
    (hd : d ∉ kravitzSumset A) :
    #(A ∩ Y) ≤ localMaxMod d Y :=
  le_csSup (localMaxModSet_bddAbove d Y) ⟨A, hd, rfl⟩

theorem localMaxMod_le {n : ℕ} {d : ZMod n} {Y : Finset (ZMod n)} {M : ℕ}
    (hM : ∀ A : Finset (ZMod n), d ∉ kravitzSumset A → #(A ∩ Y) ≤ M) :
    localMaxMod d Y ≤ M :=
  csSup_le (localMaxModSet_nonempty d Y) fun _ ⟨A, hd, hk⟩ ↦ hk ▸ hM A hd

/-- Translation invariance (`main.tex:305`): `\Delta_{d,n}(t + Y) = \Delta_{d,n}(Y)`. -/
@[simp]
theorem localMaxMod_vadd {n : ℕ} (d : ZMod n) (t : ZMod n) (Y : Finset (ZMod n)) :
    localMaxMod d (t +ᵥ Y) = localMaxMod d Y := by
  have hinter : ∀ (A : Finset (ZMod n)) (u : ZMod n),
      #(((-u) +ᵥ A) ∩ Y) = #(A ∩ (u +ᵥ Y)) := by
    intro A u
    have hshift : u +ᵥ (((-u) +ᵥ A) ∩ Y) = A ∩ (u +ᵥ Y) := by
      ext z
      simp only [Finset.mem_vadd_finset, Finset.mem_inter, vadd_eq_add]
      constructor
      · rintro ⟨w, ⟨⟨a, ha, hwa⟩, hwY⟩, rfl⟩
        refine ⟨?_, ⟨w, hwY, rfl⟩⟩
        have hza : u + w = a := by linear_combination -hwa
        exact hza ▸ ha
      · rintro ⟨hzA, ⟨y, hy, rfl⟩⟩
        refine ⟨y, ⟨⟨u + y, hzA, by ring⟩, hy⟩, rfl⟩
    rw [← hshift, Finset.card_vadd_finset]
  refine le_antisymm ?_ ?_
  · refine localMaxMod_le fun A hd ↦ ?_
    rw [← hinter A t]
    exact card_inter_le_localMaxMod (by simpa [kravitzSumset_vadd] using hd)
  · refine localMaxMod_le fun A hd ↦ ?_
    have hd' : d ∉ kravitzSumset (t +ᵥ A) := by simpa [kravitzSumset_vadd] using hd
    have hle := card_inter_le_localMaxMod (Y := t +ᵥ Y) hd'
    have heq : #(A ∩ Y) = #((t +ᵥ A) ∩ (t +ᵥ Y)) := by
      have := hinter (t +ᵥ A) t
      simpa [vadd_vadd] using this
    exact heq ▸ hle

/-- Averaging inequality (`main.tex:308`): if `d ∉ A + A - 2A`, then
`|A| * |Y| ≤ n * \Delta_{d,n}(Y)`. -/
theorem card_mul_card_le_card_mul_localMaxMod {n : ℕ} [NeZero n] {d : ZMod n}
    {A Y : Finset (ZMod n)} (hd : d ∉ kravitzSumset A) :
    #A * #Y ≤ n * localMaxMod d Y := by
  have hsum_eq : ∑ t : ZMod n, #(A ∩ (t +ᵥ Y)) = #A * #Y := by
    have hfilter : ∀ t : ZMod n,
        #(A ∩ (t +ᵥ Y)) = ∑ a ∈ A, if a ∈ t +ᵥ Y then 1 else 0 := by
      intro t
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_comm]
    simp_rw [hfilter]
    rw [Finset.sum_comm]
    calc
      ∑ a ∈ A, ∑ t : ZMod n, (if a ∈ t +ᵥ Y then 1 else 0)
          = ∑ a ∈ A, #((Finset.univ : Finset (ZMod n)).filter fun t ↦ a ∈ t +ᵥ Y) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            simp
      _ = ∑ a ∈ A, #Y := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            have heq : (Finset.univ.filter fun t : ZMod n ↦ a ∈ t +ᵥ Y) = a +ᵥ (-Y) := by
              ext t
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_vadd_finset,
                vadd_eq_add]
              constructor
              · rintro ⟨y, hy, rfl⟩
                exact ⟨-y, Finset.mem_neg.mpr ⟨y, hy, rfl⟩, by ring⟩
              · rintro ⟨z, hz, rfl⟩
                rw [Finset.mem_neg] at hz
                rcases hz with ⟨y, hy, rfl⟩
                exact ⟨y, hy, by ring⟩
            rw [heq, Finset.card_vadd_finset, Finset.card_neg]
      _ = #A * #Y := by simp
  have hsum_le : ∑ t : ZMod n, #(A ∩ (t +ᵥ Y)) ≤ n * localMaxMod d Y := by
    calc
      ∑ t : ZMod n, #(A ∩ (t +ᵥ Y))
          ≤ ∑ _ : ZMod n, localMaxMod d Y := by
            refine Finset.sum_le_sum fun t _ ↦ ?_
            rw [← localMaxMod_vadd d t Y]
            exact card_inter_le_localMaxMod hd
      _ = n * localMaxMod d Y := by simp [ZMod.card]
  omega

/-- Density bound (Eq. (7), `main.tex:310`): if `Y.Nonempty` and `d ∉ A + A - 2A`, then
`\delta(A) ≤ \Delta_{d,n}(Y) / |Y|`. -/
theorem density_le_localMaxMod_div {n : ℕ} [NeZero n] {d : ZMod n} {A Y : Finset (ZMod n)}
    (hY : Y.Nonempty) (hd : d ∉ kravitzSumset A) :
    density A ≤ (localMaxMod d Y : ℝ) / #Y := by
  rw [density_def, div_le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos n))
    (Nat.cast_pos.mpr hY.card_pos)]
  have h := card_mul_card_le_card_mul_localMaxMod (Y := Y) hd
  rw [mul_comm n] at h
  exact_mod_cast h

/-- Alternative subset characterization (`main.tex:315`):
`\Delta_{d,n}(Y) = \max \{ |X| : X ⊆ Y, d ∉ X + X - 2X \}`. -/
theorem localMaxMod_eq_sSup_subset {n : ℕ} (d : ZMod n) (Y : Finset (ZMod n)) :
    localMaxMod d Y =
      sSup { k : ℕ | ∃ X : Finset (ZMod n), X ⊆ Y ∧ d ∉ kravitzSumset X ∧ #X = k } := by
  refine le_antisymm ?_ ?_
  · refine localMaxMod_le fun A hd ↦ ?_
    have hsub : A ∩ Y ⊆ Y := Finset.inter_subset_right
    have hdX : d ∉ kravitzSumset (A ∩ Y) := by
      intro hmem
      apply hd
      rw [mem_kravitzSumset] at hmem ⊢
      rcases hmem with ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, hEq⟩
      exact ⟨a₁, (Finset.mem_inter.mp ha₁).1, a₂, (Finset.mem_inter.mp ha₂).1,
        a₃, (Finset.mem_inter.mp ha₃).1, hEq⟩
    refine le_csSup ⟨#Y, fun _ ⟨X, hXY, _, hk⟩ ↦ hk ▸ Finset.card_le_card hXY⟩
      ⟨A ∩ Y, hsub, hdX, rfl⟩
  · refine csSup_le ⟨0, ∅, Finset.empty_subset Y, by simp [kravitzSumset_def], rfl⟩ ?_
    rintro k ⟨X, hXY, hdX, rfl⟩
    have hinter : X ∩ Y = X := Finset.inter_eq_left.mpr hXY
    simpa [hinter] using card_inter_le_localMaxMod (Y := Y) hdX

/-- The integer Kravitz sumset `X + X - 2 * X` for `X : Finset ℤ`. -/
@[expose, nolint defsWithUnderscore] def kravitzSumsetInt (X : Finset ℤ) : Finset ℤ :=
  X + X - X.image (2 * ·)

/-- Definitional unfolding of `kravitzSumsetInt`. -/
theorem kravitzSumsetInt_def (X : Finset ℤ) :
    kravitzSumsetInt X = X + X - X.image (2 * ·) :=
  rfl

@[simp]
theorem mem_kravitzSumsetInt {X : Finset ℤ} {x : ℤ} :
    x ∈ kravitzSumsetInt X ↔ ∃ a₁ ∈ X, ∃ a₂ ∈ X, ∃ a₃ ∈ X, a₁ + a₂ - 2 * a₃ = x := by
  rw [kravitzSumsetInt_def, Finset.mem_sub]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    rw [Finset.mem_add] at hu
    rcases hu with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
    rw [Finset.mem_image] at hv
    rcases hv with ⟨a₃, ha₃, rfl⟩
    exact ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, rfl⟩
  · rintro ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, rfl⟩
    exact ⟨a₁ + a₂, Finset.add_mem_add ha₁ ha₂, 2 * a₃,
      Finset.mem_image_of_mem _ ha₃, rfl⟩

/-- The integer local maximum `\Delta_{d,0}(Y)` (`main.tex:317`):
`\max \{ |X| : X ⊆ Y, d ∉ X + X - 2X \}`. -/
@[expose, nolint defsWithUnderscore] noncomputable def localMaxInt (d : ℤ) (Y : Finset ℤ) : ℕ :=
  sSup { k : ℕ | ∃ X : Finset ℤ, X ⊆ Y ∧ d ∉ kravitzSumsetInt X ∧ #X = k }

/-- Definitional unfolding of `localMaxInt`. -/
theorem localMaxInt_def (d : ℤ) (Y : Finset ℤ) :
    localMaxInt d Y =
      sSup { k : ℕ | ∃ X : Finset ℤ, X ⊆ Y ∧ d ∉ kravitzSumsetInt X ∧ #X = k } :=
  rfl

private lemma localMaxIntSet_bddAbove (d : ℤ) (Y : Finset ℤ) :
    BddAbove { k : ℕ | ∃ X : Finset ℤ, X ⊆ Y ∧ d ∉ kravitzSumsetInt X ∧ #X = k } :=
  ⟨#Y, fun _ ⟨_, hXY, _, hk⟩ ↦ hk ▸ Finset.card_le_card hXY⟩

private lemma localMaxIntSet_nonempty (d : ℤ) (Y : Finset ℤ) :
    { k : ℕ | ∃ X : Finset ℤ, X ⊆ Y ∧ d ∉ kravitzSumsetInt X ∧ #X = k }.Nonempty :=
  ⟨0, ∅, Finset.empty_subset Y, by simp [kravitzSumsetInt_def], rfl⟩

theorem card_le_localMaxInt {d : ℤ} {X Y : Finset ℤ} (hXY : X ⊆ Y)
    (hd : d ∉ kravitzSumsetInt X) :
    #X ≤ localMaxInt d Y :=
  le_csSup (localMaxIntSet_bddAbove d Y) ⟨X, hXY, hd, rfl⟩

theorem le_localMaxInt {d : ℤ} {X Y : Finset ℤ} {k : ℕ} (hk : k ≤ #X)
    (hXY : X ⊆ Y) (hd : d ∉ kravitzSumsetInt X) :
    k ≤ localMaxInt d Y :=
  hk.trans (card_le_localMaxInt hXY hd)

theorem localMaxInt_le {d : ℤ} {Y : Finset ℤ} {M : ℕ}
    (hM : ∀ X : Finset ℤ, X ⊆ Y → d ∉ kravitzSumsetInt X → #X ≤ M) :
    localMaxInt d Y ≤ M :=
  csSup_le (localMaxIntSet_nonempty d Y) fun _ ⟨X, hXY, hd, hk⟩ ↦ hk ▸ hM X hXY hd

/-- Bridge (`main.tex:319`): whenever `Y ⊆ ℤ` injects into `ZMod n`,
`\Delta_{d,n}(Y \bmod n) ≤ \Delta_{d,0}(Y)`. -/
theorem localMaxMod_image_cast_le_localMaxInt {n : ℕ} (d : ℤ) (Y : Finset ℤ)
    (hinj : Set.InjOn ((↑) : ℤ → ZMod n) Y) :
    localMaxMod (d : ZMod n) (Y.image ((↑) : ℤ → ZMod n)) ≤ localMaxInt d Y := by
  rw [localMaxMod_eq_sSup_subset]
  refine csSup_le ⟨0, ∅, Finset.empty_subset _, by simp [kravitzSumset_def], rfl⟩ ?_
  rintro k ⟨X', hXY', hdX', rfl⟩
  let X : Finset ℤ := Y.filter fun y ↦ (y : ZMod n) ∈ X'
  have hXY : X ⊆ Y := Finset.filter_subset _ _
  have himg : X.image ((↑) : ℤ → ZMod n) = X' := by
    ext z
    simp only [X, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨y, ⟨_, hyX'⟩, rfl⟩
      exact hyX'
    · intro hz
      have hzY := hXY' hz
      rw [Finset.mem_image] at hzY
      rcases hzY with ⟨y, hyY, rfl⟩
      exact ⟨y, ⟨hyY, hz⟩, rfl⟩
  have hcard : #X' = #X := by
    rw [← himg, Finset.card_image_of_injOn (hinj.mono hXY)]
  have hdX : d ∉ kravitzSumsetInt X := by
    intro hdmem
    rw [mem_kravitzSumsetInt] at hdmem
    rcases hdmem with ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, hEq⟩
    apply hdX'
    rw [mem_kravitzSumset]
    refine ⟨(a₁ : ZMod n), (Finset.mem_filter.mp ha₁).2,
      (a₂ : ZMod n), (Finset.mem_filter.mp ha₂).2,
      (a₃ : ZMod n), (Finset.mem_filter.mp ha₃).2, ?_⟩
    have hcast := congrArg ((↑) : ℤ → ZMod n) hEq
    push_cast at hcast
    exact hcast
  rw [hcard]
  exact card_le_localMaxInt hXY hdX

/-- Density bound via the integer local maximum (`main.tex:322`). -/
theorem density_le_localMaxInt_div {n : ℕ} [NeZero n] {d : ℤ} {A : Finset (ZMod n)}
    {Y : Finset ℤ} (hY : Y.Nonempty) (hinj : Set.InjOn ((↑) : ℤ → ZMod n) Y)
    (hd : (d : ZMod n) ∉ kravitzSumset A) :
    density A ≤ (localMaxInt d Y : ℝ) / #Y := by
  have hY' : (Y.image ((↑) : ℤ → ZMod n)).Nonempty := hY.image _
  have hcard : #(Y.image ((↑) : ℤ → ZMod n)) = #Y := Finset.card_image_of_injOn hinj
  have h1 := density_le_localMaxMod_div hY' hd
  have h2 := localMaxMod_image_cast_le_localMaxInt (n := n) d Y hinj
  have hYpos : (0 : ℝ) < #Y := Nat.cast_pos.mpr hY.card_pos
  rw [hcard] at h1
  exact h1.trans (div_le_div_of_nonneg_right (by exact_mod_cast h2) hYpos.le)

/-- Standard interval `[0, m] ⊆ ℤ` injects into `ZMod n` whenever `m < n`. -/
theorem injOn_cast_Icc_zero {m n : ℕ} (hmn : m < n) :
    Set.InjOn ((↑) : ℤ → ZMod n) (Finset.Icc (0 : ℤ) m) := by
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy
  have hzero : ((x - y : ℤ) : ZMod n) = 0 := by
    push_cast
    exact sub_eq_zero.mpr hxy
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hzero
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hzero' : ((y - x : ℤ) : ZMod n) = 0 := by
      push_cast
      exact sub_eq_zero.mpr hxy.symm
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hzero'
    have hle : (n : ℤ) ≤ y - x := Int.le_of_dvd (by omega) hzero'
    omega
  · have hle : (n : ℤ) ≤ x - y := Int.le_of_dvd (by omega) hzero
    omega

end LocalExtremal

/-! ### 2. Exact Value `\Delta_{6,0}([0, 41]) = 12` and Combinatorial Proof of Theorem 1 -/

section DeltaSixInterval

private def witness41 : Finset ℤ :=
  {0, 2, 7, 9, 14, 16, 21, 23, 28, 30, 35, 37}

private lemma witness41_card : #witness41 = 12 := by
  decide

private lemma witness41_subset : witness41 ⊆ Finset.Icc (0 : ℤ) 41 := by
  decide

private lemma witness41_mod7 : ∀ w ∈ witness41, w % 7 = 0 ∨ w % 7 = 2 := by
  decide

private lemma witness41_avoid_six : (6 : ℤ) ∉ kravitzSumsetInt witness41 := by
  rw [mem_kravitzSumsetInt]
  rintro ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, hEq⟩
  have h1 := witness41_mod7 a₁ ha₁
  have h2 := witness41_mod7 a₂ ha₂
  have h3 := witness41_mod7 a₃ ha₃
  omega

private def allDiff3 : ℕ → List (List ℕ)
  | 0 => [[]]
  | 1 => [[], [0]]
  | 2 => [[], [0], [1]]
  | n + 3 => allDiff3 (n + 2) ++ (allDiff3 n).map ((n + 2) :: ·)

private def noSelfKravitzList (l : List ℕ) : Bool :=
  l.all fun a ↦ l.all fun b ↦ l.all fun c ↦ a + b != 2 * c + 2

private def valid52 : List (List ℕ) :=
  (allDiff3 14).filter fun l ↦ (l.length == 4 || l.length == 5) && noSelfKravitzList l

private def pairForbMask (r0 i j : ℕ) : ℕ :=
  let r1 := (r0 + 1) % 3
  let r2 := (r0 + 2) % 3
  let x := 3 * i + r0
  let y := 3 * j + r1
  let b1 :=
    if (x + y) % 2 == 0 && 6 ≤ x + y && ((x + y - 6) / 2) % 3 == r2 &&
        ((x + y - 6) / 2) / 3 < 14 then
      1 <<< (((x + y - 6) / 2) / 3)
    else 0
  let b2 :=
    if x ≤ 6 + 2 * y && (6 + 2 * y - x) % 3 == r2 && (6 + 2 * y - x) / 3 < 14 then
      1 <<< ((6 + 2 * y - x) / 3)
    else 0
  let b3 :=
    if y ≤ 6 + 2 * x && (6 + 2 * x - y) % 3 == r2 && (6 + 2 * x - y) / 3 < 14 then
      1 <<< ((6 + 2 * x - y) / 3)
    else 0
  b1 ||| b2 ||| b3

private def forbRow (r0 : ℕ) (l1 : List ℕ) : List ℕ :=
  (List.range 14).map fun i ↦ l1.foldl (fun acc j ↦ acc ||| pairForbMask r0 i j) 0

private def forbTable (r0 : ℕ) : List (List ℕ × List ℕ) :=
  valid52.map fun l1 ↦ (l1, forbRow r0 l1)

private def greedyCapMask (forbMask : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => if !(forbMask.testBit 0) then 1 else 0
  | 2 => if !(forbMask.testBit 1) || !(forbMask.testBit 0) then 1 else 0
  | n + 3 =>
    if !(forbMask.testBit (n + 2)) then 1 + greedyCapMask forbMask n
    else greedyCapMask forbMask (n + 2)

private def checkPairList (r0 : ℕ) : Bool :=
  (forbTable r0).all fun (l1, byI) ↦
    valid52.all fun l0 ↦
      (l0.length + l1.length < 8) ||
        decide (l0.length + l1.length +
          greedyCapMask (l0.foldl (fun acc i ↦ acc ||| byI.getD i 0) 0) 14 < 13)

private lemma checkPairList_zero : checkPairList 0 = true := by
  decide

private lemma checkPairList_one : checkPairList 1 = true := by
  decide

private lemma checkPairList_two : checkPairList 2 = true := by
  decide

private lemma testBit_foldl_lor {α : Type*} (l : List α) (f : α → ℕ) (init k : ℕ) :
    (l.foldl (fun acc a ↦ acc ||| f a) init).testBit k = true →
      init.testBit k = true ∨ ∃ a ∈ l, (f a).testBit k = true := by
  induction l generalizing init with
  | nil =>
    intro h
    exact Or.inl h
  | cons a as ih =>
    intro h
    rw [List.foldl_cons] at h
    rcases ih (init ||| f a) h with hhead | ⟨b, hb, hfb⟩
    · rw [Nat.testBit_or, Bool.or_eq_true] at hhead
      rcases hhead with hi | ha
      · exact Or.inl hi
      · exact Or.inr ⟨a, List.mem_cons_self, ha⟩
    · exact Or.inr ⟨b, List.mem_cons_of_mem a hb, hfb⟩

private lemma testBit_one_shiftLeft_eq {m k : ℕ} (h : (1 <<< m).testBit k = true) : k = m := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow] at h
  exact (of_decide_eq_true h).symm

private lemma mem_allDiff3_of_subset :
    ∀ (m : ℕ) (T : Finset ℕ),
      T ⊆ Finset.range m →
      (∀ i ∈ T, ∀ j ∈ T, i + 1 ≠ j ∧ i + 2 ≠ j) →
      ∃ l ∈ allDiff3 m, l.length = #T ∧ ∀ x, x ∈ T ↔ x ∈ l := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro T hT hdiff
    rcases m with _ | _ | _ | n
    · have hTe : T = ∅ := Finset.subset_empty.mp (by simpa using hT)
      subst hTe
      exact ⟨[], by simp [allDiff3], rfl, fun _ ↦ by simp⟩
    · by_cases h0 : 0 ∈ T
      · have hTe : T = {0} := by
          ext x
          have hx : ∀ y ∈ T, y < 1 := fun y hyT ↦ Finset.mem_range.mp (hT hyT)
          constructor
          · intro hxT; have := hx x hxT; simp; omega
          · intro hx1; simp only [Finset.mem_singleton] at hx1; exact hx1 ▸ h0
        subst hTe
        exact ⟨[0], by simp [allDiff3], rfl, fun _ ↦ by simp⟩
      · have hTe : T = ∅ := by
          ext x
          simp only [Finset.notMem_empty, iff_false]
          intro hxT
          have := Finset.mem_range.mp (hT hxT)
          have hx0 : x = 0 := by omega
          exact h0 (hx0 ▸ hxT)
        subst hTe
        exact ⟨[], by simp [allDiff3], rfl, fun _ ↦ by simp⟩
    · by_cases h0 : 0 ∈ T
      · have h1 : 1 ∉ T := fun h1T ↦ (hdiff 0 h0 1 h1T).1 rfl
        have hTe : T = {0} := by
          ext x
          simp only [Finset.mem_singleton]
          constructor
          · intro hxT
            have := Finset.mem_range.mp (hT hxT)
            rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl
            · rfl
            · exact absurd hxT h1
          · rintro rfl; exact h0
        subst hTe
        exact ⟨[0], by simp [allDiff3], rfl, fun _ ↦ by simp⟩
      · by_cases h1 : 1 ∈ T
        · have hTe : T = {1} := by
            ext x
            simp only [Finset.mem_singleton]
            constructor
            · intro hxT
              have := Finset.mem_range.mp (hT hxT)
              rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl
              · exact absurd hxT h0
              · rfl
            · rintro rfl; exact h1
          subst hTe
          exact ⟨[1], by simp [allDiff3], rfl, fun _ ↦ by simp⟩
        · have hTe : T = ∅ := by
            ext x
            simp only [Finset.notMem_empty, iff_false]
            intro hxT
            have := Finset.mem_range.mp (hT hxT)
            rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl
            · exact h0 hxT
            · exact h1 hxT
          subst hTe
          exact ⟨[], by simp [allDiff3], rfl, fun _ ↦ by simp⟩
    · by_cases hn2 : n + 2 ∈ T
      · have hn1 : n + 1 ∉ T := fun h ↦ (hdiff (n + 1) h (n + 2) hn2).1 rfl
        have hn0 : n ∉ T := fun h ↦ (hdiff n h (n + 2) hn2).2 rfl
        let T' := T.erase (n + 2)
        have hT'sub : T' ⊆ Finset.range n := by
          intro x hx
          have hxne : x ≠ n + 2 := (Finset.mem_erase.mp hx).1
          have hxT := (Finset.mem_erase.mp hx).2
          have hxlt := Finset.mem_range.mp (hT hxT)
          have h1 : x ≠ n + 1 := fun heq ↦ hn1 (heq ▸ hxT)
          have h2 : x ≠ n := fun heq ↦ hn0 (heq ▸ hxT)
          rw [Finset.mem_range]
          omega
        have hT'diff : ∀ i ∈ T', ∀ j ∈ T', i + 1 ≠ j ∧ i + 2 ≠ j :=
          fun i hi j hj ↦ hdiff i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj)
        obtain ⟨l, hlmem, hllen, hlm⟩ := ih n (by omega) T' hT'sub hT'diff
        refine ⟨(n + 2) :: l, ?_, ?_, ?_⟩
        · rw [allDiff3]
          exact List.mem_append_right _ (List.mem_map_of_mem hlmem)
        · simp [hllen, T', Finset.card_erase_of_mem hn2, Nat.sub_add_cancel
            (Finset.card_pos.mpr ⟨n + 2, hn2⟩)]
        · intro x
          simp only [List.mem_cons]
          rcases eq_or_ne x (n + 2) with rfl | hne
          · simp [hn2]
          · have hxT' : x ∈ T' ↔ x ∈ T := by simp [T', Finset.mem_erase, hne]
            rw [← hxT', hlm x]
            simp [hne]
      · have hTsub : T ⊆ Finset.range (n + 2) := by
          intro x hx
          have hxlt := Finset.mem_range.mp (hT hx)
          have hne : x ≠ n + 2 := fun heq ↦ hn2 (heq ▸ hx)
          rw [Finset.mem_range]
          omega
        obtain ⟨l, hlmem, hllen, hlm⟩ := ih (n + 2) (by omega) T hTsub hdiff
        refine ⟨l, ?_, hllen, hlm⟩
        rw [allDiff3]
        exact List.mem_append_left _ hlmem

private lemma card_le_greedyCapMask (forbMask : ℕ) :
    ∀ (m : ℕ) (T : Finset ℕ),
      T ⊆ Finset.range m →
      (∀ i ∈ T, ∀ j ∈ T, i + 1 ≠ j ∧ i + 2 ≠ j) →
      (∀ i ∈ T, forbMask.testBit i = false) →
      #T ≤ greedyCapMask forbMask m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro T hT hdiff hall
    rcases m with _ | _ | _ | n
    · have hTe : T = ∅ := Finset.subset_empty.mp (by simpa using hT)
      subst hTe
      simp [greedyCapMask]
    · rw [greedyCapMask]
      by_cases ha : forbMask.testBit 0 = false
      · rw [ite_eq_left (by simp [ha])]
        calc
          #T ≤ #(Finset.range 1) := Finset.card_le_card hT
          _ = 1 := Finset.card_range 1
      · rw [ite_eq_right (by simp [ha])]
        have hTe : T = ∅ := by
          ext x
          simp only [Finset.notMem_empty, iff_false]
          intro hxT
          have hx0 : x = 0 := by have := Finset.mem_range.mp (hT hxT); omega
          exact ha (hx0 ▸ hall x hxT)
        subst hTe
        simp
    · rw [greedyCapMask]
      have hcard1 : #T ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
        have ha2 := Finset.mem_range.mp (hT ha)
        have hb2 := Finset.mem_range.mp (hT hb)
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (hdiff a ha b hb).1 (by omega)
        · exact (hdiff b hb a ha).1 (by omega)
      by_cases ha : ((!(forbMask.testBit 1)) || (!(forbMask.testBit 0))) = true
      · rw [ite_eq_left ha]
        exact hcard1
      · rw [ite_eq_right ha]
        have hTe : T = ∅ := by
          ext x
          simp only [Finset.notMem_empty, iff_false]
          intro hxT
          have hx2 := Finset.mem_range.mp (hT hxT)
          have hfalse : forbMask.testBit 1 = true ∧ forbMask.testBit 0 = true := by
            simpa [Bool.or_eq_true] using ha
          rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl
          · have h0 := hall 0 hxT; simp [hfalse.2] at h0
          · have h1 := hall 1 hxT; simp [hfalse.1] at h1
        subst hTe
        simp
    · rw [greedyCapMask]
      by_cases ha : forbMask.testBit (n + 2) = false
      · rw [ite_eq_left (by simp [ha])]
        let T1 := T.filter (· < n)
        let T2 := T.filter (fun x ↦ ¬ x < n)
        have hpart : #T1 + #T2 = #T := Finset.card_filter_add_card_filter_not _
        have hT1sub : T1 ⊆ Finset.range n := by
          intro x hx
          rw [Finset.mem_range]
          exact (Finset.mem_filter.mp hx).2
        have hT1diff : ∀ i ∈ T1, ∀ j ∈ T1, i + 1 ≠ j ∧ i + 2 ≠ j :=
          fun i hi j hj ↦ hdiff i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
        have hT1all : ∀ i ∈ T1, forbMask.testBit i = false :=
          fun i hi ↦ hall i (Finset.mem_filter.mp hi).1
        have h1 : #T1 ≤ greedyCapMask forbMask n := ih n (by omega) T1 hT1sub hT1diff hT1all
        have h2 : #T2 ≤ 1 := by
          refine Finset.card_le_one.mpr fun a ha2 b hb2 ↦ ?_
          have haT := (Finset.mem_filter.mp ha2).1
          have haGe : n ≤ a := by have := (Finset.mem_filter.mp ha2).2; omega
          have haLt := Finset.mem_range.mp (hT haT)
          have hbT := (Finset.mem_filter.mp hb2).1
          have hbGe : n ≤ b := by have := (Finset.mem_filter.mp hb2).2; omega
          have hbLt := Finset.mem_range.mp (hT hbT)
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hd := hdiff a haT b hbT
            omega
          · have hd := hdiff b hbT a haT
            omega
        omega
      · rw [ite_eq_right (by simp [ha])]
        have hTsub : T ⊆ Finset.range (n + 2) := by
          intro x hx
          have hxlt := Finset.mem_range.mp (hT hx)
          have hne : x ≠ n + 2 := fun heq ↦ ha (heq ▸ hall x hx)
          rw [Finset.mem_range]
          omega
        exact ih (n + 2) (by omega) T hTsub hdiff hall

private lemma slice_card_le_five (T : Finset ℕ) (hT : T ⊆ Finset.range 14)
    (hdiff : ∀ i ∈ T, ∀ j ∈ T, i + 1 ≠ j ∧ i + 2 ≠ j) :
    #T ≤ 5 := by
  have hpart : #T = ∑ k ∈ Finset.range 5, #(T.filter fun i ↦ i / 3 = k) := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun i ↦ i / 3) (t := Finset.range 5)]
    intro i hi
    have hlt := Finset.mem_range.mp (hT hi)
    simp only [Finset.mem_coe, Finset.mem_range]
    omega
  rw [hpart]
  calc
    ∑ k ∈ Finset.range 5, #(T.filter fun i ↦ i / 3 = k)
        ≤ ∑ _ ∈ Finset.range 5, 1 := by
          refine Finset.sum_le_sum fun k _ ↦ Finset.card_le_one.mpr fun a ha b hb ↦ ?_
          have haT := (Finset.mem_filter.mp ha).1
          have haK := (Finset.mem_filter.mp ha).2
          have hbT := (Finset.mem_filter.mp hb).1
          have hbK := (Finset.mem_filter.mp hb).2
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := hdiff a haT b hbT; omega
          · have := hdiff b hbT a haT; omega
    _ = 5 := by simp

private lemma card_Icc41_le_twelve {X : Finset ℤ} (hXI : X ⊆ Finset.Icc (0 : ℤ) 41)
    (h6 : (6 : ℤ) ∉ kravitzSumsetInt X) :
    #X ≤ 12 := by
  let slice : ℕ → Finset ℕ :=
    fun r ↦ (Finset.range 14).filter fun i ↦ 3 * (i : ℤ) + (r : ℤ) ∈ X
  have hslice_sub : ∀ r, slice r ⊆ Finset.range 14 := fun _ ↦ Finset.filter_subset _ _
  have hslice_diff : ∀ r, ∀ i ∈ slice r, ∀ j ∈ slice r, i + 1 ≠ j ∧ i + 2 ≠ j := by
    intro r i hi j hj
    have hiX := (Finset.mem_filter.mp hi).2
    have hjX := (Finset.mem_filter.mp hj).2
    constructor
    · intro hij
      apply h6
      rw [mem_kravitzSumsetInt]
      refine ⟨3 * (j : ℤ) + r, hjX, 3 * (j : ℤ) + r, hjX, 3 * (i : ℤ) + r, hiX, ?_⟩
      omega
    · intro hij
      apply h6
      rw [mem_kravitzSumsetInt]
      refine ⟨3 * (j : ℤ) + r, hjX, 3 * (i : ℤ) + r, hiX, 3 * (i : ℤ) + r, hiX, ?_⟩
      omega
  have hslice_self : ∀ r, ∀ a ∈ slice r, ∀ b ∈ slice r, ∀ c ∈ slice r,
      a + b ≠ 2 * c + 2 := by
    intro r a ha b hb c hc hEq
    have haX := (Finset.mem_filter.mp ha).2
    have hbX := (Finset.mem_filter.mp hb).2
    have hcX := (Finset.mem_filter.mp hc).2
    apply h6
    rw [mem_kravitzSumsetInt]
    refine ⟨3 * (a : ℤ) + r, haX, 3 * (b : ℤ) + r, hbX, 3 * (c : ℤ) + r, hcX, ?_⟩
    omega
  have hsum_card : #(slice 0) + #(slice 1) + #(slice 2) = #X := by
    have hmap : ∀ r : Fin 3, #(slice r.val) = #(X.filter fun x ↦ x % 3 = (r.val : ℤ)) := by
      intro r
      refine Finset.card_bij (fun i _ ↦ 3 * (i : ℤ) + (r.val : ℤ)) ?_ ?_ ?_
      · intro i hi
        have hiX := (Finset.mem_filter.mp hi).2
        rw [Finset.mem_filter]
        refine ⟨hiX, ?_⟩
        have hr3 : (r.val : ℤ) < 3 := by exact_mod_cast r.isLt
        have hr0 : (0 : ℤ) ≤ r.val := Int.natCast_nonneg _
        omega
      · intro i₁ _ i₂ _ hEq
        omega
      · intro x hx
        rw [Finset.mem_filter] at hx
        have hxI := Finset.mem_Icc.mp (hXI hx.1)
        have hr3 : (r.val : ℤ) < 3 := by exact_mod_cast r.isLt
        have hr0 : (0 : ℤ) ≤ r.val := Int.natCast_nonneg _
        have hq : 3 * (((x - r.val) / 3).toNat : ℤ) + (r.val : ℤ) = x := by omega
        refine ⟨((x - r.val) / 3).toNat, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, hq⟩
        · omega
        · rw [hq]; exact hx.1
    have hpart : #X = ∑ r : Fin 3, #(X.filter fun x ↦ x % 3 = (r.val : ℤ)) := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (f := fun x : ℤ ↦ (⟨(x % 3).toNat, by omega⟩ : Fin 3))
        (s := X) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
      rw [hfib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      congr 1
      ext x
      simp only [Finset.mem_filter, Fin.ext_iff]
      constructor
      · rintro ⟨hx, hmod⟩
        exact ⟨hx, by omega⟩
      · rintro ⟨hx, hmod⟩
        exact ⟨hx, by omega⟩
    rw [hpart, Fin.sum_univ_three]
    have hm0 := hmap 0
    have hm1 := hmap 1
    have hm2 := hmap 2
    change #(slice 0) = #(X.filter fun x ↦ x % 3 = ((0 : Fin 3).val : ℤ)) at hm0
    change #(slice 1) = #(X.filter fun x ↦ x % 3 = ((1 : Fin 3).val : ℤ)) at hm1
    change #(slice 2) = #(X.filter fun x ↦ x % 3 = ((2 : Fin 3).val : ℤ)) at hm2
    rw [hm0, hm1, hm2]
  have hle0 := slice_card_le_five (slice 0) (hslice_sub 0) (hslice_diff 0)
  have hle1 := slice_card_le_five (slice 1) (hslice_sub 1) (hslice_diff 1)
  have hle2 := slice_card_le_five (slice 2) (hslice_sub 2) (hslice_diff 2)
  by_contra! h13
  have hex_pair : ∃ r0 : ℕ, (r0 = 0 ∨ r0 = 1 ∨ r0 = 2) ∧
      4 ≤ #(slice r0) ∧ 4 ≤ #(slice ((r0 + 1) % 3)) := by
    by_cases h0 : 4 ≤ #(slice 0)
    · by_cases h1 : 4 ≤ #(slice 1)
      · exact ⟨0, Or.inl rfl, h0, h1⟩
      · have h2 : 4 ≤ #(slice 2) := by omega
        exact ⟨2, Or.inr (Or.inr rfl), h2, h0⟩
    · have h1 : 4 ≤ #(slice 1) := by omega
      have h2 : 4 ≤ #(slice 2) := by omega
      exact ⟨1, Or.inr (Or.inl rfl), h1, h2⟩
  rcases hex_pair with ⟨r0, hr0, hge0, hge1⟩
  let r1 := (r0 + 1) % 3
  let r2 := (r0 + 2) % 3
  have hsum_rot : #(slice r0) + #(slice r1) + #(slice r2) = #X := by
    rcases hr0 with rfl | rfl | rfl <;>
      simp only [r1, r2, Nat.reduceAdd, Nat.reduceMod] <;> omega
  have hle2' : #(slice r2) ≤ 5 := slice_card_le_five (slice r2) (hslice_sub r2) (hslice_diff r2)
  have hle0' : #(slice r0) ≤ 5 := slice_card_le_five (slice r0) (hslice_sub r0) (hslice_diff r0)
  have hle1' : #(slice r1) ≤ 5 := slice_card_le_five (slice r1) (hslice_sub r1) (hslice_diff r1)
  have hmem_valid : ∀ r, 4 ≤ #(slice r) → #(slice r) ≤ 5 →
      ∃ l ∈ valid52, l.length = #(slice r) ∧ ∀ i, i ∈ slice r ↔ i ∈ l := by
    intro r h4 h5
    obtain ⟨l, hlmem, hllen, hlm⟩ :=
      mem_allDiff3_of_subset 14 (slice r) (hslice_sub r) (hslice_diff r)
    refine ⟨l, ?_, hllen, hlm⟩
    rw [valid52, List.mem_filter]
    refine ⟨hlmem, ?_⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    refine ⟨by omega, ?_⟩
    rw [noSelfKravitzList, List.all_eq_true]
    intro a ha
    rw [List.all_eq_true]
    intro b hb
    rw [List.all_eq_true]
    intro c hc
    simp only [bne_iff_ne, ne_eq]
    exact hslice_self r a ((hlm a).mpr ha) b ((hlm b).mpr hb) c ((hlm c).mpr hc)
  obtain ⟨l0, hl0mem, hl0len, hl0m⟩ := hmem_valid r0 hge0 hle0'
  obtain ⟨l1, hl1mem, hl1len, hl1m⟩ := hmem_valid r1 hge1 hle1'
  let byI := forbRow r0 l1
  let forbMask := l0.foldl (fun acc i ↦ acc ||| byI.getD i 0) 0
  have hall_allowed : ∀ k ∈ slice r2, forbMask.testBit k = false := by
    intro k hk
    by_contra htrue
    have hbit : forbMask.testBit k = true := Bool.eq_true_of_not_eq_false htrue
    rcases testBit_foldl_lor l0 (fun i ↦ byI.getD i 0) 0 k hbit with h0 | ⟨i, hi, hibit⟩
    · simp at h0
    · have hiSlice : i ∈ slice r0 := (hl0m i).mpr hi
      have hilt : i < 14 := Finset.mem_range.mp (hslice_sub r0 hiSlice)
      have hget : byI.getD i 0 = l1.foldl (fun acc j ↦ acc ||| pairForbMask r0 i j) 0 := by
        simp [byI, forbRow, List.getD_eq_getElem?_getD, hilt]
      rw [hget] at hibit
      rcases testBit_foldl_lor l1 (fun j ↦ pairForbMask r0 i j) 0 k hibit with h0 | ⟨j, hj, hjbit⟩
      · simp at h0
      · have hjSlice : j ∈ slice r1 := (hl1m j).mpr hj
        have hiX : 3 * (i : ℤ) + (r0 : ℤ) ∈ X := (Finset.mem_filter.mp hiSlice).2
        have hjX : 3 * (j : ℤ) + (r1 : ℤ) ∈ X := (Finset.mem_filter.mp hjSlice).2
        have hkX : 3 * (k : ℤ) + (r2 : ℤ) ∈ X := (Finset.mem_filter.mp hk).2
        have hr2_lt : r2 < 3 := Nat.mod_lt _ (by norm_num)
        rw [pairForbMask] at hjbit
        rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true] at hjbit
        rcases hjbit with (hb1 | hb2) | hb3
        · split_ifs at hb1 with hc1
          · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc1
            have hk_eq := testBit_one_shiftLeft_eq hb1
            have hz : 3 * k + r2 = (3 * i + r0 + (3 * j + r1) - 6) / 2 := by
              have hmod : ((3 * i + r0 + (3 * j + r1) - 6) / 2) % 3 = r2 := by
                simpa [r2] using hc1.1.2
              have hdiv : ((3 * i + r0 + (3 * j + r1) - 6) / 2) / 3 = k := hk_eq.symm
              omega
            apply h6
            rw [mem_kravitzSumsetInt]
            refine ⟨3 * (i : ℤ) + r0, hiX, 3 * (j : ℤ) + r1, hjX, 3 * (k : ℤ) + r2, hkX, ?_⟩
            dsimp only [r1, r2] at hz ⊢
            omega
          · simp at hb1
        · split_ifs at hb2 with hc2
          · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc2
            have hk_eq := testBit_one_shiftLeft_eq hb2
            have hz : 3 * k + r2 = 6 + 2 * (3 * j + r1) - (3 * i + r0) := by
              have hmod : (6 + 2 * (3 * j + r1) - (3 * i + r0)) % 3 = r2 := by
                simpa [r2] using hc2.1.2
              have hdiv : (6 + 2 * (3 * j + r1) - (3 * i + r0)) / 3 = k := hk_eq.symm
              omega
            apply h6
            rw [mem_kravitzSumsetInt]
            refine ⟨3 * (i : ℤ) + r0, hiX, 3 * (k : ℤ) + r2, hkX, 3 * (j : ℤ) + r1, hjX, ?_⟩
            dsimp only [r1, r2] at hz ⊢
            omega
          · simp at hb2
        · split_ifs at hb3 with hc3
          · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc3
            have hk_eq := testBit_one_shiftLeft_eq hb3
            have hz : 3 * k + r2 = 6 + 2 * (3 * i + r0) - (3 * j + r1) := by
              have hmod : (6 + 2 * (3 * i + r0) - (3 * j + r1)) % 3 = r2 := by
                simpa [r2] using hc3.1.2
              have hdiv : (6 + 2 * (3 * i + r0) - (3 * j + r1)) / 3 = k := hk_eq.symm
              omega
            apply h6
            rw [mem_kravitzSumsetInt]
            refine ⟨3 * (j : ℤ) + r1, hjX, 3 * (k : ℤ) + r2, hkX, 3 * (i : ℤ) + r0, hiX, ?_⟩
            dsimp only [r1, r2] at hz ⊢
            omega
          · simp at hb3
  have hcap := card_le_greedyCapMask forbMask 14 (slice r2)
    (hslice_sub r2) (hslice_diff r2) hall_allowed
  have hchk : checkPairList r0 = true := by
    rcases hr0 with rfl | rfl | rfl
    · exact checkPairList_zero
    · exact checkPairList_one
    · exact checkPairList_two
  rw [checkPairList, List.all_eq_true] at hchk
  have htbl : (l1, byI) ∈ forbTable r0 := List.mem_map.mpr ⟨l1, hl1mem, rfl⟩
  have hl1chk := hchk (l1, byI) htbl
  have hl0chk := List.all_eq_true.mp hl1chk l0 hl0mem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hl0chk
  have hsum8 : ¬ (l0.length + l1.length < 8) := by omega
  have hlt13 := hl0chk.resolve_left hsum8
  change l0.length + l1.length + greedyCapMask forbMask 14 < 13 at hlt13
  omega

/-- **Section 3 main lemma (`main.tex:324`)**: `\Delta_{6,0}([0, 41]) = 12`. -/
theorem localMaxInt_six_Icc_41 : localMaxInt 6 (Finset.Icc (0 : ℤ) 41) = 12 := by
  refine le_antisymm ?_ ?_
  · exact localMaxInt_le fun X hXI h6 ↦ card_Icc41_le_twelve hXI h6
  · exact le_localMaxInt (le_of_eq witness41_card.symm) witness41_subset witness41_avoid_six

/-- **Theorem 1** (`main.tex:179`, combinatorial proof for `p > 41`): if `p > 41` is prime
and `A ⊆ ZMod p` satisfies `2 * p < 7 * |A|`, then `A + A - 2A = ZMod p`. -/
theorem main_combinatorial_gt_41 {p : ℕ} [NeZero p] (hp : p.Prime) (hp41 : 41 < p)
    {A : Finset (ZMod p)} (hA : 2 * p < 7 * #A) :
    kravitzSumset A = Finset.univ := by
  have : Fact p.Prime := ⟨hp⟩
  have hAne : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    subst h0
    simp at hA
  have h6ne : (6 : ZMod p) ≠ 0 := by
    intro h60
    have hdvd : p ∣ 6 := by
      rw [← ZMod.natCast_eq_zero_iff]
      simpa using h60
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  refine kravitzSumset_eq_univ_of_forall_card_mem hp hAne h6ne ?_
  intro B hB
  by_contra h6
  have hY : (Finset.Icc (0 : ℤ) 41).Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩
  have h6' : ((6 : ℤ) : ZMod p) ∉ kravitzSumset B := by simpa using h6
  have hdens := density_le_localMaxInt_div hY (injOn_cast_Icc_zero hp41) h6'
  rw [localMaxInt_six_Icc_41, density_def] at hdens
  have hcard42 : #(Finset.Icc (0 : ℤ) 41) = 42 := by decide
  rw [hcard42] at hdens
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hreal : (#B : ℝ) * 42 ≤ 12 * p := by
    have hdiv := (div_le_div_iff₀ hp_pos (by norm_num : (0 : ℝ) < 42)).mp hdens
    norm_num at hdiv
    linarith
  have hnat : #B * 42 ≤ 12 * p := by exact_mod_cast hreal
  omega

/-- Real-density version of Theorem 1 (`main.tex:179`, combinatorial proof). -/
theorem main_combinatorial_gt_41_real {p : ℕ} [NeZero p] (hp : p.Prime) (hp41 : 41 < p)
    {A : Finset (ZMod p)} (hA : (2 : ℝ) / 7 * p < (#A : ℝ)) :
    kravitzSumset A = Finset.univ := by
  apply main_combinatorial_gt_41 hp hp41
  have h7 : (2 : ℝ) * p < 7 * (#A : ℝ) := by linarith
  exact_mod_cast h7

/-- **Theorem 1** (`main.tex:179`, Section 3 combinatorial proof): if `p > 3` is prime
and `A ⊆ ZMod p` satisfies `2 * p < 7 * |A|`, then `A + A - 2A = ZMod p`. -/
theorem main_combinatorial {p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 < p)
    {A : Finset (ZMod p)} (hA : 2 * p < 7 * #A) :
    kravitzSumset A = Finset.univ := by
  by_cases hp41 : 41 < p
  · exact main_combinatorial_gt_41 hp hp41 hA
  · exact main_lp hp hp3 hA

/-- Real-density version of `main_combinatorial`. -/
theorem main_combinatorial_real {p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 < p)
    {A : Finset (ZMod p)} (hA : (2 : ℝ) / 7 * p < (#A : ℝ)) :
    kravitzSumset A = Finset.univ := by
  apply main_combinatorial hp hp3
  have h7 : (2 : ℝ) * p < 7 * (#A : ℝ) := by linarith
  exact_mod_cast h7

/-- **Conditional `3/11` conjecture (`main.tex:339`)**: `\Delta_{42,0}([0, 461]) = 126`. -/
@[expose, nolint defsWithUnderscore] noncomputable def localMaxInt42Conjecture : Prop :=
  localMaxInt 42 (Finset.Icc (0 : ℤ) 461) = 126

/-- Definitional unfolding of `localMaxInt42Conjecture`. -/
theorem localMaxInt42Conjecture_def :
    localMaxInt42Conjecture = (localMaxInt 42 (Finset.Icc (0 : ℤ) 461) = 126) :=
  rfl

/-- **Conditional `3/11` density bound (`main.tex:339`)**: if `\Delta_{42,0}([0, 461]) = 126`, then
for every prime `p > 461` and every `A ⊆ ZMod p` with `A + A - 2A ≠ ZMod p`, `δ(A) ≤ 3 / 11`. -/
theorem density_le_three_elevenths_of_localMaxInt_42 (h126 : localMaxInt42Conjecture)
    {p : ℕ} [NeZero p] (hp : p.Prime) (hp461 : 461 < p) {A : Finset (ZMod p)}
    (hA : kravitzSumset A ≠ Finset.univ) :
    density A ≤ 3 / 11 := by
  have : Fact p.Prime := ⟨hp⟩
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp [density_empty]; norm_num
  · have h42ne : (42 : ZMod p) ≠ 0 := by
      intro h420
      have hdvd : p ∣ 42 := by
        rw [← ZMod.natCast_eq_zero_iff]
        simpa using h420
      have := Nat.le_of_dvd (by norm_num) hdvd
      omega
    have hex : ∃ B : Finset (ZMod p), #B = #A ∧ (42 : ZMod p) ∉ kravitzSumset B := by
      by_contra! hall
      exact hA (kravitzSumset_eq_univ_of_forall_card_mem hp hAne h42ne hall)
    rcases hex with ⟨B, hB, h42⟩
    have hY : (Finset.Icc (0 : ℤ) 461).Nonempty :=
      ⟨0, Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩
    have h42' : ((42 : ℤ) : ZMod p) ∉ kravitzSumset B := by simpa using h42
    have hdens := density_le_localMaxInt_div hY (injOn_cast_Icc_zero hp461) h42'
    have hcard462 : #(Finset.Icc (0 : ℤ) 461) = 462 := by rw [Int.card_Icc]; norm_num
    have h126' : localMaxInt 42 (Finset.Icc (0 : ℤ) 461) = 126 := h126
    rw [h126', hcard462] at hdens
    have hdAB : density A = density B := by simp [density_def, hB]
    rw [hdAB]
    linarith

/-- **Periodic composite-modulus construction (`main.tex:341`)**: for every `q ≥ 3` with
`q ≡ 3 (mod 4)` and every positive multiple `m` of `q`, there exists `A ⊆ ZMod m` with
`A + A - 2A ≠ ZMod m` and `δ(A) = (q + 1) / (4 * q)`. -/
theorem exists_avoidSet_of_dvd {q m : ℕ} [NeZero m] (hq : 3 ≤ q) (hq3 : q % 4 = 3)
    (hdvd : q ∣ m) :
    ∃ A : Finset (ZMod m), kravitzSumset A ≠ Finset.univ ∧
      density A = ((q : ℝ) + 1) / (4 * q) := by
  have hm : 0 < m := NeZero.pos m
  rcases hdvd with ⟨r, rfl⟩
  have hrpos : 0 < r := by
    by_contra! hr0
    have : r = 0 := by omega
    subst this
    simp at hm
  set k : ℕ := (q + 1) / 4
  have hqeq : q = 4 * k - 1 := by omega
  have hkpos : 1 ≤ k := by omega
  let S : Finset (ℕ × ℕ) := Finset.Icc 1 k ×ˢ Finset.range r
  let f : ℕ × ℕ → ZMod (q * r) := fun p ↦ ((p.1 + q * p.2 : ℕ) : ZMod (q * r))
  have hinj : Set.InjOn f S := by
    intro p₁ hp₁ p₂ hp₂ hEq
    simp only [S, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp₁ hp₂
    have hlt1 : p₁.1 + q * p₁.2 < q * r := by
      have : p₁.1 < q := by omega
      nlinarith
    have hlt2 : p₂.1 + q * p₂.2 < q * r := by
      have : p₂.1 < q := by omega
      nlinarith
    have hval := congrArg ZMod.val hEq
    change ((p₁.1 + q * p₁.2 : ℕ) : ZMod (q * r)).val =
      ((p₂.1 + q * p₂.2 : ℕ) : ZMod (q * r)).val at hval
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
    have hmod1 : (p₁.1 + q * p₁.2) % q = p₁.1 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hmod2 : (p₂.1 + q * p₂.2) % q = p₂.1 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hp1eq : p₁.1 = p₂.1 := by rw [← hmod1, ← hmod2, hval]
    have hp2eq : p₁.2 = p₂.2 := by nlinarith
    exact Prod.ext hp1eq hp2eq
  let A : Finset (ZMod (q * r)) := S.image f
  refine ⟨A, ?_, ?_⟩
  · intro huniv
    have hmiss : ((2 * k - 1 : ℕ) : ZMod (q * r)) ∈ kravitzSumset A := by
      rw [huniv]
      exact Finset.mem_univ _
    rw [mem_kravitzSumset] at hmiss
    rcases hmiss with ⟨_, ha1, _, ha2, _, ha3, hEq⟩
    simp only [A, Finset.mem_image, S, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_range] at ha1 ha2 ha3
    rcases ha1 with ⟨⟨u₁, v₁⟩, ⟨⟨hu1a, hu1b⟩, _⟩, rfl⟩
    rcases ha2 with ⟨⟨u₂, v₂⟩, ⟨⟨hu2a, hu2b⟩, _⟩, rfl⟩
    rcases ha3 with ⟨⟨u₃, v₃⟩, ⟨⟨hu3a, hu3b⟩, _⟩, rfl⟩
    have hzero : (((2 * (k : ℤ) - 1 - ((u₁ + q * v₁ : ℤ) + (u₂ + q * v₂ : ℤ) -
        2 * (u₃ + q * v₃ : ℤ))) : ℤ) : ZMod (q * r)) = 0 := by
      have h2k : ((2 * k - 1 : ℕ) : ZMod (q * r)) = 2 * (k : ZMod (q * r)) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]
        push_cast
        rfl
      push_cast
      rw [← h2k]
      dsimp only [f] at hEq
      push_cast at hEq
      rw [hEq]
      ring
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hzero
    have hq_dvd : (q : ℤ) ∣ (2 * (k : ℤ) - 1 - (u₁ + u₂ - 2 * u₃ : ℤ)) := by
      have h1 : (q : ℤ) ∣ (q * r : ℕ) := by exact_mod_cast dvd_mul_right q r
      have h2 : (q : ℤ) ∣ 2 * (k : ℤ) - 1 - ((u₁ + q * v₁ : ℤ) + (u₂ + q * v₂ : ℤ) -
          2 * (u₃ + q * v₃ : ℤ)) := h1.trans hzero
      have hdiff : (2 * (k : ℤ) - 1 - (u₁ + u₂ - 2 * u₃ : ℤ)) =
          (2 * (k : ℤ) - 1 - ((u₁ + q * v₁ : ℤ) + (u₂ + q * v₂ : ℤ) -
            2 * (u₃ + q * v₃ : ℤ))) + q * (v₁ + v₂ - 2 * v₃ : ℤ) := by ring
      rw [hdiff]
      exact dvd_add h2 (dvd_mul_right _ _)
    have hlow : (1 : ℤ) ≤ 2 * (k : ℤ) - 1 - (u₁ + u₂ - 2 * u₃ : ℤ) := by omega
    have hhigh : 2 * (k : ℤ) - 1 - (u₁ + u₂ - 2 * u₃ : ℤ) ≤ (q : ℤ) - 2 := by omega
    have hle := Int.le_of_dvd (by omega) hq_dvd
    omega
  · rw [density_def, Finset.card_image_of_injOn hinj]
    have hcardS : #S = k * r := by
      simp [S, Finset.card_product, Nat.card_Icc]
    rw [hcardS]
    have hq_pos : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hr_pos : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hrpos.ne'
    have h4k : (4 : ℝ) * k = q + 1 := by exact_mod_cast (by omega : 4 * k = q + 1)
    push_cast
    field_simp [hq_pos, hr_pos]
    linarith

/-- **Source erratum counterexample (`main.tex:341`)**: for `q = 7` (prime with `7 ≡ 3 (mod 4)`)
and `m = 21` (`7 ∣ 21`), the literal formula `(q + 1) / 4 = 2` exceeds `1`, whereas every
`A ⊆ ZMod 21` has `density A ≤ 1 < ((7 : ℝ) + 1) / 4`. -/
theorem erratum_composite_density_counterexample :
    Nat.Prime 7 ∧ 7 % 4 = 3 ∧ 7 ∣ 21 ∧
      (∀ A : Finset (ZMod 21), density A ≤ 1 ∧ (1 : ℝ) < ((7 : ℝ) + 1) / 4) ∧
      ¬ ∃ A : Finset (ZMod 21),
        kravitzSumset A ≠ Finset.univ ∧ density A = ((7 : ℝ) + 1) / 4 := by
  refine ⟨by decide, by norm_num, ⟨3, by norm_num⟩,
    fun A ↦ ⟨density_le_one A, by norm_num⟩, ?_⟩
  rintro ⟨A, _, hA⟩
  have hle := density_le_one A
  linarith

end DeltaSixInterval

end Papers.arxiv_2510_16522
