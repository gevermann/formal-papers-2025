module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Melvyn B. Nathanson, "Additive sumset sizes with tetrahedral differences", arXiv:2507.08646,
https://arxiv.org/abs/2507.08646. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2507_08646/README.md. -/

public import Papers.arxiv_2507_08646.SumsetSizes
public import Papers.arxiv_2507_08646.TetrahedralFamily

/-!
# Open Problems on Sumset Sizes of $4$-Element and $k$-Element Integer Sets

This module formalizes Section 3 ("Open problems") of Melvyn B. Nathanson, "Additive sumset sizes
with tetrahedral differences" (`arXiv:2507.08646`), defining the parameterized sumset-size sets and
missing sumset-size sets for all three open problems and establishing structural inclusions,
endpoint and $B_h[1]$ properties, universal non-realizability of the second value
`h * (k - 1) + 2`, exact characterizations across all known small-parameter regimes, and complete
evaluations at `h = 3`.

## Main declarations

* **Open Problem 1** ($h$-adically parameterized $4$-element sets
  $A = \{0, 1, h + 1, h^2 + h + 1 - p\}$ for $h \ge 3$ and $0 \le p \le h^2 - 1$):
  `Papers.arxiv_2507_08646.hadicParamFourSet`,
  `Papers.arxiv_2507_08646.hadicParamFourSet_def`,
  `Papers.arxiv_2507_08646.hadicParamFourSet_eq_hadicFourSet`,
  `Papers.arxiv_2507_08646.card_hadicParamFourSet_zero`,
  `Papers.arxiv_2507_08646.card_hadicParamFourSet`,
  `Papers.arxiv_2507_08646.isAddSidonOfOrder_hadicParamFourSet_zero`,
  `Papers.arxiv_2507_08646.card_nsmul_hadicParamFourSet_zero`,
  `Papers.arxiv_2507_08646.hadicParamSumsetSizeSet`,
  `Papers.arxiv_2507_08646.hadicParamSumsetSizeSet_def`,
  `Papers.arxiv_2507_08646.mem_hadicParamSumsetSizeSet_iff`,
  `Papers.arxiv_2507_08646.hadicParamSumsetSizeSet_subset_sumsetSizeRange`,
  `Papers.arxiv_2507_08646.hadicParamSumsetSizeSet_subset_Icc`,
  `Papers.arxiv_2507_08646.tetrahedral_diff_mem_hadicParamSumsetSizeSet`,
  `Papers.arxiv_2507_08646.tetrahedral_diff_subset_hadicParamSumsetSizeSet`,
  `Papers.arxiv_2507_08646.hadicParamSumsetSizeSet_three_witnesses`,
  `Papers.arxiv_2507_08646.hadicParamSumsetSizeSet_three`.
* **Open Problem 2** (two-step $4$-element sets $A = \{0, 1, a, b\}$ for $h \ge 3$,
  $2 \le a \le h$, and $a + 1 \le b \le h a + 1$):
  `Papers.arxiv_2507_08646.twoStepFourSet`,
  `Papers.arxiv_2507_08646.twoStepFourSet_def`,
  `Papers.arxiv_2507_08646.card_twoStepFourSet`,
  `Papers.arxiv_2507_08646.twoStepSumsetSizeSet`,
  `Papers.arxiv_2507_08646.twoStepSumsetSizeSet_def`,
  `Papers.arxiv_2507_08646.mem_twoStepSumsetSizeSet_iff`,
  `Papers.arxiv_2507_08646.twoStepSumsetSizeSet_subset_sumsetSizeRange`,
  `Papers.arxiv_2507_08646.twoStepSumsetSizeSet_subset_Icc`,
  `Papers.arxiv_2507_08646.three_mul_add_one_mem_twoStepSumsetSizeSet`,
  `Papers.arxiv_2507_08646.twoStepSumsetSizeSet_three_witnesses`,
  `Papers.arxiv_2507_08646.twoStepSumsetSizeSet_three`.
* **Open Problem 3** (complete description of $\mathcal{R}_{\mathbf{Z}}(h, k)$ and missing sumset
  sizes):
  `Papers.arxiv_2507_08646.missingSumsetSizes`,
  `Papers.arxiv_2507_08646.missingSumsetSizes_def`,
  `Papers.arxiv_2507_08646.mem_missingSumsetSizes_iff`,
  `Papers.arxiv_2507_08646.missingSumsetSizes_union_sumsetSizeRange`,
  `Papers.arxiv_2507_08646.disjoint_missingSumsetSizes_sumsetSizeRange`,
  `Papers.arxiv_2507_08646.missingSumsetSizes_int_one_right`,
  `Papers.arxiv_2507_08646.missingSumsetSizes_int_one_left`,
  `Papers.arxiv_2507_08646.missingSumsetSizes_int_two_right`,
  `Papers.arxiv_2507_08646.missingSumsetSizes_int_two_left`,
  `Papers.arxiv_2507_08646.missingSumsetSizes_int_three_right`,
  `Papers.arxiv_2507_08646.missingSumsetSizes_int_three_three`,
  `Papers.arxiv_2507_08646.isIntArithProg_of_card_add_eq`,
  `Papers.arxiv_2507_08646.mul_sub_one_add_two_notMem_sumsetSizeRange`,
  `Papers.arxiv_2507_08646.mul_sub_one_add_two_mem_missingSumsetSizes`,
  `Papers.arxiv_2507_08646.missingSumsetSizes_nonempty`,
  `Papers.arxiv_2507_08646.sumsetSizeRange_int_three_four`,
  `Papers.arxiv_2507_08646.missingSumsetSizes_int_three_four`.

## Source correspondence

Corresponds to Section 3 ("Open problems", Problems 1–3, lines 571–596) of
`Nathanson-Tetrahedral_differences.tex` (`arXiv:2507.08646`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_08646

open Finset
open scoped Pointwise

/-! ### Open Problem 1: $h$-Adically Parameterized $4$-Element Sets -/

section ProblemOneFinset

/-- The $h$-adically parameterized $4$-element integer set
`A = {0, 1, h + 1, h^2 + h + 1 - p}` from Open Problem 1. -/
def hadicParamFourSet (h : ℕ) (p : ℤ) : Finset ℤ :=
  {0, 1, (h : ℤ) + 1, (h : ℤ) ^ 2 + (h : ℤ) + 1 - p}

/-- Definitional equality unfolding `hadicParamFourSet`. -/
theorem hadicParamFourSet_def (h : ℕ) (p : ℤ) :
    hadicParamFourSet h p = {0, 1, (h : ℤ) + 1, (h : ℤ) ^ 2 + (h : ℤ) + 1 - p} :=
  rfl

/-- Specializing `hadicParamFourSet` to `p = hadicShiftParam h i₀` recovers
`hadicFourSet h i₀`. -/
theorem hadicParamFourSet_eq_hadicFourSet (h i₀ : ℕ) :
    hadicParamFourSet h (hadicShiftParam h i₀) = hadicFourSet h i₀ := by
  rw [hadicParamFourSet_def, hadicFourSet_def, hadicTopElem_def]

private lemma hadicParamFourSet_eq_insert (h : ℕ) (p : ℤ) :
    hadicParamFourSet h p =
      insert ((h : ℤ) ^ 2 + (h : ℤ) + 1 - p) (hadicBaseTriple h) := by
  rw [hadicParamFourSet_def, hadicBaseTriple_def]
  ext x
  simp only [mem_insert, mem_singleton]
  tauto

/-- For `1 ≤ h`, `hadicParamFourSet h 0 = {0, 1, h + 1, h^2 + h + 1}` has cardinality
`4`. -/
theorem card_hadicParamFourSet_zero {h : ℕ} (hh : 1 ≤ h) :
    #(hadicParamFourSet h 0) = 4 := by
  rw [hadicParamFourSet_eq_insert]
  have hgt : (h : ℤ) + 1 < (h : ℤ) ^ 2 + (h : ℤ) + 1 - 0 := by nlinarith
  have hnot : (h : ℤ) ^ 2 + (h : ℤ) + 1 - 0 ∉ hadicBaseTriple h := by
    rw [hadicBaseTriple_def]
    simp only [mem_insert, mem_singleton]
    omega
  rw [card_insert_of_notMem hnot, card_hadicBaseTriple hh]

/-- For `3 ≤ h` and `0 ≤ p ≤ h^2 - 1`, `hadicParamFourSet h p` has cardinality `4`. -/
theorem card_hadicParamFourSet {h : ℕ} {p : ℤ} (hh : 3 ≤ h) (hp₀ : 0 ≤ p)
    (hp₁ : p ≤ (h : ℤ) ^ 2 - 1) : #(hadicParamFourSet h p) = 4 := by
  rw [hadicParamFourSet_eq_insert]
  have hh1 : 1 ≤ h := le_trans (by decide : 1 ≤ 3) hh
  have hc_mem :
      (h : ℤ) ^ 2 + (h : ℤ) + 1 - p ∈
        Icc ((h : ℤ) + 2) ((h : ℤ) ^ 2 + (h : ℤ) + 1) :=
    mem_Icc.mpr ⟨by linarith [hp₁], by linarith [hp₀]⟩
  have hnot : (h : ℤ) ^ 2 + (h : ℤ) + 1 - p ∉ hadicBaseTriple h := by
    rw [hadicBaseTriple_def]
    simp only [mem_insert, mem_singleton]
    have hc_lo := (mem_Icc.mp hc_mem).1
    omega
  rw [card_insert_of_notMem hnot, card_hadicBaseTriple hh1]

private lemma multiset_card_sum_of_subset_four_gen {b c : ℤ} (hb : 1 < b) (hbc : b < c)
    {s : Multiset ℤ} (hs : ∀ a ∈ s, a ∈ ({0, 1, b, c} : Finset ℤ)) :
    s.card = s.count 0 + s.count 1 + s.count b + s.count c ∧
      s.sum = (s.count 1 : ℤ) + (s.count b : ℤ) * b + (s.count c : ℤ) * c := by
  have h01 : (0 : ℤ) ≠ 1 := by omega
  have h0b : (0 : ℤ) ≠ b := by omega
  have h0c : (0 : ℤ) ≠ c := by omega
  have h1b : (1 : ℤ) ≠ b := by omega
  have h1c : (1 : ℤ) ≠ c := by omega
  have hbc_ne : b ≠ c := by omega
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a ∈ ({0, 1, b, c} : Finset ℤ) := hs a (Multiset.mem_cons_self a s)
    obtain ⟨ihc, ihs⟩ := ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.count_cons_self,
        Multiset.count_cons_of_ne h01.symm, Multiset.count_cons_of_ne h0b.symm,
        Multiset.count_cons_of_ne h0c.symm]
      exact ⟨by omega, by linarith⟩
    · simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.count_cons_self,
        Multiset.count_cons_of_ne h01, Multiset.count_cons_of_ne h1b.symm,
        Multiset.count_cons_of_ne h1c.symm]
      refine ⟨by omega, ?_⟩
      push_cast
      linarith
    · simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.count_cons_self,
        Multiset.count_cons_of_ne h0b, Multiset.count_cons_of_ne h1b,
        Multiset.count_cons_of_ne hbc_ne.symm]
      refine ⟨by omega, ?_⟩
      push_cast
      linarith
    · simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.count_cons_self,
        Multiset.count_cons_of_ne h0c, Multiset.count_cons_of_ne h1c,
        Multiset.count_cons_of_ne hbc_ne]
      refine ⟨by omega, ?_⟩
      push_cast
      linarith

/-- For `1 ≤ h`, `hadicParamFourSet h 0 = {0, 1, h + 1, h^2 + h + 1}` is an additive
$B_h[1]$ set because `h * (h + 1) < h^2 + h + 1` separates representations by the count of the top
element. -/
theorem isAddSidonOfOrder_hadicParamFourSet_zero {h : ℕ} (hh : 1 ≤ h) :
    Set.IsAddSidonOfOrder (hadicParamFourSet h 0 : Set ℤ) h 1 := by
  rw [Set.isAddSidonOfOrder_iff]
  let b : ℤ := (h : ℤ) + 1
  let c : ℤ := (h : ℤ) ^ 2 + (h : ℤ) + 1
  have hb : 1 < b := by dsimp [b]; omega
  have hbc : b < c := by dsimp [b, c]; nlinarith
  have hc_eq : c = (h : ℤ) * b + 1 := by dsimp [b, c]; ring
  have hset_eq : hadicParamFourSet h 0 = {0, 1, b, c} := by
    rw [hadicParamFourSet_def, sub_zero]
  have huniq_step : ∀ {r₁ r₂ q₁ q₂ d : ℤ}, 0 ≤ r₁ → r₁ < d → 0 ≤ r₂ → r₂ < d →
      r₁ + q₁ * d = r₂ + q₂ * d → q₁ = q₂ ∧ r₁ = r₂ := by
    intro r₁ r₂ q₁ q₂ d hr₁_lo hr₁_hi hr₂_lo hr₂_hi heq
    have hq : q₁ = q₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hge : d ≤ (q₂ - q₁) * d := le_mul_of_one_le_left (by omega) (by omega)
        have hdiff : (q₂ - q₁) * d = r₁ - r₂ := by linarith
        linarith
      · have hge : d ≤ (q₁ - q₂) * d := le_mul_of_one_le_left (by omega) (by omega)
        have hdiff : (q₁ - q₂) * d = r₂ - r₁ := by linarith
        linarith
    exact ⟨hq, by subst hq; linarith⟩
  have hrem_bnd : ∀ u₁ u₂ : ℕ, u₁ + u₂ ≤ h →
      (0 : ℤ) ≤ (u₁ : ℤ) + (u₂ : ℤ) * b ∧ (u₁ : ℤ) + (u₂ : ℤ) * b < c := by
    intro u₁ u₂ hu
    refine ⟨by positivity, ?_⟩
    have hu_z : (u₁ : ℤ) + (u₂ : ℤ) ≤ (h : ℤ) := by omega
    have hu1 : (u₁ : ℤ) ≤ (u₁ : ℤ) * b := le_mul_of_one_le_right (Nat.cast_nonneg u₁) hb.le
    have humul : ((u₁ : ℤ) + (u₂ : ℤ)) * b ≤ (h : ℤ) * b :=
      mul_le_mul_of_nonneg_right hu_z (by omega)
    have hdist : (u₁ : ℤ) * b + (u₂ : ℤ) * b = ((u₁ : ℤ) + (u₂ : ℤ)) * b :=
      (add_mul _ _ _).symm
    linarith only [hc_eq, hu1, humul, hdist]
  intro p F hF
  refine card_le_one.mpr fun m₁ hm₁ m₂ hm₂ ↦ ?_
  have hsub₁ : ∀ a ∈ (m₁ : Multiset ℤ), a ∈ ({0, 1, b, c} : Finset ℤ) := by
    intro a ha
    rw [← mem_coe, ← hset_eq]
    exact (hF m₁ hm₁).1 a ha
  have hsub₂ : ∀ a ∈ (m₂ : Multiset ℤ), a ∈ ({0, 1, b, c} : Finset ℤ) := by
    intro a ha
    rw [← mem_coe, ← hset_eq]
    exact (hF m₂ hm₂).1 a ha
  obtain ⟨hcard₁, hsum₁⟩ := multiset_card_sum_of_subset_four_gen hb hbc hsub₁
  obtain ⟨hcard₂, hsum₂⟩ := multiset_card_sum_of_subset_four_gen hb hbc hsub₂
  have hlen₁ : (m₁ : Multiset ℤ).card = h := m₁.2
  have hlen₂ : (m₂ : Multiset ℤ).card = h := m₂.2
  set k₀ := (m₁ : Multiset ℤ).count 0
  set k₁ := (m₁ : Multiset ℤ).count 1
  set k₂ := (m₁ : Multiset ℤ).count b
  set k₃ := (m₁ : Multiset ℤ).count c
  set l₀ := (m₂ : Multiset ℤ).count 0
  set l₁ := (m₂ : Multiset ℤ).count 1
  set l₂ := (m₂ : Multiset ℤ).count b
  set l₃ := (m₂ : Multiset ℤ).count c
  have hsum_eq :
      ((k₁ : ℤ) + (k₂ : ℤ) * b) + (k₃ : ℤ) * c =
        ((l₁ : ℤ) + (l₂ : ℤ) * b) + (l₃ : ℤ) * c := by
    linarith only [hsum₁, hsum₂, (hF m₁ hm₁).2, (hF m₂ hm₂).2]
  obtain ⟨hk_lo, hk_hi⟩ := hrem_bnd k₁ k₂ (by omega)
  obtain ⟨hl_lo, hl_hi⟩ := hrem_bnd l₁ l₂ (by omega)
  obtain ⟨hk3_z, hsum_mid⟩ := huniq_step hk_lo hk_hi hl_lo hl_hi hsum_eq
  have hk1_lt : (k₁ : ℤ) < b := by dsimp [b]; omega
  have hl1_lt : (l₁ : ℤ) < b := by dsimp [b]; omega
  obtain ⟨hk2_z, hk1_z⟩ :=
    huniq_step (Nat.cast_nonneg k₁) hk1_lt (Nat.cast_nonneg l₁) hl1_lt hsum_mid
  have hk3 : k₃ = l₃ := Int.ofNat.inj hk3_z
  have hk2 : k₂ = l₂ := Int.ofNat.inj hk2_z
  have hk1 : k₁ = l₁ := Int.ofNat.inj hk1_z
  have hk0 : k₀ = l₀ := by omega
  have hcoe : (m₁ : Multiset ℤ) = (m₂ : Multiset ℤ) := by
    ext x
    by_cases hx : x ∈ ({0, 1, b, c} : Finset ℤ)
    · simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hk0
      · exact hk1
      · exact hk2
      · exact hk3
    · rw [Multiset.count_eq_zero.mpr fun hxm ↦ hx (hsub₁ x hxm),
        Multiset.count_eq_zero.mpr fun hxm ↦ hx (hsub₂ x hxm)]
  exact Subtype.ext hcoe

/-- For `1 ≤ h`, the `h`-fold sumset of `hadicParamFourSet h 0` attains the maximal
tetrahedral cardinality `(h + 3).choose 3`. -/
theorem card_nsmul_hadicParamFourSet_zero {h : ℕ} (hh : 1 ≤ h) :
    #(h • hadicParamFourSet h 0) = (h + 3).choose 3 := by
  have hcard : #(hadicParamFourSet h 0) = 4 := card_hadicParamFourSet_zero hh
  have hpos : 1 ≤ #(hadicParamFourSet h 0) := by omega
  have hsidon := isAddSidonOfOrder_hadicParamFourSet_zero hh
  have heq := card_nsmul_eq_choose_of_isAddSidonOfOrder hpos hsidon
  rw [hcard] at heq
  exact heq

end ProblemOneFinset

section ProblemOneRange

/-- The set of `h`-fold sumset sizes of `hadicParamFourSet h p` for `0 ≤ p ≤ h^2 - 1`
(Open Problem 1). -/
def hadicParamSumsetSizeSet (h : ℕ) : Set ℕ :=
  {m : ℕ | ∃ p : ℤ, 0 ≤ p ∧ p ≤ (h : ℤ) ^ 2 - 1 ∧ #(h • hadicParamFourSet h p) = m}

/-- Definitional equality unfolding `hadicParamSumsetSizeSet`. -/
theorem hadicParamSumsetSizeSet_def (h : ℕ) :
    hadicParamSumsetSizeSet h =
      {m : ℕ | ∃ p : ℤ, 0 ≤ p ∧ p ≤ (h : ℤ) ^ 2 - 1 ∧ #(h • hadicParamFourSet h p) = m} :=
  rfl

/-- Membership characterization for `hadicParamSumsetSizeSet`. -/
@[simp, grind =]
theorem mem_hadicParamSumsetSizeSet_iff {h m : ℕ} :
    m ∈ hadicParamSumsetSizeSet h ↔
      ∃ p : ℤ, 0 ≤ p ∧ p ≤ (h : ℤ) ^ 2 - 1 ∧ #(h • hadicParamFourSet h p) = m :=
  Iff.rfl

/-- For `3 ≤ h`, every sumset size in `hadicParamSumsetSizeSet h` belongs to
`sumsetSizeRange ℤ h 4`. -/
theorem hadicParamSumsetSizeSet_subset_sumsetSizeRange {h : ℕ} (hh : 3 ≤ h) :
    hadicParamSumsetSizeSet h ⊆ sumsetSizeRange ℤ h 4 := by
  intro m hm
  rw [mem_hadicParamSumsetSizeSet_iff] at hm
  obtain ⟨p, hp₀, hp₁, rfl⟩ := hm
  rw [mem_sumsetSizeRange_iff]
  exact ⟨hadicParamFourSet h p, card_hadicParamFourSet hh hp₀ hp₁, rfl⟩

/-- For `3 ≤ h`, `hadicParamSumsetSizeSet h` is contained in the admissible interval
`Set.Icc (3 * h + 1) ((h + 3).choose 3)`. -/
theorem hadicParamSumsetSizeSet_subset_Icc {h : ℕ} (hh : 3 ≤ h) :
    hadicParamSumsetSizeSet h ⊆ Set.Icc (3 * h + 1) ((h + 3).choose 3) :=
  (hadicParamSumsetSizeSet_subset_sumsetSizeRange hh).trans
    (sumsetSizeRange_int_four_subset h)

/-- For `3 ≤ h` and `i₀ < h`, every tetrahedral difference
`tetrahedral (h + 1) - tetrahedral i₀` belongs to
`hadicParamSumsetSizeSet h` (realized by `p = 0` for `i₀ = 0` and
`p = hadicShiftParam h i₀` for `1 ≤ i₀ < h`). -/
theorem tetrahedral_diff_mem_hadicParamSumsetSizeSet {h i₀ : ℕ} (hh : 3 ≤ h) (hi₀ : i₀ < h) :
    tetrahedral (h + 1) - tetrahedral i₀ ∈ hadicParamSumsetSizeSet h := by
  have hh1 : 1 ≤ h := le_trans (by decide : 1 ≤ 3) hh
  rw [mem_hadicParamSumsetSizeSet_iff]
  rcases Nat.eq_zero_or_pos i₀ with rfl | hi₀_pos
  · refine ⟨0, le_rfl, by nlinarith, ?_⟩
    rw [tetrahedral_zero, Nat.sub_zero, tetrahedral_def,
      card_nsmul_hadicParamFourSet_zero hh1]
  · refine ⟨hadicShiftParam h i₀, ?_, ?_, ?_⟩
    · rw [hadicShiftParam_def]
      have hi1 : (0 : ℤ) ≤ (i₀ : ℤ) - 1 := by omega
      have hb : (0 : ℤ) ≤ (h : ℤ) + 1 := by omega
      nlinarith
    · rw [hadicShiftParam_def]
      have hi_le : (i₀ : ℤ) - 1 ≤ (h : ℤ) - 2 := by omega
      have hb : (0 : ℤ) ≤ (h : ℤ) + 1 := by omega
      nlinarith
    · rw [hadicParamFourSet_eq_hadicFourSet,
        (card_nsmul_hadicFourSet hh1 hi₀).2, tetrahedral_def, tetrahedral_def]

/-- For `3 ≤ h`, all `h` tetrahedral differences `tetrahedral (h + 1) - tetrahedral i₀`
(`i₀ < h`) belong to `hadicParamSumsetSizeSet h`. -/
theorem tetrahedral_diff_subset_hadicParamSumsetSizeSet {h : ℕ} (hh : 3 ≤ h) :
    {m : ℕ | ∃ i₀ < h, m = tetrahedral (h + 1) - tetrahedral i₀} ⊆
      hadicParamSumsetSizeSet h := by
  rintro m ⟨i₀, hi₀, rfl⟩
  exact tetrahedral_diff_mem_hadicParamSumsetSizeSet hh hi₀

/-- Concrete sumset-size evaluations at `h = 3` across representative parameters `p ∈ [0, 8]`:
`p = 0, 1, 5, 7` realize sumset sizes `20, 19, 16, 17` respectively. -/
theorem hadicParamSumsetSizeSet_three_witnesses :
    #(3 • hadicParamFourSet 3 0) = 20 ∧
      #(3 • hadicParamFourSet 3 1) = 19 ∧
      #(3 • hadicParamFourSet 3 5) = 16 ∧
      #(3 • hadicParamFourSet 3 7) = 17 :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- Complete evaluation of Open Problem 1 at `h = 3`:
`hadicParamSumsetSizeSet 3 = {16, 17, 19, 20}` (realizing `17` via `p = 7` in
addition to the tetrahedral differences `16, 19, 20`). -/
theorem hadicParamSumsetSizeSet_three :
    hadicParamSumsetSizeSet 3 = {16, 17, 19, 20} := by
  have hall :
      ∀ p ∈ Finset.Icc (0 : ℤ) 8,
        #(3 • hadicParamFourSet 3 p) ∈ ({16, 17, 19, 20} : Finset ℕ) := by
    decide
  obtain ⟨hw20, hw19, hw16, hw17⟩ := hadicParamSumsetSizeSet_three_witnesses
  refine Set.Subset.antisymm ?_ ?_
  · intro m hm
    rw [mem_hadicParamSumsetSizeSet_iff] at hm
    obtain ⟨p, hp₀, hp₁, rfl⟩ := hm
    have hp_mem : p ∈ Finset.Icc (0 : ℤ) 8 := Finset.mem_Icc.mpr ⟨hp₀, by omega⟩
    simpa using hall p hp_mem
  · intro m hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rw [mem_hadicParamSumsetSizeSet_iff]
    rcases hm with rfl | rfl | rfl | rfl
    · exact ⟨5, by decide, by decide, hw16⟩
    · exact ⟨7, by decide, by decide, hw17⟩
    · exact ⟨1, by decide, by decide, hw19⟩
    · exact ⟨0, by decide, by decide, hw20⟩

end ProblemOneRange

/-! ### Open Problem 2: Two-Step $4$-Element Sets $A = \{0, 1, a, b\}$ -/

section ProblemTwoFinset

/-- The $4$-element integer set `A = {0, 1, a, b}` from Open Problem 2. -/
def twoStepFourSet (a b : ℕ) : Finset ℤ :=
  {0, 1, (a : ℤ), (b : ℤ)}

/-- Definitional equality unfolding `twoStepFourSet`. -/
theorem twoStepFourSet_def (a b : ℕ) :
    twoStepFourSet a b = {0, 1, (a : ℤ), (b : ℤ)} :=
  rfl

/-- For `2 ≤ a` and `a + 1 ≤ b`, `twoStepFourSet a b = {0, 1, a, b}` has cardinality `4`. -/
theorem card_twoStepFourSet {a b : ℕ} (ha : 2 ≤ a) (hab : a + 1 ≤ b) :
    #(twoStepFourSet a b) = 4 := by
  rw [twoStepFourSet_def]
  have h0_not : (0 : ℤ) ∉ ({1, (a : ℤ), (b : ℤ)} : Finset ℤ) := by
    simp only [mem_insert, mem_singleton]
    omega
  have h1_not : (1 : ℤ) ∉ ({(a : ℤ), (b : ℤ)} : Finset ℤ) := by
    simp only [mem_insert, mem_singleton]
    omega
  have hab_ne : (a : ℤ) ≠ (b : ℤ) := by omega
  rw [card_insert_of_notMem h0_not, card_insert_of_notMem h1_not, card_pair hab_ne]

end ProblemTwoFinset

section ProblemTwoRange

/-- The set of `h`-fold sumset sizes of `twoStepFourSet a b` for `2 ≤ a ≤ h` and
`a + 1 ≤ b ≤ h * a + 1` (Open Problem 2). -/
def twoStepSumsetSizeSet (h : ℕ) : Set ℕ :=
  {m : ℕ | ∃ a b : ℕ, 2 ≤ a ∧ a ≤ h ∧ a + 1 ≤ b ∧ b ≤ h * a + 1 ∧
    #(h • twoStepFourSet a b) = m}

/-- Definitional equality unfolding `twoStepSumsetSizeSet`. -/
theorem twoStepSumsetSizeSet_def (h : ℕ) :
    twoStepSumsetSizeSet h =
      {m : ℕ | ∃ a b : ℕ, 2 ≤ a ∧ a ≤ h ∧ a + 1 ≤ b ∧ b ≤ h * a + 1 ∧
        #(h • twoStepFourSet a b) = m} :=
  rfl

/-- Membership characterization for `twoStepSumsetSizeSet`. -/
@[simp, grind =]
theorem mem_twoStepSumsetSizeSet_iff {h m : ℕ} :
    m ∈ twoStepSumsetSizeSet h ↔
      ∃ a b : ℕ, 2 ≤ a ∧ a ≤ h ∧ a + 1 ≤ b ∧ b ≤ h * a + 1 ∧
        #(h • twoStepFourSet a b) = m :=
  Iff.rfl

/-- Every sumset size in `twoStepSumsetSizeSet h` belongs to `sumsetSizeRange ℤ h 4`. -/
theorem twoStepSumsetSizeSet_subset_sumsetSizeRange (h : ℕ) :
    twoStepSumsetSizeSet h ⊆ sumsetSizeRange ℤ h 4 := by
  intro m hm
  rw [mem_twoStepSumsetSizeSet_iff] at hm
  obtain ⟨a, b, ha, _, hab, _, rfl⟩ := hm
  rw [mem_sumsetSizeRange_iff]
  exact ⟨twoStepFourSet a b, card_twoStepFourSet ha hab, rfl⟩

/-- `twoStepSumsetSizeSet h` is contained in the admissible interval
`Set.Icc (3 * h + 1) ((h + 3).choose 3)`. -/
theorem twoStepSumsetSizeSet_subset_Icc (h : ℕ) :
    twoStepSumsetSizeSet h ⊆ Set.Icc (3 * h + 1) ((h + 3).choose 3) :=
  (twoStepSumsetSizeSet_subset_sumsetSizeRange h).trans
    (sumsetSizeRange_int_four_subset h)

/-- For `3 ≤ h`, the arithmetic-progression lower endpoint `3 * h + 1` belongs to
`twoStepSumsetSizeSet h` (attained at `a = 2`, `b = 3`, i.e. `Finset.Icc 0 3`). -/
theorem three_mul_add_one_mem_twoStepSumsetSizeSet {h : ℕ} (hh : 3 ≤ h) :
    3 * h + 1 ∈ twoStepSumsetSizeSet h := by
  rw [mem_twoStepSumsetSizeSet_iff]
  refine ⟨2, 3, le_rfl, by omega, le_rfl, by omega, ?_⟩
  have hIcc : twoStepFourSet 2 3 = Finset.Icc (0 : ℤ) 3 := by decide
  rw [hIcc]
  have hcard_z : (#(h • Finset.Icc (0 : ℤ) 3) : ℤ) = (h : ℤ) * (3 - 0) + 1 :=
    PaperLib.Finset.card_nsmul_Icc_int (by decide) h
  omega

/-- Witness inclusion `{10, 12, 13, 14, 15, 16, 17, 18, 19} ⊆ twoStepSumsetSizeSet 3`
at `h = 3`. -/
theorem twoStepSumsetSizeSet_three_witnesses :
    ({10, 12, 13, 14, 15, 16, 17, 18, 19} : Set ℕ) ⊆ twoStepSumsetSizeSet 3 := by
  have hex :
      ∀ m ∈ ({10, 12, 13, 14, 15, 16, 17, 18, 19} : Finset ℕ),
        ∃ a ∈ Finset.Icc 2 3, ∃ b ∈ Finset.Icc (a + 1) (3 * a + 1),
          #(3 • twoStepFourSet a b) = m := by
    decide
  intro m hm
  have hm_fin : m ∈ ({10, 12, 13, 14, 15, 16, 17, 18, 19} : Finset ℕ) := by simpa using hm
  obtain ⟨a, ha, b, hb, hcard⟩ := hex m hm_fin
  rw [Finset.mem_Icc] at ha hb
  exact mem_twoStepSumsetSizeSet_iff.mpr ⟨a, b, ha.1, ha.2, hb.1, hb.2, hcard⟩

/-- Complete evaluation of Open Problem 2 at `h = 3`:
`twoStepSumsetSizeSet 3 = {10, 12, 13, 14, 15, 16, 17, 18, 19}`. -/
theorem twoStepSumsetSizeSet_three :
    twoStepSumsetSizeSet 3 = {10, 12, 13, 14, 15, 16, 17, 18, 19} := by
  have hall :
      ∀ a ∈ Finset.Icc 2 3, ∀ b ∈ Finset.Icc (a + 1) (3 * a + 1),
        #(3 • twoStepFourSet a b) ∈
          ({10, 12, 13, 14, 15, 16, 17, 18, 19} : Finset ℕ) := by
    decide
  refine Set.Subset.antisymm ?_ twoStepSumsetSizeSet_three_witnesses
  intro m hm
  rw [mem_twoStepSumsetSizeSet_iff] at hm
  obtain ⟨a, b, ha1, ha2, hb1, hb2, rfl⟩ := hm
  have hmem := hall a (Finset.mem_Icc.mpr ⟨ha1, ha2⟩) b (Finset.mem_Icc.mpr ⟨hb1, hb2⟩)
  simpa using hmem

end ProblemTwoRange

/-! ### Open Problem 3: Complete Sumset Size Ranges and Missing Sumset Sizes -/

section SumsetLowerEquality

/-- **Equality in the integer Cauchy–Davenport bound**: if `A, B : Finset ℤ` satisfy `2 ≤ #A`,
`2 ≤ #B`, and `#(B + A) = #B + #A - 1`, then `A` is an integer arithmetic progression. -/
theorem isIntArithProg_of_card_add_eq {A B : Finset ℤ} (hA : 2 ≤ #A) (hB : 2 ≤ #B)
    (hcard : #(B + A) = #B + #A - 1) : IsIntArithProg A := by
  have hcard' : (A + B).card = A.card + B.card - 1 := by
    rw [add_comm, Nat.add_comm #A #B]
    exact hcard
  obtain ⟨d, hd, hA_eq, _⟩ := Finset.exists_pos_common_diff_of_card_add_eq hA hB hcard'
  simp only [nsmul_eq_mul] at hA_eq
  exact isIntArithProg_iff.mpr ⟨_, d, hd, hA_eq⟩

end SumsetLowerEquality

section ProblemThree

/-- The set of integers in the admissible interval
`Set.Icc (h * (k - 1) + 1) ((h + k - 1).choose (k - 1))` that cannot be realized as `h`-fold
sumset sizes of `k`-element subsets of `ℤ` (Open Problem 3). -/
noncomputable def missingSumsetSizes (h k : ℕ) : Set ℕ :=
  Set.Icc (h * (k - 1) + 1) ((h + k - 1).choose (k - 1)) \ sumsetSizeRange ℤ h k

/-- Definitional equality unfolding `missingSumsetSizes`. -/
theorem missingSumsetSizes_def (h k : ℕ) :
    missingSumsetSizes h k =
      Set.Icc (h * (k - 1) + 1) ((h + k - 1).choose (k - 1)) \ sumsetSizeRange ℤ h k :=
  rfl

/-- Membership characterization for `missingSumsetSizes`. -/
@[simp, grind =]
theorem mem_missingSumsetSizes_iff {h k m : ℕ} :
    m ∈ missingSumsetSizes h k ↔
      m ∈ Set.Icc (h * (k - 1) + 1) ((h + k - 1).choose (k - 1)) ∧ m ∉ sumsetSizeRange ℤ h k :=
  Iff.rfl

/-- For `1 ≤ k` and any `h : ℕ`, `missingSumsetSizes h k` and
`sumsetSizeRange ℤ h k` union to the full admissible interval
`Set.Icc (h * (k - 1) + 1) ((h + k - 1).choose (k - 1))`. -/
theorem missingSumsetSizes_union_sumsetSizeRange {h k : ℕ} (hk : 1 ≤ k) :
    missingSumsetSizes h k ∪ sumsetSizeRange ℤ h k =
      Set.Icc (h * (k - 1) + 1) ((h + k - 1).choose (k - 1)) := by
  rw [missingSumsetSizes_def]
  exact Set.sdiff_union_of_subset (sumsetSizeRange_int_subset_Icc hk)

/-- `missingSumsetSizes h k` is disjoint from `sumsetSizeRange ℤ h k`. -/
theorem disjoint_missingSumsetSizes_sumsetSizeRange (h k : ℕ) :
    Disjoint (missingSumsetSizes h k) (sumsetSizeRange ℤ h k) := by
  rw [missingSumsetSizes_def]
  exact Set.disjoint_sdiff_left

private lemma missingSumsetSizes_eq_empty_of_Icc_subset {h k : ℕ} (hk : 1 ≤ k)
    (hsub : Set.Icc (h * (k - 1) + 1) ((h + k - 1).choose (k - 1)) ⊆ sumsetSizeRange ℤ h k) :
    missingSumsetSizes h k = ∅ := by
  have hunion := missingSumsetSizes_union_sumsetSizeRange (h := h) hk
  have hdisj := disjoint_missingSumsetSizes_sumsetSizeRange h k
  exact Set.eq_empty_iff_forall_notMem.mpr fun m hm ↦
    Set.disjoint_left.mp hdisj hm (hsub (hunion ▸ Or.inl hm))

/-- At `k = 1`, there are no missing sumset sizes (`missingSumsetSizes h 1 = ∅` for all `h`). -/
theorem missingSumsetSizes_int_one_right (h : ℕ) :
    missingSumsetSizes h 1 = ∅ := by
  refine missingSumsetSizes_eq_empty_of_Icc_subset le_rfl ?_
  rw [sumsetSizeRange_int_one_right]
  intro m hm
  rw [Set.mem_Icc] at hm
  simp only [Nat.sub_self, mul_zero, zero_add, Nat.choose_zero_right] at hm
  exact Set.mem_singleton_iff.mpr (by omega)

/-- At `h = 1`, there are no missing sumset sizes (`missingSumsetSizes 1 k = ∅` for `1 ≤ k`). -/
theorem missingSumsetSizes_int_one_left {k : ℕ} (hk : 1 ≤ k) :
    missingSumsetSizes 1 k = ∅ := by
  refine missingSumsetSizes_eq_empty_of_Icc_subset hk ?_
  rw [sumsetSizeRange_int_one_left]
  intro m hm
  rw [Set.mem_Icc] at hm
  have hlo : 1 * (k - 1) + 1 = k := by omega
  have hhi : (1 + k - 1).choose (k - 1) = k := by
    have h1 : 1 + k - 1 = k := by omega
    have h2 : k - 1 ≤ k := by omega
    have h3 : k - (k - 1) = 1 := by omega
    rw [h1, ← Nat.choose_symm h2, h3, Nat.choose_one_right]
  rw [hlo, hhi] at hm
  exact Set.mem_singleton_iff.mpr (by omega)

/-- At `k = 2`, there are no missing sumset sizes (`missingSumsetSizes h 2 = ∅` for all `h`). -/
theorem missingSumsetSizes_int_two_right (h : ℕ) :
    missingSumsetSizes h 2 = ∅ := by
  refine missingSumsetSizes_eq_empty_of_Icc_subset (by decide) ?_
  rw [sumsetSizeRange_int_two_right]
  intro m hm
  rw [Set.mem_Icc] at hm
  have hlo : h * (2 - 1) + 1 = h + 1 := by omega
  have hhi : (h + 2 - 1).choose (2 - 1) = h + 1 := Nat.choose_one_right (h + 1)
  rw [hlo, hhi] at hm
  exact Set.mem_singleton_iff.mpr (by omega)

/-- At `h = 2` (Erdős–Szemerédi regime), there are no missing sumset sizes
(`missingSumsetSizes 2 k = ∅` for `1 ≤ k`). -/
theorem missingSumsetSizes_int_two_left {k : ℕ} (hk : 1 ≤ k) :
    missingSumsetSizes 2 k = ∅ := by
  refine missingSumsetSizes_eq_empty_of_Icc_subset hk ?_
  rw [sumsetSizeRange_int_two_left hk]
  intro m hm
  rw [Set.mem_Icc] at hm ⊢
  have hlo : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
  have hhi : (2 + k - 1).choose (k - 1) = (k + 1).choose 2 := by
    have h1 : 2 + k - 1 = k + 1 := by omega
    have h2 : k - 1 ≤ k + 1 := by omega
    have h3 : k + 1 - (k - 1) = 2 := by omega
    rw [h1, ← Nat.choose_symm h2, h3]
  omega

/-- At `k = 3`, `missingSumsetSizes h 3` is the complement of the triangular
differences `(h + 2).choose 2 - i₀.choose 2` (`1 ≤ i₀ ≤ h`) inside
`Set.Icc (2 * h + 1) ((h + 2).choose 2)`. -/
theorem missingSumsetSizes_int_three_right {h : ℕ} (hh : 1 ≤ h) :
    missingSumsetSizes h 3 =
      Set.Icc (2 * h + 1) ((h + 2).choose 2) \
        {m : ℕ | ∃ i₀ ∈ Set.Icc 1 h, m = (h + 2).choose 2 - i₀.choose 2} := by
  rw [missingSumsetSizes_def, sumsetSizeRange_int_three_right hh]
  have hlo : h * (3 - 1) + 1 = 2 * h + 1 := by omega
  rw [hlo]
  rfl

/-- Explicit missing sumset size at `h = 3, k = 3`: `missingSumsetSizes 3 3 = {8}`. -/
theorem missingSumsetSizes_int_three_three :
    missingSumsetSizes 3 3 = {8} := by
  ext m
  simp only [mem_missingSumsetSizes_iff, sumsetSizeRange_int_three_three, Set.mem_Icc,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  have hc : (3 + 3 - 1).choose (3 - 1) = 10 := by decide
  rw [hc]
  omega

/-- Universal structural gap above the arithmetic-progression minimum: for `3 ≤ h` and `2 ≤ k`,
`h * (k - 1) + 2` never belongs to `sumsetSizeRange ℤ h k`. -/
theorem mul_sub_one_add_two_notMem_sumsetSizeRange {h k : ℕ} (hh : 3 ≤ h) (hk : 2 ≤ k) :
    h * (k - 1) + 2 ∉ sumsetSizeRange ℤ h k := by
  rw [mem_sumsetSizeRange_iff]
  rintro ⟨A, hA, hcard⟩
  let B : Finset ℤ := (h - 1) • A
  have hA1 : 1 ≤ #A := by omega
  have hA2 : 2 ≤ #A := by omega
  have hsplit : h • A = B + A := by
    dsimp [B]
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ h), succ_nsmul]
  have hB_lo : (h - 1) * (k - 1) + 1 ≤ #B := by
    have hge := card_nsmul_ge_of_card_pos (h := h - 1) hA1
    rwa [hA] at hge
  have hB2 : 2 ≤ #B := by
    have hm1 : 2 ≤ h - 1 := by omega
    have hk1 : 1 ≤ k - 1 := by omega
    nlinarith
  have hadd_lo : #B + #A - 1 ≤ #(B + A) :=
    PaperLib.Finset.card_add_ge_of_nonempty (Finset.card_pos.mp (by omega))
      (Finset.card_pos.mp hA1)
  rw [← hsplit, hcard, hA] at hadd_lo
  have hmul_id : (h - 1) * (k - 1) + (k - 1) = h * (k - 1) := by
    conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ h)]
    ring
  have hAp : IsIntArithProg A := by
    rcases eq_or_lt_of_le hB_lo with hB_eq1 | hB_gt1
    · refine (card_nsmul_eq_iff_isIntArithProg (h := h - 1) (by omega) hA1
        (Or.inl (by omega))).mp ?_
      rw [hA]
      exact hB_eq1.symm
    · have hB_eq2 : #B = (h - 1) * (k - 1) + 2 := by omega
      refine isIntArithProg_of_card_add_eq hA2 hB2 ?_
      rw [← hsplit, hcard, hB_eq2, hA]
      omega
  have hAp_card := hAp.card_nsmul_eq hA1 h
  rw [hA, hcard] at hAp_card
  omega

/-- For `3 ≤ h` and `3 ≤ k`, `h * (k - 1) + 2` always belongs to
`missingSumsetSizes h k`, explaining why missing sumset sizes exist throughout the
regime `h ≥ 3, k ≥ 3`. -/
theorem mul_sub_one_add_two_mem_missingSumsetSizes {h k : ℕ} (hh : 3 ≤ h) (hk : 3 ≤ k) :
    h * (k - 1) + 2 ∈ missingSumsetSizes h k := by
  rw [mem_missingSumsetSizes_iff]
  refine ⟨⟨by omega, ?_⟩, mul_sub_one_add_two_notMem_sumsetSizeRange hh (by omega)⟩
  let W : Finset ℤ := insert (k : ℤ) (Finset.Icc (0 : ℤ) ((k : ℤ) - 2))
  have hk_not : (k : ℤ) ∉ Finset.Icc (0 : ℤ) ((k : ℤ) - 2) := by
    rw [Finset.mem_Icc]
    omega
  have hW_card : #W = k := by
    rw [Finset.card_insert_of_notMem hk_not, Int.card_Icc]
    omega
  have hW_bounds := basicIneq_int (h := h) hW_card (by omega : 1 ≤ k)
  have hW_not_ap : ¬ IsIntArithProg W := by
    intro hAp
    have hAff := (isIntArithProg_iff_isAffineEquiv_Icc (by omega : 1 ≤ #W)).mp hAp
    rw [hW_card] at hAff
    exact PaperLib.Finset.Icc_not_isAffineEquiv_Icc_union_succ hk hAff.symm
  have hW_ne1 : #(h • W) ≠ h * (k - 1) + 1 := by
    intro heq
    apply hW_not_ap
    refine (card_nsmul_eq_iff_isIntArithProg (A := W) (h := h) (by omega) (by omega)
      (Or.inl (by omega))).mp ?_
    rwa [hW_card]
  have hW_ne2 : #(h • W) ≠ h * (k - 1) + 2 := by
    intro heq
    exact mul_sub_one_add_two_notMem_sumsetSizeRange hh (by omega)
      (mem_sumsetSizeRange_iff.mpr ⟨W, hW_card, heq⟩)
  omega

/-- For every `3 ≤ h` and `3 ≤ k`, `missingSumsetSizes h k` is nonempty. -/
theorem missingSumsetSizes_nonempty {h k : ℕ} (hh : 3 ≤ h) (hk : 3 ≤ k) :
    (missingSumsetSizes h k).Nonempty :=
  ⟨h * (k - 1) + 2, mul_sub_one_add_two_mem_missingSumsetSizes hh hk⟩

/-- Combining Open Problems 1 and 2 with `mul_sub_one_add_two_notMem_sumsetSizeRange` yields the
exact evaluation
`sumsetSizeRange ℤ 3 4 = {10, 12, 13, 14, 15, 16, 17, 18, 19, 20}`. -/
theorem sumsetSizeRange_int_three_four :
    sumsetSizeRange ℤ 3 4 = {10, 12, 13, 14, 15, 16, 17, 18, 19, 20} := by
  have hsub1 := hadicParamSumsetSizeSet_subset_sumsetSizeRange (h := 3) le_rfl
  have hsub2 := twoStepSumsetSizeSet_subset_sumsetSizeRange 3
  rw [hadicParamSumsetSizeSet_three] at hsub1
  rw [twoStepSumsetSizeSet_three] at hsub2
  have hnot11 : 11 ∉ sumsetSizeRange ℤ 3 4 :=
    mul_sub_one_add_two_notMem_sumsetSizeRange (h := 3) (k := 4) le_rfl (by decide)
  refine Set.Subset.antisymm ?_ ?_
  · intro m hm
    have hIcc := sumsetSizeRange_int_four_subset 3 hm
    rw [Set.mem_Icc] at hIcc
    have hc : (3 + 3).choose 3 = 20 := by decide
    rw [hc] at hIcc
    have hne : m ≠ 11 := fun h11 ↦ hnot11 (h11 ▸ hm)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  · intro m hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsub2 (by simp)
    · exact hsub2 (by simp)
    · exact hsub2 (by simp)
    · exact hsub2 (by simp)
    · exact hsub2 (by simp)
    · exact hsub2 (by simp)
    · exact hsub2 (by simp)
    · exact hsub2 (by simp)
    · exact hsub2 (by simp)
    · exact hsub1 (by simp)

/-- Complete missing sumset size evaluation at `h = 3, k = 4`:
`missingSumsetSizes 3 4 = {11}`. -/
theorem missingSumsetSizes_int_three_four :
    missingSumsetSizes 3 4 = {11} := by
  ext m
  simp only [mem_missingSumsetSizes_iff, sumsetSizeRange_int_three_four, Set.mem_Icc,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  have hc : (3 + 4 - 1).choose (4 - 1) = 20 := by decide
  rw [hc]
  omega

end ProblemThree

end Papers.arxiv_2507_08646

end
