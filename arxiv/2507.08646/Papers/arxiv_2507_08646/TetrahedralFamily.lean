module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Melvyn B. Nathanson, "Additive sumset sizes with tetrahedral differences", arXiv:2507.08646,
https://arxiv.org/abs/2507.08646. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2507_08646/README.md. -/

public import Papers.arxiv_2507_08646.Basic

/-!
# The $h$-Adic Tetrahedral Difference Family

This module constructs and analyzes the explicit $h$-adic family of $4$-element integer sets whose
$h$-fold sumset sizes realize all tetrahedral differences
$\binom{h+3}{3} - \binom{i_0+2}{3}$ for $0 \le i_0 < h$.

## Main declarations

* `Papers.arxiv_2507_08646.hadicShiftParam`, `Papers.arxiv_2507_08646.hadicShiftParam_def`,
  `Papers.arxiv_2507_08646.hadicTopElem`, `Papers.arxiv_2507_08646.hadicTopElem_def`,
  `Papers.arxiv_2507_08646.hadicTopElem_eq_mul`: the $h$-adic shift parameter
  $p = 1 + (i_0 - 1)(h + 1)$ and top element $c = h^2 + h + 1 - p = (h + 1 - i_0)(h + 1)$.
* `Papers.arxiv_2507_08646.hadicFourSet`, `Papers.arxiv_2507_08646.hadicFourSet_def`,
  `Papers.arxiv_2507_08646.hadicBaseTriple`, `Papers.arxiv_2507_08646.hadicBaseTriple_def`,
  `Papers.arxiv_2507_08646.hadicSlice`, `Papers.arxiv_2507_08646.hadicSlice_def`,
  `Papers.arxiv_2507_08646.hadicInterval`, `Papers.arxiv_2507_08646.hadicInterval_def`:
  the $4$-element set $A = \{0, 1, h + 1, c\}$, its base triple $B = \{0, 1, h + 1\}$, its slices
  $L_i = (h - i) B + i c$, and the constituent integer intervals $M_{i, j}$.
* `Papers.arxiv_2507_08646.card_hadicFourSet`, `Papers.arxiv_2507_08646.card_hadicBaseTriple`,
  `Papers.arxiv_2507_08646.isAddSidonOfOrder_hadicFourSet_zero`,
  `Papers.arxiv_2507_08646.isAddSidonOfOrder_hadicBaseTriple`,
  `Papers.arxiv_2507_08646.card_hadicSlice`: cardinalities and additive $B_h[1]$ properties via
  base-$(h + 1)$ representation uniqueness.
* `Papers.arxiv_2507_08646.nsmul_hadicFourSet_eq_biUnion`,
  `Papers.arxiv_2507_08646.hadicSlice_eq_biUnion_hadicInterval`,
  `Papers.arxiv_2507_08646.mem_hadicSlice`, `Papers.arxiv_2507_08646.hadicSlice_nonempty`,
  `Papers.arxiv_2507_08646.min'_hadicSlice`, `Papers.arxiv_2507_08646.max'_hadicSlice`,
  `Papers.arxiv_2507_08646.max'_hadicSlice_lt_min'_succ_iff`: slice and interval
  decompositions, Euclidean-division membership criterion, extrema, and separation threshold.
* `Papers.arxiv_2507_08646.card_biUnion_hadicSlice_top`,
  `Papers.arxiv_2507_08646.disjoint_biUnion_hadicSlice_bottom_top`,
  `Papers.arxiv_2507_08646.hadicSlice_inter_eq`,
  `Papers.arxiv_2507_08646.card_hadicSlice_inter_succ`,
  `Papers.arxiv_2507_08646.hadicSlice_sdiff_subset`,
  `Papers.arxiv_2507_08646.card_biUnion_hadicSlice_bottom`: disjointness of the upper slices,
  exact intersection structure of overlapping lower slices, and cardinality formulas.
* `Papers.arxiv_2507_08646.card_nsmul_hadicFourSet`,
  `Papers.arxiv_2507_08646.card_nsmul_hadicFourSet_three_two`,
  `Papers.arxiv_2507_08646.tetrahedral_diff_mem_sumsetSizeRange`,
  `Papers.arxiv_2507_08646.tetrahedral_diff_subset_sumsetSizeRange`: exact sumset size of the
  $h$-adic family, a concrete witness at $h = 3, i_0 = 2$, and inclusion of all tetrahedral
  differences in `sumsetSizeRange ℤ h 4`.

## Source correspondence

Corresponds to Section 2 (`\label{h-adic:theorem:main}` and intermediate steps
`\eqref{h-adic:Li}`, `\eqref{h-adic:Li-size}`, `\eqref{h-adic:TopHalf}`,
`\eqref{h-adic:BottomHalf}`, `\eqref{h-adic:q}`, `\eqref{h-adic:Lt-intersect}`,
`\eqref{h-adic:L1-intersect}`) and the target tetrahedral-difference inclusion in Section 1 of
`Nathanson-Tetrahedral_differences.tex` (`arXiv:2507.08646`).

## Formalization Notes

* In the $h = 1$ case of the proof of `\label{h-adic:theorem:main}`, the source text writes
  $i_0 = 1$, whereas $i_0 \in [0, h - 1]$ forces $i_0 = 0$ (giving $p = -1$, $c = 4$, and
  $A = \{0, 1, 2, 4\}$).
* In the $i_0 = 0$ case, the source text refers to $\{0, 1, h + 1, (h + 1)^2\}$ as a "$B_4$-set"
  rather than a $B_h$-set.
* In the intersection computation for $L_i \cap L_{i+t}$, the source text states
  $i \in [1, h-1]$ and writes $A_i, A_{i+t}$ in three displays instead of $L_i, L_{i+t}$; the
  computation applies uniformly on $i \in [0, h - 1]$ (with empty union when the upper index is
  negative).
-/

@[expose] public section

namespace Papers.arxiv_2507_08646

open Finset
open PaperLib.Finset
open scoped Pointwise

section FamilyDefs

/-- The $h$-adic shift parameter `p = 1 + (i₀ - 1) * (h + 1)`. -/
def hadicShiftParam (h i₀ : ℕ) : ℤ :=
  1 + ((i₀ : ℤ) - 1) * ((h : ℤ) + 1)

/-- Definitional equality unfolding `hadicShiftParam`. -/
theorem hadicShiftParam_def (h i₀ : ℕ) :
    hadicShiftParam h i₀ = 1 + ((i₀ : ℤ) - 1) * ((h : ℤ) + 1) :=
  rfl

/-- The top element `c = h^2 + h + 1 - p` of the $h$-adic $4$-element set. -/
def hadicTopElem (h i₀ : ℕ) : ℤ :=
  (h : ℤ) ^ 2 + (h : ℤ) + 1 - hadicShiftParam h i₀

/-- Definitional equality unfolding `hadicTopElem`. -/
theorem hadicTopElem_def (h i₀ : ℕ) :
    hadicTopElem h i₀ = (h : ℤ) ^ 2 + (h : ℤ) + 1 - hadicShiftParam h i₀ :=
  rfl

/-- Factored form `hadicTopElem h i₀ = (h + 1 - i₀) * (h + 1)`. -/
theorem hadicTopElem_eq_mul (h i₀ : ℕ) :
    hadicTopElem h i₀ = ((h : ℤ) + 1 - (i₀ : ℤ)) * ((h : ℤ) + 1) := by
  rw [hadicTopElem_def, hadicShiftParam_def]
  ring

/-- The $h$-adic $4$-element set `A = {0, 1, h + 1, c}`. -/
def hadicFourSet (h i₀ : ℕ) : Finset ℤ :=
  {0, 1, (h : ℤ) + 1, hadicTopElem h i₀}

/-- Definitional equality unfolding `hadicFourSet`. -/
theorem hadicFourSet_def (h i₀ : ℕ) :
    hadicFourSet h i₀ = {0, 1, (h : ℤ) + 1, hadicTopElem h i₀} :=
  rfl

/-- The base triple `B = {0, 1, h + 1}` inside `hadicFourSet h i₀`. -/
def hadicBaseTriple (h : ℕ) : Finset ℤ :=
  {0, 1, (h : ℤ) + 1}

/-- Definitional equality unfolding `hadicBaseTriple`. -/
theorem hadicBaseTriple_def (h : ℕ) :
    hadicBaseTriple h = {0, 1, (h : ℤ) + 1} :=
  rfl

/-- The $i$-th slice `L_i = (h - i) • B + {i * c}` of the $h$-fold sumset `h • A`. -/
def hadicSlice (h i₀ i : ℕ) : Finset ℤ :=
  (h - i) • hadicBaseTriple h + {(i : ℤ) * hadicTopElem h i₀}

/-- Definitional equality unfolding `hadicSlice`. -/
theorem hadicSlice_def (h i₀ i : ℕ) :
    hadicSlice h i₀ i = (h - i) • hadicBaseTriple h + {(i : ℤ) * hadicTopElem h i₀} :=
  rfl

/-- The constituent integer interval `M_{i, j} = (h + (h - i₀) * i - j) * (h + 1) + [0, j]`
inside `hadicSlice h i₀ i`. -/
def hadicInterval (h i₀ i j : ℕ) : Finset ℤ :=
  Finset.Icc (((h : ℤ) + ((h : ℤ) - i₀) * i - j) * ((h : ℤ) + 1))
    (((h : ℤ) + ((h : ℤ) - i₀) * i - j) * ((h : ℤ) + 1) + j)

/-- Definitional equality unfolding `hadicInterval`. -/
theorem hadicInterval_def (h i₀ i j : ℕ) :
    hadicInterval h i₀ i j =
      Finset.Icc (((h : ℤ) + ((h : ℤ) - i₀) * i - j) * ((h : ℤ) + 1))
        (((h : ℤ) + ((h : ℤ) - i₀) * i - j) * ((h : ℤ) + 1) + j) :=
  rfl

end FamilyDefs

section BaseCases

private lemma hadicFourSet_eq_insert (h i₀ : ℕ) :
    hadicFourSet h i₀ = insert (hadicTopElem h i₀) (hadicBaseTriple h) := by
  rw [hadicFourSet_def, hadicBaseTriple_def]
  ext x
  simp only [mem_insert, mem_singleton]
  tauto

/-- For `1 ≤ h`, the base triple `hadicBaseTriple h = {0, 1, h + 1}` has cardinality `3`. -/
theorem card_hadicBaseTriple {h : ℕ} (hh : 1 ≤ h) : #(hadicBaseTriple h) = 3 := by
  rw [hadicBaseTriple_def]
  have h0_not : (0 : ℤ) ∉ ({1, (h : ℤ) + 1} : Finset ℤ) := by
    simp only [mem_insert, mem_singleton]
    omega
  have h1_ne : (1 : ℤ) ≠ (h : ℤ) + 1 := by omega
  rw [card_insert_of_notMem h0_not, card_pair h1_ne]

/-- For `1 ≤ h` and `i₀ < h`, `hadicFourSet h i₀` has cardinality `4`. -/
theorem card_hadicFourSet {h i₀ : ℕ} (hh : 1 ≤ h) (hi₀ : i₀ < h) :
    #(hadicFourSet h i₀) = 4 := by
  rw [hadicFourSet_eq_insert]
  have htop_gt : (h : ℤ) + 1 < hadicTopElem h i₀ := by
    rw [hadicTopElem_eq_mul]
    have h1 : (2 : ℤ) ≤ (h : ℤ) + 1 - (i₀ : ℤ) := by omega
    have h2 : (2 : ℤ) ≤ (h : ℤ) + 1 := by omega
    nlinarith
  have hnot : hadicTopElem h i₀ ∉ hadicBaseTriple h := by
    rw [hadicBaseTriple_def]
    simp only [mem_insert, mem_singleton]
    omega
  rw [card_insert_of_notMem hnot, card_hadicBaseTriple hh]

private lemma multiset_card_sum_of_subset_four {b : ℕ} (hb : 2 ≤ b) {s : Multiset ℤ}
    (hs : ∀ a ∈ s, a ∈ ({0, 1, (b : ℤ), (b : ℤ) ^ 2} : Finset ℤ)) :
    s.card = s.count 0 + s.count 1 + s.count (b : ℤ) + s.count ((b : ℤ) ^ 2) ∧
      s.sum = (s.count 1 : ℤ) + (s.count (b : ℤ) : ℤ) * (b : ℤ) +
        (s.count ((b : ℤ) ^ 2) : ℤ) * (b : ℤ) ^ 2 := by
  have h01 : (0 : ℤ) ≠ 1 := by omega
  have h0b : (0 : ℤ) ≠ (b : ℤ) := by omega
  have h0b2 : (0 : ℤ) ≠ (b : ℤ) ^ 2 := by nlinarith
  have h1b : (1 : ℤ) ≠ (b : ℤ) := by omega
  have h1b2 : (1 : ℤ) ≠ (b : ℤ) ^ 2 := by nlinarith
  have hbb2 : (b : ℤ) ≠ (b : ℤ) ^ 2 := by nlinarith
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a ∈ ({0, 1, (b : ℤ), (b : ℤ) ^ 2} : Finset ℤ) :=
      hs a (Multiset.mem_cons_self a s)
    obtain ⟨ihc, ihs⟩ := ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.count_cons_self,
        Multiset.count_cons_of_ne h01.symm, Multiset.count_cons_of_ne h0b.symm,
        Multiset.count_cons_of_ne h0b2.symm]
      refine ⟨by omega, by linarith⟩
    · simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.count_cons_self,
        Multiset.count_cons_of_ne h01, Multiset.count_cons_of_ne h1b.symm,
        Multiset.count_cons_of_ne h1b2.symm]
      refine ⟨by omega, ?_⟩
      push_cast
      linarith
    · simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.count_cons_self,
        Multiset.count_cons_of_ne h0b, Multiset.count_cons_of_ne h1b,
        Multiset.count_cons_of_ne hbb2.symm]
      refine ⟨by omega, ?_⟩
      push_cast
      linarith
    · simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.count_cons_self,
        Multiset.count_cons_of_ne h0b2, Multiset.count_cons_of_ne h1b2,
        Multiset.count_cons_of_ne hbb2]
      refine ⟨by omega, ?_⟩
      push_cast
      linarith

/-- For `1 ≤ h`, `hadicFourSet h 0 = {0, 1, h + 1, (h + 1)^2}` is an additive $B_h[1]$ set. -/
theorem isAddSidonOfOrder_hadicFourSet_zero {h : ℕ} (hh : 1 ≤ h) :
    Set.IsAddSidonOfOrder (hadicFourSet h 0 : Set ℤ) h 1 := by
  rw [Set.isAddSidonOfOrder_iff]
  let b : ℕ := h + 1
  have hb : 2 ≤ b := by omega
  have hfour_eq : hadicFourSet h 0 = {0, 1, (b : ℤ), (b : ℤ) ^ 2} := by
    rw [hadicFourSet_def]
    have htop : hadicTopElem h 0 = (b : ℤ) ^ 2 := by
      rw [hadicTopElem_eq_mul]
      push_cast [b]
      ring
    rw [htop]
    push_cast [b]
    rfl
  intro p F hF
  refine card_le_one.mpr fun m₁ hm₁ m₂ hm₂ ↦ ?_
  have hsub₁ : ∀ a ∈ (m₁ : Multiset ℤ), a ∈ ({0, 1, (b : ℤ), (b : ℤ) ^ 2} : Finset ℤ) := by
    intro a ha
    rw [← mem_coe, ← hfour_eq]
    exact (hF m₁ hm₁).1 a ha
  have hsub₂ : ∀ a ∈ (m₂ : Multiset ℤ), a ∈ ({0, 1, (b : ℤ), (b : ℤ) ^ 2} : Finset ℤ) := by
    intro a ha
    rw [← mem_coe, ← hfour_eq]
    exact (hF m₂ hm₂).1 a ha
  obtain ⟨hc₁, hs₁⟩ := multiset_card_sum_of_subset_four hb hsub₁
  obtain ⟨hc₂, hs₂⟩ := multiset_card_sum_of_subset_four hb hsub₂
  have hlen₁ : (m₁ : Multiset ℤ).card = h := m₁.2
  have hlen₂ : (m₂ : Multiset ℤ).card = h := m₂.2
  set k₀ := (m₁ : Multiset ℤ).count 0
  set k₁ := (m₁ : Multiset ℤ).count 1
  set k₂ := (m₁ : Multiset ℤ).count (b : ℤ)
  set k₃ := (m₁ : Multiset ℤ).count ((b : ℤ) ^ 2)
  set l₀ := (m₂ : Multiset ℤ).count 0
  set l₁ := (m₂ : Multiset ℤ).count 1
  set l₂ := (m₂ : Multiset ℤ).count (b : ℤ)
  set l₃ := (m₂ : Multiset ℤ).count ((b : ℤ) ^ 2)
  have hk_lt1 : k₁ < b := by omega
  have hl_lt1 : l₁ < b := by omega
  have hk_lt2 : k₂ < b := by omega
  have hl_lt2 : l₂ < b := by omega
  have hsum_int : (k₁ : ℤ) + (k₂ : ℤ) * (b : ℤ) + (k₃ : ℤ) * (b : ℤ) ^ 2 =
      (l₁ : ℤ) + (l₂ : ℤ) * (b : ℤ) + (l₃ : ℤ) * (b : ℤ) ^ 2 := by
    linarith [(hF m₁ hm₁).2, (hF m₂ hm₂).2]
  have hsum_nat : k₁ + b * (k₂ + b * k₃) = l₁ + b * (l₂ + b * l₃) := by
    have hnat : k₁ + k₂ * b + k₃ * b ^ 2 = l₁ + l₂ * b + l₃ * b ^ 2 := by
      exact_mod_cast hsum_int
    linarith
  have hmod1 : (k₁ + b * (k₂ + b * k₃)) % b = (l₁ + b * (l₂ + b * l₃)) % b :=
    congrArg (· % b) hsum_nat
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hk_lt1, Nat.mod_eq_of_lt hl_lt1] at hmod1
  have htail2 : k₂ + b * k₃ = l₂ + b * l₃ := by
    have hmul : b * (k₂ + b * k₃) = b * (l₂ + b * l₃) := by omega
    exact Nat.mul_left_cancel (by omega) hmul
  have hmod2 : (k₂ + b * k₃) % b = (l₂ + b * l₃) % b := congrArg (· % b) htail2
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hk_lt2, Nat.mod_eq_of_lt hl_lt2] at hmod2
  have hk3 : k₃ = l₃ := by
    have hmul : b * k₃ = b * l₃ := by omega
    exact Nat.mul_left_cancel (by omega) hmul
  have hk0 : k₀ = l₀ := by omega
  have hcoe : (m₁ : Multiset ℤ) = (m₂ : Multiset ℤ) := by
    ext x
    by_cases hx : x ∈ ({0, 1, (b : ℤ), (b : ℤ) ^ 2} : Finset ℤ)
    · simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    · have hx₁ : x ∉ (m₁ : Multiset ℤ) := fun hxm ↦ hx (hsub₁ x hxm)
      have hx₂ : x ∉ (m₂ : Multiset ℤ) := fun hxm ↦ hx (hsub₂ x hxm)
      rw [Multiset.count_eq_zero.mpr hx₁, Multiset.count_eq_zero.mpr hx₂]
  exact Subtype.ext hcoe

/-- For `1 ≤ h` and `m ≤ h`, the base triple `hadicBaseTriple h` is an additive $B_m[1]$ set. -/
theorem isAddSidonOfOrder_hadicBaseTriple {h m : ℕ} (hh : 1 ≤ h) (hm : m ≤ h) :
    Set.IsAddSidonOfOrder (hadicBaseTriple h : Set ℤ) m 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact Set.isAddSidonOfOrder_zero le_rfl
  · have hsub : (hadicBaseTriple h : Set ℤ) ⊆ (hadicFourSet h 0 : Set ℤ) := by
      intro x hx
      rw [mem_coe, hadicFourSet_eq_insert]
      exact mem_insert_of_mem (mem_coe.mp hx)
    have htop : Set.IsAddSidonOfOrder (hadicBaseTriple h : Set ℤ) h 1 :=
      (isAddSidonOfOrder_hadicFourSet_zero hh).mono hsub
    have hdown : ∀ k : ℕ, ∀ {n : ℕ}, 1 ≤ n → n + k = h →
        Set.IsAddSidonOfOrder (hadicBaseTriple h : Set ℤ) n 1 := by
      intro k
      induction k with
      | zero =>
        intro n _ hnh
        simpa [Nat.add_zero] using hnh ▸ htop
      | succ k ih =>
        intro n hn hnk
        exact (ih (by omega) (by omega)).of_succ hn
    exact hdown (h - m) hm_pos (Nat.add_sub_of_le hm)

/-- Cardinality formula `\eqref{h-adic:Li-size}`: for `1 ≤ h`,
`#(hadicSlice h i₀ i) = (h - i + 2).choose 2`. -/
theorem card_hadicSlice {h i₀ i : ℕ} (hh : 1 ≤ h) :
    #(hadicSlice h i₀ i) = (h - i + 2).choose 2 := by
  rw [hadicSlice_def, add_singleton, card_vadd_finset]
  have hB_pos : 1 ≤ #(hadicBaseTriple h) := by
    rw [card_hadicBaseTriple hh]
    omega
  have hsidon : Set.IsAddSidonOfOrder (hadicBaseTriple h : Set ℤ) (h - i) 1 :=
    isAddSidonOfOrder_hadicBaseTriple hh (Nat.sub_le h i)
  have hcard := card_nsmul_eq_choose_of_isAddSidonOfOrder hB_pos hsidon
  rw [card_hadicBaseTriple hh] at hcard
  simpa using hcard

end BaseCases

section SliceStructure

/-- Binomial slice decomposition of `h • hadicFourSet h i₀`. -/
theorem nsmul_hadicFourSet_eq_biUnion (h i₀ : ℕ) :
    h • hadicFourSet h i₀ = (Finset.range (h + 1)).biUnion (hadicSlice h i₀) := by
  rw [hadicFourSet_eq_insert, nsmul_insert_singleton_eq_biUnion]
  refine biUnion_congr rfl fun i _ ↦ ?_
  rw [hadicSlice_def, nsmul_eq_mul]

private lemma nsmul_hadicBaseTriple_eq_biUnion (h m : ℕ) :
    m • hadicBaseTriple h =
      (Finset.range (m + 1)).biUnion fun j ↦
        Finset.Icc (((m : ℤ) - j) * ((h : ℤ) + 1)) (((m : ℤ) - j) * ((h : ℤ) + 1) + j) := by
  have hsplit : hadicBaseTriple h = {((h : ℤ) + 1)} ∪ Finset.Icc (0 : ℤ) 1 := by
    rw [hadicBaseTriple_def]
    ext x
    simp only [mem_insert, mem_singleton, mem_union, mem_Icc]
    omega
  rw [hsplit, nsmul_union_eq_biUnion]
  refine biUnion_congr rfl fun j hj ↦ ?_
  rw [mem_range] at hj
  rw [nsmul_singleton, nsmul_eq_mul, nsmul_Icc_int (by omega : (0 : ℤ) ≤ 1) j, mul_zero, mul_one]
  have hij : ((m - j : ℕ) : ℤ) = (m : ℤ) - (j : ℤ) := by omega
  ext z
  simp only [mem_add, mem_singleton, mem_Icc]
  constructor
  · rintro ⟨x, rfl, y, ⟨hy0, hy1⟩, rfl⟩
    rw [hij]
    omega
  · rintro ⟨hz1, hz2⟩
    refine ⟨((m - j : ℕ) : ℤ) * ((h : ℤ) + 1), rfl,
      z - ((m - j : ℕ) : ℤ) * ((h : ℤ) + 1), ⟨?_, ?_⟩, ?_⟩ <;>
    · rw [hij] at *
      omega

/-- Interval union decomposition `\eqref{h-adic:Li}` of each slice `hadicSlice h i₀ i`
for `i ≤ h`. -/
theorem hadicSlice_eq_biUnion_hadicInterval {h i₀ i : ℕ} (hi : i ≤ h) :
    hadicSlice h i₀ i = (Finset.range (h - i + 1)).biUnion (hadicInterval h i₀ i) := by
  rw [hadicSlice_def, nsmul_hadicBaseTriple_eq_biUnion h (h - i)]
  have htop := hadicTopElem_eq_mul h i₀
  have hhi : ((h - i : ℕ) : ℤ) = (h : ℤ) - (i : ℤ) := by omega
  have hshift : ∀ j : ℕ,
      ((h : ℤ) + ((h : ℤ) - (i₀ : ℤ)) * (i : ℤ) - (j : ℤ)) * ((h : ℤ) + 1) =
        (((h - i : ℕ) : ℤ) - (j : ℤ)) * ((h : ℤ) + 1) + (i : ℤ) * hadicTopElem h i₀ := by
    intro j
    rw [htop, hhi]
    ring
  ext z
  simp only [mem_add, mem_biUnion, mem_range, mem_singleton, mem_Icc, hadicInterval_def]
  constructor
  · rintro ⟨u, ⟨j, hj, hu1, hu2⟩, v, rfl, rfl⟩
    refine ⟨j, hj, ?_⟩
    have hs := hshift j
    omega
  · rintro ⟨j, hj, hz1, hz2⟩
    have hs := hshift j
    refine ⟨z - (i : ℤ) * hadicTopElem h i₀, ⟨j, hj, ?_, ?_⟩, (i : ℤ) * hadicTopElem h i₀, rfl,
      sub_add_cancel z _⟩ <;> omega

private lemma ediv_emod_of_mem_hadicInterval {h i₀ i j : ℕ} {n : ℤ}
    (hj : j ≤ h) (hn : n ∈ hadicInterval h i₀ i j) :
    n / ((h : ℤ) + 1) = (h : ℤ) + ((h : ℤ) - i₀) * i - j ∧
      n % ((h : ℤ) + 1) = n - ((h : ℤ) + ((h : ℤ) - i₀) * i - j) * ((h : ℤ) + 1) := by
  rw [hadicInterval_def, mem_Icc] at hn
  set b : ℤ := (h : ℤ) + 1
  set q : ℤ := (h : ℤ) + ((h : ℤ) - i₀) * i - j
  set r : ℤ := n - q * b
  have hlo : q * b ≤ n := hn.1
  have hhi : n ≤ q * b + j := hn.2
  have hb_pos : 0 < b := by omega
  have hr0 : 0 ≤ r := by omega
  have hrb : r < b := by omega
  have hdiv_mod : b * (n / b) + n % b = n := Int.mul_ediv_add_emod n b
  have hmod_nn : 0 ≤ n % b := Int.emod_nonneg n (ne_of_gt hb_pos)
  have hmod_lt : n % b < b := Int.emod_lt_of_pos n hb_pos
  have hbal : b * (n / b - q) = r - n % b := by
    dsimp only [r]
    linarith
  have hdiv : n / b = q := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : b * (n / b - q) ≤ -b := by nlinarith
      linarith
    · have hge : b ≤ b * (n / b - q) := by nlinarith
      linarith
  have hmod : n % b = r := by
    rw [hdiv, sub_self, mul_zero] at hbal
    linarith
  exact ⟨hdiv, hmod⟩

private lemma mem_biUnion_range_hadicInterval {h i₀ i k : ℕ} {n : ℤ}
    (hk : k ≤ h - i + 1) :
    n ∈ (Finset.range k).biUnion (hadicInterval h i₀ i) ↔
      (h : ℤ) + ((h : ℤ) - i₀) * i + 1 - k ≤ n / ((h : ℤ) + 1) ∧
        n / ((h : ℤ) + 1) + n % ((h : ℤ) + 1) ≤ (h : ℤ) + ((h : ℤ) - i₀) * i := by
  have hb_pos : (0 : ℤ) < (h : ℤ) + 1 := by omega
  rw [mem_biUnion]
  constructor
  · rintro ⟨j, hj, hn⟩
    rw [mem_range] at hj
    have hjh : j ≤ h := by omega
    obtain ⟨hdiv, hmod⟩ := ediv_emod_of_mem_hadicInterval hjh hn
    rw [hadicInterval_def, mem_Icc] at hn
    omega
  · rintro ⟨hlo, hhi⟩
    have hr0 : 0 ≤ n % ((h : ℤ) + 1) := Int.emod_nonneg n (ne_of_gt hb_pos)
    set jInt : ℤ := (h : ℤ) + ((h : ℤ) - i₀) * i - n / ((h : ℤ) + 1)
    have hj_ge : n % ((h : ℤ) + 1) ≤ jInt := by omega
    have hj_nn : 0 ≤ jInt := by omega
    have hj_lt : jInt < (k : ℤ) := by omega
    refine ⟨jInt.toNat, mem_range.mpr (by omega), ?_⟩
    rw [hadicInterval_def, mem_Icc]
    have hj_cast : (jInt.toNat : ℤ) = jInt := Int.toNat_of_nonneg hj_nn
    have hq_eq : (h : ℤ) + ((h : ℤ) - i₀) * i - (jInt.toNat : ℤ) = n / ((h : ℤ) + 1) := by
      rw [hj_cast]
      omega
    have hdiv_mod : ((h : ℤ) + 1) * (n / ((h : ℤ) + 1)) + n % ((h : ℤ) + 1) = n :=
      Int.mul_ediv_add_emod n ((h : ℤ) + 1)
    rw [hq_eq]
    constructor <;> nlinarith

private lemma card_biUnion_range_hadicInterval {h i₀ i k : ℕ}
    (hi : i ≤ h) (hk : k ≤ h - i + 1) :
    #((Finset.range k).biUnion (hadicInterval h i₀ i)) = (k + 1).choose 2 := by
  have hdisj : (Finset.range k : Set ℕ).PairwiseDisjoint (hadicInterval h i₀ i) := by
    intro j₁ hj₁ j₂ hj₂ hne
    rw [mem_coe, mem_range] at hj₁ hj₂
    refine disjoint_left.mpr fun n hn₁ hn₂ ↦ ?_
    have h1 := (ediv_emod_of_mem_hadicInterval (by omega) hn₁).1
    have h2 := (ediv_emod_of_mem_hadicInterval (by omega) hn₂).1
    omega
  rw [card_biUnion hdisj]
  have hterm : ∑ j ∈ Finset.range k, #(hadicInterval h i₀ i j) =
      ∑ j ∈ Finset.range k, (j + 1) := by
    refine sum_congr rfl fun j _ ↦ ?_
    rw [hadicInterval_def, Int.card_Icc]
    omega
  rw [hterm]
  clear hdisj hterm hi hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ (k + 1) 1, Nat.choose_one_right]
    ring

/-- For `i ≤ h`, Euclidean-division characterization of membership in `hadicSlice h i₀ i`:
`n ∈ hadicSlice h i₀ i` if and only if `((h : ℤ) + 1 - i₀) * i ≤ n / (h + 1)` and
`n / (h + 1) + n % (h + 1) ≤ h + (h - i₀) * i`. -/
theorem mem_hadicSlice {h i₀ i : ℕ} {n : ℤ} (hi : i ≤ h) :
    n ∈ hadicSlice h i₀ i ↔
      ((h : ℤ) + 1 - i₀) * i ≤ n / ((h : ℤ) + 1) ∧
        n / ((h : ℤ) + 1) + n % ((h : ℤ) + 1) ≤ (h : ℤ) + ((h : ℤ) - i₀) * i := by
  rw [hadicSlice_eq_biUnion_hadicInterval hi, mem_biUnion_range_hadicInterval le_rfl]
  have hcast : ((h - i + 1 : ℕ) : ℤ) = (h : ℤ) - (i : ℤ) + 1 := by omega
  rw [hcast]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨by nlinarith, h2⟩

private lemma zero_mem_nsmul_hadicBaseTriple (h k : ℕ) :
    (0 : ℤ) ∈ k • hadicBaseTriple h := by
  induction k with
  | zero =>
    rw [zero_nsmul]
    exact mem_zero.mpr rfl
  | succ k ih =>
    rw [succ_nsmul]
    have h0B : (0 : ℤ) ∈ hadicBaseTriple h := by
      rw [hadicBaseTriple_def]
      exact mem_insert_self 0 _
    simpa using add_mem_add ih h0B

/-- Every slice `hadicSlice h i₀ i` is nonempty. -/
theorem hadicSlice_nonempty (h i₀ i : ℕ) : (hadicSlice h i₀ i).Nonempty := by
  rw [hadicSlice_def]
  exact ⟨(i : ℤ) * hadicTopElem h i₀,
    by simpa using add_mem_add (zero_mem_nsmul_hadicBaseTriple h (h - i)) (mem_singleton_self _)⟩

/-- The minimum element of `hadicSlice h i₀ i` is `i * hadicTopElem h i₀`. -/
theorem min'_hadicSlice (h i₀ i : ℕ) :
    (hadicSlice h i₀ i).min' (hadicSlice_nonempty h i₀ i) = (i : ℤ) * hadicTopElem h i₀ := by
  have hnn : ∀ k : ℕ, ∀ x ∈ k • hadicBaseTriple h, (0 : ℤ) ≤ x := by
    intro k
    induction k with
    | zero =>
      intro x hx
      rw [zero_nsmul, mem_zero] at hx
      omega
    | succ k ih =>
      intro x hx
      rw [succ_nsmul, mem_add] at hx
      obtain ⟨y, hy, z, hz, rfl⟩ := hx
      have hz0 : 0 ≤ z := by
        rw [hadicBaseTriple_def] at hz
        simp only [mem_insert, mem_singleton] at hz
        omega
      exact add_nonneg (ih y hy) hz0
  refine le_antisymm ?_ ?_
  · refine min'_le _ _ ?_
    rw [hadicSlice_def, mem_add]
    exact ⟨0, zero_mem_nsmul_hadicBaseTriple h (h - i), (i : ℤ) * hadicTopElem h i₀,
      mem_singleton_self _, zero_add _⟩
  · rw [le_min'_iff]
    intro x hx
    rw [hadicSlice_def, mem_add] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    rw [mem_singleton] at hv
    have hu0 := hnn (h - i) u hu
    omega

/-- For `i ≤ h`, the maximum element of `hadicSlice h i₀ i` is
`(h - i) * (h + 1) + i * hadicTopElem h i₀`. -/
theorem max'_hadicSlice {h i₀ i : ℕ} (hi : i ≤ h) :
    (hadicSlice h i₀ i).max' (hadicSlice_nonempty h i₀ i) =
      ((h : ℤ) - i) * ((h : ℤ) + 1) + (i : ℤ) * hadicTopElem h i₀ := by
  have hle : ∀ k : ℕ, ∀ x ∈ k • hadicBaseTriple h, x ≤ (k : ℤ) * ((h : ℤ) + 1) := by
    intro k
    induction k with
    | zero =>
      intro x hx
      rw [zero_nsmul, mem_zero] at hx
      omega
    | succ k ih =>
      intro x hx
      rw [succ_nsmul, mem_add] at hx
      obtain ⟨y, hy, z, hz, rfl⟩ := hx
      have hz_le : z ≤ (h : ℤ) + 1 := by
        rw [hadicBaseTriple_def] at hz
        simp only [mem_insert, mem_singleton] at hz
        omega
      have hy_le := ih y hy
      push_cast
      linarith
  have htop_mem : ∀ k : ℕ, (k : ℤ) * ((h : ℤ) + 1) ∈ k • hadicBaseTriple h := by
    intro k
    induction k with
    | zero => rw [zero_nsmul]; simp [mem_zero]
    | succ k ih =>
      rw [succ_nsmul]
      have hmemB : (h : ℤ) + 1 ∈ hadicBaseTriple h := by
        rw [hadicBaseTriple_def]
        simp
      have heq : (k : ℤ) * ((h : ℤ) + 1) + ((h : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) * ((h : ℤ) + 1) := by
        push_cast
        ring
      rw [← heq]
      exact add_mem_add ih hmemB
  have hsub : ((h - i : ℕ) : ℤ) = (h : ℤ) - i := by omega
  refine le_antisymm ?_ ?_
  · rw [max'_le_iff]
    intro x hx
    rw [hadicSlice_def, mem_add] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    rw [mem_singleton] at hv
    have hu_le := hle (h - i) u hu
    rw [hsub] at hu_le
    omega
  · refine le_max' _ _ ?_
    rw [hadicSlice_def, mem_add]
    refine ⟨((h - i : ℕ) : ℤ) * ((h : ℤ) + 1), htop_mem (h - i),
      (i : ℤ) * hadicTopElem h i₀, mem_singleton_self _, ?_⟩
    rw [hsub]

/-- Separation threshold between consecutive slices: for `i < h`,
`max' (hadicSlice h i₀ i) < min' (hadicSlice h i₀ (i + 1))` if and only if `i₀ ≤ i`. -/
theorem max'_hadicSlice_lt_min'_succ_iff {h i₀ i : ℕ} (hi : i < h) :
    (hadicSlice h i₀ i).max' (hadicSlice_nonempty h i₀ i) <
      (hadicSlice h i₀ (i + 1)).min' (hadicSlice_nonempty h i₀ (i + 1)) ↔ i₀ ≤ i := by
  rw [max'_hadicSlice (Nat.le_of_lt hi), min'_hadicSlice, hadicTopElem_eq_mul]
  have h1 : ((i + 1 : ℕ) : ℤ) * (((h : ℤ) + 1 - i₀) * ((h : ℤ) + 1)) -
      (((h : ℤ) - i) * ((h : ℤ) + 1) + (i : ℤ) * (((h : ℤ) + 1 - i₀) * ((h : ℤ) + 1))) =
      ((i : ℤ) + 1 - i₀) * ((h : ℤ) + 1) := by
    push_cast
    ring
  have hb_pos : (0 : ℤ) < (h : ℤ) + 1 := by omega
  constructor <;> intro hcond
  · have hpos : 0 < ((i : ℤ) + 1 - i₀) * ((h : ℤ) + 1) := by linarith
    have hfac : 0 < (i : ℤ) + 1 - i₀ := pos_of_mul_pos_left hpos (le_of_lt hb_pos)
    omega
  · have hfac : 0 < (i : ℤ) + 1 - i₀ := by omega
    have hpos : 0 < ((i : ℤ) + 1 - i₀) * ((h : ℤ) + 1) := mul_pos hfac hb_pos
    linarith

private lemma min'_hadicSlice_strictMono {h i₀ : ℕ} (hi₀ : i₀ < h) :
    StrictMono fun i ↦ (hadicSlice h i₀ i).min' (hadicSlice_nonempty h i₀ i) := by
  intro a b hab
  dsimp only
  rw [min'_hadicSlice, min'_hadicSlice, hadicTopElem_eq_mul]
  have htop_pos : 0 < ((h : ℤ) + 1 - i₀) * ((h : ℤ) + 1) := by
    have h1 : (0 : ℤ) < (h : ℤ) + 1 - i₀ := by omega
    have h2 : (0 : ℤ) < (h : ℤ) + 1 := by omega
    exact mul_pos h1 h2
  have habz : (a : ℤ) < (b : ℤ) := Nat.cast_lt.mpr hab
  exact mul_lt_mul_of_pos_right habz htop_pos

private lemma max'_hadicSlice_le_of_le {h i₀ i j : ℕ} (hi₀ : i₀ < h) (hij : i ≤ j) (hj : j ≤ h) :
    (hadicSlice h i₀ i).max' (hadicSlice_nonempty h i₀ i) ≤
      (hadicSlice h i₀ j).max' (hadicSlice_nonempty h i₀ j) := by
  rw [max'_hadicSlice (hij.trans hj), max'_hadicSlice hj, hadicTopElem_eq_mul]
  have hdiff : ((h : ℤ) - j) * ((h : ℤ) + 1) + (j : ℤ) * (((h : ℤ) + 1 - i₀) * ((h : ℤ) + 1)) -
      (((h : ℤ) - i) * ((h : ℤ) + 1) + (i : ℤ) * (((h : ℤ) + 1 - i₀) * ((h : ℤ) + 1))) =
      ((j : ℤ) - i) * ((h : ℤ) - i₀) * ((h : ℤ) + 1) := by
    ring
  have hnn : 0 ≤ ((j : ℤ) - i) * ((h : ℤ) - i₀) * ((h : ℤ) + 1) := by
    have h1 : (0 : ℤ) ≤ (j : ℤ) - i := by omega
    have h2 : (0 : ℤ) ≤ (h : ℤ) - i₀ := by omega
    have h3 : (0 : ℤ) ≤ (h : ℤ) + 1 := by omega
    exact mul_nonneg (mul_nonneg h1 h2) h3
  linarith

private lemma disjoint_hadicSlice_of_max'_lt_min' {h i₀ i j : ℕ}
    (hlt : (hadicSlice h i₀ i).max' (hadicSlice_nonempty h i₀ i) <
      (hadicSlice h i₀ j).min' (hadicSlice_nonempty h i₀ j)) :
    Disjoint (hadicSlice h i₀ i) (hadicSlice h i₀ j) := by
  rw [disjoint_left]
  intro x hxi hxj
  have hle := le_max' _ x hxi
  have hge := min'_le _ x hxj
  omega

/-- Cardinality of the upper slices `\eqref{h-adic:TopHalf}`: for `1 ≤ h` and `i₀ < h`,
`#((Finset.Icc (i₀ + 1) h).biUnion (hadicSlice h i₀)) =`
`∑ i ∈ Finset.Icc (i₀ + 1) h, (h - i + 2).choose 2`. -/
theorem card_biUnion_hadicSlice_top {h i₀ : ℕ} (hh : 1 ≤ h) (hi₀ : i₀ < h) :
    #((Finset.Icc (i₀ + 1) h).biUnion (hadicSlice h i₀)) =
      ∑ i ∈ Finset.Icc (i₀ + 1) h, (h - i + 2).choose 2 := by
  have hdisj : (Finset.Icc (i₀ + 1) h : Set ℕ).PairwiseDisjoint (hadicSlice h i₀) := by
    intro i hi j hj hij
    rw [mem_coe, mem_Icc] at hi hj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine disjoint_hadicSlice_of_max'_lt_min' ?_
      have h1 : (hadicSlice h i₀ i).max' (hadicSlice_nonempty h i₀ i) <
          (hadicSlice h i₀ (i + 1)).min' (hadicSlice_nonempty h i₀ (i + 1)) :=
        (max'_hadicSlice_lt_min'_succ_iff (by omega)).mpr (by omega)
      have h2 : (hadicSlice h i₀ (i + 1)).min' (hadicSlice_nonempty h i₀ (i + 1)) ≤
          (hadicSlice h i₀ j).min' (hadicSlice_nonempty h i₀ j) :=
        (min'_hadicSlice_strictMono hi₀).monotone (by omega)
      exact lt_of_lt_of_le h1 h2
    · refine (disjoint_hadicSlice_of_max'_lt_min' ?_).symm
      have h1 : (hadicSlice h i₀ j).max' (hadicSlice_nonempty h i₀ j) <
          (hadicSlice h i₀ (j + 1)).min' (hadicSlice_nonempty h i₀ (j + 1)) :=
        (max'_hadicSlice_lt_min'_succ_iff (by omega)).mpr (by omega)
      have h2 : (hadicSlice h i₀ (j + 1)).min' (hadicSlice_nonempty h i₀ (j + 1)) ≤
          (hadicSlice h i₀ i).min' (hadicSlice_nonempty h i₀ i) :=
        (min'_hadicSlice_strictMono hi₀).monotone (by omega)
      exact lt_of_lt_of_le h1 h2
  rw [card_biUnion hdisj]
  refine sum_congr rfl fun _ _ ↦ card_hadicSlice hh

/-- The union of lower slices `i ≤ i₀` is disjoint from the union of upper slices
`i₀ + 1 ≤ j ≤ h`. -/
theorem disjoint_biUnion_hadicSlice_bottom_top {h i₀ : ℕ} (hi₀ : i₀ < h) :
    Disjoint ((Finset.range (i₀ + 1)).biUnion (hadicSlice h i₀))
      ((Finset.Icc (i₀ + 1) h).biUnion (hadicSlice h i₀)) := by
  rw [disjoint_biUnion_left]
  intro i hi
  rw [disjoint_biUnion_right]
  intro j hj
  rw [mem_range] at hi
  rw [mem_Icc] at hj
  refine disjoint_hadicSlice_of_max'_lt_min' ?_
  have h1 : (hadicSlice h i₀ i).max' (hadicSlice_nonempty h i₀ i) ≤
      (hadicSlice h i₀ i₀).max' (hadicSlice_nonempty h i₀ i₀) :=
    max'_hadicSlice_le_of_le hi₀ (by omega) (Nat.le_of_lt hi₀)
  have h2 : (hadicSlice h i₀ i₀).max' (hadicSlice_nonempty h i₀ i₀) <
      (hadicSlice h i₀ (i₀ + 1)).min' (hadicSlice_nonempty h i₀ (i₀ + 1)) :=
    (max'_hadicSlice_lt_min'_succ_iff hi₀).mpr le_rfl
  have h3 : (hadicSlice h i₀ (i₀ + 1)).min' (hadicSlice_nonempty h i₀ (i₀ + 1)) ≤
      (hadicSlice h i₀ j).min' (hadicSlice_nonempty h i₀ j) :=
    (min'_hadicSlice_strictMono hi₀).monotone hj.1
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)

/-- Exact union formula `\eqref{h-adic:Lt-intersect}` for the intersection `L_i ∩ L_{i+t}`. -/
theorem hadicSlice_inter_eq {h i₀ i t : ℕ} (hi₀ : i₀ < h) (hit : i + t ≤ h) :
    hadicSlice h i₀ i ∩ hadicSlice h i₀ (i + t) =
      (Finset.range (h + 1 - (i + t + (h - i₀) * t))).biUnion (hadicInterval h i₀ i) := by
  have hi : i ≤ h := by omega
  have hk : h + 1 - (i + t + (h - i₀) * t) ≤ h - i + 1 := by omega
  ext n
  rw [mem_inter, mem_hadicSlice hi, mem_hadicSlice hit, mem_biUnion_range_hadicInterval hk]
  set q := n / ((h : ℤ) + 1)
  set r := n % ((h : ℤ) + 1)
  have h1_le : ((h : ℤ) + 1 - i₀) * i ≤ ((h : ℤ) + 1 - i₀) * ((i + t : ℕ) : ℤ) := by
    have hpos : (0 : ℤ) ≤ (h : ℤ) + 1 - i₀ := by omega
    have hle : (i : ℤ) ≤ ((i + t : ℕ) : ℤ) := by omega
    exact mul_le_mul_of_nonneg_left hle hpos
  have h2_le : (h : ℤ) + ((h : ℤ) - i₀) * i ≤ (h : ℤ) + ((h : ℤ) - i₀) * ((i + t : ℕ) : ℤ) := by
    have hnn : (0 : ℤ) ≤ (h : ℤ) - i₀ := by omega
    have hle : (i : ℤ) ≤ ((i + t : ℕ) : ℤ) := by omega
    linarith [mul_le_mul_of_nonneg_left hle hnn]
  let A : ℕ := i + t + (h - i₀) * t
  have hA_cast : (A : ℤ) = (i : ℤ) + t + ((h : ℤ) - i₀) * t := by
    dsimp only [A]
    have hhi0 : ((h - i₀ : ℕ) : ℤ) = (h : ℤ) - i₀ := by omega
    push_cast
    rw [hhi0]
  have hlo_eq : (h : ℤ) + ((h : ℤ) - i₀) * i + 1 - (h + 1 - A : ℕ) =
      ((h : ℤ) + 1 - i₀) * ((i + t : ℕ) : ℤ) ∨
      (h + 1 - A = 0 ∧
        (h : ℤ) + ((h : ℤ) - i₀) * i + 1 < ((h : ℤ) + 1 - i₀) * ((i + t : ℕ) : ℤ)) := by
    by_cases hle : A ≤ h + 1
    · left
      have hc1 : ((h + 1 - A : ℕ) : ℤ) = (h : ℤ) + 1 - (A : ℤ) := by omega
      rw [hc1, hA_cast]
      push_cast
      ring
    · right
      have hgt : (h : ℤ) + 1 < (A : ℤ) := by omega
      have hcalc : (i : ℤ) + t + ((h : ℤ) - i₀) * t + ((h : ℤ) - i₀) * i =
          ((h : ℤ) + 1 - i₀) * ((i + t : ℕ) : ℤ) := by
        push_cast
        ring
      refine ⟨by omega, ?_⟩
      linarith
  have hr0 : 0 ≤ r := Int.emod_nonneg n (by omega)
  constructor
  · rintro ⟨⟨_, hqr1⟩, ⟨hq2, _⟩⟩
    rcases hlo_eq with heq | ⟨hz, hbig⟩
    · exact ⟨heq ▸ hq2, hqr1⟩
    · exfalso
      linarith
  · rintro ⟨hq_lo, hqr1⟩
    rcases hlo_eq with heq | ⟨hz, _⟩
    · rw [heq] at hq_lo
      exact ⟨⟨h1_le.trans hq_lo, hqr1⟩, ⟨hq_lo, hqr1.trans h2_le⟩⟩
    · exfalso
      change (h : ℤ) + ((h : ℤ) - i₀) * i + 1 - ((h + 1 - A : ℕ) : ℤ) ≤ q at hq_lo
      rw [hz, Nat.cast_zero, sub_zero] at hq_lo
      linarith

/-- Intersection cardinality `\eqref{h-adic:L1-intersect}`: for `i ≤ i₀ < h`,
`#(hadicSlice h i₀ i ∩ hadicSlice h i₀ (i + 1)) = (i₀ + 1 - i).choose 2`. -/
theorem card_hadicSlice_inter_succ {h i₀ i : ℕ} (hi₀ : i₀ < h) (hi : i ≤ i₀) :
    #(hadicSlice h i₀ i ∩ hadicSlice h i₀ (i + 1)) = (i₀ + 1 - i).choose 2 := by
  rw [hadicSlice_inter_eq hi₀ (by omega : i + 1 ≤ h)]
  have hk_eq : h + 1 - (i + 1 + (h - i₀) * 1) = i₀ - i := by omega
  rw [hk_eq, card_biUnion_range_hadicInterval (by omega) (by omega)]
  have hchoose : i₀ - i + 1 = i₀ + 1 - i := by omega
  rw [hchoose]

/-- Monotonicity of slice differences: for `i₀ < h`, `1 ≤ t`, and `t ≤ h - i`,
`hadicSlice h i₀ i \ hadicSlice h i₀ (i + 1) ⊆ hadicSlice h i₀ i \ hadicSlice h i₀ (i + t)`. -/
theorem hadicSlice_sdiff_subset {h i₀ i t : ℕ} (hi₀ : i₀ < h)
    (ht₁ : 1 ≤ t) (ht₂ : t ≤ h - i) :
    hadicSlice h i₀ i \ hadicSlice h i₀ (i + 1) ⊆
      hadicSlice h i₀ i \ hadicSlice h i₀ (i + t) := by
  have hi_lt : i < h := by omega
  have hinter_sub : hadicSlice h i₀ i ∩ hadicSlice h i₀ (i + t) ⊆
      hadicSlice h i₀ i ∩ hadicSlice h i₀ (i + 1) := by
    rw [hadicSlice_inter_eq hi₀ (by omega : i + t ≤ h),
      hadicSlice_inter_eq hi₀ (by omega : i + 1 ≤ h)]
    refine biUnion_subset_biUnion_of_subset_left _ (range_mono ?_)
    have hmul : (h - i₀) * 1 ≤ (h - i₀) * t := Nat.mul_le_mul_left _ ht₁
    omega
  intro x hx
  rw [mem_sdiff] at hx ⊢
  refine ⟨hx.1, fun hxt ↦ ?_⟩
  have hmem := hinter_sub (mem_inter.mpr ⟨hx.1, hxt⟩)
  exact hx.2 (mem_inter.mp hmem).2

/-- Cardinality of the lower slices `\eqref{h-adic:BottomHalf}`: for `1 ≤ h` and `i₀ < h`,
`#((Finset.range (i₀ + 1)).biUnion (hadicSlice h i₀)) =`
`∑ i ∈ Finset.range (i₀ + 1), (h - i + 2).choose 2 -`
`∑ i ∈ Finset.range (i₀ + 1), (i₀ + 1 - i).choose 2`. -/
theorem card_biUnion_hadicSlice_bottom {h i₀ : ℕ} (hh : 1 ≤ h) (hi₀ : i₀ < h) :
    #((Finset.range (i₀ + 1)).biUnion (hadicSlice h i₀)) =
      ∑ i ∈ Finset.range (i₀ + 1), (h - i + 2).choose 2 -
        ∑ i ∈ Finset.range (i₀ + 1), (i₀ + 1 - i).choose 2 := by
  let D : ℕ → Finset ℤ := fun i ↦
    hadicSlice h i₀ i \ (Finset.Icc (i + 1) h).biUnion (hadicSlice h i₀)
  have hD_eq : ∀ i ∈ Finset.range (i₀ + 1),
      D i = hadicSlice h i₀ i \ hadicSlice h i₀ (i + 1) := by
    intro i hi
    rw [mem_range] at hi
    ext x
    simp only [D, mem_sdiff, mem_biUnion, mem_Icc, not_exists, not_and]
    constructor
    · rintro ⟨hx, hnot⟩
      exact ⟨hx, hnot (i + 1) ⟨le_rfl, by omega⟩⟩
    · rintro ⟨hx, hnot1⟩
      refine ⟨hx, fun j hj hxj ↦ ?_⟩
      have hsub := hadicSlice_sdiff_subset hi₀ (i := i) (t := j - i) (by omega) (by omega)
      have hj_eq : i + (j - i) = j := by omega
      have hx_sdiff := hsub (mem_sdiff.mpr ⟨hx, hnot1⟩)
      rw [hj_eq, mem_sdiff] at hx_sdiff
      exact hx_sdiff.2 hxj
  have hunion : (Finset.range (i₀ + 1)).biUnion (hadicSlice h i₀) =
      (Finset.range (i₀ + 1)).biUnion D := by
    refine subset_antisymm ?_
      (biUnion_subset.mpr fun i hi ↦ sdiff_subset.trans (subset_biUnion_of_mem _ hi))
    intro x hx
    rw [mem_biUnion] at hx
    let S := (Finset.range (i₀ + 1)).filter fun i ↦ x ∈ hadicSlice h i₀ i
    have hSne : S.Nonempty := by
      obtain ⟨i, hi, hxi⟩ := hx
      exact ⟨i, mem_filter.mpr ⟨hi, hxi⟩⟩
    let m := S.max' hSne
    have hm_mem : m ∈ S := max'_mem S hSne
    have hm_range : m ∈ Finset.range (i₀ + 1) := (mem_filter.mp hm_mem).1
    have hxm : x ∈ hadicSlice h i₀ m := (mem_filter.mp hm_mem).2
    refine mem_biUnion.mpr ⟨m, hm_range, mem_sdiff.mpr ⟨hxm, ?_⟩⟩
    rw [mem_biUnion]
    rintro ⟨j, hj, hxj⟩
    rw [mem_Icc] at hj
    by_cases htop : j ≤ i₀
    · have hjS : j ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), hxj⟩
      have hle := le_max' S j hjS
      omega
    · have hbot_mem : x ∈ (Finset.range (i₀ + 1)).biUnion (hadicSlice h i₀) :=
        mem_biUnion.mpr ⟨m, hm_range, hxm⟩
      have htop_mem : x ∈ (Finset.Icc (i₀ + 1) h).biUnion (hadicSlice h i₀) :=
        mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨by omega, hj.2⟩, hxj⟩
      exact (disjoint_left.mp (disjoint_biUnion_hadicSlice_bottom_top hi₀) hbot_mem) htop_mem
  have hdisj : (Finset.range (i₀ + 1) : Set ℕ).PairwiseDisjoint D := by
    intro i hi j hj hij
    rw [mem_coe, mem_range] at hi hj
    refine disjoint_left.mpr fun x hxi hxj ↦ ?_
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hnot := (mem_sdiff.mp hxi).2
      have hxj' : x ∈ hadicSlice h i₀ j := (mem_sdiff.mp hxj).1
      exact hnot (mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨by omega, by omega⟩, hxj'⟩)
    · have hnot := (mem_sdiff.mp hxj).2
      have hxi' : x ∈ hadicSlice h i₀ i := (mem_sdiff.mp hxi).1
      exact hnot (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨by omega, by omega⟩, hxi'⟩)
  rw [hunion, card_biUnion hdisj]
  have hsum_eq : ∑ i ∈ Finset.range (i₀ + 1), #(D i) =
      ∑ i ∈ Finset.range (i₀ + 1), #(hadicSlice h i₀ i \ hadicSlice h i₀ (i + 1)) :=
    sum_congr rfl fun i hi ↦ congrArg Finset.card (hD_eq i hi)
  rw [hsum_eq]
  have hadd : ∑ i ∈ Finset.range (i₀ + 1), #(hadicSlice h i₀ i \ hadicSlice h i₀ (i + 1)) +
      ∑ i ∈ Finset.range (i₀ + 1), (i₀ + 1 - i).choose 2 =
      ∑ i ∈ Finset.range (i₀ + 1), (h - i + 2).choose 2 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [mem_range] at hi
    rw [← card_hadicSlice_inter_succ hi₀ (by omega), ← card_hadicSlice hh]
    exact card_sdiff_add_card_inter _ _
  exact Nat.eq_sub_of_add_eq hadd

end SliceStructure

section MainTheorem

/-- Main theorem: for `1 ≤ h` and `i₀ < h`, the $h$-adic set
`hadicFourSet h i₀` has cardinality `4` and its `h`-fold sumset has cardinality
`(h + 3).choose 3 - (i₀ + 2).choose 3`. -/
theorem card_nsmul_hadicFourSet {h i₀ : ℕ} (hh : 1 ≤ h) (hi₀ : i₀ < h) :
    #(hadicFourSet h i₀) = 4 ∧ #(h • hadicFourSet h i₀) = (h + 3).choose 3 - (i₀ + 2).choose 3 := by
  refine ⟨card_hadicFourSet hh hi₀, ?_⟩
  have hpart : Finset.range (h + 1) = Finset.range (i₀ + 1) ∪ Finset.Icc (i₀ + 1) h := by
    ext i
    simp only [mem_union, mem_range, mem_Icc]
    omega
  have hpart_disj : Disjoint (Finset.range (i₀ + 1)) (Finset.Icc (i₀ + 1) h) := by
    rw [disjoint_left]
    intro i hi1 hi2
    rw [mem_range] at hi1
    rw [mem_Icc] at hi2
    omega
  have hbi_union : (Finset.range (i₀ + 1) ∪ Finset.Icc (i₀ + 1) h).biUnion (hadicSlice h i₀) =
      (Finset.range (i₀ + 1)).biUnion (hadicSlice h i₀) ∪
        (Finset.Icc (i₀ + 1) h).biUnion (hadicSlice h i₀) := by
    ext x
    simp only [mem_biUnion, mem_union]
    constructor
    · rintro ⟨a, ha1 | ha2, hxa⟩
      · exact Or.inl ⟨a, ha1, hxa⟩
      · exact Or.inr ⟨a, ha2, hxa⟩
    · rintro (⟨a, ha1, hxa⟩ | ⟨a, ha2, hxa⟩)
      · exact ⟨a, Or.inl ha1, hxa⟩
      · exact ⟨a, Or.inr ha2, hxa⟩
  rw [nsmul_hadicFourSet_eq_biUnion h i₀, hpart, hbi_union,
    card_union_of_disjoint (disjoint_biUnion_hadicSlice_bottom_top hi₀),
    card_biUnion_hadicSlice_bottom hh hi₀, card_biUnion_hadicSlice_top hh hi₀]
  have hle_sum : ∑ i ∈ Finset.range (i₀ + 1), (i₀ + 1 - i).choose 2 ≤
      ∑ i ∈ Finset.range (i₀ + 1), (h - i + 2).choose 2 := by
    refine sum_le_sum fun i hi ↦ ?_
    rw [mem_range] at hi
    exact Nat.choose_le_choose 2 (by omega)
  rw [← Nat.sub_add_comm hle_sum, ← sum_union hpart_disj, ← hpart,
    sum_range_sub_choose_two h]
  have hsub_sum : ∑ i ∈ Finset.range (i₀ + 1), (i₀ + 1 - i).choose 2 = (i₀ + 2).choose 3 := by
    have hrefl := Finset.sum_range_reflect (fun j ↦ (j + 1).choose 2) (i₀ + 1)
    have hrefl_eq : ∑ i ∈ Finset.range (i₀ + 1), (i₀ + 1 - i).choose 2 =
        ∑ i ∈ Finset.range (i₀ + 1), (i₀ + 1 - 1 - i + 1).choose 2 := by
      refine sum_congr rfl fun i hi ↦ ?_
      rw [mem_range] at hi
      have hidx : i₀ + 1 - i = i₀ + 1 - 1 - i + 1 := by omega
      rw [hidx]
    rw [hrefl_eq, hrefl, sum_range_succ', sum_range_choose_two i₀]
    simp
  rw [hsub_sum]

/-- Concrete non-degenerate witness of `\label{h-adic:theorem:main}` at `h = 3, i₀ = 2`:
`hadicFourSet 3 2 = {0, 1, 4, 8}` has cardinality `4` and `3`-fold sumset size
`16 = (3 + 3).choose 3 - (2 + 2).choose 3`. -/
theorem card_nsmul_hadicFourSet_three_two :
    hadicFourSet 3 2 = {0, 1, 4, 8} ∧
      #(hadicFourSet 3 2) = 4 ∧
      #(3 • hadicFourSet 3 2) = 16 ∧
      16 = (3 + 3).choose 3 - (2 + 2).choose 3 := by
  obtain ⟨hcard, hnsmul⟩ := card_nsmul_hadicFourSet (by decide : 1 ≤ 3) (by decide : 2 < 3)
  have hset : hadicFourSet 3 2 = {0, 1, 4, 8} := by decide
  have hchoose : 16 = (3 + 3).choose 3 - (2 + 2).choose 3 := by decide
  exact ⟨hset, hcard, hnsmul.trans hchoose.symm, hchoose⟩

/-- Every tetrahedral difference `tetrahedral (h + 1) - tetrahedral i₀` (`1 ≤ h`,
`i₀ < h`) lies in `sumsetSizeRange ℤ h 4`. -/
theorem tetrahedral_diff_mem_sumsetSizeRange {h i₀ : ℕ} (hh : 1 ≤ h) (hi₀ : i₀ < h) :
    tetrahedral (h + 1) - tetrahedral i₀ ∈ sumsetSizeRange ℤ h 4 := by
  obtain ⟨hcard, hnsmul⟩ := card_nsmul_hadicFourSet hh hi₀
  rw [tetrahedral_def, tetrahedral_def]
  have h3 : h + 1 + 2 = h + 3 := by omega
  rw [h3, ← hnsmul, ← hcard]
  exact card_nsmul_mem_sumsetSizeRange h (hadicFourSet h i₀)

/-- Target tetrahedral-difference inclusion for `k = 4`: for `1 ≤ h`, all tetrahedral differences
`tetrahedral (h + 1) - tetrahedral i₀` (`i₀ < h`) belong to `sumsetSizeRange ℤ h 4`. -/
theorem tetrahedral_diff_subset_sumsetSizeRange {h : ℕ} (hh : 1 ≤ h) :
    {m : ℕ | ∃ i₀ < h, m = tetrahedral (h + 1) - tetrahedral i₀} ⊆
      sumsetSizeRange ℤ h 4 := by
  rintro m ⟨i₀, hi₀, rfl⟩
  exact tetrahedral_diff_mem_sumsetSizeRange hh hi₀

end MainTheorem

end Papers.arxiv_2507_08646

end
