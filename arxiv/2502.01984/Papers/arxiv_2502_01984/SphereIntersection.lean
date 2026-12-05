module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samin Riasat, Hessam Mahdavifar, "Efficient
   Covering Using Reed--Solomon Codes", arXiv:2502.01984 (v1), https://arxiv.org/abs/2502.01984v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.MDSWeightDistribution
public import Papers.arxiv_2502_01984.Defs

/-!
# Hamming Sphere Intersections and MDS Coverage Fraction Bounds

This module formalizes Section III-C (`\label{thm:union-lower-bound}`,
and `\label{cor:union-lower-bound}`) of Samin Riasat and Hessam Mahdavifar,
*"Efficient Covering Using Reed--Solomon Codes"*, `arXiv:2502.01984v1`, including:

* `Papers.arxiv_2502_01984.ballIntersectionCount` and
  `Papers.arxiv_2502_01984.card_inter_hammingBall_eq_ballIntersectionCount`: exact closed-form
  count $I(w, \tau) = |B(c_1, \tau) \cap B(c_2, \tau)|$ of the intersection of two Hamming balls
  of radius $\tau$ at distance $w = d_{\mathrm{H}}(c_1, c_2)$.
* `Papers.arxiv_2502_01984.two_mul_card_biUnion_hammingBall_ge` and
  `Papers.arxiv_2502_01984.card_biUnion_hammingBall_ge`: the inclusion-exclusion lower bound on
  the cardinality $|\bigcup_{c \in \mathcal{C}} B(c, \tau)|$ of the union of Hamming balls around
  codewords of an $[n, k, d]_q$ MDS code in terms of the MacWilliams–Sloane weight distribution
  `InformationTheory.mdsWeightCount`.
* `Papers.arxiv_2502_01984.ballIntersectionCount_le`,
  `Papers.arxiv_2502_01984.coveringFraction_bounds`, and
  `Papers.arxiv_2502_01984.coveringFraction_le_rpow_qaryEntropyBase`: upper bound on $I(w, \tau)$
  and the sharp upper and lower bounds on the covered fraction
  $q^{-n} |\bigcup_{c \in \mathcal{C}} B(c, \tau)|$.

## Source correspondence

* `isit.tex`, `arXiv:2502.01984v1`:
  * `\label{eq:intersection}`: `ballIntersectionCount`,
    `card_inter_hammingBall_eq_ballIntersectionCount`
  * `\label{thm:union-lower-bound}`: `two_mul_card_biUnion_hammingBall_ge`,
    `card_biUnion_hammingBall_ge`
  * `\label{cor:union-lower-bound}`: `ballIntersectionCount_le`, `coveringFraction_bounds`,
    `coveringFraction_le_rpow_qaryEntropyBase`

## Formalization Notes

In the proof of `\label{cor:union-lower-bound}` (`isit.tex`, line 608), the paper writes
$A_w \le \binom{n}{w} q^{w - d}$ instead of $A_w \le \binom{n}{w} (q^{w - d + 1} - 1) \le
\binom{n}{w} q^{w - d + 1}$ (an off-by-one exponent error in \eqref{eq:weight-distribution}),
which propagates to the prefactor $\frac{q^{k - d}}{2}$ instead of $\frac{q^{k - d + 1}}{2}$ in
the stated lower bound. `coveringFraction_bounds` proves the sharp corrected bound with prefactor
$\frac{q^{k - d + 1}}{2}$; see `Papers/arxiv_2502_01984/Errata.lean` and
`README.md#formalization-notes` for a counterexample on the $[3, 1, 3]_5$ Reed–Solomon code
at $\tau = 2$ where the un-repaired bound exceeds $1$.
-/

public section

noncomputable section

open Finset

namespace Papers.arxiv_2502_01984

/-! ### Exact Hamming ball intersection cardinality $I(w, \tau)$ -/

section BallIntersection

/-- Exact closed-form intersection size $I(w, \tau) = |B(c_1, \tau) \cap B(c_2, \tau)|$ of two
Hamming balls of radius $\tau$ in $\mathbb{F}_q^n$ whose centers satisfy
$d_{\mathrm{H}}(c_1, c_2) = w$:
$$I(w, \tau) = \sum_{z = 0}^{n - w} \binom{n - w}{z} (q - 1)^{n - w - z}
  \sum_{\substack{n - \tau - z \le u, v \le \tau \\ u + v \le w}}
  \binom{w}{u} \binom{w - u}{v} (q - 2)^{w - u - v}.$$ -/
def ballIntersectionCount (q n w τ : ℕ) : ℕ :=
  ∑ z ∈ Finset.range (n - w + 1),
    (n - w).choose z * (q - 1) ^ (n - w - z) *
      ∑ u ∈ Finset.Icc (n - τ - z) τ,
        ∑ v ∈ Finset.Icc (n - τ - z) τ,
          if u + v ≤ w then w.choose u * (w - u).choose v * (q - 2) ^ (w - u - v) else 0

/-- Definitional expansion of `ballIntersectionCount`. -/
theorem ballIntersectionCount_def (q n w τ : ℕ) :
    ballIntersectionCount q n w τ =
      ∑ z ∈ Finset.range (n - w + 1),
        (n - w).choose z * (q - 1) ^ (n - w - z) *
          ∑ u ∈ Finset.Icc (n - τ - z) τ,
            ∑ v ∈ Finset.Icc (n - τ - z) τ,
              if u + v ≤ w then w.choose u * (w - u).choose v * (q - 2) ^ (w - u - v) else 0 :=
  (rfl)

/-- When `w ≤ n` and `2 * τ < w`, two Hamming balls of radius `τ` at distance `w` in length `n`
are disjoint, so `ballIntersectionCount q n w τ = 0`. -/
theorem ballIntersectionCount_eq_zero_of_two_mul_lt {q n w τ : ℕ} (hwn : w ≤ n) (h : 2 * τ < w) :
    ballIntersectionCount q n w τ = 0 := by
  rw [ballIntersectionCount_def]
  refine Finset.sum_eq_zero fun z hz ↦ ?_
  have hznw : z ≤ n - w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hz)
  have hemp : Finset.Icc (n - τ - z) τ = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
  simp [hemp]

section Helpers

private lemma ite_add_le_choose_eq (q w u v : ℕ) :
    (if u + v ≤ w then w.choose u * (w - u).choose v * (q - 2) ^ (w - u - v) else 0) =
      w.choose u * (w - u).choose v * (q - 2) ^ (w - u - v) := by
  split_ifs with huv
  · rfl
  · have hgt : w < u + v := Nat.lt_of_not_ge huv
    rcases eq_or_lt_of_le (Nat.zero_le v) with rfl | hv0
    · have hwu : w < u := by omega
      simp [Nat.choose_eq_zero_of_lt hwu]
    · have hlt : w - u < v := by omega
      simp [Nat.choose_eq_zero_of_lt hlt]

private lemma sum_powerset_filter_card_eq {ι : Type*} (A : Finset ι)
    (R : Finset ℕ) (f : ℕ → ℕ) :
    (∑ B ∈ A.powerset.filter (fun B ↦ B.card ∈ R), f B.card) =
      ∑ r ∈ R, A.card.choose r * f r := by
  classical
  have hsplit : R = R.filter (fun r ↦ r ≤ A.card) ∪ R.filter (fun r ↦ ¬ r ≤ A.card) := by
    ext r
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hr : r ≤ A.card <;> simp [hr]
  have hdisj : Disjoint (R.filter fun r ↦ r ≤ A.card) (R.filter fun r ↦ ¬ r ≤ A.card) := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hgt : (∑ r ∈ R.filter (fun r ↦ ¬ r ≤ A.card), A.card.choose r * f r) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hlt : A.card < r := Nat.lt_of_not_ge (Finset.mem_filter.mp hr).2
    simp [Nat.choose_eq_zero_of_lt hlt]
  have hpart :
      A.powerset.filter (fun B ↦ B.card ∈ R) =
      (R.filter fun r ↦ r ≤ A.card).biUnion fun r ↦ A.powersetCard r := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hBA, hBR⟩
      exact ⟨B.card, ⟨hBR, Finset.card_le_card hBA⟩, hBA, rfl⟩
    · rintro ⟨r, ⟨hrR, _⟩, hBA, rfl⟩
      exact ⟨hBA, hrR⟩
  rw [hpart, Finset.sum_biUnion]
  · conv_rhs => rw [hsplit, Finset.sum_union hdisj, hgt, add_zero]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hconst : (∑ B ∈ A.powersetCard r, f B.card) = ∑ _B ∈ A.powersetCard r, f r :=
      Finset.sum_congr rfl fun B hB ↦ by rw [(Finset.mem_powersetCard.mp hB).2]
    rw [hconst, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
  · intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.mpr fun B h1 h2 ↦ hne ?_
    rw [Finset.mem_powersetCard] at h1 h2
    exact h1.2.symm.trans h2.2

private def agreeSame {ι α : Type*} [Fintype ι] [DecidableEq α] (c₁ c₂ y : ι → α) : Finset ι :=
  Finset.univ.filter fun i ↦ c₁ i = c₂ i ∧ y i = c₁ i

private def agreeOne {ι α : Type*} [Fintype ι] [DecidableEq α] (c₁ c₂ y : ι → α) : Finset ι :=
  Finset.univ.filter fun i ↦ c₁ i ≠ c₂ i ∧ y i = c₁ i

private def agreeTwo {ι α : Type*} [Fintype ι] [DecidableEq α] (c₁ c₂ y : ι → α) : Finset ι :=
  Finset.univ.filter fun i ↦ c₁ i ≠ c₂ i ∧ y i = c₂ i

private lemma card_sub_hammingDist_eq_add_one {ι α : Type*} [Fintype ι] [DecidableEq α]
    (c₁ c₂ y : ι → α) :
    Fintype.card ι - hammingDist y c₁ = (agreeSame c₁ c₂ y).card + (agreeOne c₁ c₂ y).card := by
  classical
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset ι)) (fun i ↦ y i = c₁ i)
  rw [Finset.card_univ] at hpart
  have hdist : hammingDist y c₁ = (Finset.univ.filter fun i ↦ ¬ y i = c₁ i).card := (rfl)
  rw [hdist]
  have hunion :
      (Finset.univ.filter fun i ↦ y i = c₁ i) = agreeSame c₁ c₂ y ∪ agreeOne c₁ c₂ y := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      agreeSame, agreeOne]
    by_cases h12 : c₁ i = c₂ i <;> simp [h12]
  have hdisj : Disjoint (agreeSame c₁ c₂ y) (agreeOne c₁ c₂ y) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [agreeSame, agreeOne, Finset.mem_filter] at h1 h2
    exact h2.2.1 h1.2.1
  rw [hunion, Finset.card_union_of_disjoint hdisj] at hpart
  omega

private lemma card_sub_hammingDist_eq_add_two {ι α : Type*} [Fintype ι] [DecidableEq α]
    (c₁ c₂ y : ι → α) :
    Fintype.card ι - hammingDist y c₂ = (agreeSame c₁ c₂ y).card + (agreeTwo c₁ c₂ y).card := by
  classical
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset ι)) (fun i ↦ y i = c₂ i)
  rw [Finset.card_univ] at hpart
  have hdist : hammingDist y c₂ = (Finset.univ.filter fun i ↦ ¬ y i = c₂ i).card := (rfl)
  rw [hdist]
  have hunion :
      (Finset.univ.filter fun i ↦ y i = c₂ i) = agreeSame c₁ c₂ y ∪ agreeTwo c₁ c₂ y := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      agreeSame, agreeTwo]
    by_cases h12 : c₁ i = c₂ i <;> simp [h12]
  have hdisj : Disjoint (agreeSame c₁ c₂ y) (agreeTwo c₁ c₂ y) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [agreeSame, agreeTwo, Finset.mem_filter] at h1 h2
    exact h2.2.1 h1.2.1
  rw [hunion, Finset.card_union_of_disjoint hdisj] at hpart
  omega

private lemma card_fiber_agreeSets {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (c₁ c₂ : ι → α) (Z U V : Finset ι)
    (hZ : Z ⊆ Finset.univ.filter fun i ↦ c₁ i = c₂ i)
    (hU : U ⊆ Finset.univ.filter fun i ↦ c₁ i ≠ c₂ i)
    (hV : V ⊆ (Finset.univ.filter fun i ↦ c₁ i ≠ c₂ i) \ U) :
    (Finset.univ.filter fun y : ι → α ↦
      agreeSame c₁ c₂ y = Z ∧ agreeOne c₁ c₂ y = U ∧ agreeTwo c₁ c₂ y = V).card =
      (Fintype.card α - 1) ^ ((Finset.univ.filter fun i ↦ c₁ i = c₂ i).card - Z.card) *
        (Fintype.card α - 2) ^
          ((Finset.univ.filter fun i ↦ c₁ i ≠ c₂ i).card - U.card - V.card) := by
  let Sc := Finset.univ.filter fun i ↦ c₁ i = c₂ i
  let S := Finset.univ.filter fun i ↦ c₁ i ≠ c₂ i
  let allowed : ι → Finset α := fun i ↦
    if i ∈ Z ∪ U then {c₁ i}
    else if i ∈ V then {c₂ i}
    else if i ∈ Sc then Finset.univ.erase (c₁ i)
    else (Finset.univ.erase (c₁ i)).erase (c₂ i)
  have hiff : ∀ y : ι → α,
      (agreeSame c₁ c₂ y = Z ∧ agreeOne c₁ c₂ y = U ∧ agreeTwo c₁ c₂ y = V) ↔
      y ∈ Fintype.piFinset allowed := by
    intro y
    rw [Fintype.mem_piFinset]
    constructor
    · rintro ⟨rfl, rfl, rfl⟩ i
      dsimp only [allowed]
      split_ifs with hiZU hiV hiSc
      · rw [Finset.mem_singleton]
        rcases Finset.mem_union.mp hiZU with h1 | h2
        · exact (Finset.mem_filter.mp h1).2.2
        · exact (Finset.mem_filter.mp h2).2.2
      · rw [Finset.mem_singleton]
        exact (Finset.mem_filter.mp hiV).2.2
      · rw [Finset.mem_erase]
        refine ⟨fun hy1 ↦ hiZU (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hiSc).2, hy1⟩)),
          Finset.mem_univ _⟩
      · have hne12 : c₁ i ≠ c₂ i := fun h12 ↦
          hiSc (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h12⟩)
        rw [Finset.mem_erase, Finset.mem_erase]
        refine ⟨fun hy2 ↦ hiV (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne12, hy2⟩),
          fun hy1 ↦ hiZU (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne12, hy1⟩)),
          Finset.mem_univ _⟩
    · intro hall
      refine ⟨?_, ?_, ?_⟩
      · ext i
        simp only [agreeSame, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h12, hy1⟩
          by_contra hiZ
          have hiU : i ∉ U := fun hiU ↦ (Finset.mem_filter.mp (hU hiU)).2 h12
          have hiZU : i ∉ Z ∪ U := by simp [hiZ, hiU]
          have hiV : i ∉ V := fun hiV ↦
            (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hV hiV)).1).2 h12
          have hiSc : i ∈ Sc := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h12⟩
          have hspec := hall i
          dsimp only [allowed] at hspec
          simp only [hiZU, hiV, hiSc, ↓reduceIte, Finset.mem_erase, Finset.mem_univ,
            and_true, ne_eq] at hspec
          exact hspec hy1
        · intro hiZ
          have h12 : c₁ i = c₂ i := (Finset.mem_filter.mp (hZ hiZ)).2
          have hspec := hall i
          dsimp only [allowed] at hspec
          simp only [Finset.mem_union_left _ hiZ, ↓reduceIte, Finset.mem_singleton] at hspec
          exact ⟨h12, hspec⟩
      · ext i
        simp only [agreeOne, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hne12, hy1⟩
          by_contra hiU
          have hiZ : i ∉ Z := fun hiZ ↦ hne12 (Finset.mem_filter.mp (hZ hiZ)).2
          have hiZU : i ∉ Z ∪ U := by simp [hiZ, hiU]
          have hspec := hall i
          dsimp only [allowed] at hspec
          by_cases hiV : i ∈ V
          · simp only [hiZU, hiV, ↓reduceIte, Finset.mem_singleton] at hspec
            exact hne12 (hy1.symm.trans hspec)
          · have hiSc : i ∉ Sc := fun hiSc ↦ hne12 (Finset.mem_filter.mp hiSc).2
            simp only [hiZU, hiV, hiSc, ↓reduceIte, Finset.mem_erase, Finset.mem_univ,
              and_true, ne_eq] at hspec
            exact hspec.2 hy1
        · intro hiU
          have hne12 : c₁ i ≠ c₂ i := (Finset.mem_filter.mp (hU hiU)).2
          have hspec := hall i
          dsimp only [allowed] at hspec
          simp only [Finset.mem_union_right _ hiU, ↓reduceIte, Finset.mem_singleton] at hspec
          exact ⟨hne12, hspec⟩
      · ext i
        simp only [agreeTwo, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hne12, hy2⟩
          by_contra hiV
          have hspec := hall i
          dsimp only [allowed] at hspec
          by_cases hiZU : i ∈ Z ∪ U
          · simp only [hiZU, ↓reduceIte, Finset.mem_singleton] at hspec
            exact hne12 (hspec.symm.trans hy2)
          · have hiSc : i ∉ Sc := fun hiSc ↦ hne12 (Finset.mem_filter.mp hiSc).2
            simp only [hiZU, hiV, hiSc, ↓reduceIte, Finset.mem_erase, Finset.mem_univ,
              and_true, ne_eq] at hspec
            exact hspec.1 hy2
        · intro hiV
          have hVS := (Finset.mem_sdiff.mp (hV hiV)).1
          have hVU := (Finset.mem_sdiff.mp (hV hiV)).2
          have hne12 : c₁ i ≠ c₂ i := (Finset.mem_filter.mp hVS).2
          have hiZ : i ∉ Z := fun hiZ ↦ hne12 (Finset.mem_filter.mp (hZ hiZ)).2
          have hiZU : i ∉ Z ∪ U := by simp [hiZ, hVU]
          have hspec := hall i
          dsimp only [allowed] at hspec
          simp only [hiZU, hiV, ↓reduceIte, Finset.mem_singleton] at hspec
          exact ⟨hne12, hspec⟩
  have hfilter_eq :
      (Finset.univ.filter fun y : ι → α ↦
        agreeSame c₁ c₂ y = Z ∧ agreeOne c₁ c₂ y = U ∧ agreeTwo c₁ c₂ y = V) =
      Fintype.piFinset allowed := by
    ext y
    simp [hiff]
  rw [hfilter_eq, Fintype.card_piFinset]
  have hterm : ∀ i : ι,
      (allowed i).card =
        if i ∈ Z ∪ U then 1
        else if i ∈ V then 1
        else if i ∈ Sc then Fintype.card α - 1
        else Fintype.card α - 2 := by
    intro i
    dsimp only [allowed]
    split_ifs with h1 h2 h3
    · exact Finset.card_singleton _
    · exact Finset.card_singleton _
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    · have hne12 : c₁ i ≠ c₂ i := fun h12 ↦
        h3 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h12⟩)
      rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      · omega
      · exact Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ _⟩
  simp_rw [hterm]
  have hprod :
      (∏ i : ι,
        if i ∈ Z ∪ U then 1
        else if i ∈ V then 1
        else if i ∈ Sc then Fintype.card α - 1
        else Fintype.card α - 2) =
      (∏ _i ∈ Sc \ Z, (Fintype.card α - 1)) *
        (∏ _i ∈ (S \ U) \ V, (Fintype.card α - 2)) := by
    have hdisj_sets : Disjoint (Sc \ Z) ((S \ U) \ V) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have h1 := Finset.mem_filter.mp (Finset.mem_sdiff.mp hi1).1
      have h2 := Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi2).1).1
      exact h2.2 h1.2
    calc
      (∏ i : ι,
        if i ∈ Z ∪ U then 1
        else if i ∈ V then 1
        else if i ∈ Sc then Fintype.card α - 1
        else Fintype.card α - 2)
        = ∏ i ∈ Sc \ Z ∪ (S \ U) \ V,
            if i ∈ Z ∪ U then 1
            else if i ∈ V then 1
            else if i ∈ Sc then Fintype.card α - 1
            else Fintype.card α - 2 := by
          symm
          refine Finset.prod_subset (Finset.subset_univ _) fun i _ hnot ↦ ?_
          rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_sdiff] at hnot
          push Not at hnot
          by_cases hiZU : i ∈ Z ∪ U
          · simp [hiZU]
          · have hiZ : i ∉ Z := fun h ↦ hiZU (Finset.mem_union_left _ h)
            have hiU : i ∉ U := fun h ↦ hiZU (Finset.mem_union_right _ h)
            by_cases hiV : i ∈ V
            · simp [hiZU, hiV]
            · exfalso
              by_cases hiSc : i ∈ Sc
              · exact hiZ (hnot.1 hiSc)
              · have hiS : i ∈ S := by
                  simp only [S, Sc, Finset.mem_filter, Finset.mem_univ, true_and] at hiSc ⊢
                  exact hiSc
                exact hiV (hnot.2 ⟨hiS, hiU⟩)
      _ = (∏ i ∈ Sc \ Z,
            if i ∈ Z ∪ U then 1
            else if i ∈ V then 1
            else if i ∈ Sc then Fintype.card α - 1
            else Fintype.card α - 2) *
          (∏ i ∈ (S \ U) \ V,
            if i ∈ Z ∪ U then 1
            else if i ∈ V then 1
            else if i ∈ Sc then Fintype.card α - 1
            else Fintype.card α - 2) := Finset.prod_union hdisj_sets
      _ = (∏ _i ∈ Sc \ Z, (Fintype.card α - 1)) *
            (∏ _i ∈ (S \ U) \ V, (Fintype.card α - 2)) := by
          congr 1
          · refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hiSc : i ∈ Sc := (Finset.mem_sdiff.mp hi).1
            have hiZ : i ∉ Z := (Finset.mem_sdiff.mp hi).2
            have h12 : c₁ i = c₂ i := (Finset.mem_filter.mp hiSc).2
            have hiU : i ∉ U := fun h ↦ (Finset.mem_filter.mp (hU h)).2 h12
            have hiV : i ∉ V := fun h ↦
              (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hV h)).1).2 h12
            have hiZU : i ∉ Z ∪ U := by simp [hiZ, hiU]
            simp [hiZU, hiV, hiSc]
          · refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hiSU := (Finset.mem_sdiff.mp hi).1
            have hiV : i ∉ V := (Finset.mem_sdiff.mp hi).2
            have hiS : i ∈ S := (Finset.mem_sdiff.mp hiSU).1
            have hiU : i ∉ U := (Finset.mem_sdiff.mp hiSU).2
            have hne12 : c₁ i ≠ c₂ i := (Finset.mem_filter.mp hiS).2
            have hiZ : i ∉ Z := fun h ↦ hne12 (Finset.mem_filter.mp (hZ h)).2
            have hiSc : i ∉ Sc := fun h ↦ hne12 (Finset.mem_filter.mp h).2
            have hiZU : i ∉ Z ∪ U := by simp [hiZ, hiU]
            simp [hiZU, hiV, hiSc]
  rw [hprod, Finset.prod_const, Finset.prod_const, Finset.card_sdiff_of_subset hZ,
    Finset.card_sdiff_of_subset hV, Finset.card_sdiff_of_subset hU]

end Helpers

/-- **Exact Hamming ball intersection cardinality**: for any two words
`c₁ c₂ : ι → α` in a finite Hamming space, the cardinality of
`TauCeti.hammingBall c₁ τ ∩ TauCeti.hammingBall c₂ τ` equals
`ballIntersectionCount (Fintype.card α) (Fintype.card ι) (hammingDist c₁ c₂) τ`. -/
theorem card_inter_hammingBall_eq_ballIntersectionCount {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq α] (c₁ c₂ : ι → α) (τ : ℕ) :
    (TauCeti.hammingBall c₁ τ ∩ TauCeti.hammingBall c₂ τ).card =
      ballIntersectionCount (Fintype.card α) (Fintype.card ι) (hammingDist c₁ c₂) τ := by
  classical
  let _ := Classical.decEq ι
  let Sc := Finset.univ.filter fun i ↦ c₁ i = c₂ i
  let S := Finset.univ.filter fun i ↦ c₁ i ≠ c₂ i
  have hd12 : hammingDist c₁ c₂ ≤ Fintype.card ι := hammingDist_le_card_fintype
  have hSc_card : Sc.card = Fintype.card ι - hammingDist c₁ c₂ := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset ι)) (fun i ↦ c₁ i = c₂ i)
    rw [Finset.card_univ] at hpart
    have hdist : hammingDist c₁ c₂ = (Finset.univ.filter fun i ↦ ¬ c₁ i = c₂ i).card := (rfl)
    change Sc.card + (Finset.univ.filter fun i ↦ ¬ c₁ i = c₂ i).card = Fintype.card ι at hpart
    omega
  have hS_card : S.card = hammingDist c₁ c₂ := (rfl)
  let Triples :=
    Sc.powerset.biUnion fun Z ↦
      (S.powerset.filter fun U ↦ U.card ∈ Finset.Icc (Fintype.card ι - τ - Z.card) τ).biUnion
        fun U ↦
          ((S \ U).powerset.filter fun V ↦
            V.card ∈ Finset.Icc (Fintype.card ι - τ - Z.card) τ).image fun V ↦ (Z, U, V)
  let fiber : Finset ι × Finset ι × Finset ι → Finset (ι → α) := fun t ↦
    Finset.univ.filter fun y ↦
      agreeSame c₁ c₂ y = t.1 ∧ agreeOne c₁ c₂ y = t.2.1 ∧ agreeTwo c₁ c₂ y = t.2.2
  have hpart : TauCeti.hammingBall c₁ τ ∩ TauCeti.hammingBall c₂ τ = Triples.biUnion fiber := by
    ext y
    simp only [Finset.mem_inter, TauCeti.mem_hammingBall, Finset.mem_biUnion, Triples,
      Finset.mem_image, Finset.mem_filter, Finset.mem_powerset, fiber, Finset.mem_Icc]
    constructor
    · rintro ⟨hd1, hd2⟩
      rw [hammingDist_comm] at hd1 hd2
      have hy1 : hammingDist y c₁ ≤ Fintype.card ι := hammingDist_le_card_fintype
      have hy2 : hammingDist y c₂ ≤ Fintype.card ι := hammingDist_le_card_fintype
      have hc1 := card_sub_hammingDist_eq_add_one c₁ c₂ y
      have hc2 := card_sub_hammingDist_eq_add_two c₁ c₂ y
      have hZsub : agreeSame c₁ c₂ y ⊆ Sc := fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.1⟩
      have hUsub : agreeOne c₁ c₂ y ⊆ S := fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.1⟩
      have hVsub : agreeTwo c₁ c₂ y ⊆ S \ agreeOne c₁ c₂ y := by
        intro i hi
        obtain ⟨_, hne12, hy2'⟩ := Finset.mem_filter.mp hi
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne12⟩, ?_⟩
        intro hiU
        exact hne12 ((Finset.mem_filter.mp hiU).2.2.symm.trans hy2')
      have hZle : (agreeSame c₁ c₂ y).card ≤ Sc.card := Finset.card_le_card hZsub
      have hUVle : (agreeOne c₁ c₂ y).card + (agreeTwo c₁ c₂ y).card ≤ S.card := by
        have h1 := Finset.card_le_card hVsub
        rw [Finset.card_sdiff_of_subset hUsub] at h1
        have h2 := Finset.card_le_card hUsub
        omega
      refine ⟨(agreeSame c₁ c₂ y, agreeOne c₁ c₂ y, agreeTwo c₁ c₂ y), ?_,
        Finset.mem_univ y, rfl, rfl, rfl⟩
      refine ⟨agreeSame c₁ c₂ y, hZsub,
        ⟨agreeOne c₁ c₂ y, ⟨hUsub, ⟨by omega, by omega⟩⟩,
          ⟨agreeTwo c₁ c₂ y, ⟨hVsub, ⟨by omega, by omega⟩⟩, rfl⟩⟩⟩
    · rintro ⟨⟨Z, U, V⟩, ⟨Z', hZ, ⟨U', ⟨hU, ⟨hu1, hu2⟩⟩,
        ⟨V', ⟨hV, ⟨hv1, hv2⟩⟩, htrip⟩⟩⟩, _, rfl, rfl, rfl⟩
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj htrip
      rw [hammingDist_comm c₁ y, hammingDist_comm c₂ y]
      have hy1 : hammingDist y c₁ ≤ Fintype.card ι := hammingDist_le_card_fintype
      have hy2 : hammingDist y c₂ ≤ Fintype.card ι := hammingDist_le_card_fintype
      have hc1 := card_sub_hammingDist_eq_add_one c₁ c₂ y
      have hc2 := card_sub_hammingDist_eq_add_two c₁ c₂ y
      have hZle : (agreeSame c₁ c₂ y).card ≤ Sc.card := Finset.card_le_card hZ
      have hUVle : (agreeOne c₁ c₂ y).card + (agreeTwo c₁ c₂ y).card ≤ S.card := by
        have h1 := Finset.card_le_card hV
        rw [Finset.card_sdiff_of_subset hU] at h1
        have h2 := Finset.card_le_card hU
        omega
      constructor <;> omega
  rw [hpart, Finset.card_biUnion]
  · simp only [Triples]
    rw [Finset.sum_biUnion]
    · have hZstep : ∀ Z ∈ Sc.powerset,
          (∑ t ∈ (S.powerset.filter fun U ↦
              U.card ∈ Finset.Icc (Fintype.card ι - τ - Z.card) τ).biUnion fun U ↦
              ((S \ U).powerset.filter fun V ↦
                V.card ∈ Finset.Icc (Fintype.card ι - τ - Z.card) τ).image fun V ↦ (Z, U, V),
            (fiber t).card) =
          (Fintype.card α - 1) ^ (Sc.card - Z.card) *
            ∑ u ∈ Finset.Icc (Fintype.card ι - τ - Z.card) τ,
              ∑ v ∈ Finset.Icc (Fintype.card ι - τ - Z.card) τ,
                S.card.choose u * (S.card - u).choose v *
                  (Fintype.card α - 2) ^ (S.card - u - v) := by
        intro Z hZ
        rw [Finset.sum_biUnion]
        · have hUstep : ∀ U ∈ S.powerset.filter
              (fun U ↦ U.card ∈ Finset.Icc (Fintype.card ι - τ - Z.card) τ),
              (∑ t ∈ ((S \ U).powerset.filter fun V ↦
                  V.card ∈ Finset.Icc (Fintype.card ι - τ - Z.card) τ).image fun V ↦ (Z, U, V),
                (fiber t).card) =
              ∑ v ∈ Finset.Icc (Fintype.card ι - τ - Z.card) τ,
                (S.card - U.card).choose v *
                  ((Fintype.card α - 1) ^ (Sc.card - Z.card) *
                    (Fintype.card α - 2) ^ (S.card - U.card - v)) := by
            intro U hU
            have hUS : U ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
            rw [Finset.sum_image]
            · have hVterm : ∀ V ∈ (S \ U).powerset.filter
                  (fun V ↦ V.card ∈ Finset.Icc (Fintype.card ι - τ - Z.card) τ),
                  (fiber (Z, U, V)).card =
                  (Fintype.card α - 1) ^ (Sc.card - Z.card) *
                    (Fintype.card α - 2) ^ (S.card - U.card - V.card) := by
                intro V hV
                have hVsub : V ⊆ S \ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hV).1
                exact card_fiber_agreeSets c₁ c₂ Z U V (Finset.mem_powerset.mp hZ) hUS hVsub
              rw [Finset.sum_congr rfl hVterm,
                sum_powerset_filter_card_eq (S \ U) (Finset.Icc (Fintype.card ι - τ - Z.card) τ)
                  (fun v ↦ (Fintype.card α - 1) ^ (Sc.card - Z.card) *
                    (Fintype.card α - 2) ^ (S.card - U.card - v)),
                Finset.card_sdiff_of_subset hUS]
            · intro V₁ _ V₂ _ h
              exact (Prod.mk.inj (Prod.mk.inj h).2).2
          rw [Finset.sum_congr rfl hUstep,
            sum_powerset_filter_card_eq S (Finset.Icc (Fintype.card ι - τ - Z.card) τ)
              (fun u ↦ ∑ v ∈ Finset.Icc (Fintype.card ι - τ - Z.card) τ,
                (S.card - u).choose v *
                  ((Fintype.card α - 1) ^ (Sc.card - Z.card) *
                    (Fintype.card α - 2) ^ (S.card - u - v)))]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          ring
        · intro U₁ _ U₂ _ hne
          refine Finset.disjoint_left.mpr fun t ht1 ht2 ↦ hne ?_
          rw [Finset.mem_image] at ht1 ht2
          obtain ⟨V₁, _, rfl⟩ := ht1
          obtain ⟨V₂, _, heq⟩ := ht2
          exact (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
      rw [Finset.sum_congr rfl hZstep]
      have hSc_all :
          Sc.powerset = Sc.powerset.filter (fun Z ↦ Z.card ∈ Finset.range (Sc.card + 1)) := by
        ext Z
        simp only [Finset.mem_powerset, Finset.mem_filter, Finset.mem_range]
        exact ⟨fun hZ ↦ ⟨hZ, Nat.lt_succ_of_le (Finset.card_le_card hZ)⟩, fun h ↦ h.1⟩
      rw [hSc_all,
        sum_powerset_filter_card_eq Sc (Finset.range (Sc.card + 1))
          (fun z ↦ (Fintype.card α - 1) ^ (Sc.card - z) *
            ∑ u ∈ Finset.Icc (Fintype.card ι - τ - z) τ,
              ∑ v ∈ Finset.Icc (Fintype.card ι - τ - z) τ,
                S.card.choose u * (S.card - u).choose v *
                  (Fintype.card α - 2) ^ (S.card - u - v)),
        ballIntersectionCount_def, hSc_card, hS_card]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [← mul_assoc]
      congr 1
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      rw [ite_add_le_choose_eq]
    · intro Z₁ _ Z₂ _ hne
      refine Finset.disjoint_left.mpr fun t ht1 ht2 ↦ hne ?_
      rw [Finset.mem_biUnion] at ht1 ht2
      obtain ⟨U₁, _, ht1'⟩ := ht1
      obtain ⟨U₂, _, ht2'⟩ := ht2
      rw [Finset.mem_image] at ht1' ht2'
      obtain ⟨V₁, _, rfl⟩ := ht1'
      obtain ⟨V₂, _, heq⟩ := ht2'
      exact (Prod.mk.inj heq).1.symm
  · intro t₁ _ t₂ _ hne
    refine Finset.disjoint_left.mpr fun y hy1 hy2 ↦ hne ?_
    simp only [fiber, Finset.mem_filter] at hy1 hy2
    exact Prod.ext (hy1.2.1.symm.trans hy2.2.1)
      (Prod.ext (hy1.2.2.1.symm.trans hy2.2.2.1) (hy1.2.2.2.symm.trans hy2.2.2.2))

end BallIntersection

/-! ### Inclusion-exclusion lower bound on MDS ball unions -/

section UnionLowerBound

private lemma two_mul_card_biUnion_ge {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (S : Finset β) (B : β → Finset γ) :
    2 * ∑ x ∈ S, (B x).card ≤
      2 * (S.biUnion B).card + ∑ x ∈ S, ∑ y ∈ S.erase x, (B x ∩ B y).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha, Finset.sum_insert ha,
      Finset.erase_insert ha]
    have hunion := Finset.card_union_add_card_inter (B a) (S.biUnion B)
    have hinter : (B a ∩ S.biUnion B).card ≤ ∑ x ∈ S, (B a ∩ B x).card := by
      rw [Finset.inter_biUnion]
      exact Finset.card_biUnion_le
    have hsum_er :
        (∑ x ∈ S, ∑ y ∈ (insert a S).erase x, (B x ∩ B y).card) =
        (∑ x ∈ S, (B a ∩ B x).card) + ∑ x ∈ S, ∑ y ∈ S.erase x, (B x ∩ B y).card := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxa : a ≠ x := fun h ↦ ha (h ▸ hx)
      rw [Finset.erase_insert_of_ne hxa, Finset.sum_insert, Finset.inter_comm]
      exact fun hmem ↦ ha (Finset.mem_of_mem_erase hmem)
    rw [hsum_er]
    omega

private lemma hammingDist_eq_hammingNorm_sub {ι G : Type*} [Fintype ι] [AddGroup G]
    [DecidableEq G] (c₁ c₂ : ι → G) :
    hammingDist c₁ c₂ = hammingNorm (c₂ - c₁) := by
  unfold hammingDist hammingNorm
  congr 1
  ext i
  simp [sub_ne_zero, ne_comm]

/-- Natural-number inclusion-exclusion bound for the union of Hamming balls of radius `τ`
centered at the codewords of an MDS linear code `C`:
$$2 \Bigl|\bigcup_{c \in \mathcal{C}} B(c, \tau)\Bigr| +
  q^k \sum_{w = d}^{2\tau} A_w I(w, \tau)
  \ge 2 q^k \mathrm{Vol}_q(\tau, n).$$ -/
theorem two_mul_card_biUnion_hammingBall_ge {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] (C : TauCeti.LinearCode F ι) (hC : TauCeti.IsMDS C) (τ : ℕ) :
    let hfin : (C : Set (ι → F)).Finite := Set.toFinite _
    let d := (C : Set (ι → F)).hammingMinDist
    2 * (Fintype.card F ^ Module.finrank F C *
        TauCeti.hammingBallVolume (Fintype.card F) (Fintype.card ι) τ) ≤
      2 * (hfin.toFinset.biUnion fun c ↦ TauCeti.hammingBall c τ).card +
        Fintype.card F ^ Module.finrank F C *
          ∑ w ∈ Finset.Icc d (2 * τ),
            (C : Set (ι → F)).weightDistribution w *
              ballIntersectionCount (Fintype.card F) (Fintype.card ι) w τ := by
  intro hfin d
  let _ := Classical.decEq ι
  let _ : Fintype C := hfin.fintype
  have hcardC : hfin.toFinset.card = Fintype.card F ^ Module.finrank F C := by
    have hncard : (C : Set (ι → F)).ncard = Fintype.card F ^ Module.finrank F C := by
      rw [Set.ncard_def]
      exact Nat.card_eq_fintype_card.trans (Module.card_eq_pow_finrank (K := F) (V := C))
    rwa [Set.ncard_eq_toFinset_card _ hfin] at hncard
  have hie := two_mul_card_biUnion_ge hfin.toFinset (fun c ↦ TauCeti.hammingBall c τ)
  have hsum_balls :
      (∑ c ∈ hfin.toFinset, (TauCeti.hammingBall c τ).card) =
      Fintype.card F ^ Module.finrank F C *
        TauCeti.hammingBallVolume (Fintype.card F) (Fintype.card ι) τ := by
    simp_rw [TauCeti.card_hammingBall]
    rw [Finset.sum_const, hcardC, smul_eq_mul]
  have hsum_inter :
      (∑ c₁ ∈ hfin.toFinset, ∑ c₂ ∈ hfin.toFinset.erase c₁,
        (TauCeti.hammingBall c₁ τ ∩ TauCeti.hammingBall c₂ τ).card) =
      Fintype.card F ^ Module.finrank F C *
        ∑ w ∈ Finset.Icc d (2 * τ),
          (C : Set (ι → F)).weightDistribution w *
            ballIntersectionCount (Fintype.card F) (Fintype.card ι) w τ := by
    have hinner : ∀ c₁ ∈ hfin.toFinset,
        (∑ c₂ ∈ hfin.toFinset.erase c₁,
          (TauCeti.hammingBall c₁ τ ∩ TauCeti.hammingBall c₂ τ).card) =
        ∑ w ∈ Finset.Icc d (2 * τ),
          (C : Set (ι → F)).weightDistribution w *
            ballIntersectionCount (Fintype.card F) (Fintype.card ι) w τ := by
      intro c₁ hc₁
      have hc₁C : c₁ ∈ C := (Set.Finite.mem_toFinset hfin).mp hc₁
      have hshift :
          (∑ c₂ ∈ hfin.toFinset.erase c₁,
            (TauCeti.hammingBall c₁ τ ∩ TauCeti.hammingBall c₂ τ).card) =
          ∑ c ∈ hfin.toFinset.erase 0,
            ballIntersectionCount (Fintype.card F) (Fintype.card ι) (hammingNorm c) τ := by
        refine Finset.sum_bij (fun c₂ _ ↦ c₂ - c₁) ?_ ?_ ?_ ?_
        · intro c₂ hc₂
          obtain ⟨hne, hc₂mem⟩ := Finset.mem_erase.mp hc₂
          have hc₂C : c₂ ∈ C := (Set.Finite.mem_toFinset hfin).mp hc₂mem
          refine Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hne, ?_⟩
          exact (Set.Finite.mem_toFinset hfin).mpr (C.sub_mem hc₂C hc₁C)
        · intro a₁ _ a₂ _ h
          exact sub_left_inj.mp h
        · intro c hc
          obtain ⟨hne, hcmem⟩ := Finset.mem_erase.mp hc
          have hcC : c ∈ C := (Set.Finite.mem_toFinset hfin).mp hcmem
          refine ⟨c + c₁, Finset.mem_erase.mpr ⟨?_, ?_⟩, add_sub_cancel_right c c₁⟩
          · intro h0
            apply hne
            calc
              c = (c + c₁) - c₁ := (add_sub_cancel_right c c₁).symm
              _ = c₁ - c₁ := by rw [h0]
              _ = 0 := sub_self c₁
          · exact (Set.Finite.mem_toFinset hfin).mpr (C.add_mem hcC hc₁C)
        · intro c₂ _
          rw [card_inter_hammingBall_eq_ballIntersectionCount, hammingDist_eq_hammingNorm_sub]
      rw [hshift]
      have hpart_nonzero :
          hfin.toFinset.erase 0 =
          (Finset.Icc d (2 * τ)).biUnion (fun w ↦
            hfin.toFinset.filter fun c ↦ hammingNorm c = w) ∪
          (hfin.toFinset.erase 0).filter (fun c ↦ 2 * τ < hammingNorm c) := by
        ext c
        simp only [Finset.mem_erase, Set.Finite.mem_toFinset, SetLike.mem_coe, Finset.mem_union,
          Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
        constructor
        · rintro ⟨hne0, hcC⟩
          have hd_le : d ≤ hammingNorm c :=
            Set.hammingMinDist_le_hammingNorm C.zero_mem hcC hne0
          by_cases h2tau : hammingNorm c ≤ 2 * τ
          · exact Or.inl ⟨hammingNorm c, ⟨hd_le, h2tau⟩, ⟨hcC, rfl⟩⟩
          · exact Or.inr ⟨⟨hne0, hcC⟩, Nat.lt_of_not_ge h2tau⟩
        · rintro (⟨w, ⟨hdw, _⟩, ⟨hcC, rfl⟩⟩ | ⟨⟨hne0, hcC⟩, _⟩)
          · refine ⟨?_, hcC⟩
            intro h0
            have hd_pos : 1 ≤ d := by
              rw [show d = (C : Set (ι → F)).hammingMinDist from rfl, hC.hammingMinDist_eq]
              omega
            rw [h0, hammingNorm_zero] at hdw
            omega
          · exact ⟨hne0, hcC⟩
      have hdisj_nz :
          Disjoint
            ((Finset.Icc d (2 * τ)).biUnion fun w ↦
              hfin.toFinset.filter fun c ↦ hammingNorm c = w)
            ((hfin.toFinset.erase 0).filter fun c ↦ 2 * τ < hammingNorm c) := by
        rw [Finset.disjoint_left]
        intro c h1 h2
        rw [Finset.mem_biUnion] at h1
        obtain ⟨w, hw, hc1'⟩ := h1
        have hwle := (Finset.mem_Icc.mp hw).2
        have hweq := (Finset.mem_filter.mp hc1').2
        have hgt := (Finset.mem_filter.mp h2).2
        omega
      rw [hpart_nonzero, Finset.sum_union hdisj_nz]
      have hzero_tail :
          (∑ c ∈ (hfin.toFinset.erase 0).filter (fun c ↦ 2 * τ < hammingNorm c),
            ballIntersectionCount (Fintype.card F) (Fintype.card ι) (hammingNorm c) τ) = 0 := by
        refine Finset.sum_eq_zero fun c hc ↦ ?_
        exact ballIntersectionCount_eq_zero_of_two_mul_lt (Finset.card_le_univ _)
          (Finset.mem_filter.mp hc).2
      rw [hzero_tail, add_zero, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hconst :
            (∑ c ∈ hfin.toFinset.filter (fun c ↦ hammingNorm c = w),
              ballIntersectionCount (Fintype.card F) (Fintype.card ι) (hammingNorm c) τ) =
            ∑ _c ∈ hfin.toFinset.filter (fun c ↦ hammingNorm c = w),
              ballIntersectionCount (Fintype.card F) (Fintype.card ι) w τ :=
          Finset.sum_congr rfl fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2]
        rw [hconst, Finset.sum_const, smul_eq_mul, Set.weightDistribution_eq_card_filter hfin w]
      · intro w₁ _ w₂ _ hne
        refine Finset.disjoint_left.mpr fun c h1 h2 ↦ hne ?_
        exact (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, hcardC, smul_eq_mul]
  omega

/-- **Theorem 2**: for any $[n, k, d]_q$ MDS linear code `C`
over a finite field `F` (`q = Fintype.card F`, `n = Fintype.card ι`, `k = Module.finrank F C`,
`d = n - k + 1`), the union of Hamming balls of radius `τ` centered at codewords of `C` has
cardinality at least
$$q^k \left(\sum_{i = 0}^{\tau} \binom{n}{i} (q - 1)^i -
  \frac{1}{2} \sum_{w = d}^{2\tau} A_w I(w, \tau)\right)$$
where $A_w = \mathrm{mdsWeightCount}(q, n, d, w)$ is the MacWilliams–Sloane weight distribution. -/
theorem card_biUnion_hammingBall_ge {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] (C : TauCeti.LinearCode F ι) (hC : TauCeti.IsMDS C) (τ : ℕ) :
    let hfin : (C : Set (ι → F)).Finite := Set.toFinite _
    let q := Fintype.card F
    let n := Fintype.card ι
    let k := Module.finrank F C
    let d := n - k + 1
    (q : ℝ) ^ k *
      ((∑ i ∈ Finset.range (τ + 1), (n.choose i : ℝ) * ((q - 1 : ℕ) : ℝ) ^ i) -
        (1 / 2 : ℝ) * ∑ w ∈ Finset.Icc d (2 * τ),
          (InformationTheory.mdsWeightCount q n d w : ℝ) *
            (ballIntersectionCount q n w τ : ℝ)) ≤
      ((hfin.toFinset.biUnion fun c ↦ TauCeti.hammingBall c τ).card : ℝ) := by
  intro hfin q n k d
  have hd_eq : (C : Set (ι → F)).hammingMinDist = d := hC.hammingMinDist_eq
  have hnat := two_mul_card_biUnion_hammingBall_ge C hC τ
  dsimp only at hnat
  rw [hd_eq] at hnat
  have hreal :
      (2 : ℝ) * ((q : ℝ) ^ k * (TauCeti.hammingBallVolume q n τ : ℝ)) ≤
      (2 : ℝ) * ((hfin.toFinset.biUnion fun c ↦ TauCeti.hammingBall c τ).card : ℝ) +
        (q : ℝ) ^ k * ∑ w ∈ Finset.Icc d (2 * τ),
          (((C : Set (ι → F)).weightDistribution w : ℤ) : ℝ) *
            (ballIntersectionCount q n w τ : ℝ) := by
    exact_mod_cast hnat
  have hvol :
      (TauCeti.hammingBallVolume q n τ : ℝ) =
      ∑ i ∈ Finset.range (τ + 1), (n.choose i : ℝ) * ((q - 1 : ℕ) : ℝ) ^ i := by
    rw [TauCeti.hammingBallVolume_def]
    push_cast
    rfl
  have hwt :
      (∑ w ∈ Finset.Icc d (2 * τ),
        (((C : Set (ι → F)).weightDistribution w : ℤ) : ℝ) *
          (ballIntersectionCount q n w τ : ℝ)) =
      ∑ w ∈ Finset.Icc d (2 * τ),
        (InformationTheory.mdsWeightCount q n d w : ℝ) *
          (ballIntersectionCount q n w τ : ℝ) := by
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hdw : 1 ≤ w := by
      have := (Finset.mem_Icc.mp hw).1
      omega
    have hw_int := TauCeti.LinearCode.int_weightDistribution_eq_of_isMDS C hC hdw
    rw [hd_eq] at hw_int
    have hw_real :
        (((C : Set (ι → F)).weightDistribution w : ℤ) : ℝ) =
        (InformationTheory.mdsWeightCount q n d w : ℝ) := by
      exact_mod_cast hw_int
    rw [hw_real]
  rw [hvol, hwt] at hreal
  linarith

end UnionLowerBound

/-! ### Upper bound on $I(w, \tau)$ and coverage fraction bounds -/

section Corollary

/-- **Upper bound on $I(w, \tau)$** (proof of `\label{cor:union-lower-bound}`):
for `2 ≤ q`, `w ≤ n`, and `τ < w`,
$$I(w, \tau) \le q^{n - w} \bigl(\mathrm{Vol}_q(\tau, w) -
  \mathrm{Vol}_q(w - \tau - 1, w)\bigr).$$ -/
theorem ballIntersectionCount_le {q n w τ : ℕ} (hq : 2 ≤ q) (hwn : w ≤ n) (htauw : τ < w) :
    ballIntersectionCount q n w τ ≤
      q ^ (n - w) *
        (TauCeti.hammingBallVolume q w τ - TauCeti.hammingBallVolume q w (w - τ - 1)) := by
  rw [ballIntersectionCount_def]
  have hz_step : ∀ z ∈ Finset.range (n - w + 1),
      (n - w).choose z * (q - 1) ^ (n - w - z) *
        (∑ u ∈ Finset.Icc (n - τ - z) τ,
          ∑ v ∈ Finset.Icc (n - τ - z) τ,
            if u + v ≤ w then w.choose u * (w - u).choose v * (q - 2) ^ (w - u - v) else 0) ≤
      (n - w).choose z * (q - 1) ^ (n - w - z) *
        (TauCeti.hammingBallVolume q w τ - TauCeti.hammingBallVolume q w (w - τ - 1)) := by
    intro z hz
    have hznw : z ≤ n - w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hz)
    refine Nat.mul_le_mul_left _ ?_
    have hv_step : ∀ u ∈ Finset.Icc (n - τ - z) τ,
        (∑ v ∈ Finset.Icc (n - τ - z) τ,
          if u + v ≤ w then w.choose u * (w - u).choose v * (q - 2) ^ (w - u - v) else 0) ≤
        w.choose u * (q - 1) ^ (w - u) := by
      intro u _
      simp_rw [ite_add_le_choose_eq, mul_assoc]
      rw [← Finset.mul_sum]
      refine Nat.mul_le_mul_left _ ?_
      have hsub_range :
          (∑ v ∈ Finset.Icc (n - τ - z) τ, (w - u).choose v * (q - 2) ^ (w - u - v)) ≤
          ∑ v ∈ Finset.range (w - u + 1), (w - u).choose v * (q - 2) ^ (w - u - v) := by
        have hsub_eq :
            (∑ v ∈ Finset.Icc (n - τ - z) τ, (w - u).choose v * (q - 2) ^ (w - u - v)) =
            ∑ v ∈ (Finset.Icc (n - τ - z) τ).filter (fun v ↦ v ≤ w - u),
              (w - u).choose v * (q - 2) ^ (w - u - v) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun v hv_icc hvnot ↦ ?_
          have hgt : w - u < v := Nat.lt_of_not_ge fun hle ↦ hvnot
            (Finset.mem_filter.mpr ⟨hv_icc, hle⟩)
          rw [Nat.choose_eq_zero_of_lt hgt, zero_mul]
        rw [hsub_eq]
        refine Finset.sum_le_sum_of_subset fun v hv ↦ ?_
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hv).2)
      have hbinom :
          (∑ v ∈ Finset.range (w - u + 1), (w - u).choose v * (q - 2) ^ (w - u - v)) =
          (q - 1) ^ (w - u) := by
        have hadd := add_pow 1 (q - 2) (w - u)
        have hq1 : 1 + (q - 2) = q - 1 := by omega
        rw [hq1] at hadd
        simpa [mul_comm] using hadd.symm
      exact hsub_range.trans hbinom.le
    calc
      (∑ u ∈ Finset.Icc (n - τ - z) τ,
        ∑ v ∈ Finset.Icc (n - τ - z) τ,
          if u + v ≤ w then w.choose u * (w - u).choose v * (q - 2) ^ (w - u - v) else 0)
        ≤ ∑ u ∈ Finset.Icc (n - τ - z) τ, w.choose u * (q - 1) ^ (w - u) :=
          Finset.sum_le_sum hv_step
      _ = ∑ u ∈ (Finset.Icc (n - τ - z) τ).filter (fun u ↦ u ≤ w),
            w.choose u * (q - 1) ^ (w - u) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun u hu_icc hunot ↦ ?_
          have hgt : w < u := Nat.lt_of_not_ge fun hle ↦ hunot
            (Finset.mem_filter.mpr ⟨hu_icc, hle⟩)
          rw [Nat.choose_eq_zero_of_lt hgt, zero_mul]
      _ = ∑ j ∈ ((Finset.Icc (n - τ - z) τ).filter (fun u ↦ u ≤ w)).image (fun u ↦ w - u),
            w.choose j * (q - 1) ^ j := by
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun u hu ↦ ?_
            rw [Nat.choose_symm (Finset.mem_filter.mp hu).2]
          · intro u₁ hu₁ u₂ hu₂ heq
            dsimp only at heq
            have hu₁w := (Finset.mem_filter.mp hu₁).2
            have hu₂w := (Finset.mem_filter.mp hu₂).2
            omega
      _ ≤ ∑ j ∈ Finset.Icc (w - τ) τ, w.choose j * (q - 1) ^ j := by
          refine Finset.sum_le_sum_of_subset fun j hj ↦ ?_
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
          obtain ⟨hu_icc, huw⟩ := Finset.mem_filter.mp hu
          obtain ⟨hu_lo, hu_hi⟩ := Finset.mem_Icc.mp hu_icc
          rw [Finset.mem_Icc]
          omega
      _ = TauCeti.hammingBallVolume q w τ - TauCeti.hammingBallVolume q w (w - τ - 1) := by
          have hsub1 : w - τ - 1 + 1 = w - τ := by omega
          rw [TauCeti.hammingBallVolume_def, TauCeti.hammingBallVolume_def, hsub1]
          by_cases h2tau : w ≤ 2 * τ
          · have hsplit :
                Finset.range (τ + 1) =
                Finset.range (w - τ) ∪ Finset.Icc (w - τ) τ := by
              ext j
              simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
              omega
            have hdisj : Disjoint (Finset.range (w - τ)) (Finset.Icc (w - τ) τ) := by
              rw [Finset.disjoint_left]
              intro j h1 h2
              have hj1 := Finset.mem_range.mp h1
              have hj2 := (Finset.mem_Icc.mp h2).1
              exact Nat.not_lt_of_ge hj2 hj1
            rw [hsplit, Finset.sum_union hdisj, Nat.add_sub_cancel_left]
          · have hemp : Finset.Icc (w - τ) τ = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
            have hle_sum :
                (∑ i ∈ Finset.range (τ + 1), w.choose i * (q - 1) ^ i) ≤
                ∑ i ∈ Finset.range (w - τ), w.choose i * (q - 1) ^ i :=
              Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
            rw [hemp, Finset.sum_empty, Nat.sub_eq_zero_of_le hle_sum]
  calc
    (∑ z ∈ Finset.range (n - w + 1),
      (n - w).choose z * (q - 1) ^ (n - w - z) *
        ∑ u ∈ Finset.Icc (n - τ - z) τ,
          ∑ v ∈ Finset.Icc (n - τ - z) τ,
            if u + v ≤ w then w.choose u * (w - u).choose v * (q - 2) ^ (w - u - v) else 0)
      ≤ ∑ z ∈ Finset.range (n - w + 1),
          (n - w).choose z * (q - 1) ^ (n - w - z) *
            (TauCeti.hammingBallVolume q w τ - TauCeti.hammingBallVolume q w (w - τ - 1)) :=
        Finset.sum_le_sum hz_step
    _ = q ^ (n - w) *
          (TauCeti.hammingBallVolume q w τ - TauCeti.hammingBallVolume q w (w - τ - 1)) := by
        rw [← Finset.sum_mul]
        congr 1
        have hadd := add_pow 1 (q - 1) (n - w)
        have hq1 : 1 + (q - 1) = q := by omega
        rw [hq1] at hadd
        simpa [mul_comm] using hadd.symm

/-- **Corollary 1 (`\label{cor:union-lower-bound}`, repaired)**: for any $[n, k, d]_q$ GRS (or MDS)
code (`k ≤ n`, `d = n - k + 1`) and radius `τ < d`, the covered fraction of the ambient Hamming
space satisfies
$$q^{k - n} \mathrm{Vol}_q(\tau, n) -
  \frac{q^{k - d + 1}}{2} \sum_{w = d}^{2\tau} \binom{n}{w}
  \bigl[\mathrm{Vol}_q(\tau, w) - \mathrm{Vol}_q(w - \tau - 1, w)\bigr]
  \le q^{-n} \Bigl|\bigcup_{c \in \mathcal{C}} B(c, \tau)\Bigr|
  \le q^{k - n} \mathrm{Vol}_q(\tau, n).$$ -/
theorem coveringFraction_bounds {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] (C : TauCeti.LinearCode F ι) (hC : TauCeti.IsMDS C)
    {τ : ℕ} (htau : τ < Fintype.card ι - Module.finrank F C + 1) :
    let hfin : (C : Set (ι → F)).Finite := Set.toFinite _
    let q := Fintype.card F
    let n := Fintype.card ι
    let k := Module.finrank F C
    let d := n - k + 1
    (q : ℝ) ^ ((k : ℤ) - (n : ℤ)) * (TauCeti.hammingBallVolume q n τ : ℝ) -
      ((q : ℝ) ^ ((k : ℤ) - (d : ℤ) + 1) / 2) *
        ∑ w ∈ Finset.Icc d (2 * τ),
          (n.choose w : ℝ) *
            ((TauCeti.hammingBallVolume q w τ : ℝ) -
              (TauCeti.hammingBallVolume q w (w - τ - 1) : ℝ)) ≤
      ((hfin.toFinset.biUnion fun c ↦ TauCeti.hammingBall c τ).card : ℝ) / (q : ℝ) ^ n ∧
    ((hfin.toFinset.biUnion fun c ↦ TauCeti.hammingBall c τ).card : ℝ) / (q : ℝ) ^ n ≤
      (q : ℝ) ^ ((k : ℤ) - (n : ℤ)) * (TauCeti.hammingBallVolume q n τ : ℝ) := by
  intro hfin q n k d
  let _ : Fintype C := hfin.fintype
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := by positivity
  have hk_le : k ≤ n := by
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  have hd_eq : (C : Set (ι → F)).hammingMinDist = d := hC.hammingMinDist_eq
  have hcardC : hfin.toFinset.card = q ^ k := by
    have hncard : (C : Set (ι → F)).ncard = q ^ k := by
      rw [Set.ncard_def]
      exact Nat.card_eq_fintype_card.trans (Module.card_eq_pow_finrank (K := F) (V := C))
    rwa [Set.ncard_eq_toFinset_card _ hfin] at hncard
  have hzpow_kn : (q : ℝ) ^ k / (q : ℝ) ^ n = (q : ℝ) ^ ((k : ℤ) - (n : ℤ)) := by
    rw [zpow_sub₀ hq_pos.ne', zpow_natCast, zpow_natCast]
  constructor
  · have hnat := two_mul_card_biUnion_hammingBall_ge C hC τ
    dsimp only at hnat
    rw [hd_eq] at hnat
    have hsum_bound :
        (∑ w ∈ Finset.Icc d (2 * τ),
          (C : Set (ι → F)).weightDistribution w * ballIntersectionCount q n w τ) ≤
        ∑ w ∈ Finset.Icc d (2 * τ),
          n.choose w * q ^ (n - d + 1) *
            (TauCeti.hammingBallVolume q w τ - TauCeti.hammingBallVolume q w (w - τ - 1)) := by
      refine Finset.sum_le_sum fun w hw ↦ ?_
      obtain ⟨hdw, _⟩ := Finset.mem_Icc.mp hw
      by_cases hwn : w ≤ n
      · have hAw : (C : Set (ι → F)).weightDistribution w ≤ n.choose w * q ^ (w - d + 1) := by
          have h := TauCeti.LinearCode.weightDistribution_le_choose_mul_pow_of_isMDS C hC
            (hd_eq ▸ hdw)
          rwa [hd_eq] at h
        have hIw := ballIntersectionCount_le hq2 hwn (Nat.lt_of_lt_of_le htau hdw)
        calc
          (C : Set (ι → F)).weightDistribution w * ballIntersectionCount q n w τ
            ≤ (n.choose w * q ^ (w - d + 1)) *
                (q ^ (n - w) *
                  (TauCeti.hammingBallVolume q w τ -
                    TauCeti.hammingBallVolume q w (w - τ - 1))) :=
              Nat.mul_le_mul hAw hIw
          _ = n.choose w * (q ^ (w - d + 1) * q ^ (n - w)) *
                (TauCeti.hammingBallVolume q w τ - TauCeti.hammingBallVolume q w (w - τ - 1)) := by
              ring
          _ = n.choose w * q ^ (n - d + 1) *
                (TauCeti.hammingBallVolume q w τ - TauCeti.hammingBallVolume q w (w - τ - 1)) := by
              rw [← pow_add, show w - d + 1 + (n - w) = n - d + 1 by omega]
      · have hAw0 : (C : Set (ι → F)).weightDistribution w = 0 :=
          Set.weightDistribution_eq_zero_of_card_lt (Nat.lt_of_not_ge hwn)
        simp [hAw0]
    have hnat' :
        2 * (q ^ k * TauCeti.hammingBallVolume q n τ) ≤
        2 * (hfin.toFinset.biUnion fun c ↦ TauCeti.hammingBall c τ).card +
          q ^ k * ∑ w ∈ Finset.Icc d (2 * τ),
            n.choose w * q ^ (n - d + 1) *
              (TauCeti.hammingBallVolume q w τ - TauCeti.hammingBallVolume q w (w - τ - 1)) :=
      hnat.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hsum_bound) _)
    have hreal :
        (2 : ℝ) * ((q : ℝ) ^ k * (TauCeti.hammingBallVolume q n τ : ℝ)) ≤
        (2 : ℝ) * ((hfin.toFinset.biUnion fun c ↦ TauCeti.hammingBall c τ).card : ℝ) +
          (q : ℝ) ^ k * ∑ w ∈ Finset.Icc d (2 * τ),
            (n.choose w : ℝ) * (q : ℝ) ^ (n - d + 1) *
              ((TauCeti.hammingBallVolume q w τ : ℝ) -
                (TauCeti.hammingBallVolume q w (w - τ - 1) : ℝ)) := by
      have hcast :
          ((2 * (q ^ k * TauCeti.hammingBallVolume q n τ) : ℕ) : ℝ) ≤
          ((2 * (hfin.toFinset.biUnion fun c ↦ TauCeti.hammingBall c τ).card +
            q ^ k * ∑ w ∈ Finset.Icc d (2 * τ),
              n.choose w * q ^ (n - d + 1) *
                (TauCeti.hammingBallVolume q w τ - TauCeti.hammingBallVolume q w (w - τ - 1)) :
              ℕ) : ℝ) := by
        exact_mod_cast hnat'
      push_cast at hcast
      have hsum_eq :
          (∑ w ∈ Finset.Icc d (2 * τ),
            (n.choose w : ℝ) * (q : ℝ) ^ (n - d + 1) *
              ((TauCeti.hammingBallVolume q w τ -
                TauCeti.hammingBallVolume q w (w - τ - 1) : ℕ) : ℝ)) =
          ∑ w ∈ Finset.Icc d (2 * τ),
            (n.choose w : ℝ) * (q : ℝ) ^ (n - d + 1) *
              ((TauCeti.hammingBallVolume q w τ : ℝ) -
                (TauCeti.hammingBallVolume q w (w - τ - 1) : ℝ)) := by
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        have hw_le := (Finset.mem_Icc.mp hw).2
        have hvol_le :
            TauCeti.hammingBallVolume q w (w - τ - 1) ≤ TauCeti.hammingBallVolume q w τ := by
          rw [TauCeti.hammingBallVolume_def, TauCeti.hammingBallVolume_def]
          exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
        rw [Nat.cast_sub hvol_le]
      rwa [hsum_eq] at hcast
    have hdiv := div_le_div_of_nonneg_right hreal (show (0 : ℝ) ≤ 2 * (q : ℝ) ^ n by positivity)
    rw [add_div] at hdiv
    have hleft_eq :
        ((2 : ℝ) * ((q : ℝ) ^ k * (TauCeti.hammingBallVolume q n τ : ℝ))) /
          ((2 : ℝ) * (q : ℝ) ^ n) =
        (q : ℝ) ^ ((k : ℤ) - (n : ℤ)) * (TauCeti.hammingBallVolume q n τ : ℝ) := by
      rw [← hzpow_kn]
      field_simp [hqn_pos.ne']
    have hmid_eq :
        ((2 : ℝ) * ((hfin.toFinset.biUnion fun c ↦ TauCeti.hammingBall c τ).card : ℝ)) /
          ((2 : ℝ) * (q : ℝ) ^ n) =
        ((hfin.toFinset.biUnion fun c ↦ TauCeti.hammingBall c τ).card : ℝ) / (q : ℝ) ^ n := by
      field_simp [hqn_pos.ne']
    by_cases hk0 : k = 0
    · have hchoose0 : ∀ w ∈ Finset.Icc d (2 * τ), n.choose w = 0 := by
        intro w hw
        have hdw := (Finset.mem_Icc.mp hw).1
        have hnw : n < w := by
          dsimp only [d] at hdw
          omega
        exact Nat.choose_eq_zero_of_lt hnw
      have hsum0_real :
          (∑ w ∈ Finset.Icc d (2 * τ),
            (n.choose w : ℝ) *
              ((TauCeti.hammingBallVolume q w τ : ℝ) -
                (TauCeti.hammingBallVolume q w (w - τ - 1) : ℝ))) = 0 :=
        Finset.sum_eq_zero fun w hw ↦ by simp [hchoose0 w hw]
      have hsum0_lhs :
          ((q : ℝ) ^ k * ∑ w ∈ Finset.Icc d (2 * τ),
            (n.choose w : ℝ) * (q : ℝ) ^ (n - d + 1) *
              ((TauCeti.hammingBallVolume q w τ : ℝ) -
                (TauCeti.hammingBallVolume q w (w - τ - 1) : ℝ))) /
          ((2 : ℝ) * (q : ℝ) ^ n) = 0 := by
        have hinner0 :
            (∑ w ∈ Finset.Icc d (2 * τ),
              (n.choose w : ℝ) * (q : ℝ) ^ (n - d + 1) *
                ((TauCeti.hammingBallVolume q w τ : ℝ) -
                  (TauCeti.hammingBallVolume q w (w - τ - 1) : ℝ))) = 0 :=
          Finset.sum_eq_zero fun w hw ↦ by simp [hchoose0 w hw]
        simp [hinner0]
      rw [hleft_eq, hmid_eq, hsum0_lhs, add_zero] at hdiv
      rw [hsum0_real, mul_zero, sub_zero]
      exact hdiv
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      set m := n - k
      have hmk : m + k = n := Nat.sub_add_cancel hk_le
      have hnd1 : n - d + 1 = k := by
        dsimp only [d]
        rw [← hmk]
        omega
      have hexp :
          ((q : ℝ) ^ k * (q : ℝ) ^ (n - d + 1)) / ((2 : ℝ) * (q : ℝ) ^ n) =
          (q : ℝ) ^ ((k : ℤ) - (d : ℤ) + 1) / 2 := by
        rw [hnd1, ← pow_add, zpow_add₀ hq_pos.ne', zpow_sub₀ hq_pos.ne', zpow_natCast,
          zpow_natCast, zpow_one]
        field_simp [hq_pos.ne']
        rw [← pow_add, ← pow_add, ← pow_succ]
        congr 1
        dsimp only [d]
        rw [← hmk]
        omega
      have hfactor :
          ((q : ℝ) ^ k * ∑ w ∈ Finset.Icc d (2 * τ),
            (n.choose w : ℝ) * (q : ℝ) ^ (n - d + 1) *
              ((TauCeti.hammingBallVolume q w τ : ℝ) -
                (TauCeti.hammingBallVolume q w (w - τ - 1) : ℝ))) /
          ((2 : ℝ) * (q : ℝ) ^ n) =
          ((q : ℝ) ^ ((k : ℤ) - (d : ℤ) + 1) / 2) *
            ∑ w ∈ Finset.Icc d (2 * τ),
              (n.choose w : ℝ) *
                ((TauCeti.hammingBallVolume q w τ : ℝ) -
                  (TauCeti.hammingBallVolume q w (w - τ - 1) : ℝ)) := by
        rw [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [← div_eq_mul_inv, ← hexp]
        ring
      rw [hleft_eq, hmid_eq, hfactor] at hdiv
      linarith
  · have hunion_le :
        (hfin.toFinset.biUnion fun c ↦ TauCeti.hammingBall c τ).card ≤
        q ^ k * TauCeti.hammingBallVolume q n τ := by
      calc
        (hfin.toFinset.biUnion fun c ↦ TauCeti.hammingBall c τ).card
          ≤ ∑ c ∈ hfin.toFinset, (TauCeti.hammingBall c τ).card := Finset.card_biUnion_le
        _ = q ^ k * TauCeti.hammingBallVolume q n τ := by
            simp_rw [TauCeti.card_hammingBall]
            rw [Finset.sum_const, hcardC, smul_eq_mul]
    have hreal_ub :
        ((hfin.toFinset.biUnion fun c ↦ TauCeti.hammingBall c τ).card : ℝ) ≤
        (q : ℝ) ^ k * (TauCeti.hammingBallVolume q n τ : ℝ) := by
      exact_mod_cast hunion_le
    calc
      ((hfin.toFinset.biUnion fun c ↦ TauCeti.hammingBall c τ).card : ℝ) / (q : ℝ) ^ n
        ≤ ((q : ℝ) ^ k * (TauCeti.hammingBallVolume q n τ : ℝ)) / (q : ℝ) ^ n :=
          div_le_div_of_nonneg_right hreal_ub hqn_pos.le
      _ = (q : ℝ) ^ ((k : ℤ) - (n : ℤ)) * (TauCeti.hammingBallVolume q n τ : ℝ) := by
          rw [← hzpow_kn, mul_div_right_comm]

/-- Entropy upper bound on the covered fraction (`\label{cor:union-lower-bound}`,
$\mathrm{Vol}_q(\tau, n) \le q^{n H_q(\tau / n)}$ for $\tau / n \le 1 - 1 / q$ and $n \ge 1$). -/
theorem coveringFraction_le_rpow_qaryEntropyBase {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] (C : TauCeti.LinearCode F ι) (hC : TauCeti.IsMDS C)
    (hn1 : 1 ≤ Fintype.card ι)
    {τ : ℕ} (htau : τ < Fintype.card ι - Module.finrank F C + 1)
    (htau_n : (τ : ℝ) / (Fintype.card ι : ℝ) ≤ 1 - 1 / (Fintype.card F : ℝ)) :
    let hfin : (C : Set (ι → F)).Finite := Set.toFinite _
    let q := Fintype.card F
    let n := Fintype.card ι
    let k := Module.finrank F C
    ((hfin.toFinset.biUnion fun c ↦ TauCeti.hammingBall c τ).card : ℝ) / (q : ℝ) ^ n ≤
      (q : ℝ) ^ ((k : ℝ) - (n : ℝ) * (1 - Real.qaryEntropyBase q ((τ : ℝ) / (n : ℝ)))) := by
  intro hfin q n k
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hvol_ent := TauCeti.hammingBallVolume_le_rpow_qaryEntropyBase hq2 hn1 htau_n
  have hub := (coveringFraction_bounds C hC htau).2
  calc
    ((hfin.toFinset.biUnion fun c ↦ TauCeti.hammingBall c τ).card : ℝ) / (q : ℝ) ^ n
      ≤ (q : ℝ) ^ ((k : ℤ) - (n : ℤ)) * (TauCeti.hammingBallVolume q n τ : ℝ) := hub
    _ ≤ (q : ℝ) ^ ((k : ℤ) - (n : ℤ)) *
          (q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q ((τ : ℝ) / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hvol_ent (by positivity)
    _ = (q : ℝ) ^ ((k : ℝ) - (n : ℝ) * (1 - Real.qaryEntropyBase q ((τ : ℝ) / (n : ℝ)))) := by
        rw [← Real.rpow_intCast, ← Real.rpow_add hq_pos]
        congr 1
        push_cast
        ring

end Corollary

end Papers.arxiv_2502_01984
