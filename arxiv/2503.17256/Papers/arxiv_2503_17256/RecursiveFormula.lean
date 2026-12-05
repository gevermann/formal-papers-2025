module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Elder, Pamela E. Harris, Lybitina
   Koene, Ilana Lavene, Lucy Martinez, Molly Oldham, "Pullback parking functions",
   arXiv:2503.17256v1, https://arxiv.org/abs/2503.17256 (American Journal of Combinatorics 4
   (2025), 1-22, DOI: https://doi.org/10.63151/amjc.v4i.21). Original paper copyright (c) 2025 The
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2503_17256.PopularRegion
public import Papers.arxiv_2503_17256.Specializations

import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.Ring

/-!
# Recursive Enumeration of Pullback and `k`-Naples Parking Functions

This module formalizes the recursive enumeration formulas of Subsection 3.2 of Elder et al.
(`arXiv:2503.17256v1`) under standard Lean axioms:

1. The five-case recursive formula for `|(pullbackPF m n k ℓ)|` (`card_pullbackPF_rec_general` and
   `card_pullbackPF_rec`).
2. The `k`-Naples `(m, n)` recursive formula (`card_kNaplesPF_rec`) together with the genuine-
   carrier counterexample (`card_kNaplesPF_ne_literal_cor_four_five_one`) at `(m, n, k) = (4, 5, 1)`
   showing that the literal classical factor `|\mathrm{PF}_{x, i - 1}|` in `V(i, x, R)` strictly
   undercounts `|\mathrm{PF}_{4, 5}(1)|`.
3. Christensen et al.'s length-`(n + 1)` `k`-Naples recurrence in both `ℕ`
   (`card_kNaplesPFSelf_succ_general`, `card_kNaplesPFSelf_succ`) and `ℚ`
   (`card_kNaplesPFSelf_succ_rat_general`, `card_kNaplesPFSelf_succ_rat`).

## Main declarations

* `Papers.arxiv_2503_17256.pullbackRecX`, `Papers.arxiv_2503_17256.pullbackRecY`,
  `Papers.arxiv_2503_17256.pullbackRecZ`, `Papers.arxiv_2503_17256.pullbackRecV`,
  `Papers.arxiv_2503_17256.pullbackRecW`, `Papers.arxiv_2503_17256.card_pullbackPF_rec_general`,
  `Papers.arxiv_2503_17256.card_pullbackPF_rec`.
* `Papers.arxiv_2503_17256.kNaplesRecX`, `Papers.arxiv_2503_17256.kNaplesRecY`,
  `Papers.arxiv_2503_17256.kNaplesRecZ`, `Papers.arxiv_2503_17256.kNaplesRecV`,
  `Papers.arxiv_2503_17256.kNaplesRecW`, `Papers.arxiv_2503_17256.card_kNaplesPF_rec`,
  `Papers.arxiv_2503_17256.kNaplesRecVLiteral`,
  `Papers.arxiv_2503_17256.card_kNaplesPF_ne_literal_cor_four_five_one`.
* `Papers.arxiv_2503_17256.card_kNaplesPFSelf_succ_general`,
  `Papers.arxiv_2503_17256.card_kNaplesPFSelf_succ`,
  `Papers.arxiv_2503_17256.card_kNaplesPFSelf_succ_rat_general`,
  `Papers.arxiv_2503_17256.card_kNaplesPFSelf_succ_rat`.

## Source correspondence

* `arXiv:2503.17256v1`, Subsection 3.2 (lines 721–1000): `\label{thm:pullback}` (Equations
  `\label{case1}`–`\label{case3b}`, Figures 3–7), and
  `\label{thm:rational recursion}` (Christensen et al.).

## Formalization Notes

* In `\label{cor:knaples mnpfs}` (`Article.tex` line 984), `V(i, x, R)` writes
  `|\mathrm{PF}_{x,i-1}|` in place of `|\mathrm{PF}_{x,i-1}(k)|`; `kNaplesRecV` restores
  `(kNaplesPF x (i - 1) k).card`, and `card_kNaplesPF_ne_literal_cor_four_five_one` witnesses the
  discrepancy at `(m, n, k) = (4, 5, 1)` (see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2503_17256

/-! ### Five-case recursive formula for `(k, ℓ)`-pullback `(m, n)`-parking functions -/

/-- Recursion summand `X(i)` where car `m` backs into spot `i` across a full right popular region
(`R = n - i`). -/
def pullbackRecX (m n k ℓ i : ℕ) : ℕ :=
  (m - 1).choose (n - i) * (pullbackPF ((m - 1) - (n - i)) (i - 1) k ℓ).card *
    (containedPullbackPF (n - i) (n - i) k ℓ).card * min k (n - i)

/-- Definitional unfolding of `pullbackRecX`. -/
theorem pullbackRecX_def (m n k ℓ i : ℕ) :
    pullbackRecX m n k ℓ i =
      (m - 1).choose (n - i) * (pullbackPF ((m - 1) - (n - i)) (i - 1) k ℓ).card *
        (containedPullbackPF (n - i) (n - i) k ℓ).card * min k (n - i) := rfl

/-- Recursion summand `Y(i)` where car `m` pulls forward into spot `i` across a full left popular
region (`R = i - 1`). -/
def pullbackRecY (m n k ℓ i : ℕ) : ℕ :=
  (m - 1).choose (i - 1) * (pullbackPF (i - 1) (i - 1) k ℓ).card *
    (containedPullbackPF (m - i) (n - i) k ℓ).card * min (i - 1) ℓ

/-- Definitional unfolding of `pullbackRecY`. -/
theorem pullbackRecY_def (m n k ℓ i : ℕ) :
    pullbackRecY m n k ℓ i =
      (m - 1).choose (i - 1) * (pullbackPF (i - 1) (i - 1) k ℓ).card *
        (containedPullbackPF (m - i) (n - i) k ℓ).card * min (i - 1) ℓ := rfl

/-- Recursion summand `Z(i, x)` where car `m` directly prefers and parks at spot `i`, with `x`
earlier cars parked to the left of `i`. -/
def pullbackRecZ (m n k ℓ i x : ℕ) : ℕ :=
  (m - 1).choose x * (pullbackPF x (i - 1) k ℓ).card *
    (containedPullbackPF (m - 1 - x) (n - i) k ℓ).card

/-- Definitional unfolding of `pullbackRecZ`. -/
theorem pullbackRecZ_def (m n k ℓ i x : ℕ) :
    pullbackRecZ m n k ℓ i x =
      (m - 1).choose x * (pullbackPF x (i - 1) k ℓ).card *
        (containedPullbackPF (m - 1 - x) (n - i) k ℓ).card := rfl

/-- Recursion summand `V(i, x, R)` where car `m` backs into spot `i` across an interior right
popular region of length `R` (`1 ≤ R ≤ n - i - 1`), leaving spot `i + R + 1` vacant. -/
def pullbackRecV (m n k ℓ i x R : ℕ) : ℕ :=
  (m - 1).choose x * (pullbackPF x (i - 1) k ℓ).card * (m - 1 - x).choose R *
    (containedPullbackPF R R k ℓ).card *
    (containedPullbackPF (m - 1 - x - R) (n - R - i - 1) k ℓ).card * min R k

/-- Definitional unfolding of `pullbackRecV`. -/
theorem pullbackRecV_def (m n k ℓ i x R : ℕ) :
    pullbackRecV m n k ℓ i x R =
      (m - 1).choose x * (pullbackPF x (i - 1) k ℓ).card * (m - 1 - x).choose R *
        (containedPullbackPF R R k ℓ).card *
        (containedPullbackPF (m - 1 - x - R) (n - R - i - 1) k ℓ).card * min R k := rfl

/-- Recursion summand `W(i, x, R)` where car `m` pulls forward into spot `i` across an interior
left popular region of length `R` (`k + 1 ≤ R ≤ i - 2`), leaving spot `i - R - 1` vacant. -/
def pullbackRecW (m n k ℓ i x R : ℕ) : ℕ :=
  (m - 1).choose x * (pullbackPF x (i - R - 2) k ℓ).card * (m - 1 - x).choose R *
    (containedPullbackPF R R k ℓ).card *
    (containedPullbackPF (m - 1 - x - R) (n - i) k ℓ).card * min (R - k) ℓ

/-- Definitional unfolding of `pullbackRecW`. -/
theorem pullbackRecW_def (m n k ℓ i x R : ℕ) :
    pullbackRecW m n k ℓ i x R =
      (m - 1).choose x * (pullbackPF x (i - R - 2) k ℓ).card * (m - 1 - x).choose R *
        (containedPullbackPF R R k ℓ).card *
        (containedPullbackPF (m - 1 - x - R) (n - i) k ℓ).card * min (R - k) ℓ := rfl

private theorem range_succ_eq_Icc_zero (m' : ℕ) :
    Finset.range (m' + 1) = Finset.Icc 0 m' := by ext x; simp [Nat.lt_succ_iff]

private theorem sum_case1_pullback (m' n k ℓ : ℕ) (b : Fin n) :
    ∑ _ ∈ pullbackPFAvoiding m' n k ℓ b, (1 : ℕ) =
      ∑ x ∈ Finset.Icc 0 m', pullbackRecZ (m' + 1) n k ℓ ((b : ℕ) + 1) x := by
  trans ∑ α ∈ pullbackPFAvoiding m' n k ℓ b,
      (fun _ ↦ 1) (leftBarrierOcc k ℓ b α) * (fun _ ↦ 1) (rightBarrierOcc k ℓ b α)
  · simp
  rw [sum_pullbackPFAvoiding_mul m' n k ℓ b (fun _ ↦ 1) (fun _ ↦ 1), range_succ_eq_Icc_zero]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hb2 := b.2
  rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_const, smul_eq_mul, mul_one,
    ← card_containedPullbackPF_eq_card_pullbackPFAvoiding_zero, pullbackRecZ_def,
    show n - ((b : ℕ) + 1) = n - 1 - (b : ℕ) by omega, Nat.add_sub_cancel, Nat.add_sub_cancel]

private theorem sum_case2_pullback (m' n k ℓ : ℕ) (b : Fin n) :
    ∑ α ∈ pullbackPFAvoiding m' n k ℓ b, min (rightPopularLen (occupiedSpotSet k ℓ α) b) k =
      pullbackRecX (m' + 1) n k ℓ ((b : ℕ) + 1) +
        ∑ x ∈ Finset.Icc 0 m', ∑ R ∈ Finset.Icc 1 (n - ((b : ℕ) + 1) - 1),
          pullbackRecV (m' + 1) n k ℓ ((b : ℕ) + 1) x R := by
  let i := (b : ℕ) + 1
  let r := n - 1 - (b : ℕ)
  have hri : n - i = r := by dsimp [i, r]; have := b.2; omega
  let wR : Finset (Fin (r + 1)) → ℕ := fun occR ↦ min (rightPopularLen occR 0) k
  trans ∑ α ∈ pullbackPFAvoiding m' n k ℓ b,
      (fun _ ↦ 1) (leftBarrierOcc k ℓ b α) * wR (rightBarrierOcc k ℓ b α)
  · exact Finset.sum_congr rfl fun α _ ↦ by rw [one_mul, rightPopularLen_occupiedSpotSet_eq]
  rw [sum_pullbackPFAvoiding_mul m' n k ℓ b (fun _ ↦ 1) wR, range_succ_eq_Icc_zero]
  have hsplit_y (y : ℕ) : ∑ αR ∈ pullbackPFAvoiding y (r + 1) k ℓ 0, wR (occupiedSpotSet k ℓ αR) =
      (if y = r then (containedPullbackPF r r k ℓ).card * min k r else 0) +
        ∑ R ∈ Finset.Icc 1 (r - 1), y.choose R * (containedPullbackPF R R k ℓ).card *
          (containedPullbackPF (y - R) (r - R - 1) k ℓ).card * min R k := by
    have hmaps : ∀ αR ∈ pullbackPFAvoiding y (r + 1) k ℓ 0,
        rightPopularLen (occupiedSpotSet k ℓ αR) 0 ∈ Finset.range (r + 1) :=
      fun αR _ ↦ Finset.mem_range.mpr (by
        have h := rightPopularLen_le (occupiedSpotSet k ℓ αR) 0
        simp only [Fin.val_zero] at h; omega)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_range_succ, add_comm]
    congr 1
    · have heq_f : (pullbackPFAvoiding y (r + 1) k ℓ 0).filter
          (fun αR ↦ rightPopularLen (occupiedSpotSet k ℓ αR) 0 = r) =
          if y = r then pullbackPFAvoiding y (r + 1) k ℓ 0 else ∅ := by
        ext αR; split_ifs with hy
        · simp only [Finset.mem_filter, and_iff_left_iff_imp]
          exact fun hαR ↦ (rightPopularLen_zero_eq_max_iff hαR).mpr hy
        · simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          exact fun hαR hlen ↦ hy ((rightPopularLen_zero_eq_max_iff hαR).mp hlen)
      trans ∑ _ ∈ (pullbackPFAvoiding y (r + 1) k ℓ 0).filter
          (fun αR ↦ rightPopularLen (occupiedSpotSet k ℓ αR) 0 = r), min r k
      · exact Finset.sum_congr rfl fun αR hαR ↦ by dsimp [wR]; rw [(Finset.mem_filter.mp hαR).2]
      rw [heq_f]; split_ifs with hy
      · subst hy; rw [Finset.sum_const, smul_eq_mul,
          card_containedPullbackPF_eq_card_pullbackPFAvoiding_zero, Nat.min_comm]
      · simp
    · have hbot : ∀ R ∈ Finset.range r,
          ∑ αR ∈ (pullbackPFAvoiding y (r + 1) k ℓ 0).filter
              (fun αR ↦ rightPopularLen (occupiedSpotSet k ℓ αR) 0 = R),
            wR (occupiedSpotSet k ℓ αR) =
          y.choose R * (containedPullbackPF R R k ℓ).card *
            (containedPullbackPF (y - R) (r - R - 1) k ℓ).card * min R k := fun R hR ↦ by
        trans ∑ _ ∈ (pullbackPFAvoiding y (r + 1) k ℓ 0).filter
            (fun αR ↦ rightPopularLen (occupiedSpotSet k ℓ αR) 0 = R), min R k
        · exact Finset.sum_congr rfl fun αR hαR ↦ by dsimp [wR]; rw [(Finset.mem_filter.mp hαR).2]
        rw [Finset.sum_const, smul_eq_mul,
          card_filter_rightPopularLen_eq_of_lt (Finset.mem_range.mp hR)]
      rw [Finset.sum_congr rfl hbot]
      have hsub_s : Finset.Icc 1 (r - 1) ⊆ Finset.range r := fun R hR ↦ by
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hR; exact Finset.mem_range.mpr (by omega)
      refine (Finset.sum_subset hsub_s fun R hR hnot ↦ ?_).symm
      have hR0 : R = 0 := by
        have := Finset.mem_range.mp hR; rw [Finset.mem_Icc] at hnot; omega
      rw [hR0, Nat.zero_min, mul_zero]
  trans (∑ x ∈ Finset.Icc 0 m', if m' - x = r then m'.choose x * (pullbackPF x (b : ℕ) k ℓ).card *
      (containedPullbackPF r r k ℓ).card * min k r else 0) +
    ∑ x ∈ Finset.Icc 0 m', ∑ R ∈ Finset.Icc 1 (r - 1), pullbackRecV (m' + 1) n k ℓ i x R
  · rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_const, smul_eq_mul, mul_one, hsplit_y (m' - x), mul_add, Finset.mul_sum]
    congr 1
    · split_ifs <;> ring
    · refine Finset.sum_congr rfl fun R _ ↦ ?_
      have hb2 := b.2
      rw [pullbackRecV_def, show n - R - i - 1 = r - R - 1 by dsimp [i, r]; omega,
        show i - 1 = (b : ℕ) from Nat.add_sub_cancel _ _, Nat.add_sub_cancel]; ring
  rw [show n - ((b : ℕ) + 1) - 1 = r - 1 by omega]; congr 1
  rw [pullbackRecX_def, hri, show i - 1 = (b : ℕ) from Nat.add_sub_cancel _ _, Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
  · simp [hr0]
  · by_cases hrm : r ≤ m'
    · trans ∑ x ∈ Finset.Icc 0 m', if x = m' - r then m'.choose x *
          (pullbackPF x (b : ℕ) k ℓ).card * (containedPullbackPF r r k ℓ).card * min k r else 0
      · exact Finset.sum_congr rfl fun x hx ↦ by
          have hiff : m' - x = r ↔ x = m' - r := by have := (Finset.mem_Icc.mp hx).2; omega
          simp only [hiff]
      · simp only [Finset.sum_ite_eq', Finset.mem_Icc, Nat.zero_le, Nat.sub_le, and_self,
          ↓reduceIte, Nat.choose_symm hrm]
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp only [zero_mul]
      exact Finset.sum_eq_zero fun x _ ↦ by
        have hne : m' - x ≠ r := by omega
        simp [hne]

private theorem sum_case3_pullback (m' n k ℓ : ℕ) (b : Fin n) :
    ∑ α ∈ pullbackPFAvoiding m' n k ℓ b,
        (if leftPopularLen (occupiedSpotSet k ℓ α) b = (b : ℕ) then min (b : ℕ) ℓ
         else min (leftPopularLen (occupiedSpotSet k ℓ α) b - k) ℓ) =
      pullbackRecY (m' + 1) n k ℓ ((b : ℕ) + 1) +
        ∑ x ∈ Finset.Icc 0 m', ∑ R ∈ Finset.Icc (k + 1) (((b : ℕ) + 1) - 2),
          pullbackRecW (m' + 1) n k ℓ ((b : ℕ) + 1) x R := by
  let i := (b : ℕ) + 1
  let rL := (b : ℕ)
  have hri : n - i = n - 1 - (b : ℕ) := by dsimp [i]; have := b.2; omega
  let wL : Finset (Fin rL) → ℕ := fun occL ↦
    if suffixOccupiedLen occL = rL then min rL ℓ else min (suffixOccupiedLen occL - k) ℓ
  trans ∑ α ∈ pullbackPFAvoiding m' n k ℓ b,
      wL (leftBarrierOcc k ℓ b α) * (fun _ ↦ 1) (rightBarrierOcc k ℓ b α)
  · exact Finset.sum_congr rfl fun α _ ↦ by rw [mul_one, leftPopularLen_occupiedSpotSet_eq]
  rw [sum_pullbackPFAvoiding_mul m' n k ℓ b wL (fun _ ↦ 1), range_succ_eq_Icc_zero]
  have hsplit_z (z : ℕ) : ∑ αL ∈ pullbackPF z rL k ℓ, wL (occupiedSpotSet k ℓ αL) =
      (if z = rL then (pullbackPF rL rL k ℓ).card * min rL ℓ else 0) +
        ∑ R ∈ Finset.Icc (k + 1) (i - 2), z.choose R * (pullbackPF (z - R) (i - R - 2) k ℓ).card *
          (containedPullbackPF R R k ℓ).card * min (R - k) ℓ := by
    have hmaps : ∀ αL ∈ pullbackPF z rL k ℓ,
        suffixOccupiedLen (occupiedSpotSet k ℓ αL) ∈ Finset.range (rL + 1) :=
      fun _ _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (suffixOccupiedLen_le _))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_range_succ, add_comm]
    congr 1
    · have heq_f : (pullbackPF z rL k ℓ).filter
          (fun αL ↦ suffixOccupiedLen (occupiedSpotSet k ℓ αL) = rL) =
          if z = rL then pullbackPF z rL k ℓ else ∅ := by
        ext αL; split_ifs with hz
        · simp only [Finset.mem_filter, and_iff_left_iff_imp]
          exact fun hαL ↦ (suffixOccupiedLen_eq_max_iff hαL).mpr hz
        · simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          exact fun hαL hlen ↦ hz ((suffixOccupiedLen_eq_max_iff hαL).mp hlen)
      trans ∑ _ ∈ (pullbackPF z rL k ℓ).filter
          (fun αL ↦ suffixOccupiedLen (occupiedSpotSet k ℓ αL) = rL), min rL ℓ
      · exact Finset.sum_congr rfl fun αL hαL ↦ by
          dsimp [wL]; rw [(Finset.mem_filter.mp hαL).2]; simp
      rw [heq_f]
      split_ifs with hz
      · subst hz; rw [Finset.sum_const, smul_eq_mul]
      · simp
    · have hbot : ∀ R ∈ Finset.range rL,
          ∑ αL ∈ (pullbackPF z rL k ℓ).filter
              (fun αL ↦ suffixOccupiedLen (occupiedSpotSet k ℓ αL) = R),
            wL (occupiedSpotSet k ℓ αL) =
          z.choose R * (pullbackPF (z - R) (i - R - 2) k ℓ).card *
            (containedPullbackPF R R k ℓ).card * min (R - k) ℓ := fun R hR ↦ by
        have hR_lt : R < rL := Finset.mem_range.mp hR
        trans ∑ _ ∈ (pullbackPF z rL k ℓ).filter
            (fun αL ↦ suffixOccupiedLen (occupiedSpotSet k ℓ αL) = R), min (R - k) ℓ
        · exact Finset.sum_congr rfl fun αL hαL ↦ by
            dsimp [wL]; rw [(Finset.mem_filter.mp hαL).2]; simp [ne_of_lt hR_lt]
        rw [Finset.sum_const, smul_eq_mul, card_filter_suffixOccupiedLen_eq_of_lt hR_lt,
          show rL - R - 1 = i - R - 2 by omega]
      rw [Finset.sum_congr rfl hbot]
      have hsub_s : Finset.Icc (k + 1) (i - 2) ⊆ Finset.range rL := fun R hR ↦ by
        obtain ⟨_, h2⟩ := Finset.mem_Icc.mp hR
        exact Finset.mem_range.mpr (by dsimp [i] at h2; omega)
      refine (Finset.sum_subset hsub_s fun R hR hnot ↦ ?_).symm
      have hRk : R ≤ k := by
        have := Finset.mem_range.mp hR; rw [Finset.mem_Icc] at hnot; dsimp [i] at hnot; omega
      rw [show R - k = 0 by omega, Nat.zero_min, mul_zero]
  trans (∑ z ∈ Finset.Icc 0 m', if z = rL then m'.choose rL * (pullbackPF rL rL k ℓ).card *
      (containedPullbackPF (m' - rL) (n - i) k ℓ).card * min rL ℓ else 0) +
    ∑ R ∈ Finset.Icc (k + 1) (i - 2), ∑ z ∈ Finset.Icc 0 m',
      m'.choose z * z.choose R * (pullbackPF (z - R) (i - R - 2) k ℓ).card *
        (containedPullbackPF R R k ℓ).card *
        (containedPullbackPF (m' - z) (n - i) k ℓ).card * min (R - k) ℓ
  · rw [← Finset.sum_comm (s := Finset.Icc 0 m'), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_const, smul_eq_mul, mul_one,
      ← card_containedPullbackPF_eq_card_pullbackPFAvoiding_zero, ← hri, hsplit_z z,
      mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · split_ifs with hz
      · subst hz; ring
      · simp
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  congr 1
  · simp only [Finset.sum_ite_eq', Finset.mem_Icc, Nat.zero_le, true_and]
    rw [pullbackRecY_def, show i - 1 = rL from Nat.add_sub_cancel _ _, Nat.add_sub_cancel,
      show (m' + 1) - i = m' - rL by dsimp [i, rL]; omega]
    split_ifs with hrL
    · rfl
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  · symm; rw [Finset.sum_comm]; symm
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    by_cases hRm : R ≤ m'
    · rw [← Finset.sum_subset (Finset.Icc_subset_Icc (Nat.zero_le R) le_rfl) (fun z hz_mem hz ↦ by
        have := (Finset.mem_Icc.mp hz_mem).2; rw [Finset.mem_Icc] at hz
        rw [Nat.choose_eq_zero_of_lt (n := z) (k := R) (by omega)]; simp)]
      symm
      rw [← Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (Nat.sub_le m' R)) (fun x hx hnot ↦ by
        have := (Finset.mem_Icc.mp hx).2; rw [Finset.mem_Icc] at hnot
        rw [pullbackRecW_def, Nat.add_sub_cancel,
          Nat.choose_eq_zero_of_lt (n := m' - x) (k := R) (by omega)]; simp)]
      refine Finset.sum_bij (fun x _ ↦ x + R)
        (fun x hx ↦ Finset.mem_Icc.mpr ⟨by omega, by have := (Finset.mem_Icc.mp hx).2; omega⟩)
        (fun _ _ _ _ h ↦ Nat.add_right_cancel h)
        (fun z hz ↦ ⟨z - R, Finset.mem_Icc.mpr ⟨Nat.zero_le _,
          by have := (Finset.mem_Icc.mp hz).2; omega⟩,
          Nat.sub_add_cancel (Finset.mem_Icc.mp hz).1⟩) fun x hx ↦ ?_
      rw [pullbackRecW_def, Nat.add_sub_cancel, Nat.add_sub_cancel,
        show m' - (x + R) = m' - x - R by omega]
      have hch : m'.choose (x + R) * (x + R).choose R = m'.choose x * (m' - x).choose R := by
        rw [← Nat.choose_symm (Nat.le_add_left R x), Nat.add_sub_cancel,
          Nat.choose_mul (n := m') (Nat.le_add_right x R), Nat.add_sub_cancel_left]
      calc m'.choose x * (pullbackPF x (i - R - 2) k ℓ).card * (m' - x).choose R *
            (containedPullbackPF R R k ℓ).card *
            (containedPullbackPF (m' - x - R) (n - i) k ℓ).card * min (R - k) ℓ
          = (m'.choose x * (m' - x).choose R) * (pullbackPF x (i - R - 2) k ℓ).card *
              (containedPullbackPF R R k ℓ).card *
              (containedPullbackPF (m' - x - R) (n - i) k ℓ).card * min (R - k) ℓ := by ring
        _ = m'.choose (x + R) * (x + R).choose R * (pullbackPF x (i - R - 2) k ℓ).card *
              (containedPullbackPF R R k ℓ).card *
              (containedPullbackPF (m' - x - R) (n - i) k ℓ).card * min (R - k) ℓ := by
              rw [hch]
    · rw [Finset.sum_eq_zero (fun z hz ↦ by
          have := (Finset.mem_Icc.mp hz).2
          rw [Nat.choose_eq_zero_of_lt (n := z) (k := R) (by omega)]; simp),
        Finset.sum_eq_zero (fun x _ ↦ by
          rw [pullbackRecW_def, Nat.add_sub_cancel,
            Nat.choose_eq_zero_of_lt (n := m' - x) (k := R) (by omega)]; simp)]

/-- **General five-case recursive formula for `(k, ℓ)`-pullback `(m, n)`-parking functions** (for
arbitrary `n, k, ℓ : ℕ` and `1 ≤ m`, with no upper bounds on `m`, `k`, or `ℓ`). -/
theorem card_pullbackPF_rec_general {m : ℕ} (n k ℓ : ℕ) (hm : 1 ≤ m) :
    (pullbackPF m n k ℓ).card =
      ∑ i ∈ Finset.Icc 1 n,
        (pullbackRecX m n k ℓ i + pullbackRecY m n k ℓ i +
          ∑ x ∈ Finset.Icc 0 (m - 1),
            (pullbackRecZ m n k ℓ i x +
              ∑ R ∈ Finset.Icc 1 (n - i - 1), pullbackRecV m n k ℓ i x R +
              ∑ R ∈ Finset.Icc (k + 1) (i - 2), pullbackRecW m n k ℓ i x R)) := by
  let m' := m - 1
  have hm_eq : m = m' + 1 := (Nat.sub_add_cancel hm).symm
  rw [hm_eq, card_pullbackPF_succ_eq_sum]
  have hspot (b : Fin n) :
      ∑ α ∈ pullbackPFAvoiding m' n k ℓ b,
          (Finset.univ.filter fun a : Fin n ↦
            pullbackStep k ℓ (occupiedSpotSet k ℓ α) a = some b).card =
        pullbackRecX (m' + 1) n k ℓ ((b : ℕ) + 1) +
          pullbackRecY (m' + 1) n k ℓ ((b : ℕ) + 1) +
          ∑ x ∈ Finset.Icc 0 m',
            (pullbackRecZ (m' + 1) n k ℓ ((b : ℕ) + 1) x +
              ∑ R ∈ Finset.Icc 1 (n - ((b : ℕ) + 1) - 1),
                pullbackRecV (m' + 1) n k ℓ ((b : ℕ) + 1) x R +
              ∑ R ∈ Finset.Icc (k + 1) (((b : ℕ) + 1) - 2),
                pullbackRecW (m' + 1) n k ℓ ((b : ℕ) + 1) x R) := by
    trans ∑ α ∈ pullbackPFAvoiding m' n k ℓ b,
        (1 + min (rightPopularLen (occupiedSpotSet k ℓ α) b) k +
          (if leftPopularLen (occupiedSpotSet k ℓ α) b = (b : ℕ) then min (b : ℕ) ℓ
           else min (leftPopularLen (occupiedSpotSet k ℓ α) b - k) ℓ))
    · exact Finset.sum_congr rfl fun α hα ↦
        card_filter_pullbackStep_eq k ℓ (Finset.mem_filter.mp hα).2
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_case1_pullback, sum_case2_pullback,
      sum_case3_pullback]
    simp only [Finset.sum_add_distrib]; ac_rfl
  rw [Finset.sum_congr rfl fun b _ ↦ hspot b, Nat.add_sub_cancel]
  exact Finset.sum_bij (fun b _ ↦ (b : ℕ) + 1)
    (fun b _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, b.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Nat.add_right_cancel h))
    (fun i hi ↦ ⟨⟨i - 1, by have := Finset.mem_Icc.mp hi; omega⟩, Finset.mem_univ _,
      Nat.sub_add_cancel (Finset.mem_Icc.mp hi).1⟩)
    (fun _ _ ↦ rfl)

/-- **Recursive formula for `(k, ℓ)`-pullback `(m, n)`-parking functions**: for `1 ≤ m ≤ n`,
`k ≤ n - 1`, and `ℓ ≤ n - 1`, `|(pullbackPF m n k ℓ)|` equals the five-case sum over `1 ≤ i ≤ n`. -/
theorem card_pullbackPF_rec {m n k ℓ : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hk : k ≤ n - 1)
    (hℓ : ℓ ≤ n - 1) :
    (pullbackPF m n k ℓ).card =
      ∑ i ∈ Finset.Icc 1 n,
        (pullbackRecX m n k ℓ i + pullbackRecY m n k ℓ i +
          ∑ x ∈ Finset.Icc 0 (m - 1),
            (pullbackRecZ m n k ℓ i x +
              ∑ R ∈ Finset.Icc 1 (n - i - 1), pullbackRecV m n k ℓ i x R +
              ∑ R ∈ Finset.Icc (k + 1) (i - 2), pullbackRecW m n k ℓ i x R)) := by
  have hk_lt : k < n := Nat.lt_of_le_pred (le_trans hm hmn) hk
  have hℓ_lt : ℓ < n := Nat.lt_of_le_pred (le_trans hm hmn) hℓ
  have hk_min : min k (n - 1) = k := Nat.min_eq_left (Nat.le_pred_of_lt hk_lt)
  have hℓ_min : min ℓ (n - 1) = ℓ := Nat.min_eq_left (Nat.le_pred_of_lt hℓ_lt)
  rw [← hk_min, ← hℓ_min]
  simpa only [hk_min, hℓ_min] using
    card_pullbackPF_rec_general n (min k (n - 1)) (min ℓ (n - 1)) hm

/-! ### `k`-Naples `(m, n)` recurrence and literal-formula counterexample -/

/-- `k`-Naples recursion summand `X(i)` at `ℓ = n - 1`. -/
def kNaplesRecX (m n k i : ℕ) : ℕ :=
  (m - 1).choose (n - i) * (kNaplesPF ((m - 1) - (n - i)) (i - 1) k).card *
    (containedPullbackPF (n - i) (n - i) k (n - 1)).card * min k (n - i)

/-- Definitional unfolding of `kNaplesRecX`. -/
theorem kNaplesRecX_def (m n k i : ℕ) :
    kNaplesRecX m n k i =
      (m - 1).choose (n - i) * (kNaplesPF ((m - 1) - (n - i)) (i - 1) k).card *
        (containedPullbackPF (n - i) (n - i) k (n - 1)).card * min k (n - i) := rfl

/-- `k`-Naples recursion summand `Y(i)` at `ℓ = n - 1`. -/
def kNaplesRecY (m n k i : ℕ) : ℕ :=
  (m - 1).choose (i - 1) * (kNaplesPFSelf (i - 1) k).card *
    (containedPullbackPF (m - i) (n - i) k (n - 1)).card * (i - 1)

/-- Definitional unfolding of `kNaplesRecY`. -/
theorem kNaplesRecY_def (m n k i : ℕ) :
    kNaplesRecY m n k i =
      (m - 1).choose (i - 1) * (kNaplesPFSelf (i - 1) k).card *
        (containedPullbackPF (m - i) (n - i) k (n - 1)).card * (i - 1) := rfl

/-- `k`-Naples recursion summand `Z(i, x)` at `ℓ = n - 1`. -/
def kNaplesRecZ (m n k i x : ℕ) : ℕ :=
  (m - 1).choose x * (kNaplesPF x (i - 1) k).card *
    (containedPullbackPF (m - 1 - x) (n - i) k (n - 1)).card

/-- Definitional unfolding of `kNaplesRecZ`. -/
theorem kNaplesRecZ_def (m n k i x : ℕ) :
    kNaplesRecZ m n k i x =
      (m - 1).choose x * (kNaplesPF x (i - 1) k).card *
        (containedPullbackPF (m - 1 - x) (n - i) k (n - 1)).card := rfl

/-- Repaired `k`-Naples recursion summand `V(i, x, R)` at `ℓ = n - 1`, using the `k`-Naples factor
`(kNaplesPF x (i - 1) k).card`. -/
def kNaplesRecV (m n k i x R : ℕ) : ℕ :=
  (m - 1).choose x * (kNaplesPF x (i - 1) k).card * (m - 1 - x).choose R *
    (containedPullbackPF R R k (n - 1)).card *
    (containedPullbackPF (m - 1 - x - R) (n - R - i - 1) k (n - 1)).card * min R k

/-- Definitional unfolding of `kNaplesRecV`. -/
theorem kNaplesRecV_def (m n k i x R : ℕ) :
    kNaplesRecV m n k i x R =
      (m - 1).choose x * (kNaplesPF x (i - 1) k).card * (m - 1 - x).choose R *
        (containedPullbackPF R R k (n - 1)).card *
        (containedPullbackPF (m - 1 - x - R) (n - R - i - 1) k (n - 1)).card * min R k := rfl

/-- `k`-Naples recursion summand `W(i, x, R)` at `ℓ = n - 1`. -/
def kNaplesRecW (m n k i x R : ℕ) : ℕ :=
  (m - 1).choose x * (kNaplesPF x (i - R - 2) k).card * (m - 1 - x).choose R *
    (containedPullbackPF R R k (n - 1)).card *
    (containedPullbackPF (m - 1 - x - R) (n - i) k (n - 1)).card * (R - k)

/-- Definitional unfolding of `kNaplesRecW`. -/
theorem kNaplesRecW_def (m n k i x R : ℕ) :
    kNaplesRecW m n k i x R =
      (m - 1).choose x * (kNaplesPF x (i - R - 2) k).card * (m - 1 - x).choose R *
        (containedPullbackPF R R k (n - 1)).card *
        (containedPullbackPF (m - 1 - x - R) (n - i) k (n - 1)).card * (R - k) := rfl

/-- **Recursive formula for `k`-Naples `(m, n)`-parking functions**: specializing `ℓ = n - 1` for
`1 ≤ m ≤ n` and `k ≤ n - 1`. -/
theorem card_kNaplesPF_rec {m n k : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hk : k ≤ n - 1) :
    (kNaplesPF m n k).card =
      ∑ i ∈ Finset.Icc 1 n,
        (kNaplesRecX m n k i + kNaplesRecY m n k i +
          ∑ x ∈ Finset.Icc 0 (m - 1),
            (kNaplesRecZ m n k i x +
              ∑ R ∈ Finset.Icc 1 (n - i - 1), kNaplesRecV m n k i x R +
              ∑ R ∈ Finset.Icc (k + 1) (i - 2), kNaplesRecW m n k i x R)) := by
  rw [kNaplesPF_eq_pullbackPF, card_pullbackPF_rec hm hmn hk le_rfl]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
  rw [pullbackRecX_def, kNaplesRecX_def,
    ← kNaplesPF_eq_pullbackPF_of_ge (m := (m - 1) - (n - i)) (n := i - 1) (ℓ := n - 1) (by omega),
    pullbackRecY_def, kNaplesRecY_def, kNaplesPFSelf_def,
    ← kNaplesPF_eq_pullbackPF_of_ge (m := i - 1) (n := i - 1) (ℓ := n - 1) (by omega),
    Nat.min_eq_left (a := i - 1) (b := n - 1) (by omega)]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun x _ ↦ ?_)
  rw [pullbackRecZ_def, kNaplesRecZ_def,
    ← kNaplesPF_eq_pullbackPF_of_ge (m := x) (n := i - 1) (ℓ := n - 1) (by omega)]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [pullbackRecV_def, kNaplesRecV_def,
        ← kNaplesPF_eq_pullbackPF_of_ge (m := x) (n := i - 1) (ℓ := n - 1) (by omega)]
  · exact Finset.sum_congr rfl fun R hR ↦ by
      have := (Finset.mem_Icc.mp hR).2
      rw [pullbackRecW_def, kNaplesRecW_def,
        ← kNaplesPF_eq_pullbackPF_of_ge (m := x) (n := i - R - 2) (ℓ := n - 1) (by omega),
        Nat.min_eq_left (a := R - k) (b := n - 1) (by omega)]

/-- Literal `V(i, x, R)` summand with classical `(classicalPF x (i - 1)).card` in place of
`(kNaplesPF x (i - 1) k).card`. -/
def kNaplesRecVLiteral (m n k i x R : ℕ) : ℕ :=
  (m - 1).choose x * (classicalPF x (i - 1)).card * (m - 1 - x).choose R *
    (containedPullbackPF R R k (n - 1)).card *
    (containedPullbackPF (m - 1 - x - R) (n - R - i - 1) k (n - 1)).card * min R k

/-- Definitional unfolding of `kNaplesRecVLiteral`. -/
theorem kNaplesRecVLiteral_def (m n k i x R : ℕ) :
    kNaplesRecVLiteral m n k i x R =
      (m - 1).choose x * (classicalPF x (i - 1)).card * (m - 1 - x).choose R *
        (containedPullbackPF R R k (n - 1)).card *
        (containedPullbackPF (m - 1 - x - R) (n - R - i - 1) k (n - 1)).card * min R k := rfl

/-- **Counterexample at `(m, n, k) = (4, 5, 1)`**: replacing `(kNaplesPF x (i - 1) k).card` by
`(classicalPF x (i - 1)).card` in `V(i, x, R)` strictly undercounts `(kNaplesPF 4 5 1).card`. -/
theorem card_kNaplesPF_ne_literal_cor_four_five_one :
    (kNaplesPF 4 5 1).card ≠
      ∑ i ∈ Finset.Icc 1 5,
        (kNaplesRecX 4 5 1 i + kNaplesRecY 4 5 1 i +
          ∑ x ∈ Finset.Icc 0 3,
            (kNaplesRecZ 4 5 1 i x +
              ∑ R ∈ Finset.Icc 1 (5 - i - 1), kNaplesRecVLiteral 4 5 1 i x R +
              ∑ R ∈ Finset.Icc 2 (i - 2), kNaplesRecW 4 5 1 i x R)) := by
  have hle_V (i x R : ℕ) : kNaplesRecVLiteral 4 5 1 i x R ≤ kNaplesRecV 4 5 1 i x R := by
    rw [kNaplesRecVLiteral_def, kNaplesRecV_def, ← kNaplesPF_zero]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Finset.card_le_card (kNaplesPF_mono (Nat.zero_le 1)))))))
  rw [card_kNaplesPF_rec (m := 4) (n := 5) (k := 1) (by omega) (by omega) (by omega)]
  refine ne_of_gt (Finset.sum_lt_sum
    (fun i _ ↦ Nat.add_le_add_left (Finset.sum_le_sum fun x _ ↦
      Nat.add_le_add_right (Nat.add_le_add_left (Finset.sum_le_sum fun R _ ↦ hle_V i x R) _) _) _)
    ⟨3, by simp, Nat.add_lt_add_left (Finset.sum_lt_sum
      (fun x _ ↦ Nat.add_le_add_right
        (Nat.add_le_add_left (Finset.sum_le_sum fun R _ ↦ hle_V 3 x R) _) _)
      ⟨2, by simp, Nat.add_lt_add_right (Nat.add_lt_add_left ?_ _) _⟩) _⟩)
  rw [show Finset.Icc 1 (5 - 3 - 1) = {1} from rfl, Finset.sum_singleton, Finset.sum_singleton,
    kNaplesRecVLiteral_def, kNaplesRecV_def]
  have hcl : (classicalPF 2 2).card = 3 := card_classicalPF_self 2
  have hkn : (kNaplesPF 2 2 1).card = 4 := by decide
  have hc1 : (containedPullbackPF 1 1 1 4).card = 1 :=
    card_containedPullbackPF_kNaples_self 1 1 (by omega)
  have hc0 : (containedPullbackPF 0 0 1 4).card = 1 := card_containedPullbackPF_zero 0 1 4
  change (3 : ℕ).choose 2 * (classicalPF 2 2).card * (1 : ℕ).choose 1 *
      (containedPullbackPF 1 1 1 4).card * (containedPullbackPF 0 0 1 4).card * min 1 1 <
    (3 : ℕ).choose 2 * (kNaplesPF 2 2 1).card * (1 : ℕ).choose 1 *
      (containedPullbackPF 1 1 1 4).card * (containedPullbackPF 0 0 1 4).card * min 1 1
  rw [hcl, hkn, hc1, hc0]; decide

/-! ### Christensen et al. length-`(n + 1)` recurrence in `ℕ` and `ℚ` -/

/-- **General Christensen et al. length-`(n + 1)` recurrence in `ℕ`** (for all `n, k : ℕ`):
`|(kNaplesPFSelf (n + 1) k)| = ∑_{i=0}^n \binom{n}{i} \min((i + 1) + k, n + 1)
  |(kNaplesPFSelf i k)| (n - i + 1)^{n - i - 1}`. -/
theorem card_kNaplesPFSelf_succ_general (n k : ℕ) :
    (kNaplesPFSelf (n + 1) k).card =
      ∑ i ∈ Finset.Icc 0 n,
        n.choose i * min ((i + 1) + k) (n + 1) *
          (kNaplesPFSelf i k).card * (n - i + 1) ^ (n - i - 1) := by
  rw [kNaplesPFSelf_def, kNaplesPF_eq_pullbackPF, Nat.succ_sub_one,
    card_pullbackPF_rec_general (n + 1) k n (Nat.succ_pos n)]
  refine (Finset.sum_bij (fun i (_ : i ∈ Finset.Icc 0 n) ↦ i + 1)
    (fun i hi ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _,
      Nat.add_le_add_right (Finset.mem_Icc.mp hi).2 1⟩)
    (fun _ _ _ _ h ↦ Nat.add_right_cancel h)
    (fun j hj ↦ ⟨j - 1, Finset.mem_Icc.mpr ⟨Nat.zero_le _,
      by have := Finset.mem_Icc.mp hj; omega⟩, Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1⟩)
    fun i hi ↦ ?_).symm
  have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
  have hV0 (x : ℕ) : ∑ R ∈ Finset.Icc 1 ((n + 1) - (i + 1) - 1),
      pullbackRecV (n + 1) (n + 1) k n (i + 1) x R = 0 :=
    Finset.sum_eq_zero fun R hR ↦ by
      have := Finset.mem_Icc.mp hR; rw [pullbackRecV_def]
      rcases le_or_gt x i with hxi | hix
      · rw [card_containedPullbackPF_of_gt (a := (n + 1 - 1) - x - R)
          (b := (n + 1) - R - (i + 1) - 1) k n (by omega)]; simp
      · rw [Nat.add_sub_cancel i 1, card_pullbackPF_of_gt k n hix]; simp
  have hW0 (x : ℕ) : ∑ R ∈ Finset.Icc (k + 1) ((i + 1) - 2),
      pullbackRecW (n + 1) (n + 1) k n (i + 1) x R = 0 :=
    Finset.sum_eq_zero fun R hR ↦ by
      have := Finset.mem_Icc.mp hR; rw [pullbackRecW_def]
      rcases le_or_gt x ((i + 1) - R - 2) with hx_le | hx_gt
      · rw [card_containedPullbackPF_of_gt (a := (n + 1 - 1) - x - R)
          (b := (n + 1) - (i + 1)) k n (by omega)]; simp
      · rw [card_pullbackPF_of_gt k n hx_gt]; simp
  have hZ_sum : ∑ x ∈ Finset.Icc 0 (n + 1 - 1),
        (pullbackRecZ (n + 1) (n + 1) k n (i + 1) x +
          ∑ R ∈ Finset.Icc 1 ((n + 1) - (i + 1) - 1),
            pullbackRecV (n + 1) (n + 1) k n (i + 1) x R +
          ∑ R ∈ Finset.Icc (k + 1) ((i + 1) - 2),
            pullbackRecW (n + 1) (n + 1) k n (i + 1) x R) =
      n.choose i * (kNaplesPFSelf i k).card * (n - i + 1) ^ (n - i - 1) := by
    rw [Nat.add_sub_cancel]
    trans ∑ x ∈ Finset.Icc 0 n,
      if x = i then n.choose i * (kNaplesPFSelf i k).card * (n - i + 1) ^ (n - i - 1) else 0
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hV0 x, hW0 x, add_zero, add_zero, pullbackRecZ_def, Nat.add_sub_cancel n 1,
        Nat.add_sub_cancel i 1, show (n + 1) - (i + 1) = n - i by omega]
      rcases lt_trichotomy x i with hlt | hxi | hgt
      · simp only [ne_of_lt hlt, ↓reduceIte]
        rw [card_containedPullbackPF_of_gt k n (by omega)]; simp
      · rw [hxi]; simp only [↓reduceIte, kNaplesPFSelf_def]
        rw [← kNaplesPF_eq_pullbackPF_of_ge (m := i) (n := i) (ℓ := n) (by omega),
          card_containedPullbackPF_kNaples_self (n - i) k (by omega)]
      · simp only [ne_of_gt hgt, ↓reduceIte]; rw [card_pullbackPF_of_gt k n hgt]; simp
    · simp only [Finset.sum_ite_eq', hi, ↓reduceIte]
  have hX : pullbackRecX (n + 1) (n + 1) k n (i + 1) =
      n.choose i * (kNaplesPFSelf i k).card * (n - i + 1) ^ (n - i - 1) * min k (n - i) := by
    rw [pullbackRecX_def, Nat.add_sub_cancel n 1, Nat.add_sub_cancel i 1,
      show (n + 1) - (i + 1) = n - i by omega, show n - (n - i) = i by omega,
      Nat.choose_symm hin, kNaplesPFSelf_def,
      ← kNaplesPF_eq_pullbackPF_of_ge (m := i) (n := i) (ℓ := n) (by omega),
      card_containedPullbackPF_kNaples_self (n - i) k (by omega)]
  have hY : pullbackRecY (n + 1) (n + 1) k n (i + 1) =
      n.choose i * (kNaplesPFSelf i k).card * (n - i + 1) ^ (n - i - 1) * i := by
    rw [pullbackRecY_def, Nat.add_sub_cancel n 1, Nat.add_sub_cancel i 1,
      show (n + 1) - (i + 1) = n - i by omega, Nat.min_eq_left hin,
      kNaplesPFSelf_def, ← kNaplesPF_eq_pullbackPF_of_ge (m := i) (n := i) (ℓ := n) (by omega),
      card_containedPullbackPF_kNaples_self (n - i) k (by omega)]
  have hmin_add : min k (n - i) + i + 1 = min ((i + 1) + k) (n + 1) := by omega
  rw [hZ_sum, hX, hY, ← hmin_add]
  ring

/-- **Christensen et al. length-`(n + 1)` recurrence in `ℕ`**: for `1 ≤ n` and `k ≤ n - 1`,
`|(kNaplesPFSelf (n + 1) k)|` satisfies the one-sum recursive formula. -/
theorem card_kNaplesPFSelf_succ {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n - 1) :
    (kNaplesPFSelf (n + 1) k).card =
      ∑ i ∈ Finset.Icc 0 n,
        n.choose i * min ((i + 1) + k) (n + 1) *
          (kNaplesPFSelf i k).card * (n - i + 1) ^ (n - i - 1) := by
  have hk_lt : k < n := Nat.lt_of_le_pred hn hk
  have hk_min : min k (n - 1) = k := Nat.min_eq_left (Nat.le_pred_of_lt hk_lt)
  rw [← hk_min]
  simpa only [hk_min] using card_kNaplesPFSelf_succ_general n (min k (n - 1))

private theorem card_kNaplesPFSelf_succ_rat_of_nat {n k : ℕ}
    (hnat : (kNaplesPFSelf (n + 1) k).card =
      ∑ i ∈ Finset.Icc 0 n,
        n.choose i * min ((i + 1) + k) (n + 1) *
          (kNaplesPFSelf i k).card * (n - i + 1) ^ (n - i - 1)) :
    ((kNaplesPFSelf (n + 1) k).card : ℚ) =
      ∑ i ∈ Finset.Icc 0 n,
        (n.choose i : ℚ) * (min ((i + 1) + k) (n + 1) : ℚ) *
          ((kNaplesPFSelf i k).card : ℚ) *
          ((n - i + 1 : ℚ) ^ ((n : ℤ) - (i : ℤ) - 1)) := by
  have h := congrArg (Nat.cast (R := ℚ)) hnat
  simp only [Nat.cast_sum, Nat.cast_mul] at h
  rw [h]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
  congr 1
  · congr 1; congr 1
    rcases le_total ((i + 1) + k) (n + 1) with hle | hle
    · have hq : ((i : ℚ) + 1 + k) ≤ (n : ℚ) + 1 := by
        simpa only [Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_one, Int.cast_natCast] using
          Rat.intCast_le_intCast.mpr (Nat.cast_le (α := ℤ).mpr hle)
      rw [min_eq_left hle, min_eq_left hq]; simp
    · have hq : (n : ℚ) + 1 ≤ ((i : ℚ) + 1 + k) := by
        simpa only [Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_one, Int.cast_natCast] using
          Rat.intCast_le_intCast.mpr (Nat.cast_le (α := ℤ).mpr hle)
      rw [min_eq_right hle, min_eq_right hq]; simp
  · rcases eq_or_lt_of_le hin with rfl | hlt
    · simp
    · have hexp : (n : ℤ) - (i : ℤ) - 1 = ((n - i - 1 : ℕ) : ℤ) := by omega
      rw [hexp, zpow_natCast, Nat.cast_pow, Nat.cast_add, Nat.cast_sub hin, Nat.cast_one]

/-- **General Christensen et al. length-`(n + 1)` recurrence in `ℚ`** (for all `n, k : ℕ`, with
genuine integer exponent `(n : ℤ) - (i : ℤ) - 1`, evaluating `(1 : ℚ) ^ (-1 : ℤ) = 1` at
`i = n`). -/
theorem card_kNaplesPFSelf_succ_rat_general (n k : ℕ) :
    ((kNaplesPFSelf (n + 1) k).card : ℚ) =
      ∑ i ∈ Finset.Icc 0 n,
        (n.choose i : ℚ) * (min ((i + 1) + k) (n + 1) : ℚ) *
          ((kNaplesPFSelf i k).card : ℚ) *
          ((n - i + 1 : ℚ) ^ ((n : ℤ) - (i : ℤ) - 1)) :=
  card_kNaplesPFSelf_succ_rat_of_nat (card_kNaplesPFSelf_succ_general n k)

/-- **Christensen et al. length-`(n + 1)` recurrence in `ℚ`** (for `1 ≤ n` and `k ≤ n - 1`, with
integer exponent `(n : ℤ) - (i : ℤ) - 1`). -/
theorem card_kNaplesPFSelf_succ_rat {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n - 1) :
    ((kNaplesPFSelf (n + 1) k).card : ℚ) =
      ∑ i ∈ Finset.Icc 0 n,
        (n.choose i : ℚ) * (min ((i + 1) + k) (n + 1) : ℚ) *
          ((kNaplesPFSelf i k).card : ℚ) *
          ((n - i + 1 : ℚ) ^ ((n : ℤ) - (i : ℤ) - 1)) :=
  card_kNaplesPFSelf_succ_rat_of_nat (card_kNaplesPFSelf_succ hn hk)

end Papers.arxiv_2503_17256
