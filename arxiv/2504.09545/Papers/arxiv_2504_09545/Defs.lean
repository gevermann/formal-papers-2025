module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, "Note on a problem of Sárközy
   on multiplicative representation functions", arXiv:2504.09545 (v2),
   https://arxiv.org/abs/2504.09545. Original paper copyright (c) 2025 Yuchen Ding, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Order.LiminfLimsup

import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Data.Finset.NatDivisors

/-!
# Divisor-Counting Representation Functions and Linear Classification Definitions

Defines the restricted divisor-counting function $d(\mathcal{A}, m)$, extended absolute
differences on `ℕ∞`, the Sárközy triple minimum difference $f_{\mathcal{A}}(n)$,
characterizations of `Filter.limsup` in `ℕ∞`, the unbounded-difference problem predicates for
linear and polynomial pairs, and the classification Cases I–IV.

## Main declarations

- **Restricted divisor count**:
  `Papers.arxiv_2504_09545.divisorCount`, `Papers.arxiv_2504_09545.divisorCount_def`,
  `Papers.arxiv_2504_09545.divisorCount_empty`, `Papers.arxiv_2504_09545.divisorCount_neg`,
  `Papers.arxiv_2504_09545.divisorCount_zero_of_infinite`,
  `Papers.arxiv_2504_09545.divisorCount_eq_sdiff_zero`,
  `Papers.arxiv_2504_09545.divisorCount_le_natAbs`,
  `Papers.arxiv_2504_09545.divisorCount_lt_top`, `Papers.arxiv_2504_09545.divisorCount_mono`,
  `Papers.arxiv_2504_09545.divisorCount_ge_of_finset_subset`,
  `Papers.arxiv_2504_09545.divisorCount_prime_le`,
  `Papers.arxiv_2504_09545.divisorCount_mul_prime_le`,
  `Papers.arxiv_2504_09545.divisorCount_primePow_mul_eq`.
- **Extended absolute difference on `ℕ∞`**:
  `Papers.arxiv_2504_09545.enatAbsDiff`, `Papers.arxiv_2504_09545.enatAbsDiff_def`,
  `Papers.arxiv_2504_09545.enatAbsDiff_comm`, `Papers.arxiv_2504_09545.enatAbsDiff_self`,
  `Papers.arxiv_2504_09545.enatAbsDiff_top_natCast`,
  `Papers.arxiv_2504_09545.enatAbsDiff_natCast_top`,
  `Papers.arxiv_2504_09545.enatAbsDiff_top_of_ne_top`,
  `Papers.arxiv_2504_09545.enatAbsDiff_of_ne_top_top`,
  `Papers.arxiv_2504_09545.enatAbsDiff_natCast`, `Papers.arxiv_2504_09545.enatAbsDiff_le_add`,
  `Papers.arxiv_2504_09545.enatAbsDiff_le_max`,
  `Papers.arxiv_2504_09545.enatAbsDiff_eq_zero_iff`,
  `Papers.arxiv_2504_09545.natCast_sub_le_enatAbsDiff`,
  `Papers.arxiv_2504_09545.enatAbsDiff_le_of_le`.
- **Sárközy triple difference**:
  `sarkozyTripleMinDiff`, `sarkozyTripleMinDiff_def`,
  `Papers.arxiv_2504_09545.sarkozyTripleMinDiff_eq_sInf`,
  `Papers.arxiv_2504_09545.sarkozyTripleMinDiff_eq_zero_of_pair_zero`.
- **Extended-natural `Filter.limsup` characterizations**:
  `Papers.arxiv_2504_09545.limsup_enat_eq_top_iff`,
  `Papers.arxiv_2504_09545.limsup_enat_eq_top_of_eventually_top`,
  `Papers.arxiv_2504_09545.limsup_enat_eq_top_of_frequently_top`,
  `Papers.arxiv_2504_09545.limsup_enat_le_of_eventually`,
  `Papers.arxiv_2504_09545.limsup_enat_ne_top_of_eventually_le_nat`,
  `Papers.arxiv_2504_09545.limsup_enat_eq_zero_of_eventually_zero`.
- **Unbounded-difference predicates and classification Cases I–IV**:
  `Papers.arxiv_2504_09545.HasUnboundedLinearDiff`,
  `Papers.arxiv_2504_09545.HasUnboundedLinearDiffPos`,
  `Papers.arxiv_2504_09545.hasUnboundedLinearDiff_def`,
  `Papers.arxiv_2504_09545.hasUnboundedLinearDiffPos_def`,
  `Papers.arxiv_2504_09545.hasUnboundedLinearDiff_iff_pos`,
  `Papers.arxiv_2504_09545.hasUnboundedLinearDiff_swap`,
  `Papers.arxiv_2504_09545.hasUnboundedLinearDiff_iff_forall_unbounded`,
  `HasUnboundedPolyDiff`, `hasUnboundedPolyDiff_def`,
  `Papers.arxiv_2504_09545.hasUnboundedPolyDiff_eq_linear`,
  `Papers.arxiv_2504_09545.IsSourceCaseI`, `Papers.arxiv_2504_09545.IsCaseI`,
  `Papers.arxiv_2504_09545.IsCaseII`, `Papers.arxiv_2504_09545.IsCaseIII`,
  `Papers.arxiv_2504_09545.IsCaseIV`, `Papers.arxiv_2504_09545.IsSourceClassification`,
  `Papers.arxiv_2504_09545.IsClassification`,
  `Papers.arxiv_2504_09545.isClassification_swap`,
  `Papers.arxiv_2504_09545.isSourceClassification_imp_isClassification`.

## Source correspondence

Corresponds to `Sarkozy-Problem-v2.tex`:

- Abstract and Problem 1 (lines 98–110): `Papers.arxiv_2504_09545.divisorCount`.
- Triple minimum difference (lines 125–127): `Papers.arxiv_2504_09545.sarkozyTripleMinDiff`.
- Problem 2 and Theorem 1 (lines 130–155):
  `Papers.arxiv_2504_09545.HasUnboundedLinearDiff`,
  `Papers.arxiv_2504_09545.HasUnboundedLinearDiffPos`,
  `Papers.arxiv_2504_09545.IsSourceCaseI`, `Papers.arxiv_2504_09545.IsCaseI`,
  `Papers.arxiv_2504_09545.IsCaseII`, `Papers.arxiv_2504_09545.IsCaseIII`,
  `Papers.arxiv_2504_09545.IsCaseIV`, `Papers.arxiv_2504_09545.IsSourceClassification`,
  `Papers.arxiv_2504_09545.IsClassification`.
- Problem 3 and linear specialization (lines 317–327):
  `Papers.arxiv_2504_09545.HasUnboundedPolyDiff`,
  `Papers.arxiv_2504_09545.hasUnboundedPolyDiff_eq_linear`.
-/

@[expose] public section

namespace Papers.arxiv_2504_09545

/-! ### Restricted divisor count -/

section DivisorCount

/-- The number `d(A, m)` of elements `a ∈ A` dividing `m` in `ℤ`, taking values in `ℕ∞`. -/
noncomputable def divisorCount (A : Set ℕ) (m : ℤ) : ℕ∞ :=
  {a ∈ A | (a : ℤ) ∣ m}.encard

/-- Unfolding equation for `divisorCount`. -/
theorem divisorCount_def (A : Set ℕ) (m : ℤ) :
    divisorCount A m = {a ∈ A | (a : ℤ) ∣ m}.encard := rfl

@[simp, grind =]
theorem divisorCount_empty (m : ℤ) : divisorCount ∅ m = 0 := by
  simp [divisorCount_def]

@[simp, grind =]
theorem divisorCount_neg (A : Set ℕ) (m : ℤ) :
    divisorCount A (-m) = divisorCount A m := by
  simp [divisorCount_def, dvd_neg]

/-- Any infinite set `A` has `divisorCount A 0 = ⊤`, since every `a ∈ A` divides `0`. -/
theorem divisorCount_zero_of_infinite {A : Set ℕ} (hA : A.Infinite) :
    divisorCount A 0 = ⊤ := by
  rw [divisorCount_def]
  have hset : {a ∈ A | (a : ℤ) ∣ 0} = A := by
    ext a
    simp
  rw [hset, hA.encard_eq]

/-- Removing `0` from an infinite set `A` does not change `divisorCount A m` for any `m : ℤ`. -/
theorem divisorCount_eq_sdiff_zero {A : Set ℕ} (hA : A.Infinite) (m : ℤ) :
    divisorCount A m = divisorCount (A \ {0}) m := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [divisorCount_zero_of_infinite hA,
      divisorCount_zero_of_infinite (hA.sdiff (Set.finite_singleton 0))]
  · rw [divisorCount_def, divisorCount_def]
    congr 1
    ext a
    simp only [Set.mem_sep_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨fun ⟨ha, hdiv⟩ ↦ ⟨⟨ha, fun ha0 ↦ hm ?_⟩, hdiv⟩, fun ⟨⟨ha, _⟩, hdiv⟩ ↦ ⟨ha, hdiv⟩⟩
    rw [ha0, Nat.cast_zero, zero_dvd_iff] at hdiv
    exact hdiv

/-- For `m ≠ 0`, `divisorCount A m` is at most `m.natAbs`. -/
theorem divisorCount_le_natAbs (A : Set ℕ) {m : ℤ} (hm : m ≠ 0) :
    divisorCount A m ≤ (m.natAbs : ℕ∞) := by
  rw [divisorCount_def]
  have hsub : {a ∈ A | (a : ℤ) ∣ m} ⊆ ↑m.natAbs.divisors := by
    intro a ha
    rw [Finset.mem_coe, Nat.mem_divisors]
    exact ⟨Int.natCast_dvd.mp ha.2, Int.natAbs_ne_zero.mpr hm⟩
  calc
    {a ∈ A | (a : ℤ) ∣ m}.encard ≤ (m.natAbs.divisors : Set ℕ).encard :=
      Set.encard_le_encard hsub
    _ = (m.natAbs.divisors.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ (m.natAbs : ℕ∞) := Nat.cast_le.mpr (Nat.card_divisors_le_self m.natAbs)

/-- For `m ≠ 0`, `divisorCount A m` is finite (`< ⊤`). -/
theorem divisorCount_lt_top (A : Set ℕ) {m : ℤ} (hm : m ≠ 0) :
    divisorCount A m < ⊤ :=
  (divisorCount_le_natAbs A hm).trans_lt (ENat.natCast_lt_top m.natAbs)

/-- Monotonicity of `divisorCount` with respect to set inclusion. -/
@[gcongr]
theorem divisorCount_mono {A B : Set ℕ} (hAB : A ⊆ B) (m : ℤ) :
    divisorCount A m ≤ divisorCount B m := by
  rw [divisorCount_def, divisorCount_def]
  exact Set.encard_le_encard fun a ha ↦ ⟨hAB ha.1, ha.2⟩

/-- Any finite subset `s` of `A` whose elements all divide `m` gives a lower bound on
`divisorCount A m`. -/
theorem divisorCount_ge_of_finset_subset {A : Set ℕ} {m : ℤ} (s : Finset ℕ)
    (hsA : ↑s ⊆ A) (hsm : ∀ a ∈ s, (a : ℤ) ∣ m) :
    (s.card : ℕ∞) ≤ divisorCount A m := by
  rw [← Set.encard_coe_eq_coe_finsetCard, divisorCount_def]
  exact Set.encard_le_encard fun a ha ↦ ⟨hsA ha, hsm a (Finset.mem_coe.mp ha)⟩

/-- A prime integer has at most `2` divisors in any set `A ⊆ ℕ`. -/
theorem divisorCount_prime_le (A : Set ℕ) {p : ℕ} (hp : p.Prime) :
    divisorCount A (p : ℤ) ≤ 2 := by
  rw [divisorCount_def]
  have hsub : {a ∈ A | (a : ℤ) ∣ (p : ℤ)} ⊆ ↑p.divisors := by
    intro a ha
    rw [Finset.mem_coe, Nat.mem_divisors]
    exact ⟨Int.natCast_dvd_natCast.mp ha.2, hp.ne_zero⟩
  have hcard : p.divisors.card ≤ 2 := by
    rw [hp.divisors]
    exact Finset.card_le_two
  calc
    {a ∈ A | (a : ℤ) ∣ (p : ℤ)}.encard ≤ (p.divisors : Set ℕ).encard :=
      Set.encard_le_encard hsub
    _ = (p.divisors.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ 2 := by exact_mod_cast hcard

/-- If `ℓ ≠ 0`, `p` is prime, and `ℓ < p`, then `divisorCount A ((ℓ * p : ℕ) : ℤ) ≤ 2 * ℓ`. -/
theorem divisorCount_mul_prime_le (A : Set ℕ) {ℓ p : ℕ} (hℓ : ℓ ≠ 0) (hp : p.Prime)
    (hℓp : ℓ < p) : divisorCount A ((ℓ * p : ℕ) : ℤ) ≤ 2 * (ℓ : ℕ∞) := by
  rw [divisorCount_def]
  have hnot : ¬ p ∣ ℓ := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hℓ) hℓp
  have hcop : ℓ.Coprime p := (hp.coprime_iff_not_dvd.mpr hnot).symm
  have hsub : {a ∈ A | (a : ℤ) ∣ ((ℓ * p : ℕ) : ℤ)} ⊆ ↑(ℓ * p).divisors := by
    intro a ha
    rw [Finset.mem_coe, Nat.mem_divisors]
    exact ⟨Int.natCast_dvd_natCast.mp ha.2, mul_ne_zero hℓ hp.ne_zero⟩
  have hcard : (ℓ * p).divisors.card ≤ 2 * ℓ := by
    rw [hcop.divisors_mul, Finset.card_map, Finset.card_attach, Finset.card_product,
      hp.divisors, Finset.card_pair hp.ne_one.symm]
    have hle := Nat.card_divisors_le_self ℓ
    omega
  calc
    {a ∈ A | (a : ℤ) ∣ ((ℓ * p : ℕ) : ℤ)}.encard ≤ ((ℓ * p).divisors : Set ℕ).encard :=
      Set.encard_le_encard hsub
    _ = ((ℓ * p).divisors.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ ((2 * ℓ : ℕ) : ℕ∞) := Nat.cast_le.mpr hcard
    _ = 2 * (ℓ : ℕ∞) := by push_cast; rfl

/-- Removing a factor `b` not divisible by a prime `p` does not change the number of positive
prime-power divisors `p ^ r` (`r ≥ 1`) of a nonzero integer `m`. -/
theorem divisorCount_primePow_mul_eq {p : ℕ} {b m : ℤ} (hp : p.Prime)
    (hb : ¬ ((p : ℤ) ∣ b)) (hm : m ≠ 0) :
    divisorCount {k | ∃ r ≥ 1, k = p ^ r} (b * m) =
      divisorCount {k | ∃ r ≥ 1, k = p ^ r} m := by
  have hb0 : b ≠ 0 := fun h ↦ hb (h ▸ dvd_zero (p : ℤ))
  have hbm : b * m ≠ 0 := mul_ne_zero hb0 hm
  have hcop : p.Coprime b.natAbs :=
    hp.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr hb)
  have h1 : {a ∈ {k | ∃ r ≥ 1, k = p ^ r} | (a : ℤ) ∣ b * m} =
      {k | ∃ r ≥ 1, k = p ^ r} ∩ ↑(b * m).natAbs.divisors := by
    ext a
    simp [Int.natCast_dvd, Nat.mem_divisors, hbm]
  have h2 : {a ∈ {k | ∃ r ≥ 1, k = p ^ r} | (a : ℤ) ∣ m} =
      {k | ∃ r ≥ 1, k = p ^ r} ∩ ↑m.natAbs.divisors := by
    ext a
    simp [Int.natCast_dvd, Nat.mem_divisors, hm]
  rw [divisorCount_def, divisorCount_def, h1, h2]
  congr 1
  ext a
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_coe, Nat.mem_divisors]
  refine and_congr_right fun ⟨r, _, hr⟩ ↦ ?_
  subst hr
  rw [and_iff_left (Int.natAbs_ne_zero.mpr hbm), and_iff_left (Int.natAbs_ne_zero.mpr hm),
    Int.natAbs_mul]
  exact (hcop.pow_left r).dvd_mul_left

end DivisorCount

/-! ### Extended absolute difference on `ℕ∞` -/

section EnatAbsDiff

/-- Symmetric truncated difference `|x - y|` on `ℕ∞`, defined by `max (x - y) (y - x)`. -/
noncomputable def enatAbsDiff (x y : ℕ∞) : ℕ∞ :=
  max (x - y) (y - x)

/-- Unfolding equation for `enatAbsDiff`. -/
theorem enatAbsDiff_def (x y : ℕ∞) : enatAbsDiff x y = max (x - y) (y - x) := rfl

/-- Symmetry of `enatAbsDiff`. -/
theorem enatAbsDiff_comm (x y : ℕ∞) : enatAbsDiff x y = enatAbsDiff y x := by
  rw [enatAbsDiff_def, enatAbsDiff_def, max_comm]

@[simp, grind =]
theorem enatAbsDiff_self (x : ℕ∞) : enatAbsDiff x x = 0 := by
  simp [enatAbsDiff_def]

@[simp, grind =]
theorem enatAbsDiff_top_natCast (n : ℕ) : enatAbsDiff ⊤ (n : ℕ∞) = ⊤ := by
  simp [enatAbsDiff_def]

@[simp, grind =]
theorem enatAbsDiff_natCast_top (n : ℕ) : enatAbsDiff (n : ℕ∞) ⊤ = ⊤ := by
  simp [enatAbsDiff_def]

/-- Subtracting any finite `x ≠ ⊤` from `⊤` gives `enatAbsDiff ⊤ x = ⊤`. -/
theorem enatAbsDiff_top_of_ne_top {x : ℕ∞} (hx : x ≠ ⊤) : enatAbsDiff ⊤ x = ⊤ := by
  lift x to ℕ using hx
  exact enatAbsDiff_top_natCast x

/-- Subtracting any finite `x ≠ ⊤` from `⊤` gives `enatAbsDiff x ⊤ = ⊤`. -/
theorem enatAbsDiff_of_ne_top_top {x : ℕ∞} (hx : x ≠ ⊤) : enatAbsDiff x ⊤ = ⊤ := by
  rw [enatAbsDiff_comm]
  exact enatAbsDiff_top_of_ne_top hx

/-- On finite natural numbers, `enatAbsDiff` agrees with `|(a : ℤ) - (b : ℤ)|.natAbs`. -/
theorem enatAbsDiff_natCast (a b : ℕ) :
    enatAbsDiff (a : ℕ∞) (b : ℕ∞) = ((|(a : ℤ) - (b : ℤ)|.natAbs : ℕ) : ℕ∞) := by
  rw [enatAbsDiff_def, ← ENat.natCast_sub, ← ENat.natCast_sub]
  rcases le_total a b with hab | hab
  · have hsub : (b : ℤ) - (a : ℤ) = ((b - a : ℕ) : ℤ) := by omega
    rw [Nat.sub_eq_zero_of_le hab, ENat.natCast_zero, max_eq_right zero_le,
      abs_of_nonpos (by omega), neg_sub, hsub, Int.natAbs_natCast]
  · have hsub : (a : ℤ) - (b : ℤ) = ((a - b : ℕ) : ℤ) := by omega
    rw [Nat.sub_eq_zero_of_le hab, ENat.natCast_zero, max_eq_left zero_le,
      abs_of_nonneg (by omega), hsub, Int.natAbs_natCast]

/-- `enatAbsDiff x y` is bounded above by `x + y`. -/
theorem enatAbsDiff_le_add (x y : ℕ∞) : enatAbsDiff x y ≤ x + y := by
  rw [enatAbsDiff_def]
  exact max_le (tsub_le_self.trans le_self_add) (tsub_le_self.trans le_add_self)

/-- `enatAbsDiff x y` is bounded above by `max x y`. -/
theorem enatAbsDiff_le_max (x y : ℕ∞) : enatAbsDiff x y ≤ max x y := by
  rw [enatAbsDiff_def]
  exact max_le (tsub_le_self.trans (le_max_left x y)) (tsub_le_self.trans (le_max_right x y))

@[simp, grind =]
theorem enatAbsDiff_eq_zero_iff {x y : ℕ∞} : enatAbsDiff x y = 0 ↔ x = y := by
  rw [enatAbsDiff_def, ← le_zero_iff, max_le_iff, le_zero_iff, le_zero_iff,
    tsub_eq_zero_iff_le, tsub_eq_zero_iff_le]
  exact ⟨fun ⟨hxy, hyx⟩ ↦ le_antisymm hxy hyx, fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩

/-- Lower bound `k - m ≤ enatAbsDiff x y` whenever `k ≤ x` and `y ≤ m`. -/
theorem natCast_sub_le_enatAbsDiff {x y : ℕ∞} {k m : ℕ}
    (hx : (k : ℕ∞) ≤ x) (hy : y ≤ (m : ℕ∞)) :
    ((k - m : ℕ) : ℕ∞) ≤ enatAbsDiff x y := by
  rw [enatAbsDiff_def]
  refine le_trans ?_ (le_max_left _ _)
  cases x with
  | top =>
    have hytop : y ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top m) hy
    lift y to ℕ using hytop
    rw [ENat.top_sub_natCast]
    exact le_top
  | coe x₀ =>
    have hytop : y ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top m) hy
    lift y to ℕ using hytop
    norm_cast at hx hy ⊢
    omega

/-- Upper bound `enatAbsDiff x y ≤ M` whenever both `x` and `y` are at most `M`. -/
theorem enatAbsDiff_le_of_le {x y : ℕ∞} {M : ℕ}
    (hx : x ≤ (M : ℕ∞)) (hy : y ≤ (M : ℕ∞)) :
    enatAbsDiff x y ≤ M :=
  (enatAbsDiff_le_max x y).trans (max_le hx hy)

end EnatAbsDiff

/-! ### Sárközy triple difference -/

section SarkozyTripleMinDiff

/-- Minimum pairwise difference `min_{1 ≤ i ≠ j ≤ 3} |d(A, n + i) - d(A, n + j)|` in `ℕ∞`. -/
noncomputable def sarkozyTripleMinDiff (A : Set ℕ) (n : ℕ) : ℕ∞ :=
  min (enatAbsDiff (divisorCount A (n + 1 : ℤ)) (divisorCount A (n + 2 : ℤ)))
    (min (enatAbsDiff (divisorCount A (n + 1 : ℤ)) (divisorCount A (n + 3 : ℤ)))
      (enatAbsDiff (divisorCount A (n + 2 : ℤ)) (divisorCount A (n + 3 : ℤ))))

/-- Unfolding equation for `sarkozyTripleMinDiff`. -/
theorem sarkozyTripleMinDiff_def (A : Set ℕ) (n : ℕ) :
    sarkozyTripleMinDiff A n =
      min (enatAbsDiff (divisorCount A (n + 1 : ℤ)) (divisorCount A (n + 2 : ℤ)))
        (min (enatAbsDiff (divisorCount A (n + 1 : ℤ)) (divisorCount A (n + 3 : ℤ)))
          (enatAbsDiff (divisorCount A (n + 2 : ℤ)) (divisorCount A (n + 3 : ℤ)))) := rfl

/-- Characterization of `sarkozyTripleMinDiff A n` as the `sInf` over distinct `i, j ∈ {1, 2, 3}`
of `|d(A, n + i) - d(A, n + j)|`. -/
theorem sarkozyTripleMinDiff_eq_sInf (A : Set ℕ) (n : ℕ) :
    sarkozyTripleMinDiff A n =
      sInf {d | ∃ i ∈ ({1, 2, 3} : Finset ℕ), ∃ j ∈ ({1, 2, 3} : Finset ℕ),
        i ≠ j ∧ d = enatAbsDiff (divisorCount A (n + i : ℤ)) (divisorCount A (n + j : ℤ))} := by
  let d₁₂ := enatAbsDiff (divisorCount A (n + 1 : ℤ)) (divisorCount A (n + 2 : ℤ))
  let d₁₃ := enatAbsDiff (divisorCount A (n + 1 : ℤ)) (divisorCount A (n + 3 : ℤ))
  let d₂₃ := enatAbsDiff (divisorCount A (n + 2 : ℤ)) (divisorCount A (n + 3 : ℤ))
  have hset :
      {d | ∃ i ∈ ({1, 2, 3} : Finset ℕ), ∃ j ∈ ({1, 2, 3} : Finset ℕ),
        i ≠ j ∧ d = enatAbsDiff (divisorCount A (n + i : ℤ)) (divisorCount A (n + j : ℤ))} =
        {d₁₂, d₁₃, d₂₃} := by
    ext d
    simp only [Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi, j, hj, hne, rfl⟩
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
      · exact (hne rfl).elim
      · exact Or.inl (by push_cast; rfl)
      · exact Or.inr (Or.inl (by push_cast; rfl))
      · exact Or.inl (by push_cast; exact enatAbsDiff_comm _ _)
      · exact (hne rfl).elim
      · exact Or.inr (Or.inr (by push_cast; rfl))
      · exact Or.inr (Or.inl (by push_cast; exact enatAbsDiff_comm _ _))
      · exact Or.inr (Or.inr (by push_cast; exact enatAbsDiff_comm _ _))
      · exact (hne rfl).elim
    · rintro (rfl | rfl | rfl)
      · exact ⟨1, Or.inl rfl, 2, Or.inr (Or.inl rfl), by omega, by push_cast; rfl⟩
      · exact ⟨1, Or.inl rfl, 3, Or.inr (Or.inr rfl), by omega, by push_cast; rfl⟩
      · exact ⟨2, Or.inr (Or.inl rfl), 3, Or.inr (Or.inr rfl), by omega, by push_cast; rfl⟩
  rw [sarkozyTripleMinDiff_def, hset, sInf_insert, sInf_insert, sInf_singleton]

/-- If two distinct shifts `n + i` and `n + j` (`i, j ∈ {1, 2, 3}`) both have zero divisor count
in `A`, then `sarkozyTripleMinDiff A n = 0`. -/
theorem sarkozyTripleMinDiff_eq_zero_of_pair_zero {A : Set ℕ} {n : ℕ} {i j : ℕ}
    (hi : i ∈ ({1, 2, 3} : Finset ℕ)) (hj : j ∈ ({1, 2, 3} : Finset ℕ)) (hne : i ≠ j)
    (hzi : divisorCount A (n + i : ℤ) = 0) (hzj : divisorCount A (n + j : ℤ) = 0) :
    sarkozyTripleMinDiff A n = 0 := by
  rw [sarkozyTripleMinDiff_eq_sInf, ENat.sInf_eq_zero]
  refine ⟨i, hi, j, hj, hne, ?_⟩
  rw [hzi, hzj, enatAbsDiff_self]

end SarkozyTripleMinDiff

/-! ### `Filter.limsup` characterizations in `ℕ∞` -/

section LimsupENat

/-- A sequence `u : ℕ → ℕ∞` has `limsup = ⊤` along `atTop` iff it is unbounded above by every
natural number `M` infinitely often. -/
theorem limsup_enat_eq_top_iff (u : ℕ → ℕ∞) :
    Filter.limsup u Filter.atTop = ⊤ ↔ ∀ M N : ℕ, ∃ n ≥ N, (M : ℕ∞) ≤ u n := by
  constructor
  · intro hu M N
    have hlt : (M : ℕ∞) < Filter.limsup u Filter.atTop := hu ▸ ENat.natCast_lt_top M
    have hfreq := Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hlt
    obtain ⟨n, hnN, hnu⟩ := Filter.frequently_atTop.mp hfreq N
    exact ⟨n, hnN, hnu.le⟩
  · intro h
    refine ENat.eq_top_iff_forall_ge.mpr fun M ↦ ?_
    exact Filter.le_limsup_of_frequently_le' (Filter.frequently_atTop.mpr (h M))

/-- If `u n = ⊤` eventually along `atTop`, then `Filter.limsup u Filter.atTop = ⊤`. -/
theorem limsup_enat_eq_top_of_eventually_top {u : ℕ → ℕ∞}
    (h : ∀ᶠ n in Filter.atTop, u n = ⊤) :
    Filter.limsup u Filter.atTop = ⊤ :=
  (Filter.limsup_congr h).trans (Filter.limsup_const (⊤ : ℕ∞))

/-- If `u n = ⊤` frequently along `atTop`, then `Filter.limsup u Filter.atTop = ⊤`. -/
theorem limsup_enat_eq_top_of_frequently_top {u : ℕ → ℕ∞}
    (h : ∃ᶠ n in Filter.atTop, u n = ⊤) :
    Filter.limsup u Filter.atTop = ⊤ :=
  top_unique (Filter.le_limsup_of_frequently_le' (h.mono fun _ hn ↦ hn.ge))

/-- If `u n ≤ a` eventually along `atTop`, then `Filter.limsup u Filter.atTop ≤ a`. -/
theorem limsup_enat_le_of_eventually {u : ℕ → ℕ∞} {a : ℕ∞}
    (h : ∀ᶠ n in Filter.atTop, u n ≤ a) :
    Filter.limsup u Filter.atTop ≤ a :=
  Filter.limsup_le_of_le (by isBoundedDefault) h

/-- If `u` is eventually bounded above by a natural number `M`, then its `limsup` is not `⊤`. -/
theorem limsup_enat_ne_top_of_eventually_le_nat {u : ℕ → ℕ∞}
    (h : ∃ N M : ℕ, ∀ n ≥ N, u n ≤ (M : ℕ∞)) :
    Filter.limsup u Filter.atTop ≠ ⊤ := by
  obtain ⟨N, M, hNM⟩ := h
  have hle : Filter.limsup u Filter.atTop ≤ (M : ℕ∞) :=
    limsup_enat_le_of_eventually (Filter.eventually_atTop.mpr ⟨N, hNM⟩)
  exact (hle.trans_lt (ENat.natCast_lt_top M)).ne

/-- If `u n = 0` eventually along `atTop`, then `Filter.limsup u Filter.atTop = 0`. -/
theorem limsup_enat_eq_zero_of_eventually_zero {u : ℕ → ℕ∞}
    (h : ∀ᶠ n in Filter.atTop, u n = 0) :
    Filter.limsup u Filter.atTop = 0 :=
  (Filter.limsup_congr h).trans (Filter.limsup_const (0 : ℕ∞))

end LimsupENat

/-! ### Unbounded-difference predicates and classification Cases I–IV -/

section ProblemPredicates

/-- Predicate stating that `limsup_{n → ∞} |d(A, b * n + c) - d(A, e * n + f)| = ⊤` for
every infinite set `A ⊆ ℕ`. -/
def HasUnboundedLinearDiff (b c e f : ℤ) : Prop :=
  ∀ A : Set ℕ, A.Infinite →
    Filter.limsup
      (fun n : ℕ ↦ enatAbsDiff (divisorCount A (b * (n : ℤ) + c))
        (divisorCount A (e * (n : ℤ) + f))) Filter.atTop = ⊤

/-- Positive-integer variant of `HasUnboundedLinearDiff`, quantifying over infinite `A ⊆ ℕ`
with `0 < a` for all `a ∈ A`. -/
def HasUnboundedLinearDiffPos (b c e f : ℤ) : Prop :=
  ∀ A : Set ℕ, (∀ a ∈ A, 0 < a) → A.Infinite →
    Filter.limsup
      (fun n : ℕ ↦ enatAbsDiff (divisorCount A (b * (n : ℤ) + c))
        (divisorCount A (e * (n : ℤ) + f))) Filter.atTop = ⊤

/-- Characterization of `HasUnboundedLinearDiff`. -/
theorem hasUnboundedLinearDiff_def (b c e f : ℤ) :
    HasUnboundedLinearDiff b c e f ↔
      ∀ A : Set ℕ, A.Infinite →
        Filter.limsup
          (fun n : ℕ ↦ enatAbsDiff (divisorCount A (b * (n : ℤ) + c))
            (divisorCount A (e * (n : ℤ) + f))) Filter.atTop = ⊤ := Iff.rfl

/-- Characterization of `HasUnboundedLinearDiffPos`. -/
theorem hasUnboundedLinearDiffPos_def (b c e f : ℤ) :
    HasUnboundedLinearDiffPos b c e f ↔
      ∀ A : Set ℕ, (∀ a ∈ A, 0 < a) → A.Infinite →
        Filter.limsup
          (fun n : ℕ ↦ enatAbsDiff (divisorCount A (b * (n : ℤ) + c))
            (divisorCount A (e * (n : ℤ) + f))) Filter.atTop = ⊤ := Iff.rfl

/-- Quantifying over all infinite `A ⊆ ℕ` is equivalent to quantifying over infinite subsets of
positive integers `A ⊆ {a : ℕ | 0 < a}`. -/
theorem hasUnboundedLinearDiff_iff_pos (b c e f : ℤ) :
    HasUnboundedLinearDiff b c e f ↔ HasUnboundedLinearDiffPos b c e f := by
  constructor
  · intro h A _ hA
    exact h A hA
  · intro h A hA
    have hpos : ∀ a ∈ A \ {0}, 0 < a := fun a ha ↦ Nat.pos_of_ne_zero ha.2
    have hinf : (A \ {0}).Infinite := hA.sdiff (Set.finite_singleton 0)
    have hlim := h (A \ {0}) hpos hinf
    simpa only [← divisorCount_eq_sdiff_zero hA] using hlim

/-- `HasUnboundedLinearDiff` is symmetric under swapping `(b, c)` and `(e, f)`. -/
theorem hasUnboundedLinearDiff_swap (b c e f : ℤ) :
    HasUnboundedLinearDiff b c e f ↔ HasUnboundedLinearDiff e f b c := by
  simp only [hasUnboundedLinearDiff_def, enatAbsDiff_comm]

/-- Elementary unboundedness reformulation of `HasUnboundedLinearDiff`. -/
theorem hasUnboundedLinearDiff_iff_forall_unbounded (b c e f : ℤ) :
    HasUnboundedLinearDiff b c e f ↔
      ∀ A : Set ℕ, A.Infinite → ∀ M N : ℕ, ∃ n ≥ N,
        (M : ℕ∞) ≤ enatAbsDiff (divisorCount A (b * (n : ℤ) + c))
          (divisorCount A (e * (n : ℤ) + f)) := by
  simp only [hasUnboundedLinearDiff_def, limsup_enat_eq_top_iff]

/-- Polynomial generalization: `limsup_{n → ∞} |d(A, F(n)) - d(A, G(n))| = ⊤` for every
infinite set `A ⊆ ℕ`. -/
def HasUnboundedPolyDiff (F G : Polynomial ℤ) : Prop :=
  ∀ A : Set ℕ, A.Infinite →
    Filter.limsup
      (fun n : ℕ ↦ enatAbsDiff (divisorCount A (F.eval (n : ℤ)))
        (divisorCount A (G.eval (n : ℤ)))) Filter.atTop = ⊤

/-- Characterization of `HasUnboundedPolyDiff`. -/
theorem hasUnboundedPolyDiff_def (F G : Polynomial ℤ) :
    HasUnboundedPolyDiff F G ↔
      ∀ A : Set ℕ, A.Infinite →
        Filter.limsup
          (fun n : ℕ ↦ enatAbsDiff (divisorCount A (F.eval (n : ℤ)))
            (divisorCount A (G.eval (n : ℤ)))) Filter.atTop = ⊤ := Iff.rfl

/-- For integer polynomials `F, G` of `natDegree ≤ 1`, `HasUnboundedPolyDiff F G` reduces to
`HasUnboundedLinearDiff` on their linear and constant coefficients. -/
theorem hasUnboundedPolyDiff_eq_linear {F G : Polynomial ℤ}
    (hF : F.natDegree ≤ 1) (hG : G.natDegree ≤ 1) :
    HasUnboundedPolyDiff F G ↔
      HasUnboundedLinearDiff (F.coeff 1) (F.coeff 0) (G.coeff 1) (G.coeff 0) := by
  have hFeval : ∀ x : ℤ, F.eval x = F.coeff 1 * x + F.coeff 0 := fun x ↦ by
    conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hF]
    simp
  have hGeval : ∀ x : ℤ, G.eval x = G.coeff 1 * x + G.coeff 0 := fun x ↦ by
    conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hG]
    simp
  simp only [hasUnboundedPolyDiff_def, hasUnboundedLinearDiff_def, hFeval, hGeval]

/-- Literal Case I from the source statement. -/
def IsSourceCaseI (b c e f : ℤ) : Prop :=
  (b = 0 ∧ c = 0 ∧ e = 0 ∧ f ≠ 0) ∨ (b = 0 ∧ c = 0 ∧ f = 0 ∧ e ≠ 0)

/-- Definitional unfolding of `IsSourceCaseI`. -/
theorem isSourceCaseI_def (b c e f : ℤ) :
    IsSourceCaseI b c e f =
      ((b = 0 ∧ c = 0 ∧ e = 0 ∧ f ≠ 0) ∨ (b = 0 ∧ c = 0 ∧ f = 0 ∧ e ≠ 0)) := rfl

@[simp, grind =]
theorem isSourceCaseI_iff {b c e f : ℤ} :
    IsSourceCaseI b c e f ↔
      (b = 0 ∧ c = 0 ∧ e = 0 ∧ f ≠ 0) ∨ (b = 0 ∧ c = 0 ∧ f = 0 ∧ e ≠ 0) := Iff.rfl

/-- Symmetric Case I (`b = e = 0` with exactly one of `c, f` equal to zero). -/
def IsCaseI (b c e f : ℤ) : Prop :=
  (b = 0 ∧ c = 0 ∧ e = 0 ∧ f ≠ 0) ∨ (b = 0 ∧ e = 0 ∧ f = 0 ∧ c ≠ 0)

/-- Definitional unfolding of `IsCaseI`. -/
theorem isCaseI_def (b c e f : ℤ) :
    IsCaseI b c e f =
      ((b = 0 ∧ c = 0 ∧ e = 0 ∧ f ≠ 0) ∨ (b = 0 ∧ e = 0 ∧ f = 0 ∧ c ≠ 0)) := rfl

@[simp, grind =]
theorem isCaseI_iff {b c e f : ℤ} :
    IsCaseI b c e f ↔
      (b = 0 ∧ c = 0 ∧ e = 0 ∧ f ≠ 0) ∨ (b = 0 ∧ e = 0 ∧ f = 0 ∧ c ≠ 0) := Iff.rfl

/-- Classification Case II: one polynomial is identically `0` and the other is nonconstant. -/
def IsCaseII (b c e f : ℤ) : Prop :=
  (b = 0 ∧ e ≠ 0 ∧ c = 0) ∨ (b ≠ 0 ∧ e = 0 ∧ f = 0)

/-- Definitional unfolding of `IsCaseII`. -/
theorem isCaseII_def (b c e f : ℤ) :
    IsCaseII b c e f = ((b = 0 ∧ e ≠ 0 ∧ c = 0) ∨ (b ≠ 0 ∧ e = 0 ∧ f = 0)) := rfl

@[simp, grind =]
theorem isCaseII_iff {b c e f : ℤ} :
    IsCaseII b c e f ↔ (b = 0 ∧ e ≠ 0 ∧ c = 0) ∨ (b ≠ 0 ∧ e = 0 ∧ f = 0) := Iff.rfl

/-- Classification Case III: one polynomial is a nonzero constant and the other is `a * n + a * h`
for some nonzero `a` and integer `h`. -/
def IsCaseIII (b c e f : ℤ) : Prop :=
  (b = 0 ∧ e ≠ 0 ∧ c ≠ 0 ∧ e ∣ f) ∨ (b ≠ 0 ∧ e = 0 ∧ f ≠ 0 ∧ b ∣ c)

/-- Definitional unfolding of `IsCaseIII`. -/
theorem isCaseIII_def (b c e f : ℤ) :
    IsCaseIII b c e f =
      ((b = 0 ∧ e ≠ 0 ∧ c ≠ 0 ∧ e ∣ f) ∨ (b ≠ 0 ∧ e = 0 ∧ f ≠ 0 ∧ b ∣ c)) := rfl

@[simp, grind =]
theorem isCaseIII_iff {b c e f : ℤ} :
    IsCaseIII b c e f ↔
      (b = 0 ∧ e ≠ 0 ∧ c ≠ 0 ∧ e ∣ f) ∨ (b ≠ 0 ∧ e = 0 ∧ f ≠ 0 ∧ b ∣ c) := Iff.rfl

/-- Classification Case IV: both linear coefficients are nonzero, `b * f ≠ e * c`, and at least
one linear coefficient divides its constant term. -/
def IsCaseIV (b c e f : ℤ) : Prop :=
  (b * e ≠ 0 ∧ b * f ≠ e * c ∧ b ∣ c) ∨ (b * e ≠ 0 ∧ b * f ≠ e * c ∧ e ∣ f)

/-- Definitional unfolding of `IsCaseIV`. -/
theorem isCaseIV_def (b c e f : ℤ) :
    IsCaseIV b c e f =
      ((b * e ≠ 0 ∧ b * f ≠ e * c ∧ b ∣ c) ∨ (b * e ≠ 0 ∧ b * f ≠ e * c ∧ e ∣ f)) := rfl

@[simp, grind =]
theorem isCaseIV_iff {b c e f : ℤ} :
    IsCaseIV b c e f ↔
      (b * e ≠ 0 ∧ b * f ≠ e * c ∧ b ∣ c) ∨ (b * e ≠ 0 ∧ b * f ≠ e * c ∧ e ∣ f) := Iff.rfl

/-- Literal classification predicate combining `IsSourceCaseI` with Cases II–IV. -/
def IsSourceClassification (b c e f : ℤ) : Prop :=
  IsSourceCaseI b c e f ∨ IsCaseII b c e f ∨ IsCaseIII b c e f ∨ IsCaseIV b c e f

/-- Definitional unfolding of `IsSourceClassification`. -/
theorem isSourceClassification_def (b c e f : ℤ) :
    IsSourceClassification b c e f =
      (IsSourceCaseI b c e f ∨ IsCaseII b c e f ∨ IsCaseIII b c e f ∨ IsCaseIV b c e f) := rfl

@[simp, grind =]
theorem isSourceClassification_iff {b c e f : ℤ} :
    IsSourceClassification b c e f ↔
      IsSourceCaseI b c e f ∨ IsCaseII b c e f ∨ IsCaseIII b c e f ∨ IsCaseIV b c e f := Iff.rfl

/-- Symmetric classification predicate combining repaired `IsCaseI` with Cases II–IV. -/
def IsClassification (b c e f : ℤ) : Prop :=
  IsCaseI b c e f ∨ IsCaseII b c e f ∨ IsCaseIII b c e f ∨ IsCaseIV b c e f

/-- Definitional unfolding of `IsClassification`. -/
theorem isClassification_def (b c e f : ℤ) :
    IsClassification b c e f =
      (IsCaseI b c e f ∨ IsCaseII b c e f ∨ IsCaseIII b c e f ∨ IsCaseIV b c e f) := rfl

@[simp, grind =]
theorem isClassification_iff {b c e f : ℤ} :
    IsClassification b c e f ↔
      IsCaseI b c e f ∨ IsCaseII b c e f ∨ IsCaseIII b c e f ∨ IsCaseIV b c e f := Iff.rfl

private lemma isClassification_swap_mp {b c e f : ℤ} (h : IsClassification b c e f) :
    IsClassification e f b c := by
  simp only [isClassification_iff, isCaseI_iff, isCaseII_iff, isCaseIII_iff, isCaseIV_iff] at h ⊢
  rcases h with h | h | h | h
  · rcases h with ⟨rfl, rfl, rfl, hf⟩ | ⟨rfl, rfl, rfl, hc⟩
    · exact Or.inl (Or.inr ⟨rfl, rfl, rfl, hf⟩)
    · exact Or.inl (Or.inl ⟨rfl, rfl, rfl, hc⟩)
  · rcases h with ⟨rfl, he, rfl⟩ | ⟨hb, rfl, rfl⟩
    · exact Or.inr (Or.inl (Or.inr ⟨he, rfl, rfl⟩))
    · exact Or.inr (Or.inl (Or.inl ⟨rfl, hb, rfl⟩))
  · rcases h with ⟨rfl, he, hc, hef⟩ | ⟨hb, rfl, hf, hbc⟩
    · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨he, rfl, hc, hef⟩)))
    · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, hb, hf, hbc⟩)))
  · rcases h with ⟨hbe, hbf, hbc⟩ | ⟨hbe, hbf, hef⟩
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ?_, hbc⟩)))
      · simpa only [mul_comm] using hbe
      · simpa only [mul_comm, ne_eq, eq_comm] using hbf
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, hef⟩)))
      · simpa only [mul_comm] using hbe
      · simpa only [mul_comm, ne_eq, eq_comm] using hbf

/-- `IsClassification` is symmetric under swapping `(b, c)` and `(e, f)`. -/
theorem isClassification_swap (b c e f : ℤ) :
    IsClassification b c e f ↔ IsClassification e f b c :=
  ⟨isClassification_swap_mp, isClassification_swap_mp⟩

/-- The literal source classification implies the symmetric classification `IsClassification`. -/
theorem isSourceClassification_imp_isClassification {b c e f : ℤ}
    (h : IsSourceClassification b c e f) : IsClassification b c e f := by
  simp only [isSourceClassification_iff, isSourceCaseI_iff] at h
  simp only [isClassification_iff, isCaseI_iff, isCaseII_iff]
  rcases h with (⟨rfl, rfl, rfl, hf⟩ | ⟨rfl, rfl, rfl, he⟩) | hII | hIII | hIV
  · exact Or.inl (Or.inl ⟨rfl, rfl, rfl, hf⟩)
  · exact Or.inr (Or.inl (Or.inl ⟨rfl, he, rfl⟩))
  · exact Or.inr (Or.inl hII)
  · exact Or.inr (Or.inr (Or.inl hIII))
  · exact Or.inr (Or.inr (Or.inr hIV))

end ProblemPredicates

end Papers.arxiv_2504_09545
