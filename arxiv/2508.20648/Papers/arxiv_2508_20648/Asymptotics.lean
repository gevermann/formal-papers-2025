module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarosław Grytczuk, Andrzej P. Kisielewicz,
   Krzysztof Przesławski, "Neighborly boxes and strings with jokers; constructions and
   asymptotics", arXiv:2508.20648v1, https://arxiv.org/abs/2508.20648v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20648.Construction
public import Papers.arxiv_2508_20648.UpperBound
public import PaperLib.Combinatorics.Enumerative.CentralBinomial
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Estimates, Known Exact Cases, and Non-Vacuity Evaluations

Formalization of Section 3 (`\label{asymptotics}`, Theorem 2) and the remaining Section 1 exact
evaluations and Pascal-conjecture consequences for $k$-neighborly box numbers, proved under
standard Lean axioms:

- **General-parity lower bound (`lowSlice`, `highSlice`, `extremalLowerCode`)**: extending
  the $C_\alpha \cup C_\omega$ argument in Section 3 to all positive integers $s, d$ with $2s \le d$
  (for both even and odd $d, s$), yielding $(1 + 2^s) \sum_{i=0}^{\lfloor d/2 \rfloor - s}
  \binom{d-s}{i} \le n(d - s, d)$.
- **Universal central binomial bound (`choose_half_lt_two_pow_div_sqrt`)**: $\binom{N}{\lfloor N/2
  \rfloor} < 2^N / \sqrt{\pi N / 2}$ for every $N \ge 1$, proved for both parities from
  `Nat.two_mul_choose_lt_four_pow_div_sqrt_pi_mul`.
- **Theorem 2 (`neighborlyBoxNumber_sub_ge_explicit`, `neighborlyBoxNumber_sub_asymptotics`,
  `tendsto_neighborlyBoxNumber_sub_div_two_pow`)**: explicit lower bound
  $(\frac{1}{2} + \frac{1}{2^{s+1}})(1 - \frac{s}{\sqrt{\pi(d-s)/2}}) 2^d \le n(d - s, d)$,
  two-sided $o(2^d)$ sandwich, and $\lim_{d \to \infty} n(d - s, d)/2^d = (2^s + 1)/2^{s+1}$.
- **Section 1 exact values, Pascal consequences, and non-vacuity evaluations**:
  $n(d, d) = 2^d$, $n(1, d) = d + 1$, conditional $\limsup_{d \to \infty} n(k, d)/d^k \le 1/k!$
  from `NeighborlyPascalConjecture`, and exact evaluations $n(2, 4) = 9$, $n(4, 6) = 37$, and
  $n(3, 4) = 12$ showing tightness of Theorem 1 and the Cheng–Wang–Xu–Yip upper bound.

## Main declarations

- `lowSlice`, `highSlice`, `extremalLowerCode`, `card_extremalLowerCode`,
  `isKNeighborlyCode_extremalLowerCode`, `add_two_pow_mul_sum_choose_le_neighborlyBoxNumber`.
- `choose_half_lt_two_pow_div_sqrt`, `choose_half_le_two_pow_div_sqrt`.
- `asympErr`, `asympErr_isLittleO`, `neighborlyBoxNumber_sub_ge_explicit`,
  `neighborlyBoxNumber_sub_bounds_explicit`, `neighborlyBoxNumber_sub_asymptotics`,
  `tendsto_neighborlyBoxNumber_sub_div_two_pow`.
- `neighborlyBoxNumber_self_eq`, `neighborlyBoxNumber_one_eq`,
  `pascal_implies_le_sum_choose`, `pascal_implies_poly_bound`,
  `pascal_implies_limsup_inv_factorial`, `neighborlyBoxNumber_two_four`,
  `neighborlyBoxNumber_four_six`, `neighborlyBoxNumber_three_four`,
  `neighborlyBoxNumber_three_five_bounds`.

## Source correspondence

- Section 1 (`Boxes_n_d-s,d__28.08.tex`, exact cases and Conjecture 2 implications):
  `neighborlyBoxNumber_self_eq`, `neighborlyBoxNumber_one_eq`,
  `pascal_implies_le_sum_choose`, `pascal_implies_poly_bound`,
  `pascal_implies_limsup_inv_factorial`.
- Section 1 & 3, Theorem 2: `lowSlice`, `highSlice`,
  `extremalLowerCode`, `isKNeighborlyCode_extremalLowerCode`,
  `add_two_pow_mul_sum_choose_le_neighborlyBoxNumber`, `choose_half_lt_two_pow_div_sqrt`,
  `asympErr`, `asympErr_isLittleO`, `neighborlyBoxNumber_sub_ge_explicit`,
  `neighborlyBoxNumber_sub_bounds_explicit`, `neighborlyBoxNumber_sub_asymptotics`,
  `tendsto_neighborlyBoxNumber_sub_div_two_pow`.
- Exact non-vacuity evaluations and bounds: `neighborlyBoxNumber_two_four`,
  `neighborlyBoxNumber_four_six`, `neighborlyBoxNumber_three_four`,
  `neighborlyBoxNumber_three_five_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_20648

open PaperLib.NeighborlyBox Finset

/-! ### General-Parity Extremal Code $C_\alpha \cup C_\omega$ -/

/-- Bottom weight slice $\{x \in I^{d-s} : |x| \le \lfloor d/2 \rfloor - s\}$, coinciding with
$X_0 = B_\alpha$. -/
def lowSlice (d s : ℕ) : Finset (BinaryWord (d - s)) :=
  sliceX d s 0

/-- Definitional equation for `lowSlice`. -/
theorem lowSlice_def (d s : ℕ) : lowSlice d s = sliceX d s 0 := by rfl

/-- Membership characterization for `lowSlice`. -/
@[simp]
theorem mem_lowSlice {d s : ℕ} {x : BinaryWord (d - s)} :
    x ∈ lowSlice d s ↔ binWeight x ≤ d / 2 - s := by
  simp [lowSlice_def]

/-- Parity-adjusted top weight slice $\{y \in I^{d-s} : |y| \ge \lceil d/2 \rceil\}$, coinciding
with $X_s = B_\omega$ when $d$ is even. -/
def highSlice (d s : ℕ) : Finset (BinaryWord (d - s)) :=
  univ.filter fun x ↦ (d + 1) / 2 ≤ binWeight x

/-- Definitional equation for `highSlice`. -/
theorem highSlice_def (d s : ℕ) :
    highSlice d s = univ.filter fun x ↦ (d + 1) / 2 ≤ binWeight x := by rfl

/-- Membership characterization for `highSlice`. -/
@[simp]
theorem mem_highSlice {d s : ℕ} {x : BinaryWord (d - s)} :
    x ∈ highSlice d s ↔ (d + 1) / 2 ≤ binWeight x := by
  simp [highSlice_def]

/-- When $d$ is even, `highSlice d s` coincides with `sliceX d s s` for $s \ge 1$. -/
theorem highSlice_eq_sliceX_of_even {d s : ℕ} (hd : Even d) (hs : 1 ≤ s) :
    highSlice d s = sliceX d s s := by
  obtain ⟨m, rfl⟩ := hd
  ext x
  rw [mem_highSlice, mem_sliceX_self hs]
  have h1 : (m + m + 1) / 2 = m := by omega
  have h2 : (m + m) / 2 = m := by omega
  rw [h1, h2]

/-- Antipodal symmetry $\overline{\mathrm{lowSlice}(d, s)} = \mathrm{highSlice}(d, s)$ for all
$2s \le d$ regardless of parity. -/
theorem setAntipode_lowSlice {d s : ℕ} (hds : 2 * s ≤ d) :
    setAntipode (lowSlice d s) = highSlice d s := by
  ext x
  rw [mem_setAntipode, mem_lowSlice, mem_highSlice, binWeight_binAntipode]
  have hwx : binWeight x ≤ d - s := binWeight_le x
  omega

/-- Antipodal symmetry $\overline{\mathrm{highSlice}(d, s)} = \mathrm{lowSlice}(d, s)$. -/
theorem setAntipode_highSlice {d s : ℕ} (hds : 2 * s ≤ d) :
    setAntipode (highSlice d s) = lowSlice d s := by
  rw [← setAntipode_lowSlice hds, setAntipode_setAntipode]

/-- Cardinality of `lowSlice`: $\sum_{i=0}^{\lfloor d/2 \rfloor - s} \binom{d-s}{i}$. -/
theorem card_lowSlice (d s : ℕ) :
    #(lowSlice d s) = ∑ i ∈ Finset.Icc 0 (d / 2 - s), (d - s).choose i := by
  rw [lowSlice_def, card_sliceX_zero]

/-- Cardinality of `highSlice` as a binomial sum from $\lceil d/2 \rceil$ to $d - s$. -/
theorem card_highSlice_eq_sum (d s : ℕ) :
    #(highSlice d s) = ∑ i ∈ Finset.Icc ((d + 1) / 2) (d - s), (d - s).choose i := by
  have hmap : ∀ x ∈ highSlice d s, binWeight x ∈ Finset.Icc ((d + 1) / 2) (d - s) :=
    fun x hx ↦ mem_Icc.mpr ⟨mem_highSlice.mp hx, binWeight_le x⟩
  rw [card_eq_sum_card_fiberwise hmap]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mem_Icc] at hi
  rw [← card_filter_binWeight_eq (d - s) i]
  congr 1; ext x
  simp only [mem_filter, mem_univ, true_and, mem_highSlice]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.symm ▸ hi.1, h⟩⟩

/-- Cardinality of `highSlice` equals that of `lowSlice` for all $2s \le d$. -/
theorem card_highSlice {d s : ℕ} (hds : 2 * s ≤ d) :
    #(highSlice d s) = ∑ i ∈ Finset.Icc 0 (d / 2 - s), (d - s).choose i := by
  rw [← setAntipode_lowSlice hds, card_setAntipode, card_lowSlice]

/-- Two-component extremal lower-bound code $C_\alpha \cup C_\omega \subseteq S^d$ valid for
all parities of $d$ and $s$. -/
def extremalLowerCode (d s : ℕ) : Finset (TernaryWord d) :=
  ((lowSlice d s ×ˢ starPower (alphaWord s)).image fun p ↦ appendCodeWord p.1 p.2) ∪
    ((highSlice d s ×ˢ starPower (omegaWord s)).image fun p ↦ appendCodeWord p.1 p.2)

/-- Definitional equation for `extremalLowerCode`. -/
theorem extremalLowerCode_def (d s : ℕ) :
    extremalLowerCode d s =
      ((lowSlice d s ×ˢ starPower (alphaWord s)).image fun p ↦ appendCodeWord p.1 p.2) ∪
        ((highSlice d s ×ˢ starPower (omegaWord s)).image fun p ↦ appendCodeWord p.1 p.2) := by
  rfl

/-- Membership characterization for `extremalLowerCode`. -/
@[simp]
theorem mem_extremalLowerCode {d s : ℕ} {u : TernaryWord d} :
    u ∈ extremalLowerCode d s ↔
      (∃ x ∈ lowSlice d s, ∃ w ∈ starPower (alphaWord s), appendCodeWord x w = u) ∨
        (∃ y ∈ highSlice d s, ∃ w ∈ starPower (omegaWord s), appendCodeWord y w = u) := by
  simp only [extremalLowerCode_def, mem_union, mem_image, mem_product, Prod.exists]
  exact or_congr
    ⟨fun ⟨x, w, ⟨hx, hw⟩, h⟩ ↦ ⟨x, hx, w, hw, h⟩, fun ⟨x, hx, w, hw, h⟩ ↦ ⟨x, w, ⟨hx, hw⟩, h⟩⟩
    ⟨fun ⟨y, w, ⟨hy, hw⟩, h⟩ ↦ ⟨y, hy, w, hw, h⟩, fun ⟨y, hy, w, hw, h⟩ ↦ ⟨y, w, ⟨hy, hw⟩, h⟩⟩

/-- Exact cardinality $|C_\alpha \cup C_\omega| = (1 + 2^s) \sum_{i=0}^{\lfloor d/2 \rfloor - s}
\binom{d-s}{i}$ for all $s \ge 1$ and $2s \le d$. -/
theorem card_extremalLowerCode {d s : ℕ} (hs : 1 ≤ s) (hds : 2 * s ≤ d) :
    #(extremalLowerCode d s) =
      (1 + 2 ^ s) * ∑ i ∈ Finset.Icc 0 (d / 2 - s), (d - s).choose i := by
  have hsd : s ≤ d := by omega
  let L := (lowSlice d s ×ˢ starPower (alphaWord s)).image fun p ↦ appendCodeWord p.1 p.2
  let H := (highSlice d s ×ˢ starPower (omegaWord s)).image fun p ↦ appendCodeWord p.1 p.2
  have hdisj : Disjoint L H := by
    rw [disjoint_left]
    intro u huL huH
    simp only [L, H, mem_image, mem_product, Prod.exists] at huL huH
    rcases huL with ⟨x, w₁, ⟨hx, _⟩, rfl⟩
    rcases huH with ⟨y, w₂, ⟨hy, _⟩, hxy⟩
    obtain ⟨hxy1, _⟩ := appendCodeWord_injective hsd hxy
    rw [hxy1] at hy
    rw [mem_lowSlice] at hx
    rw [mem_highSlice] at hy
    omega
  have hinj : Function.Injective (fun p : BinaryWord (d - s) × TernaryWord s ↦
      appendCodeWord p.1 p.2) := by
    intro p₁ p₂ h
    obtain ⟨h1, h2⟩ := appendCodeWord_injective hsd h
    exact Prod.ext h1 h2
  have hL : #L = ∑ i ∈ Finset.Icc 0 (d / 2 - s), (d - s).choose i := by
    rw [card_image_of_injective _ hinj, card_product, card_lowSlice, card_starPower,
      binWeight_alphaWord, pow_zero, mul_one]
  have hH : #H = (∑ i ∈ Finset.Icc 0 (d / 2 - s), (d - s).choose i) * 2 ^ s := by
    rw [card_image_of_injective _ hinj, card_product, card_highSlice hds, card_starPower,
      binWeight_omegaWord]
  change #(L ∪ H) = _
  rw [card_union_of_disjoint hdisj, hL, hH]
  ring

private lemma eq_of_mem_starPower_alpha {s : ℕ} {w₁ w₂ : TernaryWord s}
    (h₁ : w₁ ∈ starPower (alphaWord s)) (h₂ : w₂ ∈ starPower (alphaWord s)) : w₁ = w₂ := by
  funext r
  have h1r := (mem_starPower.mp h₁) r
  have h2r := (mem_starPower.mp h₂) r
  simp only [alphaWord_apply, Bool.false_eq_true, ↓reduceIte] at h1r h2r
  exact h1r.trans h2r.symm

private lemma ternaryDist_alpha_left {s : ℕ} {w₁ w₂ : TernaryWord s}
    (h₁ : w₁ ∈ starPower (alphaWord s)) : ternaryDist w₁ w₂ = 0 := by
  rw [ternaryDist_eq_card_filter, card_eq_zero, eq_empty_iff_forall_notMem]
  intro r hr
  have h1r := (mem_starPower.mp h₁) r
  simp only [alphaWord_apply, Bool.false_eq_true, ↓reduceIte] at h1r
  exact (mem_filter.mp hr).2.2.1 h1r

/-- For all positive integers $s, d$ with $2s \le d$, the extremal code
`extremalLowerCode d s` is $(d - s)$-neighborly. -/
theorem isKNeighborlyCode_extremalLowerCode {d s : ℕ} (hs : 1 ≤ s) (hds : 2 * s ≤ d) :
    IsKNeighborlyCode (d - s) (extremalLowerCode d s) := by
  have hsd : s ≤ d := by omega
  rw [isKNeighborlyCode_iff]
  intro u hu v hv huv
  rw [mem_extremalLowerCode] at hu hv
  rcases hu with ⟨x₁, hx₁, w₁, hw₁, rfl⟩ | ⟨y₁, hy₁, w₁, hw₁, rfl⟩ <;>
    rcases hv with ⟨x₂, hx₂, w₂, hw₂, rfl⟩ | ⟨y₂, hy₂, w₂, hw₂, rfl⟩
  · have hw_eq : w₁ = w₂ := eq_of_mem_starPower_alpha hw₁ hw₂
    have hx_ne : x₁ ≠ x₂ := fun h ↦ huv (by rw [h, hw_eq])
    rw [ternaryDist_appendCodeWord hsd, ternaryDist_alpha_left hw₁, add_zero]
    exact ⟨hammingDist_pos.mpr hx_ne,
      (hammingDist_le_card_fintype (x := x₁) (y := x₂)).trans_eq (Fintype.card_fin (d - s))⟩
  · have hx_ne : x₁ ≠ y₂ := fun h ↦ by
      rw [mem_lowSlice] at hx₁
      rw [mem_highSlice] at hy₂
      rw [h] at hx₁
      omega
    rw [ternaryDist_appendCodeWord hsd, ternaryDist_alpha_left hw₁, add_zero]
    exact ⟨hammingDist_pos.mpr hx_ne,
      (hammingDist_le_card_fintype (x := x₁) (y := y₂)).trans_eq (Fintype.card_fin (d - s))⟩
  · have hy_ne : y₁ ≠ x₂ := fun h ↦ by
      rw [mem_highSlice] at hy₁
      rw [mem_lowSlice] at hx₂
      rw [h] at hy₁
      omega
    rw [ternaryDist_appendCodeWord hsd, ternaryDist_comm w₁ w₂, ternaryDist_alpha_left hw₂,
      add_zero]
    exact ⟨hammingDist_pos.mpr hy_ne,
      (hammingDist_le_card_fintype (x := y₁) (y := x₂)).trans_eq (Fintype.card_fin (d - s))⟩
  · rw [ternaryDist_appendCodeWord hsd]
    have hpos : 1 ≤ hammingDist y₁ y₂ + ternaryDist w₁ w₂ := by
      by_cases hy : y₁ = y₂
      · subst hy
        exact Nat.le_add_left _ _ |>.trans'
          (one_le_ternaryDist_of_mem_starPower hw₁ hw₂ fun h ↦ huv (by rw [h]))
      · exact Nat.le_add_right _ _ |>.trans' (hammingDist_pos.mpr hy)
    have h1 : binWeight (binAntipode y₁) ≤ d / 2 - s := by
      rw [binWeight_binAntipode]; have := mem_highSlice.mp hy₁; omega
    have h2 : binWeight (binAntipode y₂) ≤ d / 2 - s := by
      rw [binWeight_binAntipode]; have := mem_highSlice.mp hy₂; omega
    have hham : hammingDist y₁ y₂ ≤ d - 2 * s := by
      rw [← hammingDist_binAntipode]
      have hdist := hammingDist_eq_binWeight_add_sub_two_mul_binInner
        (binAntipode y₁) (binAntipode y₂)
      omega
    have hter : ternaryDist w₁ w₂ ≤ s := ternaryDist_le w₁ w₂
    exact ⟨hpos, by omega⟩

/-- General-parity integer lower bound from `extremalLowerCode`:
$(1 + 2^s) \sum_{i=0}^{\lfloor d/2 \rfloor - s} \binom{d-s}{i} \le n(d - s, d)$ for all
$s \ge 1$ and $2s \le d$. -/
theorem add_two_pow_mul_sum_choose_le_neighborlyBoxNumber {d s : ℕ} (hs : 1 ≤ s)
    (hds : 2 * s ≤ d) :
    (1 + 2 ^ s) * ∑ i ∈ Finset.Icc 0 (d / 2 - s), (d - s).choose i ≤
      neighborlyBoxNumber (d - s) d := by
  rw [← card_extremalLowerCode hs hds, neighborlyBoxNumber_eq_neighborlyCodeNumber]
  exact (isKNeighborlyCode_extremalLowerCode hs hds).card_le_neighborlyCodeNumber

private lemma two_pow_le_two_mul_sum_lowSlice_add_central {d s : ℕ} (hs : 1 ≤ s)
    (hds : 2 * s ≤ d) :
    2 ^ (d - s) ≤
      2 * (∑ i ∈ Finset.Icc 0 (d / 2 - s), (d - s).choose i) +
        s * (d - s).choose ((d - s) / 2) := by
  let S₀ := Finset.Icc 0 (d / 2 - s)
  let S₁ := Finset.Icc (d / 2 - s + 1) ((d + 1) / 2 - 1)
  let S₂ := Finset.Icc ((d + 1) / 2) (d - s)
  have hS01 : Disjoint S₀ S₁ := by
    rw [disjoint_left]; intro i hi0 hi1; rw [mem_Icc] at hi0 hi1; omega
  have hS012 : Disjoint (S₀ ∪ S₁) S₂ := by
    rw [disjoint_left]; intro i hi01 hi2
    rw [mem_union, mem_Icc, mem_Icc] at hi01; rw [mem_Icc] at hi2; omega
  have hunion : (S₀ ∪ S₁) ∪ S₂ = Finset.range (d - s + 1) := by
    ext i
    simp only [S₀, S₁, S₂, mem_union, mem_Icc, mem_range]
    omega
  have hsum_all :
      (∑ i ∈ S₀, (d - s).choose i) + (∑ i ∈ S₁, (d - s).choose i) +
          ∑ i ∈ S₂, (d - s).choose i = 2 ^ (d - s) := by
    rw [← sum_union hS01, ← sum_union hS012, hunion, Nat.sum_range_choose]
  have hS2_eq : ∑ i ∈ S₂, (d - s).choose i = ∑ i ∈ S₀, (d - s).choose i := by
    dsimp only [S₀, S₂]
    rw [← card_highSlice_eq_sum, card_highSlice hds]
  have hS1_card : #S₁ ≤ s := by
    rw [show S₁ = Finset.Icc (d / 2 - s + 1) ((d + 1) / 2 - 1) from rfl, Nat.card_Icc]
    omega
  have hS1_le : ∑ i ∈ S₁, (d - s).choose i ≤ s * (d - s).choose ((d - s) / 2) := by
    calc
      ∑ i ∈ S₁, (d - s).choose i
        ≤ ∑ _i ∈ S₁, (d - s).choose ((d - s) / 2) :=
          sum_le_sum fun i _ ↦ Nat.choose_le_middle i (d - s)
      _ = #S₁ * (d - s).choose ((d - s) / 2) := by simp
      _ ≤ s * (d - s).choose ((d - s) / 2) := Nat.mul_le_mul_right _ hS1_card
  dsimp only [S₀] at hsum_all hS2_eq
  omega

/-! ### Central Binomial Bound for All Positive `N` -/

/-- Central binomial upper bound $\binom{N}{\lfloor N / 2 \rfloor} < \frac{2^N}{\sqrt{\pi N / 2}}$
for every integer $N \ge 1$ (covering both even and odd $N$). -/
theorem choose_half_lt_two_pow_div_sqrt {N : ℕ} (hN : 1 ≤ N) :
    (N.choose (N / 2) : ℝ) < (2 : ℝ) ^ N / Real.sqrt (Real.pi * (N : ℝ) / 2) := by
  rcases Nat.even_or_odd N with ⟨m, hm⟩ | ⟨m, hm⟩
  · subst hm
    have hm1 : 1 ≤ m := by omega
    have h2m : m + m = 2 * m := by omega
    rw [h2m, Nat.mul_div_right m zero_lt_two]
    have hcb := Nat.two_mul_choose_lt_four_pow_div_sqrt_pi_mul hm1
    have hpow : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
    have hpi : Real.pi * (m : ℝ) = Real.pi * ((2 * m : ℕ) : ℝ) / 2 := by
      push_cast; ring
    rwa [hpow, hpi] at hcb
  · subst hm
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv]
    have hchoose_id : 2 * (2 * m + 1).choose m = (2 * (m + 1)).choose (m + 1) := by
      have hsym : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
        rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1)]
        congr 1; omega
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.choose_succ_succ, hsym, two_mul]
    have hcb := Nat.two_mul_choose_lt_four_pow_div_sqrt_pi_mul (Nat.succ_pos m)
    have hcast : 2 * ((2 * m + 1).choose m : ℝ) <
        (4 : ℝ) ^ (m + 1) / Real.sqrt (Real.pi * ((m + 1 : ℕ) : ℝ)) := by
      exact_mod_cast hchoose_id ▸ hcb
    have hstep1 : ((2 * m + 1).choose m : ℝ) <
        (2 : ℝ) ^ (2 * m + 1) / Real.sqrt (Real.pi * ((m + 1 : ℕ) : ℝ)) := by
      have hpow : (4 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ (2 * m + 1) := by
        calc
          (4 : ℝ) ^ (m + 1) = ((2 : ℝ) ^ 2) ^ (m + 1) := by norm_num
          _ = (2 : ℝ) ^ (2 * (m + 1)) := by rw [← pow_mul]
          _ = 2 * (2 : ℝ) ^ (2 * m + 1) := by
            rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ']
      linarith [show (4 : ℝ) ^ (m + 1) / Real.sqrt (Real.pi * ((m + 1 : ℕ) : ℝ)) =
        2 * ((2 : ℝ) ^ (2 * m + 1) / Real.sqrt (Real.pi * ((m + 1 : ℕ) : ℝ))) by
        rw [hpow]; ring]
    have harg_lt : Real.pi * ((2 * m + 1 : ℕ) : ℝ) / 2 < Real.pi * ((m + 1 : ℕ) : ℝ) := by
      have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
      push_cast
      linarith
    have harg_pos : 0 < Real.pi * ((2 * m + 1 : ℕ) : ℝ) / 2 := by
      have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
      positivity
    have hsqrt_lt : Real.sqrt (Real.pi * ((2 * m + 1 : ℕ) : ℝ) / 2) <
        Real.sqrt (Real.pi * ((m + 1 : ℕ) : ℝ)) :=
      Real.sqrt_lt_sqrt harg_pos.le harg_lt
    have hsqrt_pos : 0 < Real.sqrt (Real.pi * ((2 * m + 1 : ℕ) : ℝ) / 2) :=
      Real.sqrt_pos.mpr harg_pos
    have hdiv_lt : (2 : ℝ) ^ (2 * m + 1) / Real.sqrt (Real.pi * ((m + 1 : ℕ) : ℝ)) <
        (2 : ℝ) ^ (2 * m + 1) / Real.sqrt (Real.pi * ((2 * m + 1 : ℕ) : ℝ) / 2) :=
      div_lt_div_of_pos_left (by positivity) hsqrt_pos hsqrt_lt
    exact hstep1.trans hdiv_lt

/-- Non-strict central binomial upper bound
$\binom{N}{\lfloor N / 2 \rfloor} \le \frac{2^N}{\sqrt{\pi N / 2}}$ for every $N \ge 1$. -/
theorem choose_half_le_two_pow_div_sqrt {N : ℕ} (hN : 1 ≤ N) :
    (N.choose (N / 2) : ℝ) ≤ (2 : ℝ) ^ N / Real.sqrt (Real.pi * (N : ℝ) / 2) :=
  (choose_half_lt_two_pow_div_sqrt hN).le

/-! ### Quantitative Error Term and Theorem 2 -/

/-- Explicit error function $e_s(d) = (\frac{1}{2} + \frac{1}{2^{s+1}})
\frac{s}{\sqrt{\pi(d - s)/2}} 2^d$ from Section 3 (`Boxes_n_d-s,d__28.08.tex`). -/
noncomputable def asympErr (s d : ℕ) : ℝ :=
  (1 / 2 + 1 / (2 : ℝ) ^ (s + 1)) *
    ((s : ℝ) / Real.sqrt (Real.pi * ((d - s : ℕ) : ℝ) / 2)) * (2 : ℝ) ^ d

/-- Definitional equation for `asympErr`. -/
theorem asympErr_def (s d : ℕ) :
    asympErr s d =
      (1 / 2 + 1 / (2 : ℝ) ^ (s + 1)) *
        ((s : ℝ) / Real.sqrt (Real.pi * ((d - s : ℕ) : ℝ) / 2)) * (2 : ℝ) ^ d := by rfl

/-- `asympErr s d` is everywhere nonnegative. -/
theorem asympErr_nonneg (s d : ℕ) : 0 ≤ asympErr s d := by
  rw [asympErr_def]
  positivity

/-- For every fixed `s`, `asympErr s d = o(2 ^ d)` as `d → ∞`. -/
theorem asympErr_isLittleO (s : ℕ) :
    asympErr s =o[Filter.atTop] (fun d : ℕ ↦ (2 : ℝ) ^ d) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let K : ℝ := (1 / 2 + 1 / (2 : ℝ) ^ (s + 1)) * (s : ℝ)
  have hK_nn : 0 ≤ K := by positivity
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * (K / c) ^ 2 / Real.pi)
  refine Filter.eventually_atTop.mpr ⟨s + max 1 N, fun d hd ↦ ?_⟩
  have hN_le : (N : ℝ) ≤ ((d - s : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ d - s)
  have hds_pos : (0 : ℝ) < ((d - s : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < d - s)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have harg_pos : 0 < Real.pi * ((d - s : ℕ) : ℝ) / 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (Real.pi * ((d - s : ℕ) : ℝ) / 2) :=
    Real.sqrt_pos.mpr harg_pos
  have hsq : (K / c) ^ 2 ≤ Real.pi * ((d - s : ℕ) : ℝ) / 2 := by
    have hmul : 2 * (K / c) ^ 2 ≤ Real.pi * (N : ℝ) := by
      have := (div_le_iff₀ hpi_pos).mp hN
      linarith
    have hmul2 : Real.pi * (N : ℝ) ≤ Real.pi * ((d - s : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hN_le hpi_pos.le
    linarith
  have hK_div_le : K / c ≤ Real.sqrt (Real.pi * ((d - s : ℕ) : ℝ) / 2) :=
    Real.le_sqrt_of_sq_le hsq
  have hcoeff_le : K / Real.sqrt (Real.pi * ((d - s : ℕ) : ℝ) / 2) ≤ c := by
    rw [div_le_iff₀ hsqrt_pos]
    calc
      K = c * (K / c) := by field_simp [hc.ne']
      _ ≤ c * Real.sqrt (Real.pi * ((d - s : ℕ) : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hK_div_le hc.le
  have herr_eq : asympErr s d =
      (K / Real.sqrt (Real.pi * ((d - s : ℕ) : ℝ) / 2)) * (2 : ℝ) ^ d := by
    rw [asympErr_def]
    simp only [K]
    ring
  rw [Real.norm_of_nonneg (asympErr_nonneg s d), Real.norm_of_nonneg (by positivity), herr_eq]
  exact mul_le_mul_of_nonneg_right hcoeff_le (by positivity)

/-- Explicit Section 3 quantitative lower bound on $n(d - s, d)$ for all positive integers
$s, d$ with $2s \le d$. -/
theorem neighborlyBoxNumber_sub_ge_explicit {d s : ℕ} (hs : 1 ≤ s) (hds : 2 * s ≤ d) :
    (1 / 2 + 1 / (2 : ℝ) ^ (s + 1)) *
        (1 - (s : ℝ) / Real.sqrt (Real.pi * ((d - s : ℕ) : ℝ) / 2)) * (2 : ℝ) ^ d ≤
      (neighborlyBoxNumber (d - s) d : ℝ) := by
  let S : ℕ := ∑ i ∈ Finset.Icc 0 (d / 2 - s), (d - s).choose i
  have hnat_lb : (1 + 2 ^ s) * S ≤ neighborlyBoxNumber (d - s) d :=
    add_two_pow_mul_sum_choose_le_neighborlyBoxNumber hs hds
  have hnat_comp := two_pow_le_two_mul_sum_lowSlice_add_central hs hds
  have hcb := choose_half_le_two_pow_div_sqrt (N := d - s) (by omega)
  have hcomp_real :
      (2 : ℝ) ^ (d - s) ≤
        2 * (S : ℝ) +
          (s : ℝ) * ((2 : ℝ) ^ (d - s) / Real.sqrt (Real.pi * ((d - s : ℕ) : ℝ) / 2)) := by
    have hcast : ((2 : ℝ) ^ (d - s)) ≤
        2 * (S : ℝ) + (s : ℝ) * (((d - s).choose ((d - s) / 2) : ℕ) : ℝ) := by
      exact_mod_cast hnat_comp
    have hmul : (s : ℝ) * (((d - s).choose ((d - s) / 2) : ℕ) : ℝ) ≤
        (s : ℝ) * ((2 : ℝ) ^ (d - s) / Real.sqrt (Real.pi * ((d - s : ℕ) : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left hcb (by positivity)
    linarith
  have hS_lb :
      (2 : ℝ) ^ (d - s) * (1 - (s : ℝ) / Real.sqrt (Real.pi * ((d - s : ℕ) : ℝ) / 2)) ≤
        2 * (S : ℝ) := by
    linarith [show (2 : ℝ) ^ (d - s) *
        (1 - (s : ℝ) / Real.sqrt (Real.pi * ((d - s : ℕ) : ℝ) / 2)) =
      (2 : ℝ) ^ (d - s) -
        (s : ℝ) * ((2 : ℝ) ^ (d - s) / Real.sqrt (Real.pi * ((d - s : ℕ) : ℝ) / 2)) by ring]
  have hfac_pos : (0 : ℝ) ≤ (1 + (2 : ℝ) ^ s) / 2 := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hS_lb hfac_pos
  have hlb_real : ((1 + (2 : ℝ) ^ s) * (S : ℝ)) ≤ (neighborlyBoxNumber (d - s) d : ℝ) := by
    exact_mod_cast hnat_lb
  have hpow_d : (2 : ℝ) ^ d = (2 : ℝ) ^ s * (2 : ℝ) ^ (d - s) := by
    rw [← pow_add, show s + (d - s) = d by omega]
  have hid_lhs :
      (1 / 2 + 1 / (2 : ℝ) ^ (s + 1)) *
          (1 - (s : ℝ) / Real.sqrt (Real.pi * ((d - s : ℕ) : ℝ) / 2)) * (2 : ℝ) ^ d =
        (1 + (2 : ℝ) ^ s) / 2 *
          ((2 : ℝ) ^ (d - s) *
            (1 - (s : ℝ) / Real.sqrt (Real.pi * ((d - s : ℕ) : ℝ) / 2))) := by
    have hne : (2 : ℝ) ^ s ≠ 0 := by positivity
    rw [hpow_d, pow_succ]
    field_simp; ring
  have hid_rhs : (1 + (2 : ℝ) ^ s) / 2 * (2 * (S : ℝ)) = (1 + (2 : ℝ) ^ s) * (S : ℝ) := by ring
  linarith [hscaled, hlb_real, hid_lhs, hid_rhs]

/-- Explicit two-sided bounds for $n(d - s, d)$ with explicit error `asympErr s d`. -/
theorem neighborlyBoxNumber_sub_bounds_explicit {d s : ℕ} (hs : 1 ≤ s) (hds : 2 * s ≤ d) :
    (1 / 2 + 1 / (2 : ℝ) ^ (s + 1)) * (2 : ℝ) ^ d - asympErr s d ≤
        (neighborlyBoxNumber (d - s) d : ℝ) ∧
      (neighborlyBoxNumber (d - s) d : ℝ) ≤ (1 / 2 + 1 / (2 : ℝ) ^ (s + 1)) * (2 : ℝ) ^ d := by
  refine ⟨?_, neighborlyBoxNumber_sub_le hs hds⟩
  have hge := neighborlyBoxNumber_sub_ge_explicit hs hds
  have heq :
      (1 / 2 + 1 / (2 : ℝ) ^ (s + 1)) * (2 : ℝ) ^ d - asympErr s d =
        (1 / 2 + 1 / (2 : ℝ) ^ (s + 1)) *
          (1 - (s : ℝ) / Real.sqrt (Real.pi * ((d - s : ℕ) : ℝ) / 2)) * (2 : ℝ) ^ d := by
    rw [asympErr_def]
    ring
  linarith

/-- **Theorem 2, first part**: for every positive integer $s$, there is an
error sequence $e(d) = o(2^d)$ such that for all $d \ge 2s$,
$(\frac{1}{2} + \frac{1}{2^{s+1}}) 2^d - e(d) \le n(d - s, d) \le
(\frac{1}{2} + \frac{1}{2^{s+1}}) 2^d$. -/
theorem neighborlyBoxNumber_sub_asymptotics (s : ℕ) (hs : 1 ≤ s) :
    ∃ e : ℕ → ℝ,
      e =o[Filter.atTop] (fun d : ℕ ↦ (2 : ℝ) ^ d) ∧
        ∀ d : ℕ, 2 * s ≤ d →
          (1 / 2 + 1 / (2 : ℝ) ^ (s + 1)) * (2 : ℝ) ^ d - e d ≤
              (neighborlyBoxNumber (d - s) d : ℝ) ∧
            (neighborlyBoxNumber (d - s) d : ℝ) ≤
              (1 / 2 + 1 / (2 : ℝ) ^ (s + 1)) * (2 : ℝ) ^ d :=
  ⟨asympErr s, asympErr_isLittleO s, fun _ hds ↦ neighborlyBoxNumber_sub_bounds_explicit hs hds⟩

/-- **Theorem 2, limit equality**: for every fixed integer $s \ge 1$,
$\lim_{d \to \infty} \frac{n(d - s, d)}{2^d} = \frac{2^s + 1}{2^{s+1}}$. -/
theorem tendsto_neighborlyBoxNumber_sub_div_two_pow {s : ℕ} (hs : 1 ≤ s) :
    Filter.Tendsto
      (fun d : ℕ ↦ (neighborlyBoxNumber (d - s) d : ℝ) / (2 : ℝ) ^ d)
      Filter.atTop (nhds (((2 : ℝ) ^ s + 1) / (2 : ℝ) ^ (s + 1))) := by
  have hlim_eq : ((2 : ℝ) ^ s + 1) / (2 : ℝ) ^ (s + 1) = 1 / 2 + 1 / (2 : ℝ) ^ (s + 1) := by
    have hne : (2 : ℝ) ^ s ≠ 0 := by positivity
    rw [pow_succ]
    field_simp
  rw [hlim_eq, Metric.tendsto_atTop]
  intro ε hε
  have ho := (Asymptotics.isLittleO_iff.mp (asympErr_isLittleO s)) (by positivity : 0 < ε / 2)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ho
  refine ⟨max N (2 * s), fun d hd ↦ ?_⟩
  have hdN : N ≤ d := le_trans (le_max_left N (2 * s)) hd
  have hds : 2 * s ≤ d := le_trans (le_max_right N (2 * s)) hd
  have hbounds := neighborlyBoxNumber_sub_bounds_explicit hs hds
  have herr_le : asympErr s d ≤ (ε / 2) * (2 : ℝ) ^ d := by
    have h := hN d hdN
    rwa [Real.norm_of_nonneg (asympErr_nonneg s d),
      Real.norm_of_nonneg (by positivity)] at h
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hdiv_lb :
      1 / 2 + 1 / (2 : ℝ) ^ (s + 1) - ε / 2 ≤
        (neighborlyBoxNumber (d - s) d : ℝ) / (2 : ℝ) ^ d := by
    rw [le_div_iff₀ hpow_pos]
    calc
      (1 / 2 + 1 / (2 : ℝ) ^ (s + 1) - ε / 2) * (2 : ℝ) ^ d
        = (1 / 2 + 1 / (2 : ℝ) ^ (s + 1)) * (2 : ℝ) ^ d - (ε / 2) * (2 : ℝ) ^ d := by ring
      _ ≤ (1 / 2 + 1 / (2 : ℝ) ^ (s + 1)) * (2 : ℝ) ^ d - asympErr s d := by linarith
      _ ≤ (neighborlyBoxNumber (d - s) d : ℝ) := hbounds.1
  have hdiv_ub :
      (neighborlyBoxNumber (d - s) d : ℝ) / (2 : ℝ) ^ d ≤ 1 / 2 + 1 / (2 : ℝ) ^ (s + 1) := by
    rw [div_le_iff₀ hpow_pos]
    exact hbounds.2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ### Exact Known Cases, Pascal Consequences, and Non-Vacuity Evaluations -/

/-- Section 1 exact case $n(d, d) = 2^d$. -/
theorem neighborlyBoxNumber_self_eq (d : ℕ) : neighborlyBoxNumber d d = 2 ^ d :=
  neighborlyBoxNumber_self d

/-- Section 1 exact case $n(1, d) = d + 1$ (Zaks / Graham–Pollak). -/
theorem neighborlyBoxNumber_one_eq (d : ℕ) : neighborlyBoxNumber 1 d = d + 1 :=
  neighborlyBoxNumber_one d

/-- Section 1 observation: `NeighborlyPascalConjecture` implies the binomial-sum upper bound
$n(k, d) \le \sum_{j=0}^k \binom{d}{j}$ for all $k, d \in \mathbb{N}$. -/
theorem pascal_implies_le_sum_choose (hP : NeighborlyPascalConjecture) (k d : ℕ) :
    neighborlyBoxNumber k d ≤ ∑ j ∈ Finset.range (k + 1), d.choose j :=
  neighborlyBoxNumber_le_sum_choose_of_pascal hP k d

/-- Section 1 polynomial bound: `NeighborlyPascalConjecture` implies
$n(k, d) \le d^k / k! + O(d^{k-1})$ for every $k \ge 1$. -/
theorem pascal_implies_poly_bound (hP : NeighborlyPascalConjecture) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, ∀ d : ℕ, 1 ≤ d →
      (neighborlyBoxNumber k d : ℝ) ≤
        (d : ℝ) ^ k / (Nat.factorial k : ℝ) + C * (d : ℝ) ^ (k - 1) := by
  refine ⟨(k : ℝ), fun d hd ↦ ?_⟩
  have hsum : neighborlyBoxNumber k d ≤
      (∑ j ∈ Finset.range k, d.choose j) + d.choose k := by
    simpa [Finset.sum_range_succ] using neighborlyBoxNumber_le_sum_choose_of_pascal hP k d
  have hlow : ∑ j ∈ Finset.range k, d.choose j ≤ k * d ^ (k - 1) := by
    calc
      ∑ j ∈ Finset.range k, d.choose j
        ≤ ∑ _j ∈ Finset.range k, d ^ (k - 1) :=
          Finset.sum_le_sum fun j hj ↦
            (Nat.choose_le_pow d j).trans
              (Nat.pow_le_pow_right hd (by rw [Finset.mem_range] at hj; omega))
      _ = k * d ^ (k - 1) := by simp
  have htop : (d.choose k : ℝ) ≤ (d : ℝ) ^ k / (Nat.factorial k : ℝ) := by
    have hdesc : (Nat.factorial k : ℝ) * (d.choose k : ℝ) ≤ (d : ℝ) ^ k := by
      exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose d k ▸
        Nat.descFactorial_le_pow d k)
    have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
    exact (le_div_iff₀ hfac_pos).mpr (by simpa [mul_comm] using hdesc)
  have hcast : (neighborlyBoxNumber k d : ℝ) ≤
      (k : ℝ) * (d : ℝ) ^ (k - 1) + (d.choose k : ℝ) := by
    exact_mod_cast hsum.trans (Nat.add_le_add_right hlow _)
  linarith

/-- Section 1 observation: `NeighborlyPascalConjecture` implies the upper asymptotic bound
$\limsup_{d \to \infty} n(k, d) / d^k \le 1 / k!$ for every $k \ge 1$. -/
theorem pascal_implies_limsup_inv_factorial (hP : NeighborlyPascalConjecture)
    {k : ℕ} (hk : 1 ≤ k) :
    Filter.limsup (fun d : ℕ ↦ (neighborlyBoxNumber k d : ℝ) / (d : ℝ) ^ k) Filter.atTop ≤
      (Nat.factorial k : ℝ)⁻¹ :=
  limsup_neighborlyBoxNumber_div_pow_le_of_pascal hP hk

/-- Exact non-vacuity evaluation $n(2, 4) = 9$ combining Theorem 1 (`neighborlyBoxNumber_sub_ge`
at $d = 4, s = 2$) with the Cheng–Wang–Xu–Yip even upper bound
(`neighborlyBoxNumber_le_of_even`). -/
theorem neighborlyBoxNumber_two_four : neighborlyBoxNumber 2 4 = 9 := by
  have hlb : 9 ≤ neighborlyBoxNumber 2 4 := by
    have h := neighborlyBoxNumber_sub_ge (d := 4) (s := 2) (by decide) (by omega) (by omega)
    norm_num [Finset.sum_Icc_succ_top] at h
    exact h
  have hub_real : (neighborlyBoxNumber 2 4 : ℝ) ≤ 9 + 1 / 4 := by
    have h := neighborlyBoxNumber_le_of_even (t := 1) (d := 4) (by omega) (by omega)
    norm_num [Finset.sum_Icc_succ_top] at h
    linarith
  have hub : neighborlyBoxNumber 2 4 ≤ 9 := by
    by_contra! hlt
    have h10 : (10 : ℝ) ≤ (neighborlyBoxNumber 2 4 : ℝ) := by exact_mod_cast hlt
    linarith
  exact le_antisymm hub hlb

/-- Exact non-vacuity evaluation $n(4, 6) = 37$ combining Theorem 1 (`neighborlyBoxNumber_sub_ge`
at $d = 6, s = 2$) with the Cheng–Wang–Xu–Yip even upper bound
(`neighborlyBoxNumber_le_of_even`). -/
theorem neighborlyBoxNumber_four_six : neighborlyBoxNumber 4 6 = 37 := by
  have hlb : 37 ≤ neighborlyBoxNumber 4 6 := by
    have h := neighborlyBoxNumber_sub_ge (d := 6) (s := 2) (by decide) (by omega) (by omega)
    norm_num [Finset.sum_Icc_succ_top] at h
    exact h
  have hub_real : (neighborlyBoxNumber 4 6 : ℝ) ≤ 37 + 1 / 2 := by
    have h := neighborlyBoxNumber_le_of_even (t := 2) (d := 6) (by omega) (by omega)
    have hsum : ∑ i ∈ Finset.Icc 0 2, ((6 : ℕ).choose i : ℝ) = 22 := by
      have hn : ∑ i ∈ Finset.Icc 0 2, (6 : ℕ).choose i = 22 := by decide
      exact_mod_cast hn
    rw [hsum] at h
    norm_num at h
    linarith
  have hub : neighborlyBoxNumber 4 6 ≤ 37 := by
    by_contra! hlt
    have h38 : (38 : ℝ) ≤ (neighborlyBoxNumber 4 6 : ℝ) := by exact_mod_cast hlt
    linarith
  exact le_antisymm hub hlb

/-- Exact non-vacuity evaluation $n(3, 4) = 12$ via `neighborlyBoxNumber_pred_eq`. -/
theorem neighborlyBoxNumber_three_four : neighborlyBoxNumber 3 4 = 12 := by
  have h := neighborlyBoxNumber_pred_eq (d := 4) (by omega)
  norm_num at h
  exact h

/-- Odd-dimension non-vacuity bounds $5 \le n(3, 5) \le 18$ combining
`add_two_pow_mul_sum_choose_le_neighborlyBoxNumber` ($d = 5, s = 2$) with the odd-$k$
Cheng–Wang–Xu–Yip upper bound (`neighborlyBoxNumber_le_of_odd` at $t = 1, d = 5$). -/
theorem neighborlyBoxNumber_three_five_bounds :
    5 ≤ neighborlyBoxNumber 3 5 ∧ neighborlyBoxNumber 3 5 ≤ 18 := by
  refine ⟨?_, ?_⟩
  · have h := add_two_pow_mul_sum_choose_le_neighborlyBoxNumber (d := 5) (s := 2)
      (by omega) (by omega)
    norm_num [Finset.sum_Icc_succ_top] at h
    exact h
  · have h := neighborlyBoxNumber_le_of_odd (t := 1) (d := 5) (by omega)
    norm_num [Finset.sum_Icc_succ_top] at h
    by_contra! hlt
    have h19 : (19 : ℝ) ≤ (neighborlyBoxNumber 3 5 : ℝ) := by exact_mod_cast hlt
    linarith

end Papers.arxiv_2508_20648
