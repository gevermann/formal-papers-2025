module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Ceccarello, Francesco Pio Monaco,
   Francesco Silvestri, "MOMENTI: Scalable Motif Mining in Multidimensional Time Series",
   arXiv:2502.14446, https://arxiv.org/abs/2502.14446, DOI:
   https://doi.org/10.14778/3748191.3748208. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_14446.Algorithm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Stopping Formulas for Tensored MOMENTI (Section 6.1)

This module defines the prefix-length splitting (`leftPrefixLen`, `rightPrefixLen`), the literal
Lemma 6.1 formula (`paperPt`, `paperTensorBound`, `main.tex:945-951`), and the sharp repaired
inclusion-exclusion stopping bound (`tensorMissBound`), together with all algebraic monotonicity
and antitonicity properties needed for Section 6.1 of Ceccarello, Monaco, and Silvestri,
*MOMENTI: Scalable Motif Mining in Multidimensional Time Series* (`arXiv:2502.14446`).

## Main definitions

* `Papers.arxiv_2502_14446.leftPrefixLen`, `Papers.arxiv_2502_14446.rightPrefixLen`: interleaved
  left (`⌈i / 2⌉`) and right (`⌊i / 2⌋`) half-hash prefix lengths.
* `Papers.arxiv_2502_14446.paperPt`, `Papers.arxiv_2502_14446.paperTensorBound`: literal
  formula from Lemma 6.1 (`lemma:stop-tensoring`, `main.tex:945-951`).
* `Papers.arxiv_2502_14446.tensorSingleLevelFormula`,
  `Papers.arxiv_2502_14446.tensorCoupledEvenFormula`,
  `Papers.arxiv_2502_14446.tensorCoupledOddFormula`,
  `Papers.arxiv_2502_14446.tensorMissBound`: sharp inclusion-exclusion repair, exact for
  `D = d = 1` at every `(K, m, i, j)` and a valid upper bound for all `1 ≤ d ≤ D`.

## Main results

* `Papers.arxiv_2502_14446.tensorSingleLevelFormula_mono`,
  `Papers.arxiv_2502_14446.tensorCoupledEvenFormula_mono`,
  `Papers.arxiv_2502_14446.tensorCoupledOddFormula_mono`: coordinatewise monotonicity of the
  three inclusion-exclusion formulas.
* `Papers.arxiv_2502_14446.tensorMissBound_anti_prob`,
  `Papers.arxiv_2502_14446.tensorMissBound_anti_iter`: antitonicity of `tensorMissBound` in
  collision probability and along Algorithm 1's traversal order `IterLE`.
-/

public section

namespace Papers.arxiv_2502_14446

/-! ### Interleaved Prefix Lengths -/

/-- Number of left-half hash coordinates in an interleaved prefix of length `i`: `⌈i / 2⌉`. -/
abbrev leftPrefixLen (i : ℕ) : ℕ :=
  (i + 1) / 2

/-- Number of right-half hash coordinates in an interleaved prefix of length `i`: `⌊i / 2⌋`. -/
abbrev rightPrefixLen (i : ℕ) : ℕ :=
  i / 2

/-- If `i ≤ 2 * KHalf`, then `leftPrefixLen i ≤ KHalf`. -/
theorem leftPrefixLen_le {i KHalf : ℕ} (hi : i ≤ 2 * KHalf) : leftPrefixLen i ≤ KHalf := by
  dsimp [leftPrefixLen]; omega

/-- If `i ≤ 2 * KHalf`, then `rightPrefixLen i ≤ KHalf`. -/
theorem rightPrefixLen_le {i KHalf : ℕ} (hi : i ≤ 2 * KHalf) : rightPrefixLen i ≤ KHalf := by
  dsimp [rightPrefixLen]; omega

/-- For even `i`, incrementing the interleaved prefix grows the left half by `1`. -/
theorem leftPrefixLen_succ_even {i : ℕ} (h : Even i) :
    leftPrefixLen (i + 1) = leftPrefixLen i + 1 := by
  obtain ⟨k, rfl⟩ := h; dsimp [leftPrefixLen]; omega

/-- For even `i`, incrementing the interleaved prefix leaves the right half unchanged. -/
theorem rightPrefixLen_succ_even {i : ℕ} (h : Even i) :
    rightPrefixLen (i + 1) = rightPrefixLen i := by
  obtain ⟨k, rfl⟩ := h; dsimp [rightPrefixLen]; omega

/-- For odd `i`, incrementing the interleaved prefix leaves the left half unchanged. -/
theorem leftPrefixLen_succ_odd {i : ℕ} (h : ¬ Even i) :
    leftPrefixLen (i + 1) = leftPrefixLen i := by
  have hodd : i % 2 = 1 := by have := Nat.even_iff.not.mp h; omega
  dsimp [leftPrefixLen]; omega

/-- For odd `i`, incrementing the interleaved prefix grows the right half by `1`. -/
theorem rightPrefixLen_succ_odd {i : ℕ} (h : ¬ Even i) :
    rightPrefixLen (i + 1) = rightPrefixLen i + 1 := by
  have hodd : i % 2 = 1 := by have := Nat.even_iff.not.mp h; omega
  dsimp [rightPrefixLen]; omega

/-! ### Literal Paper Formula (Lemma 6.1) and Sharp Inclusion-Exclusion Formulas -/

/-- Literal helper `P_t(i / 2, j') = (1 - p^⌈i/2⌉)^(j' ÷ m) * (1 - p^⌊i/2⌋)^(j' mod m)` from
Lemma 6.1 (`lemma:stop-tensoring`, `main.tex:951`). -/
def paperPt (p : ℝ) (m i j' : ℕ) : ℝ :=
  (1 - p ^ ((i + 1) / 2)) ^ (j' / m) * (1 - p ^ (i / 2)) ^ (j' % m)

/-- Literal upper bound claimed in Lemma 6.1 (`lemma:stop-tensoring`, `main.tex:945-951`). -/
def paperTensorBound (p : ℝ) (K m i j : ℕ) : ℝ :=
  if i = K then paperPt p m i j
  else paperPt p m i j * paperPt p m (i + 1) (m * m - j)

/-- Exact inclusion-exclusion failure probability for a single tensored level (`i = K`) with
left miss probability `u`, right miss probability `v`, and `j = q * m + s` repetitions. -/
def tensorSingleLevelFormula (u v : ℝ) (m q s : ℕ) : ℝ :=
  v ^ m + u ^ q * (v ^ s - v ^ m) + u ^ (q + 1) * (1 - v ^ s)

/-- Exact inclusion-exclusion failure probability for coupled tensored levels `(i, j)` and
`(i + 1, m^2 - j)` when `i` is even (same right prefix length, left grows by 1). -/
def tensorCoupledEvenFormula (u u' v : ℝ) (m q s : ℕ) : ℝ :=
  v ^ m + (v ^ s - v ^ m) * (u ^ q * u' ^ (m - q)) +
    (1 - v ^ s) * (u ^ (q + 1) * u' ^ (m - 1 - q))

/-- Exact inclusion-exclusion failure probability for coupled tensored levels `(i, j)` and
`(i + 1, m^2 - j)` when `i` is odd (same left prefix length, right grows by 1). -/
def tensorCoupledOddFormula (u v v' : ℝ) (m q s : ℕ) : ℝ :=
  v ^ m + (v ^ s * v' ^ (m - s) - v ^ m) * u ^ q +
    (v' ^ m - v ^ s * v' ^ (m - s)) * u ^ (q + 1) + (1 - v' ^ m) * u ^ m

/-- Clamped-exponent equivalence for `tensorSingleLevelFormula` when `q ≤ m` and `q = m → s = 0`. -/
theorem tensorSingleLevelFormula_eq_min (u v : ℝ) {m q s : ℕ}
    (hqm : q ≤ m) (hs_or : q = m → s = 0) :
    v ^ m + u ^ q * (v ^ s - v ^ m) + u ^ min (q + 1) m * (1 - v ^ s) =
      tensorSingleLevelFormula u v m q s := by
  unfold tensorSingleLevelFormula
  rcases eq_or_lt_of_le hqm with hqm_eq | hq_lt
  · simp [hs_or hqm_eq]
  · rw [min_eq_left (by omega : q + 1 ≤ m)]

/-- Clamped-exponent equivalence for `tensorCoupledEvenFormula` when `q ≤ m` and `q = m → s = 0`. -/
theorem tensorCoupledEvenFormula_eq_min (u u' v : ℝ) {m q s : ℕ}
    (hqm : q ≤ m) (hs_or : q = m → s = 0) :
    v ^ m + u ^ q * u' ^ (m - q) * (v ^ s - v ^ m) +
      u ^ min (q + 1) m * u' ^ (m - min (q + 1) m) * (1 - v ^ s) =
      tensorCoupledEvenFormula u u' v m q s := by
  unfold tensorCoupledEvenFormula
  rcases eq_or_lt_of_le hqm with hqm_eq | hq_lt
  · simp [hs_or hqm_eq]; ring
  · rw [min_eq_left (by omega : q + 1 ≤ m), show m - (q + 1) = m - 1 - q by omega]
    ring

/-- Clamped-exponent equivalence for `tensorCoupledOddFormula` when `q ≤ m` and `q = m → s = 0`. -/
theorem tensorCoupledOddFormula_eq_min (u v v' : ℝ) {m q s : ℕ}
    (hqm : q ≤ m) (hs_or : q = m → s = 0) :
    u ^ m + (u ^ min (q + 1) m - u ^ m) * v' ^ m +
      (u ^ q - u ^ min (q + 1) m) * (v ^ s * v' ^ (m - s)) + (1 - u ^ q) * v ^ m =
      tensorCoupledOddFormula u v v' m q s := by
  unfold tensorCoupledOddFormula
  rcases eq_or_lt_of_le hqm with hqm_eq | hq_lt
  · simp [hs_or hqm_eq, hqm_eq]; ring
  · rw [min_eq_left (by omega : q + 1 ≤ m)]
    ring

/-- **Sharp repaired stopping bound `tensorMissBound`** for tensored LSH (`lemma:stop-tensoring`,
`main.tex:941-952`): exact for `D = d = 1` at every `(K, m, i, j)` and a valid upper bound for
all `1 ≤ d ≤ D`. -/
def tensorMissBound (p : ℝ) (K m i j : ℕ) : ℝ :=
  let q := j / m
  let s := j % m
  let a := leftPrefixLen i
  let b := rightPrefixLen i
  if i = K then
    tensorSingleLevelFormula (1 - p ^ a) (1 - p ^ b) m q s
  else if Even i then
    tensorCoupledEvenFormula (1 - p ^ a) (1 - p ^ (a + 1)) (1 - p ^ b) m q s
  else
    tensorCoupledOddFormula (1 - p ^ a) (1 - p ^ b) (1 - p ^ (b + 1)) m q s

/-- Branching equation for `tensorMissBound`. -/
theorem tensorMissBound_eq (p : ℝ) (K m i j : ℕ) :
    tensorMissBound p K m i j =
      if i = K then
        tensorSingleLevelFormula (1 - p ^ leftPrefixLen i) (1 - p ^ rightPrefixLen i)
          m (j / m) (j % m)
      else if Even i then
        tensorCoupledEvenFormula (1 - p ^ leftPrefixLen i) (1 - p ^ (leftPrefixLen i + 1))
          (1 - p ^ rightPrefixLen i) m (j / m) (j % m)
      else
        tensorCoupledOddFormula (1 - p ^ leftPrefixLen i) (1 - p ^ rightPrefixLen i)
          (1 - p ^ (rightPrefixLen i + 1)) m (j / m) (j % m) := by
  rfl

/-! ### Algebraic Monotonicity of the Inclusion-Exclusion Formulas -/

/-- Joint monotonicity of `tensorSingleLevelFormula` in `(u, v)`. -/
theorem tensorSingleLevelFormula_mono {u₁ u₂ v₁ v₂ : ℝ} {m q s : ℕ}
    (hu₁ : 0 ≤ u₁) (hu₂ : u₂ ≤ 1) (hv₁ : 0 ≤ v₁) (hv₂ : v₂ ≤ 1)
    (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) (hsm : s ≤ m) :
    tensorSingleLevelFormula u₁ v₁ m q s ≤ tensorSingleLevelFormula u₂ v₂ m q s := by
  have hv₁_le1 : v₁ ≤ 1 := hv.trans hv₂
  have h1 : tensorSingleLevelFormula u₁ v₁ m q s ≤ tensorSingleLevelFormula u₂ v₁ m q s := by
    unfold tensorSingleLevelFormula
    have hvs_ge : v₁ ^ m ≤ v₁ ^ s := pow_le_pow_of_le_one hv₁ hv₁_le1 hsm
    have hvs_le : v₁ ^ s ≤ 1 := pow_le_one₀ hv₁ hv₁_le1
    have huq : u₁ ^ q ≤ u₂ ^ q := pow_le_pow_left₀ hu₁ hu q
    have huq1 : u₁ ^ (q + 1) ≤ u₂ ^ (q + 1) := pow_le_pow_left₀ hu₁ hu (q + 1)
    nlinarith
  have h2 : tensorSingleLevelFormula u₂ v₁ m q s ≤ tensorSingleLevelFormula u₂ v₂ m q s := by
    have hrew : ∀ v : ℝ, tensorSingleLevelFormula u₂ v m q s =
        u₂ ^ (q + 1) + (u₂ ^ q - u₂ ^ (q + 1)) * v ^ s + (1 - u₂ ^ q) * v ^ m := by
      intro v; unfold tensorSingleLevelFormula; ring
    rw [hrew v₁, hrew v₂]
    have hu₂_nn : 0 ≤ u₂ := hu₁.trans hu
    have hc1 : 0 ≤ u₂ ^ q - u₂ ^ (q + 1) := by
      rw [pow_succ]; nlinarith [pow_nonneg hu₂_nn q]
    have hc2 : 0 ≤ 1 - u₂ ^ q := sub_nonneg.mpr (pow_le_one₀ hu₂_nn hu₂)
    have hvs : v₁ ^ s ≤ v₂ ^ s := pow_le_pow_left₀ hv₁ hv s
    have hvm : v₁ ^ m ≤ v₂ ^ m := pow_le_pow_left₀ hv₁ hv m
    nlinarith
  exact h1.trans h2

/-- Joint monotonicity of `tensorCoupledEvenFormula` in `(u, u', v)`. -/
theorem tensorCoupledEvenFormula_mono {u₁ u₂ u₁' u₂' v₁ v₂ : ℝ} {m q s : ℕ}
    (hu₁ : 0 ≤ u₁) (hu₁' : 0 ≤ u₁') (hu₂' : u₂' ≤ 1) (hv₁ : 0 ≤ v₁) (hv₂ : v₂ ≤ 1)
    (hu : u₁ ≤ u₂) (hu' : u₁' ≤ u₂') (hord₂ : u₂ ≤ u₂') (hv : v₁ ≤ v₂)
    (hqm : q ≤ m) (hsm : s ≤ m) (hs_or : q = m → s = 0) :
    tensorCoupledEvenFormula u₁ u₁' v₁ m q s ≤ tensorCoupledEvenFormula u₂ u₂' v₂ m q s := by
  have hu₂_nn : 0 ≤ u₂ := hu₁.trans hu
  have hu₂'_nn : 0 ≤ u₂' := hu₁'.trans hu'
  have hu₂_le1 : u₂ ≤ 1 := hord₂.trans hu₂'
  have hv₁_le1 : v₁ ≤ 1 := hv.trans hv₂
  have h1 : tensorCoupledEvenFormula u₁ u₁' v₁ m q s ≤
      tensorCoupledEvenFormula u₂ u₂' v₁ m q s := by
    unfold tensorCoupledEvenFormula
    have hvs_ge : v₁ ^ m ≤ v₁ ^ s := pow_le_pow_of_le_one hv₁ hv₁_le1 hsm
    have hvs_le : v₁ ^ s ≤ 1 := pow_le_one₀ hv₁ hv₁_le1
    have hp1 : u₁ ^ q * u₁' ^ (m - q) ≤ u₂ ^ q * u₂' ^ (m - q) :=
      mul_le_mul (pow_le_pow_left₀ hu₁ hu q) (pow_le_pow_left₀ hu₁' hu' (m - q))
        (pow_nonneg hu₁' _) (pow_nonneg hu₂_nn _)
    have hp2 : u₁ ^ (q + 1) * u₁' ^ (m - 1 - q) ≤ u₂ ^ (q + 1) * u₂' ^ (m - 1 - q) :=
      mul_le_mul (pow_le_pow_left₀ hu₁ hu (q + 1)) (pow_le_pow_left₀ hu₁' hu' (m - 1 - q))
        (pow_nonneg hu₁' _) (pow_nonneg hu₂_nn _)
    nlinarith
  have h2 : tensorCoupledEvenFormula u₂ u₂' v₁ m q s ≤
      tensorCoupledEvenFormula u₂ u₂' v₂ m q s := by
    have hvs : v₁ ^ s ≤ v₂ ^ s := pow_le_pow_left₀ hv₁ hv s
    have hvm : v₁ ^ m ≤ v₂ ^ m := pow_le_pow_left₀ hv₁ hv m
    have hprod_le1 : u₂ ^ q * u₂' ^ (m - q) ≤ 1 :=
      (mul_le_mul (pow_le_one₀ hu₂_nn hu₂_le1) (pow_le_one₀ hu₂'_nn hu₂')
        (pow_nonneg hu₂'_nn _) zero_le_one).trans (by norm_num)
    have hc2 : 0 ≤ 1 - u₂ ^ q * u₂' ^ (m - q) := sub_nonneg.mpr hprod_le1
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · have hrew : ∀ v : ℝ, tensorCoupledEvenFormula u₂ u₂' v m q 0 =
          u₂ ^ q * u₂' ^ (m - q) + (1 - u₂ ^ q * u₂' ^ (m - q)) * v ^ m := by
        intro v; unfold tensorCoupledEvenFormula; simp; ring
      rw [hrew v₁, hrew v₂]
      nlinarith
    · have hq_lt : q < m := lt_of_le_of_ne hqm (fun h => by have := hs_or h; omega)
      have hrew : ∀ v : ℝ, tensorCoupledEvenFormula u₂ u₂' v m q s =
          u₂ ^ (q + 1) * u₂' ^ (m - 1 - q) +
          (u₂ ^ q * u₂' ^ (m - q) - u₂ ^ (q + 1) * u₂' ^ (m - 1 - q)) * v ^ s +
          (1 - u₂ ^ q * u₂' ^ (m - q)) * v ^ m := by
        intro v; unfold tensorCoupledEvenFormula; ring
      rw [hrew v₁, hrew v₂]
      have hsub : m - q = (m - 1 - q) + 1 := by omega
      have hc1 : 0 ≤ u₂ ^ q * u₂' ^ (m - q) - u₂ ^ (q + 1) * u₂' ^ (m - 1 - q) := by
        rw [hsub, pow_succ u₂' (m - 1 - q), pow_succ u₂ q]
        have hnn : 0 ≤ u₂ ^ q * u₂' ^ (m - 1 - q) :=
          mul_nonneg (pow_nonneg hu₂_nn _) (pow_nonneg hu₂'_nn _)
        nlinarith
      nlinarith
  exact h1.trans h2

/-- Joint monotonicity of `tensorCoupledOddFormula` in `(u, v, v')`. -/
theorem tensorCoupledOddFormula_mono {u₁ u₂ v₁ v₂ v₁' v₂' : ℝ} {m q s : ℕ}
    (hu₁ : 0 ≤ u₁) (hu₂ : u₂ ≤ 1) (hv₁ : 0 ≤ v₁) (hv₁' : 0 ≤ v₁') (hv₂' : v₂' ≤ 1)
    (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) (hv' : v₁' ≤ v₂') (hord₁ : v₁ ≤ v₁')
    (hqm : q ≤ m) (hsm : s ≤ m) (hs_or : q = m → s = 0) :
    tensorCoupledOddFormula u₁ v₁ v₁' m q s ≤ tensorCoupledOddFormula u₂ v₂ v₂' m q s := by
  have hu₂_nn : 0 ≤ u₂ := hu₁.trans hu
  have hv₁'_le1 : v₁' ≤ 1 := hv'.trans hv₂'
  have hv₂_nn : 0 ≤ v₂ := hv₁.trans hv
  have h1 : tensorCoupledOddFormula u₁ v₁ v₁' m q s ≤
      tensorCoupledOddFormula u₂ v₁ v₁' m q s := by
    unfold tensorCoupledOddFormula
    have hsplit : s + (m - s) = m := Nat.add_sub_of_le hsm
    have hc1 : 0 ≤ v₁ ^ s * v₁' ^ (m - s) - v₁ ^ m := by
      have hle : v₁ ^ m ≤ v₁ ^ s * v₁' ^ (m - s) := by
        calc v₁ ^ m = v₁ ^ (s + (m - s)) := by rw [hsplit]
          _ = v₁ ^ s * v₁ ^ (m - s) := pow_add v₁ s (m - s)
          _ ≤ v₁ ^ s * v₁' ^ (m - s) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv₁ hord₁ (m - s)) (pow_nonneg hv₁ s)
      linarith
    have hc2 : 0 ≤ v₁' ^ m - v₁ ^ s * v₁' ^ (m - s) := by
      have hle : v₁ ^ s * v₁' ^ (m - s) ≤ v₁' ^ m := by
        calc v₁ ^ s * v₁' ^ (m - s) ≤ v₁' ^ s * v₁' ^ (m - s) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv₁ hord₁ s) (pow_nonneg hv₁' (m - s))
          _ = v₁' ^ (s + (m - s)) := (pow_add v₁' s (m - s)).symm
          _ = v₁' ^ m := by rw [hsplit]
      linarith
    have hc3 : 0 ≤ 1 - v₁' ^ m := sub_nonneg.mpr (pow_le_one₀ hv₁' hv₁'_le1)
    have huq : u₁ ^ q ≤ u₂ ^ q := pow_le_pow_left₀ hu₁ hu q
    have huq1 : u₁ ^ (q + 1) ≤ u₂ ^ (q + 1) := pow_le_pow_left₀ hu₁ hu (q + 1)
    have hum : u₁ ^ m ≤ u₂ ^ m := pow_le_pow_left₀ hu₁ hu m
    nlinarith
  have h2 : tensorCoupledOddFormula u₂ v₁ v₁' m q s ≤
      tensorCoupledOddFormula u₂ v₂ v₂' m q s := by
    have hvm : v₁ ^ m ≤ v₂ ^ m := pow_le_pow_left₀ hv₁ hv m
    have hv'm : v₁' ^ m ≤ v₂' ^ m := pow_le_pow_left₀ hv₁' hv' m
    have hmix : v₁ ^ s * v₁' ^ (m - s) ≤ v₂ ^ s * v₂' ^ (m - s) :=
      mul_le_mul (pow_le_pow_left₀ hv₁ hv s) (pow_le_pow_left₀ hv₁' hv' (m - s))
        (pow_nonneg hv₁' _) (pow_nonneg hv₂_nn _)
    rcases eq_or_lt_of_le hqm with hqm_eq | hq_lt
    · have hs0 : s = 0 := hs_or hqm_eq
      subst hs0
      subst q
      have hrew : ∀ v v' : ℝ, tensorCoupledOddFormula u₂ v v' m m 0 =
          u₂ ^ m + (1 - u₂ ^ m) * v ^ m := by
        intro v v'; unfold tensorCoupledOddFormula; simp; ring
      rw [hrew v₁ v₁', hrew v₂ v₂']
      have hc : 0 ≤ 1 - u₂ ^ m := sub_nonneg.mpr (pow_le_one₀ hu₂_nn hu₂)
      nlinarith
    · have hrew : ∀ v v' : ℝ, tensorCoupledOddFormula u₂ v v' m q s =
          u₂ ^ m + (u₂ ^ (q + 1) - u₂ ^ m) * v' ^ m +
          (u₂ ^ q - u₂ ^ (q + 1)) * (v ^ s * v' ^ (m - s)) +
          (1 - u₂ ^ q) * v ^ m := by
        intro v v'; unfold tensorCoupledOddFormula; ring
      rw [hrew v₁ v₁', hrew v₂ v₂']
      have hc1 : 0 ≤ u₂ ^ (q + 1) - u₂ ^ m :=
        sub_nonneg.mpr (pow_le_pow_of_le_one hu₂_nn hu₂ (by omega))
      have hc2 : 0 ≤ u₂ ^ q - u₂ ^ (q + 1) := by
        rw [pow_succ]; nlinarith [pow_nonneg hu₂_nn q]
      have hc3 : 0 ≤ 1 - u₂ ^ q := sub_nonneg.mpr (pow_le_one₀ hu₂_nn hu₂)
      nlinarith
  exact h1.trans h2

/-- `tensorMissBound` is antitone in the collision probability `p ∈ [0, 1]`. -/
theorem tensorMissBound_anti_prob {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (h12 : p₁ ≤ p₂) (hp₂ : p₂ ≤ 1)
    {K m i j : ℕ} (hm : 1 ≤ m) (hj : j ≤ m * m) :
    tensorMissBound p₂ K m i j ≤ tensorMissBound p₁ K m i j := by
  have hp₂_nn : 0 ≤ p₂ := hp₁.trans h12
  have hp₁_le1 : p₁ ≤ 1 := h12.trans hp₂
  have h1m : ∀ k : ℕ, 0 ≤ 1 - p₂ ^ k ∧ 1 - p₂ ^ k ≤ 1 - p₁ ^ k ∧ 1 - p₁ ^ k ≤ 1 := fun k =>
    ⟨sub_nonneg.mpr (pow_le_one₀ hp₂_nn hp₂),
     sub_le_sub_left (pow_le_pow_left₀ hp₁ h12 k) 1,
     sub_le_self 1 (pow_nonneg hp₁ k)⟩
  have hstep : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ k : ℕ, 1 - p ^ k ≤ 1 - p ^ (k + 1) :=
    fun p hp0 hp1 k =>
      sub_le_sub_left (by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hp0 k) hp1) 1
  have hqm : j / m ≤ m := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
    omega
  have hsm : j % m ≤ m := (Nat.mod_lt j (by omega)).le
  have hs_or : j / m = m → j % m = 0 := by
    intro hq
    have hdiv := Nat.div_add_mod j m
    rw [hq] at hdiv
    omega
  unfold tensorMissBound
  dsimp only
  split_ifs
  · exact tensorSingleLevelFormula_mono (h1m _).1 (h1m _).2.2 (h1m _).1 (h1m _).2.2
      (h1m _).2.1 (h1m _).2.1 hsm
  · exact tensorCoupledEvenFormula_mono (h1m _).1 (h1m _).1 (h1m _).2.2 (h1m _).1 (h1m _).2.2
      (h1m _).2.1 (h1m _).2.1 (hstep p₁ hp₁ hp₁_le1 _) (h1m _).2.1 hqm hsm hs_or
  · exact tensorCoupledOddFormula_mono (h1m _).1 (h1m _).2.2 (h1m _).1 (h1m _).1 (h1m _).2.2
      (h1m _).2.1 (h1m _).2.1 (h1m _).2.1 (hstep p₂ hp₂_nn hp₂ _) hqm hsm hs_or

private theorem tensorMissBound_step_j {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {K m i j : ℕ} (hm : 1 ≤ m) (hj : j < m * m) :
    tensorMissBound p K m i (j + 1) ≤ tensorMissBound p K m i j := by
  set q := j / m
  set s := j % m
  have hs_lt : s < m := Nat.mod_lt j (by omega)
  have hq_lt : q < m := Nat.div_lt_of_lt_mul hj
  have h1m : ∀ k : ℕ, 0 ≤ 1 - p ^ k ∧ 1 - p ^ k ≤ 1 := fun k =>
    ⟨sub_nonneg.mpr (pow_le_one₀ hp0 hp1), sub_le_self 1 (pow_nonneg hp0 k)⟩
  have hstep : ∀ k : ℕ, 1 - p ^ k ≤ 1 - p ^ (k + 1) := fun k =>
    sub_le_sub_left (by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hp0 k) hp1) 1
  have hdiv_mod : (s + 1 < m ∧ (j + 1) / m = q ∧ (j + 1) % m = s + 1) ∨
      (s + 1 = m ∧ (j + 1) / m = q + 1 ∧ (j + 1) % m = 0) := by
    have hdm : m * q + s = j := Nat.div_add_mod j m
    by_cases hsm1 : s + 1 < m
    · left
      refine ⟨hsm1, ?_, ?_⟩
      · have h1 : j + 1 = (s + 1) + m * q := by omega
        rw [h1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hsm1, zero_add]
      · have h1 : j + 1 = (s + 1) + m * q := by omega
        rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsm1]
    · right
      have hseq : s + 1 = m := by omega
      refine ⟨hseq, ?_, ?_⟩
      · have h1 : j + 1 = m * (q + 1) := by nlinarith
        rw [h1, Nat.mul_div_cancel_left _ (by omega)]
      · have h1 : j + 1 = m * (q + 1) := by nlinarith
        rw [h1, Nat.mul_mod_right]
  unfold tensorMissBound
  dsimp only
  rcases hdiv_mod with ⟨_, hq1, hs1⟩ | ⟨hsm1, hq1, hs1⟩
  · rw [hq1, hs1]
    split_ifs
    · unfold tensorSingleLevelFormula
      set u := 1 - p ^ leftPrefixLen i
      set v := 1 - p ^ rightPrefixLen i
      have hdiff : (v ^ m + u ^ q * (v ^ (s + 1) - v ^ m) + u ^ (q + 1) * (1 - v ^ (s + 1))) -
          (v ^ m + u ^ q * (v ^ s - v ^ m) + u ^ (q + 1) * (1 - v ^ s)) =
          -(u ^ q * (1 - u) * (v ^ s * (1 - v))) := by
        rw [pow_succ u q, pow_succ v s]; ring
      have hnn : 0 ≤ u ^ q * (1 - u) * (v ^ s * (1 - v)) :=
        mul_nonneg (mul_nonneg (pow_nonneg (h1m _).1 _) (sub_nonneg.mpr (h1m _).2))
          (mul_nonneg (pow_nonneg (h1m _).1 _) (sub_nonneg.mpr (h1m _).2))
      linarith
    · unfold tensorCoupledEvenFormula
      set u := 1 - p ^ leftPrefixLen i
      set u' := 1 - p ^ (leftPrefixLen i + 1)
      set v := 1 - p ^ rightPrefixLen i
      have hsub : m - q = (m - 1 - q) + 1 := by omega
      have hdiff : (v ^ m + (v ^ (s + 1) - v ^ m) * (u ^ q * u' ^ (m - q)) +
            (1 - v ^ (s + 1)) * (u ^ (q + 1) * u' ^ (m - 1 - q))) -
          (v ^ m + (v ^ s - v ^ m) * (u ^ q * u' ^ (m - q)) +
            (1 - v ^ s) * (u ^ (q + 1) * u' ^ (m - 1 - q))) =
          -(v ^ s * (1 - v) * (u ^ q * u' ^ (m - 1 - q) * (u' - u))) := by
        rw [hsub, pow_succ u' (m - 1 - q), pow_succ u q, pow_succ v s]; ring
      have hnn : 0 ≤ v ^ s * (1 - v) * (u ^ q * u' ^ (m - 1 - q) * (u' - u)) :=
        mul_nonneg (mul_nonneg (pow_nonneg (h1m _).1 _) (sub_nonneg.mpr (h1m _).2))
          (mul_nonneg (mul_nonneg (pow_nonneg (h1m _).1 _) (pow_nonneg (h1m _).1 _))
            (sub_nonneg.mpr (hstep _)))
      linarith
    · unfold tensorCoupledOddFormula
      set u := 1 - p ^ leftPrefixLen i
      set v := 1 - p ^ rightPrefixLen i
      set v' := 1 - p ^ (rightPrefixLen i + 1)
      have hsub : m - s = (m - (s + 1)) + 1 := by omega
      have hdiff : (v ^ m + (v ^ (s + 1) * v' ^ (m - (s + 1)) - v ^ m) * u ^ q +
            (v' ^ m - v ^ (s + 1) * v' ^ (m - (s + 1))) * u ^ (q + 1) + (1 - v' ^ m) * u ^ m) -
          (v ^ m + (v ^ s * v' ^ (m - s) - v ^ m) * u ^ q +
            (v' ^ m - v ^ s * v' ^ (m - s)) * u ^ (q + 1) + (1 - v' ^ m) * u ^ m) =
          -(v ^ s * v' ^ (m - (s + 1)) * (v' - v) * (u ^ q * (1 - u))) := by
        rw [hsub, pow_succ v' (m - (s + 1)), pow_succ v s, pow_succ u q]; ring
      have hnn : 0 ≤ v ^ s * v' ^ (m - (s + 1)) * (v' - v) * (u ^ q * (1 - u)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (h1m _).1 _) (pow_nonneg (h1m _).1 _))
          (sub_nonneg.mpr (hstep _)))
          (mul_nonneg (pow_nonneg (h1m _).1 _) (sub_nonneg.mpr (h1m _).2))
      linarith
  · rw [hq1, hs1]
    have hm_eq : m = s + 1 := hsm1.symm
    split_ifs
    · unfold tensorSingleLevelFormula
      set u := 1 - p ^ leftPrefixLen i
      set v := 1 - p ^ rightPrefixLen i
      have hdiff : (v ^ m + u ^ (q + 1) * (v ^ 0 - v ^ m) + u ^ (q + 1 + 1) * (1 - v ^ 0)) -
          (v ^ m + u ^ q * (v ^ s - v ^ m) + u ^ (q + 1) * (1 - v ^ s)) =
          -(u ^ q * (1 - u) * (v ^ s * (1 - v))) := by
        rw [hm_eq, pow_succ u q, pow_succ v s, pow_zero]; ring
      have hnn : 0 ≤ u ^ q * (1 - u) * (v ^ s * (1 - v)) :=
        mul_nonneg (mul_nonneg (pow_nonneg (h1m _).1 _) (sub_nonneg.mpr (h1m _).2))
          (mul_nonneg (pow_nonneg (h1m _).1 _) (sub_nonneg.mpr (h1m _).2))
      linarith
    · unfold tensorCoupledEvenFormula
      set u := 1 - p ^ leftPrefixLen i
      set u' := 1 - p ^ (leftPrefixLen i + 1)
      set v := 1 - p ^ rightPrefixLen i
      have hsub1 : m - (q + 1) = m - 1 - q := by omega
      have hsub2 : m - q = (m - 1 - q) + 1 := by omega
      have hdiff : (v ^ m + (v ^ 0 - v ^ m) * (u ^ (q + 1) * u' ^ (m - (q + 1))) +
            (1 - v ^ 0) * (u ^ (q + 1 + 1) * u' ^ (m - 1 - (q + 1)))) -
          (v ^ m + (v ^ s - v ^ m) * (u ^ q * u' ^ (m - q)) +
            (1 - v ^ s) * (u ^ (q + 1) * u' ^ (m - 1 - q))) =
          -(v ^ s * (1 - v) * (u ^ q * u' ^ (m - 1 - q) * (u' - u))) := by
        rw [hsub1, hsub2, pow_succ u' (m - 1 - q), pow_succ u q, pow_zero, hm_eq, pow_succ v s]
        ring
      have hnn : 0 ≤ v ^ s * (1 - v) * (u ^ q * u' ^ (m - 1 - q) * (u' - u)) :=
        mul_nonneg (mul_nonneg (pow_nonneg (h1m _).1 _) (sub_nonneg.mpr (h1m _).2))
          (mul_nonneg (mul_nonneg (pow_nonneg (h1m _).1 _) (pow_nonneg (h1m _).1 _))
            (sub_nonneg.mpr (hstep _)))
      linarith
    · unfold tensorCoupledOddFormula
      set u := 1 - p ^ leftPrefixLen i
      set v := 1 - p ^ rightPrefixLen i
      set v' := 1 - p ^ (rightPrefixLen i + 1)
      have hms : m - s = 1 := by omega
      have hdiff : (v ^ m + (v ^ 0 * v' ^ (m - 0) - v ^ m) * u ^ (q + 1) +
            (v' ^ m - v ^ 0 * v' ^ (m - 0)) * u ^ (q + 1 + 1) + (1 - v' ^ m) * u ^ m) -
          (v ^ m + (v ^ s * v' ^ (m - s) - v ^ m) * u ^ q +
            (v' ^ m - v ^ s * v' ^ (m - s)) * u ^ (q + 1) + (1 - v' ^ m) * u ^ m) =
          -(v ^ s * (v' - v) * (u ^ q * (1 - u))) := by
        rw [hms, Nat.sub_zero, pow_zero, pow_one, one_mul, pow_succ u q, hm_eq, pow_succ v s]
        ring
      have hnn : 0 ≤ v ^ s * (v' - v) * (u ^ q * (1 - u)) :=
        mul_nonneg (mul_nonneg (pow_nonneg (h1m _).1 _) (sub_nonneg.mpr (hstep _)))
          (mul_nonneg (pow_nonneg (h1m _).1 _) (sub_nonneg.mpr (h1m _).2))
      linarith

private theorem tensorMissBound_anti_j {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {K m i j₁ j₂ : ℕ} (hm : 1 ≤ m) (h12 : j₁ ≤ j₂) (hj₂ : j₂ ≤ m * m) :
    tensorMissBound p K m i j₂ ≤ tensorMissBound p K m i j₁ := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h12
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep := tensorMissBound_step_j hp0 hp1 hm (K := K) (i := i) (j := j₁ + t) (by omega)
    exact hstep.trans (ih (by omega) (by omega))

private theorem tensorMissBound_zero_eq_succ_full (p : ℝ) {K m i : ℕ} (hm : 1 ≤ m) (hi : i < K) :
    tensorMissBound p K m i 0 = tensorMissBound p K m (i + 1) (m * m) := by
  have hm0 : 0 < m := by omega
  have hq_full : (m * m) / m = m := Nat.mul_div_cancel m hm0
  have hs_full : (m * m) % m = 0 := Nat.mul_mod_left m m
  have hi_ne : i ≠ K := by omega
  have hfull_val : ∀ k : ℕ, tensorMissBound p K m k (m * m) =
      (1 - p ^ rightPrefixLen k) ^ m +
        (1 - p ^ leftPrefixLen k) ^ m * (1 - (1 - p ^ rightPrefixLen k) ^ m) := by
    intro k
    unfold tensorMissBound
    dsimp only
    rw [hq_full, hs_full]
    split_ifs
    · unfold tensorSingleLevelFormula; simp
    · unfold tensorCoupledEvenFormula; simp; ring
    · unfold tensorCoupledOddFormula; simp; ring
  rw [hfull_val (i + 1)]
  unfold tensorMissBound
  dsimp only
  rw [Nat.zero_div, Nat.zero_mod, ite_eq_right hi_ne]
  by_cases hev : Even i
  · rw [ite_eq_left hev]
    unfold tensorCoupledEvenFormula
    rw [← leftPrefixLen_succ_even hev, ← rightPrefixLen_succ_even hev]
    simp; ring
  · rw [ite_eq_right hev]
    unfold tensorCoupledOddFormula
    rw [← leftPrefixLen_succ_odd hev, ← rightPrefixLen_succ_odd hev]
    simp; ring

/-- `tensorMissBound` is non-increasing along Algorithm 1's iteration order `IterLE`. -/
theorem tensorMissBound_anti_iter {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {K m i₁ j₁ i₂ j₂ : ℕ} (hm : 1 ≤ m) (hi₁ : i₁ ≤ K) (hj₁ : j₁ ≤ m * m) (hj₂ : j₂ ≤ m * m)
    (hle : IterLE i₁ j₁ i₂ j₂) :
    tensorMissBound p K m i₂ j₂ ≤ tensorMissBound p K m i₁ j₁ := by
  rcases iterLE_iff.mp hle with hlt | ⟨rfl, hj⟩
  · have hfull_mono : ∀ t : ℕ, ∀ a : ℕ, a + t ≤ K →
        tensorMissBound p K m a (m * m) ≤ tensorMissBound p K m (a + t) (m * m) := by
      intro t
      induction t with
      | zero => intro a _; simp
      | succ t ih =>
        intro a ha
        have hstep : tensorMissBound p K m a (m * m) ≤ tensorMissBound p K m (a + 1) (m * m) := by
          rw [← tensorMissBound_zero_eq_succ_full p hm (by omega)]
          exact tensorMissBound_anti_j hp0 hp1 hm (Nat.zero_le _) le_rfl
        have hrest := ih (a + 1) (by omega)
        have heq : a + 1 + t = a + (t + 1) := by omega
        rw [heq] at hrest
        exact hstep.trans hrest
    have h1 : tensorMissBound p K m i₂ j₂ ≤ tensorMissBound p K m i₂ 0 :=
      tensorMissBound_anti_j hp0 hp1 hm (Nat.zero_le _) hj₂
    have h2 : tensorMissBound p K m i₂ 0 = tensorMissBound p K m (i₂ + 1) (m * m) :=
      tensorMissBound_zero_eq_succ_full p hm (by omega)
    have h3 : tensorMissBound p K m (i₂ + 1) (m * m) ≤ tensorMissBound p K m i₁ (m * m) := by
      have := hfull_mono (i₁ - (i₂ + 1)) (i₂ + 1) (by omega)
      rwa [show i₂ + 1 + (i₁ - (i₂ + 1)) = i₁ by omega] at this
    have h4 : tensorMissBound p K m i₁ (m * m) ≤ tensorMissBound p K m i₁ j₁ :=
      tensorMissBound_anti_j hp0 hp1 hm hj₁ le_rfl
    exact h1.trans (h2.le.trans (h3.trans h4))
  · exact tensorMissBound_anti_j hp0 hp1 hm hj hj₂

/-! ### Semantic Evaluation Lemmas for `paperTensorBound` and `tensorMissBound` -/

/-- Evaluation of `paperTensorBound` at the top level `i = K`. -/
theorem paperTensorBound_top (p : ℝ) (K m j : ℕ) :
    paperTensorBound p K m K j =
      (1 - p ^ ((K + 1) / 2)) ^ (j / m) * (1 - p ^ (K / 2)) ^ (j % m) := by
  simp [paperTensorBound, paperPt]

/-- Evaluation of `paperTensorBound` when `i ≠ K`. -/
theorem paperTensorBound_of_ne (p : ℝ) {K m i j : ℕ} (hi : i ≠ K) :
    paperTensorBound p K m i j =
      ((1 - p ^ ((i + 1) / 2)) ^ (j / m) * (1 - p ^ (i / 2)) ^ (j % m)) *
      ((1 - p ^ ((i + 1 + 1) / 2)) ^ ((m * m - j) / m) *
        (1 - p ^ ((i + 1) / 2)) ^ ((m * m - j) % m)) := by
  simp [paperTensorBound, paperPt, hi]

/-- Evaluation of `tensorMissBound` at the top level `i = K`. -/
theorem tensorMissBound_top (p : ℝ) (K m j : ℕ) :
    tensorMissBound p K m K j =
      (1 - p ^ (K / 2)) ^ m +
      (1 - p ^ ((K + 1) / 2)) ^ (j / m) *
        ((1 - p ^ (K / 2)) ^ (j % m) - (1 - p ^ (K / 2)) ^ m) +
      (1 - p ^ ((K + 1) / 2)) ^ (j / m + 1) * (1 - (1 - p ^ (K / 2)) ^ (j % m)) := by
  simp [tensorMissBound, tensorSingleLevelFormula, leftPrefixLen, rightPrefixLen]

/-- Evaluation of `tensorMissBound` at an odd level `i ≠ K`. -/
theorem tensorMissBound_of_ne_odd (p : ℝ) {K m i j : ℕ} (hi : i ≠ K) (hodd : ¬ Even i) :
    tensorMissBound p K m i j =
      (1 - p ^ (i / 2)) ^ m +
      ((1 - p ^ (i / 2)) ^ (j % m) * (1 - p ^ (i / 2 + 1)) ^ (m - j % m) -
        (1 - p ^ (i / 2)) ^ m) * (1 - p ^ ((i + 1) / 2)) ^ (j / m) +
      ((1 - p ^ (i / 2 + 1)) ^ m -
        (1 - p ^ (i / 2)) ^ (j % m) * (1 - p ^ (i / 2 + 1)) ^ (m - j % m)) *
        (1 - p ^ ((i + 1) / 2)) ^ (j / m + 1) +
      (1 - (1 - p ^ (i / 2 + 1)) ^ m) * (1 - p ^ ((i + 1) / 2)) ^ m := by
  simp [tensorMissBound, tensorCoupledOddFormula, leftPrefixLen, rightPrefixLen, hi, hodd]

end Papers.arxiv_2502_14446
