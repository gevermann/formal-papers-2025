module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fred J. Hickernell, Nathan Kirk, Aleksei G.
   Sorokin, "Quasi-Monte Carlo Methods: What, Why, and How?", arXiv:2502.03644,
   https://arxiv.org/abs/2502.03644. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_03644.Lattice

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Digitwise XOR and Dyadic Cell Arithmetic

Formalization of the base-$2$ digitwise exclusive-or operation $\oplus$ on $[0, 1)$ and $[0, 1)^d$
used in Section 3.2 ("Digital Sequences") and Section 4 ("Randomization") of Fred J. Hickernell,
Nathan Kirk, and Aleksei G. Sorokin, *Quasi-Monte Carlo Methods: What, Why, and How?*
(`arXiv:2502.03644`).

## Main declarations

* `binaryDigitXor`, `binaryDigitXorVec`: binary digitwise addition modulo $2$ ($x \oplus y$) on
  $\mathbb{R}$ and $\mathbb{R}^d$.
* `IsDyadicBounded`, `isDyadicBounded_iff_exists_lt_pow`: finite binary-digit precision predicate.
* `binaryDigitXor_eq_affine_on_cell`, `binaryDigitXor_eq_floor_xor`,
  `realDigit_binaryDigitXor_of_isDyadicBounded`, `binaryDigitXor_mem_cell_iff`,
  `binaryDigitXor_assoc`, `binaryDigitXor_cancel_left`,
  `binaryDigitXor_three_eighths_three_quarters`: cellwise translation, digit recovery, group laws,
  and the example $3/8 \oplus 3/4 = 5/8$.
* `tsum_realDigit_two`, `eq_of_realDigit_two_eq`, `mem_dyadicCell_iff_realDigit`: base-$2$
  fractional digit expansion and dyadic cell characterization.

## Source correspondence

`HickernellMCQMC2024_QMCTutorialarxiv.tex` (`arXiv:2502.03644`):
* `\label{sec:digital}` (base-$2$ digitwise XOR $\oplus$ and example $3/8 \oplus 3/4 = 5/8$):
  `binaryDigitXor`, `binaryDigitXorVec`, `IsDyadicBounded`, `binaryDigitXor_eq_affine_on_cell`,
  `binaryDigitXor_mem_cell_iff`, `realDigit_binaryDigitXor_of_isDyadicBounded`,
  `binaryDigitXor_assoc`, `binaryDigitXor_cancel_left`,
  `binaryDigitXor_three_eighths_three_quarters`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open NumberTheory.Discrepancy QMC PaperLib

namespace Papers.arxiv_2502_03644

lemma digit_two_eq_testBit_toNat (n r : ℕ) : digit 2 n r = (Nat.testBit n r).toNat := by
  rw [digit_def, ← Nat.shiftRight_eq_div_pow, Nat.testBit, Nat.and_comm 1, Nat.and_one_is_mod]
  have hmod : (n >>> r) % 2 < 2 := Nat.mod_lt _ (by omega)
  interval_cases (n >>> r) % 2 <;> simp

lemma digit_two_xor (a b r : ℕ) :
    digit 2 (a ^^^ b) r = (digit 2 a r + digit 2 b r) % 2 := by
  rw [digit_two_eq_testBit_toNat, digit_two_eq_testBit_toNat, digit_two_eq_testBit_toNat,
    Nat.testBit_xor]; cases Nat.testBit a r <;> cases Nat.testBit b r <;> rfl

lemma digit_two_two_pow (m r : ℕ) : digit 2 (2 ^ m) r = if r = m then 1 else 0 := by
  have hmul := digit_mul_pow (b := 2) (q := 1) (m := m) (j := r) (by omega)
  rw [one_mul] at hmul; rw [hmul]
  by_cases hlt : r < m
  · simp [hlt, hlt.ne]
  · by_cases heq : r = m
    · subst heq; simp [digit_def]
    · have hgt : 1 < 2 ^ (r - m) := by
        have hr : 0 < r - m := by omega
        exact (rfl : 1 = 2 ^ 0).trans_lt (Nat.pow_lt_pow_right (by omega) hr)
      simp [hlt, heq, digit_eq_zero_of_lt hgt]

lemma summable_two_adic (ξ : ℕ → ℕ) (hξ : ∀ a, ξ a < 2) :
    Summable fun a : ℕ ↦ (ξ a : ℝ) / (2 : ℝ) ^ (a + 1) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun a ↦ ?_)
    (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  have hle : (ξ a : ℝ) ≤ 1 := by exact_mod_cast Nat.le_sub_one_of_lt (hξ a)
  calc (ξ a : ℝ) / (2 : ℝ) ^ (a + 1) ≤ 1 / (2 : ℝ) ^ (a + 1) := by gcongr
    _ ≤ (1 / 2 : ℝ) ^ a := by
        rw [one_div_pow, pow_succ]; gcongr; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) a]

private lemma floor_mul_two_succ {y : ℝ} (hy : 0 ≤ y) (a : ℕ) :
    ⌊y * (2 : ℝ) ^ (a + 1)⌋₊ = 2 * ⌊y * (2 : ℝ) ^ a⌋₊ + realDigit 2 y a := by
  set nA := ⌊y * (2 : ℝ) ^ a⌋₊; set nA1 := ⌊y * (2 : ℝ) ^ (a + 1)⌋₊
  have hlow : 2 * nA ≤ nA1 := Nat.le_floor <| by
    push_cast; rw [pow_succ]; nlinarith [Nat.floor_le (a := y * (2 : ℝ) ^ a) (by positivity)]
  have hhigh : nA1 < 2 * (nA + 1) := (Nat.floor_lt (by positivity)).mpr <| by
    push_cast; rw [pow_succ]; nlinarith [Nat.lt_floor_add_one (y * (2 : ℝ) ^ a)]
  have hdiv : nA1 / 2 = nA := by omega
  have hdm := Nat.div_add_mod nA1 2; rw [hdiv] at hdm; rw [realDigit_def]; exact hdm.symm

private lemma sum_realDigit_two_range {y : ℝ} (hy : 0 ≤ y) :
    ∀ M : ℕ, ∑ a ∈ Finset.range M, (realDigit 2 y a : ℝ) / (2 : ℝ) ^ (a + 1) =
      (⌊y * (2 : ℝ) ^ M⌋₊ : ℝ) / (2 : ℝ) ^ M - (⌊y⌋₊ : ℝ)
  | 0 => by simp
  | M + 1 => by
    rw [Finset.sum_range_succ, sum_realDigit_two_range hy M, floor_mul_two_succ hy M]
    push_cast; rw [pow_succ]; field_simp; ring

private lemma sum_realDigit_two_range_of_mem_Ico {y : ℝ} (hy : y ∈ Set.Ico (0 : ℝ) 1) (M : ℕ) :
    ∑ a ∈ Finset.range M, (realDigit 2 y a : ℝ) / (2 : ℝ) ^ (a + 1) =
      (⌊y * (2 : ℝ) ^ M⌋₊ : ℝ) / (2 : ℝ) ^ M := by
  rw [sum_realDigit_two_range hy.1 M, Nat.floor_eq_zero.mpr hy.2, Nat.cast_zero, sub_zero]

/-- Base-$2$ fractional expansion $\sum_{a=0}^\infty \mathrm{realDigit}_2(y, a) 2^{-(a+1)} = y$
for $y \in [0, 1)$. -/
theorem tsum_realDigit_two {y : ℝ} (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    ∑' a : ℕ, (realDigit 2 y a : ℝ) / (2 : ℝ) ^ (a + 1) = y := by
  have hy0 : 0 ≤ y := hy.1
  refine HasSum.tsum_eq <| (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity) y).mpr ?_
  simp_rw [sum_realDigit_two_range_of_mem_Ico hy]
  have hlo : Filter.Tendsto (fun M : ℕ ↦ y - (1 / 2 : ℝ) ^ M) Filter.atTop (nhds y) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
    (fun M ↦ ?_) (fun _ ↦ (div_le_iff₀ (by positivity)).mpr (Nat.floor_le (by positivity)))
  rw [one_div_pow, le_div_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
  linarith [(Nat.lt_floor_add_one (y * (2 : ℝ) ^ M)).le]

/-- Two points in $[0, 1)$ with identical base-$2$ fractional digits are equal. -/
theorem eq_of_realDigit_two_eq {x y : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hy : y ∈ Set.Ico (0 : ℝ) 1) (h : ∀ a, realDigit 2 x a = realDigit 2 y a) : x = y := by
  rw [← tsum_realDigit_two hx, ← tsum_realDigit_two hy]; exact tsum_congr fun a ↦ by rw [h a]

private lemma sum_reversed_digit_two {M c : ℕ} (hc : c < 2 ^ M) :
    ∑ a ∈ Finset.range M, (digit 2 c (M - 1 - a) : ℝ) / (2 : ℝ) ^ (a + 1) =
      (c : ℝ) / (2 : ℝ) ^ M := by
  have hcongr : ∀ a ∈ Finset.range M, (digit 2 c (M - 1 - a) : ℝ) / (2 : ℝ) ^ (a + 1) =
      (digit 2 (digitRev 2 M c) a : ℝ) / (2 : ℝ) ^ (a + 1) := fun a ha ↦ by
    rw [digit_digitRev (b := 2) (by omega) (Finset.mem_range.mp ha)]
  have hlt := digitRev_lt_pow (b := 2) (by omega) M c
  have hrad := radicalInverse_eq_sum_digit (b := 2) (by omega) hlt
  have hdiv := radicalInverse_eq_digitRev_div (b := 2) (by omega) hlt
  simp only [Nat.cast_ofNat] at hrad hdiv
  rw [Finset.sum_congr rfl hcongr, ← hrad, hdiv, digitRev_involutive (b := 2) (by omega) hc]

lemma mem_floor_cell (M : ℕ) {y : ℝ} (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    ⌊y * (2 : ℝ) ^ M⌋₊ < 2 ^ M ∧ y ∈ Set.Ico ((⌊y * (2 : ℝ) ^ M⌋₊ : ℝ) / (2 : ℝ) ^ M)
      (((⌊y * (2 : ℝ) ^ M⌋₊ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M) := by
  have hy0 : 0 ≤ y := hy.1
  refine ⟨(Nat.floor_lt (by positivity)).mpr ?_,
    (div_le_iff₀ (by positivity)).mpr (Nat.floor_le (by positivity)),
    by rw [lt_div_iff₀ (by positivity), Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _⟩
  calc y * (2 : ℝ) ^ M < 1 * (2 : ℝ) ^ M := mul_lt_mul_of_pos_right hy.2 (by positivity)
    _ = ((2 ^ M : ℕ) : ℝ) := by push_cast; ring

/-- Membership in a dyadic interval $[A / 2^K, (A + 1) / 2^K)$ is equivalent to matching the
first $K$ base-$2$ fractional digits with the bits of $A$. -/
theorem mem_dyadicCell_iff_realDigit {K A : ℕ} (hA : A < 2 ^ K) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    x ∈ Set.Ico ((A : ℝ) / (2 : ℝ) ^ K) (((A + 1 : ℕ) : ℝ) / (2 : ℝ) ^ K) ↔
      ∀ ℓ < K, realDigit 2 x ℓ = digit 2 A (K - 1 - ℓ) := by
  refine ⟨fun h ℓ hℓ ↦ realDigit_of_mem_cell (b := 2) (by omega) hℓ h.1 h.2, fun hdig ↦ ?_⟩
  obtain ⟨hc_lt, hx_cell⟩ := mem_floor_cell K hx; set c := ⌊x * (2 : ℝ) ^ K⌋₊
  have hcA : c = A := nat_eq_of_digit_eq (b := 2) (by omega) fun r ↦ by
    by_cases hr : r < K
    · have h1 := realDigit_of_mem_cell (b := 2) (by omega) (show K - 1 - r < K by omega)
        hx_cell.1 hx_cell.2
      have h2 := hdig (K - 1 - r) (by omega)
      rw [show K - 1 - (K - 1 - r) = r by omega] at h1 h2; exact h1.symm.trans h2
    · push Not at hr
      rw [digit_eq_zero_of_lt (hc_lt.trans_le (Nat.pow_le_pow_right (by omega) hr)),
        digit_eq_zero_of_lt (hA.trans_le (Nat.pow_le_pow_right (by omega) hr))]
  rwa [← hcA]

/-- Binary digitwise addition modulo $2$ ($x \oplus y$) on $[0, 1)$. -/
noncomputable def binaryDigitXor (x y : ℝ) : ℝ :=
  ∑' a : ℕ, (((realDigit 2 x a + realDigit 2 y a) % 2 : ℕ) : ℝ) / (2 : ℝ) ^ (a + 1)

lemma binaryDigitXor_def (x y : ℝ) : binaryDigitXor x y =
    ∑' a : ℕ, (((realDigit 2 x a + realDigit 2 y a) % 2 : ℕ) : ℝ) / (2 : ℝ) ^ (a + 1) := by rfl

/-- Coordinatewise binary digitwise addition modulo $2$ ($\boldsymbol{x} \oplus \boldsymbol{y}$). -/
noncomputable def binaryDigitXorVec {d : ℕ} (x y : Fin d → ℝ) : Fin d → ℝ :=
  fun j ↦ binaryDigitXor (x j) (y j)

lemma binaryDigitXorVec_def {d : ℕ} (x y : Fin d → ℝ) :
    binaryDigitXorVec x y = fun j ↦ binaryDigitXor (x j) (y j) := by rfl

@[simp, grind =] lemma binaryDigitXorVec_apply {d : ℕ} (x y : Fin d → ℝ) (j : Fin d) :
    binaryDigitXorVec x y j = binaryDigitXor (x j) (y j) := by rfl

/-- Predicate stating that $x \in [0, 1)$ has all base-$2$ digits beyond depth $M$ equal to $0$. -/
def IsDyadicBounded (M : ℕ) (x : ℝ) : Prop := x ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ a ≥ M, realDigit 2 x a = 0

@[simp, grind =] lemma isDyadicBounded_iff {M : ℕ} {x : ℝ} :
    IsDyadicBounded M x ↔ x ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ a ≥ M, realDigit 2 x a = 0 := by rfl

lemma IsDyadicBounded.mono {M M' : ℕ} (hMM' : M ≤ M') {x : ℝ} (hx : IsDyadicBounded M x) :
    IsDyadicBounded M' x := ⟨hx.1, fun a ha ↦ hx.2 a (hMM'.trans ha)⟩

lemma isDyadicBounded_zero (M : ℕ) : IsDyadicBounded M 0 :=
  ⟨⟨le_rfl, zero_lt_one⟩, fun a _ ↦ realDigit_zero 2 a⟩

lemma isDyadicBounded_div_two_pow {M c : ℕ} (hc : c < 2 ^ M) :
    IsDyadicBounded M ((c : ℝ) / (2 : ℝ) ^ M) := by
  refine ⟨⟨by positivity, (div_lt_one (by positivity)).mpr (by exact_mod_cast hc)⟩, fun a ha ↦ ?_⟩
  have hmul : (c : ℝ) / (2 : ℝ) ^ M * (2 : ℝ) ^ (a + 1) = ((c * 2 ^ (a + 1 - M) : ℕ) : ℝ) := by
    push_cast; rw [div_mul_eq_mul_div, div_eq_iff (by positivity), mul_assoc, ← pow_add,
      show a + 1 - M + M = a + 1 by omega]
  have hdvd : 2 ∣ c * 2 ^ (a + 1 - M) := dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) c
  rw [realDigit_def]
  simp only [Nat.cast_ofNat, hmul, Nat.floor_natCast, Nat.mod_eq_zero_of_dvd hdvd]

private lemma eq_floor_div_of_isDyadicBounded {M : ℕ} {x : ℝ} (hx : IsDyadicBounded M x) :
    x = (⌊x * (2 : ℝ) ^ M⌋₊ : ℝ) / (2 : ℝ) ^ M := by
  conv_lhs => rw [← tsum_realDigit_two hx.1]
  rw [← sum_realDigit_two_range_of_mem_Ico hx.1 M]; refine tsum_eq_sum fun a ha ↦ ?_
  rw [Finset.mem_range, not_lt] at ha; simp [hx.2 a ha]

/-- `IsDyadicBounded M x` holds if and only if $x = c / 2^M$ for some natural number $c < 2^M$. -/
theorem isDyadicBounded_iff_exists_lt_pow {M : ℕ} {x : ℝ} :
    IsDyadicBounded M x ↔ ∃ c : ℕ, c < 2 ^ M ∧ x = (c : ℝ) / (2 : ℝ) ^ M :=
  ⟨fun hx ↦ ⟨⌊x * (2 : ℝ) ^ M⌋₊, (mem_floor_cell M hx.1).1, eq_floor_div_of_isDyadicBounded hx⟩,
    fun ⟨_, hc, h⟩ ↦ h ▸ isDyadicBounded_div_two_pow hc⟩

/-- Affine-on-dyadic-cells formula: for $c_x, c_y < 2^M$ and $y \in [c_y / 2^M, (c_y + 1) / 2^M)$,
digitwise XOR with $c_x / 2^M$ translates $y$ by $((c_x \oplus c_y) - c_y) / 2^M$. -/
theorem binaryDigitXor_eq_affine_on_cell {M c_x c_y : ℕ} (hcx : c_x < 2 ^ M) (hcy : c_y < 2 ^ M)
    {y : ℝ} (hy : y ∈ Set.Ico ((c_y : ℝ) / (2 : ℝ) ^ M) (((c_y + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M)) :
    binaryDigitXor ((c_x : ℝ) / (2 : ℝ) ^ M) y =
      ((c_x ^^^ c_y : ℕ) : ℝ) / (2 : ℝ) ^ M + (y - (c_y : ℝ) / (2 : ℝ) ^ M) := by
  set x : ℝ := (c_x : ℝ) / (2 : ℝ) ^ M
  have hx_bdd : IsDyadicBounded M x := isDyadicBounded_div_two_pow hcx
  have hx_cell : x ∈ Set.Ico ((c_x : ℝ) / (2 : ℝ) ^ M) (((c_x + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M) :=
    ⟨le_rfl, by dsimp [x]; gcongr; exact_mod_cast Nat.lt_succ_self c_x⟩
  have hy_Ico : y ∈ Set.Ico (0 : ℝ) 1 := ⟨le_trans (by positivity) hy.1,
    hy.2.trans_le ((div_le_one (by positivity)).mpr (by exact_mod_cast hcy))⟩
  have hy0 : 0 ≤ y := hy_Ico.1
  let f : ℕ → ℝ := fun a ↦ (((realDigit 2 x a + realDigit 2 y a) % 2 : ℕ) : ℝ) / (2 : ℝ) ^ (a + 1)
  let g : ℕ → ℝ := fun a ↦ (realDigit 2 y a : ℝ) / (2 : ℝ) ^ (a + 1)
  have hf_sum : Summable f := summable_two_adic _ fun _ ↦ Nat.mod_lt _ (by omega)
  have hg_sum : Summable g := summable_two_adic _ fun _ ↦ realDigit_lt (by omega) _ _
  rw [binaryDigitXor_def, ← hf_sum.sum_add_tsum_nat_add M]
  have hhead : ∑ a ∈ Finset.range M, f a = ((c_x ^^^ c_y : ℕ) : ℝ) / (2 : ℝ) ^ M := by
    have hcongr : ∀ a ∈ Finset.range M,
        f a = (digit 2 (c_x ^^^ c_y) (M - 1 - a) : ℝ) / (2 : ℝ) ^ (a + 1) := fun a ha ↦ by
      rw [Finset.mem_range] at ha; dsimp [f]
      rw [realDigit_of_mem_cell (b := 2) (by omega) ha hx_cell.1 hx_cell.2,
        realDigit_of_mem_cell (b := 2) (by omega) ha hy.1 hy.2, ← digit_two_xor]
    rw [Finset.sum_congr rfl hcongr, sum_reversed_digit_two (Nat.xor_lt_two_pow hcx hcy)]
  have htail : ∑' a : ℕ, f (a + M) = y - (c_y : ℝ) / (2 : ℝ) ^ M := by
    have htail_eq : (fun a : ℕ ↦ f (a + M)) = (fun a : ℕ ↦ g (a + M)) := by
      ext a; dsimp [f, g]; rw [hx_bdd.2 (a + M) (by omega), zero_add,
        Nat.mod_eq_of_lt (realDigit_lt (by omega) y (a + M))]
    have hfl_cy : ⌊y * (2 : ℝ) ^ M⌋₊ = c_y := (Nat.floor_eq_iff (by positivity)).mpr
      ⟨(div_le_iff₀ (by positivity)).mp hy.1,
        by simpa [Nat.cast_add, Nat.cast_one] using (lt_div_iff₀ (by positivity)).mp hy.2⟩
    have hg_split := hg_sum.sum_add_tsum_nat_add M
    rw [tsum_realDigit_two hy_Ico, sum_realDigit_two_range_of_mem_Ico hy_Ico M, hfl_cy] at hg_split
    rw [htail_eq]; linarith
  rw [hhead, htail]

/-- Decomposition of `binaryDigitXor x y` at depth $M$ when `IsDyadicBounded M x` and
$y \in [0, 1)$. -/
theorem binaryDigitXor_eq_floor_xor {M : ℕ} {x y : ℝ}
    (hx : IsDyadicBounded M x) (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    binaryDigitXor x y =
      (((⌊x * (2 : ℝ) ^ M⌋₊ ^^^ ⌊y * (2 : ℝ) ^ M⌋₊ : ℕ)) : ℝ) / (2 : ℝ) ^ M +
        (y - (⌊y * (2 : ℝ) ^ M⌋₊ : ℝ) / (2 : ℝ) ^ M) := by
  obtain ⟨hcx_lt, _⟩ := mem_floor_cell M hx.1; obtain ⟨hcy_lt, hy_cell⟩ := mem_floor_cell M hy
  conv_lhs => rw [eq_floor_div_of_isDyadicBounded hx]
  exact binaryDigitXor_eq_affine_on_cell hcx_lt hcy_lt hy_cell

private lemma binaryDigitXor_mem_floor_xor_cell {M : ℕ} {x y : ℝ}
    (hx : IsDyadicBounded M x) (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    binaryDigitXor x y ∈
      Set.Ico ((((⌊x * (2 : ℝ) ^ M⌋₊ ^^^ ⌊y * (2 : ℝ) ^ M⌋₊ : ℕ)) : ℝ) / (2 : ℝ) ^ M)
        (((((⌊x * (2 : ℝ) ^ M⌋₊ ^^^ ⌊y * (2 : ℝ) ^ M⌋₊) + 1 : ℕ)) : ℝ) / (2 : ℝ) ^ M) := by
  rw [binaryDigitXor_eq_floor_xor hx hy]; obtain ⟨_, hy_cell⟩ := mem_floor_cell M hy
  refine ⟨by linarith [hy_cell.1], ?_⟩
  have h2 : y < ((⌊y * (2 : ℝ) ^ M⌋₊ : ℝ) + 1) / (2 : ℝ) ^ M := by
    simpa [Nat.cast_add, Nat.cast_one] using hy_cell.2
  rw [Nat.cast_add, Nat.cast_one, add_div]; rw [add_div] at h2; linarith

lemma binaryDigitXor_comm (x y : ℝ) : binaryDigitXor x y = binaryDigitXor y x := by
  simp only [binaryDigitXor_def, add_comm]

@[simp, grind =] lemma binaryDigitXor_self (x : ℝ) : binaryDigitXor x x = 0 := by
  rw [binaryDigitXor_def]
  have hzero : ∀ a : ℕ, (realDigit 2 x a + realDigit 2 x a) % 2 = 0 := fun _ ↦ by omega
  simp [hzero]

/-- If `IsDyadicBounded M x` and $y \in [0, 1)$, then `binaryDigitXor x y ∈ [0, 1)`. -/
theorem binaryDigitXor_mem_Ico_of_isDyadicBounded {M : ℕ} {x y : ℝ}
    (hx : IsDyadicBounded M x) (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    binaryDigitXor x y ∈ Set.Ico (0 : ℝ) 1 := by
  have hcell := binaryDigitXor_mem_floor_xor_cell hx hy
  have hxor_lt := Nat.xor_lt_two_pow (mem_floor_cell M hx.1).1 (mem_floor_cell M hy).1
  exact ⟨le_trans (by positivity) hcell.1,
    hcell.2.trans_le ((div_le_one (by positivity)).mpr (by exact_mod_cast hxor_lt))⟩

lemma binaryDigitXor_zero_left {y : ℝ} (hy : y ∈ Set.Ico (0 : ℝ) 1) : binaryDigitXor 0 y = y := by
  have h := binaryDigitXor_eq_floor_xor (isDyadicBounded_zero 0) hy
  simp only [zero_mul, Nat.floor_zero, Nat.zero_xor, pow_zero, div_one] at h; linarith

lemma binaryDigitXor_zero_right {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    binaryDigitXor x 0 = x := by rw [binaryDigitXor_comm, binaryDigitXor_zero_left hx]

/-- Exact base-$2$ digit recovery `realDigit 2 (binaryDigitXor x y) a =
(realDigit 2 x a + realDigit 2 y a) % 2` whenever `IsDyadicBounded M x` and $y \in [0, 1)$. -/
theorem realDigit_binaryDigitXor_of_isDyadicBounded {M : ℕ} {x y : ℝ}
    (hx : IsDyadicBounded M x) (hy : y ∈ Set.Ico (0 : ℝ) 1) (a : ℕ) :
    realDigit 2 (binaryDigitXor x y) a = (realDigit 2 x a + realDigit 2 y a) % 2 := by
  obtain ⟨_, hx_cell⟩ := mem_floor_cell M hx.1; obtain ⟨_, hy_cell⟩ := mem_floor_cell M hy
  have hz_cell := binaryDigitXor_mem_floor_xor_cell hx hy
  by_cases ha : a < M
  · rw [realDigit_of_mem_cell (b := 2) (by omega) ha hz_cell.1 hz_cell.2,
      realDigit_of_mem_cell (b := 2) (by omega) ha hx_cell.1 hx_cell.2,
      realDigit_of_mem_cell (b := 2) (by omega) ha hy_cell.1 hy_cell.2, digit_two_xor]
  · push Not at ha; have hy0 : 0 ≤ y := hy.1
    set c_x := ⌊x * (2 : ℝ) ^ M⌋₊; set c_y := ⌊y * (2 : ℝ) ^ M⌋₊; set z := binaryDigitXor x y
    have hz_nonneg : 0 ≤ z := (binaryDigitXor_mem_Ico_of_isDyadicBounded hx hy).1
    let m : ℤ := ((c_x ^^^ c_y : ℤ) - (c_y : ℤ)) * (2 : ℤ) ^ (a - M)
    have hz_eq : z = ((c_x ^^^ c_y : ℕ) : ℝ) / (2 : ℝ) ^ M + (y - (c_y : ℝ) / (2 : ℝ) ^ M) :=
      binaryDigitXor_eq_floor_xor hx hy
    have hmul : z * (2 : ℝ) ^ (a + 1) = y * (2 : ℝ) ^ (a + 1) + ((2 * m : ℤ) : ℝ) := by
      have hpow : (2 : ℝ) ^ (a + 1) = (2 : ℝ) ^ M * (2 * (2 : ℝ) ^ (a - M)) := by
        rw [show (2 : ℝ) * (2 : ℝ) ^ (a - M) = (2 : ℝ) ^ (a - M + 1) by rw [pow_succ'],
          ← pow_add, show M + (a - M + 1) = a + 1 by omega]
      rw [hz_eq, hpow]; push_cast [m]; field_simp; ring
    have hfl_int :
        (⌊z * (2 : ℝ) ^ (a + 1)⌋₊ : ℤ) = (⌊y * (2 : ℝ) ^ (a + 1)⌋₊ : ℤ) + 2 * m := by
      rw [Int.natCast_floor_eq_floor (by positivity), Int.natCast_floor_eq_floor (by positivity),
        hmul, Int.floor_add_intCast]
    have hmod : ⌊z * (2 : ℝ) ^ (a + 1)⌋₊ % 2 = ⌊y * (2 : ℝ) ^ (a + 1)⌋₊ % 2 := by
      exact_mod_cast (show ((⌊z * (2 : ℝ) ^ (a + 1)⌋₊ % 2 : ℕ) : ℤ) =
        ((⌊y * (2 : ℝ) ^ (a + 1)⌋₊ % 2 : ℕ) : ℤ) by
          push_cast; rw [hfl_int, Int.add_mul_emod_self_left])
    rw [hx.2 a ha, zero_add, Nat.mod_eq_of_lt (realDigit_lt (by omega) y a),
      realDigit_def, realDigit_def]; simpa using hmod

lemma isDyadicBounded_binaryDigitXor {M : ℕ} {x y : ℝ}
    (hx : IsDyadicBounded M x) (hy : IsDyadicBounded M y) :
    IsDyadicBounded M (binaryDigitXor x y) :=
  ⟨binaryDigitXor_mem_Ico_of_isDyadicBounded hx hy.1, fun a ha ↦ by
    rw [realDigit_binaryDigitXor_of_isDyadicBounded hx hy.1 a, hx.2 a ha, hy.2 a ha]⟩

/-- Dyadic-cell permutation identity: for $c_x < 2^M$, any $c \in \mathbb{N}$, and $y \in [0, 1)$,
$(c_x / 2^M) \oplus y \in [c / 2^M, (c + 1) / 2^M) \iff
y \in [(c \oplus c_x) / 2^M, ((c \oplus c_x) + 1) / 2^M)$. -/
theorem binaryDigitXor_mem_cell_iff {M c_x : ℕ} (hcx : c_x < 2 ^ M) (c : ℕ)
    {y : ℝ} (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    binaryDigitXor ((c_x : ℝ) / (2 : ℝ) ^ M) y ∈
        Set.Ico ((c : ℝ) / (2 : ℝ) ^ M) (((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M) ↔
      y ∈ Set.Ico (((c ^^^ c_x : ℕ) : ℝ) / (2 : ℝ) ^ M)
        ((((c ^^^ c_x) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M) := by
  obtain ⟨_, hy_cell⟩ := mem_floor_cell M hy
  have hfl_cx : ⌊(c_x : ℝ) / (2 : ℝ) ^ M * (2 : ℝ) ^ M⌋₊ = c_x := by
    rw [div_mul_cancel₀ _ (by positivity), Nat.floor_natCast]
  have hz_cell := binaryDigitXor_mem_floor_xor_cell (isDyadicBounded_div_two_pow hcx) hy
  rw [hfl_cx] at hz_cell; set c_y := ⌊y * (2 : ℝ) ^ M⌋₊
  have cell_unique : ∀ {u : ℝ} {a b : ℕ},
      u ∈ Set.Ico ((a : ℝ) / (2 : ℝ) ^ M) (((a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M) →
      u ∈ Set.Ico ((b : ℝ) / (2 : ℝ) ^ M) (((b + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M) → a = b := by
    intro u a b ha hb
    have h1 : a < b + 1 := by
      exact_mod_cast (div_lt_div_iff_of_pos_right (by positivity)).mp (ha.1.trans_lt hb.2)
    have h2 : b < a + 1 := by
      exact_mod_cast (div_lt_div_iff_of_pos_right (by positivity)).mp (hb.1.trans_lt ha.2)
    omega
  refine ⟨fun hz_in ↦ ?_, fun hy_in ↦ ?_⟩
  · have hcy : c_y = c ^^^ c_x := by
      rw [← cell_unique hz_cell hz_in, Nat.xor_comm _ c_x, ← Nat.xor_assoc, Nat.xor_self,
        Nat.zero_xor]
    rwa [← hcy]
  · have heq : c_x ^^^ c_y = c := by
      rw [cell_unique hy_cell hy_in, Nat.xor_comm c c_x, ← Nat.xor_assoc, Nat.xor_self,
        Nat.zero_xor]
    rwa [← heq]

/-- Associativity $(x \oplus y) \oplus z = x \oplus (y \oplus z)$ for dyadic bounded $x, y$. -/
theorem binaryDigitXor_assoc {M₁ M₂ : ℕ} {x y z : ℝ}
    (hx : IsDyadicBounded M₁ x) (hy : IsDyadicBounded M₂ y) (hz : z ∈ Set.Ico (0 : ℝ) 1) :
    binaryDigitXor (binaryDigitXor x y) z = binaryDigitXor x (binaryDigitXor y z) := by
  let M := max M₁ M₂
  have hxM : IsDyadicBounded M x := hx.mono (le_max_left _ _)
  have hyM : IsDyadicBounded M y := hy.mono (le_max_right _ _)
  have hxyM := isDyadicBounded_binaryDigitXor hxM hyM
  have hyz := binaryDigitXor_mem_Ico_of_isDyadicBounded hyM hz
  refine eq_of_realDigit_two_eq (binaryDigitXor_mem_Ico_of_isDyadicBounded hxyM hz)
    (binaryDigitXor_mem_Ico_of_isDyadicBounded hxM hyz) fun a ↦ ?_
  rw [realDigit_binaryDigitXor_of_isDyadicBounded hxyM hz a,
    realDigit_binaryDigitXor_of_isDyadicBounded hxM hyM.1 a,
    realDigit_binaryDigitXor_of_isDyadicBounded hxM hyz a,
    realDigit_binaryDigitXor_of_isDyadicBounded hyM hz a]; omega

/-- Left cancellation $x \oplus (x \oplus y) = y$ when `IsDyadicBounded M x` and $y \in [0, 1)$. -/
theorem binaryDigitXor_cancel_left {M : ℕ} {x y : ℝ}
    (hx : IsDyadicBounded M x) (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    binaryDigitXor x (binaryDigitXor x y) = y := by
  rw [← binaryDigitXor_assoc hx hx hy, binaryDigitXor_self, binaryDigitXor_zero_left hy]

/-- Concrete digitwise XOR example $3 / 8 \oplus 3 / 4 = 5 / 8$. -/
theorem binaryDigitXor_three_eighths_three_quarters : binaryDigitXor (3 / 8) (3 / 4) = 5 / 8 := by
  have hx : (3 / 8 : ℝ) = ((3 : ℕ) : ℝ) / (2 : ℝ) ^ 3 := by norm_num
  have hy : (3 / 4 : ℝ) ∈ Set.Ico (((6 : ℕ) : ℝ) / (2 : ℝ) ^ 3)
      (((6 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ 3) := ⟨by norm_num, by norm_num⟩
  rw [hx, binaryDigitXor_eq_affine_on_cell (M := 3) (c_x := 3) (c_y := 6)
    (by norm_num) (by norm_num) hy]; norm_num

lemma binaryDigitXorVec_comm {d : ℕ} (x y : Fin d → ℝ) :
    binaryDigitXorVec x y = binaryDigitXorVec y x := by ext j; exact binaryDigitXor_comm (x j) (y j)

@[simp, grind =] lemma binaryDigitXorVec_self {d : ℕ} (x : Fin d → ℝ) :
    binaryDigitXorVec x x = 0 := by ext j; simp

lemma binaryDigitXorVec_zero_left {d : ℕ} {y : Fin d → ℝ} (hy : y ∈ MeasureTheory.unitCube d) :
    binaryDigitXorVec 0 y = y := by
  ext j; exact binaryDigitXor_zero_left (MeasureTheory.mem_unitCube.mp hy j)

lemma binaryDigitXorVec_zero_right {d : ℕ} {x : Fin d → ℝ} (hx : x ∈ MeasureTheory.unitCube d) :
    binaryDigitXorVec x 0 = x := by
  ext j; exact binaryDigitXor_zero_right (MeasureTheory.mem_unitCube.mp hx j)

lemma binaryDigitXorVec_mem_unitCube {d M : ℕ} {x y : Fin d → ℝ}
    (hx : ∀ j, IsDyadicBounded M (x j)) (hy : y ∈ MeasureTheory.unitCube d) :
    binaryDigitXorVec x y ∈ MeasureTheory.unitCube d :=
  MeasureTheory.mem_unitCube.mpr fun j ↦
    binaryDigitXor_mem_Ico_of_isDyadicBounded (hx j) (MeasureTheory.mem_unitCube.mp hy j)

lemma binaryDigitXorVec_assoc {d M₁ M₂ : ℕ} {x y z : Fin d → ℝ}
    (hx : ∀ j, IsDyadicBounded M₁ (x j)) (hy : ∀ j, IsDyadicBounded M₂ (y j))
    (hz : z ∈ MeasureTheory.unitCube d) :
    binaryDigitXorVec (binaryDigitXorVec x y) z = binaryDigitXorVec x (binaryDigitXorVec y z) := by
  ext j; exact binaryDigitXor_assoc (hx j) (hy j) (MeasureTheory.mem_unitCube.mp hz j)

lemma binaryDigitXorVec_cancel_left {d M : ℕ} {x y : Fin d → ℝ}
    (hx : ∀ j, IsDyadicBounded M (x j)) (hy : y ∈ MeasureTheory.unitCube d) :
    binaryDigitXorVec x (binaryDigitXorVec x y) = y := by
  ext j; exact binaryDigitXor_cancel_left (hx j) (MeasureTheory.mem_unitCube.mp hy j)

end Papers.arxiv_2502_03644
