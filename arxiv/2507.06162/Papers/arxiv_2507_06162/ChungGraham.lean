module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rob Burns,
   "Shifting Zeckendorf and Chung-Graham representations", arXiv:2507.06162 (v1),
   https://arxiv.org/abs/2507.06162v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_06162.ZeckendorfRep
public import Papers.arxiv_2507_06162.ChungGrahamRep

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chung–Graham Double-Shift Comparison, OEIS A276885, and Minimal-Index Split

Formalization of the double-shift parity comparison, the OEIS A276885
disjoint union decomposition of `F_{even}`, complement inclusion in
`{⌊n / φ⌋₊ + n : n ≥ 1}`, Chu–Kanji–Vasseur Proposition 4.3 and Theorem 1.3,
and the exact splitting of `B_{2k}` into `B_{2k}^{(1)}` and `B_{2k}^{(2)}` from Rob Burns,
*"Shifting Zeckendorf and Chung-Graham representations"* (`arXiv:2507.06162v1`).
-/

public section

namespace Papers.arxiv_2507_06162

open Nat
open PaperLib.Nat

/-! ### 1. Comparison of Chung–Graham and Zeckendorf double shifts -/

/-- Double-shift parity criterion: for `0 < n`, `cgDoubleShift n = fibSuccShift (fibSuccShift n)`
if and only if `n ∈ zeckendorfFibEven`. -/
theorem cgDoubleShift_eq_fibSuccShift_two_iff_mem_fibEven {n : ℕ} (hn : 0 < n) :
    cgDoubleShift n = fibSuccShift (fibSuccShift n) ↔ n ∈ zeckendorfFibEven :=
  (cgDoubleShift_eq_fibSuccShift_two_iff hn).trans mem_zeckendorfFibEven_iff.symm

/-- For `0 < n`, `cgDoubleShift n = fibSuccShift (fibSuccShift n) + 1` if and only if
`n ∈ zeckendorfFibOdd`. -/
theorem cgDoubleShift_eq_fibSuccShift_two_add_one_iff_mem_fibOdd {n : ℕ} (hn : 0 < n) :
    cgDoubleShift n = fibSuccShift (fibSuccShift n) + 1 ↔ n ∈ zeckendorfFibOdd :=
  (cgDoubleShift_eq_fibSuccShift_two_add_one_iff hn).trans mem_zeckendorfFibOdd_iff.symm

/-- Piecewise double-shift comparison: for `0 < n`, `cgDoubleShift n` equals
`fibSuccShift (fibSuccShift n)` if `n ∈ zeckendorfFibEven`, else
`fibSuccShift (fibSuccShift n) + 1`. -/
theorem cgDoubleShift_eq_fibSuccShift_two_cases {n : ℕ} (hn : 0 < n) :
    cgDoubleShift n =
      if n ∈ zeckendorfFibEven then fibSuccShift (fibSuccShift n)
      else fibSuccShift (fibSuccShift n) + 1 := by
  split_ifs with hev
  · exact (cgDoubleShift_eq_fibSuccShift_two_iff_mem_fibEven hn).mpr hev
  · have hmem : n ∈ zeckendorfFibEven ∪ zeckendorfFibOdd :=
      zeckendorfFibEven_union_zeckendorfFibOdd ▸ hn
    rcases hmem with h | hod
    · exact (hev h).elim
    · exact (cgDoubleShift_eq_fibSuccShift_two_add_one_iff_mem_fibOdd hn).mpr hod

/-! ### 2. Private golden-ratio floor and Zeckendorf–Beatty helpers -/

private lemma le_floor_mul_goldenRatio (n : ℕ) : n ≤ ⌊(n : ℝ) * Real.goldenRatio⌋₊ := by
  rw [Nat.le_floor_iff (mul_nonneg (Nat.cast_nonneg n) Real.goldenRatio_pos.le)]
  exact le_mul_of_one_le_right (Nat.cast_nonneg n) Real.one_lt_goldenRatio.le

private lemma floor_div_goldenRatio_add_self (n : ℕ) :
    ⌊(n : ℝ) / Real.goldenRatio⌋₊ + n = ⌊(n : ℝ) * Real.goldenRatio⌋₊ := by
  rw [floor_div_goldenRatio_eq]
  have hle := le_floor_mul_goldenRatio n
  omega

private lemma floor_mul_goldenRatio_pos {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ ⌊(n : ℝ) * Real.goldenRatio⌋₊ :=
  hn.trans (le_floor_mul_goldenRatio n)

private lemma floor_mul_goldenRatio_sq_ge_two {m : ℕ} (hm : 1 ≤ m) :
    2 ≤ ⌊(m : ℝ) * Real.goldenRatio ^ 2⌋₊ := by
  rw [← floor_mul_goldenRatio_add]
  have h1 := floor_mul_goldenRatio_pos hm
  omega

private lemma beatty_natSeq_phi_disjoint_phiSq :
    Disjoint
      {n : ℕ | ∃ m ≥ (1 : ℕ), n = ⌊(m : ℝ) * Real.goldenRatio⌋₊}
      {n : ℕ | ∃ m ≥ (1 : ℕ), n = ⌊(m : ℝ) * Real.goldenRatio ^ 2⌋₊} := by
  rw [Set.disjoint_left]
  rintro x ⟨m₁, hm₁, rfl⟩ ⟨m₂, hm₂, heq⟩
  have hx : 0 < ⌊(m₁ : ℝ) * Real.goldenRatio⌋₊ := floor_mul_goldenRatio_pos hm₁
  have hev := (mem_zeckendorfFibEven_iff_mem_beatty_phi hx).mpr ⟨m₁, hm₁, rfl⟩
  have hod := (mem_zeckendorfFibOdd_iff_mem_beatty_phiSq hx).mpr ⟨m₂, hm₂, heq⟩
  exact Set.disjoint_left.mp zeckendorfFibEven_disjoint_zeckendorfFibOdd hev hod

private lemma mem_beatty_phi_or_phiSq {x : ℕ} (hx : 0 < x) :
    (∃ m ≥ (1 : ℕ), x = ⌊(m : ℝ) * Real.goldenRatio⌋₊) ∨
      (∃ m ≥ (1 : ℕ), x = ⌊(m : ℝ) * Real.goldenRatio ^ 2⌋₊) := by
  have hmem : x ∈ zeckendorfFibEven ∪ zeckendorfFibOdd :=
    zeckendorfFibEven_union_zeckendorfFibOdd ▸ hx
  rcases hmem with hev | hod
  · exact Or.inl ((mem_zeckendorfFibEven_iff_mem_beatty_phi hx).mp hev)
  · exact Or.inr ((mem_zeckendorfFibOdd_iff_mem_beatty_phiSq hx).mp hod)

private lemma beatty_succ_zero_left_disjoint :
    Disjoint
      {n : ℕ | ∃ m : ℕ, n = ⌊(m : ℝ) * Real.goldenRatio⌋₊ + 1}
      {n : ℕ | ∃ m ≥ (1 : ℕ), n = ⌊(m : ℝ) * Real.goldenRatio ^ 2⌋₊ + 1} := by
  rw [Set.disjoint_left]
  rintro x ⟨m₁, rfl⟩ ⟨m₂, hm₂, heq⟩
  rcases Nat.eq_zero_or_pos m₁ with rfl | hm₁
  · have h2 := floor_mul_goldenRatio_sq_ge_two hm₂
    rw [Nat.cast_zero, zero_mul, Nat.floor_zero] at heq
    omega
  · exact Set.disjoint_left.mp beatty_natSeq_phi_disjoint_phiSq
      ⟨m₁, hm₁, rfl⟩ ⟨m₂, hm₂, by omega⟩

private lemma beatty_succ_zero_left_union :
    {n : ℕ | ∃ m : ℕ, n = ⌊(m : ℝ) * Real.goldenRatio⌋₊ + 1} ∪
        {n : ℕ | ∃ m ≥ (1 : ℕ), n = ⌊(m : ℝ) * Real.goldenRatio ^ 2⌋₊ + 1} =
      Set.Ioi 0 := by
  ext x
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_Ioi]
  constructor
  · rintro (⟨m, rfl⟩ | ⟨m, _, rfl⟩) <;> omega
  · intro hx
    rcases (by omega : x = 1 ∨ 1 < x) with rfl | hgt
    · exact Or.inl ⟨0, by simp⟩
    · have hpos : 0 < x - 1 := by omega
      rcases mem_beatty_phi_or_phiSq hpos with ⟨m, _, hm⟩ | ⟨m, hm_ge, hm⟩
      · exact Or.inl ⟨m, by omega⟩
      · exact Or.inr ⟨m, hm_ge, by omega⟩

private lemma mem_zeckendorfFibEven_of_mem_minClass {r x : ℕ}
    (hx : x ∈ zeckendorfMinClass (2 * r)) : x ∈ zeckendorfFibEven := by
  rw [mem_zeckendorfMinClass_iff] at hx
  exact mem_zeckendorfFibEven_iff.mpr ⟨2 * r, hx.1, even_two_mul r, hx.2⟩

private lemma exists_minClass_of_mem_zeckendorfFibEven {x : ℕ} (hx : x ∈ zeckendorfFibEven) :
    ∃ r ≥ (1 : ℕ), x ∈ zeckendorfMinClass (2 * r) := by
  rw [mem_zeckendorfFibEven_iff] at hx
  rcases hx with ⟨k, hk_mem, ⟨r, rfl⟩, hk_min⟩
  have hk2 : 2 ≤ r + r := (isZeckendorfRep_zeckendorf x).two_le_of_mem hk_mem
  refine ⟨r, by omega, mem_zeckendorfMinClass_iff.mpr ⟨?_, fun j hj ↦ ?_⟩⟩
  · rwa [two_mul]
  · have := hk_min j hj
    omega

private lemma fibSuccShift_two_add_one_mem_zeckendorfMinClass_two (k : ℕ) :
    fibSuccShift (fibSuccShift k) + 1 ∈ zeckendorfMinClass 2 := by
  rw [mem_zeckendorfMinClass_iff_add le_rfl]
  refine ⟨fibSuccShift (fibSuccShift k), ?_, by rw [fib_two, add_comm]⟩
  rw [zeckendorfZeroPrefix_eq_range_fibSuccShift_iter]
  exact ⟨k, rfl⟩

private lemma cgDoubleShift_mem_zeckendorfFibEven {m : ℕ} (hm : 0 < m) :
    cgDoubleShift m ∈ zeckendorfFibEven := by
  rw [cgDoubleShift_eq_fibSuccShift_two_cases hm]
  split_ifs with hev
  · obtain ⟨r, hr, hmin⟩ := exists_minClass_of_mem_zeckendorfFibEven hev
    have h1 : fibSuccShift m ∈ zeckendorfMinClass (2 * r + 1) :=
      (image_fibSuccShift_zeckendorfMinClass (by omega : 2 ≤ 2 * r)) ▸ ⟨m, hmin, rfl⟩
    have h2 : fibSuccShift (fibSuccShift m) ∈ zeckendorfMinClass (2 * (r + 1)) := by
      rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega,
        ← image_fibSuccShift_zeckendorfMinClass (by omega : 2 ≤ 2 * r + 1)]
      exact ⟨fibSuccShift m, h1, rfl⟩
    exact mem_zeckendorfFibEven_of_mem_minClass h2
  · exact mem_zeckendorfFibEven_of_mem_minClass (r := 1)
      (fibSuccShift_two_add_one_mem_zeckendorfMinClass_two m)

private lemma compl_cgMinClass_one_subset_zeckendorfFibEven :
    Set.Ioi 0 \ cgMinClass 1 ⊆ zeckendorfFibEven := by
  intro x hx
  rw [compl_cgMinClass_two_eq] at hx
  rcases hx with ⟨m, hm, rfl⟩
  exact cgDoubleShift_mem_zeckendorfFibEven hm

private lemma floor_succ_floor_mul_goldenRatioSq_mul_goldenRatio (m : ℕ) :
    ⌊((⌊(m : ℝ) * Real.goldenRatio ^ 2⌋₊ + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ =
      2 * ⌊(m : ℝ) * Real.goldenRatio⌋₊ + m + 1 := by
  set x : ℕ := ⌊(m : ℝ) * Real.goldenRatio⌋₊
  set eps : ℝ := (m : ℝ) * Real.goldenRatio - (x : ℝ)
  have hnn : 0 ≤ (m : ℝ) * Real.goldenRatio :=
    mul_nonneg (Nat.cast_nonneg m) Real.goldenRatio_pos.le
  have heps_lo : 0 ≤ eps := sub_nonneg.mpr (Nat.floor_le hnn)
  have heps_hi : eps < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have h1lt : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hlt2 : Real.goldenRatio < 2 := Real.goldenRatio_lt_two
  have hfl_sq : ⌊(m : ℝ) * Real.goldenRatio ^ 2⌋₊ = x + m :=
    (floor_mul_goldenRatio_add m).symm
  have hcast : ((⌊(m : ℝ) * Real.goldenRatio ^ 2⌋₊ + 1 : ℕ) : ℝ) * Real.goldenRatio =
      (2 * (x : ℝ) + (m : ℝ)) + (Real.goldenRatio + (2 - Real.goldenRatio) * eps) := by
    rw [hfl_sq]; push_cast; dsimp [eps]; nlinarith [hsq]
  have hrem_lo : 1 ≤ Real.goldenRatio + (2 - Real.goldenRatio) * eps := by
    have hmul_nn : 0 ≤ (2 - Real.goldenRatio) * eps := mul_nonneg (by linarith) heps_lo
    linarith
  have hrem_hi : Real.goldenRatio + (2 - Real.goldenRatio) * eps < 2 := by
    have hmul_lt : (2 - Real.goldenRatio) * eps < (2 - Real.goldenRatio) * 1 :=
      mul_lt_mul_of_pos_left heps_hi (by linarith)
    linarith
  rw [Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) Real.goldenRatio_pos.le), hcast]
  push_cast
  exact ⟨by linarith, by linarith⟩

/-! ### 3. OEIS A276885 and decomposition of `F_{even}` -/

private lemma oeisA276885_eq_fibSuccShift_two_add_one (n : ℕ) :
    2 * ⌊(n : ℝ) * Real.goldenRatio⌋₊ + n + 1 =
      fibSuccShift (fibSuccShift ⌊(n : ℝ) * Real.goldenRatio⌋₊) + 1 := by
  rw [fibSuccShift_two_eq_floor, floor_succ_floor_mul_goldenRatio_mul_goldenRatio_sq]
  omega

private lemma oeisA276885Set_subset_zeckendorfMinClass_two :
    oeisA276885Set ⊆ zeckendorfMinClass 2 := by
  intro x hx
  rw [mem_oeisA276885Set_iff] at hx
  rcases hx with ⟨n, rfl⟩
  rw [oeisA276885_eq_fibSuccShift_two_add_one]
  exact fibSuccShift_two_add_one_mem_zeckendorfMinClass_two _

/-- Disjointness of `Set.Ioi 0 \ cgMinClass 1` (`\mathbb{N}_{>0} \ B_2`) and `oeisA276885Set`. -/
theorem fibEven_compl_cgMinClass_disjoint :
    Disjoint (Set.Ioi 0 \ cgMinClass 1) oeisA276885Set := by
  rw [Set.disjoint_left]
  intro x hcompl hsc
  rw [compl_cgMinClass_two_eq] at hcompl
  rcases hcompl with ⟨k, hk, hkx⟩
  have hmin2 : x ∈ zeckendorfMinClass 2 := oeisA276885Set_subset_zeckendorfMinClass_two hsc
  rw [mem_oeisA276885Set_iff] at hsc
  rcases hsc with ⟨n, rfl⟩
  rw [oeisA276885_eq_fibSuccShift_two_add_one] at hkx hmin2
  have hcases := cgDoubleShift_eq_fibSuccShift_two_cases hk
  split_ifs at hcases with hev
  · rw [hcases] at hkx
    have hnot2 : 2 ∉ (fibSuccShift (fibSuccShift k)).zeckendorf :=
      mem_range_fibSuccShift_iff.mp ⟨fibSuccShift k, rfl⟩
    rw [← hkx] at hmin2
    exact hnot2 (mem_zeckendorfMinClass_iff.mp hmin2).1
  · rw [hcases] at hkx
    have hsh : fibSuccShift (fibSuccShift k) =
        fibSuccShift (fibSuccShift ⌊(n : ℝ) * Real.goldenRatio⌋₊) := by omega
    have hkeq : k = ⌊(n : ℝ) * Real.goldenRatio⌋₊ :=
      fibSuccShift_injective (fibSuccShift_injective hsh)
    have hn1 : 1 ≤ n := by
      by_contra! hn0
      obtain rfl : n = 0 := Nat.lt_one_iff.mp hn0
      simp only [Nat.cast_zero, zero_mul, Nat.floor_zero] at hkeq
      rw [Set.mem_Ioi] at hk
      omega
    exact hev ((mem_zeckendorfFibEven_iff_mem_beatty_phi hk).mpr ⟨n, hn1, hkeq⟩)

/-- Decomposition of `zeckendorfFibEven` as the union of `Set.Ioi 0 \ cgMinClass 1` and
`oeisA276885Set`. -/
theorem fibEven_eq_compl_cgMinClass_union_sc :
    zeckendorfFibEven = (Set.Ioi 0 \ cgMinClass 1) ∪ oeisA276885Set := by
  ext x
  rw [Set.mem_union]
  constructor
  · intro hx
    obtain ⟨r, hr, hmin⟩ := exists_minClass_of_mem_zeckendorfFibEven hx
    rcases eq_or_lt_of_le hr with rfl | hr2
    · rw [mul_one, mem_zeckendorfMinClass_iff_add le_rfl, fib_two] at hmin
      rcases hmin with ⟨y, hy, rfl⟩
      rw [zeckendorfZeroPrefix_eq_range_fibSuccShift_iter] at hy
      rcases hy with ⟨m, rfl⟩
      have hadd : 1 + (fibSuccShift^[2]) m = fibSuccShift (fibSuccShift m) + 1 := add_comm _ _
      rw [hadd]
      rcases _root_.Nat.eq_zero_or_pos m with rfl | hmpos
      · exact Or.inr (mem_oeisA276885Set_iff.mpr ⟨0, by simp⟩)
      · have hmem : m ∈ zeckendorfFibEven ∪ zeckendorfFibOdd :=
          zeckendorfFibEven_union_zeckendorfFibOdd ▸ hmpos
        rcases hmem with hm_ev | hm_od
        · obtain ⟨n, _, hn⟩ := (mem_zeckendorfFibEven_iff_mem_beatty_phi hmpos).mp hm_ev
          exact Or.inr (mem_oeisA276885Set_iff.mpr
            ⟨n, by rw [hn, ← oeisA276885_eq_fibSuccShift_two_add_one]⟩)
        · left
          rw [compl_cgMinClass_two_eq]
          exact ⟨m, hmpos, (cgDoubleShift_eq_fibSuccShift_two_add_one_iff_mem_fibOdd hmpos).mpr
            hm_od⟩
    · have h2r : 2 * r = (2 * (r - 1) + 1) + 1 := by omega
      rw [h2r, ← image_fibSuccShift_zeckendorfMinClass (by omega : 2 ≤ 2 * (r - 1) + 1),
        ← image_fibSuccShift_zeckendorfMinClass (by omega : 2 ≤ 2 * (r - 1))] at hmin
      rcases hmin with ⟨y, ⟨z, hz_min, rfl⟩, rfl⟩
      have hz_pos : 0 < z := pos_of_mem_zeckendorfMinClass hz_min
      have hz_ev : z ∈ zeckendorfFibEven := mem_zeckendorfFibEven_of_mem_minClass hz_min
      left
      rw [compl_cgMinClass_two_eq]
      exact ⟨z, hz_pos, (cgDoubleShift_eq_fibSuccShift_two_iff_mem_fibEven hz_pos).mpr hz_ev⟩
  · rintro (hcompl | hsc)
    · exact compl_cgMinClass_one_subset_zeckendorfFibEven hcompl
    · exact mem_zeckendorfFibEven_of_mem_minClass (r := 1)
        (oeisA276885Set_subset_zeckendorfMinClass_two hsc)

/-- Inclusion of `Set.Ioi 0 \ cgMinClass 1` (`\mathbb{N}_{>0} \ B_2`) into
`{⌊n / φ⌋₊ + n : n ≥ 1}`. -/
theorem compl_cgMinClass_two_subset_beatty_add :
    Set.Ioi 0 \ cgMinClass 1 ⊆
      {x : ℕ | ∃ n ≥ (1 : ℕ), x = ⌊(n : ℝ) / Real.goldenRatio⌋₊ + n} := by
  intro x hx
  have hx_pos : 0 < x := hx.1
  have hx_ev : x ∈ zeckendorfFibEven := compl_cgMinClass_one_subset_zeckendorfFibEven hx
  obtain ⟨n, hn, rfl⟩ := (mem_zeckendorfFibEven_iff_mem_beatty_phi hx_pos).mp hx_ev
  exact ⟨n, hn, (floor_div_goldenRatio_add_self n).symm⟩

/-! ### 4. Chu–Kanji–Vasseur characterizations of `B_{2k}` and `0`-digit avoidance -/

private lemma cgFormula_one_eq (n : ℕ) :
    (n + 1) * fib 2 + ⌊(n : ℝ) / Real.goldenRatio⌋₊ * fib 1 =
      ⌊(n : ℝ) * Real.goldenRatio⌋₊ + 1 := by
  rw [fib_two, fib_one, mul_one, mul_one, floor_div_goldenRatio_eq]
  have hle := le_floor_mul_goldenRatio n
  omega

private lemma cgFormula_two_eq (n : ℕ) :
    (n + 1) * fib 4 + ⌊(n : ℝ) / Real.goldenRatio⌋₊ * fib 3 =
      2 * ⌊(n : ℝ) * Real.goldenRatio⌋₊ + n + 3 := by
  have hf3 : fib 3 = 2 := rfl
  have hf4 : fib 4 = 3 := rfl
  rw [hf3, hf4, floor_div_goldenRatio_eq]
  have hle := le_floor_mul_goldenRatio n
  omega

private lemma cgDoubleShift_cgFormula_one (n : ℕ) :
    cgDoubleShift ((n + 1) * fib 2 + ⌊(n : ℝ) / Real.goldenRatio⌋₊ * fib 1) =
      (n + 1) * fib 4 + ⌊(n : ℝ) / Real.goldenRatio⌋₊ * fib 3 := by
  rw [cgFormula_one_eq, cgFormula_two_eq, cgDoubleShift_eq_floor_add_one (Nat.succ_pos _),
    floor_succ_floor_mul_goldenRatio_mul_goldenRatio_sq]

private lemma fibSuccShift_two_cgFormula {k n : ℕ} (hk : 2 ≤ k) :
    fibSuccShift (fibSuccShift
        ((n + 1) * fib (2 * k) + ⌊(n : ℝ) / Real.goldenRatio⌋₊ * fib (2 * k - 1))) =
      (n + 1) * fib (2 * (k + 1)) + ⌊(n : ℝ) / Real.goldenRatio⌋₊ * fib (2 * (k + 1) - 1) := by
  have h1 := fibSuccShift_beatty_inv_fib (n := n) (m := 2 * k) (by omega)
  have h2 := fibSuccShift_beatty_inv_fib (n := n) (m := 2 * k + 1) (by omega)
  rw [mul_comm (fib (2 * k - 1))] at h1
  rw [Nat.add_sub_cancel] at h2
  rw [h1, h2, show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
    show 2 * (k + 1) = 2 * k + 2 by omega, mul_comm (fib (2 * k + 1))]

/-- Chu–Kanji–Vasseur characterization of minimal-index Chung–Graham classes: for every `k ≥ 1`,
`B_{2k} = {(n + 1) * fib (2 * k) + ⌊n / φ⌋₊ * fib (2 * k - 1) : n ≥ 0}`. -/
theorem chuKanjiVasseur_cgClass {k : ℕ} (hk : 1 ≤ k) :
    cgMinClass k =
      {x : ℕ | ∃ n : ℕ,
        x = (n + 1) * fib (2 * k) + ⌊(n : ℝ) / Real.goldenRatio⌋₊ * fib (2 * k - 1)} := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hcompl : Set.Ioi 0 \ cgMinClass 1 =
        {n : ℕ | ∃ m ≥ (1 : ℕ), n = ⌊(m : ℝ) * Real.goldenRatio ^ 2⌋₊ + 1} := by
      rw [compl_cgMinClass_two_eq]
      ext x
      simp only [Set.mem_image, Set.mem_Ioi, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨m, hm, rfl⟩
        exact ⟨m, hm, cgDoubleShift_eq_floor_add_one hm⟩
      · rintro ⟨m, hm, hmx⟩
        exact ⟨m, hm, (cgDoubleShift_eq_floor_add_one hm).trans hmx.symm⟩
    ext x
    rw [Set.mem_ofPred_eq]
    constructor
    · intro hx
      have hcov : x ∈ {n : ℕ | ∃ m : ℕ, n = ⌊(m : ℝ) * Real.goldenRatio⌋₊ + 1} ∪
          {n : ℕ | ∃ m ≥ (1 : ℕ), n = ⌊(m : ℝ) * Real.goldenRatio ^ 2⌋₊ + 1} := by
        rw [beatty_succ_zero_left_union]
        exact pos_of_mem_cgMinClass hx
      rcases hcov with ⟨n, hnx⟩ | hx_d
      · exact ⟨n, hnx.trans (cgFormula_one_eq n).symm⟩
      · rw [← hcompl] at hx_d
        exact (hx_d.2 hx).elim
    · rintro ⟨n, rfl⟩
      rw [cgFormula_one_eq]
      have hnot_d : ⌊(n : ℝ) * Real.goldenRatio⌋₊ + 1 ∉ Set.Ioi 0 \ cgMinClass 1 := by
        rw [hcompl]
        exact Set.disjoint_left.mp beatty_succ_zero_left_disjoint ⟨n, rfl⟩
      by_contra hnot
      exact hnot_d ⟨Nat.succ_pos _, hnot⟩
  | succ k hk ih =>
    rw [← image_cgDoubleShift_cgMinClass hk, ih]
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    rcases eq_or_lt_of_le hk with rfl | hk2
    · constructor
      · rintro ⟨y, ⟨n, rfl⟩, rfl⟩
        exact ⟨n, cgDoubleShift_cgFormula_one n⟩
      · rintro ⟨n, rfl⟩
        exact ⟨_, ⟨n, rfl⟩, cgDoubleShift_cgFormula_one n⟩
    · have hstep : ∀ n : ℕ,
          cgDoubleShift ((n + 1) * fib (2 * k) + ⌊(n : ℝ) / Real.goldenRatio⌋₊ * fib (2 * k - 1)) =
            (n + 1) * fib (2 * (k + 1)) +
              ⌊(n : ℝ) / Real.goldenRatio⌋₊ * fib (2 * (k + 1) - 1) := fun n ↦ by
        set y := (n + 1) * fib (2 * k) + ⌊(n : ℝ) / Real.goldenRatio⌋₊ * fib (2 * k - 1)
        have hy_min : y ∈ cgMinClass k := by rw [ih]; exact ⟨n, rfl⟩
        have hy_pos : 0 < y := pos_of_mem_cgMinClass hy_min
        have hy_ev : y ∈ zeckendorfFibEven := compl_cgMinClass_one_subset_zeckendorfFibEven
          ⟨hy_pos, Set.disjoint_left.mp (disjoint_cgMinClass (by omega : k ≠ 1)) hy_min⟩
        rw [(cgDoubleShift_eq_fibSuccShift_two_iff_mem_fibEven hy_pos).mpr hy_ev]
        exact fibSuccShift_two_cgFormula hk2
      constructor
      · rintro ⟨y, ⟨n, rfl⟩, rfl⟩
        exact ⟨n, hstep n⟩
      · rintro ⟨n, rfl⟩
        exact ⟨_, ⟨n, rfl⟩, hstep n⟩

/-- Chu–Kanji–Vasseur avoidance characterization: for `1 ≤ k`, the set of positive integers whose
Chung–Graham representation contains neither `F_{2k}` nor `2 * F_{2k}` (`cgDigit x (k - 1) = 0`)
equals
`{j : 1 ≤ j ∧ j < F_{2k}} ∪ {j + (n + 1) * F_{2m} + ⌊n / φ⌋₊ * F_{2m-1} : j < F_{2k}, m > k}`.
-/
theorem chuKanjiVasseur_not_mem_cg_two_mul {k : ℕ} (hk : 1 ≤ k) :
    {x : ℕ | 0 < x ∧ cgDigit x (k - 1) = 0} =
      {j : ℕ | 1 ≤ j ∧ j < fib (2 * k)} ∪
        {x : ℕ | ∃ j < fib (2 * k), ∃ n : ℕ, ∃ m > k,
          x = j + (n + 1) * fib (2 * m) + ⌊(n : ℝ) / Real.goldenRatio⌋₊ * fib (2 * m - 1)} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_union, cgDigit_eq_zero_iff_exists_add hk]
  constructor
  · rintro (hsmall | ⟨m, hmk, j, hj, y, hym, rfl⟩)
    · exact Or.inl hsmall
    · right
      rw [chuKanjiVasseur_cgClass (by omega : 1 ≤ m), Set.mem_ofPred_eq] at hym
      rcases hym with ⟨n, rfl⟩
      exact ⟨j, hj, n, m, hmk, by omega⟩
  · rintro (hsmall | ⟨j, hj, n, m, hmk, rfl⟩)
    · exact Or.inl hsmall
    · right
      refine ⟨m, hmk, j, hj,
        (n + 1) * fib (2 * m) + ⌊(n : ℝ) / Real.goldenRatio⌋₊ * fib (2 * m - 1), ?_, by omega⟩
      rw [chuKanjiVasseur_cgClass (by omega : 1 ≤ m), Set.mem_ofPred_eq]
      exact ⟨n, rfl⟩

/-! ### 5. Rayleigh shift partition and splitting of `B_{2k}` into `B_{2k}^{(1)}` and `B_{2k}^{(2)}`
  -/

/-- Disjointness of the shifted Rayleigh partition `{⌊m * φ⌋₊ + 1 : m ≥ 1}` and
`{⌊m * φ^2⌋₊ + 1 : m ≥ 0}`. -/
theorem beatty_succ_partition_disjoint :
    Disjoint
      {n : ℕ | ∃ m ≥ (1 : ℕ), n = ⌊(m : ℝ) * Real.goldenRatio⌋₊ + 1}
      {n : ℕ | ∃ m : ℕ, n = ⌊(m : ℝ) * Real.goldenRatio ^ 2⌋₊ + 1} := by
  rw [Set.disjoint_left]
  rintro x ⟨m₁, hm₁, rfl⟩ ⟨m₂, heq⟩
  rcases _root_.Nat.eq_zero_or_pos m₂ with rfl | hm₂
  · have h1 := floor_mul_goldenRatio_pos hm₁
    rw [Nat.cast_zero, zero_mul, Nat.floor_zero] at heq
    omega
  · exact Set.disjoint_left.mp beatty_natSeq_phi_disjoint_phiSq
      ⟨m₁, hm₁, rfl⟩ ⟨m₂, hm₂, by omega⟩

/-- Union of the shifted Rayleigh partition `{⌊m * φ⌋₊ + 1 : m ≥ 1}` and
`{⌊m * φ^2⌋₊ + 1 : m ≥ 0}` equals `Set.Ioi 0`. -/
theorem beatty_succ_partition_union :
    {n : ℕ | ∃ m ≥ (1 : ℕ), n = ⌊(m : ℝ) * Real.goldenRatio⌋₊ + 1} ∪
        {n : ℕ | ∃ m : ℕ, n = ⌊(m : ℝ) * Real.goldenRatio ^ 2⌋₊ + 1} =
      Set.Ioi 0 := by
  ext x
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_Ioi]
  constructor
  · rintro (⟨m, _, rfl⟩ | ⟨m, rfl⟩) <;> omega
  · intro hx
    rcases (by omega : x = 1 ∨ 1 < x) with rfl | hgt
    · exact Or.inr ⟨0, by simp⟩
    · have hpos : 0 < x - 1 := by omega
      rcases mem_beatty_phi_or_phiSq hpos with ⟨m, hm_ge, hm⟩ | ⟨m, _, hm⟩
      · exact Or.inl ⟨m, hm_ge, by omega⟩
      · exact Or.inr ⟨m, by omega⟩

private lemma cgDoubleShift_cgFormula_all {k n : ℕ} (hk : 1 ≤ k) :
    cgDoubleShift ((n + 1) * fib (2 * k) + ⌊(n : ℝ) / Real.goldenRatio⌋₊ * fib (2 * k - 1)) =
      (n + 1) * fib (2 * (k + 1)) + ⌊(n : ℝ) / Real.goldenRatio⌋₊ * fib (2 * (k + 1) - 1) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · exact cgDoubleShift_cgFormula_one n
  · set y := (n + 1) * fib (2 * k) + ⌊(n : ℝ) / Real.goldenRatio⌋₊ * fib (2 * k - 1)
    have hy_min : y ∈ cgMinClass k := by rw [chuKanjiVasseur_cgClass hk]; exact ⟨n, rfl⟩
    have hy_pos : 0 < y := pos_of_mem_cgMinClass hy_min
    have hy_ev : y ∈ zeckendorfFibEven := compl_cgMinClass_one_subset_zeckendorfFibEven
      ⟨hy_pos, Set.disjoint_left.mp (disjoint_cgMinClass (by omega : k ≠ 1)) hy_min⟩
    rw [(cgDoubleShift_eq_fibSuccShift_two_iff_mem_fibEven hy_pos).mpr hy_ev]
    exact fibSuccShift_two_cgFormula hk2

private lemma cgFormula_one_mem_cgMinClassOne_iff (n : ℕ) :
    (n + 1) * fib 2 + ⌊(n : ℝ) / Real.goldenRatio⌋₊ * fib 1 ∈ cgMinClassOne 1 ↔
      n = 0 ∨ ∃ m ≥ (1 : ℕ), n = ⌊(m : ℝ) * Real.goldenRatio⌋₊ + 1 := by
  rw [cgFormula_one_eq, cgMinClassOne_one_eq, Set.mem_ofPred_eq]
  constructor
  · rintro (h1 | ⟨r, hr, hshift⟩)
    · left
      have h0 : ⌊(n : ℝ) * Real.goldenRatio⌋₊ = 0 := by omega
      by_contra! hn1
      have hpos := floor_mul_goldenRatio_pos (Nat.pos_of_ne_zero hn1)
      omega
    · right
      have hn_pos : 0 < n := by
        by_contra! hn0
        obtain rfl : n = 0 := Nat.le_zero.mp hn0
        have hc := cgDoubleShift_pos_iff.mpr hr
        simp only [Nat.cast_zero, zero_mul, Nat.floor_zero] at hshift
        omega
      have hcov : n ∈ {x : ℕ | ∃ m ≥ (1 : ℕ), x = ⌊(m : ℝ) * Real.goldenRatio⌋₊ + 1} ∪
          {x : ℕ | ∃ m : ℕ, x = ⌊(m : ℝ) * Real.goldenRatio ^ 2⌋₊ + 1} := by
        rw [beatty_succ_partition_union]
        exact hn_pos
      rcases hcov with ⟨m, hm, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m, hm, rfl⟩
      · have hfl := floor_succ_floor_mul_goldenRatioSq_mul_goldenRatio m
        have hsc : cgDoubleShift r ∈ oeisA276885Set := by
          rw [mem_oeisA276885Set_iff]
          exact ⟨m, by omega⟩
        have hcomp : cgDoubleShift r ∈ Set.Ioi 0 \ cgMinClass 1 := by
          rw [compl_cgMinClass_two_eq]
          exact ⟨r, hr, rfl⟩
        exact False.elim (Set.disjoint_left.mp fibEven_compl_cgMinClass_disjoint hcomp hsc)
  · rintro (rfl | ⟨m, hm, rfl⟩)
    · exact Or.inl (by simp)
    · refine Or.inr ⟨m, hm, ?_⟩
      rw [floor_succ_floor_mul_goldenRatio_mul_goldenRatio m, cgDoubleShift_eq_floor_add_one hm,
        ← floor_mul_goldenRatio_add m]

/-- Exact membership characterization of `B_{2k}^{(1)}` in the Chu–Kanji–Vasseur parameterization:
for `1 ≤ k`, `(n + 1) * F_{2k} + ⌊n / φ⌋₊ * F_{2k-1} ∈ B_{2k}^{(1)}` if and only if `n = 0` or
`n = ⌊m * φ⌋₊ + 1` for some `m ≥ 1`. -/
theorem cgClass_mem_one_iff {k n : ℕ} (hk : 1 ≤ k) :
    (n + 1) * fib (2 * k) + ⌊(n : ℝ) / Real.goldenRatio⌋₊ * fib (2 * k - 1) ∈ cgMinClassOne k ↔
      n = 0 ∨ ∃ m ≥ (1 : ℕ), n = ⌊(m : ℝ) * Real.goldenRatio⌋₊ + 1 := by
  induction k, hk using Nat.le_induction with
  | base => exact cgFormula_one_mem_cgMinClassOne_iff n
  | succ k hk ih =>
    rw [← image_cgDoubleShift_cgMinClassOne hk, ← cgDoubleShift_cgFormula_all hk, Set.mem_image]
    exact ⟨fun ⟨x, hx, hxeq⟩ ↦ ih.mp (cgDoubleShift_injective hxeq ▸ hx),
      fun hn ↦ ⟨_, ih.mpr hn, rfl⟩⟩

/-- If `1 ≤ k` and `n = 0` or `n = ⌊m * φ⌋₊ + 1` (`m ≥ 1`), then
`(n + 1) * F_{2k} + ⌊n / φ⌋₊ * F_{2k-1} ∈ B_{2k}^{(1)}`. -/
theorem cgClass_mem_one_of_zero_or_beatty {k n : ℕ} (hk : 1 ≤ k)
    (hn : n = 0 ∨ ∃ m ≥ (1 : ℕ), n = ⌊(m : ℝ) * Real.goldenRatio⌋₊ + 1) :
    (n + 1) * fib (2 * k) + ⌊(n : ℝ) / Real.goldenRatio⌋₊ * fib (2 * k - 1) ∈ cgMinClassOne k :=
  (cgClass_mem_one_iff hk).mpr hn

/-- Exact membership characterization of `B_{2k}^{(2)}` in the Chu–Kanji–Vasseur parameterization:
for `1 ≤ k`, `(n + 1) * F_{2k} + ⌊n / φ⌋₊ * F_{2k-1} ∈ B_{2k}^{(2)}` if and only if
`n = ⌊m * φ^2⌋₊ + 1` for some `m ≥ 0`. -/
theorem cgClass_mem_two_iff {k n : ℕ} (hk : 1 ≤ k) :
    (n + 1) * fib (2 * k) + ⌊(n : ℝ) / Real.goldenRatio⌋₊ * fib (2 * k - 1) ∈ cgMinClassTwo k ↔
      ∃ m : ℕ, n = ⌊(m : ℝ) * Real.goldenRatio ^ 2⌋₊ + 1 := by
  have hmin : (n + 1) * fib (2 * k) + ⌊(n : ℝ) / Real.goldenRatio⌋₊ * fib (2 * k - 1) ∈
      cgMinClass k := by rw [chuKanjiVasseur_cgClass hk]; exact ⟨n, rfl⟩
  rw [cgMinClass_eq_union, Set.mem_union] at hmin
  have hdisj_cg := cgMinClassOne_disjoint_cgMinClassTwo k
  constructor
  · intro h2
    have hnot1 : (n + 1) * fib (2 * k) +
        ⌊(n : ℝ) / Real.goldenRatio⌋₊ * fib (2 * k - 1) ∉ cgMinClassOne k :=
      fun h1 ↦ Set.disjoint_left.mp hdisj_cg h1 h2
    have hn_not : ¬ (n = 0 ∨ ∃ m ≥ (1 : ℕ), n = ⌊(m : ℝ) * Real.goldenRatio⌋₊ + 1) :=
      fun h ↦ hnot1 ((cgClass_mem_one_iff hk).mpr h)
    have hn_pos : 0 < n := by
      by_contra! hn0
      exact hn_not (Or.inl (Nat.le_zero.mp hn0))
    have hcov : n ∈ {x : ℕ | ∃ m ≥ (1 : ℕ), x = ⌊(m : ℝ) * Real.goldenRatio⌋₊ + 1} ∪
        {x : ℕ | ∃ m : ℕ, x = ⌊(m : ℝ) * Real.goldenRatio ^ 2⌋₊ + 1} := by
      rw [beatty_succ_partition_union]
      exact hn_pos
    rcases hcov with ⟨m, hm, rfl⟩ | ⟨m, rfl⟩
    · exact False.elim (hn_not (Or.inr ⟨m, hm, rfl⟩))
    · exact ⟨m, rfl⟩
  · rintro ⟨m, rfl⟩
    have hnot_or : ¬ (⌊(m : ℝ) * Real.goldenRatio ^ 2⌋₊ + 1 = 0 ∨
        ∃ r ≥ (1 : ℕ), ⌊(m : ℝ) * Real.goldenRatio ^ 2⌋₊ + 1 =
          ⌊(r : ℝ) * Real.goldenRatio⌋₊ + 1) := by
      rintro (h0 | ⟨r, hr, heq⟩)
      · omega
      · exact Set.disjoint_left.mp beatty_succ_partition_disjoint ⟨r, hr, heq⟩ ⟨m, rfl⟩
    have hnot1 : ((⌊(m : ℝ) * Real.goldenRatio ^ 2⌋₊ + 1) + 1) * fib (2 * k) +
        ⌊((⌊(m : ℝ) * Real.goldenRatio ^ 2⌋₊ + 1 : ℕ) : ℝ) / Real.goldenRatio⌋₊ *
          fib (2 * k - 1) ∉ cgMinClassOne k :=
      fun h1 ↦ hnot_or ((cgClass_mem_one_iff hk).mp h1)
    rcases hmin with h1 | h2
    · exact (hnot1 h1).elim
    · exact h2

/-- If `1 ≤ k` and `n = ⌊m * φ^2⌋₊ + 1` (`m ≥ 0`), then
`(n + 1) * F_{2k} + ⌊n / φ⌋₊ * F_{2k-1} ∈ B_{2k}^{(2)}`. -/
theorem cgClass_mem_two_of_beatty_sq {k n : ℕ} (hk : 1 ≤ k)
    (hn : ∃ m : ℕ, n = ⌊(m : ℝ) * Real.goldenRatio ^ 2⌋₊ + 1) :
    (n + 1) * fib (2 * k) + ⌊(n : ℝ) / Real.goldenRatio⌋₊ * fib (2 * k - 1) ∈ cgMinClassTwo k :=
  (cgClass_mem_two_iff hk).mpr hn

end Papers.arxiv_2507_06162
