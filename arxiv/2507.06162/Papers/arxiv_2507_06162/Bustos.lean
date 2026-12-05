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

public import Papers.arxiv_2507_06162.ChungGraham

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Separation Lemma and Bustos et al. Theorem 1.2

Formalization of the separation lemma for `A_{2k}` and `B_{2k}^{(1)}`, the
intersection identity `A_{2k} ∩ B_{2k}^{(1)}`, and Bustos et al. Theorem 1.2
characterizing positive integers containing `F_{2k}` in both their Zeckendorf and Chung–Graham
representations, from Rob Burns, *"Shifting Zeckendorf and Chung-Graham representations"*
(`arXiv:2507.06162v1`).
-/

public section

namespace Papers.arxiv_2507_06162

open Nat
open PaperLib.Nat

/-! ### 1. Private golden-ratio floor and minimal-index helpers -/

private lemma le_floor_mul_goldenRatio (n : ℕ) : n ≤ ⌊(n : ℝ) * Real.goldenRatio⌋₊ := by
  rw [Nat.le_floor_iff (mul_nonneg (Nat.cast_nonneg n) Real.goldenRatio_pos.le)]
  exact le_mul_of_one_le_right (Nat.cast_nonneg n) Real.one_lt_goldenRatio.le

private lemma floor_mul_goldenRatio_pos {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ ⌊(n : ℝ) * Real.goldenRatio⌋₊ :=
  hn.trans (le_floor_mul_goldenRatio n)

private lemma mem_zeckendorfFibEven_of_mem_minClass {r x : ℕ}
    (hx : x ∈ zeckendorfMinClass (2 * r)) : x ∈ zeckendorfFibEven := by
  rw [mem_zeckendorfMinClass_iff] at hx
  exact mem_zeckendorfFibEven_iff.mpr ⟨2 * r, hx.1, even_two_mul r, hx.2⟩

private lemma fibSuccShift_two_add_one_mem_zeckendorfMinClass_two (k : ℕ) :
    fibSuccShift (fibSuccShift k) + 1 ∈ zeckendorfMinClass 2 := by
  rw [mem_zeckendorfMinClass_iff_add le_rfl]
  refine ⟨fibSuccShift (fibSuccShift k), ?_, by rw [fib_two, add_comm]⟩
  rw [zeckendorfZeroPrefix_eq_range_fibSuccShift_iter]
  exact ⟨k, rfl⟩

private lemma add_goldenRatioSq_div (n : ℕ) :
    ((n : ℝ) + Real.goldenRatio ^ 2) / Real.goldenRatio =
      ((n + 1 : ℕ) : ℝ) / Real.goldenRatio + 1 := by
  have hpos : Real.goldenRatio ≠ 0 := Real.goldenRatio_pos.ne'
  rw [Real.goldenRatio_sq]
  push_cast
  field_simp [hpos]
  ring

private lemma zeckendorfMinClass_two_eq_beatty :
    zeckendorfMinClass 2 =
      {x : ℕ | ∃ n : ℕ,
        x = ⌊((n : ℝ) + Real.goldenRatio ^ 2) / Real.goldenRatio⌋₊ * fib 2 +
          n * fib 3} := by
  ext x
  rw [mem_zeckendorfMinClass_iff_add le_rfl, zeckendorfZeroPrefix_eq_range_fibSuccShift_iter,
    Set.mem_ofPred_eq]
  have hf2 : fib 2 = 1 := rfl
  have hf3 : fib 3 = 2 := rfl
  simp only [Set.mem_range, Function.iterate_succ_apply', Function.iterate_zero_apply]
  have hcalc : ∀ n : ℕ,
      fib 2 + fibSuccShift (fibSuccShift n) =
        ⌊((n : ℝ) + Real.goldenRatio ^ 2) / Real.goldenRatio⌋₊ * fib 2 + n * fib 3 := fun n ↦ by
    rw [hf2, hf3, mul_one, add_goldenRatioSq_div,
      Nat.floor_add_one (div_nonneg (Nat.cast_nonneg _) Real.goldenRatio_pos.le),
      floor_div_goldenRatio_eq, fibSuccShift_two_eq_floor, ← floor_mul_goldenRatio_add (n + 1)]
    have hle := le_floor_mul_goldenRatio (n + 1)
    omega
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, hcalc n⟩
  · rintro ⟨n, rfl⟩
    exact ⟨fibSuccShift (fibSuccShift n), ⟨n, rfl⟩, (hcalc n).symm⟩

private lemma oeisA276885Set_subset_zeckendorfMinClass_two :
    oeisA276885Set ⊆ zeckendorfMinClass 2 := by
  intro x hx
  rw [mem_oeisA276885Set_iff] at hx
  rcases hx with ⟨n, rfl⟩
  have heq : 2 * ⌊(n : ℝ) * Real.goldenRatio⌋₊ + n + 1 =
      fibSuccShift (fibSuccShift ⌊(n : ℝ) * Real.goldenRatio⌋₊) + 1 := by
    rw [fibSuccShift_two_eq_floor, floor_succ_floor_mul_goldenRatio_mul_goldenRatio_sq]
    omega
  rw [heq]
  exact fibSuccShift_two_add_one_mem_zeckendorfMinClass_two _

private lemma mem_zeckendorfMinClass_iff_beatty {m x : ℕ} (hm : 2 ≤ m) :
    x ∈ zeckendorfMinClass m ↔
      ∃ a ≥ (1 : ℕ), x = ⌊(a : ℝ) * Real.goldenRatio⌋₊ * fib m + (a - 1) * fib (m - 1) := by
  have hsq_eq : ∀ m ≥ (2 : ℕ),
      zeckendorfMinClass m =
        {x : ℕ | ∃ n : ℕ,
          x = ⌊((n : ℝ) + Real.goldenRatio ^ 2) / Real.goldenRatio⌋₊ * fib m +
            n * fib (m + 1)} := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact zeckendorfMinClass_two_eq_beatty
    | succ m hm ih =>
      rw [← image_fibSuccShift_zeckendorfMinClass hm, ih]
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨y, ⟨n, rfl⟩, rfl⟩
        exact ⟨n, by
          rw [show m + 1 + 1 = m + 2 from rfl]; exact fibSuccShift_beatty_add_sq_div_fib hm⟩
      · rintro ⟨n, rfl⟩
        exact ⟨_, ⟨n, rfl⟩, by
          rw [show m + 1 + 1 = m + 2 from rfl]; exact fibSuccShift_beatty_add_sq_div_fib hm⟩
  rw [hsq_eq m hm, Set.mem_ofPred_eq]
  have hid : ∀ n : ℕ,
      ⌊((n : ℝ) + Real.goldenRatio ^ 2) / Real.goldenRatio⌋₊ * fib m + n * fib (m + 1) =
        ⌊((n + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ * fib m + n * fib (m - 1) := fun n ↦ by
    have hnn : 0 ≤ ((n + 1 : ℕ) : ℝ) / Real.goldenRatio :=
      div_nonneg (Nat.cast_nonneg _) Real.goldenRatio_pos.le
    have hle := le_floor_mul_goldenRatio (n + 1)
    have hfib : fib (m + 1) = fib (m - 1) + fib m := by
      rw [show m + 1 = (m - 1) + 2 by omega, fib_add_two, Nat.sub_add_cancel (by omega : 1 ≤ m)]
    rw [add_goldenRatioSq_div n, Nat.floor_add_one hnn, floor_div_goldenRatio_eq, hfib, mul_add]
    have h1 : (⌊((n + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ - (n + 1) + 1) * fib m +
        n * fib m = ⌊((n + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ * fib m := by
      rw [← add_mul, show ⌊((n + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ - (n + 1) + 1 + n =
        ⌊((n + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ by omega]
    omega
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n + 1, Nat.succ_pos n, by rw [hid n, Nat.add_sub_cancel]⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
    exact ⟨n, by rw [hid n, Nat.add_sub_cancel]⟩

private lemma floor_mul_goldenRatio_step_bounds (s : ℕ) :
    ⌊(s : ℝ) * Real.goldenRatio⌋₊ + 1 ≤ ⌊((s + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ ∧
      ⌊((s + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ ≤ ⌊(s : ℝ) * Real.goldenRatio⌋₊ + 2 := by
  have hnn : 0 ≤ (s : ℝ) * Real.goldenRatio :=
    mul_nonneg (Nat.cast_nonneg s) Real.goldenRatio_pos.le
  have hnn1 : 0 ≤ ((s + 1 : ℕ) : ℝ) * Real.goldenRatio :=
    mul_nonneg (Nat.cast_nonneg _) Real.goldenRatio_pos.le
  have hle := Nat.floor_le hnn
  have hlt := Nat.lt_floor_add_one ((s : ℝ) * Real.goldenRatio)
  have h1lt : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hlt2 : Real.goldenRatio < 2 := Real.goldenRatio_lt_two
  have hmul : ((s + 1 : ℕ) : ℝ) * Real.goldenRatio =
      (s : ℝ) * Real.goldenRatio + Real.goldenRatio := by
    push_cast
    ring
  constructor
  · rw [Nat.le_floor_iff hnn1, hmul]
    push_cast
    linarith
  · rw [← Nat.lt_succ_iff, Nat.floor_lt hnn1, hmul]
    push_cast
    linarith

private lemma floor_mul_goldenRatio_add_two_ge (s : ℕ) :
    ⌊(s : ℝ) * Real.goldenRatio⌋₊ + 3 ≤ ⌊((s + 2 : ℕ) : ℝ) * Real.goldenRatio⌋₊ := by
  have hnn : 0 ≤ (s : ℝ) * Real.goldenRatio :=
    mul_nonneg (Nat.cast_nonneg s) Real.goldenRatio_pos.le
  have hnn2 : 0 ≤ ((s + 2 : ℕ) : ℝ) * Real.goldenRatio :=
    mul_nonneg (Nat.cast_nonneg _) Real.goldenRatio_pos.le
  have hle := Nat.floor_le hnn
  have h2phi : (3 : ℝ) < 2 * Real.goldenRatio := by
    rw [Real.goldenRatio]
    have hsqrt : (2 : ℝ) < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  rw [Nat.le_floor_iff hnn2]
  have hmul : ((s + 2 : ℕ) : ℝ) * Real.goldenRatio =
      (s : ℝ) * Real.goldenRatio + 2 * Real.goldenRatio := by
    push_cast
    ring
  push_cast
  linarith

private lemma floor_mul_goldenRatio_mono {a b : ℕ} (hab : a ≤ b) :
    ⌊(a : ℝ) * Real.goldenRatio⌋₊ ≤ ⌊(b : ℝ) * Real.goldenRatio⌋₊ :=
  Nat.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) Real.goldenRatio_pos.le)

/-! ### 2. Separation lemma for `A_{2k}` and `B_{2k}^{(1)}` -/

/-- Separation lemma for `A_{2k}` and `B_{2k}^{(1)}`: if `1 ≤ k`, `x ∈ A_{2k}`, and
`y ∈ B_{2k}^{(1)}`, then either `x = y` or `F_{2k} ≤ |x - y|`. -/
theorem abs_sub_ge_of_mem_zeckendorfMinClass_of_mem_cgMinClassOne {k x y : ℕ} (hk : 1 ≤ k)
    (hx : x ∈ zeckendorfMinClass (2 * k)) (hy : y ∈ cgMinClassOne k) :
    x = y ∨ (fib (2 * k) : ℤ) ≤ |(x : ℤ) - (y : ℤ)| := by
  obtain ⟨a, ha, rfl⟩ := (mem_zeckendorfMinClass_iff_beatty (by omega : 2 ≤ 2 * k)).mp hx
  have hy_min : y ∈ cgMinClass k := cgMinClass_eq_union k ▸ Or.inl hy
  rw [chuKanjiVasseur_cgClass hk, Set.mem_ofPred_eq] at hy_min
  rcases hy_min with ⟨n, rfl⟩
  have hn_cases := (cgClass_mem_one_iff hk).mp hy
  have hF_pos : (0 : ℤ) < (fib (2 * k) : ℤ) := by exact_mod_cast fib_pos.mpr (by omega)
  have hG_pos : (0 : ℤ) < (fib (2 * k - 1) : ℤ) := by exact_mod_cast fib_pos.mpr (by omega)
  rcases hn_cases with rfl | ⟨s, hs, rfl⟩
  · simp only [zero_add, one_mul, Nat.cast_zero, zero_div, Nat.floor_zero, zero_mul, add_zero]
    rcases eq_or_lt_of_le ha with rfl | ha2
    · left
      have hf1 : ⌊((1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ = 1 := by
        rw [Nat.cast_one, one_mul, Nat.floor_eq_iff Real.goldenRatio_pos.le]
        exact ⟨by exact_mod_cast Real.one_lt_goldenRatio.le,
          by exact_mod_cast Real.goldenRatio_lt_two⟩
      rw [hf1]
      simp
    · right
      have h2le : 2 ≤ ⌊(a : ℝ) * Real.goldenRatio⌋₊ := by
        have hfl2 : 2 ≤ ⌊((2 : ℕ) : ℝ) * Real.goldenRatio⌋₊ := by
          rw [Nat.le_floor_iff (mul_nonneg (Nat.cast_nonneg _) Real.goldenRatio_pos.le)]
          have h1lt : (1 : ℝ) < Real.goldenRatio := Real.one_lt_goldenRatio
          push_cast
          linarith
        exact hfl2.trans (floor_mul_goldenRatio_mono ha2)
      have hge : 2 * fib (2 * k) ≤
          ⌊(a : ℝ) * Real.goldenRatio⌋₊ * fib (2 * k) + (a - 1) * fib (2 * k - 1) := by
        have hmul := Nat.mul_le_mul_right (fib (2 * k)) h2le
        omega
      have hdiff : (fib (2 * k) : ℤ) ≤
          ((⌊(a : ℝ) * Real.goldenRatio⌋₊ * fib (2 * k) + (a - 1) * fib (2 * k - 1) : ℕ) : ℤ) -
            (fib (2 * k) : ℤ) := by
        omega
      exact hdiff.trans (le_abs_self _)
  · rw [floor_div_goldenRatio_succ_floor_mul hs]
    set F : ℤ := (fib (2 * k) : ℤ)
    set G : ℤ := (fib (2 * k - 1) : ℤ)
    set fa : ℤ := (⌊(a : ℝ) * Real.goldenRatio⌋₊ : ℤ)
    set fs : ℤ := (⌊(s : ℝ) * Real.goldenRatio⌋₊ : ℤ)
    have hdiff_eq :
        ((⌊(a : ℝ) * Real.goldenRatio⌋₊ * fib (2 * k) + (a - 1) * fib (2 * k - 1) : ℕ) : ℤ) -
          (((⌊(s : ℝ) * Real.goldenRatio⌋₊ + 1 + 1) * fib (2 * k) + s * fib (2 * k - 1) :
            ℕ) : ℤ) =
          (fa - fs - 2) * F + ((a : ℤ) - 1 - (s : ℤ)) * G := by
      have ha1 : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by omega
      push_cast
      rw [ha1]
      dsimp [F, G, fa, fs]
      ring
    rcases lt_trichotomy a (s + 1) with hlt | rfl | hgt
    · right
      have hfa_le : fa ≤ fs := by
        dsimp [fa, fs]; exact_mod_cast floor_mul_goldenRatio_mono (by omega : a ≤ s)
      have hmul1 : (fa - fs - 2) * F ≤ (-2) * F :=
        mul_le_mul_of_nonneg_right (by omega) hF_pos.le
      have hmul2 : ((a : ℤ) - 1 - (s : ℤ)) * G ≤ (-1) * G :=
        mul_le_mul_of_nonneg_right (by omega) hG_pos.le
      rw [hdiff_eq]
      exact (by linarith : F ≤ -((fa - fs - 2) * F + ((a : ℤ) - 1 - (s : ℤ)) * G)).trans
        (neg_le_abs _)
    · obtain ⟨hstep_lo, hstep_hi⟩ := floor_mul_goldenRatio_step_bounds s
      have hfa_lo : fs + 1 ≤ fa := by dsimp [fa, fs]; exact_mod_cast hstep_lo
      have hfa_hi : fa ≤ fs + 2 := by dsimp [fa, fs]; exact_mod_cast hstep_hi
      rcases (by omega : fa = fs + 1 ∨ fa = fs + 2) with h1 | h2
      · right
        rw [hdiff_eq, h1]
        have heq : (fs + 1 - fs - 2) * F + (((s + 1 : ℕ) : ℤ) - 1 - (s : ℤ)) * G = -F := by
          push_cast; ring
        rw [heq, abs_neg, abs_of_pos hF_pos]
      · left
        have hzero : (fa - fs - 2) * F + (((s + 1 : ℕ) : ℤ) - 1 - (s : ℤ)) * G = 0 := by
          rw [h2]; push_cast; ring
        rw [hzero] at hdiff_eq
        omega
    · right
      have hfa_ge : fs + 3 ≤ fa := by
        dsimp [fa, fs]
        exact_mod_cast (floor_mul_goldenRatio_add_two_ge s).trans (floor_mul_goldenRatio_mono hgt)
      have hmul1 : 1 * F ≤ (fa - fs - 2) * F := mul_le_mul_of_nonneg_right (by omega) hF_pos.le
      have hmul2 : 1 * G ≤ ((a : ℤ) - 1 - (s : ℤ)) * G :=
        mul_le_mul_of_nonneg_right (by omega) hG_pos.le
      rw [hdiff_eq]
      exact (by linarith : F ≤ (fa - fs - 2) * F + ((a : ℤ) - 1 - (s : ℤ)) * G).trans
        (le_abs_self _)

/-! ### 3. Bustos et al. Theorem 1.2 and intersection `A_{2k} ∩ B_{2k}^{(1)}` -/

private lemma zeckendorfMinClass_two_inter_cgMinClassOne_one :
    zeckendorfMinClass 2 ∩ cgMinClassOne 1 = oeisA276885Set := by
  ext x
  rw [Set.mem_inter_iff]
  constructor
  · rintro ⟨hx_z, hx_cg⟩
    have hx_ev : x ∈ zeckendorfFibEven := mem_zeckendorfFibEven_of_mem_minClass (r := 1) hx_z
    have hx_b2 : x ∈ cgMinClass 1 := cgMinClass_eq_union 1 ▸ Or.inl hx_cg
    rw [fibEven_eq_compl_cgMinClass_union_sc, Set.mem_union] at hx_ev
    rcases hx_ev with hcompl | hsc
    · exact (hcompl.2 hx_b2).elim
    · exact hsc
  · intro hx_sc
    refine ⟨oeisA276885Set_subset_zeckendorfMinClass_two hx_sc, ?_⟩
    rw [mem_oeisA276885Set_iff] at hx_sc
    rcases hx_sc with ⟨m, rfl⟩
    rw [cgMinClassOne_one_eq, Set.mem_ofPred_eq]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact Or.inl (by simp)
    · refine Or.inr ⟨⌊(m : ℝ) * Real.goldenRatio⌋₊, floor_mul_goldenRatio_pos hm, ?_⟩
      rw [cgDoubleShift_eq_floor_add_one (floor_mul_goldenRatio_pos hm),
        ← floor_mul_goldenRatio_add, floor_floor_mul_goldenRatio_mul_goldenRatio hm]
      have h1 := floor_mul_goldenRatio_pos hm
      omega

private lemma image_cgDoubleShift_inter {k : ℕ} (hk : 1 ≤ k) :
    cgDoubleShift '' (zeckendorfMinClass (2 * k) ∩ cgMinClassOne k) =
      zeckendorfMinClass (2 * (k + 1)) ∩ cgMinClassOne (k + 1) := by
  ext y
  rw [Set.mem_image, Set.mem_inter_iff]
  constructor
  · rintro ⟨x, ⟨hx_z, hx_cg⟩, rfl⟩
    have hx_pos : 0 < x := pos_of_mem_zeckendorfMinClass hx_z
    have hx_ev : x ∈ zeckendorfFibEven := mem_zeckendorfFibEven_of_mem_minClass hx_z
    refine ⟨?_, (image_cgDoubleShift_cgMinClassOne hk) ▸ ⟨x, hx_cg, rfl⟩⟩
    rw [(cgDoubleShift_eq_fibSuccShift_two_iff_mem_fibEven hx_pos).mpr hx_ev,
      show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      ← image_fibSuccShift_zeckendorfMinClass (by omega : 2 ≤ 2 * k + 1),
      ← image_fibSuccShift_zeckendorfMinClass (by omega : 2 ≤ 2 * k)]
    exact ⟨fibSuccShift x, ⟨x, hx_z, rfl⟩, rfl⟩
  · rintro ⟨hy_z, hy_cg⟩
    rw [← image_cgDoubleShift_cgMinClassOne hk] at hy_cg
    rcases hy_cg with ⟨x, hx_cg, rfl⟩
    have hx_min : x ∈ cgMinClass k := by rw [cgMinClass_eq_union]; exact Or.inl hx_cg
    have hx_pos : 0 < x := pos_of_mem_cgMinClass hx_min
    have hx_ev : x ∈ zeckendorfFibEven := by
      by_contra hnot
      have hmem : x ∈ zeckendorfFibEven ∪ zeckendorfFibOdd :=
        zeckendorfFibEven_union_zeckendorfFibOdd ▸ hx_pos
      rcases hmem with hev | hod
      · exact hnot hev
      · have h2 : cgDoubleShift x ∈ zeckendorfMinClass 2 := by
          rw [(cgDoubleShift_eq_fibSuccShift_two_add_one_iff_mem_fibOdd hx_pos).mpr hod]
          exact fibSuccShift_two_add_one_mem_zeckendorfMinClass_two x
        exact Set.disjoint_left.mp (zeckendorfMinClass_disjoint (by omega : 2 ≠ 2 * (k + 1)))
          h2 hy_z
    rw [(cgDoubleShift_eq_fibSuccShift_two_iff_mem_fibEven hx_pos).mpr hx_ev,
      show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      ← image_fibSuccShift_zeckendorfMinClass (by omega : 2 ≤ 2 * k + 1),
      ← image_fibSuccShift_zeckendorfMinClass (by omega : 2 ≤ 2 * k)] at hy_z
    rcases hy_z with ⟨z, ⟨x', hx'_z, rfl⟩, heq⟩
    exact ⟨x, ⟨fibSuccShift_injective (fibSuccShift_injective heq) ▸ hx'_z, hx_cg⟩, rfl⟩

/-- Intersection identity for `A_{2k}` and `B_{2k}^{(1)}`: for every `1 ≤ k`,
`A_{2k} ∩ B_{2k}^{(1)} = {n * F_{2k} + ⌊(n - 1) * φ⌋₊ * F_{2k+1} : n > 0}`. -/
theorem zeckendorfMinClass_inter_cgMinClassOne_eq {k : ℕ} (hk : 1 ≤ k) :
    zeckendorfMinClass (2 * k) ∩ cgMinClassOne k =
      {x : ℕ | ∃ n > (0 : ℕ),
        x = n * fib (2 * k) + ⌊((n - 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ * fib (2 * k + 1)} := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [zeckendorfMinClass_two_inter_cgMinClassOne_one]
    ext x
    rw [mem_oeisA276885Set_iff, Set.mem_ofPred_eq]
    have hf2 : fib 2 = 1 := rfl
    have hf3 : fib 3 = 2 := rfl
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨m + 1, Nat.succ_pos m, by rw [Nat.add_sub_cancel, mul_one, hf2, hf3]; omega⟩
    · rintro ⟨n, _, rfl⟩
      refine ⟨n - 1, ?_⟩
      rw [mul_one, hf2, hf3]
      omega
  | succ k hk ih =>
    rw [← image_cgDoubleShift_inter hk, ih]
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    have hstep : ∀ m : ℕ,
        cgDoubleShift ((m + 1) * fib (2 * k) + ⌊(m : ℝ) * Real.goldenRatio⌋₊ * fib (2 * k + 1)) =
          (m + 1) * fib (2 * (k + 1)) +
            ⌊(m : ℝ) * Real.goldenRatio⌋₊ * fib (2 * (k + 1) + 1) := fun m ↦ by
      have hx_inter : (m + 1) * fib (2 * k) +
          ⌊(m : ℝ) * Real.goldenRatio⌋₊ * fib (2 * k + 1) ∈
            zeckendorfMinClass (2 * k) ∩ cgMinClassOne k := by
        rw [ih]
        exact ⟨m + 1, Nat.succ_pos m, by rw [Nat.add_sub_cancel]⟩
      have hx_pos : 0 < _ := pos_of_mem_zeckendorfMinClass hx_inter.1
      have hx_ev : _ ∈ zeckendorfFibEven := mem_zeckendorfFibEven_of_mem_minClass hx_inter.1
      rw [(cgDoubleShift_eq_fibSuccShift_two_iff_mem_fibEven hx_pos).mpr hx_ev]
      have h1 := fibSuccShift_succ_mul_add_beatty_fib (n := m) (m := 2 * k) (by omega)
      have h2 := fibSuccShift_succ_mul_add_beatty_fib (n := m) (m := 2 * k + 1) (by omega)
      rw [h1, h2, show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
        show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega]
    constructor
    · rintro ⟨x, ⟨n, _, rfl⟩, rfl⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel, hstep m]
      exact ⟨m + 1, Nat.succ_pos m, by rw [Nat.add_sub_cancel]⟩
    · rintro ⟨n, _, rfl⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      refine ⟨_, ⟨m + 1, Nat.succ_pos m, by rw [Nat.add_sub_cancel]⟩, ?_⟩
      rw [Nat.add_sub_cancel, hstep m]

/-- Joint Zeckendorf and Chung–Graham characterization (Bustos et al.): for every `1 ≤ k`, the set
of positive integers containing `F_{2k}` in both their Zeckendorf and Chung–Graham representations
is `{j + n * F_{2k} + ⌊(n - 1) * φ⌋₊ * F_{2k+1} : j < F_{2k-1}, n > 0}`. -/
theorem bustos_zeckendorf_and_cgClassOne {k : ℕ} (hk : 1 ≤ k) :
    {m : ℕ | 0 < m ∧ 2 * k ∈ m.zeckendorf ∧ cgDigit m (k - 1) = 1} =
      {z : ℕ | ∃ j < fib (2 * k - 1), ∃ n > (0 : ℕ),
        z = j + n * fib (2 * k) + ⌊((n - 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ * fib (2 * k + 1)} := by
  ext m
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, hm_z, hm_cg⟩
    obtain ⟨j₁, hj₁, x, hx_min, hm_eq1⟩ :=
      (mem_zeckendorf_iff_exists_add (by omega : 2 ≤ 2 * k)).mp hm_z
    obtain ⟨j₂, hj₂, y, hy_min, hm_eq2⟩ := exists_add_of_cgDigit_eq_one hk hm_cg
    have hsep := abs_sub_ge_of_mem_zeckendorfMinClass_of_mem_cgMinClassOne hk hx_min hy_min
    have hxy_diff : (x : ℤ) - (y : ℤ) = (j₂ : ℤ) - (j₁ : ℤ) := by omega
    have hj₁_lt : j₁ < fib (2 * k) :=
      lt_of_lt_of_le hj₁ (fib_mono (by omega : 2 * k - 1 ≤ 2 * k))
    have habs_lt : |(x : ℤ) - (y : ℤ)| < (fib (2 * k) : ℤ) := by
      rw [hxy_diff, abs_lt]
      omega
    have hxy : x = y := by
      rcases hsep with heq | hge
      · exact heq
      · omega
    have hx_inter : x ∈ zeckendorfMinClass (2 * k) ∩ cgMinClassOne k := ⟨hx_min, hxy ▸ hy_min⟩
    rw [zeckendorfMinClass_inter_cgMinClassOne_eq hk, Set.mem_ofPred_eq] at hx_inter
    rcases hx_inter with ⟨n, hn, rfl⟩
    exact ⟨j₁, hj₁, n, hn, by omega⟩
  · rintro ⟨j, hj, n, hn, rfl⟩
    set x := n * fib (2 * k) + ⌊((n - 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ * fib (2 * k + 1)
    have hx_inter : x ∈ zeckendorfMinClass (2 * k) ∩ cgMinClassOne k :=
      (zeckendorfMinClass_inter_cgMinClassOne_eq hk).symm ▸ ⟨n, hn, rfl⟩
    have hx_pos : 0 < x := pos_of_mem_zeckendorfMinClass hx_inter.1
    have hsum : j + n * fib (2 * k) +
        ⌊((n - 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ * fib (2 * k + 1) = j + x := by
      dsimp [x]
      omega
    rw [hsum]
    refine ⟨by omega, ?_, cgDigit_add_eq_one_of_lt_fib_odd hk hj hx_inter.2⟩
    exact (mem_zeckendorf_iff_exists_add (by omega : 2 ≤ 2 * k)).mpr ⟨j, hj, x, hx_inter.1, rfl⟩

end Papers.arxiv_2507_06162
