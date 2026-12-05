module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lai Jiang, Xiao-Hui Li, Zhen Liang, Huo-Jun
   Ruan, "Box dimension of the graphs of recurrent fractal interpolation functions",
   arXiv:2510.02754, https://arxiv.org/abs/2510.02754. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02754.ExampleMatrices

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Section 6 Infinite Variation and Exact Box Dimension of the Example RFIF

Completes Section 6 (`L1843-L1924`) of `RFIF-JLLR-1002.tex` for `exampleRFIF`: proves infinite
total variation on $B_{2, 1} = [2/3, 1]$, on $I_5 = [2/3, 5/6]$, and on $I_4 = [1/2, 2/3]$, and
determines the exact box dimension $\dim_B \Gamma f = 1 + \log \overline{\rho}_1 / \log 3$.

## Main declarations

- `Papers.arxiv_2510_02754.ExampleRFIF.exampleRFIF_eVariationOn_two_eq_top`
- `Papers.arxiv_2510_02754.ExampleRFIF.exampleRFIF_eVariationOn_I4_eq_top`
- `Papers.arxiv_2510_02754.ExampleRFIF.exampleRFIF_eVariationOn_I3_eq_top`
- `Papers.arxiv_2510_02754.ExampleRFIF.exampleRFIF_boxDim_eq`

## Source correspondence

- `RFIF-JLLR-1002.tex`:
  - Section 6 (`L1843-L1924`): infinite variation on $B_{2, 1}$, $I_5$, $I_4$, and exact box
    dimension $\dim_B \Gamma f = 1 + \log \overline{\rho}_1 / \log 3$.
-/

public section

namespace Papers.arxiv_2510_02754

open Filter Metric Set
open scoped ENNReal Matrix NNReal Topology

namespace ExampleRFIF

section InfiniteVariationProof

private lemma rfifFun_abs_bound_on_two :
    absSupOn exampleRFIF.toRFIFData.rfifFun (Icc (2 / 3) 1) ≤ 41 / 19 := by
  let f := exampleRFIF.toRFIFData.rfifFun
  have htot4 : Icc (2 / 3 : ℝ) (5 / 6) ⊆ exampleRFIF.totalInterval := by
    rw [exampleRFIF_totalInterval_eq]; exact Icc_subset_Icc (by norm_num) (by norm_num)
  have htot5 : Icc (5 / 6 : ℝ) 1 ⊆ exampleRFIF.totalInterval := by
    rw [exampleRFIF_totalInterval_eq]; exact Icc_subset_Icc (by norm_num) (by norm_num)
  have hc4 : ContinuousOn f (Icc (2 / 3) (5 / 6)) :=
    exampleRFIF.toRFIFData.continuousOn_rfifFun.mono htot4
  have hc5 : ContinuousOn f (Icc (5 / 6) 1) :=
    exampleRFIF.toRFIFData.continuousOn_rfifFun.mono htot5
  obtain ⟨xm5, hxm5_mem, hm5⟩ := isCompact_Icc.exists_isMinOn ⟨2 / 3, by norm_num⟩ hc4
  obtain ⟨xM5, hxM5_mem, hM5⟩ := isCompact_Icc.exists_isMaxOn ⟨2 / 3, by norm_num⟩ hc4
  obtain ⟨xm6, hxm6_mem, hm6⟩ := isCompact_Icc.exists_isMinOn ⟨5 / 6, by norm_num⟩ hc5
  obtain ⟨xM6, hxM6_mem, hM6⟩ := isCompact_Icc.exists_isMaxOn ⟨5 / 6, by norm_num⟩ hc5
  let m5 := f xm5; let M5 := f xM5; let m6 := f xm6; let M6 := f xM6
  have hf56 : f (5 / 6) = 0 := by
    have h5 : (5 / 6 : ℝ) = exampleRFIF.x 5 := by
      rw [exampleRFIF_x_eq, exampleRFIF_fin6_5]; norm_num
    rw [h5]
    change exampleRFIF.toRFIFData.rfifFun (exampleRFIF.x 5) = 0
    rw [exampleRFIF.toRFIFData.rfifFun_x 5, exampleRFIF_y_eq, exampleRFIF_fin6_5]
    norm_num
  have hm5_0 : m5 ≤ 0 := hf56 ▸ hm5 ⟨by norm_num, by norm_num⟩
  have hM5_0 : 0 ≤ M5 := hf56 ▸ hM5 ⟨by norm_num, by norm_num⟩
  have hm6_0 : m6 ≤ 0 := hf56 ▸ hm6 ⟨by norm_num, by norm_num⟩
  have hM6_0 : 0 ≤ M6 := hf56 ▸ hM6 ⟨by norm_num, by norm_num⟩
  have hD4_eq : exampleRFIF.domainInterval 4 = Icc (2 / 3) 1 :=
    (exampleRFIF_domainInterval_of_val 4).2.2.2.2.1 exampleRFIF_fin4
  have hI4_eq : exampleRFIF.subinterval 4 = Icc (2 / 3) (5 / 6) := by
    rw [exampleRFIF_subinterval_eq, exampleRFIF_fin4]; norm_num
  have hD5_eq : exampleRFIF.domainInterval 5 = Icc (2 / 3) 1 :=
    (exampleRFIF_domainInterval_of_val 5).2.2.2.2.2 exampleRFIF_fin5
  have hI5_eq : exampleRFIF.subinterval 5 = Icc (5 / 6) 1 := by
    rw [exampleRFIF_subinterval_eq, exampleRFIF_fin5]; norm_num
  have hstep4 : ∀ x ∈ Icc (2 / 3 : ℝ) (5 / 6),
      ((23 / 30 * m5 - 4 / 15 ≤ f x ∨ 5 / 6 * m6 - 5 / 6 ≤ f x) ∧
       (f x ≤ 23 / 30 * M5 + 3 / 10 ∨ f x ≤ 5 / 6 * M6 - 4 / 15)) := fun x hx ↦ by
    rw [← hI4_eq, RFIFData.subinterval_def, ← (exampleRFIF.hL_bij 4).image_eq,
      ← RFIFData.domainInterval_def, hD4_eq] at hx
    obtain ⟨u, huD, rfl⟩ := hx
    have hrec := exampleRFIF.rfifFun_domainMap_eq 4 (hD4_eq ▸ huD)
    change f (exampleRFIF.L 4 u) = exampleRFIF.S 4 u * f u + exampleRFIF.q 4 u at hrec
    have hS_eq : exampleRFIF.S 4 u = 2 / 5 * u + 13 / 30 :=
      (exampleRFIF_S_of_val 4 u).2.2.2.2.1 exampleRFIF_fin4
    have hq_eq : exampleRFIF.q 4 u = -17 / 5 * u + 77 / 30 :=
      (exampleRFIF_q_of_val 4 u).2.2.2.2.1 exampleRFIF_fin4
    rw [hrec, hS_eq, hq_eq]
    rcases le_total u (5 / 6) with hu4 | hu5
    · have hfu_lo : m5 ≤ f u := hm5 ⟨huD.1, hu4⟩
      have hfu_hi : f u ≤ M5 := hM5 ⟨huD.1, hu4⟩
      have hS_lo : 7 / 10 ≤ 2 / 5 * u + 13 / 30 := by linarith [huD.1]
      have hS_hi : 2 / 5 * u + 13 / 30 ≤ 23 / 30 := by linarith [hu4]
      have h1 : 23 / 30 * m5 ≤ (2 / 5 * u + 13 / 30) * f u := by nlinarith
      have h2 : (2 / 5 * u + 13 / 30) * f u ≤ 23 / 30 * M5 := by nlinarith
      exact ⟨Or.inl (by linarith [hu4]), Or.inl (by linarith [huD.1])⟩
    · have hfu_lo : m6 ≤ f u := hm6 ⟨hu5, huD.2⟩
      have hfu_hi : f u ≤ M6 := hM6 ⟨hu5, huD.2⟩
      have hS_lo : 23 / 30 ≤ 2 / 5 * u + 13 / 30 := by linarith [hu5]
      have hS_hi : 2 / 5 * u + 13 / 30 ≤ 5 / 6 := by linarith [huD.2]
      have h1 : 5 / 6 * m6 ≤ (2 / 5 * u + 13 / 30) * f u := by nlinarith
      have h2 : (2 / 5 * u + 13 / 30) * f u ≤ 5 / 6 * M6 := by nlinarith
      exact ⟨Or.inr (by linarith [huD.2]), Or.inr (by linarith [hu5])⟩
  have hstep5 : ∀ x ∈ Icc (5 / 6 : ℝ) 1,
      ((-1 / 2 * M5 + 1 ≤ f x ∨ -1 / 2 * M6 + 1 / 2 ≤ f x) ∧
       (f x ≤ -1 / 2 * m5 + 3 / 2 ∨ f x ≤ -1 / 2 * m6 + 1)) := fun x hx ↦ by
    rw [← hI5_eq, RFIFData.subinterval_def, ← (exampleRFIF.hL_bij 5).image_eq,
      ← RFIFData.domainInterval_def, hD5_eq] at hx
    obtain ⟨u, huD, rfl⟩ := hx
    have hrec := exampleRFIF.rfifFun_domainMap_eq 5 (hD5_eq ▸ huD)
    change f (exampleRFIF.L 5 u) = exampleRFIF.S 5 u * f u + exampleRFIF.q 5 u at hrec
    have hS_eq : exampleRFIF.S 5 u = -1 / 2 :=
      (exampleRFIF_S_of_val 5 u).2.2.2.2.2 exampleRFIF_fin5
    have hq_eq : exampleRFIF.q 5 u = -3 * u + 7 / 2 :=
      (exampleRFIF_q_of_val 5 u).2.2.2.2.2 exampleRFIF_fin5
    rw [hrec, hS_eq, hq_eq]
    rcases le_total u (5 / 6) with hu4 | hu5
    · have hfu_lo : m5 ≤ f u := hm5 ⟨huD.1, hu4⟩
      have hfu_hi : f u ≤ M5 := hM5 ⟨huD.1, hu4⟩
      exact ⟨Or.inl (by linarith [hu4]), Or.inl (by linarith [huD.1])⟩
    · have hfu_lo : m6 ≤ f u := hm6 ⟨hu5, huD.2⟩
      have hfu_hi : f u ≤ M6 := hM6 ⟨hu5, huD.2⟩
      exact ⟨Or.inr (by linarith [huD.2]), Or.inr (by linarith [hu5])⟩
  have h1 := (hstep4 xM5 hxM5_mem).2
  have h2 := (hstep4 xm5 hxm5_mem).1
  have h3 := (hstep5 xM6 hxM6_mem).2
  have h4 := (hstep5 xm6 hxm6_mem).1
  have hbds : M5 ≤ 31 / 19 ∧ -25 / 19 ≤ m5 ∧ M6 ≤ 41 / 19 ∧ -11 / 19 ≤ m6 := by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  dsimp only [m5, M5, m6, M6] at hbds
  rw [absSupOn_def]
  refine csSup_le ⟨|f (2 / 3)|, 2 / 3, ⟨by norm_num, by norm_num⟩, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  change |f x| ≤ 41 / 19
  rcases le_total x (5 / 6) with hx4 | hx5
  · exact abs_le.mpr ⟨(by norm_num : -(41 / 19 : ℝ) ≤ -25 / 19).trans
        (hbds.2.1.trans (hm5 ⟨hx.1, hx4⟩)),
      (hM5 ⟨hx.1, hx4⟩).trans (hbds.1.trans (by norm_num))⟩
  · exact abs_le.mpr ⟨(by norm_num : -(41 / 19 : ℝ) ≤ -11 / 19).trans
        (hbds.2.2.2.trans (hm6 ⟨hx5, hx.2⟩)),
      (hM6 ⟨hx5, hx.2⟩).trans (hbds.2.2.1.trans (by norm_num))⟩

private def stepList (s : ℕ) (st : List ℤ × ℤ) : List ℤ × ℤ :=
  let P := (2 : ℕ) ^ s
  let Pz := (P : ℤ)
  let xs := st.1
  let M := st.2
  let left := (List.range (P + 1)).map fun (k : ℕ) ↦
    (21 * Pz + 4 * (k : ℤ)) * xs.getD k 0 + (9 * Pz - 34 * (k : ℤ)) * M
  let right := (List.range P).map fun (j₀ : ℕ) ↦
    let j := j₀ + 1
    (-15 * Pz) * xs.getD (P - j) 0 + 15 * (Pz + 2 * (j : ℤ)) * M
  (left ++ right, 30 * Pz * M)

private def recList : ℕ → List ℤ × ℤ
  | 0 => ([1, 1], 1)
  | s + 1 => stepList s (recList s)

private lemma recList_spec : ∀ s : ℕ,
    0 < (recList s).2 ∧ (recList s).1.length = 2 ^ s + 1 ∧
      ∀ k : ℕ, k ≤ 2 ^ s →
        ((recList s).1.getD k 0 : ℝ) = ((recList s).2 : ℝ) *
          exampleRFIF.toRFIFData.rfifFun (2 / 3 + (k : ℝ) / (3 * (2 : ℝ) ^ s)) := by
  intro s
  induction s with
  | zero =>
    refine ⟨by norm_num [recList], by decide, fun k hk ↦ ?_⟩
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · have h4 : (2 / 3 : ℝ) + ((0 : ℕ) : ℝ) / (3 * (2 : ℝ) ^ 0) = exampleRFIF.x 4 := by
        rw [exampleRFIF_x_eq, exampleRFIF_fin6_4]; norm_num
      rw [h4, exampleRFIF.toRFIFData.rfifFun_x 4, exampleRFIF_y_eq, exampleRFIF_fin6_4]
      norm_num [recList]
    · have h6 : (2 / 3 : ℝ) + ((1 : ℕ) : ℝ) / (3 * (2 : ℝ) ^ 0) = exampleRFIF.x 6 := by
        rw [exampleRFIF_x_eq, exampleRFIF_fin6_6]; norm_num
      rw [h6, exampleRFIF.toRFIFData.rfifFun_x 6, exampleRFIF_y_eq, exampleRFIF_fin6_6]
      norm_num [recList]
  | succ s ih =>
    rcases ih with ⟨hM_pos, hlen, hval⟩
    have hM' : 0 < (recList (s + 1)).2 := by
      dsimp only [recList, stepList]
      have hP : (0 : ℤ) < ((2 ^ s : ℕ) : ℤ) := by positivity
      positivity
    have hlen' : (recList (s + 1)).1.length = 2 ^ (s + 1) + 1 := by
      dsimp only [recList, stepList]
      rw [List.length_append, List.length_map, List.length_map, List.length_range,
        List.length_range, pow_succ]
      omega
    refine ⟨hM', hlen', fun k hk ↦ ?_⟩
    dsimp only [recList, stepList]
    have hleft_len : ((List.range (2 ^ s + 1)).map fun (k' : ℕ) ↦
        (21 * ((2 ^ s : ℕ) : ℤ) + 4 * (k' : ℤ)) * (recList s).1.getD k' 0 +
          (9 * ((2 ^ s : ℕ) : ℤ) - 34 * (k' : ℤ)) * (recList s).2).length = 2 ^ s + 1 := by
      rw [List.length_map, List.length_range]
    rcases le_or_gt k (2 ^ s) with hk_le | hk_gt
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← List.getD_eq_getElem?_getD]
      have hk_lt : k < 2 ^ s + 1 := by omega
      have hget : (((List.range (2 ^ s + 1)).map fun (k' : ℕ) ↦
            (21 * ((2 ^ s : ℕ) : ℤ) + 4 * (k' : ℤ)) * (recList s).1.getD k' 0 +
              (9 * ((2 ^ s : ℕ) : ℤ) - 34 * (k' : ℤ)) * (recList s).2).getD k 0) =
          (21 * ((2 ^ s : ℕ) : ℤ) + 4 * (k : ℤ)) * (recList s).1.getD k 0 +
            (9 * ((2 ^ s : ℕ) : ℤ) - 34 * (k : ℤ)) * (recList s).2 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk_lt]
        rfl
      rw [hget]
      set u : ℝ := 2 / 3 + (k : ℝ) / (3 * (2 : ℝ) ^ s)
      have huD : u ∈ exampleRFIF.domainInterval 4 := by
        rw [(exampleRFIF_domainInterval_of_val 4).2.2.2.2.1 exampleRFIF_fin4, mem_Icc]
        have h2s : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
        have hks : (k : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast hk_le
        refine ⟨by dsimp [u]; norm_num; positivity, ?_⟩
        dsimp [u]
        have hdiv : (k : ℝ) / (3 * (2 : ℝ) ^ s) ≤ 1 / 3 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      have hL4 : exampleRFIF.L 4 u = 2 / 3 + (k : ℝ) / (3 * (2 : ℝ) ^ (s + 1)) := by
        rw [(exampleRFIF_L_of_val 4 u).2.2.2.2.1 exampleRFIF_fin4, pow_succ]
        dsimp only [u]; field_simp; ring
      have hrec := exampleRFIF.rfifFun_domainMap_eq 4 huD
      rw [hL4] at hrec
      rw [hrec]
      push_cast
      have ih_k := hval k hk_le
      dsimp only [u] at ih_k ⊢
      have hS4 : exampleRFIF.S 4 u =
          ((21 * (2 : ℝ) ^ s + 4 * (k : ℝ)) / (30 * (2 : ℝ) ^ s)) := by
        rw [(exampleRFIF_S_of_val 4 u).2.2.2.2.1 exampleRFIF_fin4]
        dsimp only [u]; field_simp; ring
      have hq4 : exampleRFIF.q 4 u =
          ((9 * (2 : ℝ) ^ s - 34 * (k : ℝ)) / (30 * (2 : ℝ) ^ s)) := by
        rw [(exampleRFIF_q_of_val 4 u).2.2.2.2.1 exampleRFIF_fin4]
        dsimp only [u]; field_simp; ring
      rw [hS4, hq4, ih_k]
      have h2s : (2 : ℝ) ^ s ≠ 0 := by positivity
      field_simp
    · have hk2 : k ≤ 2 * 2 ^ s := by rw [pow_succ'] at hk; omega
      let j₀ := k - (2 ^ s + 1)
      have hj₀_lt : j₀ < 2 ^ s := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hleft_len,
        ← List.getD_eq_getElem?_getD]
      have hget : (((List.range (2 ^ s)).map fun (j' : ℕ) ↦
            let j := j' + 1
            (-15 * ((2 ^ s : ℕ) : ℤ)) * (recList s).1.getD (2 ^ s - j) 0 +
              15 * (((2 ^ s : ℕ) : ℤ) + 2 * (j : ℤ)) * (recList s).2).getD j₀ 0) =
          (-15 * ((2 ^ s : ℕ) : ℤ)) * (recList s).1.getD (2 ^ s - (j₀ + 1)) 0 +
            15 * (((2 ^ s : ℕ) : ℤ) + 2 * ((j₀ + 1 : ℕ) : ℤ)) * (recList s).2 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj₀_lt]
        rfl
      change _ = _
      have hj₀_eq : k - (2 ^ s + 1) = j₀ := rfl
      rw [hj₀_eq, hget]
      let p := 2 ^ s - (j₀ + 1)
      have hp_le : p ≤ 2 ^ s := Nat.sub_le _ _
      have hp_eq : (p : ℝ) = (2 : ℝ) ^ s - ((j₀ : ℝ) + 1) := by
        dsimp [p]
        have hsub : j₀ + 1 ≤ 2 ^ s := by omega
        rw [Nat.cast_sub hsub, Nat.cast_add, Nat.cast_one, Nat.cast_pow]; norm_num
      have hk_eq : (k : ℝ) = (2 : ℝ) ^ s + ((j₀ : ℝ) + 1) := by
        have : k = 2 ^ s + (j₀ + 1) := by omega
        exact_mod_cast this
      set u : ℝ := 2 / 3 + (p : ℝ) / (3 * (2 : ℝ) ^ s)
      have huD : u ∈ exampleRFIF.domainInterval 5 := by
        rw [(exampleRFIF_domainInterval_of_val 5).2.2.2.2.2 exampleRFIF_fin5, mem_Icc]
        have h2s : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
        have hps : (p : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast hp_le
        refine ⟨by dsimp [u]; norm_num; positivity, ?_⟩
        dsimp [u]
        have hdiv : (p : ℝ) / (3 * (2 : ℝ) ^ s) ≤ 1 / 3 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      have hL5 : exampleRFIF.L 5 u = 2 / 3 + (k : ℝ) / (3 * (2 : ℝ) ^ (s + 1)) := by
        rw [(exampleRFIF_L_of_val 5 u).2.2.2.2.2 exampleRFIF_fin5]
        dsimp only [u]; rw [hp_eq, hk_eq, pow_succ]; field_simp; ring
      have hrec := exampleRFIF.rfifFun_domainMap_eq 5 huD
      rw [hL5] at hrec
      rw [hrec]
      push_cast
      have ih_p := hval p hp_le
      dsimp only [u] at ih_p ⊢
      have hS5 : exampleRFIF.S 5 u = (-15 * (2 : ℝ) ^ s) / (30 * (2 : ℝ) ^ s) := by
        rw [(exampleRFIF_S_of_val 5 u).2.2.2.2.2 exampleRFIF_fin5]
        have h2s : (2 : ℝ) ^ s ≠ 0 := by positivity
        field_simp; ring
      have hq5 : exampleRFIF.q 5 u =
          (15 * ((2 : ℝ) ^ s + 2 * ((j₀ : ℝ) + 1))) / (30 * (2 : ℝ) ^ s) := by
        rw [(exampleRFIF_q_of_val 5 u).2.2.2.2.2 exampleRFIF_fin5]
        dsimp only [u]; rw [hp_eq]; field_simp; ring
      change _ = _
      rw [hS5, hq5]
      have ih_p' : (((recList s).1.getD p 0 : ℤ) : ℝ) = ((recList s).2 : ℝ) *
          exampleRFIF.toRFIFData.rfifFun (2 / 3 + (p : ℝ) / (3 * (2 : ℝ) ^ s)) := ih_p
      rw [ih_p']
      have h2s : (2 : ℝ) ^ s ≠ 0 := by positivity
      field_simp

private def adjAbsSum : List ℤ → ℕ → ℤ
  | _, 0 => 0
  | [], _ + 1 => 0
  | [_], _ + 1 => 0
  | a :: b :: rest, n + 1 => |b - a| + adjAbsSum (b :: rest) n

private lemma adjAbsSum_eq : ∀ (n : ℕ) (xs : List ℤ), n < xs.length →
    adjAbsSum xs n = ∑ j ∈ Finset.range n, |xs.getD (j + 1) 0 - xs.getD j 0|
  | 0, _, _ => by simp [adjAbsSum]
  | n + 1, xs, hlen => by
    cases xs with
    | nil => simp at hlen
    | cons a rest =>
      cases rest with
      | nil => simp at hlen
      | cons b tl =>
        have ih := adjAbsSum_eq n (b :: tl) (by simp at hlen ⊢; omega)
        rw [adjAbsSum, ih, Finset.sum_range_succ']
        have h0 : (a :: b :: tl).getD (0 + 1) 0 = b := rfl
        have h1 : (a :: b :: tl).getD 0 0 = a := rfl
        rw [h0, h1, add_comm |b - a|]
        congr 1

private lemma getD_drop (xs : List ℤ) (s j : ℕ) :
    (xs.drop s).getD j 0 = xs.getD (s + j) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

private lemma adjAbsSum_drop_eq (n s : ℕ) (xs : List ℤ) (hs : s + n < xs.length) :
    adjAbsSum (xs.drop s) n =
      ∑ j ∈ Finset.range n, |xs.getD (s + j + 1) 0 - xs.getD (s + j) 0| := by
  rw [adjAbsSum_eq n (xs.drop s) (by rw [List.length_drop]; omega)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [getD_drop, getD_drop, add_assoc]

private def leftAux (Pz M k : ℤ) : List ℤ → List ℤ
  | [] => []
  | x :: xs => ((21 * Pz + 4 * k) * x + (9 * Pz - 34 * k) * M) :: leftAux Pz M (k + 1) xs

private def rightAux (Pz M j : ℤ) : List ℤ → List ℤ
  | [] => []
  | x :: xs => ((-15 * Pz) * x + 15 * (Pz + 2 * j) * M) :: rightAux Pz M (j + 1) xs

private lemma leftAux_eq {Pz M : ℤ} : ∀ (k0 : ℕ) (xs : List ℤ),
    leftAux Pz M k0 xs = (List.range xs.length).map fun m ↦
      (21 * Pz + 4 * ((k0 + m : ℕ) : ℤ)) * xs.getD m 0 +
        (9 * Pz - 34 * ((k0 + m : ℕ) : ℤ)) * M
  | _, [] => rfl
  | k0, x :: xs => by
    rw [leftAux, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.add_zero, Function.comp_def, List.getD_cons_zero]
    congr 1
    rw [show (k0 : ℤ) + 1 = ((k0 + 1 : ℕ) : ℤ) by push_cast; rfl, leftAux_eq (k0 + 1) xs]
    refine List.map_congr_left fun m _ ↦ ?_
    rw [show k0 + 1 + m = k0 + (m + 1) by omega]; rfl

private lemma rightAux_eq {Pz M : ℤ} : ∀ (j0 : ℕ) (xs : List ℤ),
    rightAux Pz M j0 xs = (List.range xs.length).map fun m ↦
      (-15 * Pz) * xs.getD m 0 + 15 * (Pz + 2 * ((j0 + m : ℕ) : ℤ)) * M
  | _, [] => rfl
  | j0, x :: xs => by
    rw [rightAux, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.add_zero, Function.comp_def, List.getD_cons_zero]
    congr 1
    rw [show (j0 : ℤ) + 1 = ((j0 + 1 : ℕ) : ℤ) by push_cast; rfl, rightAux_eq (j0 + 1) xs]
    refine List.map_congr_left fun m _ ↦ ?_
    rw [show j0 + 1 + m = j0 + (m + 1) by omega]; rfl

private def fastStep (s : ℕ) (st : List ℤ × ℤ) : List ℤ × ℤ :=
  let P := (2 : ℕ) ^ s
  let Pz := (P : ℤ)
  (leftAux Pz st.2 0 st.1 ++ rightAux Pz st.2 1 (st.1.reverse.drop 1), 30 * Pz * st.2)

private def fastRec : ℕ → List ℤ × ℤ
  | 0 => ([1, 1], 1)
  | s + 1 => fastStep s (fastRec s)

private lemma fastRec_eq : ∀ s : ℕ,
    fastRec s = recList s ∧ (fastRec s).1.length = 2 ^ s + 1
  | 0 => ⟨rfl, rfl⟩
  | s + 1 => by
    obtain ⟨ih_eq, ih_len⟩ := fastRec_eq s
    have hstep : fastStep s (fastRec s) = stepList s (fastRec s) := by
      dsimp only [fastStep, stepList]
      congr 1; congr 1
      · rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, leftAux_eq, ih_len]
        simp
      · have hrev_len : ((fastRec s).1.reverse.drop 1).length = 2 ^ s := by
          rw [List.length_drop, List.length_reverse, ih_len]
          simp
        rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, rightAux_eq, hrev_len]
        refine List.map_congr_left fun j0 hj0 ↦ ?_
        have hj0' : j0 < 2 ^ s := List.mem_range.mp hj0
        have hget : ((fastRec s).1.reverse.drop 1).getD j0 0 =
            (fastRec s).1.getD (2 ^ s - (j0 + 1)) 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_drop,
            List.getElem?_reverse (by rw [ih_len]; omega),
            ih_len, List.getD_eq_getElem?_getD]
          congr 2; omega
        rw [hget]
        simp only [Nat.cast_add, Nat.cast_one]
        ring_nf
    have hlen' : (fastStep s (fastRec s)).1.length = 2 ^ (s + 1) + 1 := by
      rw [hstep, ih_eq]
      change (recList (s + 1)).1.length = _
      exact (recList_spec (s + 1)).2.1
    exact ⟨by rw [fastRec, hstep, ih_eq, recList], hlen'⟩

private lemma adjAbsSum_append_left (xs ys : List ℤ) (n : ℕ) (hn : n < xs.length) :
    adjAbsSum (xs ++ ys) n = adjAbsSum xs n := by
  induction n generalizing xs with
  | zero => simp [adjAbsSum]
  | succ n ih =>
    cases xs with
    | nil => simp at hn
    | cons a tl =>
      cases tl with
      | nil => simp at hn
      | cons b rest =>
        simp only [List.cons_append, adjAbsSum]
        congr 1
        exact ih (b :: rest) (by simp at hn ⊢; omega)

private def stVal5 : List ℤ × ℤ := (
  [24883200000, 6233452800, 749721600, 3304800000, -4451328000, -5269536000, 1555200000,
   3393043200, -6635520000, -9683712000, -5287680000, 2851200000, 6220800000, 4665600000,
   10900224000, 11089612800, 0, -4223232000, -1658880000, 4665600000, 6220800000, 10886400000,
   18662400000, 24157440000, 24883200000, 20988288000, 24883200000, 32192640000, 34421760000,
   31881600000, 36440064000, 35394739200, 24883200000],
  24883200000)

private def stVal6 : List ℤ × ℤ := (
  [23887872000000, 10534146892800, 5984114688000, 6888758400000, 719732736000, -710301312000,
   3172608000000, 3619290240000, -4273274880000, -7303965696000, -5058754560000, -98496000000,
   1492992000000, -454118400000, 3257321472000, 2593526169600, -6370099200000, -10341319680000,
   -9296363520000, -5418316800000, -5076172800000, -2370124800000, 2737152000000, 6163983360000,
   5971968000000, 2218599936000, 4478976000000, 9433843200000, 10464215040000, 7754227200000,
   10646028288000, 9113681203200, 0, -4299042816000, -4054302720000, -1119744000000,
   -1592524800000, 223948800000, 4478976000000, 7095029760000, 5971968000000, 7066828800000,
   10450944000000, 14929920000000, 17915904000000, 19408896000000, 23191142400000,
   25168527360000, 23887872000000, 19311353856000, 20148756480000, 23887872000000,
   23887872000000, 26251776000000, 30904934400000, 33761525760000, 33044889600000,
   28977675264000, 30606336000000, 34628705280000, 34982461440000, 32006016000000,
   33978949632000, 32093254656000, 23887872000000],
  23887872000000)

private def stVal7 : List ℤ × ℤ := (
  [45864714240000000, 27147256635494400, 20225562034176000, 20664007718400000,
   11489500200960000, 8729625042432000, 13226416128000000, 13039766945280000, 1381886853120000,
   -3629747220480000, -1363778519040000, 4688637696000000, 6091407360000000, 2567025561600000,
   6949037260800000, 5217910294118400, -8204687769600000, -14649719132160000,
   -14023614136320000, -9366160896000000, -9712808755200000, -6681064550400000,
   -189112320000000, 3930578472960000, 2866544640000000, -3341618620416000, -871907328000000,
   5528288102400000, 6254057226240000, 1527144192000000, 4979570245632000, 1960481190297600,
   -12230590464000000, -19388165308416000, -19855333785600000, -16328853504000000,
   -17849017958400000, -15957397094400000, -10403168256000000, -7273359360000000,
   -9746251776000000, -8883501465600000, -4550639616000000, 1469104128000000, 5255331840000000,
   6790127616000000, 11834848051200000, 14144778731520000, 11466178560000000, 3701704458240000,
   4259711877120000, 9316270080000000, 8599633920000000, 11561232384000000, 18112978944000000,
   21892119920640000, 20091292876800000, 13017623851008000, 14888116224000000,
   20553697382400000, 20440374312960000, 15041521152000000, 17498267910144000,
   13812426878976000, 0, -7160531189760000, -8254162206720000, -5643509760000000,
   -7784261222400000, -6728019148800000, -2149908480000000, 130241986560000, -3057647616000000,
   -3028982169600000, 429981696000000, 5613649920000000, 8599633920000000, 9316270080000000,
   13622457139200000, 15142999818240000, 11466178560000000, 10953385574400000,
   13568311296000000, 17915904000000000, 20065812480000000, 23648993280000000,
   28665446400000000, 32630833152000000, 34398535680000000, 34037032550400000,
   37265080320000000, 42066542592000000, 44526993408000000, 44789760000000000,
   48323572531200000, 49275159183360000, 45864714240000000, 37832216444928000,
   37077799403520000, 40570564608000000, 38685612441600000, 40391405568000000,
   45864714240000000, 48751311421440000, 45864714240000000, 46397015654400000,
   50403409920000000, 56023031808000000, 59337474048000000, 60382568448000000,
   64822129459200000, 66541923532800000, 63446188032000000, 55557743837184000,
   55637136506880000, 59916754944000000, 58764165120000000, 61008629760000000,
   66487114137600000, 69359152988160000, 67166325964800000, 60306099609600000,
   61451550720000000, 65895779819520000, 65239583293440000, 60033954816000000,
   61619048939520000, 57967654182912000, 45864714240000000],
  45864714240000000)

private lemma fastRec_5 : fastRec 5 = stVal5 := by decide
private lemma fastRec_6 : fastRec 6 = stVal6 := by rw [fastRec, fastRec_5]; decide
private lemma fastRec_7 : fastRec 7 = stVal7 := by rw [fastRec, fastRec_6]; decide

private lemma weighted_osc_step_gt :
    let st := recList 8
    let osc := fun i : ℕ ↦ adjAbsSum (st.1.drop (i * 64)) 64
    43232 * st.2 < 171 * (20 * osc 0 + 20 * osc 1 + 21 * osc 2 + 21 * osc 3) := by
  have hrec7 := fastRec_eq 7
  have hrec8 := fastRec_eq 8
  have hst7_len : stVal7.1.length = 2 ^ 7 + 1 := fastRec_7 ▸ hrec7.2
  set L7 := leftAux (128 : ℤ) stVal7.2 0 stVal7.1
  set R7 := rightAux (128 : ℤ) stVal7.2 1 (stVal7.1.reverse.drop 1)
  have hL7_len : L7.length = 129 := by
    dsimp only [L7]
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, leftAux_eq, hst7_len]
    simp
  have h8 : recList 8 = (L7 ++ R7, 30 * 128 * stVal7.2) := by
    rw [← hrec8.1, fastRec, fastStep, fastRec_7]
    norm_num [L7, R7]
  have hdrop0 : (recList 8).1.drop (0 * 64) = L7 ++ R7 := by rw [h8, zero_mul, List.drop_zero]
  have hdrop1 : (recList 8).1.drop (1 * 64) = L7.drop 64 ++ R7 := by
    rw [h8, one_mul, List.drop_append_of_le_length (by omega)]
  have hdrop2 : (recList 8).1.drop (2 * 64) = L7.drop 128 ++ R7 := by
    rw [h8, show 2 * 64 = 128 by norm_num, List.drop_append_of_le_length (by omega)]
  have hdrop3 : (recList 8).1.drop (3 * 64) = R7.drop 63 := by
    rw [h8, show 3 * 64 = 192 by norm_num, List.drop_append, List.drop_of_length_le (by omega),
      List.nil_append, hL7_len]
  have hosc0 : adjAbsSum ((recList 8).1.drop (0 * 64)) 64 = adjAbsSum L7 64 := by
    rw [hdrop0, adjAbsSum_append_left _ _ 64 (by omega)]
  have hosc1 : adjAbsSum ((recList 8).1.drop (1 * 64)) 64 = adjAbsSum (L7.drop 64) 64 := by
    rw [hdrop1, adjAbsSum_append_left _ _ 64 (by rw [List.length_drop]; omega)]
  rw [h8] at *
  dsimp only
  rw [hosc0, hosc1, hdrop2, hdrop3]
  decide

/-- Infinite total variation $\mathrm{Var}(f, B_{2, 1}) = \infty$ (`L1900`). -/
theorem exampleRFIF_eVariationOn_two_eq_top :
    eVariationOn exampleRFIF.toRFIFData.rfifFun (exampleRFIF.basicSet rTwo 1) = ⊤ := by
  rw [exampleRFIF_basicSet_two_eq 1 le_rfl]
  let f := exampleRFIF.toRFIFData.rfifFun
  have hf_tot : Icc (2 / 3 : ℝ) 1 ⊆ exampleRFIF.totalInterval := by
    rw [exampleRFIF_totalInterval_eq]; exact Icc_subset_Icc (by norm_num) le_rfl
  have hf_cont : ContinuousOn f (Icc (2 / 3) 1) :=
    exampleRFIF.toRFIFData.continuousOn_rfifFun.mono hf_tot
  by_contra hne_top
  have herr_sum :
      ∑ i : ↥(exampleRFIF.thetaSet rTwo 1 : Set (Fin (exampleRFIF.gridCount rTwo 1))),
        exampleRFIF.errorVec rTwo 1 i ≤ 772 / 285 := by
    have h1 := exampleRFIF.sum_errorVec_le rTwo 1
    have h4ne5 : (4 : Fin exampleRFIF.N) ∉ ({5} : Finset (Fin exampleRFIF.N)) := by
      simp only [Finset.mem_singleton, Fin.ext_iff, exampleRFIF_fin4, exampleRFIF_fin5]; omega
    rw [scc_rTwo, Finset.sum_insert h4ne5, Finset.sum_singleton,
      exampleRFIF_basicSet_two_eq 2 (by norm_num)] at h1
    have hM : absSupOn f (Icc (2 / 3) 1) ≤ 41 / 19 := rfifFun_abs_bound_on_two
    have hD4 : exampleRFIF.domainInterval 4 = Icc (2 / 3) 1 :=
      (exampleRFIF_domainInterval_of_val 4).2.2.2.2.1 exampleRFIF_fin4
    have hD5 : exampleRFIF.domainInterval 5 = Icc (2 / 3) 1 :=
      (exampleRFIF_domainInterval_of_val 5).2.2.2.2.2 exampleRFIF_fin5
    have hS4_fn : exampleRFIF.S 4 = fun u ↦ (2 / 5 : ℝ) * u + 13 / 30 :=
      funext fun u ↦ (exampleRFIF_S_of_val 4 u).2.2.2.2.1 exampleRFIF_fin4
    have hq4_fn : exampleRFIF.q 4 = fun u ↦ (-17 / 5 : ℝ) * u + 77 / 30 :=
      funext fun u ↦ (exampleRFIF_q_of_val 4 u).2.2.2.2.1 exampleRFIF_fin4
    have hS5_fn : exampleRFIF.S 5 = fun u ↦ (0 : ℝ) * u + (-1 / 2) := funext fun u ↦ by
      rw [(exampleRFIF_S_of_val 5 u).2.2.2.2.2 exampleRFIF_fin5]; ring
    have hq5_fn : exampleRFIF.q 5 = fun u ↦ (-3 : ℝ) * u + 7 / 2 :=
      funext fun u ↦ (exampleRFIF_q_of_val 5 u).2.2.2.2.2 exampleRFIF_fin5
    have hS4 : (eVariationOn (exampleRFIF.S 4) (exampleRFIF.domainInterval 4)).toReal = 2 / 15 := by
      rw [hD4, hS4_fn, eVariationOn_affine (by norm_num), ENNReal.toReal_ofReal (by positivity)]
      norm_num
    have hq4 :
        (eVariationOn (exampleRFIF.q 4) (exampleRFIF.domainInterval 4)).toReal = 17 / 15 := by
      rw [hD4, hq4_fn, eVariationOn_affine (by norm_num), ENNReal.toReal_ofReal (by positivity)]
      norm_num
    have hS5 : (eVariationOn (exampleRFIF.S 5) (exampleRFIF.domainInterval 5)).toReal = 0 := by
      rw [hD5, hS5_fn, eVariationOn_affine (by norm_num), ENNReal.toReal_ofReal (by positivity)]
      norm_num
    have hq5 : (eVariationOn (exampleRFIF.q 5) (exampleRFIF.domainInterval 5)).toReal = 1 := by
      rw [hD5, hq5_fn, eVariationOn_affine (by norm_num), ENNReal.toReal_ofReal (by positivity)]
      norm_num
    rw [hS4, hq4, hS5, hq5] at h1
    linarith [h1, hM]
  let w : ↥(exampleRFIF.thetaSet rTwo 1 : Set (Fin (exampleRFIF.gridCount rTwo 1))) → ℝ :=
    fun i ↦ ![20, 20, 21, 21] (rTwoGridEquiv.symm i)
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ by
    dsimp only [w]; generalize rTwoGridEquiv.symm i = a; fin_cases a <;> norm_num
  have hw_le21 : ∀ i, w i ≤ 21 := fun i ↦ by
    dsimp only [w]; generalize rTwoGridEquiv.symm i = a; fin_cases a <;> norm_num
  let W : ℕ → ℝ := fun p ↦ ∑ i, w i * exampleRFIF.gridOscVec rTwo 1 p i
  have hW_step : ∀ p : ℕ, 49 / 40 * W p - 21 * (772 / 285) ≤ W (p + 1) := fun p ↦ by
    have h1 : ∀ i, w i * ((exampleRFIF.restrictedLowerMatrix rTwo 1 *ᵥ
          exampleRFIF.gridOscVec rTwo 1 p) i - exampleRFIF.errorVec rTwo 1 i) ≤
        w i * exampleRFIF.gridOscVec rTwo 1 (p + 1) i := fun i ↦ by
      refine mul_le_mul_of_nonneg_left ?_ (hw_nn i)
      have hrec := exampleRFIF.restrictedLowerMatrix_mulVec_le_gridOscVec_succ rTwo 1 p i
      have hcomp := exampleRFIF.complementOscVec_nonneg rTwo 1 p i
      linarith
    have hsum1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h1 i
    simp only [mul_sub, Finset.sum_sub_distrib] at hsum1
    have hcol_wt : ∀ j, 49 / 40 * w j ≤
        ∑ i, w i * exampleRFIF.restrictedLowerMatrix rTwo 1 i j := fun j ↦ by
      rw [← rTwoGridEquiv.sum_comp, ← rTwoGridEquiv.apply_symm_apply j]
      have heq : ∑ a : Fin 4, w (rTwoGridEquiv a) *
            exampleRFIF.restrictedLowerMatrix rTwo 1 (rTwoGridEquiv a)
              (rTwoGridEquiv (rTwoGridEquiv.symm j)) =
          ∑ a : Fin 4, ![20, 20, 21, 21] a * expLowerMat2 a (rTwoGridEquiv.symm j) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [restrictedLowerMatrix_rTwo_one_equiv a (rTwoGridEquiv.symm j)]
        dsimp only [w]; rw [Equiv.symm_apply_apply]
      rw [heq]
      dsimp only [w]; rw [Equiv.symm_apply_apply]
      generalize rTwoGridEquiv.symm j = b
      fin_cases b <;> simp only [Fin.sum_univ_four] <;> rw [expLowerMat2_def] <;> norm_num
    have hmat : 49 / 40 * W p ≤
        ∑ i, w i * (exampleRFIF.restrictedLowerMatrix rTwo 1 *ᵥ
          exampleRFIF.gridOscVec rTwo 1 p) i := by
      simp only [Matrix.mulVec, dotProduct]
      dsimp only [W]
      calc 49 / 40 * ∑ j, w j * exampleRFIF.gridOscVec rTwo 1 p j
          = ∑ j, (49 / 40 * w j) * exampleRFIF.gridOscVec rTwo 1 p j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ ∑ j, (∑ i, w i * exampleRFIF.restrictedLowerMatrix rTwo 1 i j) *
              exampleRFIF.gridOscVec rTwo 1 p j :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hcol_wt j)
              (exampleRFIF.gridOscVec_nonneg rTwo 1 p j)
        _ = ∑ i, w i * ∑ j, exampleRFIF.restrictedLowerMatrix rTwo 1 i j *
              exampleRFIF.gridOscVec rTwo 1 p j := by
            simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
            rw [Finset.sum_comm]
    have herr_wt : ∑ i, w i * exampleRFIF.errorVec rTwo 1 i ≤ 21 * (772 / 285) := by
      refine (Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hw_le21 i) (exampleRFIF.errorVec_nonneg rTwo 1 i)).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left herr_sum (by norm_num)
    dsimp only [W] at hmat ⊢
    linarith
  have hW6_gt : 43232 / 171 < W 6 := by
    have ⟨hM_pos, hlen8, hval⟩ := recList_spec 8
    have hM_rpos : (0 : ℝ) < ((recList 8).2 : ℝ) := by exact_mod_cast hM_pos
    have hcomp_ge : ∀ a : Fin 4,
        (∑ j ∈ Finset.range 64,
            |(((recList 8).1.getD (a.1 * 64 + j + 1) 0 : ℤ) : ℝ) -
              (((recList 8).1.getD (a.1 * 64 + j) 0 : ℤ) : ℝ)|) ≤
          ((recList 8).2 : ℝ) * exampleRFIF.gridOscVec rTwo 1 6 (rTwoGridEquiv a) := by
      intro a
      rw [GenAffineRFIF.gridOscVec_apply, GenAffineRFIF.gridOscSum_def, oscSum_def, period_rTwo]
      have hd := gridData_rTwo_one_equiv a
      have hab_val :
          exampleRFIF.gridLeft rTwo 1 (rTwoGridEquiv a).1 = 2 / 3 + (a.1 : ℝ) / 12 ∧
          exampleRFIF.gridRight rTwo 1 (rTwoGridEquiv a).1 = 2 / 3 + ((a.1 : ℝ) + 1) / 12 := by
        fin_cases a
        · obtain ⟨_, _, hl, hr, _⟩ := hd.1 rfl
          exact ⟨by rw [hl]; norm_num, by rw [hr]; norm_num⟩
        · obtain ⟨_, _, hl, hr, _⟩ := hd.2.1 rfl
          exact ⟨by rw [hl]; norm_num, by rw [hr]; norm_num⟩
        · obtain ⟨_, _, hl, hr, _⟩ := hd.2.2.1 rfl
          exact ⟨by rw [hl]; norm_num, by rw [hr]; norm_num⟩
        · obtain ⟨_, _, hl, hr, _⟩ := hd.2.2.2 rfl
          exact ⟨by rw [hl]; norm_num, by rw [hr]; norm_num⟩
      have hsum_eq : ∑ ℓ : Fin (2 ^ 6), oscillation f
            (Icc (exampleRFIF.gridLeft rTwo 1 (rTwoGridEquiv a).1 + (ℓ.1 : ℝ) / (2 ^ 6 : ℝ) *
                (exampleRFIF.gridRight rTwo 1 (rTwoGridEquiv a).1 -
                  exampleRFIF.gridLeft rTwo 1 (rTwoGridEquiv a).1))
              (exampleRFIF.gridLeft rTwo 1 (rTwoGridEquiv a).1 + ((ℓ.1 : ℝ) + 1) / (2 ^ 6 : ℝ) *
                (exampleRFIF.gridRight rTwo 1 (rTwoGridEquiv a).1 -
                  exampleRFIF.gridLeft rTwo 1 (rTwoGridEquiv a).1))) =
          ∑ j ∈ Finset.range 64, oscillation f
            (Icc (2 / 3 + ((a.1 * 64 + j : ℕ) : ℝ) / (3 * (2 : ℝ) ^ 8))
              (2 / 3 + ((a.1 * 64 + j + 1 : ℕ) : ℝ) / (3 * (2 : ℝ) ^ 8))) := by
        rw [← Fin.sum_univ_eq_sum_range (f := fun j ↦ oscillation f
          (Icc (2 / 3 + ((a.1 * 64 + j : ℕ) : ℝ) / (3 * (2 : ℝ) ^ 8))
            (2 / 3 + ((a.1 * 64 + j + 1 : ℕ) : ℝ) / (3 * (2 : ℝ) ^ 8))))]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [hab_val.1, hab_val.2]
        push_cast
        congr 1; congr 1 <;> ring
      rw [Nat.cast_ofNat]
      dsimp only [f] at hsum_eq
      rw [hsum_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj_lt : j < 64 := Finset.mem_range.mp hj
      have hk0 : a.1 * 64 + j ≤ 2 ^ 8 := by have := a.isLt; omega
      have hk1 : a.1 * 64 + j + 1 ≤ 2 ^ 8 := by have := a.isLt; omega
      have hv0 := hval (a.1 * 64 + j) hk0
      have hv1 := hval (a.1 * 64 + j + 1) hk1
      set u0 : ℝ := 2 / 3 + ((a.1 * 64 + j : ℕ) : ℝ) / (3 * (2 : ℝ) ^ 8)
      set u1 : ℝ := 2 / 3 + ((a.1 * 64 + j + 1 : ℕ) : ℝ) / (3 * (2 : ℝ) ^ 8)
      have hu01 : u0 ≤ u1 := by
        have hle : ((a.1 * 64 + j : ℕ) : ℝ) ≤ ((a.1 * 64 + j + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_succ _
        dsimp [u0, u1]
        gcongr
      have hsub_j : Icc u0 u1 ⊆ Icc (2 / 3) 1 := by
        refine Icc_subset_Icc (by dsimp [u0]; exact le_add_of_nonneg_right (by positivity)) ?_
        have h1 : ((a.1 * 64 + j + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 8 := by exact_mod_cast hk1
        dsimp [u1]; have hpow : (2 : ℝ) ^ 8 = 256 := by norm_num
        linarith
      have hosc_ge := abs_sub_le_oscillation isCompact_Icc (hf_cont.mono hsub_j)
        (right_mem_Icc.mpr hu01) (left_mem_Icc.mpr hu01)
      have heq_abs : |(((recList 8).1.getD (a.1 * 64 + j + 1) 0 : ℤ) : ℝ) -
            (((recList 8).1.getD (a.1 * 64 + j) 0 : ℤ) : ℝ)| =
          ((recList 8).2 : ℝ) * |f u1 - f u0| := by
        rw [hv0, hv1, ← mul_sub, abs_mul, abs_of_pos hM_rpos]
      rw [heq_abs]
      exact mul_le_mul_of_nonneg_left hosc_ge hM_rpos.le
    have hscaled_lt : (43232 / 171 : ℝ) * ((recList 8).2 : ℝ) <
        ((recList 8).2 : ℝ) * W 6 := by
      have ha0 := adjAbsSum_drop_eq 64 (0 * 64) (recList 8).1 (by rw [hlen8]; norm_num)
      have ha1 := adjAbsSum_drop_eq 64 (1 * 64) (recList 8).1 (by rw [hlen8]; norm_num)
      have ha2 := adjAbsSum_drop_eq 64 (2 * 64) (recList 8).1 (by rw [hlen8]; norm_num)
      have ha3 := adjAbsSum_drop_eq 64 (3 * 64) (recList 8).1 (by rw [hlen8]; norm_num)
      have h_int : ((43232 * (recList 8).2 : ℤ) : ℝ) <
          ((171 * (20 * ∑ j ∈ Finset.range 64,
              |(recList 8).1.getD (0 * 64 + j + 1) 0 - (recList 8).1.getD (0 * 64 + j) 0| +
            20 * ∑ j ∈ Finset.range 64,
              |(recList 8).1.getD (1 * 64 + j + 1) 0 - (recList 8).1.getD (1 * 64 + j) 0| +
            21 * ∑ j ∈ Finset.range 64,
              |(recList 8).1.getD (2 * 64 + j + 1) 0 - (recList 8).1.getD (2 * 64 + j) 0| +
            21 * ∑ j ∈ Finset.range 64,
              |(recList 8).1.getD (3 * 64 + j + 1) 0 -
                (recList 8).1.getD (3 * 64 + j) 0|) : ℤ) : ℝ) := by
        rw [← ha0, ← ha1, ← ha2, ← ha3]
        exact_mod_cast weighted_osc_step_gt
      have hW_eq : W 6 = 20 * exampleRFIF.gridOscVec rTwo 1 6 (rTwoGridEquiv 0) +
          20 * exampleRFIF.gridOscVec rTwo 1 6 (rTwoGridEquiv 1) +
          21 * exampleRFIF.gridOscVec rTwo 1 6 (rTwoGridEquiv 2) +
          21 * exampleRFIF.gridOscVec rTwo 1 6 (rTwoGridEquiv 3) := by
        dsimp only [W]; rw [← rTwoGridEquiv.sum_comp, Fin.sum_univ_four]; simp [w]
      have hc0 := hcomp_ge 0; have hc1 := hcomp_ge 1
      have hc2 := hcomp_ge 2; have hc3 := hcomp_ge 3
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
        show ((3 : Fin 4) : ℕ) = 3 from rfl, zero_mul, one_mul] at hc0 hc1 hc2 hc3
      rw [show (2 : ℕ) * 64 = 128 by norm_num] at hc2
      rw [show (3 : ℕ) * 64 = 192 by norm_num] at hc3
      push_cast at h_int
      rw [hW_eq]
      linarith
    exact lt_of_mul_lt_mul_right (by rw [mul_comm (W 6)]; exact hscaled_lt) hM_rpos.le
  have hW_grow : ∀ q : ℕ, 43232 / 171 + (9 / 40)⁻¹ * (W 6 - 43232 / 171) * 0 ≤ W (6 + q) ∧
      (49 / 40 : ℝ) ^ q * (W 6 - 43232 / 171) ≤ W (6 + q) - 43232 / 171 := fun q ↦ by
    induction q with
    | zero => exact ⟨by linarith, by simp⟩
    | succ q ih =>
      have hstep := hW_step (6 + q)
      have hgap : (49 / 40 : ℝ) * (W (6 + q) - 43232 / 171) ≤
          W (6 + (q + 1)) - 43232 / 171 := by
        have hid : (49 / 40 : ℝ) * (43232 / 171) - 21 * (772 / 285) = 43232 / 171 := by norm_num
        rw [show 6 + (q + 1) = (6 + q) + 1 by ring]
        linarith
      have hpow : (49 / 40 : ℝ) ^ (q + 1) * (W 6 - 43232 / 171) ≤
          W (6 + (q + 1)) - 43232 / 171 := by
        rw [pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left ih.2 (by norm_num)).trans hgap
      have hpos_rhs : (0 : ℝ) ≤ (49 / 40 : ℝ) ^ (q + 1) * (W 6 - 43232 / 171) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hW6_gt.le)
      exact ⟨by linarith [hpow, hpos_rhs], hpow⟩
  have hW_ub : ∀ p : ℕ, W p ≤ 21 * (eVariationOn f (Icc (2 / 3) 1)).toReal := fun p ↦ by
    have hsum_osc : ∑ i, exampleRFIF.gridOscVec rTwo 1 p i ≤
        (eVariationOn f (Icc (2 / 3) 1)).toReal := by
      rw [← rTwoGridEquiv.sum_comp, Fin.sum_univ_four]
      have hd := fun a : Fin 4 ↦ gridData_rTwo_one_equiv a
      have hl0 : exampleRFIF.gridLeft rTwo 1 (rTwoGridEquiv 0).1 = 2 / 3 :=
        (hd 0).1 rfl |>.2.2.1
      have hr0 : exampleRFIF.gridRight rTwo 1 (rTwoGridEquiv 0).1 = 3 / 4 :=
        (hd 0).1 rfl |>.2.2.2.1
      have hl1 : exampleRFIF.gridLeft rTwo 1 (rTwoGridEquiv 1).1 = 3 / 4 :=
        (hd 1).2.1 rfl |>.2.2.1
      have hr1 : exampleRFIF.gridRight rTwo 1 (rTwoGridEquiv 1).1 = 5 / 6 :=
        (hd 1).2.1 rfl |>.2.2.2.1
      have hl2 : exampleRFIF.gridLeft rTwo 1 (rTwoGridEquiv 2).1 = 5 / 6 :=
        (hd 2).2.2.1 rfl |>.2.2.1
      have hr2 : exampleRFIF.gridRight rTwo 1 (rTwoGridEquiv 2).1 = 11 / 12 :=
        (hd 2).2.2.1 rfl |>.2.2.2.1
      have hl3 : exampleRFIF.gridLeft rTwo 1 (rTwoGridEquiv 3).1 = 11 / 12 :=
        (hd 3).2.2.2 rfl |>.2.2.1
      have hr3 : exampleRFIF.gridRight rTwo 1 (rTwoGridEquiv 3).1 = 1 :=
        (hd 3).2.2.2 rfl |>.2.2.2.1
      have hbv0 : BoundedVariationOn f (Icc (2 / 3) (3 / 4)) :=
        ne_top_of_le_ne_top hne_top
          (eVariationOn.mono f (Icc_subset_Icc (by norm_num) (by norm_num)))
      have hbv1 : BoundedVariationOn f (Icc (3 / 4) (5 / 6)) :=
        ne_top_of_le_ne_top hne_top
          (eVariationOn.mono f (Icc_subset_Icc (by norm_num) (by norm_num)))
      have hbv2 : BoundedVariationOn f (Icc (5 / 6) (11 / 12)) :=
        ne_top_of_le_ne_top hne_top
          (eVariationOn.mono f (Icc_subset_Icc (by norm_num) (by norm_num)))
      have hbv3 : BoundedVariationOn f (Icc (11 / 12) 1) :=
        ne_top_of_le_ne_top hne_top
          (eVariationOn.mono f (Icc_subset_Icc (by norm_num) (by norm_num)))
      have ho0 := oscSum_le_eVariationOn 2 p f (by norm_num : (2 / 3 : ℝ) ≤ 3 / 4) hbv0
      have ho1 := oscSum_le_eVariationOn 2 p f (by norm_num : (3 / 4 : ℝ) ≤ 5 / 6) hbv1
      have ho2 := oscSum_le_eVariationOn 2 p f (by norm_num : (5 / 6 : ℝ) ≤ 11 / 12) hbv2
      have ho3 := oscSum_le_eVariationOn 2 p f (by norm_num : (11 / 12 : ℝ) ≤ 1) hbv3
      simp only [GenAffineRFIF.gridOscVec_apply, GenAffineRFIF.gridOscSum_def, period_rTwo,
        hl0, hr0, hl1, hr1, hl2, hr2, hl3, hr3]
      calc oscSum 2 p f (2 / 3) (3 / 4) + oscSum 2 p f (3 / 4) (5 / 6) +
              oscSum 2 p f (5 / 6) (11 / 12) + oscSum 2 p f (11 / 12) 1
          ≤ (eVariationOn f (Icc (2 / 3) (3 / 4))).toReal +
              (eVariationOn f (Icc (3 / 4) (5 / 6))).toReal +
              (eVariationOn f (Icc (5 / 6) (11 / 12))).toReal +
              (eVariationOn f (Icc (11 / 12) 1)).toReal := by gcongr
        _ = (eVariationOn f (Icc (2 / 3) 1)).toReal := by
            have h01 : eVariationOn f (Icc (2 / 3) (3 / 4)) +
                eVariationOn f (Icc (3 / 4) (5 / 6)) ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hbv0, hbv1⟩
            have h012 : eVariationOn f (Icc (2 / 3) (3 / 4)) +
                eVariationOn f (Icc (3 / 4) (5 / 6)) +
                eVariationOn f (Icc (5 / 6) (11 / 12)) ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨h01, hbv2⟩
            rw [← ENNReal.toReal_add hbv0 hbv1, ← ENNReal.toReal_add h01 hbv2,
              ← ENNReal.toReal_add h012 hbv3]
            congr 1
            have h1 := eVariationOn.Icc_add_Icc f (s := Set.univ)
              (by norm_num : (2 / 3 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 5 / 6) (mem_univ _)
            have h2 := eVariationOn.Icc_add_Icc f (s := Set.univ)
              (by norm_num : (2 / 3 : ℝ) ≤ 5 / 6) (by norm_num : (5 / 6 : ℝ) ≤ 11 / 12) (mem_univ _)
            have h3 := eVariationOn.Icc_add_Icc f (s := Set.univ)
              (by norm_num : (2 / 3 : ℝ) ≤ 11 / 12) (by norm_num : (11 / 12 : ℝ) ≤ 1) (mem_univ _)
            simp only [univ_inter] at h1 h2 h3
            rw [h1, h2, h3]
    calc W p = ∑ i, w i * exampleRFIF.gridOscVec rTwo 1 p i := rfl
      _ ≤ ∑ i, 21 * exampleRFIF.gridOscVec rTwo 1 p i :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hw_le21 i)
            (exampleRFIF.gridOscVec_nonneg rTwo 1 p i)
      _ = 21 * ∑ i, exampleRFIF.gridOscVec rTwo 1 p i := (Finset.mul_sum _ _ _).symm
      _ ≤ 21 * (eVariationOn f (Icc (2 / 3) 1)).toReal :=
          mul_le_mul_of_nonneg_left hsum_osc (by norm_num)
  have htend_top : Tendsto (fun q : ℕ ↦ (49 / 40 : ℝ) ^ q * (W 6 - 43232 / 171)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const (sub_pos.mpr hW6_gt)
  obtain ⟨q, hq⟩ := eventually_atTop.mp
    (htend_top.eventually_gt_atTop (21 * (eVariationOn f (Icc (2 / 3) 1)).toReal))
  have h1 := (hW_grow q).2
  have h2 := hW_ub (6 + q)
  linarith [hq q le_rfl]

/-- Infinite total variation $\mathrm{Var}(f, I_5) = \infty$ (`L1901`, `0`-indexed `4`). -/
theorem exampleRFIF_eVariationOn_I4_eq_top :
    eVariationOn exampleRFIF.toRFIFData.rfifFun (exampleRFIF.subinterval 4) = ⊤ := by
  have htop := exampleRFIF.eVariationOn_gridInterval_eq_top_of_ne_zero rTwo 0
    (fun n _ x hx ↦ exampleRFIF_S6_neg.2 n x hx.1)
    (by norm_num : (2 / 3 : ℝ) < 1)
    (by rw [exampleRFIF_basicSet_two_eq 1 le_rfl])
    (by rw [← exampleRFIF_basicSet_two_eq 1 le_rfl]; exact exampleRFIF_eVariationOn_two_eq_top)
    0 (rTwoBaseEquiv 0).1 (rTwoBaseEquiv 0).2
  rwa [exampleRFIF.gridInterval_zero, (rTwoBaseEquiv_owner 0).1 rfl] at htop

/-- Infinite total variation $\mathrm{Var}(f, I_4) = \infty$ (`L1904-L1912`, `0`-indexed `3`). -/
theorem exampleRFIF_eVariationOn_I3_eq_top :
    eVariationOn exampleRFIF.toRFIFData.rfifFun (exampleRFIF.subinterval 3) = ⊤ := by
  let f := exampleRFIF.toRFIFData.rfifFun
  by_contra hne_top
  let ξ : ℝ := 2 * absSupOn f (Icc (2 / 3) (5 / 6)) *
      (eVariationOn (exampleRFIF.S 3) (Icc (2 / 3) (5 / 6))).toReal +
    (eVariationOn (exampleRFIF.q 3) (Icc (2 / 3) (5 / 6))).toReal
  have hD3 : Icc (2 / 3 : ℝ) (5 / 6) ⊆ exampleRFIF.domainInterval 3 := by
    rw [(exampleRFIF_domainInterval_of_val 3).2.2.2.1 exampleRFIF_fin3]
    exact Icc_subset_Icc (by norm_num) le_rfl
  have hL_min : min (exampleRFIF.L 3 (2 / 3)) (exampleRFIF.L 3 (5 / 6)) = 11 / 18 := by
    rw [(exampleRFIF_L_of_val 3 (2 / 3)).2.2.2.1 exampleRFIF_fin3,
      (exampleRFIF_L_of_val 3 (5 / 6)).2.2.2.1 exampleRFIF_fin3]
    norm_num
  have hL_max : max (exampleRFIF.L 3 (2 / 3)) (exampleRFIF.L 3 (5 / 6)) = 2 / 3 := by
    rw [(exampleRFIF_L_of_val 3 (2 / 3)).2.2.2.1 exampleRFIF_fin3,
      (exampleRFIF_L_of_val 3 (5 / 6)).2.2.2.1 exampleRFIF_fin3]
    norm_num
  have him_sub : Icc (11 / 18 : ℝ) (2 / 3) ⊆ exampleRFIF.subinterval 3 := by
    rw [exampleRFIF_subinterval_eq, exampleRFIF_fin3]
    exact Icc_subset_Icc (by norm_num) (by norm_num)
  have hbv_im : BoundedVariationOn f (Icc (11 / 18) (2 / 3)) :=
    ne_top_of_le_ne_top hne_top (eVariationOn.mono f him_sub)
  let B : ℝ := (ξ + (eVariationOn f (Icc (11 / 18) (2 / 3))).toReal) / (4 / 5)
  have hosc_bd : ∀ p : ℕ, ENNReal.ofReal (oscSum 2 p f (2 / 3) (5 / 6)) ≤ ENNReal.ofReal B := by
    intro p
    refine ENNReal.ofReal_le_ofReal ?_
    have hs_lo : ∀ x ∈ Icc (2 / 3 : ℝ) (5 / 6), (4 / 5 : ℝ) ≤ |exampleRFIF.S 3 x| := by
      intro x hx
      rw [(exampleRFIF_S_of_val 3 x).2.2.2.1 exampleRFIF_fin3, abs_of_nonneg (by linarith [hx.1])]
      linarith [hx.1]
    have hs_hi : ∀ x ∈ Icc (2 / 3 : ℝ) (5 / 6), |exampleRFIF.S 3 x| ≤ (9 / 10 : ℝ) := by
      intro x hx
      rw [(exampleRFIF_S_of_val 3 x).2.2.2.1 exampleRFIF_fin3, abs_of_nonneg (by linarith [hx.1])]
      linarith [hx.2]
    have hbd := (exampleRFIF.oscSum_image_L_bounds (T := 2) zero_lt_two p 3
      (by norm_num : (2 / 3 : ℝ) < 5 / 6) hD3 hs_lo hs_hi).1
    rw [hL_min, hL_max] at hbd
    have hosc_ev := oscSum_le_eVariationOn 2 p f (by norm_num : (11 / 18 : ℝ) ≤ 2 / 3) hbv_im
    have hmul : (4 / 5 : ℝ) * oscSum 2 p f (2 / 3) (5 / 6) ≤
        ξ + (eVariationOn f (Icc (11 / 18) (2 / 3))).toReal := by
      dsimp only [ξ]; linarith
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 4 / 5)).mpr (by linarith)
  have htot4 : Icc (2 / 3 : ℝ) (5 / 6) ⊆ exampleRFIF.totalInterval := by
    rw [exampleRFIF_totalInterval_eq]; exact Icc_subset_Icc (by norm_num) (by norm_num)
  have htend := tendsto_oscSum_eq_eVariationOn le_rfl (by norm_num : (2 / 3 : ℝ) < 5 / 6)
    (exampleRFIF.toRFIFData.continuousOn_rfifFun.mono htot4)
  have hle_B : eVariationOn f (Icc (2 / 3) (5 / 6)) ≤ ENNReal.ofReal B :=
    le_of_tendsto htend (Eventually.of_forall hosc_bd)
  have htop4 : eVariationOn f (Icc (2 / 3) (5 / 6)) = ⊤ := by
    have hI4 : exampleRFIF.subinterval 4 = Icc (2 / 3) (5 / 6) := by
      rw [exampleRFIF_subinterval_eq, exampleRFIF_fin4]; norm_num
    rw [← hI4]; exact exampleRFIF_eVariationOn_I4_eq_top
  rw [htop4] at hle_B
  exact ENNReal.ofReal_ne_top (top_le_iff.mp hle_B)

end InfiniteVariationProof

section ExactBoxDimension

/-- Exact box dimension of the Section 6 example RFIF (`L1920-L1923`):
$\underline{\dim}_B \Gamma f = \overline{\dim}_B \Gamma f =
1 + \log \overline{\rho}_1 / \log 3$. -/
theorem exampleRFIF_boxDim_eq :
    let d := 1 + Real.log (exampleRFIF.upperRho rOne) / Real.log 3
    Metric.lowerBoxDim (graph exampleRFIF.toRFIFData.rfifFun exampleRFIF.totalInterval) =
        ENNReal.ofReal d ∧
      Metric.upperBoxDim (graph exampleRFIF.toRFIFData.rfifFun exampleRFIF.totalInterval) =
        ENNReal.ofReal d := by
  classical
  let f := exampleRFIF.toRFIFData.rfifFun
  have hS : ∀ r : Fin exampleRFIF.sccCount, ∀ n ∈ exampleRFIF.toRFIFData.scc r,
      ∀ x ∈ exampleRFIF.domainInterval n ∩ exampleRFIF.limitBasicSet r, exampleRFIF.S n x ≠ 0 :=
    fun _ n _ x hx ↦ exampleRFIF_S6_neg.2 n x hx.1
  have hS_total : ∀ r : Fin exampleRFIF.sccCount, ∀ n ∈ exampleRFIF.toRFIFData.scc r,
      ∀ x ∈ exampleRFIF.domainInterval n ∩ exampleRFIF.basicSet r 1, exampleRFIF.S n x ≠ 0 :=
    fun _ n _ x hx ↦ exampleRFIF_S6_neg.2 n x hx.1
  have hd1 : exampleRFIF.drStar rOne (hS rOne) =
      1 + Real.log (exampleRFIF.upperRho rOne) / Real.log 3 := by
    rw [GenAffineRFIF.drStar_def]
    obtain ⟨j₁, hj₁⟩ := exampleRFIF.thetaSet_nonempty rOne (exampleRFIF.kStar rOne (hS rOne))
    have hsub3 : exampleRFIF.subinterval 3 = Icc (1 / 2) (2 / 3) := by
      rw [exampleRFIF_subinterval_eq, exampleRFIF_fin3]; norm_num
    have hE_top : eVariationOn f
        (exampleRFIF.gridInterval rOne (exampleRFIF.kStar rOne (hS rOne)) j₁) = ⊤ :=
      exampleRFIF.eVariationOn_gridInterval_eq_top_of_ne_zero rOne 0 (hS_total rOne)
        (by norm_num : (1 / 2 : ℝ) < 2 / 3)
        (by
          rw [exampleRFIF.basicSet_one, scc_rOne, ← hsub3]
          exact subset_biUnion_of_mem (by simp))
        (by rw [← hsub3]; exact exampleRFIF_eVariationOn_I3_eq_top)
        (exampleRFIF.kStar rOne (hS rOne)) j₁ hj₁
    have hE : ∃ E ∈ exampleRFIF.basicIntervalSet rOne (exampleRFIF.kStar rOne (hS rOne) + 1),
        eVariationOn f E = ⊤ :=
      ⟨_, (exampleRFIF.mem_thetaSet_iff _ _ _).mp hj₁, hE_top⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hE h, period_rOne]
    norm_num
  have hd2 : exampleRFIF.drStar rTwo (hS rTwo) =
      1 + Real.log (exampleRFIF.upperRho rTwo) / Real.log 2 := by
    rw [GenAffineRFIF.drStar_def]
    obtain ⟨j₂, hj₂⟩ := exampleRFIF.thetaSet_nonempty rTwo (exampleRFIF.kStar rTwo (hS rTwo))
    have hsub4 : exampleRFIF.subinterval 4 = Icc (2 / 3) (5 / 6) := by
      rw [exampleRFIF_subinterval_eq, exampleRFIF_fin4]; norm_num
    have hE_top : eVariationOn f
        (exampleRFIF.gridInterval rTwo (exampleRFIF.kStar rTwo (hS rTwo)) j₂) = ⊤ :=
      exampleRFIF.eVariationOn_gridInterval_eq_top_of_ne_zero rTwo 0 (hS_total rTwo)
        (by norm_num : (2 / 3 : ℝ) < 5 / 6)
        (by
          rw [exampleRFIF.basicSet_one, scc_rTwo, ← hsub4]
          exact subset_biUnion_of_mem (by simp))
        (by rw [← hsub4]; exact exampleRFIF_eVariationOn_I4_eq_top)
        (exampleRFIF.kStar rTwo (hS rTwo)) j₂ hj₂
    have hE : ∃ E ∈ exampleRFIF.basicIntervalSet rTwo (exampleRFIF.kStar rTwo (hS rTwo) + 1),
        eVariationOn f E = ⊤ :=
      ⟨_, (exampleRFIF.mem_thetaSet_iff _ _ _).mp hj₂, hE_top⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hE h, period_rTwo]
    norm_num
  have ⟨h1_pos, h2_lt_1⟩ := log_upperRho_rTwo_lt_rOne
  have hd_eq :
      max (1 : ℝ) (Finset.univ.sup' Finset.univ_nonempty
          fun r : Fin exampleRFIF.sccCount ↦ exampleRFIF.drStar r (hS r)) =
        1 + Real.log (exampleRFIF.upperRho rOne) / Real.log 3 := by
    have hsup : (Finset.univ.sup' Finset.univ_nonempty
          fun r : Fin exampleRFIF.sccCount ↦ exampleRFIF.drStar r (hS r)) =
        1 + Real.log (exampleRFIF.upperRho rOne) / Real.log 3 := by
      refine le_antisymm (Finset.sup'_le _ _ fun r _ ↦ ?_) ?_
      · rcases scc_cases r with rfl | rfl
        · rw [hd1]
        · rw [hd2]; linarith
      · exact hd1.symm.le.trans
          (Finset.le_sup' (fun r ↦ exampleRFIF.drStar r (hS r)) (Finset.mem_univ rOne))
    rw [hsup, max_eq_right (by linarith)]
  have hmain := exampleRFIF.thm_main_exact_of_ne_zero hS
  rwa [hd_eq] at hmain

end ExactBoxDimension

end ExampleRFIF

end Papers.arxiv_2510_02754
