module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shreyas Singh, Zhuo Zhang, and AJ Hildebrand, "An Elementary Characterization of the
Gauss--Kuzmin Measure in the Theory of Continued Fractions", arXiv:2511.01992 (v1),
https://arxiv.org/abs/2511.01992v1 (Integers 25 (2025), Paper No. A89, 32 pp.). Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2511_01992.Characterization

import Mathlib.Data.Nat.Nth

/-!
# Single Test-String per Length Refinement of the Gauss--Kuzmin Characterization

Proof of the set-theoretic test-string refinement in Remark 3.2 of Singh--Zhang--Hildebrand under
standard Lean axioms: given any infinite set `S` of positive integers, there exists a single test
string `a_s` of positive integers of length `s` for each `s ∈ S` such that any Borel probability
measure `μ` on `[0, 1]` with continuous density `f` satisfying reversal symmetry
`μ(I(a_s)) = μ(I(a_s.reverse))` for all `s ∈ S` must equal `gaussMeasure` (and `f` must equal
`gaussDensity` on `[0, 1]`).

## Main declarations

`exists_test_strings_eq_gaussMeasure_of_infinite`,
`exists_test_strings_eq_gaussMeasure_fundamentalInterval`.

## Source correspondence

In `cf-uniqueness-final-revised2.tex` (`arXiv:2511.01992v1`):
- `\label{rem:thm1refinements}` (lines 1375--1382):
  `exists_test_strings_eq_gaussMeasure_of_infinite`,
  `exists_test_strings_eq_gaussMeasure_fundamentalInterval`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_01992

open Filter Function GenContFract MeasureTheory Set Topology
open scoped ENNReal

section SingleTestStringRefinement

private noncomputable def denseIrrSeq (m : ℕ) : ℝ :=
  let φ₀ : ℝ := infEvalInt 0 (fun _ ↦ 1)
  if m.unpair.1 < m.unpair.2 + 2 then ((m.unpair.1 : ℝ) + φ₀) / ((m.unpair.2 : ℝ) + 2) else φ₀

private lemma denseIrrSeq_mem_and_irrational (m : ℕ) :
    denseIrrSeq m ∈ Ioo (0 : ℝ) 1 ∧ Irrational (denseIrrSeq m) := by
  obtain ⟨_, _, hφ_lo, hφ_hi, hφ_irr, _⟩ := golden_ratio_infEval_witness
  set φ₀ : ℝ := infEvalInt 0 (fun _ ↦ 1)
  have hφ_pos : 0 < φ₀ := lt_trans (by norm_num) hφ_lo
  dsimp only [denseIrrSeq]
  split_ifs with hlt
  · have hj_le : (m.unpair.1 : ℝ) ≤ (m.unpair.2 : ℝ) + 1 := by
      exact_mod_cast Nat.le_of_lt_succ hlt
    have hk_pos : (0 : ℝ) < (m.unpair.2 : ℝ) + 2 := by positivity
    refine ⟨⟨div_pos (by positivity) hk_pos, (div_lt_one hk_pos).mpr (by linarith)⟩, ?_⟩
    rintro ⟨r, hr⟩
    apply hφ_irr
    refine ⟨r * (m.unpair.2 + 2) - m.unpair.1, ?_⟩
    push_cast
    have hmul : (r : ℝ) * ((m.unpair.2 : ℝ) + 2) = (m.unpair.1 : ℝ) + φ₀ := by
      rw [hr, div_mul_cancel₀ _ hk_pos.ne']
    linarith
  · exact ⟨⟨hφ_pos, hφ_hi⟩, hφ_irr⟩

private lemma denseIrrSeq_dense : Icc (0 : ℝ) 1 ⊆ closure (range denseIrrSeq) := by
  rw [← closure_Ioo (zero_ne_one (α := ℝ))]
  refine closure_minimal (fun y hy ↦ ?_) isClosed_closure
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hstep : 2 / ((k : ℝ) + 2) < ε := by
    have h1 : 1 / ((k : ℝ) + 2) < 1 / ((k : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    rw [show (2 : ℝ) / ((k : ℝ) + 2) = 2 * (1 / ((k : ℝ) + 2)) by ring]
    linarith
  let j : ℕ := ⌊y * ((k : ℝ) + 2)⌋₊
  have hy_nonneg : 0 ≤ y * ((k : ℝ) + 2) := mul_nonneg hy.1.le hk2_pos.le
  have hj_le_y : (j : ℝ) ≤ y * ((k : ℝ) + 2) := Nat.floor_le hy_nonneg
  have hy_lt_j : y * ((k : ℝ) + 2) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hj_lt : j < k + 2 := by
    have hprod : y * ((k : ℝ) + 2) < (k : ℝ) + 2 := by nlinarith [hy.2]
    have hj_real : (j : ℝ) < (k : ℝ) + 2 := lt_of_le_of_lt hj_le_y hprod
    exact_mod_cast hj_real
  refine ⟨denseIrrSeq (Nat.pair j k), ⟨Nat.pair j k, rfl⟩, ?_⟩
  obtain ⟨_, _, hφ_lo, hφ_hi, _, _⟩ := golden_ratio_infEval_witness
  set φ₀ : ℝ := infEvalInt 0 (fun _ ↦ 1)
  have hval : denseIrrSeq (Nat.pair j k) = ((j : ℝ) + φ₀) / ((k : ℝ) + 2) := by
    dsimp only [denseIrrSeq]
    rw [Nat.unpair_pair]
    split_ifs with h
    · rfl
    · exact absurd hj_lt h
  rw [hval, Real.dist_eq, show y - ((j : ℝ) + φ₀) / ((k : ℝ) + 2) =
      (y * ((k : ℝ) + 2) - (j : ℝ) - φ₀) / ((k : ℝ) + 2) by field_simp [hk2_pos.ne']; ring,
    abs_div, abs_of_pos hk2_pos]
  have habs : |y * ((k : ℝ) + 2) - (j : ℝ) - φ₀| < 2 := by
    rw [abs_lt]
    constructor <;> linarith
  exact (div_lt_div_of_pos_right habs hk2_pos).trans hstep

/-- Test-string refinement of the Gauss--Kuzmin characterization: for every infinite set `S` of
positive integers, there exists an indexed family `s ↦ a_s` of positive-integer strings with
`(a_s).length = s` for all `s ∈ S` such that any Borel probability measure `μ` on `[0, 1]` with
continuous density `f` satisfying `μ (cfCylinder (a_s)) = μ (cfCylinder (a_s).reverse)` for all
`s ∈ S` must equal `gaussMeasure` (and `f` agrees with `gaussDensity` on `[0, 1]`). -/
theorem exists_test_strings_eq_gaussMeasure_of_infinite {S : Set ℕ} (hS_pos : ∀ s ∈ S, 1 ≤ s)
    (hS_inf : S.Infinite) :
    ∃ aSeq : ℕ → List ℕ,
      (∀ s ∈ S, (aSeq s).length = s ∧ ∀ d ∈ aSeq s, 1 ≤ d) ∧
      ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℝ → ℝ),
        ContinuousOn f (Icc 0 1) →
        μ = (volume.restrict (Icc 0 1)).withDensity (fun x ↦ ENNReal.ofReal (f x)) →
        (∀ s ∈ S, μ (cfCylinder (aSeq s)) = μ (cfCylinder (aSeq s).reverse)) →
        μ = gaussMeasure ∧ ∀ x ∈ Icc (0 : ℝ) 1, f x = gaussDensity x := by
  classical
  have hS'_inf : (S \ {1}).Infinite := hS_inf.sdiff (finite_singleton 1)
  let e : ℕ → ℕ := Nat.nth (· ∈ S \ {1})
  have he_mem : ∀ n, e n ∈ S \ {1} := Nat.nth_mem_of_infinite hS'_inf
  have he_strict : StrictMono e := Nat.nth_strictMono hS'_inf
  have he_ge2 : ∀ n, 2 ≤ e n := fun n ↦ by
    have h1 := hS_pos (e n) (he_mem n).1
    have h2 : e n ≠ 1 := (he_mem n).2
    omega
  have he_add2 : ∀ n, n + 2 ≤ e n := fun n ↦ by
    induction n with
    | zero => exact he_ge2 0
    | succ n ih =>
      have hlt : e n < e (n + 1) := he_strict (Nat.lt_succ_self n)
      omega
  let pref : ℕ → ℕ → List ℕ := fun m k ↦
    (List.range (e (Nat.pair m k) - 1)).map fun i ↦ cfDigit (denseIrrSeq m) (i + 1)
  let tailDigit : ℕ → ℕ → ℕ := fun m k ↦
    (k + 1) * (convergentMatrix (pref m k) 0 0 + convergentMatrix (pref m k) 1 0 + 1)
  let built : ℕ → List ℕ := fun n ↦ pref n.unpair.1 n.unpair.2 ++ [tailDigit n.unpair.1 n.unpair.2]
  have hpref_pos : ∀ m k, ∀ d ∈ pref m k, 1 ≤ d := fun m k d hd ↦ by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd
    obtain ⟨hm_Ioo, hm_irr⟩ := denseIrrSeq_mem_and_irrational m
    exact ((irrational_iff_forall_one_le_cfDigit (Ioo_subset_Ico_self hm_Ioo)).mp hm_irr)
      (i + 1) (by omega)
  have htail_pos : ∀ m k, 1 ≤ tailDigit m k := fun m k ↦ by
    dsimp only [tailDigit]
    exact Nat.mul_pos (by omega) (by omega)
  have hbuilt_len : ∀ n, (built n).length = e n := fun n ↦ by
    have hge := he_ge2 n
    simp only [built, pref, List.length_append, List.length_map, List.length_range,
      List.length_singleton, Nat.pair_unpair]
    omega
  have hbuilt_pos : ∀ n, ∀ d ∈ built n, 1 ≤ d := fun n d hd ↦ by
    rcases List.mem_append.mp hd with hd | hd
    · exact hpref_pos _ _ d hd
    · exact List.mem_singleton.mp hd ▸ htail_pos _ _
  let aSeq : ℕ → List ℕ := fun s ↦
    if h : ∃ n, e n = s then built (Classical.choose h) else List.replicate s 1
  have haSeq_eq : ∀ n, aSeq (e n) = built n := fun n ↦ by
    dsimp only [aSeq]
    split_ifs with hex
    · rw [he_strict.injective (Classical.choose_spec hex)]
    · exact absurd ⟨n, rfl⟩ hex
  refine ⟨aSeq, fun s hs ↦ ?_, fun μ _ f hf_cont hμ hsym ↦ ?_⟩
  · by_cases hex : ∃ n, e n = s
    · obtain ⟨n, rfl⟩ := hex
      rw [haSeq_eq n]
      exact ⟨hbuilt_len n, hbuilt_pos n⟩
    · have hrep : aSeq s = List.replicate s 1 := by
        dsimp only [aSeq]
        exact dite_eq_right_iff.mpr fun h ↦ absurd h hex
      rw [hrep]
      refine ⟨List.length_replicate, fun d hd ↦ ?_⟩
      exact (List.eq_of_mem_replicate hd) ▸ le_rfl
  · have : NullSingletonClass μ := nullSingletonClass_of_withDensity hμ
    let g : ℝ → ℝ := fun x ↦ max (f x) 0
    have hg_cont : ContinuousOn g (Icc 0 1) := hf_cont.sup continuousOn_const
    have hg_nn : ∀ x ∈ Icc 0 1, 0 ≤ g x := fun x _ ↦ le_max_right (f x) 0
    have hμ_g : μ = (volume.restrict (Icc 0 1)).withDensity fun x ↦ ENNReal.ofReal (g x) := by
      convert hμ using 3 with x
      rcases le_total 0 (f x) with hfx | hfx
      · simp [g, max_eq_left hfx]
      · simp [g, max_eq_right hfx, ENNReal.ofReal_of_nonpos hfx]
    have hg_res : μ = gaussMeasure ∧ ∀ x ∈ Icc (0 : ℝ) 1, g x = gaussDensity x := by
      refine eq_gaussMeasure_of_dense_ratio
        (by rintro _ ⟨m, rfl⟩; exact Ioo_subset_Icc_self (denseIrrSeq_mem_and_irrational m).1)
        denseIrrSeq_dense hg_cont hμ_g ?_
      rintro _ ⟨m, rfl⟩
      set x₀ : ℝ := denseIrrSeq m
      obtain ⟨hx₀_Ioo, hx₀_irr⟩ := denseIrrSeq_mem_and_irrational m
      have hx₀_Ico : x₀ ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hx₀_Ioo
      have hdig : ∀ j, 1 ≤ j → 1 ≤ cfDigit x₀ j :=
        (irrational_iff_forall_one_le_cfDigit hx₀_Ico).mp hx₀_irr
      let L : ℕ → ℕ := fun k ↦ e (Nat.pair m k) - 1
      have hL_ge : ∀ k, k + 1 ≤ L k := fun k ↦ by
        have hpair : k ≤ Nat.pair m k := Nat.right_le_pair m k
        have h2 := he_add2 (Nat.pair m k)
        dsimp only [L]
        omega
      have hL_tendsto : Tendsto L atTop atTop :=
        tendsto_atTop_mono (fun k ↦ (Nat.le_succ k).trans (hL_ge k)) tendsto_id
      have hb_ne : ∀ k, pref m k ≠ [] := fun k ↦ by
        have h2 := he_ge2 (Nat.pair m k)
        exact List.ne_nil_of_length_pos (by simp [pref]; omega)
      have hb_val : ∀ k, cfListVal (pref m k) = finEvalInt 0 (cfDigit x₀) (L k) := fun k ↦ by
        rw [cfListVal_def, finEvalInt_def]
      have hb_tendsto : Tendsto (fun k ↦ cfListVal (pref m k)) atTop (𝓝 x₀) := by
        have htend := (tendsto_finEvalInt 0 hdig).comp hL_tendsto
        rw [← eq_infEvalInt_of_one_le_cfDigit hx₀_Ico hdig] at htend
        exact htend.congr fun k ↦ (hb_val k).symm
      let p' : ℕ → ℝ := fun k ↦ (convergentMatrix (pref m k) 0 0 : ℝ)
      let p : ℕ → ℝ := fun k ↦ (convergentMatrix (pref m k) 0 1 : ℝ)
      let q' : ℕ → ℝ := fun k ↦ (convergentMatrix (pref m k) 1 0 : ℝ)
      let q : ℕ → ℝ := fun k ↦ (convergentMatrix (pref m k) 1 1 : ℝ)
      let t : ℕ → ℝ := fun k ↦ (tailDigit m k : ℝ)
      let α : ℕ → ℝ := fun k ↦ (p' k + t k * p k) / (q' k + t k * q k)
      let δ : ℕ → ℝ := fun k ↦ 1 / ((q' k + t k * q k) * (q' k + (t k + 1) * q k))
      let s₁ : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ ((pref m k).length + 1) * δ k
      let β : ℕ → ℝ := fun k ↦ q k / (q' k + t k * q k)
      let ε : ℕ → ℝ := fun k ↦ 1 / ((q' k + t k * q k) * (p' k + q' k + t k * (p k + q k)))
      let s₂ : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ ((pref m k).length + 1) * ε k
      have hp_ge1 : ∀ k, 1 ≤ p k := fun k ↦
        Nat.one_le_cast.mpr (one_le_convergentMatrix_zero_one (hb_ne k) (hpref_pos m k))
      have hq_ge1 : ∀ k, 1 ≤ q k := fun k ↦
        Nat.one_le_cast.mpr (one_le_convergentMatrix_one_one (hpref_pos m k))
      have hp'_nn : ∀ k, 0 ≤ p' k := fun _ ↦ Nat.cast_nonneg _
      have hq'_nn : ∀ k, 0 ≤ q' k := fun _ ↦ Nat.cast_nonneg _
      have ht_eq : ∀ k : ℕ, t k = ((k : ℝ) + 1) * (p' k + q' k + 1) := fun k ↦ by
        dsimp only [t, tailDigit, p', q']
        push_cast
        rfl
      have ht_ge : ∀ k : ℕ, (k : ℝ) + 1 ≤ t k := fun k ↦ by
        rw [ht_eq k]
        nlinarith [hp'_nn k, hq'_nn k]
      have hδ_pos : ∀ k, 0 < δ k := fun k ↦
        div_pos one_pos (mul_pos (by nlinarith [hq'_nn k, ht_ge k, hq_ge1 k])
          (by nlinarith [hq'_nn k, ht_ge k, hq_ge1 k]))
      have hε_pos : ∀ k, 0 < ε k := fun k ↦
        div_pos one_pos (mul_pos (by nlinarith [hq'_nn k, ht_ge k, hq_ge1 k])
          (by nlinarith [hp'_nn k, hq'_nn k, ht_ge k, hp_ge1 k, hq_ge1 k]))
      have hs₁_abs : ∀ k, |s₁ k| = δ k := fun k ↦ by
        simp only [s₁, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (hδ_pos k)]
      have hs₂_abs : ∀ k, |s₂ k| = ε k := fun k ↦ by
        simp only [s₂, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (hε_pos k)]
      have hinv_k : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hα_diff : Tendsto (fun k ↦ α k - cfListVal (pref m k)) atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) (fun k ↦ ?_) hinv_k
        rw [Real.norm_eq_abs, cfListVal_eq_convergentMatrix_div (hpref_pos m k)]
        have hq0 : (0 : ℝ) < q k := lt_of_lt_of_le zero_lt_one (hq_ge1 k)
        have hden0 : (0 : ℝ) < q' k + t k * q k := by nlinarith [hq'_nn k, ht_ge k, hq_ge1 k]
        have hdet : |p' k * q k - p k * q' k| = 1 := by
          have hz := det_convergentMatrix_int (pref m k)
          rw [Matrix.det_fin_two] at hz
          simp only [Matrix.map_apply] at hz
          have hzr : p' k * q k - p k * q' k = (-1 : ℝ) ^ (pref m k).length := by
            dsimp only [p', p, q', q]
            exact_mod_cast hz
          rw [hzr, abs_pow, abs_neg, abs_one, one_pow]
        have hsub_eq : α k - p k / q k =
            (p' k * q k - p k * q' k) / (q k * (q' k + t k * q k)) := by
          dsimp only [α]
          field_simp [hq0.ne', hden0.ne']
          ring
        change |α k - p k / q k| ≤ 1 / ((k : ℝ) + 1)
        rw [hsub_eq, abs_div, hdet, abs_of_pos (mul_pos hq0 hden0)]
        exact one_div_le_one_div_of_le (by positivity)
          (by nlinarith [hq'_nn k, ht_ge k, hq_ge1 k])
      have hα_lim : Tendsto α atTop (𝓝 x₀) := by
        simpa using hα_diff.add hb_tendsto
      have hβ_lim : Tendsto β atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) (fun k ↦ ?_) hinv_k
        have hden0 : (0 : ℝ) < q' k + t k * q k := by nlinarith [hq'_nn k, ht_ge k, hq_ge1 k]
        rw [Real.norm_eq_abs, abs_of_pos (div_pos (lt_of_lt_of_le zero_lt_one (hq_ge1 k)) hden0)]
        change q k / (q' k + t k * q k) ≤ 1 / ((k : ℝ) + 1)
        rw [div_le_div_iff₀ hden0 (by positivity)]
        nlinarith [hq'_nn k, ht_ge k, hq_ge1 k]
      have hs₁_lim : Tendsto s₁ atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) (fun k ↦ ?_) hinv_k
        rw [Real.norm_eq_abs, hs₁_abs k]
        have hf1 : (k : ℝ) + 1 ≤ q' k + t k * q k := by nlinarith [hq'_nn k, ht_ge k, hq_ge1 k]
        have hf2 : 1 ≤ q' k + (t k + 1) * q k := by nlinarith [hq'_nn k, ht_ge k, hq_ge1 k]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have hs₂_lim : Tendsto s₂ atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) (fun k ↦ ?_) hinv_k
        rw [Real.norm_eq_abs, hs₂_abs k]
        have hf1 : (k : ℝ) + 1 ≤ q' k + t k * q k := by nlinarith [hq'_nn k, ht_ge k, hq_ge1 k]
        have hf2 : 1 ≤ p' k + q' k + t k * (p k + q k) :=
          by nlinarith [hp'_nn k, hq'_nn k, ht_ge k, hp_ge1 k, hq_ge1 k]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have hI₁ : ∀ k, fundamentalInterval (pref m k ++ [tailDigit m k]) =
          orientedIco (α k) (α k + s₁ k) := fun k ↦ by
        rw [fundamentalInterval_concat (hpref_pos m k) (htail_pos m k)]
        simp only [α, s₁, δ, p', p, q', q, t, mul_one_div]
      have hI₂ : ∀ k, fundamentalInterval (tailDigit m k :: (pref m k).reverse) =
          orientedIco (β k) (β k + s₂ k) := fun k ↦ by
        rw [fundamentalInterval_cons_reverse (htail_pos m k) (hpref_pos m k)]
        simp only [β, s₂, ε, p', p, q', q, t, mul_one_div]
      have hsub₁ : ∀ᶠ k in atTop, orientedIco (α k) (α k + s₁ k) ⊆ Icc (0 : ℝ) 1 :=
        Eventually.of_forall fun k ↦ by
          rw [← hI₁ k]
          exact fundamentalInterval_subset_Icc (by
            simpa [built, Nat.unpair_pair] using hbuilt_pos (Nat.pair m k))
      have hsub₂ : ∀ᶠ k in atTop, orientedIco (β k) (β k + s₂ k) ⊆ Icc (0 : ℝ) 1 :=
        Eventually.of_forall fun k ↦ by
          rw [← hI₂ k]
          refine fundamentalInterval_subset_Icc fun d hd ↦ ?_
          rcases List.mem_cons.mp hd with rfl | hd
          · exact htail_pos m k
          · exact hpref_pos m k d (List.mem_reverse.mp hd)
      have hint₁ := tendsto_integral_orientedIco_div hg_cont (Ioo_subset_Icc_self hx₀_Ioo)
        hsub₁ (Eventually.of_forall fun k ↦ abs_pos.mp (by rw [hs₁_abs k]; exact hδ_pos k))
        hα_lim hs₁_lim
      have hint₂ := tendsto_integral_orientedIco_div hg_cont ⟨le_rfl, zero_le_one⟩
        hsub₂ (Eventually.of_forall fun k ↦ abs_pos.mp (by rw [hs₂_abs k]; exact hε_pos k))
        hβ_lim hs₂_lim
      have hnum_err : Tendsto (fun k ↦ (q' k + q k) / (t k * q k)) atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun k : ℕ ↦ 2 * (1 / ((k : ℝ) + 1))) (fun k ↦ ?_)
          (by simpa using hinv_k.const_mul 2)
        have hden_pos : 0 < t k * q k := mul_pos (by linarith [ht_ge k]) (by linarith [hq_ge1 k])
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith [hq'_nn k, hq_ge1 k])
          hden_pos.le), show 2 * (1 / ((k : ℝ) + 1)) = 2 / ((k : ℝ) + 1) by ring,
          div_le_div_iff₀ hden_pos (by positivity)]
        have hmid : q' k + q k ≤ 2 * ((p' k + q' k + 1) * q k) :=
          by nlinarith [hp'_nn k, hq'_nn k, hq_ge1 k]
        have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        rw [ht_eq k, show 2 * (((k : ℝ) + 1) * (p' k + q' k + 1) * q k) =
            (2 * ((p' k + q' k + 1) * q k)) * ((k : ℝ) + 1) by ring]
        exact mul_le_mul_of_nonneg_right hmid hk_pos.le
      have hden_err : Tendsto (fun k ↦ (p' k + q' k) / (t k * q k)) atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) (fun k ↦ ?_) hinv_k
        have hden_pos : 0 < t k * q k := mul_pos (by linarith [ht_ge k]) (by linarith [hq_ge1 k])
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith [hp'_nn k, hq'_nn k])
          hden_pos.le), div_le_div_iff₀ hden_pos (by positivity)]
        have hmid : p' k + q' k ≤ (p' k + q' k + 1) * q k :=
          by nlinarith [hp'_nn k, hq'_nn k, hq_ge1 k]
        have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        rw [ht_eq k, show 1 * (((k : ℝ) + 1) * (p' k + q' k + 1) * q k) =
            ((p' k + q' k + 1) * q k) * ((k : ℝ) + 1) by ring]
        exact mul_le_mul_of_nonneg_right hmid hk_pos.le
      have hpq_tendsto : Tendsto (fun k ↦ p k / q k) atTop (𝓝 x₀) :=
        hb_tendsto.congr fun k ↦ cfListVal_eq_convergentMatrix_div (hpref_pos m k)
      have hratio : Tendsto (fun k ↦ |s₂ k| / |s₁ k|) atTop (𝓝 (1 / (1 + x₀))) := by
        have hnum_t : Tendsto (fun k ↦ 1 + (q' k + q k) / (t k * q k)) atTop (𝓝 1) := by
          simpa using hnum_err.const_add 1
        have hden_t : Tendsto (fun k ↦ 1 + p k / q k + (p' k + q' k) / (t k * q k))
            atTop (𝓝 (1 + x₀)) := by
          simpa using (hpq_tendsto.const_add 1).add hden_err
        refine (hnum_t.div hden_t (by linarith [hx₀_Ioo.1])).congr fun k ↦ ?_
        have h1 : q' k + t k * q k ≠ 0 := by nlinarith [hq'_nn k, ht_ge k, hq_ge1 k]
        have h2 : q' k + (t k + 1) * q k ≠ 0 := by nlinarith [hq'_nn k, ht_ge k, hq_ge1 k]
        have h3 : p' k + q' k + t k * (p k + q k) ≠ 0 :=
          by nlinarith [hp'_nn k, hq'_nn k, ht_ge k, hp_ge1 k, hq_ge1 k]
        have ht0 : t k ≠ 0 := by linarith [ht_ge k]
        have hq0 : q k ≠ 0 := by linarith [hq_ge1 k]
        have htq0 : t k * q k ≠ 0 := mul_ne_zero ht0 hq0
        simp only [Pi.div_apply, hs₂_abs k, hs₁_abs k, ε, δ]
        have hlhs : (1 + (q' k + q k) / (t k * q k)) /
              (1 + p k / q k + (p' k + q' k) / (t k * q k)) =
            (q' k + (t k + 1) * q k) / (p' k + q' k + t k * (p k + q k)) := by
          have hnum_eq : (1 + (q' k + q k) / (t k * q k)) * (t k * q k) =
              q' k + (t k + 1) * q k := by field_simp [htq0]; ring
          have hden_eq : (1 + p k / q k + (p' k + q' k) / (t k * q k)) * (t k * q k) =
              p' k + q' k + t k * (p k + q k) := by field_simp [ht0, hq0]; ring
          rw [← mul_div_mul_right _ _ htq0, hnum_eq, hden_eq]
        have hrhs : 1 / ((q' k + t k * q k) * (p' k + q' k + t k * (p k + q k))) /
              (1 / ((q' k + t k * q k) * (q' k + (t k + 1) * q k))) =
            (q' k + (t k + 1) * q k) / (p' k + q' k + t k * (p k + q k)) := by
          rw [div_eq_div_iff (one_div_ne_zero (mul_ne_zero h1 h2)) h3]
          apply mul_right_cancel₀ h1
          have hu1 := one_div_mul_cancel (mul_ne_zero h1 h3)
          have hu2 := one_div_mul_cancel (mul_ne_zero h1 h2)
          linear_combination hu1 - hu2
        exact hlhs.trans hrhs.symm
      have heq_ev : (fun k ↦ (∫ x in orientedIco (α k) (α k + s₁ k), g x) / |s₁ k|) =
          fun k ↦ ((∫ x in orientedIco (β k) (β k + s₂ k), g x) / |s₂ k|) *
            (|s₂ k| / |s₁ k|) := funext fun k ↦ by
        have hsS : e (Nat.pair m k) ∈ S := (he_mem (Nat.pair m k)).1
        have hsym_k := hsym (e (Nat.pair m k)) hsS
        rw [haSeq_eq (Nat.pair m k)] at hsym_k
        have hbuilt_eq : built (Nat.pair m k) = pref m k ++ [tailDigit m k] := by
          simp [built, Nat.unpair_pair]
        rw [hbuilt_eq, List.reverse_append, List.reverse_singleton, List.singleton_append] at hsym_k
        have hat : ∀ d ∈ pref m k ++ [tailDigit m k], 1 ≤ d := by
          rw [← hbuilt_eq]
          exact hbuilt_pos (Nat.pair m k)
        have htr : ∀ d ∈ tailDigit m k :: (pref m k).reverse, 1 ≤ d := fun d hd ↦ by
          rcases List.mem_cons.mp hd with rfl | hd
          · exact htail_pos m k
          · exact hpref_pos m k d (List.mem_reverse.mp hd)
        have hmeas_eq : μ (fundamentalInterval (pref m k ++ [tailDigit m k])) =
            μ (fundamentalInterval (tailDigit m k :: (pref m k).reverse)) := by
          rw [← measure_cfCylinder_eq_fundamentalInterval hat,
            ← measure_cfCylinder_eq_fundamentalInterval htr, hsym_k]
        have hreal_eq : μ.real (fundamentalInterval (pref m k ++ [tailDigit m k])) =
            μ.real (fundamentalInterval (tailDigit m k :: (pref m k).reverse)) :=
          (measureReal_eq_measureReal_iff (measure_ne_top μ _) (measure_ne_top μ _)).mpr hmeas_eq
        rw [measure_real_apply_of_withDensity_Icc hg_cont hg_nn hμ_g
            (measurableSet_fundamentalInterval _) (fundamentalInterval_subset_Icc hat),
          measure_real_apply_of_withDensity_Icc hg_cont hg_nn hμ_g
            (measurableSet_fundamentalInterval _) (fundamentalInterval_subset_Icc htr),
          hI₁ k, hI₂ k] at hreal_eq
        have hs₂_pos : (0 : ℝ) < |s₂ k| := by rw [hs₂_abs k]; exact hε_pos k
        rw [hreal_eq, div_mul_div_cancel₀ hs₂_pos.ne']
      have hval := tendsto_nhds_unique hint₁ ((hint₂.mul hratio).congr (congrFun heq_ev.symm))
      rw [hval, mul_one_div]
    refine ⟨hg_res.1, fun x hx ↦ ?_⟩
    have hmax : max (f x) 0 = gaussDensity x := hg_res.2 x hx
    have hpos : 0 < gaussDensity x := gaussDensity_pos hx.1
    rcases le_total 0 (f x) with hfx | hfx
    · rwa [max_eq_left hfx] at hmax
    · rw [max_eq_right hfx] at hmax
      linarith

/-- Fundamental-interval form of the test-string refinement: for every infinite set `S` of positive
integers, there exists an indexed family `s ↦ a_s` of positive-integer strings with
`(a_s).length = s` for all `s ∈ S` such that reversal symmetry on `fundamentalInterval (a_s)` for
all `s ∈ S` characterizes `gaussMeasure` and `gaussDensity`. -/
theorem exists_test_strings_eq_gaussMeasure_fundamentalInterval {S : Set ℕ}
    (hS_pos : ∀ s ∈ S, 1 ≤ s) (hS_inf : S.Infinite) :
    ∃ aSeq : ℕ → List ℕ,
      (∀ s ∈ S, (aSeq s).length = s ∧ ∀ d ∈ aSeq s, 1 ≤ d) ∧
      ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℝ → ℝ),
        ContinuousOn f (Icc 0 1) →
        μ = (volume.restrict (Icc 0 1)).withDensity (fun x ↦ ENNReal.ofReal (f x)) →
        (∀ s ∈ S, μ (fundamentalInterval (aSeq s)) = μ (fundamentalInterval (aSeq s).reverse)) →
        μ = gaussMeasure ∧ ∀ x ∈ Icc (0 : ℝ) 1, f x = gaussDensity x := by
  obtain ⟨aSeq, hlen_pos, hchar⟩ := exists_test_strings_eq_gaussMeasure_of_infinite hS_pos hS_inf
  refine ⟨aSeq, hlen_pos, fun μ _ f hf_cont hμ hsym ↦ ?_⟩
  have : NullSingletonClass μ := nullSingletonClass_of_withDensity hμ
  refine hchar μ f hf_cont hμ fun s hs ↦ ?_
  have ha : ∀ d ∈ aSeq s, 1 ≤ d := (hlen_pos s hs).2
  have har : ∀ d ∈ (aSeq s).reverse, 1 ≤ d := by simpa using ha
  rw [measure_cfCylinder_eq_fundamentalInterval ha,
    measure_cfCylinder_eq_fundamentalInterval har, hsym s hs]

end SingleTestStringRefinement

end Papers.arxiv_2511_01992
