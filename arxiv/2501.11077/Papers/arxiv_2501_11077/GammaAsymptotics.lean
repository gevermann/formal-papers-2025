module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiffany Y. Y. Lo, Gesine Reinert, Ruihua
   Zhang, "Isolated vertices in two duplication-divergence models with edge deletion",
   arXiv:2501.11077 (v1), https://arxiv.org/abs/2501.11077. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2501_11077.Parameters

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Gamma Asymptotics, Power-Logarithmic Sums, and Deterministic Limit Lemmas

This module develops Gamma-ratio product and telescoping identities, Gautschi–Stirling asymptotic
estimates, finite power-logarithmic sum bounds, and deterministic sequence convergence lemmas
(Kronecker's lemma, weighted Stolz–Cesàro lower bounds, and pointwise convergence of probability
mass sequences from eventual lower bounds) used in the analysis of duplication-divergence random
graph models with edge deletion (`arXiv:2501.11077v1`, under standard Lean axioms).

## Main declarations

- Gamma products, telescoping sums, and asymptotic bounds:
  `Papers.«arxiv-2501.11077».prod_one_add_div_eq_gamma`,
  `Papers.«arxiv-2501.11077».prod_one_sub_div_inv_eq_gamma`,
  `Papers.«arxiv-2501.11077».sum_gamma_div_gamma_sub`,
  `Papers.«arxiv-2501.11077».tendsto_gamma_add_div_gamma_mul_rpow`,
  `Papers.«arxiv-2501.11077».exists_pos_bounds_gamma_add_div_gamma`.
- Finite power-logarithmic sum estimates: `Papers.«arxiv-2501.11077».exists_sum_Icc_rpow_le_of_neg`,
  `Papers.«arxiv-2501.11077».exists_sum_Icc_inv_le_log`,
  `Papers.«arxiv-2501.11077».exists_sum_Icc_rpow_le_const`,
  `Papers.«arxiv-2501.11077».exists_sum_Icc_rpow_mul_log_le_of_neg`,
  `Papers.«arxiv-2501.11077».exists_sum_Icc_inv_mul_log_le_sq`,
  `Papers.«arxiv-2501.11077».exists_sum_Icc_rpow_mul_log_le_const`,
  `Papers.«arxiv-2501.11077».exists_sum_Icc_rpow_mul_log_le`,
  `Papers.«arxiv-2501.11077».exists_sum_Icc_rpow_one_sub_div_le_weakBMBeta`.
- Deterministic sequence convergence lemmas:
  `Papers.«arxiv-2501.11077».tendsto_sum_div_of_tendsto_sum_div`,
  `Papers.«arxiv-2501.11077».eventually_gt_sum_mul_div_of_eventually_gt`,
  `Papers.«arxiv-2501.11077».tendsto_of_forall_eventually_gt_of_tsum_eq_one`.

## Source correspondence

- Lemma `\label{lemma:weakBM}`, Equations `\label{cm}`, `\label{sc}`, `\label{eq:dm}`
  (`arxiv_main.tex`, lines 615–728): `prod_one_sub_div_inv_eq_gamma`, `sum_gamma_div_gamma_sub`,
  `tendsto_gamma_add_div_gamma_mul_rpow`, `exists_pos_bounds_gamma_add_div_gamma`, and
  `exists_sum_Icc_rpow_one_sub_div_le_weakBMBeta`.
- Lemma `\label{lemmafirstmoment}`, Equations `\label{eq:psi1bd}`, `\label{b1}`–`\label{b3}`
  (`arxiv_main.tex`, lines 504–543, 1204–1271): `prod_one_add_div_eq_gamma`,
  `exists_sum_Icc_rpow_le_of_neg`, `exists_sum_Icc_inv_le_log`,
  `exists_sum_Icc_rpow_le_const`, and `exists_sum_Icc_rpow_mul_log_le*`.
- Theorem `\label{thm: pq1case}` (`arxiv_main.tex`, lines 846–899):
  `tendsto_sum_div_of_tendsto_sum_div`, `eventually_gt_sum_mul_div_of_eventually_gt`, and
  `tendsto_of_forall_eventually_gt_of_tsum_eq_one` (`[Thörnblad 2015, Lemma 3.1]`).

-/

public section

namespace Papers.arxiv_2501_11077

open Filter

/-! ### Gamma products, telescoping sums, and asymptotic bounds -/

/-- Rising finite product `∏_{k = m₁}^{m - 1} (1 + a / k)` expressed as a ratio of Gamma values. -/
theorem prod_one_add_div_eq_gamma {m₁ m : ℕ} {a : ℝ} (hm₁ : 1 ≤ m₁) (hm : m₁ ≤ m)
    (ha : 0 < (m₁ : ℝ) + a) :
    ∏ k ∈ Finset.Ico m₁ m, (1 + a / (k : ℝ)) =
      Real.Gamma ((m : ℝ) + a) * Real.Gamma m₁ /
        (Real.Gamma ((m₁ : ℝ) + a) * Real.Gamma m) := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.prod_empty]
    have hm₁_pos : (0 : ℝ) < m₁ := by positivity
    have hne : Real.Gamma ((m₁ : ℝ) + a) * Real.Gamma m₁ ≠ 0 :=
      mul_ne_zero (Real.Gamma_pos_of_pos ha).ne' (Real.Gamma_pos_of_pos hm₁_pos).ne'
    exact (div_self hne).symm
  | succ n hn ih =>
    rw [Finset.prod_Ico_succ_top hn, ih]
    have hm₁_le : (m₁ : ℝ) ≤ n := Nat.cast_le.mpr hn
    have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hm₁_le
    have hna_pos : 0 < (n : ℝ) + a := by linarith
    have hGna : Real.Gamma (((n + 1 : ℕ) : ℝ) + a) =
        ((n : ℝ) + a) * Real.Gamma ((n : ℝ) + a) := by
      rw [Nat.cast_add, Nat.cast_one, show (n : ℝ) + 1 + a = (n : ℝ) + a + 1 by ring]
      exact Real.Gamma_add_one hna_pos.ne'
    have hGn : Real.Gamma ((n + 1 : ℕ) : ℝ) = (n : ℝ) * Real.Gamma n := by
      rw [Nat.cast_add, Nat.cast_one]; exact Real.Gamma_add_one hn_pos.ne'
    rw [hGna, hGn]
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hGn_ne : Real.Gamma (n : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hn_pos).ne'
    have hGm₁a_ne : Real.Gamma ((m₁ : ℝ) + a) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    field_simp

/-- Reciprocal product `∏_{i = m₁ + 1}^m (1 - u / (i - 1))⁻¹` expressed as a ratio of Gamma
values. -/
theorem prod_one_sub_div_inv_eq_gamma {m₁ m : ℕ} {u : ℝ} (hm₁ : 1 ≤ m₁) (hm : m₁ ≤ m)
    (hu : u < (m₁ : ℝ)) :
    ∏ i ∈ Finset.Icc (m₁ + 1) m, (1 - u / ((i : ℝ) - 1))⁻¹ =
      Real.Gamma m * Real.Gamma ((m₁ : ℝ) - u) /
        (Real.Gamma ((m : ℝ) - u) * Real.Gamma m₁) := by
  have hprod : ∏ i ∈ Finset.Icc (m₁ + 1) m, (1 - u / ((i : ℝ) - 1))⁻¹ =
      (∏ k ∈ Finset.Ico m₁ m, (1 + (-u) / (k : ℝ)))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Icc, Finset.mem_Ico] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ heq; simp only [Finset.mem_Icc] at hi₁ hi₂; omega
    · intro k hk; simp only [Finset.mem_Ico] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi; simp only [Finset.mem_Icc] at hi
      rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one, neg_div, ← sub_eq_add_neg]
  rw [hprod, prod_one_add_div_eq_gamma hm₁ hm (by linarith : 0 < (m₁ : ℝ) + (-u)), inv_div]
  simp only [← sub_eq_add_neg, mul_comm (Real.Gamma ((m₁ : ℝ) - u)) (Real.Gamma m)]

/-- Exact telescoping identity `(u + 1) ∑_{i = m₁ + 1}^m Γ(i) / Γ(i - u) =
Γ(m + 1) / Γ(m - u) - Γ(m₁ + 1) / Γ(m₁ - u)`. -/
theorem sum_gamma_div_gamma_sub {m₁ m : ℕ} {u : ℝ} (hm : m₁ ≤ m) (hu : u < (m₁ : ℝ)) :
    (u + 1) * ∑ i ∈ Finset.Icc (m₁ + 1) m, Real.Gamma i / Real.Gamma ((i : ℝ) - u) =
      Real.Gamma ((m : ℝ) + 1) / Real.Gamma ((m : ℝ) - u) -
        Real.Gamma ((m₁ : ℝ) + 1) / Real.Gamma ((m₁ : ℝ) - u) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hIcc : Finset.Icc (m₁ + 1) (n + 1) = insert (n + 1) (Finset.Icc (m₁ + 1) n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : n + 1 ∉ Finset.Icc (m₁ + 1) n := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnotmem, mul_add, ih]
    have hnu_pos : 0 < (n : ℝ) - u := by linarith [show (m₁ : ℝ) ≤ n from Nat.cast_le.mpr hn]
    have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hGn2 : Real.Gamma (((n + 1 : ℕ) : ℝ) + 1) =
        ((n + 1 : ℕ) : ℝ) * Real.Gamma ((n + 1 : ℕ) : ℝ) := Real.Gamma_add_one hn1_pos.ne'
    have hGnu1 : Real.Gamma (((n + 1 : ℕ) : ℝ) - u) =
        ((n : ℝ) - u) * Real.Gamma ((n : ℝ) - u) := by
      rw [Nat.cast_add, Nat.cast_one, show (n : ℝ) + 1 - u = (n : ℝ) - u + 1 by ring]
      exact Real.Gamma_add_one hnu_pos.ne'
    have hGn1_cast : Real.Gamma ((n : ℝ) + 1) = Real.Gamma ((n + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
    rw [hGn2, hGnu1, hGn1_cast]
    have hnu_ne : (n : ℝ) - u ≠ 0 := hnu_pos.ne'
    have hGnu_ne : Real.Gamma ((n : ℝ) - u) ≠ 0 := (Real.Gamma_pos_of_pos hnu_pos).ne'
    field_simp; push_cast; ring

private lemma prod_range_add_eq_gamma_div {s : ℝ} (hs : 0 < s) (k : ℕ) :
    ∏ j ∈ Finset.range k, (s + (j : ℝ)) = Real.Gamma (s + (k : ℝ)) / Real.Gamma s := by
  induction k with
  | zero => simp [(Real.Gamma_pos_of_pos hs).ne']
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.cast_add, Nat.cast_one, ← add_assoc,
      Real.Gamma_add_one (by positivity : s + (k : ℝ) ≠ 0)]
    ring

private lemma tendsto_gamma_add_div_gamma_mul_rpow_of_pos {s : ℝ} (hs : 0 < s) :
    Tendsto (fun m : ℕ ↦ Real.Gamma ((m : ℝ) + s) / Real.Gamma m * (m : ℝ) ^ (-s))
      atTop (nhds 1) := by
  have hGs_pos : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs
  have hseq : Tendsto (fun n : ℕ ↦ Real.GammaSeq s n / Real.Gamma s) atTop (nhds 1) := by
    simpa [div_self hGs_pos.ne'] using (Real.GammaSeq_tendsto_Gamma s).div_const (Real.Gamma s)
  have hseq_inv : Tendsto (fun n : ℕ ↦ (Real.GammaSeq s n / Real.Gamma s)⁻¹) atTop (nhds 1) := by
    simpa using hseq.inv₀ one_ne_zero
  have hratio : Tendsto (fun n : ℕ ↦ (1 + (1 : ℝ) / (n : ℝ)) ^ (-s)) atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 + (1 : ℝ) / (n : ℝ)) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at h1
    simpa using h1.rpow_const (Or.inl one_ne_zero)
  have hmul := hseq_inv.mul hratio
  rw [mul_one] at hmul
  rw [← tendsto_add_atTop_iff_nat 1]
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hGseq : Real.GammaSeq s n / Real.Gamma s =
      (n : ℝ) ^ s * Real.Gamma ((n + 1 : ℕ) : ℝ) / Real.Gamma (((n + 1 : ℕ) : ℝ) + s) := by
    rw [Real.GammaSeq, prod_range_add_eq_gamma_div hs (n + 1), ← Real.Gamma_nat_eq_factorial,
      add_comm s ((n + 1 : ℕ) : ℝ)]
    have hGs_ne : Real.Gamma s ≠ 0 := hGs_pos.ne'
    have hGns_ne : Real.Gamma (((n + 1 : ℕ) : ℝ) + s) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    push_cast; field_simp
  rw [hGseq, inv_div]
  have hbase : 1 + (1 : ℝ) / (n : ℝ) = ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    field_simp; push_cast; ring
  rw [hbase, Real.div_rpow hn1_pos.le hn_pos.le (-s), Real.rpow_neg hn_pos.le s]
  have hpow_ne : (n : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos hn_pos s).ne'
  have hGn1_ne : Real.Gamma ((n + 1 : ℕ) : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hn1_pos).ne'
  field_simp

private lemma tendsto_prod_one_add_div (a : ℝ) (k : ℕ) :
    Tendsto (fun m : ℕ ↦ ∏ j ∈ Finset.range k, (1 + (a + (j : ℝ)) / (m : ℝ)))
      atTop (nhds 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hterm : Tendsto (fun m : ℕ ↦ 1 + (a + (k : ℝ)) / (m : ℝ)) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at hterm
    have hmul := ih.mul hterm
    rw [mul_one] at hmul
    simpa [Finset.prod_range_succ] using hmul

private lemma prod_one_add_div_range_eq {a : ℝ} {m : ℕ} (hm_ne : (m : ℝ) ≠ 0) (k : ℕ) :
    ∏ j ∈ Finset.range k, (1 + (a + (j : ℝ)) / (m : ℝ)) =
      (∏ j ∈ Finset.range k, ((m : ℝ) + a + (j : ℝ))) / (m : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.prod_range_succ, Finset.prod_range_succ, ih, pow_succ]; field_simp; ring

/-- Gautschi–Stirling asymptotic limit `Γ(m + a) / Γ(m) * m^{-a} → 1` as `m → ∞` for any real
shift `a`. -/
theorem tendsto_gamma_add_div_gamma_mul_rpow (a : ℝ) :
    Tendsto (fun m : ℕ ↦ Real.Gamma ((m : ℝ) + a) / Real.Gamma m * (m : ℝ) ^ (-a))
      atTop (nhds 1) := by
  let k : ℕ := ⌈1 - a⌉₊
  have hs : 0 < a + (k : ℝ) := by linarith [Nat.le_ceil (1 - a)]
  have hdiv := (tendsto_gamma_add_div_gamma_mul_rpow_of_pos hs).div
    (tendsto_prod_one_add_div a k) one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (⌈-a⌉₊ + 1)] with m hm
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by positivity
  have hma_pos : 0 < (m : ℝ) + a := by
    linarith [Nat.le_ceil (-a), (show (⌈-a⌉₊ : ℝ) + 1 < (m : ℝ) by exact_mod_cast hm)]
  have hGshift : Real.Gamma ((m : ℝ) + (a + (k : ℝ))) =
      (∏ j ∈ Finset.range k, ((m : ℝ) + a + (j : ℝ))) * Real.Gamma ((m : ℝ) + a) := by
    rw [← add_assoc, prod_range_add_eq_gamma_div hma_pos k,
      div_mul_cancel₀ _ (Real.Gamma_pos_of_pos hma_pos).ne']
  have hprod_eq := prod_one_add_div_range_eq (a := a) hm_pos.ne' k
  have hrpow : (m : ℝ) ^ (-(a + (k : ℝ))) = (m : ℝ) ^ (-a) / (m : ℝ) ^ k := by
    rw [neg_add, Real.rpow_add hm_pos, Real.rpow_neg hm_pos.le (k : ℝ), Real.rpow_natCast,
      div_eq_mul_inv]
  have hprod_pos : 0 < ∏ j ∈ Finset.range k, ((m : ℝ) + a + (j : ℝ)) :=
    Finset.prod_pos fun j _ ↦ by positivity
  dsimp only [Pi.div_apply]
  rw [hGshift, hprod_eq, hrpow]
  have hm_pow_ne : (m : ℝ) ^ k ≠ 0 := pow_ne_zero k hm_pos.ne'
  have hGm_ne : Real.Gamma (m : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hm_pos).ne'
  have hprod_ne : ∏ j ∈ Finset.range k, ((m : ℝ) + a + (j : ℝ)) ≠ 0 := hprod_pos.ne'
  field_simp

private lemma exists_pos_bounds_Ico {f : ℕ → ℝ} {m₁ : ℕ} (hf_pos : ∀ m ≥ m₁, 0 < f m) (k : ℕ) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ m ∈ Finset.Ico m₁ (m₁ + k), c₁ ≤ f m ∧ f m ≤ c₂ := by
  induction k with
  | zero => exact ⟨1, zero_lt_one, 1, zero_lt_one, fun m hm ↦ by simp at hm⟩
  | succ k ih =>
    obtain ⟨c₁, hc₁, c₂, hc₂, h⟩ := ih
    have hfk : 0 < f (m₁ + k) := hf_pos (m₁ + k) (by omega)
    refine ⟨min c₁ (f (m₁ + k)), lt_min hc₁ hfk, max c₂ (f (m₁ + k)), lt_max_of_lt_left hc₂, ?_⟩
    intro m hm; rw [Finset.mem_Ico] at hm
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hm.2) with rfl | hlt
    · exact ⟨min_le_right _ _, le_max_right _ _⟩
    · obtain ⟨h1, h2⟩ := h m (Finset.mem_Ico.mpr ⟨hm.1, hlt⟩)
      exact ⟨le_trans (min_le_left _ _) h1, le_trans h2 (le_max_left _ _)⟩

/-- Uniform positive two-sided `m^a` bounds on `Γ(m + a) / Γ(m)` for all `m ≥ m₁` whenever
`1 ≤ m₁` and `0 < m₁ + a`. -/
theorem exists_pos_bounds_gamma_add_div_gamma {a : ℝ} {m₁ : ℕ} (hm₁ : 1 ≤ m₁)
    (ha : 0 < (m₁ : ℝ) + a) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ m ≥ m₁,
      c₁ * (m : ℝ) ^ a ≤ Real.Gamma ((m : ℝ) + a) / Real.Gamma m ∧
        Real.Gamma ((m : ℝ) + a) / Real.Gamma m ≤ c₂ * (m : ℝ) ^ a := by
  let f : ℕ → ℝ := fun m ↦ Real.Gamma ((m : ℝ) + a) / Real.Gamma m * (m : ℝ) ^ (-a)
  have hf_pos : ∀ m ≥ m₁, 0 < f m := fun m hm ↦ by
    have hm_le : (m₁ : ℝ) ≤ m := Nat.cast_le.mpr hm
    have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm_le
    exact mul_pos (div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos hm_pos))
      (Real.rpow_pos_of_pos hm_pos (-a))
  have hev : ∀ᶠ m in atTop, (1 / 2 : ℝ) ≤ f m ∧ f m ≤ 3 / 2 := by
    filter_upwards [(tendsto_gamma_add_div_gamma_mul_rpow a)
      (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 3 / 2))] with m hm
      using ⟨hm.1.le, hm.2.le⟩
  obtain ⟨M, hM⟩ := eventually_atTop.mp hev
  obtain ⟨d₁, hd₁, d₂, hd₂, hinit⟩ := exists_pos_bounds_Ico hf_pos (M - m₁)
  refine ⟨min d₁ (1 / 2), lt_min hd₁ (by positivity), max d₂ (3 / 2), lt_max_of_lt_left hd₂, ?_⟩
  intro m hm
  have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) (Nat.cast_le.mpr hm)
  have hpow_pos : 0 < (m : ℝ) ^ a := Real.rpow_pos_of_pos hm_pos a
  have hf_bounds : min d₁ (1 / 2) ≤ f m ∧ f m ≤ max d₂ (3 / 2) := by
    by_cases hlt : m < m₁ + (M - m₁)
    · obtain ⟨h1, h2⟩ := hinit m (Finset.mem_Ico.mpr ⟨hm, hlt⟩)
      exact ⟨le_trans (min_le_left _ _) h1, le_trans h2 (le_max_left _ _)⟩
    · obtain ⟨h1, h2⟩ := hM m (by omega)
      exact ⟨le_trans (min_le_right _ _) h1, le_trans h2 (le_max_right _ _)⟩
  have hcancel : f m * (m : ℝ) ^ a = Real.Gamma ((m : ℝ) + a) / Real.Gamma m := by
    dsimp only [f]; rw [mul_assoc, ← Real.rpow_add hm_pos, neg_add_cancel, Real.rpow_zero, mul_one]
  exact ⟨by simpa [hcancel] using mul_le_mul_of_nonneg_right hf_bounds.1 hpow_pos.le,
    by simpa [hcancel] using mul_le_mul_of_nonneg_right hf_bounds.2 hpow_pos.le⟩

/-! ### Finite power-logarithmic sum estimates -/

/-- For `α < 0`, the finite power sum `∑_{j = 1}^m j^{-1 - α}` is bounded by `C * m^{-α}` for all
`m ≥ 1`. -/
theorem exists_sum_Icc_rpow_le_of_neg {α : ℝ} (hα : α < 0) :
    ∃ C > 0, ∀ m ≥ (1 : ℕ),
      ∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ (-1 - α) ≤ C * (m : ℝ) ^ (-α) := by
  let β : ℝ := -α
  have hβ : 0 < β := neg_pos.mpr hα
  have hexp : -1 - α = β - 1 := by dsimp [β]; ring
  rcases le_or_gt 1 β with hβ1 | hβ1
  · refine ⟨1, zero_lt_one, fun m hm ↦ ?_⟩
    rw [one_mul]
    have hle : ∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ (-1 - α) ≤
        ∑ _j ∈ Finset.Icc 1 m, (m : ℝ) ^ (β - 1) :=
      Finset.sum_le_sum fun j hj ↦ by
        rw [Finset.mem_Icc] at hj; rw [hexp]
        exact Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hj.2) (by linarith)
    have hm_pos : (0 : ℝ) < m := by positivity
    have hcard : ∑ _j ∈ Finset.Icc 1 m, (m : ℝ) ^ (β - 1) = (m : ℝ) ^ β := by
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
        ← Real.rpow_one_add' hm_pos.le (by linarith)]
      congr 1; ring
    exact hle.trans_eq hcard
  · refine ⟨2 / β, by positivity, fun m hm ↦ ?_⟩
    have hstep : ∀ j : ℕ, 1 ≤ j → (j : ℝ) ^ (β - 1) ≤
        2 ^ (1 - β) / β * (((j + 1 : ℕ) : ℝ) ^ β - (j : ℝ) ^ β) := by
      intro j hj
      have hj_pos : (0 : ℝ) < j := by positivity
      have hj1_pos : (0 : ℝ) < (j + 1 : ℕ) := by positivity
      have hw2 : 0 ≤ 1 - β := by linarith
      have hamgm := Real.geom_mean_le_arith_mean2_weighted hβ.le hw2
        (by positivity : 0 ≤ (j : ℝ) / ((j + 1 : ℕ) : ℝ)) zero_le_one (by ring)
      rw [Real.one_rpow, mul_one, mul_one, Real.div_rpow hj_pos.le hj1_pos.le β] at hamgm
      have hmul := mul_le_mul_of_nonneg_right hamgm (Real.rpow_pos_of_pos hj1_pos β).le
      rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hj1_pos β).ne'] at hmul
      have hrhs : (β * ((j : ℝ) / ((j + 1 : ℕ) : ℝ)) + (1 - β)) * ((j + 1 : ℕ) : ℝ) ^ β =
          ((j + 1 : ℕ) : ℝ) ^ β - β * ((j + 1 : ℕ) : ℝ) ^ (β - 1) := by
        have hsub : ((j + 1 : ℕ) : ℝ) ^ (β - 1) =
            ((j + 1 : ℕ) : ℝ) ^ β / ((j + 1 : ℕ) : ℝ) := by
          rw [sub_eq_add_neg, Real.rpow_add hj1_pos, Real.rpow_neg_one, div_eq_mul_inv]
        have h1 : β * ((j : ℝ) / ((j + 1 : ℕ) : ℝ)) + (1 - β) =
            1 - β / ((j + 1 : ℕ) : ℝ) := by
          have hj1_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := hj1_pos.ne'
          field_simp; push_cast; ring
        rw [h1, hsub]; ring
      rw [hrhs] at hmul
      have hj1_bound : ((j + 1 : ℕ) : ℝ) ^ (β - 1) ≤
          (((j + 1 : ℕ) : ℝ) ^ β - (j : ℝ) ^ β) / β := (le_div_iff₀ hβ).mpr (by linarith)
      have h2j : ((j + 1 : ℕ) : ℝ) ≤ 2 * (j : ℝ) := by
        push_cast; linarith [(Nat.one_le_cast.mpr hj : (1 : ℝ) ≤ j)]
      have hrpow_mono : ((j + 1 : ℕ) : ℝ) ^ (1 - β) ≤ 2 ^ (1 - β) * (j : ℝ) ^ (1 - β) := by
        simpa [Real.mul_rpow two_pos.le hj_pos.le] using Real.rpow_le_rpow hj1_pos.le h2j hw2
      have hj_le : (j : ℝ) ^ (β - 1) ≤ 2 ^ (1 - β) * ((j + 1 : ℕ) : ℝ) ^ (β - 1) := by
        have hinv1 : (j : ℝ) ^ (1 - β) * (j : ℝ) ^ (β - 1) = 1 := by
          rw [← Real.rpow_add hj_pos, show 1 - β + (β - 1) = (0 : ℝ) by ring, Real.rpow_zero]
        have hinv2 : ((j + 1 : ℕ) : ℝ) ^ (1 - β) * ((j + 1 : ℕ) : ℝ) ^ (β - 1) = 1 := by
          rw [← Real.rpow_add hj1_pos, show 1 - β + (β - 1) = (0 : ℝ) by ring, Real.rpow_zero]
        have hmul2 := mul_le_mul_of_nonneg_right hrpow_mono
          (mul_pos (Real.rpow_pos_of_pos hj_pos (β - 1))
            (Real.rpow_pos_of_pos hj1_pos (β - 1))).le
        calc
          (j : ℝ) ^ (β - 1)
              = (((j + 1 : ℕ) : ℝ) ^ (1 - β) * ((j + 1 : ℕ) : ℝ) ^ (β - 1)) *
                  (j : ℝ) ^ (β - 1) := by rw [hinv2, one_mul]
          _ = ((j + 1 : ℕ) : ℝ) ^ (1 - β) *
                ((j : ℝ) ^ (β - 1) * ((j + 1 : ℕ) : ℝ) ^ (β - 1)) := by ring
          _ ≤ (2 ^ (1 - β) * (j : ℝ) ^ (1 - β)) *
                ((j : ℝ) ^ (β - 1) * ((j + 1 : ℕ) : ℝ) ^ (β - 1)) := hmul2
          _ = 2 ^ (1 - β) * ((j : ℝ) ^ (1 - β) * (j : ℝ) ^ (β - 1)) *
                ((j + 1 : ℕ) : ℝ) ^ (β - 1) := by ring
          _ = 2 ^ (1 - β) * ((j + 1 : ℕ) : ℝ) ^ (β - 1) := by rw [hinv1, mul_one]
      exact (hj_le.trans (mul_le_mul_of_nonneg_left hj1_bound (by positivity))).trans_eq (by ring)
    have hsum : ∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ (-1 - α) ≤
        2 ^ (1 - β) / β * ∑ j ∈ Finset.Icc 1 m, (((j + 1 : ℕ) : ℝ) ^ β - (j : ℝ) ^ β) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj ↦ hexp ▸ hstep j (Finset.mem_Icc.mp hj).1
    have htel : ∑ j ∈ Finset.Icc 1 m, (((j + 1 : ℕ) : ℝ) ^ β - (j : ℝ) ^ β) =
        ((m + 1 : ℕ) : ℝ) ^ β - 1 := by
      rw [← Finset.Ico_succ_right_eq_Icc]
      simpa using Finset.sum_Ico_sub (fun k : ℕ ↦ (k : ℝ) ^ β) (by omega : 1 ≤ m + 1)
    rw [htel] at hsum
    have hm1_le : ((m + 1 : ℕ) : ℝ) ^ β - 1 ≤ (2 * (m : ℝ)) ^ β := by
      have h2m : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
        push_cast; linarith [(Nat.one_le_cast.mpr hm : (1 : ℝ) ≤ m)]
      linarith [Real.rpow_le_rpow (by positivity) h2m hβ.le]
    have hm_pos : (0 : ℝ) < m := by positivity
    calc
      ∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ (-1 - α)
          ≤ 2 ^ (1 - β) / β * (2 * (m : ℝ)) ^ β :=
            hsum.trans (mul_le_mul_of_nonneg_left hm1_le (by positivity))
      _ = 2 ^ (1 - β) * 2 ^ β / β * (m : ℝ) ^ β := by
            rw [Real.mul_rpow two_pos.le hm_pos.le]; ring
      _ = 2 / β * (m : ℝ) ^ (-α) := by
            rw [← Real.rpow_add two_pos, show 1 - β + β = (1 : ℝ) by ring, Real.rpow_one]

/-- The harmonic sum `∑_{j = 1}^m j⁻¹` is bounded by `C * log m` for all `m ≥ 2`. -/
theorem exists_sum_Icc_inv_le_log :
    ∃ C > 0, ∀ m ≥ (2 : ℕ), ∑ j ∈ Finset.Icc 1 m, (j : ℝ)⁻¹ ≤ C * Real.log m := by
  refine ⟨4, by positivity, fun m hm ↦ ?_⟩
  have hstep : ∀ j : ℕ, 1 ≤ j →
      (j : ℝ)⁻¹ ≤ 2 * (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) := fun j hj ↦ by
    have hj_pos : (0 : ℝ) < j := by positivity
    have hj1_pos : (0 : ℝ) < (j + 1 : ℕ) := by positivity
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hj1_pos hj_pos)
    rw [inv_div, Real.log_div hj1_pos.ne' hj_pos.ne'] at hlog
    have hdiff : 1 - (j : ℝ) / ((j + 1 : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ)⁻¹ := by
      have hj1_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := hj1_pos.ne'
      field_simp; push_cast; ring
    rw [hdiff] at hlog
    have h2 : (j : ℝ)⁻¹ ≤ 2 * ((j + 1 : ℕ) : ℝ)⁻¹ := by
      rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hj_pos hj1_pos]
      push_cast; linarith [(Nat.one_le_cast.mpr hj : (1 : ℝ) ≤ j)]
    linarith
  have hsum : ∑ j ∈ Finset.Icc 1 m, (j : ℝ)⁻¹ ≤
      2 * ∑ j ∈ Finset.Icc 1 m, (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j hj ↦ hstep j (Finset.mem_Icc.mp hj).1
  have htel : ∑ j ∈ Finset.Icc 1 m, (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) =
      Real.log ((m + 1 : ℕ) : ℝ) := by
    rw [← Finset.Ico_succ_right_eq_Icc]
    simpa using Finset.sum_Ico_sub (fun k : ℕ ↦ Real.log (k : ℝ)) (by omega : 1 ≤ m + 1)
  rw [htel] at hsum
  have hm_sq : ((m + 1 : ℕ) : ℝ) ≤ (m : ℝ) ^ 2 := by
    push_cast; nlinarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]
  have hlog_sq : Real.log ((m + 1 : ℕ) : ℝ) ≤ 2 * Real.log (m : ℝ) := by
    calc
      Real.log ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m : ℝ) ^ 2) := Real.log_le_log (by positivity) hm_sq
      _ = 2 * Real.log (m : ℝ) := by rw [Real.log_pow]; ring
  linarith

/-- For `0 < α`, the convergent power sum `∑_{j = 1}^m j^{-1 - α}` is uniformly bounded by a
positive constant for all `m ≥ 1`. -/
theorem exists_sum_Icc_rpow_le_const {α : ℝ} (hα : 0 < α) :
    ∃ C > 0, ∀ m ≥ (1 : ℕ), ∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ (-1 - α) ≤ C := by
  have hsum : Summable fun j : ℕ ↦ (j : ℝ) ^ (-1 - α) := Real.summable_nat_rpow.mpr (by linarith)
  have htsum_nn : 0 ≤ ∑' j : ℕ, (j : ℝ) ^ (-1 - α) :=
    tsum_nonneg fun j ↦ Real.rpow_nonneg j.cast_nonneg (-1 - α)
  refine ⟨(∑' j : ℕ, (j : ℝ) ^ (-1 - α)) + 1, by linarith, fun m _hm ↦ ?_⟩
  linarith [hsum.sum_le_tsum (Finset.Icc 1 m) fun j _ ↦ Real.rpow_nonneg j.cast_nonneg (-1 - α)]

/-- For `τ < 0`, the power-logarithmic sum `∑_{j = 2}^m j^{-1 - τ} log j` is bounded by
`C * m^{-τ} * log m` for all `m ≥ 2`. -/
theorem exists_sum_Icc_rpow_mul_log_le_of_neg {τ : ℝ} (hτ : τ < 0) :
    ∃ C > 0, ∀ m ≥ (2 : ℕ),
      ∑ j ∈ Finset.Icc 2 m, (j : ℝ) ^ (-1 - τ) * Real.log j ≤
        C * (m : ℝ) ^ (-τ) * Real.log m := by
  obtain ⟨C, hC, hbound⟩ := exists_sum_Icc_rpow_le_of_neg hτ
  refine ⟨C, hC, fun m hm ↦ ?_⟩
  have h1 : ∑ j ∈ Finset.Icc 2 m, (j : ℝ) ^ (-1 - τ) * Real.log j ≤
      (∑ j ∈ Finset.Icc 2 m, (j : ℝ) ^ (-1 - τ)) * Real.log m := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hj.2))
      (Real.rpow_nonneg j.cast_nonneg _)
  have h2 : ∑ j ∈ Finset.Icc 2 m, (j : ℝ) ^ (-1 - τ) ≤
      ∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ (-1 - τ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ ↦ Real.rpow_nonneg j.cast_nonneg _
    intro j hj; rw [Finset.mem_Icc] at hj ⊢; exact ⟨by omega, hj.2⟩
  have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
  exact h1.trans ((mul_le_mul_of_nonneg_right h2 hlog_nn).trans
    (mul_le_mul_of_nonneg_right (hbound m (by omega)) hlog_nn))

/-- The logarithmic harmonic sum `∑_{j = 2}^m j⁻¹ * log j` is bounded by `C * (log m)^2` for all
`m ≥ 2`. -/
theorem exists_sum_Icc_inv_mul_log_le_sq :
    ∃ C > 0, ∀ m ≥ (2 : ℕ),
      ∑ j ∈ Finset.Icc 2 m, (j : ℝ)⁻¹ * Real.log j ≤ C * (Real.log m) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_sum_Icc_inv_le_log
  refine ⟨C, hC, fun m hm ↦ ?_⟩
  have h1 : ∑ j ∈ Finset.Icc 2 m, (j : ℝ)⁻¹ * Real.log j ≤
      (∑ j ∈ Finset.Icc 2 m, (j : ℝ)⁻¹) * Real.log m := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hj.2)) (by positivity)
  have h2 : ∑ j ∈ Finset.Icc 2 m, (j : ℝ)⁻¹ ≤ ∑ j ∈ Finset.Icc 1 m, (j : ℝ)⁻¹ := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ ↦ by positivity
    intro j hj; rw [Finset.mem_Icc] at hj ⊢; exact ⟨by omega, hj.2⟩
  have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
  calc
    ∑ j ∈ Finset.Icc 2 m, (j : ℝ)⁻¹ * Real.log j
        ≤ (∑ j ∈ Finset.Icc 1 m, (j : ℝ)⁻¹) * Real.log m :=
          h1.trans (mul_le_mul_of_nonneg_right h2 hlog_nn)
    _ ≤ C * Real.log m * Real.log m := mul_le_mul_of_nonneg_right (hbound m hm) hlog_nn
    _ = C * (Real.log m) ^ 2 := by ring

/-- For `0 < τ`, the convergent power-logarithmic sum `∑_{j = 2}^m j^{-1 - τ} log j` is uniformly
bounded by a positive constant for all `m ≥ 2`. -/
theorem exists_sum_Icc_rpow_mul_log_le_const {τ : ℝ} (hτ : 0 < τ) :
    ∃ C > 0, ∀ m ≥ (2 : ℕ),
      ∑ j ∈ Finset.Icc 2 m, (j : ℝ) ^ (-1 - τ) * Real.log j ≤ C := by
  obtain ⟨C₀, hC₀, hbound⟩ := exists_sum_Icc_rpow_le_const (half_pos hτ)
  refine ⟨2 / τ * C₀, by positivity, fun m hm ↦ ?_⟩
  have hterm : ∑ j ∈ Finset.Icc 2 m, (j : ℝ) ^ (-1 - τ) * Real.log j ≤
      2 / τ * ∑ j ∈ Finset.Icc 2 m, (j : ℝ) ^ (-1 - τ / 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
    have hlog_rp : τ / 2 * Real.log (j : ℝ) ≤ (j : ℝ) ^ (τ / 2) := by
      have hsub := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hj_pos (τ / 2))
      rw [Real.log_rpow hj_pos] at hsub; linarith
    have hlog_le : Real.log (j : ℝ) ≤ 2 / τ * (j : ℝ) ^ (τ / 2) := by
      have hdiv : Real.log (j : ℝ) ≤ (j : ℝ) ^ (τ / 2) / (τ / 2) :=
        (le_div_iff₀ (half_pos hτ)).mpr (by linarith)
      exact hdiv.trans_eq (by ring)
    calc
      (j : ℝ) ^ (-1 - τ) * Real.log j
          ≤ (j : ℝ) ^ (-1 - τ) * (2 / τ * (j : ℝ) ^ (τ / 2)) :=
            mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg hj_pos.le _)
      _ = 2 / τ * ((j : ℝ) ^ (-1 - τ) * (j : ℝ) ^ (τ / 2)) := by ring
      _ = 2 / τ * (j : ℝ) ^ (-1 - τ / 2) := by rw [← Real.rpow_add hj_pos]; congr 2; ring
  have hsub : ∑ j ∈ Finset.Icc 2 m, (j : ℝ) ^ (-1 - τ / 2) ≤
      ∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ (-1 - τ / 2) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ ↦ Real.rpow_nonneg j.cast_nonneg _
    intro j hj; rw [Finset.mem_Icc] at hj ⊢; exact ⟨by omega, hj.2⟩
  exact hterm.trans ((mul_le_mul_of_nonneg_left hsub (by positivity)).trans
    (mul_le_mul_of_nonneg_left (hbound m (by omega)) (by positivity)))

/-- Combined bound on `∑_{j = 2}^m j^{-1 - τ} log j` across all three regimes `τ < 0`, `τ = 0`,
and `0 < τ`. -/
theorem exists_sum_Icc_rpow_mul_log_le (τ : ℝ) :
    ∃ C > 0, ∀ m ≥ (2 : ℕ),
      ∑ j ∈ Finset.Icc 2 m, (j : ℝ) ^ (-1 - τ) * Real.log j ≤
        C * (if τ < 0 then (m : ℝ) ^ (-τ) * Real.log m
          else if τ = 0 then (Real.log m) ^ 2 else 1) := by
  rcases lt_trichotomy τ 0 with hlt | rfl | hgt
  · obtain ⟨C, hC, hb⟩ := exists_sum_Icc_rpow_mul_log_le_of_neg hlt
    exact ⟨C, hC, fun m hm ↦ by simp only [hlt, ↓reduceIte, ← mul_assoc]; exact hb m hm⟩
  · obtain ⟨C, hC, hb⟩ := exists_sum_Icc_inv_mul_log_le_sq
    refine ⟨C, hC, fun m hm ↦ ?_⟩
    simp only [lt_self_iff_false, ↓reduceIte, sub_zero, Real.rpow_neg_one]
    exact hb m hm
  · obtain ⟨C, hC, hb⟩ := exists_sum_Icc_rpow_mul_log_le_const hgt
    refine ⟨C, hC, fun m hm ↦ ?_⟩
    simp only [not_lt.mpr hgt.le, ↓reduceIte, hgt.ne', mul_one]
    exact hb m hm

/-- Uniform bound `(∑_{i = m₁ + 1}^m i^{1 - δ}) / m^{2 - 2 α_δ} ≤ C * β_{m, δ}` across all regimes
of `δ` for `m ≥ 2`. -/
theorem exists_sum_Icc_rpow_one_sub_div_le_weakBMBeta (δ : ℝ) (m₁ : ℕ) :
    ∃ C > 0, ∀ m ≥ (2 : ℕ),
      (∑ i ∈ Finset.Icc (m₁ + 1) m, (i : ℝ) ^ (1 - δ)) /
        (m : ℝ) ^ (2 - 2 * weakBMAlpha δ) ≤ C * weakBMBeta m δ := by
  have hsub : ∀ m : ℕ, ∑ i ∈ Finset.Icc (m₁ + 1) m, (i : ℝ) ^ (1 - δ) ≤
      ∑ i ∈ Finset.Icc 1 m, (i : ℝ) ^ (1 - δ) := fun m ↦ by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ ↦ Real.rpow_nonneg i.cast_nonneg _
    intro i hi; rw [Finset.mem_Icc] at hi ⊢; exact ⟨by omega, hi.2⟩
  have hexp : 1 - δ = -1 - (δ - 2) := by ring
  rcases lt_trichotomy δ 2 with hlt | rfl | hgt
  · obtain ⟨C, hC, hb⟩ := exists_sum_Icc_rpow_le_of_neg (sub_neg.mpr hlt)
    refine ⟨C, hC, fun m hm ↦ ?_⟩
    have hm_pos : (0 : ℝ) < m := by positivity
    rw [weakBMAlpha_of_lt_two hlt, weakBMBeta_of_lt_two m hlt]
    have hsum_le : ∑ i ∈ Finset.Icc (m₁ + 1) m, (i : ℝ) ^ (1 - δ) ≤ C * (m : ℝ) ^ (2 - δ) := by
      have hb' := hb m (by omega)
      rw [← hexp, show -(δ - 2) = 2 - δ by ring] at hb'
      exact (hsub m).trans hb'
    calc
      (∑ i ∈ Finset.Icc (m₁ + 1) m, (i : ℝ) ^ (1 - δ)) / (m : ℝ) ^ (2 - 2 * (δ / 4))
          ≤ C * (m : ℝ) ^ (2 - δ) / (m : ℝ) ^ (2 - 2 * (δ / 4)) :=
            div_le_div_of_nonneg_right hsum_le (Real.rpow_nonneg hm_pos.le _)
      _ = C * ((m : ℝ) ^ (2 - δ) / (m : ℝ) ^ (2 - 2 * (δ / 4))) := by ring
      _ = C * (m : ℝ) ^ (-δ / 2) := by rw [← Real.rpow_sub hm_pos]; congr 2; ring
  · obtain ⟨C, hC, hb⟩ := exists_sum_Icc_inv_le_log
    refine ⟨C, hC, fun m hm ↦ ?_⟩
    have hm_pos : (0 : ℝ) < m := by positivity
    rw [weakBMAlpha_of_two_le le_rfl, weakBMBeta_two,
      show (2 : ℝ) - 2 * (1 / 2) = 1 by ring, Real.rpow_one]
    have hsum_le : ∑ i ∈ Finset.Icc (m₁ + 1) m, (i : ℝ) ^ ((1 : ℝ) - 2) ≤ C * Real.log m := by
      have hconv : ∑ i ∈ Finset.Icc 1 m, (i : ℝ) ^ ((1 : ℝ) - 2) =
          ∑ i ∈ Finset.Icc 1 m, (i : ℝ)⁻¹ :=
        Finset.sum_congr rfl fun i _ ↦ by rw [show (1 : ℝ) - 2 = -1 by ring, Real.rpow_neg_one]
      exact ((hsub m).trans_eq hconv).trans (hb m hm)
    calc
      (∑ i ∈ Finset.Icc (m₁ + 1) m, (i : ℝ) ^ ((1 : ℝ) - 2)) / (m : ℝ)
          ≤ C * Real.log m / (m : ℝ) := div_le_div_of_nonneg_right hsum_le hm_pos.le
      _ = C * ((m : ℝ)⁻¹ * Real.log m) := by ring
  · obtain ⟨C, hC, hb⟩ := exists_sum_Icc_rpow_le_const (sub_pos.mpr hgt)
    refine ⟨C, hC, fun m hm ↦ ?_⟩
    have hm_pos : (0 : ℝ) < m := by positivity
    rw [weakBMAlpha_of_two_le hgt.le, weakBMBeta_of_two_lt m hgt,
      show (2 : ℝ) - 2 * (1 / 2) = 1 by ring, Real.rpow_one]
    have hsum_le : ∑ i ∈ Finset.Icc (m₁ + 1) m, (i : ℝ) ^ (1 - δ) ≤ C := by
      have hb' := hb m (by omega); rw [← hexp] at hb'; exact (hsub m).trans hb'
    calc
      (∑ i ∈ Finset.Icc (m₁ + 1) m, (i : ℝ) ^ (1 - δ)) / (m : ℝ)
          ≤ C / (m : ℝ) := div_le_div_of_nonneg_right hsum_le hm_pos.le
      _ = C * (m : ℝ)⁻¹ := div_eq_mul_inv C (m : ℝ)

/-! ### Deterministic Kronecker, Stolz–Cesàro, and distribution-limit lemmas -/

private lemma sum_Icc_eq_mul_sub_sum_Ico {b x : ℕ → ℝ} {n₀ N : ℕ}
    (hb_pos : ∀ n ≥ n₀, 0 < b n) (hN : n₀ ≤ N) :
    ∑ i ∈ Finset.Icc n₀ N, x i =
      b N * (∑ i ∈ Finset.Icc n₀ N, x i / b i) -
        ∑ k ∈ Finset.Ico n₀ N, (b (k + 1) - b k) * (∑ i ∈ Finset.Icc n₀ k, x i / b i) := by
  let s : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.Icc n₀ k, x i / b i
  change ∑ i ∈ Finset.Icc n₀ N, x i = b N * s N - ∑ k ∈ Finset.Ico n₀ N, (b (k + 1) - b k) * s k
  induction N, hN using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty,
      sub_zero, s]
    rw [mul_div_cancel₀ _ (hb_pos n₀ le_rfl).ne']
  | succ n hn ih =>
    have hIcc : Finset.Icc n₀ (n + 1) = insert (n + 1) (Finset.Icc n₀ n) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n + 1 ∉ Finset.Icc n₀ n := by simp only [Finset.mem_Icc]; omega
    have hs_succ : s (n + 1) = s n + x (n + 1) / b (n + 1) := by
      dsimp only [s]; rw [hIcc, Finset.sum_insert hnot, add_comm]
    have hx_succ : x (n + 1) = b (n + 1) * (s (n + 1) - s n) := by
      rw [hs_succ, add_sub_cancel_left, mul_div_cancel₀ _ (hb_pos (n + 1) (by omega)).ne']
    rw [hIcc, Finset.sum_insert hnot, ih, Finset.sum_Ico_succ_top hn, hx_succ]; ring

/-- Kronecker's lemma: if `b` is eventually positive, monotone on `[n₀, ∞)`, and diverges to
`+∞`, and if `∑_{i = n₀}^N x_i / b_i` converges to a finite limit, then
`(∑_{i = n₀}^N x_i) / b_N → 0`. -/
theorem tendsto_sum_div_of_tendsto_sum_div {b x : ℕ → ℝ} {n₀ : ℕ}
    (hb_pos : ∀ n ≥ n₀, 0 < b n) (hb_mono : MonotoneOn b (Set.Ici n₀))
    (hb_top : Tendsto b atTop atTop)
    (hx : ∃ L : ℝ, Tendsto (fun N ↦ ∑ i ∈ Finset.Icc n₀ N, x i / b i) atTop (nhds L)) :
    Tendsto (fun N ↦ (∑ i ∈ Finset.Icc n₀ N, x i) / b N) atTop (nhds 0) := by
  obtain ⟨L, hs⟩ := hx
  let s : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.Icc n₀ k, x i / b i
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε4 : 0 < ε / 4 := by positivity
  have hs_close : ∀ᶠ k in atTop, |s k - L| < ε / 4 := by
    filter_upwards [Metric.tendsto_nhds.mp hs (ε / 4) hε4] with k hk
    simpa only [Real.dist_eq] using hk
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hs_close
  let M : ℕ := max n₀ M₀
  let A : ℝ := ∑ k ∈ Finset.Ico n₀ M, (b (k + 1) - b k) * (s k - L)
  have hLb : Tendsto (fun N ↦ L * b n₀ / b N) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hb_top
  have hAb : Tendsto (fun N ↦ A / b N) atTop (nhds 0) := tendsto_const_nhds.div_atTop hb_top
  have hLb_ev : ∀ᶠ N in atTop, |L * b n₀ / b N| < ε / 4 := by
    filter_upwards [Metric.tendsto_nhds.mp hLb (ε / 4) hε4] with N hN
    simpa only [Real.dist_eq, sub_zero] using hN
  have hAb_ev : ∀ᶠ N in atTop, |A / b N| < ε / 4 := by
    filter_upwards [Metric.tendsto_nhds.mp hAb (ε / 4) hε4] with N hN
    simpa only [Real.dist_eq, sub_zero] using hN
  filter_upwards [eventually_ge_atTop M, hLb_ev, hAb_ev] with N hNM hLbN hAbN
  have hn₀M : n₀ ≤ M := le_max_left n₀ M₀
  have hM₀M : M₀ ≤ M := le_max_right n₀ M₀
  have hn₀N : n₀ ≤ N := hn₀M.trans hNM
  have hbN_pos : 0 < b N := hb_pos N hn₀N
  have hbM_pos : 0 < b M := hb_pos M hn₀M
  have hid : (∑ i ∈ Finset.Icc n₀ N, x i) / b N =
      (s N - L) + L * b n₀ / b N - A / b N -
        (∑ k ∈ Finset.Ico M N, (b (k + 1) - b k) * (s k - L)) / b N := by
    rw [sum_Icc_eq_mul_sub_sum_Ico hb_pos hn₀N]
    have hsplit : ∑ k ∈ Finset.Ico n₀ N, (b (k + 1) - b k) * s k =
        (∑ k ∈ Finset.Ico n₀ N, (b (k + 1) - b k) * (s k - L)) +
          L * ∑ k ∈ Finset.Ico n₀ N, (b (k + 1) - b k) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have htel : ∑ k ∈ Finset.Ico n₀ N, (b (k + 1) - b k) = b N - b n₀ :=
      Finset.sum_Ico_sub b hn₀N
    have hIco_split : ∑ k ∈ Finset.Ico n₀ N, (b (k + 1) - b k) * (s k - L) =
        A + ∑ k ∈ Finset.Ico M N, (b (k + 1) - b k) * (s k - L) :=
      (Finset.sum_Ico_consecutive _ hn₀M hNM).symm
    change (b N * s N - ∑ k ∈ Finset.Ico n₀ N, (b (k + 1) - b k) * s k) / b N = _
    rw [hsplit, htel, hIco_split]
    have hbN_ne : b N ≠ 0 := hbN_pos.ne'
    field_simp; ring
  have htail : |(∑ k ∈ Finset.Ico M N, (b (k + 1) - b k) * (s k - L)) / b N| ≤ ε / 4 := by
    rw [abs_div, abs_of_pos hbN_pos, div_le_iff₀ hbN_pos]
    have hsum_abs : |∑ k ∈ Finset.Ico M N, (b (k + 1) - b k) * (s k - L)| ≤
        ∑ k ∈ Finset.Ico M N, (b (k + 1) - b k) * (ε / 4) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
      rw [Finset.mem_Ico] at hk
      have hbk_nn : 0 ≤ b (k + 1) - b k :=
        sub_nonneg.mpr (hb_mono (Set.mem_Ici.mpr (hn₀M.trans hk.1))
          (Set.mem_Ici.mpr (by omega)) (by omega))
      rw [abs_mul, abs_of_nonneg hbk_nn]
      exact mul_le_mul_of_nonneg_left (hM₀ k (hM₀M.trans hk.1)).le hbk_nn
    rw [← Finset.sum_mul, Finset.sum_Ico_sub b hNM] at hsum_abs
    nlinarith
  have hsN : |s N - L| < ε / 4 := hM₀ N (hM₀M.trans hNM)
  rw [Real.dist_eq, sub_zero, hid]
  have htri1 := abs_sub ((s N - L) + L * b n₀ / b N - A / b N)
    ((∑ k ∈ Finset.Ico M N, (b (k + 1) - b k) * (s k - L)) / b N)
  have htri2 := abs_sub ((s N - L) + L * b n₀ / b N) (A / b N)
  have htri3 := abs_add_le (s N - L) (L * b n₀ / b N)
  linarith

/-- Weighted Stolz–Cesàro lower bound: if `c_i ≥ 0`, `v_i ≥ 0`, `d_m > 0`, `d_m → +∞`,
`(∑_{i = n₀}^m c_i) / d_m → α ≥ 0`, and `v_i` is eventually bounded below by `v₀ - ε` for every
`ε > 0`, then `(∑_{i = n₀}^m c_i v_i) / d_m` is eventually bounded below by `α v₀ - ε` for every
`ε > 0`. -/
theorem eventually_gt_sum_mul_div_of_eventually_gt {c d v : ℕ → ℝ} {n₀ : ℕ} {α v₀ : ℝ}
    (hc : ∀ i ≥ n₀, 0 ≤ c i) (hv_nonneg : ∀ i ≥ n₀, 0 ≤ v i)
    (hd_pos : ∀ m ≥ n₀, 0 < d m) (hd_top : Tendsto d atTop atTop)
    (hcd : Tendsto (fun m ↦ (∑ i ∈ Finset.Icc n₀ m, c i) / d m) atTop (nhds α))
    (hα : 0 ≤ α) (hv : ∀ ε > 0, ∀ᶠ i in atTop, v₀ - ε < v i) :
    ∀ ε > 0, ∀ᶠ m in atTop, α * v₀ - ε < (∑ i ∈ Finset.Icc n₀ m, c i * v i) / d m := by
  intro ε hε
  let δ : ℝ := ε / (2 * (α + 1))
  have hα1 : 0 < α + 1 := by linarith
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hv δ (by positivity))
  let M : ℕ := max n₀ M₀
  have hn₀M : n₀ ≤ M := le_max_left n₀ M₀
  have hM₀M : M₀ ≤ M := le_max_right n₀ M₀
  let C_init : ℝ := (v₀ - δ) * ∑ i ∈ Finset.Ico n₀ M, c i
  have hrhs_tendsto : Tendsto
      (fun m ↦ (v₀ - δ) * ((∑ i ∈ Finset.Icc n₀ m, c i) / d m) - C_init / d m)
      atTop (nhds ((v₀ - δ) * α - 0)) :=
    (hcd.const_mul (v₀ - δ)).sub (tendsto_const_nhds.div_atTop hd_top)
  rw [sub_zero] at hrhs_tendsto
  have hlim_gt : α * v₀ - ε < (v₀ - δ) * α := by
    have hαδ : α * δ ≤ ε / 2 := by
      dsimp only [δ]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; nlinarith
    linarith
  filter_upwards [eventually_ge_atTop M, hrhs_tendsto (Ioi_mem_nhds hlim_gt)] with m hmM hlim_m
  have hdm_pos : 0 < d m := hd_pos m (hn₀M.trans hmM)
  have hpart : Finset.Icc n₀ m = Finset.Ico n₀ M ∪ Finset.Icc M m := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.Ico n₀ M) (Finset.Icc M m) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [Finset.mem_Ico, Finset.mem_Icc] at hi1 hi2; omega
  have hsum_ge : (v₀ - δ) * (∑ i ∈ Finset.Icc n₀ m, c i) - C_init ≤
      ∑ i ∈ Finset.Icc n₀ m, c i * v i := by
    have hhead : 0 ≤ ∑ i ∈ Finset.Ico n₀ M, c i * v i :=
      Finset.sum_nonneg fun i hi ↦
        mul_nonneg (hc i (Finset.mem_Ico.mp hi).1) (hv_nonneg i (Finset.mem_Ico.mp hi).1)
    have htail : (v₀ - δ) * ∑ i ∈ Finset.Icc M m, c i ≤ ∑ i ∈ Finset.Icc M m, c i * v i := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi; nlinarith [hc i (hn₀M.trans hi.1), (hM₀ i (hM₀M.trans hi.1)).le]
    rw [hpart, Finset.sum_union hdisj, Finset.sum_union hdisj]; dsimp only [C_init]; linarith
  exact hlim_m.trans_le (by
    simpa [sub_div, mul_div_assoc] using div_le_div_of_nonneg_right hsum_ge hdm_pos.le)

/-- Pointwise convergence of probability mass sequences from eventual lower bounds: if `X m` is
eventually a nonnegative summable sequence of total mass `1`, `a` is summable with total mass `1`,
and for every `k` and `ε > 0` we eventually have `a k - ε < X m k`, then `X m k → a k` for all
`k`. -/
theorem tendsto_of_forall_eventually_gt_of_tsum_eq_one {X : ℕ → ℕ → ℝ} {a : ℕ → ℝ}
    (hX : ∀ᶠ m in atTop, (∀ k, 0 ≤ X m k) ∧ Summable (X m) ∧ ∑' k, X m k = 1)
    (ha_sum : Summable a) (ha_one : ∑' k, a k = 1)
    (hlb : ∀ k, ∀ ε > 0, ∀ᶠ m in atTop, a k - ε < X m k) :
    ∀ k, Tendsto (fun m ↦ X m k) atTop (nhds (a k)) := by
  intro k₀; rw [Metric.tendsto_nhds]; intro ε hε
  have hpart : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, a k) atTop (nhds 1) :=
    ha_one ▸ ha_sum.hasSum.tendsto_sum_nat
  have hK_ev : ∀ᶠ K : ℕ in atTop, k₀ < K ∧ 1 - ε / 2 < ∑ k ∈ Finset.range K, a k :=
    (eventually_gt_atTop k₀).and (hpart (Ioi_mem_nhds (by linarith)))
  obtain ⟨K, hk₀K, hK_sum⟩ := hK_ev.exists
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  let S : Finset ℕ := (Finset.range K).erase k₀
  have hk₀_mem : k₀ ∈ Finset.range K := Finset.mem_range.mpr hk₀K
  have hS_all : ∀ᶠ m in atTop, ∀ j ∈ S, a j - ε / (2 * K) < X m j :=
    (eventually_all_finset S).mpr fun j _ ↦ hlb j (ε / (2 * K)) (by positivity)
  filter_upwards [hX, hlb k₀ ε hε, hS_all] with m ⟨hX_nn, hX_sum, hX_one⟩ hlb_k₀ hS_m
  have hS_sum : (∑ j ∈ S, a j) - S.card * (ε / (2 * K)) ≤ ∑ j ∈ S, X m j := by
    simpa [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum fun j hj ↦ (hS_m j hj).le)
  have hcard : (S.card : ℝ) ≤ K := by
    exact_mod_cast (Finset.card_erase_le.trans_eq (Finset.card_range K))
  have herr : (S.card : ℝ) * (ε / (2 * K)) ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq
      (by have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'; field_simp)
  have ha_erase := Finset.sum_erase_add (Finset.range K) a hk₀_mem
  have hX_erase := Finset.sum_erase_add (Finset.range K) (X m) hk₀_mem
  have hX_le_one : ∑ k ∈ Finset.range K, X m k ≤ 1 :=
    hX_one ▸ hX_sum.sum_le_tsum (Finset.range K) fun k _ ↦ hX_nn k
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2501_11077

end
