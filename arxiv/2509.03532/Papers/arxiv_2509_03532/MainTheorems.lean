/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabir Ahammed, Molla Basir Ahamed, Rajesh
   Hossain, "The Bohr inequality for vector-valued holomorphic functions with lacunary series in
   complex Banach spaces", arXiv:2509.03532, https://arxiv.org/abs/2509.03532. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_03532.Defs
public import Papers.arxiv_2509_03532.Lemmas

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Main Theorems for `arxiv-2509.03532`

Formalizes the sound main results of Sabir Ahammed, Molla Basir Ahamed, and Rajesh Hossain,
*The Bohr inequality for vector-valued holomorphic functions with lacunary series in complex Banach
spaces* (`arXiv:2509.03532`), proved under standard Lean axioms:

* Monotonicity, existence, uniqueness, and sign of the characteristic root `R₁ ∈ (0, 1)` of
  `xiEq`: `xiEq_strictMonoOn`, `existsUnique_root_xiEq`, `xiEq_nonpos_of_le_root`,
  `xiEq_pos_of_root_lt`.
* Theorem 2.1 (lacunary Bohr-type inequality with Schwarz mappings and sharpness): `theorem_2_1`,
  `theorem_2_1_sharp`.
* Corollary 2.1 (improved Bohr inequality with sharp radius `1 / 5`): `corollary_2_1`,
  `corollary_2_1_sharp`.
* Repaired one-dimensional (`n = 1`) case of Lemma 3.1: `lemma_3_1_dim_one_repaired`.
-/

public section

open Filter Metric Set Topology
open scoped ENNReal

namespace Papers.arxiv_2509_03532

section CharacteristicEquation

private theorem strictMonoOn_pow_div_one_sub_pow {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    StrictMonoOn (fun r : ℝ ↦ r ^ a / (1 - r ^ b)) (Ico 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have ha0 : a ≠ 0 := Nat.one_le_iff_ne_zero.mp ha
  have hb0 : b ≠ 0 := Nat.one_le_iff_ne_zero.mp hb
  have hden₁ : 0 < 1 - r₁ ^ b := sub_pos.mpr (pow_lt_one₀ hr₁.1 hr₁.2 hb0)
  have hden₂ : 0 < 1 - r₂ ^ b := sub_pos.mpr (pow_lt_one₀ hr₂.1 hr₂.2 hb0)
  have hpow_a : r₁ ^ a < r₂ ^ a := pow_lt_pow_left₀ hlt hr₁.1 ha0
  have hpow_b : r₁ ^ b < r₂ ^ b := pow_lt_pow_left₀ hlt hr₁.1 hb0
  rw [div_lt_div_iff₀ hden₁ hden₂]
  have h1 : r₁ ^ a * (1 - r₂ ^ b) < r₂ ^ a * (1 - r₂ ^ b) :=
    mul_lt_mul_of_pos_right hpow_a hden₂
  have h2 : r₂ ^ a * (1 - r₂ ^ b) ≤ r₂ ^ a * (1 - r₁ ^ b) :=
    mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hr₂.1 a)
  exact h1.trans_le h2

private theorem strictAntiOn_one_sub_pow_div_one_add_pow {k : ℕ} (hk : 1 ≤ k) :
    StrictAntiOn (fun r : ℝ ↦ (1 - r ^ k) / (1 + r ^ k)) (Ico 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hk0 : k ≠ 0 := Nat.one_le_iff_ne_zero.mp hk
  have hpow : r₁ ^ k < r₂ ^ k := pow_lt_pow_left₀ hlt hr₁.1 hk0
  have hd₁ : 0 < 1 + r₁ ^ k := by linarith [pow_nonneg hr₁.1 k]
  have hd₂ : 0 < 1 + r₂ ^ k := by linarith [pow_nonneg hr₂.1 k]
  rw [div_lt_div_iff₀ hd₂ hd₁]
  nlinarith

/-- The characteristic function `xiEq` of Theorem 2.1 is strictly increasing on `[0, 1)`. -/
theorem xiEq_strictMonoOn {p : ℝ} (hp0 : 0 < p) (m : ℕ) {q m₁ m₂ : ℕ}
    (hq : 1 ≤ q) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {μ ν : ℝ} (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hμν : 0 < μ + ν) :
    StrictMonoOn (xiEq p m q m₁ m₂ μ ν) (Ico 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  rw [xiEq_def, xiEq_def]
  have h1 : r₁ ^ (q + m) / (1 - r₁ ^ q) < r₂ ^ (q + m) / (1 - r₂ ^ q) :=
    strictMonoOn_pow_div_one_sub_pow (by omega) hq hr₁ hr₂ hlt
  have h2 : r₁ ^ m₂ / (1 - r₁ ^ m₂) < r₂ ^ m₂ / (1 - r₂ ^ m₂) :=
    strictMonoOn_pow_div_one_sub_pow hm₂ hm₂ hr₁ hr₂ hlt
  have h3 : (1 - r₂ ^ m₁) / (1 + r₂ ^ m₁) < (1 - r₁ ^ m₁) / (1 + r₁ ^ m₁) :=
    strictAntiOn_one_sub_pow_div_one_add_pow hm₁ hr₁ hr₂ hlt
  have h12 : 2 * μ * (r₁ ^ (q + m) / (1 - r₁ ^ q)) + 2 * ν * (r₁ ^ m₂ / (1 - r₁ ^ m₂)) <
      2 * μ * (r₂ ^ (q + m) / (1 - r₂ ^ q)) + 2 * ν * (r₂ ^ m₂ / (1 - r₂ ^ m₂)) := by
    rcases lt_or_eq_of_le hμ with hμ_pos | rfl
    · have hA : 2 * μ * (r₁ ^ (q + m) / (1 - r₁ ^ q)) <
          2 * μ * (r₂ ^ (q + m) / (1 - r₂ ^ q)) :=
        mul_lt_mul_of_pos_left h1 (by linarith)
      have hB : 2 * ν * (r₁ ^ m₂ / (1 - r₁ ^ m₂)) ≤ 2 * ν * (r₂ ^ m₂ / (1 - r₂ ^ m₂)) :=
        mul_le_mul_of_nonneg_left h2.le (by linarith)
      linarith
    · have hν_pos : 0 < ν := by linarith
      have hB : 2 * ν * (r₁ ^ m₂ / (1 - r₁ ^ m₂)) < 2 * ν * (r₂ ^ m₂ / (1 - r₂ ^ m₂)) :=
        mul_lt_mul_of_pos_left h2 (by linarith)
      linarith
  have h3' : p * ((1 - r₂ ^ m₁) / (1 + r₂ ^ m₁)) < p * ((1 - r₁ ^ m₁) / (1 + r₁ ^ m₁)) :=
    mul_lt_mul_of_pos_left h3 hp0
  linarith

private theorem tendsto_pow_div_one_sub_pow_seq {a b : ℕ} (hb : 1 ≤ b) :
    Tendsto (fun k : ℕ ↦
      (1 - 1 / ((k : ℝ) + 2)) ^ a / (1 - (1 - 1 / ((k : ℝ) + 2)) ^ b)) atTop atTop := by
  let u : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hu_mem : ∀ k : ℕ, u k ∈ Ioo (0 : ℝ) 1 := fun k ↦ by
    have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    constructor <;> dsimp only [u]
    · have : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) hk
      linarith
    · have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      linarith
  have hinv0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (nhds 0) := by
    have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hshift : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) + 1)) atTop (nhds 0) :=
      h1.comp (tendsto_add_atTop_nat 1)
    exact hshift.congr fun k ↦ by push_cast; ring_nf
  have hu1 : Tendsto u atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hinv0
    simpa [u] using h
  have hnum : Tendsto (fun k : ℕ ↦ (u k) ^ a) atTop (nhds 1) := by
    simpa using hu1.pow a
  have hden0 : Tendsto (fun k : ℕ ↦ 1 - (u k) ^ b) atTop (nhds 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hu1.pow b)
    simpa using h
  have hden_pos : ∀ k : ℕ, 1 - (u k) ^ b ∈ Ioi (0 : ℝ) := fun k ↦
    sub_pos.mpr (pow_lt_one₀ (hu_mem k).1.le (hu_mem k).2 (Nat.one_le_iff_ne_zero.mp hb))
  have hden_gt : Tendsto (fun k : ℕ ↦ 1 - (u k) ^ b) atTop (nhdsWithin 0 (Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hden0
      (Eventually.of_forall hden_pos)
  have hinv_top : Tendsto (fun k : ℕ ↦ (1 - (u k) ^ b)⁻¹) atTop atTop :=
    hden_gt.inv_tendsto_nhdsGT_zero
  exact (hnum.pos_mul_atTop zero_lt_one hinv_top).congr fun k ↦ (div_eq_mul_inv _ _).symm

/-- Existence and uniqueness of the root `R₁ ∈ (0, 1)` of `xiEq` in Theorem 2.1. -/
theorem existsUnique_root_xiEq {p : ℝ} (hp0 : 0 < p) (m : ℕ) {q m₁ m₂ : ℕ}
    (hq : 1 ≤ q) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {μ ν : ℝ} (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hμν : 0 < μ + ν) :
    ∃! r ∈ Ioo (0 : ℝ) 1, xiEq p m q m₁ m₂ μ ν r = 0 := by
  have hzero : xiEq p m q m₁ m₂ μ ν 0 = -p := by
    rw [xiEq_def, zero_pow (by omega : q + m ≠ 0), zero_pow (Nat.one_le_iff_ne_zero.mp hm₂),
      zero_pow (Nat.one_le_iff_ne_zero.mp hm₁)]
    ring
  let u : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hu_mem : ∀ k : ℕ, u k ∈ Ioo (0 : ℝ) 1 := fun k ↦ by
    have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    constructor <;> dsimp only [u]
    · have : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk
      linarith
    · have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      linarith
  have h_exists_pos : ∃ r₀ ∈ Ioo (0 : ℝ) 1, 0 ≤ xiEq p m q m₁ m₂ μ ν r₀ := by
    have hthird : ∀ k : ℕ, p * ((1 - (u k) ^ m₁) / (1 + (u k) ^ m₁)) ≤ p := fun k ↦ by
      have hu0 : 0 ≤ (u k) ^ m₁ := pow_nonneg (hu_mem k).1.le m₁
      have hfrac : (1 - (u k) ^ m₁) / (1 + (u k) ^ m₁) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      nlinarith
    rcases lt_or_eq_of_le hμ with hμ_pos | rfl
    · have htop : Tendsto (fun k : ℕ ↦
          2 * μ * ((u k) ^ (q + m) / (1 - (u k) ^ q))) atTop atTop :=
        Tendsto.const_mul_atTop (by linarith) (tendsto_pow_div_one_sub_pow_seq (a := q + m) hq)
      obtain ⟨k, hk⟩ := (tendsto_atTop.mp htop p).exists
      refine ⟨u k, hu_mem k, ?_⟩
      rw [xiEq_def]
      have hterm2 : 0 ≤ 2 * ν * ((u k) ^ m₂ / (1 - (u k) ^ m₂)) := by
        have hden : 0 < 1 - (u k) ^ m₂ :=
          sub_pos.mpr (pow_lt_one₀ (hu_mem k).1.le (hu_mem k).2 (Nat.one_le_iff_ne_zero.mp hm₂))
        have hnum : 0 ≤ (u k) ^ m₂ := pow_nonneg (hu_mem k).1.le m₂
        positivity
      linarith [hthird k]
    · have hν_pos : 0 < ν := by linarith
      have htop : Tendsto (fun k : ℕ ↦
          2 * ν * ((u k) ^ m₂ / (1 - (u k) ^ m₂))) atTop atTop :=
        Tendsto.const_mul_atTop (by linarith) (tendsto_pow_div_one_sub_pow_seq (a := m₂) hm₂)
      obtain ⟨k, hk⟩ := (tendsto_atTop.mp htop p).exists
      refine ⟨u k, hu_mem k, ?_⟩
      rw [xiEq_def]
      linarith [hthird k]
  obtain ⟨r₀, hr₀, hxi_r₀⟩ := h_exists_pos
  have hcont : ContinuousOn (xiEq p m q m₁ m₂ μ ν) (Icc 0 r₀) := by
    have heq : EqOn (xiEq p m q m₁ m₂ μ ν)
        (fun r ↦ 2 * μ * (r ^ (q + m) / (1 - r ^ q)) + 2 * ν * (r ^ m₂ / (1 - r ^ m₂)) -
          p * ((1 - r ^ m₁) / (1 + r ^ m₁))) (Icc 0 r₀) := fun r _ ↦ xiEq_def ..
    refine ContinuousOn.congr ?_ heq
    have hq_ne : ∀ r ∈ Icc 0 r₀, 1 - r ^ q ≠ 0 := fun r hr ↦
      (sub_pos.mpr (pow_lt_one₀ hr.1 (hr.2.trans_lt hr₀.2)
        (Nat.one_le_iff_ne_zero.mp hq))).ne'
    have hm₂_ne : ∀ r ∈ Icc 0 r₀, 1 - r ^ m₂ ≠ 0 := fun r hr ↦
      (sub_pos.mpr (pow_lt_one₀ hr.1 (hr.2.trans_lt hr₀.2)
        (Nat.one_le_iff_ne_zero.mp hm₂))).ne'
    have hm₁_ne : ∀ r ∈ Icc 0 r₀, 1 + r ^ m₁ ≠ 0 := fun r hr ↦ by
      have : 0 ≤ r ^ m₁ := pow_nonneg hr.1 m₁
      linarith
    have hc1 : ContinuousOn (fun r : ℝ ↦ 2 * μ * (r ^ (q + m) / (1 - r ^ q))) (Icc 0 r₀) :=
      continuousOn_const.mul ((continuousOn_pow (q + m)).div
        (continuousOn_const.sub (continuousOn_pow q)) hq_ne)
    have hc2 : ContinuousOn (fun r : ℝ ↦ 2 * ν * (r ^ m₂ / (1 - r ^ m₂))) (Icc 0 r₀) :=
      continuousOn_const.mul ((continuousOn_pow m₂).div
        (continuousOn_const.sub (continuousOn_pow m₂)) hm₂_ne)
    have hc3 : ContinuousOn (fun r : ℝ ↦ p * ((1 - r ^ m₁) / (1 + r ^ m₁))) (Icc 0 r₀) :=
      continuousOn_const.mul ((continuousOn_const.sub (continuousOn_pow m₁)).div
        (continuousOn_const.add (continuousOn_pow m₁)) hm₁_ne)
    exact (hc1.add hc2).sub hc3
  have h0_mem : (0 : ℝ) ∈ Icc (xiEq p m q m₁ m₂ μ ν 0) (xiEq p m q m₁ m₂ μ ν r₀) :=
    ⟨by linarith, hxi_r₀⟩
  obtain ⟨R₁, hR₁_icc, hR₁_eq⟩ := intermediate_value_Icc hr₀.1.le hcont h0_mem
  have hR₁_pos : 0 < R₁ :=
    lt_of_le_of_ne hR₁_icc.1 (fun h0 ↦ by rw [← h0, hzero] at hR₁_eq; linarith)
  have hR₁_mem : R₁ ∈ Ioo (0 : ℝ) 1 := ⟨hR₁_pos, hR₁_icc.2.trans_lt hr₀.2⟩
  refine ⟨R₁, ⟨hR₁_mem, hR₁_eq⟩, ?_⟩
  intro r ⟨hr_mem, hr_eq⟩
  have hmono := xiEq_strictMonoOn hp0 m hq hm₁ hm₂ hμ hν hμν
  rcases lt_trichotomy r R₁ with hlt | heq | hgt
  · exfalso
    have := hmono ⟨hr_mem.1.le, hr_mem.2⟩ ⟨hR₁_mem.1.le, hR₁_mem.2⟩ hlt
    linarith
  · exact heq
  · exfalso
    have := hmono ⟨hR₁_mem.1.le, hR₁_mem.2⟩ ⟨hr_mem.1.le, hr_mem.2⟩ hgt
    linarith

/-- For `r ∈ [0, R₁]`, the characteristic function `xiEq` is nonpositive. -/
theorem xiEq_nonpos_of_le_root {p : ℝ} (hp0 : 0 < p) (m : ℕ) {q m₁ m₂ : ℕ}
    (hq : 1 ≤ q) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {μ ν : ℝ} (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hμν : 0 < μ + ν)
    {R₁ : ℝ} (hR₁_mem : R₁ ∈ Ioo (0 : ℝ) 1) (hR₁ : xiEq p m q m₁ m₂ μ ν R₁ = 0)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ R₁) :
    xiEq p m q m₁ m₂ μ ν r ≤ 0 := by
  have hmono := xiEq_strictMonoOn hp0 m hq hm₁ hm₂ hμ hν hμν
  rw [← hR₁]
  exact hmono.monotoneOn ⟨hr0, hr.trans_lt hR₁_mem.2⟩ ⟨hR₁_mem.1.le, hR₁_mem.2⟩ hr

/-- For `r ∈ (R₁, 1)`, the characteristic function `xiEq` is strictly positive. -/
theorem xiEq_pos_of_root_lt {p : ℝ} (hp0 : 0 < p) (m : ℕ) {q m₁ m₂ : ℕ}
    (hq : 1 ≤ q) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {μ ν : ℝ} (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hμν : 0 < μ + ν)
    {R₁ : ℝ} (hR₁_mem : R₁ ∈ Ioo (0 : ℝ) 1) (hR₁ : xiEq p m q m₁ m₂ μ ν R₁ = 0)
    {r : ℝ} (hr1 : R₁ < r) (hr2 : r < 1) :
    0 < xiEq p m q m₁ m₂ μ ν r := by
  have hmono := xiEq_strictMonoOn hp0 m hq hm₁ hm₂ hμ hν hμν
  rw [← hR₁]
  exact hmono ⟨hR₁_mem.1.le, hR₁_mem.2⟩ ⟨(hR₁_mem.1.trans hr1).le, hr2⟩ hr1

end CharacteristicEquation

section Theorem21

private theorem norm_const_pi {n : ℕ} (hn : 1 ≤ n) (c : ℂ) :
    ‖(fun _ : Fin n ↦ c)‖ = ‖c‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg c)]
    intro _
    exact le_rfl
  · exact norm_le_pi_norm (fun _ : Fin n ↦ c) ⟨0, hn⟩

/-- **Theorem 2.1**: lacunary Bohr-type inequality for `f ∈ ℋ(B_{ℓ_t^n}, D̄^n)` with balanced
constant term and Schwarz mappings `v₁, v₂` having zeros of orders `m₁, m₂` at `0`. -/
theorem theorem_2_1 {t : ℝ≥0∞} [Fact (1 ≤ t)] {n : ℕ}
    {f : PiLp t (fun _ : Fin n ↦ ℂ) → (Fin n → ℂ)}
    (hf : IsBoundedHolomorphic f) (hbal : IsBalancedConstantTerm f)
    {v₁ v₂ : PiLp t (fun _ : Fin n ↦ ℂ) → PiLp t (fun _ : Fin n ↦ ℂ)}
    {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hv₁ : Complex.IsBanachSchwarzMap v₁) (hord₁ : Complex.HasZeroOrderAt v₁ m₁)
    (hv₂ : Complex.IsBanachSchwarzMap v₂) (hord₂ : Complex.HasZeroOrderAt v₂ m₂)
    {p : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2)
    (m : ℕ) {q : ℕ} (hq : 1 ≤ q)
    {μ ν : ℝ} (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hμν : 0 < μ + ν)
    {R₁ : ℝ} (hR₁_mem : R₁ ∈ Ioo (0 : ℝ) 1) (hR₁ : xiEq p m q m₁ m₂ μ ν R₁ = 0)
    {z : PiLp t (fun _ : Fin n ↦ ℂ)} (hz : ‖z‖ ≤ R₁) :
    ‖f (v₁ z)‖ ^ p +
      μ * (∑' s : ℕ, ‖Complex.taylorHomogPoly f (q * (s + 1) + m) z‖) +
      ν * ‖f (v₂ z) - f 0‖ ≤ 1 := by
  set r : ℝ := ‖z‖
  set b : ℝ := ‖f 0‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr1 : r < 1 := hz.trans_lt hR₁_mem.2
  have hz_ball : z ∈ ball 0 1 := mem_ball_zero_iff.mpr hr1
  have hb0 : 0 ≤ b := norm_nonneg (f 0)
  have hb1 : b ≤ 1 := hf.norm_zero_le_one
  have h1b2 : 0 ≤ 1 - b ^ 2 := by nlinarith
  have hv₁z : v₁ z ∈ ball 0 1 := hv₁.mapsTo hz_ball
  have hterm1 : ‖f (v₁ z)‖ ^ p ≤ ((b + r ^ m₁) / (1 + b * r ^ m₁)) ^ p := by
    have h1a : ‖f (v₁ z)‖ ≤ (b + ‖v₁ z‖) / (1 + b * ‖v₁ z‖) := lemma_A hf hv₁z
    have h1b : ‖v₁ z‖ ≤ r ^ m₁ := schwarz_order_bound hv₁ hord₁ hz_ball
    have h1c : (b + ‖v₁ z‖) / (1 + b * ‖v₁ z‖) ≤ (b + r ^ m₁) / (1 + b * r ^ m₁) :=
      Complex.add_div_one_add_mul_le_of_le_right hb0 hb1 (norm_nonneg _) h1b
    exact Real.rpow_le_rpow (norm_nonneg _) (h1a.trans h1c) hp0.le
  have hterm2 : (∑' s : ℕ, ‖Complex.taylorHomogPoly f (q * (s + 1) + m) z‖) ≤
      (1 - b ^ 2) * (r ^ (q + m) / (1 - r ^ q)) := by
    have hrq : r ^ q < 1 := pow_lt_one₀ hr0 hr1 (Nat.one_le_iff_ne_zero.mp hq)
    have hsum := summable_norm_taylorHomogPoly_lacunary hf hbal hz_ball m hq
    have hgeom : Summable fun s : ℕ ↦ (1 - b ^ 2) * r ^ (q * (s + 1) + m) := by
      have h0 := (summable_geometric_of_lt_one (pow_nonneg hr0 q) hrq).mul_left
        ((1 - b ^ 2) * r ^ (q + m))
      refine h0.congr fun s ↦ ?_
      rw [← pow_mul, mul_add, mul_one, add_assoc, add_comm q m, ← add_assoc, pow_add, pow_add]
      ring
    have hle : (∑' s : ℕ, ‖Complex.taylorHomogPoly f (q * (s + 1) + m) z‖) ≤
        ∑' s : ℕ, (1 - b ^ 2) * r ^ (q * (s + 1) + m) :=
      hsum.tsum_le_tsum
        (fun s ↦ norm_taylorHomogPoly_le_one_sub_sq hf hbal hz_ball (by nlinarith)) hgeom
    have heval : (∑' s : ℕ, (1 - b ^ 2) * r ^ (q * (s + 1) + m)) =
        (1 - b ^ 2) * (r ^ (q + m) / (1 - r ^ q)) := by
      have hfun : (fun s : ℕ ↦ (1 - b ^ 2) * r ^ (q * (s + 1) + m)) =
          fun s : ℕ ↦ ((1 - b ^ 2) * r ^ (q + m)) * (r ^ q) ^ s := funext fun s ↦ by
        rw [← pow_mul, mul_add, mul_one, add_assoc, add_comm q m, ← add_assoc, pow_add, pow_add]
        ring
      rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one (pow_nonneg hr0 q) hrq, div_eq_mul_inv]
      ring
    exact hle.trans_eq heval
  have hterm3 : ‖f (v₂ z) - f 0‖ ≤ (1 - b ^ 2) * (r ^ m₂ / (1 - r ^ m₂)) := by
    have h3 := norm_comp_sub_zero_le hf hbal hm₂ hv₂ hord₂ hz_ball
    simpa only [mul_div_assoc] using h3
  have hxi : xiEq p m q m₁ m₂ μ ν r ≤ 0 :=
    xiEq_nonpos_of_le_root hp0 m hq hm₁ hm₂ hμ hν hμν hR₁_mem hR₁ hr0 hz
  rw [xiEq_def] at hxi
  have hcomb : μ * (r ^ (q + m) / (1 - r ^ q)) + ν * (r ^ m₂ / (1 - r ^ m₂)) ≤
      (p / 2) * ((1 - r ^ m₁) / (1 + r ^ m₁)) := by linarith
  have htail : μ * (∑' s : ℕ, ‖Complex.taylorHomogPoly f (q * (s + 1) + m) z‖) +
      ν * ‖f (v₂ z) - f 0‖ ≤ (1 - b ^ 2) * (p / 2) * ((1 - r ^ m₁) / (1 + r ^ m₁)) := by
    have hμ_le := mul_le_mul_of_nonneg_left hterm2 hμ
    have hν_le := mul_le_mul_of_nonneg_left hterm3 hν
    have hmul := mul_le_mul_of_nonneg_left hcomb h1b2
    linarith
  have haux := real_aux_bound hp0 hp2 hb0 hb1 (pow_nonneg hr0 m₁)
    (pow_lt_one₀ hr0 hr1 (Nat.one_le_iff_ne_zero.mp hm₁))
  linarith

private theorem hasDerivAt_moebius_rpow {x p : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasDerivAt (fun b : ℝ ↦ ((b + x) / (1 + b * x)) ^ p)
      (p * ((1 - x) / (1 + x))) 1 := by
  have hd_pos : 0 < 1 + x := by linarith
  have hnum : HasDerivAt (fun b : ℝ ↦ b + x) 1 1 := (hasDerivAt_id 1).add_const x
  have hden : HasDerivAt (fun b : ℝ ↦ 1 + b * x) x 1 := by
    simpa using ((hasDerivAt_id 1).mul_const x).const_add 1
  have hquo : HasDerivAt (fun b : ℝ ↦ (b + x) / (1 + b * x))
      ((1 * (1 + 1 * x) - (1 + x) * x) / (1 + 1 * x) ^ 2) 1 :=
    hnum.div hden (by linarith)
  have hval : ((1 : ℝ) + x) / (1 + 1 * x) = 1 := by
    rw [one_mul, div_self hd_pos.ne']
  have hderiv_eq : (1 * (1 + 1 * x) - (1 + x) * x) / (1 + 1 * x) ^ 2 = (1 - x) / (1 + x) := by
    field_simp [hd_pos.ne']
  rw [hderiv_eq] at hquo
  have hrpow := hquo.rpow_const (p := p) (Or.inl (by rw [hval]; norm_num))
  convert hrpow using 1
  rw [one_mul, div_self hd_pos.ne', Real.one_rpow, mul_one, mul_comm]

/-- Sharpness of **Theorem 2.1**: for every `n ≥ 1`, `1 ≤ t ≤ ∞`, `p > 0` (in particular
`p ∈ (0, 2]`), and `r ∈ (R₁, 1)`, there exist `f ∈ ℋ(B_{ℓ_t^n}, D̄^n)` with balanced constant term,
Schwarz mappings `v₁, v₂` of exact orders `m₁, m₂`, and `z` with `‖z‖ = r` for which the left-hand
side of Theorem 2.1 strictly exceeds `1`. -/
theorem theorem_2_1_sharp {t : ℝ≥0∞} [Fact (1 ≤ t)] {n : ℕ} (hn : 1 ≤ n)
    {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {p : ℝ} (hp0 : 0 < p)
    (m : ℕ) {q : ℕ} (hq : 1 ≤ q)
    {μ ν : ℝ} (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hμν : 0 < μ + ν)
    {R₁ : ℝ} (hR₁_mem : R₁ ∈ Ioo (0 : ℝ) 1) (hR₁ : xiEq p m q m₁ m₂ μ ν R₁ = 0)
    {r : ℝ} (hr1 : R₁ < r) (hr2 : r < 1) :
    ∃ (f : PiLp t (fun _ : Fin n ↦ ℂ) → (Fin n → ℂ))
      (v₁ v₂ : PiLp t (fun _ : Fin n ↦ ℂ) → PiLp t (fun _ : Fin n ↦ ℂ))
      (z : PiLp t (fun _ : Fin n ↦ ℂ)),
      IsBoundedHolomorphic f ∧ IsBalancedConstantTerm f ∧
      Complex.IsBanachSchwarzMap v₁ ∧ Complex.HasZeroOrderAt v₁ m₁ ∧
      Complex.IsBanachSchwarzMap v₂ ∧ Complex.HasZeroOrderAt v₂ m₂ ∧
      ‖z‖ = r ∧
      1 < ‖f (v₁ z)‖ ^ p +
        μ * (∑' s : ℕ, ‖Complex.taylorHomogPoly f (q * (s + 1) + m) z‖) +
        ν * ‖f (v₂ z) - f 0‖ := by
  have hr0 : 0 < r := hR₁_mem.1.trans hr1
  have hxi_pos : 0 < xiEq p m q m₁ m₂ μ ν r :=
    xiEq_pos_of_root_lt hp0 m hq hm₁ hm₂ hμ hν hμν hR₁_mem hR₁ hr1 hr2
  let u : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hu_mem : ∀ k : ℕ, u k ∈ Ioo (0 : ℝ) 1 := fun k ↦ by
    have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    constructor <;> dsimp only [u]
    · have : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk
      linarith
    · have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      linarith
  have hu1 : Tendsto u atTop (nhds 1) := by
    have hinv0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (nhds 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)).congr fun k ↦ by
          simp only [Function.comp_apply]
          push_cast
          ring_nf
    simpa [u] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv0
  have hu_ne1 : Tendsto u atTop (nhdsWithin 1 ({1}ᶜ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu1
      (Eventually.of_forall fun k ↦ (hu_mem k).2.ne)
  let g : ℝ → ℝ := fun b ↦ ((b + r ^ m₁) / (1 + b * r ^ m₁)) ^ p
  have hg_deriv : HasDerivAt g (p * ((1 - r ^ m₁) / (1 + r ^ m₁))) 1 :=
    hasDerivAt_moebius_rpow (pow_nonneg hr0.le m₁)
      (pow_lt_one₀ hr0.le hr2 (Nat.one_le_iff_ne_zero.mp hm₁))
  have hg_slope : Tendsto (fun k : ℕ ↦ (g (u k) - 1) / (1 - u k)) atTop
      (nhds (-(p * ((1 - r ^ m₁) / (1 + r ^ m₁))))) := by
    have hs := ((hasDerivAt_iff_tendsto_slope.mp hg_deriv).comp hu_ne1).neg
    have hg1 : g 1 = 1 := by
      have hd : (1 : ℝ) + r ^ m₁ ≠ 0 := by positivity
      simp [g, div_self hd]
    refine hs.congr fun k ↦ ?_
    simp only [Function.comp_apply, slope_def_field, hg1]
    have hne : 1 - u k ≠ 0 := sub_ne_zero.mpr (hu_mem k).2.ne'
    have hne' : u k - 1 ≠ 0 := sub_ne_zero.mpr (hu_mem k).2.ne
    field_simp [hne, hne']
    ring
  have ht2 : Tendsto (fun k : ℕ ↦
      μ * ((1 + u k) * (u k) ^ (q + m - 1) * r ^ (q + m) / (1 - (u k * r) ^ q))) atTop
      (nhds (2 * μ * (r ^ (q + m) / (1 - r ^ q)))) := by
    have hq_den : 1 - (1 * r) ^ q ≠ 0 := by
      rw [one_mul]
      exact (sub_pos.mpr (pow_lt_one₀ hr0.le hr2 (Nat.one_le_iff_ne_zero.mp hq))).ne'
    have h1 : Tendsto (fun k : ℕ ↦
        (1 + u k) * (u k) ^ (q + m - 1) * r ^ (q + m) / (1 - (u k * r) ^ q)) atTop
        (nhds ((1 + 1) * 1 ^ (q + m - 1) * r ^ (q + m) / (1 - (1 * r) ^ q))) :=
      (((tendsto_const_nhds.add hu1).mul (hu1.pow (q + m - 1))).mul tendsto_const_nhds).div
        (tendsto_const_nhds.sub ((hu1.mul tendsto_const_nhds).pow q)) hq_den
    have h2 := h1.const_mul μ
    convert h2 using 2
    simp only [one_mul, one_pow]
    ring
  have ht3 : Tendsto (fun k : ℕ ↦ ν * ((1 + u k) * r ^ m₂ / (1 - u k * r ^ m₂))) atTop
      (nhds (2 * ν * (r ^ m₂ / (1 - r ^ m₂)))) := by
    have hm₂_den : 1 - 1 * r ^ m₂ ≠ 0 := by
      rw [one_mul]
      exact (sub_pos.mpr (pow_lt_one₀ hr0.le hr2 (Nat.one_le_iff_ne_zero.mp hm₂))).ne'
    have h1 : Tendsto (fun k : ℕ ↦ (1 + u k) * r ^ m₂ / (1 - u k * r ^ m₂)) atTop
        (nhds ((1 + 1) * r ^ m₂ / (1 - 1 * r ^ m₂))) :=
      ((tendsto_const_nhds.add hu1).mul tendsto_const_nhds).div
        (tendsto_const_nhds.sub (hu1.mul tendsto_const_nhds)) hm₂_den
    have h2 := h1.const_mul ν
    convert h2 using 2
    simp only [one_mul]
    ring
  have htot : Tendsto (fun k : ℕ ↦
      (g (u k) - 1) / (1 - u k) +
        μ * ((1 + u k) * (u k) ^ (q + m - 1) * r ^ (q + m) / (1 - (u k * r) ^ q)) +
        ν * ((1 + u k) * r ^ m₂ / (1 - u k * r ^ m₂))) atTop
      (nhds (xiEq p m q m₁ m₂ μ ν r)) := by
    have hsum := (hg_slope.add ht2).add ht3
    convert hsum using 2
    rw [xiEq_def]
    ring
  obtain ⟨k, hk_pos⟩ := (htot.eventually (Ioi_mem_nhds hxi_pos)).exists
  set b : ℝ := u k
  have hb : b ∈ Ioo (0 : ℝ) 1 := hu_mem k
  have hb0 : 0 < b := hb.1
  have hb1 : b < 1 := hb.2
  have hb_abs : |b| < 1 := abs_lt.mpr ⟨by linarith, hb1⟩
  let f : PiLp t (fun _ : Fin n ↦ ℂ) → (Fin n → ℂ) :=
    oneDimLift n hn t (fun _ ↦ Complex.bohrExtremal b)
  let v₁ : PiLp t (fun _ : Fin n ↦ ℂ) → PiLp t (fun _ : Fin n ↦ ℂ) :=
    coordPowSchwarz n hn t m₁ (-1)
  let v₂ : PiLp t (fun _ : Fin n ↦ ℂ) → PiLp t (fun _ : Fin n ↦ ℂ) :=
    coordPowSchwarz n hn t m₂ 1
  let z : PiLp t (fun _ : Fin n ↦ ℂ) := coordSingle n hn t (r : ℂ)
  have hz_norm : ‖z‖ = r := by
    rw [norm_coordSingle, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hz_ball : z ∈ ball 0 1 := by
    rw [mem_ball_zero_iff, hz_norm]; exact hr2
  have hf_holo : IsBoundedHolomorphic f :=
    isBoundedHolomorphic_oneDimLift n hn t fun _ ↦
      (Complex.isUnitDiscSelfMap_bohrExtremal hb_abs).isBoundedByOneOnDisc
  have hf_bal : IsBalancedConstantTerm f := by
    rw [isBalancedConstantTerm_iff]
    intro j
    have h0 : f 0 = fun _ : Fin n ↦ (b : ℂ) := by
      ext i
      simp [f, oneDimLift_apply, Complex.bohrExtremal_apply]
    rw [h0, norm_const_pi hn]
  have hv₁_norm : ‖f (v₁ z)‖ = (b + r ^ m₁) / (1 + b * r ^ m₁) := by
    have hden_pos : 0 < 1 + b * r ^ m₁ := by positivity
    have hval : f (v₁ z) = fun _ : Fin n ↦ (((b + r ^ m₁) / (1 + b * r ^ m₁) : ℝ) : ℂ) := by
      ext j
      simp only [f, v₁, z, oneDimLift_apply, coordPowSchwarz_def, coordSingle_apply_zero,
        Complex.bohrExtremal_apply, neg_one_mul]
      push_cast
      ring
    rw [hval, norm_const_pi hn, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (by positivity) hden_pos.le)]
  have hv₂_norm : ‖f (v₂ z) - f 0‖ = (1 - b ^ 2) * r ^ m₂ / (1 - b * r ^ m₂) := by
    have hden_pos : 0 < 1 - b * r ^ m₂ := by
      have : r ^ m₂ < 1 := pow_lt_one₀ hr0.le hr2 (Nat.one_le_iff_ne_zero.mp hm₂)
      nlinarith
    have hden_c : (1 : ℂ) - (b : ℂ) * (r : ℂ) ^ m₂ ≠ 0 := by
      have : ((1 - b * r ^ m₂ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
      simpa using this
    have hval : f (v₂ z) - f 0 =
        fun _ : Fin n ↦ -(((1 - b ^ 2) * r ^ m₂ / (1 - b * r ^ m₂) : ℝ) : ℂ) := by
      ext j
      simp only [Pi.sub_apply, f, v₂, z, oneDimLift_apply, coordPowSchwarz_def,
        coordSingle_apply_zero, Complex.bohrExtremal_apply, one_mul, PiLp.zero_apply]
      push_cast
      field_simp [hden_c]
      ring
    have hnum_nn : 0 ≤ (1 - b ^ 2) * r ^ m₂ :=
      mul_nonneg (by nlinarith) (pow_nonneg hr0.le m₂)
    rw [hval, norm_const_pi hn, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hnum_nn hden_pos.le)]
  have htsum_eq : (∑' s : ℕ, ‖Complex.taylorHomogPoly f (q * (s + 1) + m) z‖) =
      (1 - b ^ 2) * b ^ (q + m - 1) * r ^ (q + m) / (1 - (b * r) ^ q) := by
    have hdiff : DifferentiableOn ℂ (Complex.bohrExtremal b) (ball 0 1) :=
      (Complex.isUnitDiscSelfMap_bohrExtremal hb_abs).differentiableOn
    have hterm : ∀ s : ℕ, ‖Complex.taylorHomogPoly f (q * (s + 1) + m) z‖ =
        ((1 - b ^ 2) * b ^ (q + m - 1) * r ^ (q + m)) * ((b * r) ^ q) ^ s := fun s ↦ by
      have hqm_pos : 1 ≤ q * (s + 1) + m := by nlinarith
      have hexp : q * (s + 1) + m = (q * (s + 1) + m - 1) + 1 := (Nat.sub_add_cancel hqm_pos).symm
      have hvec : Complex.taylorHomogPoly f (q * (s + 1) + m) z =
          fun _ : Fin n ↦ Complex.taylorCoeffAtZero (Complex.bohrExtremal b) (q * (s + 1) + m) *
            (r : ℂ) ^ (q * (s + 1) + m) := by
        ext j
        simpa [f, z, coordSingle_apply_zero] using
          taylorHomogPoly_oneDimLift n hn t (fun _ ↦ hdiff) z hz_ball (q * (s + 1) + m) j
      rw [hvec, norm_const_pi hn, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hr0.le, hexp,
        Complex.norm_taylorCoeffAtZero_bohrExtremal_succ ⟨hb0.le, hb1⟩]
      have h1 : q * (s + 1) + m - 1 = (q + m - 1) + q * s := by rw [mul_add, mul_one]; omega
      have h2 : (q + m - 1) + q * s + 1 = (q + m) + q * s := by omega
      rw [h1, h2, pow_add, pow_add, mul_pow, pow_mul, pow_mul]
      ring
    have hbrq_lt : (b * r) ^ q < 1 :=
      pow_lt_one₀ (by positivity) (by nlinarith) (Nat.one_le_iff_ne_zero.mp hq)
    rw [show (fun s : ℕ ↦ ‖Complex.taylorHomogPoly f (q * (s + 1) + m) z‖) =
        fun s : ℕ ↦ ((1 - b ^ 2) * b ^ (q + m - 1) * r ^ (q + m)) * ((b * r) ^ q) ^ s from
        funext hterm,
      tsum_mul_left, tsum_geometric_of_lt_one (pow_nonneg (by positivity) q) hbrq_lt,
      div_eq_mul_inv]
  refine ⟨f, v₁, v₂, z, hf_holo, hf_bal,
    isBanachSchwarzMap_coordPowSchwarz n hn t hm₁ (by simp),
    hasZeroOrderAt_coordPowSchwarz n hn t hm₁ (by simp),
    isBanachSchwarzMap_coordPowSchwarz n hn t hm₂ norm_one,
    hasZeroOrderAt_coordPowSchwarz n hn t hm₂ norm_one,
    hz_norm, ?_⟩
  rw [hv₁_norm, htsum_eq, hv₂_norm]
  have h1b_pos : 0 < 1 - b := sub_pos.mpr hb.2
  have hmul_pos := mul_pos h1b_pos hk_pos
  have hid : (1 - b) * ((g b - 1) / (1 - b) +
      μ * ((1 + b) * b ^ (q + m - 1) * r ^ (q + m) / (1 - (b * r) ^ q)) +
      ν * ((1 + b) * r ^ m₂ / (1 - b * r ^ m₂))) =
      ((b + r ^ m₁) / (1 + b * r ^ m₁)) ^ p +
        μ * ((1 - b ^ 2) * b ^ (q + m - 1) * r ^ (q + m) / (1 - (b * r) ^ q)) +
        ν * ((1 - b ^ 2) * r ^ m₂ / (1 - b * r ^ m₂)) - 1 := by
    dsimp only [g]
    field_simp [h1b_pos.ne']
    ring
  linarith

end Theorem21

section Corollary21

/-- **Corollary 2.1**: improved Bohr inequality on `B_{ℓ_t^n}` with radius `1 / 5`. -/
theorem corollary_2_1 {t : ℝ≥0∞} [Fact (1 ≤ t)] {n : ℕ}
    {f : PiLp t (fun _ : Fin n ↦ ℂ) → (Fin n → ℂ)}
    (hf : IsBoundedHolomorphic f) (hbal : IsBalancedConstantTerm f)
    {z : PiLp t (fun _ : Fin n ↦ ℂ)} (hz : ‖z‖ ≤ 1 / 5) :
    (∑' s : ℕ, ‖Complex.taylorHomogPoly f s z‖) + ‖f z - f 0‖ ≤ 1 := by
  set r : ℝ := ‖z‖
  set b : ℝ := ‖f 0‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr1 : r < 1 := by linarith
  have hz_ball : z ∈ ball 0 1 := mem_ball_zero_iff.mpr hr1
  have hb0 : 0 ≤ b := norm_nonneg (f 0)
  have hb1 : b ≤ 1 := hf.norm_zero_le_one
  have h1b2 : 0 ≤ 1 - b ^ 2 := by nlinarith
  have hsum_all := summable_norm_taylorHomogPoly hf hbal hz_ball
  have hsum_succ := (summable_nat_add_iff 1).mpr hsum_all
  have h0_eq : Complex.taylorHomogPoly f 0 z = f 0 := by
    simp [Complex.taylorHomogPoly_apply, iteratedFDeriv_zero_apply]
  have hsplit : (∑' s : ℕ, ‖Complex.taylorHomogPoly f s z‖) =
      b + ∑' s : ℕ, ‖Complex.taylorHomogPoly f (s + 1) z‖ := by
    rw [hsum_all.tsum_eq_zero_add, h0_eq]
  have hdiff_le : ‖f z - f 0‖ ≤ ∑' s : ℕ, ‖Complex.taylorHomogPoly f (s + 1) z‖ := by
    have hhas := hasSum_taylorHomogPoly hf.differentiableOn hz_ball
    have hhas_sub : HasSum (fun s : ℕ ↦ Complex.taylorHomogPoly f (s + 1) z) (f z - f 0) := by
      have h' := (hasSum_nat_add_iff' 1).mpr hhas
      simpa [Finset.sum_range_one, h0_eq] using h'
    rw [← hhas_sub.tsum_eq]
    exact norm_tsum_le_tsum_norm hsum_succ
  have htail : (∑' s : ℕ, ‖Complex.taylorHomogPoly f (s + 1) z‖) ≤
      (1 - b ^ 2) * (r / (1 - r)) := by
    have hgeom : Summable fun s : ℕ ↦ (1 - b ^ 2) * r ^ (s + 1) := by
      have h0 := (summable_geometric_of_lt_one hr0 hr1).mul_left ((1 - b ^ 2) * r)
      exact h0.congr fun s ↦ by rw [pow_succ']; ring
    have hle := hsum_succ.tsum_le_tsum
      (fun s ↦ norm_taylorHomogPoly_le_one_sub_sq hf hbal hz_ball (Nat.succ_pos s)) hgeom
    have heval : (∑' s : ℕ, (1 - b ^ 2) * r ^ (s + 1)) = (1 - b ^ 2) * (r / (1 - r)) := by
      rw [show (fun s : ℕ ↦ (1 - b ^ 2) * r ^ (s + 1)) =
          fun s : ℕ ↦ ((1 - b ^ 2) * r) * r ^ s from funext fun s ↦ by rw [pow_succ']; ring,
        tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
      ring
    exact hle.trans_eq heval
  have hr_frac : r / (1 - r) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have htail' : (∑' s : ℕ, ‖Complex.taylorHomogPoly f (s + 1) z‖) ≤ (1 - b ^ 2) * (1 / 4) :=
    htail.trans (mul_le_mul_of_nonneg_left hr_frac h1b2)
  rw [hsplit]
  nlinarith

/-- Sharpness of **Corollary 2.1**: the radius `1 / 5` cannot be improved in any dimension `n ≥ 1`
and for any `1 ≤ t ≤ ∞`. -/
theorem corollary_2_1_sharp {t : ℝ≥0∞} [Fact (1 ≤ t)] {n : ℕ} (hn : 1 ≤ n)
    {r : ℝ} (hr1 : 1 / 5 < r) (hr2 : r < 1) :
    ∃ (f : PiLp t (fun _ : Fin n ↦ ℂ) → (Fin n → ℂ))
      (z : PiLp t (fun _ : Fin n ↦ ℂ)),
      IsBoundedHolomorphic f ∧ IsBalancedConstantTerm f ∧
      ‖z‖ = r ∧
      1 < (∑' s : ℕ, ‖Complex.taylorHomogPoly f s z‖) + ‖f z - f 0‖ := by
  have hr0 : 0 < r := by linarith
  set c : ℝ := max 0 ((1 - 2 * r) / (3 * r))
  have hc0 : 0 ≤ c := le_max_left _ _
  have hc1 : c < 1 := max_lt zero_lt_one (by rw [div_lt_one (by linarith)]; linarith)
  set b : ℝ := (c + 1) / 2
  have hb_def : b = (c + 1) / 2 := rfl
  have hb0 : 0 < b := by linarith
  have hb1 : b < 1 := by linarith
  have hb_gt : (1 - 2 * r) / (3 * r) < b := (le_max_right 0 _).trans_lt (by linarith)
  have hb_abs : |b| < 1 := abs_lt.mpr ⟨by linarith, hb1⟩
  let f : PiLp t (fun _ : Fin n ↦ ℂ) → (Fin n → ℂ) :=
    oneDimLift n hn t (fun _ ↦ Complex.bohrExtremal b)
  let z : PiLp t (fun _ : Fin n ↦ ℂ) := coordSingle n hn t (r : ℂ)
  have hz_norm : ‖z‖ = r := by
    rw [norm_coordSingle, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hz_ball : z ∈ ball 0 1 := by
    rw [mem_ball_zero_iff, hz_norm]; exact hr2
  have hf_holo : IsBoundedHolomorphic f :=
    isBoundedHolomorphic_oneDimLift n hn t fun _ ↦
      (Complex.isUnitDiscSelfMap_bohrExtremal hb_abs).isBoundedByOneOnDisc
  have hf_bal : IsBalancedConstantTerm f := by
    rw [isBalancedConstantTerm_iff]
    intro j
    have h0 : f 0 = fun _ : Fin n ↦ (b : ℂ) := by
      ext i; simp [f, oneDimLift_apply, Complex.bohrExtremal_apply]
    rw [h0, norm_const_pi hn]
  have hden_pos : 0 < 1 - b * r := by nlinarith
  have hdiff_eq : ‖f z - f 0‖ = (1 - b ^ 2) * r / (1 - b * r) := by
    have hden_c : (1 : ℂ) - (b : ℂ) * (r : ℂ) ≠ 0 := by
      have : ((1 - b * r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
      simpa using this
    have hval : f z - f 0 = fun _ : Fin n ↦ -(((1 - b ^ 2) * r / (1 - b * r) : ℝ) : ℂ) := by
      ext j
      simp only [Pi.sub_apply, f, z, oneDimLift_apply, coordSingle_apply_zero,
        Complex.bohrExtremal_apply, PiLp.zero_apply]
      push_cast
      field_simp [hden_c]
      ring
    rw [hval, norm_const_pi hn, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (mul_nonneg (by nlinarith) hr0.le) hden_pos.le)]
  have hsum_eq : (∑' s : ℕ, ‖Complex.taylorHomogPoly f s z‖) =
      b + (1 - b ^ 2) * r / (1 - b * r) := by
    have hdiff : DifferentiableOn ℂ (Complex.bohrExtremal b) (ball 0 1) :=
      (Complex.isUnitDiscSelfMap_bohrExtremal hb_abs).differentiableOn
    have hterm : ∀ s : ℕ, ‖Complex.taylorHomogPoly f s z‖ =
        ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal b) s‖ * r ^ s := fun s ↦ by
      have hvec : Complex.taylorHomogPoly f s z =
          fun _ : Fin n ↦ Complex.taylorCoeffAtZero (Complex.bohrExtremal b) s * (r : ℂ) ^ s := by
        ext j
        simpa [f, z, coordSingle_apply_zero] using
          taylorHomogPoly_oneDimLift n hn t (fun _ ↦ hdiff) z hz_ball s j
      rw [hvec, norm_const_pi hn, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hr0.le]
    rw [show (fun s : ℕ ↦ ‖Complex.taylorHomogPoly f s z‖) =
        fun s : ℕ ↦ ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal b) s‖ * r ^ s from
        funext hterm,
      ← Complex.bohrMajorant_def,
      Complex.bohrMajorant_bohrExtremal ⟨hb0.le, hb1⟩ hr0.le hr2]
  refine ⟨f, z, hf_holo, hf_bal, hz_norm, ?_⟩
  rw [hsum_eq, hdiff_eq]
  have h3br : 1 - 2 * r < 3 * b * r := by
    have := (div_lt_iff₀ (by linarith : 0 < 3 * r)).mp hb_gt
    linarith
  have hfrac_gt : 1 < 2 * (1 + b) * r / (1 - b * r) := by
    rw [one_lt_div hden_pos]
    nlinarith
  have h1b : 0 < 1 - b := sub_pos.mpr hb1
  have hid : b + (1 - b ^ 2) * r / (1 - b * r) + (1 - b ^ 2) * r / (1 - b * r) - 1 =
      (1 - b) * (2 * (1 + b) * r / (1 - b * r) - 1) := by
    field_simp [hden_pos.ne']
    ring
  nlinarith

end Corollary21

section Lemma31DimOne

private theorem norm_fin_one (y : Fin 1 → ℂ) : ‖y‖ = ‖y 0‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg (y 0))]
    intro i
    rw [Fin.eq_zero i]
  · exact norm_le_pi_norm y 0

/-- Repaired one-dimensional (`n = 1`) case of **Lemma 3.1**: for `f ∈ ℋ(B_{ℓ_t^1}, D̄^1)`,
`N ≥ 1`, and `z ∈ B_{ℓ_t^1}`, the refined Bohr–Rogosinski functional satisfies
`bohrFunctionalMN f N z ≤ (1 - ‖f 0‖ ^ 2) * ‖z‖ ^ N / (1 - ‖z‖)`. -/
theorem lemma_3_1_dim_one_repaired {t : ℝ≥0∞} [Fact (1 ≤ t)]
    {f : PiLp t (fun _ : Fin 1 ↦ ℂ) → (Fin 1 → ℂ)}
    (hf : IsBoundedHolomorphic f) {N : ℕ} (hN : 1 ≤ N)
    {z : PiLp t (fun _ : Fin 1 ↦ ℂ)} (hz : z ∈ ball 0 1) :
    bohrFunctionalMN f N z ≤ (1 - ‖f 0‖ ^ 2) * ‖z‖ ^ N / (1 - ‖z‖) := by
  let e₁ : PiLp t (fun _ : Fin 1 ↦ ℂ) := coordSingle 1 le_rfl t 1
  let g : ℂ → ℂ := fun ζ ↦ f (coordSingleCLM 1 le_rfl t ζ) 0
  have hsmul_e₁ : ∀ ζ : ℂ, ζ • e₁ = coordSingleCLM 1 le_rfl t ζ := fun ζ ↦ by
    rw [coordSingleCLM_apply]
    ext i
    rw [Fin.eq_zero i]
    simp [e₁, coordSingle_def]
  have hz_eq : z = (z 0) • e₁ := by
    ext i
    rw [Fin.eq_zero i]
    simp [e₁, coordSingle_def]
  have hz_norm : ‖z‖ = ‖z 0‖ := by
    conv_lhs => rw [hz_eq]
    rw [norm_smul, norm_coordSingle, norm_one, mul_one]
  have hf0_norm : ‖f 0‖ = ‖g 0‖ := by
    rw [norm_fin_one (f 0)]
    simp only [g, map_zero]
  have hg_holo : IsBoundedHolomorphic g := by
    rw [isBoundedHolomorphic_iff]
    let proj0 : (Fin 1 → ℂ) →L[ℂ] ℂ :=
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0
    have hmaps_ball : MapsTo (coordSingleCLM 1 le_rfl t) (ball (0 : ℂ) 1) (ball 0 1) :=
      fun ζ hζ ↦ by
        rw [mem_ball_zero_iff, coordSingleCLM_apply, norm_coordSingle]
        exact mem_ball_zero_iff.mp hζ
    refine ⟨?_, ?_⟩
    · exact proj0.differentiable.comp_differentiableOn
        (hf.differentiableOn.comp (coordSingleCLM 1 le_rfl t).differentiable.differentiableOn
          hmaps_ball)
    · intro ζ hζ
      rw [mem_closedBall_zero_iff]
      exact (norm_le_pi_norm (f (coordSingleCLM 1 le_rfl t ζ)) 0).trans
        (hf.norm_le_one (hmaps_ball hζ))
  have hcoeff : ∀ s : ℕ, ‖Complex.taylorHomogPoly f s z‖ =
      ‖Complex.taylorCoeffAtZero g s‖ * ‖z‖ ^ s := fun s ↦ by
    have h1 : Complex.taylorHomogPoly f s z = (z 0) ^ s • Complex.taylorHomogPoly f s e₁ := by
      conv_lhs => rw [hz_eq]
      exact Complex.taylorHomogPoly_smul f s (z 0) e₁
    have h2 : ‖Complex.taylorHomogPoly f s z‖ = ‖z‖ ^ s * ‖Complex.taylorHomogPoly f s e₁‖ := by
      rw [h1, norm_smul, norm_pow, hz_norm]
    have h3 : ‖Complex.taylorHomogPoly f s e₁‖ = ‖Complex.taylorHomogPoly f s e₁ 0‖ :=
      norm_fin_one _
    have h4 : Complex.taylorHomogPoly f s e₁ 0 = Complex.taylorCoeffAtZero g s := by
      rw [taylorHomogPoly_apply_coord_eq hf.differentiableOn e₁ s 0]
      congr 1
      funext ζ
      simp only [g, hsmul_e₁]
    rw [h2, h3, h4, mul_comm]
  have hC := lemma_C hg_holo hN (norm_nonneg z) (mem_ball_zero_iff.mp hz)
  rw [bohrFunctionalMN_def]
  have hT1 : (∑' s : ℕ, ‖Complex.taylorHomogPoly f (s + N) z‖) =
      ∑' s : ℕ, ‖Complex.taylorCoeffAtZero g (s + N)‖ * ‖z‖ ^ (s + N) :=
    tsum_congr fun s ↦ hcoeff (s + N)
  have hT2 : (if (N - 1) / 2 = 0 then (0 : ℝ) else
        ∑ s ∈ Finset.Icc 1 ((N - 1) / 2),
          ‖Complex.taylorHomogPoly f s z‖ ^ 2 * (‖z‖ ^ (N - 2 * s) / (1 - ‖z‖))) =
      (if (N - 1) / 2 = 0 then (0 : ℝ) else 1) *
        (∑ s ∈ Finset.Icc 1 ((N - 1) / 2), ‖Complex.taylorCoeffAtZero g s‖ ^ 2) *
        (‖z‖ ^ N / (1 - ‖z‖)) := by
    split_ifs with hk0
    · simp
    · rw [one_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs_le : 2 * s ≤ N := by
        have := (Finset.mem_Icc.mp hs).2
        omega
      rw [hcoeff s, mul_pow, ← pow_mul, mul_comm s 2, mul_assoc, ← mul_div_assoc, ← pow_add,
        Nat.add_sub_of_le hs_le]
  have hT3 : (∑' s : ℕ, ‖Complex.taylorHomogPoly f (s + (N - 1) / 2 + 1) z‖ ^ 2) =
      ∑' s : ℕ, ‖Complex.taylorCoeffAtZero g (s + (N - 1) / 2 + 1)‖ ^ 2 *
        ‖z‖ ^ (2 * (s + (N - 1) / 2 + 1)) := by
    refine tsum_congr fun s ↦ ?_
    rw [hcoeff, mul_pow, ← pow_mul, mul_comm _ 2]
  rw [hT1, hT2, hT3, hf0_norm]
  simpa only [mul_div_assoc] using hC

end Lemma31DimOne

end Papers.arxiv_2509_03532
