/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor I. Korzyuk, Jan V. Rudzko,
   Vladislav V. Kolyachko, "A Mixed Problem for the Wave Equation in a Curvilinear Half-Strip with
   Discontinuous Initial Data", arXiv:2507.08859 (v1), https://arxiv.org/abs/2507.08859, DOI:
   10.29235/1561-2430-2025-61-3-183-194. Original paper copyright (c) 2025 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_08859.CurvilinearDomain

import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Characteristic Reflection Sequences, Knots, and Curvilinear Strip Partition

This module constructs the characteristic reflection sequences $(r_i)$ and $(l_i)$, the unified
characteristic knot sequences `knotG` and `knotP`, the characteristic intervals `charIntervalG`
and `charIntervalP`, boundary reflection mappings, and the curvilinear half-strip partition
$Q^{(i, j)}$ (`partCell`, `interiorCell`, `closedCell`) from Section 3, Eq. (10) of
`arXiv:2507.08859v1`.

## Main declarations

* `Papers.arxiv_2507_08859.rSeq`, `Papers.arxiv_2507_08859.lSeq`,
  `Papers.arxiv_2507_08859.strictMono_rSeq`, `Papers.arxiv_2507_08859.strictMono_lSeq`,
  `Papers.arxiv_2507_08859.tendsto_rSeq_atTop`, `Papers.arxiv_2507_08859.tendsto_lSeq_atTop`,
  `Papers.arxiv_2507_08859.tendsto_gammaMinus_rSeq_atBot`
* `Papers.arxiv_2507_08859.knotG`, `Papers.arxiv_2507_08859.knotP`,
  `Papers.arxiv_2507_08859.charIntervalG`, `Papers.arxiv_2507_08859.charIntervalP`,
  `Papers.arxiv_2507_08859.strictAnti_knotG`, `Papers.arxiv_2507_08859.strictMono_knotP`,
  `Papers.arxiv_2507_08859.iUnion_charIntervalG`, `Papers.arxiv_2507_08859.iUnion_charIntervalP`
* `Papers.arxiv_2507_08859.partCell`, `Papers.arxiv_2507_08859.interiorCell`,
  `Papers.arxiv_2507_08859.closedCell`,
  `Papers.arxiv_2507_08859.partCell_eq_empty_of_abs_sub_gt_one`,
  `Papers.arxiv_2507_08859.iUnion_partCell`, `Papers.arxiv_2507_08859.iUnion_tridiag_partCell`,
  `Papers.arxiv_2507_08859.iUnion_tridiag_closedCell`

## Source correspondence

* `KRK_preprint_vesti.tex` (`arXiv:2507.08859v1`):
  * Section 3, line 170: `rSeq`, `lSeq`, `strictMono_rSeq`, `strictMono_lSeq`, `tendsto_rSeq_atTop`,
    `tendsto_lSeq_atTop`.
  * Section 3, Eq. (10) and lines 160–186: `knotG`, `knotP`, `charIntervalG`, `charIntervalP`,
    `partCell`, `interiorCell`, `closedCell`, `iUnion_partCell`, `iUnion_tridiag_closedCell`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_08859

open Filter Set
open scoped Topology

/-! ### 1. Characteristic Reflection Sequences $r_i$ and $l_i$ -/

/-- Simultaneous recursion state $(r_i, l_i)$ for characteristic reflections between $x = \gamma(t)$
and $x = l$ (Section 3, p. 3, line 170). -/
noncomputable def rlSeqAux (a l : ℝ) (γ : ℝ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | i + 1 =>
    let p := rlSeqAux a l γ i
    (phiPlus a γ (l + a * p.2), p.1 + a⁻¹ * (l - γ p.1))

/-- Left-boundary reflection time sequence $r_i$ ($r_0 = 0$, $r_{i+1} = \Phi_+(l + a l_i)$). -/
noncomputable def rSeq (a l : ℝ) (γ : ℝ → ℝ) (i : ℕ) : ℝ :=
  (rlSeqAux a l γ i).1

/-- Right-boundary reflection time sequence $l_i$ ($l_0 = 0$,
$l_{i+1} = r_i + a^{-1}(l - \gamma(r_i))$). -/
noncomputable def lSeq (a l : ℝ) (γ : ℝ → ℝ) (i : ℕ) : ℝ :=
  (rlSeqAux a l γ i).2

/-- Definitional unfolding of `WaveCurvilinear.rSeq`. -/
theorem rSeq_def (a l : ℝ) (γ : ℝ → ℝ) (i : ℕ) : rSeq a l γ i = (rlSeqAux a l γ i).1 := rfl

/-- Definitional unfolding of `WaveCurvilinear.lSeq`. -/
theorem lSeq_def (a l : ℝ) (γ : ℝ → ℝ) (i : ℕ) : lSeq a l γ i = (rlSeqAux a l γ i).2 := rfl

@[simp, grind =]
theorem rSeq_zero (a l : ℝ) (γ : ℝ → ℝ) : rSeq a l γ 0 = 0 := rfl

@[simp, grind =]
theorem lSeq_zero (a l : ℝ) (γ : ℝ → ℝ) : lSeq a l γ 0 = 0 := rfl

/-- Recurrence equation $r_{i+1} = \Phi_+(l + a l_i)$. -/
theorem rSeq_succ (a l : ℝ) (γ : ℝ → ℝ) (i : ℕ) :
    rSeq a l γ (i + 1) = phiPlus a γ (l + a * lSeq a l γ i) := rfl

/-- Recurrence equation $l_{i+1} = r_i + a^{-1}(l - \gamma(r_i))$. -/
theorem lSeq_succ (a l : ℝ) (γ : ℝ → ℝ) (i : ℕ) :
    lSeq a l γ (i + 1) = rSeq a l γ i + a⁻¹ * (l - γ (rSeq a l γ i)) := rfl

section ReflectionSequences

variable {a l : ℝ} {γ : ℝ → ℝ}

private lemma rSeq_lSeq_nonneg (h : IsCurvilinearHalfStrip a l γ) :
    ∀ i : ℕ, 0 ≤ rSeq a l γ i ∧ 0 ≤ lSeq a l γ i
  | 0 => ⟨le_rfl, le_rfl⟩
  | i + 1 => by
    obtain ⟨hr, hl⟩ := rSeq_lSeq_nonneg h i
    have hpos : (l + a * lSeq a l γ i) ∈ Ici 0 :=
      add_nonneg h.l_pos.le (mul_nonneg h.a_pos.le hl)
    refine ⟨phiPlus_nonneg h hpos, ?_⟩
    rw [lSeq_succ]
    exact add_nonneg hr
      (mul_nonneg (inv_nonneg.mpr h.a_pos.le) (sub_nonneg.mpr (h.gamma_lt_l _ hr).le))

/-- Nonnegativity $0 \le r_i$ for all $i \in \mathbb{N}$. -/
theorem rSeq_nonneg (h : IsCurvilinearHalfStrip a l γ) (i : ℕ) : 0 ≤ rSeq a l γ i :=
  (rSeq_lSeq_nonneg h i).1

/-- Nonnegativity $0 \le l_i$ for all $i \in \mathbb{N}$. -/
theorem lSeq_nonneg (h : IsCurvilinearHalfStrip a l γ) (i : ℕ) : 0 ≤ lSeq a l γ i :=
  (rSeq_lSeq_nonneg h i).2

/-- Backward characteristic identity $l - a l_{i+1} = \gamma_-(r_i)$. -/
theorem l_sub_a_mul_lSeq_succ (h : IsCurvilinearHalfStrip a l γ) (i : ℕ) :
    l - a * lSeq a l γ (i + 1) = gammaMinus a γ (rSeq a l γ i) := by
  rw [lSeq_succ, gammaMinus_apply]
  have ha : a ≠ 0 := h.a_pos.ne'
  field_simp [ha]; ring

/-- Reflected knot identity $2l - (l + a l_{i+1}) = \gamma_-(r_i)$. -/
theorem two_mul_l_sub_l_add_a_mul_lSeq_succ (h : IsCurvilinearHalfStrip a l γ) (i : ℕ) :
    2 * l - (l + a * lSeq a l γ (i + 1)) = gammaMinus a γ (rSeq a l γ i) := by
  linarith [l_sub_a_mul_lSeq_succ h i]

/-- Forward characteristic identity $\gamma_+(r_{i+1}) = l + a l_i$. -/
theorem gammaPlus_rSeq_succ (h : IsCurvilinearHalfStrip a l γ) (i : ℕ) :
    gammaPlus a γ (rSeq a l γ (i + 1)) = l + a * lSeq a l γ i := by
  rw [rSeq_succ]
  exact gammaPlus_phiPlus h (add_nonneg h.l_pos.le (mul_nonneg h.a_pos.le (lSeq_nonneg h i)))

/-- Strict inequality $r_i < l_{i+1}$ for all $i \in \mathbb{N}$. -/
theorem rSeq_lt_lSeq_succ (h : IsCurvilinearHalfStrip a l γ) (i : ℕ) :
    rSeq a l γ i < lSeq a l γ (i + 1) := by
  rw [lSeq_succ]
  have hpos : 0 < a⁻¹ * (l - γ (rSeq a l γ i)) :=
    mul_pos (inv_pos.mpr h.a_pos) (sub_pos.mpr (h.gamma_lt_l _ (rSeq_nonneg h i)))
  linarith

/-- Strict inequality $l_i < r_{i+1}$ for all $i \in \mathbb{N}$. -/
theorem lSeq_lt_rSeq_succ (h : IsCurvilinearHalfStrip a l γ) (i : ℕ) :
    lSeq a l γ i < rSeq a l γ (i + 1) := by
  have hgp := gammaPlus_rSeq_succ h i
  rw [gammaPlus_apply] at hgp
  have hlt : γ (rSeq a l γ (i + 1)) < l := h.gamma_lt_l _ (rSeq_nonneg h (i + 1))
  exact lt_of_mul_lt_mul_left (by linarith : a * lSeq a l γ i < a * rSeq a l γ (i + 1)) h.a_pos.le

/-- Positivity $0 < r_i$ for $i > 0$. -/
theorem rSeq_pos_of_pos (h : IsCurvilinearHalfStrip a l γ) {i : ℕ} (hi : 0 < i) :
    0 < rSeq a l γ i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  exact (lSeq_nonneg h k).trans_lt (lSeq_lt_rSeq_succ h k)

/-- Positivity $0 < l_i$ for $i > 0$. -/
theorem lSeq_pos_of_pos (h : IsCurvilinearHalfStrip a l γ) {i : ℕ} (hi : 0 < i) :
    0 < lSeq a l γ i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  exact (rSeq_nonneg h k).trans_lt (rSeq_lt_lSeq_succ h k)

private lemma rSeq_lt_succ_and_lSeq_lt_succ (h : IsCurvilinearHalfStrip a l γ) :
    ∀ i : ℕ, rSeq a l γ i < rSeq a l γ (i + 1) ∧ lSeq a l γ i < lSeq a l γ (i + 1)
  | 0 => ⟨by simpa using lSeq_lt_rSeq_succ h 0, by simpa using rSeq_lt_lSeq_succ h 0⟩
  | i + 1 => by
    obtain ⟨hr, hl⟩ := rSeq_lt_succ_and_lSeq_lt_succ h i
    refine ⟨?_, ?_⟩
    · rw [rSeq_succ, rSeq_succ]
      exact strictMonoOn_phiPlus h
        (add_nonneg h.l_pos.le (mul_nonneg h.a_pos.le (lSeq_nonneg h i)))
        (add_nonneg h.l_pos.le (mul_nonneg h.a_pos.le (lSeq_nonneg h (i + 1))))
        (by nlinarith [h.a_pos])
    · have hgm := strictAntiOn_gammaMinus h (rSeq_nonneg h i) (rSeq_nonneg h (i + 1)) hr
      have h1 := l_sub_a_mul_lSeq_succ h i
      have h2 := l_sub_a_mul_lSeq_succ h (i + 1)
      exact lt_of_mul_lt_mul_left (by linarith : a * lSeq a l γ (i + 1) < a * lSeq a l γ (i + 2))
        h.a_pos.le

/-- Strict monotonicity of the left-boundary reflection sequence $r_i$. -/
theorem strictMono_rSeq (h : IsCurvilinearHalfStrip a l γ) : StrictMono (rSeq a l γ) :=
  strictMono_nat_of_lt_succ fun i ↦ (rSeq_lt_succ_and_lSeq_lt_succ h i).1

/-- Strict monotonicity of the right-boundary reflection sequence $l_i$. -/
theorem strictMono_lSeq (h : IsCurvilinearHalfStrip a l γ) : StrictMono (lSeq a l γ) :=
  strictMono_nat_of_lt_succ fun i ↦ (rSeq_lt_succ_and_lSeq_lt_succ h i).2

/-- Divergence $r_i \to +\infty$ as $i \to \infty$. -/
theorem tendsto_rSeq_atTop (h : IsCurvilinearHalfStrip a l γ) :
    Tendsto (rSeq a l γ) atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone (strictMono_rSeq h).monotone fun B ↦ ?_
  by_contra hnot
  have hbdd : BddAbove (range (rSeq a l γ)) :=
    ⟨B, by rintro _ ⟨i, rfl⟩; exact le_of_not_ge fun hle ↦ hnot ⟨i, hle⟩⟩
  let R : ℝ := ⨆ i, rSeq a l γ i
  have hlim_r : Tendsto (rSeq a l γ) atTop (𝓝 R) :=
    tendsto_atTop_ciSup (strictMono_rSeq h).monotone hbdd
  have hR_nonneg : 0 ≤ R := ge_of_tendsto' hlim_r fun i ↦ rSeq_nonneg h i
  have hγ_lim : Tendsto (fun i ↦ γ (rSeq a l γ i)) atTop (𝓝 (γ R)) :=
    (h.continuousOn_gamma R hR_nonneg).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hlim_r, Eventually.of_forall fun i ↦ rSeq_nonneg h i⟩)
  have hl_succ_lim : Tendsto (fun i ↦ lSeq a l γ (i + 1)) atTop (𝓝 (R + a⁻¹ * (l - γ R))) := by
    simp only [lSeq_succ]
    exact hlim_r.add (tendsto_const_nhds.mul (tendsto_const_nhds.sub hγ_lim))
  have hl_lim : Tendsto (lSeq a l γ) atTop (𝓝 (R + a⁻¹ * (l - γ R))) :=
    (tendsto_add_atTop_iff_nat 1).mp hl_succ_lim
  have hgp_lim1 : Tendsto (fun i ↦ gammaPlus a γ (rSeq a l γ (i + 1))) atTop
      (𝓝 (gammaPlus a γ R)) := by
    have hr_succ : Tendsto (fun i ↦ rSeq a l γ (i + 1)) atTop (𝓝 R) :=
      (tendsto_add_atTop_iff_nat 1).mpr hlim_r
    exact (continuousOn_gammaPlus h R hR_nonneg).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hr_succ, Eventually.of_forall fun i ↦ rSeq_nonneg h (i + 1)⟩)
  have hgp_lim2 : Tendsto (fun i ↦ gammaPlus a γ (rSeq a l γ (i + 1))) atTop
      (𝓝 (l + a * (R + a⁻¹ * (l - γ R)))) := by
    simp only [gammaPlus_rSeq_succ h]
    exact tendsto_const_nhds.add (tendsto_const_nhds.mul hl_lim)
  have heq := tendsto_nhds_unique hgp_lim1 hgp_lim2
  rw [gammaPlus_apply] at heq
  have ha : a ≠ 0 := h.a_pos.ne'
  have hm : a * (R + a⁻¹ * (l - γ R)) = a * R + (l - γ R) := by
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  rw [hm] at heq
  exact h.gamma_ne_l R hR_nonneg (by linarith)

/-- Divergence $l_i \to +\infty$ as $i \to \infty$. -/
theorem tendsto_lSeq_atTop (h : IsCurvilinearHalfStrip a l γ) :
    Tendsto (lSeq a l γ) atTop atTop := by
  have hl_succ : Tendsto (fun i ↦ lSeq a l γ (i + 1)) atTop atTop :=
    tendsto_atTop_mono (fun i ↦ (rSeq_lt_lSeq_succ h i).le) (tendsto_rSeq_atTop h)
  exact (tendsto_add_atTop_iff_nat 1).mp hl_succ

/-- Divergence $\gamma_-(r_i) \to -\infty$ as $i \to \infty$. -/
theorem tendsto_gammaMinus_rSeq_atBot (h : IsCurvilinearHalfStrip a l γ) :
    Tendsto (fun i ↦ gammaMinus a γ (rSeq a l γ i)) atTop atBot :=
  h.tendsto_gammaMinus.comp (tendsto_rSeq_atTop h)

end ReflectionSequences

/-! ### 2. Unified Knot Sequences `knotG` and `knotP` and Characteristic Intervals -/

/-- Decreasing backward-characteristic knot sequence: $\mathrm{knotG}_0 = l$,
$\mathrm{knotG}_{i+1} = \gamma_-(r_i)$. -/
noncomputable def knotG (a l : ℝ) (γ : ℝ → ℝ) : ℕ → ℝ
  | 0 => l
  | i + 1 => gammaMinus a γ (rSeq a l γ i)

/-- Increasing forward-characteristic knot sequence: $\mathrm{knotP}_0 = 0$,
$\mathrm{knotP}_{j+1} = l + a l_j$. -/
noncomputable def knotP (a l : ℝ) (γ : ℝ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => l + a * lSeq a l γ j

/-- $i$-th backward-characteristic interval $[\mathrm{knotG}_{i+1}, \mathrm{knotG}_i]$. -/
noncomputable def charIntervalG (a l : ℝ) (γ : ℝ → ℝ) (i : ℕ) : Set ℝ :=
  Icc (knotG a l γ (i + 1)) (knotG a l γ i)

/-- $j$-th forward-characteristic interval $[\mathrm{knotP}_j, \mathrm{knotP}_{j+1}]$. -/
noncomputable def charIntervalP (a l : ℝ) (γ : ℝ → ℝ) (j : ℕ) : Set ℝ :=
  Icc (knotP a l γ j) (knotP a l γ (j + 1))

/-- Definitional unfolding of `WaveCurvilinear.charIntervalG`. -/
theorem charIntervalG_def (a l : ℝ) (γ : ℝ → ℝ) (i : ℕ) :
    charIntervalG a l γ i = Icc (knotG a l γ (i + 1)) (knotG a l γ i) := rfl

/-- Definitional unfolding of `WaveCurvilinear.charIntervalP`. -/
theorem charIntervalP_def (a l : ℝ) (γ : ℝ → ℝ) (j : ℕ) :
    charIntervalP a l γ j = Icc (knotP a l γ j) (knotP a l γ (j + 1)) := rfl

@[simp, grind =]
theorem knotG_zero (a l : ℝ) (γ : ℝ → ℝ) : knotG a l γ 0 = l := rfl

@[simp, grind =]
theorem knotG_succ (a l : ℝ) (γ : ℝ → ℝ) (i : ℕ) :
    knotG a l γ (i + 1) = gammaMinus a γ (rSeq a l γ i) := rfl

@[simp, grind =]
theorem knotP_zero (a l : ℝ) (γ : ℝ → ℝ) : knotP a l γ 0 = 0 := rfl

@[simp, grind =]
theorem knotP_succ (a l : ℝ) (γ : ℝ → ℝ) (j : ℕ) :
    knotP a l γ (j + 1) = l + a * lSeq a l γ j := rfl

section KnotSequences

variable {a l : ℝ} {γ : ℝ → ℝ}

/-- Under `IsCurvilinearHalfStrip`, $\mathrm{knotG}_1 = \gamma_-(0) = 0$. -/
theorem knotG_one (h : IsCurvilinearHalfStrip a l γ) : knotG a l γ 1 = 0 := by
  rw [knotG_succ, rSeq_zero, gammaMinus_zero h]

/-- First positive knot $\mathrm{knotP}_1 = l + a \cdot 0 = l$. -/
theorem knotP_one (a l : ℝ) (γ : ℝ → ℝ) : knotP a l γ 1 = l := by simp

/-- Universal left-reflection identity $\mathrm{knotP}_i = \gamma_+(r_i)$ for all
$i \in \mathbb{N}$. -/
theorem knotP_eq_gammaPlus_rSeq (h : IsCurvilinearHalfStrip a l γ) :
    ∀ i : ℕ, knotP a l γ i = gammaPlus a γ (rSeq a l γ i)
  | 0 => by rw [knotP_zero, rSeq_zero, gammaPlus_zero h]
  | i + 1 => (gammaPlus_rSeq_succ h i).symm

/-- Universal right-reflection identity $2l - \mathrm{knotP}_{j+1} = \mathrm{knotG}_j$ for all
$j \in \mathbb{N}$. -/
theorem two_mul_l_sub_knotP_succ (h : IsCurvilinearHalfStrip a l γ) :
    ∀ j : ℕ, 2 * l - knotP a l γ (j + 1) = knotG a l γ j
  | 0 => by simp; ring
  | j + 1 => two_mul_l_sub_l_add_a_mul_lSeq_succ h j

/-- Right-boundary backward-characteristic knot identity $l - a l_{j+1} = \mathrm{knotG}_{j+1}$. -/
theorem l_sub_a_mul_lSeq_eq_knotG (h : IsCurvilinearHalfStrip a l γ) (j : ℕ) :
    l - a * lSeq a l γ (j + 1) = knotG a l γ (j + 1) :=
  l_sub_a_mul_lSeq_succ h j

/-- Strict inequality $\mathrm{knotG}_{i+1} < \mathrm{knotG}_i$ for all $i \in \mathbb{N}$. -/
theorem knotG_succ_lt (h : IsCurvilinearHalfStrip a l γ) :
    ∀ i : ℕ, knotG a l γ (i + 1) < knotG a l γ i
  | 0 => by rw [knotG_one h, knotG_zero]; exact h.l_pos
  | i + 1 => strictAntiOn_gammaMinus h (rSeq_nonneg h i) (rSeq_nonneg h (i + 1))
      (strictMono_rSeq h (Nat.lt_succ_self i))

/-- Strict inequality $\mathrm{knotP}_j < \mathrm{knotP}_{j+1}$ for all $j \in \mathbb{N}$. -/
theorem knotP_lt_succ (h : IsCurvilinearHalfStrip a l γ) (j : ℕ) :
    knotP a l γ j < knotP a l γ (j + 1) := by
  rw [knotP_eq_gammaPlus_rSeq h j, knotP_eq_gammaPlus_rSeq h (j + 1)]
  exact strictMonoOn_gammaPlus h (rSeq_nonneg h j) (rSeq_nonneg h (j + 1))
    (strictMono_rSeq h (Nat.lt_succ_self j))

/-- Strict antitonicity of `knotG`. -/
theorem strictAnti_knotG (h : IsCurvilinearHalfStrip a l γ) : StrictAnti (knotG a l γ) :=
  strictAnti_nat_of_succ_lt (knotG_succ_lt h)

/-- Divergence $\mathrm{knotG}_i \to -\infty$ as $i \to \infty$. -/
theorem tendsto_knotG_atBot (h : IsCurvilinearHalfStrip a l γ) :
    Tendsto (knotG a l γ) atTop atBot :=
  (tendsto_add_atTop_iff_nat 1).mp (tendsto_gammaMinus_rSeq_atBot h)

/-- Strict monotonicity of `knotP`. -/
theorem strictMono_knotP (h : IsCurvilinearHalfStrip a l γ) : StrictMono (knotP a l γ) :=
  strictMono_nat_of_lt_succ (knotP_lt_succ h)

/-- Divergence $\mathrm{knotP}_j \to +\infty$ as $j \to \infty$. -/
theorem tendsto_knotP_atTop (h : IsCurvilinearHalfStrip a l γ) :
    Tendsto (knotP a l γ) atTop atTop := by
  have heq : knotP a l γ = fun j ↦ gammaPlus a γ (rSeq a l γ j) :=
    funext (knotP_eq_gammaPlus_rSeq h)
  rw [heq]
  exact h.tendsto_gammaPlus.comp (tendsto_rSeq_atTop h)

/-- Base interval `charIntervalG a l γ 0 = [0, l]`. -/
theorem charIntervalG_zero (h : IsCurvilinearHalfStrip a l γ) :
    charIntervalG a l γ 0 = Icc 0 l := by
  rw [charIntervalG_def, knotG_one h, knotG_zero]

/-- Shifted interval `charIntervalG a l γ (i + 1) = [\gamma_-(r_{i+1}), \gamma_-(r_i)]`. -/
theorem charIntervalG_succ (a l : ℝ) (γ : ℝ → ℝ) (i : ℕ) :
    charIntervalG a l γ (i + 1) =
      Icc (gammaMinus a γ (rSeq a l γ (i + 1))) (gammaMinus a γ (rSeq a l γ i)) := rfl

/-- Base interval `charIntervalP a l γ 0 = [0, l]`. -/
theorem charIntervalP_zero (a l : ℝ) (γ : ℝ → ℝ) :
    charIntervalP a l γ 0 = Icc 0 l := by
  rw [charIntervalP_def, knotP_zero, knotP_one]

/-- Shifted interval `charIntervalP a l γ (j + 1) = [l + a l_j, l + a l_{j+1}]`. -/
theorem charIntervalP_succ (a l : ℝ) (γ : ℝ → ℝ) (j : ℕ) :
    charIntervalP a l γ (j + 1) =
      Icc (l + a * lSeq a l γ j) (l + a * lSeq a l γ (j + 1)) := rfl

/-- Nonpositivity $\mathrm{knotG}_{i+1} \le 0$ for all $i \in \mathbb{N}$. -/
theorem knotG_succ_nonpos (h : IsCurvilinearHalfStrip a l γ) (i : ℕ) :
    knotG a l γ (i + 1) ≤ 0 :=
  gammaMinus_nonpos h (rSeq_nonneg h i)

/-- Nonnegativity $0 \le \mathrm{knotP}_j$ for all $j \in \mathbb{N}$. -/
theorem knotP_nonneg (h : IsCurvilinearHalfStrip a l γ) (j : ℕ) :
    0 ≤ knotP a l γ j := by
  rw [← knotP_zero a l γ]
  exact (strictMono_knotP h).monotone (Nat.zero_le j)

/-- Unique differentiability on `charIntervalG a l γ i`. -/
theorem uniqueDiffOn_charIntervalG (h : IsCurvilinearHalfStrip a l γ) (i : ℕ) :
    UniqueDiffOn ℝ (charIntervalG a l γ i) :=
  uniqueDiffOn_Icc (knotG_succ_lt h i)

/-- Unique differentiability on `charIntervalP a l γ j`. -/
theorem uniqueDiffOn_charIntervalP (h : IsCurvilinearHalfStrip a l γ) (j : ℕ) :
    UniqueDiffOn ℝ (charIntervalP a l γ j) :=
  uniqueDiffOn_Icc (knotP_lt_succ h j)

/-- The intervals `charIntervalG a l γ i` exhaust $(-\infty, l]$. -/
theorem iUnion_charIntervalG (h : IsCurvilinearHalfStrip a l γ) :
    (⋃ i : ℕ, charIntervalG a l γ i) = Iic l := by
  refine Subset.antisymm (iUnion_subset fun i _ hx ↦
    hx.2.trans (by simpa using (strictAnti_knotG h).antitone (Nat.zero_le i))) fun x hx ↦ ?_
  have hex : ∃ m : ℕ, knotG a l γ (m + 1) ≤ x := by
    obtain ⟨N, hN⟩ := (tendsto_atBot.mp (tendsto_knotG_atBot h) x).exists
    exact ⟨N, (strictAnti_knotG h (Nat.lt_succ_self N)).le.trans hN⟩
  have hm_spec : knotG a l γ (Nat.find hex + 1) ≤ x := Nat.find_spec hex
  rcases hm : Nat.find hex with _ | k
  · rw [hm] at hm_spec; exact mem_iUnion.mpr ⟨0, hm_spec, hx⟩
  · have hlt_m : k < Nat.find hex := hm ▸ Nat.lt_succ_self k
    have hupper : x < knotG a l γ (k + 1) := not_le.mp (Nat.find_min hex hlt_m)
    rw [hm] at hm_spec
    exact mem_iUnion.mpr ⟨k + 1, hm_spec, hupper.le⟩

/-- The intervals `charIntervalP a l γ j` exhaust $[0, \infty)$. -/
theorem iUnion_charIntervalP (h : IsCurvilinearHalfStrip a l γ) :
    (⋃ j : ℕ, charIntervalP a l γ j) = Ici 0 := by
  refine Subset.antisymm (iUnion_subset fun j _ hx ↦ (knotP_nonneg h j).trans hx.1) fun x hx ↦ ?_
  have hex : ∃ m : ℕ, x ≤ knotP a l γ (m + 1) := by
    obtain ⟨N, hN⟩ := (tendsto_atTop.mp (tendsto_knotP_atTop h) x).exists
    exact ⟨N, hN.trans (strictMono_knotP h (Nat.lt_succ_self N)).le⟩
  have hm_spec : x ≤ knotP a l γ (Nat.find hex + 1) := Nat.find_spec hex
  rcases hm : Nat.find hex with _ | k
  · rw [hm] at hm_spec; exact mem_iUnion.mpr ⟨0, hx, hm_spec⟩
  · have hlt_m : k < Nat.find hex := hm ▸ Nat.lt_succ_self k
    have hlower : knotP a l γ (k + 1) < x := not_le.mp (Nat.find_min hex hlt_m)
    rw [hm] at hm_spec
    exact mem_iUnion.mpr ⟨k + 1, hlower.le, hm_spec⟩

/-! #### Boundary reflection mapping properties -/

/-- Every point of `charIntervalG a l γ (i + 1)` is nonpositive ($\le 0$). -/
theorem nonpos_of_mem_charIntervalG_succ (h : IsCurvilinearHalfStrip a l γ) {i : ℕ} {z : ℝ}
    (hz : z ∈ charIntervalG a l γ (i + 1)) : z ∈ Iic 0 :=
  hz.2.trans (knotG_succ_nonpos h i)

/-- $\Phi_-$ maps `charIntervalG a l γ (i + 1)` into $[r_i, r_{i+1}]$. -/
theorem phiMinus_mem_Icc_rSeq (h : IsCurvilinearHalfStrip a l γ) {i : ℕ} {z : ℝ}
    (hz : z ∈ charIntervalG a l γ (i + 1)) :
    phiMinus a γ z ∈ Icc (rSeq a l γ i) (rSeq a l γ (i + 1)) := by
  have hz0 : z ∈ Iic 0 := nonpos_of_mem_charIntervalG_succ h hz
  have hanti := (strictAntiOn_phiMinus h).antitoneOn
  refine ⟨?_, ?_⟩
  · have h1 := hanti hz0 (knotG_succ_nonpos h i) hz.2
    rwa [knotG_succ, phiMinus_gammaMinus h (rSeq_nonneg h i)] at h1
  · have h2 := hanti (knotG_succ_nonpos h (i + 1)) hz0 hz.1
    rwa [knotG_succ, phiMinus_gammaMinus h (rSeq_nonneg h (i + 1))] at h2

/-- $\gamma_+ \circ \Phi_-$ maps `charIntervalG a l γ (i + 1)` into `charIntervalP a l γ i`. -/
theorem gammaPlus_phiMinus_mem_charIntervalP (h : IsCurvilinearHalfStrip a l γ) {i : ℕ} {z : ℝ}
    (hz : z ∈ charIntervalG a l γ (i + 1)) :
    gammaPlus a γ (phiMinus a γ z) ∈ charIntervalP a l γ i := by
  have ht := phiMinus_mem_Icc_rSeq h hz
  have hmono := (strictMonoOn_gammaPlus h).monotoneOn
  rw [charIntervalP_def, knotP_eq_gammaPlus_rSeq h i, knotP_eq_gammaPlus_rSeq h (i + 1)]
  exact ⟨hmono (rSeq_nonneg h i) ((rSeq_nonneg h i).trans ht.1) ht.1,
    hmono ((rSeq_nonneg h i).trans ht.1) (rSeq_nonneg h (i + 1)) ht.2⟩

/-- For $z \in \mathrm{charIntervalP}\,a\,l\,\gamma\,(j + 1)$, $(z - l)/a \in [l_j, l_{j+1}]$. -/
theorem sub_l_div_a_mem_Icc_lSeq (h : IsCurvilinearHalfStrip a l γ) {j : ℕ} {z : ℝ}
    (hz : z ∈ charIntervalP a l γ (j + 1)) :
    (z - l) / a ∈ Icc (lSeq a l γ j) (lSeq a l γ (j + 1)) := by
  rw [charIntervalP_succ] at hz
  refine ⟨(le_div_iff₀ h.a_pos).mpr (by linarith [hz.1]),
    (div_le_iff₀ h.a_pos).mpr (by linarith [hz.2])⟩

/-- Reflection $z \mapsto 2l - z$ maps `charIntervalP` at $j + 1$ into `charIntervalG` at $j$. -/
theorem two_mul_l_sub_mem_charIntervalG (h : IsCurvilinearHalfStrip a l γ) {j : ℕ} {z : ℝ}
    (hz : z ∈ charIntervalP a l γ (j + 1)) :
    2 * l - z ∈ charIntervalG a l γ j := by
  rw [charIntervalG_def]
  have h1 := two_mul_l_sub_knotP_succ h j
  have h2 := two_mul_l_sub_knotP_succ h (j + 1)
  exact ⟨by linarith [hz.2], by linarith [hz.1]⟩

end KnotSequences

/-! ### 3. Domain Partition $Q^{(i, j)}$, Interior Cells, and Closed Cells -/

/-- Partition cell $Q^{(i, j)}$ of the open curvilinear half-strip $Q$ (Section 3, Eq. (10)). -/
noncomputable def partCell (a l : ℝ) (γ : ℝ → ℝ) (i j : ℕ) : Set (ℝ × ℝ) :=
  openStrip l γ ∩
    { p | p.2 - a * p.1 ∈ charIntervalG a l γ i ∧ p.2 + a * p.1 ∈ charIntervalP a l γ j }

/-- Open interior cell $\mathrm{int}(Q^{(i, j)})$ with strict characteristic bounds. -/
noncomputable def interiorCell (a l : ℝ) (γ : ℝ → ℝ) (i j : ℕ) : Set (ℝ × ℝ) :=
  openStrip l γ ∩
    { p | p.2 - a * p.1 ∈ Ioo (knotG a l γ (i + 1)) (knotG a l γ i) ∧
          p.2 + a * p.1 ∈ Ioo (knotP a l γ j) (knotP a l γ (j + 1)) }

/-- Closed partition cell $\overline{Q^{(i, j)}}$ inside `closedStrip l γ`. -/
noncomputable def closedCell (a l : ℝ) (γ : ℝ → ℝ) (i j : ℕ) : Set (ℝ × ℝ) :=
  closedStrip l γ ∩
    { p | p.2 - a * p.1 ∈ charIntervalG a l γ i ∧ p.2 + a * p.1 ∈ charIntervalP a l γ j }

/-- Definitional unfolding of `WaveCurvilinear.partCell`. -/
theorem partCell_def (a l : ℝ) (γ : ℝ → ℝ) (i j : ℕ) :
    partCell a l γ i j = openStrip l γ ∩
      { p | p.2 - a * p.1 ∈ charIntervalG a l γ i ∧ p.2 + a * p.1 ∈ charIntervalP a l γ j } := rfl

/-- Definitional unfolding of `WaveCurvilinear.interiorCell`. -/
theorem interiorCell_def (a l : ℝ) (γ : ℝ → ℝ) (i j : ℕ) :
    interiorCell a l γ i j = openStrip l γ ∩
      { p | p.2 - a * p.1 ∈ Ioo (knotG a l γ (i + 1)) (knotG a l γ i) ∧
            p.2 + a * p.1 ∈ Ioo (knotP a l γ j) (knotP a l γ (j + 1)) } := rfl

/-- Definitional unfolding of `WaveCurvilinear.closedCell`. -/
theorem closedCell_def (a l : ℝ) (γ : ℝ → ℝ) (i j : ℕ) :
    closedCell a l γ i j = closedStrip l γ ∩
      { p | p.2 - a * p.1 ∈ charIntervalG a l γ i ∧ p.2 + a * p.1 ∈ charIntervalP a l γ j } := rfl

section PartitionCells

variable {a l : ℝ} {γ : ℝ → ℝ}

/-- Every interior cell is contained in its corresponding partition cell. -/
theorem interiorCell_subset_partCell {i j : ℕ} :
    interiorCell a l γ i j ⊆ partCell a l γ i j :=
  fun _ hp ↦ ⟨hp.1, Ioo_subset_Icc_self hp.2.1, Ioo_subset_Icc_self hp.2.2⟩

/-- Every partition cell is contained in its corresponding closed cell. -/
theorem partCell_subset_closedCell {i j : ℕ} :
    partCell a l γ i j ⊆ closedCell a l γ i j :=
  fun _ hp ↦ ⟨openStrip_subset_closedStrip hp.1, hp.2⟩

/-- Every interior cell is contained in its corresponding closed cell. -/
theorem interiorCell_subset_closedCell {i j : ℕ} :
    interiorCell a l γ i j ⊆ closedCell a l γ i j :=
  interiorCell_subset_partCell.trans partCell_subset_closedCell

/-- Openness of `interiorCell a l γ i j` in $\mathbb{R}^2$. -/
theorem isOpen_interiorCell (h : IsCurvilinearHalfStrip a l γ) (i j : ℕ) :
    IsOpen (interiorCell a l γ i j) := by
  have hc1 : Continuous (fun p : ℝ × ℝ ↦ p.2 - a * p.1) := by fun_prop
  have hc2 : Continuous (fun p : ℝ × ℝ ↦ p.2 + a * p.1) := by fun_prop
  exact h.isOpen_openStrip.inter ((isOpen_Ioo.preimage hc1).inter (isOpen_Ioo.preimage hc2))

/-- Closedness of `closedCell a l γ i j` in $\mathbb{R}^2$. -/
theorem isClosed_closedCell (h : IsCurvilinearHalfStrip a l γ) (i j : ℕ) :
    IsClosed (closedCell a l γ i j) := by
  have hc1 : Continuous (fun p : ℝ × ℝ ↦ p.2 - a * p.1) := by fun_prop
  have hc2 : Continuous (fun p : ℝ × ℝ ↦ p.2 + a * p.1) := by fun_prop
  exact h.isClosed_closedStrip.inter ((isClosed_Icc.preimage hc1).inter (isClosed_Icc.preimage hc2))

private lemma tridiag_nat_cases {i j : ℕ} (hij : |(i : ℤ) - (j : ℤ)| ≤ 1) :
    (i = 0 ∧ j = 0) ∨ (∃ k, i = k + 1 ∧ j = k + 1) ∨ j = i + 1 ∨ i = j + 1 := by
  have h1 := abs_le.mp hij
  rcases eq_or_ne i j with rfl | hne
  · cases i with
    | zero => exact Or.inl ⟨rfl, rfl⟩
    | succ k => exact Or.inr (Or.inl ⟨k, rfl, rfl⟩)
  · omega

/-! #### Off-tridiagonal vanishing and covering -/

/-- Off-tridiagonal partition cells $Q^{(i, j)}$ with $|i - j| > 1$ are empty. -/
theorem partCell_eq_empty_of_abs_sub_gt_one (h : IsCurvilinearHalfStrip a l γ) {i j : ℕ}
    (hij : 1 < |(i : ℤ) - (j : ℤ)|) :
    partCell a l γ i j = ∅ := by
  ext p; simp only [mem_empty_iff_false, iff_false]
  rintro ⟨hpQ, hpG, hpP⟩
  have habs := lt_abs.mp hij
  rcases lt_or_gt_of_ne (by omega : i ≠ j) with hlt | hgt
  · have hij2 : i + 2 ≤ j := by omega
    have hP_lo : knotP a l γ (i + 2) ≤ p.2 + a * p.1 :=
      ((strictMono_knotP h).monotone hij2).trans hpP.1
    have hsum := two_mul_l_sub_knotP_succ h (i + 1)
    linarith [hpQ.2.2, hpG.1]
  · have hji2 : j + 2 ≤ i := by omega
    have hG_hi2 : p.2 - a * p.1 ≤ knotG a l γ (j + 2) :=
      hpG.2.trans ((strictAnti_knotG h).antitone hji2)
    have hgm : gammaMinus a γ p.1 < p.2 - a * p.1 := by
      rw [gammaMinus_apply]; linarith [hpQ.2.1]
    have hlt_r1 : rSeq a l γ (j + 1) < p.1 := by
      have hanti := (strictAntiOn_gammaMinus h).lt_iff_gt hpQ.1.le (rSeq_nonneg h (j + 1))
      exact hanti.mp (hgm.trans_le hG_hi2)
    have hgp : knotP a l γ (j + 1) < p.2 + a * p.1 := by
      rw [knotP_eq_gammaPlus_rSeq h (j + 1)]
      have hmono := strictMonoOn_gammaPlus h (rSeq_nonneg h (j + 1)) hpQ.1.le hlt_r1
      simp only [gammaPlus_apply] at hmono ⊢
      linarith [hpQ.2.1]
    exact not_le_of_gt hgp hpP.2

/-- Off-tridiagonal interior cells with $|i - j| > 1$ are empty. -/
theorem interiorCell_eq_empty_of_abs_sub_gt_one (h : IsCurvilinearHalfStrip a l γ) {i j : ℕ}
    (hij : 1 < |(i : ℤ) - (j : ℤ)|) :
    interiorCell a l γ i j = ∅ :=
  eq_empty_of_subset interiorCell_subset_partCell (partCell_eq_empty_of_abs_sub_gt_one h hij)

/-- Closed cells with $|i - j| > 2$ are empty. -/
theorem closedCell_eq_empty_of_abs_sub_gt_two (h : IsCurvilinearHalfStrip a l γ) {i j : ℕ}
    (hij : i + 2 < j ∨ j + 2 < i) :
    closedCell a l γ i j = ∅ := by
  ext p; simp only [mem_empty_iff_false, iff_false]
  rintro ⟨hpQ, hpG, hpP⟩
  rcases hij with hij3 | hji3
  · have hP_lo : knotP a l γ (i + 3) ≤ p.2 + a * p.1 :=
      ((strictMono_knotP h).monotone hij3).trans hpP.1
    have hltP : knotP a l γ (i + 2) < knotP a l γ (i + 3) := knotP_lt_succ h (i + 2)
    have hsum := two_mul_l_sub_knotP_succ h (i + 1)
    linarith [hpQ.2.2, hpG.1]
  · have hG_hi : p.2 - a * p.1 < knotG a l γ (j + 2) := hpG.2.trans_lt (strictAnti_knotG h hji3)
    have hgm : gammaMinus a γ p.1 ≤ p.2 - a * p.1 := by
      rw [gammaMinus_apply]; linarith [hpQ.2.1]
    have hlt_r1 : rSeq a l γ (j + 1) < p.1 := by
      have hanti := (strictAntiOn_gammaMinus h).lt_iff_gt hpQ.1 (rSeq_nonneg h (j + 1))
      exact hanti.mp (hgm.trans_lt hG_hi)
    have hgp : knotP a l γ (j + 1) < p.2 + a * p.1 := by
      rw [knotP_eq_gammaPlus_rSeq h (j + 1)]
      have hmono := strictMonoOn_gammaPlus h (rSeq_nonneg h (j + 1)) hpQ.1 hlt_r1
      simp only [gammaPlus_apply] at hmono ⊢
      linarith [hpQ.2.1]
    exact not_le_of_gt hgp hpP.2

/-- Full covering $\bigcup_{i, j} Q^{(i, j)} = Q$. -/
theorem iUnion_partCell (h : IsCurvilinearHalfStrip a l γ) :
    (⋃ (i : ℕ) (j : ℕ), partCell a l γ i j) = openStrip l γ := by
  refine Subset.antisymm (iUnion₂_subset fun _ _ _ hp ↦ hp.1) fun p hp ↦ ?_
  have hG : p.2 - a * p.1 ∈ ⋃ i, charIntervalG a l γ i := by
    rw [iUnion_charIntervalG h]
    exact x_sub_at_le_l_of_mem_closedStrip h (openStrip_subset_closedStrip hp)
  have hP : p.2 + a * p.1 ∈ ⋃ j, charIntervalP a l γ j := by
    rw [iUnion_charIntervalP h]; exact assertion_1_x_add_at_nonneg h hp
  obtain ⟨i, hi⟩ := mem_iUnion.mp hG
  obtain ⟨j, hj⟩ := mem_iUnion.mp hP
  exact mem_iUnion₂.mpr ⟨i, j, hp, hi, hj⟩

/-- Tridiagonal covering $\bigcup_{|i - j| \le 1} Q^{(i, j)} = Q$. -/
theorem iUnion_tridiag_partCell (h : IsCurvilinearHalfStrip a l γ) :
    (⋃ (i : ℕ) (j : ℕ) (_ : |(i : ℤ) - (j : ℤ)| ≤ 1), partCell a l γ i j) = openStrip l γ := by
  refine Subset.antisymm (iUnion₂_subset fun _ _ ↦ iUnion_subset fun _ _ hp ↦ hp.1) fun p hp ↦ ?_
  have hp' : p ∈ ⋃ (i : ℕ) (j : ℕ), partCell a l γ i j := by rwa [iUnion_partCell h]
  obtain ⟨i, j, hij_mem⟩ := mem_iUnion₂.mp hp'
  have hle : |(i : ℤ) - (j : ℤ)| ≤ 1 := by
    by_contra hgt
    rw [partCell_eq_empty_of_abs_sub_gt_one h (lt_of_not_ge hgt)] at hij_mem
    exact hij_mem
  exact mem_iUnion₂.mpr ⟨i, j, mem_iUnion.mpr ⟨hle, hij_mem⟩⟩

/-! #### Boundary and characteristic interface curve inclusions -/

/-- Initial segment inclusion: $(0, x) \in \overline{Q^{(0, 0)}}$ for all $x \in [0, l]$. -/
theorem init_mem_closedCell_zero_zero (h : IsCurvilinearHalfStrip a l γ) {x : ℝ}
    (hx : x ∈ Icc 0 l) :
    (0, x) ∈ closedCell a l γ 0 0 := by
  refine ⟨⟨le_rfl, ?_, hx.2⟩, ?_, ?_⟩
  · rw [h.gamma_zero]; exact hx.1
  · rw [charIntervalG_zero h]; simpa using hx
  · rw [charIntervalP_zero]; simpa using hx

/-- Left boundary curve inclusion: $(t, \gamma(t)) \in \overline{Q^{(i+1, i)}}$ for all
$t \in [r_i, r_{i+1}]$. -/
theorem leftBoundary_mem_closedCell (h : IsCurvilinearHalfStrip a l γ) (i : ℕ) {t : ℝ}
    (ht : t ∈ Icc (rSeq a l γ i) (rSeq a l γ (i + 1))) :
    (t, γ t) ∈ closedCell a l γ (i + 1) i := by
  have ht0 : t ∈ Ici 0 := (rSeq_nonneg h i).trans ht.1
  refine ⟨⟨ht0, le_rfl, (h.gamma_lt_l t ht0).le⟩, ?_, ?_⟩
  · rw [charIntervalG_succ]
    exact ⟨(strictAntiOn_gammaMinus h).antitoneOn ht0 (rSeq_nonneg h (i + 1)) ht.2,
      (strictAntiOn_gammaMinus h).antitoneOn (rSeq_nonneg h i) ht0 ht.1⟩
  · rw [charIntervalP_def, knotP_eq_gammaPlus_rSeq h i, knotP_eq_gammaPlus_rSeq h (i + 1)]
    exact ⟨(strictMonoOn_gammaPlus h).monotoneOn (rSeq_nonneg h i) ht0 ht.1,
      (strictMonoOn_gammaPlus h).monotoneOn ht0 (rSeq_nonneg h (i + 1)) ht.2⟩

/-- Right boundary line inclusion: $(t, l) \in \overline{Q^{(j, j+1)}}$ for all
$t \in [l_j, l_{j+1}]$. -/
theorem rightBoundary_mem_closedCell (h : IsCurvilinearHalfStrip a l γ) (j : ℕ) {t : ℝ}
    (ht : t ∈ Icc (lSeq a l γ j) (lSeq a l γ (j + 1))) :
    (t, l) ∈ closedCell a l γ j (j + 1) := by
  have ht0 : t ∈ Ici 0 := (lSeq_nonneg h j).trans ht.1
  have hP : l + a * t ∈ charIntervalP a l γ (j + 1) := by
    rw [charIntervalP_succ]; exact ⟨by nlinarith [h.a_pos, ht.1], by nlinarith [h.a_pos, ht.2]⟩
  refine ⟨⟨ht0, (h.gamma_lt_l t ht0).le, le_rfl⟩, ?_, hP⟩
  simpa [show 2 * l - (l + a * t) = l - a * t by ring] using two_mul_l_sub_mem_charIntervalG h hP

private lemma charMid_coords {a : ℝ} (ha : a ≠ 0) (ξ η : ℝ) :
    ((ξ + η) / 2 - a * ((η - ξ) / (2 * a)) = ξ) ∧
    ((ξ + η) / 2 + a * ((η - ξ) / (2 * a)) = η) := by
  constructor <;> (field_simp [ha]; ring)

/-- Every characteristic rectangle `charIntervalG (k + 1) ×ˢ charIntervalP (k + 1)` maps into the
diagonal closed cell $\overline{Q^{(k+1, k+1)}}$. -/
theorem charMid_mem_closedCell_diag_succ (h : IsCurvilinearHalfStrip a l γ) (k : ℕ) {ξ η : ℝ}
    (hξ : ξ ∈ charIntervalG a l γ (k + 1)) (hη : η ∈ charIntervalP a l γ (k + 1)) :
    ((η - ξ) / (2 * a), (ξ + η) / 2) ∈ closedCell a l γ (k + 1) (k + 1) := by
  have hξ0 : ξ ∈ Iic 0 := nonpos_of_mem_charIntervalG_succ h hξ
  have hη0 : η ∈ Ici 0 := (knotP_nonneg h (k + 1)).trans hη.1
  have ht0 : 0 ≤ (η - ξ) / (2 * a) :=
    div_nonneg (by linarith [show ξ ≤ 0 from hξ0, show 0 ≤ η from hη0]) (mul_pos two_pos h.a_pos).le
  have hγle : γ ((η - ξ) / (2 * a)) ≤ (ξ + η) / 2 :=
    (gamma_le_charMid_iff h hξ0 hη0).mpr ((gammaPlus_phiMinus_mem_charIntervalP h hξ).2.trans
      (le_trans (by change knotP a l γ (k + 1) ≤ knotP a l γ (k + 1); exact le_rfl) hη.1))
  have hxl : (ξ + η) / 2 ≤ l := by
    have hsum1 := two_mul_l_sub_knotP_succ h (k + 1)
    linarith [hξ.2, hη.2]
  obtain ⟨hc1, hc2⟩ := charMid_coords h.a_pos.ne' ξ η
  exact ⟨⟨ht0, hγle, hxl⟩, hc1.symm ▸ hξ, hc2.symm ▸ hη⟩

/-- Every open characteristic rectangle `Ioo (knotG (k+2)) (knotG (k+1)) ×ˢ Ioo (knotP (k+1))
(knotP (k+2))` maps into `interiorCell a l γ (k + 1) (k + 1)`. -/
theorem charMid_mem_interiorCell_diag_succ (h : IsCurvilinearHalfStrip a l γ) (k : ℕ) {ξ η : ℝ}
    (hξ : ξ ∈ Ioo (knotG a l γ (k + 2)) (knotG a l γ (k + 1)))
    (hη : η ∈ Ioo (knotP a l γ (k + 1)) (knotP a l γ (k + 2))) :
    ((η - ξ) / (2 * a), (ξ + η) / 2) ∈ interiorCell a l γ (k + 1) (k + 1) := by
  have hξc := Ioo_subset_Icc_self hξ
  have hηc := Ioo_subset_Icc_self hη
  have hξ0 : ξ ∈ Iic 0 := nonpos_of_mem_charIntervalG_succ h hξc
  have hη0 : η ∈ Ici 0 := (knotP_nonneg h (k + 1)).trans hηc.1
  have ht_pos : 0 < (η - ξ) / (2 * a) := by
    have hpos : 0 < knotP a l γ (k + 1) := by
      simpa only [knotP_zero] using (knotP_lt_succ h 0).trans_le
        ((strictMono_knotP h).monotone (Nat.succ_le_succ (Nat.zero_le k)))
    exact div_pos (by linarith [show ξ ≤ 0 from hξ0, hη.1]) (mul_pos two_pos h.a_pos)
  have hγlt : γ ((η - ξ) / (2 * a)) < (ξ + η) / 2 :=
    (gamma_lt_charMid_iff h hξ0 hη0).mpr ((gammaPlus_phiMinus_mem_charIntervalP h hξc).2.trans_lt
      (by have hlt := hη.1; exact hlt))
  have hxl : (ξ + η) / 2 < l := by
    have hsum1 := two_mul_l_sub_knotP_succ h (k + 1)
    linarith [hξ.2, hη.2]
  obtain ⟨hc1, hc2⟩ := charMid_coords h.a_pos.ne' ξ η
  exact ⟨⟨ht_pos, hγlt, hxl⟩, hc1.symm ▸ hξ, hc2.symm ▸ hη⟩

/-- Characteristic interface along $\xi = \mathrm{knotG}_{k+1}$ and
$\eta \in \mathrm{charIntervalP}_k$: lies in
$\overline{Q^{(k, k)}} \cap \overline{Q^{(k+1, k)}}$. -/
theorem charMid_mem_closedCell_inter_subdiag_P (h : IsCurvilinearHalfStrip a l γ) (k : ℕ) {η : ℝ}
    (hη : η ∈ charIntervalP a l γ k) :
    let ξ := knotG a l γ (k + 1)
    ((η - ξ) / (2 * a), (ξ + η) / 2) ∈
      closedCell a l γ k k ∩ closedCell a l γ (k + 1) k := by
  intro ξ
  have hξ0 : ξ ∈ Iic 0 := knotG_succ_nonpos h k
  have hη0 : η ∈ Ici 0 := (knotP_nonneg h k).trans hη.1
  have ht0 : 0 ≤ (η - ξ) / (2 * a) :=
    div_nonneg (by linarith [show ξ ≤ 0 from hξ0, show 0 ≤ η from hη0]) (mul_pos two_pos h.a_pos).le
  have hγle : γ ((η - ξ) / (2 * a)) ≤ (ξ + η) / 2 := by
    rw [gamma_le_charMid_iff h hξ0 hη0]
    have hpm : phiMinus a γ ξ = rSeq a l γ k := phiMinus_gammaMinus h (rSeq_nonneg h k)
    rw [hpm, ← knotP_eq_gammaPlus_rSeq h k]
    exact hη.1
  have hxl : (ξ + η) / 2 ≤ l := by
    have hsum := two_mul_l_sub_knotP_succ h k
    have hlt := knotG_succ_lt h k
    linarith [hη.2]
  obtain ⟨hc1, hc2⟩ := charMid_coords h.a_pos.ne' ξ η
  have hQ : ((η - ξ) / (2 * a), (ξ + η) / 2) ∈ closedStrip l γ := ⟨ht0, hγle, hxl⟩
  exact ⟨⟨hQ, hc1.symm ▸ ⟨le_rfl, (knotG_succ_lt h k).le⟩, hc2.symm ▸ hη⟩,
    ⟨hQ, hc1.symm ▸ ⟨(knotG_succ_lt h (k + 1)).le, le_rfl⟩, hc2.symm ▸ hη⟩⟩

/-- Characteristic interface along $\xi = \mathrm{knotG}_{k+1}$ and
$\eta \in \mathrm{charIntervalP}_{k+1}$: lies in
$\overline{Q^{(k, k+1)}} \cap \overline{Q^{(k+1, k+1)}}$. -/
theorem charMid_mem_closedCell_inter_superdiag_P (h : IsCurvilinearHalfStrip a l γ) (k : ℕ) {η : ℝ}
    (hη : η ∈ charIntervalP a l γ (k + 1)) :
    let ξ := knotG a l γ (k + 1)
    ((η - ξ) / (2 * a), (ξ + η) / 2) ∈
      closedCell a l γ k (k + 1) ∩ closedCell a l γ (k + 1) (k + 1) := by
  intro ξ
  have hdiag := charMid_mem_closedCell_diag_succ h k
    ⟨(knotG_succ_lt h (k + 1)).le, le_rfl⟩ hη
  obtain ⟨hc1, hc2⟩ := charMid_coords h.a_pos.ne' ξ η
  exact ⟨⟨hdiag.1, hc1.symm ▸ ⟨le_rfl, (knotG_succ_lt h k).le⟩, hc2.symm ▸ hη⟩, hdiag⟩

/-- Characteristic interface along $\eta = \mathrm{knotP}_{k+1}$ and
$\xi \in \mathrm{charIntervalG}_k$: lies in
$\overline{Q^{(k, k)}} \cap \overline{Q^{(k, k+1)}}$. -/
theorem charMid_mem_closedCell_inter_superdiag_G (h : IsCurvilinearHalfStrip a l γ) (k : ℕ) {ξ : ℝ}
    (hξ : ξ ∈ charIntervalG a l γ k) :
    let η := knotP a l γ (k + 1)
    ((η - ξ) / (2 * a), (ξ + η) / 2) ∈
      closedCell a l γ k k ∩ closedCell a l γ k (k + 1) := by
  intro η
  have hsum := two_mul_l_sub_knotP_succ h k
  have hxl : (ξ + η) / 2 ≤ l := by linarith [hξ.2]
  have hQ : ((η - ξ) / (2 * a), (ξ + η) / 2) ∈ closedStrip l γ := by
    cases k with
    | zero =>
      rw [charIntervalG_zero h] at hξ
      have hηl : η = l := knotP_one a l γ
      have ht0 : 0 ≤ (η - ξ) / (2 * a) :=
        div_nonneg (by linarith [hξ.2]) (mul_pos two_pos h.a_pos).le
      have hγle : γ ((η - ξ) / (2 * a)) ≤ (ξ + η) / 2 := by
        rcases eq_or_lt_of_le ht0 with h0 | hpos
        · rw [← h0, h.gamma_zero]; linarith [hξ.1, h.l_pos]
        · have hlt := gamma_lt_mul_of_pos h hpos
          have hm : a * ((η - ξ) / (2 * a)) = (η - ξ) / 2 := by field_simp [h.a_pos.ne']
          linarith [hξ.1]
      exact ⟨ht0, hγle, hxl⟩
    | succ m =>
      have hξ0 : ξ ∈ Iic 0 := nonpos_of_mem_charIntervalG_succ h hξ
      have hη0 : η ∈ Ici 0 := knotP_nonneg h (m + 2)
      have ht0 : 0 ≤ (η - ξ) / (2 * a) :=
        div_nonneg (by linarith [show ξ ≤ 0 from hξ0, show 0 ≤ η from hη0])
          (mul_pos two_pos h.a_pos).le
      have hγle : γ ((η - ξ) / (2 * a)) ≤ (ξ + η) / 2 :=
        (gamma_le_charMid_iff h hξ0 hη0).mpr
          ((gammaPlus_phiMinus_mem_charIntervalP h hξ).2.trans (knotP_lt_succ h (m + 1)).le)
      exact ⟨ht0, hγle, hxl⟩
  obtain ⟨hc1, hc2⟩ := charMid_coords h.a_pos.ne' ξ η
  exact ⟨⟨hQ, hc1.symm ▸ hξ, hc2.symm ▸ ⟨(knotP_lt_succ h k).le, le_rfl⟩⟩,
    ⟨hQ, hc1.symm ▸ hξ, hc2.symm ▸ ⟨le_rfl, (knotP_lt_succ h (k + 1)).le⟩⟩⟩

/-- Characteristic interface along $\eta = \mathrm{knotP}_{k+1}$ and
$\xi \in \mathrm{charIntervalG}_{k+1}$: lies in
$\overline{Q^{(k+1, k)}} \cap \overline{Q^{(k+1, k+1)}}$. -/
theorem charMid_mem_closedCell_inter_subdiag_G (h : IsCurvilinearHalfStrip a l γ) (k : ℕ) {ξ : ℝ}
    (hξ : ξ ∈ charIntervalG a l γ (k + 1)) :
    let η := knotP a l γ (k + 1)
    ((η - ξ) / (2 * a), (ξ + η) / 2) ∈
      closedCell a l γ (k + 1) k ∩ closedCell a l γ (k + 1) (k + 1) := by
  intro η
  have hdiag := charMid_mem_closedCell_diag_succ h k hξ ⟨le_rfl, (knotP_lt_succ h (k + 1)).le⟩
  obtain ⟨hc1, hc2⟩ := charMid_coords h.a_pos.ne' ξ η
  exact ⟨⟨hdiag.1, hc1.symm ▸ hξ, hc2.symm ▸ ⟨(knotP_lt_succ h k).le, le_rfl⟩⟩, hdiag⟩

/-- Tridiagonal closed cells cover the entire closed curvilinear half-strip $\overline{Q}$. -/
theorem iUnion_tridiag_closedCell (h : IsCurvilinearHalfStrip a l γ) :
    (⋃ (i : ℕ) (j : ℕ) (_ : |(i : ℤ) - (j : ℤ)| ≤ 1), closedCell a l γ i j) = closedStrip l γ := by
  refine Subset.antisymm (iUnion₂_subset fun _ _ ↦ iUnion_subset fun _ _ hp ↦ hp.1) fun p hp ↦ ?_
  have hG : p.2 - a * p.1 ∈ ⋃ i, charIntervalG a l γ i := by
    rw [iUnion_charIntervalG h]; exact x_sub_at_le_l_of_mem_closedStrip h hp
  have hP : p.2 + a * p.1 ∈ ⋃ j, charIntervalP a l γ j := by
    rw [iUnion_charIntervalP h]; exact x_add_at_nonneg_of_mem_closedStrip h hp
  obtain ⟨i, hi⟩ := mem_iUnion.mp hG
  obtain ⟨j, hj⟩ := mem_iUnion.mp hP
  by_cases hle : |(i : ℤ) - (j : ℤ)| ≤ 1
  · exact mem_iUnion₂.mpr ⟨i, j, mem_iUnion.mpr ⟨hle, hp, hi, hj⟩⟩
  · have hgt : 1 < |(i : ℤ) - (j : ℤ)| := lt_of_not_ge hle
    have habs := lt_abs.mp hgt
    have hnot3 : ¬(i + 2 < j ∨ j + 2 < i) := fun h3 ↦ by
      have hmem : p ∈ closedCell a l γ i j := ⟨hp, hi, hj⟩
      rw [closedCell_eq_empty_of_abs_sub_gt_two h h3] at hmem
      exact hmem
    rcases (by omega : j = i + 2 ∨ i = j + 2) with rfl | rfl
    · have hsum := two_mul_l_sub_knotP_succ h (i + 1)
      have hη_eq : p.2 + a * p.1 = knotP a l γ (i + 2) := by
        linarith [hp.2.2, hi.1, hj.1]
      have htri : |(i : ℤ) - ((i + 1 : ℕ) : ℤ)| ≤ 1 := by norm_num
      exact mem_iUnion₂.mpr ⟨i, i + 1, mem_iUnion.mpr ⟨htri, hp, hi,
        by rw [hη_eq]; exact ⟨(knotP_lt_succ h (i + 1)).le, le_rfl⟩⟩⟩
    · have hgm : gammaMinus a γ p.1 ≤ p.2 - a * p.1 := by
        rw [gammaMinus_apply]; linarith [hp.2.1]
      have hge_r : rSeq a l γ (j + 1) ≤ p.1 := by
        have hanti := (strictAntiOn_gammaMinus h).le_iff_ge hp.1 (rSeq_nonneg h (j + 1))
        exact hanti.mp (hgm.trans hi.2)
      have hgp_lo : knotP a l γ (j + 1) ≤ p.2 + a * p.1 := by
        rw [knotP_eq_gammaPlus_rSeq h (j + 1)]
        have hmono := (strictMonoOn_gammaPlus h).monotoneOn (rSeq_nonneg h (j + 1)) hp.1 hge_r
        simp only [gammaPlus_apply] at hmono ⊢
        linarith [hp.2.1]
      have hη_eq : p.2 + a * p.1 = knotP a l γ (j + 1) := le_antisymm hj.2 hgp_lo
      have htri : |((j + 2 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ)| ≤ 1 := by norm_num
      exact mem_iUnion₂.mpr ⟨j + 2, j + 1, mem_iUnion.mpr ⟨htri, hp, hi,
        by rw [hη_eq]; exact ⟨le_rfl, (knotP_lt_succ h (j + 1)).le⟩⟩⟩


end PartitionCells

end Papers.arxiv_2507_08859
