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

public import Papers.arxiv_2507_08859.CellDAlembert
public import Papers.arxiv_2507_08859.CharacteristicCells
public import Papers.arxiv_2507_08859.CharacteristicReflections
public import Papers.arxiv_2507_08859.CurvilinearDomain
public import Papers.arxiv_2507_08859.DiscontinuousPieces
public import Papers.arxiv_2507_08859.PiecewiseGluing
public import Papers.arxiv_2507_08859.WaveParticular

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Discontinuous Component $u_2$: Regularity, Characteristic Jumps, and Uniqueness

Formalization of the PDE/IC/BC properties, characteristic conjugation/jump relations (31)–(33),
(43), reflected velocity jumps, and uniqueness of $u_2$ in Sections 4–5 of `arXiv:2507.08859v1`:

1. Piecewise $C^2(\overline{Q^{(i, j)}})$ regularity, homogeneous wave PDE, homogeneous Cauchy
   data at $t = 0$, and homogeneous boundary conditions along $x = \gamma(t)$ and $x = l$.
2. Characteristic conjugation and jump conditions (31)–(33), (43) across both segments of every
   characteristic interface, reflected right-going characteristic jumps, and right-boundary
   knot velocity jumps.
3. Uniqueness of $u_2$ (`IsDiscontinuousSol`, `isDiscontinuousSol_discontinuousPart`,
   `eq_discontinuousPart_of_isDiscontinuousSol`).

## Source correspondence

* `KRK_preprint_vesti.tex` (`arXiv:2507.08859v1`):
  Section 4, Definition 1, Eqs. (31)–(33), (43), Theorem 2 (pp. 7–8, lines 344–420); Section 5,
  reflected right-going characteristic velocity jumps (p. 8, lines 446, 460, 468).

## Formalization Notes

* Minor typographical notation in Section 4, line 419 (p. 8): in verifying Eq. (43), the text
  prints $(u_2)^+(t, x = a t) = 0$ twice where the second denotes $(u_2)^-(t, x = a t) = 0$;
  both one-sided limits vanish (`discontinuousCell_jump_charG_zero_value`).
* Minor typographical notation in Section 5, pp. 8–9, lines 446 and 460: the text prints
  $x = \gamma_-(r_1) - a t$ and $x = \gamma_-(r_{i+1}) - a t$ where $+a t$ is meant (cf. Eq. (31)
  and line 468).
-/

public section

namespace Papers.arxiv_2507_08859

open Filter Set
open scoped ContDiff Topology

/-! ### 1. Piecewise $C^2$ Regularity, Homogeneous Problem, and Characteristic Jumps -/

section RegularityAndJumpConditions

variable {a l : ℝ} {γ : ℝ → ℝ}

/-- Twice continuous differentiability of `discontinuousCell` on `closedCell a l γ i j`. -/
theorem contDiffOn_two_discontinuousCell (h : IsCurvilinearHalfStrip a l γ)
    (hγ2 : ContDiffOn ℝ 2 γ (Ici 0)) (b : ℝ) (C : ℕ → ℝ) (i j : ℕ) :
    ContDiffOn ℝ 2 (discontinuousCell a l b γ C i j) (closedCell a l γ i j) := by
  rw [discontinuousCell_eq_fun]
  exact contDiffOn_two_travelingWave a (contDiffOn_two_jumpPieceG h hγ2 b C i)
    (contDiffOn_two_jumpPieceP h hγ2 b C j) fun (_ : ℝ × ℝ) hq ↦ ⟨hq.2.1, hq.2.2⟩

/-- Piecewise $C^2(\overline{Q^{(i, j)}})$ regularity of `discontinuousPart` on every closed
partition cell (Section 4, p. 8, line 419). -/
theorem contDiffOn_two_discontinuousPart_closedCell (h : IsCurvilinearHalfStrip a l γ)
    (hγ2 : ContDiffOn ℝ 2 γ (Ici 0)) (b : ℝ) (C : ℕ → ℝ) (i j : ℕ) :
    ContDiffOn ℝ 2 (discontinuousPart a l b γ C) (closedCell a l γ i j) :=
  (contDiffOn_two_discontinuousCell h hγ2 b C i j).congr
    fun _ hp ↦ discontinuousPart_eq_discontinuousCell h b C i j hp

/-- Homogeneous intrinsic wave equation $(\partial_t^2 - a^2 \partial_x^2) u_2 = 0$ on every
tridiagonal closed cell $\overline{Q^{(i, j)}}$ ($|i - j| \le 1$) (Section 4, p. 8, line 419). -/
theorem waveOpWithin_discontinuousPart_closedCell (h : IsCurvilinearHalfStrip a l γ)
    (hγ2 : ContDiffOn ℝ 2 γ (Ici 0)) (b : ℝ) (C : ℕ → ℝ) {i j : ℕ}
    (hij : |(i : ℤ) - (j : ℤ)| ≤ 1) {p : ℝ × ℝ} (hp : p ∈ closedCell a l γ i j) :
    waveOpWithin a (discontinuousPart a l b γ C) (closedCell a l γ i j) p = 0 := by
  rw [waveOpWithin_congr
    (fun (_ : ℝ × ℝ) hq ↦ (discontinuousPart_eq_discontinuousCell h b C i j hq).trans
      (discontinuousCell_def ..)) hp]
  exact waveOpWithin_travelingWave_eq_zero a (uniqueDiffOn_closedCell h hij)
    (uniqueDiffOn_charIntervalG h i) (uniqueDiffOn_charIntervalP h j)
    (contDiffOn_two_jumpPieceG h hγ2 b C i) (contDiffOn_two_jumpPieceP h hγ2 b C j)
    (fun (_ : ℝ × ℝ) hq ↦ ⟨hq.2.1, hq.2.2⟩) hp

/-- Homogeneous wave equation $(\partial_t^2 - a^2 \partial_x^2) u_2 = 0$ on every tridiagonal
open interior cell $\mathrm{int}(Q^{(i, j)})$ ($|i - j| \le 1$) (Section 4, Definition 1). -/
theorem waveOp_discontinuousPart_interiorCell (h : IsCurvilinearHalfStrip a l γ)
    (hγ2 : ContDiffOn ℝ 2 γ (Ici 0)) (b : ℝ) (C : ℕ → ℝ) {i j : ℕ}
    (hij : |(i : ℤ) - (j : ℤ)| ≤ 1) {p : ℝ × ℝ} (hp : p ∈ interiorCell a l γ i j) :
    waveOp a (discontinuousPart a l b γ C) p = 0 := by
  rw [← waveOpWithin_eq_waveOp_of_isOpen_subset interiorCell_subset_closedCell
    (isOpen_interiorCell h i j) ((contDiffOn_two_discontinuousPart_closedCell h hγ2 b C i j).mono
      interiorCell_subset_closedCell) hp]
  exact waveOpWithin_discontinuousPart_closedCell h hγ2 b C hij (interiorCell_subset_closedCell hp)

/-- Homogeneous initial displacement $u_2(0, x) = 0$ for all $x \in [0, l]$ (Definition 1). -/
theorem discontinuousPart_zero_left (h : IsCurvilinearHalfStrip a l γ) (b : ℝ) (C : ℕ → ℝ)
    {x : ℝ} (hx : x ∈ Icc 0 l) : discontinuousPart a l b γ C (0, x) = 0 := by
  rw [discontinuousPart_eq_discontinuousCell h b C 0 0 (init_mem_closedCell_zero_zero h hx),
    discontinuousCell_def]; simp

/-- Homogeneous initial velocity $\partial_t u_2(0, x) = 0$ for all $x \in [0, l]$
(Definition 1). -/
theorem partialFstWithin_discontinuousPart_zero_left (h : IsCurvilinearHalfStrip a l γ) (b : ℝ)
    (C : ℕ → ℝ) {x : ℝ} (hx : x ∈ Icc 0 l) :
    partialFstWithin (discontinuousPart a l b γ C) (closedCell a l γ 0 0) (0, x) = 0 := by
  rw [partialFstWithin_congr (v := 0) (fun q hq ↦ by
      rw [discontinuousPart_eq_discontinuousCell h b C 0 0 hq, discontinuousCell_def]; simp)
    (init_mem_closedCell_zero_zero h hx), partialFstWithin_zero]

private lemma exists_mem_Icc_rSeq (h : IsCurvilinearHalfStrip a l γ) {t : ℝ} (ht : t ∈ Ici 0) :
    ∃ i : ℕ, t ∈ Icc (rSeq a l γ i) (rSeq a l γ (i + 1)) := by
  have hex : ∃ m : ℕ, t ≤ rSeq a l γ (m + 1) := by
    obtain ⟨N, hN⟩ := (tendsto_atTop.mp (tendsto_rSeq_atTop h) t).exists
    exact ⟨N, hN.trans (strictMono_rSeq h (Nat.lt_succ_self N)).le⟩
  rcases hm : Nat.find hex with _ | k
  · exact ⟨0, by simpa using ht, hm ▸ Nat.find_spec hex⟩
  · exact ⟨k + 1, (not_le.mp (Nat.find_min hex (hm ▸ Nat.lt_succ_self k))).le,
      hm ▸ Nat.find_spec hex⟩

/-- Homogeneous left Dirichlet boundary condition $u_2(t, \gamma(t)) = 0$ for all
$t \in [0, \infty)$ (Definition 1). -/
theorem discontinuousPart_left_boundary (h : IsCurvilinearHalfStrip a l γ) (b : ℝ) (C : ℕ → ℝ)
    {t : ℝ} (ht : t ∈ Ici 0) : discontinuousPart a l b γ C (t, γ t) = 0 := by
  obtain ⟨i, hti⟩ := exists_mem_Icc_rSeq h ht
  rw [discontinuousPart_eq_discontinuousCell h b C (i + 1) i (leftBoundary_mem_closedCell h i hti),
    discontinuousCell_def]
  change jumpPieceG a l b γ C (i + 1) (gammaMinus a γ t) +
    jumpPieceP a l b γ C i (gammaPlus a γ t) = 0
  rw [jumpPieceG_succ, phiMinus_gammaMinus h ht]; ring

private lemma rightBoundaryOp_travelingWave (h : IsCurvilinearHalfStrip a l γ) (b : ℝ) (j : ℕ)
    {g p : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (charIntervalG a l γ j))
    (hp : ContDiffOn ℝ 2 p (charIntervalP a l γ (j + 1))) {t : ℝ}
    (ht : t ∈ Icc (lSeq a l γ j) (lSeq a l γ (j + 1))) :
    partialFstWithin (partialFstWithin (fun r : ℝ × ℝ ↦ g (r.2 - a * r.1) + p (r.2 + a * r.1))
        (closedCell a l γ j (j + 1))) (closedCell a l γ j (j + 1)) (t, l) +
      b * partialSndWithin (fun r : ℝ × ℝ ↦ g (r.2 - a * r.1) + p (r.2 + a * r.1))
        (closedCell a l γ j (j + 1)) (t, l) =
      a ^ 2 * derivWithin (derivWithin p (charIntervalP a l γ (j + 1)))
          (charIntervalP a l γ (j + 1)) (l + a * t) +
        b * derivWithin p (charIntervalP a l γ (j + 1)) (l + a * t) +
        a ^ 2 * derivWithin (derivWithin g (charIntervalG a l γ j))
          (charIntervalG a l γ j) (l - a * t) +
        b * derivWithin g (charIntervalG a l γ j) (l - a * t) := by
  have hS := uniqueDiffOn_closedCell h (by norm_num : |(j : ℤ) - ((j + 1 : ℕ) : ℤ)| ≤ 1)
  have hmem : ∀ q ∈ closedCell a l γ j (j + 1),
      q.2 - a * q.1 ∈ charIntervalG a l γ j ∧ q.2 + a * q.1 ∈ charIntervalP a l γ (j + 1) :=
    fun _ hq ↦ ⟨hq.2.1, hq.2.2⟩
  rw [partialFstWithin_twice_travelingWave a hS (uniqueDiffOn_charIntervalG h j)
      (uniqueDiffOn_charIntervalP h (j + 1)) hg hp hmem (rightBoundary_mem_closedCell h j ht),
    partialSndWithin_travelingWave a hS (hg.of_le (by norm_num)) (hp.of_le (by norm_num))
      hmem (rightBoundary_mem_closedCell h j ht)]; ring

/-- Homogeneous right second-order boundary condition $(\partial_t^2 + b \partial_x) u_2(t, l) = 0$
on each boundary segment $[l_j, l_{j+1}]$ (Definition 1). -/
theorem discontinuousPart_right_boundary (h : IsCurvilinearHalfStrip a l γ)
    (hγ2 : ContDiffOn ℝ 2 γ (Ici 0)) (b : ℝ) (C : ℕ → ℝ) (j : ℕ) {t : ℝ}
    (ht : t ∈ Icc (lSeq a l γ j) (lSeq a l γ (j + 1))) :
    partialFstWithin (partialFstWithin (discontinuousPart a l b γ C) (closedCell a l γ j (j + 1)))
        (closedCell a l γ j (j + 1)) (t, l) +
      b * partialSndWithin (discontinuousPart a l b γ C) (closedCell a l γ j (j + 1)) (t, l) =
      0 := by
  have hp := rightBoundary_mem_closedCell h j ht
  have heq : EqOn (discontinuousPart a l b γ C) (discontinuousCell a l b γ C j (j + 1))
      (closedCell a l γ j (j + 1)) :=
    fun _ hq ↦ discontinuousPart_eq_discontinuousCell h b C j (j + 1) hq
  rw [partialFstWithin_congr (fun _ hq ↦ partialFstWithin_congr heq hq) hp,
    partialSndWithin_congr heq hp, discontinuousCell_eq_fun,
    rightBoundaryOp_travelingWave h b j (contDiffOn_two_jumpPieceG h hγ2 b C j)
      (contDiffOn_two_jumpPieceP h hγ2 b C (j + 1)) ht]
  have hode := jumpPieceP_ode h hγ2 b C j hp.2.2
  rw [show 2 * l - (l + a * t) = l - a * t by ring] at hode; linear_combination hode

/-! #### Characteristic conjugation and jump conditions (31)–(33), (43) -/

/-- Continuity of $u_2$ across $x - a t = \gamma_-(r_i)$ between cells $(i + 1, i)$ and $(i, i)$
(Section 4, Eq. (31)). -/
theorem discontinuousCell_jump_charG_value (h : IsCurvilinearHalfStrip a l γ) (b : ℝ)
    (C : ℕ → ℝ) (i : ℕ) (t : ℝ) :
    discontinuousCell a l b γ C (i + 1) i (t, gammaMinus a γ (rSeq a l γ i) + a * t) -
      discontinuousCell a l b γ C i i (t, gammaMinus a γ (rSeq a l γ i) + a * t) = 0 := by
  simp only [discontinuousCell_def, add_sub_cancel_right]
  rw [← knotG_succ, jumpPieceG_knot_match h b C i, sub_self]

/-- Continuity of $u_2$ across $x - a t = \gamma_-(r_i)$ between cells $(i + 1, i + 1)$ and
$(i, i + 1)$ (Section 4, Eq. (31)). -/
theorem discontinuousCell_jump_charG_succ_value (h : IsCurvilinearHalfStrip a l γ) (b : ℝ)
    (C : ℕ → ℝ) (i : ℕ) (t : ℝ) :
    discontinuousCell a l b γ C (i + 1) (i + 1) (t, gammaMinus a γ (rSeq a l γ i) + a * t) -
      discontinuousCell a l b γ C i (i + 1) (t, gammaMinus a γ (rSeq a l γ i) + a * t) = 0 := by
  simp only [discontinuousCell_def, add_sub_cancel_right]
  rw [← knotG_succ, jumpPieceG_knot_match h b C i, sub_self]

/-- Continuity of $u_2$ across the initial right-going characteristic $x = a t$
(Section 4, Eq. (43), p. 8, line 417). -/
theorem discontinuousCell_jump_charG_zero_value (h : IsCurvilinearHalfStrip a l γ) (b : ℝ)
    (C : ℕ → ℝ) (t : ℝ) :
    discontinuousCell a l b γ C 1 0 (t, a * t) -
      discontinuousCell a l b γ C 0 0 (t, a * t) = 0 := by
  simpa only [rSeq_zero, gammaMinus_zero h, zero_add] using
    discontinuousCell_jump_charG_value h b C 0 t

/-- Continuity of $u_2$ across $x + a t = l + a l_i$ between cells $(i, i + 1)$ and $(i, i)$
(Section 4, Eq. (32)). -/
theorem discontinuousCell_jump_charP_value (a l b : ℝ) (γ : ℝ → ℝ) (C : ℕ → ℝ) (i : ℕ) (t : ℝ) :
    discontinuousCell a l b γ C i (i + 1) (t, l + a * lSeq a l γ i - a * t) -
      discontinuousCell a l b γ C i i (t, l + a * lSeq a l γ i - a * t) = 0 := by
  simp only [discontinuousCell_def, sub_add_cancel]
  rw [← knotP_succ, jumpPieceP_knot_match a l b γ C i, sub_self]

/-- Continuity of $u_2$ across $x + a t = l + a l_i$ between cells $(i + 1, i + 1)$ and
$(i + 1, i)$ (Section 4, Eq. (32)). -/
theorem discontinuousCell_jump_charP_succ_value (a l b : ℝ) (γ : ℝ → ℝ) (C : ℕ → ℝ) (i : ℕ)
    (t : ℝ) :
    discontinuousCell a l b γ C (i + 1) (i + 1) (t, l + a * lSeq a l γ i - a * t) -
      discontinuousCell a l b γ C (i + 1) i (t, l + a * lSeq a l γ i - a * t) = 0 := by
  simp only [discontinuousCell_def, sub_add_cancel]
  rw [← knotP_succ, jumpPieceP_knot_match a l b γ C i, sub_self]

private lemma ite_even_eq_mul_oddIndicator (c : ℝ) (n : ℕ) :
    (if Even n then c else 0) = c * oddIndicator (n + 1) := by
  rcases Nat.even_or_odd n with hev | hodd
  · simp [hev, hev.add_one]
  · simp [Nat.not_even_iff_odd.mpr hodd, hodd.add_one]

private lemma partialFstWithin_travelingWave_sub_right (h : IsCurvilinearHalfStrip a l γ)
    {i j₁ j₂ : ℕ} (h1 : |(i : ℤ) - (j₁ : ℤ)| ≤ 1) (h2 : |(i : ℤ) - (j₂ : ℤ)| ≤ 1)
    {g p₁ p₂ : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (charIntervalG a l γ i))
    (hp₁ : ContDiffOn ℝ 2 p₁ (charIntervalP a l γ j₁))
    (hp₂ : ContDiffOn ℝ 2 p₂ (charIntervalP a l γ j₂))
    {q : ℝ × ℝ} (hq₁ : q ∈ closedCell a l γ i j₁) (hq₂ : q ∈ closedCell a l γ i j₂) :
    partialFstWithin (fun r : ℝ × ℝ ↦ g (r.2 - a * r.1) + p₁ (r.2 + a * r.1))
        (closedCell a l γ i j₁) q -
      partialFstWithin (fun r : ℝ × ℝ ↦ g (r.2 - a * r.1) + p₂ (r.2 + a * r.1))
        (closedCell a l γ i j₂) q =
      a * (derivWithin p₁ (charIntervalP a l γ j₁) (q.2 + a * q.1) -
        derivWithin p₂ (charIntervalP a l γ j₂) (q.2 + a * q.1)) := by
  rw [partialFstWithin_travelingWave a (uniqueDiffOn_closedCell h h1) (hg.of_le (by norm_num))
      (hp₁.of_le (by norm_num)) (fun _ hr ↦ ⟨hr.2.1, hr.2.2⟩) hq₁,
    partialFstWithin_travelingWave a (uniqueDiffOn_closedCell h h2) (hg.of_le (by norm_num))
      (hp₂.of_le (by norm_num)) (fun _ hr ↦ ⟨hr.2.1, hr.2.2⟩) hq₂]; ring

private lemma partialFstWithin_travelingWave_sub_left (h : IsCurvilinearHalfStrip a l γ)
    {i₁ i₂ j : ℕ} (h1 : |(i₁ : ℤ) - (j : ℤ)| ≤ 1) (h2 : |(i₂ : ℤ) - (j : ℤ)| ≤ 1)
    {g₁ g₂ p : ℝ → ℝ} (hg₁ : ContDiffOn ℝ 2 g₁ (charIntervalG a l γ i₁))
    (hg₂ : ContDiffOn ℝ 2 g₂ (charIntervalG a l γ i₂))
    (hp : ContDiffOn ℝ 2 p (charIntervalP a l γ j))
    {q : ℝ × ℝ} (hq₁ : q ∈ closedCell a l γ i₁ j) (hq₂ : q ∈ closedCell a l γ i₂ j) :
    partialFstWithin (fun r : ℝ × ℝ ↦ g₁ (r.2 - a * r.1) + p (r.2 + a * r.1))
        (closedCell a l γ i₁ j) q -
      partialFstWithin (fun r : ℝ × ℝ ↦ g₂ (r.2 - a * r.1) + p (r.2 + a * r.1))
        (closedCell a l γ i₂ j) q =
      -a * (derivWithin g₁ (charIntervalG a l γ i₁) (q.2 - a * q.1) -
        derivWithin g₂ (charIntervalG a l γ i₂) (q.2 - a * q.1)) := by
  rw [partialFstWithin_travelingWave a (uniqueDiffOn_closedCell h h1) (hg₁.of_le (by norm_num))
      (hp.of_le (by norm_num)) (fun _ hr ↦ ⟨hr.2.1, hr.2.2⟩) hq₁,
    partialFstWithin_travelingWave a (uniqueDiffOn_closedCell h h2) (hg₂.of_le (by norm_num))
      (hp.of_le (by norm_num)) (fun _ hr ↦ ⟨hr.2.1, hr.2.2⟩) hq₂]; ring

private lemma jump_charP_partialFst_of_cell_mem (h : IsCurvilinearHalfStrip a l γ)
    (hγ2 : ContDiffOn ℝ 2 γ (Ici 0)) (b : ℝ) (C : ℕ → ℝ) (m i : ℕ)
    (hm1 : |(m : ℤ) - ((i + 1 : ℕ) : ℤ)| ≤ 1) (hm0 : |(m : ℤ) - (i : ℤ)| ≤ 1)
    {p : ℝ × ℝ} (hp1 : p ∈ closedCell a l γ m (i + 1)) (hp0 : p ∈ closedCell a l γ m i)
    (hpP : p.2 + a * p.1 = knotP a l γ (i + 1)) :
    partialFstWithin (discontinuousCell a l b γ C m (i + 1)) (closedCell a l γ m (i + 1)) p -
      partialFstWithin (discontinuousCell a l b γ C m i) (closedCell a l γ m i) p =
      if Even i then C i else 0 := by
  rw [discontinuousCell_eq_fun, discontinuousCell_eq_fun,
    partialFstWithin_travelingWave_sub_right h hm1 hm0 (contDiffOn_two_jumpPieceG h hγ2 b C m)
      (contDiffOn_two_jumpPieceP h hγ2 b C (i + 1)) (contDiffOn_two_jumpPieceP h hγ2 b C i)
      hp1 hp0, hpP, derivWithin_jumpPieceP_knot_sub h hγ2 b C i,
    ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h.a_pos.ne', one_mul,
    ite_even_eq_mul_oddIndicator]

private lemma charMid_knotP_sub_two_mul_a (ha : a ≠ 0) (i : ℕ) (t : ℝ) :
    ((knotP a l γ (i + 1) - (knotP a l γ (i + 1) - 2 * a * t)) / (2 * a),
      ((knotP a l γ (i + 1) - 2 * a * t) + knotP a l γ (i + 1)) / 2) =
    (t, l + a * lSeq a l γ i - a * t) := by
  ext <;> (rw [knotP_succ]; field_simp [ha]; ring)

/-- Time-derivative jump of $u_2$ across the left-going characteristic $x + a t = l + a l_i$ along
the first segment $\xi \in \mathrm{charIntervalG}_i$ (Section 4, Eq. (33), lines 349–351). -/
theorem discontinuousCell_jump_charP_partialFst (h : IsCurvilinearHalfStrip a l γ)
    (hγ2 : ContDiffOn ℝ 2 γ (Ici 0)) (b : ℝ) (C : ℕ → ℝ) (i : ℕ) {ξ : ℝ}
    (hξ : ξ ∈ charIntervalG a l γ i) :
    let p := ((knotP a l γ (i + 1) - ξ) / (2 * a), (ξ + knotP a l γ (i + 1)) / 2)
    partialFstWithin (discontinuousCell a l b γ C i (i + 1)) (closedCell a l γ i (i + 1)) p -
      partialFstWithin (discontinuousCell a l b γ C i i) (closedCell a l γ i i) p =
      if Even i then C i else 0 := by
  intro p; have hp := charMid_mem_closedCell_inter_superdiag_G h i hξ
  exact jump_charP_partialFst_of_cell_mem h hγ2 b C i i (by norm_num) (by norm_num)
    hp.2 hp.1 (by dsimp [p]; field_simp [h.a_pos.ne']; ring)

/-- Time-derivative jump of $u_2$ across the left-going characteristic $x + a t = l + a l_i$ along
the second segment $\xi \in \mathrm{charIntervalG}_{i+1}$ (Section 4, Eq. (33)). -/
theorem discontinuousCell_jump_charP_succ_partialFst (h : IsCurvilinearHalfStrip a l γ)
    (hγ2 : ContDiffOn ℝ 2 γ (Ici 0)) (b : ℝ) (C : ℕ → ℝ) (i : ℕ) {ξ : ℝ}
    (hξ : ξ ∈ charIntervalG a l γ (i + 1)) :
    let p := ((knotP a l γ (i + 1) - ξ) / (2 * a), (ξ + knotP a l γ (i + 1)) / 2)
    partialFstWithin (discontinuousCell a l b γ C (i + 1) (i + 1))
        (closedCell a l γ (i + 1) (i + 1)) p -
      partialFstWithin (discontinuousCell a l b γ C (i + 1) i) (closedCell a l γ (i + 1) i) p =
      if Even i then C i else 0 := by
  intro p; have hp := charMid_mem_closedCell_inter_subdiag_G h i hξ
  exact jump_charP_partialFst_of_cell_mem h hγ2 b C (i + 1) i (by norm_num) (by norm_num)
    hp.2 hp.1 (by dsimp [p]; field_simp [h.a_pos.ne']; ring)

/-- Time-derivative jump of $u_2$ across $x = l + a l_i - a t$ in $(t, x)$ coordinates on the
first segment $t \in [l_i, (l + a l_i - \gamma_-(r_i)) / (2 a)]$ (Section 4, Eq. (33)). -/
theorem discontinuousCell_jump_charP_partialFst_of_mem_Icc (h : IsCurvilinearHalfStrip a l γ)
    (hγ2 : ContDiffOn ℝ 2 γ (Ici 0)) (b : ℝ) (C : ℕ → ℝ) (i : ℕ) {t : ℝ}
    (ht : t ∈ Icc (lSeq a l γ i) ((knotP a l γ (i + 1) - knotG a l γ (i + 1)) / (2 * a))) :
    let p := (t, l + a * lSeq a l γ i - a * t)
    partialFstWithin (discontinuousCell a l b γ C i (i + 1)) (closedCell a l γ i (i + 1)) p -
      partialFstWithin (discontinuousCell a l b γ C i i) (closedCell a l γ i i) p =
      if Even i then C i else 0 := by
  intro p; let ξ := knotP a l γ (i + 1) - 2 * a * t
  have hξ_hi : ξ ≤ knotG a l γ i := by
    have hl : l - a * lSeq a l γ i = knotG a l γ i := by
      cases i with | zero => simp | succ m => exact l_sub_a_mul_lSeq_eq_knotG h m
    dsimp [ξ]; nlinarith [h.a_pos, ht.1]
  have hξ_lo : knotG a l γ (i + 1) ≤ ξ := by
    have h2 := (le_div_iff₀ (mul_pos two_pos h.a_pos)).mp ht.2
    rw [knotP_succ, knotG_succ, gammaMinus_apply] at h2
    dsimp [ξ]; linarith only [h2, show 2 * a * t = t * (2 * a) by ring]
  have hj := discontinuousCell_jump_charP_partialFst h hγ2 b C i ⟨hξ_lo, hξ_hi⟩
  dsimp only at hj; rwa [charMid_knotP_sub_two_mul_a h.a_pos.ne' i t] at hj

/-- Time-derivative jump of $u_2$ across $x = l + a l_i - a t$ in $(t, x)$ coordinates on the
second segment $t \in [(l + a l_i - \gamma_-(r_i)) / (2 a), r_{i+1}]$ (Section 4, Eq. (33)). -/
theorem discontinuousCell_jump_charP_partialFst_succ_of_mem_Icc (h : IsCurvilinearHalfStrip a l γ)
    (hγ2 : ContDiffOn ℝ 2 γ (Ici 0)) (b : ℝ) (C : ℕ → ℝ) (i : ℕ) {t : ℝ}
    (ht : t ∈ Icc ((knotP a l γ (i + 1) - knotG a l γ (i + 1)) / (2 * a)) (rSeq a l γ (i + 1))) :
    let p := (t, l + a * lSeq a l γ i - a * t)
    partialFstWithin (discontinuousCell a l b γ C (i + 1) (i + 1))
        (closedCell a l γ (i + 1) (i + 1)) p -
      partialFstWithin (discontinuousCell a l b γ C (i + 1) i) (closedCell a l γ (i + 1) i) p =
      if Even i then C i else 0 := by
  intro p; let ξ := knotP a l γ (i + 1) - 2 * a * t
  have hξ_hi : ξ ≤ knotG a l γ (i + 1) := by
    have h1 := (div_le_iff₀ (mul_pos two_pos h.a_pos)).mp ht.1
    rw [knotP_succ, knotG_succ, gammaMinus_apply] at h1
    dsimp [ξ]; linarith only [h1, show 2 * a * t = t * (2 * a) by ring]
  have hξ_lo : knotG a l γ (i + 2) ≤ ξ := by
    have hgp := gammaPlus_rSeq_succ h i; rw [gammaPlus_apply] at hgp; dsimp [ξ]
    nlinarith [h.a_pos, ht.2]
  have hj := discontinuousCell_jump_charP_succ_partialFst h hγ2 b C i ⟨hξ_lo, hξ_hi⟩
  dsimp only at hj; rwa [charMid_knotP_sub_two_mul_a h.a_pos.ne' i t] at hj

/-- Reflected time-derivative jump of $u_2$ across $x - a t = \gamma_-(r_i)$ ($i \ge 1$,
post-time minus pre-time sign) along $\eta \in \mathrm{charIntervalP}_i$. -/
theorem discontinuousCell_jump_charG_partialFst (h : IsCurvilinearHalfStrip a l γ)
    (hγ2 : ContDiffOn ℝ 2 γ (Ici 0)) (b : ℝ) (C : ℕ → ℝ) {i : ℕ} (hi : 1 ≤ i) {η : ℝ}
    (hη : η ∈ charIntervalP a l γ i) :
    let p := ((η - knotG a l γ (i + 1)) / (2 * a), (knotG a l γ (i + 1) + η) / 2)
    partialFstWithin (discontinuousCell a l b γ C (i + 1) i) (closedCell a l γ (i + 1) i) p -
      partialFstWithin (discontinuousCell a l b γ C i i) (closedCell a l γ i i) p =
      if Odd i then -C (i - 1) * ((a + derivWithin γ (Ici 0) (rSeq a l γ i)) /
          (a - derivWithin γ (Ici 0) (rSeq a l γ i))) else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi; intro p
  have hp_inter := charMid_mem_closedCell_inter_subdiag_P h (k + 1) hη
  have hc1 : p.2 - a * p.1 = knotG a l γ (k + 2) := by dsimp [p]; field_simp [h.a_pos.ne']; ring
  rw [discontinuousCell_eq_fun, discontinuousCell_eq_fun,
    partialFstWithin_travelingWave_sub_left h (by norm_num) (by norm_num)
      (contDiffOn_two_jumpPieceG h hγ2 b C (k + 2)) (contDiffOn_two_jumpPieceG h hγ2 b C (k + 1))
      (contDiffOn_two_jumpPieceP h hγ2 b C (k + 1)) hp_inter.2 hp_inter.1,
    hc1, derivWithin_jumpPieceG_knot_sub h hγ2 b C k, Nat.add_sub_cancel]
  rcases Nat.even_or_odd (k + 1) with hev | hodd
  · simp [Nat.not_odd_iff_even.mpr hev, hev]
  · simp only [hodd, ite_true, oddIndicator_of_odd]; field_simp [h.a_pos.ne']

/-- Reflected right-going characteristic jump across $x = \gamma_-(r_i) + a t$ in $(t, x)$
coordinates on $t \in [r_i, (l + a l_i - \gamma_-(r_i)) / (2 a)]$ for $i \ge 1$. -/
theorem discontinuousCell_jump_charG_partialFst_of_mem_Icc (h : IsCurvilinearHalfStrip a l γ)
    (hγ2 : ContDiffOn ℝ 2 γ (Ici 0)) (b : ℝ) (C : ℕ → ℝ) {i : ℕ} (hi : 1 ≤ i) {t : ℝ}
    (ht : t ∈ Icc (rSeq a l γ i) ((knotP a l γ (i + 1) - knotG a l γ (i + 1)) / (2 * a))) :
    let p := (t, gammaMinus a γ (rSeq a l γ i) + a * t)
    partialFstWithin (discontinuousCell a l b γ C (i + 1) i) (closedCell a l γ (i + 1) i) p -
      partialFstWithin (discontinuousCell a l b γ C i i) (closedCell a l γ i i) p =
      if Odd i then -C (i - 1) * ((a + derivWithin γ (Ici 0) (rSeq a l γ i)) /
          (a - derivWithin γ (Ici 0) (rSeq a l γ i))) else 0 := by
  intro p; let η := knotG a l γ (i + 1) + 2 * a * t
  have hη_lo : knotP a l γ i ≤ η := by
    rw [knotP_eq_gammaPlus_rSeq h i, gammaPlus_apply]; dsimp [η]; nlinarith [h.a_pos, ht.1]
  have hη_hi : η ≤ knotP a l γ (i + 1) := by
    have h2 := (le_div_iff₀ (mul_pos two_pos h.a_pos)).mp ht.2
    rw [knotP_succ, knotG_succ, gammaMinus_apply] at h2
    dsimp [η]; linarith only [h2, show 2 * a * t = t * (2 * a) by ring]
  have hp_eq : ((η - knotG a l γ (i + 1)) / (2 * a), (knotG a l γ (i + 1) + η) / 2) = p := by
    ext <;> dsimp [p, η] <;> field_simp [h.a_pos.ne'] <;> ring
  have hj := discontinuousCell_jump_charG_partialFst h hγ2 b C hi ⟨hη_lo, hη_hi⟩
  dsimp only at hj; rwa [hp_eq] at hj

/-- Spatial right-minus-left jump of $\partial_t u_2$ across $x = \gamma_-(r_i) + a t$ ($i \ge 1$)
along the first segment $\eta \in \mathrm{charIntervalP}_i$ (Section 5, lines 446, 460): equals
$+C^{(i - 1)} \frac{a + \gamma'(r_i)}{a - \gamma'(r_i)}$ for odd $i$, and `0` for even $i$. -/
theorem discontinuousCell_jump_charG_spatial_partialFst (h : IsCurvilinearHalfStrip a l γ)
    (hγ2 : ContDiffOn ℝ 2 γ (Ici 0)) (b : ℝ) (C : ℕ → ℝ) {i : ℕ} (hi : 1 ≤ i) {η : ℝ}
    (hη : η ∈ charIntervalP a l γ i) :
    let p := ((η - knotG a l γ (i + 1)) / (2 * a), (knotG a l γ (i + 1) + η) / 2)
    partialFstWithin (discontinuousCell a l b γ C i i) (closedCell a l γ i i) p -
      partialFstWithin (discontinuousCell a l b γ C (i + 1) i) (closedCell a l γ (i + 1) i) p =
      if Odd i then C (i - 1) * ((a + derivWithin γ (Ici 0) (rSeq a l γ i)) /
          (a - derivWithin γ (Ici 0) (rSeq a l γ i))) else 0 := by
  have hj := discontinuousCell_jump_charG_partialFst h hγ2 b C hi hη
  intro p; dsimp only at hj; split_ifs with hodd
  · simp only [hodd, ite_true] at hj; linarith
  · simp only [hodd, ite_false] at hj; linarith

/-- Spatial right-minus-left jump of $\partial_t u_2$ across $x = \gamma_-(r_i) + a t$ ($i \ge 1$)
along the second segment $\eta \in \mathrm{charIntervalP}_{i+1}$ (Section 5, lines 446, 460). -/
theorem discontinuousCell_jump_charG_spatial_succ_partialFst (h : IsCurvilinearHalfStrip a l γ)
    (hγ2 : ContDiffOn ℝ 2 γ (Ici 0)) (b : ℝ) (C : ℕ → ℝ) {i : ℕ} (hi : 1 ≤ i) {η : ℝ}
    (hη : η ∈ charIntervalP a l γ (i + 1)) :
    let p := ((η - knotG a l γ (i + 1)) / (2 * a), (knotG a l γ (i + 1) + η) / 2)
    partialFstWithin (discontinuousCell a l b γ C i (i + 1)) (closedCell a l γ i (i + 1)) p -
      partialFstWithin (discontinuousCell a l b γ C (i + 1) (i + 1))
        (closedCell a l γ (i + 1) (i + 1)) p =
      if Odd i then C (i - 1) * ((a + derivWithin γ (Ici 0) (rSeq a l γ i)) /
          (a - derivWithin γ (Ici 0) (rSeq a l γ i))) else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi; intro p
  have hp_inter := charMid_mem_closedCell_inter_superdiag_P h (k + 1) hη
  have hc1 : p.2 - a * p.1 = knotG a l γ (k + 2) := by dsimp [p]; field_simp [h.a_pos.ne']; ring
  rw [discontinuousCell_eq_fun, discontinuousCell_eq_fun,
    partialFstWithin_travelingWave_sub_left h (by norm_num) (by norm_num)
      (contDiffOn_two_jumpPieceG h hγ2 b C (k + 1)) (contDiffOn_two_jumpPieceG h hγ2 b C (k + 2))
      (contDiffOn_two_jumpPieceP h hγ2 b C (k + 2)) hp_inter.1 hp_inter.2, hc1]
  have hd := derivWithin_jumpPieceG_knot_sub h hγ2 b C k
  rw [show derivWithin (jumpPieceG a l b γ C (k + 1)) (charIntervalG a l γ (k + 1))
        (knotG a l γ (k + 2)) -
      derivWithin (jumpPieceG a l b γ C (k + 2)) (charIntervalG a l γ (k + 2))
        (knotG a l γ (k + 2)) =
      -(a⁻¹ * C k * oddIndicator (k + 1) * ((a + derivWithin γ (Ici 0) (rSeq a l γ (k + 1))) /
        (a - derivWithin γ (Ici 0) (rSeq a l γ (k + 1))))) by linarith, Nat.add_sub_cancel]
  rcases Nat.even_or_odd (k + 1) with hev | hodd
  · simp [Nat.not_odd_iff_even.mpr hev, hev]
  · simp only [hodd, ite_true, oddIndicator_of_odd]; field_simp [h.a_pos.ne']

/-- Vanishing of the time-derivative jump across even right-going characteristics
$x - a t = \gamma_-(r_{2k})$ on segment $\mathrm{charIntervalP}_{2k}$ (Section 5, p. 8,
line 468). -/
theorem discontinuousCell_jump_charG_even_partialFst (h : IsCurvilinearHalfStrip a l γ)
    (hγ2 : ContDiffOn ℝ 2 γ (Ici 0)) (b : ℝ) (C : ℕ → ℝ) (k : ℕ) {η : ℝ}
    (hη : η ∈ charIntervalP a l γ (2 * k)) :
    let p := ((η - knotG a l γ (2 * k + 1)) / (2 * a), (knotG a l γ (2 * k + 1) + η) / 2)
    partialFstWithin (discontinuousCell a l b γ C (2 * k + 1) (2 * k))
        (closedCell a l γ (2 * k + 1) (2 * k)) p -
      partialFstWithin (discontinuousCell a l b γ C (2 * k) (2 * k))
        (closedCell a l γ (2 * k) (2 * k)) p = 0 := by
  cases k with
  | zero =>
    intro p; have hp_inter := charMid_mem_closedCell_inter_subdiag_P h 0 hη
    rw [partialFstWithin_congr (v := 0) (fun _ _ ↦ by simp [discontinuousCell_def]) hp_inter.2,
      partialFstWithin_congr (v := 0) (fun _ _ ↦ by simp [discontinuousCell_def]) hp_inter.1,
      partialFstWithin_zero, partialFstWithin_zero, sub_self]
  | succ m =>
    simpa [Nat.not_odd_iff_even.mpr (even_two_mul (m + 1))] using
      discontinuousCell_jump_charG_partialFst h hγ2 b C (by omega) hη

/-- Vanishing of the time-derivative jump across even right-going characteristics
$x - a t = \gamma_-(r_{2k})$ on segment $\mathrm{charIntervalP}_{2k+1}$ (Section 5, p. 8,
line 468). -/
theorem discontinuousCell_jump_charG_even_succ_partialFst (h : IsCurvilinearHalfStrip a l γ)
    (hγ2 : ContDiffOn ℝ 2 γ (Ici 0)) (b : ℝ) (C : ℕ → ℝ) (k : ℕ) {η : ℝ}
    (hη : η ∈ charIntervalP a l γ (2 * k + 1)) :
    let p := ((η - knotG a l γ (2 * k + 1)) / (2 * a), (knotG a l γ (2 * k + 1) + η) / 2)
    partialFstWithin (discontinuousCell a l b γ C (2 * k + 1) (2 * k + 1))
        (closedCell a l γ (2 * k + 1) (2 * k + 1)) p -
      partialFstWithin (discontinuousCell a l b γ C (2 * k) (2 * k + 1))
        (closedCell a l γ (2 * k) (2 * k + 1)) p = 0 := by
  cases k with
  | zero =>
    intro p; have hp_inter := charMid_mem_closedCell_inter_superdiag_P h 0 hη
    have hg01 : ∀ (q : ℝ × ℝ),
        discontinuousCell a l b γ C 1 1 q = discontinuousCell a l b γ C 0 1 q := fun q ↦ by
      simp [discontinuousCell_def]
    rw [discontinuousCell_eq_fun, discontinuousCell_eq_fun,
      partialFstWithin_travelingWave_sub_left h (by norm_num) (by norm_num)
        (contDiffOn_two_jumpPieceG h hγ2 b C 1) (contDiffOn_two_jumpPieceG h hγ2 b C 0)
        (contDiffOn_two_jumpPieceP h hγ2 b C 1) hp_inter.2 hp_inter.1,
      derivWithin_jumpPieceG_one, show jumpPieceG a l b γ C 0 = fun _ ↦ (0 : ℝ) from
        funext (jumpPieceG_zero a l b γ C)]
    simp
  | succ m =>
    have hj := discontinuousCell_jump_charG_spatial_succ_partialFst h hγ2 b C
      (i := 2 * (m + 1)) (by omega) hη
    intro p; dsimp only at hj
    simp only [Nat.not_odd_iff_even.mpr (even_two_mul (m + 1)), ite_false] at hj; linarith

/-- Right-boundary velocity continuity at odd reflection knots $t = l_{2k+1}$:
$\partial_t u_2|_{(2k+1, 2k+2)}(l_{2k+1}, l) - \partial_t u_2|_{(2k, 2k+1)}(l_{2k+1}, l) = 0$. -/
theorem discontinuousPart_rightBoundary_knot_jump_odd (h : IsCurvilinearHalfStrip a l γ)
    (hγ2 : ContDiffOn ℝ 2 γ (Ici 0)) (b : ℝ) (C : ℕ → ℝ) (k : ℕ) :
    let p := (lSeq a l γ (2 * k + 1), l)
    partialFstWithin (discontinuousPart a l b γ C) (closedCell a l γ (2 * k + 1) (2 * k + 2)) p -
      partialFstWithin (discontinuousPart a l b γ C) (closedCell a l γ (2 * k) (2 * k + 1)) p =
      0 := by
  intro p
  have hp1 : p ∈ closedCell a l γ (2 * k + 1) (2 * k + 2) :=
    rightBoundary_mem_closedCell h (2 * k + 1)
      ⟨le_rfl, (strictMono_lSeq h (Nat.lt_succ_self (2 * k + 1))).le⟩
  have hp0 : p ∈ closedCell a l γ (2 * k) (2 * k + 1) :=
    rightBoundary_mem_closedCell h (2 * k)
      ⟨(strictMono_lSeq h (Nat.lt_succ_self (2 * k))).le, le_rfl⟩
  rw [partialFstWithin_congr
        (fun _ hq ↦ discontinuousPart_eq_discontinuousCell h b C (2 * k + 1) (2 * k + 2) hq) hp1,
    partialFstWithin_congr
        (fun _ hq ↦ discontinuousPart_eq_discontinuousCell h b C (2 * k) (2 * k + 1) hq) hp0,
    discontinuousCell_eq_fun, discontinuousCell_eq_fun,
    partialFstWithin_travelingWave a (uniqueDiffOn_closedCell h (by norm_num))
      ((contDiffOn_two_jumpPieceG h hγ2 b C (2 * k + 1)).of_le (by norm_num))
      ((contDiffOn_two_jumpPieceP h hγ2 b C (2 * k + 2)).of_le (by norm_num))
      (fun _ hr ↦ ⟨hr.2.1, hr.2.2⟩) hp1,
    partialFstWithin_travelingWave a (uniqueDiffOn_closedCell h (by norm_num))
      ((contDiffOn_two_jumpPieceG h hγ2 b C (2 * k)).of_le (by norm_num))
      ((contDiffOn_two_jumpPieceP h hγ2 b C (2 * k + 1)).of_le (by norm_num))
      (fun _ hr ↦ ⟨hr.2.1, hr.2.2⟩) hp0]
  have hx1 : p.2 - a * p.1 = knotG a l γ (2 * k + 1) := l_sub_a_mul_lSeq_eq_knotG h (2 * k)
  have hx2 : p.2 + a * p.1 = knotP a l γ (2 * k + 2) := (knotP_succ a l γ (2 * k + 1)).symm
  rw [hx1, hx2]
  have hdP := derivWithin_jumpPieceP_knot_sub h hγ2 b C (2 * k + 1)
  simp only [show (2 * k + 1 : ℕ) + 1 = 2 * k + 2 from rfl, oddIndicator_two_mul_add_two,
    mul_zero, sub_eq_zero] at hdP
  rw [hdP]; cases k with
  | zero =>
    rw [derivWithin_jumpPieceG_one, show jumpPieceG a l b γ C 0 = fun _ ↦ (0 : ℝ) from
        funext (jumpPieceG_zero a l b γ C)]
    simp
  | succ m =>
    have hdG := derivWithin_jumpPieceG_knot_sub h hγ2 b C (2 * m + 1)
    simp only [show (2 * m + 1 : ℕ) + 1 = 2 * (m + 1) from by ring, oddIndicator_two_mul,
      mul_zero, zero_mul, sub_eq_zero] at hdG
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 from by ring, hdG]; ring

/-- Right-boundary velocity jump at even reflection knots $t = l_{2k+2}$ ($k \ge 0$):
$\partial_t u_2|_{(2k+2, 2k+3)}(l_{2k+2}, l) - \partial_t u_2|_{(2k+1, 2k+2)}(l_{2k+2}, l) =
C^{(2k+2)} - C^{(2k)} \frac{a + \gamma'(r_{2k+1})}{a - \gamma'(r_{2k+1})}$. -/
theorem discontinuousPart_rightBoundary_knot_jump_even (h : IsCurvilinearHalfStrip a l γ)
    (hγ2 : ContDiffOn ℝ 2 γ (Ici 0)) (b : ℝ) (C : ℕ → ℝ) (k : ℕ) :
    let p := (lSeq a l γ (2 * k + 2), l)
    partialFstWithin (discontinuousPart a l b γ C) (closedCell a l γ (2 * k + 2) (2 * k + 3)) p -
      partialFstWithin (discontinuousPart a l b γ C) (closedCell a l γ (2 * k + 1) (2 * k + 2)) p =
      C (2 * k + 2) - C (2 * k) * ((a + derivWithin γ (Ici 0) (rSeq a l γ (2 * k + 1))) /
        (a - derivWithin γ (Ici 0) (rSeq a l γ (2 * k + 1)))) := by
  intro p
  have hp1 : p ∈ closedCell a l γ (2 * k + 2) (2 * k + 3) :=
    rightBoundary_mem_closedCell h (2 * k + 2)
      ⟨le_rfl, (strictMono_lSeq h (Nat.lt_succ_self (2 * k + 2))).le⟩
  have hp0 : p ∈ closedCell a l γ (2 * k + 1) (2 * k + 2) :=
    rightBoundary_mem_closedCell h (2 * k + 1)
      ⟨(strictMono_lSeq h (Nat.lt_succ_self (2 * k + 1))).le, le_rfl⟩
  rw [partialFstWithin_congr
        (fun _ hq ↦ discontinuousPart_eq_discontinuousCell h b C (2 * k + 2) (2 * k + 3) hq) hp1,
    partialFstWithin_congr
        (fun _ hq ↦ discontinuousPart_eq_discontinuousCell h b C (2 * k + 1) (2 * k + 2) hq) hp0,
    discontinuousCell_eq_fun, discontinuousCell_eq_fun,
    partialFstWithin_travelingWave a (uniqueDiffOn_closedCell h (by norm_num))
      ((contDiffOn_two_jumpPieceG h hγ2 b C (2 * k + 2)).of_le (by norm_num))
      ((contDiffOn_two_jumpPieceP h hγ2 b C (2 * k + 3)).of_le (by norm_num))
      (fun _ hr ↦ ⟨hr.2.1, hr.2.2⟩) hp1,
    partialFstWithin_travelingWave a (uniqueDiffOn_closedCell h (by norm_num))
      ((contDiffOn_two_jumpPieceG h hγ2 b C (2 * k + 1)).of_le (by norm_num))
      ((contDiffOn_two_jumpPieceP h hγ2 b C (2 * k + 2)).of_le (by norm_num))
      (fun _ hr ↦ ⟨hr.2.1, hr.2.2⟩) hp0]
  have hx1 : p.2 - a * p.1 = knotG a l γ (2 * k + 2) := l_sub_a_mul_lSeq_eq_knotG h (2 * k + 1)
  have hx2 : p.2 + a * p.1 = knotP a l γ (2 * k + 3) := (knotP_succ a l γ (2 * k + 2)).symm
  rw [hx1, hx2]
  have hdP := derivWithin_jumpPieceP_knot_sub h hγ2 b C (2 * k + 2)
  have hdG := derivWithin_jumpPieceG_knot_sub h hγ2 b C (2 * k)
  simp only [show (2 * k + 2 : ℕ) + 1 = 2 * k + 3 from rfl,
    oddIndicator_two_mul_add_one] at hdP hdG
  rw [show -a * derivWithin (jumpPieceG a l b γ C (2 * k + 2)) (charIntervalG a l γ (2 * k + 2))
        (knotG a l γ (2 * k + 2)) +
      a * derivWithin (jumpPieceP a l b γ C (2 * k + 3)) (charIntervalP a l γ (2 * k + 3))
        (knotP a l γ (2 * k + 3)) -
      (-a * derivWithin (jumpPieceG a l b γ C (2 * k + 1)) (charIntervalG a l γ (2 * k + 1))
        (knotG a l γ (2 * k + 2)) +
       a * derivWithin (jumpPieceP a l b γ C (2 * k + 2)) (charIntervalP a l γ (2 * k + 2))
        (knotP a l γ (2 * k + 3))) =
      a * (derivWithin (jumpPieceP a l b γ C (2 * k + 3)) (charIntervalP a l γ (2 * k + 3))
        (knotP a l γ (2 * k + 3)) -
        derivWithin (jumpPieceP a l b γ C (2 * k + 2)) (charIntervalP a l γ (2 * k + 2))
        (knotP a l γ (2 * k + 3))) -
      a * (derivWithin (jumpPieceG a l b γ C (2 * k + 2)) (charIntervalG a l γ (2 * k + 2))
        (knotG a l γ (2 * k + 2)) -
        derivWithin (jumpPieceG a l b γ C (2 * k + 1)) (charIntervalG a l γ (2 * k + 1))
        (knotG a l γ (2 * k + 2))) by ring, hdP, hdG,
      oddIndicator_of_odd (⟨k + 1, by ring⟩ : Odd (2 * k + 3))]
  field_simp [h.a_pos.ne']

end RegularityAndJumpConditions

/-! ### 2. Uniqueness of the Discontinuous Component $u_2$ -/

section Uniqueness

/-- Specification of a discontinuous solution $u_2$ to the homogeneous mixed problem with
prescribed characteristic velocity jumps $(C^{(i)})$ (Section 4, Definition 1, Eqs. (31)–(33),
and Theorem 2, pp. 7–8). -/
structure IsDiscontinuousSol (a l b : ℝ) (γ : ℝ → ℝ) (C : ℕ → ℝ) (u₂ : ℝ × ℝ → ℝ) : Prop where
  /-- Piecewise $C^2(\overline{Q^{(i, j)}})$ regularity on every tridiagonal closed cell. -/
  contDiffOn_cell : ∀ i j : ℕ, |(i : ℤ) - (j : ℤ)| ≤ 1 → ContDiffOn ℝ 2 u₂ (closedCell a l γ i j)
  /-- Homogeneous wave equation $(\partial_t^2 - a^2 \partial_x^2) u_2 = 0$ on every tridiagonal
  open interior cell $Q^{(i, j)}$. -/
  waveOp_cell : ∀ i j : ℕ, |(i : ℤ) - (j : ℤ)| ≤ 1 →
    ∀ p ∈ interiorCell a l γ i j, waveOp a u₂ p = 0
  /-- Homogeneous initial displacement $u_2(0, x) = 0$ on $[0, l]$. -/
  init_zero : ∀ x ∈ Icc 0 l, u₂ (0, x) = 0
  /-- Homogeneous initial velocity $\partial_t u_2(0, x) = 0$ on $[0, l]$. -/
  init_partialFst : ∀ x ∈ Icc 0 l, partialFstWithin u₂ (closedCell a l γ 0 0) (0, x) = 0
  /-- Homogeneous left Dirichlet boundary condition $u_2(t, \gamma(t)) = 0$ on $[0, \infty)$. -/
  left_bc : ∀ t ∈ Ici 0, u₂ (t, γ t) = 0
  /-- Homogeneous right second-order boundary condition
  $(\partial_t^2 + b \partial_x) u_2(t, l) = 0$ on every boundary segment $[l_j, l_{j+1}]$. -/
  right_bc : ∀ j : ℕ, ∀ t ∈ Icc (lSeq a l γ j) (lSeq a l γ (j + 1)),
    partialFstWithin (partialFstWithin u₂ (closedCell a l γ j (j + 1)))
        (closedCell a l γ j (j + 1)) (t, l) +
      b * partialSndWithin u₂ (closedCell a l γ j (j + 1)) (t, l) = 0
  /-- Characteristic time-derivative jump condition (33) across left-going characteristics
  $x + a t = l + a l_i$ along the initial interface segment. -/
  jump_charP : ∀ i : ℕ, ∀ ξ ∈ charIntervalG a l γ i,
    let p := ((knotP a l γ (i + 1) - ξ) / (2 * a), (ξ + knotP a l γ (i + 1)) / 2)
    partialFstWithin u₂ (closedCell a l γ i (i + 1)) p -
      partialFstWithin u₂ (closedCell a l γ i i) p = if Even i then C i else 0

/-- Equivalence unpacking all conditions of `IsDiscontinuousSol`. -/
@[simp, grind =]
theorem isDiscontinuousSol_iff {a l b : ℝ} {γ : ℝ → ℝ} {C : ℕ → ℝ} {u₂ : ℝ × ℝ → ℝ} :
    IsDiscontinuousSol a l b γ C u₂ ↔
      (∀ i j : ℕ, |(i : ℤ) - (j : ℤ)| ≤ 1 → ContDiffOn ℝ 2 u₂ (closedCell a l γ i j)) ∧
      (∀ i j : ℕ, |(i : ℤ) - (j : ℤ)| ≤ 1 → ∀ p ∈ interiorCell a l γ i j, waveOp a u₂ p = 0) ∧
      (∀ x ∈ Icc 0 l, u₂ (0, x) = 0) ∧
      (∀ x ∈ Icc 0 l, partialFstWithin u₂ (closedCell a l γ 0 0) (0, x) = 0) ∧
      (∀ t ∈ Ici 0, u₂ (t, γ t) = 0) ∧ (∀ j : ℕ, ∀ t ∈ Icc (lSeq a l γ j) (lSeq a l γ (j + 1)),
        partialFstWithin (partialFstWithin u₂ (closedCell a l γ j (j + 1)))
            (closedCell a l γ j (j + 1)) (t, l) +
          b * partialSndWithin u₂ (closedCell a l γ j (j + 1)) (t, l) = 0) ∧
      (∀ i : ℕ, ∀ ξ ∈ charIntervalG a l γ i,
        let p := ((knotP a l γ (i + 1) - ξ) / (2 * a), (ξ + knotP a l γ (i + 1)) / 2)
        partialFstWithin u₂ (closedCell a l γ i (i + 1)) p -
          partialFstWithin u₂ (closedCell a l γ i i) p = if Even i then C i else 0) :=
  ⟨fun h ↦ ⟨h.contDiffOn_cell, h.waveOp_cell, h.init_zero, h.init_partialFst, h.left_bc,
      h.right_bc, h.jump_charP⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

variable {a l : ℝ} {γ : ℝ → ℝ}

/-- Existence verification: `discontinuousPart` satisfies every requirement of
`IsDiscontinuousSol` (Section 4, Theorem 2, pp. 7–8). -/
theorem isDiscontinuousSol_discontinuousPart (h : IsCurvilinearHalfStrip a l γ)
    (hγ2 : ContDiffOn ℝ 2 γ (Ici 0)) (b : ℝ) (C : ℕ → ℝ) :
    IsDiscontinuousSol a l b γ C (discontinuousPart a l b γ C) where
  contDiffOn_cell i j _ := contDiffOn_two_discontinuousPart_closedCell h hγ2 b C i j
  waveOp_cell _ _ hij _ hp := waveOp_discontinuousPart_interiorCell h hγ2 b C hij hp
  init_zero _ hx := discontinuousPart_zero_left h b C hx
  init_partialFst _ hx := partialFstWithin_discontinuousPart_zero_left h b C hx
  left_bc _ ht := discontinuousPart_left_boundary h b C ht
  right_bc j _ ht := discontinuousPart_right_boundary h hγ2 b C j ht
  jump_charP i ξ hξ := by
    intro p; have hp := charMid_mem_closedCell_inter_superdiag_G h i hξ
    rw [partialFstWithin_congr
          (fun _ hq ↦ discontinuousPart_eq_discontinuousCell h b C i (i + 1) hq) hp.2,
      partialFstWithin_congr (fun _ hq ↦ discontinuousPart_eq_discontinuousCell h b C i i hq)
        hp.1]
    exact discontinuousCell_jump_charP_partialFst h hγ2 b C i hξ

private lemma charMid_coords_aux (ha : a ≠ 0) (ξ η : ℝ) :
    ((ξ + η) / 2 - a * ((η - ξ) / (2 * a)) = ξ) ∧
    ((ξ + η) / 2 + a * ((η - ξ) / (2 * a)) = η) := by
  constructor <;> (field_simp [ha]; ring)

private lemma decomp_charMid (ha : a ≠ 0) {S : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} {g₀ p₀ : ℝ → ℝ}
    (hd : ∀ q ∈ S, u q = g₀ (q.2 - a * q.1) + p₀ (q.2 + a * q.1)) {ξ η : ℝ}
    (hm : ((η - ξ) / (2 * a), (ξ + η) / 2) ∈ S) :
    u ((η - ξ) / (2 * a), (ξ + η) / 2) = g₀ ξ + p₀ η := by
  obtain ⟨c1, c2⟩ := charMid_coords_aux ha ξ η
  have h1 := hd _ hm; dsimp only at h1; rwa [c1, c2] at h1

private lemma eq_left_of_derivWithin_Icc_eq_zero {A B : ℝ} (hAB : A < B) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc A B)) (hder : ∀ y ∈ Icc A B, derivWithin f (Icc A B) y = 0)
    {x : ℝ} (hx : x ∈ Icc A B) : f x = f A := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) (fun y hy ↦ by
      have h1 := (hf.differentiableOn (by norm_num) y hy).hasDerivWithinAt; rwa [hder y hy] at h1)
    (fun _ _ ↦ by simp) (convex_Icc A B) ⟨le_rfl, hAB.le⟩ hx
  rw [zero_mul, norm_le_zero_iff] at hmvt; exact sub_eq_zero.mp hmvt

private lemma eq_discontinuousPart_cell_zero_zero (h : IsCurvilinearHalfStrip a l γ) {b : ℝ}
    {C : ℕ → ℝ} {u₂ : ℝ × ℝ → ℝ} (hu : IsDiscontinuousSol a l b γ C u₂) :
    EqOn u₂ (discontinuousPart a l b γ C) (closedCell a l γ 0 0) := by
  obtain ⟨g₀, p₀, hg₀, hp₀, hdecomp⟩ := exists_dAlembert_on_closedCell h (by norm_num)
    (hu.contDiffOn_cell 0 0 (by norm_num)) (hu.waveOp_cell 0 0 (by norm_num))
  have hg₀' : ContDiffOn ℝ 2 g₀ (Icc 0 l) := charIntervalG_zero h ▸ hg₀
  have hp₀' : ContDiffOn ℝ 2 p₀ (Icc 0 l) := charIntervalP_zero a l γ ▸ hp₀
  have hsum_zero : ∀ x ∈ Icc 0 l, g₀ x + p₀ x = 0 := fun x hx ↦ by
    have h0 := hu.init_zero x hx
    rw [hdecomp (0, x) (init_mem_closedCell_zero_zero h hx)] at h0; simpa using h0
  have hd_zero : ∀ y ∈ Icc 0 l,
      derivWithin g₀ (Icc 0 l) y = 0 ∧ derivWithin p₀ (Icc 0 l) y = 0 := fun y hy ↦ by
    have huniq := uniqueDiffOn_Icc h.l_pos y hy; have hp_mem := init_mem_closedCell_zero_zero h hy
    have h1 : derivWithin g₀ (Icc 0 l) y + derivWithin p₀ (Icc 0 l) y = 0 :=
      ((((hg₀'.differentiableOn (by norm_num) y hy).hasDerivWithinAt.fun_add
        (hp₀'.differentiableOn (by norm_num) y hy).hasDerivWithinAt).congr
        (fun z hz ↦ (hsum_zero z hz).symm) (hsum_zero y hy).symm).derivWithin huniq).symm.trans
        ((hasDerivWithinAt_const y (Icc 0 l) 0).derivWithin huniq)
    have h0 := hu.init_partialFst y hy
    rw [partialFstWithin_congr hdecomp hp_mem, partialFstWithin_travelingWave a
      (uniqueDiffOn_closedCell h (by norm_num)) (hg₀.of_le (by norm_num)) (hp₀.of_le (by norm_num))
      (fun _ hq ↦ ⟨hq.2.1, hq.2.2⟩) hp_mem] at h0
    have h2 : -a * derivWithin g₀ (Icc 0 l) y + a * derivWithin p₀ (Icc 0 l) y = 0 := by
      simpa [charIntervalG_zero h, charIntervalP_zero] using h0
    have hg0 : derivWithin g₀ (Icc 0 l) y = 0 :=
      (mul_eq_zero.mp (by linear_combination a * h1 - h2 :
        (2 * a) * derivWithin g₀ (Icc 0 l) y = 0)).resolve_left
        (mul_ne_zero two_ne_zero h.a_pos.ne')
    exact ⟨hg0, by linarith⟩
  intro q hq; rw [hdecomp q hq, eq_left_of_derivWithin_Icc_eq_zero h.l_pos hg₀'
      (fun y hy ↦ (hd_zero y hy).1) (charIntervalG_zero h ▸ hq.2.1),
    eq_left_of_derivWithin_Icc_eq_zero h.l_pos hp₀' (fun y hy ↦ (hd_zero y hy).2)
      (charIntervalP_zero a l γ ▸ hq.2.2), hsum_zero 0 ⟨le_rfl, h.l_pos.le⟩,
    discontinuousPart_eq_discontinuousCell h b C 0 0 hq, discontinuousCell_def]; simp

private lemma dAlembert_const_match (h : IsCurvilinearHalfStrip a l γ) {b : ℝ} {C : ℕ → ℝ}
    {u₂ : ℝ × ℝ → ℝ} {i₁ j₁ i₂ j₂ : ℕ}
    (heq₁ : EqOn u₂ (discontinuousPart a l b γ C) (closedCell a l γ i₁ j₁)) {g p : ℝ → ℝ}
    (hdecomp₂ : ∀ q ∈ closedCell a l γ i₂ j₂, u₂ q = g (q.2 - a * q.1) + p (q.2 + a * q.1))
    {ξ η : ℝ} (hp₁ : ((η - ξ) / (2 * a), (ξ + η) / 2) ∈ closedCell a l γ i₁ j₁)
    (hp₂ : ((η - ξ) / (2 * a), (ξ + η) / 2) ∈ closedCell a l γ i₂ j₂) :
    jumpPieceG a l b γ C i₁ ξ + jumpPieceP a l b γ C j₁ η = g ξ + p η := by
  have h1 := decomp_charMid h.a_pos.ne' (fun q hq ↦
    (heq₁ hq).trans ((discontinuousPart_eq_discontinuousCell h b C i₁ j₁ hq).trans
      (discontinuousCell_def ..))) hp₁
  have h2 := decomp_charMid h.a_pos.ne' hdecomp₂ hp₂; linarith

private lemma eq_discontinuousPart_cell_superdiag (h : IsCurvilinearHalfStrip a l γ)
    (hγ2 : ContDiffOn ℝ 2 γ (Ici 0)) {b : ℝ} {C : ℕ → ℝ} {u₂ : ℝ × ℝ → ℝ}
    (hu : IsDiscontinuousSol a l b γ C u₂) (n : ℕ)
    (hnn : EqOn u₂ (discontinuousPart a l b γ C) (closedCell a l γ n n)) :
    EqOn u₂ (discontinuousPart a l b γ C) (closedCell a l γ n (n + 1)) := by
  have hij : |(n : ℤ) - ((n + 1 : ℕ) : ℤ)| ≤ 1 := by norm_num
  obtain ⟨_, p₁, _, hp₁, hdecomp⟩ := exists_dAlembert_on_closedCell h hij
    (hu.contDiffOn_cell n (n + 1) hij) (hu.waveOp_cell n (n + 1) hij)
  let η₀ := knotP a l γ (n + 1); let ξ₀ := knotG a l γ n
  let ptilde : ℝ → ℝ := fun z ↦ p₁ z + (jumpPieceP a l b γ C n η₀ - p₁ η₀)
  have hptilde_c2 : ContDiffOn ℝ 2 ptilde (charIntervalP a l γ (n + 1)) := hp₁.add contDiffOn_const
  have hdecomp' : ∀ q ∈ closedCell a l γ n (n + 1),
      u₂ q = jumpPieceG a l b γ C n (q.2 - a * q.1) + ptilde (q.2 + a * q.1) := fun q hq ↦ by
    have hp := charMid_mem_closedCell_inter_superdiag_G h n hq.2.1
    have hm := dAlembert_const_match h hnn hdecomp hp.1 hp.2
    rw [hdecomp q hq]; dsimp only [ptilde]; linarith
  have hξ₀_mem : ξ₀ ∈ charIntervalG a l γ n := ⟨(knotG_succ_lt h n).le, le_rfl⟩
  have hptilde_deriv : derivWithin ptilde (charIntervalP a l γ (n + 1)) η₀ =
      derivWithin (jumpPieceP a l b γ C n) (charIntervalP a l γ n) η₀ +
        a⁻¹ * C n * oddIndicator (n + 1) := by
    have hp_inter := charMid_mem_closedCell_inter_superdiag_G h n hξ₀_mem
    obtain ⟨_, hc2⟩ := charMid_coords_aux h.a_pos.ne' ξ₀ η₀
    have heq_nn : EqOn u₂ (discontinuousCell a l b γ C n n) (closedCell a l γ n n) :=
      fun _ hq ↦ (hnn hq).trans (discontinuousPart_eq_discontinuousCell h b C n n hq)
    have hjump := hu.jump_charP n ξ₀ hξ₀_mem; dsimp only [η₀] at hjump hc2
    rw [partialFstWithin_congr hdecomp' hp_inter.2, partialFstWithin_congr heq_nn hp_inter.1,
      discontinuousCell_eq_fun, partialFstWithin_travelingWave_sub_right h hij (by norm_num)
        (contDiffOn_two_jumpPieceG h hγ2 b C n) hptilde_c2
        (contDiffOn_two_jumpPieceP h hγ2 b C n) hp_inter.2 hp_inter.1, hc2,
      ite_even_eq_mul_oddIndicator] at hjump
    have hinv := congrArg (a⁻¹ * ·) (show a * (derivWithin ptilde (charIntervalP a l γ (n + 1))
      η₀ - derivWithin (jumpPieceP a l b γ C n) (charIntervalP a l γ n) η₀) =
        C n * oddIndicator (n + 1) by linarith only [hjump])
    rw [← mul_assoc, inv_mul_cancel₀ h.a_pos.ne', one_mul] at hinv; linarith
  have hptilde_ode : ∀ z ∈ charIntervalP a l γ (n + 1),
      a ^ 2 * derivWithin (derivWithin ptilde (charIntervalP a l γ (n + 1)))
          (charIntervalP a l γ (n + 1)) z +
        b * derivWithin ptilde (charIntervalP a l γ (n + 1)) z =
        -a ^ 2 * derivWithin (derivWithin (jumpPieceG a l b γ C n) (charIntervalG a l γ n))
          (charIntervalG a l γ n) (2 * l - z) -
        b * derivWithin (jumpPieceG a l b γ C n) (charIntervalG a l γ n) (2 * l - z) := by
    intro z hz; let t := (z - l) / a; have ht := sub_l_div_a_mem_Icc_lSeq h hz
    have hp := rightBoundary_mem_closedCell h n ht; have hbc := hu.right_bc n t ht
    rw [partialFstWithin_congr (fun _ hq ↦ partialFstWithin_congr hdecomp' hq) hp,
      partialSndWithin_congr hdecomp' hp,
      rightBoundaryOp_travelingWave h b n (contDiffOn_two_jumpPieceG h hγ2 b C n) hptilde_c2 ht,
      show l + a * t = z by dsimp [t]; field_simp [h.a_pos.ne']; ring,
      show l - a * t = 2 * l - z by dsimp [t]; field_simp [h.a_pos.ne']; ring] at hbc; linarith
  have hptilde_eq : ∀ z ∈ charIntervalP a l γ (n + 1),
      ptilde z = jumpPieceP a l b γ C (n + 1) z := by
    have hfor := continuousOn_jumpPieceG_forcing h b (contDiffOn_two_jumpPieceG h hγ2 b C n)
    rw [charIntervalP_def] at hfor hptilde_c2 hptilde_deriv hptilde_ode ⊢
    rw [funext (jumpPieceP_succ a l b γ C n)]
    exact boundaryOdeSol_unique (knotP_lt_succ h (n + 1)) h.a_pos.ne' hfor hptilde_c2
      (by dsimp only [ptilde, η₀]; ring) hptilde_deriv hptilde_ode
  intro q hq; rw [hdecomp' q hq, hptilde_eq _ hq.2.2,
    discontinuousPart_eq_discontinuousCell h b C n (n + 1) hq, discontinuousCell_def]

private lemma eq_discontinuousPart_cell_subdiag (h : IsCurvilinearHalfStrip a l γ) {b : ℝ}
    {C : ℕ → ℝ} {u₂ : ℝ × ℝ → ℝ} (hu : IsDiscontinuousSol a l b γ C u₂) (n : ℕ)
    (hnn : EqOn u₂ (discontinuousPart a l b γ C) (closedCell a l γ n n)) :
    EqOn u₂ (discontinuousPart a l b γ C) (closedCell a l γ (n + 1) n) := by
  have hij : |((n + 1 : ℕ) : ℤ) - (n : ℤ)| ≤ 1 := by norm_num
  obtain ⟨g₂, _, _, _, hdecomp⟩ := exists_dAlembert_on_closedCell h hij
    (hu.contDiffOn_cell (n + 1) n hij) (hu.waveOp_cell (n + 1) n hij)
  let ξ₁ := knotG a l γ (n + 1)
  let gtilde : ℝ → ℝ := fun z ↦ g₂ z + (jumpPieceG a l b γ C n ξ₁ - g₂ ξ₁)
  have hdecomp' : ∀ q ∈ closedCell a l γ (n + 1) n,
      u₂ q = gtilde (q.2 - a * q.1) + jumpPieceP a l b γ C n (q.2 + a * q.1) := fun q hq ↦ by
    have hp := charMid_mem_closedCell_inter_subdiag_P h n hq.2.2
    have hm := dAlembert_const_match h hnn hdecomp hp.1 hp.2
    rw [hdecomp q hq]; dsimp only [gtilde]; linarith
  have hgtilde_eq : ∀ z ∈ charIntervalG a l γ (n + 1),
      gtilde z = jumpPieceG a l b γ C (n + 1) z := fun z hz ↦ by
    have ht := phiMinus_mem_Icc_rSeq h hz
    have hbc := hu.left_bc (phiMinus a γ z) ((rSeq_nonneg h n).trans ht.1)
    rw [hdecomp' _ (leftBoundary_mem_closedCell h n ht)] at hbc
    change gtilde (gammaMinus a γ (phiMinus a γ z)) + _ = 0 at hbc
    rw [gammaMinus_phiMinus h (nonpos_of_mem_charIntervalG_succ h hz)] at hbc
    rw [jumpPieceG_succ]; exact eq_neg_of_add_eq_zero_left hbc
  intro q hq; rw [hdecomp' q hq, hgtilde_eq _ hq.2.1,
    discontinuousPart_eq_discontinuousCell h b C (n + 1) n hq, discontinuousCell_def]

private lemma eq_discontinuousPart_cell_diag_succ (h : IsCurvilinearHalfStrip a l γ) {b : ℝ}
    {C : ℕ → ℝ} {u₂ : ℝ × ℝ → ℝ} (hu : IsDiscontinuousSol a l b γ C u₂) (n : ℕ)
    (hsup : EqOn u₂ (discontinuousPart a l b γ C) (closedCell a l γ n (n + 1)))
    (hsub : EqOn u₂ (discontinuousPart a l b γ C) (closedCell a l γ (n + 1) n)) :
    EqOn u₂ (discontinuousPart a l b γ C) (closedCell a l γ (n + 1) (n + 1)) := by
  have hij : |((n + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)| ≤ 1 := by norm_num
  obtain ⟨g₃, p₃, _, _, hdecomp⟩ := exists_dAlembert_on_closedCell h hij
    (hu.contDiffOn_cell (n + 1) (n + 1) hij) (hu.waveOp_cell (n + 1) (n + 1) hij)
  let e := jumpPieceP a l b γ C n (knotP a l γ (n + 1)) - p₃ (knotP a l γ (n + 1))
  have hg₃_eq : ∀ ξ ∈ charIntervalG a l γ (n + 1),
      g₃ ξ = jumpPieceG a l b γ C (n + 1) ξ + e := fun ξ hξ ↦ by
    have hp := charMid_mem_closedCell_inter_subdiag_G h n hξ
    have hm := dAlembert_const_match h hsub hdecomp hp.1 hp.2; dsimp only [e]; linarith
  intro q hq; have hp := charMid_mem_closedCell_inter_superdiag_P h n hq.2.2
  have hm := dAlembert_const_match h hsup hdecomp hp.1 hp.2
  have hg₃_knot := hg₃_eq (knotG a l γ (n + 1)) ⟨(knotG_succ_lt h (n + 1)).le, le_rfl⟩
  rw [jumpPieceG_knot_match h b C n] at hg₃_knot
  rw [hdecomp q hq, hg₃_eq _ hq.2.1,
    discontinuousPart_eq_discontinuousCell h b C (n + 1) (n + 1) hq, discontinuousCell_def]
  linarith

private lemma eq_discontinuousPart_tridiag_ind (h : IsCurvilinearHalfStrip a l γ)
    (hγ2 : ContDiffOn ℝ 2 γ (Ici 0)) {b : ℝ} {C : ℕ → ℝ} {u₂ : ℝ × ℝ → ℝ}
    (hu : IsDiscontinuousSol a l b γ C u₂) :
    ∀ n : ℕ, EqOn u₂ (discontinuousPart a l b γ C) (closedCell a l γ n n) ∧
      EqOn u₂ (discontinuousPart a l b γ C) (closedCell a l γ n (n + 1)) ∧
      EqOn u₂ (discontinuousPart a l b γ C) (closedCell a l γ (n + 1) n)
  | 0 => have h00 := eq_discontinuousPart_cell_zero_zero h hu
    ⟨h00, eq_discontinuousPart_cell_superdiag h hγ2 hu 0 h00,
      eq_discontinuousPart_cell_subdiag h hu 0 h00⟩
  | n + 1 => have ⟨_, hsup, hsub⟩ := eq_discontinuousPart_tridiag_ind h hγ2 hu n
    have h11 := eq_discontinuousPart_cell_diag_succ h hu n hsup hsub
    ⟨h11, eq_discontinuousPart_cell_superdiag h hγ2 hu (n + 1) h11,
      eq_discontinuousPart_cell_subdiag h hu (n + 1) h11⟩

/-- **Uniqueness of the discontinuous component $u_2$**: under the standing curvilinear half-strip
hypotheses and $\gamma \in C^2([0, \infty))$, any solution $u_2$ satisfying `IsDiscontinuousSol`
agrees with `discontinuousPart a l b γ C` everywhere on $\overline{Q}$ (Section 4, Theorem 2,
p. 8, lines 413–420). -/
theorem eq_discontinuousPart_of_isDiscontinuousSol (h : IsCurvilinearHalfStrip a l γ)
    (hγ2 : ContDiffOn ℝ 2 γ (Ici 0)) {b : ℝ} {C : ℕ → ℝ} {u₂ : ℝ × ℝ → ℝ}
    (hu : IsDiscontinuousSol a l b γ C u₂) :
    EqOn u₂ (discontinuousPart a l b γ C) (closedStrip l γ) := by
  intro p hp
  have hp_cov : p ∈ ⋃ (i : ℕ) (j : ℕ) (_ : |(i : ℤ) - (j : ℤ)| ≤ 1), closedCell a l γ i j := by
    rwa [iUnion_tridiag_closedCell h]
  obtain ⟨i, j, hij, hp_cell⟩ := by simpa only [mem_iUnion] using hp_cov
  have h1 := abs_le.mp hij; rcases eq_or_ne i j with rfl | hne
  · exact (eq_discontinuousPart_tridiag_ind h hγ2 hu i).1 hp_cell
  · rcases (by omega : j = i + 1 ∨ i = j + 1) with rfl | rfl
    · exact (eq_discontinuousPart_tridiag_ind h hγ2 hu i).2.1 hp_cell
    · exact (eq_discontinuousPart_tridiag_ind h hγ2 hu j).2.2 hp_cell

/-- Every `IsDiscontinuousSol` automatically satisfies the second-segment characteristic jump (33)
across $x + a t = l + a l_i$ along $\xi \in \mathrm{charIntervalG}_{i+1}$. -/
theorem isDiscontinuousSol_jump_charP_succ (h : IsCurvilinearHalfStrip a l γ)
    (hγ2 : ContDiffOn ℝ 2 γ (Ici 0)) {b : ℝ} {C : ℕ → ℝ} {u₂ : ℝ × ℝ → ℝ}
    (hu : IsDiscontinuousSol a l b γ C u₂) (i : ℕ) {ξ : ℝ}
    (hξ : ξ ∈ charIntervalG a l γ (i + 1)) :
    let p := ((knotP a l γ (i + 1) - ξ) / (2 * a), (ξ + knotP a l γ (i + 1)) / 2)
    partialFstWithin u₂ (closedCell a l γ (i + 1) (i + 1)) p -
      partialFstWithin u₂ (closedCell a l γ (i + 1) i) p = if Even i then C i else 0 := by
  intro p; have hp := charMid_mem_closedCell_inter_subdiag_G h i hξ
  have heq := eq_discontinuousPart_of_isDiscontinuousSol h hγ2 hu
  rw [partialFstWithin_congr
        (fun (_ : ℝ × ℝ) (hq : _ ∈ closedCell a l γ (i + 1) (i + 1)) ↦
          (heq hq.1).trans (discontinuousPart_eq_discontinuousCell h b C (i + 1) (i + 1) hq)) hp.2,
    partialFstWithin_congr (fun (_ : ℝ × ℝ) (hq : _ ∈ closedCell a l γ (i + 1) i) ↦
        (heq hq.1).trans (discontinuousPart_eq_discontinuousCell h b C (i + 1) i hq)) hp.1]
  exact discontinuousCell_jump_charP_succ_partialFst h hγ2 b C i hξ

/-- Every `IsDiscontinuousSol` automatically has zero velocity jump across even right-going
characteristics $x - a t = \gamma_-(r_{2k})$ (Section 5, line 468). -/
theorem isDiscontinuousSol_jump_charG_even (h : IsCurvilinearHalfStrip a l γ)
    (hγ2 : ContDiffOn ℝ 2 γ (Ici 0)) {b : ℝ} {C : ℕ → ℝ} {u₂ : ℝ × ℝ → ℝ}
    (hu : IsDiscontinuousSol a l b γ C u₂) (k : ℕ) {η : ℝ}
    (hη : η ∈ charIntervalP a l γ (2 * k)) :
    let p := ((η - knotG a l γ (2 * k + 1)) / (2 * a), (knotG a l γ (2 * k + 1) + η) / 2)
    partialFstWithin u₂ (closedCell a l γ (2 * k + 1) (2 * k)) p -
      partialFstWithin u₂ (closedCell a l γ (2 * k) (2 * k)) p = 0 := by
  intro p; have hp := charMid_mem_closedCell_inter_subdiag_P h (2 * k) hη
  have heq := eq_discontinuousPart_of_isDiscontinuousSol h hγ2 hu
  rw [partialFstWithin_congr
        (fun (_ : ℝ × ℝ) (hq : _ ∈ closedCell a l γ (2 * k + 1) (2 * k)) ↦
          (heq hq.1).trans (discontinuousPart_eq_discontinuousCell h b C (2 * k + 1) (2 * k) hq))
        hp.2,
    partialFstWithin_congr (fun (_ : ℝ × ℝ) (hq : _ ∈ closedCell a l γ (2 * k) (2 * k)) ↦
        (heq hq.1).trans (discontinuousPart_eq_discontinuousCell h b C (2 * k) (2 * k) hq))
        hp.1]
  exact discontinuousCell_jump_charG_even_partialFst h hγ2 b C k hη

end Uniqueness

end Papers.arxiv_2507_08859
