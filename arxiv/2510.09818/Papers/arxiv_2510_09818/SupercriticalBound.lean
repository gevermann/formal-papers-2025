module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheuk Yin Lee, Samy Tindel, "On the Fourier
   dimension of fractional Brownian graphs", arXiv:2510.09818, https://arxiv.org/abs/2510.09818v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.EuclideanFourierDimension
public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import Papers.arxiv_2510_09818.Defs
public import Papers.arxiv_2510_09818.SimplexIndices
public import Papers.arxiv_2510_09818.VarianceDerivatives

import PaperLib.Probability.StochasticProcess.FractionalNondeterminism
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Papers.arxiv_2510_09818.KahaneMoment
import Papers.arxiv_2510_09818.KahaneReduction
import Papers.arxiv_2510_09818.SigmaPartition
import Papers.arxiv_2510_09818.SimplexFaaDiBruno
import Papers.arxiv_2510_09818.SimplexIBP
import Papers.arxiv_2510_09818.SimplexIntegrability
import Papers.arxiv_2510_09818.SingularityIntegral

/-!
# Supercritical Graph Fourier Dimension (`1 / 2 < H < 1`)

This module proves the supercritical (`1 / 2 < H < 1`) horizontal `2q`-th moment bound and
almost-sure Fourier dimension `1` theorem for graphs of fractional Brownian motion
(`arXiv:2510.09818v1`, `fourier-dim-4.tex`, Theorem `th:main`) unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

## Main results

* `abs_partialDeriv_fbmVarKernel_le_supercritical`: first partial derivative estimate for the
  variance kernel `fbmVarKernel H a` via Abel summation and subadditivity of `x ↦ x ^ (2 * H - 1)`.
* `abs_partialDeriv2_fbmVarKernel_le_supercritical`: mixed second partial derivative bound for
  `fbmVarKernel H a` in terms of `s j - prevCoord s j`.
* `norm_sigmaOscIntegral_supercritical_le`: uniform oscillatory integral bound
  `‖sigmaOscIntegral T lam σ ε (fbmGaussianExp H ε)‖ ≤ C * T ^ q` for `1 / 2 < H < 1`.
* `moment_graphFourier_horizontal_le_supercritical`: uniform horizontal `2q`-th moment decay
  `∫ ω, ‖graphFourier (B · ω) ξ₁ ξ₂‖ ^ (2 * q) ∂P ≤ C * |ξ₁| ^ (-(q : ℝ))`.
* `ae_euclideanFourierDim_graph_eq_one_of_gt_half`: almost sure Euclidean Fourier dimension `1`
  for `1 / 2 < H < 1`.
* `nonvacuity_fbm_graph_fourierDim_supercritical`: standing-hypothesis witness at `H = 3 / 4`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2510_09818

open scoped Papers.arxiv_2510_09818

/-! ### 1. Supercritical Variance Kernel Derivative Bounds (`1 / 2 < H < 1`) -/

section SupercriticalDerivatives

private lemma rpow_sub_rpow_nonneg_le {u v α : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    0 ≤ v ^ α - u ^ α ∧ v ^ α - u ^ α ≤ (v - u) ^ α := by
  refine ⟨sub_nonneg.mpr (Real.rpow_le_rpow hu huv hα0), ?_⟩
  have hsub := Real.rpow_add_le_add_rpow hu (sub_nonneg.mpr huv) hα0 hα1
  rw [add_sub_cancel] at hsub; linarith

private def tailSum {I : ℕ} (a : Fin I → ℝ) (k : ℕ) : ℝ :=
  ∑ r : Fin I, if k ≤ r.1 then a r else 0

private lemma tailSum_zero {I : ℕ} (a : Fin I → ℝ) : tailSum a 0 = ∑ r : Fin I, a r := by
  simp [tailSum]

private lemma tailSum_self {I : ℕ} (a : Fin I → ℝ) : tailSum a I = 0 := by
  dsimp only [tailSum]
  exact Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_le_of_lt r.2)

private lemma tailSum_sub_succ {I : ℕ} (a : Fin I → ℝ) (j : Fin I) :
    tailSum a j.1 - tailSum a (j.1 + 1) = a j := by
  dsimp only [tailSum]; rw [← Finset.sum_sub_distrib]
  have hterm : ∀ r : Fin I,
      (if j.1 ≤ r.1 then a r else 0) - (if j.1 + 1 ≤ r.1 then a r else 0) =
      if r = j then a r else 0 := fun r ↦ by
    by_cases hrj : r = j
    · subst hrj; simp
    · have : j.1 ≤ r.1 ↔ j.1 + 1 ≤ r.1 := by
        have hne : r.1 ≠ j.1 := fun h ↦ hrj (Fin.ext h)
        omega
      split_ifs <;> simp_all
  simp_rw [hterm]; simp

private lemma tailSum_eq_sum_Ici {I : ℕ} (a : Fin I → ℝ) (j : Fin I) :
    tailSum a j.1 = ∑ r ∈ Finset.Ici j, a r := by
  dsimp only [tailSum]; rw [← Finset.sum_filter]; congr 1; ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici, Fin.le_def]

private lemma abs_tailSum_le {I : ℕ} (a : Fin I → ℝ) (j : Fin I) :
    |tailSum a j.1| ≤ (I : ℝ) * maxAbsCoeff a := by
  rw [tailSum_eq_sum_Ici]
  exact (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum fun r _ ↦ abs_le_maxAbsCoeff a r).trans <| by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin I))
        (maxAbsCoeff_nonneg a)

private noncomputable def leftKernel {I : ℕ} (s : Fin I → ℝ) (i : Fin I) (α : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then (s i) ^ α
  else if hk : k ≤ i.1 then
    (s i - s ⟨k - 1, lt_of_le_of_lt (Nat.sub_le k 1) (lt_of_le_of_lt hk i.2)⟩) ^ α
  else 0

private noncomputable def rightKernel {I : ℕ} (s : Fin I → ℝ) (i : Fin I) (α : ℝ) (k : ℕ) : ℝ :=
  if _hk : i.1 < k then
    if hkI : k < I then (s ⟨k, hkI⟩ - s i) ^ α else 0
  else 0

private lemma abel_left_sum {I : ℕ} (a s : Fin I → ℝ) (i : Fin I) (α : ℝ) :
    -(∑ r, a r) * (s i) ^ α + ∑ j ∈ Finset.Iio i, a j * (s i - s j) ^ α =
      -∑ j ∈ Finset.Iic i,
        tailSum a j.1 * (leftKernel s i α j.1 - leftKernel s i α (j.1 + 1)) := by
  have hIic : ∑ j ∈ Finset.Iic i,
        tailSum a j.1 * (leftKernel s i α j.1 - leftKernel s i α (j.1 + 1)) =
      ∑ k ∈ Finset.range (i.1 + 1),
        tailSum a k * (leftKernel s i α k - leftKernel s i α (k + 1)) :=
    Finset.sum_bij (fun j _ ↦ j.1)
      (fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_Iic.mp hj))))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) i.2⟩,
        Finset.mem_Iic.mpr (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))), rfl⟩)
      (fun _ _ ↦ rfl)
  have hIio : ∑ j ∈ Finset.Iio i, a j * (s i - s j) ^ α =
      ∑ k ∈ Finset.range i.1,
        (tailSum a k - tailSum a (k + 1)) * leftKernel s i α (k + 1) :=
    Finset.sum_bij (fun j _ ↦ j.1)
      (fun j hj ↦ Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_Iio.mp hj)))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, lt_trans (Finset.mem_range.mp hk) i.2⟩,
        Finset.mem_Iio.mpr (Fin.mk_lt_mk.mpr (Finset.mem_range.mp hk)), rfl⟩)
      (fun j hj ↦ by
        have hji : j.1 + 1 ≤ i.1 := Fin.lt_def.mp (Finset.mem_Iio.mp hj)
        rw [tailSum_sub_succ a j]; congr 1; dsimp only [leftKernel]; simp [hji])
  have hsplit : ∑ k ∈ Finset.range (i.1 + 1),
        tailSum a k * (leftKernel s i α k - leftKernel s i α (k + 1)) =
      (∑ k ∈ Finset.range (i.1 + 1), tailSum a k * leftKernel s i α k) -
        ∑ k ∈ Finset.range (i.1 + 1), tailSum a k * leftKernel s i α (k + 1) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hleft : ∑ k ∈ Finset.range (i.1 + 1), tailSum a k * leftKernel s i α k =
      (∑ r, a r) * (s i) ^ α +
        ∑ k ∈ Finset.range i.1, tailSum a (k + 1) * leftKernel s i α (k + 1) := by
    rw [Finset.sum_range_succ', tailSum_zero,
      show leftKernel s i α 0 = (s i) ^ α by simp [leftKernel], add_comm]
  have hright : ∑ k ∈ Finset.range (i.1 + 1), tailSum a k * leftKernel s i α (k + 1) =
      ∑ k ∈ Finset.range i.1, tailSum a k * leftKernel s i α (k + 1) := by
    rw [Finset.sum_range_succ,
      show leftKernel s i α (i.1 + 1) = 0 by dsimp only [leftKernel]; simp, mul_zero, add_zero]
  rw [hIic, hsplit, hleft, hright, hIio]
  have hdiff : (∑ k ∈ Finset.range i.1, tailSum a (k + 1) * leftKernel s i α (k + 1)) -
      (∑ k ∈ Finset.range i.1, tailSum a k * leftKernel s i α (k + 1)) =
      -∑ k ∈ Finset.range i.1, (tailSum a k - tailSum a (k + 1)) * leftKernel s i α (k + 1) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

private lemma abel_right_sum {I : ℕ} (a s : Fin I → ℝ) (i : Fin I) (α : ℝ) :
    ∑ j ∈ Finset.Ioi i, a j * (s j - s i) ^ α =
      ∑ j ∈ Finset.Ioi i,
        tailSum a j.1 * (rightKernel s i α j.1 - rightKernel s i α (j.1 - 1)) := by
  have hIoiL : ∑ j ∈ Finset.Ioi i, a j * (s j - s i) ^ α =
      ∑ k ∈ Finset.Ico (i.1 + 1) I, (tailSum a k - tailSum a (k + 1)) * rightKernel s i α k :=
    Finset.sum_bij (fun j _ ↦ j.1)
      (fun j hj ↦ Finset.mem_Ico.mpr ⟨Fin.lt_def.mp (Finset.mem_Ioi.mp hj), j.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩,
        Finset.mem_Ioi.mpr (Fin.mk_lt_mk.mpr (Finset.mem_Ico.mp hk).1), rfl⟩)
      (fun j hj ↦ by
        have hij : i.1 < j.1 := Fin.lt_def.mp (Finset.mem_Ioi.mp hj)
        rw [tailSum_sub_succ a j]; congr 1; dsimp only [rightKernel]; simp [hij, j.2])
  have hIoiR : ∑ j ∈ Finset.Ioi i,
        tailSum a j.1 * (rightKernel s i α j.1 - rightKernel s i α (j.1 - 1)) =
      ∑ k ∈ Finset.Ico (i.1 + 1) I,
        tailSum a k * (rightKernel s i α k - rightKernel s i α (k - 1)) :=
    Finset.sum_bij (fun j _ ↦ j.1)
      (fun j hj ↦ Finset.mem_Ico.mpr ⟨Fin.lt_def.mp (Finset.mem_Ioi.mp hj), j.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩,
        Finset.mem_Ioi.mpr (Fin.mk_lt_mk.mpr (Finset.mem_Ico.mp hk).1), rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hIoiL, hIoiR]
  simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
  by_cases hiI : i.1 + 1 < I
  · have hshift : ∑ k ∈ Finset.Ico (i.1 + 1) I, tailSum a k * rightKernel s i α (k - 1) =
        ∑ k ∈ Finset.Ico (i.1 + 1) I, tailSum a (k + 1) * rightKernel s i α k := by
      have h0 : tailSum a (i.1 + 1) * rightKernel s i α (i.1 + 1 - 1) = 0 := by
        rw [show rightKernel s i α (i.1 + 1 - 1) = 0 by dsimp only [rightKernel]; simp, mul_zero]
      have htop : tailSum a I * rightKernel s i α (I - 1) = 0 := by rw [tailSum_self, zero_mul]
      have hleft_shift : ∑ k ∈ Finset.Ico (i.1 + 1 + 1) I, tailSum a k * rightKernel s i α (k - 1) =
          ∑ r ∈ Finset.Ico (i.1 + 1) (I - 1), tailSum a (r + 1) * rightKernel s i α r :=
        Finset.sum_bij (fun k _ ↦ k - 1)
          (fun k hk ↦ Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hk).1; omega,
            by have := (Finset.mem_Ico.mp hk).2; omega⟩)
          (fun _ hk₁ _ hk₂ h ↦ by
            have h1 := (Finset.mem_Ico.mp hk₁).1; have h2 := (Finset.mem_Ico.mp hk₂).1; omega)
          (fun r hr ↦ ⟨r + 1, Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hr).1; omega,
            by have := (Finset.mem_Ico.mp hr).2; omega⟩, Nat.add_sub_cancel r 1⟩)
          (fun k hk ↦ by have h1 := (Finset.mem_Ico.mp hk).1; rw [Nat.sub_add_cancel (by omega)])
      have h := Finset.sum_Ico_succ_top (by omega : i.1 + 1 ≤ I - 1)
        (fun r ↦ tailSum a (r + 1) * rightKernel s i α r)
      rw [show I - 1 + 1 = I by omega] at h
      calc ∑ k ∈ Finset.Ico (i.1 + 1) I, tailSum a k * rightKernel s i α (k - 1)
          = ∑ k ∈ Finset.Ico (i.1 + 1 + 1) I, tailSum a k * rightKernel s i α (k - 1) := by
              rw [Finset.sum_eq_sum_Ico_succ_bot hiI, h0, zero_add]
        _ = ∑ r ∈ Finset.Ico (i.1 + 1) (I - 1), tailSum a (r + 1) * rightKernel s i α r +
              tailSum a I * rightKernel s i α (I - 1) := by rw [hleft_shift, htop, add_zero]
        _ = ∑ r ∈ Finset.Ico (i.1 + 1) I, tailSum a (r + 1) * rightKernel s i α r := h.symm
    rw [hshift]
  · have hemp : Finset.Ico (i.1 + 1) I = ∅ := Finset.Ico_eq_empty (by omega)
    simp [hemp]

private lemma leftKernel_diff_mem {I : ℕ} {s : Fin I → ℝ} (hs : s ∈ positiveSimplex I)
    (i : Fin I) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {j : Fin I} (hj : j ≤ i) :
    0 ≤ leftKernel s i α j.1 - leftKernel s i α (j.1 + 1) ∧
      leftKernel s i α j.1 - leftKernel s i α (j.1 + 1) ≤ (s j - prevCoord s j) ^ α := by
  have hs' := mem_positiveSimplex_iff.mp hs
  by_cases hj0 : j.1 = 0
  · have hj_eq : j = ⟨0, Fin.pos i⟩ := Fin.ext hj0
    rw [prevCoord_zero s hj0, sub_zero, show s j = s ⟨0, Fin.pos i⟩ from congrArg s hj_eq]
    by_cases hi0 : i.1 = 0
    · have hi_eq : i = ⟨0, Fin.pos i⟩ := Fin.ext hi0
      rw [show leftKernel s i α j.1 = (s i) ^ α by simp [leftKernel, hj0],
        show leftKernel s i α (j.1 + 1) = 0 by dsimp only [leftKernel]; simp [hj0, hi0],
        sub_zero, show s i = s ⟨0, Fin.pos i⟩ from congrArg s hi_eq]
      exact ⟨Real.rpow_nonneg (hs'.1 _).le _, le_rfl⟩
    · have h1i : 1 ≤ i.1 := Nat.pos_of_ne_zero hi0
      rw [show leftKernel s i α j.1 = (s i) ^ α by simp [leftKernel, hj0],
        show leftKernel s i α (j.1 + 1) = (s i - s ⟨0, Fin.pos i⟩) ^ α by
          dsimp only [leftKernel]; simp [hj0, h1i]]
      have hlt : (⟨0, Fin.pos i⟩ : Fin I) < i := Fin.mk_lt_mk.mpr h1i
      simpa [sub_sub_cancel] using rpow_sub_rpow_nonneg_le
        (sub_nonneg.mpr (hs'.2 hlt).le) (sub_le_self _ (hs'.1 _).le) hα0 hα1
  · rw [prevCoord_of_pos s (Nat.pos_of_ne_zero hj0)]
    have hL0 : leftKernel s i α j.1 = (s i - s ⟨j.1 - 1, by omega⟩) ^ α := by
      dsimp only [leftKernel]; have hji : j.1 ≤ i.1 := hj; simp [hj0, hji]
    by_cases hji_eq : j = i
    · subst hji_eq
      rw [hL0, show leftKernel s j α (j.1 + 1) = 0 by dsimp only [leftKernel]; simp, sub_zero]
      have hlt : (⟨j.1 - 1, by omega⟩ : Fin I) < j := Fin.mk_lt_mk.mpr (by omega)
      exact ⟨Real.rpow_nonneg (sub_nonneg.mpr (hs'.2 hlt).le) _, le_rfl⟩
    · have hj_lt : j < i := lt_of_le_of_ne hj hji_eq
      have hL1 : leftKernel s i α (j.1 + 1) = (s i - s j) ^ α := by
        dsimp only [leftKernel]; simp [show j.1 + 1 ≤ i.1 from hj_lt]
      rw [hL0, hL1]
      have hprev_lt : (⟨j.1 - 1, by omega⟩ : Fin I) < j := Fin.mk_lt_mk.mpr (by omega)
      simpa [sub_sub_sub_cancel_left] using rpow_sub_rpow_nonneg_le
        (sub_nonneg.mpr (hs'.2 hj_lt).le) (sub_le_sub_left (hs'.2 hprev_lt).le _) hα0 hα1

private lemma rightKernel_diff_mem {I : ℕ} {s : Fin I → ℝ} (hs : s ∈ positiveSimplex I)
    (i : Fin I) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {j : Fin I} (hj : i < j) :
    0 ≤ rightKernel s i α j.1 - rightKernel s i α (j.1 - 1) ∧
      rightKernel s i α j.1 - rightKernel s i α (j.1 - 1) ≤ (s j - prevCoord s j) ^ α := by
  have hs' := mem_positiveSimplex_iff.mp hs
  have hij : i.1 < j.1 := hj
  rw [prevCoord_of_pos s (by omega)]
  have hR0 : rightKernel s i α j.1 = (s j - s i) ^ α := by
    dsimp only [rightKernel]; simp [hij, j.2]
  by_cases hij1 : j.1 = i.1 + 1
  · have hR1 : rightKernel s i α (j.1 - 1) = 0 := by dsimp only [rightKernel]; simp [hij1]
    have hprev : (⟨j.1 - 1, by omega⟩ : Fin I) = i := Fin.ext (by dsimp; omega)
    rw [hR0, hR1, sub_zero, hprev]
    exact ⟨Real.rpow_nonneg (sub_nonneg.mpr (hs'.2 hj).le) _, le_rfl⟩
  · have hij_lt : i.1 < j.1 - 1 := by omega
    have hjI : j.1 - 1 < I := by omega
    have hR1 : rightKernel s i α (j.1 - 1) = (s ⟨j.1 - 1, hjI⟩ - s i) ^ α := by
      dsimp only [rightKernel]; simp [hij_lt, hjI]
    rw [hR0, hR1]
    have hprev_gt : i < ⟨j.1 - 1, hjI⟩ := Fin.mk_lt_mk.mpr hij_lt
    have hprev_lt : (⟨j.1 - 1, hjI⟩ : Fin I) < j := Fin.mk_lt_mk.mpr (by omega)
    simpa [sub_sub_sub_cancel_right] using rpow_sub_rpow_nonneg_le
      (sub_nonneg.mpr (hs'.2 hprev_gt).le) (sub_le_sub_right (hs'.2 hprev_lt).le _) hα0 hα1

/-- **Supercritical first-derivative bound (`1 / 2 < H < 1`)**: by Abel summation and subadditivity
of `x ↦ x ^ (2 * H - 1)`, `|partialDeriv i (fbmVarKernel H a) s|` is controlled by the increments
`s j - prevCoord s j` over `j ∈ jstarSet a`. -/
theorem abs_partialDeriv_fbmVarKernel_le_supercritical {I : ℕ} {H : ℝ} (hH0 : 1 / 2 < H)
    (hH1 : H < 1) (a : Fin I → ℝ) {s : Fin I → ℝ} (hs : s ∈ positiveSimplex I) (i : Fin I) :
    |partialDeriv i (fbmVarKernel H a) s| ≤
      2 * maxAbsCoeff a ^ 2 * (I : ℝ) *
        ∑ j ∈ jstarSet a, (s j - prevCoord s j) ^ (2 * H - 1) := by
  let α : ℝ := 2 * H - 1
  have hα0 : 0 ≤ α := by dsimp only [α]; linarith
  have hα1 : α ≤ 1 := by dsimp only [α]; linarith
  let kernDiff : Fin I → ℝ := fun j ↦
    if j ≤ i then leftKernel s i α j.1 - leftKernel s i α (j.1 + 1)
    else rightKernel s i α j.1 - rightKernel s i α (j.1 - 1)
  have hdiff_bounds : ∀ j : Fin I, 0 ≤ kernDiff j ∧ kernDiff j ≤ (s j - prevCoord s j) ^ α :=
    fun j ↦ by
      dsimp only [kernDiff]; split_ifs with hji
      · exact leftKernel_diff_mem hs i hα0 hα1 hji
      · exact rightKernel_diff_mem hs i hα0 hα1 (lt_of_not_ge hji)
  have hIic_Ioi_disj : Disjoint (Finset.Iic i) (Finset.Ioi i) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_Ioi.mp h2).not_ge (Finset.mem_Iic.mp h1)
  have hIic_Ioi_univ : Finset.Iic i ∪ Finset.Ioi i = Finset.univ := by
    ext j; simp only [Finset.mem_union, Finset.mem_Iic, Finset.mem_Ioi, Finset.mem_univ, iff_true]
    exact le_or_gt j i
  have hkern_sum : (∑ j ∈ Finset.Iic i,
        tailSum a j.1 * (leftKernel s i α j.1 - leftKernel s i α (j.1 + 1))) +
      (∑ j ∈ Finset.Ioi i,
        tailSum a j.1 * (rightKernel s i α j.1 - rightKernel s i α (j.1 - 1))) =
      ∑ j : Fin I, tailSum a j.1 * kernDiff j := by
    have h1 : ∑ j ∈ Finset.Iic i,
          tailSum a j.1 * (leftKernel s i α j.1 - leftKernel s i α (j.1 + 1)) =
        ∑ j ∈ Finset.Iic i, tailSum a j.1 * kernDiff j := Finset.sum_congr rfl fun j hj ↦ by
      dsimp only [kernDiff]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Iic.mp hj) h]
    have h2 : ∑ j ∈ Finset.Ioi i,
          tailSum a j.1 * (rightKernel s i α j.1 - rightKernel s i α (j.1 - 1)) =
        ∑ j ∈ Finset.Ioi i, tailSum a j.1 * kernDiff j := Finset.sum_congr rfl fun j hj ↦ by
      dsimp only [kernDiff]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_Ioi.mp hj).not_ge]
    rw [h1, h2, ← Finset.sum_union hIic_Ioi_disj, hIic_Ioi_univ]
  have hderiv_eq : partialDeriv i (fbmVarKernel H a) s =
      -(2 * H * a i) * ∑ j : Fin I, tailSum a j.1 * kernDiff j := by
    rw [partialDeriv_fbmVarKernel_general H a hs i]
    have hfac : -2 * H * a i * (∑ r, a r) * (s i) ^ α +
        2 * H * (∑ j ∈ Finset.Iio i, a i * a j * (s i - s j) ^ α) -
        2 * H * (∑ j ∈ Finset.Ioi i, a i * a j * (s j - s i) ^ α) =
        2 * H * a i * ((-(∑ r, a r) * (s i) ^ α + ∑ j ∈ Finset.Iio i, a j * (s i - s j) ^ α) -
          ∑ j ∈ Finset.Ioi i, a j * (s j - s i) ^ α) := by
      have hA : ∑ j ∈ Finset.Iio i, a i * a j * (s i - s j) ^ α =
          a i * ∑ j ∈ Finset.Iio i, a j * (s i - s j) ^ α := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hB : ∑ j ∈ Finset.Ioi i, a i * a j * (s j - s i) ^ α =
          a i * ∑ j ∈ Finset.Ioi i, a j * (s j - s i) ^ α := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hA, hB]; ring
    change -2 * H * a i * (∑ r, a r) * (s i) ^ α +
        2 * H * (∑ j ∈ Finset.Iio i, a i * a j * (s i - s j) ^ α) -
        2 * H * (∑ j ∈ Finset.Ioi i, a i * a j * (s j - s i) ^ α) = _
    rw [hfac, abel_left_sum, abel_right_sum, ← hkern_sum]; ring
  have hM := maxAbsCoeff_nonneg a
  have hsum_abs : |∑ j : Fin I, tailSum a j.1 * kernDiff j| ≤
      (I : ℝ) * maxAbsCoeff a * ∑ j ∈ jstarSet a, (s j - prevCoord s j) ^ α := by
    have hfilt : ∑ j : Fin I, |tailSum a j.1 * kernDiff j| =
        ∑ j ∈ jstarSet a, |tailSum a j.1| * kernDiff j := by
      have hsub : ∑ j : Fin I, |tailSum a j.1 * kernDiff j| =
          ∑ j ∈ jstarSet a, |tailSum a j.1 * kernDiff j| := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        rw [tailSum_eq_sum_Ici]; simp only [mem_jstarSet_iff, not_not] at hj
        rw [hj, zero_mul, abs_zero]
      rw [hsub]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (hdiff_bounds j).1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [hfilt, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul (abs_tailSum_le a j) (hdiff_bounds j).2
      (hdiff_bounds j).1 (mul_nonneg (Nat.cast_nonneg I) hM)
  have hcoef : |-(2 * H * a i)| ≤ 2 * maxAbsCoeff a := by
    rw [abs_neg, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * H)]
    exact mul_le_mul (by linarith) (abs_le_maxAbsCoeff a i) (abs_nonneg _) zero_le_two
  rw [hderiv_eq, abs_mul]
  calc |-(2 * H * a i)| * |∑ j : Fin I, tailSum a j.1 * kernDiff j|
      ≤ (2 * maxAbsCoeff a) *
          ((I : ℝ) * maxAbsCoeff a * ∑ j ∈ jstarSet a, (s j - prevCoord s j) ^ α) :=
        mul_le_mul hcoef hsum_abs (abs_nonneg _) (mul_nonneg zero_le_two hM)
    _ = 2 * maxAbsCoeff a ^ 2 * (I : ℝ) * ∑ j ∈ jstarSet a, (s j - prevCoord s j) ^ (2 * H -
      1) := by
        dsimp only [α]; ring

/-- **Supercritical second-derivative bound (`1 / 2 < H < 1`)**: for `i < j`,
`|partialDeriv i (partialDeriv j (fbmVarKernel H a)) s| ≤
  2 * maxAbsCoeff a ^ 2 * (s j - prevCoord s j) ^ (2 * H - 2)`. -/
theorem abs_partialDeriv2_fbmVarKernel_le_supercritical {I : ℕ} {H : ℝ} (hH0 : 1 / 2 < H)
    (hH1 : H < 1) (a : Fin I → ℝ) {s : Fin I → ℝ} (hs : s ∈ positiveSimplex I)
    {i j : Fin I} (hij : i < j) :
    |partialDeriv i (partialDeriv j (fbmVarKernel H a)) s| ≤
      2 * maxAbsCoeff a ^ 2 * (s j - prevCoord s j) ^ (2 * H - 2) := by
  have hs' := mem_positiveSimplex_iff.mp hs
  rw [partialDeriv2_fbmVarKernel_eq H a hs hij]
  have hjpos : 0 < j.1 := by have : i.1 < j.1 := hij; omega
  have hprev_le : i ≤ (⟨j.1 - 1, by omega⟩ : Fin I) :=
    Fin.mk_le_mk.mpr (by have : i.1 < j.1 := hij; omega)
  have hgap_pos : 0 < s j - prevCoord s j := by
    rw [prevCoord_of_pos s hjpos]
    exact positiveSimplex_sub_pos hs (Fin.mk_lt_mk.mpr (by omega))
  have hgap_le : s j - prevCoord s j ≤ s j - s i := by
    rw [prevCoord_of_pos s hjpos]; exact sub_le_sub_left (hs'.2.monotone hprev_le) _
  have hrpow : (s j - s i) ^ (2 * H - 2) ≤ (s j - prevCoord s j) ^ (2 * H - 2) :=
    Real.rpow_le_rpow_of_nonpos hgap_pos hgap_le (by linarith)
  have hcoef : |2 * H * (1 - 2 * H)| ≤ 2 := by
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * H),
      abs_of_neg (by linarith : 1 - 2 * H < 0), neg_sub]
    nlinarith [show 0 ≤ 2 * H - 1 by linarith, show 2 * H - 1 ≤ 1 by linarith]
  have ha_sq : |a i * a j| ≤ maxAbsCoeff a ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul (abs_le_maxAbsCoeff a i) (abs_le_maxAbsCoeff a j) (abs_nonneg _)
      (maxAbsCoeff_nonneg a)
  rw [show 2 * H * (1 - 2 * H) * a i * a j * (s j - s i) ^ (2 * H - 2) =
      (2 * H * (1 - 2 * H)) * (a i * a j) * (s j - s i) ^ (2 * H - 2) by ring,
    abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (positiveSimplex_sub_pos hs hij).le _)]
  exact mul_le_mul (mul_le_mul hcoef ha_sq (abs_nonneg _) zero_le_two) hrpow
    (Real.rpow_nonneg (positiveSimplex_sub_pos hs hij).le _) (by positivity)

end SupercriticalDerivatives

/-! ### 2. Uniform Oscillatory Integral Bound for `1 / 2 < H < 1` -/

section SupercriticalOscBound

private def diffLinearMap (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun v k := v k - prevCoord v k
  map_add' u v := by ext k; simp only [Pi.add_apply, prevCoord_def]; split_ifs <;> ring
  map_smul' c v := by
    ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, prevCoord_def]
    split_ifs <;> ring

private def cumSumLinearMap (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun d k := ∑ j : Fin n, if j ≤ k then d j else 0
  map_add' u v := by
    ext k; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  map_smul' c d := by
    ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring

private lemma diffLinearMap_det (n : ℕ) : LinearMap.det (diffLinearMap n) = 1 := by
  let M : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' (diffLinearMap n)
  have hlt : M.IsLowerTriangular := fun k j hkj ↦ by
    change diffLinearMap n (Pi.single j 1) k = 0
    have hkj_val : k.1 < j.1 := hkj
    have hne : k ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hkj_val
    dsimp only [diffLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Pi.single_eq_of_ne hne, prevCoord_def]
    split_ifs with hk
    · have hne2 : (⟨k.1 - 1, by omega⟩ : Fin n) ≠ j := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp at hv; omega
      rw [Pi.single_eq_of_ne hne2, sub_zero]
    · rw [sub_zero]
  rw [← LinearMap.det_toMatrix', Matrix.det_of_isLowerTriangular M hlt]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  change diffLinearMap n (Pi.single k 1) k = 1
  dsimp only [diffLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Pi.single_eq_same, prevCoord_def]
  split_ifs with hk
  · have hne : (⟨k.1 - 1, by omega⟩ : Fin n) ≠ k := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp at hv; omega
    rw [Pi.single_eq_of_ne hne, sub_zero]
  · rw [sub_zero]

private lemma diffLinearMap_leftInv (n : ℕ) (v : Fin n → ℝ) :
    cumSumLinearMap n (diffLinearMap n v) = v := by
  ext k
  cases n with
  | zero => exact Fin.elim0 k
  | succ m =>
    induction k using Fin.induction with
    | zero =>
      have h0 : ∀ j : Fin (m + 1), j ≤ 0 ↔ j = 0 := fun j ↦ by
        simp only [Fin.le_iff_val_le_val, Fin.ext_iff, Fin.val_zero]; omega
      simp [cumSumLinearMap, diffLinearMap, prevCoord_def, h0]
    | succ j ih =>
      have hsplit : ∀ r : Fin (m + 1),
          (if r ≤ j.succ then diffLinearMap (m + 1) v r else 0) =
          (if r ≤ j.castSucc then diffLinearMap (m + 1) v r else 0) +
          (if r = j.succ then diffLinearMap (m + 1) v r else 0) := fun r ↦ by
        have h1 : r ≤ j.succ ↔ r ≤ j.castSucc ∨ r = j.succ := by
          simp only [Fin.le_iff_val_le_val, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; omega
        have hdisj : ¬ (r ≤ j.castSucc ∧ r = j.succ) := by
          simp only [Fin.le_iff_val_le_val, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; omega
        split_ifs <;> simp_all
      dsimp only [cumSumLinearMap, LinearMap.coe_mk, AddHom.coe_mk] at ih ⊢
      simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        ih]
      simp only [diffLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
        prevCoord_of_pos _ (by simp : 0 < j.succ.1)]
      exact add_sub_cancel _ _

private lemma diffLinearMap_rightInv (n : ℕ) (d : Fin n → ℝ) :
    diffLinearMap n (cumSumLinearMap n d) = d := by
  ext k
  dsimp only [diffLinearMap, LinearMap.coe_mk, AddHom.coe_mk, cumSumLinearMap]
  rw [prevCoord_def]
  by_cases hk : 0 < k.1
  · simp only [hk, ↓reduceIte, ← Finset.sum_sub_distrib]
    have hterm : ∀ j : Fin n,
        ((if j ≤ k then d j else 0) - (if j ≤ ⟨k.1 - 1, by omega⟩ then d j else 0)) =
        if j = k then d j else 0 := fun j ↦ by
      by_cases hjk : j = k
      · subst hjk
        have hnot : ¬ (j ≤ (⟨j.1 - 1, by omega⟩ : Fin n)) := by
          simp only [Fin.le_iff_val_le_val]; omega
        simp [hnot]
      · have hiff : j ≤ k ↔ j ≤ (⟨k.1 - 1, by omega⟩ : Fin n) := by
          simp only [Fin.le_iff_val_le_val, Fin.ext_iff] at hjk ⊢; omega
        simp [hjk, hiff]
    simp_rw [hterm]; simp
  · simp only [hk, ↓reduceIte, sub_zero]
    have h0 : ∀ j : Fin n, j ≤ k ↔ j = k := fun j ↦ by
      simp only [Fin.le_iff_val_le_val, Fin.ext_iff]; omega
    simp_rw [h0]; simp

private lemma measurePreserving_diffLinearMap (n : ℕ) :
    MeasurePreserving (diffLinearMap n) volume volume := by
  refine ⟨(diffLinearMap n).continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi (diffLinearMap_det n ▸ one_ne_zero)]
  simp [diffLinearMap_det n]

private noncomputable def diffEquiv (n : ℕ) : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := diffLinearMap n, invFun := cumSumLinearMap n,
      left_inv := diffLinearMap_leftInv n, right_inv := diffLinearMap_rightInv n }

private lemma diffEquiv_symm_preimage_subset_box {n : ℕ} {T : ℝ} (f : Fin n → Set ℝ)
    (hf : ∀ k, Set.Ioo (0 : ℝ) T ⊆ f k) :
    (diffEquiv n).symm ⁻¹' simplexDelta n T ⊆ Set.univ.pi f := by
  intro d hd k _
  have hd' : (diffEquiv n).symm d ∈ simplexDelta n T := hd
  have hdk : d k = (diffEquiv n).symm d k - prevCoord ((diffEquiv n).symm d) k :=
    calc d k = diffEquiv n ((diffEquiv n).symm d) k :=
        congrFun ((diffEquiv n).apply_symm_apply d).symm k
      _ = (diffEquiv n).symm d k - prevCoord ((diffEquiv n).symm d) k := rfl
  rw [mem_simplexDelta_iff] at hd'
  have hpos : 0 < d k := by
    rw [hdk]
    by_cases hk : 0 < k.1
    · rw [prevCoord_of_pos _ hk, sub_pos]; exact hd'.2.2 (Fin.mk_lt_mk.mpr (by omega))
    · rw [prevCoord_zero _ (Nat.eq_zero_of_not_pos hk), sub_zero]; exact hd'.1 k
  have hlt : d k < T := by
    rw [hdk]
    have hp0 : 0 ≤ prevCoord ((diffEquiv n).symm d) k := by
      rw [prevCoord_def]; split_ifs
      · exact (hd'.1 _).le
      · exact le_rfl
    linarith [hd'.2.1 k]
  exact hf k ⟨hpos, hlt⟩

private lemma exp_fbmVarKernel_le_prod_supercritical {I q : ℕ} {H C₀ : ℝ}
    (hC₀_pos : 0 < C₀) (hC₀_le : C₀ ≤ 1)
    (hSLND : ∀ {n : ℕ} (hn : 1 ≤ n) {t : Fin n → ℝ≥0}, 0 < t ⟨0, hn⟩ → StrictMono t →
      ∀ (a : Fin n → ℝ), (C₀ ^ (n - 1) / (n : ℝ)) *
        ∑ k : Fin n, (∑ j ∈ Finset.Ici k, a j) ^ 2 *
          ((t k : ℝ) - if _hk : 0 < (k : ℕ) then
            (t ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩ : ℝ) else 0) ^ (2 * H) ≤
        ∑ i : Fin n, ∑ j : Fin n, a i * a j * fbmCov H (t i) (t j))
    (hq : 1 ≤ q) (hI_le_2q : I ≤ 2 * q) {T : ℝ} (b : Fin I → ℤ)
    {s : Fin I → ℝ} (hs : s ∈ simplexDelta I T) :
    let a : Fin I → ℝ := fun i ↦ (b i : ℝ)
    let c : ℝ := 2 * Real.pi ^ 2 * (C₀ ^ (2 * q - 1) / ((2 * q : ℕ) : ℝ))
    Real.exp (2 * Real.pi ^ 2 * fbmVarKernel H a s) ≤
      ∏ k ∈ jstarSet a, Real.exp (-c * (s k - prevCoord s k) ^ (2 * H)) := by
  intro a c
  rw [← Real.exp_sum, ← Finset.mul_sum, Real.exp_le_exp]
  rcases Nat.eq_zero_or_pos I with hI0 | hI_pos
  · have hj_empty : jstarSet a = ∅ := by ext i; exact Fin.elim0 (hI0 ▸ i)
    have hvar0 : fbmVarKernel H a s = 0 := by
      rw [fbmVarKernel_apply]
      have : (Finset.univ : Finset (Fin I)) = ∅ :=
        Finset.univ_eq_empty_iff.mpr ⟨fun i ↦ Fin.elim0 (hI0 ▸ i)⟩
      simp [this]
    simp [hj_empty, hvar0]
  · have hs_mem := mem_simplexDelta_iff.mp hs
    let t : Fin I → ℝ≥0 := fun i ↦ (s i).toNNReal
    have ht0 : 0 < t ⟨0, hI_pos⟩ := Real.toNNReal_pos.mpr (hs_mem.1 _)
    have ht_mono : StrictMono t := fun i j hij ↦ by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (hs_mem.1 i).le,
        Real.coe_toNNReal _ (hs_mem.1 j).le]
      exact hs_mem.2.2 hij
    have hslnd := hSLND hI_pos ht0 ht_mono a
    have hgap_eq : ∀ k : Fin I,
        ((t k : ℝ) - if hk : 0 < (k : ℕ) then
          (t ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩ : ℝ) else 0) =
        s k - prevCoord s k := fun k ↦ by
      dsimp only [t]; rw [prevCoord_def, Real.coe_toNNReal _ (hs_mem.1 k).le]
      split_ifs <;> simp [Real.coe_toNNReal _ (hs_mem.1 _).le]
    have hgap_nn : ∀ k : Fin I, 0 ≤ s k - prevCoord s k := fun k ↦ by
      rw [prevCoord_def]; split_ifs with hk
      · exact sub_nonneg.mpr (hs_mem.2.2 (Fin.mk_lt_mk.mpr (by omega))).le
      · rw [sub_zero]; exact (hs_mem.1 k).le
    simp_rw [hgap_eq] at hslnd
    have htail_ge : ∀ r ∈ jstarSet a, 1 ≤ (∑ j ∈ Finset.Ici r, a j) ^ 2 := fun r hr ↦ by
      rw [mem_jstarSet_iff] at hr
      have hint_ne : ∑ j ∈ Finset.Ici r, b j ≠ 0 := fun h0 ↦
        hr (by dsimp only [a]; exact_mod_cast h0)
      have hint_sq : (1 : ℤ) ≤ (∑ j ∈ Finset.Ici r, b j) ^ 2 := by
        by_contra hlt; exact hint_ne (by nlinarith)
      have hcast : ((∑ j ∈ Finset.Ici r, b j) ^ 2 : ℤ) = (∑ j ∈ Finset.Ici r, a j) ^ 2 := by
        dsimp only [a]; push_cast; rfl
      rw [← hcast]; exact_mod_cast hint_sq
    have hsum_ge : (∑ r ∈ jstarSet a, (s r - prevCoord s r) ^ (2 * H)) ≤
        ∑ k : Fin I, (∑ j ∈ Finset.Ici k, a j) ^ 2 * (s k - prevCoord s k) ^ (2 * H) :=
      (Finset.sum_le_sum fun r hr ↦ le_mul_of_one_le_left
        (Real.rpow_nonneg (hgap_nn r) _) (htail_ge r hr)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦
          mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hgap_nn k) _))
    have hq_pos : 0 < q := by omega
    have hc_le : c ≤ 2 * Real.pi ^ 2 * (C₀ ^ (I - 1) / (I : ℝ)) := by
      have hI_inv : 1 / ((2 * q : ℕ) : ℝ) ≤ 1 / (I : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hI_le_2q)
      have hC₀_pow : C₀ ^ (2 * q - 1) ≤ C₀ ^ (I - 1) :=
        pow_le_pow_of_le_one hC₀_pos.le hC₀_le (by omega)
      have hdiv : C₀ ^ (2 * q - 1) / ((2 * q : ℕ) : ℝ) ≤ C₀ ^ (I - 1) / (I : ℝ) := by
        rw [div_eq_mul_one_div (C₀ ^ (2 * q - 1)), div_eq_mul_one_div (C₀ ^ (I - 1))]
        exact mul_le_mul hC₀_pow hI_inv (by positivity) (pow_nonneg hC₀_pos.le _)
      exact mul_le_mul_of_nonneg_left hdiv (by positivity)
    have hvar_neg : -fbmVarKernel H a s = ∑ i, ∑ j, a i * a j * fbmCov H (t i) (t j) := by
      rw [fbmVarKernel_apply, neg_neg]
    calc 2 * Real.pi ^ 2 * fbmVarKernel H a s
        = -(2 * Real.pi ^ 2 * (-fbmVarKernel H a s)) := by ring
      _ ≤ -(2 * Real.pi ^ 2 * (C₀ ^ (I - 1) / (I : ℝ) *
            ∑ r ∈ jstarSet a, (s r - prevCoord s r) ^ (2 * H))) := by
          gcongr; rw [hvar_neg]
          exact (mul_le_mul_of_nonneg_left hsum_ge (by positivity)).trans hslnd
      _ = -((2 * Real.pi ^ 2 * (C₀ ^ (I - 1) / (I : ℝ))) *
            ∑ r ∈ jstarSet a, (s r - prevCoord s r) ^ (2 * H)) := by ring
      _ ≤ -(c * ∑ r ∈ jstarSet a, (s r - prevCoord s r) ^ (2 * H)) :=
          neg_le_neg (mul_le_mul_of_nonneg_right hc_le
            (Finset.sum_nonneg fun r _ ↦ Real.rpow_nonneg (hgap_nn r) _))
      _ = -c * ∑ r ∈ jstarSet a, (s r - prevCoord s r) ^ (2 * H) := by ring

private noncomputable def pairUpperSet {I : ℕ} (P : Finset (Finset (Fin I))) : Finset (Fin I) :=
  Finset.univ.filter fun k ↦ ∃ B ∈ P, B.card = 2 ∧ ∃ hB : B.Nonempty, B.max' hB = k

private lemma pairUpperSet_subset {I : ℕ} {S : Finset (Fin I)} {P : Finset (Finset (Fin I))}
    (hP : P ∈ twoPartitions S) : pairUpperSet P ⊆ S := by
  intro k hk; rw [pairUpperSet, Finset.mem_filter] at hk
  obtain ⟨B, hBP, _, hB, rfl⟩ := hk.2
  exact (mem_twoPartitions_iff.mp hP).2.2 ▸ Finset.mem_biUnion.mpr ⟨B, hBP, Finset.max'_mem B hB⟩

private lemma prod_blockDeriv_supercritical_le {I q : ℕ} {H T : ℝ} (hH0 : 1 / 2 < H) (hH1 : H < 1)
    (hq : 1 ≤ q) (hI_le : I ≤ 2 * q) {a : Fin I → ℝ} (ha : ∀ i, |a i| ≤ 3)
    {S : Finset (Fin I)} (hS_le : S.card ≤ q)
    {P : Finset (Finset (Fin I))} (hP : P ∈ twoPartitions S)
    {s : Fin I → ℝ} (hs : s ∈ simplexDelta I T) :
    (∏ B ∈ P, |blockDeriv (fbmVarKernel H a) B s|) ≤
      (36 * (q : ℝ)) ^ q *
        (∏ k ∈ pairUpperSet P, (s k - prevCoord s k) ^ (2 * H - 2)) *
        (∏ _B ∈ P.filter (·.card = 1), ∑ j ∈ jstarSet a, (s j - prevCoord s j) ^ (2 * H - 1)) := by
  classical
  have hs_pos := simplexDelta_subset_positiveSimplex hs
  have hs_pos' := mem_positiveSimplex_iff.mp hs_pos
  have hmax : maxAbsCoeff a ≤ 3 := (maxAbsCoeff_le_iff (by norm_num)).mpr ha
  have h2max : 2 * maxAbsCoeff a ^ 2 ≤ 18 := by nlinarith [maxAbsCoeff_nonneg a]
  have h2maxI : 2 * maxAbsCoeff a ^ 2 * (I : ℝ) ≤ 36 * (q : ℝ) := by
    have : (I : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hI_le
    nlinarith [maxAbsCoeff_nonneg a]
  let P1 := P.filter (·.card = 1)
  let P2 := P.filter (·.card = 2)
  have hP_split : P = P1 ∪ P2 := by
    ext B; simp only [P1, P2, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hB ↦ by rcases (mem_twoPartitions_iff.mp hP).1 B hB with h | h <;> tauto,
      fun h ↦ h.elim And.left And.left⟩
  have hP_disj : Disjoint P1 P2 := Finset.disjoint_left.mpr fun B h1 h2 ↦ by
    have hc1 := (Finset.mem_filter.mp h1).2; have hc2 := (Finset.mem_filter.mp h2).2; omega
  have hgap_nn : ∀ k : Fin I, 0 ≤ s k - prevCoord s k := fun k ↦ by
    rw [prevCoord_def]; split_ifs with hk
    · exact sub_nonneg.mpr (hs_pos'.2 (Fin.mk_lt_mk.mpr (by omega))).le
    · rw [sub_zero]; exact (hs_pos'.1 k).le
  have hP2_ne : ∀ B ∈ P2, B.Nonempty := fun B hB ↦
    Finset.card_pos.mp (by have := (Finset.mem_filter.mp hB).2; omega)
  have hP2_le : (∏ B ∈ P2, |blockDeriv (fbmVarKernel H a) B s|) ≤
      18 ^ P2.card * ∏ k ∈ pairUpperSet P, (s k - prevCoord s k) ^ (2 * H - 2) := by
    have hterm : ∀ B ∈ P2, |blockDeriv (fbmVarKernel H a) B s| ≤
        18 * if hB : B.Nonempty then (s (B.max' hB) - prevCoord s (B.max' hB)) ^ (2 * H - 2)
          else 1 := fun B hB ↦ by
      have hB2 := (Finset.mem_filter.mp hB).2
      have hBne := hP2_ne B hB
      simp only [hBne, ↓reduceDIte]
      have hmin_lt : B.min' hBne < B.max' hBne := by
        refine lt_of_le_of_ne (Finset.min'_le _ _ (Finset.max'_mem B hBne)) fun heq ↦ ?_
        have hsub1 : B ⊆ {B.min' hBne} := fun x hx ↦ Finset.mem_singleton.mpr
          (le_antisymm ((Finset.le_max' B x hx).trans_eq heq.symm) (Finset.min'_le B x hx))
        have := Finset.card_le_card hsub1; simp only [Finset.card_singleton] at this; omega
      have hbd_eq : blockDeriv (fbmVarKernel H a) B s =
          partialDeriv (B.min' hBne) (partialDeriv (B.max' hBne) (fbmVarKernel H a)) s := by
        rw [blockDeriv_def]; simp [hB2]
      rw [hbd_eq]
      exact (abs_partialDeriv2_fbmVarKernel_le_supercritical hH0 hH1 a hs_pos hmin_lt).trans
        (mul_le_mul_of_nonneg_right h2max (Real.rpow_nonneg (hgap_nn _) _))
    have hbij : (∏ B ∈ P2,
        if hB : B.Nonempty then (s (B.max' hB) - prevCoord s (B.max' hB)) ^ (2 * H - 2) else 1) =
        ∏ k ∈ pairUpperSet P, (s k - prevCoord s k) ^ (2 * H - 2) :=
      Finset.prod_bij (fun B hB ↦ B.max' (hP2_ne B hB))
        (fun B hB ↦ by
          rw [pairUpperSet, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, B, (Finset.mem_filter.mp hB).1,
            (Finset.mem_filter.mp hB).2, hP2_ne B hB, rfl⟩)
        (fun B₁ h1 B₂ h2 heq ↦ by
          by_contra hne
          exact Finset.disjoint_left.mp
            ((mem_twoPartitions_iff.mp hP).2.1 B₁ (Finset.mem_filter.mp h1).1
              B₂ (Finset.mem_filter.mp h2).1 hne)
            (Finset.max'_mem B₁ (hP2_ne B₁ h1)) (heq ▸ Finset.max'_mem B₂ (hP2_ne B₂ h2)))
        (fun k hk ↦ by
          rw [pairUpperSet, Finset.mem_filter] at hk
          obtain ⟨B, hBP, hB2, _, rfl⟩ := hk.2
          exact ⟨B, Finset.mem_filter.mpr ⟨hBP, hB2⟩, rfl⟩)
        (fun B hB ↦ by simp [hP2_ne B hB])
    calc (∏ B ∈ P2, |blockDeriv (fbmVarKernel H a) B s|)
        ≤ ∏ B ∈ P2, (18 * if hB : B.Nonempty then
            (s (B.max' hB) - prevCoord s (B.max' hB)) ^ (2 * H - 2) else 1) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) hterm
      _ = 18 ^ P2.card * ∏ k ∈ pairUpperSet P, (s k - prevCoord s k) ^ (2 * H - 2) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, hbij]
  have hP1_le : (∏ B ∈ P1, |blockDeriv (fbmVarKernel H a) B s|) ≤
      (36 * (q : ℝ)) ^ P1.card *
        ∏ _B ∈ P1, ∑ j ∈ jstarSet a, (s j - prevCoord s j) ^ (2 * H - 1) := by
    calc (∏ B ∈ P1, |blockDeriv (fbmVarKernel H a) B s|)
        ≤ ∏ _B ∈ P1, (36 * (q : ℝ) *
            ∑ j ∈ jstarSet a, (s j - prevCoord s j) ^ (2 * H - 1)) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun B hB ↦ ?_
          obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hB).2
          rw [blockDeriv_singleton]
          exact (abs_partialDeriv_fbmVarKernel_le_supercritical hH0 hH1 a hs_pos i).trans
            (mul_le_mul_of_nonneg_right h2maxI
              (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (hgap_nn j) _))
      _ = (36 * (q : ℝ)) ^ P1.card *
            ∏ _B ∈ P1, ∑ j ∈ jstarSet a, (s j - prevCoord s j) ^ (2 * H - 1) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hcard_le : P2.card + P1.card ≤ q := by
    have heq : P1.card + P2.card = P.card :=
      (Finset.card_union_of_disjoint hP_disj).symm.trans (congrArg Finset.card hP_split.symm)
    have hP_le : P.card ≤ q := (card_le_of_mem_twoPartitions hP).trans hS_le
    omega
  have hq_real : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h18_le : (18 : ℝ) ≤ 36 * (q : ℝ) := by linarith
  have hconst_le : (18 : ℝ) ^ P2.card * (36 * (q : ℝ)) ^ P1.card ≤ (36 * (q : ℝ)) ^ q :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h18_le _) (by positivity)).trans <|
      by rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) hcard_le
  have hP2_nn : 0 ≤ ∏ k ∈ pairUpperSet P, (s k - prevCoord s k) ^ (2 * H - 2) :=
    Finset.prod_nonneg fun k _ ↦ Real.rpow_nonneg (hgap_nn k) _
  have hP1_nn : 0 ≤ ∏ _B ∈ P1, ∑ j ∈ jstarSet a, (s j - prevCoord s j) ^ (2 * H - 1) :=
    Finset.prod_nonneg fun _ _ ↦ Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (hgap_nn j) _
  calc (∏ B ∈ P, |blockDeriv (fbmVarKernel H a) B s|)
      = (∏ B ∈ P2, |blockDeriv (fbmVarKernel H a) B s|) *
          (∏ B ∈ P1, |blockDeriv (fbmVarKernel H a) B s|) := by
        rw [hP_split, Finset.prod_union hP_disj, mul_comm]
    _ ≤ (18 ^ P2.card * ∏ k ∈ pairUpperSet P, (s k - prevCoord s k) ^ (2 * H - 2)) *
          ((36 * (q : ℝ)) ^ P1.card *
            ∏ _B ∈ P1, ∑ j ∈ jstarSet a, (s j - prevCoord s j) ^ (2 * H - 1)) :=
        mul_le_mul hP2_le hP1_le (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
          (mul_nonneg (pow_nonneg (by norm_num) _) hP2_nn)
    _ ≤ (36 * (q : ℝ)) ^ q *
          (∏ k ∈ pairUpperSet P, (s k - prevCoord s k) ^ (2 * H - 2)) *
          (∏ _B ∈ P1, ∑ j ∈ jstarSet a, (s j - prevCoord s j) ^ (2 * H - 1)) :=
        (by ring : (18 ^ P2.card * ∏ k ∈ pairUpperSet P, (s k - prevCoord s k) ^ (2 * H - 2)) *
            ((36 * (q : ℝ)) ^ P1.card *
              ∏ _B ∈ P1, ∑ j ∈ jstarSet a, (s j - prevCoord s j) ^ (2 * H - 1)) =
            (18 ^ P2.card * (36 * (q : ℝ)) ^ P1.card) *
              (∏ k ∈ pairUpperSet P, (s k - prevCoord s k) ^ (2 * H - 2)) *
              (∏ _B ∈ P1, ∑ j ∈ jstarSet a, (s j - prevCoord s j) ^ (2 * H - 1))).le.trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst_le hP2_nn) hP1_nn)

private lemma integral_Ioo_rpow_supercritical {H T : ℝ} (hH0 : 1 / 2 < H) (hT : 0 < T) :
    ∫ t in Set.Ioo (0 : ℝ) T, t ^ (2 * H - 2) = (2 * H - 1)⁻¹ * T ^ (2 * H - 1) := by
  have h1 : ∫ t in Set.Ioo (0 : ℝ) T, t ^ (2 * H - 2) = ∫ t in (0 : ℝ)..T, t ^ (2 * H - 2) := by
    rw [intervalIntegral.integral_of_le hT.le, MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
  rw [h1, integral_rpow (Or.inl (by linarith : (-1 : ℝ) < 2 * H - 2)),
    show (2 * H - 2 + 1 : ℝ) = 2 * H - 1 by ring,
    Real.zero_rpow (by linarith : 2 * H - 1 ≠ 0), sub_zero, div_eq_inv_mul]

private lemma partition_integral_smallT_le {I q : ℕ} {H c T : ℝ} (hH0 : 1 / 2 < H)
    (hH1 : H < 1) (hc : 0 < c) (hT : 0 < T) (hT1 : T ≤ 1) (hq : 1 ≤ q) (hI_le : I ≤ 2 * q)
    {S : Finset (Fin I)} (hS_le : S.card ≤ q) {P : Finset (Finset (Fin I))}
    (hP : P ∈ twoPartitions S) (Jstar : Finset (Fin I))
    {f : (Fin I → ℝ) → ℝ} (hf_int : IntegrableOn f (simplexDelta I T) volume)
    (hf_le : ∀ s ∈ simplexDelta I T,
      f s ≤ (36 * (q : ℝ)) ^ q *
        (∏ k ∈ Jstar, Real.exp (-c * (s k - prevCoord s k) ^ (2 * H))) *
        (∏ k ∈ pairUpperSet P, (s k - prevCoord s k) ^ (2 * H - 2)) *
        (∏ _B ∈ P.filter (·.card = 1),
          ∑ j ∈ Jstar, (s j - prevCoord s j) ^ (2 * H - 1))) :
    ∫ s in simplexDelta I T, f s ≤
      (36 * (q : ℝ)) ^ q * (2 * (q : ℝ)) ^ q * ((2 * H - 1)⁻¹) ^ q * T ^ (I - S.card) := by
  let U := pairUpperSet P; let P1 := P.filter (·.card = 1); let e := diffEquiv I
  have hmp : MeasurePreserving e volume volume := measurePreserving_diffLinearMap I
  let g1 : (Fin I → ℝ) → ℝ := fun d ↦ ∏ k : Fin I, if k ∈ U then (d k) ^ (2 * H - 2) else 1
  let box1 : Set (Fin I → ℝ) := Set.univ.pi (fun _ : Fin I ↦ Set.Ioo (0 : ℝ) T)
  have hpi : (volume.restrict box1 : Measure (Fin I → ℝ)) =
      Measure.pi (fun _ : Fin I ↦ volume.restrict (Set.Ioo (0 : ℝ) T)) := by
    dsimp only [box1]; rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  have hfac_int : ∀ k : Fin I, Integrable
      (fun t : ℝ ↦ if k ∈ U then t ^ (2 * H - 2) else 1)
      (volume.restrict (Set.Ioo (0 : ℝ) T)) := fun k ↦ by
    split_ifs
    · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    · exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
  have hbox_int : IntegrableOn g1 box1 := by
    rw [IntegrableOn, hpi]; exact Integrable.fintype_prod hfac_int
  have hsub : e.symm ⁻¹' simplexDelta I T ⊆ box1 :=
    diffEquiv_symm_preimage_subset_box _ fun _ ↦ Set.Subset.rfl
  have hg1_int : IntegrableOn (fun s ↦ g1 (e s)) (simplexDelta I T) := by
    have hpre : e ⁻¹' (e.symm ⁻¹' simplexDelta I T) = simplexDelta I T := by ext v; simp
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage e.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mpr
      (hbox_int.mono_set hsub)
  have hpw : ∀ s ∈ simplexDelta I T, f s ≤ (36 * (q : ℝ)) ^ q * (2 * (q : ℝ)) ^ q * g1 (e s) :=
    fun s hs ↦ by
      have hd_mem : e s ∈ box1 := by
        have hmem : s ∈ simplexDelta I T := hs
        rw [show s = e.symm (e s) from (e.symm_apply_apply s).symm] at hmem; exact hsub hmem
      have hd_pos : ∀ k, 0 < e s k := fun k ↦ (hd_mem k (Set.mem_univ k)).1
      have hd_lt : ∀ k, e s k < T := fun k ↦ (hd_mem k (Set.mem_univ k)).2
      have hexp_le : (∏ k ∈ Jstar, Real.exp (-c * (e s k) ^ (2 * H))) ≤ 1 :=
        Finset.prod_le_one₀ (fun k _ ↦ (Real.exp_pos _).le) fun k _ ↦ by
          rw [Real.exp_le_one_iff]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
            (Real.rpow_nonneg (hd_pos k).le _)
      have hsum_le : (∑ j ∈ Jstar, (e s j) ^ (2 * H - 1)) ≤ 2 * (q : ℝ) :=
        (Finset.sum_le_sum fun j _ ↦ Real.rpow_le_one (hd_pos j).le ((hd_lt j).le.trans hT1)
          (by linarith)).trans <| by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast (Finset.card_le_univ Jstar).trans (by rw [Fintype.card_fin]; exact hI_le)
      have hP1_le_pow : (∏ _B ∈ P1, ∑ j ∈ Jstar, (e s j) ^ (2 * H - 1)) ≤ (2 * (q : ℝ)) ^ q :=
        (Finset.prod_le_prod₀
          (fun _ _ ↦ Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hd_pos k).le _)
          (fun _ _ ↦ hsum_le)).trans <| by
            rw [Finset.prod_const]
            have hge1 : (1 : ℝ) ≤ 2 * (q : ℝ) := by
              have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
              linarith
            exact pow_le_pow_right₀ hge1
              ((Finset.card_filter_le P _).trans ((card_le_of_mem_twoPartitions hP).trans hS_le))
      have hg1_eq : (∏ k ∈ U, (e s k) ^ (2 * H - 2)) = g1 (e s) := by
        dsimp only [g1]
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
          Finset.univ_inter]
      have hg1_nn : 0 ≤ g1 (e s) := Finset.prod_nonneg fun k _ ↦ by
        split_ifs <;> [exact Real.rpow_nonneg (hd_pos k).le _; exact zero_le_one]
      have hfs := hf_le s hs
      change f s ≤ (36 * (q : ℝ)) ^ q * (∏ k ∈ Jstar, Real.exp (-c * (e s k) ^ (2 * H))) *
          (∏ k ∈ U, (e s k) ^ (2 * H - 2)) *
          (∏ _B ∈ P1, ∑ j ∈ Jstar, (e s j) ^ (2 * H - 1)) at hfs
      refine hfs.trans ?_; rw [hg1_eq]
      calc (36 * (q : ℝ)) ^ q * (∏ k ∈ Jstar, Real.exp (-c * (e s k) ^ (2 * H))) * g1 (e s) *
              (∏ _B ∈ P1, ∑ j ∈ Jstar, (e s j) ^ (2 * H - 1))
          ≤ (36 * (q : ℝ)) ^ q * 1 * g1 (e s) * (2 * (q : ℝ)) ^ q :=
            mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp_le (by positivity)) hg1_nn) hP1_le_pow
              (Finset.prod_nonneg fun _ _ ↦ Finset.sum_nonneg fun j _ ↦
                Real.rpow_nonneg (hd_pos j).le _) (by positivity)
        _ = (36 * (q : ℝ)) ^ q * (2 * (q : ℝ)) ^ q * g1 (e s) := by ring
  have hmono_int := setIntegral_mono_on hf_int (hg1_int.const_mul _)
    (measurableSet_simplexDelta I T) hpw
  rw [integral_const_mul] at hmono_int
  have hchg : (∫ s in simplexDelta I T, g1 (e s)) = ∫ d in e.symm ⁻¹' simplexDelta I T, g1 d := by
    have hpre : e ⁻¹' (e.symm ⁻¹' simplexDelta I T) = simplexDelta I T := by ext v; simp
    conv_lhs => rw [← hpre]
    exact hmp.setIntegral_preimage_emb e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      g1 (e.symm ⁻¹' simplexDelta I T)
  have hbox_mono : ∫ d in e.symm ⁻¹' simplexDelta I T, g1 d ≤ ∫ d in box1, g1 d :=
    setIntegral_mono_set hbox_int
      ((ae_restrict_iff' (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)).mpr
        (Filter.Eventually.of_forall fun d hd ↦ Finset.prod_nonneg fun k _ ↦ by
          split_ifs <;> [exact Real.rpow_nonneg (hd k (Set.mem_univ k)).1.le _; exact zero_le_one]))
      (Filter.Eventually.of_forall hsub)
  have hprod_int : ∫ d in box1, g1 d =
      ∏ k : Fin I, ∫ t in Set.Ioo (0 : ℝ) T, (if k ∈ U then t ^ (2 * H - 2) else 1) := by
    change ∫ d in box1, ∏ k : Fin I, (if k ∈ U then (d k) ^ (2 * H - 2) else 1) = _
    rw [hpi]
    exact integral_fintype_prod_eq_prod (E := fun _ : Fin I ↦ ℝ)
      (fun k t ↦ if k ∈ U then t ^ (2 * H - 2) else 1)
  have hinv_ge1 : 1 ≤ (2 * H - 1)⁻¹ := (one_le_inv₀ (by linarith)).mpr (by linarith)
  have h1d_le : ∀ k : Fin I,
      (∫ t in Set.Ioo (0 : ℝ) T, if k ∈ U then t ^ (2 * H - 2) else 1) ≤
        if k ∈ S then (2 * H - 1)⁻¹ else T := fun k ↦ by
    by_cases hkU : k ∈ U
    · simp only [hkU, pairUpperSet_subset hP hkU, ↓reduceIte,
        integral_Ioo_rpow_supercritical hH0 hT]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Real.rpow_le_one hT.le hT1 (by linarith) : T ^ (2 * H - 1) ≤ 1) (by positivity)
    · simp only [hkU, ↓reduceIte, setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_real_Ioo_of_le hT.le, sub_zero]
      split_ifs <;> [exact hT1.trans hinv_ge1; exact le_rfl]
  have hprod_bound : (∏ k : Fin I, ∫ t in Set.Ioo (0 : ℝ) T,
        if k ∈ U then t ^ (2 * H - 2) else 1) ≤ ((2 * H - 1)⁻¹) ^ q * T ^ (I - S.card) :=
    (Finset.prod_le_prod₀ (fun _ _ ↦ setIntegral_nonneg measurableSet_Ioo fun _ ht ↦ by
      split_ifs <;> [exact Real.rpow_nonneg ht.1.le _; exact zero_le_one])
      (fun k _ ↦ h1d_le k)).trans <| by
        have h1 : Finset.univ.filter (fun k : Fin I ↦ k ∈ S) = S := by ext; simp
        have h2 : Finset.univ.filter (fun k : Fin I ↦ k ∉ S) = Finset.univ \ S := by ext; simp
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, h1, h2,
          Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hinv_ge1 hS_le) (pow_nonneg hT.le _)
  calc ∫ s in simplexDelta I T, f s
      ≤ (36 * (q : ℝ)) ^ q * (2 * (q : ℝ)) ^ q * ∫ s in simplexDelta I T, g1 (e s) := hmono_int
    _ ≤ (36 * (q : ℝ)) ^ q * (2 * (q : ℝ)) ^ q * (((2 * H - 1)⁻¹) ^ q * T ^ (I - S.card)) :=
        mul_le_mul_of_nonneg_left ((hchg ▸ hbox_mono).trans (hprod_int ▸ hprod_bound))
          (by positivity)
    _ = (36 * (q : ℝ)) ^ q * (2 * (q : ℝ)) ^ q * ((2 * H - 1)⁻¹) ^ q * T ^ (I - S.card) := by ring

private noncomputable def largeTMomentTerm (H c : ℝ) (u m : ℕ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ),
    t ^ ((u : ℝ) * (2 * H - 2) + (m : ℝ) * (2 * H - 1)) * Real.exp (-c * t ^ (2 * H))

private noncomputable def largeTMomentConst (H c : ℝ) (q : ℕ) : ℝ :=
  1 + ∑ u ∈ Finset.range 2, ∑ m ∈ Finset.range (q + 1), largeTMomentTerm H c u m

private lemma one_le_largeTMomentConst (H c : ℝ) (q : ℕ) : 1 ≤ largeTMomentConst H c q := by
  dsimp only [largeTMomentConst]
  have hnn : 0 ≤ ∑ u ∈ Finset.range 2, ∑ m ∈ Finset.range (q + 1), largeTMomentTerm H c u m :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      setIntegral_nonneg measurableSet_Ioi fun t ht ↦
        mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
  linarith

private lemma partition_integral_largeT_le {I q : ℕ} {H c T : ℝ} (hH0 : 1 / 2 < H)
    (hH1 : H < 1) (hc : 0 < c) (hT1 : 1 < T) (hq : 1 ≤ q) (hI_le : I ≤ 2 * q)
    {S : Finset (Fin I)} (hS_le : S.card ≤ q) (hS_last : ∀ i ∈ S, i.1 + 1 < I)
    (hS_sep : ∀ i j : Fin I, i ∈ S → j ∈ S → i < j → i.1 + 1 < j.1)
    {P : Finset (Finset (Fin I))} (hP : P ∈ twoPartitions S) (Jstar : Finset (Fin I))
    (hJstar_adj : ∀ i : Fin I, ∀ hi : i.1 + 1 < I,
      i ∈ Jstar ∨ (⟨i.1 + 1, hi⟩ : Fin I) ∈ Jstar)
    {f : (Fin I → ℝ) → ℝ} (hf_int : IntegrableOn f (simplexDelta I T) volume)
    (hf_le : ∀ s ∈ simplexDelta I T,
      f s ≤ (36 * (q : ℝ)) ^ q *
        (∏ k ∈ Jstar, Real.exp (-c * (s k - prevCoord s k) ^ (2 * H))) *
        (∏ k ∈ pairUpperSet P, (s k - prevCoord s k) ^ (2 * H - 2)) *
        (∏ _B ∈ P.filter (·.card = 1),
          ∑ j ∈ Jstar, (s j - prevCoord s j) ^ (2 * H - 1))) :
    ∫ s in simplexDelta I T, f s ≤
      (36 * (q : ℝ)) ^ q * (2 * (q : ℝ)) ^ q * (largeTMomentConst H c q) ^ (2 * q) *
        ((2 * H - 1)⁻¹) ^ (2 * q) * T ^ (I - S.card) := by
  classical
  have hT : 0 < T := zero_lt_one.trans hT1
  let U := pairUpperSet P; let P1 := P.filter (·.card = 1); let e := diffEquiv I
  have hmp : MeasurePreserving e volume volume := measurePreserving_diffLinearMap I
  let piJ : Finset (P1 → Fin I) := Fintype.piFinset (fun _ : P1 ↦ Jstar)
  let uInd : Fin I → ℕ := fun k ↦ if k ∈ U then 1 else 0
  let mult : (P1 → Fin I) → Fin I → ℕ := fun φ k ↦ (Finset.univ.filter fun B : P1 ↦ φ B = k).card
  let gPhi : (P1 → Fin I) → Fin I → ℝ → ℝ := fun φ k t ↦
    if k ∈ Jstar then
      t ^ ((uInd k : ℝ) * (2 * H - 2) + (mult φ k : ℝ) * (2 * H - 1)) * Real.exp (-c * t ^ (2 * H))
    else t ^ ((uInd k : ℝ) * (2 * H - 2))
  let GPhi : (P1 → Fin I) → (Fin I → ℝ) → ℝ := fun φ d ↦ ∏ k : Fin I, gPhi φ k (d k)
  let box2 : Set (Fin I → ℝ) :=
    Set.univ.pi (fun k : Fin I ↦ if k ∈ Jstar then Set.Ioi (0 : ℝ) else Set.Ioo (0 : ℝ) T)
  have hpi : (volume.restrict box2 : Measure (Fin I → ℝ)) =
      Measure.pi (fun k : Fin I ↦
        volume.restrict (if k ∈ Jstar then Set.Ioi (0 : ℝ) else Set.Ioo (0 : ℝ) T)) := by
    dsimp only [box2]; rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  have hsub : e.symm ⁻¹' simplexDelta I T ⊆ box2 :=
    diffEquiv_symm_preimage_subset_box _ fun k ↦ by
      split_ifs <;> [exact fun _ h ↦ h.1; exact Set.Subset.rfl]
  have hbox_int : ∀ φ ∈ piJ, IntegrableOn (GPhi φ) box2 := fun φ _ ↦ by
    rw [IntegrableOn, hpi]
    refine Integrable.fintype_prod fun k ↦ ?_
    dsimp only [gPhi]; split_ifs with hkJ
    · have hexp_gt : -1 < (uInd k : ℝ) * (2 * H - 2) + (mult φ k : ℝ) * (2 * H - 1) := by
        have hu : (uInd k : ℝ) ≤ 1 := by dsimp only [uInd]; split_ifs <;> norm_num
        have h1 : 2 * H - 2 ≤ (uInd k : ℝ) * (2 * H - 2) := by
          nlinarith [show 2 * H - 2 < 0 by linarith]
        have h2 : 0 ≤ (mult φ k : ℝ) * (2 * H - 1) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
        linarith
      simpa [IntegrableOn, neg_mul] using
        integrableOn_rpow_mul_exp_neg_mul_rpow hexp_gt (by linarith) hc
    · by_cases hkU : k ∈ U
      · simp only [uInd, hkU, ↓reduceIte, Nat.cast_one, one_mul]
        exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))
      · simp only [uInd, hkU, ↓reduceIte, Nat.cast_zero, zero_mul, Real.rpow_zero]
        exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
  have hG_int : ∀ φ ∈ piJ, IntegrableOn (fun s ↦ GPhi φ (e s)) (simplexDelta I T) := fun φ hφ ↦ by
    have hpre : e ⁻¹' (e.symm ⁻¹' simplexDelta I T) = simplexDelta I T := by ext v; simp
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage e.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mpr
      ((hbox_int φ hφ).mono_set hsub)
  have hG_eq : ∀ φ ∈ piJ, ∀ d : Fin I → ℝ, (∀ k, 0 < d k) →
      (∏ k ∈ Jstar, Real.exp (-c * (d k) ^ (2 * H))) * (∏ k ∈ U, (d k) ^ (2 * H - 2)) *
        (∏ B : P1, (d (φ B)) ^ (2 * H - 1)) = GPhi φ d := fun φ hφ d hd ↦ by
    have hmult0 : ∀ k, k ∉ Jstar → mult φ k = 0 := fun k hk ↦ by
      dsimp only [mult]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro B _ hBk; exact hk (hBk ▸ Fintype.mem_piFinset.mp hφ B)
    have hexp_all : (∏ k ∈ Jstar, Real.exp (-c * (d k) ^ (2 * H))) =
        ∏ k : Fin I, (if k ∈ Jstar then Real.exp (-c * (d k) ^ (2 * H)) else 1) := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
    have hU_all : (∏ k ∈ U, (d k) ^ (2 * H - 2)) =
        ∏ k : Fin I, (d k) ^ ((uInd k : ℝ) * (2 * H - 2)) := by
      rw [show (∏ k ∈ U, (d k) ^ (2 * H - 2)) =
            ∏ k : Fin I, (if k ∈ U then (d k) ^ (2 * H - 2) else 1) by
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
            Finset.univ_inter]]
      refine Finset.prod_congr rfl fun k _ ↦ ?_; dsimp only [uInd]; split_ifs <;> simp
    have hP1_all : (∏ B : P1, (d (φ B)) ^ (2 * H - 1)) =
        ∏ k : Fin I, (d k) ^ ((mult φ k : ℝ) * (2 * H - 1)) := by
      rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := φ) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have heqB : (∏ B ∈ Finset.univ.filter (fun B : P1 ↦ φ B = k), (d (φ B)) ^ (2 * H - 1)) =
          ∏ _B ∈ Finset.univ.filter (fun B : P1 ↦ φ B = k), (d k) ^ (2 * H - 1) :=
        Finset.prod_congr rfl fun B hB ↦ by rw [(Finset.mem_filter.mp hB).2]
      rw [heqB, Finset.prod_const, ← Real.rpow_natCast, ← Real.rpow_mul (hd k).le, mul_comm]
    rw [hexp_all, hU_all, hP1_all, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    dsimp only [gPhi]; by_cases hkJ : k ∈ Jstar
    · simp only [hkJ, ↓reduceIte]; rw [Real.rpow_add (hd k)]; ring
    · simp only [hkJ, ↓reduceIte, hmult0 k hkJ, Nat.cast_zero, zero_mul, Real.rpow_zero,
        mul_one, one_mul]
  have hpw : ∀ s ∈ simplexDelta I T,
      f s ≤ (36 * (q : ℝ)) ^ q * ∑ φ ∈ piJ, GPhi φ (e s) := fun s hs ↦ by
    have hd_mem : e s ∈ box2 := by
      have hmem : s ∈ simplexDelta I T := hs
      rw [show s = e.symm (e s) from (e.symm_apply_apply s).symm] at hmem; exact hsub hmem
    have hd_pos : ∀ k, 0 < e s k := fun k ↦ by
      have hk := hd_mem k (Set.mem_univ k); dsimp only at hk
      by_cases hkJ : k ∈ Jstar
      · simp only [hkJ, ↓reduceIte] at hk; exact hk
      · simp only [hkJ, ↓reduceIte] at hk; exact hk.1
    have hexpand : (∏ _B ∈ P1, ∑ j ∈ Jstar, (e s j) ^ (2 * H - 1)) =
        ∑ φ ∈ piJ, ∏ B : P1, (e s (φ B)) ^ (2 * H - 1) := by
      rw [← Finset.prod_coe_sort P1, Finset.prod_univ_sum]
    have hfs := hf_le s hs
    change f s ≤ (36 * (q : ℝ)) ^ q * (∏ k ∈ Jstar, Real.exp (-c * (e s k) ^ (2 * H))) *
        (∏ k ∈ U, (e s k) ^ (2 * H - 2)) *
        (∏ _B ∈ P1, ∑ j ∈ Jstar, (e s j) ^ (2 * H - 1)) at hfs
    refine hfs.trans ?_; rw [hexpand, Finset.mul_sum, Finset.mul_sum]
    refine le_of_eq (Finset.sum_congr rfl fun φ hφ ↦ ?_)
    rw [mul_assoc ((36 * (q : ℝ)) ^ q), mul_assoc ((36 * (q : ℝ)) ^ q), hG_eq φ hφ (e s) hd_pos]
  have hmono_int := setIntegral_mono_on hf_int
    ((MeasureTheory.integrable_finsetSum piJ fun φ hφ ↦ hG_int φ hφ).const_mul _)
    (measurableSet_simplexDelta I T) hpw
  rw [integral_const_mul, MeasureTheory.integral_finsetSum piJ fun φ hφ ↦ hG_int φ hφ] at hmono_int
  have hS_le_Jstar : S.card ≤ Jstar.card := by
    let ψ : S → Fin I := fun x ↦ if x.1 ∈ Jstar then x.1 else ⟨x.1.1 + 1, hS_last x.1 x.2⟩
    have hψ_mem : ∀ x : S, ψ x ∈ Jstar := fun x ↦ by
      dsimp only [ψ]; split_ifs with h
      · exact h
      · exact (hJstar_adj x.1 (hS_last x.1 x.2)).resolve_left h
    have hψ_inj : Function.Injective ψ := fun x y hxy ↦ by
      by_contra hne
      have hval_ne : x.1.1 ≠ y.1.1 := fun hv ↦ hne (Subtype.ext (Fin.ext hv))
      have hsep1 := hS_sep x.1 y.1 x.2 y.2; have hsep2 := hS_sep y.1 x.1 y.2 x.2
      dsimp only [ψ] at hxy; split_ifs at hxy <;> simp only [Fin.ext_iff] at hxy <;> omega
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective
      (fun x : S ↦ (⟨ψ x, hψ_mem x⟩ : Jstar)) fun x y h ↦ hψ_inj (congrArg Subtype.val h)
  have hbox_meas : MeasurableSet box2 := MeasurableSet.univ_pi fun k ↦ by
    split_ifs <;> [exact measurableSet_Ioi; exact measurableSet_Ioo]
  have hinv_ge1 : 1 ≤ (2 * H - 1)⁻¹ := (one_le_inv₀ (by linarith)).mpr (by linarith)
  have hM0_ge1 : 1 ≤ largeTMomentConst H c q := one_le_largeTMomentConst H c q
  have hT_pow_le : T ^ (I - Jstar.card) ≤ T ^ (I - S.card) :=
    pow_le_pow_right₀ hT1.le (Nat.sub_le_sub_left hS_le_Jstar I)
  have hJstar_le : Jstar.card ≤ 2 * q :=
    (Finset.card_le_univ Jstar).trans (by rw [Fintype.card_fin]; exact hI_le)
  have heach_φ : ∀ φ ∈ piJ, ∫ s in simplexDelta I T, GPhi φ (e s) ≤
      (largeTMomentConst H c q) ^ (2 * q) * ((2 * H - 1)⁻¹) ^ (2 * q) * T ^ (I - S.card) := by
    intro φ hφ
    have hchg : (∫ s in simplexDelta I T, GPhi φ (e s)) =
        ∫ d in e.symm ⁻¹' simplexDelta I T, GPhi φ d := by
      have hpre : e ⁻¹' (e.symm ⁻¹' simplexDelta I T) = simplexDelta I T := by ext v; simp
      conv_lhs => rw [← hpre]
      exact hmp.setIntegral_preimage_emb e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
        (GPhi φ) (e.symm ⁻¹' simplexDelta I T)
    have hbox_mono : ∫ d in e.symm ⁻¹' simplexDelta I T, GPhi φ d ≤ ∫ d in box2, GPhi φ d :=
      setIntegral_mono_set (hbox_int φ hφ)
        ((ae_restrict_iff' hbox_meas).mpr (Filter.Eventually.of_forall fun d hd ↦
          Finset.prod_nonneg fun k _ ↦ by
            have hk := hd k (Set.mem_univ k)
            by_cases hkJ : k ∈ Jstar
            · simp only [gPhi, hkJ, ↓reduceIte] at hk ⊢
              exact mul_nonneg (Real.rpow_nonneg hk.le _) (Real.exp_pos _).le
            · simp only [gPhi, hkJ, ↓reduceIte] at hk ⊢
              exact Real.rpow_nonneg hk.1.le _))
        (Filter.Eventually.of_forall hsub)
    have hprod_int : ∫ d in box2, GPhi φ d =
        ∏ k : Fin I, ∫ t in (if k ∈ Jstar then Set.Ioi (0 : ℝ) else Set.Ioo (0 : ℝ) T),
          gPhi φ k t := by
      dsimp only [GPhi]; rw [hpi]
      exact integral_fintype_prod_eq_prod (E := fun _ : Fin I ↦ ℝ) (fun k t ↦ gPhi φ k t)
    have h1d_nn : ∀ k : Fin I,
        0 ≤ ∫ t in (if k ∈ Jstar then Set.Ioi (0 : ℝ) else Set.Ioo (0 : ℝ) T), gPhi φ k t :=
      fun k ↦ setIntegral_nonneg
        (by split_ifs <;> [exact measurableSet_Ioi; exact measurableSet_Ioo]) fun t ht ↦ by
          by_cases hkJ : k ∈ Jstar
          · simp only [gPhi, hkJ, ↓reduceIte] at ht ⊢
            exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
          · simp only [gPhi, hkJ, ↓reduceIte] at ht ⊢; exact Real.rpow_nonneg ht.1.le _
    have h1d_le : ∀ k : Fin I,
        (∫ t in (if k ∈ Jstar then Set.Ioi (0 : ℝ) else Set.Ioo (0 : ℝ) T), gPhi φ k t) ≤
          if k ∈ Jstar then largeTMomentConst H c q else (2 * H - 1)⁻¹ * T := fun k ↦ by
      by_cases hkJ : k ∈ Jstar
      · simp only [hkJ, ↓reduceIte, gPhi]
        have hu_mem : uInd k ∈ Finset.range 2 := by
          rw [Finset.mem_range]; dsimp only [uInd]; split_ifs <;> omega
        have hm_mem : mult φ k ∈ Finset.range (q + 1) := by
          rw [Finset.mem_range]
          have h1 : mult φ k ≤ Fintype.card P1 :=
            (Finset.card_filter_le Finset.univ _).trans_eq Finset.card_univ
          have h2 : P1.card ≤ q :=
            (Finset.card_filter_le P _).trans ((card_le_of_mem_twoPartitions hP).trans hS_le)
          rw [Fintype.card_coe] at h1; omega
        have hnn : ∀ u m, 0 ≤ largeTMomentTerm H c u m := fun u m ↦
          setIntegral_nonneg measurableSet_Ioi fun t ht ↦
            mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
        have h2 : largeTMomentTerm H c (uInd k) (mult φ k) ≤
            ∑ u ∈ Finset.range 2, ∑ m ∈ Finset.range (q + 1), largeTMomentTerm H c u m :=
          (Finset.single_le_sum (fun m _ ↦ hnn _ m) hm_mem).trans
            (Finset.single_le_sum (fun u _ ↦ Finset.sum_nonneg fun m _ ↦ hnn u m) hu_mem)
        change largeTMomentTerm H c (uInd k) (mult φ k) ≤ largeTMomentConst H c q
        dsimp only [largeTMomentConst]; linarith
      · simp only [hkJ, ↓reduceIte, gPhi]
        by_cases hkU : k ∈ U
        · simp only [uInd, hkU, ↓reduceIte, Nat.cast_one, one_mul,
            integral_Ioo_rpow_supercritical hH0 hT]
          exact mul_le_mul_of_nonneg_left
            ((Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith)).trans_eq
              (Real.rpow_one T)) (by positivity)
        · simp only [uInd, hkU, ↓reduceIte, Nat.cast_zero, zero_mul, Real.rpow_zero,
            setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le hT.le, sub_zero]
          exact le_mul_of_one_le_left hT.le hinv_ge1
    calc ∫ s in simplexDelta I T, GPhi φ (e s)
        ≤ ∏ k : Fin I, ∫ t in (if k ∈ Jstar then Set.Ioi (0 : ℝ) else Set.Ioo (0 : ℝ) T),
            gPhi φ k t := (hchg ▸ hbox_mono).trans_eq hprod_int
      _ ≤ ∏ k : Fin I, (if k ∈ Jstar then largeTMomentConst H c q else (2 * H - 1)⁻¹ * T) :=
          Finset.prod_le_prod₀ (fun k _ ↦ h1d_nn k) (fun k _ ↦ h1d_le k)
      _ = (largeTMomentConst H c q) ^ Jstar.card * ((2 * H - 1)⁻¹ * T) ^ (I - Jstar.card) := by
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const,
            show Finset.univ.filter (fun k : Fin I ↦ k ∈ Jstar) = Jstar by ext; simp,
            show Finset.univ.filter (fun k : Fin I ↦ k ∉ Jstar) = Finset.univ \ Jstar by ext; simp,
            Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      _ ≤ (largeTMomentConst H c q) ^ (2 * q) * ((2 * H - 1)⁻¹) ^ (2 * q) * T ^ (I - S.card) := by
          rw [mul_pow, ← mul_assoc]
          exact mul_le_mul (mul_le_mul (pow_le_pow_right₀ hM0_ge1 hJstar_le)
            (pow_le_pow_right₀ hinv_ge1 ((Nat.sub_le I Jstar.card).trans hI_le))
            (by positivity) (by positivity)) hT_pow_le (pow_nonneg hT.le _) (by positivity)
  have hpiJ_card : (piJ.card : ℝ) ≤ (2 * (q : ℝ)) ^ q := by
    have hP1_le : P1.card ≤ q :=
      (Finset.card_filter_le P _).trans ((card_le_of_mem_twoPartitions hP).trans hS_le)
    rw [show piJ.card = Jstar.card ^ P1.card by
      dsimp only [piJ]; rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
        Fintype.card_coe]]
    exact_mod_cast (Nat.pow_le_pow_left hJstar_le _).trans (Nat.pow_le_pow_right (by omega) hP1_le)
  calc ∫ s in simplexDelta I T, f s
      ≤ (36 * (q : ℝ)) ^ q * ∑ φ ∈ piJ, ∫ s in simplexDelta I T, GPhi φ (e s) := hmono_int
    _ ≤ (36 * (q : ℝ)) ^ q * ((piJ.card : ℝ) * ((largeTMomentConst H c q) ^ (2 * q) *
          ((2 * H - 1)⁻¹) ^ (2 * q) * T ^ (I - S.card))) :=
        mul_le_mul_of_nonneg_left ((Finset.sum_le_sum heach_φ).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul])) (by positivity)
    _ ≤ (36 * (q : ℝ)) ^ q * ((2 * (q : ℝ)) ^ q *
          ((largeTMomentConst H c q) ^ (2 * q) * ((2 * H - 1)⁻¹) ^ (2 * q) * T ^ (I - S.card))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpiJ_card (by positivity))
          (by positivity)
    _ = (36 * (q : ℝ)) ^ q * (2 * (q : ℝ)) ^ q * (largeTMomentConst H c q) ^ (2 * q) *
          ((2 * H - 1)⁻¹) ^ (2 * q) * T ^ (I - S.card) := by ring

private lemma t_exp_sum_eq {q : ℕ} (σ : SigmaChoice q)
    {ε : Fin (2 * q) → ℤ} (hε : ε ∈ rademacherSet (2 * q)) :
    (2 * q - (J1 σ ∪ J2 σ).card - (nonZeroPositions (applySigmaSigns σ ε)).card) +
      ((nonZeroPositions (applySigmaSigns σ ε)).card - (sigmaDiffSet σ ε).card) = q := by
  have hI_le_act : (nonZeroPositions (applySigmaSigns σ ε)).card ≤
      (activePositions (applySigmaSigns σ ε)).card :=
    Finset.card_le_card fun i hi ↦ by
      obtain ⟨z, hz, _⟩ := mem_nonZeroPositions_iff.mp hi
      rw [mem_activePositions_iff]; simp [hz]
  have hact := card_activePositions_applySigmaSigns σ ε
  have hS_card := card_sigmaDiffSet σ hε
  have hS_le_I : (sigmaDiffSet σ ε).card ≤ (nonZeroPositions (applySigmaSigns σ ε)).card :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have hJ := card_J1_union_J2_add_J3 σ
  omega

/-- **Uniform supercritical oscillatory integral bound (`1 / 2 < H < 1`)**: for `1 / 2 < H < 1`
and `1 ≤ q`, there exists `C > 0` such that
`‖sigmaOscIntegral T lam σ ε (fbmGaussianExp H (fun i ↦ some (ε i)))‖ ≤ C * T ^ q`
for all `0 < T`, `lam : ℝ`, `ε ∈ rademacherZeroSum q`, and `σ : SigmaChoice q`. -/
theorem norm_sigmaOscIntegral_supercritical_le {H : ℝ} (hH0 : 1 / 2 < H) (hH1 : H < 1)
    {q : ℕ} (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 0 < T → ∀ (lam : ℝ) {ε : Fin (2 * q) → ℤ},
      ε ∈ rademacherZeroSum q → ∀ (σ : SigmaChoice q),
      ‖sigmaOscIntegral T lam σ ε (fbmGaussianExp H (fun i ↦ some (ε i)))‖ ≤ C * T ^ q := by
  obtain ⟨C₀, hC₀_pos, hC₀_le, hSLND⟩ := fbmCov_strongLocalNondeterminism (by linarith) hH1
  let c : ℝ := 2 * Real.pi ^ 2 * (C₀ ^ (2 * q - 1) / ((2 * q : ℕ) : ℝ))
  have hc_pos : 0 < c := mul_pos (by positivity) (div_pos (pow_pos hC₀_pos _) (by positivity))
  let M₀ : ℝ := largeTMomentConst H c q
  let K_P : ℝ := (36 * (q : ℝ)) ^ q * (2 * (q : ℝ)) ^ q * M₀ ^ (2 * q) *
    ((2 * H - 1)⁻¹) ^ (2 * q)
  have hKP_pos : 0 < K_P := by
    have : 0 < 2 * H - 1 := by linarith
    have : 0 < (q : ℝ) := by exact_mod_cast hq
    have : 1 ≤ M₀ := one_le_largeTMomentConst H c q
    positivity
  let C : ℝ := (2 : ℝ) ^ (q ^ 2) * (2 * Real.pi ^ 2) ^ q * K_P
  refine ⟨C, by positivity, fun {T} hT lam {ε} hε σ ↦ ?_⟩
  have hε_rad : ε ∈ rademacherSet (2 * q) :=
    mem_rademacherSet_iff.mpr (mem_rademacherZeroSum_iff.mp hε).1
  let α := applySigmaSigns σ ε; let I : ℕ := (nonZeroPositions α).card
  let b : Fin I → ℤ := nonZeroCoeffs α; let a : Fin I → ℝ := fun i ↦ (b i : ℝ)
  let S : Finset (Fin I) := sigmaDiffSet σ ε
  have hI_le_2q : I ≤ 2 * q := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have hS_le_q : S.card ≤ q :=
    card_sigmaDiffSet σ hε_rad ▸ (Finset.card_le_univ _).trans_eq (Fintype.card_fin q)
  have hS_last : ∀ i ∈ S, i.1 + 1 < I := fun i hi ↦ by
    obtain ⟨j, hj, _⟩ := mem_sigmaDiffSet_iff.mp hi
    exact (nonZeroPos_last_not_diff hε_rad (Fin.pos j) ⟨j, hj⟩).2 i hi
  have hS_sep : ∀ i j : Fin I, i ∈ S → j ∈ S → i < j → i.1 + 1 < j.1 := fun _ _ hi hj hij ↦
    nonZeroPos_diff_sep hε_rad hi hj hij
  have ha_bd : ∀ i : Fin I, |a i| ≤ 3 := fun i ↦ by
    obtain ⟨z, hz, _⟩ := mem_nonZeroPositions_iff.mp (nonZeroEmb_mem α i)
    dsimp only [a, b]; rw [nonZeroCoeffs_apply, hz]
    exact_mod_cast applySigmaSigns_abs_le_three σ hε_rad (nonZeroEmb α i) z hz
  have hpart_le : ∀ P ∈ twoPartitions S,
      ∫ s in simplexDelta I T,
        Real.exp (2 * Real.pi ^ 2 * fbmVarKernel H a s) *
          ∏ B ∈ P, |blockDeriv (fbmVarKernel H a) B s| ≤
      K_P * T ^ (I - S.card) := fun P hP ↦ by
    have hint := integrableOn_simplexDelta_blockDeriv_prod (by linarith) hH1 hT a hS_last
      (fun _ hi _ hj hij ↦ hS_sep _ _ hi hj hij) hP
    have hpw : ∀ s ∈ simplexDelta I T,
        Real.exp (2 * Real.pi ^ 2 * fbmVarKernel H a s) *
          ∏ B ∈ P, |blockDeriv (fbmVarKernel H a) B s| ≤
        (36 * (q : ℝ)) ^ q *
          (∏ k ∈ jstarSet a, Real.exp (-c * (s k - prevCoord s k) ^ (2 * H))) *
          (∏ k ∈ pairUpperSet P, (s k - prevCoord s k) ^ (2 * H - 2)) *
          (∏ _B ∈ P.filter (·.card = 1),
            ∑ j ∈ jstarSet a, (s j - prevCoord s j) ^ (2 * H - 1)) := fun s hs ↦
      (mul_le_mul
        (exp_fbmVarKernel_le_prod_supercritical hC₀_pos hC₀_le hSLND hq hI_le_2q b hs)
        (prod_blockDeriv_supercritical_le hH0 hH1 hq hI_le_2q ha_bd hS_le_q hP hs)
        (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)).trans_eq (by ring)
    by_cases hT1 : T ≤ 1
    · have hsm := partition_integral_smallT_le hH0 hH1 hc_pos hT hT1 hq hI_le_2q hS_le_q hP
        (jstarSet a) hint hpw
      have hinv_ge1 : 1 ≤ (2 * H - 1)⁻¹ := (one_le_inv₀ (by linarith)).mpr (by linarith)
      have h1 : ((2 * H - 1)⁻¹) ^ q ≤ M₀ ^ (2 * q) * ((2 * H - 1)⁻¹) ^ (2 * q) := by
        simpa only [one_mul] using mul_le_mul (one_le_pow₀ (one_le_largeTMomentConst H c q))
          (pow_le_pow_right₀ hinv_ge1 (by omega : q ≤ 2 * q))
          (pow_nonneg (zero_le_one.trans hinv_ge1) _)
          (pow_nonneg (zero_le_one.trans (one_le_largeTMomentConst H c q)) _)
      refine hsm.trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h1 (by positivity)) (pow_nonneg hT.le _)).trans_eq ?_)
      dsimp only [K_P]; ring
    · push Not at hT1
      exact partition_integral_largeT_le hH0 hH1 hc_pos hT1 hq hI_le_2q hS_le_q hS_last hS_sep
        hP (jstarSet a) (fun i hi ↦ nonZeroPos_Jstar_adj α (i := i) hi) hint hpw
  have hpi_ge1 : (1 : ℝ) ≤ 2 * Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
  have htwo_card : ((twoPartitions S).card : ℝ) ≤ (2 : ℝ) ^ (q ^ 2) := by
    exact_mod_cast card_twoPartitions_le_of_card_le hS_le_q
  have hsum_P : (∑ P ∈ twoPartitions S, (2 * Real.pi ^ 2) ^ P.card *
      ∫ s in simplexDelta I T, Real.exp (2 * Real.pi ^ 2 * fbmVarKernel H a s) *
        ∏ B ∈ P, |blockDeriv (fbmVarKernel H a) B s|) ≤ C * T ^ (I - S.card) :=
    (Finset.sum_le_sum fun P hP ↦ mul_le_mul
      (pow_le_pow_right₀ hpi_ge1 ((card_le_of_mem_twoPartitions hP).trans hS_le_q))
      (hpart_le P hP) (setIntegral_nonneg (measurableSet_simplexDelta I T) fun _ _ ↦
        mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _))
      (by positivity)).trans <| by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right htwo_card (by positivity)).trans_eq
        (by dsimp only [C]; ring)
  calc ‖sigmaOscIntegral T lam σ ε (fbmGaussianExp H (fun i ↦ some (ε i)))‖
      ≤ T ^ (2 * q - (J1 σ ∪ J2 σ).card - I) *
          ∑ P ∈ twoPartitions S, (2 * Real.pi ^ 2) ^ P.card *
            ∫ s in simplexDelta I T, Real.exp (2 * Real.pi ^ 2 * fbmVarKernel H a s) *
              ∏ B ∈ P, |blockDeriv (fbmVarKernel H a) B s| :=
        norm_sigmaOscIntegral_le_sum_twoPartitions (by linarith) hH1 hT hε_rad σ
    _ ≤ T ^ (2 * q - (J1 σ ∪ J2 σ).card - I) * (C * T ^ (I - S.card)) :=
        mul_le_mul_of_nonneg_left hsum_P (pow_nonneg hT.le _)
    _ = C * T ^ q := by rw [mul_left_comm, ← pow_add, t_exp_sum_eq σ hε_rad]

end SupercriticalOscBound

/-! ### 3. Supercritical Horizontal `2q`-Moment Bound and Main Theorem -/

section SupercriticalMain

private lemma norm_graphFourier_zero_le {B : ℝ≥0 → ℝ}
    (hB : AEMeasurable (fun t : ℝ ↦ B t.toNNReal) (volume.restrict (Set.Icc (0 : ℝ) 1)))
    {ξ₁ : ℝ} (hξ₁ : ξ₁ ≠ 0) :
    ‖graphFourier B ξ₁ 0‖ ≤ (Real.pi * |ξ₁|)⁻¹ := by
  rw [graphFourier_eq_integral hB ξ₁ 0]
  simp only [zero_mul, add_zero]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  let c : ℂ := -((2 * Real.pi * ξ₁ : ℝ) : ℂ) * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hξ₁))) Complex.I_ne_zero
  have heq :
      (∫ t in (0 : ℝ)..1, Complex.exp (-((2 * Real.pi * (ξ₁ * t) : ℝ) : ℂ) * Complex.I)) =
      (Complex.exp c - 1) / c := by
    rw [show (fun t : ℝ ↦ Complex.exp (-((2 * Real.pi * (ξ₁ * t) : ℝ) : ℂ) * Complex.I)) =
        fun t : ℝ ↦ Complex.exp (c * t) from
          funext fun t ↦ by dsimp only [c]; congr 1; push_cast; ring,
      integral_exp_mul_complex hc]
    simp
  have hnum : ‖Complex.exp c - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans <| le_of_eq <| by
      dsimp only [c]
      rw [show -((2 * Real.pi * ξ₁ : ℝ) : ℂ) * Complex.I =
          ((-(2 * Real.pi * ξ₁) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
  have hden : ‖c‖ = 2 * Real.pi * |ξ₁| := by
    dsimp only [c]
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
  rw [heq, norm_div, hden]
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq
    (by field_simp [Real.pi_ne_zero, abs_ne_zero.mpr hξ₁])

/-- **Uniform supercritical horizontal `2q`-moment bound (`1 / 2 < H < 1`)**: for every
continuous fractional Brownian motion `B` with Hurst parameter `1 / 2 < H < 1` and every `1 ≤ q`,
there exists `C > 0` such that
`∫ ω, ‖graphFourier (B · ω) ξ₁ ξ₂‖ ^ (2 * q) ∂P ≤ C * |ξ₁| ^ (-(q : ℝ))`
uniformly for all `ξ₁ ≠ 0` and `ξ₂ : ℝ`. -/
theorem moment_graphFourier_horizontal_le_supercritical
    {Ω : Type*} [MeasurableSpace Ω] {H : ℝ} (hH0 : 1 / 2 < H) (hH1 : H < 1)
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsFractionalBrownianMotion H B P)
    (hB_cont : ∀ ω, Continuous (B · ω)) {q : ℕ} (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ξ₁ ξ₂ : ℝ), ξ₁ ≠ 0 →
      ∫ ω, ‖graphFourier (B · ω) ξ₁ ξ₂‖ ^ (2 * q) ∂P ≤ C * |ξ₁| ^ (-(q : ℝ)) := by
  have hprob : IsProbabilityMeasure P := hB.isProbabilityMeasure
  obtain ⟨C_ibp, hC_ibp_pos, h_ibp⟩ := norm_sigmaOscIntegral_supercritical_le hH0 hH1 hq
  let C_nz : ℝ := ((q.factorial : ℝ) ^ 2) * ((rademacherZeroSum q).card : ℝ) *
    ((1 / (2 * Real.pi)) ^ q) * ((3 : ℝ) ^ q) * C_ibp
  let C_z : ℝ := max 1 (Real.pi⁻¹ ^ (2 * q))
  let C : ℝ := max C_nz C_z
  have hC_pos : 0 < C :=
    lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (le_max_right _ _)
  refine ⟨C, hC_pos, fun ξ₁ ξ₂ hξ₁ ↦ ?_⟩
  have hξ₁_pos : 0 < |ξ₁| := abs_pos.mpr hξ₁
  by_cases hξ₂ : ξ₂ = 0
  · subst hξ₂
    have hpw : ∀ ω : Ω, ‖graphFourier (B · ω) ξ₁ 0‖ ^ (2 * q) ≤ C_z * |ξ₁| ^ (-(q : ℝ)) :=
      fun ω ↦ by
        have hae : AEMeasurable (fun t : ℝ ↦ B t.toNNReal ω)
            (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
          ((hB_cont ω).comp continuous_real_toNNReal).aemeasurable
        by_cases hge1 : 1 ≤ |ξ₁|
        · have h2 := pow_le_pow_left₀ (norm_nonneg _)
            (norm_graphFourier_zero_le (B := fun t ↦ B t ω) hae hξ₁) (2 * q)
          have h4 : (|ξ₁|⁻¹) ^ (2 * q) ≤ (|ξ₁|⁻¹) ^ q :=
            pow_le_pow_of_le_one (inv_nonneg.mpr hξ₁_pos.le) ((inv_le_one₀ hξ₁_pos).mpr hge1)
              (by omega)
          have h5 : (|ξ₁|⁻¹) ^ q = |ξ₁| ^ (-(q : ℝ)) := by
            rw [← Real.rpow_natCast, Real.inv_rpow hξ₁_pos.le, ← Real.rpow_neg hξ₁_pos.le]
          rw [mul_inv, mul_pow] at h2
          exact h2.trans ((mul_le_mul_of_nonneg_left (h4.trans_eq h5) (by positivity)).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hξ₁_pos.le _)))
        · push Not at hge1
          have h2 : (1 : ℝ) ≤ |ξ₁| ^ (-(q : ℝ)) := by
            rw [Real.rpow_neg hξ₁_pos.le, Real.rpow_natCast]
            exact (one_le_inv₀ (pow_pos hξ₁_pos q)).mpr (pow_le_one₀ hξ₁_pos.le hge1.le)
          exact (pow_le_one₀ (norm_nonneg _) (norm_graphFourier_le_one _ _ _)).trans
            (h2.trans (le_mul_of_one_le_left (Real.rpow_nonneg hξ₁_pos.le _) (le_max_left _ _)))
    have hint_bd : Integrable (fun ω : Ω ↦ ‖graphFourier (B · ω) ξ₁ 0‖ ^ (2 * q)) P :=
      Integrable.of_bound
        ((aemeasurable_graphFourier hB.aemeasurable hB.ae_continuous ξ₁ 0).norm.pow_const
          (2 * q)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
          exact pow_le_one₀ (norm_nonneg _) (norm_graphFourier_le_one _ _ _))
    exact (integral_mono hint_bd (integrable_const _) hpw).trans <| by
      rw [integral_const, probReal_univ, one_smul]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hξ₁_pos.le _)
  · have hξ₂_pos : 0 < |ξ₂| := abs_pos.mpr hξ₂
    let T : ℝ := |ξ₂| ^ (1 / H); let lam : ℝ := ξ₁ / T
    have hT_pos : 0 < T := Real.rpow_pos_of_pos hξ₂_pos _
    have hlam_ne : lam ≠ 0 := div_ne_zero hξ₁ hT_pos.ne'
    have hnorm_eq : (∫ ω, ‖graphFourier (B · ω) ξ₁ ξ₂‖ ^ (2 * q) ∂P) =
        ((q.factorial : ℝ) ^ 2 / |ξ₂| ^ (2 * (q : ℝ) / H)) *
          ‖∑ ε ∈ rademacherZeroSum q, simplexOscIntegral T lam (fun i ↦ some (ε i))
            (fbmGaussianExp H (fun i ↦ some (ε i)))‖ := by
      have h1 := congrArg (‖·‖) (moment_graphFourier_eq (by linarith) hH1.le hB hB_cont hq ξ₁ hξ₂)
      simp_rw [← Complex.ofReal_pow] at h1
      rwa [integral_complex_ofReal, Complex.norm_real,
        Real.norm_of_nonneg (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _),
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
    have heach_ε : ∀ ε ∈ rademacherZeroSum q,
        ‖simplexOscIntegral T lam (fun i ↦ some (ε i))
          (fbmGaussianExp H (fun i ↦ some (ε i)))‖ ≤
        ((1 / (2 * Real.pi)) ^ q) * ((3 : ℝ) ^ q) * C_ibp * T ^ q * |lam| ^ (-(q : ℝ)) :=
      fun ε hε ↦ by
        have hε_rad : ε ∈ rademacherSet (2 * q) :=
          mem_rademacherSet_iff.mpr (mem_rademacherZeroSum_iff.mp hε).1
        rw [simplexOscIntegral_eq_sum_sigmaOscIntegral (by linarith) hH1 hT_pos hlam_ne hε_rad,
          norm_mul, norm_mul, norm_pow, norm_div, norm_one, norm_mul, norm_mul, norm_mul,
          Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
          Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        have hprod_eps : ‖∏ j : Fin q, (ε ⟨2 * j.1, by omega⟩ : ℂ)⁻¹‖ = 1 := by
          rw [norm_prod]; refine Finset.prod_eq_one fun j _ ↦ ?_
          rw [norm_inv, Complex.norm_intCast]
          rcases (mem_rademacherSet_iff.mp hε_rad) ⟨2 * j.1, by omega⟩ with h1 | h1 <;> simp [h1]
        have hsum_σ : ‖∑ σ : SigmaChoice q,
            sigmaOscIntegral T lam σ ε (fbmGaussianExp H (fun i ↦ some (ε i)))‖ ≤
            ((3 : ℝ) ^ q) * (C_ibp * T ^ q) :=
          (norm_sum_le _ _).trans <|
            (Finset.sum_le_sum fun σ _ ↦ h_ibp hT_pos lam hε σ).trans_eq <| by
              have hcard3 : (Finset.univ : Finset (SigmaChoice q)).card = 3 ^ q := by
                change Fintype.card (Fin q → SigmaOp) = 3 ^ q
                rw [Fintype.card_fun, Fintype.card_fin]; rfl
              rw [Finset.sum_const, nsmul_eq_mul, hcard3, Nat.cast_pow, Nat.cast_ofNat]
        have hlam_pow : (1 / (2 * Real.pi * |lam|)) ^ q =
            ((1 / (2 * Real.pi)) ^ q) * |lam| ^ (-(q : ℝ)) := by
          rw [Real.rpow_neg (abs_nonneg lam), Real.rpow_natCast, ← inv_pow, ← mul_pow]
          congr 1; ring
        rw [hprod_eps, mul_one]
        exact (mul_le_mul (le_of_eq hlam_pow) hsum_σ (norm_nonneg _) (by positivity)).trans_eq
          (by ring)
    have hpow_simp : (T ^ q * |lam| ^ (-(q : ℝ))) / |ξ₂| ^ (2 * (q : ℝ) / H) =
        |ξ₁| ^ (-(q : ℝ)) := by
      have hTq : T ^ q = |ξ₂| ^ ((q : ℝ) / H) := by
        dsimp only [T]; rw [← Real.rpow_natCast, ← Real.rpow_mul hξ₂_pos.le]; congr 1; ring
      have hlam_rpow : |lam| ^ (-(q : ℝ)) = |ξ₁| ^ (-(q : ℝ)) * |ξ₂| ^ ((q : ℝ) / H) := by
        rw [show |lam| = |ξ₁| * T⁻¹ by
            dsimp only [lam]; rw [abs_div, abs_of_pos hT_pos, div_eq_mul_inv],
          Real.mul_rpow hξ₁_pos.le (inv_nonneg.mpr hT_pos.le), Real.inv_rpow hT_pos.le,
          Real.rpow_neg hT_pos.le, inv_inv, Real.rpow_natCast, hTq]
      rw [hTq, hlam_rpow,
        show |ξ₂| ^ ((q : ℝ) / H) * (|ξ₁| ^ (-(q : ℝ)) * |ξ₂| ^ ((q : ℝ) / H)) =
          |ξ₁| ^ (-(q : ℝ)) * (|ξ₂| ^ ((q : ℝ) / H) * |ξ₂| ^ ((q : ℝ) / H)) by ring,
        ← Real.rpow_add hξ₂_pos, show (q : ℝ) / H + (q : ℝ) / H = 2 * (q : ℝ) / H by ring,
        mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hξ₂_pos _).ne']
    rw [hnorm_eq]
    calc ((q.factorial : ℝ) ^ 2 / |ξ₂| ^ (2 * (q : ℝ) / H)) *
            ‖∑ ε ∈ rademacherZeroSum q, simplexOscIntegral T lam (fun i ↦ some (ε i))
              (fbmGaussianExp H (fun i ↦ some (ε i)))‖
        ≤ ((q.factorial : ℝ) ^ 2 / |ξ₂| ^ (2 * (q : ℝ) / H)) *
            (((rademacherZeroSum q).card : ℝ) * (((1 / (2 * Real.pi)) ^ q) * ((3 : ℝ) ^ q) *
              C_ibp * T ^ q * |lam| ^ (-(q : ℝ)))) :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            ((Finset.sum_le_sum heach_ε).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])))
            (by positivity)
      _ = C_nz * |ξ₁| ^ (-(q : ℝ)) := by rw [← hpow_simp]; dsimp only [C_nz]; ring
      _ ≤ C * |ξ₁| ^ (-(q : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hξ₁_pos.le _)

/-- **Main Theorem (`th:main`, supercritical regime `1 / 2 < H < 1`)**: for every `1 / 2 < H < 1`
and every fractional Brownian motion `B : ℝ≥0 → Ω → ℝ` with Hurst parameter `H` on `(Ω, P)`, the
Euclidean Fourier dimension of the graph `{(t, B_t) : t ∈ [0, 1]} ⊆ ℝ²` is almost surely equal
to `1`. Proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). -/
theorem ae_euclideanFourierDim_graph_eq_one_of_gt_half
    {Ω : Type*} [MeasurableSpace Ω] {H : ℝ} (hH0 : 1 / 2 < H) (hH1 : H < 1)
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsFractionalBrownianMotion H B P) :
    ∀ᵐ ω ∂P, MeasureTheory.euclideanFourierDim (pathGraphSet (B · ω)) = 1 := by
  classical
  have hprob : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let B_cont : ℝ≥0 → Ω → ℝ := fun t ω ↦ if Continuous (B · ω) then B t ω else 0
  have hB_cont_all : ∀ ω : Ω, Continuous (B_cont · ω) := fun ω ↦ by
    by_cases hc : Continuous (B · ω)
    · simp [B_cont, hc]
    · simp [B_cont, hc, continuous_const]
  have hmod : IsModification P B B_cont := isModification_iff.mpr fun t ↦ by
    filter_upwards [hB.ae_continuous] with ω hc; simp [B_cont, hc]
  have hB' : IsFractionalBrownianMotion H B_cont P :=
    hB.congr hmod (Filter.Eventually.of_forall hB_cont_all)
  have h_hor : ∀ q : ℕ, 1 ≤ q → ∃ C > 0, ∀ (ξ₁ ξ₂ : ℝ), ξ₁ ≠ 0 →
      ∫ ω, ‖graphFourier (B_cont · ω) ξ₁ ξ₂‖ ^ (2 * q) ∂P ≤ C * |ξ₁| ^ (-(q : ℝ) * 1) :=
    fun q hq ↦ by
      obtain ⟨C, hC_pos, hbd⟩ :=
        moment_graphFourier_horizontal_le_supercritical hH0 hH1 hB' hB_cont_all hq
      exact ⟨C, hC_pos, fun ξ₁ ξ₂ hξ₁ ↦ by simpa [mul_one] using hbd ξ₁ ξ₂ hξ₁⟩
  have h_vert : ∀ q : ℕ, 1 ≤ q → ∃ C > 0, ∀ ξ₂ : ℝ, ξ₂ ≠ 0 →
      ∫ ω, ‖imageFourier (B_cont · ω) ξ₂‖ ^ (2 * q) ∂P ≤ C * |ξ₂| ^ (-(q : ℝ) * (1 / H)) :=
    fun q hq ↦ by
      obtain ⟨C, hC_pos, hbd⟩ :=
        moment_imageFourier_vertical_le (by linarith) hH1 hB' hB_cont_all hq
      exact ⟨C, hC_pos, fun ξ₂ hξ₂ ↦ by simpa [div_eq_mul_inv] using hbd ξ₂ hξ₂⟩
  have h1_le_inv : (1 : ℝ) ≤ 1 / H := (one_le_div (by linarith)).mpr hH1.le
  have hdim_cont := ae_euclideanFourierDim_graph_eq_one_of_gaussian_moment_bounds le_rfl h1_le_inv
    hB'.isGaussianProcess (fun t ↦ hB'.integral_eval t) hB'.aemeasurable
    (Filter.Eventually.of_forall hB_cont_all) h_vert h_hor
  filter_upwards [hdim_cont, hB.ae_continuous] with ω hω hc
  have hset : pathGraphSet (B_cont · ω) = pathGraphSet (B · ω) := by
    congr 1; ext t; simp [B_cont, hc]
  rwa [← hset]

/-- **Supercritical standing-hypothesis non-vacuity witness**: for `H = 3 / 4 ∈ (1 / 2, 1)`, there
exist a probability space `(ℝ≥0 → ℝ, P)` and a fractional Brownian motion `X` satisfying all
hypotheses of `ae_euclideanFourierDim_graph_eq_one_of_gt_half` whose graph has Euclidean Fourier
dimension `1` almost surely. -/
theorem nonvacuity_fbm_graph_fourierDim_supercritical :
    ∃ (P : Measure (ℝ≥0 → ℝ)) (_ : IsProbabilityMeasure P) (X : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ),
      IsFractionalBrownianMotion (3 / 4) X P ∧
      ∀ᵐ ω ∂P, MeasureTheory.euclideanFourierDim (pathGraphSet (X · ω)) = 1 := by
  obtain ⟨P, hP, X, hX, _, _, _⟩ :=
    exists_continuous_isFractionalBrownianMotion (H := 3 / 4) (by norm_num) (by norm_num)
  exact ⟨P, hP, X, hX,
    ae_euclideanFourierDim_graph_eq_one_of_gt_half (by norm_num) (by norm_num) hX⟩

end SupercriticalMain

end Papers.arxiv_2510_09818
