module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Huerta, Pablo Monzón,
   "Detectability via observability in a nonuniform framework: dual relationship with
   controllability and stabilizability", arXiv:2508.09918v1, https://arxiv.org/abs/2508.09918.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_09918.RiccatiBasic

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Global Finite-Horizon Carathéodory Riccati Solutions

Uniqueness, global backward existence, symmetry, positive semidefiniteness, state-energy Gramian
upper bound, and horizon monotonicity of the finite-horizon differential Riccati solution family
`Π(t, T)` with zero terminal condition `Π(T, T) = 0`.

## Main declarations

- **Bounds and uniqueness**: `norm_riccatiRHS_clampMatrix_le`,
  `norm_stateEnergyGramian_le_of_bound`, `eqOn_of_isRiccatiSolutionOn`.
- **Finite-horizon Riccati family**: `finiteHorizonRiccati`, `finiteHorizonRiccati_def`,
  `finiteHorizonRiccati_terminal`, `isRiccatiSolutionOn_finiteHorizonRiccati`,
  `transpose_finiteHorizonRiccati`, `posSemidef_finiteHorizonRiccati`,
  `finiteHorizonRiccati_le_stateEnergyGramian`, `finiteHorizonRiccati_mono`.

## Source correspondence

Constructs the global finite-horizon Carathéodory Riccati family `Π(t, T)` with terminal value
`Π(T, T) = 0` and proves its horizon monotonicity for the differential Riccati equation (6.1) in
Section 6.1 of Huerta & Monzón (`arXiv:2508.09918v1`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2508_09918

open Filter MeasureTheory Set intervalIntegral
open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator NNReal Topology

/-! ### Global Finite-Horizon Riccati Solution -/

section FiniteHorizonRiccati

private lemma norm_riccatiRHS_clampMatrix_sub_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ} {ℒ s R KA KB : ℝ}
    (hR : 0 ≤ R) (hKA_nn : 0 ≤ KA) (hKB_nn : 0 ≤ KB)
    (hsA : ‖A s + ℒ • 1‖ ≤ KA) (hsB : ‖B s‖ ≤ KB) (P Q : Matrix ι ι ℝ) :
    ‖riccatiRHS A B ℒ s (clampMatrix R P) - riccatiRHS A B ℒ s (clampMatrix R Q)‖ ≤
      ((2 * KA + 2 * ((Fintype.card ι : ℝ) * R) * KB ^ 2) * (Fintype.card ι : ℝ) + 1) *
        ‖P - Q‖ := by
  set Aℒ := A s + ℒ • 1
  set MR : ℝ := (Fintype.card ι : ℝ) * R
  set X := clampMatrix R P
  set Y := clampMatrix R Q
  have hX : ‖X‖ ≤ MR := norm_clampMatrix_le hR P
  have hY : ‖Y‖ ≤ MR := norm_clampMatrix_le hR Q
  have hdiff : riccatiRHS A B ℒ s X - riccatiRHS A B ℒ s Y =
      -(Aℒᵀ * (X - Y) + (X - Y) * Aℒ -
        ((X - Y) * (B s * (B s)ᵀ * X) + Y * (B s * (B s)ᵀ) * (X - Y))) := by
    simp only [riccatiRHS_apply, Aℒ, X, Y, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
  have hA_tr : ‖Aℒᵀ‖ ≤ KA := by
    rwa [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  have hB_tr : ‖(B s)ᵀ‖ ≤ KB := by
    rwa [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  have hBB : ‖B s * (B s)ᵀ‖ ≤ KB ^ 2 :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hsB hB_tr (norm_nonneg _) hKB_nn) |>.trans_eq
      (sq KB).symm
  have hT1 : ‖Aℒᵀ * (X - Y)‖ ≤ KA * ‖X - Y‖ :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hA_tr (norm_nonneg _))
  have hT2 : ‖(X - Y) * Aℒ‖ ≤ KA * ‖X - Y‖ :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left hsA (norm_nonneg _)) |>.trans_eq
      (mul_comm _ _)
  have hT3 : ‖(X - Y) * (B s * (B s)ᵀ * X)‖ ≤ MR * KB ^ 2 * ‖X - Y‖ := by
    calc ‖(X - Y) * (B s * (B s)ᵀ * X)‖
        ≤ ‖X - Y‖ * (‖B s * (B s)ᵀ‖ * ‖X‖) :=
          (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ ‖X - Y‖ * (KB ^ 2 * MR) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hBB hX (norm_nonneg _) (sq_nonneg _)) (norm_nonneg _)
      _ = MR * KB ^ 2 * ‖X - Y‖ := by ring
  have hT4 : ‖Y * (B s * (B s)ᵀ) * (X - Y)‖ ≤ MR * KB ^ 2 * ‖X - Y‖ := by
    calc ‖Y * (B s * (B s)ᵀ) * (X - Y)‖
        ≤ (‖Y‖ * ‖B s * (B s)ᵀ‖) * ‖X - Y‖ :=
          (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ (MR * KB ^ 2) * ‖X - Y‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hY hBB (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hR)) (norm_nonneg _)
  have hXY : ‖riccatiRHS A B ℒ s X - riccatiRHS A B ℒ s Y‖ ≤
      (2 * KA + 2 * MR * KB ^ 2) * ‖X - Y‖ := by
    rw [hdiff, norm_neg]
    calc ‖Aℒᵀ * (X - Y) + (X - Y) * Aℒ -
            ((X - Y) * (B s * (B s)ᵀ * X) + Y * (B s * (B s)ᵀ) * (X - Y))‖
        ≤ (‖Aℒᵀ * (X - Y)‖ + ‖(X - Y) * Aℒ‖) +
            (‖(X - Y) * (B s * (B s)ᵀ * X)‖ + ‖Y * (B s * (B s)ᵀ) * (X - Y)‖) :=
          (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
      _ ≤ (KA * ‖X - Y‖ + KA * ‖X - Y‖) + (MR * KB ^ 2 * ‖X - Y‖ + MR * KB ^ 2 * ‖X - Y‖) :=
          add_le_add (add_le_add hT1 hT2) (add_le_add hT3 hT4)
      _ = (2 * KA + 2 * MR * KB ^ 2) * ‖X - Y‖ := by ring
  have hcoeff : 0 ≤ 2 * KA + 2 * MR * KB ^ 2 := by positivity
  calc ‖riccatiRHS A B ℒ s X - riccatiRHS A B ℒ s Y‖
      ≤ (2 * KA + 2 * MR * KB ^ 2) * ‖X - Y‖ := hXY
    _ ≤ (2 * KA + 2 * MR * KB ^ 2) * ((Fintype.card ι : ℝ) * ‖P - Q‖) :=
        mul_le_mul_of_nonneg_left (norm_clampMatrix_sub_le R P Q) hcoeff
    _ ≤ ((2 * KA + 2 * MR * KB ^ 2) * (Fintype.card ι : ℝ) + 1) * ‖P - Q‖ := by
        nlinarith [norm_nonneg (P - Q)]

/-- Uniform operator-norm bound on the clamped Riccati right-hand side
`riccatiRHS A B ℒ s (clampMatrix R P)`. -/
lemma norm_riccatiRHS_clampMatrix_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ} {ℒ s R KA KB : ℝ}
    (hR : 0 ≤ R) (hKA_nn : 0 ≤ KA) (hKB_nn : 0 ≤ KB)
    (hsA : ‖A s + ℒ • 1‖ ≤ KA) (hsB : ‖B s‖ ≤ KB) (P : Matrix ι ι ℝ) :
    ‖riccatiRHS A B ℒ s (clampMatrix R P)‖ ≤
      2 * KA * ((Fintype.card ι : ℝ) * R) + ((Fintype.card ι : ℝ) * R) ^ 2 * KB ^ 2 + 1 := by
  set Aℒ := A s + ℒ • 1
  set MR : ℝ := (Fintype.card ι : ℝ) * R
  set X := clampMatrix R P
  have hX : ‖X‖ ≤ MR := norm_clampMatrix_le hR P
  have hA_tr : ‖Aℒᵀ‖ ≤ KA := by
    rwa [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  have hB_tr : ‖(B s)ᵀ‖ ≤ KB := by
    rwa [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  have hA1 : ‖Aℒᵀ * X‖ ≤ KA * MR :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hA_tr hX (norm_nonneg _) hKA_nn)
  have hA2 : ‖X * Aℒ‖ ≤ KA * MR :=
    (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul hX hsA (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hR)) |>.trans_eq
      (mul_comm _ _)
  have hB1 : ‖X * B s * (B s)ᵀ * X‖ ≤ MR ^ 2 * KB ^ 2 := by
    calc ‖X * B s * (B s)ᵀ * X‖
        ≤ ((‖X‖ * ‖B s‖) * ‖(B s)ᵀ‖) * ‖X‖ :=
          (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
            ((Matrix.l2_opNorm_mul _ _).trans
              (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)))
            (norm_nonneg _))
      _ ≤ ((MR * KB) * KB) * MR := by gcongr
      _ = MR ^ 2 * KB ^ 2 := by ring
  rw [riccatiRHS_apply, norm_neg]
  calc ‖Aℒᵀ * X + X * Aℒ - X * B s * (B s)ᵀ * X + 1‖
      ≤ ((‖Aℒᵀ * X‖ + ‖X * Aℒ‖) + ‖X * B s * (B s)ᵀ * X‖) + ‖(1 : Matrix ι ι ℝ)‖ :=
        (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
          (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ ((KA * MR + KA * MR) + MR ^ 2 * KB ^ 2) + 1 :=
        add_le_add (add_le_add (add_le_add hA1 hA2) hB1) Matrix.l2_opNorm_one_le
    _ = 2 * KA * MR + MR ^ 2 * KB ^ 2 + 1 := by ring

/-- Uniqueness of Carathéodory Riccati solutions on `[a, b]` with equal terminal value. -/
theorem eqOn_of_isRiccatiSolutionOn {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ} {ℒ : ℝ}
    {S₁ S₂ : ℝ → Matrix ι ι ℝ} {a b : ℝ} (hab : a ≤ b)
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    (hS₁ : IsRiccatiSolutionOn A B ℒ S₁ a b) (hS₂ : IsRiccatiSolutionOn A B ℒ S₂ a b)
    (hSb : S₁ b = S₂ b) :
    EqOn S₁ S₂ (Icc a b) := by
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hS₁.1
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hS₂.1
  let R : ℝ := max (max M₁ M₂) 0
  have hR : 0 ≤ R := le_max_right _ _
  have hAℒ : IsLocallyBoundedMeasurable (fun s ↦ A s + ℒ • (1 : Matrix ι ι ℝ)) :=
    hA.add (isLocallyBoundedMeasurable_const _)
  obtain ⟨KA, hKA⟩ := hAℒ.exists_bound_Icc a b hab
  obtain ⟨KB, hKB⟩ := hB.exists_bound_Icc a b hab
  let KA' : ℝ := max KA 0
  let KB' : ℝ := max KB 0
  let L : ℝ := (2 * KA' + 2 * ((Fintype.card ι : ℝ) * R) * KB' ^ 2) * (Fintype.card ι : ℝ) + 1
  let f : ℝ → Matrix ι ι ℝ → Matrix ι ι ℝ := fun s P ↦ riccatiRHS A B ℒ s (clampMatrix R P)
  have hf_lip : ∀ᵐ s ∂volume.restrict (Icc a b), ∀ P Q : Matrix ι ι ℝ,
      ‖f s P - f s Q‖ ≤ L * ‖P - Q‖ := by
    filter_upwards [hKA, hKB] with s hsA hsB P Q
    exact norm_riccatiRHS_clampMatrix_sub_le hR (le_max_right _ _) (le_max_right _ _)
      (hsA.trans (le_max_left _ _)) (hsB.trans (le_max_left _ _)) P Q
  have hf_car : ODE.IsCaratheodoryLipschitzOn f a b (fun _ ↦ L) :=
    ⟨hab, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ by positivity,
      fun P ↦ (isLocallyBoundedMeasurable_riccatiRHS hA hB
        (isLocallyBoundedMeasurable_const (clampMatrix R P)) ℒ).aestronglyMeasurable_Icc a b,
      (isLocallyBoundedMeasurable_riccatiRHS hA hB
        (isLocallyBoundedMeasurable_const (clampMatrix R 0)) ℒ).integrableOn_Icc a b,
      hf_lip⟩
  have hS₁_f : ∀ t ∈ Icc a b, S₁ t = S₁ b - ∫ s in t..b, f s (S₁ s) := by
    intro t ht; rw [hS₁.2 t ht]; congr 1
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le ht.2, mem_Ioc] at hs
    have hbd : ‖S₁ s‖ ≤ R :=
      (hM₁ s ⟨ht.1.trans hs.1.le, hs.2⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
    simp only [f, clampMatrix_eq_self hbd]
  have hS₂_f : ∀ t ∈ Icc a b, S₂ t = S₁ b - ∫ s in t..b, f s (S₂ s) := by
    intro t ht; rw [hS₂.2 t ht, hSb]; congr 1
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le ht.2, mem_Ioc] at hs
    have hbd : ‖S₂ s‖ ≤ R :=
      (hM₂ s ⟨ht.1.trans hs.1.le, hs.2⟩).trans ((le_max_right _ _).trans (le_max_left _ _))
    simp only [f, clampMatrix_eq_self hbd]
  exact fun t ht ↦ ((hf_car.eqOn_backwardSol_of_eq_sub_intervalIntegral hS₁.1 hS₁_f) ht).trans
    ((hf_car.eqOn_backwardSol_of_eq_sub_intervalIntegral hS₂.1 hS₂_f) ht).symm

/-- Operator-norm bound on `stateEnergyGramian A ℒ t T` over `t ∈ [a, T]` given an essential
bound `‖A s + ℒ • 1‖ ≤ KA` on `[a, T]`. -/
lemma norm_stateEnergyGramian_le_of_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : IsLocallyBoundedMeasurable A) (ℒ : ℝ)
    {a T KA : ℝ} (hKA_nn : 0 ≤ KA)
    (hKA : ∀ᵐ s ∂volume.restrict (Icc a T), ‖A s + ℒ • 1‖ ≤ KA) :
    ∀ t ∈ Icc a T, ‖stateEnergyGramian A ℒ t T‖ ≤ (T - a) * Real.exp (2 * KA * (T - a)) := by
  intro t ht
  let Aℒ : ℝ → Matrix ι ι ℝ := fun s ↦ A s + ℒ • 1
  have hAℒ : IsLocallyBoundedMeasurable Aℒ := hA.add (isLocallyBoundedMeasurable_const _)
  have hPhi_bound : ∀ s ∈ Icc t T, ‖transitionMatrix Aℒ s t‖ ≤ Real.exp (KA * (T - a)) := by
    intro s hs
    have hgr := norm_transitionMatrix_le_exp_integral hAℒ s t
    rw [min_eq_right hs.1, max_eq_left hs.1] at hgr
    have hae := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ht.1 hs.2) hKA
    have hint_le : (∫ r in t..s, ‖Aℒ r‖) ≤ ∫ _ in t..s, KA := by
      rw [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le hs.1]
      exact setIntegral_mono_ae_restrict
        ((hAℒ.norm.integrableOn_Icc t s).mono_set Ioc_subset_Icc_self)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hae)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
    have hst : (s - t) * KA ≤ KA * (T - a) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith [ht.1, hs.2]) hKA_nn
    exact hgr.trans (Real.exp_le_exp.mpr (hint_le.trans hst))
  have hint_dom : IntervalIntegrable (fun _ : ℝ ↦ Real.exp (2 * KA * (T - a))) volume t T :=
    intervalIntegrable_const
  have hint_norm : IntervalIntegrable
      (fun s ↦ ‖(transitionMatrix Aℒ s t)ᵀ * transitionMatrix Aℒ s t‖) volume t T :=
    (isLocallyBoundedMeasurable_mul
      (isLocallyBoundedMeasurable_transpose
        (isLocallyBoundedMeasurable_transitionMatrix_left hAℒ t))
      (isLocallyBoundedMeasurable_transitionMatrix_left hAℒ t)).norm.intervalIntegrable t T
  rw [stateEnergyGramian_def]
  calc ‖∫ s in t..T, (transitionMatrix Aℒ s t)ᵀ * transitionMatrix Aℒ s t‖
      ≤ ∫ s in t..T, ‖(transitionMatrix Aℒ s t)ᵀ * transitionMatrix Aℒ s t‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht.2
    _ ≤ ∫ _ in t..T, Real.exp (2 * KA * (T - a)) := by
        refine intervalIntegral.integral_mono_on ht.2 hint_norm hint_dom fun s hs ↦ ?_
        have hPhi := hPhi_bound s hs
        calc ‖(transitionMatrix Aℒ s t)ᵀ * transitionMatrix Aℒ s t‖
            ≤ ‖(transitionMatrix Aℒ s t)ᵀ‖ * ‖transitionMatrix Aℒ s t‖ := Matrix.l2_opNorm_mul _ _
          _ = ‖transitionMatrix Aℒ s t‖ * ‖transitionMatrix Aℒ s t‖ := by
              rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
          _ ≤ Real.exp (KA * (T - a)) * Real.exp (KA * (T - a)) :=
              mul_le_mul hPhi hPhi (norm_nonneg _) (Real.exp_nonneg _)
          _ = Real.exp (2 * KA * (T - a)) := by rw [← Real.exp_add]; congr 1; ring
    _ = (T - t) * Real.exp (2 * KA * (T - a)) := by simp
    _ ≤ (T - a) * Real.exp (2 * KA * (T - a)) :=
        mul_le_mul_of_nonneg_right (by linarith [ht.1]) (Real.exp_nonneg _)

private lemma exists_step_riccatiSolutionOn {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ} (ℒ : ℝ)
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    {a T KA KB : ℝ} (haT : a ≤ T) (hKA_nn : 0 ≤ KA) (hKB_nn : 0 ≤ KB)
    (hKA : ∀ᵐ s ∂volume.restrict (Icc a T), ‖A s + ℒ • 1‖ ≤ KA)
    (hKB : ∀ᵐ s ∂volume.restrict (Icc a T), ‖B s‖ ≤ KB)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc a T) (ht₂ : t₂ ∈ Icc a T) (ht₁₂ : t₁ ≤ t₂)
    (hstep : t₂ - t₁ ≤
      min (1 / (2 * ((2 * KA + 2 * ((Fintype.card ι : ℝ) *
          ((T - a) * Real.exp (2 * KA * (T - a)) + 1)) * KB ^ 2) *
          (Fintype.card ι : ℝ) + 1)))
        (1 / (2 * (2 * KA * ((Fintype.card ι : ℝ) *
          ((T - a) * Real.exp (2 * KA * (T - a)) + 1)) +
          ((Fintype.card ι : ℝ) *
            ((T - a) * Real.exp (2 * KA * (T - a)) + 1)) ^ 2 * KB ^ 2 + 1))))
    (P_end : Matrix ι ι ℝ) (hP_sym : P_endᵀ = P_end) (hP_psd : P_end.PosSemidef)
    (hP_le : P_end ≤ stateEnergyGramian A ℒ t₂ T) :
    ∃ S : ℝ → Matrix ι ι ℝ,
      IsRiccatiSolutionOn A B ℒ S t₁ t₂ ∧ S t₂ = P_end ∧
      ∀ s ∈ Icc t₁ t₂, (S s)ᵀ = S s ∧ (S s).PosSemidef ∧ S s ≤ stateEnergyGramian A ℒ s T := by
  let C : ℝ := (T - a) * Real.exp (2 * KA * (T - a))
  let R : ℝ := C + 1
  have hC_nn : 0 ≤ C := mul_nonneg (sub_nonneg.mpr haT) (Real.exp_nonneg _)
  have hR_nn : 0 ≤ R := by positivity
  let MR : ℝ := (Fintype.card ι : ℝ) * R
  let Brhs : ℝ := 2 * KA * MR + MR ^ 2 * KB ^ 2 + 1
  let L : ℝ := (2 * KA + 2 * MR * KB ^ 2) * (Fintype.card ι : ℝ) + 1
  have hBrhs_pos : 0 < Brhs := by positivity
  have hL_pos : 0 < L := by positivity
  have hstepL : t₂ - t₁ ≤ 1 / (2 * L) := hstep.trans (min_le_left _ _)
  have hstepB : t₂ - t₁ ≤ 1 / (2 * Brhs) := hstep.trans (min_le_right _ _)
  have hP_norm : ‖P_end‖ ≤ C :=
    (norm_le_of_posSemidef_le hP_psd hP_le).trans
      (norm_stateEnergyGramian_le_of_bound hA ℒ hKA_nn hKA t₂ ht₂)
  let Aℒ : ℝ → Matrix ι ι ℝ := fun s ↦ A s + ℒ • 1
  have hint_clamp : ∀ f : BoundedContinuousFunction (Icc t₁ t₂) (Matrix ι ι ℝ),
      IntervalIntegrable
        (fun s ↦ riccatiRHS A B ℒ s (clampMatrix R (IccExtend ht₁₂ f s)))
        volume t₁ t₂ := fun f ↦
    (isLocallyBoundedMeasurable_riccatiRHS hA hB (isLocallyBoundedMeasurable_of_continuous
      ((continuous_clampMatrix R).comp (Continuous.Icc_extend' f.continuous)))
      ℒ).intervalIntegrable t₁ t₂
  let stepOp : BoundedContinuousFunction (Icc t₁ t₂) (Matrix ι ι ℝ) →
      BoundedContinuousFunction (Icc t₁ t₂) (Matrix ι ι ℝ) := fun f ↦
    BoundedContinuousFunction.mkOfCompact ⟨fun t ↦
      P_end - ∫ s in (t : ℝ)..t₂,
        riccatiRHS A B ℒ s (clampMatrix R (IccExtend ht₁₂ f s)), by
      have hint_uIcc : IntegrableOn
          (fun s ↦ riccatiRHS A B ℒ s (clampMatrix R (IccExtend ht₁₂ f s)))
          (uIcc t₁ t₂) volume := by
        rw [uIcc_of_le ht₁₂]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht₁₂).mp (hint_clamp f)
      have hprim := intervalIntegral.continuousOn_primitive_interval hint_uIcc
      rw [uIcc_of_le ht₁₂] at hprim
      have heq : (fun t : Icc t₁ t₂ ↦ P_end - ∫ s in (t : ℝ)..t₂,
          riccatiRHS A B ℒ s (clampMatrix R (IccExtend ht₁₂ f s))) =
          fun t : Icc t₁ t₂ ↦ (P_end - ∫ s in t₁..t₂,
            riccatiRHS A B ℒ s (clampMatrix R (IccExtend ht₁₂ f s))) +
            ∫ s in t₁..(t : ℝ),
              riccatiRHS A B ℒ s (clampMatrix R (IccExtend ht₁₂ f s)) := by
        funext t
        have ht_uIcc : (t : ℝ) ∈ uIcc t₁ t₂ := by rw [uIcc_of_le ht₁₂]; exact t.2
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          ((hint_clamp f).mono_set (uIcc_subset_uIcc left_mem_uIcc ht_uIcc))
          ((hint_clamp f).mono_set (uIcc_subset_uIcc ht_uIcc right_mem_uIcc))
        rw [← hadj]; abel
      rw [heq]
      exact continuous_const.add (hprim.comp_continuous continuous_subtype_val Subtype.prop)⟩
  have hsub_aT : Icc t₁ t₂ ⊆ Icc a T := Icc_subset_Icc ht₁.1 ht₂.2
  have hKA_step := ae_restrict_of_ae_restrict_of_subset hsub_aT hKA
  have hKB_step := ae_restrict_of_ae_restrict_of_subset hsub_aT hKB
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) stepOp := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f g ↦ ?_⟩
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
      BoundedContinuousFunction.dist_le (by positivity)]
    intro t
    rw [dist_eq_norm]
    change ‖(P_end - ∫ s in (t : ℝ)..t₂,
        riccatiRHS A B ℒ s (clampMatrix R (IccExtend ht₁₂ f s))) -
      (P_end - ∫ s in (t : ℝ)..t₂,
        riccatiRHS A B ℒ s (clampMatrix R (IccExtend ht₁₂ g s)))‖ ≤ _
    have ht_uIcc : (t : ℝ) ∈ uIcc t₁ t₂ := by rw [uIcc_of_le ht₁₂]; exact t.2
    have hsub_t : uIcc (t : ℝ) t₂ ⊆ uIcc t₁ t₂ := uIcc_subset_uIcc ht_uIcc right_mem_uIcc
    rw [sub_sub_sub_cancel_left,
      ← intervalIntegral.integral_sub ((hint_clamp g).mono_set hsub_t)
        ((hint_clamp f).mono_set hsub_t)]
    have hpt : ∀ᵐ s, s ∈ Ioc (t : ℝ) t₂ →
        ‖riccatiRHS A B ℒ s (clampMatrix R (IccExtend ht₁₂ g s)) -
          riccatiRHS A B ℒ s (clampMatrix R (IccExtend ht₁₂ f s))‖ ≤
          L * dist f g := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hKA_step,
        (ae_restrict_iff' measurableSet_Icc).mp hKB_step] with s hsA hsB hst
      have hsb : s ∈ Icc t₁ t₂ := ⟨t.2.1.trans hst.1.le, hst.2⟩
      rw [IccExtend_of_mem ht₁₂ f hsb, IccExtend_of_mem ht₁₂ g hsb]
      refine (norm_riccatiRHS_clampMatrix_sub_le hR_nn hKA_nn hKB_nn
        (hsA hsb) (hsB hsb) (g ⟨s, hsb⟩) (f ⟨s, hsb⟩)).trans
        (mul_le_mul_of_nonneg_left ?_ hL_pos.le)
      rw [← dist_eq_norm, dist_comm f g]
      exact BoundedContinuousFunction.dist_coe_le_dist (⟨s, hsb⟩ : Icc t₁ t₂)
    calc ‖∫ s in (t : ℝ)..t₂,
            (riccatiRHS A B ℒ s (clampMatrix R (IccExtend ht₁₂ g s)) -
              riccatiRHS A B ℒ s (clampMatrix R (IccExtend ht₁₂ f s)))‖
        ≤ ∫ _ in (t : ℝ)..t₂, L * dist f g :=
          intervalIntegral.norm_integral_le_of_norm_le t.2.2 hpt intervalIntegrable_const
      _ = (t₂ - t) * L * dist f g := by simp; ring
      _ ≤ (1 / (2 * L)) * L * dist f g :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ((by linarith [t.2.1] : t₂ - t ≤ t₂ - t₁).trans hstepL)
              hL_pos.le) dist_nonneg
      _ = 1 / 2 * dist f g := by field_simp [hL_pos.ne']
  let _ : Nonempty (BoundedContinuousFunction (Icc t₁ t₂) (Matrix ι ι ℝ)) :=
    ⟨BoundedContinuousFunction.const (Icc t₁ t₂) P_end⟩
  set f_fix := hcontr.fixedPoint stepOp
  have hf_fix : stepOp f_fix = f_fix := hcontr.fixedPoint_isFixedPt
  let S : ℝ → Matrix ι ι ℝ := IccExtend ht₁₂ f_fix
  have hS_cont : ContinuousOn S (Icc t₁ t₂) :=
    (Continuous.Icc_extend' f_fix.continuous).continuousOn
  have hS_clamped : ∀ t ∈ Icc t₁ t₂,
      S t = P_end - ∫ s in t..t₂, riccatiRHS A B ℒ s (clampMatrix R (S s)) := by
    intro t ht
    have h1 := congrArg
      (fun u : BoundedContinuousFunction (Icc t₁ t₂) (Matrix ι ι ℝ) ↦ u ⟨t, ht⟩) hf_fix.symm
    change f_fix ⟨t, ht⟩ = _ at h1
    simpa only [S, stepOp, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
      IccExtend_of_mem ht₁₂ _ ht] using h1
  have hS_bound : ∀ t ∈ Icc t₁ t₂, ‖S t‖ ≤ R := by
    intro t ht
    rw [hS_clamped t ht]
    have hpt : ∀ᵐ s, s ∈ Ioc t t₂ → ‖riccatiRHS A B ℒ s (clampMatrix R (S s))‖ ≤ Brhs := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hKA_step,
        (ae_restrict_iff' measurableSet_Icc).mp hKB_step] with s hsA hsB hst
      have hsb : s ∈ Icc t₁ t₂ := ⟨ht.1.trans hst.1.le, hst.2⟩
      exact norm_riccatiRHS_clampMatrix_le hR_nn hKA_nn hKB_nn (hsA hsb) (hsB hsb) (S s)
    have hlen : (t₂ - t) * Brhs ≤ (1 / (2 * Brhs)) * Brhs :=
      mul_le_mul_of_nonneg_right ((by linarith [ht.1] : t₂ - t ≤ t₂ - t₁).trans hstepB)
        hBrhs_pos.le
    have hhalf : (1 / (2 * Brhs)) * Brhs = 1 / 2 := by field_simp [hBrhs_pos.ne']
    calc ‖P_end - ∫ s in t..t₂, riccatiRHS A B ℒ s (clampMatrix R (S s))‖
        ≤ ‖P_end‖ + ‖∫ s in t..t₂, riccatiRHS A B ℒ s (clampMatrix R (S s))‖ := norm_sub_le _ _
      _ ≤ C + ∫ _ in t..t₂, Brhs :=
          add_le_add hP_norm (intervalIntegral.norm_integral_le_of_norm_le ht.2 hpt
            intervalIntegrable_const)
      _ = C + (t₂ - t) * Brhs := by simp
      _ ≤ R := by dsimp only [R]; linarith
  have hSt₂ : S t₂ = P_end := by
    rw [hS_clamped t₂ (right_mem_Icc.mpr ht₁₂), intervalIntegral.integral_same, sub_zero]
  have hS_sol : IsRiccatiSolutionOn A B ℒ S t₁ t₂ := by
    refine ⟨hS_cont, fun t ht ↦ ?_⟩
    rw [hS_clamped t ht, hSt₂]; congr 1
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le ht.2, mem_Ioc] at hs
    have hbd := hS_bound s ⟨ht.1.trans hs.1.le, hs.2⟩
    rw [clampMatrix_eq_self hbd]
  have hS_sym : ∀ s ∈ Icc t₁ t₂, (S s)ᵀ = S s :=
    fun s hs ↦ eqOn_of_isRiccatiSolutionOn ht₁₂ hA hB (hS_sol.transpose ht₁₂ hA hB) hS_sol
      (by rw [hSt₂, hP_sym]) hs
  have hS_psd : ∀ s ∈ Icc t₁ t₂, (S s).PosSemidef :=
    posSemidef_of_isRiccatiSolutionOn ht₁₂ hA hB hS_sol hS_sym (hSt₂ ▸ hP_psd)
  have hS_le : ∀ s ∈ Icc t₁ t₂, S s ≤ stateEnergyGramian A ℒ s T := by
    intro s hs
    have hS_mono : IsRiccatiSolutionOn A B ℒ S s t₂ :=
      hS_sol.mono hA hB hs.2 (Icc_subset_Icc_left hs.1)
    rw [loewner_le_iff_inner_toEuclideanLin (hS_sym s hs)
      (transpose_stateEnergyGramian hA ℒ s T)]
    intro x
    have h1 := inner_toEuclideanLin_le_of_isRiccatiSolutionOn hs.2 hA hB hS_mono
      (fun r hr ↦ hS_sym r ⟨hs.1.trans hr.1, hr.2⟩) (left_mem_Icc.mpr hs.2) x
    set y : EuclideanSpace ℝ ι :=
      (EuclideanSpace.equiv ι ℝ).symm (transitionMatrix Aℒ t₂ s *ᵥ x.ofLp)
    have hP_quad : inner ℝ y ((S t₂).toEuclideanLin y) ≤
        inner ℝ y ((stateEnergyGramian A ℒ t₂ T).toEuclideanLin y) := by
      rw [hSt₂]
      exact (loewner_le_iff_inner_toEuclideanLin hP_sym
        (transpose_stateEnergyGramian hA ℒ t₂ T)).mp hP_le y
    have hgram_add :
        inner ℝ y ((stateEnergyGramian A ℒ t₂ T).toEuclideanLin y) +
          inner ℝ x ((stateEnergyGramian A ℒ s t₂).toEuclideanLin x) =
          inner ℝ x ((stateEnergyGramian A ℒ s T).toEuclideanLin x) := by
      rw [stateEnergyGramian_eq_obsGramian, stateEnergyGramian_eq_obsGramian,
        stateEnergyGramian_eq_obsGramian,
        obsGramian_add (hA.add (isLocallyBoundedMeasurable_const _))
          (isLocallyBoundedMeasurable_const _) s t₂ T]
      simp only [map_add, LinearMap.add_apply, inner_add_right]
      have hcongr := (transitionMatrix Aℒ t₂ s).inner_toEuclideanLin_toEuclideanLin
        (obsGramian Aℒ (fun _ : ℝ ↦ (1 : Matrix ι ι ℝ)) t₂ T) x
      simp only [Matrix.conjTranspose_eq_transpose_of_trivial] at hcongr
      change inner ℝ y ((obsGramian Aℒ (fun _ : ℝ ↦ (1 : Matrix ι ι ℝ)) t₂ T).toEuclideanLin y) =
        inner ℝ x (((transitionMatrix Aℒ t₂ s)ᵀ *
          obsGramian Aℒ (fun _ : ℝ ↦ (1 : Matrix ι ι ℝ)) t₂ T *
          transitionMatrix Aℒ t₂ s).toEuclideanLin x) at hcongr
      rw [hcongr, add_comm]
    linarith
  exact ⟨S, hS_sol, hSt₂, fun s hs ↦ ⟨hS_sym s hs, hS_psd s hs, hS_le s hs⟩⟩

/-- Existence of a Carathéodory Riccati solution on any compact interval `[a, T]` with zero terminal
condition `S(T) = 0`. -/
theorem exists_finiteHorizonRiccatiOn {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    (ℒ a T : ℝ) (haT : a ≤ T) :
    ∃ S : ℝ → Matrix ι ι ℝ, IsRiccatiSolutionOn A B ℒ S a T ∧ S T = 0 := by
  let Aℒ : ℝ → Matrix ι ι ℝ := fun s ↦ A s + ℒ • 1
  have hAℒ : IsLocallyBoundedMeasurable Aℒ := hA.add (isLocallyBoundedMeasurable_const _)
  obtain ⟨KA₀, hKA₀⟩ := hAℒ.exists_bound_Icc a T haT
  obtain ⟨KB₀, hKB₀⟩ := hB.exists_bound_Icc a T haT
  let KA : ℝ := max KA₀ 0
  let KB : ℝ := max KB₀ 0
  have hKA_nn : 0 ≤ KA := le_max_right _ _
  have hKB_nn : 0 ≤ KB := le_max_right _ _
  have hKA : ∀ᵐ s ∂volume.restrict (Icc a T), ‖Aℒ s‖ ≤ KA := by
    filter_upwards [hKA₀] with s hs; exact hs.trans (le_max_left _ _)
  have hKB : ∀ᵐ s ∂volume.restrict (Icc a T), ‖B s‖ ≤ KB := by
    filter_upwards [hKB₀] with s hs; exact hs.trans (le_max_left _ _)
  let C : ℝ := (T - a) * Real.exp (2 * KA * (T - a))
  let MR : ℝ := (Fintype.card ι : ℝ) * (C + 1)
  let δ : ℝ := min
    (1 / (2 * ((2 * KA + 2 * MR * KB ^ 2) * (Fintype.card ι : ℝ) + 1)))
    (1 / (2 * (2 * KA * MR + MR ^ 2 * KB ^ 2 + 1)))
  have hC_nn : 0 ≤ C := mul_nonneg (sub_nonneg.mpr haT) (Real.exp_nonneg _)
  have hMR_nn : 0 ≤ MR := by positivity
  have hδ_pos : 0 < δ := lt_min (one_div_pos.mpr (by positivity)) (one_div_pos.mpr (by positivity))
  have hind : ∀ n : ℕ, ∀ t₁ t₂ : ℝ, t₁ ∈ Icc a T → t₂ ∈ Icc a T → t₁ ≤ t₂ →
      t₂ - t₁ ≤ (n : ℝ) * δ →
      ∀ P_end : Matrix ι ι ℝ, P_endᵀ = P_end → P_end.PosSemidef →
        P_end ≤ stateEnergyGramian A ℒ t₂ T →
        ∃ S : ℝ → Matrix ι ι ℝ,
          IsRiccatiSolutionOn A B ℒ S t₁ t₂ ∧ S t₂ = P_end ∧
          ∀ s ∈ Icc t₁ t₂, (S s)ᵀ = S s ∧ (S s).PosSemidef ∧ S s ≤ stateEnergyGramian A ℒ s T := by
    intro n
    induction n with
    | zero =>
      intro t₁ t₂ _ _ ht₁₂ hlen P_end hP_sym hP_psd hP_le
      simp only [CharP.cast_eq_zero, zero_mul] at hlen
      obtain rfl : t₁ = t₂ := le_antisymm ht₁₂ (by linarith)
      refine ⟨fun _ ↦ P_end, ⟨continuousOn_const, fun t ht ↦ ?_⟩, rfl, fun s hs ↦ ?_⟩
      · obtain rfl : t = t₁ := le_antisymm ht.2 ht.1; simp
      · obtain rfl : s = t₁ := le_antisymm hs.2 hs.1; exact ⟨hP_sym, hP_psd, hP_le⟩
    | succ n ih =>
      intro t₁ t₂ ht₁ ht₂ ht₁₂ hlen P_end hP_sym hP_psd hP_le
      let t_mid : ℝ := max t₁ (t₂ - δ)
      have ht_mid₁ : t₁ ≤ t_mid := le_max_left _ _
      have ht_mid₂ : t_mid ≤ t₂ := max_le ht₁₂ (by linarith)
      have ht_mid_mem : t_mid ∈ Icc a T := ⟨ht₁.1.trans ht_mid₁, ht_mid₂.trans ht₂.2⟩
      have hstep_right : t₂ - t_mid ≤ δ := by have := le_max_right t₁ (t₂ - δ); linarith
      have hstep_left : t_mid - t₁ ≤ (n : ℝ) * δ := by
        dsimp only [t_mid]
        rcases le_total t₁ (t₂ - δ) with hle | hle
        · rw [max_eq_right hle]; push_cast at hlen; linarith
        · rw [max_eq_left hle, sub_self]; exact mul_nonneg (Nat.cast_nonneg _) hδ_pos.le
      obtain ⟨S₂, hS₂_sol, hS₂_end, hS₂_prop⟩ :=
        exists_step_riccatiSolutionOn ℒ hA hB haT hKA_nn hKB_nn hKA hKB ht_mid_mem ht₂ ht_mid₂
          hstep_right P_end hP_sym hP_psd hP_le
      obtain ⟨hmid_sym, hmid_psd, hmid_le⟩ := hS₂_prop t_mid (left_mem_Icc.mpr ht_mid₂)
      obtain ⟨S₁, hS₁_sol, hS₁_end, hS₁_prop⟩ :=
        ih t₁ t_mid ht₁ ht_mid_mem ht_mid₁ hstep_left (S₂ t_mid) hmid_sym hmid_psd hmid_le
      let S : ℝ → Matrix ι ι ℝ := fun s ↦ if s ≤ t_mid then S₁ s else S₂ s
      have hEq₁ : EqOn S S₁ (Icc t₁ t_mid) := fun s hs ↦ by simp [S, hs.2]
      have hEq₂ : EqOn S S₂ (Icc t_mid t₂) := fun s hs ↦ by
        by_cases h : s ≤ t_mid
        · obtain rfl : s = t_mid := le_antisymm h hs.1; simp [S, hS₁_end]
        · simp [S, h]
      have hS_cont : ContinuousOn S (Icc t₁ t₂) := by
        rw [← Icc_union_Icc_eq_Icc ht_mid₁ ht_mid₂]
        exact (hS₁_sol.1.congr hEq₁).union_of_isClosed (hS₂_sol.1.congr hEq₂)
          isClosed_Icc isClosed_Icc
      have hSt₂ : S t₂ = P_end := by rw [hEq₂ (right_mem_Icc.mpr ht_mid₂), hS₂_end]
      have hS_sol : IsRiccatiSolutionOn A B ℒ S t₁ t₂ := by
        refine ⟨hS_cont, fun t ht ↦ ?_⟩
        rw [hSt₂]
        rcases le_total t t_mid with hle | hle
        · have htL : t ∈ Icc t₁ t_mid := ⟨ht.1, hle⟩
          have hint_all := integrableOn_riccatiRHS_of_continuousOn ht₁₂ hA hB hS_cont ℒ
          have hi₁ : IntervalIntegrable (fun s ↦ riccatiRHS A B ℒ s (S s)) volume t t_mid :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr
              (hint_all.mono_set (Icc_subset_Icc ht.1 ht_mid₂))
          have hi₂ : IntervalIntegrable (fun s ↦ riccatiRHS A B ℒ s (S s)) volume t_mid t₂ :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le ht_mid₂).mpr
              (hint_all.mono_set (Icc_subset_Icc ht_mid₁ le_rfl))
          have hc₁ : (∫ s in t..t_mid, riccatiRHS A B ℒ s (S s)) =
              ∫ s in t..t_mid, riccatiRHS A B ℒ s (S₁ s) :=
            intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ by
              rw [uIoc_of_le hle, mem_Ioc] at hs; rw [hEq₁ ⟨ht.1.trans hs.1.le, hs.2⟩])
          have hc₂ : (∫ s in t_mid..t₂, riccatiRHS A B ℒ s (S s)) =
              ∫ s in t_mid..t₂, riccatiRHS A B ℒ s (S₂ s) :=
            intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ by
              rw [uIoc_of_le ht_mid₂, mem_Ioc] at hs; rw [hEq₂ ⟨hs.1.le, hs.2⟩])
          rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, hc₁, hc₂, hEq₁ htL]
          have h1 := hS₁_sol.2 t htL
          have h2 := hS₂_sol.2 t_mid (left_mem_Icc.mpr ht_mid₂)
          rw [hS₁_end] at h1; rw [hS₂_end] at h2; rw [h1, h2]; abel
        · have htR : t ∈ Icc t_mid t₂ := ⟨hle, ht.2⟩
          have hc : (∫ s in t..t₂, riccatiRHS A B ℒ s (S s)) =
              ∫ s in t..t₂, riccatiRHS A B ℒ s (S₂ s) :=
            intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ by
              rw [uIoc_of_le ht.2, mem_Ioc] at hs; rw [hEq₂ ⟨hle.trans hs.1.le, hs.2⟩])
          rw [hEq₂ htR, hc, hS₂_sol.2 t htR, hS₂_end]
      refine ⟨S, hS_sol, hSt₂, fun s hs ↦ ?_⟩
      rcases le_total s t_mid with hle | hle
      · rw [hEq₁ ⟨hs.1, hle⟩]; exact hS₁_prop s ⟨hs.1, hle⟩
      · rw [hEq₂ ⟨hle, hs.2⟩]; exact hS₂_prop s ⟨hle, hs.2⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((T - a) / δ)
  have hlen : T - a ≤ (n : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hn |>.le
  have h0_le : (0 : Matrix ι ι ℝ) ≤ stateEnergyGramian A ℒ T T := by simp [stateEnergyGramian_def]
  obtain ⟨S, hS_sol, hST, _⟩ :=
    hind n a T (left_mem_Icc.mpr haT) (right_mem_Icc.mpr haT) haT hlen
      0 Matrix.transpose_zero Matrix.PosSemidef.zero h0_le
  exact ⟨S, hS_sol, hST⟩

/-- Global finite-horizon Carathéodory Riccati solution `Π(t, T)` solving the backward Riccati
differential equation on `(-∞, T]` with terminal condition `Π(T, T) = 0`. -/
@[expose]
noncomputable def finiteHorizonRiccati {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (ℒ T t : ℝ) : Matrix ι ι ℝ := by
  classical
  exact if h : IsLocallyBoundedMeasurable A ∧ IsLocallyBoundedMeasurable B then
    if ht : t ≤ T then
      (exists_finiteHorizonRiccatiOn h.1 h.2 ℒ t T ht).choose t
    else 0
  else 0

/-- Definitional unfolding of `finiteHorizonRiccati`. -/
theorem finiteHorizonRiccati_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (ℒ T t : ℝ) :
    finiteHorizonRiccati A B ℒ T t = by
      classical
      exact if h : IsLocallyBoundedMeasurable A ∧ IsLocallyBoundedMeasurable B then
        if ht : t ≤ T then
          (exists_finiteHorizonRiccatiOn h.1 h.2 ℒ t T ht).choose t
        else 0
      else 0 :=
  rfl

private lemma finiteHorizonRiccati_eqOn {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    (ℒ a T : ℝ) (haT : a ≤ T) :
    EqOn (finiteHorizonRiccati A B ℒ T)
      (exists_finiteHorizonRiccatiOn hA hB ℒ a T haT).choose (Icc a T) := by
  intro t ht; classical
  simp only [finiteHorizonRiccati, hA, hB, and_self, ↓reduceDIte, ht.2]
  set Sa := (exists_finiteHorizonRiccatiOn hA hB ℒ a T haT).choose
  set St := (exists_finiteHorizonRiccatiOn hA hB ℒ t T ht.2).choose
  have hSa_spec := (exists_finiteHorizonRiccatiOn hA hB ℒ a T haT).choose_spec
  have hSt_spec := (exists_finiteHorizonRiccatiOn hA hB ℒ t T ht.2).choose_spec
  exact eqOn_of_isRiccatiSolutionOn ht.2 hA hB hSt_spec.1
    (hSa_spec.1.mono hA hB ht.2 (Icc_subset_Icc_left ht.1))
    (hSt_spec.2.trans hSa_spec.2.symm) (left_mem_Icc.mpr ht.2)

/-- Terminal condition `Π(T, T) = 0` for `finiteHorizonRiccati`. -/
@[simp, grind =]
theorem finiteHorizonRiccati_terminal {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (ℒ T : ℝ) :
    finiteHorizonRiccati A B ℒ T T = 0 := by
  classical
  by_cases h : IsLocallyBoundedMeasurable A ∧ IsLocallyBoundedMeasurable B
  · rw [finiteHorizonRiccati_eqOn h.1 h.2 ℒ T T le_rfl (right_mem_Icc.mpr le_rfl)]
    exact (exists_finiteHorizonRiccatiOn h.1 h.2 ℒ T T le_rfl).choose_spec.2
  · simp only [finiteHorizonRiccati, h, ↓reduceDIte]

/-- `finiteHorizonRiccati A B ℒ T` is a Carathéodory Riccati solution on `[a, T]` for every
`a ≤ T`. -/
theorem isRiccatiSolutionOn_finiteHorizonRiccati {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    (ℒ a T : ℝ) (haT : a ≤ T) :
    IsRiccatiSolutionOn A B ℒ (finiteHorizonRiccati A B ℒ T) a T := by
  have hSa := (exists_finiteHorizonRiccatiOn hA hB ℒ a T haT).choose_spec.1
  have hEq := finiteHorizonRiccati_eqOn hA hB ℒ a T haT
  refine ⟨hSa.1.congr hEq, fun t ht ↦ ?_⟩
  rw [hEq ht, hEq (right_mem_Icc.mpr haT), hSa.2 t ht]; congr 1
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
  rw [uIoc_of_le ht.2, mem_Ioc] at hs
  rw [hEq ⟨ht.1.trans hs.1.le, hs.2⟩]

/-- Symmetry of `finiteHorizonRiccati`: `(Π(t, T))ᵀ = Π(t, T)` for all `t ≤ T`. -/
@[simp, grind =]
theorem transpose_finiteHorizonRiccati {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    (ℒ T t : ℝ) (htT : t ≤ T) :
    (finiteHorizonRiccati A B ℒ T t)ᵀ = finiteHorizonRiccati A B ℒ T t := by
  have hsol := isRiccatiSolutionOn_finiteHorizonRiccati hA hB ℒ t T htT
  have hterm : (finiteHorizonRiccati A B ℒ T T)ᵀ = finiteHorizonRiccati A B ℒ T T := by
    rw [finiteHorizonRiccati_terminal, Matrix.transpose_zero]
  exact eqOn_of_isRiccatiSolutionOn htT hA hB (hsol.transpose htT hA hB) hsol hterm
    (left_mem_Icc.mpr htT)

/-- Positive semidefiniteness of `finiteHorizonRiccati A B ℒ T t` for all `t ≤ T`. -/
theorem posSemidef_finiteHorizonRiccati {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    (ℒ T t : ℝ) (htT : t ≤ T) :
    (finiteHorizonRiccati A B ℒ T t).PosSemidef := by
  have hsol := isRiccatiSolutionOn_finiteHorizonRiccati hA hB ℒ t T htT
  have hterm : (finiteHorizonRiccati A B ℒ T T).PosSemidef := by
    rw [finiteHorizonRiccati_terminal]; exact Matrix.PosSemidef.zero
  exact posSemidef_of_isRiccatiSolutionOn htT hA hB hsol
    (fun s hs ↦ transpose_finiteHorizonRiccati hA hB ℒ T s hs.2) hterm t (left_mem_Icc.mpr htT)

/-- Energy upper bound `Π(t, T) ≤ stateEnergyGramian A ℒ t T` for all `t ≤ T`. -/
theorem finiteHorizonRiccati_le_stateEnergyGramian {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    (ℒ T t : ℝ) (htT : t ≤ T) :
    finiteHorizonRiccati A B ℒ T t ≤ stateEnergyGramian A ℒ t T :=
  le_stateEnergyGramian_of_isRiccatiSolutionOn htT hA hB
    (isRiccatiSolutionOn_finiteHorizonRiccati hA hB ℒ t T htT)
    (fun s hs ↦ transpose_finiteHorizonRiccati hA hB ℒ T s hs.2)
    (finiteHorizonRiccati_terminal A B ℒ T) t (left_mem_Icc.mpr htT)

/-- Horizon monotonicity of `finiteHorizonRiccati`: for `t ≤ T₁ ≤ T₂`,
`Π(t, T₁) ≤ Π(t, T₂)` in the Loewner order. -/
theorem finiteHorizonRiccati_mono {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    (ℒ t T₁ T₂ : ℝ) (htT₁ : t ≤ T₁) (hT₁₂ : T₁ ≤ T₂) :
    finiteHorizonRiccati A B ℒ T₁ t ≤ finiteHorizonRiccati A B ℒ T₂ t := by
  have htT₂ : t ≤ T₂ := htT₁.trans hT₁₂
  rw [loewner_le_iff_inner_toEuclideanLin
    (transpose_finiteHorizonRiccati hA hB ℒ T₁ t htT₁)
    (transpose_finiteHorizonRiccati hA hB ℒ T₂ t htT₂)]
  intro x
  have hsol₁ := isRiccatiSolutionOn_finiteHorizonRiccati hA hB ℒ t T₁ htT₁
  have hsol₂ := (isRiccatiSolutionOn_finiteHorizonRiccati hA hB ℒ t T₂ htT₂).mono
    hA hB htT₁ (Icc_subset_Icc_right hT₁₂)
  obtain ⟨z, u, hu, hz_cont, hzt, _, hz_sol, hcost₂⟩ :=
    riccati_optimal_cost_eq htT₁ hA hB hsol₂
      (fun s hs ↦ transpose_finiteHorizonRiccati hA hB ℒ T₂ s (hs.2.trans hT₁₂))
      (left_mem_Icc.mpr htT₁) x
  have hcomp₁ := riccati_completion_of_squares htT₁ hA hB hsol₁
    (fun s hs ↦ transpose_finiteHorizonRiccati hA hB ℒ T₁ s hs.2)
    hu hz_cont hz_sol t (left_mem_Icc.mpr htT₁)
  rw [hzt, finiteHorizonRiccati_terminal] at hcomp₁
  have hterm₁ : inner ℝ (z T₁) ((0 : Matrix ι ι ℝ).toEuclideanLin (z T₁)) = 0 := by simp
  rw [hterm₁, zero_add] at hcomp₁
  have hterm₂ : 0 ≤ inner ℝ (z T₁) ((finiteHorizonRiccati A B ℒ T₂ T₁).toEuclideanLin (z T₁)) :=
    inner_nonneg_of_posSemidef (posSemidef_finiteHorizonRiccati hA hB ℒ T₂ T₁ hT₁₂) (z T₁)
  obtain ⟨z_ext, hz_ext, hz_eq⟩ := integrableOn_Icc_of_continuousOn htT₁ hz_cont
  have hsum_sq : IsLocallyBoundedMeasurable (fun s ↦ ‖z_ext s‖ ^ 2 + ‖u s‖ ^ 2) := by
    simpa only [sq, smul_eq_mul] using
      (hz_ext.norm.smul_fun hz_ext.norm).add (hu.norm.smul_fun hu.norm)
  have hint_z : IntervalIntegrable (fun s ↦ ‖z s‖ ^ 2 + ‖u s‖ ^ 2) volume t T₁ := by
    refine (hsum_sq.intervalIntegrable t T₁).congr fun s hs ↦ ?_
    rw [uIoc_of_le htT₁, mem_Ioc] at hs; simp only [hz_eq ⟨hs.1.le, hs.2⟩]
  obtain ⟨S_ext, hS_ext, hS_eq⟩ := integrableOn_Icc_of_continuousOn htT₁ hsol₁.1
  have hloc := hu.add (isLocallyBoundedMeasurable_mulVec (isLocallyBoundedMeasurable_transpose hB)
    (isLocallyBoundedMeasurable_mulVec hS_ext hz_ext))
  have hloc_sq : IsLocallyBoundedMeasurable
      (fun s ↦ ‖(EuclideanSpace.equiv κ ℝ).symm
        ((u s).ofLp + (B s)ᵀ *ᵥ (S_ext s *ᵥ (z_ext s).ofLp))‖ ^ 2) := by
    have heq : (fun s ↦ ‖(EuclideanSpace.equiv κ ℝ).symm
        ((u s).ofLp + (B s)ᵀ *ᵥ (S_ext s *ᵥ (z_ext s).ofLp))‖ ^ 2) =
        fun s ↦ ‖u s + (EuclideanSpace.equiv κ ℝ).symm
          ((B s)ᵀ *ᵥ ((EuclideanSpace.equiv ι ℝ).symm (S_ext s *ᵥ (z_ext s).ofLp)).ofLp)‖ ^ 2 := by
      ext s; congr 1
    rw [heq]
    simpa only [sq, smul_eq_mul] using hloc.norm.smul_fun hloc.norm
  have hint_err : IntervalIntegrable
      (fun s ↦ ‖(EuclideanSpace.equiv κ ℝ).symm
        ((u s).ofLp + (B s)ᵀ *ᵥ (finiteHorizonRiccati A B ℒ T₁ s *ᵥ (z s).ofLp))‖ ^ 2)
      volume t T₁ := by
    refine (hloc_sq.intervalIntegrable t T₁).congr fun s hs ↦ ?_
    rw [uIoc_of_le htT₁, mem_Ioc] at hs
    simp only [hS_eq ⟨hs.1.le, hs.2⟩, hz_eq ⟨hs.1.le, hs.2⟩]
  have hint_nonneg : 0 ≤ ∫ s in t..T₁,
      ‖(EuclideanSpace.equiv κ ℝ).symm
        ((u s).ofLp + (B s)ᵀ *ᵥ (finiteHorizonRiccati A B ℒ T₁ s *ᵥ (z s).ofLp))‖ ^ 2 :=
    intervalIntegral.integral_nonneg htT₁ fun s _ ↦ sq_nonneg _
  rw [hcomp₁, hcost₂, intervalIntegral.integral_sub hint_z hint_err]
  linarith

end FiniteHorizonRiccati

end Papers.arxiv_2508_09918
