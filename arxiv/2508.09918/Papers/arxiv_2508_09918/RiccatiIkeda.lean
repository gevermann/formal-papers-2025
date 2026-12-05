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

import PaperLib.Analysis.Matrix.RayleighBound
import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Ikeda Two-Sided Loewner Bounds for Differential Riccati Solutions

Strict positive definiteness of the shifted state-energy Gramian and Ikeda's explicit two-sided
Loewner bounds `ikedaLowerScalar(t, σ)⁻¹ I ≤ S(t) ≤ ikedaUpperMat(t, σ)` for any symmetric
Carathéodory solution `S` of the shifted differential Riccati equation on `[t, t + σ]`.

## Main declarations

- **State-energy positivity and Ikeda bound quantities**: `posDef_stateEnergyGramian`,
  `ikedaUpperMat`, `ikedaUpperMat_def`, `ikedaUpperMat_apply`, `transpose_ikedaUpperMat`,
  `ikedaLowerScalar`, `ikedaLowerScalar_def`, `ikedaLowerScalar_apply`.
- **Ikeda two-sided Loewner bounds**: `ikeda_riccati_upper_bound`,
  `ikeda_riccati_lower_bound`.

## Source correspondence

Establishes the Ikeda-type two-sided Loewner bounds `ikedaLowerScalar(t, σ)⁻¹ I ≤ S(t) ≤
ikedaUpperMat(t, σ)` directly in Lean for Carathéodory solutions of the shifted differential
Riccati equation (6.1) in Section 6.1 of Huerta & Monzón (`arXiv:2508.09918v1`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2508_09918

open Filter MeasureTheory Set intervalIntegral
open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator NNReal Topology

/-! ### Ikeda Two-Sided Loewner Bounds -/

section IkedaBounds

private lemma ofLp_euclideanEquiv_symm {ι : Type*} (v : ι → ℝ) :
    ((EuclideanSpace.equiv ι ℝ).symm v).ofLp = v :=
  rfl

private lemma isLocallyBoundedMeasurable_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E}
    (hg : IsLocallyBoundedMeasurable g) (t₀ : ℝ) :
    IsLocallyBoundedMeasurable (fun r ↦ ∫ s in t₀..r, g s) := by
  refine isLocallyBoundedMeasurable_of_continuous (continuous_iff_continuousAt.mpr fun t ↦ ?_)
  let a := min t₀ t - 1
  let b := max t₀ t + 1
  have hab : a ≤ b := by
    have h1 : min t₀ t ≤ max t₀ t := min_le_max
    linarith
  have hint : IntegrableOn g (uIcc a b) volume := by
    rw [uIcc_of_le hab]
    exact hg.integrableOn_Icc a b
  have hprim := intervalIntegral.continuousOn_primitive_interval hint
  rw [uIcc_of_le hab] at hprim
  have heq : EqOn (fun r ↦ ∫ s in t₀..r, g s)
      (fun r ↦ (∫ s in t₀..a, g s) + ∫ s in a..r, g s) (Icc a b) := fun r _ ↦
    (intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable t₀ a) (hg.intervalIntegrable a r)).symm
  exact ((continuousOn_const.add hprim).congr heq).continuousAt
    (Icc_mem_nhds (by linarith [min_le_right t₀ t]) (by linarith [le_max_right t₀ t]))

/-- Strict positive definiteness of `stateEnergyGramian A ℒ t (t + σ)` for any `σ > 0`. -/
theorem posDef_stateEnergyGramian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : IsLocallyBoundedMeasurable A) (ℒ t σ : ℝ) (hσ : 0 < σ) :
    (stateEnergyGramian A ℒ t (t + σ)).PosDef := by
  have hpsd := posSemidef_stateEnergyGramian hA ℒ (show t ≤ t + σ by linarith)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hpsd.isHermitian, fun v hv ↦ ?_⟩
  let x : EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm v
  have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr fun h ↦
    hv (by simpa [x] using congrArg WithLp.ofLp h))
  have hquad : star v ⬝ᵥ (stateEnergyGramian A ℒ t (t + σ) *ᵥ v) =
      inner ℝ x ((stateEnergyGramian A ℒ t (t + σ)).toEuclideanLin x) := by
    rw [inner_toEuclideanLin_dotProduct]; simp [x]
  rw [hquad, inner_toEuclideanLin_stateEnergyGramian hA ℒ t (t + σ) x]
  let Aℒ : ℝ → Matrix ι ι ℝ := fun r ↦ A r + ℒ • 1
  have hAℒ : IsLocallyBoundedMeasurable Aℒ := hA.add (isLocallyBoundedMeasurable_const _)
  let f : ℝ → ℝ := fun s ↦ ‖(EuclideanSpace.equiv ι ℝ).symm (transitionMatrix Aℒ s t *ᵥ x.ofLp)‖ ^ 2
  have hf_cont : Continuous f :=
    ((mulVecBilin (ι := ι) (κ := ι)).continuous.comp
      ((continuous_transitionMatrix_left hAℒ t).prodMk continuous_const)).norm.pow 2
  have hft : f t = ‖x‖ ^ 2 := by simp [f, Aℒ, transitionMatrix_self hAℒ t]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt (‖x‖ ^ 2 / 2)
    (by positivity)
  let b' : ℝ := min (t + σ) (t + δ / 2)
  have htb' : t < b' := lt_min (by linarith) (by linarith)
  have hb'σ : b' ≤ t + σ := min_le_left _ _
  have hint_all : IntervalIntegrable f volume t (t + σ) := hf_cont.intervalIntegrable t (t + σ)
  have hint_left : IntervalIntegrable f volume t b' :=
    hint_all.mono_set (uIcc_subset_uIcc left_mem_uIcc
      ((uIcc_of_le (by linarith : t ≤ t + σ)).symm ▸ ⟨htb'.le, hb'σ⟩))
  have hint_right : IntervalIntegrable f volume b' (t + σ) :=
    hint_all.mono_set (uIcc_subset_uIcc
      ((uIcc_of_le (by linarith : t ≤ t + σ)).symm ▸ ⟨htb'.le, hb'σ⟩) right_mem_uIcc)
  have hsplit : (∫ s in t..(t + σ), f s) = (∫ s in t..b', f s) + ∫ s in b'..(t + σ), f s :=
    (intervalIntegral.integral_add_adjacent_intervals hint_left hint_right).symm
  have hright_nn : 0 ≤ ∫ s in b'..(t + σ), f s :=
    intervalIntegral.integral_nonneg hb'σ fun s _ ↦ sq_nonneg _
  have hleft_pos : 0 < ∫ s in t..b', f s := by
    have hlow : (∫ _ in t..b', (‖x‖ ^ 2 / 2 : ℝ)) ≤ ∫ s in t..b', f s := by
      refine intervalIntegral.integral_mono_on htb'.le intervalIntegrable_const hint_left
        fun s hs ↦ ?_
      have hfd := hδ (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        have : s ≤ t + δ / 2 := hs.2.trans (min_le_right _ _); linarith)
      rw [Real.dist_eq, hft, abs_sub_lt_iff] at hfd; linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hlow
    exact lt_of_lt_of_le (mul_pos (sub_pos.mpr htb') (by positivity)) hlow
  linarith

/-- Ikeda upper-bound matrix `E(t, σ)` for the shifted Riccati equation on `[t, t + σ]`:
`E(t, σ) = W⁻¹ + tr(Y) (1 + tr(W) / λ_min(W))² I`. -/
@[expose]
noncomputable def ikedaUpperMat {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [Nonempty ι] (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (ℒ t σ : ℝ) : Matrix ι ι ℝ :=
  let W := ctrlGramian (fun r ↦ A r + ℒ • 1) B t (t + σ)
  let Y := stateEnergyGramian A ℒ t (t + σ)
  let lamMinW := if hW : W.IsHermitian then
    hW.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  else 0
  W⁻¹ + (Y.trace * (1 + W.trace / lamMinW) ^ 2) • 1

/-- Definitional unfolding of `ikedaUpperMat`. -/
theorem ikedaUpperMat_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [Nonempty ι] (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (ℒ t σ : ℝ) :
    ikedaUpperMat A B ℒ t σ =
      let W := ctrlGramian (fun r ↦ A r + ℒ • 1) B t (t + σ)
      let Y := stateEnergyGramian A ℒ t (t + σ)
      let lamMinW := if hW : W.IsHermitian then
        hW.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
      else 0
      W⁻¹ + (Y.trace * (1 + W.trace / lamMinW) ^ 2) • 1 :=
  rfl

/-- Evaluation formula for `ikedaUpperMat`. -/
theorem ikedaUpperMat_apply {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [Nonempty ι] (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (ℒ t σ : ℝ) :
    ikedaUpperMat A B ℒ t σ =
      let W := ctrlGramian (fun r ↦ A r + ℒ • 1) B t (t + σ)
      let Y := stateEnergyGramian A ℒ t (t + σ)
      let lamMinW := if hW : W.IsHermitian then
        hW.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
      else 0
      W⁻¹ + (Y.trace * (1 + W.trace / lamMinW) ^ 2) • 1 :=
  rfl

/-- Symmetry of `ikedaUpperMat` whenever the shifted controllability Gramian is Hermitian. -/
theorem transpose_ikedaUpperMat {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [Nonempty ι] {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    {ℒ t σ : ℝ} (hW : (ctrlGramian (fun r ↦ A r + ℒ • 1) B t (t + σ)).IsHermitian) :
    (ikedaUpperMat A B ℒ t σ)ᵀ = ikedaUpperMat A B ℒ t σ := by
  have hW_sym : (ctrlGramian (fun r ↦ A r + ℒ • 1) B t (t + σ))ᵀ =
      ctrlGramian (fun r ↦ A r + ℒ • 1) B t (t + σ) := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hW
  simp only [ikedaUpperMat_def, Matrix.transpose_add, Matrix.transpose_nonsing_inv, hW_sym,
    Matrix.transpose_smul, Matrix.transpose_one]

/-- Ikeda lower-bound scalar `d(t, σ)` such that `d(t, σ)⁻¹ I ≤ S(t)`:
`d(t, σ) = λ_min(Y)⁻¹ + tr(W) (1 + tr(Y) / λ_min(Y))²`. -/
@[expose]
noncomputable def ikedaLowerScalar {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [Nonempty ι] (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (ℒ t σ : ℝ) : ℝ :=
  let W := ctrlGramian (fun r ↦ A r + ℒ • 1) B t (t + σ)
  let Y := stateEnergyGramian A ℒ t (t + σ)
  let lamMinY := if hY : Y.IsHermitian then
    hY.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  else 0
  lamMinY⁻¹ + W.trace * (1 + Y.trace / lamMinY) ^ 2

/-- Definitional unfolding of `ikedaLowerScalar`. -/
theorem ikedaLowerScalar_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [Nonempty ι] (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (ℒ t σ : ℝ) :
    ikedaLowerScalar A B ℒ t σ =
      let W := ctrlGramian (fun r ↦ A r + ℒ • 1) B t (t + σ)
      let Y := stateEnergyGramian A ℒ t (t + σ)
      let lamMinY := if hY : Y.IsHermitian then
        hY.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
      else 0
      lamMinY⁻¹ + W.trace * (1 + Y.trace / lamMinY) ^ 2 :=
  rfl

/-- Evaluation formula for `ikedaLowerScalar`. -/
theorem ikedaLowerScalar_apply {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [Nonempty ι] (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (ℒ t σ : ℝ) :
    ikedaLowerScalar A B ℒ t σ =
      let W := ctrlGramian (fun r ↦ A r + ℒ • 1) B t (t + σ)
      let Y := stateEnergyGramian A ℒ t (t + σ)
      let lamMinY := if hY : Y.IsHermitian then
        hY.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
      else 0
      lamMinY⁻¹ + W.trace * (1 + Y.trace / lamMinY) ^ 2 :=
  rfl

private lemma trace_nonneg_of_posSemidef {ι : Type*} [Fintype ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) : 0 ≤ M.trace := by
  classical
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have h0 : 0 ≤ hM.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    have heq : hM.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
        hM.isHermitian.eigenvalues (e ⟨0, Fintype.card_pos⟩) := by
      simp [Matrix.IsHermitian.eigenvalues, e]
    rw [heq]
    exact hM.eigenvalues_nonneg _
  exact h0.trans hM.eigenvalues₀_zero_le_trace

private lemma eigenvalues₀_last_pos_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    0 < hM.isHermitian.eigenvalues₀
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have heq : hM.isHermitian.eigenvalues₀
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      hM.isHermitian.eigenvalues
        (e ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  rw [heq]
  exact hM.eigenvalues_pos _

private lemma norm_inv_mulVec_le_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (x : EuclideanSpace ℝ ι) :
    ‖(EuclideanSpace.equiv ι ℝ).symm (M⁻¹ *ᵥ x.ofLp)‖ ≤
      (hM.isHermitian.eigenvalues₀
        ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)⁻¹ * ‖x‖ := by
  set lamMin := hM.isHermitian.eigenvalues₀
    ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hlam : 0 < lamMin := eigenvalues₀_last_pos_of_posDef hM
  set y : EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm (M⁻¹ *ᵥ x.ofLp)
  by_cases hy : y = 0
  · rw [hy, norm_zero]; exact mul_nonneg (inv_nonneg.mpr hlam.le) (norm_nonneg _)
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hMy : M.toEuclideanLin y = x := by
      apply WithLp.ofLp_injective 2
      change M *ᵥ (M⁻¹ *ᵥ x.ofLp) = x.ofLp
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv M (hM.isUnit.map Matrix.detMonoidHom), Matrix.one_mulVec]
    have hray := hM.isHermitian.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin y
    rw [hMy] at hray
    have hcs : inner ℝ y x ≤ ‖y‖ * ‖x‖ := real_inner_le_norm y x
    have hmul : lamMin * ‖y‖ ≤ ‖x‖ := by nlinarith [hy_pos]
    exact (le_inv_mul_iff₀ hlam).mpr hmul

private lemma norm_toEuclideanLin_sq_le_trace_mul_norm_sq {κ ι : Type*}
    [Fintype κ] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix κ ι ℝ) (v : EuclideanSpace ℝ ι) :
    ‖M.toEuclideanLin v‖ ^ 2 ≤ (Mᵀ * M).trace * ‖v‖ ^ 2 := by
  classical
  have hsq : ‖M.toEuclideanLin v‖ ^ 2 = inner ℝ v ((Mᵀ * M).toEuclideanLin v) := by
    rw [← real_inner_self_eq_norm_sq]
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
      Matrix.conjTranspose_eq_transpose_of_trivial] using M.inner_toEuclideanLin_toEuclideanLin 1 v
  have hpsd := Matrix.posSemidef_transpose_mul_self M
  rw [hsq]
  calc inner ℝ v ((Mᵀ * M).toEuclideanLin v)
      ≤ hpsd.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * ‖v‖ ^ 2 :=
        hpsd.isHermitian.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq v
    _ ≤ (Mᵀ * M).trace * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hpsd.eigenvalues₀_zero_le_trace (sq_nonneg _)

private lemma integral_mul_le_sqrt_mul_sqrt {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable (fun s ↦ f s ^ 2) volume a b)
    (hg : IntervalIntegrable (fun s ↦ g s ^ 2) volume a b)
    (hfg : IntervalIntegrable (fun s ↦ f s * g s) volume a b) :
    ∫ s in a..b, f s * g s ≤
      Real.sqrt (∫ s in a..b, f s ^ 2) * Real.sqrt (∫ s in a..b, g s ^ 2) := by
  set A : ℝ := ∫ s in a..b, f s ^ 2
  set B : ℝ := ∫ s in a..b, g s ^ 2
  set I : ℝ := ∫ s in a..b, f s * g s
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hab fun s _ ↦ sq_nonneg _
  have hB : 0 ≤ B := intervalIntegral.integral_nonneg hab fun s _ ↦ sq_nonneg _
  have hquad : ∀ α β : ℝ, 0 ≤ α ^ 2 * A + 2 * α * β * I + β ^ 2 * B := by
    intro α β
    have hid : (fun s ↦ (α * f s + β * g s) ^ 2) =
        fun s ↦ α ^ 2 * f s ^ 2 + 2 * α * β * (f s * g s) + β ^ 2 * g s ^ 2 := by ext s; ring
    have hnn : 0 ≤ ∫ s in a..b, (α * f s + β * g s) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun s _ ↦ sq_nonneg _
    rw [hid, intervalIntegral.integral_add ((hf.const_mul (α ^ 2)).add (hfg.const_mul (2 * α * β)))
      (hg.const_mul (β ^ 2)), intervalIntegral.integral_add (hf.const_mul (α ^ 2))
      (hfg.const_mul (2 * α * β)), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    exact hnn
  by_contra! hlt
  have hI_pos : 0 < I := lt_of_le_of_lt (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hlt
  by_cases hA0 : A = 0
  · have := hquad (-(B + 1)) (2 * I); rw [hA0] at this; nlinarith
  · by_cases hB0 : B = 0
    · have := hquad (2 * I) (-(A + 1)); rw [hB0] at this; nlinarith
    · have hpos : 0 < Real.sqrt A * Real.sqrt B :=
        mul_pos (Real.sqrt_pos.mpr (lt_of_le_of_ne hA (Ne.symm hA0)))
          (Real.sqrt_pos.mpr (lt_of_le_of_ne hB (Ne.symm hB0)))
      have hspec := hquad (Real.sqrt B) (-Real.sqrt A)
      rw [Real.sq_sqrt hB, neg_sq, Real.sq_sqrt hA] at hspec
      have hAB : (Real.sqrt A * Real.sqrt B) ^ 2 = A * B := by
        rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]
      nlinarith

private lemma isLocallyBoundedMeasurable_ctrlTrajectory {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ ι) {u : ℝ → EuclideanSpace ℝ κ}
    (hu : IsLocallyBoundedMeasurable u) :
    IsLocallyBoundedMeasurable (ctrlTrajectory A B t₀ x₀ u) := by
  let g : ℝ → EuclideanSpace ℝ ι := fun s ↦
    (EuclideanSpace.equiv ι ℝ).symm (transitionMatrix A t₀ s *ᵥ (B s *ᵥ u s))
  have hg_loc : IsLocallyBoundedMeasurable g :=
    isLocallyBoundedMeasurable_mulVec (isLocallyBoundedMeasurable_transitionMatrix_right hA t₀)
      (isLocallyBoundedMeasurable_mulVec hB hu)
  have heq : ctrlTrajectory A B t₀ x₀ u = fun r ↦
      (EuclideanSpace.equiv ι ℝ).symm
        (transitionMatrix A r t₀ *ᵥ (x₀ + ∫ s in t₀..r, g s).ofLp) := by
    ext r i
    have h1 := (EuclideanSpace.equiv ι ℝ).toContinuousLinearMap.intervalIntegral_comp_comm
      (hg_loc.intervalIntegrable t₀ r)
    have h1' : (∫ s in t₀..r, transitionMatrix A t₀ s *ᵥ (B s *ᵥ (u s).ofLp)) =
        (∫ s in t₀..r, g s).ofLp := h1
    rw [ctrlTrajectory_def, ← Matrix.mulVec_add, h1']
    rfl
  rw [heq]
  exact isLocallyBoundedMeasurable_mulVec (isLocallyBoundedMeasurable_transitionMatrix_left hA t₀)
    ((isLocallyBoundedMeasurable_const x₀).add
      (isLocallyBoundedMeasurable_intervalIntegral hg_loc t₀))

private lemma ctrlTrajectory_eq_add_intervalIntegral {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ ι) {u : ℝ → EuclideanSpace ℝ κ}
    (hu : IsLocallyBoundedMeasurable u) (t : ℝ) :
    ctrlTrajectory A B t₀ x₀ u t =
      x₀ + ∫ s in t₀..t,
        (EuclideanSpace.equiv ι ℝ).symm
          (A s *ᵥ (ctrlTrajectory A B t₀ x₀ u s).ofLp + B s *ᵥ (u s).ofLp) := by
  let a := min t₀ t
  let b := max t₀ t
  have hab : a ≤ b := min_le_max
  have ht₀_mem : t₀ ∈ Icc a b := ⟨min_le_left t₀ t, le_max_left t₀ t⟩
  have ht_mem : t ∈ Icc a b := ⟨min_le_right t₀ t, le_max_right t₀ t⟩
  let g : ℝ → EuclideanSpace ℝ ι := fun s ↦
    (EuclideanSpace.equiv ι ℝ).symm (transitionMatrix A t₀ s *ᵥ (B s *ᵥ u s))
  have hg_loc : IsLocallyBoundedMeasurable g :=
    isLocallyBoundedMeasurable_mulVec (isLocallyBoundedMeasurable_transitionMatrix_right hA t₀)
      (isLocallyBoundedMeasurable_mulVec hB hu)
  let y : ℝ → EuclideanSpace ℝ ι := fun r ↦ x₀ + ∫ s in t₀..r, g s
  have hy_eq : ∀ r ∈ Icc a b, y r = y a + ∫ s in a..r, g s := by
    intro r _
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hg_loc.intervalIntegrable t₀ a) (hg_loc.intervalIntegrable a r)
    dsimp only [y]; rw [← hadj, add_assoc]
  obtain ⟨hy_ac, hy_deriv⟩ :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hab (hg_loc.integrableOn_Icc a b)).mpr hy_eq
  let Φ : ℝ → Matrix ι ι ℝ := fun r ↦ transitionMatrix A r t₀
  have hΦ_eq : ∀ r ∈ Icc a b, Φ r = Φ a + ∫ s in a..r, A s * Φ s :=
    fun r _ ↦ transitionMatrix_eq_add_integral hA t₀ a r
  have hAΦ_int : IntegrableOn (fun s ↦ A s * Φ s) (Icc a b) :=
    (isLocallyBoundedMeasurable_mul hA
      (isLocallyBoundedMeasurable_transitionMatrix_left hA t₀)).integrableOn_Icc a b
  obtain ⟨hΦ_ac, hΦ_deriv⟩ :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hab hAΦ_int).mpr hΦ_eq
  let z : ℝ → EuclideanSpace ℝ ι := ctrlTrajectory A B t₀ x₀ u
  have hz_bilin : z = fun r ↦ (EuclideanSpace.equiv ι ℝ).symm (Φ r *ᵥ (y r).ofLp) := by
    ext r i
    have h1 := (EuclideanSpace.equiv ι ℝ).toContinuousLinearMap.intervalIntegral_comp_comm
      (hg_loc.intervalIntegrable t₀ r)
    have h1' : (∫ s in t₀..r, transitionMatrix A t₀ s *ᵥ (B s *ᵥ (u s).ofLp)) =
        (∫ s in t₀..r, g s).ofLp := h1
    change (ctrlTrajectory A B t₀ x₀ u r).ofLp i = _
    rw [ctrlTrajectory_def, ← Matrix.mulVec_add, h1']
    rfl
  have hz_ac : AbsolutelyContinuousOnInterval z a b := by
    rw [hz_bilin]
    exact (hΦ_ac.prodMk hy_ac).comp_of_contDiffAt
      (φ := fun p : Matrix ι ι ℝ × EuclideanSpace ℝ ι ↦
        (EuclideanSpace.equiv ι ℝ).symm (p.1 *ᵥ p.2.ofLp))
      fun _ _ ↦ (mulVecBilin (ι := ι) (κ := ι)).contDiff.contDiffAt.of_le le_top
  have hz_deriv : ∀ᵐ s ∂volume.restrict (Icc a b),
      HasDerivAt z ((EuclideanSpace.equiv ι ℝ).symm (A s *ᵥ (z s).ofLp + B s *ᵥ (u s).ofLp)) s := by
    rw [hz_bilin]
    filter_upwards [hΦ_deriv, hy_deriv] with s hsΦ hsy
    have hprod : HasDerivAt (fun r ↦ (Φ r, y r)) (A s * Φ s, g s) s := by
      simpa using (hsΦ.hasFDerivAt.prodMk hsy.hasFDerivAt).hasDerivAt
    have hd := ((mulVecBilin (ι := ι) (κ := ι)).hasFDerivAt (Φ s, y s)).comp_hasDerivAt s hprod
    refine hd.congr_deriv ?_
    simp only [IsBoundedBilinearMap.deriv_apply]
    rw [← map_add]
    congr 1
    have hmul : Φ s *ᵥ (g s).ofLp = B s *ᵥ (u s).ofLp := by
      change transitionMatrix A s t₀ *ᵥ (transitionMatrix A t₀ s *ᵥ (B s *ᵥ (u s).ofLp)) = _
      rw [Matrix.mulVec_mulVec, transitionMatrix_mul hA s t₀ s, transitionMatrix_self hA s,
        Matrix.one_mulVec]
    rw [hmul, ← Matrix.mulVec_mulVec, add_comm]
    rfl
  have hz_int : IntegrableOn
      (fun s ↦ (EuclideanSpace.equiv ι ℝ).symm (A s *ᵥ (z s).ofLp + B s *ᵥ (u s).ofLp))
      (Icc a b) := by
    have hz_loc := isLocallyBoundedMeasurable_ctrlTrajectory hA hB t₀ x₀ hu
    simpa only [map_add] using ((isLocallyBoundedMeasurable_mulVec hA hz_loc).add
      (isLocallyBoundedMeasurable_mulVec hB hu)).integrableOn_Icc a b
  have hz_add :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hab hz_int).mp ⟨hz_ac, hz_deriv⟩
  have h_left : IntervalIntegrable
      (fun s ↦ (EuclideanSpace.equiv ι ℝ).symm (A s *ᵥ (z s).ofLp + B s *ᵥ (u s).ofLp))
      volume a t₀ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀_mem.1).mpr
      (hz_int.mono_set (Icc_subset_Icc le_rfl ht₀_mem.2))
  have h_right : IntervalIntegrable
      (fun s ↦ (EuclideanSpace.equiv ι ℝ).symm (A s *ᵥ (z s).ofLp + B s *ᵥ (u s).ofLp))
      volume t₀ t := by
    rcases le_total t₀ t with hle | hle
    · simp only [a, b, min_eq_left hle, max_eq_right hle] at hz_int
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr hz_int
    · simp only [a, b, min_eq_right hle, max_eq_left hle] at hz_int
      exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr hz_int).symm
  have hadj := intervalIntegral.integral_add_adjacent_intervals h_left h_right
  have hzt₀ : z t₀ = x₀ := ctrlTrajectory_self hA B t₀ x₀ u
  have h1 := hz_add t ht_mem
  have h2 := hz_add t₀ ht₀_mem
  rw [hzt₀] at h2
  change z t = x₀ + ∫ s in t₀..t,
    (EuclideanSpace.equiv ι ℝ).symm (A s *ᵥ (z s).ofLp + B s *ᵥ (u s).ofLp)
  rw [h1, h2, ← hadj]
  abel

private lemma eqOn_ctrlTrajectory_of_eq_add_intervalIntegral {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    {a b : ℝ} (hab : a ≤ b) (x₀ : EuclideanSpace ℝ ι) {u : ℝ → EuclideanSpace ℝ κ}
    (hu : IsLocallyBoundedMeasurable u) {z : ℝ → EuclideanSpace ℝ ι}
    (hz_cont : ContinuousOn z (Icc a b))
    (hz_sol : ∀ t ∈ Icc a b,
      z t = x₀ + ∫ s in a..t,
        (EuclideanSpace.equiv ι ℝ).symm (A s *ᵥ (z s).ofLp + B s *ᵥ (u s).ofLp)) :
    EqOn z (ctrlTrajectory A B a x₀ u) (Icc a b) := by
  obtain ⟨KA₀, hKA₀⟩ := hA.exists_bound_Icc a b hab
  let KA : ℝ := max KA₀ 0
  let f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun s w ↦
    (EuclideanSpace.equiv ι ℝ).symm (A s *ᵥ w.ofLp + B s *ᵥ (u s).ofLp)
  have hf_car : ODE.IsCaratheodoryLipschitzOn f a b (fun _ ↦ KA) := by
    refine ⟨hab, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ le_max_right _ _, fun w ↦ ?_, ?_, ?_⟩
    · simpa only [f, map_add] using ((isLocallyBoundedMeasurable_mulVec hA
        (isLocallyBoundedMeasurable_const w)).add
        (isLocallyBoundedMeasurable_mulVec hB hu)).aestronglyMeasurable_Icc a b
    · simpa only [f, map_add] using ((isLocallyBoundedMeasurable_mulVec hA
        (isLocallyBoundedMeasurable_const (0 : EuclideanSpace ℝ ι))).add
        (isLocallyBoundedMeasurable_mulVec hB hu)).integrableOn_Icc a b
    · filter_upwards [hKA₀] with s hsA w₁ w₂
      have hdiff : f s w₁ - f s w₂ =
          (EuclideanSpace.equiv ι ℝ).symm (A s *ᵥ (w₁ - w₂).ofLp) := by
        ext i; simp [f, Matrix.mulVec_sub]
      rw [hdiff]
      calc ‖(EuclideanSpace.equiv ι ℝ).symm (A s *ᵥ (w₁ - w₂).ofLp)‖
          ≤ ‖A s‖ * ‖w₁ - w₂‖ := Matrix.l2_opNorm_mulVec _ _
        _ ≤ KA * ‖w₁ - w₂‖ :=
            mul_le_mul_of_nonneg_right (hsA.trans (le_max_left _ _)) (norm_nonneg _)
  let z' := ctrlTrajectory A B a x₀ u
  have hz'_cont : ContinuousOn z' (Icc a b) := by
    have hz'_loc := isLocallyBoundedMeasurable_ctrlTrajectory hA hB a x₀ hu
    have hint : IntegrableOn (fun s ↦ f s (z' s)) (uIcc a b) volume := by
      rw [uIcc_of_le hab]
      simpa only [f, map_add] using ((isLocallyBoundedMeasurable_mulVec hA hz'_loc).add
        (isLocallyBoundedMeasurable_mulVec hB hu)).integrableOn_Icc a b
    have hprim := intervalIntegral.continuousOn_primitive_interval hint
    rw [uIcc_of_le hab] at hprim
    refine (continuousOn_const (c := x₀) |>.add hprim).congr fun t _ ↦ ?_
    exact ctrlTrajectory_eq_add_intervalIntegral hA hB a x₀ hu t
  have heq₁ := hf_car.eqOn_forwardSol_of_eq_add_intervalIntegral hz_cont hz_sol
  have heq₂ := hf_car.eqOn_forwardSol_of_eq_add_intervalIntegral hz'_cont
    fun t _ ↦ ctrlTrajectory_eq_add_intervalIntegral hA hB a x₀ hu t
  exact fun t ht ↦ (heq₁ ht).trans (heq₂ ht).symm

/-- **Ikeda upper Loewner bound**: for any symmetric Riccati solution `S` on `[t, t + σ]` with
controllable shifted Gramian `W(t, t + σ) > 0`, `S(t) ≤ ikedaUpperMat A B ℒ t σ` (no terminal
semidefiniteness assumption on `S(t + σ)` is needed). -/
theorem ikeda_riccati_upper_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty ι]
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ} {ℒ : ℝ}
    {S : ℝ → Matrix ι ι ℝ} {t σ : ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    (hS : IsRiccatiSolutionOn A B ℒ S t (t + σ))
    (hS_sym : ∀ r ∈ Icc t (t + σ), (S r)ᵀ = S r)
    (hσ : 0 < σ)
    (hW : (ctrlGramian (fun r ↦ A r + ℒ • 1) B t (t + σ)).PosDef) :
    S t ≤ ikedaUpperMat A B ℒ t σ := by
  let Aℒ : ℝ → Matrix ι ι ℝ := fun r ↦ A r + ℒ • 1
  have hAℒ : IsLocallyBoundedMeasurable Aℒ := hA.add (isLocallyBoundedMeasurable_const _)
  set W : Matrix ι ι ℝ := ctrlGramian Aℒ B t (t + σ)
  set Y : Matrix ι ι ℝ := stateEnergyGramian A ℒ t (t + σ)
  have hW_sym : Wᵀ = W := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hW.isHermitian
  set lamMinW : ℝ := hW.isHermitian.eigenvalues₀
    ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hlamW_pos : 0 < lamMinW := eigenvalues₀_last_pos_of_posDef hW
  have hE_eq : ikedaUpperMat A B ℒ t σ =
      W⁻¹ + (Y.trace * (1 + W.trace / lamMinW) ^ 2) • 1 := by
    simp only [ikedaUpperMat_def, Aℒ, W, Y, lamMinW, hW.isHermitian, ↓reduceDIte]
  have hE_sym : (ikedaUpperMat A B ℒ t σ)ᵀ = ikedaUpperMat A B ℒ t σ :=
    transpose_ikedaUpperMat hW.isHermitian
  rw [loewner_le_iff_inner_toEuclideanLin (hS_sym t (left_mem_Icc.mpr (by linarith))) hE_sym]
  intro x
  let w : EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm (W⁻¹ *ᵥ x.ofLp)
  let u : ℝ → EuclideanSpace ℝ κ :=
    fun s ↦ (EuclideanSpace.equiv κ ℝ).symm (-((B s)ᵀ *ᵥ ((transitionMatrix Aℒ t s)ᵀ *ᵥ w.ofLp)))
  have hu : IsLocallyBoundedMeasurable u :=
    (isLocallyBoundedMeasurable_mulVec (isLocallyBoundedMeasurable_transpose hB)
      (isLocallyBoundedMeasurable_mulVec
        (isLocallyBoundedMeasurable_transpose
          (isLocallyBoundedMeasurable_transitionMatrix_right hAℒ t))
        (isLocallyBoundedMeasurable_const w))).neg
  let z : ℝ → EuclideanSpace ℝ ι := ctrlTrajectory Aℒ B t x u
  have hz_sol : ∀ r ∈ Icc t (t + σ),
      z r = z t + ∫ s in t..r,
        (EuclideanSpace.equiv ι ℝ).symm ((A s + ℒ • 1) *ᵥ (z s).ofLp + B s *ᵥ (u s).ofLp) := by
    intro r _
    dsimp only [z]
    rw [ctrlTrajectory_self hAℒ B t x u]
    exact ctrlTrajectory_eq_add_intervalIntegral hAℒ hB t x hu r
  have hz_cont : ContinuousOn z (Icc t (t + σ)) := by
    have hz_loc := isLocallyBoundedMeasurable_ctrlTrajectory hAℒ hB t x hu
    have hint : IntegrableOn
        (fun s ↦ (EuclideanSpace.equiv ι ℝ).symm (Aℒ s *ᵥ (z s).ofLp + B s *ᵥ (u s).ofLp))
        (uIcc t (t + σ)) volume := by
      rw [uIcc_of_le (by linarith : t ≤ t + σ)]
      simpa only [map_add] using ((isLocallyBoundedMeasurable_mulVec hAℒ hz_loc).add
        (isLocallyBoundedMeasurable_mulVec hB hu)).integrableOn_Icc t (t + σ)
    have hprim := intervalIntegral.continuousOn_primitive_interval hint
    rw [uIcc_of_le (by linarith : t ≤ t + σ)] at hprim
    refine (continuousOn_const (c := x) |>.add hprim).congr fun r hr ↦ ?_
    change z r = x + ∫ s in t..r,
      (EuclideanSpace.equiv ι ℝ).symm ((A s + ℒ • 1) *ᵥ (z s).ofLp + B s *ᵥ (u s).ofLp)
    simpa only [z, ctrlTrajectory_self hAℒ B t x u] using hz_sol r hr
  have hcomp := riccati_completion_of_squares (by linarith : t ≤ t + σ) hA hB hS hS_sym
    hu hz_cont hz_sol t (left_mem_Icc.mpr (by linarith))
  have hzt : z t = x := ctrlTrajectory_self hAℒ B t x u
  have hgram_mulVec : ∀ b_end : ℝ,
      (∫ s in t..b_end, transitionMatrix Aℒ t s *ᵥ (B s *ᵥ (u s).ofLp)) =
        -(ctrlGramian Aℒ B t b_end *ᵥ w.ofLp) := by
    intro b_end
    let f_mat : ℝ → Matrix ι ι ℝ :=
      fun s ↦ transitionMatrix Aℒ t s * B s * (B s)ᵀ * (transitionMatrix Aℒ t s)ᵀ
    have hf_int : IntervalIntegrable f_mat volume t b_end :=
      (isLocallyBoundedMeasurable_mul
        (isLocallyBoundedMeasurable_mul
          (isLocallyBoundedMeasurable_mul
            (isLocallyBoundedMeasurable_transitionMatrix_right hAℒ t) hB)
          (isLocallyBoundedMeasurable_transpose hB))
        (isLocallyBoundedMeasurable_transpose
          (isLocallyBoundedMeasurable_transitionMatrix_right hAℒ t))).intervalIntegrable t b_end
    let evalW : Matrix ι ι ℝ →L[ℝ] (ι → ℝ) :=
      ({ toFun := fun M ↦ M *ᵥ w.ofLp
         map_add' := fun M N ↦ Matrix.add_mulVec M N w.ofLp
         map_smul' := fun c M ↦ Matrix.smul_mulVec c M w.ofLp } :
        Matrix ι ι ℝ →ₗ[ℝ] (ι → ℝ)).toContinuousLinearMap
    have h1 := evalW.intervalIntegral_comp_comm hf_int
    change (∫ s in t..b_end, f_mat s *ᵥ w.ofLp) = ctrlGramian Aℒ B t b_end *ᵥ w.ofLp at h1
    rw [← h1, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [f_mat, u, ofLp_euclideanEquiv_symm, Matrix.mulVec_neg,
      Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  have hz_end : z (t + σ) = 0 := by
    apply WithLp.ofLp_injective 2
    simp only [z, ctrlTrajectory_def, ofLp_euclideanEquiv_symm, hgram_mulVec (t + σ),
      Matrix.mulVec_neg]
    have hWw : W *ᵥ w.ofLp = x.ofLp := by
      change W *ᵥ (W⁻¹ *ᵥ x.ofLp) = x.ofLp
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv W (hW.isUnit.map Matrix.detMonoidHom), Matrix.one_mulVec]
    rw [hWw, add_neg_cancel, WithLp.ofLp_zero]
  rw [hzt, hz_end, map_zero, inner_zero_right, zero_add] at hcomp
  have hz_loc := isLocallyBoundedMeasurable_ctrlTrajectory hAℒ hB t x hu
  have hz_sq : IsLocallyBoundedMeasurable (fun s ↦ ‖z s‖ ^ 2) := by
    simpa only [sq, smul_eq_mul] using hz_loc.norm.smul_fun hz_loc.norm
  have hu_sq : IsLocallyBoundedMeasurable (fun s ↦ ‖u s‖ ^ 2) := by
    simpa only [sq, smul_eq_mul] using hu.norm.smul_fun hu.norm
  have hint_z : IntervalIntegrable (fun s ↦ ‖z s‖ ^ 2) volume t (t + σ) :=
    hz_sq.intervalIntegrable t (t + σ)
  have hint_u : IntervalIntegrable (fun s ↦ ‖u s‖ ^ 2) volume t (t + σ) :=
    hu_sq.intervalIntegrable t (t + σ)
  have hint_err : IntervalIntegrable
      (fun s ↦ ‖(EuclideanSpace.equiv κ ℝ).symm
        ((u s).ofLp + (B s)ᵀ *ᵥ (S s *ᵥ (z s).ofLp))‖ ^ 2) volume t (t + σ) := by
    obtain ⟨S_ext, hS_ext, hS_eq⟩ :=
      integrableOn_Icc_of_continuousOn (by linarith : t ≤ t + σ) hS.1
    have hloc := hu.add (isLocallyBoundedMeasurable_mulVec (isLocallyBoundedMeasurable_transpose hB)
      (isLocallyBoundedMeasurable_mulVec hS_ext hz_loc))
    have hloc_sq : IsLocallyBoundedMeasurable
        (fun s ↦ ‖(EuclideanSpace.equiv κ ℝ).symm
          ((u s).ofLp + (B s)ᵀ *ᵥ (S_ext s *ᵥ (z s).ofLp))‖ ^ 2) := by
      have heq : (fun s ↦ ‖(EuclideanSpace.equiv κ ℝ).symm
          ((u s).ofLp + (B s)ᵀ *ᵥ (S_ext s *ᵥ (z s).ofLp))‖ ^ 2) =
          fun s ↦ ‖u s + (EuclideanSpace.equiv κ ℝ).symm
            ((B s)ᵀ *ᵥ ((EuclideanSpace.equiv ι ℝ).symm (S_ext s *ᵥ (z s).ofLp)).ofLp)‖ ^ 2 := by
        ext s; congr 1
      rw [heq]
      simpa only [sq, smul_eq_mul] using hloc.norm.smul_fun hloc.norm
    refine (hloc_sq.intervalIntegrable t (t + σ)).congr fun s hs ↦ ?_
    rw [uIoc_of_le (by linarith : t ≤ t + σ), mem_Ioc] at hs
    simp only [hS_eq ⟨hs.1.le, hs.2⟩]
  have hcomp_le : inner ℝ x ((S t).toEuclideanLin x) ≤
      (∫ s in t..(t + σ), ‖z s‖ ^ 2) + ∫ s in t..(t + σ), ‖u s‖ ^ 2 := by
    have h1 := intervalIntegral.integral_sub (hint_z.add hint_u) hint_err
    have h2 := intervalIntegral.integral_add hint_z hint_u
    have herr_nn : 0 ≤ ∫ s in t..(t + σ),
        ‖(EuclideanSpace.equiv κ ℝ).symm
          ((u s).ofLp + (B s)ᵀ *ᵥ (S s *ᵥ (z s).ofLp))‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun s _ ↦ sq_nonneg _
    linarith
  have hu_cost : (∫ s in t..(t + σ), ‖u s‖ ^ 2) = inner ℝ x ((W⁻¹).toEuclideanLin x) := by
    let f_mat : ℝ → Matrix ι ι ℝ :=
      fun s ↦ transitionMatrix Aℒ t s * B s * (B s)ᵀ * (transitionMatrix Aℒ t s)ᵀ
    have hf_int : IntervalIntegrable f_mat volume t (t + σ) :=
      (isLocallyBoundedMeasurable_mul
        (isLocallyBoundedMeasurable_mul
          (isLocallyBoundedMeasurable_mul
            (isLocallyBoundedMeasurable_transitionMatrix_right hAℒ t) hB)
          (isLocallyBoundedMeasurable_transpose hB))
        (isLocallyBoundedMeasurable_transpose
          (isLocallyBoundedMeasurable_transitionMatrix_right hAℒ t))).intervalIntegrable t (t + σ)
    let qW : Matrix ι ι ℝ →L[ℝ] ℝ :=
      ({ toFun := fun M ↦ inner ℝ w (M.toEuclideanLin w)
         map_add' := fun M N ↦ by simp [map_add, inner_add_right]
         map_smul' := fun c M ↦ by simp [map_smul, real_inner_smul_right] } :
        Matrix ι ι ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap
    have hq := qW.intervalIntegral_comp_comm hf_int
    have hint_eq : (∫ s in t..(t + σ), ‖u s‖ ^ 2) = ∫ s in t..(t + σ), qW (f_mat s) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [qW, f_mat, u, inner_toEuclideanLin_dotProduct,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        ofLp_euclideanEquiv_symm, star_trivial, dotProduct_neg, neg_dotProduct, neg_neg]
      nth_rw 1 [Matrix.mulVec_transpose]
      rw [← Matrix.dotProduct_mulVec]
      nth_rw 1 [Matrix.mulVec_transpose]
      rw [← Matrix.dotProduct_mulVec]
      simp only [← Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hint_eq, hq]
    have hWw : W.toEuclideanLin w = x := by
      apply WithLp.ofLp_injective 2
      change W *ᵥ (W⁻¹ *ᵥ x.ofLp) = x.ofLp
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv W (hW.isUnit.map Matrix.detMonoidHom), Matrix.one_mulVec]
    change inner ℝ w (W.toEuclideanLin w) = inner ℝ x ((W⁻¹).toEuclideanLin x)
    rw [hWw, real_inner_comm]
    rfl
  have hz_cost : (∫ s in t..(t + σ), ‖z s‖ ^ 2) ≤
      Y.trace * (1 + W.trace / lamMinW) ^ 2 * ‖x‖ ^ 2 := by
    have hW_psd : W.PosSemidef := hW.posSemidef
    have hW_norm_le : ‖W‖ ≤ W.trace := by
      rw [hW_psd.l2_opNorm_eq_eigenvalues₀_zero]
      exact hW_psd.eigenvalues₀_zero_le_trace
    have hw_norm : ‖w‖ ≤ lamMinW⁻¹ * ‖x‖ := norm_inv_mulVec_le_of_posDef hW x
    have hz_pt : ∀ s ∈ Icc t (t + σ),
        ‖z s‖ ^ 2 ≤ ((transitionMatrix Aℒ s t)ᵀ * transitionMatrix Aℒ s t).trace *
          ((1 + W.trace / lamMinW) ^ 2 * ‖x‖ ^ 2) := by
      intro s hs
      let vs : EuclideanSpace ℝ ι :=
        (EuclideanSpace.equiv ι ℝ).symm (-(ctrlGramian Aℒ B t s *ᵥ w.ofLp))
      have hzs : z s = (transitionMatrix Aℒ s t).toEuclideanLin (x + vs) := by
        apply WithLp.ofLp_injective 2
        simp only [z, ctrlTrajectory_def, vs, ofLp_euclideanEquiv_symm, hgram_mulVec s,
          Matrix.toLpLin_apply, WithLp.ofLp_add, Matrix.mulVec_add]
      rw [hzs]
      have htr_le := norm_toEuclideanLin_sq_le_trace_mul_norm_sq (transitionMatrix Aℒ s t) (x + vs)
      have hWs_psd : (ctrlGramian Aℒ B t s).PosSemidef :=
        posSemidef_ctrlGramian hAℒ hB hs.1
      have hWs_sym : (ctrlGramian Aℒ B t s)ᵀ = ctrlGramian Aℒ B t s := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
          hWs_psd.isHermitian
      have hWs_le : ctrlGramian Aℒ B t s ≤ W := by
        rw [loewner_le_iff_inner_toEuclideanLin hWs_sym hW_sym]
        intro η
        rw [inner_toEuclideanLin_ctrlGramian hAℒ hB t s η,
          inner_toEuclideanLin_ctrlGramian hAℒ hB t (t + σ) η]
        refine intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
          (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
        have hloc := isLocallyBoundedMeasurable_mulVec (isLocallyBoundedMeasurable_transpose hB)
          (isLocallyBoundedMeasurable_mulVec
            (isLocallyBoundedMeasurable_transpose
              (isLocallyBoundedMeasurable_transitionMatrix_right hAℒ t))
            (isLocallyBoundedMeasurable_const η))
        have hloc_sq : IsLocallyBoundedMeasurable (fun r ↦ ‖(EuclideanSpace.equiv κ ℝ).symm
            ((B r)ᵀ *ᵥ ((transitionMatrix Aℒ t r)ᵀ *ᵥ η.ofLp))‖ ^ 2) := by
          simpa only [sq, smul_eq_mul, ofLp_euclideanEquiv_symm] using
            hloc.norm.smul_fun hloc.norm
        exact hloc_sq.intervalIntegrable t (t + σ)
      have hvs_norm : ‖vs‖ ≤ (W.trace / lamMinW) * ‖x‖ := by
        have hvs_eq : vs = -((ctrlGramian Aℒ B t s).toEuclideanLin w) := by
          ext i; simp [vs]
        rw [hvs_eq, norm_neg]
        calc ‖(ctrlGramian Aℒ B t s).toEuclideanLin w‖
            ≤ ‖ctrlGramian Aℒ B t s‖ * ‖w‖ := Matrix.l2_opNorm_mulVec _ w
          _ ≤ W.trace * (lamMinW⁻¹ * ‖x‖) :=
              mul_le_mul ((norm_le_of_posSemidef_le hWs_psd hWs_le).trans hW_norm_le)
                hw_norm (norm_nonneg w) (le_trans (norm_nonneg W) hW_norm_le)
          _ = (W.trace / lamMinW) * ‖x‖ := by ring
      have hxv_norm : ‖x + vs‖ ≤ (1 + W.trace / lamMinW) * ‖x‖ := by
        calc ‖x + vs‖ ≤ ‖x‖ + ‖vs‖ := norm_add_le x vs
          _ ≤ ‖x‖ + (W.trace / lamMinW) * ‖x‖ := by gcongr
          _ = (1 + W.trace / lamMinW) * ‖x‖ := by ring
      have hxv_sq : ‖x + vs‖ ^ 2 ≤ (1 + W.trace / lamMinW) ^ 2 * ‖x‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hxv_norm 2
        rwa [mul_pow] at h1
      have htr_nn : 0 ≤ ((transitionMatrix Aℒ s t)ᵀ * transitionMatrix Aℒ s t).trace :=
        trace_nonneg_of_posSemidef (Matrix.posSemidef_transpose_mul_self (transitionMatrix Aℒ s t))
      exact htr_le.trans (mul_le_mul_of_nonneg_left hxv_sq htr_nn)
    have hint_mat : IntervalIntegrable
        (fun s ↦ (transitionMatrix Aℒ s t)ᵀ * transitionMatrix Aℒ s t) volume t (t + σ) :=
      (isLocallyBoundedMeasurable_mul
        (isLocallyBoundedMeasurable_transpose
          (isLocallyBoundedMeasurable_transitionMatrix_left hAℒ t))
        (isLocallyBoundedMeasurable_transitionMatrix_left hAℒ t)).intervalIntegrable t (t + σ)
    have hint_tr : IntervalIntegrable
        (fun s ↦ ((transitionMatrix Aℒ s t)ᵀ * transitionMatrix Aℒ s t).trace *
          ((1 + W.trace / lamMinW) ^ 2 * ‖x‖ ^ 2)) volume t (t + σ) :=
      (intervalIntegrable_trace hint_mat).mul_const _
    calc ∫ s in t..(t + σ), ‖z s‖ ^ 2
        ≤ ∫ s in t..(t + σ), ((transitionMatrix Aℒ s t)ᵀ * transitionMatrix Aℒ s t).trace *
            ((1 + W.trace / lamMinW) ^ 2 * ‖x‖ ^ 2) :=
          intervalIntegral.integral_mono_on (by linarith) hint_z hint_tr hz_pt
      _ = (∫ s in t..(t + σ), ((transitionMatrix Aℒ s t)ᵀ * transitionMatrix Aℒ s t).trace) *
            ((1 + W.trace / lamMinW) ^ 2 * ‖x‖ ^ 2) :=
          intervalIntegral.integral_mul_const _ _
      _ = Y.trace * (1 + W.trace / lamMinW) ^ 2 * ‖x‖ ^ 2 := by
          rw [← trace_intervalIntegral hint_mat]; simp [Y, stateEnergyGramian_def, Aℒ, mul_assoc]
  rw [hE_eq, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  have h1x : (1 : Matrix ι ι ℝ).toEuclideanLin x = x := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  rw [h1x, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  linarith

/-- **Ikeda lower Loewner bound**: for any symmetric Riccati solution `S` on `[t, t + σ]` with
`S(t + σ)` positive semidefinite and `σ > 0`, `(ikedaLowerScalar A B ℒ t σ)⁻¹ • 1 ≤ S(t)`. -/
theorem ikeda_riccati_lower_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty ι]
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ} {ℒ : ℝ}
    {S : ℝ → Matrix ι ι ℝ} {t σ : ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    (hS : IsRiccatiSolutionOn A B ℒ S t (t + σ))
    (hS_sym : ∀ r ∈ Icc t (t + σ), (S r)ᵀ = S r)
    (hS_psd : (S (t + σ)).PosSemidef)
    (hσ : 0 < σ) :
    (ikedaLowerScalar A B ℒ t σ)⁻¹ • (1 : Matrix ι ι ℝ) ≤ S t := by
  let Aℒ : ℝ → Matrix ι ι ℝ := fun r ↦ A r + ℒ • 1
  have hAℒ : IsLocallyBoundedMeasurable Aℒ := hA.add (isLocallyBoundedMeasurable_const _)
  set W : Matrix ι ι ℝ := ctrlGramian Aℒ B t (t + σ)
  set Y : Matrix ι ι ℝ := stateEnergyGramian A ℒ t (t + σ)
  have hY_pd : Y.PosDef := posDef_stateEnergyGramian hA ℒ t σ hσ
  have hY_psd : Y.PosSemidef := hY_pd.posSemidef
  have hW_psd : W.PosSemidef := posSemidef_ctrlGramian hAℒ hB (by linarith)
  set lamMinY : ℝ := hY_pd.isHermitian.eigenvalues₀
    ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hlamY_pos : 0 < lamMinY := eigenvalues₀_last_pos_of_posDef hY_pd
  have hd_eq : ikedaLowerScalar A B ℒ t σ =
      lamMinY⁻¹ + W.trace * (1 + Y.trace / lamMinY) ^ 2 := by
    simp only [ikedaLowerScalar_def, Aℒ, W, Y, lamMinY, hY_pd.isHermitian, ↓reduceDIte]
  have hW_tr : 0 ≤ W.trace := trace_nonneg_of_posSemidef hW_psd
  have hY_tr : 0 ≤ Y.trace := trace_nonneg_of_posSemidef hY_psd
  have hd_pos : 0 < ikedaLowerScalar A B ℒ t σ := by
    rw [hd_eq]
    have h1 : 0 < lamMinY⁻¹ := inv_pos.mpr hlamY_pos
    have h2 : 0 ≤ W.trace * (1 + Y.trace / lamMinY) ^ 2 := by positivity
    linarith
  have hL_sym : ((ikedaLowerScalar A B ℒ t σ)⁻¹ • (1 : Matrix ι ι ℝ))ᵀ =
      (ikedaLowerScalar A B ℒ t σ)⁻¹ • (1 : Matrix ι ι ℝ) := by
    rw [Matrix.transpose_smul, Matrix.transpose_one]
  rw [loewner_le_iff_inner_toEuclideanLin hL_sym (hS_sym t (left_mem_Icc.mpr (by linarith)))]
  intro x
  have h1x : (1 : Matrix ι ι ℝ).toEuclideanLin x = x := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  rw [map_smul, LinearMap.smul_apply, h1x, real_inner_smul_right,
    real_inner_self_eq_norm_sq, inv_mul_le_iff₀ hd_pos]
  obtain ⟨z, u, hu, hz_cont, hzt, _, hz_sol, hcost⟩ :=
    riccati_optimal_cost_eq (by linarith : t ≤ t + σ) hA hB hS hS_sym
      (left_mem_Icc.mpr (by linarith)) x
  have hterm_nn : 0 ≤ inner ℝ (z (t + σ)) ((S (t + σ)).toEuclideanLin (z (t + σ))) :=
    inner_nonneg_of_posSemidef hS_psd (z (t + σ))
  obtain ⟨z_ext, hz_ext, hz_eq⟩ :=
    integrableOn_Icc_of_continuousOn (by linarith : t ≤ t + σ) hz_cont
  have hz_ext_sq : IsLocallyBoundedMeasurable (fun s ↦ ‖z_ext s‖ ^ 2) := by
    simpa only [sq, smul_eq_mul] using hz_ext.norm.smul_fun hz_ext.norm
  have hint_z : IntervalIntegrable (fun s ↦ ‖z s‖ ^ 2) volume t (t + σ) := by
    refine (hz_ext_sq.intervalIntegrable t (t + σ)).congr fun s hs ↦ ?_
    rw [uIoc_of_le (by linarith : t ≤ t + σ), mem_Ioc] at hs
    simp only [hz_eq ⟨hs.1.le, hs.2⟩]
  have hu_sq : IsLocallyBoundedMeasurable (fun s ↦ ‖u s‖ ^ 2) := by
    simpa only [sq, smul_eq_mul] using hu.norm.smul_fun hu.norm
  have hint_u : IntervalIntegrable (fun s ↦ ‖u s‖ ^ 2) volume t (t + σ) :=
    hu_sq.intervalIntegrable t (t + σ)
  set Jz : ℝ := ∫ s in t..(t + σ), ‖z s‖ ^ 2
  set Ju : ℝ := ∫ s in t..(t + σ), ‖u s‖ ^ 2
  have hJz_nn : 0 ≤ Jz := intervalIntegral.integral_nonneg (by linarith) fun s _ ↦ sq_nonneg _
  have hJu_nn : 0 ≤ Ju := intervalIntegral.integral_nonneg (by linarith) fun s _ ↦ sq_nonneg _
  have hJ_le : Jz + Ju ≤ inner ℝ x ((S t).toEuclideanLin x) := by
    rw [hcost, intervalIntegral.integral_add hint_z hint_u]; linarith
  have hz_ctrl : EqOn z (ctrlTrajectory Aℒ B t x u) (Icc t (t + σ)) :=
    eqOn_ctrlTrajectory_of_eq_add_intervalIntegral hAℒ hB (by linarith) x hu hz_cont
      (fun r hr ↦ by simpa only [hzt] using hz_sol r hr)
  let g : ℝ → EuclideanSpace ℝ ι := fun s ↦
    (EuclideanSpace.equiv ι ℝ).symm (transitionMatrix Aℒ t s *ᵥ (B s *ᵥ (u s).ofLp))
  have hg_loc : IsLocallyBoundedMeasurable g :=
    isLocallyBoundedMeasurable_mulVec (isLocallyBoundedMeasurable_transitionMatrix_right hAℒ t)
      (isLocallyBoundedMeasurable_mulVec hB hu)
  let v : ℝ → EuclideanSpace ℝ ι := fun s ↦ ∫ r in t..s, g r
  have hv_norm : ∀ s ∈ Icc t (t + σ), ‖v s‖ ≤ Real.sqrt W.trace * Real.sqrt Ju := by
    intro s hs
    have hinner_v : ∀ η : EuclideanSpace ℝ ι,
        inner ℝ η (v s) ≤ Real.sqrt W.trace * ‖η‖ * Real.sqrt Ju := by
      intro η
      let innerη : EuclideanSpace ℝ ι →L[ℝ] ℝ := innerSL ℝ η
      have hcomm : inner ℝ η (v s) = ∫ r in t..s, inner ℝ η (g r) := by
        simpa only [v, innerη, innerSL_apply_apply] using
          (innerη.intervalIntegral_comp_comm (hg_loc.intervalIntegrable t s)).symm
      rw [hcomm]
      let φ : ℝ → EuclideanSpace ℝ κ := fun r ↦
        (EuclideanSpace.equiv κ ℝ).symm ((B r)ᵀ *ᵥ ((transitionMatrix Aℒ t r)ᵀ *ᵥ η.ofLp))
      have hφ_loc : IsLocallyBoundedMeasurable φ :=
        isLocallyBoundedMeasurable_mulVec (isLocallyBoundedMeasurable_transpose hB)
          (isLocallyBoundedMeasurable_mulVec
            (isLocallyBoundedMeasurable_transpose
              (isLocallyBoundedMeasurable_transitionMatrix_right hAℒ t))
            (isLocallyBoundedMeasurable_const η))
      have hφ_sq : IsLocallyBoundedMeasurable (fun r ↦ ‖φ r‖ ^ 2) := by
        simpa only [sq, smul_eq_mul] using hφ_loc.norm.smul_fun hφ_loc.norm
      have hint_φ : IntervalIntegrable (fun r ↦ ‖φ r‖ ^ 2) volume t s :=
        hφ_sq.intervalIntegrable t s
      have hint_u_ts : IntervalIntegrable (fun r ↦ ‖u r‖ ^ 2) volume t s :=
        hint_u.mono_set (uIcc_subset_uIcc left_mem_uIcc
          ((uIcc_of_le (by linarith : t ≤ t + σ)).symm ▸ hs))
      have hprod_loc : IsLocallyBoundedMeasurable (fun r ↦ ‖φ r‖ * ‖u r‖) := by
        simpa only [smul_eq_mul] using hφ_loc.norm.smul_fun hu.norm
      have hint_prod : IntervalIntegrable (fun r ↦ ‖φ r‖ * ‖u r‖) volume t s :=
        hprod_loc.intervalIntegrable t s
      have hg_int_ts := hg_loc.intervalIntegrable t s
      have hint_ig : IntervalIntegrable (fun r ↦ inner ℝ η (g r)) volume t s := by
        simpa only [innerη, innerSL_apply_apply] using
          ⟨innerη.integrable_comp hg_int_ts.1, innerη.integrable_comp hg_int_ts.2⟩
      have hpt : (∫ r in t..s, inner ℝ η (g r)) ≤ ∫ r in t..s, ‖φ r‖ * ‖u r‖ := by
        refine intervalIntegral.integral_mono_on hs.1 hint_ig hint_prod fun r _ ↦ ?_
        have heq_inner : inner ℝ η (g r) = inner ℝ (φ r) (u r) := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, g, φ, ofLp_euclideanEquiv_symm,
            star_trivial]
          rw [dotProduct_comm _ η.ofLp, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
        rw [heq_inner]
        exact real_inner_le_norm (φ r) (u r)
      have hcs := integral_mul_le_sqrt_mul_sqrt hs.1 hint_φ hint_u_ts hint_prod
      have hφ_int : (∫ r in t..s, ‖φ r‖ ^ 2) ≤ W.trace * ‖η‖ ^ 2 := by
        have h1 : (∫ r in t..s, ‖φ r‖ ^ 2) ≤ ∫ r in t..(t + σ), ‖φ r‖ ^ 2 :=
          intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
            (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (hφ_sq.intervalIntegrable t (t + σ))
        have h2 : (∫ r in t..(t + σ), ‖φ r‖ ^ 2) = inner ℝ η (W.toEuclideanLin η) :=
          (inner_toEuclideanLin_ctrlGramian hAℒ hB t (t + σ) η).symm
        have h3 : inner ℝ η (W.toEuclideanLin η) ≤ W.trace * ‖η‖ ^ 2 :=
          (hW_psd.isHermitian.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq η).trans
            (mul_le_mul_of_nonneg_right hW_psd.eigenvalues₀_zero_le_trace (sq_nonneg _))
        linarith
      have hu_int : (∫ r in t..s, ‖u r‖ ^ 2) ≤ Ju :=
        intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
          (Eventually.of_forall fun _ ↦ sq_nonneg _) hint_u
      calc ∫ r in t..s, inner ℝ η (g r)
          ≤ ∫ r in t..s, ‖φ r‖ * ‖u r‖ := hpt
        _ ≤ Real.sqrt (∫ r in t..s, ‖φ r‖ ^ 2) * Real.sqrt (∫ r in t..s, ‖u r‖ ^ 2) := hcs
        _ ≤ Real.sqrt (W.trace * ‖η‖ ^ 2) * Real.sqrt Ju :=
            mul_le_mul (Real.sqrt_le_sqrt hφ_int) (Real.sqrt_le_sqrt hu_int)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = Real.sqrt W.trace * ‖η‖ * Real.sqrt Ju := by
            rw [Real.sqrt_mul hW_tr, Real.sqrt_sq (norm_nonneg η)]
    by_cases hv0 : v s = 0
    · rw [hv0, norm_zero]; positivity
    · have hv_pos : 0 < ‖v s‖ := norm_pos_iff.mpr hv0
      have hspec := hinner_v (v s)
      rw [real_inner_self_eq_norm_sq] at hspec
      nlinarith
  let z₀ : ℝ → EuclideanSpace ℝ ι :=
    fun s ↦ (transitionMatrix Aℒ s t).toEuclideanLin x
  let z₁ : ℝ → EuclideanSpace ℝ ι :=
    fun s ↦ (transitionMatrix Aℒ s t).toEuclideanLin (v s)
  have hz_split : ∀ s ∈ Icc t (t + σ), z s = z₀ s + z₁ s := by
    intro s hs
    rw [hz_ctrl hs]
    apply WithLp.ofLp_injective 2
    have hcomm := (EuclideanSpace.equiv ι ℝ).toContinuousLinearMap.intervalIntegral_comp_comm
      (hg_loc.intervalIntegrable t s)
    have hcomm' : (∫ r in t..s, transitionMatrix Aℒ t r *ᵥ (B r *ᵥ (u r).ofLp)) = (v s).ofLp :=
      hcomm
    change (ctrlTrajectory Aℒ B t x u s).ofLp = (z₀ s + z₁ s).ofLp
    rw [ctrlTrajectory_def, ofLp_euclideanEquiv_symm, hcomm']
    rfl
  have hz₀_loc : IsLocallyBoundedMeasurable z₀ :=
    isLocallyBoundedMeasurable_mulVec (isLocallyBoundedMeasurable_transitionMatrix_left hAℒ t)
      (isLocallyBoundedMeasurable_const x)
  have hz₁_loc : IsLocallyBoundedMeasurable z₁ := by
    have hv_loc : IsLocallyBoundedMeasurable v :=
      isLocallyBoundedMeasurable_intervalIntegral hg_loc t
    exact isLocallyBoundedMeasurable_mulVec
      (isLocallyBoundedMeasurable_transitionMatrix_left hAℒ t) hv_loc
  have hz₀_sq : IsLocallyBoundedMeasurable (fun s ↦ ‖z₀ s‖ ^ 2) := by
    simpa only [sq, smul_eq_mul] using hz₀_loc.norm.smul_fun hz₀_loc.norm
  have hz₁_sq : IsLocallyBoundedMeasurable (fun s ↦ ‖z₁ s‖ ^ 2) := by
    simpa only [sq, smul_eq_mul] using hz₁_loc.norm.smul_fun hz₁_loc.norm
  have hint_z₀ : IntervalIntegrable (fun s ↦ ‖z₀ s‖ ^ 2) volume t (t + σ) :=
    hz₀_sq.intervalIntegrable t (t + σ)
  have hint_z₁ : IntervalIntegrable (fun s ↦ ‖z₁ s‖ ^ 2) volume t (t + σ) :=
    hz₁_sq.intervalIntegrable t (t + σ)
  have hzz₁_loc : IsLocallyBoundedMeasurable (fun s ↦ ‖z_ext s‖ * ‖z₁ s‖) := by
    simpa only [smul_eq_mul] using hz_ext.norm.smul_fun hz₁_loc.norm
  have hint_zz₁ : IntervalIntegrable (fun s ↦ ‖z s‖ * ‖z₁ s‖) volume t (t + σ) := by
    refine (hzz₁_loc.intervalIntegrable t (t + σ)).congr fun s hs ↦ ?_
    rw [uIoc_of_le (by linarith : t ≤ t + σ), mem_Ioc] at hs
    simp only [hz_eq ⟨hs.1.le, hs.2⟩]
  have hz₁_int : (∫ s in t..(t + σ), ‖z₁ s‖ ^ 2) ≤ Y.trace * W.trace * Ju := by
    have hint_mat : IntervalIntegrable
        (fun s ↦ (transitionMatrix Aℒ s t)ᵀ * transitionMatrix Aℒ s t) volume t (t + σ) :=
      (isLocallyBoundedMeasurable_mul
        (isLocallyBoundedMeasurable_transpose
          (isLocallyBoundedMeasurable_transitionMatrix_left hAℒ t))
        (isLocallyBoundedMeasurable_transitionMatrix_left hAℒ t)).intervalIntegrable t (t + σ)
    have hint_tr : IntervalIntegrable
        (fun s ↦ ((transitionMatrix Aℒ s t)ᵀ * transitionMatrix Aℒ s t).trace * (W.trace * Ju))
        volume t (t + σ) :=
      (intervalIntegrable_trace hint_mat).mul_const _
    calc ∫ s in t..(t + σ), ‖z₁ s‖ ^ 2
        ≤ ∫ s in t..(t + σ),
            ((transitionMatrix Aℒ s t)ᵀ * transitionMatrix Aℒ s t).trace * (W.trace * Ju) := by
          refine intervalIntegral.integral_mono_on (by linarith) hint_z₁ hint_tr fun s hs ↦ ?_
          have htr := norm_toEuclideanLin_sq_le_trace_mul_norm_sq (transitionMatrix Aℒ s t) (v s)
          have hvs := hv_norm s hs
          have hvs_sq : ‖v s‖ ^ 2 ≤ W.trace * Ju := by
            have h1 := pow_le_pow_left₀ (norm_nonneg _) hvs 2
            rwa [mul_pow, Real.sq_sqrt hW_tr, Real.sq_sqrt hJu_nn] at h1
          have htr_nn : 0 ≤ ((transitionMatrix Aℒ s t)ᵀ * transitionMatrix Aℒ s t).trace :=
            trace_nonneg_of_posSemidef
              (Matrix.posSemidef_transpose_mul_self (transitionMatrix Aℒ s t))
          exact htr.trans (mul_le_mul_of_nonneg_left hvs_sq htr_nn)
      _ = (∫ s in t..(t + σ), ((transitionMatrix Aℒ s t)ᵀ * transitionMatrix Aℒ s t).trace) *
            (W.trace * Ju) := intervalIntegral.integral_mul_const _ _
      _ = Y.trace * W.trace * Ju := by
          rw [← trace_intervalIntegral hint_mat]; simp [Y, stateEnergyGramian_def, Aℒ, mul_assoc]
  have hz₀_low : lamMinY * ‖x‖ ^ 2 ≤ ∫ s in t..(t + σ), ‖z₀ s‖ ^ 2 := by
    have h1 : lamMinY * ‖x‖ ^ 2 ≤ inner ℝ x (Y.toEuclideanLin x) :=
      hY_pd.isHermitian.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin x
    have h2 : inner ℝ x (Y.toEuclideanLin x) = ∫ s in t..(t + σ), ‖z₀ s‖ ^ 2 :=
      inner_toEuclideanLin_stateEnergyGramian hA ℒ t (t + σ) x
    linarith
  have hz₀_high : (∫ s in t..(t + σ), ‖z₀ s‖ ^ 2) ≤
      (Real.sqrt Jz + Real.sqrt (Y.trace * W.trace * Ju)) ^ 2 := by
    have hid : (fun s ↦ ‖z s‖ ^ 2 + 2 * (‖z s‖ * ‖z₁ s‖) + ‖z₁ s‖ ^ 2) =
        fun s ↦ (‖z s‖ + ‖z₁ s‖) ^ 2 := by ext s; ring
    have hint_rhs : IntervalIntegrable (fun s ↦ (‖z s‖ + ‖z₁ s‖) ^ 2) volume t (t + σ) := by
      rw [← hid]
      exact (hint_z.add (hint_zz₁.const_mul 2)).add hint_z₁
    have hpt_le : (∫ s in t..(t + σ), ‖z₀ s‖ ^ 2) ≤ ∫ s in t..(t + σ), (‖z s‖ + ‖z₁ s‖) ^ 2 := by
      refine intervalIntegral.integral_mono_on (by linarith) hint_z₀ hint_rhs fun s hs ↦ ?_
      have hsub : z₀ s = z s - z₁ s := eq_sub_of_add_eq (hz_split s hs).symm
      have hn : ‖z₀ s‖ ≤ ‖z s‖ + ‖z₁ s‖ := by rw [hsub]; exact norm_sub_le (z s) (z₁ s)
      exact pow_le_pow_left₀ (norm_nonneg _) hn 2
    rw [← hid, intervalIntegral.integral_add (hint_z.add (hint_zz₁.const_mul 2)) hint_z₁,
      intervalIntegral.integral_add hint_z (hint_zz₁.const_mul 2),
      intervalIntegral.integral_const_mul] at hpt_le
    have hcs := integral_mul_le_sqrt_mul_sqrt (by linarith : t ≤ t + σ) hint_z hint_z₁ hint_zz₁
    set Jz₁ := ∫ s in t..(t + σ), ‖z₁ s‖ ^ 2
    have hJz₁_nn : 0 ≤ Jz₁ := intervalIntegral.integral_nonneg (by linarith) fun s _ ↦ sq_nonneg _
    have hsq1 : (∫ s in t..(t + σ), ‖z₀ s‖ ^ 2) ≤ (Real.sqrt Jz + Real.sqrt Jz₁) ^ 2 := by
      have hpow : (Real.sqrt Jz + Real.sqrt Jz₁) ^ 2 =
          Jz + 2 * (Real.sqrt Jz * Real.sqrt Jz₁) + Jz₁ := by
        rw [add_sq, Real.sq_sqrt hJz_nn, Real.sq_sqrt hJz₁_nn]; ring
      linarith
    have hsq2 : Real.sqrt Jz + Real.sqrt Jz₁ ≤ Real.sqrt Jz + Real.sqrt (Y.trace * W.trace * Ju) :=
      by gcongr
    exact hsq1.trans (pow_le_pow_left₀ (by positivity) hsq2 2)
  have hnorm_sq : ‖x‖ ^ 2 ≤
      (Real.sqrt lamMinY⁻¹ * Real.sqrt Jz +
        Real.sqrt (W.trace * (Y.trace / lamMinY)) * Real.sqrt Ju) ^ 2 := by
    have h1 : ‖x‖ ^ 2 ≤ lamMinY⁻¹ * (Real.sqrt Jz + Real.sqrt (Y.trace * W.trace * Ju)) ^ 2 := by
      rw [le_inv_mul_iff₀ hlamY_pos]
      linarith
    have heq_sq : lamMinY⁻¹ * (Real.sqrt Jz + Real.sqrt (Y.trace * W.trace * Ju)) ^ 2 =
        (Real.sqrt lamMinY⁻¹ * Real.sqrt Jz +
          Real.sqrt (W.trace * (Y.trace / lamMinY)) * Real.sqrt Ju) ^ 2 := by
      rw [add_sq, add_sq, mul_pow, mul_pow, Real.sq_sqrt (inv_nonneg.mpr hlamY_pos.le),
        Real.sq_sqrt hJz_nn, Real.sq_sqrt (by positivity), Real.sq_sqrt hJu_nn,
        Real.sq_sqrt (by positivity)]
      have hcross : Real.sqrt lamMinY⁻¹ * Real.sqrt Jz *
          (Real.sqrt (W.trace * (Y.trace / lamMinY)) * Real.sqrt Ju) =
          lamMinY⁻¹ * (Real.sqrt Jz * Real.sqrt (Y.trace * W.trace * Ju)) := by
        have hL : Real.sqrt lamMinY⁻¹ * Real.sqrt (W.trace * (Y.trace / lamMinY)) =
            lamMinY⁻¹ * Real.sqrt (Y.trace * W.trace) := by
          rw [← Real.sqrt_mul (inv_nonneg.mpr hlamY_pos.le)]
          have hrew : lamMinY⁻¹ * (W.trace * (Y.trace / lamMinY)) =
              (lamMinY⁻¹) ^ 2 * (Y.trace * W.trace) := by ring
          rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hlamY_pos.le)]
        have hR : Real.sqrt (Y.trace * W.trace * Ju) =
            Real.sqrt (Y.trace * W.trace) * Real.sqrt Ju :=
          Real.sqrt_mul (mul_nonneg hY_tr hW_tr) Ju
        rw [hR]
        calc Real.sqrt lamMinY⁻¹ * Real.sqrt Jz *
              (Real.sqrt (W.trace * (Y.trace / lamMinY)) * Real.sqrt Ju)
            = (Real.sqrt lamMinY⁻¹ * Real.sqrt (W.trace * (Y.trace / lamMinY))) *
                (Real.sqrt Jz * Real.sqrt Ju) := by ring
          _ = (lamMinY⁻¹ * Real.sqrt (Y.trace * W.trace)) * (Real.sqrt Jz * Real.sqrt Ju) := by
              rw [hL]
          _ = lamMinY⁻¹ * (Real.sqrt Jz * (Real.sqrt (Y.trace * W.trace) * Real.sqrt Ju)) := by
              ring
      linear_combination -2 * hcross
    rwa [heq_sq] at h1
  have hcs_scal : (Real.sqrt lamMinY⁻¹ * Real.sqrt Jz +
      Real.sqrt (W.trace * (Y.trace / lamMinY)) * Real.sqrt Ju) ^ 2 ≤
      (lamMinY⁻¹ + W.trace * (Y.trace / lamMinY)) * (Jz + Ju) := by
    have hdiff : (lamMinY⁻¹ + W.trace * (Y.trace / lamMinY)) * (Jz + Ju) -
        (Real.sqrt lamMinY⁻¹ * Real.sqrt Jz +
          Real.sqrt (W.trace * (Y.trace / lamMinY)) * Real.sqrt Ju) ^ 2 =
        (Real.sqrt lamMinY⁻¹ * Real.sqrt Ju -
          Real.sqrt (W.trace * (Y.trace / lamMinY)) * Real.sqrt Jz) ^ 2 := by
      rw [add_sq, sub_sq, mul_pow, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (inv_nonneg.mpr hlamY_pos.le), Real.sq_sqrt hJz_nn,
        Real.sq_sqrt (by positivity), Real.sq_sqrt hJu_nn]
      ring
    linarith [sq_nonneg (Real.sqrt lamMinY⁻¹ * Real.sqrt Ju -
      Real.sqrt (W.trace * (Y.trace / lamMinY)) * Real.sqrt Jz)]
  have hr_le : Y.trace / lamMinY ≤ (1 + Y.trace / lamMinY) ^ 2 := by
    have hr_nn : 0 ≤ Y.trace / lamMinY := div_nonneg hY_tr hlamY_pos.le
    nlinarith [sq_nonneg (Y.trace / lamMinY)]
  have hd_ge : lamMinY⁻¹ + W.trace * (Y.trace / lamMinY) ≤ ikedaLowerScalar A B ℒ t σ := by
    rw [hd_eq]; gcongr
  calc ‖x‖ ^ 2
      ≤ (lamMinY⁻¹ + W.trace * (Y.trace / lamMinY)) * (Jz + Ju) := hnorm_sq.trans hcs_scal
    _ ≤ ikedaLowerScalar A B ℒ t σ * (Jz + Ju) :=
        mul_le_mul_of_nonneg_right hd_ge (add_nonneg hJz_nn hJu_nn)
    _ ≤ ikedaLowerScalar A B ℒ t σ * inner ℝ x ((S t).toEuclideanLin x) :=
        mul_le_mul_of_nonneg_left hJ_le hd_pos.le

end IkedaBounds

end Papers.arxiv_2508_09918
