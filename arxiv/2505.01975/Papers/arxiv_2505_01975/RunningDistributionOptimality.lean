module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asmaa Eldesoukey, Mahmoud Abdelgalil,
   Tryphon T. Georgiou, "Collective steering: Tracer-informed dynamics", arXiv:2505.01975,
   https://arxiv.org/abs/2505.01975. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01975.RunningDistribution

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Papers.arxiv_2505_01975.Variational
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Pontryagin Necessary Conditions for Running-Distribution Collective Steering

This module formalizes Proposition 3 (`\label{prop:proptracer}`) of Eldesoukey, Abdelgalil, and
Georgiou, *Collective steering: Tracer-informed dynamics* (`arXiv:2505.01975`), establishing $C^1$
regularity of the optimal state transition $\Phi^\star$ and costate $P^\star$, continuity of the
skew-symmetric multiplier $\Omega^\star$, the Sylvester–Lyapunov coupling equation, and terminal
transversality $P_1^\star \perp T_{\Phi_1^\star}\mathcal{S}$ for Problem 1 and Problem $1'$. All
results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2505.01975».necessary_conditions_problem1Prime`:
  Pontryagin two-point boundary-value necessary conditions and $C^1$ regularity for Problem $1'$.
* `Papers.«arxiv-2505.01975».necessary_conditions_problem1`:
  Pontryagin two-point boundary-value necessary conditions and $C^1$ regularity for Problem 1.

## Source correspondence

* Section III.A (`\label{sec:problem1}`, lines 338–391 of `main.tex`), Proposition 3
  (`\label{prop:proptracer}`, `\eqref{eq:neccPhi}`, `\eqref{eq:lyap-omega}`, `\eqref{eq:neccP}`,
  `\eqref{eq:surfnecc}`): `necessary_conditions_problem1Prime`, `necessary_conditions_problem1`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Frobenius MatrixOrder NNReal
  Papers.arxiv_2505_01975.Frobenius RealInnerProductSpace Topology

namespace Papers.arxiv_2505_01975

/-! ### Pontryagin Necessary Conditions of Optimality and $C^1$ Regularity -/

section NecessaryConditions

private lemma integral_Icc_eq_intervalIntegral_opt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (hab : a ≤ b) (f : ℝ → E) :
    ∫ t in Icc a b, f t = ∫ t in a..b, f t := by
  rw [intervalIntegral.integral_of_le hab, Measure.restrict_congr_set Ioc_ae_eq_Icc]

private theorem finiteDimensional_matrix (p q : ℕ) :
    FiniteDimensional ℝ (Matrix (Fin p) (Fin q) ℝ) :=
  inferInstance

private def skewSubmodule (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {A | Aᵀ = -A}
  zero_mem' := by simp
  add_mem' {A B} hA hB := by rw [Set.mem_ofPred_eq, Matrix.transpose_add, hA, hB, neg_add]
  smul_mem' c {A} hA := by rw [Set.mem_ofPred_eq, Matrix.transpose_smul, hA, smul_neg]

private noncomputable def skewPartCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] skewSubmodule n := by
  have : FiniteDimensional ℝ (Matrix (Fin n) (Fin n) ℝ) := finiteDimensional_matrix n n
  exact LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ ⟨(1 / 2 : ℝ) • (M - Mᵀ), by
        change ((1 / 2 : ℝ) • (M - Mᵀ))ᵀ = -((1 / 2 : ℝ) • (M - Mᵀ))
        rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose,
          ← smul_neg, neg_sub]⟩
      map_add' := fun A B ↦ by
        ext1
        change (1 / 2 : ℝ) • ((A + B) - (A + B)ᵀ) =
          (1 / 2 : ℝ) • (A - Aᵀ) + (1 / 2 : ℝ) • (B - Bᵀ)
        rw [Matrix.transpose_add, ← smul_add]
        congr 1
        abel
      map_smul' := fun c A ↦ by
        ext1
        change (1 / 2 : ℝ) • ((c • A) - (c • A)ᵀ) = c • ((1 / 2 : ℝ) • (A - Aᵀ))
        rw [Matrix.transpose_smul, ← smul_sub, smul_comm] }

private lemma skewPartCLM_val_of_skew {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : Mᵀ = -M) :
    (skewPartCLM n M).1 = M := by
  change (1 / 2 : ℝ) • (M - Mᵀ) = M
  rw [hM, sub_neg_eq_add, ← two_smul ℝ M, smul_smul]
  norm_num

private noncomputable def cayInvRaw {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (2 : ℝ) • ((X + 1)⁻¹ * (X - 1))

private lemma cayInvRaw_one {n : ℕ} : cayInvRaw (1 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  simp [cayInvRaw]

private lemma cayInvRaw_skew_of_orth {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX_orth : X * Xᵀ = 1) (hX_unit : IsUnit (X + 1)) :
    (cayInvRaw X)ᵀ = -cayInvRaw X := by
  have hXd : IsUnit (X + 1).det := (Matrix.isUnit_iff_isUnit_det _).mp hX_unit
  have hXtd : IsUnit (X + 1)ᵀ.det := by rw [Matrix.det_transpose]; exact hXd
  set M : Matrix (Fin n) (Fin n) ℝ := (X + 1)⁻¹ * (X - 1)
  have hXM : (X + 1) * M = X - 1 := by
    dsimp [M]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv (X + 1) hXd, one_mul]
  have hprod_eq : (X + 1) * (Mᵀ + M) * (X + 1)ᵀ = 0 := by
    have h1 : (X + 1) * Mᵀ * (X + 1)ᵀ = Xᵀ - X := by
      have hMt : Mᵀ = (Xᵀ - 1) * ((X + 1)ᵀ)⁻¹ := by
        simp [M, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_add,
          Matrix.transpose_nonsing_inv]
      calc (X + 1) * Mᵀ * (X + 1)ᵀ
        _ = (X + 1) * (Xᵀ - 1) * (((X + 1)ᵀ)⁻¹ * (X + 1)ᵀ) := by
            rw [hMt]; simp only [Matrix.mul_assoc]
        _ = (X + 1) * (Xᵀ - 1) := by rw [Matrix.nonsing_inv_mul _ hXtd, mul_one]
        _ = Xᵀ - X := by
            rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hX_orth]
            abel
    have h2 : (X + 1) * M * (X + 1)ᵀ = X - Xᵀ := by
      rw [hXM, Matrix.transpose_add, Matrix.transpose_one, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_add, Matrix.mul_one, hX_orth]
      abel
    rw [Matrix.mul_add, Matrix.add_mul, h1, h2]
    abel
  have hM_sum : Mᵀ + M = 0 := by
    calc Mᵀ + M
      _ = (X + 1)⁻¹ * ((X + 1) * (Mᵀ + M) * (X + 1)ᵀ) * ((X + 1)ᵀ)⁻¹ := by
          simp only [Matrix.mul_assoc]
          rw [Matrix.mul_nonsing_inv _ hXtd, mul_one,
            ← Matrix.mul_assoc (X + 1)⁻¹ (X + 1), Matrix.nonsing_inv_mul _ hXd, one_mul]
      _ = 0 := by rw [hprod_eq, Matrix.mul_zero, Matrix.zero_mul]
  have hM_skew : Mᵀ = -M := eq_neg_of_add_eq_zero_left hM_sum
  change ((2 : ℝ) • M)ᵀ = -((2 : ℝ) • M)
  rw [Matrix.transpose_smul, hM_skew, smul_neg]

private lemma isOpen_glSet_local (n : ℕ) : IsOpen (glSet n) := by
  have heq : glSet n = Matrix.det ⁻¹' {(0 : ℝ)}ᶜ := by
    ext A
    rw [mem_preimage, mem_compl_iff, mem_singleton_iff, mem_glSet_iff_det_ne_zero]
  rw [heq]
  exact isOpen_compl_singleton.preimage continuous_id.matrix_det

private lemma hasStrictFDerivAt_cayInvRaw_one (n : ℕ) :
    HasStrictFDerivAt (cayInvRaw (n := n))
      (ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℝ)) 1 := by
  set H₀ : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • 1
  have h11_mul : ((1 : Matrix (Fin n) (Fin n) ℝ) + 1) * H₀ = 1 := by
    ext i j; simp [H₀, Matrix.add_apply, Matrix.smul_apply]; ring
  have h11_unit : IsUnit ((1 : Matrix (Fin n) (Fin n) ℝ) + 1) :=
    isUnit_iff_exists_inv.mpr ⟨H₀, h11_mul⟩
  have h11_inv : ((1 : Matrix (Fin n) (Fin n) ℝ) + 1)⁻¹ = H₀ :=
    Matrix.inv_eq_right_inv h11_mul
  have hcont_add : Continuous (fun Z : Matrix (Fin n) (Fin n) ℝ ↦ Z + 1) :=
    continuous_id.add continuous_const
  have hcont_add_at : ContinuousAt (fun Z : Matrix (Fin n) (Fin n) ℝ ↦ Z + 1) 1 :=
    hcont_add.continuousAt
  have hcont_inv : ContinuousAt (fun Z : Matrix (Fin n) (Fin n) ℝ ↦ (Z + 1)⁻¹) 1 :=
    ContinuousAt.comp (g := fun A : Matrix (Fin n) (Fin n) ℝ ↦ A⁻¹)
      (f := fun Z : Matrix (Fin n) (Fin n) ℝ ↦ Z + 1)
      (continuousAt_matrix_inv h11_unit) hcont_add_at
  have hunit_ev : ∀ᶠ Z : Matrix (Fin n) (Fin n) ℝ in 𝓝 1, IsUnit (Z + 1) :=
    ((isOpen_glSet_local n).preimage hcont_add).mem_nhds h11_unit
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  set K_den : ℝ := 4 * (2 * ‖H₀‖ + 2)
  have hK_den_pos : 0 < K_den := by positivity
  set δ : ℝ := c / K_den
  have hδ_pos : 0 < δ := div_pos hc hK_den_pos
  have hclose_ev : ∀ᶠ Z : Matrix (Fin n) (Fin n) ℝ in 𝓝 1, ‖(Z + 1)⁻¹ - H₀‖ < min δ 1 := by
    have htend := tendsto_iff_norm_sub_tendsto_zero.mp hcont_inv.tendsto
    rw [h11_inv] at htend
    exact htend.eventually (gt_mem_nhds (lt_min hδ_pos zero_lt_one))
  filter_upwards [(hunit_ev.and hclose_ev).prod_nhds (hunit_ev.and hclose_ev)] with XY hXY
  rcases XY with ⟨X, Y⟩
  rcases hXY with ⟨⟨hXu, hXc⟩, ⟨hYu, hYc⟩⟩
  have hXd : IsUnit (X + 1).det := (Matrix.isUnit_iff_isUnit_det _).mp hXu
  have hYd : IsUnit (Y + 1).det := (Matrix.isUnit_iff_isUnit_det _).mp hYu
  have hform : ∀ Z : Matrix (Fin n) (Fin n) ℝ, IsUnit (Z + 1).det →
      cayInvRaw Z = (2 : ℝ) • 1 - (4 : ℝ) • (Z + 1)⁻¹ := by
    intro Z hZd
    have hsub : Z - 1 = (Z + 1) - (2 : ℝ) • 1 := by
      ext i j; simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]; ring
    have h1 : (Z + 1)⁻¹ * (Z - 1) = 1 - (2 : ℝ) • (Z + 1)⁻¹ := by
      rw [hsub, Matrix.mul_sub, Matrix.nonsing_inv_mul _ hZd, Matrix.mul_smul, mul_one]
    dsimp [cayInvRaw]
    rw [h1, smul_sub, smul_smul]
    norm_num
  have hdiff_inv : (Y + 1)⁻¹ - (X + 1)⁻¹ = (X + 1)⁻¹ * (X - Y) * (Y + 1)⁻¹ := by
    calc (Y + 1)⁻¹ - (X + 1)⁻¹
      _ = (X + 1)⁻¹ * ((X + 1) - (Y + 1)) * (Y + 1)⁻¹ := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul _ hXd, one_mul,
            Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hYd, mul_one]
      _ = (X + 1)⁻¹ * (X - Y) * (Y + 1)⁻¹ := by rw [add_sub_add_right_eq_sub]
  have hH₀_id : (4 : ℝ) • (H₀ * (X - Y) * H₀) = X - Y := by
    dsimp [H₀]
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, smul_smul]
    norm_num
  have hrem : cayInvRaw X - cayInvRaw Y - (X - Y) =
      (4 : ℝ) • (((X + 1)⁻¹ - H₀) * (X - Y) * (Y + 1)⁻¹ +
        H₀ * (X - Y) * ((Y + 1)⁻¹ - H₀)) := by
    have hcay_diff : cayInvRaw X - cayInvRaw Y = (4 : ℝ) • ((X + 1)⁻¹ * (X - Y) * (Y + 1)⁻¹) := by
      rw [hform X hXd, hform Y hYd, sub_sub_sub_cancel_left, ← smul_sub, hdiff_inv]
    calc cayInvRaw X - cayInvRaw Y - (X - Y)
      _ = (4 : ℝ) • ((X + 1)⁻¹ * (X - Y) * (Y + 1)⁻¹) - (4 : ℝ) • (H₀ * (X - Y) * H₀) := by
          rw [hcay_diff]; congr 1; exact hH₀_id.symm
      _ = (4 : ℝ) • (((X + 1)⁻¹ - H₀) * (X - Y) * (Y + 1)⁻¹ +
            H₀ * (X - Y) * ((Y + 1)⁻¹ - H₀)) := by
          rw [← smul_sub]
          congr 1
          simp only [Matrix.sub_mul, Matrix.mul_sub]
          abel
  have hY_norm : ‖(Y + 1)⁻¹‖ ≤ ‖H₀‖ + 1 := by
    have h1 : ‖(Y + 1)⁻¹ - H₀‖ ≤ 1 := hYc.le.trans (min_le_right _ _)
    calc ‖(Y + 1)⁻¹‖
      _ = ‖((Y + 1)⁻¹ - H₀) + H₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖(Y + 1)⁻¹ - H₀‖ + ‖H₀‖ := norm_add_le _ _
      _ ≤ ‖H₀‖ + 1 := by linarith
  have hX_δ : ‖(X + 1)⁻¹ - H₀‖ ≤ δ := hXc.le.trans (min_le_left _ _)
  have hY_δ : ‖(Y + 1)⁻¹ - H₀‖ ≤ δ := hYc.le.trans (min_le_left _ _)
  have hb1 : ‖((X + 1)⁻¹ - H₀) * (X - Y) * (Y + 1)⁻¹‖ ≤ δ * (‖H₀‖ + 1) * ‖X - Y‖ := by
    refine (frobenius_norm_mul₃ _ _ _).trans ?_
    calc ‖(X + 1)⁻¹ - H₀‖ * ‖X - Y‖ * ‖(Y + 1)⁻¹‖
      _ ≤ (δ * ‖X - Y‖) * (‖H₀‖ + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hX_δ (norm_nonneg _)) hY_norm
            (norm_nonneg _) (by positivity)
      _ = δ * (‖H₀‖ + 1) * ‖X - Y‖ := by ring
  have hb2 : ‖H₀ * (X - Y) * ((Y + 1)⁻¹ - H₀)‖ ≤ ‖H₀‖ * δ * ‖X - Y‖ := by
    refine (frobenius_norm_mul₃ _ _ _).trans ?_
    calc ‖H₀‖ * ‖X - Y‖ * ‖(Y + 1)⁻¹ - H₀‖
      _ ≤ (‖H₀‖ * ‖X - Y‖) * δ :=
          mul_le_mul_of_nonneg_left hY_δ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = ‖H₀‖ * δ * ‖X - Y‖ := by ring
  have hpref : 4 * (δ * (‖H₀‖ + 1) + ‖H₀‖ * δ) ≤ c := by
    have hle : 4 * (δ * (‖H₀‖ + 1) + ‖H₀‖ * δ) ≤ K_den * δ := by
      dsimp [K_den]
      nlinarith [norm_nonneg H₀]
    have heq : K_den * δ = c := by
      dsimp [δ]
      field_simp [hK_den_pos.ne']
    exact hle.trans_eq heq
  change ‖cayInvRaw X - cayInvRaw Y - (X - Y)‖ ≤ c * ‖X - Y‖
  rw [hrem, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc 4 * ‖((X + 1)⁻¹ - H₀) * (X - Y) * (Y + 1)⁻¹ + H₀ * (X - Y) * ((Y + 1)⁻¹ - H₀)‖
    _ ≤ 4 * (δ * (‖H₀‖ + 1) * ‖X - Y‖ + ‖H₀‖ * δ * ‖X - Y‖) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hb1 hb2)) (by positivity)
    _ = 4 * (δ * (‖H₀‖ + 1) + ‖H₀‖ * δ) * ‖X - Y‖ := by ring
    _ ≤ c * ‖X - Y‖ := mul_le_mul_of_nonneg_right hpref (norm_nonneg _)

private noncomputable def cayInv (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) : skewSubmodule n :=
  skewPartCLM n (cayInvRaw X)

private lemma hasStrictFDerivAt_cayInv_one (n : ℕ) :
    HasStrictFDerivAt (cayInv n) (skewPartCLM n) 1 :=
  ((skewPartCLM n).hasStrictFDerivAt.comp 1 (hasStrictFDerivAt_cayInvRaw_one n)).congr_fderiv
    (ContinuousLinearMap.comp_id _)

private lemma mul_eq_self_of_cayInv_eq {n m : ℕ} {X A : Matrix (Fin n) (Fin n) ℝ}
    {z₀ : Matrix (Fin n) (Fin m) ℝ} (hX_orth : X * Xᵀ = 1) (hX_unit : IsUnit (X + 1))
    (hcay : (cayInv n X).1 = A) (hAz₀ : A * z₀ = 0) :
    X * z₀ = z₀ := by
  have hraw : cayInvRaw X = A := by
    rw [← hcay]
    exact (skewPartCLM_val_of_skew (cayInvRaw_skew_of_orth hX_orth hX_unit)).symm
  have hXd : IsUnit (X + 1).det := (Matrix.isUnit_iff_isUnit_det _).mp hX_unit
  have hXB : (X + 1) * A = (2 : ℝ) • (X - 1) := by
    rw [← hraw]
    dsimp [cayInvRaw]
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv (X + 1) hXd, one_mul]
  have hzero : (2 : ℝ) • ((X - 1) * z₀) = 0 := by
    calc (2 : ℝ) • ((X - 1) * z₀)
      _ = ((2 : ℝ) • (X - 1)) * z₀ := (Matrix.smul_mul 2 (X - 1) z₀).symm
      _ = (X + 1) * (A * z₀) := by rw [← hXB, Matrix.mul_assoc]
      _ = 0 := by rw [hAz₀, Matrix.mul_zero]
  have hsub : (X - 1) * z₀ = 0 := (smul_eq_zero.mp hzero).resolve_left two_ne_zero
  rw [Matrix.sub_mul, Matrix.one_mul] at hsub
  exact sub_eq_zero.mp hsub

private lemma lyapunov_of_problem1Gain_skew {n : ℕ} {S Ω : ℝ → Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hS_symm : (S t).IsSymm) (hdS_symm : (timeDeriv S t).IsSymm)
    (hU : IsUnit (S t)) (hΩ : (Ω t)ᵀ = -Ω t) :
    timeDeriv S t = problem1Gain S Ω t * S t + S t * (problem1Gain S Ω t)ᵀ := by
  have hdet : IsUnit (S t).det := (Matrix.isUnit_iff_isUnit_det _).mp hU
  have hKS : problem1Gain S Ω t * S t = (1 / 2 : ℝ) • timeDeriv S t + Ω t := by
    rw [problem1Gain_apply, Matrix.add_mul, smul_mul_assoc,
      Matrix.mul_assoc (timeDeriv S t), Matrix.mul_assoc (Ω t),
      Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one, Matrix.mul_one]
  have hSKt : S t * (problem1Gain S Ω t)ᵀ = (1 / 2 : ℝ) • timeDeriv S t - Ω t := by
    calc S t * (problem1Gain S Ω t)ᵀ
      _ = (problem1Gain S Ω t * S t)ᵀ := by rw [Matrix.transpose_mul, hS_symm.eq]
      _ = ((1 / 2 : ℝ) • timeDeriv S t + Ω t)ᵀ := by rw [hKS]
      _ = (1 / 2 : ℝ) • timeDeriv S t - Ω t := by
          rw [Matrix.transpose_add, Matrix.transpose_smul, hdS_symm.eq, hΩ, sub_eq_add_neg]
  rw [hKS, hSKt, add_add_sub_cancel, ← two_smul ℝ, smul_smul]
  norm_num

/-- First-order stationarity of `problem1PrimeCost` along any $L^2([0, 1])$ skew-symmetric
perturbation `W` whose linearized terminal response annihilates `Y₀`. -/
private lemma integral_trace_eq_zero_of_linStateTransition_mul_eq_zero {n m : ℕ}
    {S : ℝ → Matrix (Fin n) (Fin n) ℝ} {Y₀ Y₁ : Matrix (Fin n) (Fin m) ℝ}
    {Kstar Φstar : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hS_c1 : IsC1Curve S) (hS_pd : ∀ t ∈ Icc (0 : ℝ) 1, S t ∈ symPosDefSet n)
    (hOpt : IsOptimalProblem1Prime S Y₀ Y₁ Kstar Φstar)
    {W : ℝ → Matrix (Fin n) (Fin n) ℝ} (hW_sq : IsSquareIntegrableOn W)
    (hW_skew : ∀ t, (W t)ᵀ = -W t)
    (hW_tr : linStateTransition Kstar (fun t ↦ W t * (S t)⁻¹) 1 * Y₀ = 0) :
    ∫ t in (0 : ℝ)..1, ((Kstar t * S t)ᵀ * (W t * (S t)⁻¹)).trace = 0 := by
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hadm1 := (isAdmissibleProblem1_iff_isAdmissibleProblem1Prime hS_c1 hS_pd).mpr hOpt.1
  rcases hadm1 with ⟨hKstar_sq, hPair_star, hS_cov, ⟨_, hY₁⟩, _⟩
  rcases hOpt.1.2.2.1 with ⟨Ω₀, hΩ₀_sq, hΩ₀_ae, _⟩
  have hS_symm : ∀ t ∈ Icc (0 : ℝ) 1, (S t).IsSymm :=
    fun t ht ↦ isSymm_of_mem_symPosDefSet (hS_pd t ht)
  have hdS_symm : ∀ t ∈ Icc (0 : ℝ) 1, (timeDeriv S t).IsSymm :=
    fun t ht ↦ hS_c1.isSymm_timeDeriv hS_symm ht
  have hSinv_cont : ContinuousOn (fun t ↦ (S t)⁻¹) (Icc (0 : ℝ) 1) :=
    continuousOn_matrix_inv hS_c1.continuousOn fun t ht ↦ isUnit_of_mem_symPosDefSet (hS_pd t ht)
  have hΦ₀_eq : ∀ t ∈ Icc (0 : ℝ) 1, Φstar t = stateTransition Kstar t :=
    fun t ht ↦ hPair_star.eqOn_stateTransition ht
  obtain ⟨C_gl, hC_sq⟩ := Matrix.PosDef.exists_generalLinearGroup_mul_transpose_eq (hS_pd 0 h0_mem)
  set C : Matrix (Fin n) (Fin n) ℝ := (C_gl : Matrix (Fin n) (Fin n) ℝ)
  have hC_unit : IsUnit C := C_gl.isUnit
  have hC_det : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC_unit
  have hCt_det : IsUnit Cᵀ.det := by simpa using hC_det
  have hΦ₁_unit : IsUnit (Φstar 1) := hPair_star.isUnit h1_mem
  have hΦ₁_det : IsUnit (Φstar 1).det := (Matrix.isUnit_iff_isUnit_det _).mp hΦ₁_unit
  have hΦ₁t_det : IsUnit (Φstar 1)ᵀ.det := by simpa using hΦ₁_det
  let Φ₀ : ℝ → Matrix (Fin n) (Fin n) ℝ := stateTransition Kstar
  let Q : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ Φ₀ t * C
  have hQ_cont : ContinuousOn Q (Icc (0 : ℝ) 1) :=
    continuousOn_matrix_mul continuousOn_stateTransition continuousOn_const
  have hQt_cont : ContinuousOn (fun t ↦ (Q t)ᵀ) (Icc (0 : ℝ) 1) :=
    (matrixTransposeCLM (p := Fin n) (q := Fin n)).continuous.comp_continuousOn hQ_cont
  have hQ_unit : ∀ t ∈ Icc (0 : ℝ) 1, IsUnit (Q t) :=
    fun t ht ↦ (isUnit_stateTransition Kstar ht).mul hC_unit
  have hQinv_cont : ContinuousOn (fun t ↦ (Q t)⁻¹) (Icc (0 : ℝ) 1) :=
    continuousOn_matrix_inv hQ_cont hQ_unit
  have hQtinv_cont : ContinuousOn (fun t ↦ ((Q t)ᵀ)⁻¹) (Icc (0 : ℝ) 1) :=
    continuousOn_matrix_inv hQt_cont fun t ht ↦ transpose_mem_glSet (hQ_unit t ht)
  have hQ_sq : ∀ t ∈ Icc (0 : ℝ) 1, Q t * (Q t)ᵀ = S t := by
    intro t ht
    dsimp only [Q, Φ₀]
    calc stateTransition Kstar t * C * (stateTransition Kstar t * C)ᵀ
      _ = Φstar t * (C * Cᵀ) * (Φstar t)ᵀ := by
          rw [← hΦ₀_eq t ht, Matrix.transpose_mul, ← Matrix.mul_assoc,
            Matrix.mul_assoc (Φstar t) C Cᵀ]
      _ = S t := by rw [hC_sq, hS_cov t ht]
  have hS_inv_Q : ∀ t ∈ Icc (0 : ℝ) 1, (S t)⁻¹ = ((Q t)ᵀ)⁻¹ * (Q t)⁻¹ := by
    intro t ht
    have hQd : IsUnit (Q t).det := (Matrix.isUnit_iff_isUnit_det _).mp (hQ_unit t ht)
    have hQtd : IsUnit (Q t)ᵀ.det := by simpa using hQd
    refine Matrix.inv_eq_right_inv ?_
    calc S t * (((Q t)ᵀ)⁻¹ * (Q t)⁻¹)
      _ = Q t * ((Q t)ᵀ * ((Q t)ᵀ)⁻¹) * (Q t)⁻¹ := by
          rw [← hQ_sq t ht]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv _ hQtd, mul_one, Matrix.mul_nonsing_inv _ hQd]
  let g_W : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ (Q s)⁻¹ * W s * ((Q s)ᵀ)⁻¹
  have hg_W_sq : IsSquareIntegrableOn g_W :=
    (hW_sq.continuousOn_mul hQinv_cont).mul_continuousOn hQtinv_cont
  have hg_W_ii := intervalIntegrable_sub_Icc hg_W_sq.integrableOn h1_mem
  set A₀ : Matrix (Fin n) (Fin n) ℝ := ∫ s in (0 : ℝ)..1, g_W s
  have hA₀_skew : A₀ᵀ = -A₀ := by
    have htr_comm := (matrixTransposeCLM (p := Fin n) (q := Fin n)).intervalIntegral_comp_comm
      hg_W_ii
    change matrixTransposeCLM A₀ = -A₀
    rw [← htr_comm]
    have hpt : ∀ s, matrixTransposeCLM (g_W s) = -g_W s := fun s ↦ by
      change (g_W s)ᵀ = -g_W s
      simp only [g_W, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
        Matrix.transpose_transpose, hW_skew s, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    simp_rw [hpt, intervalIntegral.integral_neg]
    rfl
  have hV₁_eq : linStateTransition Kstar (fun t ↦ W t * (S t)⁻¹) 1 = Φstar 1 * C * A₀ * C⁻¹ := by
    let hmul_C : (Matrix (Fin n) (Fin n) ℝ) →L[ℝ] (Matrix (Fin n) (Fin n) ℝ) :=
      ((matrixMulCLM (p := Fin n) (q := Fin n) (r := Fin n)).flip C⁻¹).comp
        (matrixMulCLM (p := Fin n) (q := Fin n) (r := Fin n) C)
    have hcomm := hmul_C.intervalIntegral_comp_comm hg_W_ii
    have hpt : ∀ s ∈ uIcc (0 : ℝ) 1,
        (Φ₀ s)⁻¹ * (W s * (S s)⁻¹) * Φ₀ s = hmul_C (g_W s) := by
      intro s hs
      rw [uIcc_of_le zero_le_one] at hs
      have hΦd : IsUnit (Φ₀ s).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_stateTransition Kstar hs)
      have hQinv : (Q s)⁻¹ = C⁻¹ * (Φ₀ s)⁻¹ := by
        refine Matrix.inv_eq_left_inv ?_
        dsimp [Q]
        calc (C⁻¹ * (Φ₀ s)⁻¹) * (Φ₀ s * C)
          _ = C⁻¹ * ((Φ₀ s)⁻¹ * Φ₀ s) * C := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [Matrix.nonsing_inv_mul _ hΦd, mul_one, Matrix.nonsing_inv_mul C hC_det]
      have hQd : IsUnit (Q s).det := (Matrix.isUnit_iff_isUnit_det _).mp (hQ_unit s hs)
      dsimp only [hmul_C]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, matrixMulCLM_apply]
      rw [hS_inv_Q s hs]
      dsimp only [g_W]
      calc (Φ₀ s)⁻¹ * (W s * (((Q s)ᵀ)⁻¹ * (Q s)⁻¹)) * Φ₀ s
        _ = (C * C⁻¹) * (Φ₀ s)⁻¹ * W s * ((Q s)ᵀ)⁻¹ * ((Q s)⁻¹ * (Φ₀ s * C) * C⁻¹) := by
            rw [Matrix.mul_nonsing_inv C hC_det, one_mul]
            simp only [Matrix.mul_assoc]
            rw [Matrix.mul_nonsing_inv C hC_det, mul_one]
        _ = C * ((C⁻¹ * (Φ₀ s)⁻¹) * W s * ((Q s)ᵀ)⁻¹) * ((Q s)⁻¹ * Q s) * C⁻¹ := by
            dsimp only [Q]; simp only [Matrix.mul_assoc]
        _ = C * ((Q s)⁻¹ * W s * ((Q s)ᵀ)⁻¹) * C⁻¹ := by
            rw [← hQinv, Matrix.nonsing_inv_mul _ hQd, mul_one]
    rw [linStateTransition_def, ← hΦ₀_eq 1 h1_mem, intervalIntegral.integral_congr hpt, hcomm]
    dsimp only [hmul_C]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, matrixMulCLM_apply,
      Matrix.mul_assoc]
    rfl
  set z₀ : Matrix (Fin n) (Fin m) ℝ := C⁻¹ * Y₀
  have hA₀_z₀ : A₀ * z₀ = 0 := by
    have h1 : (Φstar 1 * C) * (A₀ * z₀) = 0 := by
      calc (Φstar 1 * C) * (A₀ * (C⁻¹ * Y₀))
        _ = (Φstar 1 * C * A₀ * C⁻¹) * Y₀ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [← hV₁_eq, hW_tr]
    calc A₀ * z₀
      _ = (C⁻¹ * C) * (A₀ * z₀) := by rw [Matrix.nonsing_inv_mul C hC_det, Matrix.one_mul]
      _ = C⁻¹ * (C * (A₀ * z₀)) := Matrix.mul_assoc _ _ _
      _ = C⁻¹ * (((Φstar 1)⁻¹ * Φstar 1) * (C * (A₀ * z₀))) := by
          rw [Matrix.nonsing_inv_mul _ hΦ₁_det, Matrix.one_mul]
      _ = C⁻¹ * ((Φstar 1)⁻¹ * ((Φstar 1 * C) * (A₀ * z₀))) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h1, Matrix.mul_zero, Matrix.mul_zero]
  have : FiniteDimensional ℝ (Matrix (Fin n) (Fin n) ℝ) := finiteDimensional_matrix n n
  have : FiniteDimensional ℝ (skewSubmodule n) := inferInstance
  have : FiniteDimensional ℝ (ℝ × skewSubmodule n) := inferInstance
  have : CompleteSpace (ℝ × skewSubmodule n) := FiniteDimensional.completeSpace ℝ _
  let δΩ : (ℝ × skewSubmodule n) →ₗ[ℝ] (ℝ → Matrix (Fin n) (Fin n) ℝ) :=
    { toFun := fun p t ↦ p.1 • W t + Q t * p.2.1 * (Q t)ᵀ
      map_add' := fun p q ↦ by
        ext t i j; simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul,
          Matrix.mul_add, Matrix.add_mul, Pi.add_apply, Matrix.add_apply]; ring
      map_smul' := fun c p ↦ by
        ext t i j; simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, smul_eq_mul,
          mul_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, Pi.smul_apply,
          Matrix.smul_apply, Matrix.add_apply]; ring }
  let δK : (ℝ × skewSubmodule n) →ₗ[ℝ] (ℝ → Matrix (Fin n) (Fin n) ℝ) :=
    { toFun := fun p t ↦ δΩ p t * (S t)⁻¹
      map_add' := fun p q ↦ by ext t; simp [Matrix.add_mul, map_add]
      map_smul' := fun c p ↦ by ext t; simp [map_smul] }
  have hδΩ_sq : ∀ p, IsSquareIntegrableOn (δΩ p) := fun p ↦ (hW_sq.const_smul p.1).add
    (isSquareIntegrableOn_of_continuousOn
      (continuousOn_matrix_mul (continuousOn_matrix_mul hQ_cont continuousOn_const) hQt_cont))
  have hδK_sq : ∀ p, IsSquareIntegrableOn (δK p) := fun p ↦ (hδΩ_sq p).mul_continuousOn hSinv_cont
  have hδΩ_skew : ∀ p t, (δΩ p t)ᵀ = -δΩ p t := fun p t ↦ by
    change (p.1 • W t + Q t * p.2.1 * (Q t)ᵀ)ᵀ = -(p.1 • W t + Q t * p.2.1 * (Q t)ᵀ)
    rw [Matrix.transpose_add, Matrix.transpose_smul, hW_skew t,
      Matrix.transpose_mul (Q t * p.2.1) (Q t)ᵀ, Matrix.transpose_mul (Q t) p.2.1,
      p.2.2, Matrix.transpose_transpose]
    simp only [smul_neg, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    abel
  let K_p (p : ℝ × skewSubmodule n) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ := Kstar t + δK p t
  let Φ_p (p : ℝ × skewSubmodule n) : ℝ → Matrix (Fin n) (Fin n) ℝ := stateTransition (K_p p)
  have hK_p_gain : ∀ p, ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      K_p p t = problem1Gain S (fun s ↦ Ω₀ s + δΩ p s) t ∧
        (Ω₀ t + δΩ p t)ᵀ = -(Ω₀ t + δΩ p t) := fun p ↦ by
    filter_upwards [hΩ₀_ae] with t ht
    refine ⟨?_, by rw [Matrix.transpose_add, ht.2, hδΩ_skew p t, neg_add]⟩
    dsimp only [K_p, δK, LinearMap.coe_mk, AddHom.coe_mk]
    rw [ht.1, problem1Gain_apply, problem1Gain_apply, Matrix.add_mul, add_assoc]
  have hΦ_p_cov : ∀ p, ∀ t ∈ Icc (0 : ℝ) 1, S t = Φ_p p t * S 0 * (Φ_p p t)ᵀ := fun p ↦ by
    have hKp_sq : IsSquareIntegrableOn (K_p p) := hKstar_sq.add (hδK_sq p)
    have hPair_p := isStateTransitionPair_alignedGain hKp_sq.integrableOn
    have hlyap_p : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
        timeDeriv S t = alignedGain (K_p p) t * S t + S t * (alignedGain (K_p p) t)ᵀ := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, alignedGain_ae_eq hKp_sq.integrableOn,
        hK_p_gain p] with t ht hal hkg
      rw [hal, hkg.1]; exact lyapunov_of_problem1Gain_skew (hS_symm t ht) (hdS_symm t ht)
        (isUnit_of_mem_symPosDefSet (hS_pd t ht)) hkg.2
    exact covariance_eq_of_isStateTransitionPair hS_c1 hPair_p hlyap_p
  let conjCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ C⁻¹ * (Φstar 1)⁻¹ * X * C
        map_add' := fun X Y ↦ by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c X ↦ by simp }
  let U_orth (p : ℝ × skewSubmodule n) : Matrix (Fin n) (Fin n) ℝ := conjCLM (Φ_p p 1)
  have hU_orth_zero : U_orth 0 = 1 := by
    have hK0 : K_p 0 = Kstar := by ext t; simp [K_p, map_zero]
    change C⁻¹ * (Φstar 1)⁻¹ * stateTransition (K_p 0) 1 * C = 1
    rw [hK0, ← hΦ₀_eq 1 h1_mem, show C⁻¹ * (Φstar 1)⁻¹ * Φstar 1 * C =
      C⁻¹ * ((Φstar 1)⁻¹ * Φstar 1) * C by simp [Matrix.mul_assoc],
      Matrix.nonsing_inv_mul _ hΦ₁_det, mul_one, Matrix.nonsing_inv_mul C hC_det]
  have hU_orth_prop : ∀ p, U_orth p * (U_orth p)ᵀ = 1 := fun p ↦ by
    change (C⁻¹ * (Φstar 1)⁻¹ * Φ_p p 1 * C) * (C⁻¹ * (Φstar 1)⁻¹ * Φ_p p 1 * C)ᵀ = 1
    calc (C⁻¹ * (Φstar 1)⁻¹ * Φ_p p 1 * C) * (C⁻¹ * (Φstar 1)⁻¹ * Φ_p p 1 * C)ᵀ
      _ = C⁻¹ * (Φstar 1)⁻¹ * (Φ_p p 1 * (C * Cᵀ) * (Φ_p p 1)ᵀ) *
            ((Φstar 1)ᵀ)⁻¹ * (Cᵀ)⁻¹ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.mul_assoc]
      _ = C⁻¹ * (Φstar 1)⁻¹ * (Φstar 1 * (C * Cᵀ) * (Φstar 1)ᵀ) *
            ((Φstar 1)ᵀ)⁻¹ * (Cᵀ)⁻¹ := by rw [hC_sq, ← hΦ_p_cov p 1 h1_mem, hS_cov 1 h1_mem]
      _ = 1 := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (Φstar 1)ᵀ _ Cᵀ⁻¹, Matrix.mul_nonsing_inv _ hΦ₁t_det,
            one_mul, Matrix.mul_nonsing_inv _ hCt_det, mul_one,
            ← Matrix.mul_assoc (Φstar 1)⁻¹ (Φstar 1) C, Matrix.nonsing_inv_mul _ hΦ₁_det,
            one_mul, Matrix.nonsing_inv_mul C hC_det]
  let L_end : (ℝ × skewSubmodule n) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun p ↦ Φstar 1 * C * (p.1 • A₀ + p.2.1) * C⁻¹
        map_add' := fun p q ↦ by
          simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul, Matrix.mul_add,
            Matrix.add_mul]; abel
        map_smul' := fun c p ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, smul_eq_mul, mul_smul,
            RingHom.id_apply, ← smul_add, Matrix.mul_smul, Matrix.smul_mul] }
  have hL_end_eq : ∀ p : ℝ × skewSubmodule n, L_end p = linStateTransition Kstar (δK p) 1 := by
    rintro ⟨τ, U⟩
    have hsplit : δK (τ, U) = fun s ↦ τ • (W s * (S s)⁻¹) + (Q s * U.1 * (Q s)ᵀ) * (S s)⁻¹ := by
      funext s; dsimp [δK, δΩ]; rw [Matrix.add_mul, Matrix.smul_mul]
    have hi1 := ((hW_sq.mul_continuousOn hSinv_cont).const_smul τ).integrableOn
    have hi2 := ((isSquareIntegrableOn_of_continuousOn
      (continuousOn_matrix_mul (continuousOn_matrix_mul hQ_cont (continuousOn_const (c := U.1)))
        hQt_cont)).mul_continuousOn hSinv_cont).integrableOn
    have hterm2 : linStateTransition Kstar (fun s ↦ (Q s * U.1 * (Q s)ᵀ) * (S s)⁻¹) 1 =
        Φstar 1 * C * U.1 * C⁻¹ := by
      rw [linStateTransition_def, ← hΦ₀_eq 1 h1_mem]
      have hconst_int : ∀ s ∈ uIcc (0 : ℝ) 1,
          (Φ₀ s)⁻¹ * ((Q s * U.1 * (Q s)ᵀ) * (S s)⁻¹) * Φ₀ s = C * U.1 * C⁻¹ := fun s hs ↦ by
        rw [uIcc_of_le zero_le_one] at hs
        have hΦd := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_stateTransition Kstar hs)
        have hQd := (Matrix.isUnit_iff_isUnit_det _).mp (hQ_unit s hs)
        have hQtd : IsUnit (Q s)ᵀ.det := by simpa using hQd
        rw [hS_inv_Q s hs]
        calc (Φ₀ s)⁻¹ * ((Q s * U.1 * (Q s)ᵀ) * (((Q s)ᵀ)⁻¹ * (Q s)⁻¹)) * Φ₀ s
          _ = (Φ₀ s)⁻¹ * (Φ₀ s * C) * U.1 * ((Q s)ᵀ * ((Q s)ᵀ)⁻¹) *
                ((Q s)⁻¹ * (Q s * C⁻¹)) := by
              dsimp only [Q]; simp only [Matrix.mul_assoc]; rw [Matrix.mul_nonsing_inv C hC_det,
                mul_one]
          _ = C * U.1 * C⁻¹ := by
              rw [Matrix.mul_nonsing_inv _ hQtd, mul_one,
                ← Matrix.mul_assoc (Q s)⁻¹ (Q s), Matrix.nonsing_inv_mul _ hQd, one_mul,
                ← Matrix.mul_assoc (Φ₀ s)⁻¹ (Φ₀ s), Matrix.nonsing_inv_mul _ hΦd, one_mul]
      rw [intervalIntegral.integral_congr hconst_int, intervalIntegral.integral_const, sub_zero,
        one_smul]; simp only [Matrix.mul_assoc]
    rw [hsplit, linStateTransition_add Kstar hi1 hi2 h1_mem, linStateTransition_smul, hV₁_eq,
      hterm2]
    change Φstar 1 * C * (τ • A₀ + U.1) * C⁻¹ =
      τ • (Φstar 1 * C * A₀ * C⁻¹) + Φstar 1 * C * U.1 * C⁻¹
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hΦ_fderiv : HasStrictFDerivAt (fun p ↦ Φ_p p 1) L_end 0 :=
    hasStrictFDerivAt_stateTransition_one_of_affine_of_eq hKstar_sq hδK_sq hL_end_eq
  let L_orth : (ℝ × skewSubmodule n) →L[ℝ] Matrix (Fin n) (Fin n) ℝ := conjCLM.comp L_end
  have hU_fderiv : HasStrictFDerivAt U_orth L_orth 0 :=
    conjCLM.hasStrictFDerivAt.comp 0 hΦ_fderiv
  let A₀_sub : skewSubmodule n := ⟨A₀, hA₀_skew⟩
  let Θ : ℝ × skewSubmodule n → ℝ × skewSubmodule n :=
    fun p ↦ (p.1, cayInv n (U_orth p) - p.1 • A₀_sub)
  have hΘ_zero : Θ 0 = 0 := by
    ext1; · rfl
    · change cayInv n (U_orth 0) - (0 : ℝ) • A₀_sub = 0
      rw [hU_orth_zero, zero_smul, sub_zero]; ext1
      change (skewPartCLM n (cayInvRaw 1)).1 = 0; rw [cayInvRaw_one, map_zero, Submodule.coe_zero]
  have hΘ_fderiv : HasStrictFDerivAt Θ
      (ContinuousLinearEquiv.refl ℝ (ℝ × skewSubmodule n) :
        (ℝ × skewSubmodule n) →L[ℝ] (ℝ × skewSubmodule n)) 0 := by
    have hcay_comp : HasStrictFDerivAt (fun p ↦ cayInv n (U_orth p))
        ((skewPartCLM n).comp L_orth) 0 := by
      have h1 := hasStrictFDerivAt_cayInv_one n; rw [← hU_orth_zero] at h1
      exact h1.comp 0 hU_fderiv
    have h2 := hcay_comp.sub
      (((ContinuousLinearMap.fst ℝ ℝ (skewSubmodule n)).smulRight A₀_sub).hasStrictFDerivAt
        (x := 0))
    have h1 := (ContinuousLinearMap.fst ℝ ℝ (skewSubmodule n)).hasStrictFDerivAt (x := 0)
    refine (h1.prodMk h2).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun p ↦ ?_
    rcases p with ⟨τ, U⟩
    ext1; · rfl
    · ext1
      change (skewPartCLM n (C⁻¹ * (Φstar 1)⁻¹ * (Φstar 1 * C * (τ • A₀ + U.1) * C⁻¹) * C)).1 -
        τ • A₀ = U.1
      have hcancel : C⁻¹ * (Φstar 1)⁻¹ * (Φstar 1 * C * (τ • A₀ + U.1) * C⁻¹) * C =
          τ • A₀ + U.1 := by
        simp only [Matrix.mul_assoc]
        rw [Matrix.nonsing_inv_mul C hC_det, mul_one,
          ← Matrix.mul_assoc (Φstar 1)⁻¹ (Φstar 1), Matrix.nonsing_inv_mul _ hΦ₁_det, one_mul,
          ← Matrix.mul_assoc C⁻¹ C, Matrix.nonsing_inv_mul C hC_det, one_mul]
      have hsk : (τ • A₀ + U.1)ᵀ = -(τ • A₀ + U.1) := by
        rw [Matrix.transpose_add, Matrix.transpose_smul, hA₀_skew, U.2, smul_neg, neg_add]
      rw [hcancel, skewPartCLM_val_of_skew hsk, add_sub_cancel_left]
  let Ψ_inv := hΘ_fderiv.localInverse Θ (ContinuousLinearEquiv.refl ℝ (ℝ × skewSubmodule n)) 0
  have hΨ_zero : Ψ_inv 0 = 0 := by simpa only [hΘ_zero] using hΘ_fderiv.localInverse_apply_image
  have hΨ_fderiv : HasFDerivAt Ψ_inv
      ((ContinuousLinearEquiv.refl ℝ (ℝ × skewSubmodule n)).symm :
        (ℝ × skewSubmodule n) →L[ℝ] (ℝ × skewSubmodule n)) 0 := by
    simpa only [hΘ_zero] using hΘ_fderiv.to_localInverse.hasFDerivAt
  let ι_line : ℝ → ℝ × skewSubmodule n := fun τ ↦ (τ, 0)
  have hι_deriv : HasDerivAt ι_line (1, 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : skewSubmodule n))
  let γ : ℝ → ℝ × skewSubmodule n := fun τ ↦ Ψ_inv (ι_line τ)
  have hγ0 : γ 0 = 0 := hΨ_zero
  have hγ_deriv : HasDerivAt γ (1, 0) 0 := by
    have hcomp : HasDerivAt (Ψ_inv ∘ ι_line) (1, 0) 0 := by
      simpa using hΨ_fderiv.comp_hasDerivAt 0 hι_deriv
    exact hcomp
  have hright_ev : ∀ᶠ τ : ℝ in 𝓝 0, Θ (γ τ) = (τ, 0) := by
    have h1 := hΘ_fderiv.eventually_right_inverse; rw [hΘ_zero] at h1
    exact hι_deriv.continuousAt.tendsto.eventually h1
  have hunit_U_ev : ∀ᶠ τ : ℝ in 𝓝 0, IsUnit (U_orth (γ τ) + 1) := by
    have h11_unit : IsUnit ((1 : Matrix (Fin n) (Fin n) ℝ) + 1) :=
      isUnit_iff_exists_inv.mpr ⟨(1 / 2 : ℝ) • 1, by
        ext i j; simp [Matrix.add_apply, Matrix.smul_apply]; ring⟩
    have hopen : {Z : Matrix (Fin n) (Fin n) ℝ | IsUnit (Z + 1)} ∈ 𝓝 1 :=
      ((isOpen_glSet_local n).preimage (continuous_id.add continuous_const)).mem_nhds h11_unit
    have hcont_Uγ : ContinuousAt (fun τ ↦ U_orth (γ τ)) 0 := by
      have hU0 : ContinuousAt U_orth (γ 0) := by rw [hγ0]; exact hU_fderiv.hasFDerivAt.continuousAt
      exact hU0.comp hγ_deriv.continuousAt
    have hnhds : {Z : Matrix (Fin n) (Fin n) ℝ | IsUnit (Z + 1)} ∈ 𝓝 (U_orth (γ 0)) := by
      rwa [hγ0, hU_orth_zero]
    exact hcont_Uγ.tendsto.eventually hnhds
  have hmin_ev : ∀ᶠ τ : ℝ in 𝓝 0,
      problem1PrimeCost S Kstar ≤ problem1PrimeCost S (K_p (γ τ)) := by
    filter_upwards [hright_ev, hunit_U_ev] with τ hΘτ hUτ
    have hfst : (γ τ).1 = τ := congrArg Prod.fst hΘτ
    have hsnd : cayInv n (U_orth (γ τ)) = τ • A₀_sub := by
      have hsub := congrArg Prod.snd hΘτ; dsimp [Θ] at hsub; rw [hfst] at hsub
      exact sub_eq_zero.mp hsub
    have hAz_zero : (τ • A₀_sub).1 * z₀ = 0 := by
      change (τ • A₀) * z₀ = 0
      rw [Matrix.smul_mul, hA₀_z₀, smul_zero]
    have hUz₀ : U_orth (γ τ) * z₀ = z₀ := mul_eq_self_of_cayInv_eq (hU_orth_prop (γ τ)) hUτ
      (congrArg Subtype.val hsnd) hAz_zero
    have hΦ_tr : Y₁ = Φ_p (γ τ) 1 * Y₀ := by
      have hΦ_rec : Φ_p (γ τ) 1 = Φstar 1 * C * U_orth (γ τ) * C⁻¹ := by
        change Φ_p (γ τ) 1 = Φstar 1 * C * (C⁻¹ * (Φstar 1)⁻¹ * Φ_p (γ τ) 1 * C) * C⁻¹
        simp only [Matrix.mul_assoc]
        rw [Matrix.mul_nonsing_inv C hC_det, mul_one,
          ← Matrix.mul_assoc C C⁻¹, Matrix.mul_nonsing_inv C hC_det, one_mul,
          ← Matrix.mul_assoc (Φstar 1) (Φstar 1)⁻¹, Matrix.mul_nonsing_inv _ hΦ₁_det, one_mul]
      calc Y₁ = Φstar 1 * (C * C⁻¹) * Y₀ := by rw [hY₁, Matrix.mul_nonsing_inv C hC_det, mul_one]
        _ = Φstar 1 * C * (U_orth (γ τ) * z₀) := by rw [hUz₀]; simp only [z₀, Matrix.mul_assoc]
        _ = Φ_p (γ τ) 1 * Y₀ := by rw [hΦ_rec]; simp only [z₀, Matrix.mul_assoc]
    let K_al := alignedGain (K_p (γ τ))
    have hKp_sq : IsSquareIntegrableOn (K_p (γ τ)) := hKstar_sq.add (hδK_sq (γ τ))
    have hal_ae := alignedGain_ae_eq hKp_sq.integrableOn
    have hKal_Ω : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
        K_al t = problem1Gain S (fun s ↦ Ω₀ s + δΩ (γ τ) s) t ∧
          (Ω₀ t + δΩ (γ τ) t)ᵀ = -(Ω₀ t + δΩ (γ τ) t) := by
      filter_upwards [hal_ae, hK_p_gain (γ τ)] with t h1 h2 using ⟨h1.trans h2.1, h2.2⟩
    have hadm_τ : IsAdmissibleProblem1Prime S Y₀ Y₁ K_al (Φ_p (γ τ)) := by
      refine ⟨(hΦ_p_cov (γ τ) 1 h1_mem).symm, ⟨by simp [Φ_p], hΦ_tr⟩,
        ⟨fun s ↦ Ω₀ s + δΩ (γ τ) s, hΩ₀_sq.add (hδΩ_sq (γ τ)), hKal_Ω, fun Ω' _ hΩ' ↦ ?_⟩,
        isStateTransitionPair_alignedGain hKp_sq.integrableOn⟩
      filter_upwards [ae_restrict_mem measurableSet_Icc, hKal_Ω, hΩ'] with t ht h1 h2
      have hSd : IsUnit (S t).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_of_mem_symPosDefSet (hS_pd t ht))
      have hinv_eq : ∀ Ω : ℝ → Matrix (Fin n) (Fin n) ℝ,
          K_al t = problem1Gain S Ω t →
            Ω t = (K_al t - (1 / 2 : ℝ) • (timeDeriv S t * (S t)⁻¹)) * S t := fun Ω hK ↦ by
        rw [hK, problem1Gain_apply, add_sub_cancel_left, Matrix.mul_assoc,
          Matrix.nonsing_inv_mul _ hSd, Matrix.mul_one]
      rw [hinv_eq Ω' h2.1, hinv_eq _ h1.1]
    have hcost_eq : problem1PrimeCost S K_al = problem1PrimeCost S (K_p (γ τ)) := by
      rw [problem1PrimeCost_def, problem1PrimeCost_def]; congr 1
      rw [← integral_Icc_eq_intervalIntegral_opt zero_le_one,
        ← integral_Icc_eq_intervalIntegral_opt zero_le_one]
      refine integral_congr_ae ?_
      filter_upwards [hal_ae] with t ht
      dsimp only [K_al]
      rw [ht]
    rw [← hcost_eq]; exact hOpt.2 K_al (Φ_p (γ τ)) hadm_τ
  have hloc_min : IsLocalMin (fun τ ↦ problem1PrimeCost S (K_p (γ τ))) 0 := by
    have h0_eq : problem1PrimeCost S (K_p (γ 0)) = problem1PrimeCost S Kstar := by
      have hK0 : K_p (γ 0) = Kstar := by rw [hγ0]; ext t; simp [K_p, map_zero]
      rw [hK0]
    rw [IsLocalMin, IsMinFilter, h0_eq]; exact hmin_ev
  have hcost_deriv : HasDerivAt (fun τ ↦ problem1PrimeCost S (K_p (γ τ)))
      (∫ t in (0 : ℝ)..1, ((Kstar t * S t)ᵀ * δK (1, 0) t).trace) 0 :=
    hasDerivAt_integral_trace_quad_fixed hKstar_sq hδK_sq hγ0 hγ_deriv hS_c1.continuousOn hS_symm
  have hzero : ∫ t in (0 : ℝ)..1, ((Kstar t * S t)ᵀ * δK (1, 0) t).trace = 0 := by
    rw [← hcost_deriv.deriv]; exact hloc_min.deriv_eq_zero
  have hδ10 : δK (1, 0) = fun t ↦ W t * (S t)⁻¹ := by
    ext t; simp [δK, δΩ]
  rwa [hδ10] at hzero

private noncomputable def sylvesterMap {n : ℕ} (S₀ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ := by
  have : FiniteDimensional ℝ (Matrix (Fin n) (Fin n) ℝ) := finiteDimensional_matrix n n
  exact LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ X * S₀ + S₀ * X
      map_add' := fun X Y ↦ by simp only [Matrix.add_mul, Matrix.mul_add]; abel
      map_smul' := fun c X ↦ by simp only [Matrix.smul_mul, Matrix.mul_smul, smul_add,
        RingHom.id_apply] }

private lemma sylvesterMap_injective {n : ℕ} {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosDef) :
    Function.Injective (sylvesterMap S₀) := by
  intro X₁ X₂ hEq
  have hH : S₀.IsHermitian := hS₀.isHermitian
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU_star_mul : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hU_mul_star : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hdiag : star U * S₀ * U = Matrix.diagonal hH.eigenvalues := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hH.conjStarAlgAut_star_eigenvectorUnitary
  set X : Matrix (Fin n) (Fin n) ℝ := X₁ - X₂
  have hX_zero : X * S₀ + S₀ * X = 0 := by
    have hsub := sub_eq_zero.mpr hEq
    change (X₁ * S₀ + S₀ * X₁) - (X₂ * S₀ + S₀ * X₂) = 0 at hsub
    simpa only [X, Matrix.sub_mul, Matrix.mul_sub, add_sub_add_comm] using hsub
  set Y : Matrix (Fin n) (Fin n) ℝ := star U * X * U
  have hY_diag : Y * Matrix.diagonal hH.eigenvalues + Matrix.diagonal hH.eigenvalues * Y = 0 := by
    dsimp only [Y]
    rw [← hdiag]
    calc (star U * X * U) * (star U * S₀ * U) + (star U * S₀ * U) * (star U * X * U)
      _ = star U * X * (U * star U) * S₀ * U + star U * S₀ * (U * star U) * X * U := by
          simp only [Matrix.mul_assoc]
      _ = star U * (X * S₀ + S₀ * X) * U := by
          rw [hU_mul_star, mul_one, mul_one]; simp only [Matrix.mul_add, Matrix.add_mul,
            Matrix.mul_assoc]
      _ = 0 := by rw [hX_zero, Matrix.mul_zero, Matrix.zero_mul]
  have hY_zero : Y = 0 := by
    ext i j
    have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) hY_diag
    simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.zero_apply]
      at hij
    have hpos : hH.eigenvalues i + hH.eigenvalues j ≠ 0 :=
      (add_pos (hS₀.eigenvalues_pos i) (hS₀.eigenvalues_pos j)).ne'
    exact (mul_eq_zero.mp (by linear_combination hij :
      (hH.eigenvalues i + hH.eigenvalues j) * Y i j = 0)).resolve_left hpos
  have hX_eq_zero : X = 0 := by
    calc X = (U * star U) * X * (U * star U) := by rw [hU_mul_star, one_mul, mul_one]
      _ = U * Y * star U := by simp only [Y, Matrix.mul_assoc]
      _ = 0 := by rw [hY_zero, Matrix.mul_zero, Matrix.zero_mul]
  exact sub_eq_zero.mp hX_eq_zero

private noncomputable def sylvesterEquiv {n : ℕ} {S₀ : Matrix (Fin n) (Fin n) ℝ}
    (hS₀ : S₀.PosDef) : Matrix (Fin n) (Fin n) ℝ ≃L[ℝ] Matrix (Fin n) (Fin n) ℝ := by
  have : FiniteDimensional ℝ (Matrix (Fin n) (Fin n) ℝ) := finiteDimensional_matrix n n
  have hinj := sylvesterMap_injective hS₀
  exact (LinearEquiv.ofBijective (sylvesterMap S₀).toLinearMap
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv

private lemma exists_continuousOn_skew_sylvester_solution {n : ℕ}
    {S R : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hS_cont : ContinuousOn S (Icc (0 : ℝ) 1))
    (hS_pd : ∀ t ∈ Icc (0 : ℝ) 1, S t ∈ symPosDefSet n)
    (hR_cont : ContinuousOn R (Icc (0 : ℝ) 1))
    (hR_skew : ∀ t ∈ Icc (0 : ℝ) 1, (R t)ᵀ = -R t) :
    ∃ Ω : ℝ → Matrix (Fin n) (Fin n) ℝ,
      ContinuousOn Ω (Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Ω t * S t + S t * Ω t = R t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (Ω t)ᵀ = -Ω t) := by
  classical
  let Ω : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun t ↦ if ht : t ∈ Icc (0 : ℝ) 1 then (sylvesterEquiv (hS_pd t ht)).symm (R t) else 0
  have hΩ_eq : ∀ t ∈ Icc (0 : ℝ) 1, Ω t * S t + S t * Ω t = R t := fun t ht ↦ by
    have hΩt : Ω t = (sylvesterEquiv (hS_pd t ht)).symm (R t) := by
      dsimp only [Ω]; split_ifs; rfl
    rw [hΩt]
    exact (sylvesterEquiv (hS_pd t ht)).apply_symm_apply (R t)
  have hΩ_skew : ∀ t ∈ Icc (0 : ℝ) 1, (Ω t)ᵀ = -Ω t := fun t ht ↦ by
    have hS_t : (S t)ᵀ = S t := (isSymm_of_mem_symPosDefSet (hS_pd t ht)).eq
    have hsum : sylvesterMap (S t) ((Ω t)ᵀ + Ω t) = 0 := by
      change ((Ω t)ᵀ + Ω t) * S t + S t * ((Ω t)ᵀ + Ω t) = 0
      have htr : (Ω t)ᵀ * S t + S t * (Ω t)ᵀ = (R t)ᵀ := by
        calc (Ω t)ᵀ * S t + S t * (Ω t)ᵀ
          _ = (Ω t * S t + S t * Ω t)ᵀ := by
              rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, hS_t, add_comm]
          _ = (R t)ᵀ := by rw [hΩ_eq t ht]
      calc ((Ω t)ᵀ + Ω t) * S t + S t * ((Ω t)ᵀ + Ω t)
        _ = ((Ω t)ᵀ * S t + S t * (Ω t)ᵀ) + (Ω t * S t + S t * Ω t) := by
            simp only [Matrix.add_mul, Matrix.mul_add]; abel
        _ = (R t)ᵀ + R t := by rw [htr, hΩ_eq t ht]
        _ = 0 := by rw [hR_skew t ht, neg_add_cancel]
    have h0 : (Ω t)ᵀ + Ω t = 0 :=
      sylvesterMap_injective (hS_pd t ht) (by rw [hsum, map_zero])
    exact eq_neg_of_add_eq_zero_left h0
  refine ⟨Ω, fun t₀ ht₀ ↦ ?_, hΩ_eq, hΩ_skew⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let e₀ := sylvesterEquiv (hS_pd t₀ ht₀)
  let L₀ : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ := e₀.symm
  have hinv_le : ∀ Z : Matrix (Fin n) (Fin n) ℝ,
      ‖Z‖ ≤ ‖L₀‖ * ‖Z * S t₀ + S t₀ * Z‖ := fun Z ↦ by
    have hZ : Z = L₀ (e₀ Z) := (e₀.symm_apply_apply Z).symm
    conv_lhs => rw [hZ]
    exact L₀.le_opNorm (e₀ Z)
  obtain ⟨M_R, hM_R_nn, hM_R⟩ := exists_norm_bound_of_continuousOn_unitInterval hR_cont
  set C_L : ℝ := ‖L₀‖ + 1
  have hC_L_pos : 0 < C_L := by positivity
  set η_S : ℝ := min (1 / (4 * C_L)) (ε / (8 * C_L ^ 2 * (M_R + 1)))
  have hη_S_pos : 0 < η_S := lt_min (by positivity) (by positivity)
  set η_R : ℝ := ε / (2 * C_L)
  have hη_R_pos : 0 < η_R := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousWithinAt_iff.mp (hS_cont t₀ ht₀) η_S hη_S_pos
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousWithinAt_iff.mp (hR_cont t₀ ht₀) η_R hη_R_pos
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun t ht hdist ↦ ?_⟩
  have hS_lt : ‖S t₀ - S t‖ < η_S := by
    rw [norm_sub_rev, ← dist_eq_norm]
    exact hδ₁ ht (hdist.trans_le (min_le_left _ _))
  have hR_lt : ‖R t - R t₀‖ < η_R := by
    rw [← dist_eq_norm]
    exact hδ₂ ht (hdist.trans_le (min_le_right _ _))
  have hΩ_bound : ‖Ω t‖ ≤ 2 * C_L * M_R := by
    have hid : Ω t * S t₀ + S t₀ * Ω t = R t + Ω t * (S t₀ - S t) + (S t₀ - S t) * Ω t := by
      rw [← hΩ_eq t ht]; simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
    have hnorm_eq : ‖Ω t * S t₀ + S t₀ * Ω t‖ =
        ‖R t + Ω t * (S t₀ - S t) + (S t₀ - S t) * Ω t‖ := congrArg norm hid
    have hn1 : ‖Ω t‖ ≤ ‖L₀‖ *
        (M_R + ‖Ω t‖ * ‖S t₀ - S t‖ + ‖S t₀ - S t‖ * ‖Ω t‖) := by
      refine (hinv_le (Ω t)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg L₀))
      rw [hnorm_eq]
      exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add (hM_R t ht) (Matrix.frobenius_norm_mul _ _)))
        (Matrix.frobenius_norm_mul _ _))
    have hCL : ‖L₀‖ ≤ C_L := by dsimp [C_L]; linarith
    have hS_quarter : ‖S t₀ - S t‖ ≤ 1 / (4 * C_L) := hS_lt.le.trans (min_le_left _ _)
    have h2 : 2 * C_L * ‖S t₀ - S t‖ ≤ 1 / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hS_quarter (show 0 ≤ 2 * C_L by positivity)
      have hsimp : 2 * C_L * (1 / (4 * C_L)) = 1 / 2 := by field_simp [hC_L_pos.ne']; norm_num
      exact hmul.trans_eq hsimp
    have hn2 : ‖Ω t‖ ≤ C_L * M_R + (2 * C_L * ‖S t₀ - S t‖) * ‖Ω t‖ := by
      have hstep : ‖L₀‖ * (M_R + ‖Ω t‖ * ‖S t₀ - S t‖ + ‖S t₀ - S t‖ * ‖Ω t‖) ≤
          C_L * (M_R + 2 * ‖S t₀ - S t‖ * ‖Ω t‖) := by
        refine mul_le_mul hCL ?_ (by positivity) hC_L_pos.le
        linarith
      linarith [hn1.trans hstep]
    have hn3 : (2 * C_L * ‖S t₀ - S t‖) * ‖Ω t‖ ≤ (1 / 2) * ‖Ω t‖ :=
      mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    linarith
  have hdiff_id : (Ω t - Ω t₀) * S t₀ + S t₀ * (Ω t - Ω t₀) =
      (R t - R t₀) + Ω t * (S t₀ - S t) + (S t₀ - S t) * Ω t := by
    have h1 := hΩ_eq t ht; have h0 := hΩ_eq t₀ ht₀
    calc (Ω t - Ω t₀) * S t₀ + S t₀ * (Ω t - Ω t₀)
      _ = (Ω t * S t + S t * Ω t) - (Ω t₀ * S t₀ + S t₀ * Ω t₀) +
            Ω t * (S t₀ - S t) + (S t₀ - S t) * Ω t := by
          simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
      _ = (R t - R t₀) + Ω t * (S t₀ - S t) + (S t₀ - S t) * Ω t := by rw [h1, h0]
  have hd_le : ‖Ω t - Ω t₀‖ ≤ C_L * (‖R t - R t₀‖ + 2 * ‖Ω t‖ * ‖S t₀ - S t‖) := by
    have hnorm_diff : ‖(Ω t - Ω t₀) * S t₀ + S t₀ * (Ω t - Ω t₀)‖ =
        ‖(R t - R t₀) + Ω t * (S t₀ - S t) + (S t₀ - S t) * Ω t‖ := congrArg norm hdiff_id
    have hn1 : ‖Ω t - Ω t₀‖ ≤ ‖L₀‖ *
        (‖R t - R t₀‖ + ‖Ω t‖ * ‖S t₀ - S t‖ + ‖S t₀ - S t‖ * ‖Ω t‖) := by
      refine (hinv_le (Ω t - Ω t₀)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg L₀))
      rw [hnorm_diff]
      exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add le_rfl (Matrix.frobenius_norm_mul _ _)))
        (Matrix.frobenius_norm_mul _ _))
    have hCL : ‖L₀‖ ≤ C_L := by dsimp [C_L]; linarith
    refine hn1.trans ?_
    have hsum_nn : 0 ≤ ‖R t - R t₀‖ + ‖Ω t‖ * ‖S t₀ - S t‖ + ‖S t₀ - S t‖ * ‖Ω t‖ := by positivity
    exact (mul_le_mul_of_nonneg_right hCL hsum_nn).trans_eq (by ring)
  have hpart1 : C_L * ‖R t - R t₀‖ < ε / 2 := by
    have h1 := mul_lt_mul_of_pos_left hR_lt hC_L_pos
    have h2 : C_L * η_R = ε / 2 := by dsimp [η_R]; field_simp [hC_L_pos.ne']
    exact h1.trans_eq h2
  have hpart2 : C_L * (2 * ‖Ω t‖ * ‖S t₀ - S t‖) ≤ ε / 2 := by
    have hS_eps : ‖S t₀ - S t‖ ≤ ε / (8 * C_L ^ 2 * (M_R + 1)) := hS_lt.le.trans (min_le_right _ _)
    have hMR_le : M_R ≤ M_R + 1 := by linarith
    calc C_L * (2 * ‖Ω t‖ * ‖S t₀ - S t‖)
      _ ≤ C_L * (2 * (2 * C_L * (M_R + 1)) * (ε / (8 * C_L ^ 2 * (M_R + 1)))) := by
          refine mul_le_mul_of_nonneg_left ?_ hC_L_pos.le
          refine mul_le_mul (mul_le_mul_of_nonneg_left
            (hΩ_bound.trans (mul_le_mul_of_nonneg_left hMR_le (by positivity))) (by positivity))
            hS_eps (norm_nonneg _) (by positivity)
      _ = ε / 2 := by
          have hMR1 : M_R + 1 ≠ 0 := by positivity
          field_simp [hC_L_pos.ne', hMR1]
          ring
  rw [dist_eq_norm]
  linarith

/-- **Pontryagin necessary conditions of optimality for the reformulated problem**:
given a $C^1$ curve $S$ valued in $\mathrm{Sym}^+(n)$ on $[0, 1]$ and an optimal pair
`(Kstar, Φstar)` satisfying `IsOptimalProblem1Prime S Y₀ Y₁ Kstar Φstar`, there exist
`Ωstar Pstar : ℝ → Matrix (Fin n) (Fin n) ℝ` such that `Φstar` and `Pstar` are $C^1$ on `[0, 1]`,
`Ωstar` is continuous (hence square-integrable) on `[0, 1]`, and the state-transition ODE,
skew-symmetric gain decomposition, Sylvester–Lyapunov coupling equation, costate ODE, and terminal
transversality conditions all hold everywhere on `[0, 1]`. -/
theorem necessary_conditions_problem1Prime {n m : ℕ}
    {S : ℝ → Matrix (Fin n) (Fin n) ℝ} {Y₀ Y₁ : Matrix (Fin n) (Fin m) ℝ}
    {Kstar Φstar : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hS_c1 : IsC1Curve S) (hS_pd : ∀ t ∈ Icc (0 : ℝ) 1, S t ∈ symPosDefSet n)
    (hOpt : IsOptimalProblem1Prime S Y₀ Y₁ Kstar Φstar) :
    ∃ Ωstar Pstar : ℝ → Matrix (Fin n) (Fin n) ℝ,
      (IsC1Curve Φstar ∧ IsC1Curve Pstar ∧
        ContinuousOn Ωstar (Icc (0 : ℝ) 1) ∧ IsSquareIntegrableOn Ωstar) ∧
      (Φstar 0 = 1 ∧
        ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Φstar (Kstar t * Φstar t) (Icc (0 : ℝ) 1) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Kstar t = problem1Gain S Ωstar t ∧ (Ωstar t)ᵀ = -Ωstar t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        Ωstar t * S t + S t * Ωstar t =
          (Φstar t * (Pstar t)ᵀ + (1 / 2 : ℝ) • timeDeriv S t) * S t -
            S t * (Pstar t * (Φstar t)ᵀ + (1 / 2 : ℝ) • timeDeriv S t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt Pstar (-(Kstar t)ᵀ * Pstar t) (Icc (0 : ℝ) 1) t) ∧
      (Φstar 1 ∈ terminalSurface (S 0) (S 1) Y₀ Y₁ ∧
        IsTerminalNormal (S 0) (S 1) Y₀ Y₁ (Φstar 1) (Pstar 1)) := by
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hadm1 := (isAdmissibleProblem1_iff_isAdmissibleProblem1Prime hS_c1 hS_pd).mpr hOpt.1
  rcases hadm1 with ⟨hKstar_sq, hPair_star, hS_cov, ⟨_, hY₁⟩, _⟩
  rcases hOpt.1.2.2.1 with ⟨Ω₀, hΩ₀_sq, hΩ₀_ae, _⟩
  have hS_symm : ∀ t ∈ Icc (0 : ℝ) 1, (S t).IsSymm :=
    fun t ht ↦ isSymm_of_mem_symPosDefSet (hS_pd t ht)
  have hdS_symm : ∀ t ∈ Icc (0 : ℝ) 1, (timeDeriv S t).IsSymm :=
    fun t ht ↦ hS_c1.isSymm_timeDeriv hS_symm ht
  have hSinv_cont : ContinuousOn (fun t ↦ (S t)⁻¹) (Icc (0 : ℝ) 1) :=
    continuousOn_matrix_inv hS_c1.continuousOn fun t ht ↦ isUnit_of_mem_symPosDefSet (hS_pd t ht)
  let skewL2Sub : Submodule ℝ (ℝ → Matrix (Fin n) (Fin n) ℝ) :=
    { carrier := {W | IsSquareIntegrableOn W ∧ ∀ t, (W t)ᵀ = -W t}
      zero_mem' := ⟨isSquareIntegrableOn_zero, fun _ ↦ by simp⟩
      add_mem' := fun {W₁ W₂} h₁ h₂ ↦ ⟨h₁.1.add h₂.1, fun t ↦ by
        change (W₁ t + W₂ t)ᵀ = -(W₁ t + W₂ t)
        rw [Matrix.transpose_add, h₁.2 t, h₂.2 t, neg_add_rev, add_comm]⟩
      smul_mem' := fun c {W} hW ↦ ⟨hW.1.const_smul c,
        fun t ↦ by simp [Matrix.transpose_smul, hW.2 t]⟩ }
  let L_tr : skewL2Sub →ₗ[ℝ] Matrix (Fin n) (Fin m) ℝ :=
    { toFun := fun W ↦ linStateTransition Kstar (fun t ↦ W.1 t * (S t)⁻¹) 1 * Y₀
      map_add' := fun W₁ W₂ ↦ by
        have hi₁ := (W₁.2.1.mul_continuousOn hSinv_cont).integrableOn
        have hi₂ := (W₂.2.1.mul_continuousOn hSinv_cont).integrableOn
        change linStateTransition Kstar (fun t ↦ (W₁.1 t + W₂.1 t) * (S t)⁻¹) 1 * Y₀ = _
        simp_rw [Matrix.add_mul]
        rw [linStateTransition_add Kstar hi₁ hi₂ h1_mem, Matrix.add_mul]
      map_smul' := fun c W ↦ by
        change linStateTransition Kstar (fun t ↦ (c • W.1 t) * (S t)⁻¹) 1 * Y₀ = _
        simp_rw [Matrix.smul_mul]
        rw [linStateTransition_smul, Matrix.smul_mul, RingHom.id_apply] }
  have hΨ₀_sq : IsSquareIntegrableOn (fun t ↦ Kstar t * S t) :=
    hKstar_sq.mul_continuousOn hS_c1.continuousOn
  let φ_cost : skewL2Sub →ₗ[ℝ] ℝ :=
    { toFun := fun W ↦ ∫ t in (0 : ℝ)..1, ((Kstar t * S t)ᵀ * (W.1 t * (S t)⁻¹)).trace
      map_add' := fun W₁ W₂ ↦ by
        have hi₁ := intervalIntegrable_sub_Icc
          (hΨ₀_sq.integrableOn_trace_transpose_mul (W₁.2.1.mul_continuousOn hSinv_cont)) h1_mem
        have hi₂ := intervalIntegrable_sub_Icc
          (hΨ₀_sq.integrableOn_trace_transpose_mul (W₂.2.1.mul_continuousOn hSinv_cont)) h1_mem
        rw [← intervalIntegral.integral_add hi₁ hi₂]
        congr 1; ext t
        change ((Kstar t * S t)ᵀ * ((W₁.1 t + W₂.1 t) * (S t)⁻¹)).trace = _
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c W ↦ by
        change (∫ t in (0 : ℝ)..1, ((Kstar t * S t)ᵀ * ((c • W.1 t) * (S t)⁻¹)).trace) = _
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
          intervalIntegral.integral_smul, RingHom.id_apply] }
  have hker : LinearMap.ker L_tr ≤ LinearMap.ker φ_cost := fun W hW ↦
    integral_trace_eq_zero_of_linStateTransition_mul_eq_zero hS_c1 hS_pd hOpt
      W.2.1 W.2.2 hW
  obtain ⟨μ, hμ⟩ := exists_linear_multiplier_of_ker_le L_tr φ_cost hker
  classical
  let Γ : Matrix (Fin n) (Fin m) ℝ := fun i j ↦ -μ (Matrix.single i j 1)
  have hμ_trace : ∀ Z : Matrix (Fin n) (Fin m) ℝ, μ Z = -(Γᵀ * Z).trace := fun Z ↦ by
    have hZ : Z = ∑ i : Fin n, ∑ j : Fin m, Z i j • Matrix.single i j (1 : ℝ) := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero]
      rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'; simp [hj']
      · intro hi; exact absurd (Finset.mem_univ j) hi
      · intro i' _ hi'; exact Finset.sum_eq_zero fun j' _ ↦ by simp [hi']
      · intro hi; exact absurd (Finset.mem_univ i) hi
    conv_lhs => rw [hZ]
    simp only [map_sum, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change Z i j * μ (Matrix.single i j 1) = -(Γ i j * Z i j)
    dsimp only [Γ]
    ring
  set P₁ : Matrix (Fin n) (Fin n) ℝ := Γ * Y₀ᵀ
  have hΦ₁_surf : Φstar 1 ∈ terminalSurface (S 0) (S 1) Y₀ Y₁ :=
    ⟨hPair_star.isUnit h1_mem, (hS_cov 1 h1_mem).symm, hY₁.symm⟩
  have hP₁_norm : IsTerminalNormal (S 0) (S 1) Y₀ Y₁ (Φstar 1) P₁ := by
    have hP₁_eq : P₁ = (0 : Matrix (Fin n) (Fin n) ℝ) * Φstar 1 * S 0 + Γ * Y₀ᵀ := by simp [P₁]
    rw [hP₁_eq]
    exact isTerminalNormal_of_symm_add_tracer (hS_symm 0 h0_mem) hΦ₁_surf Matrix.isSymm_zero Γ
  let Pstar : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    backwardAffineMatrixODE (fun t ↦ -(Kstar t)ᵀ) 0 P₁
  have hPstar_one : Pstar 1 = P₁ := backwardAffineMatrixODE_one _ 0 P₁
  have hPstar_cont : ContinuousOn Pstar (Icc (0 : ℝ) 1) := continuousOn_backwardAffineMatrixODE
  let Φ₀ : ℝ → Matrix (Fin n) (Fin n) ℝ := stateTransition Kstar
  let M_mat : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun t ↦ (S t)⁻¹ * ((Kstar t * S t)ᵀ + Φ₀ t * (Pstar t)ᵀ)
  have hM_mat_sq : IsSquareIntegrableOn M_mat := by
    have hΦP_cont : ContinuousOn (fun t ↦ Φ₀ t * (Pstar t)ᵀ) (Icc (0 : ℝ) 1) :=
      continuousOn_matrix_mul continuousOn_stateTransition
        ((matrixTransposeCLM (p := Fin n) (q := Fin n)).continuous.comp_continuousOn hPstar_cont)
    exact (hΨ₀_sq.transpose.add (isSquareIntegrableOn_of_continuousOn hΦP_cont)).continuousOn_mul
      hSinv_cont
  have hM_zero : ∀ W : ℝ → Matrix (Fin n) (Fin n) ℝ, IsSquareIntegrableOn W →
      (∀ t, (W t)ᵀ = -W t) → (∫ t in (0 : ℝ)..1, (W t * M_mat t).trace) = 0 := by
    intro W hW_sq hW_skew
    let W_sub : skewL2Sub := ⟨W, hW_sq, hW_skew⟩
    have hstat := congrArg (fun f : skewL2Sub →ₗ[ℝ] ℝ ↦ f W_sub) hμ
    dsimp [φ_cost, L_tr] at hstat
    rw [hμ_trace] at hstat
    let Δ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ W t * (S t)⁻¹
    have hΔ_sq : IsSquareIntegrableOn Δ := hW_sq.mul_continuousOn hSinv_cont
    have hterm_tr : (Γᵀ * (linStateTransition Kstar Δ 1 * Y₀)).trace =
        (P₁ᵀ * linStateTransition Kstar Δ 1).trace := by
      calc (Γᵀ * (linStateTransition Kstar Δ 1 * Y₀)).trace
        _ = (Y₀ * Γᵀ * linStateTransition Kstar Δ 1).trace := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
        _ = (P₁ᵀ * linStateTransition Kstar Δ 1).trace := by
            simp [P₁, Matrix.transpose_mul]
    have hibp := trace_terminal_mul_linStateTransition_eq_integral hKstar_sq hΔ_sq
      (integrableOn_zero) P₁
    have hsum_zero : (∫ t in (0 : ℝ)..1, ((Kstar t * S t)ᵀ * Δ t).trace) +
        (∫ t in (0 : ℝ)..1, (((0 : ℝ → Matrix (Fin n) (Fin n) ℝ) t)ᵀ *
          linStateTransition Kstar Δ t + (Pstar t)ᵀ * (Δ t * Φ₀ t)).trace) = 0 := by
      change (∫ t in (0 : ℝ)..1, ((Kstar t * S t)ᵀ * Δ t).trace) +
        (∫ t in (0 : ℝ)..1, ((0 : Matrix (Fin n) (Fin n) ℝ)ᵀ *
          linStateTransition Kstar Δ t +
          (backwardAffineMatrixODE (fun s ↦ -(Kstar s)ᵀ) (fun _ ↦ 0) P₁ t)ᵀ *
          (Δ t * stateTransition Kstar t)).trace) = 0
      rw [← hibp, ← hterm_tr, hstat, neg_add_cancel]
    have hi₁ := intervalIntegrable_sub_Icc (hΨ₀_sq.integrableOn_trace_transpose_mul hΔ_sq) h1_mem
    have hi₂ : IntervalIntegrable
        (fun t ↦ (((0 : ℝ → Matrix (Fin n) (Fin n) ℝ) t)ᵀ *
          linStateTransition Kstar Δ t + (Pstar t)ᵀ * (Δ t * Φ₀ t)).trace) volume 0 1 := by
      have hP_sq := isSquareIntegrableOn_of_continuousOn hPstar_cont
      have hΔΦ_sq := hΔ_sq.mul_continuousOn (continuousOn_stateTransition (K := Kstar))
      refine (intervalIntegrable_sub_Icc
        (hP_sq.integrableOn_trace_transpose_mul hΔΦ_sq) h1_mem).congr fun t _ ↦ ?_
      dsimp only [Φ₀]
      simp
    rw [← intervalIntegral.integral_add hi₁ hi₂] at hsum_zero
    refine (intervalIntegral.integral_congr fun t _ ↦ ?_).trans hsum_zero
    dsimp only [M_mat, Δ]
    simp only [Pi.zero_apply, Matrix.transpose_zero, Matrix.zero_mul, zero_add]
    have hc1 : (W t * ((S t)⁻¹ * (Kstar t * S t)ᵀ)).trace =
        ((Kstar t * S t)ᵀ * (W t * (S t)⁻¹)).trace := by
      calc (W t * ((S t)⁻¹ * (Kstar t * S t)ᵀ)).trace
        _ = ((W t * (S t)⁻¹) * (Kstar t * S t)ᵀ).trace := by simp only [Matrix.mul_assoc]
        _ = ((Kstar t * S t)ᵀ * (W t * (S t)⁻¹)).trace := Matrix.trace_mul_comm _ _
    have hc2 : (W t * ((S t)⁻¹ * (Φ₀ t * (Pstar t)ᵀ))).trace =
        ((Pstar t)ᵀ * (W t * (S t)⁻¹ * Φ₀ t)).trace := by
      calc (W t * ((S t)⁻¹ * (Φ₀ t * (Pstar t)ᵀ))).trace
        _ = ((W t * (S t)⁻¹ * Φ₀ t) * (Pstar t)ᵀ).trace := by simp only [Matrix.mul_assoc]
        _ = ((Pstar t)ᵀ * (W t * (S t)⁻¹ * Φ₀ t)).trace := Matrix.trace_mul_comm _ _
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, hc1, hc2]
  have hM_symm := ae_eq_transpose_of_integral_trace_skew_mul_eq_zero hM_mat_sq hM_zero
  let R_rhs : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦
    (Φstar t * (Pstar t)ᵀ + (1 / 2 : ℝ) • timeDeriv S t) * S t -
      S t * (Pstar t * (Φstar t)ᵀ + (1 / 2 : ℝ) • timeDeriv S t)
  have hR_cont : ContinuousOn R_rhs (Icc (0 : ℝ) 1) := by
    have hPt_cont :=
      (matrixTransposeCLM (p := Fin n) (q := Fin n)).continuous.comp_continuousOn hPstar_cont
    have hΦt_cont := (matrixTransposeCLM (p := Fin n) (q := Fin n)).continuous.comp_continuousOn
      hPair_star.continuousOn
    have hdS_half := hS_c1.continuousOn_timeDeriv.const_smul (1 / 2 : ℝ)
    exact (continuousOn_matrix_mul
      ((continuousOn_matrix_mul hPair_star.continuousOn hPt_cont).add hdS_half)
      hS_c1.continuousOn).sub
      (continuousOn_matrix_mul hS_c1.continuousOn
        ((continuousOn_matrix_mul hPstar_cont hΦt_cont).add hdS_half))
  have hR_skew : ∀ t ∈ Icc (0 : ℝ) 1, (R_rhs t)ᵀ = -R_rhs t := fun t ht ↦ by
    dsimp only [R_rhs]
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, (hS_symm t ht).eq,
      Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_transpose, Matrix.transpose_smul,
      (hdS_symm t ht).eq, neg_sub]
  obtain ⟨Ωstar, hΩstar_cont, hΩstar_eq, hΩstar_skew⟩ :=
    exists_continuousOn_skew_sylvester_solution hS_c1.continuousOn hS_pd hR_cont hR_skew
  have hΩ₀_lyap_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      Ω₀ t * S t + S t * Ω₀ t = R_rhs t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hΩ₀_ae, hM_symm] with t ht hKt hMt
    have hSd : IsUnit (S t).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_of_mem_symPosDefSet (hS_pd t ht))
    have hSt : (S t)ᵀ = S t := (hS_symm t ht).eq
    have hdSt : (timeDeriv S t)ᵀ = timeDeriv S t := (hdS_symm t ht).eq
    have hSinv_t : ((S t)⁻¹)ᵀ = (S t)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv (S t), hSt]
    have hKS : Kstar t * S t = (1 / 2 : ℝ) • timeDeriv S t + Ω₀ t := by
      rw [hKt.1, problem1Gain_apply, Matrix.add_mul, smul_mul_assoc,
        Matrix.mul_assoc (timeDeriv S t), Matrix.mul_assoc (Ω₀ t),
        Matrix.nonsing_inv_mul _ hSd, Matrix.mul_one, Matrix.mul_one]
    have hKSt : (Kstar t * S t)ᵀ = (1 / 2 : ℝ) • timeDeriv S t - Ω₀ t := by
      rw [hKS, Matrix.transpose_add, Matrix.transpose_smul, hdSt, hKt.2, sub_eq_add_neg]
    have hΦt : Φ₀ t = Φstar t := (hPair_star.eqOn_stateTransition ht).symm
    have hMt' : (S t)⁻¹ * (((1 / 2 : ℝ) • timeDeriv S t - Ω₀ t) + Φstar t * (Pstar t)ᵀ) =
        (((1 / 2 : ℝ) • timeDeriv S t + Ω₀ t) + Pstar t * (Φstar t)ᵀ) * (S t)⁻¹ := by
      have h1 := hMt
      dsimp only [M_mat] at h1
      rw [hKSt, hΦt] at h1
      have htr : ((S t)⁻¹ * (((1 / 2 : ℝ) • timeDeriv S t - Ω₀ t) + Φstar t * (Pstar t)ᵀ))ᵀ =
          (((1 / 2 : ℝ) • timeDeriv S t + Ω₀ t) + Pstar t * (Φstar t)ᵀ) * (S t)⁻¹ := by
        rw [Matrix.transpose_mul, hSinv_t, Matrix.transpose_add, Matrix.transpose_sub,
          Matrix.transpose_smul, hdSt, hKt.2, sub_neg_eq_add, Matrix.transpose_mul,
          Matrix.transpose_transpose]
      rwa [htr] at h1
    have hcleared : (((1 / 2 : ℝ) • timeDeriv S t - Ω₀ t) + Φstar t * (Pstar t)ᵀ) * S t =
        S t * (((1 / 2 : ℝ) • timeDeriv S t + Ω₀ t) + Pstar t * (Φstar t)ᵀ) := by
      calc (((1 / 2 : ℝ) • timeDeriv S t - Ω₀ t) + Φstar t * (Pstar t)ᵀ) * S t
        _ = (S t * (S t)⁻¹) * (((1 / 2 : ℝ) • timeDeriv S t - Ω₀ t) + Φstar t * (Pstar t)ᵀ) *
              S t := by rw [Matrix.mul_nonsing_inv _ hSd, one_mul]
        _ = S t * ((S t)⁻¹ * (((1 / 2 : ℝ) • timeDeriv S t - Ω₀ t) + Φstar t * (Pstar t)ᵀ)) *
              S t := by simp only [Matrix.mul_assoc]
        _ = S t * (((1 / 2 : ℝ) • timeDeriv S t + Ω₀ t) + Pstar t * (Φstar t)ᵀ) *
              ((S t)⁻¹ * S t) := by rw [hMt']; simp only [Matrix.mul_assoc]
        _ = S t * (((1 / 2 : ℝ) • timeDeriv S t + Ω₀ t) + Pstar t * (Φstar t)ᵀ) := by
              rw [Matrix.nonsing_inv_mul _ hSd, mul_one]
    dsimp only [R_rhs]
    ext i j
    have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) hcleared
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.add_apply, Matrix.sub_apply]
      at hij ⊢
    linarith
  have hΩ_ae_eq : Ω₀ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] Ωstar := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hΩ₀_lyap_ae] with t ht h0
    refine sylvesterMap_injective (hS_pd t ht) ?_
    change Ω₀ t * S t + S t * Ω₀ t = Ωstar t * S t + S t * Ωstar t
    rw [h0, hΩstar_eq t ht]
  let K_cont : ℝ → Matrix (Fin n) (Fin n) ℝ := problem1Gain S Ωstar
  have hK_cont : ContinuousOn K_cont (Icc (0 : ℝ) 1) :=
    ((continuousOn_matrix_mul hS_c1.continuousOn_timeDeriv hSinv_cont).const_smul (1 / 2 : ℝ)).add
      (continuousOn_matrix_mul hΩstar_cont hSinv_cont)
  have hK_ae_cont : Kstar =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] K_cont := by
    filter_upwards [hΩ₀_ae, hΩ_ae_eq] with t hKt hΩt
    rw [hKt.1, problem1Gain_apply, hΩt, ← problem1Gain_apply]
  obtain ⟨_, hΦstar_c1, hKstar_eq, hΦstar_deriv⟩ :=
    eq_and_isC1Curve_of_isStateTransitionPair_of_ae_eq_continuousOn hPair_star hK_cont hK_ae_cont
  have hKstar_cont : ContinuousOn Kstar (Icc (0 : ℝ) 1) :=
    hK_cont.congr fun t ht ↦ hKstar_eq t ht
  have hnegKt_cont : ContinuousOn (fun t ↦ -(Kstar t)ᵀ) (Icc (0 : ℝ) 1) :=
    ((matrixTransposeCLM (p := Fin n) (q := Fin n)).continuous.comp_continuousOn hKstar_cont).neg
  obtain ⟨hPstar_c1, hPstar_deriv⟩ := isC1Curve_and_hasDerivWithinAt_backwardAffineMatrixODE
    hnegKt_cont (continuousOn_const (c := (0 : Matrix (Fin n) (Fin n) ℝ))) P₁
  have hPstar_eq_ode : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt Pstar (-(Kstar t)ᵀ * Pstar t) (Icc (0 : ℝ) 1) t := fun t ht ↦ by
    have h1 := hPstar_deriv t ht
    dsimp only [Pstar]
    rwa [add_zero] at h1
  refine ⟨Ωstar, Pstar,
    ⟨hΦstar_c1, hPstar_c1, hΩstar_cont, isSquareIntegrableOn_of_continuousOn hΩstar_cont⟩,
    ⟨hPair_star.initial, hΦstar_deriv⟩,
    fun t ht ↦ ⟨hKstar_eq t ht, hΩstar_skew t ht⟩,
    hΩstar_eq,
    hPstar_eq_ode,
    ⟨hΦ₁_surf, hPstar_one ▸ hP₁_norm⟩⟩

/-- **Pontryagin necessary conditions of optimality**:
given a $C^1$ curve $S$ valued in $\mathrm{Sym}^+(n)$ on $[0, 1]$ and an absolute minimizer
`(Kstar, Φstar)` satisfying `IsOptimalProblem1 S Y₀ Y₁ Kstar Φstar`, there exist
`Ωstar Pstar : ℝ → Matrix (Fin n) (Fin n) ℝ` satisfying full $C^1$/continuous regularity, the
state-transition and costate ODEs, the skew-symmetric Lyapunov gain representation, the
Sylvester–Lyapunov coupling equation on `[0, 1]`, and the mixed boundary conditions
`Φstar 1 ∈ terminalSurface (S 0) (S 1) Y₀ Y₁` and
`IsTerminalNormal (S 0) (S 1) Y₀ Y₁ (Φstar 1) (Pstar 1)`. -/
theorem necessary_conditions_problem1 {n m : ℕ}
    {S : ℝ → Matrix (Fin n) (Fin n) ℝ} {Y₀ Y₁ : Matrix (Fin n) (Fin m) ℝ}
    {Kstar Φstar : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hS_c1 : IsC1Curve S) (hS_pd : ∀ t ∈ Icc (0 : ℝ) 1, S t ∈ symPosDefSet n)
    (hOpt : IsOptimalProblem1 S Y₀ Y₁ Kstar Φstar) :
    ∃ Ωstar Pstar : ℝ → Matrix (Fin n) (Fin n) ℝ,
      (IsC1Curve Φstar ∧ IsC1Curve Pstar ∧
        ContinuousOn Ωstar (Icc (0 : ℝ) 1) ∧ IsSquareIntegrableOn Ωstar) ∧
      (Φstar 0 = 1 ∧
        ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Φstar (Kstar t * Φstar t) (Icc (0 : ℝ) 1) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Kstar t = problem1Gain S Ωstar t ∧ (Ωstar t)ᵀ = -Ωstar t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        Ωstar t * S t + S t * Ωstar t =
          (Φstar t * (Pstar t)ᵀ + (1 / 2 : ℝ) • timeDeriv S t) * S t -
            S t * (Pstar t * (Φstar t)ᵀ + (1 / 2 : ℝ) • timeDeriv S t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt Pstar (-(Kstar t)ᵀ * Pstar t) (Icc (0 : ℝ) 1) t) ∧
      (Φstar 1 ∈ terminalSurface (S 0) (S 1) Y₀ Y₁ ∧
        IsTerminalNormal (S 0) (S 1) Y₀ Y₁ (Φstar 1) (Pstar 1)) :=
  necessary_conditions_problem1Prime hS_c1 hS_pd
    ((isOptimalProblem1_iff_isOptimalProblem1Prime hS_c1 hS_pd).mp hOpt)

end NecessaryConditions

end Papers.arxiv_2505_01975
