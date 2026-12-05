module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emre Sahinoglu, Shahin Shahrampour, "Online
   Optimization on Hadamard Manifolds: Curvature Independent Regret Bounds on Horospherically
   Convex Objectives", arXiv:2509.11236, https://arxiv.org/abs/2509.11236. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11236.SPDManifold

import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog

/-!
# Online Fréchet Mean on the SPD Manifold

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
Online Fréchet mean objective, Riemannian gradient, `1`-strong `h`-convexity identity, and
closed-form geodesic ROGD update on `SPD(n)` (`arXiv:2509.11236v1`, Section IV-B).

## Main declarations
* `frechetMeanLoss`, `frechetMeanLoss_def`: per-sample squared-distance loss
  `f_t(Σ) = (1 / 2) d(Σ, Y_t)^2`.
* `abs_frechetMeanLoss_sub_le_on_ball`: local Lipschitz bound for `frechetMeanLoss Y` on any
  metric ball `Metric.ball P R`.
* `frechetMeanRGrad`, `frechetMeanRGrad_def`, `frechetMeanRGrad_isSymm`: affine-invariant
  Riemannian gradient `grad f_t(X) = -Log_X(Y)`.
* `hasDerivAt_frechetMeanLoss_spdExp`, `frechetMeanRGrad_unique`: directional derivative along
  `spdExp` and uniqueness of the Riemannian gradient.
* `frechetMeanLoss_stronglyHConvex_eq`: `1`-strong `h`-convexity equality on `SPD(n)`.
* `frechetMean_rogd_update`, `coe_frechetMean_rogd_update`: closed-form geodesic and matrix-power
  ROGD updates.

## Source correspondence
* `numerical.tex` (`arXiv:2509.11236v1`):
  * Section IV-B (`numerical.tex:53-65`): `frechetMeanLoss`, `abs_frechetMeanLoss_sub_le_on_ball`,
    `frechetMeanRGrad`, `frechetMeanLoss_stronglyHConvex_eq`, `frechetMean_rogd_update`,
    `coe_frechetMean_rogd_update`.
-/

public section

noncomputable section

open Filter Matrix
open scoped Matrix MatrixOrder

namespace Papers.arxiv_2509_11236

section FrechetMean

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Per-sample Online Fréchet mean objective `f_t(Σ) = (1 / 2) d(Σ, Y_t)^2`
(`numerical.tex:55`). -/
def frechetMeanLoss (Y X : Matrix.PosDefMatrix n) : ℝ :=
  (1 / 2 : ℝ) * dist X Y ^ 2

/-- Unfolding lemma for `frechetMeanLoss`. -/
theorem frechetMeanLoss_def (Y X : Matrix.PosDefMatrix n) :
    frechetMeanLoss Y X = (1 / 2 : ℝ) * dist X Y ^ 2 := by
  unfold frechetMeanLoss
  rfl

/-- Local Lipschitz continuity of the Online Fréchet mean objective `frechetMeanLoss Y` on any
metric ball `Metric.ball P R`: for `X, Z ∈ Metric.ball P R`,
`|f_t(X) - f_t(Z)| ≤ (R + dist P Y) * dist X Z`. -/
theorem abs_frechetMeanLoss_sub_le_on_ball {P Y : Matrix.PosDefMatrix n} {R : ℝ}
    {X Z : Matrix.PosDefMatrix n} (hX : X ∈ Metric.ball P R) (hZ : Z ∈ Metric.ball P R) :
    |frechetMeanLoss Y X - frechetMeanLoss Y Z| ≤ (R + dist P Y) * dist X Z := by
  have hXY : dist X Y ≤ R + dist P Y :=
    (dist_triangle X P Y).trans (add_le_add (Metric.mem_ball.mp hX).le le_rfl)
  have hZY : dist Z Y ≤ R + dist P Y :=
    (dist_triangle Z P Y).trans (add_le_add (Metric.mem_ball.mp hZ).le le_rfl)
  have havg : (1 / 2 : ℝ) * (dist X Y + dist Z Y) ≤ R + dist P Y := by linarith
  have havg_nonneg : 0 ≤ (1 / 2 : ℝ) * (dist X Y + dist Z Y) := by positivity
  calc
    |frechetMeanLoss Y X - frechetMeanLoss Y Z|
        = |((1 / 2 : ℝ) * (dist X Y + dist Z Y)) * (dist X Y - dist Z Y)| := by
          rw [show frechetMeanLoss Y X - frechetMeanLoss Y Z =
              (1 / 2 : ℝ) * (dist X Y + dist Z Y) * (dist X Y - dist Z Y) by
            rw [frechetMeanLoss_def, frechetMeanLoss_def]; ring]
    _ = ((1 / 2 : ℝ) * (dist X Y + dist Z Y)) * |dist X Y - dist Z Y| := by
          rw [abs_mul, abs_of_nonneg havg_nonneg]
    _ ≤ (R + dist P Y) * dist X Z :=
          mul_le_mul havg (abs_dist_sub_le X Z Y) (abs_nonneg _) (havg_nonneg.trans havg)

/-- Closed-form affine-invariant Riemannian gradient `grad f_t(X) = -Log_X(Y)` of the Online
Fréchet mean objective (`numerical.tex:56`). -/
def frechetMeanRGrad (X Y : Matrix.PosDefMatrix n) : Matrix n n ℝ :=
  -spdLog X Y

/-- Unfolding lemma for `frechetMeanRGrad`. -/
theorem frechetMeanRGrad_def (X Y : Matrix.PosDefMatrix n) :
    frechetMeanRGrad X Y = -spdLog X Y := by
  unfold frechetMeanRGrad
  rfl

/-- `frechetMeanRGrad X Y` is symmetric, so it lies in `T_X SPD(n)`. -/
theorem frechetMeanRGrad_isSymm (X Y : Matrix.PosDefMatrix n) :
    (frechetMeanRGrad X Y).IsSymm := by
  rw [frechetMeanRGrad_def]
  exact (spdLog_isSymm X Y).neg

section FrechetDeriv

open scoped Matrix.Norms.L2Operator

/-- **Riemannian directional derivative of the Online Fréchet mean objective along `spdExp`**
(`numerical.tex:56`): for `X Y : Matrix.PosDefMatrix n` and symmetric `V`,
`(d/dt)|_{t=0} ((1 / 2) d(spdExp X (t • V), Y)^2) = ⟨-spdLog X Y, V⟩_X`. -/
theorem hasDerivAt_frechetMeanLoss_spdExp (X Y : Matrix.PosDefMatrix n)
    {V : Matrix n n ℝ} (hV : V.IsSymm) :
    HasDerivAt (fun t : ℝ ↦ frechetMeanLoss Y (spdExp X (t • V) (hV.smul t)))
      (PosDefMatrix.traceMetric X (frechetMeanRGrad X Y) V) 0 := by
  let : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
  let S_Y : Matrix n n ℝ := (Y.invSqrt : Matrix n n ℝ)
  let A : ℝ → Matrix n n ℝ := fun t ↦
    S_Y * (spdExp X (t • V) (hV.smul t) : Matrix n n ℝ) * S_Y
  let A' : Matrix n n ℝ := S_Y * V * S_Y
  have hA_pos (t : ℝ) : (A t).PosDef := posDef_invSqrt_conj Y _
  have hA_deriv : HasDerivAt A A' 0 := ((hasDerivAt_spdExp X V hV).const_mul S_Y).mul_const S_Y
  let F : ℝ → Matrix n n ℝ := fun t ↦ cfc Real.log (A t)
  have hdiff : DifferentiableOn ℝ (cfc Real.log : Matrix n n ℝ → Matrix n n ℝ) {P | P.PosDef} :=
    (Matrix.contDiffOn_cfc_log (n := n) (𝕜 := ℝ) (k := 1)).differentiableOn (by simp)
  let F' : Matrix n n ℝ := fderivWithin ℝ (cfc Real.log) {P | P.PosDef} (A 0) A'
  have hF_deriv : HasDerivAt F F' 0 :=
    (hdiff (A 0) (hA_pos 0)).hasFDerivWithinAt.comp_hasDerivAt (0 : ℝ) hA_deriv
      (Eventually.of_forall hA_pos)
  let L₀ : Matrix n n ℝ := F 0
  have hexp_eq : (fun t : ℝ ↦ NormedSpace.exp (F t)) = A :=
    funext fun t ↦ (hA_pos t).exp_cfc_log
  have hexpFDeriv_eq : TauCeti.expFDeriv ℝ L₀ F' = A' := by
    have h := (TauCeti.hasFDerivAt_exp L₀).comp_hasDerivAt (0 : ℝ) hF_deriv
    change HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (F t)) _ 0 at h
    rw [hexp_eq] at h
    exact h.unique hA_deriv
  have hA0_inv : (A 0)⁻¹ = NormedSpace.exp (-L₀) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [← (hA_pos 0).exp_cfc_log]
    change NormedSpace.exp L₀ * NormedSpace.exp (-L₀) = 1
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl L₀).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]
  have htrace_F' : (L₀ * F').trace = ((A 0)⁻¹ * L₀ * A').trace := by
    let B : Matrix n n ℝ := NormedSpace.exp (-L₀) * L₀
    have hcomm_exp_neg : Commute (NormedSpace.exp (-L₀)) L₀ :=
      ((Commute.refl L₀).neg_left).exp_left
    have hcomm_B : Commute B L₀ := hcomm_exp_neg.mul_left (Commute.refl L₀)
    let ψ : Matrix n n ℝ →L[ℝ] ℝ :=
      (traceMulCLM F').comp (ContinuousLinearMap.mul ℝ (Matrix n n ℝ) B)
    have hψ_apply (H : Matrix n n ℝ) : ψ H = (F' * (B * H)).trace := by
      simp only [ψ, ContinuousLinearMap.comp_apply, traceMulCLM_apply,
        ContinuousLinearMap.mul_apply']
    have hterm (m : ℕ) :
        traceMulCLM B (TauCeti.expFDerivTerm ℝ L₀ m F') = ψ ((m.factorial⁻¹ : ℝ) • L₀ ^ m) := by
      rw [traceMulCLM_apply, TauCeti.expFDerivTerm_apply, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, Finset.mul_sum, Matrix.trace_sum]
      have hsummand : ∀ i ∈ Finset.range (m + 1),
          (B * (L₀ ^ (m - i) * F' * L₀ ^ i)).trace = (B * L₀ ^ m * F').trace := by
        intro i hi
        have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        calc
          (B * (L₀ ^ (m - i) * F' * L₀ ^ i)).trace
              = ((B * L₀ ^ (m - i) * F') * L₀ ^ i).trace := by simp only [Matrix.mul_assoc]
          _ = (L₀ ^ i * (B * L₀ ^ (m - i) * F')).trace := Matrix.trace_mul_comm _ _
          _ = ((L₀ ^ i * B) * L₀ ^ (m - i) * F').trace := by simp only [Matrix.mul_assoc]
          _ = ((B * L₀ ^ i) * L₀ ^ (m - i) * F').trace := by
                rw [← (hcomm_B.pow_right i).eq]
          _ = (B * (L₀ ^ i * L₀ ^ (m - i)) * F').trace := by simp only [Matrix.mul_assoc]
          _ = (B * L₀ ^ m * F').trace := by rw [← pow_add, Nat.add_sub_of_le hi_le]
      rw [Finset.sum_congr rfl hsummand, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hfact : ((m + 1).factorial⁻¹ : ℝ) * ((m + 1 : ℕ) : ℝ) = (m.factorial⁻¹ : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm ((m + 1 : ℕ) : ℝ)⁻¹ _,
          mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      rw [← mul_assoc, hfact, hψ_apply, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, Matrix.trace_mul_comm F' (B * L₀ ^ m)]
    have hBL : B * NormedSpace.exp L₀ = L₀ := by
      calc
        B * NormedSpace.exp L₀
            = NormedSpace.exp (-L₀) * (L₀ * NormedSpace.exp L₀) := by
              dsimp only [B]; simp only [Matrix.mul_assoc]
        _ = NormedSpace.exp (-L₀) * (NormedSpace.exp L₀ * L₀) := by
              rw [((Commute.refl L₀).exp_right).eq]
        _ = (NormedSpace.exp (-L₀) * NormedSpace.exp L₀) * L₀ := by
              simp only [Matrix.mul_assoc]
        _ = NormedSpace.exp (-L₀ + L₀) * L₀ := by
              rw [← Matrix.exp_add_of_commute _ _ (Commute.refl L₀).neg_left]
        _ = L₀ := by
              rw [neg_add_cancel, NormedSpace.exp_zero, Matrix.one_mul]
    have hexp_hasSum := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) L₀
    calc
      (L₀ * F').trace = ((B * NormedSpace.exp L₀) * F').trace := by rw [hBL]
      _ = (F' * (B * NormedSpace.exp L₀)).trace := Matrix.trace_mul_comm _ _
      _ = ψ (NormedSpace.exp L₀) := (hψ_apply (NormedSpace.exp L₀)).symm
      _ = ψ (∑' m : ℕ, (m.factorial⁻¹ : ℝ) • L₀ ^ m) := by
            rw [hexp_hasSum.tsum_eq]
      _ = ∑' m : ℕ, ψ ((m.factorial⁻¹ : ℝ) • L₀ ^ m) :=
            ψ.map_tsum hexp_hasSum.summable
      _ = ∑' m : ℕ, traceMulCLM B (TauCeti.expFDerivTerm ℝ L₀ m F') :=
            tsum_congr fun m ↦ (hterm m).symm
      _ = traceMulCLM B (∑' m : ℕ, TauCeti.expFDerivTerm ℝ L₀ m F') :=
            ((traceMulCLM B).map_tsum (TauCeti.summable_expFDerivTerm_apply L₀ F')).symm
      _ = ((A 0)⁻¹ * L₀ * A').trace := by
            rw [hA0_inv, ← hexpFDeriv_eq, TauCeti.expFDeriv_apply, traceMulCLM_apply]
  have hloss_eq : (fun t : ℝ ↦ frechetMeanLoss Y (spdExp X (t • V) (hV.smul t))) =
      (fun t : ℝ ↦ (1 / 2 : ℝ) * (F t * F t).trace) := by
    ext t
    rw [frechetMeanLoss_def, dist_comm, PosDefMatrix.dist_def, PosDefMatrix.frobNorm_sq,
      PosDefMatrix.frobNormSq_eq_trace_transpose_mul, ← PosDefMatrix.coe_invSqrt]
    have hFt_herm : (F t).IsHermitian := cfc_predicate Real.log (A t)
    have hFt_symm : (F t)ᵀ = F t := by
      have h := hFt_herm.eq
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    change (1 / 2 : ℝ) * ((F t)ᵀ * F t).trace = _
    rw [hFt_symm]
  have htr_deriv : HasDerivAt (fun t : ℝ ↦ (F t * F t).trace) (2 * (L₀ * F').trace) 0 := by
    have hcomp := (traceMulCLM (1 : Matrix n n ℝ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hF_deriv.mul hF_deriv)
    simp only [Function.comp_def, traceMulCLM_apply, Matrix.one_mul, Matrix.trace_add] at hcomp
    rwa [Matrix.trace_mul_comm F' L₀, ← two_mul] at hcomp
  have hloss_deriv : HasDerivAt (fun t : ℝ ↦ frechetMeanLoss Y (spdExp X (t • V) (hV.smul t)))
      (L₀ * F').trace 0 := by
    rw [hloss_eq]
    simpa only [one_div, ← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul] using
      htr_deriv.const_mul (1 / 2 : ℝ)
  have hA0_eq : A 0 = S_Y * (X : Matrix n n ℝ) * S_Y := by
    dsimp only [A]
    rw [show (spdExp X ((0 : ℝ) • V) (hV.smul 0) : Matrix n n ℝ) = (X : Matrix n n ℝ) by
      rw [coe_spdExp, zero_smul, Matrix.mul_zero, Matrix.zero_mul, NormedSpace.exp_zero,
        Matrix.mul_one, PosDefMatrix.sqrt_mul_sqrt]]
  have hmetric : ((A 0)⁻¹ * L₀ * A').trace =
    PosDefMatrix.traceMetric X (frechetMeanRGrad X Y) V := by
    let M : Matrix n n ℝ :=
      cfc Real.log ((X.invSqrt : Matrix n n ℝ) * (Y : Matrix n n ℝ) * (X.invSqrt : Matrix n n ℝ))
    let K : Matrix n n ℝ := S_Y * (X.sqrt : Matrix n n ℝ)
    have hAK : A 0 * K =
        K * ((X.invSqrt : Matrix n n ℝ) * (Y : Matrix n n ℝ) * (X.invSqrt : Matrix n n ℝ))⁻¹ := by
      rw [inv_invSqrt_conj X Y, hA0_eq, ← PosDefMatrix.sqrt_mul_sqrt X]
      calc
        (S_Y * ((X.sqrt : Matrix n n ℝ) * (X.sqrt : Matrix n n ℝ)) * S_Y) *
            (S_Y * (X.sqrt : Matrix n n ℝ))
            = (S_Y * (X.sqrt : Matrix n n ℝ)) *
                ((X.sqrt : Matrix n n ℝ) * (S_Y * S_Y) * (X.sqrt : Matrix n n ℝ)) := by
              simp only [Matrix.mul_assoc]
        _ = K * ((X.sqrt : Matrix n n ℝ) * (Y : Matrix n n ℝ)⁻¹ * (X.sqrt : Matrix n n ℝ)) := by
              rw [coe_invSqrt_mul_coe_invSqrt Y]
    have hLK : L₀ * K = K * (-M) := by
      have h := (hA_pos 0).1.cfc_mul_eq_mul_cfc (posDef_invSqrt_conj X Y).inv.1 hAK Real.log
      simpa only [L₀, F, (posDef_invSqrt_conj X Y).cfc_log_inv, M] using h
    have hL₀_eq :
        L₀ = S_Y * (X.sqrt : Matrix n n ℝ) * (-M) * (X.invSqrt : Matrix n n ℝ) *
          (Y.sqrt : Matrix n n ℝ) := by
      calc
        L₀ = L₀ * (K * ((X.invSqrt : Matrix n n ℝ) * (Y.sqrt : Matrix n n ℝ))) := by
              have hKK : K * ((X.invSqrt : Matrix n n ℝ) * (Y.sqrt : Matrix n n ℝ)) = 1 := by
                dsimp only [K, S_Y]
                simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc (X.sqrt : Matrix n n ℝ) (X.invSqrt : Matrix n n ℝ),
                  PosDefMatrix.sqrt_mul_invSqrt, Matrix.one_mul, PosDefMatrix.invSqrt_mul_sqrt]
              rw [hKK, Matrix.mul_one]
        _ = (L₀ * K) * ((X.invSqrt : Matrix n n ℝ) * (Y.sqrt : Matrix n n ℝ)) := by
              simp only [Matrix.mul_assoc]
        _ = S_Y * (X.sqrt : Matrix n n ℝ) * (-M) * (X.invSqrt : Matrix n n ℝ) *
              (Y.sqrt : Matrix n n ℝ) := by
              rw [hLK]; dsimp only [K]; simp only [Matrix.mul_assoc]
    have hA0_inv_eq :
        (A 0)⁻¹ = (Y.sqrt : Matrix n n ℝ) * (X : Matrix n n ℝ)⁻¹ * (Y.sqrt : Matrix n n ℝ) := by
      rw [hA0_eq]; exact inv_invSqrt_conj Y X
    calc
      ((A 0)⁻¹ * L₀ * A').trace
          = ((Y.sqrt : Matrix n n ℝ) * (X : Matrix n n ℝ)⁻¹ * (Y.sqrt : Matrix n n ℝ) *
              (S_Y * (X.sqrt : Matrix n n ℝ) * (-M) * (X.invSqrt : Matrix n n ℝ) *
                (Y.sqrt : Matrix n n ℝ)) *
              (S_Y * V * S_Y)).trace := by rw [hA0_inv_eq, hL₀_eq]
      _ = ((Y.sqrt : Matrix n n ℝ) * (X : Matrix n n ℝ)⁻¹ * (X.sqrt : Matrix n n ℝ) * (-M) *
            (X.invSqrt : Matrix n n ℝ) * V * S_Y).trace := by
            simp only [S_Y, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (Y.sqrt : Matrix n n ℝ) (Y.invSqrt : Matrix n n ℝ),
              PosDefMatrix.sqrt_mul_invSqrt, Matrix.one_mul,
              ← Matrix.mul_assoc (Y.sqrt : Matrix n n ℝ) (Y.invSqrt : Matrix n n ℝ),
              PosDefMatrix.sqrt_mul_invSqrt, Matrix.one_mul]
      _ = (S_Y * ((Y.sqrt : Matrix n n ℝ) * (X : Matrix n n ℝ)⁻¹ * (X.sqrt : Matrix n n ℝ) *
            (-M) * (X.invSqrt : Matrix n n ℝ) * V)).trace := Matrix.trace_mul_comm _ _
      _ = ((X : Matrix n n ℝ)⁻¹ * (-((X.sqrt : Matrix n n ℝ) * M * (X.sqrt : Matrix n n ℝ))) *
            (X : Matrix n n ℝ)⁻¹ * V).trace := by
            simp only [S_Y, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (Y.invSqrt : Matrix n n ℝ) (Y.sqrt : Matrix n n ℝ),
              PosDefMatrix.invSqrt_mul_sqrt, Matrix.one_mul, ← coe_sqrt_mul_inv X]
            simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = PosDefMatrix.traceMetric X (frechetMeanRGrad X Y) V := by
            rw [PosDefMatrix.traceMetric_def, frechetMeanRGrad_def, spdLog_def]
  rwa [htrace_F', hmetric] at hloss_deriv

end FrechetDeriv

/-- Uniqueness of the Riemannian gradient `frechetMeanRGrad X Y` among symmetric tangent matrices
`G.IsSymm` representing the directional derivative of `frechetMeanLoss Y` along `spdExp`. -/
theorem frechetMeanRGrad_unique (X Y : Matrix.PosDefMatrix n) {G : Matrix n n ℝ} (hG : G.IsSymm)
    (hderiv : ∀ (V : Matrix n n ℝ) (hV : V.IsSymm),
      HasDerivAt (fun t : ℝ ↦ frechetMeanLoss Y (spdExp X (t • V) (hV.smul t)))
        (PosDefMatrix.traceMetric X G V) 0) :
    G = frechetMeanRGrad X Y := by
  have heq : ∀ (V : Matrix n n ℝ), V.IsSymm →
      PosDefMatrix.traceMetric X (G - frechetMeanRGrad X Y) V = 0 := by
    intro V hV
    have h1 := (hderiv V hV).unique (hasDerivAt_frechetMeanLoss_spdExp X Y hV)
    rw [PosDefMatrix.traceMetric_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
      Matrix.trace_sub, ← PosDefMatrix.traceMetric_def, ← PosDefMatrix.traceMetric_def, h1,
      sub_self]
  have hsymm : (G - frechetMeanRGrad X Y).IsSymm := hG.sub (frechetMeanRGrad_isSymm X Y)
  exact sub_eq_zero.mp (eq_zero_of_traceMetric_eq_zero X hsymm (heq _ hsymm))

/-- **`1`-strong `h`-convexity identity for the Online Fréchet mean objective**
(`numerical.tex:55-56`): on `SPD(n)`, the squared-distance loss satisfies the exact `μ = 1`
horospherical convexity equality with equality throughout. -/
theorem frechetMeanLoss_stronglyHConvex_eq (X Y Z : Matrix.PosDefMatrix n) :
    -(1 / 2 : ℝ) * PosDefMatrix.traceMetric X (frechetMeanRGrad X Y) (frechetMeanRGrad X Y) +
        (1 / 2 : ℝ) *
          dist (spdExp X (-(frechetMeanRGrad X Y)) (frechetMeanRGrad_isSymm X Y).neg) Z ^ 2 =
      frechetMeanLoss Y Z - frechetMeanLoss Y X := by
  have hnorm : PosDefMatrix.traceMetric X (frechetMeanRGrad X Y) (frechetMeanRGrad X Y) =
      dist X Y ^ 2 := by
    rw [frechetMeanRGrad_def, PosDefMatrix.traceMetric_def]
    simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    rw [← PosDefMatrix.traceMetric_def, traceMetric_spdLog_self]
  have hexp : spdExp X (-(frechetMeanRGrad X Y)) (frechetMeanRGrad_isSymm X Y).neg = Y := by
    ext : 1
    rw [coe_spdExp, frechetMeanRGrad_def, neg_neg,
      ← coe_spdExp X (spdLog X Y) (spdLog_isSymm X Y), spdExp_spdLog]
  rw [hnorm, hexp, dist_comm Y Z, frechetMeanLoss_def, frechetMeanLoss_def]
  ring

/-- **Closed-form ROGD update for Online Fréchet Mean** (`numerical.tex:57-61`):
`Exp_X(-η grad f_t(X)) = PosDefMatrix.geodesic X Y η`. -/
theorem frechetMean_rogd_update (X Y : Matrix.PosDefMatrix n) (η : ℝ) :
    spdExp X (-η • frechetMeanRGrad X Y) ((frechetMeanRGrad_isSymm X Y).smul (-η)) =
      PosDefMatrix.geodesic X Y η := by
  ext : 1
  rw [coe_spdExp, frechetMeanRGrad_def, smul_neg, neg_smul, neg_neg, ← coe_spdExp,
    posDefMatrix_geodesic_eq_spdExp]

/-- Explicit matrix-power form of the Online Fréchet Mean ROGD update (`numerical.tex:59-61`):
`Exp_X(-η grad f_t(X)) = X^{1/2} (X^{-1/2} Y X^{-1/2})^η X^{1/2}`. -/
theorem coe_frechetMean_rogd_update (X Y : Matrix.PosDefMatrix n) (η : ℝ) :
    (spdExp X (-η • frechetMeanRGrad X Y) ((frechetMeanRGrad_isSymm X Y).smul (-η)) :
        Matrix n n ℝ) =
      (X.sqrt : Matrix n n ℝ) *
        ((X.invSqrt : Matrix n n ℝ) * (Y : Matrix n n ℝ) * (X.invSqrt : Matrix n n ℝ)) ^ η *
        (X.sqrt : Matrix n n ℝ) := by
  rw [frechetMean_rogd_update, coe_posDefMatrix_geodesic_eq_rpow]

end FrechetMean

end Papers.arxiv_2509_11236
