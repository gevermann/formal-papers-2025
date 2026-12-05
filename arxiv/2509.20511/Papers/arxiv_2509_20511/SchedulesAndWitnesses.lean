module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Leong, Yann Traonmilin, "A Recovery
   Theory for Diffusion Priors: Deterministic Analysis of the Implicit Prior Algorithm",
   arXiv:2509.20511 (v1), https://arxiv.org/abs/2509.20511. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_20511.Defs
public import Papers.arxiv_2509_20511.GeneralConvergence
public import Papers.arxiv_2509_20511.ConvexUniform
public import Papers.arxiv_2509_20511.GaussianMixtureScore
public import Papers.arxiv_2509_20511.GaussianMixtureConvergence
public import Papers.arxiv_2509_20511.SingleSubspace
public import Papers.arxiv_2509_20511.SparseVectors
public import PaperLib.Optimization.SparseSphere.Basic
public import PaperLib.Optimization.VariationalAnalysis.RestrictedLipschitz
import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
import PaperLib.Geometry.Convex.IntrinsicBallVolume
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Positivity

/-!
# Experimental Noise Schedules and Joint Non-Vacuity Witnesses

Formalizes the boundary, positivity, monotonicity, range, and asymptotic properties of the four
experimental noise schedules from `sec-exps-arxiv.tex:5-10` (`geomSchedule`, `linearSqSchedule`,
`cosineSchedule`, `infGeomSchedule`) and establishes concrete non-degenerate intended-domain joint
satisfiability witnesses for the main convex-uniform, single-subspace, LR-GMM global/local, and
random sparse vector convergence theorems of `arXiv:2509.20511v1`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_20511

open Convexity Filter Topology
open scoped NNReal RealInnerProductSpace

/-! ## Experimental Noise Schedules (`sec-exps-arxiv.tex:5-10`) -/

section NoiseScheduleProperties

/-- Initial value of `geomSchedule` at `n = 0`. -/
theorem geomSchedule_zero (σMin σMax : ℝ) (N : ℕ) :
    geomSchedule σMin σMax N 0 = σMax := by
  simp [geomSchedule_apply]

/-- Terminal value of `geomSchedule` at `n = N` (`N ≠ 0`, `0 < σMax`). -/
theorem geomSchedule_self (σMin : ℝ) {σMax : ℝ} (hσMax : 0 < σMax) {N : ℕ}
    (hN : N ≠ 0) : geomSchedule σMin σMax N N = σMin := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [geomSchedule_apply, div_self hN0, Real.rpow_one, mul_div_cancel₀ _ hσMax.ne']

/-- Positivity of `geomSchedule` when `0 < σMin` and `0 < σMax`. -/
theorem geomSchedule_pos {σMin σMax : ℝ} (hσMin : 0 < σMin) (hσMax : 0 < σMax) (N n : ℕ) :
    0 < geomSchedule σMin σMax N n := by
  rw [geomSchedule_apply]
  exact mul_pos hσMax (Real.rpow_pos_of_pos (div_pos hσMin hσMax) _)

/-- Monotonicity (nonincreasing) of `geomSchedule` when `0 < σMin ≤ σMax`. -/
theorem geomSchedule_antitone {σMin σMax : ℝ} (hσMin : 0 < σMin) (hσ_le : σMin ≤ σMax)
    (N : ℕ) : Antitone (geomSchedule σMin σMax N) := by
  intro n₁ n₂ hn
  have hσMax : 0 < σMax := hσMin.trans_le hσ_le
  have hratio_pos : 0 < σMin / σMax := div_pos hσMin hσMax
  have hratio_le : σMin / σMax ≤ 1 := (div_le_one hσMax).mpr hσ_le
  rw [geomSchedule_apply, geomSchedule_apply]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hratio_pos hratio_le ?_)
    hσMax.le
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hn) (Nat.cast_nonneg N)

/-- Range bound `geomSchedule σMin σMax N n ∈ [σMin, σMax]` for `0 ≤ n ≤ N`. -/
theorem geomSchedule_mem_Icc {σMin σMax : ℝ} (hσMin : 0 < σMin) (hσ_le : σMin ≤ σMax)
    {N n : ℕ} (hn : n ≤ N) : geomSchedule σMin σMax N n ∈ Set.Icc σMin σMax := by
  have hσMax : 0 < σMax := hσMin.trans_le hσ_le
  by_cases hN : N = 0
  · subst hN
    have hn0 : n = 0 := Nat.le_zero.mp hn
    subst hn0
    rw [geomSchedule_zero]
    exact ⟨hσ_le, le_rfl⟩
  · refine ⟨?_, ?_⟩
    · calc σMin = geomSchedule σMin σMax N N := (geomSchedule_self σMin hσMax hN).symm
        _ ≤ geomSchedule σMin σMax N n := geomSchedule_antitone hσMin hσ_le N hn
    · calc geomSchedule σMin σMax N n ≤ geomSchedule σMin σMax N 0 :=
            geomSchedule_antitone hσMin hσ_le N (Nat.zero_le n)
        _ = σMax := geomSchedule_zero σMin σMax N

/-- Initial value of `linearSqSchedule` at `n = 0`. -/
theorem linearSqSchedule_zero (σMin σMax : ℝ) (N : ℕ) :
    linearSqSchedule σMin σMax N 0 = σMax ^ 2 := by
  simp [linearSqSchedule_apply]

/-- Terminal value of `linearSqSchedule` at `n = N` (`N ≠ 0`). -/
theorem linearSqSchedule_self (σMin σMax : ℝ) {N : ℕ} (hN : N ≠ 0) :
    linearSqSchedule σMin σMax N N = σMin ^ 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [linearSqSchedule_apply, div_self hN0, one_mul]; ring

/-- Monotonicity (nonincreasing) of `linearSqSchedule` when `0 ≤ σMin ≤ σMax`. -/
theorem linearSqSchedule_antitone {σMin σMax : ℝ} (hσMin : 0 ≤ σMin) (hσ_le : σMin ≤ σMax)
    (N : ℕ) : Antitone (linearSqSchedule σMin σMax N) := by
  intro n₁ n₂ hn
  rw [linearSqSchedule_apply, linearSqSchedule_apply]
  have hsq : σMin ^ 2 - σMax ^ 2 ≤ 0 := by nlinarith
  have hdiv : (n₁ : ℝ) / (N : ℝ) ≤ (n₂ : ℝ) / (N : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hn) (Nat.cast_nonneg N)
  nlinarith

/-- Range bound `linearSqSchedule σMin σMax N n ∈ [σMin², σMax²]` for `0 ≤ n ≤ N`. -/
theorem linearSqSchedule_mem_Icc {σMin σMax : ℝ} (hσMin : 0 ≤ σMin) (hσ_le : σMin ≤ σMax)
    {N n : ℕ} (hn : n ≤ N) : linearSqSchedule σMin σMax N n ∈ Set.Icc (σMin ^ 2) (σMax ^ 2) := by
  by_cases hN : N = 0
  · subst hN
    have hn0 : n = 0 := Nat.le_zero.mp hn
    subst hn0
    rw [linearSqSchedule_zero]
    exact ⟨by nlinarith, le_rfl⟩
  · refine ⟨?_, ?_⟩
    · calc σMin ^ 2 = linearSqSchedule σMin σMax N N := (linearSqSchedule_self σMin σMax hN).symm
        _ ≤ linearSqSchedule σMin σMax N n := linearSqSchedule_antitone hσMin hσ_le N hn
    · calc linearSqSchedule σMin σMax N n ≤ linearSqSchedule σMin σMax N 0 :=
            linearSqSchedule_antitone hσMin hσ_le N (Nat.zero_le n)
        _ = σMax ^ 2 := linearSqSchedule_zero σMin σMax N

/-- Positivity of `linearSqSchedule` when `0 < σMin ≤ σMax` and `n ≤ N`. -/
theorem linearSqSchedule_pos {σMin σMax : ℝ} (hσMin : 0 < σMin) (hσ_le : σMin ≤ σMax)
    {N n : ℕ} (hn : n ≤ N) : 0 < linearSqSchedule σMin σMax N n :=
  lt_of_lt_of_le (sq_pos_of_pos hσMin) (linearSqSchedule_mem_Icc hσMin.le hσ_le hn).1

/-- Initial value of `cosineSchedule` at `n = 0`. -/
theorem cosineSchedule_zero (σMin σMax : ℝ) (N : ℕ) :
    cosineSchedule σMin σMax N 0 = σMax := by
  simp [cosineSchedule_apply]; ring

/-- Terminal value of `cosineSchedule` at `n = N` (`N ≠ 0`). -/
theorem cosineSchedule_self (σMin σMax : ℝ) {N : ℕ} (hN : N ≠ 0) :
    cosineSchedule σMin σMax N N = σMin := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [cosineSchedule_apply, mul_div_cancel_right₀ _ hN0, Real.cos_pi]; ring

/-- Range bound `cosineSchedule σMin σMax N n ∈ [σMin, σMax]` whenever `σMin ≤ σMax`. -/
theorem cosineSchedule_mem_Icc {σMin σMax : ℝ} (hσ_le : σMin ≤ σMax) (N n : ℕ) :
    cosineSchedule σMin σMax N n ∈ Set.Icc σMin σMax := by
  rw [cosineSchedule_apply]
  have hcos_ge : -1 ≤ Real.cos (Real.pi * (n : ℝ) / (N : ℝ)) := Real.neg_one_le_cos _
  have hcos_le : Real.cos (Real.pi * (n : ℝ) / (N : ℝ)) ≤ 1 := Real.cos_le_one _
  have hdiff : 0 ≤ σMax - σMin := sub_nonneg.mpr hσ_le
  refine ⟨?_, ?_⟩ <;> nlinarith

/-- Positivity of `cosineSchedule` when `0 < σMin ≤ σMax`. -/
theorem cosineSchedule_pos {σMin σMax : ℝ} (hσMin : 0 < σMin) (hσ_le : σMin ≤ σMax)
    (N n : ℕ) : 0 < cosineSchedule σMin σMax N n :=
  lt_of_lt_of_le hσMin (cosineSchedule_mem_Icc hσ_le N n).1

/-- Monotonicity (nonincreasing) of `cosineSchedule` on `{n | n ≤ N}` when `σMin ≤ σMax`. -/
theorem cosineSchedule_antitoneOn {σMin σMax : ℝ} (hσ_le : σMin ≤ σMax) (N : ℕ) :
    AntitoneOn (cosineSchedule σMin σMax N) (Set.Iic N) := by
  intro n₁ hn₁ n₂ hn₂ hn
  by_cases hN : N = 0
  · subst hN
    have h1 : n₁ = 0 := Nat.le_zero.mp hn₁
    have h2 : n₂ = 0 := Nat.le_zero.mp hn₂
    subst h1; subst h2; exact le_rfl
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have ht₁ : Real.pi * (n₁ : ℝ) / (N : ℝ) ∈ Set.Icc 0 Real.pi := by
      refine ⟨by positivity, ?_⟩
      rw [mul_div_assoc]
      exact mul_le_of_le_one_right Real.pi_pos.le ((div_le_one hN_pos).mpr (Nat.cast_le.mpr hn₁))
    have ht₂ : Real.pi * (n₂ : ℝ) / (N : ℝ) ∈ Set.Icc 0 Real.pi := by
      refine ⟨by positivity, ?_⟩
      rw [mul_div_assoc]
      exact mul_le_of_le_one_right Real.pi_pos.le ((div_le_one hN_pos).mpr (Nat.cast_le.mpr hn₂))
    have hle_arg : Real.pi * (n₁ : ℝ) / (N : ℝ) ≤ Real.pi * (n₂ : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) Real.pi_pos.le)
        hN_pos.le
    have hcos : Real.cos (Real.pi * (n₂ : ℝ) / (N : ℝ)) ≤
        Real.cos (Real.pi * (n₁ : ℝ) / (N : ℝ)) :=
      Real.strictAntiOn_cos.antitoneOn ht₁ ht₂ hle_arg
    rw [cosineSchedule_apply, cosineSchedule_apply]
    nlinarith [sub_nonneg.mpr hσ_le]

/-- Initial value of `infGeomSchedule` at `n = 0`. -/
theorem infGeomSchedule_zero (σMax a : ℝ) : infGeomSchedule σMax a 0 = σMax := by
  simp [infGeomSchedule_apply]

/-- Positivity of `infGeomSchedule` when `0 < σMax` and `0 < a`. -/
theorem infGeomSchedule_pos {σMax a : ℝ} (hσMax : 0 < σMax) (ha : 0 < a) (n : ℕ) :
    0 < infGeomSchedule σMax a n := by
  rw [infGeomSchedule_apply]; exact mul_pos hσMax (pow_pos ha n)

/-- Strict monotonicity (strictly decreasing) of `infGeomSchedule` when `0 < σMax` and
`0 < a < 1`. -/
theorem infGeomSchedule_strictAnti {σMax a : ℝ} (hσMax : 0 < σMax) (ha0 : 0 < a) (ha1 : a < 1) :
    StrictAnti (infGeomSchedule σMax a) :=
  strictAnti_nat_of_succ_lt fun n ↦ by
    rw [infGeomSchedule_apply, infGeomSchedule_apply, pow_succ]
    have hpow : 0 < σMax * a ^ n := mul_pos hσMax (pow_pos ha0 n)
    nlinarith

/-- Nonincreasing monotonicity of `infGeomSchedule` when `0 ≤ σMax` and `0 ≤ a ≤ 1`. -/
theorem infGeomSchedule_antitone {σMax a : ℝ} (hσMax : 0 ≤ σMax) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Antitone (infGeomSchedule σMax a) := by
  intro n₁ n₂ hn
  rw [infGeomSchedule_apply, infGeomSchedule_apply]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha0 ha1 hn) hσMax

/-- Asymptotic convergence `infGeomSchedule σMax a n → 0` for `0 ≤ a < 1`. -/
theorem tendsto_infGeomSchedule (σMax : ℝ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    Tendsto (infGeomSchedule σMax a) atTop (𝓝 0) := by
  simpa [infGeomSchedule_def] using (tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1).const_mul σMax

end NoiseScheduleProperties

/-! ## Non-Vacuity Joint Satisfiability Witnesses -/

section JointWitnesses

private noncomputable def compressAxisOp :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (Matrix.of (fun (_ : Fin 1) (j : Fin 2) ↦
    if j = 0 then Real.sqrt (1 / 2) else 0)).toEuclideanLin.toContinuousLinearMap

private theorem compressAxisOp_apply (x : EuclideanSpace ℝ (Fin 2)) :
    compressAxisOp x = EuclideanSpace.single (0 : Fin 1) (Real.sqrt (1 / 2) * x 0) := by
  ext i
  fin_cases i
  change ∑ j : Fin 2, (if j = 0 then Real.sqrt (1 / 2) else 0) * x j = _
  rw [Fin.sum_univ_two]
  simp

private theorem gpgdOperator_compressAxisOp_apply (x : EuclideanSpace ℝ (Fin 2)) :
    gpgdOperator compressAxisOp 1 x = EuclideanSpace.single (0 : Fin 2) ((1 / 2 : ℝ) * x 0) := by
  apply ext_inner_right ℝ
  intro w
  rw [gpgdOperator_apply, one_smul, ContinuousLinearMap.adjoint_inner_left,
    compressAxisOp_apply, compressAxisOp_apply]
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, one_div,
    Real.sqrt_inv, PiLp.single_apply, PiLp.ofLp_single, Pi.star_apply, star_trivial, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_singleton, ↓reduceIte, Pi.single_eq_same,
    Fin.sum_univ_two, ne_eq, one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne, mul_zero,
    add_zero]
  rw [mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  ring

/-- **Joint satisfiability witness for uniform convex prior recovery**: on a compressive operator
`A : ℝ² → ℝ¹`, a 1D compact convex segment `S ⊂ ℝ²` (`finrank = 1 < 2`) containing `0` in its
intrinsic interior, nonzero `xHat ∈ S`, and exterior initialization `x₀ ∉ S`, the hypotheses of
`prop_uniform_convex_repaired`, `convex_convergence_repaired`, and `convex_convergence_geometric`
all hold jointly and yield explicit convergence. -/
theorem exists_joint_witness_convex_convergence :
    ∃ (S : Set (EuclideanSpace ℝ (Fin 2)))
      (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (P_S : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (xHat x₀ : EuclideanSpace ℝ (Fin 2)) (σ : ℕ → ℝ),
      IsCompact S ∧ Convex ℝ S ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ intrinsicInterior ℝ S ∧
      Module.finrank ℝ (affineSpan ℝ S).direction = 1 ∧
      xHat ∈ S ∧ xHat ≠ 0 ∧ x₀ ∉ S ∧
      VariationalAnalysis.IsMetricProj S P_S ∧
      VariationalAnalysis.HasSecantRIC (gpgdOperator A 1) S (1 / 2) ∧
      (∀ n, 0 < σ n ∧ σ n ≤ Real.exp (-1)) ∧ Tendsto σ atTop (𝓝 0) ∧
      (∀ n,
        let R_S := sSup ((fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖) '' S)
        let κ := Convex.intrinsicBallVolumeConst 1 1 1
        unitSphereOpNorm (fun z ↦ convexUniformDenoiser S 1 (σ n) z - P_S z) ≤
          8 * Real.sqrt ((1 : ℝ) * max 1 (R_S ^ 2) *
            (MeasureTheory.Measure.euclideanHausdorffMeasure 1 S).toReal / κ *
            (σ n ^ 2 * Real.log (1 / σ n)))) ∧
      (∃ C ≥ 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ‖gpgdVPIterates (fun k ↦ convexUniformDenoiser S 1 (σ k)) A 1 (A xHat) x₀ n - xHat‖ ≤
          C * ((1 / 2 : ℝ) ^ ((n : ℝ) / 2) +
            (Finset.Icc (n / 2) n).sup' (Finset.nonempty_Icc.mpr (Nat.div_le_self n 2))
              (fun l ↦ σ l * Real.sqrt (Real.log (1 / σ l))))) ∧
      (max (Real.sqrt (1 / 2)) (3 / 4 : ℝ) < 1 ∧
        ∃ C' ≥ 0, ∀ n : ℕ,
          ‖gpgdVPIterates (fun k ↦ convexUniformDenoiser S 1 (σ k)) A 1 (A xHat) x₀ n - xHat‖ ≤
            C' * (max (Real.sqrt (1 / 2)) (3 / 4 : ℝ)) ^ n) := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | -1 ≤ x 0 ∧ x 0 ≤ 1 ∧ x 1 = 0}
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let xHat : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ)
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let σ : ℕ → ℝ := infGeomSchedule (Real.exp (-1)) (1 / 2)
  have hS_closed : IsClosed S := by
    have heq : S = (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) ⁻¹' Set.Icc (-1) 1) ∩
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) ⁻¹' {0}) := by
      ext x; simp [S, Set.mem_Icc, and_assoc]
    rw [heq]
    exact (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isClosed_singleton.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  have hS_bound : S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 ≤ 1 ^ 2
      rw [hx.2.2, norm_zero, zero_pow two_ne_zero, add_zero, Real.norm_eq_abs, sq_abs]
      nlinarith [hx.1, hx.2.1]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq zero_le_one) |>.trans'
      (Real.sqrt_sq (norm_nonneg x)).symm.le
  have hS_comp : IsCompact S :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).of_isClosed_subset hS_closed hS_bound
  have hS_conv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    simp only [S, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    refine ⟨?_, ?_, ?_⟩
    · nlinarith [hx.1, hy.1]
    · nlinarith [hx.2.1, hy.2.1]
    · rw [hx.2.2, hy.2.2]; ring
  have h0S : (0 : EuclideanSpace ℝ (Fin 2)) ∈ S := by simp [S]
  have he₀S : e₀ ∈ S := by simp [S, e₀]
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [e₀] at h0
  have hspan_mem : ∀ x ∈ S, x ∈ Submodule.span ℝ {e₀} := fun x hx ↦ by
    rw [Submodule.mem_span_singleton]
    refine ⟨x 0, ?_⟩
    ext i; fin_cases i
    · simp [e₀, PiLp.smul_apply]
    · simp [e₀, PiLp.smul_apply, hx.2.2]
  have hdir : (affineSpan ℝ S).direction = Submodule.span ℝ {e₀} := by
    apply le_antisymm
    · rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
      rintro v ⟨a, ha, b, hb, rfl⟩
      exact (Submodule.span ℝ {e₀}).sub_mem (hspan_mem a ha) (hspan_mem b hb)
    · rw [Submodule.span_singleton_le_iff_mem, direction_affineSpan]
      simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ he₀S h0S
  have hfinrank : Module.finrank ℝ (affineSpan ℝ S).direction = 1 := by
    rw [hdir, finrank_span_singleton he₀_ne]
  have haff_sub :
      ∀ x ∈ affineSpan ℝ S, x ∈ Submodule.span ℝ {e₀} := fun x hx ↦ by
    have hv : x -ᵥ (0 : EuclideanSpace ℝ (Fin 2)) ∈ (affineSpan ℝ S).direction :=
      AffineSubspace.vsub_mem_direction hx (subset_affineSpan ℝ S h0S)
    rwa [vsub_eq_sub, sub_zero, hdir] at hv
  have hball_S :
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ (affineSpan ℝ S : Set _) ⊆ S := by
    rintro x ⟨hx_ball, hx_aff⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (haff_sub x hx_aff)
    have hc_lt : |c| < 1 := by
      have hnorm : ‖c • e₀‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx_ball
      have he₀_norm : ‖e₀‖ = 1 := by
        rw [EuclideanSpace.norm_eq]; simp [e₀]
      rwa [norm_smul, Real.norm_eq_abs, he₀_norm, mul_one] at hnorm
    refine ⟨?_, ?_, ?_⟩
    · simp only [PiLp.smul_apply, smul_eq_mul, e₀, PiLp.single_apply, Fin.isValue, ↓reduceIte,
        mul_one]
      linarith [(abs_lt.mp hc_lt).1]
    · simp only [PiLp.smul_apply, smul_eq_mul, e₀, PiLp.single_apply, Fin.isValue, ↓reduceIte,
        mul_one]
      linarith [(abs_lt.mp hc_lt).2]
    · simp [e₀, PiLp.smul_apply]
  have h0_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ intrinsicInterior ℝ S := by
    rw [mem_intrinsicInterior]
    refine ⟨⟨0, subset_affineSpan ℝ S h0S⟩, ?_, rfl⟩
    rw [mem_interior]
    refine ⟨Metric.ball ⟨0, subset_affineSpan ℝ S h0S⟩ 1, fun y hy ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self zero_lt_one⟩
    exact hball_S ⟨by simpa [Metric.mem_ball, Subtype.dist_eq] using hy, y.2⟩
  obtain ⟨P_S, hP⟩ := VariationalAnalysis.exists_isMetricProj_of_isClosed_convex
    ⟨0, h0S⟩ hS_comp.isClosed hS_conv
  have hRIC : VariationalAnalysis.HasSecantRIC (gpgdOperator compressAxisOp 1) S (1 / 2) := by
    rw [VariationalAnalysis.hasSecantRIC_iff]
    refine ⟨by norm_num, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
    have hdiff_1 : (x₁ - x₂) 1 = 0 := by rw [PiLp.sub_apply, hx₁.2.2, hx₂.2.2, sub_self]
    have hact :
        (gpgdOperator compressAxisOp 1 - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
            (x₁ - x₂) = (-(1 / 2 : ℝ)) • (x₁ - x₂) := by
      ext i
      rw [sub_apply, gpgdOperator_compressAxisOp_apply, ContinuousLinearMap.id_apply,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      fin_cases i
      · simp; ring
      · simp [hdiff_1]
    rw [hact, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num)]
  have hxHat_mem : xHat ∈ S := by simp [S, xHat]; norm_num
  have hxHat_ne : xHat ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [xHat] at h0
  have hx₀_not : x₀ ∉ S := fun h ↦ by
    have h1 := h.2.2; simp [x₀] at h1
  have hσ_bd : ∀ n, 0 < σ n ∧ σ n ≤ Real.exp (-1) := fun n ↦
    ⟨infGeomSchedule_pos (Real.exp_pos (-1)) (by norm_num) n,
      (infGeomSchedule_antitone (Real.exp_pos (-1)).le (by norm_num) (by norm_num)
        (Nat.zero_le n)).trans_eq (infGeomSchedule_zero _ _)⟩
  have hσ_lim : Tendsto σ atTop (𝓝 0) :=
    tendsto_infGeomSchedule _ (by norm_num) (by norm_num)
  have hprop : ∀ n,
      let R_S := sSup ((fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖) '' S)
      let κ := Convex.intrinsicBallVolumeConst 1 1 1
      unitSphereOpNorm (fun z ↦ convexUniformDenoiser S 1 (σ n) z - P_S z) ≤
        8 * Real.sqrt ((1 : ℝ) * max 1 (R_S ^ 2) *
          (MeasureTheory.Measure.euclideanHausdorffMeasure 1 S).toReal / κ *
          (σ n ^ 2 * Real.log (1 / σ n))) := fun n ↦ by
    have hp := prop_uniform_convex_repaired hS_comp hS_conv h0_int (by omega)
      zero_lt_one hball_S hS_bound hP (hσ_bd n).1 (hσ_bd n).2
    simpa [hfinrank] using hp
  have hconv_rep := convex_convergence_repaired hS_comp hS_conv h0_int (by omega)
    hxHat_mem rfl hRIC (by norm_num) (fun n ↦ (hσ_bd n).1) hσ_lim (x₀ := x₀)
  have hconv_geom := convex_convergence_geometric hS_comp hS_conv h0_int (by omega)
    hxHat_mem rfl hRIC (by norm_num) (Real.exp_pos (-1)) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) (r := 3 / 4) ⟨by norm_num, by norm_num⟩ (x₀ := x₀)
  refine ⟨S, compressAxisOp, P_S, xHat, x₀, σ, hS_comp, hS_conv, h0_int, hfinrank,
    hxHat_mem, hxHat_ne, hx₀_not, hP, hRIC, hσ_bd, hσ_lim, hprop, ?_, ?_⟩
  · simpa only [hfinrank] using hconv_rep
  · simpa only [hfinrank] using hconv_geom

/-- **Joint satisfiability witness for single-subspace LR-GMM recovery**: on a compressive operator
`A : ℝ² → ℝ¹`, a 1D subspace `S`, nonzero `xHat ∈ S`, and exterior initialization `x₀ ∉ S`, the
hypotheses of `single_subspace_convergence` and `single_subspace_convergence_geometric` hold
jointly. -/
theorem exists_joint_witness_single_subspace :
    ∃ (π : Unit → ℝ) (S : Unit → Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (xHat x₀ : EuclideanSpace ℝ (Fin 2)),
      0 < π () ∧ xHat ∈ S () ∧ xHat ≠ 0 ∧ x₀ ∉ S () ∧
      VariationalAnalysis.HasSecantRIC (gpgdOperator A 1) (S () : Set (EuclideanSpace ℝ (Fin 2)))
        (1 / 2) ∧
      (max (Real.sqrt (1 / 2)) (1 / 2 : ℝ) < 1 ∧
        ∃ C' ≥ 0, ∀ n : ℕ,
          ‖gpgdVPIterates (fun k ↦ lrgmmProjOp π S (infGeomSchedule (1 / 2) (1 / 2) k ^ 2))
              A 1 (A xHat) x₀ n - xHat‖ ≤
            C' * (max (Real.sqrt (1 / 2)) (1 / 2 : ℝ)) ^ n) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let S : Unit → Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ Submodule.span ℝ {e₀}
  let π : Unit → ℝ := fun _ ↦ 1
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hxHat : e₀ ∈ S () := Submodule.subset_span (Set.mem_singleton e₀)
  have hxHat_ne : e₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [e₀] at h0
  have hx₀_not : x₀ ∉ S () := by
    intro hx
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
    simp [e₀, x₀, PiLp.smul_apply] at h1
  have hRIC : VariationalAnalysis.HasSecantRIC (gpgdOperator compressAxisOp 1)
      (S () : Set (EuclideanSpace ℝ (Fin 2))) (1 / 2) := by
    rw [VariationalAnalysis.hasSecantRIC_iff]
    refine ⟨by norm_num, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
    obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hx₁
    obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hx₂
    have hdiff_1 : (c₁ • e₀ - c₂ • e₀) 1 = 0 := by
      simp [e₀, PiLp.sub_apply, PiLp.smul_apply]
    have hact :
        (gpgdOperator compressAxisOp 1 - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
            (c₁ • e₀ - c₂ • e₀) = (-(1 / 2 : ℝ)) • (c₁ • e₀ - c₂ • e₀) := by
      ext i
      rw [sub_apply, gpgdOperator_compressAxisOp_apply, ContinuousLinearMap.id_apply,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      fin_cases i
      · simp; ring
      · simp [hdiff_1]
    rw [hact, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num)]
  exact ⟨π, S, compressAxisOp, e₀, x₀, one_pos, hxHat, hxHat_ne, hx₀_not, hRIC,
    single_subspace_convergence_geometric π one_pos S compressAxisOp 1 hRIC (by norm_num)
      hxHat x₀ (by norm_num) (by norm_num) (by norm_num)⟩

/-- **Joint satisfiability witness for LR-GMM and `s`-sparse recovery**: for `d = 2`, `m = 2`,
`s = 1`, `A = √(4/5) • I`, `xHat = e₀` (strictly 1-sparse), and diagonal frontier initialization
`x₀ = e₀ + e₁ ∉ Σ`, the hypotheses of `global_convergence_gmm`, `global_convergence_gmm_geometric`,
`sparse_convergence_gmm`, `sparse_convergence_gmm_geometric`, and `local_convergence_repaired` all
hold jointly and yield explicit linear recovery. -/
theorem exists_joint_witness_lrgmm_sparse :
    ∃ (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (xHat x₀ : EuclideanSpace ℝ (Fin 2)),
      let hsd : 1 ≤ 2 := by omega
      let π : SparseSupport 2 1 → ℝ := fun I ↦ ((sparseUniformSimplex hsd).weights I : ℝ)
      let S : SparseSupport 2 1 → Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
        fun I ↦ LinearMap.range (sparseBasisMatrix I).toEuclideanLin
      VariationalAnalysis.HasSecantRIC (gpgdOperator A 1)
        {x : EuclideanSpace ℝ (Fin 2) | EuclideanSpace.l0Norm x ≤ 1} (1 / 5) ∧
      (1 / 5 : ℝ) * Real.sqrt ((3 + Real.sqrt 5) / 2) < 1 ∧
      EuclideanSpace.l0Norm xHat = 1 ∧ x₀ ∉ lrgmmSubspaceUnion S ∧ x₀ ∈ lrgmmFrontier S Set.univ ∧
      (max (Real.sqrt ((1 / 5 : ℝ) * Real.sqrt ((3 + Real.sqrt 5) / 2))) (1 / 2 : ℝ) < 1 ∧
        ∃ C' ≥ 0, ∀ n : ℕ,
          ‖gpgdVPIterates (fun k ↦ lrgmmProjOp π S (infGeomSchedule (1 / 2) (1 / 2) k ^ 2))
              A 1 (A xHat) x₀ n - xHat‖ ≤
            C' * (max (Real.sqrt ((1 / 5 : ℝ) * Real.sqrt ((3 + Real.sqrt 5) / 2)))
              (1 / 2 : ℝ)) ^ n) ∧
      (∃ c > 0, ∃ C > 0, ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∃ n₀ : ℕ,
        ∀ z₀ : EuclideanSpace ℝ (Fin 2), ∀ n₁ ≥ n₀,
          gpgdVPIterates (fun k ↦ lrgmmProjOp π S (infGeomSchedule (1 / 2) (1 / 2) k ^ 2))
              A 1 (A xHat) z₀ n₁ ∈ Metric.ball xHat C →
            ∀ n : ℕ,
              ‖gpgdVPIterates (fun k ↦ lrgmmProjOp π S (infGeomSchedule (1 / 2) (1 / 2) k ^ 2))
                  A 1 (A xHat) z₀ (n₁ + n) - xHat‖ ≤
                C₁ * (Real.sqrt ((1 / 5 : ℝ) * Real.sqrt ((3 + Real.sqrt 5) / 2))) ^ n +
                  C₂ * (Real.exp (-c / infGeomSchedule (1 / 2) (1 / 2) (n / 2) ^ 2) +
                    infGeomSchedule (1 / 2) (1 / 2) (n / 2) ^ 2)) := by
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Real.sqrt (4 / 5) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let xHat : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hsd : 1 ≤ 2 := by omega
  let π : SparseSupport 2 1 → ℝ := fun I ↦ ((sparseUniformSimplex hsd).weights I : ℝ)
  let S : SparseSupport 2 1 → Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
    fun I ↦ LinearMap.range (sparseBasisMatrix I).toEuclideanLin
  have hgpgd : gpgdOperator A 1 =
      (4 / 5 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    ext1 v; apply ext_inner_right ℝ; intro w
    rw [gpgdOperator_apply, one_smul, ContinuousLinearMap.adjoint_inner_left]
    simp only [A, smul_apply, ContinuousLinearMap.id_apply, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    rw [← mul_assoc, Real.mul_self_sqrt (by norm_num)]
  have hRIC : VariationalAnalysis.HasSecantRIC (gpgdOperator A 1)
      {x : EuclideanSpace ℝ (Fin 2) | EuclideanSpace.l0Norm x ≤ 1} (1 / 5) := by
    rw [VariationalAnalysis.hasSecantRIC_iff]
    refine ⟨by norm_num, fun x₁ _ x₂ _ ↦ ?_⟩
    rw [hgpgd]
    have hsub : ((4 / 5 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) (x₁ - x₂) =
        (-(1 / 5 : ℝ)) • (x₁ - x₂) := by
      rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply,
        show (4 / 5 : ℝ) • (x₁ - x₂) - (x₁ - x₂) = ((4 / 5 : ℝ) - 1) • (x₁ - x₂) by
          rw [sub_smul, one_smul]]
      norm_num
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num)]
  have hdb : (1 / 5 : ℝ) * Real.sqrt ((3 + Real.sqrt 5) / 2) < 1 := by
    have hs5 : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hlt2 : Real.sqrt ((3 + Real.sqrt 5) / 2) < 2 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
    linarith
  have hxHat_card : EuclideanSpace.l0Norm xHat = 1 :=
    EuclideanSpace.l0Norm_single_of_ne_zero (0 : Fin 2) one_ne_zero
  have hx₀_l0 : EuclideanSpace.l0Norm x₀ = 2 := by
    classical
    rw [EuclideanSpace.l0Norm_def,
      show (Finset.univ.filter fun i : Fin 2 ↦ x₀ i ≠ 0) = Finset.univ from
        Finset.filter_eq_self.mpr fun i _ ↦ by fin_cases i <;> simp [x₀, PiLp.add_apply]]
    simp
  have hx₀_not : x₀ ∉ lrgmmSubspaceUnion S := by
    rw [lrgmmSubspaceUnion_sparse_eq hsd]
    change ¬ EuclideanSpace.l0Norm x₀ ≤ 1
    omega
  have hx₀_front : x₀ ∈ lrgmmFrontier S Set.univ := by
    rw [mem_lrgmmFrontier_iff]
    intro l _ j
    have hnorm_sq : ∀ I : SparseSupport 2 1, ‖x₀ - (S I).starProjection x₀‖ ^ 2 = 1 := fun I ↦ by
      have hsub := Submodule.norm_sq_eq_add_norm_sq_starProjection x₀ (S I)
      rw [Submodule.starProjection_orthogonal_val] at hsub
      have hx0_sq : ‖x₀‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [x₀, PiLp.add_apply]
        norm_num
      have hproj_eq : ‖(S I).starProjection x₀‖ ^ 2 = 1 := by
        dsimp only [S]
        rw [← DFunLike.congr_fun
          (isOrthonormalCols_sparseBasisMatrix I).toEuclideanLin_mul_transpose_eq_starProjection x₀]
        have h1 : ∃ k₀ : Fin 2, I.1 = {k₀} := Finset.card_eq_one.mp I.2
        obtain ⟨k₀, hk₀⟩ := h1
        have hcoord : ∀ a : Fin 2,
            ((sparseBasisMatrix I * (sparseBasisMatrix I).transpose).toEuclideanLin x₀) a =
              if a = k₀ then 1 else 0 := by
          intro a
          have hmem_emb : I.1.orderEmbOfFin I.2 0 = k₀ := by
            have hmem : I.1.orderEmbOfFin I.2 0 ∈ ({k₀} : Finset (Fin 2)) := by
              rw [← hk₀]; exact Finset.orderEmbOfFin_mem I.1 I.2 0
            exact Finset.mem_singleton.mp hmem
          change ∑ b : Fin 2, (∑ c : Fin 1, sparseBasisMatrix I a c *
            sparseBasisMatrix I b c) * x₀ b = _
          rw [Fin.sum_univ_two]
          simp only [Fin.sum_univ_one, sparseBasisMatrix_def, Matrix.of_apply, Fin.isValue,
            hmem_emb, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
          fin_cases k₀ <;> fin_cases a <;> simp [x₀, PiLp.add_apply]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        change ‖((sparseBasisMatrix I *
            (sparseBasisMatrix I).transpose).toEuclideanLin x₀) 0‖ ^ 2 +
          ‖((sparseBasisMatrix I *
            (sparseBasisMatrix I).transpose).toEuclideanLin x₀) 1‖ ^ 2 = 1
        rw [hcoord 0, hcoord 1]
        fin_cases k₀ <;> norm_num
      linarith
    rw [hnorm_sq l, hnorm_sq j]
  have hS_eq : lrgmmSubspaceUnion S =
      {x : EuclideanSpace ℝ (Fin 2) | EuclideanSpace.l0Norm x ≤ 1} :=
    lrgmmSubspaceUnion_sparse_eq hsd
  have : Nonempty (SparseSupport 2 1) := Fintype.card_pos_iff.mp (by
    rw [card_sparseSupport]; norm_num)
  have hclosed : IsClosed (lrgmmSubspaceUnion S) := isClosed_lrgmmSubspaceUnion fun I ↦
    (S I).isClosed_of_finiteDimensional
  obtain ⟨P_S, hP⟩ := VariationalAnalysis.exists_isMetricProj_of_isClosed
    ⟨0, zero_mem_lrgmmSubspaceUnion S⟩ hclosed
  have hrlOn : VariationalAnalysis.IsRestrictedLipschitzOn (lrgmmSubspaceUnion S)
      (VariationalAnalysis.nearestPts (lrgmmSubspaceUnion S))
      (Real.sqrt ((3 + Real.sqrt 5) / 2)) := by
    rw [hS_eq]; exact isRestrictedLipschitzOn_nearestPts_sparse 2 1
  have hP_lip : VariationalAnalysis.IsRestrictedLipschitz (lrgmmSubspaceUnion S) P_S
      (Real.sqrt ((3 + Real.sqrt 5) / 2)) :=
    VariationalAnalysis.isRestrictedLipschitz_iff.mpr
      ⟨hrlOn.nonneg, hP.apply_mem, fun z _ hx ↦ hrlOn.dist_le z hx (hP z)⟩
  have hπ_pos : ∀ I : SparseSupport 2 1, 0 < π I := fun I ↦ by
    dsimp only [π]; rw [sparseUniformSimplex_weights]; simp
  have hr : ∀ I : SparseSupport 2 1, Module.finrank ℝ (S I) = 1 := fun I ↦
    (LinearMap.finrank_range_of_inj
      (isOrthonormalCols_sparseBasisMatrix I).toLinearIsometry.injective).trans
      finrank_euclideanSpace_fin
  have hδ' : VariationalAnalysis.HasSecantRIC (gpgdOperator A 1) (lrgmmSubspaceUnion S) (1 / 5) :=
    by rwa [hS_eq]
  have hxHat_uniq : ∃! I : SparseSupport 2 1, xHat ∈ S I :=
    unique_sparseSupport_of_l0Norm_eq hxHat_card
  have hxHat_mem : xHat ∈ lrgmmSubspaceUnion S :=
    mem_lrgmmSubspaceUnion_iff.mpr ⟨hxHat_uniq.exists.choose, hxHat_uniq.exists.choose_spec⟩
  have hlocal := local_convergence_repaired π hπ_pos S hr hP hP_lip A 1 hδ' hdb hxHat_mem
    hxHat_uniq (σ := infGeomSchedule (1 / 2) (1 / 2))
    (fun n ↦ infGeomSchedule_pos (by norm_num) (by norm_num) n)
    (infGeomSchedule_antitone (by norm_num) (by norm_num) (by norm_num))
    (tendsto_infGeomSchedule _ (by norm_num) (by norm_num))
  have hsparse := sparse_convergence_gmm_geometric hsd A 1 hRIC hdb hxHat_card x₀
    (σ₀ := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨A, xHat, x₀, hRIC, hdb, hxHat_card, hx₀_not, hx₀_front, hsparse, hlocal⟩

end JointWitnesses

end Papers.arxiv_2509_20511
