module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kengo Suzuki and Takeshi Iwashita, "A Nested Krylov Method Using Half-Precision Arithmetic",
arXiv:2505.20719 (2025-05-27), https://arxiv.org/abs/2505.20719v1. Original paper copyright (c)
2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical definitions, statements, and proofs translated and formalized in Lean 4; no endorsement
by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning
public import Papers.arxiv_2505_20719.MixedPrecision

/-!
# Innermost `fp16` Preconditioned Richardson Forward Rounding Error

Formalization of the floating-point preconditioned Richardson step and its forward rounding
error bounds under `fp16` matrix/vector arithmetic and `fp32` adaptive weight storage from
Kengo Suzuki and Takeshi Iwashita, *A Nested Krylov Method Using Half-Precision Arithmetic*
(`arXiv:2505.20719v1`).

## Main declarations

- `precondRichardsonExact`, `flPrecondRichardsonStep`,
  `norm_toLp_precondRichardsonExact_sub_flPrecondRichardsonStep_le`,
  `norm_toLp_precondRichardsonExact_sub_flPrecondRichardsonStep_fp16_fp32_le`,
  `norm_toLp_precondRichardsonExact_sub_flPrecondRichardsonStep_fp16_fp32_linear_le`,
  `norm_toLp_precondRichardsonExact_sub_flPrecondRichardsonStep_rnBinade_le`.

## Source correspondence

- `fxr.tex` (`\label{subsec:fxr}`, `lines 237–240`, `line 333`):
  innermost `fp16` Richardson forward rounding error with `fp32` adaptive weights.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2505_20719

/-! ### 3. Innermost `fp16` preconditioned Richardson forward rounding error -/

section RichardsonError

/-- One exact preconditioned Richardson step `z + ω • (M *ᵥ (v - A *ᵥ z))`. -/
def precondRichardsonExact {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ) (ω : ℝ)
    (v z : Fin n → ℝ) : Fin n → ℝ := z + ω • (M *ᵥ (v - A *ᵥ z))

theorem precondRichardsonExact_def {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ) (ω : ℝ)
    (v z : Fin n → ℝ) :
    precondRichardsonExact A M ω v z = z + ω • (M *ᵥ (v - A *ᵥ z)) := rfl
@[simp, grind =] theorem precondRichardsonExact_apply {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (ω : ℝ) (v z : Fin n → ℝ) (i : Fin n) :
    precondRichardsonExact A M ω v z i = z i + ω * (M *ᵥ (v - A *ᵥ z)) i := rfl
/-- With `M = 1`, `precondRichardsonExact` agrees with `Matrix.richardsonStep`. -/
theorem precondRichardsonExact_one_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ω : ℝ)
    (v z : Fin n → ℝ) : precondRichardsonExact A 1 ω v z = A.richardsonStep ω v z := by
  rw [precondRichardsonExact_def, Matrix.richardsonStep_def, Matrix.one_mulVec]
/-- In general, `precondRichardsonExact A M ω v z` equals `(M * A).richardsonStep ω (M *ᵥ v) z`. -/
theorem precondRichardsonExact_eq_richardsonStep {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ) (ω : ℝ)
    (v z : Fin n → ℝ) :
    precondRichardsonExact A M ω v z = (M * A).richardsonStep ω (M *ᵥ v) z := by
  rw [precondRichardsonExact_def, Matrix.richardsonStep_def, Matrix.mulVec_sub,
    Matrix.mulVec_mulVec]

/-- One floating-point preconditioned Richardson step computing residual `v - fl(Ahat z)`,
preconditioner apply `fl(Mhat rHat)`, scalar scaling `ωhat * dHat`, and update `z + sHat`. -/
def flPrecondRichardsonStep {n : ℕ} (Ahat Mhat : Matrix (Fin n) (Fin n) ℝ) (ωhat : ℝ)
    (v z : Fin n → ℝ) (δA ηA δM ηM : Fin n → Fin n → ℝ) (ρr ρs ρz : Fin n → ℝ) : Fin n → ℝ :=
  let AzHat := mixedSpmvDot Ahat z δA ηA
  let rHat := fun i ↦ FloatingPoint.flSub (v i) (AzHat i) (ρr i)
  let dHat := mixedSpmvDot Mhat rHat δM ηM
  let sHat := fun i ↦ FloatingPoint.flMul ωhat (dHat i) (ρs i)
  fun i ↦ FloatingPoint.flAdd (z i) (sHat i) (ρz i)
theorem flPrecondRichardsonStep_def {n : ℕ} (Ahat Mhat : Matrix (Fin n) (Fin n) ℝ) (ωhat : ℝ)
    (v z : Fin n → ℝ) (δA ηA δM ηM : Fin n → Fin n → ℝ) (ρr ρs ρz : Fin n → ℝ) :
    flPrecondRichardsonStep Ahat Mhat ωhat v z δA ηA δM ηM ρr ρs ρz =
      (let AzHat := mixedSpmvDot Ahat z δA ηA
      let rHat := fun i ↦ FloatingPoint.flSub (v i) (AzHat i) (ρr i)
      let dHat := mixedSpmvDot Mhat rHat δM ηM
      let sHat := fun i ↦ FloatingPoint.flMul ωhat (dHat i) (ρs i)
      fun i ↦ FloatingPoint.flAdd (z i) (sHat i) (ρz i)) := rfl
@[simp, grind =] theorem flPrecondRichardsonStep_zero_pert {n : ℕ}
    (Ahat Mhat : Matrix (Fin n) (Fin n) ℝ) (ωhat : ℝ) (v z : Fin n → ℝ) :
    flPrecondRichardsonStep Ahat Mhat ωhat v z 0 0 0 0 0 0 0 =
      precondRichardsonExact Ahat Mhat ωhat v z := by
  ext i; simp [flPrecondRichardsonStep_def, precondRichardsonExact_apply, Matrix.mulVec, dotProduct]

section L2Richardson
open scoped Matrix.Norms.L2Operator

private lemma norm_toLp_le_of_abs_le {I : Type*} [Fintype I] {f g : I → ℝ}
    (hfg : ∀ i, |f i| ≤ g i) : ‖WithLp.toLp 2 f‖ ≤ ‖WithLp.toLp 2 g‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi : |f i| ≤ g i := hfg i; have hgnn : 0 ≤ g i := le_trans (abs_nonneg _) hi
  simp only [Real.norm_eq_abs, sq_abs]; nlinarith [abs_nonneg (f i), sq_abs (f i)]

private lemma norm_toLp_abs {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 (fun i ↦ |v.ofLp i|)‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs]

private lemma norm_toLp_const_mul {I : Type*} [Fintype I] {c : ℝ} (hc : 0 ≤ c) (g : I → ℝ) :
    ‖WithLp.toLp 2 (fun i ↦ c * g i)‖ = c * ‖WithLp.toLp 2 g‖ := by
  rw [show WithLp.toLp 2 (fun i ↦ c * g i) = c • WithLp.toLp 2 g from
    WithLp.ofLp_injective 2 (by ext i; rfl), norm_smul, Real.norm_of_nonneg hc]

private lemma norm_toLp_mulVec_entryAbs_le {I : Type*} [Fintype I] {n : ℕ}
    (A : Matrix I (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 (Matrix.entryAbs A *ᵥ fun k ↦ |v.ofLp k|)‖ ≤ ‖Matrix.entryAbs A‖ * ‖v‖ := by
  have h := (Matrix.entryAbs A).l2_opNorm_mulVec (WithLp.toLp 2 (fun k ↦ |v.ofLp k|))
  rwa [norm_toLp_abs v] at h

private lemma norm_toLp_mixedSpmvDot_le {I : Type*} [Fintype I] {n : ℕ}
    (A Ahat : Matrix I (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) (δ η : I → Fin n → ℝ)
    {uA uV : ℝ} (huA : 0 ≤ uA) (huV : 0 ≤ uV)
    (hA : ∀ i k, FloatingPoint.IsFloatRound uA (A i k) (Ahat i k))
    (hδ : ∀ i k, |δ i k| ≤ uV) (hη : ∀ i k, |η i k| ≤ uV) :
    ‖WithLp.toLp 2 (mixedSpmvDot Ahat v.ofLp δ η)‖ ≤
      (1 + uA) * (1 + uV) ^ n * ‖Matrix.entryAbs A‖ * ‖v‖ := by
  have hc : 0 ≤ (1 + uA) * (1 + uV) ^ n := by positivity
  have hpt : ∀ i : I, |mixedSpmvDot Ahat v.ofLp δ η i| ≤
      (1 + uA) * (1 + uV) ^ n * (Matrix.entryAbs A *ᵥ fun k ↦ |v.ofLp k|) i := fun i ↦ by
    simpa [Matrix.mulVec, dotProduct, Matrix.entryAbs_apply] using
      abs_mixedSpmvDot_le A Ahat v.ofLp δ η hA hδ hη i
  calc ‖WithLp.toLp 2 (mixedSpmvDot Ahat v.ofLp δ η)‖
      ≤ ‖WithLp.toLp 2 (fun i ↦ (1 + uA) * (1 + uV) ^ n *
          (Matrix.entryAbs A *ᵥ fun k ↦ |v.ofLp k|) i)‖ := norm_toLp_le_of_abs_le hpt
    _ = (1 + uA) * (1 + uV) ^ n * ‖WithLp.toLp 2 (Matrix.entryAbs A *ᵥ fun k ↦ |v.ofLp k|)‖ :=
        norm_toLp_const_mul hc _
    _ ≤ (1 + uA) * (1 + uV) ^ n * (‖Matrix.entryAbs A‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (norm_toLp_mulVec_entryAbs_le A v) hc
    _ = (1 + uA) * (1 + uV) ^ n * ‖Matrix.entryAbs A‖ * ‖v‖ := by ring

private lemma norm_toLp_add_const_abs {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (hc : 0 ≤ c) :
    ‖WithLp.toLp 2 (fun i ↦ |a.ofLp i| + c * |b.ofLp i|)‖ ≤ ‖a‖ + c * ‖b‖ := by
  have hvec : WithLp.toLp 2 (fun i ↦ |a.ofLp i| + c * |b.ofLp i|) =
      WithLp.toLp 2 (fun i ↦ |a.ofLp i|) + c • WithLp.toLp 2 (fun i ↦ |b.ofLp i|) :=
    WithLp.ofLp_injective 2 (by ext i; rfl)
  rw [hvec]; refine (norm_add_le _ _).trans (add_le_add (by rw [norm_toLp_abs]) ?_)
  rw [norm_smul, Real.norm_of_nonneg hc, norm_toLp_abs]

private lemma norm_toLp_flSub_err_and_mag {n : ℕ} (v wExact wHat : EuclideanSpace ℝ (Fin n))
    (ρ : Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u) (hρ : ∀ i, |ρ i| ≤ u) :
    let rExact : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (v.ofLp - wExact.ofLp)
    let rHat : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (fun i ↦ FloatingPoint.flSub (v.ofLp i) (wHat.ofLp i) (ρ i))
    ‖rExact - rHat‖ ≤ ‖wExact - wHat‖ + u * (‖v‖ + ‖wHat‖) ∧ ‖rHat‖ ≤ (1 + u) * (‖v‖ + ‖wHat‖) := by
  dsimp only
  set rExact : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (v.ofLp - wExact.ofLp)
  set rHat : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i ↦ FloatingPoint.flSub (v.ofLp i) (wHat.ofLp i) (ρ i))
  have herr_pt : ∀ i : Fin n, |(rExact - rHat).ofLp i| ≤
      |(wHat - wExact).ofLp i| + u * |(v - wHat).ofLp i| := fun i ↦ by
    rw [show (rExact - rHat).ofLp i =
        (wHat.ofLp i - wExact.ofLp i) - (v.ofLp i - wHat.ofLp i) * ρ i by
      simp only [rExact, rHat, FloatingPoint.flSub_def, PiLp.sub_apply, Pi.sub_apply]; ring]
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, mul_comm _ |ρ i|]; exact mul_le_mul_of_nonneg_right (hρ i) (abs_nonneg _)
  have herr : ‖rExact - rHat‖ ≤ ‖wExact - wHat‖ + u * (‖v‖ + ‖wHat‖) := by
    have h := (norm_toLp_le_of_abs_le herr_pt).trans
      (norm_toLp_add_const_abs (wHat - wExact) (v - wHat) u hu)
    rw [norm_sub_rev wHat wExact] at h
    linarith [norm_sub_le v wHat, mul_le_mul_of_nonneg_left (norm_sub_le v wHat) hu]
  have hmag : ‖rHat‖ ≤ (1 + u) * (‖v‖ + ‖wHat‖) := by
    refine (norm_toLp_le_of_abs_le (g := fun i ↦ (1 + u) * |(v - wHat).ofLp i|) fun i ↦ ?_).trans
      (by rw [norm_toLp_const_mul (by linarith), norm_toLp_abs]
          exact mul_le_mul_of_nonneg_left (norm_sub_le v wHat) (by linarith))
    simp only [FloatingPoint.flSub_def, abs_mul, PiLp.sub_apply]; rw [mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((abs_add_le 1 (ρ i)).trans (by simpa using add_le_add_left (hρ i) 1)) (abs_nonneg _)
  exact ⟨herr, hmag⟩

private lemma norm_toLp_flMul_err_and_mag {n : ℕ} (ω ωhat : ℝ)
    (dExact dHat : EuclideanSpace ℝ (Fin n)) (ρ : Fin n → ℝ) {uω u : ℝ} (huω : 0 ≤ uω)
    (hu : 0 ≤ u) (hω : FloatingPoint.IsFloatRound uω ω ωhat) (hρ : ∀ i, |ρ i| ≤ u) :
    let sExact : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (ω • dExact.ofLp)
    let sHat : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (fun i ↦ FloatingPoint.flMul ωhat (dHat.ofLp i) (ρ i))
    ‖sExact - sHat‖ ≤ |ω| * ‖dExact - dHat‖ + |ω| * ((1 + uω) * (1 + u) - 1) * ‖dHat‖ ∧
      ‖sHat‖ ≤ |ω| * (1 + uω) * (1 + u) * ‖dHat‖ := by
  dsimp only; obtain ⟨δω, hδω, hωhat⟩ := (FloatingPoint.isFloatRound_iff _ _ _).mp hω
  set epsS : ℝ := (1 + uω) * (1 + u) - 1
  set sExact : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (ω • dExact.ofLp)
  set sHat : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i ↦ FloatingPoint.flMul ωhat (dHat.ofLp i) (ρ i))
  have hepsS_nn : 0 ≤ epsS := by dsimp [epsS]; nlinarith
  have herr_pt : ∀ i : Fin n, |(sExact - sHat).ofLp i| ≤
      |ω| * |(dExact - dHat).ofLp i| + (|ω| * epsS) * |dHat.ofLp i| := fun i ↦ by
    have hpert : |δω + ρ i + δω * ρ i| ≤ epsS := by
      have hprod : |δω| * |ρ i| ≤ uω * u := mul_le_mul hδω (hρ i) (abs_nonneg _) huω
      have htri : |δω + ρ i + δω * ρ i| ≤ |δω| + |ρ i| + |δω| * |ρ i| := by
        rw [← abs_mul]; exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      linarith [hρ i, show uω + u + uω * u = epsS by dsimp [epsS]; ring]
    rw [show (sExact - sHat).ofLp i =
        ω * (dExact.ofLp i - dHat.ofLp i) - ω * dHat.ofLp i * (δω + ρ i + δω * ρ i) by
      simp only [sExact, sHat, FloatingPoint.flMul_def, PiLp.sub_apply, Pi.smul_apply, smul_eq_mul,
        hωhat]; ring]
    have hsub : |ω * (dExact.ofLp i - dHat.ofLp i) - ω * dHat.ofLp i * (δω + ρ i + δω * ρ i)| ≤
        |ω| * |(dExact - dHat).ofLp i| + |ω| * |dHat.ofLp i| * |δω + ρ i + δω * ρ i| := by
      simpa only [abs_mul, PiLp.sub_apply] using
        abs_sub (ω * (dExact.ofLp i - dHat.ofLp i)) (ω * dHat.ofLp i * (δω + ρ i + δω * ρ i))
    have hmul : |ω| * |dHat.ofLp i| * |δω + ρ i + δω * ρ i| ≤ |ω| * epsS * |dHat.ofLp i| :=
      (mul_le_mul_of_nonneg_left hpert (mul_nonneg (abs_nonneg ω) (abs_nonneg _))).trans_eq
        (by ring)
    linarith
  have herr : ‖sExact - sHat‖ ≤ |ω| * ‖dExact - dHat‖ + |ω| * epsS * ‖dHat‖ := by
    have hvec : WithLp.toLp 2 (fun i ↦ |ω| * |(dExact - dHat).ofLp i| +
        (|ω| * epsS) * |dHat.ofLp i|) =
        |ω| • WithLp.toLp 2 (fun i ↦ |(dExact - dHat).ofLp i|) +
          (|ω| * epsS) • WithLp.toLp 2 (fun i ↦ |dHat.ofLp i|) :=
      WithLp.ofLp_injective 2 (by ext i; rfl)
    refine (norm_toLp_le_of_abs_le herr_pt).trans ?_; rw [hvec]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg (abs_nonneg _), norm_toLp_abs]
    · rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hepsS_nn), norm_toLp_abs]
  have hmag : ‖sHat‖ ≤ |ω| * (1 + uω) * (1 + u) * ‖dHat‖ := by
    refine (norm_toLp_le_of_abs_le (g := fun i ↦ (|ω| * (1 + uω) * (1 + u)) * |dHat.ofLp i|)
      fun i ↦ ?_).trans (by rw [norm_toLp_const_mul (by positivity), norm_toLp_abs])
    simp only [FloatingPoint.flMul_def, hωhat, abs_mul]
    have h1 : |1 + δω| ≤ 1 + uω := (abs_add_le 1 δω).trans (by simpa using add_le_add_left hδω 1)
    have h2 : |1 + ρ i| ≤ 1 + u :=
      (abs_add_le 1 (ρ i)).trans (by simpa using add_le_add_left (hρ i) 1)
    calc |ω| * |1 + δω| * |dHat.ofLp i| * |1 + ρ i|
        = |ω| * |1 + δω| * |1 + ρ i| * |dHat.ofLp i| := by ring
      _ ≤ |ω| * (1 + uω) * (1 + u) * |dHat.ofLp i| := by gcongr
  exact ⟨herr, hmag⟩

private lemma norm_toLp_flAdd_err {n : ℕ} (z sExact sHat : EuclideanSpace ℝ (Fin n))
    (ρ : Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u) (hρ : ∀ i, |ρ i| ≤ u) :
    let zExact : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (z.ofLp + sExact.ofLp)
    let zHat : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (fun i ↦ FloatingPoint.flAdd (z.ofLp i) (sHat.ofLp i) (ρ i))
    ‖zExact - zHat‖ ≤ ‖sExact - sHat‖ + u * (‖z‖ + ‖sHat‖) := by
  dsimp only; set zExact : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (z.ofLp + sExact.ofLp)
  set zHat : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i ↦ FloatingPoint.flAdd (z.ofLp i) (sHat.ofLp i) (ρ i))
  have hpt : ∀ i : Fin n, |(zExact - zHat).ofLp i| ≤
      |(sExact - sHat).ofLp i| + u * |(z + sHat).ofLp i| := fun i ↦ by
    rw [show (zExact - zHat).ofLp i =
        (sExact.ofLp i - sHat.ofLp i) - (z.ofLp i + sHat.ofLp i) * ρ i by
      simp only [zExact, zHat, FloatingPoint.flAdd_def, PiLp.sub_apply, Pi.add_apply]; ring]
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, mul_comm _ |ρ i|]; exact mul_le_mul_of_nonneg_right (hρ i) (abs_nonneg _)
  have h := (norm_toLp_le_of_abs_le hpt).trans
    (norm_toLp_add_const_abs (sExact - sHat) (z + sHat) u hu)
  linarith [mul_le_mul_of_nonneg_left (norm_add_le z sHat) hu]

/-- **Normwise forward rounding error bound for one preconditioned Richardson step**:
explicit bound in terms of storage roundoffs `uA, uM`, weight roundoff `uω`, and arithmetic
roundoff `u`. -/
theorem norm_toLp_precondRichardsonExact_sub_flPrecondRichardsonStep_le {n : ℕ}
    (A Ahat M Mhat : Matrix (Fin n) (Fin n) ℝ) (ω ωhat : ℝ) (v z : EuclideanSpace ℝ (Fin n))
    (δA ηA δM ηM : Fin n → Fin n → ℝ) (ρr ρs ρz : Fin n → ℝ) {uA uM uω u : ℝ}
    (huA : 0 ≤ uA) (huM : 0 ≤ uM) (huω : 0 ≤ uω) (hu : 0 ≤ u)
    (hA : ∀ i j, FloatingPoint.IsFloatRound uA (A i j) (Ahat i j))
    (hM : ∀ i j, FloatingPoint.IsFloatRound uM (M i j) (Mhat i j))
    (hω : FloatingPoint.IsFloatRound uω ω ωhat)
    (hδA : ∀ i j, |δA i j| ≤ u) (hηA : ∀ i j, |ηA i j| ≤ u) (hρr : ∀ i, |ρr i| ≤ u)
    (hδM : ∀ i j, |δM i j| ≤ u) (hηM : ∀ i j, |ηM i j| ≤ u)
    (hρs : ∀ i, |ρs i| ≤ u) (hρz : ∀ i, |ρz i| ≤ u) :
    ‖WithLp.toLp 2 (precondRichardsonExact A M ω v.ofLp z.ofLp) -
        WithLp.toLp 2
          (flPrecondRichardsonStep Ahat Mhat ωhat v.ofLp z.ofLp δA ηA δM ηM ρr ρs ρz)‖ ≤
      u * ‖z‖ +
        ((1 + uω) * (1 + u) ^ 3 * (1 + uM) * (1 + u) ^ n - 1) *
          (|ω| * ‖Matrix.entryAbs M‖ * ‖v‖) +
        ((1 + uω) * (1 + u) ^ 3 * (1 + uM) * (1 + uA) * (1 + u) ^ (2 * n) - 1) *
          (|ω| * ‖Matrix.entryAbs M‖ * ‖Matrix.entryAbs A‖ * ‖z‖) := by
  let AzExact := WithLp.toLp 2 (A *ᵥ z.ofLp)
  let AzHat := WithLp.toLp 2 (mixedSpmvDot Ahat z.ofLp δA ηA)
  let rExact := WithLp.toLp 2 (v.ofLp - AzExact.ofLp)
  let rHat := WithLp.toLp 2 (fun i ↦ FloatingPoint.flSub (v.ofLp i) (AzHat.ofLp i) (ρr i))
  let dExact := WithLp.toLp 2 (M *ᵥ rExact.ofLp)
  let dHat := WithLp.toLp 2 (mixedSpmvDot Mhat rHat.ofLp δM ηM)
  let sExact := WithLp.toLp 2 (ω • dExact.ofLp)
  let sHat := WithLp.toLp 2 (fun i ↦ FloatingPoint.flMul ωhat (dHat.ofLp i) (ρs i))
  set epsA := mixedSpmvErrorCoeff uA u n; set epsM := mixedSpmvErrorCoeff uM u n
  have h1epsA : 1 + epsA = (1 + uA) * (1 + u) ^ n := one_add_mixedSpmvErrorCoeff uA u n
  have h1epsM : 1 + epsM = (1 + uM) * (1 + u) ^ n := one_add_mixedSpmvErrorCoeff uM u n
  have hAz_err : ‖AzExact - AzHat‖ ≤ epsA * ‖Matrix.entryAbs A‖ * ‖z‖ := by
    simpa [AzExact, AzHat, epsA, mixedSpmvErrorCoeff_def] using
      norm_toLp_mulVec_sub_mixedSpmvDot_le A Ahat z δA ηA hA hδA hηA
  have hAz_mag : ‖AzHat‖ ≤ (1 + epsA) * ‖Matrix.entryAbs A‖ * ‖z‖ := by
    simpa [AzHat, h1epsA] using norm_toLp_mixedSpmvDot_le A Ahat z δA ηA huA hu hA hδA hηA
  obtain ⟨hr_err0, hr_mag0⟩ := norm_toLp_flSub_err_and_mag v AzExact AzHat ρr hu hρr
  have hr_err : ‖rExact - rHat‖ ≤
      u * ‖v‖ + (epsA + u * (1 + epsA)) * ‖Matrix.entryAbs A‖ * ‖z‖ := by nlinarith
  have hr_mag : ‖rHat‖ ≤
      (1 + u) * ‖v‖ + (1 + u) * (1 + epsA) * ‖Matrix.entryAbs A‖ * ‖z‖ := by nlinarith
  have hd_split : dExact - dHat = WithLp.toLp 2 (M *ᵥ (rExact - rHat).ofLp) +
      WithLp.toLp 2 (M *ᵥ rHat.ofLp - mixedSpmvDot Mhat rHat.ofLp δM ηM) := by
    apply WithLp.ofLp_injective 2; ext i; simp [dExact, dHat, Matrix.mulVec_sub]
  have hd_t1 :
      ‖WithLp.toLp 2 (M *ᵥ (rExact - rHat).ofLp)‖ ≤ ‖Matrix.entryAbs M‖ * ‖rExact - rHat‖ :=
    (M.l2_opNorm_mulVec (rExact - rHat)).trans
      (mul_le_mul_of_nonneg_right (l2_opNorm_le_l2_opNorm_entryAbs M) (norm_nonneg _))
  have hd_t2 : ‖WithLp.toLp 2 (M *ᵥ rHat.ofLp - mixedSpmvDot Mhat rHat.ofLp δM ηM)‖ ≤
      epsM * ‖Matrix.entryAbs M‖ * ‖rHat‖ := by
    simpa [epsM, mixedSpmvErrorCoeff_def] using
      norm_toLp_mulVec_sub_mixedSpmvDot_le M Mhat rHat δM ηM hM hδM hηM
  have hepsM_nn : 0 ≤ epsM := mixedSpmvErrorCoeff_nonneg huM hu n
  have hM_nn : 0 ≤ ‖Matrix.entryAbs M‖ := norm_nonneg _
  have hd_err : ‖dExact - dHat‖ ≤ ((1 + u) * (1 + epsM) - 1) * (‖Matrix.entryAbs M‖ * ‖v‖) +
      ((1 + u) * (1 + epsM) * (1 + epsA) - 1) *
        (‖Matrix.entryAbs M‖ * ‖Matrix.entryAbs A‖ * ‖z‖) := by
    have hsum : ‖dExact - dHat‖ ≤ ‖WithLp.toLp 2 (M *ᵥ (rExact - rHat).ofLp)‖ +
        ‖WithLp.toLp 2 (M *ᵥ rHat.ofLp - mixedSpmvDot Mhat rHat.ofLp δM ηM)‖ := by
      rw [hd_split]; exact norm_add_le _ _
    linarith [hsum, hd_t1, hd_t2, mul_le_mul_of_nonneg_left hr_err hM_nn,
      mul_le_mul_of_nonneg_left hr_mag (mul_nonneg hepsM_nn hM_nn)]
  have hd_mag : ‖dHat‖ ≤ (1 + u) * (1 + epsM) * (‖Matrix.entryAbs M‖ * ‖v‖) +
      (1 + u) * (1 + epsM) * (1 + epsA) * (‖Matrix.entryAbs M‖ * ‖Matrix.entryAbs A‖ * ‖z‖) := by
    have hm : ‖dHat‖ ≤ (1 + epsM) * ‖Matrix.entryAbs M‖ * ‖rHat‖ := by
      simpa [dHat, h1epsM] using norm_toLp_mixedSpmvDot_le M Mhat rHat δM ηM huM hu hM hδM hηM
    have h1epsM_nn : 0 ≤ 1 + epsM := by rw [h1epsM]; positivity
    linarith [mul_le_mul_of_nonneg_left hr_mag (mul_nonneg h1epsM_nn hM_nn)]
  obtain ⟨hs_err0, hs_mag0⟩ := norm_toLp_flMul_err_and_mag ω ωhat dExact dHat ρs huω hu hω hρs
  have hepsS_nn : 0 ≤ (1 + uω) * (1 + u) - 1 := by nlinarith
  have hs_err : ‖sExact - sHat‖ ≤
      ((1 + uω) * (1 + u) ^ 2 * (1 + epsM) - 1) * (|ω| * ‖Matrix.entryAbs M‖ * ‖v‖) +
      ((1 + uω) * (1 + u) ^ 2 * (1 + epsM) * (1 + epsA) - 1) *
        (|ω| * ‖Matrix.entryAbs M‖ * ‖Matrix.entryAbs A‖ * ‖z‖) := by
    have hb1 := mul_le_mul_of_nonneg_left hd_err (abs_nonneg ω)
    have hb2 := mul_le_mul_of_nonneg_left hd_mag (mul_nonneg (abs_nonneg ω) hepsS_nn); nlinarith
  have hs_mag : ‖sHat‖ ≤
      (1 + uω) * (1 + u) ^ 2 * (1 + epsM) * (|ω| * ‖Matrix.entryAbs M‖ * ‖v‖) +
      (1 + uω) * (1 + u) ^ 2 * (1 + epsM) * (1 + epsA) *
        (|ω| * ‖Matrix.entryAbs M‖ * ‖Matrix.entryAbs A‖ * ‖z‖) := by
    have hb := mul_le_mul_of_nonneg_left hd_mag (by positivity : 0 ≤ |ω| * (1 + uω) * (1 + u))
    nlinarith
  have hz_err := norm_toLp_flAdd_err z sExact sHat ρz hu hρz
  have hcombine : ‖WithLp.toLp 2 (z.ofLp + sExact.ofLp) -
      WithLp.toLp 2 (fun i ↦ FloatingPoint.flAdd (z.ofLp i) (sHat.ofLp i) (ρz i))‖ ≤
      u * ‖z‖ + ((1 + uω) * (1 + u) ^ 3 * (1 + epsM) - 1) * (|ω| * ‖Matrix.entryAbs M‖ * ‖v‖) +
        ((1 + uω) * (1 + u) ^ 3 * (1 + epsM) * (1 + epsA) - 1) *
          (|ω| * ‖Matrix.entryAbs M‖ * ‖Matrix.entryAbs A‖ * ‖z‖) := by
    linarith [mul_le_mul_of_nonneg_left hs_mag hu]
  rw [show (1 + uω) * (1 + u) ^ 3 * (1 + epsM) - 1 =
      (1 + uω) * (1 + u) ^ 3 * (1 + uM) * (1 + u) ^ n - 1 by rw [h1epsM]; ring,
    show (1 + uω) * (1 + u) ^ 3 * (1 + epsM) * (1 + epsA) - 1 =
      (1 + uω) * (1 + u) ^ 3 * (1 + uM) * (1 + uA) * (1 + u) ^ (2 * n) - 1 by
      rw [h1epsM, h1epsA, two_mul, pow_add]; ring] at hcombine
  simpa only [sExact, dExact, rExact, AzExact, sHat, dHat, rHat, AzHat, precondRichardsonExact_def,
    flPrecondRichardsonStep_def, WithLp.toLp_ofLp] using hcombine

/-- **Innermost `fp16` Richardson forward rounding bound (with `fp32` adaptive weight)**. -/
theorem norm_toLp_precondRichardsonExact_sub_flPrecondRichardsonStep_fp16_fp32_le {n : ℕ}
    (A Ahat M Mhat : Matrix (Fin n) (Fin n) ℝ) (ω ωhat : ℝ) (v z : EuclideanSpace ℝ (Fin n))
    (δA ηA δM ηM : Fin n → Fin n → ℝ) (ρr ρs ρz : Fin n → ℝ)
    (hA : ∀ i j, FloatingPoint.IsFloatRound binary16UnitRoundoff (A i j) (Ahat i j))
    (hM : ∀ i j, FloatingPoint.IsFloatRound binary16UnitRoundoff (M i j) (Mhat i j))
    (hω : FloatingPoint.IsFloatRound binary32UnitRoundoff ω ωhat)
    (hδA : ∀ i j, |δA i j| ≤ binary16UnitRoundoff) (hηA : ∀ i j, |ηA i j| ≤ binary16UnitRoundoff)
    (hρr : ∀ i, |ρr i| ≤ binary16UnitRoundoff) (hδM : ∀ i j, |δM i j| ≤ binary16UnitRoundoff)
    (hηM : ∀ i j, |ηM i j| ≤ binary16UnitRoundoff) (hρs : ∀ i, |ρs i| ≤ binary16UnitRoundoff)
    (hρz : ∀ i, |ρz i| ≤ binary16UnitRoundoff) :
    ‖WithLp.toLp 2 (precondRichardsonExact A M ω v.ofLp z.ofLp) -
        WithLp.toLp 2
          (flPrecondRichardsonStep Ahat Mhat ωhat v.ofLp z.ofLp δA ηA δM ηM ρr ρs ρz)‖ ≤
      binary16UnitRoundoff * ‖z‖ +
        ((1 + binary32UnitRoundoff) * (1 + binary16UnitRoundoff) ^ (n + 4) - 1) *
          (|ω| * ‖Matrix.entryAbs M‖ * ‖v‖) +
        ((1 + binary32UnitRoundoff) * (1 + binary16UnitRoundoff) ^ (2 * n + 5) - 1) *
          (|ω| * ‖Matrix.entryAbs M‖ * ‖Matrix.entryAbs A‖ * ‖z‖) := by
  have hgen := norm_toLp_precondRichardsonExact_sub_flPrecondRichardsonStep_le A Ahat M Mhat ω ωhat
    v z δA ηA δM ηM ρr ρs ρz binary16UnitRoundoff_pos.le binary16UnitRoundoff_pos.le
    binary32UnitRoundoff_pos.le binary16UnitRoundoff_pos.le hA hM hω hδA hηA hρr hδM hηM hρs hρz
  rwa [show (1 + binary32UnitRoundoff) * (1 + binary16UnitRoundoff) ^ 3 *
      (1 + binary16UnitRoundoff) * (1 + binary16UnitRoundoff) ^ n - 1 =
      (1 + binary32UnitRoundoff) * (1 + binary16UnitRoundoff) ^ (n + 4) - 1 by
      rw [show n + 4 = 3 + 1 + n by omega, pow_add, pow_add, pow_one]; ring,
    show (1 + binary32UnitRoundoff) * (1 + binary16UnitRoundoff) ^ 3 *
      (1 + binary16UnitRoundoff) * (1 + binary16UnitRoundoff) *
        (1 + binary16UnitRoundoff) ^ (2 * n) - 1 =
      (1 + binary32UnitRoundoff) * (1 + binary16UnitRoundoff) ^ (2 * n + 5) - 1 by
      rw [show 2 * n + 5 = 3 + 1 + 1 + 2 * n by omega, pow_add, pow_add, pow_add, pow_one]; ring]
    at hgen

/-- **Explicit linear-plus-remainder `u16 + u32` bound for innermost `fp16` Richardson**. -/
theorem norm_toLp_precondRichardsonExact_sub_flPrecondRichardsonStep_fp16_fp32_linear_le {n : ℕ}
    (A Ahat M Mhat : Matrix (Fin n) (Fin n) ℝ) (ω ωhat : ℝ) (v z : EuclideanSpace ℝ (Fin n))
    (δA ηA δM ηM : Fin n → Fin n → ℝ) (ρr ρs ρz : Fin n → ℝ)
    (hA : ∀ i j, FloatingPoint.IsFloatRound binary16UnitRoundoff (A i j) (Ahat i j))
    (hM : ∀ i j, FloatingPoint.IsFloatRound binary16UnitRoundoff (M i j) (Mhat i j))
    (hω : FloatingPoint.IsFloatRound binary32UnitRoundoff ω ωhat)
    (hδA : ∀ i j, |δA i j| ≤ binary16UnitRoundoff) (hηA : ∀ i j, |ηA i j| ≤ binary16UnitRoundoff)
    (hρr : ∀ i, |ρr i| ≤ binary16UnitRoundoff) (hδM : ∀ i j, |δM i j| ≤ binary16UnitRoundoff)
    (hηM : ∀ i j, |ηM i j| ≤ binary16UnitRoundoff) (hρs : ∀ i, |ρs i| ≤ binary16UnitRoundoff)
    (hρz : ∀ i, |ρz i| ≤ binary16UnitRoundoff) :
    ‖WithLp.toLp 2 (precondRichardsonExact A M ω v.ofLp z.ofLp) -
        WithLp.toLp 2
          (flPrecondRichardsonStep Ahat Mhat ωhat v.ofLp z.ofLp δA ηA δM ηM ρr ρs ρz)‖ ≤
      (((2 * n + 5 : ℕ) : ℝ) * binary16UnitRoundoff +
          FloatingPoint.binomQuadRem (2 * n + 5) binary16UnitRoundoff +
          (1 + binary16UnitRoundoff) ^ (2 * n + 5) * binary32UnitRoundoff) *
        (‖z‖ + |ω| * ‖Matrix.entryAbs M‖ * (‖v‖ + ‖Matrix.entryAbs A‖ * ‖z‖)) := by
  have hmain := norm_toLp_precondRichardsonExact_sub_flPrecondRichardsonStep_fp16_fp32_le
    A Ahat M Mhat ω ωhat v z δA ηA δM ηM ρr ρs ρz hA hM hω hδA hηA hρr hδM hηM hρs hρz
  set u16 := binary16UnitRoundoff; set u32 := binary32UnitRoundoff
  set C := (1 + u32) * (1 + u16) ^ (2 * n + 5) - 1
  have hu16 := binary16UnitRoundoff_pos.le; have hu32 := binary32UnitRoundoff_pos.le
  have hc0 : u16 ≤ C := by
    have hpow : 1 + u16 ≤ (1 + u16) ^ (2 * n + 5) := by
      simpa using pow_le_pow_right₀ (by linarith) (show 1 ≤ 2 * n + 5 by omega)
    dsimp [C]; nlinarith [pow_nonneg (by linarith : 0 ≤ 1 + u16) (2 * n + 5)]
  have hc1 : (1 + u32) * (1 + u16) ^ (n + 4) - 1 ≤ C := by
    have hpow : (1 + u16) ^ (n + 4) ≤ (1 + u16) ^ (2 * n + 5) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    dsimp [C]; nlinarith
  rw [← show C = ((2 * n + 5 : ℕ) : ℝ) * u16 + FloatingPoint.binomQuadRem (2 * n + 5) u16 +
      (1 + u16) ^ (2 * n + 5) * u32 by
      dsimp [C]; rw [← FloatingPoint.one_add_pow_sub_one_eq_add_binomQuadRem]; ring]
  linarith [mul_le_mul_of_nonneg_right hc0 (norm_nonneg z),
    mul_le_mul_of_nonneg_right hc1 (by positivity : 0 ≤ |ω| * ‖Matrix.entryAbs M‖ * ‖v‖)]

/-- Concrete `rnBinade` instantiation of the innermost `fp16` Richardson forward error bound. -/
theorem norm_toLp_precondRichardsonExact_sub_flPrecondRichardsonStep_rnBinade_le {n : ℕ}
    (A M : Matrix (Fin n) (Fin n) ℝ) (ω : ℝ) (v z : EuclideanSpace ℝ (Fin n))
    (δA ηA δM ηM : Fin n → Fin n → ℝ) (ρr ρs ρz : Fin n → ℝ)
    (hδA : ∀ i j, |δA i j| ≤ binary16UnitRoundoff) (hηA : ∀ i j, |ηA i j| ≤ binary16UnitRoundoff)
    (hρr : ∀ i, |ρr i| ≤ binary16UnitRoundoff) (hδM : ∀ i j, |δM i j| ≤ binary16UnitRoundoff)
    (hηM : ∀ i j, |ηM i j| ≤ binary16UnitRoundoff) (hρs : ∀ i, |ρs i| ≤ binary16UnitRoundoff)
    (hρz : ∀ i, |ρz i| ≤ binary16UnitRoundoff) :
    let Ahat : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun i j ↦ FloatingPoint.rnBinade binary16Precision (A i j)
    let Mhat : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun i j ↦ FloatingPoint.rnBinade binary16Precision (M i j)
    let ωhat : ℝ := FloatingPoint.rnBinade binary32Precision ω
    ‖WithLp.toLp 2 (precondRichardsonExact A M ω v.ofLp z.ofLp) -
        WithLp.toLp 2
          (flPrecondRichardsonStep Ahat Mhat ωhat v.ofLp z.ofLp δA ηA δM ηM ρr ρs ρz)‖ ≤
      (((2 * n + 5 : ℕ) : ℝ) * binary16UnitRoundoff +
          FloatingPoint.binomQuadRem (2 * n + 5) binary16UnitRoundoff +
          (1 + binary16UnitRoundoff) ^ (2 * n + 5) * binary32UnitRoundoff) *
        (‖z‖ + |ω| * ‖Matrix.entryAbs M‖ * (‖v‖ + ‖Matrix.entryAbs A‖ * ‖z‖)) := by
  dsimp only
  refine norm_toLp_precondRichardsonExact_sub_flPrecondRichardsonStep_fp16_fp32_linear_le
    A _ M _ ω _ v z δA ηA δM ηM ρr ρs ρz (fun i j ↦ ?_) (fun i j ↦ ?_) ?_
    hδA hηA hρr hδM hηM hρs hρz
  · rw [Matrix.of_apply, binary16UnitRoundoff_def, binary16Precision_def]; exact
      FloatingPoint.isFloatRound_rnBinade 11 (A i j)
  · rw [Matrix.of_apply, binary16UnitRoundoff_def, binary16Precision_def]; exact
      FloatingPoint.isFloatRound_rnBinade 11 (M i j)
  · rw [binary32UnitRoundoff_def, binary32Precision_def]; exact
      FloatingPoint.isFloatRound_rnBinade 24 ω

end L2Richardson
end RichardsonError

end Papers.arxiv_2505_20719
