module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sawan Bhattacharyya, Turbasu Chatterjee,
   Pankaj Agrawal, Prasenjit Deb, "Modified security analysis of device-independent quantum key
   distribution with random key basis", arXiv:2508.12938 (v1), https://arxiv.org/abs/2508.12938.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Strong
public import Papers.arxiv_2508_12938.PinskerFrobenius

import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Regularized Frobenius Objective: Fréchet Calculus, Compactness, and Gradient Lipschitzness

Appendix Section 6 (`Lemmas 4–7`, `eqn5.32`, `eqn1401`, and `lines 1393–1469`) of
`arXiv:2508.12938v1`: explicit Hilbert–Schmidt gradient `∇_ρ n`, quadratic Taylor identity,
joint `C^∞` smoothness, `μ`-strong convexity, compactness/convexity of density-matrix slices,
and angle-Lipschitz continuity of the pinching gradient and objective.
-/

public section
noncomputable section
open scoped ComplexOrder InnerProductSpace Kronecker Matrix Topology
namespace Papers.arxiv_2508_12938

/-! ### 1. Lemmas 4–5: Explicit Gradient (`eqn5.32`), Smoothness, and Strong Convexity -/
section FrobeniusCalculus
open scoped Matrix.Norms.Frobenius
variable {𝕜 dA dB : Type*} [RCLike 𝕜] [Fintype dA] [Fintype dB] [DecidableEq dB]

/-- Explicit Hilbert–Schmidt gradient `∇_ρ n` of `frobPinchingObj` (`eqn5.32`). -/
def frobPinchingGrad (lam mu : ℝ) (P0 P1 : Fin 2 → Matrix dA dA 𝕜)
    (ρ : Matrix (dA × dB) (dA × dB) 𝕜) : Matrix (dA × dB) (dA × dB) 𝕜 :=
  (2 * lam) • (ρ - pinchingChannel (bipartitePinchingProj P0) ρ) +
    (2 * (1 - lam)) • (ρ - pinchingChannel (bipartitePinchingProj P1) ρ) + mu • ρ
theorem frobPinchingGrad_def (lam mu : ℝ) (P0 P1 : Fin 2 → Matrix dA dA 𝕜)
    (ρ : Matrix (dA × dB) (dA × dB) 𝕜) : frobPinchingGrad lam mu P0 P1 ρ =
      (2 * lam) • (ρ - pinchingChannel (bipartitePinchingProj P0) ρ) +
        (2 * (1 - lam)) • (ρ - pinchingChannel (bipartitePinchingProj P1) ρ) + mu • ρ := by rfl
theorem frobPinchingObj_nonneg {lam mu : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hmu : 0 ≤ mu)
    (P0 P1 : Fin 2 → Matrix dA dA 𝕜) (ρ : Matrix (dA × dB) (dA × dB) 𝕜) :
    0 ≤ frobPinchingObj lam mu P0 P1 ρ := by
  rw [frobPinchingObj_def]
  exact add_nonneg (add_nonneg (mul_nonneg h0 (sq_nonneg _))
    (mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg _))) (mul_nonneg (by positivity) (sq_nonneg _))
private lemma re_frob_inner_real_smul_left {m n : Type*} [Fintype m] [Fintype n] (r : ℝ)
    (A B : Matrix m n 𝕜) : RCLike.re ⟪r • A, B⟫_𝕜 = r * RCLike.re ⟪A, B⟫_𝕜 := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), Matrix.frobenius_inner_smul_left,
    RCLike.conj_ofReal, ← RCLike.real_smul_eq_coe_mul, RCLike.smul_re]
private lemma re_frob_inner_real_smul_right {m n : Type*} [Fintype m] [Fintype n] (r : ℝ)
    (A B : Matrix m n 𝕜) : RCLike.re ⟪A, r • B⟫_𝕜 = r * RCLike.re ⟪A, B⟫_𝕜 := by
  rw [← inner_conj_symm, RCLike.conj_re, re_frob_inner_real_smul_left, ← inner_conj_symm,
    RCLike.conj_re]
private lemma norm_add_sq_frob {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n 𝕜) :
    ‖A + B‖ ^ 2 = ‖A‖ ^ 2 + 2 * RCLike.re ⟪A, B⟫_𝕜 + ‖B‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := 𝕜) (A + B), norm_sq_eq_re_inner (𝕜 := 𝕜) A,
    norm_sq_eq_re_inner (𝕜 := 𝕜) B, inner_add_left, inner_add_right, inner_add_right, map_add,
    map_add, map_add, show RCLike.re ⟪B, A⟫_𝕜 = RCLike.re ⟪A, B⟫_𝕜 by
      rw [← inner_conj_symm, RCLike.conj_re]]; ring
private lemma re_frob_inner_sub_pinching_idemp [DecidableEq dA] {P : Fin 2 → Matrix dA dA 𝕜}
    (hP : IsBinaryProjMeas P) (ρ₁ ρ₂ : Matrix (dA × dB) (dA × dB) 𝕜) :
    let T := fun X : Matrix (dA × dB) (dA × dB) 𝕜 ↦
      X - pinchingChannel (bipartitePinchingProj P) X
    ‖T ρ₁‖ ^ 2 = ‖T ρ₂‖ ^ 2 + 2 * RCLike.re ⟪T ρ₂, ρ₁ - ρ₂⟫_𝕜 + ‖T (ρ₁ - ρ₂)‖ ^ 2 := by
  intro T; have hT_sub : T ρ₁ = T ρ₂ + T (ρ₁ - ρ₂) := by dsimp [T]; rw [pinchingChannel_sub]; abel
  have hT_self : T (T ρ₂) = T ρ₂ := by
    dsimp [T]; rw [pinchingChannel_sub, pinchingChannel_pinchingChannel
      (mul_bipartitePinchingProj (dB := dB) hP.orth) ρ₂, sub_self, sub_zero]
  have hT_adj : ⟪T ρ₂, T (ρ₁ - ρ₂)⟫_𝕜 = ⟪T ρ₂, ρ₁ - ρ₂⟫_𝕜 := by
    dsimp [T]; rw [inner_sub_right, frobenius_inner_pinchingChannel_left
      (isHermitian_bipartitePinchingProj (dB := dB) hP.isHermitian), ← inner_sub_left]
    exact congrArg (⟪·, ρ₁ - ρ₂⟫_𝕜) hT_self
  rw [hT_sub, norm_add_sq_frob, hT_adj]
/-- Exact quadratic Taylor identity for `frobPinchingObj` at arbitrary `ρ₁, ρ₂`. -/
theorem frobPinchingObj_eq_taylor [DecidableEq dA] (lam mu : ℝ)
    {P0 P1 : Fin 2 → Matrix dA dA 𝕜} (hP0 : IsBinaryProjMeas P0) (hP1 : IsBinaryProjMeas P1)
    (ρ₁ ρ₂ : Matrix (dA × dB) (dA × dB) 𝕜) :
    frobPinchingObj lam mu P0 P1 ρ₁ = frobPinchingObj lam mu P0 P1 ρ₂ +
      RCLike.re ⟪frobPinchingGrad lam mu P0 P1 ρ₂, ρ₁ - ρ₂⟫_𝕜 +
      frobPinchingObj lam mu P0 P1 (ρ₁ - ρ₂) := by
  have h2 : ‖ρ₁‖ ^ 2 = ‖ρ₂‖ ^ 2 + 2 * RCLike.re ⟪ρ₂, ρ₁ - ρ₂⟫_𝕜 + ‖ρ₁ - ρ₂‖ ^ 2 := by
    simpa only [add_sub_cancel] using norm_add_sq_frob ρ₂ (ρ₁ - ρ₂)
  have hgrad : RCLike.re ⟪frobPinchingGrad lam mu P0 P1 ρ₂, ρ₁ - ρ₂⟫_𝕜 =
      (2 * lam) * RCLike.re ⟪ρ₂ - pinchingChannel (bipartitePinchingProj P0) ρ₂, ρ₁ - ρ₂⟫_𝕜 +
        (2 * (1 - lam)) * RCLike.re ⟪ρ₂ - pinchingChannel (bipartitePinchingProj P1) ρ₂,
          ρ₁ - ρ₂⟫_𝕜 + mu * RCLike.re ⟪ρ₂, ρ₁ - ρ₂⟫_𝕜 := by
    rw [frobPinchingGrad_def, inner_add_left, inner_add_left, map_add, map_add,
      re_frob_inner_real_smul_left, re_frob_inner_real_smul_left, re_frob_inner_real_smul_left]
  rw [frobPinchingObj_def, frobPinchingObj_def, frobPinchingObj_def,
    re_frob_inner_sub_pinching_idemp hP0 ρ₁ ρ₂, re_frob_inner_sub_pinching_idemp hP1 ρ₁ ρ₂,
    h2, hgrad]; ring
/-- Continuous `ℝ`-linear functional `H ↦ Re ⟪frobPinchingGrad lam mu P0 P1 ρ, H⟫_𝕜`. -/
def frobPinchingGradCLM (lam mu : ℝ) (P0 P1 : Fin 2 → Matrix dA dA 𝕜)
    (ρ : Matrix (dA × dB) (dA × dB) 𝕜) : Matrix (dA × dB) (dA × dB) 𝕜 →L[ℝ] ℝ :=
  let G := frobPinchingGrad lam mu P0 P1 ρ
  LinearMap.mkContinuous
    { toFun := fun H ↦ RCLike.re ⟪G, H⟫_𝕜, map_add' := fun _ _ ↦ by rw [inner_add_right, map_add]
      map_smul' := fun r H ↦ by
        rw [RingHom.id_apply, smul_eq_mul]; exact re_frob_inner_real_smul_right r G H }
    ‖G‖ fun H ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, abs_le]
      have hn := (RCLike.re_le_norm (-⟪G, H⟫_𝕜)).trans
        ((norm_neg ⟪G, H⟫_𝕜).le.trans (norm_inner_le_norm G H))
      rw [map_neg] at hn
      exact ⟨by linarith, (RCLike.re_le_norm ⟪G, H⟫_𝕜).trans (norm_inner_le_norm G H)⟩
@[simp] theorem frobPinchingGradCLM_apply (lam mu : ℝ) (P0 P1 : Fin 2 → Matrix dA dA 𝕜)
    (ρ H : Matrix (dA × dB) (dA × dB) 𝕜) :
    frobPinchingGradCLM lam mu P0 P1 ρ H = RCLike.re ⟪frobPinchingGrad lam mu P0 P1 ρ, H⟫_𝕜 := by
  rfl
private lemma norm_sub_pinchingChannel_sq_le (P : Fin 2 → Matrix dA dA 𝕜)
    (H : Matrix (dA × dB) (dA × dB) 𝕜) : ‖H - pinchingChannel (bipartitePinchingProj P) H‖ ^ 2 ≤
      (1 + ∑ i : Fin 2, ‖bipartitePinchingProj (dB := dB) P i‖ ^ 2) ^ 2 * ‖H‖ ^ 2 := by
  have hlin : ‖pinchingChannel (bipartitePinchingProj P) H‖ ≤
      (∑ i : Fin 2, ‖bipartitePinchingProj (dB := dB) P i‖ ^ 2) * ‖H‖ := by
    rw [pinchingChannel_def, Finset.sum_mul]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro i _; exact ((Matrix.frobenius_norm_mul (bipartitePinchingProj (dB := dB) P i * H)
      _).trans (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ H)
      (norm_nonneg _))).trans_eq (by ring)
  have htri : ‖H - pinchingChannel (bipartitePinchingProj P) H‖ ≤
      (1 + ∑ i : Fin 2, ‖bipartitePinchingProj (dB := dB) P i‖ ^ 2) * ‖H‖ :=
    (norm_sub_le _ _).trans (by linarith)
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) htri 2
/-- **Lemma 4 (Fréchet derivative, `eqn5.32`)**. -/
theorem lemma4_hasFDerivAt_frobPinchingObj [DecidableEq dA] (lam mu : ℝ)
    {P0 P1 : Fin 2 → Matrix dA dA 𝕜} (hP0 : IsBinaryProjMeas P0) (hP1 : IsBinaryProjMeas P1)
    (ρ : Matrix (dA × dB) (dA × dB) 𝕜) :
    HasFDerivAt (frobPinchingObj lam mu P0 P1) (frobPinchingGradCLM lam mu P0 P1 ρ) ρ := by
  refine hasFDerivAt_iff_isLittleO.mpr (Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_)
  let C : ℝ := |lam| * (1 + ∑ i : Fin 2, ‖bipartitePinchingProj (dB := dB) P0 i‖ ^ 2) ^ 2 +
    |1 - lam| * (1 + ∑ i : Fin 2, ‖bipartitePinchingProj (dB := dB) P1 i‖ ^ 2) ^ 2 + |mu / 2|
  refine Metric.eventually_nhds_iff.mpr ⟨ε / (C + 1), by positivity, fun x hx ↦ ?_⟩
  rw [dist_eq_norm] at hx; have ht := frobPinchingObj_eq_taylor lam mu hP0 hP1 x ρ
  change ‖frobPinchingObj lam mu P0 P1 x - frobPinchingObj lam mu P0 P1 ρ -
      RCLike.re ⟪frobPinchingGrad lam mu P0 P1 ρ, x - ρ⟫_𝕜‖ ≤ ε * ‖x - ρ‖
  rw [show frobPinchingObj lam mu P0 P1 x - frobPinchingObj lam mu P0 P1 ρ -
      RCLike.re ⟪frobPinchingGrad lam mu P0 P1 ρ, x - ρ⟫_𝕜 =
      frobPinchingObj lam mu P0 P1 (x - ρ) by linarith, Real.norm_eq_abs]
  have h0' := norm_sub_pinchingChannel_sq_le P0 (x - ρ)
  have h1' := norm_sub_pinchingChannel_sq_le P1 (x - ρ)
  have ha1 := abs_add_le (lam * ‖(x - ρ) - pinchingChannel (bipartitePinchingProj P0) (x - ρ)‖ ^ 2
    + (1 - lam) * ‖(x - ρ) - pinchingChannel (bipartitePinchingProj P1) (x - ρ)‖ ^ 2)
    ((mu / 2) * ‖x - ρ‖ ^ 2)
  have ha2 := abs_add_le (lam * ‖(x - ρ) - pinchingChannel (bipartitePinchingProj P0) (x - ρ)‖ ^ 2)
    ((1 - lam) * ‖(x - ρ) - pinchingChannel (bipartitePinchingProj P1) (x - ρ)‖ ^ 2)
  simp only [abs_mul, abs_sq] at ha1 ha2
  have hbd : |frobPinchingObj lam mu P0 P1 (x - ρ)| ≤ C * ‖x - ρ‖ ^ 2 := by
    rw [frobPinchingObj_def]; dsimp [C]; nlinarith [abs_nonneg lam, abs_nonneg (1 - lam)]
  have hCε : C * ‖x - ρ‖ ≤ ε := (mul_le_mul_of_nonneg_right (by linarith : C ≤ C + 1)
    (norm_nonneg _)).trans ((mul_le_mul_of_nonneg_left hx.le (by positivity)).trans_eq
    (by field_simp [show C + 1 ≠ 0 by positivity]))
  calc |frobPinchingObj lam mu P0 P1 (x - ρ)| ≤ (C * ‖x - ρ‖) * ‖x - ρ‖ := by nlinarith [hbd]
    _ ≤ ε * ‖x - ρ‖ := by gcongr
private lemma contDiff_pinchingSub (P : Fin 2 → Matrix dA dA 𝕜) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun ρ : Matrix (dA × dB) (dA × dB) 𝕜 ↦
      ρ - pinchingChannel (bipartitePinchingProj P) ρ) :=
  let L : Matrix (dA × dB) (dA × dB) 𝕜 →ₗ[ℝ] Matrix (dA × dB) (dA × dB) 𝕜 :=
    { toFun := fun ρ ↦ ρ - pinchingChannel (bipartitePinchingProj P) ρ
      map_add' := fun _ _ ↦ by rw [pinchingChannel_add]; abel
      map_smul' := fun _ _ ↦ by rw [pinchingChannel_smul, RingHom.id_apply, smul_sub] }
  (L.mkContinuous (1 + ∑ i : Fin 2, ‖bipartitePinchingProj (dB := dB) P i‖ ^ 2) fun ρ ↦ by
    have h := norm_sub_pinchingChannel_sq_le P ρ
    rw [← mul_pow] at h; exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h).contDiff
private lemma contDiff_leftRightMul {m : Type*} [Fintype m] (A B : Matrix m m 𝕜) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun ρ : Matrix m m 𝕜 ↦ A * ρ * B) :=
  let L : Matrix m m 𝕜 →ₗ[ℝ] Matrix m m 𝕜 :=
    { toFun := fun ρ ↦ A * ρ * B, map_add' := fun _ _ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ ↦ by rw [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul] }
  (L.mkContinuous (‖A‖ * ‖B‖) fun ρ ↦ ((Matrix.frobenius_norm_mul (A * ρ) B).trans
    (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul A ρ) (norm_nonneg B))).trans_eq
    (by ring)).contDiff
/-- **Lemma 4 (Smoothness in `ρ`)**: `frobPinchingObj` is `C^∞` (`ContDiff ℝ ⊤`) in `ρ`. -/
theorem lemma4_contDiff_frobPinchingObj (lam mu : ℝ) (P0 P1 : Fin 2 → Matrix dA dA 𝕜) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (frobPinchingObj (dB := dB) lam mu P0 P1) := by
  let : InnerProductSpace ℝ (Matrix (dA × dB) (dA × dB) 𝕜) := InnerProductSpace.rclikeToReal 𝕜 _
  rw [show frobPinchingObj (dB := dB) lam mu P0 P1 = fun ρ ↦
      lam * ‖ρ - pinchingChannel (bipartitePinchingProj P0) ρ‖ ^ 2 +
        (1 - lam) * ‖ρ - pinchingChannel (bipartitePinchingProj P1) ρ‖ ^ 2 +
        (mu / 2) * ‖ρ‖ ^ 2 from funext fun ρ ↦ frobPinchingObj_def ..]
  exact (((contDiff_pinchingSub (𝕜 := 𝕜) P0).norm_sq (𝕜 := ℝ).const_smul lam).add
    ((contDiff_pinchingSub (𝕜 := 𝕜) P1).norm_sq (𝕜 := ℝ).const_smul (1 - lam))).add
    ((contDiff_norm_sq (𝕜 := ℝ)).const_smul (mu / 2))
private def pauliZKronId : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 :=
  (Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => (1 : 𝕜) | 1, 1 => (-1 : 𝕜) | _, _ => 0) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) 𝕜)
private def pauliXKronId : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 :=
  (Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 1 => (1 : 𝕜) | 1, 0 => (1 : 𝕜) | _, _ => 0) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) 𝕜)
private lemma pinchingChannel_angleProj_eq_unitary (φ : ℝ)
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) :
    pinchingChannel (bipartitePinchingProj ![angleProj 𝕜 φ, 1 - angleProj 𝕜 φ]) ρ =
      (2⁻¹ : ℝ) • (ρ + ((angleObs 𝕜 φ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) 𝕜)) * ρ *
        ((angleObs 𝕜 φ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) 𝕜))) := by
  let P := bipartitePinchingProj (dB := Fin 2) ![angleProj 𝕜 φ, 1 - angleProj 𝕜 φ]
  let U := (angleObs 𝕜 φ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) 𝕜)
  have hsum : P 0 + P 1 = 1 := by
    simpa [Fin.sum_univ_two] using
      sum_bipartitePinchingProj (dB := Fin 2) (isBinaryProjMeas_angleProj (𝕜 := 𝕜) φ).sum_eq_one
  have hU : dichotomicObs (P 0) (P 1) = U := by
    simp only [P, U, bipartitePinchingProj_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      angleObs_def, dichotomicObs_def]
    ext ⟨a, b⟩ ⟨a', b'⟩; simp [Matrix.kroneckerMap_apply, sub_mul]
  have hρ_exp : ρ = P 0 * ρ * P 0 + P 0 * ρ * P 1 + P 1 * ρ * P 0 + P 1 * ρ * P 1 := by
    conv_lhs => rw [← Matrix.one_mul ρ, ← Matrix.mul_one (1 * ρ), ← hsum]
    simp only [Matrix.add_mul, Matrix.mul_add]; abel
  have hU_exp : U * ρ * U = P 0 * ρ * P 0 - P 0 * ρ * P 1 - P 1 * ρ * P 0 + P 1 * ρ * P 1 := by
    rw [← hU]; simp only [dichotomicObs_def, Matrix.sub_mul, Matrix.mul_sub]; abel
  change pinchingChannel P ρ = (2⁻¹ : ℝ) • (ρ + U * ρ * U)
  rw [show ρ + U * ρ * U = (2 : ℝ) • pinchingChannel P ρ by
    rw [congrArg₂ (· + ·) hρ_exp hU_exp, show pinchingChannel P ρ = P 0 * ρ * P 0 + P 1 * ρ * P 1
      from by rw [pinchingChannel_def, Fin.sum_univ_two], two_smul]; abel, smul_smul]; norm_num
private lemma sub_pinchingChannel_angleProj_eq (φ : ℝ)
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) :
    ρ - pinchingChannel (bipartitePinchingProj ![angleProj 𝕜 φ, 1 - angleProj 𝕜 φ]) ρ =
      (2⁻¹ : ℝ) • ρ - (2⁻¹ * Real.cos φ ^ 2 : ℝ) • (pauliZKronId * ρ * pauliZKronId) -
        (2⁻¹ * (Real.cos φ * Real.sin φ) : ℝ) •
          (pauliZKronId * ρ * pauliXKronId + pauliXKronId * ρ * pauliZKronId) -
        (2⁻¹ * Real.sin φ ^ 2 : ℝ) • (pauliXKronId * ρ * pauliXKronId) := by
  have hU_eq : (angleObs 𝕜 φ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) 𝕜) =
      Real.cos φ • pauliZKronId + Real.sin φ • pauliXKronId := by
    ext ⟨a, b⟩ ⟨a', b'⟩; rw [Matrix.kroneckerMap_apply, angleObs_eq_cos_sin]
    fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;>
      simp [pauliZKronId, pauliXKronId, RCLike.real_smul_eq_coe_mul]
  have hUρU : (Real.cos φ • pauliZKronId + Real.sin φ • pauliXKronId) * ρ *
        (Real.cos φ • pauliZKronId + Real.sin φ • pauliXKronId) =
      (Real.cos φ ^ 2 : ℝ) • (pauliZKronId * ρ * pauliZKronId) + (Real.cos φ * Real.sin φ : ℝ) •
        (pauliZKronId * ρ * pauliXKronId + pauliXKronId * ρ * pauliZKronId) +
      (Real.sin φ ^ 2 : ℝ) • (pauliXKronId * ρ * pauliXKronId) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      smul_add, mul_comm (Real.sin φ) (Real.cos φ), ← sq]; abel
  have hhalf : ρ - (2⁻¹ : ℝ) • ρ = (2⁻¹ : ℝ) • ρ := by
    apply eq_of_sub_eq_zero; rw [sub_sub, ← add_smul, show (2⁻¹ + 2⁻¹ : ℝ) = 1 by norm_num,
      one_smul, sub_self]
  rw [pinchingChannel_angleProj_eq_unitary, hU_eq, hUρU, smul_add, smul_add, smul_add, smul_smul,
    smul_smul, smul_smul, sub_add_eq_sub_sub, sub_add_eq_sub_sub, sub_add_eq_sub_sub, hhalf]
/-- **Lemma 4 (Joint smoothness in `(φ_A, ρ)`)**. -/
theorem lemma4_contDiff_frobPinchingObj_joint (lam mu : ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun p : ℝ × Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 ↦
      frobPinchingObj lam mu ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
        ![angleProj 𝕜 p.1, 1 - angleProj 𝕜 p.1] p.2) := by
  let : InnerProductSpace ℝ (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) :=
    InnerProductSpace.rclikeToReal 𝕜 _
  have hfst : ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun p : ℝ × Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 ↦ p.1) := contDiff_fst
  have hsnd : ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun p : ℝ × Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 ↦ p.2) := contDiff_snd
  have hcos : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun p : ℝ × Matrix (Fin 2 × Fin 2)
      (Fin 2 × Fin 2) 𝕜 ↦ Real.cos p.1) := Real.contDiff_cos.comp hfst
  have hsin : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun p : ℝ × Matrix (Fin 2 × Fin 2)
      (Fin 2 × Fin 2) 𝕜 ↦ Real.sin p.1) := Real.contDiff_sin.comp hfst
  have hsub1 : ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun p : ℝ × Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 ↦ p.2 - pinchingChannel
        (bipartitePinchingProj ![angleProj 𝕜 p.1, 1 - angleProj 𝕜 p.1]) p.2) := by
    simp only [sub_pinchingChannel_angleProj_eq]
    exact (((hsnd.const_smul (2⁻¹ : ℝ)).sub ((contDiff_const.mul (hcos.pow 2)).smul
      ((contDiff_leftRightMul (pauliZKronId (𝕜 := 𝕜)) pauliZKronId).comp hsnd))).sub
      ((contDiff_const.mul (hcos.mul hsin)).smul
        (((contDiff_leftRightMul (pauliZKronId (𝕜 := 𝕜)) pauliXKronId).comp hsnd).add
          ((contDiff_leftRightMul (pauliXKronId (𝕜 := 𝕜)) pauliZKronId).comp hsnd)))).sub
      ((contDiff_const.mul (hsin.pow 2)).smul
        ((contDiff_leftRightMul (pauliXKronId (𝕜 := 𝕜)) pauliXKronId).comp hsnd))
  simp only [frobPinchingObj_def]
  exact (((((contDiff_pinchingSub (𝕜 := 𝕜) (dB := Fin 2)
    ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]).comp hsnd).norm_sq (𝕜 := ℝ)).const_smul lam).add
    ((hsub1.norm_sq (𝕜 := ℝ)).const_smul (1 - lam))).add
    (((contDiff_norm_sq (𝕜 := ℝ)).comp hsnd).const_smul (mu / 2))
/-- **Lemma 5 (First-order `μ`-strong convexity inequality, `eqn1401`)**. -/
theorem lemma5_frobPinchingObj_strong_first_order [DecidableEq dA] {lam mu : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {P0 P1 : Fin 2 → Matrix dA dA 𝕜}
    (hP0 : IsBinaryProjMeas P0) (hP1 : IsBinaryProjMeas P1)
    (ρ₁ ρ₂ : Matrix (dA × dB) (dA × dB) 𝕜) :
    frobPinchingObj lam mu P0 P1 ρ₂ + RCLike.re ⟪frobPinchingGrad lam mu P0 P1 ρ₂, ρ₁ - ρ₂⟫_𝕜 +
        (mu / 2) * ‖ρ₁ - ρ₂‖ ^ 2 ≤ frobPinchingObj lam mu P0 P1 ρ₁ := by
  rw [frobPinchingObj_eq_taylor lam mu hP0 hP1 ρ₁ ρ₂]; simp only [frobPinchingObj_def]
  nlinarith [mul_nonneg h0 (sq_nonneg ‖(ρ₁ - ρ₂) - pinchingChannel (bipartitePinchingProj P0)
    (ρ₁ - ρ₂)‖), mul_nonneg (sub_nonneg.mpr h1)
    (sq_nonneg ‖(ρ₁ - ρ₂) - pinchingChannel (bipartitePinchingProj P1) (ρ₁ - ρ₂)‖)]
private lemma linear_norm_sq_combo {E m n : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype m] [Fintype n] (L : E →ₗ[ℝ] Matrix m n 𝕜) (x y : E) {a b : ℝ} (hab : a + b = 1) :
    ‖L (a • x + b • y)‖ ^ 2 = a * ‖L x‖ ^ 2 + b * ‖L y‖ ^ 2 - a * b * ‖L (x - y)‖ ^ 2 := by
  rw [map_add, map_smul, map_smul, map_sub, norm_add_sq_frob, norm_smul, norm_smul, mul_pow,
    mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, re_frob_inner_real_smul_left,
    re_frob_inner_real_smul_right]
  have hsub : ‖L x - L y‖ ^ 2 = ‖L x‖ ^ 2 - 2 * RCLike.re ⟪L x, L y⟫_𝕜 + ‖L y‖ ^ 2 := by
    simpa [sub_eq_add_neg, norm_neg, inner_neg_right, map_neg] using norm_add_sq_frob (L x) (-L y)
  rw [hsub, eq_sub_of_add_eq' hab]; ring
/-- **Lemma 5 (`StrongConvexOn`)**: `frobPinchingObj` is `mu`-strongly convex on convex `s`. -/
theorem lemma5_strongConvexOn_frobPinchingObj {s : Set (Matrix (dA × dB) (dA × dB) 𝕜)}
    (hs : Convex ℝ s) {lam mu : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (P0 P1 : Fin 2 → Matrix dA dA 𝕜) :
    StrongConvexOn s mu (frobPinchingObj (dB := dB) lam mu P0 P1) := by
  let mkL := fun P : Fin 2 → Matrix dA dA 𝕜 ↦
    ({ toFun := fun ρ ↦ ρ - pinchingChannel (bipartitePinchingProj P) ρ
       map_add' := fun _ _ ↦ by rw [pinchingChannel_add]; abel
       map_smul' := fun _ _ ↦ by rw [pinchingChannel_smul, RingHom.id_apply, smul_sub] } :
      Matrix (dA × dB) (dA × dB) 𝕜 →ₗ[ℝ] Matrix (dA × dB) (dA × dB) 𝕜)
  refine ⟨hs, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hL0 := linear_norm_sq_combo (mkL P0) x y hab
  have hL1 := linear_norm_sq_combo (mkL P1) x y hab
  have hid := linear_norm_sq_combo
    (LinearMap.id : Matrix (dA × dB) (dA × dB) 𝕜 →ₗ[ℝ] Matrix (dA × dB) (dA × dB) 𝕜) x y hab
  have hn0 : 0 ≤ a * b * ‖mkL P0 (x - y)‖ ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  have hn1 : 0 ≤ a * b * ‖mkL P1 (x - y)‖ ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  simp only [mkL, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply, smul_eq_mul,
    frobPinchingObj_def] at hL0 hL1 hid hn0 hn1 ⊢
  rw [hL0, hL1, hid]; nlinarith [mul_nonneg h0 hn0, mul_nonneg (sub_nonneg.mpr h1) hn1]
end FrobeniusCalculus

/-! ### 2. Lemma 6: Convexity and Compactness of Feasible Sets (`lines 1421–1458`) -/
section FeasibleConvexCompact
open scoped Matrix.Norms.Frobenius
variable {𝕜 d : Type*} [RCLike 𝕜] [Fintype d]

/-- **Lemma 6 (Boundedness, line 1454)**: every density matrix has Frobenius norm at most `1`. -/
theorem frobenius_norm_le_one_of_isDensityMatrix {ρ : Matrix d d 𝕜} (hρ : ρ.IsDensityMatrix) :
    ‖ρ‖ ≤ 1 := by
  classical
  let ev := hρ.isHermitian.eigenvalues
  have hev_nn : ∀ i, 0 ≤ ev i := hρ.posSemidef.eigenvalues_nonneg
  have hsum_ev : ∑ i, ev i = 1 := by
    have htr := congrArg RCLike.re hρ.isHermitian.trace_eq_sum_eigenvalues
    rw [hρ.re_trace, map_sum] at htr; simpa [ev] using htr.symm
  have hsq : ‖ρ‖ ^ 2 = ∑ i, ev i ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := 𝕜) ρ, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      hρ.isHermitian.eq, ← sq, Matrix.IsHermitian.trace_pow_eq_sum_eigenvalues_pow hρ.isHermitian 2,
      map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [ev, sq]
  have hsum_sq : ∑ i, ev i ^ 2 ≤ (∑ i, ev i) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ ↦ hev_nn j) (Finset.mem_univ i)) (hev_nn i)
  rw [hsum_ev, one_pow, ← hsq] at hsum_sq; nlinarith [norm_nonneg ρ]
/-- Purity/entropy lower bound: every density matrix satisfies `(dim d)⁻¹ ≤ ‖ρ‖²`. -/
theorem frobenius_norm_sq_ge_inv_card_of_isDensityMatrix [Nonempty d] {ρ : Matrix d d 𝕜}
    (hρ : ρ.IsDensityMatrix) : (Fintype.card d : ℝ)⁻¹ ≤ ‖ρ‖ ^ 2 := by
  classical
  let ev := hρ.isHermitian.eigenvalues
  have hsum_ev : ∑ i, ev i = 1 := by
    have htr := congrArg RCLike.re hρ.isHermitian.trace_eq_sum_eigenvalues
    rw [hρ.re_trace, map_sum] at htr; simpa [ev] using htr.symm
  have hsq : ‖ρ‖ ^ 2 = ∑ i, ev i ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := 𝕜) ρ, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      hρ.isHermitian.eq, ← sq, Matrix.IsHermitian.trace_pow_eq_sum_eigenvalues_pow hρ.isHermitian 2,
      map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [ev, sq]
  have hcs : (∑ i, ev i) ^ 2 ≤ (Fintype.card d : ℝ) * ∑ i, ev i ^ 2 := by
    have h0 : (0 : ℝ) ≤ ∑ i : d, ∑ j : d, (ev i - ev j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul] at h0
    nlinarith
  rw [hsum_ev, one_pow, ← hsq] at hcs
  rw [inv_le_iff_one_le_mul₀' (Nat.cast_pos.mpr Fintype.card_pos)]; linarith
/-- **Lemma 6 (Convexity of density matrices)**. -/
theorem lemma6_convex_isDensityMatrix : Convex ℝ {ρ : Matrix d d 𝕜 | ρ.IsDensityMatrix} :=
  Matrix.convex_setOf_isDensityMatrix
/-- **Lemma 6 (Convexity of angle interval `[0, π / 2]`)**. -/
theorem lemma6_convex_Icc_pi_div_two : Convex ℝ (Set.Icc (0 : ℝ) (Real.pi / 2)) :=
  convex_Icc 0 (Real.pi / 2)
/-- **Lemma 6 (Convexity of a fixed-operator CHSH density-matrix slice)**. -/
theorem lemma6_convex_chshSlice (M : Matrix d d 𝕜) (S : ℝ) :
    Convex ℝ {ρ : Matrix d d 𝕜 | ρ.IsDensityMatrix ∧ RCLike.re (ρ * M).trace = S} := by
  have hlin : IsLinearMap ℝ (fun ρ : Matrix d d 𝕜 ↦ RCLike.re (ρ * M).trace) :=
    { map_add := fun _ _ ↦ by rw [add_mul, Matrix.trace_add, map_add]
      map_smul := fun _ _ ↦ by
        rw [Matrix.smul_mul, Matrix.trace_smul, RCLike.smul_re, smul_eq_mul] }
  exact Matrix.convex_setOf_isDensityMatrix.inter (convex_hyperplane hlin S)
private lemma isClosed_posSemidef_aux {d' : Type*} [Finite d'] :
    IsClosed {ρ : Matrix d' d' 𝕜 | ρ.PosSemidef} := by
  have := Fintype.ofFinite d'
  rw [show {ρ : Matrix d' d' 𝕜 | ρ.PosSemidef} =
      (⋂ i : d', ⋂ j : d', {ρ : Matrix d' d' 𝕜 | star (ρ j i) = ρ i j}) ∩
        (⋂ x : d' → 𝕜, {ρ : Matrix d' d' 𝕜 | 0 ≤ RCLike.re (star x ⬝ᵥ (ρ *ᵥ x))}) by
    ext ρ; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨fun ⟨hH, hpos⟩ ↦ ⟨fun i j ↦ hH.apply i j, fun x ↦ (RCLike.nonneg_iff.mp (hpos x)).1⟩,
      fun ⟨hH, hre⟩ ↦ ?_⟩
    have hHerm : ρ.IsHermitian := by ext i j; exact hH i j
    refine ⟨hHerm, fun x ↦ (RCLike.re_nonneg_of_nonneg (by
      rw [isSelfAdjoint_iff, ← Matrix.star_dotProduct_star, Matrix.star_mulVec, star_star, hHerm.eq,
        Matrix.dotProduct_mulVec])).mp (hre x)⟩]
  exact IsClosed.inter (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_eq
      (continuous_star.comp ((continuous_apply i).comp (continuous_apply j)))
      ((continuous_apply j).comp (continuous_apply i)))
    (isClosed_iInter fun x ↦ isClosed_Ici.preimage (show Continuous (fun ρ : Matrix d' d' 𝕜 ↦
      RCLike.re (∑ i : d', star x i * ∑ j : d', ρ i j * x j)) by fun_prop))
/-- **Lemma 6 (Compactness of the set of all density matrices)**. -/
theorem lemma6_isCompact_isDensityMatrix : IsCompact {ρ : Matrix d d 𝕜 | ρ.IsDensityMatrix} :=
  Metric.isCompact_of_isClosed_isBounded (by
    rw [show {ρ : Matrix d d 𝕜 | ρ.IsDensityMatrix} =
        {ρ : Matrix d d 𝕜 | ρ.PosSemidef} ∩ {ρ : Matrix d d 𝕜 | ρ.trace = 1} by
      ext ρ; exact Matrix.isDensityMatrix_iff]
    exact isClosed_posSemidef_aux.inter
      (isClosed_eq (Continuous.matrix_trace continuous_id) continuous_const))
    (isBounded_iff_forall_norm_le.mpr ⟨1, fun _ hρ ↦ frobenius_norm_le_one_of_isDensityMatrix hρ⟩)
/-- **Lemma 6 (Compactness of a fixed-operator CHSH density-matrix slice)**. -/
theorem lemma6_isCompact_chshSlice (M : Matrix d d 𝕜) (S : ℝ) :
    IsCompact {ρ : Matrix d d 𝕜 | ρ.IsDensityMatrix ∧ RCLike.re (ρ * M).trace = S} :=
  lemma6_isCompact_isDensityMatrix.inter_right (isClosed_eq
    (RCLike.continuous_re.comp
      (Continuous.matrix_trace (continuous_id.matrix_mul continuous_const))) continuous_const)
/-- **Lemma 6 (Joint compactness over `[0, π/2]² × D` with CHSH constraint)**. -/
theorem lemma6_isCompact_chshJoint (S : ℝ) :
    IsCompact {p : ℝ × ℝ × Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 |
      p.1 ∈ Set.Icc 0 (Real.pi / 2) ∧ p.2.1 ∈ Set.Icc 0 (Real.pi / 2) ∧
        p.2.2.IsDensityMatrix ∧ RCLike.re (p.2.2 * twoQubitCHSH 𝕜 p.1 p.2.1).trace = S} := by
  let K0 := Set.Icc (0 : ℝ) (Real.pi / 2) ×ˢ (Set.Icc (0 : ℝ) (Real.pi / 2) ×ˢ
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 | ρ.IsDensityMatrix})
  have hcont_chsh : Continuous (fun p : ℝ × ℝ × Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 ↦
      twoQubitCHSH 𝕜 p.1 p.2.1) := by
    refine continuous_matrix fun ⟨a, b⟩ ⟨a', b'⟩ ↦ ?_; simp_rw [twoQubitCHSH_apply]
    exact RCLike.continuous_ofReal.comp
      (by fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;> dsimp <;> fun_prop)
  rw [show {p : ℝ × ℝ × Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 |
        p.1 ∈ Set.Icc 0 (Real.pi / 2) ∧ p.2.1 ∈ Set.Icc 0 (Real.pi / 2) ∧
          p.2.2.IsDensityMatrix ∧ RCLike.re (p.2.2 * twoQubitCHSH 𝕜 p.1 p.2.1).trace = S} =
      K0 ∩ {p | RCLike.re (p.2.2 * twoQubitCHSH 𝕜 p.1 p.2.1).trace = S} by
    ext p; simp [K0, and_assoc]]
  exact (isCompact_Icc.prod (isCompact_Icc.prod lemma6_isCompact_isDensityMatrix)).inter_right
    (isClosed_eq (RCLike.continuous_re.comp (Continuous.matrix_trace
      (continuous_snd.snd.matrix_mul hcont_chsh))) continuous_const)
end FeasibleConvexCompact

/-! ### 3. Lemma 7: Lipschitz Continuity of `frobPinchingGrad` in `φ_A` (`lines 1459–1469`) -/
section GradientAngleLipschitz
open scoped Matrix.Norms.Frobenius
variable {𝕜 : Type*} [RCLike 𝕜]

private lemma angleObs_sub_sq (φ₁ φ₂ : ℝ) :
    (angleObs 𝕜 φ₁ - angleObs 𝕜 φ₂) * (angleObs 𝕜 φ₁ - angleObs 𝕜 φ₂) =
      (4 * Real.sin ((φ₁ - φ₂) / 2) ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
  have hc : Real.cos (φ₁ - φ₂) = 1 - 2 * Real.sin ((φ₁ - φ₂) / 2) ^ 2 := by
    have h := Real.cos_two_mul ((φ₁ - φ₂) / 2); rw [show 2 * ((φ₁ - φ₂) / 2) = φ₁ - φ₂ by ring] at h
    nlinarith [Real.cos_sq_add_sin_sq ((φ₁ - φ₂) / 2)]
  have htrig : (Real.cos φ₁ - Real.cos φ₂) ^ 2 + (Real.sin φ₁ - Real.sin φ₂) ^ 2 =
      4 * Real.sin ((φ₁ - φ₂) / 2) ^ 2 := by
    rw [Real.cos_sub] at hc; nlinarith [Real.cos_sq_add_sin_sq φ₁, Real.cos_sq_add_sin_sq φ₂]
  have htrigK : (((Real.cos φ₁ : ℝ) : 𝕜) - ((Real.cos φ₂ : ℝ) : 𝕜)) ^ 2 +
      (((Real.sin φ₁ : ℝ) : 𝕜) - ((Real.sin φ₂ : ℝ) : 𝕜)) ^ 2 =
      ((4 : 𝕜) * ((Real.sin ((φ₁ - φ₂) / 2) : ℝ) : 𝕜) ^ 2) := by exact_mod_cast htrig
  ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, RCLike.real_smul_eq_coe_mul,
    angleObs_eq_cos_sin, Matrix.of_apply, ↓reduceIte] <;> push_cast <;>
    [linear_combination htrigK; ring; ring; linear_combination htrigK]
/-- Exact Frobenius Lipschitz bound `‖Q(φ₁) - Q(φ₂)‖_F ≤ |φ₁ - φ₂| / √2`. -/
theorem frobenius_norm_angleProj_sub_le (φ₁ φ₂ : ℝ) :
    ‖angleProj 𝕜 φ₁ - angleProj 𝕜 φ₂‖ ≤ |φ₁ - φ₂| / Real.sqrt 2 := by
  have hdiff : angleProj 𝕜 φ₁ - angleProj 𝕜 φ₂ = (2⁻¹ : ℝ) • (angleObs 𝕜 φ₁ - angleObs 𝕜 φ₂) := by
    rw [show angleObs 𝕜 φ₁ - angleObs 𝕜 φ₂ = (2 : ℝ) • (angleProj 𝕜 φ₁ - angleProj 𝕜 φ₂) by
      rw [angleObs_def, angleObs_def, dichotomicObs_def, dichotomicObs_def, two_smul]; abel,
      smul_smul]; norm_num
  have hH := (isHermitian_angleObs (𝕜 := 𝕜) φ₁).sub (isHermitian_angleObs φ₂)
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      norm_sq_eq_re_inner (𝕜 := 𝕜) (angleObs 𝕜 φ₁ - angleObs 𝕜 φ₂),
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hH.eq, angleObs_sub_sq, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, RCLike.smul_re, show RCLike.re ((2 : ℕ) : 𝕜) = 2 by simp]
    have hsin : Real.sin ((φ₁ - φ₂) / 2) ^ 2 ≤ ((φ₁ - φ₂) / 2) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
    rw [div_pow, Real.sq_sqrt (by norm_num), sq_abs]; nlinarith)
private lemma frobenius_norm_bipartite_angleObs_mul_le (φ₁ φ₂ : ℝ)
    (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) :
    let D := (angleObs 𝕜 φ₁ - angleObs 𝕜 φ₂) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) 𝕜)
    ‖D * X‖ ≤ |φ₁ - φ₂| * ‖X‖ ∧ ‖X * D‖ ≤ |φ₁ - φ₂| * ‖X‖ := by
  intro D
  have hDh : D.IsHermitian := by rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker,
    ((isHermitian_angleObs φ₁).sub (isHermitian_angleObs φ₂)).eq, Matrix.conjTranspose_one]
  have hD2 : Dᴴ * D = (4 * Real.sin ((φ₁ - φ₂) / 2) ^ 2 : ℝ) • 1 := by
    rw [hDh.eq]; dsimp [D]; rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, angleObs_sub_sq,
      Matrix.smul_kronecker, Matrix.one_kronecker_one]
  have hD_norm : ∀ Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜, ‖D * Y‖ ≤ |φ₁ - φ₂| * ‖Y‖ :=
    fun Y ↦ (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))).mp (by
      rw [norm_sq_eq_re_inner (𝕜 := 𝕜) (D * Y), Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Dᴴ D Y, hD2, Matrix.smul_mul,
        Matrix.one_mul, Matrix.mul_smul, Matrix.trace_smul, RCLike.smul_re,
        ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, ← norm_sq_eq_re_inner (𝕜 := 𝕜) Y]
      have hsin : Real.sin ((φ₁ - φ₂) / 2) ^ 2 ≤ ((φ₁ - φ₂) / 2) ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
      rw [mul_pow, sq_abs]; nlinarith [sq_nonneg ‖Y‖])
  refine ⟨hD_norm X, ?_⟩
  rw [← Matrix.frobenius_norm_conjTranspose (X * D), Matrix.conjTranspose_mul, hDh.eq,
    ← Matrix.frobenius_norm_conjTranspose X]; exact hD_norm Xᴴ
private lemma frobenius_norm_mul_bipartite_angleObs (φ : ℝ)
    (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) :
    let U := (angleObs 𝕜 φ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) 𝕜)
    ‖U * X‖ = ‖X‖ ∧ ‖X * U‖ = ‖X‖ := by
  intro U
  have hUh : U.IsHermitian := by rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker,
    (isHermitian_angleObs φ).eq, Matrix.conjTranspose_one]
  have hU2 : U * U = 1 := by dsimp [U]; rw [← Matrix.mul_kronecker_mul, angleObs_sq_eq_one,
    Matrix.mul_one, Matrix.one_kronecker_one]
  have hL : ∀ Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜, ‖U * Y‖ = ‖Y‖ := fun Y ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [norm_sq_eq_re_inner (𝕜 := 𝕜) (U * Y), norm_sq_eq_re_inner (𝕜 := 𝕜) Y,
        Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_mul, hUh.eq,
        Matrix.mul_assoc, ← Matrix.mul_assoc U U Y, hU2, Matrix.one_mul])
  refine ⟨hL X, ?_⟩
  rw [← Matrix.frobenius_norm_conjTranspose (X * U), Matrix.conjTranspose_mul, hUh.eq, hL Xᴴ,
    Matrix.frobenius_norm_conjTranspose]
/-- Pinching channel difference bound in Alice's angle: `‖Λ_{φ₁}[ρ] - Λ_{φ₂}[ρ]‖_F ≤ ‖ρ‖_F |Δφ|`. -/
theorem frobenius_norm_pinchingChannel_angleProj_sub_le (φ₁ φ₂ : ℝ)
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) :
    ‖pinchingChannel (bipartitePinchingProj ![angleProj 𝕜 φ₁, 1 - angleProj 𝕜 φ₁]) ρ -
        pinchingChannel (bipartitePinchingProj ![angleProj 𝕜 φ₂, 1 - angleProj 𝕜 φ₂]) ρ‖ ≤
      ‖ρ‖ * |φ₁ - φ₂| := by
  let U1 := (angleObs 𝕜 φ₁) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) 𝕜)
  let U2 := (angleObs 𝕜 φ₂) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) 𝕜)
  have hdiff : pinchingChannel (bipartitePinchingProj ![angleProj 𝕜 φ₁, 1 - angleProj 𝕜 φ₁]) ρ -
        pinchingChannel (bipartitePinchingProj ![angleProj 𝕜 φ₂, 1 - angleProj 𝕜 φ₂]) ρ =
      (2⁻¹ : ℝ) • ((U1 - U2) * ρ * U1 + U2 * ρ * (U1 - U2)) := by
    rw [pinchingChannel_angleProj_eq_unitary, pinchingChannel_angleProj_eq_unitary, ← smul_sub]
    congr 1; simp only [U1, U2, Matrix.sub_mul, Matrix.mul_sub]; abel
  have hD_eq : U1 - U2 = (angleObs 𝕜 φ₁ - angleObs 𝕜 φ₂) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
    ext ⟨a, b⟩ ⟨a', b'⟩; simp [U1, U2, Matrix.kroneckerMap_apply, sub_mul]
  have hD := frobenius_norm_bipartite_angleObs_mul_le φ₁ φ₂ ρ; rw [← hD_eq] at hD
  have hU1 := (frobenius_norm_mul_bipartite_angleObs φ₁ ((U1 - U2) * ρ)).2
  have hU2 := (frobenius_norm_mul_bipartite_angleObs φ₂ (ρ * (U1 - U2))).1
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc 2⁻¹ * ‖(U1 - U2) * ρ * U1 + U2 * ρ * (U1 - U2)‖
      ≤ 2⁻¹ * (‖(U1 - U2) * ρ * U1‖ + ‖U2 * ρ * (U1 - U2)‖) := by gcongr; exact norm_add_le _ _
    _ = 2⁻¹ * (‖(U1 - U2) * ρ‖ + ‖ρ * (U1 - U2)‖) := by
        rw [hU1, Matrix.mul_assoc U2 ρ (U1 - U2), hU2]
    _ ≤ 2⁻¹ * (|φ₁ - φ₂| * ‖ρ‖ + |φ₁ - φ₂| * ‖ρ‖) := by linarith [hD.1, hD.2]
    _ = ‖ρ‖ * |φ₁ - φ₂| := by ring
/-- **Lemma 7 (Gradient Lipschitz continuity in `φ_A`, `lines 1459–1469`)**. -/
theorem lemma7_frobPinchingGrad_lipschitz_angle {lam : ℝ} (h1 : lam ≤ 1) (mu : ℝ)
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) (φ₁ φ₂ : ℝ) :
    let gradA := fun φ ↦ frobPinchingGrad lam mu ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
      ![angleProj 𝕜 φ, 1 - angleProj 𝕜 φ] ρ
    ‖gradA φ₁ - gradA φ₂‖ ≤ (2 * (1 - lam)) * ‖ρ‖ * |φ₁ - φ₂| := by
  intro gradA
  have hdiff : gradA φ₁ - gradA φ₂ = (2 * (1 - lam)) •
      (pinchingChannel (bipartitePinchingProj ![angleProj 𝕜 φ₂, 1 - angleProj 𝕜 φ₂]) ρ -
        pinchingChannel (bipartitePinchingProj ![angleProj 𝕜 φ₁, 1 - angleProj 𝕜 φ₁]) ρ) := by
    dsimp [gradA]; simp only [frobPinchingGrad_def]
    rw [show ∀ A B C D : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜,
        (A + B + C) - (A + D + C) = B - D by intros; abel, ← smul_sub]; congr 1; abel
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by linarith), norm_sub_rev]
  exact (mul_le_mul_of_nonneg_left (frobenius_norm_pinchingChannel_angleProj_sub_le φ₁ φ₂ ρ)
    (by linarith)).trans_eq (by ring)
/-- **Lemma 7 (Uniform density-matrix form)**: `‖gradA φ₁ ρ - gradA φ₂ ρ‖ ≤ 2(1 - λ)|φ₁ - φ₂|`. -/
theorem lemma7_frobPinchingGrad_lipschitz_angle_of_isDensityMatrix {lam : ℝ} (h1 : lam ≤ 1)
    (mu : ℝ) {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜} (hρ : ρ.IsDensityMatrix)
    (φ₁ φ₂ : ℝ) :
    let gradA := fun φ ↦ frobPinchingGrad lam mu ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
      ![angleProj 𝕜 φ, 1 - angleProj 𝕜 φ] ρ
    ‖gradA φ₁ - gradA φ₂‖ ≤ (2 * (1 - lam)) * |φ₁ - φ₂| := by
  have hbd := lemma7_frobPinchingGrad_lipschitz_angle h1 mu ρ φ₁ φ₂
  have hρ1 := frobenius_norm_le_one_of_isDensityMatrix hρ
  calc ‖frobPinchingGrad lam mu ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
          ![angleProj 𝕜 φ₁, 1 - angleProj 𝕜 φ₁] ρ -
        frobPinchingGrad lam mu ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
          ![angleProj 𝕜 φ₂, 1 - angleProj 𝕜 φ₂] ρ‖
      ≤ (2 * (1 - lam)) * ‖ρ‖ * |φ₁ - φ₂| := hbd
    _ ≤ (2 * (1 - lam)) * 1 * |φ₁ - φ₂| := by gcongr
    _ = (2 * (1 - lam)) * |φ₁ - φ₂| := by ring
/-- Uniform objective Lipschitz bound in Alice's angle `φ_A` over all density matrices. -/
theorem frobPinchingObj_lipschitz_angle_of_isDensityMatrix {lam : ℝ} (h1 : lam ≤ 1) (mu : ℝ)
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜} (hρ : ρ.IsDensityMatrix) (φ₁ φ₂ : ℝ) :
    |frobPinchingObj lam mu ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
        ![angleProj 𝕜 φ₁, 1 - angleProj 𝕜 φ₁] ρ -
      frobPinchingObj lam mu ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
        ![angleProj 𝕜 φ₂, 1 - angleProj 𝕜 φ₂] ρ| ≤ (2 * (1 - lam)) * |φ₁ - φ₂| := by
  let T := fun φ ↦ ρ - pinchingChannel (bipartitePinchingProj (dB := Fin 2)
    ![angleProj 𝕜 φ, 1 - angleProj 𝕜 φ]) ρ
  have hT_le (φ : ℝ) : ‖T φ‖ ≤ 1 := by
    let Q := bipartitePinchingProj (dB := Fin 2) ![angleProj 𝕜 φ, 1 - angleProj 𝕜 φ]
    have hA := isBinaryProjMeas_angleProj (𝕜 := 𝕜) φ
    have horth : RCLike.re ⟪T φ, pinchingChannel Q ρ⟫_𝕜 = 0 := by
      have hQh := isHermitian_bipartitePinchingProj (dB := Fin 2) hA.isHermitian
      dsimp [T, Q]; rw [inner_sub_left, frobenius_inner_pinchingChannel_left hQh,
        frobenius_inner_pinchingChannel_left hQh, pinchingChannel_pinchingChannel
        (mul_bipartitePinchingProj (dB := Fin 2) hA.orth) ρ, sub_self, map_zero]
    have hpyth := norm_add_sq_frob (T φ) (pinchingChannel Q ρ)
    rw [show T φ + pinchingChannel Q ρ = ρ by dsimp [T, Q]; abel, horth, mul_zero, add_zero]
      at hpyth
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by
      linarith [sq_nonneg ‖pinchingChannel Q ρ‖,
        pow_le_pow_left₀ (norm_nonneg ρ) (frobenius_norm_le_one_of_isDensityMatrix hρ) 2])
  have hT_diff : ‖T φ₁ - T φ₂‖ ≤ |φ₁ - φ₂| := by
    rw [show T φ₁ - T φ₂ =
        pinchingChannel (bipartitePinchingProj ![angleProj 𝕜 φ₂, 1 - angleProj 𝕜 φ₂]) ρ -
          pinchingChannel (bipartitePinchingProj ![angleProj 𝕜 φ₁, 1 - angleProj 𝕜 φ₁]) ρ by
      dsimp [T]; abel, norm_sub_rev]
    exact (frobenius_norm_pinchingChannel_angleProj_sub_le φ₁ φ₂ ρ).trans
      (by have := frobenius_norm_le_one_of_isDensityMatrix hρ; nlinarith [abs_nonneg (φ₁ - φ₂)])
  rw [show frobPinchingObj lam mu ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
        ![angleProj 𝕜 φ₁, 1 - angleProj 𝕜 φ₁] ρ -
      frobPinchingObj lam mu ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
        ![angleProj 𝕜 φ₂, 1 - angleProj 𝕜 φ₂] ρ = (1 - lam) * (‖T φ₁‖ ^ 2 - ‖T φ₂‖ ^ 2) by
      simp only [frobPinchingObj_def]; dsimp [T]; ring,
    abs_mul, abs_of_nonneg (sub_nonneg.mpr h1),
    show ‖T φ₁‖ ^ 2 - ‖T φ₂‖ ^ 2 = (‖T φ₁‖ - ‖T φ₂‖) * (‖T φ₁‖ + ‖T φ₂‖) by ring, abs_mul]
  calc (1 - lam) * (|‖T φ₁‖ - ‖T φ₂‖| * |‖T φ₁‖ + ‖T φ₂‖|)
      ≤ (1 - lam) * (‖T φ₁ - T φ₂‖ * (‖T φ₁‖ + ‖T φ₂‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (abs_norm_sub_norm_le _ _)
          (abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))).le
          (abs_nonneg _) (norm_nonneg _)) (sub_nonneg.mpr h1)
    _ ≤ (1 - lam) * (|φ₁ - φ₂| * (1 + 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hT_diff (add_le_add (hT_le φ₁) (hT_le φ₂))
          (add_nonneg (norm_nonneg _) (norm_nonneg _)) (abs_nonneg _)) (sub_nonneg.mpr h1)
    _ = 2 * (1 - lam) * |φ₁ - φ₂| := by ring
end GradientAngleLipschitz

end Papers.arxiv_2508_12938
end
