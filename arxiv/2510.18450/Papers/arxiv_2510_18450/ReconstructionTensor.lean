module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sombuddha Bhattacharyya, Tuhin Mondal,
   Suman Kumar Sahoo, "The Momentum Light Ray Transform", arXiv:2510.18450v1,
   https://arxiv.org/abs/2510.18450v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18450.ReconstructionTensor.SpatialLift
public import Papers.arxiv_2510_18450.ReconstructionTensor.TwoTensor

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Global Trace-Free Symmetric `m`-Tensor Reconstruction and Errata Counterexamples

This module completes the partial-sphere Momentum Light Ray Transform reconstruction for trace-free
symmetric `m`-tensor fields (`Theorem \ref{rec_mt}` of `arXiv:2510.18450`, `3 ≤ n`, `2 ≤ m`,
`c = 1`, `JOpSub n 1 hm (f tx) = 0`) under standard Lean axioms, and provides explicit trace-free
`C_c^∞` counterexamples refuting the literal `\Psi_1^{(m),(k),(i)}` and `\Psi_2^{(m),(k)}` formulas
in the source proof (`main_mlrt_final.tex:1072-1090`):

- `reconstructFourierTime`: temporal Fourier transform reconstructed from the recovered time-moment
  series `reconTimeMomentTensor`.
- `reconstructTensor`: global constructive recovery of `f tx` via 1D inverse Fourier transform in
  the time variable, with locality `reconstructTensor_eq_of_eqOn_sphereBall` and exactness
  `rec_mt`.
- `paperMtPsi1Lit`, `paperMtPsi2Lit`, `rec_mt_psi1_literal_false`, `rec_mt_psi2_literal_false`:
  source discrepancy counterexamples on `Spacetime 3` at rank `m = 3`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_18450

open MeasureTheory Set
open scoped InnerProductSpace Topology

section GlobalTensorReconstruction

/-- Constructive partial-sphere recovery of the temporal Fourier transform
`∫ t : ℝ, exp (-I * t * η) • f (t, x)` via the power series of its recovered time moments
`reconTimeMomentTensor`. -/
def reconstructFourierTime (n m : ℕ) (hm : 2 ≤ m) (ω₀ : SpaceVec n) (δ : ℝ)
    (M : ℕ → Spacetime n → SpaceVec n → ℂ) (x : SpaceVec n) (η : ℝ) :
    (Spacetime n) [×m]→L[ℝ] ℂ :=
  ∑' r : ℕ, (r.factorial : ℂ)⁻¹ •
    (((-Complex.I) ^ r * (η : ℂ) ^ r) • reconTimeMomentTensor n m hm ω₀ δ r M x)

/-- Function-level unfolding of `reconstructFourierTime`. -/
lemma reconstructFourierTime_def (n m : ℕ) (hm : 2 ≤ m) (ω₀ : SpaceVec n) (δ : ℝ)
    (M : ℕ → Spacetime n → SpaceVec n → ℂ) (x : SpaceVec n) :
    reconstructFourierTime n m hm ω₀ δ M x = fun η : ℝ ↦
      ∑' r : ℕ, (r.factorial : ℂ)⁻¹ •
        (((-Complex.I) ^ r * (η : ℂ) ^ r) • reconTimeMomentTensor n m hm ω₀ δ r M x) := by rfl

@[simp]
theorem reconstructFourierTime_apply (n m : ℕ) (hm : 2 ≤ m) (ω₀ : SpaceVec n) (δ : ℝ)
    (M : ℕ → Spacetime n → SpaceVec n → ℂ) (x : SpaceVec n) (η : ℝ) :
    reconstructFourierTime n m hm ω₀ δ M x η =
      ∑' r : ℕ, (r.factorial : ℂ)⁻¹ •
        (((-Complex.I) ^ r * (η : ℂ) ^ r) • reconTimeMomentTensor n m hm ω₀ δ r M x) := by rfl

/-- Global constructive reconstruction of a trace-free symmetric `m`-tensor field (`3 ≤ n`, `2 ≤ m`,
`c = 1`) from partial-sphere MLRT data `M k · ω'` (`k ≤ m`, `ω' ∈ sphereBall ω₀ δ`), implementing
`Theorem \ref{rec_mt}` (`arXiv:2510.18450`). -/
def reconstructTensor (n m : ℕ) (hm : 2 ≤ m) (ω₀ : SpaceVec n) (δ : ℝ)
    (M : ℕ → Spacetime n → SpaceVec n → ℂ) (tx : Spacetime n) :
    (Spacetime n) [×m]→L[ℝ] ℂ :=
  (2 * Real.pi : ℝ)⁻¹ •
    ∫ η : ℝ, Complex.exp (Complex.I * (tx 0 * η : ℝ)) •
      reconstructFourierTime n m hm ω₀ δ M (spatialPart tx) η

/-- Function-level unfolding of `reconstructTensor`. -/
lemma reconstructTensor_def (n m : ℕ) (hm : 2 ≤ m) (ω₀ : SpaceVec n) (δ : ℝ)
    (M : ℕ → Spacetime n → SpaceVec n → ℂ) :
    reconstructTensor n m hm ω₀ δ M = fun tx ↦
      (2 * Real.pi : ℝ)⁻¹ •
        ∫ η : ℝ, Complex.exp (Complex.I * (tx 0 * η : ℝ)) •
          reconstructFourierTime n m hm ω₀ δ M (spatialPart tx) η := by rfl

@[simp]
theorem reconstructTensor_apply (n m : ℕ) (hm : 2 ≤ m) (ω₀ : SpaceVec n) (δ : ℝ)
    (M : ℕ → Spacetime n → SpaceVec n → ℂ) (tx : Spacetime n) :
    reconstructTensor n m hm ω₀ δ M tx =
      (2 * Real.pi : ℝ)⁻¹ •
        ∫ η : ℝ, Complex.exp (Complex.I * (tx 0 * η : ℝ)) •
          reconstructFourierTime n m hm ω₀ δ M (spatialPart tx) η := by rfl

/-- Locality of `reconstructTensor` on `sphereBall ω₀ δ` for moments `k ≤ m`. -/
theorem reconstructTensor_eq_of_eqOn_sphereBall {n m : ℕ} (hm : 2 ≤ m)
    {ω₀ : SpaceVec n} {δ : ℝ} {M₁ M₂ : ℕ → Spacetime n → SpaceVec n → ℂ}
    (hM : ∀ k ≤ m, ∀ y : Spacetime n, ∀ ω' ∈ sphereBall ω₀ δ, M₁ k y ω' = M₂ k y ω')
    (tx : Spacetime n) :
    reconstructTensor n m hm ω₀ δ M₁ tx = reconstructTensor n m hm ω₀ δ M₂ tx := by
  simp only [reconstructTensor_apply, reconstructFourierTime_apply,
    reconTimeMomentTensor_eq_of_eqOn_sphereBall hm hM]

private lemma lightDir_eq_smul_add {n : ℕ} (t : ℝ) (x : SpaceVec n) :
    lightDir t x = t • EuclideanSpace.single 0 (1 : ℝ) + lightDir 0 x := by
  ext i; refine Fin.cases ?_ ?_ i <;> simp

private lemma abs_gt_of_notMem_Icc_rec {S s : ℝ} (hs : s ∉ Icc (-S) S) : S < |s| := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hs
  rcases hs with h | h
  · exact lt_abs.mpr (Or.inr (by linarith))
  · exact lt_abs.mpr (Or.inl h)

/-- Full constructive recovery (`Theorem \ref{rec_mt}` of `arXiv:2510.18450`): for `3 ≤ n`, `2 ≤ m`,
`0 < δ`, `‖ω₀‖ = 1`, smooth compactly supported symmetric `f`, and `JOpSub n 1 hm (f tx) = 0`,
`reconstructTensor` recovers `f tx` everywhere from `(mlrt 1 m k f)` (`k ≤ m`) on
`sphereBall ω₀ δ`. -/
theorem rec_mt {n m : ℕ} (hn : 3 ≤ n) (hm : 2 ≤ m) {δ : ℝ} (hδ : 0 < δ)
    {ω₀ : SpaceVec n} (hω₀ : ‖ω₀‖ = 1) {f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hf : IsSmoothCompactSymTensor n m f)
    (hJ : ∀ tx : Spacetime n, JOpSub n 1 hm (f tx) = 0) (tx : Spacetime n) :
    reconstructTensor n m hm ω₀ δ (fun k ↦ mlrt 1 m k f) tx = f tx := by
  let x : SpaceVec n := spatialPart tx
  let h : ℝ → (Spacetime n) [×m]→L[ℝ] ℂ := fun t ↦ f (lightDir t x)
  have hh_cd : ContDiff ℝ (⊤ : ℕ∞) h := by
    have hline : (fun t : ℝ ↦ lightDir t x) =
        fun t ↦ t • EuclideanSpace.single 0 (1 : ℝ) + lightDir 0 x :=
      funext fun t ↦ lightDir_eq_smul_add t x
    change ContDiff ℝ (⊤ : ℕ∞) (f ∘ fun t : ℝ ↦ lightDir t x)
    rw [hline]
    exact hf.contDiff.comp ((contDiff_id.smul contDiff_const).add contDiff_const)
  have hh_cont : Continuous h := hh_cd.continuous
  obtain ⟨R, _, hvan, _⟩ := exists_time_and_space_cutoff hf
  have hh_cpt : HasCompactSupport h :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
      fun t ht ↦ by_contra fun hnot ↦ ht (hvan x t (abs_gt_of_notMem_Icc_rec hnot))
  have hh_int : Integrable h volume := hh_cont.integrable_of_hasCompactSupport hh_cpt
  have hF_int : Integrable (unnormFourier h) volume := integrable_unnormFourier hh_cd hh_cpt
  have hfour : ∀ η : ℝ,
      reconstructFourierTime n m hm ω₀ δ (fun k ↦ mlrt 1 m k f) (spatialPart tx) η =
        unnormFourier h η := by
    intro η
    rw [reconstructFourierTime_apply, unnormFourier_eq_tsum_iteratedFDeriv hh_int hh_cpt 0 η]
    refine tsum_congr fun r ↦ ?_
    congr 1
    rw [sub_zero, iteratedFDeriv_unnormFourier hh_int hh_cpt r 0 (fun _ ↦ η)]
    have hint_eq :
        (fun t : ℝ ↦ ((-Complex.I) ^ r * ∏ _ : Fin r, (⟪t, η⟫_ℝ : ℂ)) •
          Complex.exp (-Complex.I * (⟪t, (0 : ℝ)⟫_ℝ : ℂ)) • h t) =
        fun t : ℝ ↦ ((-Complex.I) ^ r * (η : ℂ) ^ r) • ((t : ℂ) ^ r • h t) := by
      ext t
      have hinner0 : ⟪t, (0 : ℝ)⟫_ℝ = 0 := inner_zero_right t
      have hinnerη : ⟪t, η⟫_ℝ = t * η := by
        rw [RCLike.inner_apply, conj_trivial, mul_comm]
      rw [hinner0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, hinnerη,
        Finset.prod_const, Finset.card_fin, Complex.ofReal_mul, mul_pow, smul_smul]
      congr 1
      ring
    rw [hint_eq, integral_smul, ← timeMomentTensor_apply r f x,
      reconTimeMomentTensor_eq hn hm hδ hω₀ hf hJ r x]
  rw [reconstructTensor_apply]
  simp_rw [hfour]
  have hinv := fourierInv_unnormFourier_eq hh_cont hh_int hF_int (tx 0)
  rw [Module.finrank_self, pow_one] at hinv
  have hinner_eq : ∀ η : ℝ, ⟪tx 0, η⟫_ℝ = tx 0 * η := fun η ↦ by
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  simp_rw [hinner_eq] at hinv
  rw [hinv]
  exact congrArg f (spacetime_eq_lightDir tx).symm

end GlobalTensorReconstruction

section Counterexamples

/-- Literal `\Psi_1^{(m),(k),(i)}` from `main_mlrt_final.tex:1076` (with the wrong sign on the
entire bracketed difference relative to `mlrt_slice_eq_neg_zero_slice_add_rem`). -/
def paperMtPsi1Lit {n : ℕ} (m : ℕ) (M_k M_k1 : Spacetime n → SpaceVec n → ℂ)
    (tx : Spacetime n) (ω : SpaceVec n) (i : Fin n) : ℂ :=
  ((m : ℂ))⁻¹ *
      (fderiv ℝ (fun y ↦ M_k1 y ω) tx (EuclideanSpace.single (Fin.succ i) 1) -
        (ω i : ℂ) * ∑ j : Fin n, (ω j : ℂ) *
          fderiv ℝ (fun y ↦ M_k1 y ω) tx (EuclideanSpace.single (Fin.succ j) 1) -
        tangGradSphere (fun ω' ↦ M_k tx ω') ω i) +
    (ω i : ℂ) * M_k tx ω

/-- Function-level unfolding of `paperMtPsi1Lit`. -/
lemma paperMtPsi1Lit_def {n : ℕ} (m : ℕ) (M_k M_k1 : Spacetime n → SpaceVec n → ℂ)
    (tx : Spacetime n) (ω : SpaceVec n) :
    paperMtPsi1Lit m M_k M_k1 tx ω = fun i ↦
      ((m : ℂ))⁻¹ *
          (fderiv ℝ (fun y ↦ M_k1 y ω) tx (EuclideanSpace.single (Fin.succ i) 1) -
            (ω i : ℂ) * ∑ j : Fin n, (ω j : ℂ) *
              fderiv ℝ (fun y ↦ M_k1 y ω) tx (EuclideanSpace.single (Fin.succ j) 1) -
            tangGradSphere (fun ω' ↦ M_k tx ω') ω i) +
        (ω i : ℂ) * M_k tx ω := by rfl

@[simp]
theorem paperMtPsi1Lit_apply {n : ℕ} (m : ℕ) (M_k M_k1 : Spacetime n → SpaceVec n → ℂ)
    (tx : Spacetime n) (ω : SpaceVec n) (i : Fin n) :
    paperMtPsi1Lit m M_k M_k1 tx ω i =
      ((m : ℂ))⁻¹ *
          (fderiv ℝ (fun y ↦ M_k1 y ω) tx (EuclideanSpace.single (Fin.succ i) 1) -
            (ω i : ℂ) * ∑ j : Fin n, (ω j : ℂ) *
              fderiv ℝ (fun y ↦ M_k1 y ω) tx (EuclideanSpace.single (Fin.succ j) 1) -
            tangGradSphere (fun ω' ↦ M_k tx ω') ω i) +
        (ω i : ℂ) * M_k tx ω := by rfl

/-- Literal `\Psi_2^{(m),(k)}` from `main_mlrt_final.tex:1088`. -/
def paperMtPsi2Lit {n : ℕ} (m : ℕ) (M_k M_k1 : Spacetime n → SpaceVec n → ℂ)
    (tx : Spacetime n) (ω : SpaceVec n) : ℂ :=
  (2 * (m : ℂ) + (n : ℂ) - 3)⁻¹ *
    (∑ i : Fin n, tangGradSphere (fun ω' ↦ paperMtPsi1Lit m M_k M_k1 tx ω' i) ω i -
      ∑ i : Fin n, fderiv ℝ (fun y ↦ paperMtPsi1Lit m M_k M_k1 y ω i) tx
        (EuclideanSpace.single (Fin.succ i) 1) +
      ∑ i : Fin n, ∑ j : Fin n, (ω i : ℂ) * (ω j : ℂ) *
        fderiv ℝ (fun y ↦ paperMtPsi1Lit m M_k M_k1 y ω i) tx
          (EuclideanSpace.single (Fin.succ j) 1))

/-- Function-level unfolding of `paperMtPsi2Lit`. -/
lemma paperMtPsi2Lit_def {n : ℕ} (m : ℕ) (M_k M_k1 : Spacetime n → SpaceVec n → ℂ)
    (tx : Spacetime n) :
    paperMtPsi2Lit m M_k M_k1 tx = fun ω ↦
      (2 * (m : ℂ) + (n : ℂ) - 3)⁻¹ *
        (∑ i : Fin n, tangGradSphere (fun ω' ↦ paperMtPsi1Lit m M_k M_k1 tx ω' i) ω i -
          ∑ i : Fin n, fderiv ℝ (fun y ↦ paperMtPsi1Lit m M_k M_k1 y ω i) tx
            (EuclideanSpace.single (Fin.succ i) 1) +
          ∑ i : Fin n, ∑ j : Fin n, (ω i : ℂ) * (ω j : ℂ) *
            fderiv ℝ (fun y ↦ paperMtPsi1Lit m M_k M_k1 y ω i) tx
              (EuclideanSpace.single (Fin.succ j) 1)) := by rfl

@[simp]
theorem paperMtPsi2Lit_apply {n : ℕ} (m : ℕ) (M_k M_k1 : Spacetime n → SpaceVec n → ℂ)
    (tx : Spacetime n) (ω : SpaceVec n) :
    paperMtPsi2Lit m M_k M_k1 tx ω =
      (2 * (m : ℂ) + (n : ℂ) - 3)⁻¹ *
        (∑ i : Fin n, tangGradSphere (fun ω' ↦ paperMtPsi1Lit m M_k M_k1 tx ω' i) ω i -
          ∑ i : Fin n, fderiv ℝ (fun y ↦ paperMtPsi1Lit m M_k M_k1 y ω i) tx
            (EuclideanSpace.single (Fin.succ i) 1) +
          ∑ i : Fin n, ∑ j : Fin n, (ω i : ℂ) * (ω j : ℂ) *
            fderiv ℝ (fun y ↦ paperMtPsi1Lit m M_k M_k1 y ω i) tx
              (EuclideanSpace.single (Fin.succ j) 1)) := by rfl

private def cexBump : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
private def cexVec : Spacetime 3 := lightDir 1 (EuclideanSpace.single (0 : Fin 3) 1)
private def cexDir : SpaceVec 3 := EuclideanSpace.single (1 : Fin 3) 1
private def cexI0 : ℝ := ∫ s : ℝ, cexBump (2 * s ^ 2)

private def cexTensor : (Spacetime 3) [×3]→L[ℝ] ℂ :=
  (ContinuousMultilinearMap.mkPiRing ℝ (Fin 3) (1 : ℂ)).compContinuousLinearMap
    (fun _ ↦ innerSL ℝ cexVec)

private def cexField : Spacetime 3 → (Spacetime 3) [×3]→L[ℝ] ℂ :=
  fun tx ↦ (cexBump (‖tx‖ ^ 2) : ℝ) • cexTensor

private lemma cexVec_apply_zero : cexVec 0 = 1 := lightDir_apply_zero 1 _
private lemma cexVec_apply_succ (i : Fin 3) :
    cexVec (Fin.succ i) = EuclideanSpace.single (0 : Fin 3) (1 : ℝ) i :=
  lightDir_apply_succ 1 _ i

private lemma cexTensor_apply (v : Fin 3 → Spacetime 3) :
    cexTensor v = ((∏ j : Fin 3, ⟪cexVec, v j⟫_ℝ : ℝ) : ℂ) := by
  simp [cexTensor, Complex.real_smul]

private lemma cexDir_norm : ‖cexDir‖ = 1 := by simp [cexDir]

private lemma hasDerivAt_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F} {x₀ v : E}
    (hG : DifferentiableAt ℝ G x₀) :
    HasDerivAt (fun t : ℝ ↦ G (x₀ + t • v)) (fderiv ℝ G x₀ v) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ x₀ + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₀
  have hGx : HasFDerivAt G (fderiv ℝ G x₀) (x₀ + (0 : ℝ) • v) := by simpa using hG.hasFDerivAt
  simpa [Function.comp_def] using hGx.comp_hasDerivAt 0 hline

private lemma deriv_zero_of_even {φ : ℝ → ℂ} {d : ℂ} (hφ : HasDerivAt φ d 0)
    (heven : ∀ t : ℝ, φ (-t) = φ t) : d = 0 := by
  have hφ0 : HasDerivAt φ d (-0) := by simpa using hφ
  have hneg : HasDerivAt (fun t : ℝ ↦ φ (-t)) (-d) 0 := by
    simpa [Function.comp_def] using hφ0.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  rw [show (fun t : ℝ ↦ φ (-t)) = φ from funext heven] at hneg
  have h2 : (2 : ℂ) * d = 0 := by linear_combination hφ.unique hneg
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma cexField_isSmoothCompactSymTensor : IsSmoothCompactSymTensor 3 3 cexField := by
  have hcd : ContDiff ℝ (⊤ : ℕ∞) cexField := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun tx : Spacetime 3 ↦ (cexBump (‖tx‖ ^ 2) : ℝ) • cexTensor)
    simp_rw [fun tx : Spacetime 3 ↦ (real_inner_self_eq_norm_sq tx).symm]
    exact (cexBump.contDiff.comp (ContDiff.inner ℝ contDiff_id contDiff_id)).smul contDiff_const
  have hcpt : HasCompactSupport cexField := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Spacetime 3) 2)
      fun tx htx ↦ ?_
    rw [Function.mem_support] at htx; rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt; rw [not_le] at hlt
    have hnot : (‖tx‖ ^ 2 : ℝ) ∉ Function.support cexBump := by
      rw [cexBump.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg _), show cexBump.rOut = 2 from rfl, not_lt]; nlinarith
    exact htx (by simp [cexField, Function.notMem_support.mp hnot])
  refine ⟨hcd, hcpt, fun tx ↦ (mem_symmetricTensorSpace_iff).mpr fun σ v ↦ ?_⟩
  rw [cexField, smul_apply, smul_apply, cexTensor_apply, cexTensor_apply]
  congr 2; exact Equiv.prod_comp σ fun j ↦ ⟪cexVec, v j⟫_ℝ

private lemma cexField_traceFree (tx : Spacetime 3) :
    JOpSub 3 1 (by omega : 2 ≤ 3) (cexField tx) = 0 := by
  refine tensorComp_ext (funext fun idx ↦ ?_)
  rw [tensorComp_zero, Pi.zero_apply, JOpSub_add_two, JOp_tensorComp_apply]
  have hsnoc : ∀ q : Fin 4, Fin.snoc (Fin.snoc idx q) q = ![idx 0, q, q] := fun q ↦ by
    funext j; fin_cases j <;> rfl
  have hcomp : ∀ q : Fin 4, tensorComp (cexField tx) (Fin.snoc (Fin.snoc idx q) q) =
      (cexBump (‖tx‖ ^ 2) : ℂ) * (cexVec (idx 0) : ℂ) * (cexVec q : ℂ) ^ 2 := fun q ↦ by
    rw [hsnoc q, tensorComp_apply, cexField, smul_apply, cexTensor_apply, Complex.real_smul,
      Fin.prod_univ_three]
    simp [EuclideanSpace.inner_single_right]; ring
  simp_rw [hcomp, Fin.sum_univ_three, cexVec_apply_zero, cexVec_apply_succ]
  simp [EuclideanSpace.single]

private lemma cexI0_pos : 0 < cexI0 := by
  have hcont : Continuous (fun s : ℝ ↦ cexBump (2 * s ^ 2)) :=
    cexBump.continuous.comp (continuous_const.mul (continuous_pow 2))
  have hcpt : HasCompactSupport (fun s : ℝ ↦ cexBump (2 * s ^ 2)) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
      fun s hs ↦ by_contra fun hnot ↦ ?_
    have hgt := abs_gt_of_notMem_Icc_rec hnot
    have hsq : (1 : ℝ) ≤ s ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
    have hnot_b : (2 * s ^ 2 : ℝ) ∉ Function.support cexBump := by
      rw [cexBump.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), show cexBump.rOut = 2 from rfl, not_lt]; linarith
    exact (Function.mem_support.mp hs) (Function.notMem_support.mp hnot_b)
  rw [cexI0, integral_pos_iff_support_of_nonneg (fun _ ↦ cexBump.nonneg)
    (hcont.integrable_of_hasCompactSupport hcpt)]
  exact (isOpen_ne_fun hcont continuous_const).measure_pos volume
    ⟨0, show cexBump (2 * (0 : ℝ) ^ 2) ≠ 0 by
      rw [sq, mul_zero, mul_zero, cexBump.one_of_mem_closedBall (by simp [cexBump])]
      exact one_ne_zero⟩

private lemma inner_cexVec_lightDir (ω' : SpaceVec 3) : ⟪cexVec, lightDir 1 ω'⟫_ℝ = 1 + ω' 0 := by
  rw [cexVec, inner_lightDir_eq_spatial, lightDir_apply_zero, spatialPart_lightDir, mul_one,
    EuclideanSpace.inner_single_left, conj_trivial, one_mul]

private lemma mlrt_cexField_zero_eval {ω' : SpaceVec 3} (hω' : ‖ω'‖ = 1) :
    mlrt 1 3 0 cexField 0 ω' = (cexI0 : ℂ) * (1 + (ω' 0 : ℂ)) ^ 3 := by
  rw [mlrt_apply]
  have hpt : ∀ s : ℝ, (s : ℂ) ^ 0 * cexField (0 + s • lightDir 1 ω') (fun _ ↦ lightDir 1 ω') =
      (1 + (ω' 0 : ℂ)) ^ 3 * (cexBump (2 * s ^ 2) : ℂ) := fun s ↦ by
    have hnorm_sq : ‖0 + s • lightDir 1 ω'‖ ^ 2 = 2 * s ^ 2 := by
      rw [zero_add, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_lightDir, hω']; ring
    rw [pow_zero, one_mul, cexField, smul_apply, cexTensor_apply, hnorm_sq, Complex.real_smul,
      Finset.prod_const, Finset.card_fin, inner_cexVec_lightDir]; push_cast; ring
  simp_rw [hpt, integral_const_mul]
  rw [show (∫ s : ℝ, (cexBump (2 * s ^ 2) : ℂ)) = (cexI0 : ℂ) from integral_ofReal]; ring

private lemma mlrt_cexField_slice_eval (p : Fin 4) :
    mlrt 1 2 0 (fun y ↦ tensorSlice (cexField y) p) 0 cexDir = (cexI0 : ℂ) * (cexVec p : ℂ) := by
  rw [mlrt_apply]
  have hsnoc : Fin.snoc (fun _ : Fin 2 ↦ lightDir 1 cexDir) (EuclideanSpace.single p (1 : ℝ)) =
      ![lightDir 1 cexDir, lightDir 1 cexDir, EuclideanSpace.single p (1 : ℝ)] := by
    funext j; fin_cases j <;> rfl
  have hpt : ∀ s : ℝ, (s : ℂ) ^ 0 * tensorSlice (cexField (0 + s • lightDir 1 cexDir)) p
        (fun _ ↦ lightDir 1 cexDir) =
      (cexVec p : ℂ) * (cexBump (2 * s ^ 2) : ℂ) := fun s ↦ by
    have hnorm_sq : ‖0 + s • lightDir 1 cexDir‖ ^ 2 = 2 * s ^ 2 := by
      rw [zero_add, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_lightDir, cexDir_norm]
      ring
    rw [pow_zero, one_mul, tensorSlice_apply, hsnoc, cexField, smul_apply, cexTensor_apply,
      hnorm_sq, Complex.real_smul, Fin.prod_univ_three]
    change (cexBump (2 * s ^ 2) : ℂ) * ((⟪cexVec, lightDir 1 cexDir⟫_ℝ *
      ⟪cexVec, lightDir 1 cexDir⟫_ℝ * ⟪cexVec, EuclideanSpace.single p (1 : ℝ)⟫_ℝ : ℝ) : ℂ) = _
    rw [inner_cexVec_lightDir, show cexDir 0 = 0 by simp [cexDir], add_zero,
      EuclideanSpace.inner_single_right, conj_trivial, one_mul]; push_cast; ring
  simp_rw [hpt, integral_const_mul]
  rw [show (∫ s : ℝ, (cexBump (2 * s ^ 2) : ℂ)) = (cexI0 : ℂ) from integral_ofReal]; ring

private lemma mlrt_cexField_one_vanish_of_orth {ω' : SpaceVec 3} {v : Spacetime 3}
    (hv : ⟪v, lightDir 1 ω'⟫_ℝ = 0) (t : ℝ) : mlrt 1 3 1 cexField (t • v) ω' = 0 := by
  rw [mlrt_apply]
  let g : ℝ → ℂ := fun s ↦
    (s : ℂ) ^ 1 * cexField (t • v + s • lightDir 1 ω') (fun _ ↦ lightDir 1 ω')
  have hodd : ∀ s : ℝ, g (-s) = -g s := fun s ↦ by
    have hnorm_eq : ‖t • v + (-s) • lightDir 1 ω'‖ ^ 2 = ‖t • v + s • lightDir 1 ω'‖ ^ 2 := by
      simp only [norm_add_sq_real, inner_smul_left, inner_smul_right, hv, mul_zero, add_zero,
        norm_smul, Real.norm_eq_abs, abs_neg]
    simp only [g, pow_one, cexField, smul_apply, hnorm_eq, Complex.ofReal_neg]; ring
  have heq : (∫ s : ℝ, g s) = -∫ s : ℝ, g s := by
    calc (∫ s : ℝ, g s) = ∫ s : ℝ, g (-s) := (integral_neg_eq_self g (μ := volume)).symm
      _ = -∫ s : ℝ, g s := by simp_rw [hodd]; exact integral_neg g
  have h2 : (2 : ℂ) * ∫ s : ℝ, g s = 0 := by linear_combination heq
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma fderiv_mlrt_cexField_one_zero_of_orth {ω' : SpaceVec 3} {v : Spacetime 3}
    (hv : ⟪v, lightDir 1 ω'⟫_ℝ = 0) :
    fderiv ℝ (fun y ↦ mlrt 1 3 1 cexField y ω') 0 v = 0 := by
  have hcomp := hasDerivAt_line (x₀ := 0) (v := v)
    (differentiable_mlrt_spacetime zero_lt_one 1 cexField_isSmoothCompactSymTensor ω' 0)
  rw [← hcomp.deriv, show (fun t : ℝ ↦ mlrt 1 3 1 cexField (0 + t • v) ω') = 0 from
    funext fun t ↦ by rw [zero_add]; exact mlrt_cexField_one_vanish_of_orth hv t]; simp

private def cexZeroFormula (ω' : SpaceVec 3) : ℂ :=
  (cexI0 : ℂ) * (1 + (ω' 0 : ℂ)) ^ 3

private lemma hasFDerivAt_cexZeroFormula (ω' : SpaceVec 3) :
    HasFDerivAt cexZeroFormula (Complex.ofRealCLM.comp (cexI0 • ((3 * (1 + ω' 0) ^ 2) •
      (EuclideanSpace.proj (0 : Fin 3) : SpaceVec 3 →L[ℝ] ℝ)))) ω' := by
  let P0 : SpaceVec 3 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  have hx0 : HasFDerivAt (fun x : SpaceVec 3 ↦ x 0) P0 ω' := P0.hasFDerivAt
  have hpow : HasFDerivAt (fun x : SpaceVec 3 ↦ (1 + x 0) ^ 3) ((3 * (1 + ω' 0) ^ 2) • P0) ω' := by
    simpa using (hx0.const_add 1).pow 3
  convert Complex.ofRealCLM.hasFDerivAt.comp ω' (hpow.const_smul cexI0) using 1
  ext x; simp [cexZeroFormula]

private lemma tangGradSphere_cexZeroFormula {ω' : SpaceVec 3} (i : Fin 3) :
    tangGradSphere cexZeroFormula ω' i = 3 * (cexI0 : ℂ) * (1 + (ω' 0 : ℂ)) ^ 2 *
      ((if i = 0 then (1 : ℂ) else 0) - (ω' i : ℂ) * (ω' 0 : ℂ)) := by
  rw [tangGradSphere_eq_fderiv_proj, (hasFDerivAt_cexZeroFormula ω').fderiv]
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply, PiLp.proj_apply,
    PiLp.sub_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul,
    Complex.ofRealCLM_apply]
  by_cases hi : i = 0
  · simp [hi, Complex.ofReal_sub, Complex.ofReal_mul]; ring
  · simp [hi, Ne.symm hi, Complex.ofReal_mul]; ring

private def cexPsi1SphereFormula (i : Fin 3) (ω' : SpaceVec 3) : ℂ :=
  (cexI0 : ℂ) * (-(1 + (ω' 0 : ℂ)) ^ 2 *
    ((if i = 0 then (1 : ℂ) else 0) - (ω' i : ℂ) * (ω' 0 : ℂ)) +
    (ω' i : ℂ) * (1 + (ω' 0 : ℂ)) ^ 3)

private lemma paperMtPsi1Lit_eqOn_sphere (i : Fin 3) {ω' : SpaceVec 3} (hω' : ‖ω'‖ = 1) :
    paperMtPsi1Lit 3 (mlrt 1 3 0 cexField) (mlrt 1 3 1 cexField) 0 ω' i =
      cexPsi1SphereFormula i ω' := by
  let v : Spacetime 3 := EuclideanSpace.single (Fin.succ i) (1 : ℝ) - ω' i • lightDir 0 ω'
  have hv_orth : ⟪v, lightDir 1 ω'⟫_ℝ = 0 := by
    rw [inner_sub_left, inner_smul_left, EuclideanSpace.inner_single_left, conj_trivial,
      conj_trivial, one_mul, lightDir_apply_succ, inner_lightDir_eq_spatial, lightDir_apply_zero,
      spatialPart_lightDir, zero_mul, zero_add, real_inner_self_eq_norm_sq, hω', one_pow, mul_one,
      sub_self]
  have hld0 : lightDir (0 : ℝ) ω' = ∑ j : Fin 3, ω' j • EuclideanSpace.single (Fin.succ j) 1 := by
    ext p; refine Fin.cases (by simp) (fun q ↦ by
      simp [lightDir_apply_succ, EuclideanSpace.single, Pi.single_apply]) p
  have hfd_sub : fderiv ℝ (fun y ↦ mlrt 1 3 1 cexField y ω') 0
        (EuclideanSpace.single (Fin.succ i) 1) - (ω' i : ℂ) * ∑ j : Fin 3, (ω' j : ℂ) *
        fderiv ℝ (fun y ↦ mlrt 1 3 1 cexField y ω') 0
          (EuclideanSpace.single (Fin.succ j) 1) = 0 := by
    rw [← fderiv_mlrt_cexField_one_zero_of_orth hv_orth]
    change _ = fderiv ℝ (fun y ↦ mlrt 1 3 1 cexField y ω') 0
      (EuclideanSpace.single (Fin.succ i) (1 : ℝ) - ω' i • lightDir 0 ω')
    rw [map_sub, map_smul, Complex.real_smul, hld0, map_sum]; simp_rw [map_smul, Complex.real_smul]
  have htg_eq : tangGradSphere (fun ω'' ↦ mlrt 1 3 0 cexField 0 ω'') ω' i =
      tangGradSphere cexZeroFormula ω' i :=
    congrFun (tangGradSphere_eq_of_eventuallyEqOn_sphere hω'
      (differentiable_mlrt_dir zero_lt_one 0 cexField_isSmoothCompactSymTensor 0 ω')
      (hasFDerivAt_cexZeroFormula ω').differentiableAt
      (eventually_nhdsWithin_of_forall fun ω'' hω'' ↦
        mlrt_cexField_zero_eval (by simpa using hω''))) i
  rw [paperMtPsi1Lit_apply, hfd_sub, zero_sub, htg_eq, tangGradSphere_cexZeroFormula,
    mlrt_cexField_zero_eval hω']
  dsimp only [cexPsi1SphereFormula]; ring

/-- Source erratum counterexample for `\Psi_1^{(m),(k),(i)}` (`main_mlrt_final.tex:1072-1076`):
the literal sign of the bracketed difference in `paperMtPsi1Lit` fails already at `n = 3`,
`m = 3`, `k = 0`, `i = 0` for a trace-free `f ∈ C_c^∞(ℝ^{1+3}; S^3)`. -/
theorem rec_mt_psi1_literal_false :
    ∃ (f : Spacetime 3 → (Spacetime 3) [×3]→L[ℝ] ℂ) (ω : SpaceVec 3),
      IsSmoothCompactSymTensor 3 3 f ∧ (∀ tx, JOpSub 3 1 (by omega : 2 ≤ 3) (f tx) = 0) ∧
      ‖ω‖ = 1 ∧
      mlrt 1 2 0 (fun y ↦ tensorSlice (f y) (Fin.succ 0)) 0 ω ≠
        -(ω 0 : ℂ) * mlrt 1 2 0 (fun y ↦ tensorSlice (f y) 0) 0 ω +
          paperMtPsi1Lit 3 (mlrt 1 3 0 f) (mlrt 1 3 1 f) 0 ω 0 := by
  refine ⟨cexField, cexDir, cexField_isSmoothCompactSymTensor, cexField_traceFree, cexDir_norm, ?_⟩
  have hpsi1 : paperMtPsi1Lit 3 (mlrt 1 3 0 cexField) (mlrt 1 3 1 cexField) 0 cexDir 0 =
      -(cexI0 : ℂ) := by
    rw [paperMtPsi1Lit_eqOn_sphere 0 cexDir_norm]; simp [cexPsi1SphereFormula, cexDir]
  rw [mlrt_cexField_slice_eval (Fin.succ 0), mlrt_cexField_slice_eval 0, hpsi1,
    cexVec_apply_succ 0, cexVec_apply_zero, show cexDir 0 = 0 from by simp [cexDir],
    show EuclideanSpace.single (0 : Fin 3) (1 : ℝ) 0 = 1 from by simp]
  intro heq; simp only [Complex.ofReal_one, Complex.ofReal_zero] at heq
  have h2 : (2 : ℂ) * (cexI0 : ℂ) = 0 := by linear_combination heq
  exact cexI0_pos.ne' (Complex.ofReal_injective ((mul_eq_zero.mp h2).resolve_left (by norm_num)))

private lemma contDiff_fderiv_fst {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {H : E × F → ℂ} (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    (v : E) : ContDiff ℝ (⊤ : ℕ∞) (fun p : E × F ↦ fderiv ℝ (fun x ↦ H (x, p.2)) p.1 v) := by
  have hfd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ H) := hH.fderiv_right (by simp)
  convert (ContinuousLinearMap.apply ℝ ℂ (v, (0 : F))).contDiff.comp hfd using 1
  ext p; change fderiv ℝ (H ∘ fun x : E ↦ (x, p.2)) p.1 v = _
  have hp : HasFDerivAt (fun x : E ↦ (x, p.2)) ((ContinuousLinearMap.id ℝ E).prod 0) p.1 :=
    (hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const (𝕜 := ℝ) p.2 p.1)
  rw [((hH.differentiable (by simp) p).hasFDerivAt.comp p.1 hp).fderiv]; simp

private lemma contDiff_fderiv_snd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {H : E × F → ℂ} (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    (w : F) : ContDiff ℝ (⊤ : ℕ∞) (fun p : E × F ↦ fderiv ℝ (fun y ↦ H (p.1, y)) p.2 w) :=
  (contDiff_fderiv_fst (hH.comp (contDiff_snd.prodMk contDiff_fst)) w).comp
    (contDiff_snd.prodMk contDiff_fst)

private lemma contDiff_paperMtPsi1Lit_joint (i : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Spacetime 3 × SpaceVec 3 ↦
      paperMtPsi1Lit 3 (mlrt 1 3 0 cexField) (mlrt 1 3 1 cexField) p.1 p.2 i) := by
  have hH0 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Spacetime 3 × SpaceVec 3 ↦ mlrt 1 3 0 cexField p.1 p.2) :=
    contDiff_mlrt zero_lt_one 0 cexField_isSmoothCompactSymTensor
  have hH1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Spacetime 3 × SpaceVec 3 ↦ mlrt 1 3 1 cexField p.1 p.2) :=
    contDiff_mlrt zero_lt_one 1 cexField_isSmoothCompactSymTensor
  have hcoord : ∀ j : Fin 3,
      ContDiff ℝ (⊤ : ℕ∞) (fun p : Spacetime 3 × SpaceVec 3 ↦ (p.2 j : ℂ)) := fun j ↦
    Complex.ofRealCLM.contDiff.comp
      ((EuclideanSpace.proj j : SpaceVec 3 →L[ℝ] ℝ).contDiff.comp contDiff_snd)
  have hfd : ∀ j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun p : Spacetime 3 × SpaceVec 3 ↦
      fderiv ℝ (fun y ↦ mlrt 1 3 1 cexField y p.2) p.1 (EuclideanSpace.single (Fin.succ j) 1)) :=
    fun j ↦ contDiff_fderiv_fst hH1 (EuclideanSpace.single (Fin.succ j) 1)
  have hdir0 : ∀ j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun p : Spacetime 3 × SpaceVec 3 ↦
      fderiv ℝ (fun ω' ↦ mlrt 1 3 0 cexField p.1 ω') p.2 (EuclideanSpace.single j 1)) :=
    fun j ↦ contDiff_fderiv_snd hH0 (EuclideanSpace.single j 1)
  have htg : ContDiff ℝ (⊤ : ℕ∞) (fun p : Spacetime 3 × SpaceVec 3 ↦
      tangGradSphere (fun ω' ↦ mlrt 1 3 0 cexField p.1 ω') p.2 i) := by
    simp only [tangGradSphere_def]
    exact (hdir0 i).sub ((hcoord i).mul (ContDiff.sum fun j _ ↦ (hcoord j).mul (hdir0 j)))
  simp only [paperMtPsi1Lit_apply]
  exact (contDiff_const.mul (((hfd i).sub ((hcoord i).mul (ContDiff.sum fun j _ ↦
    (hcoord j).mul (hfd j)))).sub htg)).add ((hcoord i).mul hH0)

private lemma contDiff_cexPsi1SphereFormula (i : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (cexPsi1SphereFormula i) := by
  have hcoord : ∀ j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun ω' : SpaceVec 3 ↦ (ω' j : ℂ)) :=
    fun j ↦ Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj j : SpaceVec 3 →L[ℝ] ℝ).contDiff
  change ContDiff ℝ (⊤ : ℕ∞) (fun ω' : SpaceVec 3 ↦ (cexI0 : ℂ) * (-(1 + (ω' 0 : ℂ)) ^ 2 *
    ((if i = 0 then (1 : ℂ) else 0) - (ω' i : ℂ) * (ω' 0 : ℂ)) +
    (ω' i : ℂ) * (1 + (ω' 0 : ℂ)) ^ 3))
  exact contDiff_const.mul (((((contDiff_const.add (hcoord 0)).pow 2).neg).mul
    (contDiff_const.sub ((hcoord i).mul (hcoord 0)))).add
    ((hcoord i).mul ((contDiff_const.add (hcoord 0)).pow 3)))

private lemma sum_tangGradSphere_paperMtPsi1Lit_eq_zero :
    ∑ i : Fin 3, tangGradSphere (fun ω' ↦
      paperMtPsi1Lit 3 (mlrt 1 3 0 cexField) (mlrt 1 3 1 cexField) 0 ω' i) cexDir i = 0 := by
  have heq : ∀ i : Fin 3, tangGradSphere (fun ω' ↦
        paperMtPsi1Lit 3 (mlrt 1 3 0 cexField) (mlrt 1 3 1 cexField) 0 ω' i) cexDir i =
      tangGradSphere (cexPsi1SphereFormula i) cexDir i := fun i ↦
    congrFun (tangGradSphere_eq_of_eventuallyEqOn_sphere cexDir_norm
      (((contDiff_paperMtPsi1Lit_joint i).comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp) cexDir)
      ((contDiff_cexPsi1SphereFormula i).differentiable (by simp) cexDir)
      (eventually_nhdsWithin_of_forall fun ω' hω' ↦
        paperMtPsi1Lit_eqOn_sphere i (by simpa using hω'))) i
  have ht0 : tangGradSphere (cexPsi1SphereFormula 0) cexDir 0 = -(cexI0 : ℂ) := by
    rw [tangGradSphere_eq_fderiv_proj, show cexDir 0 = 0 from by simp [cexDir], zero_smul, sub_zero]
    have hcomp := hasDerivAt_line (x₀ := cexDir) (v := EuclideanSpace.single (0 : Fin 3) 1)
      ((contDiff_cexPsi1SphereFormula 0).differentiable (by simp) cexDir)
    have hrem : HasDerivAt (fun t : ℝ ↦ t * (t * (3 + 5 * t + 2 * t ^ 2))) 0 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).fun_mul
        (by fun_prop : DifferentiableAt ℝ (fun t : ℝ ↦ t * (3 + 5 * t + 2 * t ^ 2)) 0).hasDerivAt
    have hg : HasDerivAt (fun t : ℝ ↦ cexI0 * ((-1 - t) + t * (t * (3 + 5 * t + 2 * t ^ 2))))
        (-cexI0) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).const_sub (-1 : ℝ)).fun_add hrem).const_mul cexI0)
    have hgC : HasDerivAt (fun t : ℝ ↦ ((cexI0 * ((-1 - t) +
        t * (t * (3 + 5 * t + 2 * t ^ 2))) : ℝ) : ℂ)) (-(cexI0 : ℂ)) 0 := by
      simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hg
    rw [show (fun t : ℝ ↦ cexPsi1SphereFormula 0 (cexDir + t • EuclideanSpace.single (0 : Fin 3) 1))
        = fun t : ℝ ↦ ((cexI0 * ((-1 - t) + t * (t * (3 + 5 * t + 2 * t ^ 2))) : ℝ) : ℂ) from
      funext fun t ↦ by
        simp only [cexPsi1SphereFormula, cexDir, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          EuclideanSpace.single, PiLp.single_apply]; push_cast; ring] at hcomp
    exact hcomp.unique hgC
  have ht1 : tangGradSphere (cexPsi1SphereFormula 1) cexDir 1 = 0 := by
    rw [tangGradSphere_eq_fderiv_proj, show cexDir 1 = 1 from by simp [cexDir], one_smul,
      show EuclideanSpace.single (1 : Fin 3) (1 : ℝ) - cexDir = 0 from by simp [cexDir], map_zero]
  have ht2 : tangGradSphere (cexPsi1SphereFormula 2) cexDir 2 = (cexI0 : ℂ) := by
    rw [tangGradSphere_eq_fderiv_proj, show cexDir 2 = 0 from by simp [cexDir], zero_smul, sub_zero]
    have hcomp := hasDerivAt_line (x₀ := cexDir) (v := EuclideanSpace.single (2 : Fin 3) 1)
      ((contDiff_cexPsi1SphereFormula 2).differentiable (by simp) cexDir)
    have hgC : HasDerivAt (fun t : ℝ ↦ ((cexI0 * t : ℝ) : ℂ)) (cexI0 : ℂ) 0 := by
      simpa [Function.comp_def] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_id (0 : ℝ)).const_mul cexI0)
    rw [show (fun t : ℝ ↦ cexPsi1SphereFormula 2 (cexDir + t • EuclideanSpace.single (2 : Fin 3) 1))
        = fun t : ℝ ↦ ((cexI0 * t : ℝ) : ℂ) from
      funext fun t ↦ by simp [cexPsi1SphereFormula, cexDir]] at hcomp
    exact hcomp.unique hgC
  simp_rw [heq, Fin.sum_univ_three]; rw [ht0, ht1, ht2]; ring

private lemma mlrt_cexField_zero_neg (y : Spacetime 3) (ω' : SpaceVec 3) :
    mlrt 1 3 0 cexField (-y) ω' = mlrt 1 3 0 cexField y ω' := by
  rw [mlrt_apply, mlrt_apply]; simp only [pow_zero, one_mul]
  rw [← integral_neg_eq_self (μ := volume)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [show -y + (-s) • lightDir 1 ω' = -(y + s • lightDir 1 ω') from by rw [neg_smul, ← neg_add]]
  simp only [cexField, smul_apply, norm_neg]

private lemma fderiv_paperMtPsi1Lit_zero_of_ne {i : Fin 3} (hi : i ≠ 1) :
    fderiv ℝ (fun y ↦ paperMtPsi1Lit 3 (mlrt 1 3 0 cexField) (mlrt 1 3 1 cexField) y cexDir i) 0
      (EuclideanSpace.single (Fin.succ i) 1) = 0 := by
  let P : Spacetime 3 → SpaceVec 3 → Fin 3 → ℂ :=
    paperMtPsi1Lit 3 (mlrt 1 3 0 cexField) (mlrt 1 3 1 cexField)
  let v : Spacetime 3 := EuclideanSpace.single (Fin.succ i) 1
  have hdiff : DifferentiableAt ℝ (fun y ↦ P y cexDir i) 0 :=
    ((contDiff_paperMtPsi1Lit_joint i).comp (contDiff_id.prodMk contDiff_const)).differentiable
      (by simp) 0
  have hφ : HasDerivAt (fun t : ℝ ↦ P (t • v) cexDir i)
      (fderiv ℝ (fun y ↦ P y cexDir i) 0 v) 0 := by
    simpa [zero_add] using hasDerivAt_line (x₀ := 0) (v := v) hdiff
  have heven : ∀ t : ℝ, P ((-t) • v) cexDir i = P (t • v) cexDir i := fun t ↦ by
    have hωi : cexDir i = 0 := by simp [cexDir, Ne.symm hi]
    have hv_orth : ⟪v, lightDir 1 cexDir⟫_ℝ = 0 := by
      rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul, lightDir_apply_succ]; exact hωi
    have hfd_t (s : ℝ) : fderiv ℝ (fun z ↦ mlrt 1 3 1 cexField z cexDir) (s • v) v = 0 := by
      have hscomp := hasDerivAt_line (x₀ := s • v) (v := v)
        (differentiable_mlrt_spacetime zero_lt_one 1 cexField_isSmoothCompactSymTensor cexDir
          (s • v))
      have hszero : (fun r : ℝ ↦ mlrt 1 3 1 cexField (s • v + r • v) cexDir) = 0 :=
        funext fun r ↦ by rw [← add_smul]; exact mlrt_cexField_one_vanish_of_orth hv_orth (s + r)
      rw [← hscomp.deriv, hszero]; simp
    have htg_neg : tangGradSphere (fun ω' ↦ mlrt 1 3 0 cexField ((-t) • v) ω') cexDir i =
        tangGradSphere (fun ω' ↦ mlrt 1 3 0 cexField (t • v) ω') cexDir i := by
      simp_rw [neg_smul, mlrt_cexField_zero_neg]
    simp only [P, paperMtPsi1Lit_apply, hωi, Complex.ofReal_zero, zero_mul, sub_zero, add_zero]
    rw [hfd_t (-t), hfd_t t, htg_neg]
  exact deriv_zero_of_even hφ heven

/-- Source erratum counterexample for `\Psi_2^{(m),(k)}` (`main_mlrt_final.tex:1085-1088`):
the literal formula `paperMtPsi2Lit` fails at `n = 3`, `m = 3`, `k = 0` for a trace-free
`f ∈ C_c^∞(ℝ^{1+3}; S^3)`. -/
theorem rec_mt_psi2_literal_false :
    ∃ (f : Spacetime 3 → (Spacetime 3) [×3]→L[ℝ] ℂ) (ω : SpaceVec 3),
      IsSmoothCompactSymTensor 3 3 f ∧ (∀ tx, JOpSub 3 1 (by omega : 2 ≤ 3) (f tx) = 0) ∧
      ‖ω‖ = 1 ∧
      mlrt 1 2 0 (fun y ↦ tensorSlice (f y) 0) 0 ω ≠
        paperMtPsi2Lit 3 (mlrt 1 3 0 f) (mlrt 1 3 1 f) 0 ω := by
  refine ⟨cexField, cexDir, cexField_isSmoothCompactSymTensor, cexField_traceFree, cexDir_norm, ?_⟩
  let P : Spacetime 3 → SpaceVec 3 → Fin 3 → ℂ :=
    paperMtPsi1Lit 3 (mlrt 1 3 0 cexField) (mlrt 1 3 1 cexField)
  have hlhs : mlrt 1 2 0 (fun y ↦ tensorSlice (cexField y) 0) 0 cexDir = (cexI0 : ℂ) := by
    rw [mlrt_cexField_slice_eval 0, cexVec_apply_zero, Complex.ofReal_one, mul_one]
  have hpsi2 : paperMtPsi2Lit 3 (mlrt 1 3 0 cexField) (mlrt 1 3 1 cexField) 0 cexDir = 0 := by
    rw [paperMtPsi2Lit_apply, sum_tangGradSphere_paperMtPsi1Lit_eq_zero, zero_sub]
    have hsum1 : (∑ i : Fin 3, fderiv ℝ (fun y ↦ P y cexDir i) 0
          (EuclideanSpace.single (Fin.succ i) 1)) =
        fderiv ℝ (fun y ↦ P y cexDir 1) 0 (EuclideanSpace.single (Fin.succ (1 : Fin 3)) 1) := by
      rw [Fin.sum_univ_three, fderiv_paperMtPsi1Lit_zero_of_ne (show (0 : Fin 3) ≠ 1 by decide),
        fderiv_paperMtPsi1Lit_zero_of_ne (show (2 : Fin 3) ≠ 1 by decide), zero_add, add_zero]
    have hsum2 : (∑ i : Fin 3, ∑ j : Fin 3, (cexDir i : ℂ) * (cexDir j : ℂ) *
          fderiv ℝ (fun y ↦ P y cexDir i) 0 (EuclideanSpace.single (Fin.succ j) 1)) =
        fderiv ℝ (fun y ↦ P y cexDir 1) 0 (EuclideanSpace.single (Fin.succ (1 : Fin 3)) 1) := by
      simp only [Fin.sum_univ_three, show cexDir 0 = 0 from by simp [cexDir],
        show cexDir 1 = 1 from by simp [cexDir], show cexDir 2 = 0 from by simp [cexDir],
        Complex.ofReal_zero, Complex.ofReal_one]; ring
    rw [hsum1, hsum2, neg_add_cancel, mul_zero]
  rw [hlhs, hpsi2]; exact Complex.ofReal_ne_zero.mpr cexI0_pos.ne'

end Counterexamples

end Papers.arxiv_2510_18450
