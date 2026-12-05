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
public import Papers.arxiv_2508_12938.AnglePerturbation
public import Papers.arxiv_2508_12938.JordanBlockReduction

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Strong Convexity in `S`, Repaired Theorem 6, and Analytic `C*(S)` Lower Bound

Section 3.6 and Appendix Section 7 (`lines 2436–2495`) of `arXiv:2508.12938v1`:
attainable CHSH score interval `[-‖CHSH‖_op, ‖CHSH‖_op]`, fixed-angle `(μ / 16)`-strong
convexity of `n*(φ_A, φ_B, S)` in `S`, strong-convexity Jensen inequality, repaired Theorem 6
with `- μ / 2` shift and `(log 2)⁻¹` factor (plus unshifted counterexample), and end-to-end
analytical lower bounds on `C*(S)` and `asymptoticKeyRate`.
-/

public section
noncomputable section
open scoped ComplexOrder InnerProductSpace Kronecker Matrix
namespace Papers.arxiv_2508_12938

private lemma traceless_symm_fin_two_sq {𝕜 : Type*} [RCLike 𝕜] (a b : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (a : 𝕜) | 0, 1 => (b : 𝕜) | 1, 0 => (b : 𝕜) | 1, 1 => ((-a : ℝ) : 𝕜)
    M * M = (a ^ 2 + b ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
  intro M; ext i j; fin_cases i <;> fin_cases j <;> simp only [M, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
    RCLike.real_smul_eq_coe_mul, ↓reduceIte] <;> push_cast <;> ring

/-! ### 1. Fixed-angle `(μ/16)`-strong convexity, repaired Theorem 6, & analytic lower bound -/
section FeasibleScoresAndStrongConvex
section OpNormFeasible
open scoped Matrix.Norms.L2Operator
private lemma trace_vecMulVec_mul {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] (v : n → 𝕜)
    (M : Matrix n n 𝕜) : (Matrix.vecMulVec v (star v) * M).trace = star v ⬝ᵥ (M *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Matrix.mulVec, dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
/-- For fixed `(φ_A, φ_B)`, attainable CHSH scores equal `[-‖CHSH‖_op, ‖CHSH‖_op]`. -/
theorem feasibleScores_twoQubitCHSH_eq_Icc {𝕜 : Type*} [RCLike 𝕜] (φA φB : ℝ) :
    { S : ℝ | ∃ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜,
        ρ.IsDensityMatrix ∧ RCLike.re (ρ * twoQubitCHSH 𝕜 φA φB).trace = S } =
      Set.Icc (-‖twoQubitCHSH 𝕜 φA φB‖) ‖twoQubitCHSH 𝕜 φA φB‖ := by
  let M := twoQubitCHSH 𝕜 φA φB; have hM := isHermitian_twoQubitCHSH (𝕜 := 𝕜) φA φB
  ext S; constructor
  · rintro ⟨ρ, hρ, rfl⟩; exact abs_le.mp (abs_re_trace_mul_le_l2_opNorm hρ)
  · intro hS
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 2 × Fin 2, ‖hM.eigenvalues i₀‖ = ‖M‖ := by
      rw [hM.l2_opNorm_eq_norm_eigenvalues, Pi.norm_def]
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun i : Fin 2 × Fin 2 ↦ ‖hM.eigenvalues i‖₊)
      exact ⟨i₀, congrArg NNReal.toReal hi₀.symm⟩
    let v := (hM.eigenvectorBasis i₀).ofLp
    have hv_norm : star v ⬝ᵥ v = 1 := by
      have h1 : ⟪hM.eigenvectorBasis i₀, hM.eigenvectorBasis i₀⟫_𝕜 = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hM.eigenvectorBasis.orthonormal.1 i₀]; simp
      change (hM.eigenvectorBasis i₀).ofLp ⬝ᵥ star (hM.eigenvectorBasis i₀).ofLp = 1 at h1
      rw [← h1]; simp only [v, dotProduct, mul_comm]
    have hMv : M *ᵥ v = (hM.eigenvalues i₀ : 𝕜) • v := by
      simpa [v, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
        congrArg WithLp.ofLp (hM.toEuclideanLin_eigenvectorBasis i₀)
    let ρ₁ := Matrix.vecMulVec v (star v)
    have hρ₁ : ρ₁.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr
      ⟨Matrix.posSemidef_vecMulVec_self_star v, by
        rw [show ρ₁.trace = star v ⬝ᵥ v from Finset.sum_congr rfl fun i _ ↦ mul_comm _ _,
          hv_norm]⟩
    have htr1 : RCLike.re (ρ₁ * M).trace = hM.eigenvalues i₀ := by
      rw [trace_vecMulVec_mul, hMv, dotProduct_smul, hv_norm, smul_eq_mul, mul_one,
        RCLike.ofReal_re]
    let Y : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of fun i j ↦ match i, j with
      | 0, 1 => 1 | 1, 0 => -1 | _, _ => 0
    let W := Y ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) 𝕜)
    have hYY : Yᴴ * Y = 1 := by ext i j; fin_cases i <;> fin_cases j <;>
      simp [Y, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    have hYobs (θ : ℝ) : Yᴴ * angleObs 𝕜 θ * Y = -angleObs 𝕜 θ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Y, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_two, angleObs_eq_cos_sin]
    have hWW : Wᴴ * W = 1 := by rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.conjTranspose_one, Matrix.mul_one, hYY, Matrix.one_kronecker_one]
    have hWMW : Wᴴ * M * W = -M := by
      have hblk (A B : Matrix (Fin 2) (Fin 2) 𝕜) : Wᴴ * (A ⊗ₖ B) * W = (Yᴴ * A * Y) ⊗ₖ B := by
        simp only [W, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      rw [show M = twoQubitCHSH 𝕜 φA φB from rfl, twoQubitCHSH_def, generalCHSH_def]
      simp only [Matrix.mul_sub, Matrix.sub_mul, hblk, hYobs]
      ext ⟨a, b⟩ ⟨a', b'⟩; simp [Matrix.kroneckerMap_apply]; ring
    let ρ₂ := W * ρ₁ * Wᴴ; have hρ₂ : ρ₂.IsDensityMatrix := hρ₁.conj_of_conjTranspose_mul_self hWW
    have htr2 : RCLike.re (ρ₂ * M).trace = -hM.eigenvalues i₀ := by
      have hcyc : (ρ₂ * M).trace = (ρ₁ * (Wᴴ * M * W)).trace := by
        dsimp only [ρ₂]; rw [Matrix.mul_assoc W, Matrix.mul_assoc W, Matrix.trace_mul_comm W]
        simp only [Matrix.mul_assoc]
      rw [hcyc, hWMW, Matrix.mul_neg, Matrix.trace_neg, map_neg, htr1]
    have hMpos : 0 < ‖M‖ := by
      rw [l2_opNorm_twoQubitCHSH]; linarith [Real.le_sqrt_of_sq_le
        (by linarith [abs_nonneg (Real.sin φA * Real.sin φB)] :
          1 ^ 2 ≤ 1 + |Real.sin φA * Real.sin φB|)]
    obtain ⟨ρP, ρM, hρP, hρM, htrP, htrM⟩ : ∃ ρP ρM : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜,
        ρP.IsDensityMatrix ∧ ρM.IsDensityMatrix ∧
        RCLike.re (ρP * M).trace = ‖M‖ ∧ RCLike.re (ρM * M).trace = -‖M‖ := by
      rcases abs_eq (norm_nonneg M) |>.mp hi₀ with he | he
      · exact ⟨ρ₁, ρ₂, hρ₁, hρ₂, by rw [htr1, he], by rw [htr2, he]⟩
      · exact ⟨ρ₂, ρ₁, hρ₂, hρ₁, by rw [htr2, he, neg_neg], by rw [htr1, he]⟩
    let t := (S + ‖M‖) / (2 * ‖M‖)
    refine ⟨t • ρP + (1 - t) • ρM, Matrix.convex_setOf_isDensityMatrix hρP hρM
      (div_nonneg (by linarith [hS.1]) (by positivity))
      (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith [hS.2]))) (by ring), ?_⟩
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, map_add, RCLike.smul_re, RCLike.smul_re, htrP, htrM]
    dsimp [t]; field_simp [hMpos.ne']; ring
end OpNormFeasible

section FrobStrongConvexHelper
open scoped Matrix.Norms.Frobenius
private lemma frob_norm_sq_combo {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    {a b : ℝ} (hab : a + b = 1) (x y : Matrix m n 𝕜) :
    ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
  have hsq (z : Matrix m n 𝕜) : ‖z‖ ^ 2 = RCLike.re (zᴴ * z).trace :=
    Matrix.frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self z
  have hexp (u v : ℝ) : ((u • x + v • y)ᴴ * (u • x + v • y)).trace =
      (u * u) • (xᴴ * x).trace + (u * v) • ((xᴴ * y).trace + (yᴴ * x).trace) +
        (v * v) • (yᴴ * y).trace := by
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial,
      Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.trace_add, Matrix.trace_smul, smul_add, mul_comm v u]; abel
  have h1 := congrArg RCLike.re (hexp a b); have h2 := congrArg RCLike.re (hexp 1 (-1))
  simp only [one_smul, neg_smul, ← sub_eq_add_neg, map_add, RCLike.smul_re] at h1 h2
  rw [hsq, hsq x, hsq y, hsq (x - y), h1, h2]; obtain rfl := eq_sub_of_add_eq hab; ring
private lemma strongConvexOn_frobPinchingObj {𝕜 dA dB : Type*} [RCLike 𝕜] [Fintype dA]
    [Fintype dB] [DecidableEq dB] {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (mu : ℝ)
    (P0 P1 : Fin 2 → Matrix dA dA 𝕜) :
    StrongConvexOn Set.univ mu (frobPinchingObj (dB := dB) lam mu P0 P1) := by
  refine ⟨convex_univ, fun ρ₁ _ ρ₂ _ a b ha hb hab ↦ ?_⟩
  let L (P : Fin 2 → Matrix dA dA 𝕜) (ρ : Matrix (dA × dB) (dA × dB) 𝕜) :=
    ρ - pinchingChannel (bipartitePinchingProj (dB := dB) P) ρ
  have hlin (P : Fin 2 → Matrix dA dA 𝕜) :
      ‖L P (a • ρ₁ + b • ρ₂)‖ ^ 2 ≤ a * ‖L P ρ₁‖ ^ 2 + b * ‖L P ρ₂‖ ^ 2 := by
    rw [show L P (a • ρ₁ + b • ρ₂) = a • L P ρ₁ + b • L P ρ₂ by
      simp only [L, pinchingChannel_add, pinchingChannel_smul, smul_sub]; abel,
      frob_norm_sq_combo hab]
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖L P ρ₁ - L P ρ₂‖)]
  simp only [frobPinchingObj_def, smul_eq_mul]
  rw [frob_norm_sq_combo hab]; nlinarith [hlin P0, hlin P1]
private lemma isCompact_densityMatrix_chshSlice {𝕜 : Type*} [RCLike 𝕜]
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) (S : ℝ) :
    IsCompact { ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 |
      ρ.IsDensityMatrix ∧ RCLike.re (ρ * M).trace = S } := by
  let d := Fin 2 × Fin 2
  have hpsd : IsClosed { ρ : Matrix d d 𝕜 | ρ.PosSemidef } := by
    rw [show { ρ : Matrix d d 𝕜 | ρ.PosSemidef } =
        (⋂ i : d, ⋂ j : d, { ρ : Matrix d d 𝕜 | star (ρ j i) = ρ i j }) ∩
          (⋂ x : d → 𝕜, { ρ : Matrix d d 𝕜 | 0 ≤ RCLike.re (star x ⬝ᵥ (ρ *ᵥ x)) }) by
      ext ρ; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
        Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨fun ⟨hH, hpos⟩ ↦ ⟨fun i j ↦ hH.apply i j, fun x ↦ (RCLike.nonneg_iff.mp (hpos x)).1⟩,
        fun ⟨hH, hre⟩ ↦ ?_⟩
      have hHerm : ρ.IsHermitian := by ext i j; exact hH i j
      refine ⟨hHerm, fun x ↦ (RCLike.re_nonneg_of_nonneg (by
        rw [isSelfAdjoint_iff, ← Matrix.star_dotProduct_star, Matrix.star_mulVec, star_star,
          hHerm.eq, Matrix.dotProduct_mulVec])).mp (hre x)⟩]
    refine (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_eq
      (continuous_star.comp ((continuous_apply i).comp (continuous_apply j)))
      ((continuous_apply j).comp (continuous_apply i))).inter (isClosed_iInter fun x ↦ ?_)
    have hc : Continuous (fun ρ : Matrix d d 𝕜 ↦
        RCLike.re (∑ i : d, star x i * ∑ j : d, ρ i j * x j)) := by fun_prop
    exact isClosed_Ici.preimage hc
  have hdm : IsClosed { ρ : Matrix d d 𝕜 | ρ.IsDensityMatrix } := by
    rw [show { ρ : Matrix d d 𝕜 | ρ.IsDensityMatrix } =
        { ρ : Matrix d d 𝕜 | ρ.PosSemidef } ∩ { ρ : Matrix d d 𝕜 | ρ.trace = 1 } by
      ext ρ; exact Matrix.isDensityMatrix_iff]
    exact hpsd.inter (isClosed_eq (Continuous.matrix_trace continuous_id) continuous_const)
  have hslice : IsClosed { ρ : Matrix d d 𝕜 | ρ.IsDensityMatrix ∧ RCLike.re (ρ * M).trace = S } :=
    hdm.inter (isClosed_eq (RCLike.continuous_re.comp
      (Continuous.matrix_trace (continuous_id.matrix_mul continuous_const))) continuous_const)
  exact Metric.isCompact_of_isClosed_isBounded hslice
    (isBounded_iff_forall_norm_le.mpr
      ⟨1, fun _ hρ ↦ frobenius_norm_le_one_of_isDensityMatrix hρ.1⟩)
private lemma exists_isMinOn_nStarFrobFixed {𝕜 : Type*} [RCLike 𝕜] {lam mu φA φB S : ℝ}
    (hne : ∃ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜,
      ρ.IsDensityMatrix ∧ RCLike.re (ρ * twoQubitCHSH 𝕜 φA φB).trace = S) :
    ∃ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜,
      ρ.IsDensityMatrix ∧ RCLike.re (ρ * twoQubitCHSH 𝕜 φA φB).trace = S ∧
        frobPinchingObj lam mu ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
          ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA] ρ = nStarFrobFixed 𝕜 lam mu φA φB S := by
  let F := frobPinchingObj (dB := Fin 2) lam mu ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
    ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA]
  have hp (P : Fin 2 → Matrix (Fin 2) (Fin 2) 𝕜) :
      Continuous (fun ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 ↦
        pinchingChannel (bipartitePinchingProj (dB := Fin 2) P) ρ) := by
    simp only [pinchingChannel_def]; fun_prop
  have hcont : Continuous F := by
    rw [show F = fun ρ ↦ lam * ‖ρ - pinchingChannel (bipartitePinchingProj (dB := Fin 2)
          ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]) ρ‖ ^ 2 +
        (1 - lam) * ‖ρ - pinchingChannel (bipartitePinchingProj (dB := Fin 2)
          ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA]) ρ‖ ^ 2 + (mu / 2) * ‖ρ‖ ^ 2 from
      funext fun ρ ↦ frobPinchingObj_def _ _ _ _ ρ]
    exact ((continuous_const.mul ((continuous_id.sub (hp _)).norm.pow 2)).add
      (continuous_const.mul ((continuous_id.sub (hp _)).norm.pow 2))).add
      (continuous_const.mul (continuous_norm.pow 2))
  obtain ⟨ρ₀, hρ₀, hmin⟩ := (isCompact_densityMatrix_chshSlice
    (twoQubitCHSH 𝕜 φA φB) S).exists_isMinOn hne hcont.continuousOn
  refine ⟨ρ₀, hρ₀.1, hρ₀.2, le_antisymm ?_ ?_⟩
  · rw [nStarFrobFixed_def]; exact le_csInf ⟨_, ⟨ρ₀, hρ₀, rfl⟩⟩ fun _ ⟨ρ, hρ, h⟩ ↦ h ▸ hmin hρ
  · rw [nStarFrobFixed_def]; exact csInf_le ⟨F ρ₀, fun _ ⟨ρ, hρ, h⟩ ↦ h ▸ hmin hρ⟩ ⟨ρ₀, hρ₀, rfl⟩
private lemma abs_re_trace_sub_twoQubitCHSH_le {𝕜 : Type*} [RCLike 𝕜] (φA φB : ℝ)
    (A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) :
    |RCLike.re (A * twoQubitCHSH 𝕜 φA φB).trace -
      RCLike.re (B * twoQubitCHSH 𝕜 φA φB).trace| ≤ 4 * ‖A - B‖ := by
  let M := twoQubitCHSH 𝕜 φA φB
  have hdiff : RCLike.re (A * M).trace - RCLike.re (B * M).trace = RCLike.re ⟪M, A - B⟫_𝕜 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, (isHermitian_twoQubitCHSH φA φB).eq,
      Matrix.mul_sub, Matrix.trace_sub, map_sub, Matrix.trace_mul_comm M A,
      Matrix.trace_mul_comm M B]
  rw [hdiff]; have h := (RCLike.abs_re_le_norm ⟪M, A - B⟫_𝕜).trans (norm_inner_le_norm M (A - B))
  rwa [frobenius_norm_twoQubitCHSH] at h
private lemma strongConvexOn_nStarFrobFixed_Icc {𝕜 : Type*} [RCLike 𝕜] {lam mu : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hmu : 0 ≤ mu) (φA φB Smax : ℝ)
    (hfe : ∀ S ∈ Set.Icc (-Smax) Smax, ∃ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜,
      ρ.IsDensityMatrix ∧ RCLike.re (ρ * twoQubitCHSH 𝕜 φA φB).trace = S) :
    StrongConvexOn (Set.Icc (-Smax) Smax) (mu / 16) (nStarFrobFixed 𝕜 lam mu φA φB) := by
  refine ⟨convex_Icc _ _, fun S₁ hS₁ S₂ hS₂ a b ha hb hab ↦ ?_⟩
  obtain ⟨ρ₁, hρ₁, htr₁, hmin₁⟩ :=
    exists_isMinOn_nStarFrobFixed (lam := lam) (mu := mu) (hfe S₁ hS₁)
  obtain ⟨ρ₂, hρ₂, htr₂, hmin₂⟩ :=
    exists_isMinOn_nStarFrobFixed (lam := lam) (mu := mu) (hfe S₂ hS₂)
  let P0 := ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]; let P1 := ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA]
  have hρ := Matrix.convex_setOf_isDensityMatrix hρ₁ hρ₂ ha hb hab
  have htr : RCLike.re ((a • ρ₁ + b • ρ₂) * twoQubitCHSH 𝕜 φA φB).trace = a * S₁ + b * S₂ := by
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, map_add, RCLike.smul_re, RCLike.smul_re, htr₁, htr₂]
  have hle_inf : nStarFrobFixed 𝕜 lam mu φA φB (a * S₁ + b * S₂) ≤
      frobPinchingObj lam mu P0 P1 (a • ρ₁ + b • ρ₂) := by
    rw [nStarFrobFixed_def]
    refine csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ frobPinchingObj_nonneg h0 h1 hmu P0 P1 _⟩
      ⟨a • ρ₁ + b • ρ₂, ⟨hρ, htr⟩, rfl⟩
  have hstrong := (strongConvexOn_frobPinchingObj (dB := Fin 2) h0 h1 mu P0 P1).2
    (Set.mem_univ ρ₁) (Set.mem_univ ρ₂) ha hb hab
  have hcs := abs_re_trace_sub_twoQubitCHSH_le φA φB ρ₁ ρ₂; rw [htr₁, htr₂] at hcs
  have hdiff : (S₁ - S₂) ^ 2 ≤ 16 * ‖ρ₁ - ρ₂‖ ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hcs 2; rw [sq_abs, mul_pow] at h
    norm_num at h; exact h
  have hquad : a * b * (mu / 16 / 2 * (S₁ - S₂) ^ 2) ≤ a * b * (mu / 2 * ‖ρ₁ - ρ₂‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg ha hb)
  rw [hmin₁, hmin₂] at hstrong; dsimp only at hstrong
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs] at hstrong ⊢
  linarith [hle_inf.trans hstrong, hquad]
end FrobStrongConvexHelper

section FixedStrongConvex
open scoped Matrix.Norms.L2Operator
/-- **Fixed-angle `(μ / 16)`-strong convexity in `S`** (`Appendix Section 7`, `lines 2462–2476`). -/
theorem strongConvexOn_nStarFrobFixed {𝕜 : Type*} [RCLike 𝕜] {lam mu : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hmu : 0 ≤ mu) (φA φB : ℝ) :
    StrongConvexOn (Set.Icc (-‖twoQubitCHSH 𝕜 φA φB‖) ‖twoQubitCHSH 𝕜 φA φB‖) (mu / 16)
      (nStarFrobFixed 𝕜 lam mu φA φB) :=
  strongConvexOn_nStarFrobFixed_Icc h0 h1 hmu φA φB ‖twoQubitCHSH 𝕜 φA φB‖
    fun _ hS ↦ (feasibleScores_twoQubitCHSH_eq_Icc (𝕜 := 𝕜) φA φB).symm.subset hS
end FixedStrongConvex

/-- **Discrete strong-convexity Jensen inequality (`eqn2484` with modulus `κ`)**. -/
theorem strongConvexOn_jensen_sum {ι : Type*} [Fintype ι] {I : Set ℝ} {κ : ℝ} {g : ℝ → ℝ}
    (hg : StrongConvexOn I κ g) {w x : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hx : ∀ i, x i ∈ I) :
    let xBar := ∑ i, w i * x i
    g xBar + (κ / 2) * ∑ i, w i * (x i - xBar) ^ 2 ≤ ∑ i, w i * g (x i) := by
  intro xBar
  have hconv : ConvexOn ℝ I (fun u : ℝ ↦ g u - κ / 2 * u ^ 2) := by
    simpa [Real.norm_eq_abs, sq_abs] using strongConvexOn_iff_convex.mp hg
  have hj := hconv.map_sum_le (t := Finset.univ) (fun i _ ↦ hw i) hsum (fun i _ ↦ hx i)
  simp only [smul_eq_mul, mul_sub, Finset.sum_sub_distrib] at hj
  have hvar : ∑ i : ι, w i * (x i - xBar) ^ 2 = (∑ i : ι, w i * x i ^ 2) - xBar ^ 2 := by
    have hexp (i : ι) : w i * (x i - xBar) ^ 2 =
        w i * x i ^ 2 - (2 * xBar) * (w i * x i) + xBar ^ 2 * w i := by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
    change (∑ i : ι, w i * x i ^ 2) - 2 * xBar * xBar + xBar ^ 2 * 1 = _; ring
  have hsub : ∑ i : ι, w i * (κ / 2 * x i ^ 2) = κ / 2 * ∑ i : ι, w i * x i ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hvar]; rw [hsub] at hj; linarith

section Theorem6Section
open scoped Matrix.Norms.Frobenius
private lemma isBinaryProjMeas_bip {𝕜 dA dB : Type*} [RCLike 𝕜] [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] {P : Fin 2 → Matrix dA dA 𝕜} (hP : IsBinaryProjMeas P) :
    IsBinaryProjMeas (bipartitePinchingProj (dB := dB) P) :=
  (isBinaryProjMeas_iff _).mpr ⟨isHermitian_bipartitePinchingProj hP.isHermitian,
    mul_bipartitePinchingProj hP.orth, sum_bipartitePinchingProj hP.sum_eq_one⟩
/-- **Repaired Theorem 6**: `(log 2)⁻¹ * (nStarFrob 𝕜 λ μ S - μ / 2) ≤ cStarTwoQubit 𝕜 λ S`
and `nStarFrob 𝕜 λ μ S - μ / 2 ≤ cStarTwoQubit 𝕜 λ S`. -/
theorem theorem6_cStarTwoQubit_ge_nStarFrob_sub {𝕜 : Type*} [RCLike 𝕜] {lam mu S : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hmu : 0 ≤ mu)
    (hS : S ∈ Set.Icc (-2 * Real.sqrt 2) (2 * Real.sqrt 2)) :
    (Real.log 2)⁻¹ * (nStarFrob 𝕜 lam mu S - mu / 2) ≤ cStarTwoQubit 𝕜 lam S ∧
      nStarFrob 𝕜 lam mu S - mu / 2 ≤ cStarTwoQubit 𝕜 lam S := by
  obtain ⟨ρ₀, hρ₀, hS₀⟩ := exists_isDensityMatrix_twoQubitCHSH_eq (𝕜 := 𝕜) hS
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hrep : (Real.log 2)⁻¹ * (nStarFrob 𝕜 lam mu S - mu / 2) ≤ cStarTwoQubit 𝕜 lam S := by
    rw [cStarTwoQubit_def]; refine le_csInf ⟨_, ⟨Real.pi / 2, Real.pi / 2, ρ₀,
      ⟨⟨by positivity, le_rfl⟩, ⟨by positivity, le_rfl⟩, hρ₀, hS₀⟩, rfl⟩⟩ ?_
    rintro _ ⟨φA, φB, ρ, ⟨hA, hB, hρ, hS'⟩, rfl⟩
    let P0 := ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]; let P1 := ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA]
    have hn_le : nStarFrob 𝕜 lam mu S ≤ frobPinchingObj lam mu P0 P1 ρ := by
      rw [nStarFrob_def]
      exact csInf_le ⟨0, fun _ ⟨_, _, _, _, h⟩ ↦ h ▸ frobPinchingObj_nonneg h0 h1 hmu _ _ _⟩
        ⟨φA, φB, ρ, ⟨hA, hB, hρ, hS'⟩, rfl⟩
    have hρn : ‖ρ‖ ^ 2 ≤ 1 := by
      have := frobenius_norm_le_one_of_isDensityMatrix hρ; nlinarith [norm_nonneg ρ]
    have h0_f := inv_log_two_mul_frobenius_norm_sq_le_relativeEntropyBits
      (isBinaryProjMeas_bip (dB := Fin 2) (isBinaryProjMeas_angleProj (𝕜 := 𝕜) 0)) hρ
    have h1_f := inv_log_two_mul_frobenius_norm_sq_le_relativeEntropyBits
      (isBinaryProjMeas_bip (dB := Fin 2) (isBinaryProjMeas_angleProj (𝕜 := 𝕜) φA)) hρ
    rw [frobPinchingObj_def] at hn_le
    have hstep := mul_le_mul_of_nonneg_left (by nlinarith : nStarFrob 𝕜 lam mu S - mu / 2 ≤
      lam * ‖ρ - pinchingChannel (bipartitePinchingProj (dB := Fin 2) P0) ρ‖ ^ 2 +
      (1 - lam) * ‖ρ - pinchingChannel (bipartitePinchingProj (dB := Fin 2) P1) ρ‖ ^ 2)
      (inv_nonneg.mpr hlog2.le)
    rw [show ∀ a b : ℝ, (Real.log 2)⁻¹ * (lam * a + (1 - lam) * b) =
      lam * ((Real.log 2)⁻¹ * a) + (1 - lam) * ((Real.log 2)⁻¹ * b) by intros; ring] at hstep
    rw [relEntPinchingCost_def]; exact hstep.trans (add_le_add (mul_le_mul_of_nonneg_left h0_f h0)
      (mul_le_mul_of_nonneg_left h1_f (sub_nonneg.mpr h1)))
  refine ⟨hrep, ?_⟩
  rcases le_or_gt (nStarFrob 𝕜 lam mu S - mu / 2) 0 with hneg | hpos
  · exact hneg.trans (cStarTwoQubit_nonneg h0 h1 S)
  · have hlog_lt1 : Real.log 2 < 1 := by
      simpa using Real.log_lt_log zero_lt_two
        (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)] : (2 : ℝ) < Real.exp 1)
    exact (le_mul_of_one_le_left hpos.le ((one_le_inv₀ hlog2).mpr hlog_lt1.le)).trans hrep
/-- **Counterexample to unshifted Theorem 6**: `cStarTwoQubit < nStarFrob` for `μ > 16`, and
`cStarTwoQubit 𝕜 λ 0 = 0 < nStarFrob 𝕜 λ μ 0` for all `μ > 0`. -/
theorem exists_theorem6_unshifted_counterexample {𝕜 : Type*} [RCLike 𝕜] {lam : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    (∀ {mu S : ℝ}, 0 ≤ mu → S ∈ Set.Icc (-2 * Real.sqrt 2) (2 * Real.sqrt 2) →
      cStarTwoQubit 𝕜 lam S ≤ 2 ∧ mu / 8 ≤ nStarFrob 𝕜 lam mu S) ∧
    (∀ {mu S : ℝ}, 16 < mu → S ∈ Set.Icc (-2 * Real.sqrt 2) (2 * Real.sqrt 2) →
      cStarTwoQubit 𝕜 lam S < nStarFrob 𝕜 lam mu S) ∧
    (∀ {mu : ℝ}, 0 < mu → cStarTwoQubit 𝕜 lam 0 = 0 ∧ 0 < nStarFrob 𝕜 lam mu 0) := by
  have hup : ∀ {S : ℝ}, S ∈ Set.Icc (-2 * Real.sqrt 2) (2 * Real.sqrt 2) →
      cStarTwoQubit 𝕜 lam S ≤ 2 := by
    intro S hS; obtain ⟨ρ₀, hρ₀, hS₀⟩ := exists_isDensityMatrix_twoQubitCHSH_eq (𝕜 := 𝕜) hS
    refine (cStarTwoQubit_le_relEntPinchingCost ⟨by positivity, le_rfl⟩ ⟨by positivity, le_rfl⟩
      hρ₀ hS₀ h0 h1).trans ?_
    have hD (P : Fin 2 → Matrix (Fin 2) (Fin 2) 𝕜) (hP : IsBinaryProjMeas P) :
        relativeEntropyBits ρ₀
          (pinchingChannel (bipartitePinchingProj (dB := Fin 2) P) ρ₀) ≤ 2 := by
      have hB := isBinaryProjMeas_bip (dB := Fin 2) hP
      rw [relativeEntropyBits_pinchingChannel_eq_sub hB.isHermitian hB.orth hB.sum_eq_one
        hρ₀.posSemidef]
      have hle := vonNeumannEntropyBits_le_logb_card (isDensityMatrix_pinchingChannel
        hB.isHermitian hB.orth hB.sum_eq_one hρ₀)
      have hlog4 : Real.logb 2 (Fintype.card (Fin 2 × Fin 2)) = 2 := by
        rw [Fintype.card_prod, Fintype.card_fin, show ((2 * 2 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℝ) by
          norm_num, Real.logb_rpow zero_lt_two (by norm_num)]
      linarith [vonNeumannEntropyBits_nonneg hρ₀]
    rw [relEntPinchingCost_def]
    nlinarith [hD _ (isBinaryProjMeas_angleProj 0), hD _ (isBinaryProjMeas_angleProj (Real.pi / 2))]
  have hlb : ∀ {mu S : ℝ}, 0 ≤ mu → S ∈ Set.Icc (-2 * Real.sqrt 2) (2 * Real.sqrt 2) →
      mu / 8 ≤ nStarFrob 𝕜 lam mu S := by
    intro mu S hmu hS; obtain ⟨ρ₀, hρ₀, hS₀⟩ := exists_isDensityMatrix_twoQubitCHSH_eq (𝕜 := 𝕜) hS
    rw [nStarFrob_def]; refine le_csInf ⟨_, ⟨Real.pi / 2, Real.pi / 2, ρ₀,
      ⟨⟨by positivity, le_rfl⟩, ⟨by positivity, le_rfl⟩, hρ₀, hS₀⟩, rfl⟩⟩ ?_
    rintro _ ⟨φA, φB, ρ, ⟨_, _, hρ, _⟩, rfl⟩
    have hnorm := frobenius_norm_sq_ge_inv_card_of_isDensityMatrix hρ
    rw [Fintype.card_prod, Fintype.card_fin] at hnorm; rw [frobPinchingObj_def]
    nlinarith [sq_nonneg ‖ρ - pinchingChannel (bipartitePinchingProj (dB := Fin 2)
      ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]) ρ‖, sq_nonneg ‖ρ - pinchingChannel
      (bipartitePinchingProj (dB := Fin 2) ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA]) ρ‖]
  refine ⟨fun hmu hS ↦ ⟨hup hS, hlb hmu hS⟩,
    fun hmu hS ↦ by linarith [hup hS, hlb (by linarith) hS], fun {mu} hmu ↦ ?_⟩
  have h0S : (0 : ℝ) ∈ Set.Icc (-2 * Real.sqrt 2) (2 * Real.sqrt 2) :=
    ⟨by linarith [Real.sqrt_nonneg 2], by linarith [Real.sqrt_nonneg 2]⟩
  let ρm : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 := (4 : ℝ)⁻¹ • 1
  have hmix : ρm.IsDensityMatrix := by simpa [ρm, Fintype.card_prod, Fintype.card_fin] using
    (Matrix.isDensityMatrix_inv_card_smul_one (m := Fin 2 × Fin 2) (𝕜 := 𝕜))
  have htr0 : RCLike.re (ρm * twoQubitCHSH 𝕜 0 0).trace = 0 := by
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, RCLike.smul_re, show
      (twoQubitCHSH 𝕜 0 0).trace = 0 by simp [Matrix.trace, Matrix.diag_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, twoQubitCHSH_apply], map_zero, mul_zero]
  have hc0 : cStarTwoQubit 𝕜 lam 0 ≤ 0 := by
    refine (cStarTwoQubit_le_relEntPinchingCost ⟨le_rfl, by positivity⟩ ⟨le_rfl, by positivity⟩
      hmix htr0 h0 h1).trans_eq ?_
    have hpinch (P : Fin 2 → Matrix (Fin 2) (Fin 2) 𝕜) (hP : IsBinaryProjMeas P) :
        pinchingChannel (bipartitePinchingProj (dB := Fin 2) P) ρm = ρm := by
      dsimp only [ρm]; rw [pinchingChannel_smul, pinchingChannel_one
        (mul_bipartitePinchingProj hP.orth) (sum_bipartitePinchingProj hP.sum_eq_one)]
    rw [relEntPinchingCost_def, hpinch _ (isBinaryProjMeas_angleProj 0), relativeEntropyBits_def,
      sub_self, Matrix.mul_zero, Matrix.trace_zero, map_zero, zero_div]; ring
  exact ⟨le_antisymm hc0 (cStarTwoQubit_nonneg h0 h1 0),
    lt_of_lt_of_le (by linarith) (hlb hmu.le h0S)⟩
end Theorem6Section
end FeasibleScoresAndStrongConvex

/-! ### 2. Explicit Analytical Convex Lower Bound and End-to-End Key-Rate Theorem -/
section AnalyticLowerBound
/-- Explicit analytical convex lower bound `max(0, S - 2)² / (16 log 2)`. -/
def analyticPinchingLowerBound (S : ℝ) : ℝ := max 0 (S - 2) ^ 2 / (16 * Real.log 2)
theorem analyticPinchingLowerBound_def (S : ℝ) :
    analyticPinchingLowerBound S = max 0 (S - 2) ^ 2 / (16 * Real.log 2) := by rfl
theorem analyticPinchingLowerBound_nonneg (S : ℝ) : 0 ≤ analyticPinchingLowerBound S :=
  div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (Real.log_pos one_lt_two).le)
theorem analyticPinchingLowerBound_eq_zero_of_le_two {S : ℝ} (hS : S ≤ 2) :
    analyticPinchingLowerBound S = 0 := by
  rw [analyticPinchingLowerBound_def, max_eq_left (sub_nonpos.mpr hS), sq, zero_mul, zero_div]
theorem analyticPinchingLowerBound_pos_of_two_lt {S : ℝ} (hS : 2 < S) :
    0 < analyticPinchingLowerBound S := by
  rw [analyticPinchingLowerBound_def, max_eq_right (sub_pos.mpr hS).le]
  exact div_pos (pow_pos (sub_pos.mpr hS) 2) (mul_pos (by norm_num) (Real.log_pos one_lt_two))
/-- `analyticPinchingLowerBound` is convex on `ℝ`. -/
theorem convexOn_analyticPinchingLowerBound : ConvexOn ℝ Set.univ analyticPinchingLowerBound := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hlog : 0 < 16 * Real.log 2 := mul_pos (by norm_num) (Real.log_pos one_lt_two)
  have hlin : max 0 (a • x + b • y - 2) ≤ a * max 0 (x - 2) + b * max 0 (y - 2) := by
    rw [smul_eq_mul, smul_eq_mul]; refine max_le
      (add_nonneg (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _))) ?_
    have h1 := mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) (x - 2)) ha
    have h2 := mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) (y - 2)) hb
    obtain rfl := eq_sub_of_add_eq hab; linarith
  have hsq1 := pow_le_pow_left₀ (le_max_left _ _) hlin 2
  have hsq2 : (a * max 0 (x - 2) + b * max 0 (y - 2)) ^ 2 ≤
      a * max 0 (x - 2) ^ 2 + b * max 0 (y - 2) ^ 2 := by
    have hdiff : a * max 0 (x - 2) ^ 2 + b * max 0 (y - 2) ^ 2 -
        (a * max 0 (x - 2) + b * max 0 (y - 2)) ^ 2 =
        a * b * (max 0 (x - 2) - max 0 (y - 2)) ^ 2 := by obtain rfl := eq_sub_of_add_eq hab; ring
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (max 0 (x - 2) - max 0 (y - 2)))]
  simp only [analyticPinchingLowerBound_def, smul_eq_mul]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (hsq1.trans hsq2) hlog.le

section PinchingCHSHNorm
open scoped Matrix.Norms.L2Operator
private lemma angleProj_eq_half_one_add_angleObs {𝕜 : Type*} [RCLike 𝕜] (θ : ℝ) :
    angleProj 𝕜 θ = (1 / 2 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) 𝕜) + angleObs 𝕜 θ) := by
  rw [angleObs_def, dichotomicObs_eq_two_mul_sub_one (by simp), add_sub_cancel, smul_smul]; norm_num
private lemma pinchingChannel_angleObs_eq {𝕜 : Type*} [RCLike 𝕜] (θ α : ℝ) :
    pinchingChannel ![angleProj 𝕜 θ, 1 - angleProj 𝕜 θ] (angleObs 𝕜 α) =
      Real.cos (α - θ) • angleObs 𝕜 θ := by
  let Z := angleObs 𝕜 θ
  have hP0 : angleProj 𝕜 θ = (1 / 2 : ℝ) • (1 + Z) := angleProj_eq_half_one_add_angleObs θ
  have hP1 : 1 - angleProj 𝕜 θ = (1 / 2 : ℝ) • (1 - Z) := by
    rw [hP0]; ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, RCLike.real_smul_eq_coe_mul]
    push_cast; ring
  have hpinch : pinchingChannel ![angleProj 𝕜 θ, 1 - angleProj 𝕜 θ] (angleObs 𝕜 α) =
      (1 / 2 : ℝ) • (angleObs 𝕜 α + Z * angleObs 𝕜 α * Z) := by
    simp only [pinchingChannel_def, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hP1, hP0]; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      RCLike.real_smul_eq_coe_mul]; push_cast; ring
  have hconj : Z * angleObs 𝕜 α * Z = angleObs 𝕜 (2 * θ - α) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Z, Matrix.mul_apply, Fin.sum_univ_two, angleObs_eq_cos_sin, Matrix.of_apply] <;>
      norm_cast <;> [rw [Real.cos_sub, Real.cos_two_mul', Real.sin_two_mul];
        rw [Real.sin_sub, Real.sin_two_mul, Real.cos_two_mul'];
        rw [Real.sin_sub, Real.sin_two_mul, Real.cos_two_mul'];
        rw [Real.cos_sub, Real.cos_two_mul', Real.sin_two_mul]] <;> ring
  rw [hpinch, hconj]; ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.smul_apply, Matrix.add_apply, angleObs_eq_cos_sin, Matrix.of_apply,
      RCLike.real_smul_eq_coe_mul] <;> norm_cast <;>
    simp only [Real.cos_sub, Real.sin_sub, Real.cos_two_mul', Real.sin_two_mul] <;>
    [linear_combination (1 / 2 : ℝ) * Real.cos α * (Real.cos_sq_add_sin_sq θ).symm;
      linear_combination (1 / 2 : ℝ) * Real.sin α * (Real.cos_sq_add_sin_sq θ).symm;
      linear_combination (1 / 2 : ℝ) * Real.sin α * (Real.cos_sq_add_sin_sq θ).symm;
      linear_combination -(1 / 2 : ℝ) * Real.cos α * (Real.cos_sq_add_sin_sq θ).symm]
private lemma l2_opNorm_pinchingChannel_twoQubitCHSH_le_two {𝕜 : Type*} [RCLike 𝕜]
    (φA φB : ℝ) (k : Bool) :
    let P := if k then ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
      else ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA]
    ‖pinchingChannel (bipartitePinchingProj (dB := Fin 2) P) (twoQubitCHSH 𝕜 φA φB)‖ ≤ 2 := by
  intro P; let θ := if k then (0 : ℝ) else φA
  have hP_eq : P = ![angleProj 𝕜 θ, 1 - angleProj 𝕜 θ] := by cases k <;> rfl
  have hkron (A B : Matrix (Fin 2) (Fin 2) 𝕜) :
      pinchingChannel (bipartitePinchingProj (dB := Fin 2) P) (A ⊗ₖ B) =
        (pinchingChannel P A) ⊗ₖ B := by
    simp only [pinchingChannel_def, bipartitePinchingProj_def, Fin.sum_univ_two,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    ext ⟨a, b⟩ ⟨a', b'⟩; simp [Matrix.kroneckerMap_apply]; ring
  let c₁ : ℝ := if k then Real.cos φA else 1; let c₂ : ℝ := if k then 1 else Real.cos φA
  let MB := c₁ • (angleObs 𝕜 0 - angleObs 𝕜 φB) - c₂ • (angleObs 𝕜 0 + angleObs 𝕜 φB)
  have hΛ : pinchingChannel (bipartitePinchingProj (dB := Fin 2) P) (twoQubitCHSH 𝕜 φA φB) =
      angleObs 𝕜 θ ⊗ₖ MB := by
    rw [twoQubitCHSH_def, generalCHSH_def, pinchingChannel_sub, pinchingChannel_sub,
      pinchingChannel_sub, hkron, hkron, hkron, hkron, hP_eq,
      pinchingChannel_angleObs_eq θ φA, pinchingChannel_angleObs_eq θ 0]
    cases k <;> simp only [θ, c₁, c₂, MB, ite_true, ite_false, Bool.false_eq_true, sub_zero,
      zero_sub, sub_self, Real.cos_zero, Real.cos_neg, one_smul] <;> ext ⟨a, b⟩ ⟨a', b'⟩ <;>
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
        RCLike.real_smul_eq_coe_mul] <;> ring
  let a := c₁ * (1 - Real.cos φB) - c₂ * (1 + Real.cos φB); let b := -(c₁ + c₂) * Real.sin φB
  have hMB_ent : MB = Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => (a : 𝕜) | 0, 1 => (b : 𝕜) | 1, 0 => (b : 𝕜) | 1, 1 => ((-a : ℝ) : 𝕜) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [MB, angleObs_eq_cos_sin, RCLike.real_smul_eq_coe_mul, a, b] <;> ring
  let s : ℝ := 2 * c₁ ^ 2 * (1 - Real.cos φB) + 2 * c₂ ^ 2 * (1 + Real.cos φB)
  have hB_sq : MB * MB = s • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
    rw [hMB_ent, traceless_symm_fin_two_sq]; congr 1
    dsimp only [a, b, s]; linear_combination (c₁ + c₂) ^ 2 * Real.cos_sq_add_sin_sq φB
  have hs0 : 0 ≤ s := by
    have := sub_nonneg.mpr (Real.cos_le_one φB); have : 0 ≤ 1 + Real.cos φB := by
      linarith [Real.neg_one_le_cos φB]
    positivity
  have hs4 : s ≤ 4 := by
    have h1 := sub_nonneg.mpr (Real.cos_le_one φB); have h2 : 0 ≤ 1 + Real.cos φB := by
      linarith [Real.neg_one_le_cos φB]
    cases k <;> dsimp [s, c₁, c₂] <;> nlinarith [Real.cos_sq_le_one φA]
  have hMh : (angleObs 𝕜 θ ⊗ₖ MB).IsHermitian := by
    have hsm (c : ℝ) {A : Matrix (Fin 2) (Fin 2) 𝕜} (hA : A.IsHermitian) : (c • A).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.eq]
    exact Matrix.IsHermitian.kronecker (isHermitian_angleObs θ)
      ((hsm c₁ ((isHermitian_angleObs 0).sub (isHermitian_angleObs φB))).sub
        (hsm c₂ ((isHermitian_angleObs 0).add (isHermitian_angleObs φB))))
  have hMsq : (angleObs 𝕜 θ ⊗ₖ MB)ᴴ * (angleObs 𝕜 θ ⊗ₖ MB) =
      (Real.sqrt s ^ 2 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) := by
    rw [hMh.eq, ← Matrix.mul_kronecker_mul, angleObs_sq_eq_one, hB_sq, Matrix.kronecker_smul,
      Matrix.one_kronecker_one, Real.sq_sqrt hs0]
  rw [hΛ, l2_opNorm_eq_of_conjTranspose_mul_self_smul_one (Real.sqrt_nonneg s) hMsq]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
/-- Any bipartite-pinched density matrix has `|Re Tr(Λ[ρ] CHSH(φ_A, φ_B))| ≤ 2`. -/
theorem abs_re_trace_pinched_twoQubitCHSH_le_two {𝕜 : Type*} [RCLike 𝕜]
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜} (hρ : ρ.IsDensityMatrix)
    (φA φB : ℝ) (k : Bool) :
    let P := if k then ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
      else ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA]
    |RCLike.re (pinchingChannel (bipartitePinchingProj (dB := Fin 2) P) ρ *
      twoQubitCHSH 𝕜 φA φB).trace| ≤ 2 := by
  intro P; rw [← trace_mul_pinchingChannel_eq]
  exact (abs_re_trace_mul_le_l2_opNorm hρ).trans
    (l2_opNorm_pinchingChannel_twoQubitCHSH_le_two (𝕜 := 𝕜) φA φB k)
end PinchingCHSHNorm

section EndToEndBounds
open scoped Matrix.Norms.Frobenius
/-- Two-qubit lower bound on `[0, π]²`: `analyticPinchingLowerBound S ≤ cStarTwoQubitFull 𝕜 λ S`. -/
theorem cStarTwoQubitFull_ge_analyticPinchingLowerBound {𝕜 : Type*} [RCLike 𝕜] {lam : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {S : ℝ}
    (hS : S ∈ Set.Icc (-2 * Real.sqrt 2) (2 * Real.sqrt 2)) :
    analyticPinchingLowerBound S ≤ cStarTwoQubitFull 𝕜 lam S := by
  obtain ⟨ρ₀, hρ₀, hS₀⟩ := exists_isDensityMatrix_twoQubitCHSH_eq (𝕜 := 𝕜) hS
  have hpi : Real.pi / 2 ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  rw [cStarTwoQubitFull_def]
  refine le_csInf ⟨_, ⟨Real.pi / 2, Real.pi / 2, ρ₀, ⟨hpi, hpi, hρ₀, hS₀⟩, rfl⟩⟩ ?_
  rintro _ ⟨φA, φB, ρ, ⟨_, _, hρ, hS'⟩, rfl⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hterm (k : Bool) : analyticPinchingLowerBound S ≤
      relativeEntropyBits ρ (pinchingChannel (bipartitePinchingProj (dB := Fin 2)
        (if k then ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
          else ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA])) ρ) := by
    let P := if k then ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
      else ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA]
    let Λρ := pinchingChannel (bipartitePinchingProj (dB := Fin 2) P) ρ
    have hpinch := (abs_le.mp (abs_re_trace_pinched_twoQubitCHSH_le_two hρ φA φB k)).2
    have hcs : S - 2 ≤ 4 * ‖ρ - Λρ‖ := by
      linarith [(abs_le.mp (abs_re_trace_sub_twoQubitCHSH_le φA φB ρ Λρ)).2]
    have hsq : max 0 (S - 2) ^ 2 ≤ 16 * ‖ρ - Λρ‖ ^ 2 := by
      have := pow_le_pow_left₀ (le_max_left _ _) (max_le (by positivity) hcs) 2; linarith
    have hlb : analyticPinchingLowerBound S ≤ (Real.log 2)⁻¹ * ‖ρ - Λρ‖ ^ 2 := by
      rw [analyticPinchingLowerBound_def, div_le_iff₀ (by positivity)]
      nlinarith [mul_inv_cancel₀ hlog2.ne']
    exact hlb.trans (inv_log_two_mul_frobenius_norm_sq_le_relativeEntropyBits
      (isBinaryProjMeas_bip (dB := Fin 2) (by cases k <;> exact isBinaryProjMeas_angleProj _)) hρ)
  rw [relEntPinchingCost_def, show analyticPinchingLowerBound S =
    lam * analyticPinchingLowerBound S + (1 - lam) * analyticPinchingLowerBound S by ring]
  exact add_le_add (mul_le_mul_of_nonneg_left (hterm true) h0)
    (mul_le_mul_of_nonneg_left (hterm false) (sub_nonneg.mpr h1))
/-- Two-qubit lower bound on `[0, π / 2]²`: `analyticPinchingLowerBound S ≤ cStarTwoQubit 𝕜 λ S`. -/
theorem cStarTwoQubit_ge_analyticPinchingLowerBound {𝕜 : Type*} [RCLike 𝕜] {lam : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {S : ℝ}
    (hS : S ∈ Set.Icc (-2 * Real.sqrt 2) (2 * Real.sqrt 2)) :
    analyticPinchingLowerBound S ≤ cStarTwoQubit 𝕜 lam S := by
  have hfull := cStarTwoQubitFull_ge_analyticPinchingLowerBound (𝕜 := 𝕜) h0 h1 hS
  rw [cStarTwoQubitFull_eq_min h0 h1 hS] at hfull; exact hfull.trans (min_le_left _ _)
/-- **Arbitrary-dimension state-level analytical lower bound (`Section 3.6` / `App. Sec. 7`)**. -/
theorem relEntPinchingCost_ge_analyticPinchingLowerBound {𝕜 dA dB : Type*} [RCLike 𝕜]
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB] {lam : ℝ} (h0 : 0 ≤ lam)
    (h1 : lam ≤ 1) {PA0 PA1 : Fin 2 → Matrix dA dA 𝕜} {PB2 PB3 : Fin 2 → Matrix dB dB 𝕜}
    (hPA0 : IsBinaryProjMeas PA0) (hPA1 : IsBinaryProjMeas PA1)
    (hPB2 : IsBinaryProjMeas PB2) (hPB3 : IsBinaryProjMeas PB3)
    {ρ : Matrix (dA × dB) (dA × dB) 𝕜} (hρ : ρ.IsDensityMatrix) :
    analyticPinchingLowerBound (RCLike.re (ρ * projMeasCHSH PA0 PA1 PB2 PB3).trace) ≤
      relEntPinchingCost lam PA0 PA1 ρ :=
  le_relEntPinchingCost_of_convex_lower_bound h0 h1
    (convexOn_analyticPinchingLowerBound.subset (Set.subset_univ _) (convex_Icc _ _))
    (fun _ hs ↦ by rw [analyticPinchingLowerBound_eq_zero_of_le_two hs.2])
    (fun _ hs ↦ cStarTwoQubitFull_ge_analyticPinchingLowerBound h0 h1
      ⟨by linarith [hs.1, Real.sqrt_nonneg 2], hs.2⟩) hPA0 hPA1 hPB2 hPB3 hρ
/-- **Arbitrary-dimension `C*(S)` analytical lower bound**:
`max(0, S - 2)² / (16 log 2) ≤ cStar lam PA0 PA1 (projMeasCHSH PA0 PA1 PB2 PB3) S`. -/
theorem cStar_ge_analyticPinchingLowerBound {𝕜 dA dB : Type*} [RCLike 𝕜] [Fintype dA]
    [DecidableEq dA] [Fintype dB] [DecidableEq dB] {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {PA0 PA1 : Fin 2 → Matrix dA dA 𝕜} {PB2 PB3 : Fin 2 → Matrix dB dB 𝕜}
    (hPA0 : IsBinaryProjMeas PA0) (hPA1 : IsBinaryProjMeas PA1)
    (hPB2 : IsBinaryProjMeas PB2) (hPB3 : IsBinaryProjMeas PB3) {S : ℝ}
    (hfeas : ∃ ρ : Matrix (dA × dB) (dA × dB) 𝕜,
      ρ.IsDensityMatrix ∧ RCLike.re (ρ * projMeasCHSH PA0 PA1 PB2 PB3).trace = S) :
    analyticPinchingLowerBound S ≤ cStar lam PA0 PA1 (projMeasCHSH PA0 PA1 PB2 PB3) S :=
  cStar_ge_of_convex_lower_bound h0 h1
    (convexOn_analyticPinchingLowerBound.subset (Set.subset_univ _) (convex_Icc _ _))
    (fun _ hs ↦ by rw [analyticPinchingLowerBound_eq_zero_of_le_two hs.2])
    (fun _ hs ↦ cStarTwoQubitFull_ge_analyticPinchingLowerBound h0 h1
      ⟨by linarith [hs.1, Real.sqrt_nonneg 2], hs.2⟩) hPA0 hPA1 hPB2 hPB3 hfeas
/-- **End-to-end asymptotic DIQKD-RKB key-rate lower bound**: links `Protocol.lean`'s
`asymptoticKeyRate`, `secretFraction`, `siftingMatchProb`, and `basisWeight` to
`analyticPinchingLowerBound` for arbitrary finite-dimensional purifications. -/
theorem asymptoticKeyRate_ge_analytic {𝕜 dA dB dE : Type*} [RCLike 𝕜] [Fintype dA]
    [DecidableEq dA] [Fintype dB] [DecidableEq dB] [Fintype dE] [DecidableEq dE]
    (p Q0 Q1 : ℝ) {PA0 PA1 : Fin 2 → Matrix dA dA 𝕜} {PB2 PB3 : Fin 2 → Matrix dB dB 𝕜}
    (hPA0 : IsBinaryProjMeas PA0) (hPA1 : IsBinaryProjMeas PA1)
    (hPB2 : IsBinaryProjMeas PB2) (hPB3 : IsBinaryProjMeas PB3)
    {ψ : Matrix (dA × dB) dE 𝕜} (hψ : (ψ * ψᴴ).IsDensityMatrix) :
    let H0 := condEntropyRightGivenLeftBits
      (pureBipartiteState (coherentMeasMat PA0 ψ)).partialTraceLeft
    let H1 := condEntropyRightGivenLeftBits
      (pureBipartiteState (coherentMeasMat PA1 ψ)).partialTraceLeft
    let S := RCLike.re ((ψ * ψᴴ) * projMeasCHSH PA0 PA1 PB2 PB3).trace
    siftingMatchProb p * (analyticPinchingLowerBound S -
      basisWeight p * binEntropyBits Q0 - (1 - basisWeight p) * binEntropyBits Q1) ≤
      asymptoticKeyRate p (basisWeight p) H0 H1 Q0 Q1 := by
  intro H0 H1 S
  have hcost := relEntPinchingCost_ge_analyticPinchingLowerBound (basisWeight_nonneg p)
    (basisWeight_le_one p) hPA0 hPA1 hPB2 hPB3 hψ
  rw [← condEntropy_objective_eq_relEntPinchingCost (basisWeight p) hPA0 hPA1 ψ] at hcost
  rw [asymptoticKeyRate_def, secretFraction_def]
  exact mul_le_mul_of_nonneg_left (by linarith) (siftingMatchProb_pos p).le
end EndToEndBounds
end AnalyticLowerBound
end Papers.arxiv_2508_12938
end
