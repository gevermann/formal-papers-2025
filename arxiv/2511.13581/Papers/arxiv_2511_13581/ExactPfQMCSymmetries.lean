module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Detlef Lehmann, "Thermodynamics of the
   Fermi-Hubbard Model through Stochastic Calculus and Girsanov Transformation",
   arXiv:2511.13581 (v1), https://arxiv.org/abs/2511.13581v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13581.CorrelationWick
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Exact PfQMC Bogoliubov Symmetries (Exact Theorems 3.1, 3.2, 4.1, and 4.2)

Establishes exact Bogoliubov conjugation symmetries on the PfQMC evolution $U_k(\omega)$ and
correlation matrix $G_k(\omega)$ without Euler discretization: reality/block structure
(`exactPfQMC_realPack_of_w3_zero`), Theorems 3.2(a, b) (`exactPfQMC_symm_w1`, `exactPfQMC_symm_w2`),
and half-filling bipartite parity identities (`exactPfQMC_symm_w2_halfFilling`,
`exactPfQMC_symm_w1_halfFilling_zeroRS`, `exactPfQMC_symm_w2_halfFilling_zeroRS`).
-/

public section
noncomputable section

namespace Papers.arxiv_2511_13581

open Filter Topology MeasureTheory ProbabilityTheory Matrix
open scoped Matrix

local notation:max "CMat " Γ:arg => Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ
local notation:max "RMat " Γ:arg => Matrix (SpinSite Γ) (SpinSite Γ) ℝ
local notation:max "SMat " Γ:arg R:arg => Matrix (SpinSite Γ) (SpinSite Γ) R
local notation "mℂ" => algebraMap ℝ ℂ

section ImportedDefAPI
variable {Γ R : Type*}

private lemma spinBlock_ofSpinBlocks_uu (A B C D : Matrix Γ Γ R) :
    spinBlock (ofSpinBlocks A B C D) .up .up = A := rfl
private lemma spinBlock_ofSpinBlocks_ud (A B C D : Matrix Γ Γ R) :
    spinBlock (ofSpinBlocks A B C D) .up .down = B := rfl
private lemma spinBlock_ofSpinBlocks_du (A B C D : Matrix Γ Γ R) :
    spinBlock (ofSpinBlocks A B C D) .down .up = C := rfl
private lemma spinBlock_ofSpinBlocks_dd (A B C D : Matrix Γ Γ R) :
    spinBlock (ofSpinBlocks A B C D) .down .down = D := rfl

private lemma dh1Mat_eq [Fintype Γ] [DecidableEq Γ] (sqrtU ν₁ : ℂ) (ε₁ dt : ℝ) (φ : Γ → ℝ) :
    dh1Mat sqrtU ν₁ ε₁ dt φ =
      ∑ j : Γ, (sqrtU * ((Real.sqrt dt : ℝ) : ℂ) * (φ j : ℂ)) • chanD ν₁ (ε₁ : ℂ) j := rfl

private lemma dh2Mat_eq [Fintype Γ] [DecidableEq Γ] (sqrtU ν₂ : ℂ) (ε₂ dt : ℝ) (ξ : Γ → ℝ) :
    dh2Mat sqrtU ν₂ ε₂ dt ξ =
      ∑ j : Γ, (sqrtU * ((Real.sqrt dt : ℝ) : ℂ) * (ξ j : ℂ)) • chanE ν₂ (ε₂ : ℂ) j := rfl

private lemma dh3Mat_eq [Fintype Γ] [DecidableEq Γ] (sqrtU ν₃ : ℂ) (ε₃ dt : ℝ) (θ : Γ → ℝ) :
    dh3Mat sqrtU ν₃ ε₃ dt θ =
      ∑ j : Γ, (sqrtU * ((Real.sqrt dt : ℝ) : ℂ) * (θ j : ℂ)) • chanF ν₃ (ε₃ : ℂ) j := rfl

private lemma hubbardStepList_eq [Fintype Γ] [DecidableEq Γ] (ε : Matrix Γ Γ ℝ) (μ r s : ℝ)
    (sqrtU ν₁ ν₂ ν₃ : ℂ) (ε₁ ε₂ ε₃ dt : ℝ) (step : HubbardStepNoise Γ) :
    hubbardStepList ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt step =
      [Complex.I • ((dt : ℂ) • h0Matrix ε μ r s),
       Complex.I • dh1Mat sqrtU ν₁ ε₁ dt step.1,
       Complex.I • dh2Mat sqrtU ν₂ ε₂ dt step.2.1,
       Complex.I • dh3Mat sqrtU ν₃ ε₃ dt step.2.2] := rfl

private lemma hubbardMatrixList_eq [Fintype Γ] [DecidableEq Γ] (ε : Matrix Γ Γ ℝ) (μ r s : ℝ)
    (sqrtU ν₁ ν₂ ν₃ : ℂ) (ε₁ ε₂ ε₃ dt : ℝ) {k : ℕ} (ω : HubbardPathNoise Γ k) :
    hubbardMatrixList ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt ω =
      (List.finRange k).flatMap fun ℓ ↦
        hubbardStepList ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt (ω ℓ) := rfl

private lemma signMat_eq [DecidableEq Γ] (P : BipartitePartition Γ) :
    P.signMat = Matrix.diagonal (fun j ↦ by classical exact if P.isA j then (1 : ℝ) else -1) :=
  by classical rfl

private lemma signMat_apply [DecidableEq Γ] (P : BipartitePartition Γ) (i j : Γ) :
    P.signMat i j =
      if i = j then (by classical exact if P.isA i then (1 : ℝ) else -1) else 0 := by
  classical rw [signMat_eq, Matrix.diagonal_apply]

private lemma qConj_eq (εu : ℝ) (M : RMat Γ) :
    qConj εu M = ofSpinBlocks (spinBlock M .down .down) (εu • spinBlock M .down .up)
      (εu • spinBlock M .up .down) (spinBlock M .up .up) := rfl

end ImportedDefAPI

section BlockHelpers
variable {Γ : Type*}

private lemma ofSpinBlocks_mul {R : Type*} [Fintype Γ] [NonUnitalNonAssocSemiring R]
    (A B C D E F G H : Matrix Γ Γ R) :
    ofSpinBlocks A B C D * ofSpinBlocks E F G H =
      ofSpinBlocks (A * E + B * G) (A * F + B * H) (C * E + D * G) (C * F + D * H) := by
  ext ⟨σ, i⟩ ⟨τ, j⟩
  cases σ <;> cases τ <;> simp [Matrix.mul_apply, Fintype.sum_prod_type]

private lemma ofSpinBlocks_transpose {R : Type*} (A B C D : Matrix Γ Γ R) :
    (ofSpinBlocks A B C D)ᵀ = ofSpinBlocks Aᵀ Cᵀ Bᵀ Dᵀ := by
  ext ⟨σ, i⟩ ⟨τ, j⟩; cases σ <;> cases τ <;> rfl

private lemma ofSpinBlocks_neg {R : Type*} [Neg R] (A B C D : Matrix Γ Γ R) :
    -(ofSpinBlocks A B C D) = ofSpinBlocks (-A) (-B) (-C) (-D) := by
  ext ⟨σ, i⟩ ⟨τ, j⟩; cases σ <;> cases τ <;> rfl

private lemma ofSpinBlocks_smul {S R : Type*} [SMul S R] (c : S) (A B C D : Matrix Γ Γ R) :
    c • ofSpinBlocks A B C D = ofSpinBlocks (c • A) (c • B) (c • C) (c • D) := by
  ext ⟨σ, i⟩ ⟨τ, j⟩; cases σ <;> cases τ <;> rfl

private lemma ofSpinBlocks_one {R : Type*} [DecidableEq Γ] [Zero R] [One R] :
    ofSpinBlocks (1 : Matrix Γ Γ R) 0 0 1 = 1 := by
  ext ⟨σ, i⟩ ⟨τ, j⟩; cases σ <;> cases τ <;> simp [Matrix.one_apply]

private lemma ofSpinBlocks_sum {ι R : Type*} [AddCommMonoid R] (s : Finset ι)
    (A B C D : ι → Matrix Γ Γ R) :
    ∑ k ∈ s, ofSpinBlocks (A k) (B k) (C k) (D k) =
      ofSpinBlocks (∑ k ∈ s, A k) (∑ k ∈ s, B k) (∑ k ∈ s, C k) (∑ k ∈ s, D k) := by
  ext ⟨σ, i⟩ ⟨τ, j⟩; cases σ <;> cases τ <;> simp [Matrix.sum_apply]

private lemma ofFlavorBlocks_neg {R : Type*} [Neg R] (A B C D : SMat Γ R) :
    -(ofFlavorBlocks A B C D) = ofFlavorBlocks (-A) (-B) (-C) (-D) := by
  ext ⟨f₁, p⟩ ⟨f₂, q⟩; fin_cases f₁ <;> fin_cases f₂ <;> rfl

private lemma ofFlavorBlocks_one {R : Type*} [DecidableEq Γ] [Zero R] [One R] :
    ofFlavorBlocks (1 : SMat Γ R) 0 0 1 = 1 := by
  ext ⟨f₁, p⟩ ⟨f₂, q⟩; fin_cases f₁ <;> fin_cases f₂ <;> simp [Matrix.one_apply]

private lemma ofFlavorBlocks_sum {ι R : Type*} [AddCommMonoid R] (s : Finset ι)
    (A B C D : ι → SMat Γ R) :
    ∑ k ∈ s, ofFlavorBlocks (A k) (B k) (C k) (D k) =
      ofFlavorBlocks (∑ k ∈ s, A k) (∑ k ∈ s, B k) (∑ k ∈ s, C k) (∑ k ∈ s, D k) := by
  ext ⟨f₁, p⟩ ⟨f₂, q⟩; fin_cases f₁ <;> fin_cases f₂ <;> simp [Matrix.sum_apply]

private lemma diagSpin_conj_ofSpinBlocks {R : Type*} [Fintype Γ] [Ring R]
    (S₁ S₂ : Matrix Γ Γ R) (M : SMat Γ R) :
    ofSpinBlocks S₁ 0 0 S₂ * M * ofSpinBlocks S₁ 0 0 S₂ =
      ofSpinBlocks (S₁ * spinBlock M .up .up * S₁) (S₁ * spinBlock M .up .down * S₂)
        (S₂ * spinBlock M .down .up * S₁) (S₂ * spinBlock M .down .down * S₂) := by
  conv_lhs => rw [← ofSpinBlocks_spinBlock M]
  simp only [ofSpinBlocks_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

private lemma offSpin_conj_ofSpinBlocks {R : Type*} [Fintype Γ] [Ring R]
    (S₁ S₂ : Matrix Γ Γ R) (M : SMat Γ R) :
    ofSpinBlocks 0 S₁ S₂ 0 * M * ofSpinBlocks 0 S₁ S₂ 0 =
      ofSpinBlocks (S₁ * spinBlock M .down .down * S₂) (S₁ * spinBlock M .down .up * S₁)
        (S₂ * spinBlock M .up .down * S₂) (S₂ * spinBlock M .up .up * S₁) := by
  conv_lhs => rw [← ofSpinBlocks_spinBlock M]
  simp only [ofSpinBlocks_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

private lemma map_star_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    (A * B).map star = A.map star * B.map star := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_star_one {ι : Type*} [DecidableEq ι] :
    (1 : Matrix ι ι ℂ).map star = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

private lemma map_star_zero {ι : Type*} : (0 : Matrix ι ι ℂ).map star = 0 := by
  ext i j; simp

private lemma map_star_neg {ι : Type*} (A : Matrix ι ι ℂ) : (-A).map star = -(A.map star) := by
  ext i j; simp

private lemma map_star_add {ι : Type*} (A B : Matrix ι ι ℂ) :
    (A + B).map star = A.map star + B.map star := by
  ext i j; simp

private lemma map_star_sub {ι : Type*} (A B : Matrix ι ι ℂ) :
    (A - B).map star = A.map star - B.map star := by
  ext i j; simp

private lemma map_star_smul {ι : Type*} (c : ℂ) (A : Matrix ι ι ℂ) :
    (c • A).map star = star c • A.map star := by
  ext i j; simp

private lemma map_star_transpose {ι : Type*} (A : Matrix ι ι ℂ) :
    (Aᵀ).map star = (A.map star)ᵀ := by
  ext i j; simp

private lemma map_star_mℂ {ι : Type*} (A : Matrix ι ι ℝ) : (A.map mℂ).map star = A.map mℂ := by
  ext i j; simp

private lemma map_star_ofFlavorBlocks (A B C D : SMat Γ ℂ) :
    (ofFlavorBlocks A B C D).map star =
      ofFlavorBlocks (A.map star) (B.map star) (C.map star) (D.map star) := by
  ext ⟨f₁, p⟩ ⟨f₂, q⟩; fin_cases f₁ <;> fin_cases f₂ <;> rfl

private lemma map_star_ofSpinBlocks (A B C D : Matrix Γ Γ ℂ) :
    (ofSpinBlocks A B C D).map star =
      ofSpinBlocks (A.map star) (B.map star) (C.map star) (D.map star) := by
  ext ⟨σ, i⟩ ⟨τ, j⟩; cases σ <;> cases τ <;> rfl

private lemma star_I_eq : star Complex.I = -Complex.I := by simp
private lemma star_two_eq : star (2 : ℂ) = 2 := by norm_num

private lemma map_mℂ_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) :
    (A * B).map mℂ = A.map mℂ * B.map mℂ := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_mℂ_one {ι : Type*} [DecidableEq ι] : (1 : Matrix ι ι ℝ).map mℂ = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

private lemma map_mℂ_zero {ι : Type*} : (0 : Matrix ι ι ℝ).map mℂ = 0 := by
  ext i j; simp

private lemma map_mℂ_neg {ι : Type*} (A : Matrix ι ι ℝ) : (-A).map mℂ = -(A.map mℂ) := by
  ext i j; simp

private lemma map_mℂ_ofSpinBlocks (A B C D : Matrix Γ Γ ℝ) :
    (ofSpinBlocks A B C D).map mℂ =
      ofSpinBlocks (A.map mℂ) (B.map mℂ) (C.map mℂ) (D.map mℂ) := by
  ext ⟨σ, i⟩ ⟨τ, j⟩; cases σ <;> cases τ <;> rfl

private lemma signMat_conj_unitDiag [Fintype Γ] [DecidableEq Γ]
    (P : BipartitePartition Γ) (k : Γ) :
    P.signMat.map mℂ * unitDiag (R := ℂ) k * P.signMat.map mℂ = unitDiag k := by
  classical
  ext i j
  simp only [Matrix.mul_apply, Matrix.map_apply, Complex.coe_algebraMap, unitDiag_apply,
    signMat_apply]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single k]
    · by_cases hik : i = k
      · subst hik
        by_cases hjk : j = i
        · subst hjk; simp; split_ifs <;> norm_num
        · simp [Ne.symm hjk]
      · by_cases hjk : j = k
        · subst hjk; simp [hik]
        · simp [hjk, Ne.symm hjk]
    · intro y _ hyk; simp [hyk]
    · simp
  · intro x _ hxk
    rw [Finset.sum_eq_zero fun y _ ↦ by simp [hxk], zero_mul]
  · simp

end BlockHelpers

theorem exp_map_star {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    (NormedSpace.exp M).map star = NormedSpace.exp (M.map star) := by
  have hmap : ∀ N : Matrix ι ι ℂ, N.map star = (Nᵀ)ᴴ := fun N ↦ by ext i j; simp
  rw [hmap (NormedSpace.exp M), ← Matrix.exp_transpose, ← Matrix.exp_conjTranspose, ← hmap M]

private lemma map_star_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.det ≠ 0) :
    (A⁻¹).map star = (A.map star)⁻¹ := by
  have hmul : A.map star * (A⁻¹).map star = 1 := by
    rw [← map_star_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA), map_star_one]
  exact (Matrix.inv_eq_right_inv hmul).symm

private lemma thermoEvolution_conj {Γ : Type*} [Fintype Γ] [LinearOrder Γ] (S : CMat Γ)
    (hS : S * S = 1) :
    ∀ hs : List (CMat Γ),
      thermoEvolution (hs.map fun h ↦ S * h * S) = S * thermoEvolution hs * S
  | [] => by simp [thermoEvolution_nil, hS]
  | h :: hs => by
    have hunit : IsUnit S := IsUnit.of_mul_eq_one S hS
    have hinv : S⁻¹ = S := Matrix.inv_eq_right_inv hS
    have hneg : -(S * h * S) = S * (-h) * S := by simp
    rw [List.map_cons, thermoEvolution_cons, thermoEvolution_cons, hneg,
      thermoEvolution_conj S hS hs]
    have hexp := Matrix.exp_conj S (-h) hunit
    rw [hinv] at hexp
    rw [hexp]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc S S, hS, Matrix.one_mul]

private lemma thermoEvolution_map_star_conj {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (hs : List (CMat Γ)) :
    thermoEvolution (hs.map fun h ↦ h.map star) = (thermoEvolution hs).map star := by
  induction hs with
  | nil => simp [thermoEvolution_nil]
  | cons h hs ih =>
    rw [List.map_cons, thermoEvolution_cons, thermoEvolution_cons, ← map_star_neg h,
      ← exp_map_star (-h), ih, ← map_star_mul]

private lemma inv_one_add_conj {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {S U : CMat Γ}
    (hS : S * S = 1) (hU : (1 + U).det ≠ 0) :
    S * (1 + U)⁻¹ * S = (1 + S * U * S)⁻¹ := by
  have hmul : (1 + S * U * S) * (S * (1 + U)⁻¹ * S) = 1 := by
    have h1 : 1 + S * U * S = S * (1 + U) * S := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hS]
    rw [h1]
    calc (S * (1 + U) * S) * (S * (1 + U)⁻¹ * S)
        = S * (1 + U) * (S * S) * (1 + U)⁻¹ * S := by simp only [Matrix.mul_assoc]
      _ = S * ((1 + U) * (1 + U)⁻¹) * S := by
          rw [hS, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hU), Matrix.mul_one, hS]
  exact (Matrix.inv_eq_right_inv hmul).symm

private lemma conj_corr_of_list {Γ : Type*} [Fintype Γ] [LinearOrder Γ] {S : CMat Γ}
    (hS : S * S = 1) {hs : List (CMat Γ)} (hU : (1 + thermoEvolution hs).det ≠ 0)
    (hcomm : ∀ h ∈ hs, S * h * S = h) :
    let G := Complex.I • ((2 : ℂ) • (1 + thermoEvolution hs)⁻¹ - 1)
    S * G * S = G := by
  dsimp only
  have hSU : S * thermoEvolution hs * S = thermoEvolution hs := by
    rw [← thermoEvolution_conj S hS hs, List.map_congr_left hcomm]; simp
  have hinv : S * (1 + thermoEvolution hs)⁻¹ * S = (1 + thermoEvolution hs)⁻¹ := by
    rw [inv_one_add_conj hS hU, hSU]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hS,
    hinv]

private lemma conj_corr_star_of_list {Γ : Type*} [Fintype Γ] [LinearOrder Γ] {S : CMat Γ}
    (hS : S * S = 1) {hs : List (CMat Γ)} (hU : (1 + thermoEvolution hs).det ≠ 0)
    (hstar : ∀ h ∈ hs, S * h * S = h.map star) :
    let G := Complex.I • ((2 : ℂ) • (1 + thermoEvolution hs)⁻¹ - 1)
    S * G * S = -(G.map star) := by
  dsimp only
  have hSU : S * thermoEvolution hs * S = (thermoEvolution hs).map star := by
    rw [← thermoEvolution_conj S hS hs, List.map_congr_left hstar, thermoEvolution_map_star_conj]
  have h1U : (1 + thermoEvolution hs).map star = 1 + (thermoEvolution hs).map star := by
    rw [map_star_add, map_star_one]
  have hinv : S * (1 + thermoEvolution hs)⁻¹ * S = ((1 + thermoEvolution hs)⁻¹).map star := by
    rw [inv_one_add_conj hS hU, hSU, ← h1U, ← map_star_inv hU]
  have h1 : S * ((2 : ℂ) • (1 + thermoEvolution hs)⁻¹ - 1) * S =
      ((2 : ℂ) • (1 + thermoEvolution hs)⁻¹ - 1).map star := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hS,
      hinv]
    rw [map_star_sub, map_star_smul, map_star_one, star_two_eq]
  rw [Matrix.mul_smul, Matrix.smul_mul, h1, map_star_smul, star_I_eq, neg_smul, neg_neg]

theorem complex_real_of_sq_nonneg {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (hz : z ^ 2 = (r : ℂ)) :
    z.im = 0 := by
  have him : 2 * z.re * z.im = 0 := by
    have := congrArg Complex.im hz
    simp only [sq, Complex.mul_im, Complex.ofReal_im] at this
    linarith
  have hre : z.re ^ 2 - z.im ^ 2 = r := by
    have := congrArg Complex.re hz
    simpa [sq] using this
  rcases mul_eq_zero.mp him with h2 | hzim
  · rcases mul_eq_zero.mp h2 with h0 | hzre
    · norm_num at h0
    · have him2 : z.im ^ 2 ≤ 0 := by nlinarith
      exact sq_eq_zero_iff.mp (le_antisymm him2 (sq_nonneg _))
  · exact hzim

theorem complex_imag_of_sq_nonpos {z : ℂ} {r : ℝ} (hr : r ≤ 0) (hz : z ^ 2 = (r : ℂ)) :
    z.re = 0 := by
  have him : 2 * z.re * z.im = 0 := by
    have := congrArg Complex.im hz
    simp only [sq, Complex.mul_im, Complex.ofReal_im] at this
    linarith
  have hre : z.re ^ 2 - z.im ^ 2 = r := by
    have := congrArg Complex.re hz
    simpa [sq] using this
  rcases mul_eq_zero.mp him with h2 | hzim
  · rcases mul_eq_zero.mp h2 with h0 | hzre
    · norm_num at h0
    · exact hzre
  · have hre2 : z.re ^ 2 ≤ 0 := by rw [hzim] at hre; nlinarith [sq_nonneg z.re]
    exact sq_eq_zero_iff.mp (le_antisymm hre2 (sq_nonneg _))

/-- Exact real density block $\rho = \mathrm{Re}(G_{01})$ extracted from `G`. -/
def exactRho {Γ : Type*} (G : CMat Γ) : RMat Γ :=
  (flavorBlock G 0 1).map Complex.re

/-- Exact real Majorana-$a$ block $F^a = \mathrm{Re}(-i G_{00})$ extracted from `G`. -/
def exactFa {Γ : Type*} (G : CMat Γ) : RMat Γ :=
  ((-Complex.I) • flavorBlock G 0 0).map Complex.re

/-- Exact real Majorana-$b$ block $F^b = \mathrm{Re}(-i G_{11})$ extracted from `G`. -/
def exactFb {Γ : Type*} (G : CMat Γ) : RMat Γ :=
  ((-Complex.I) • flavorBlock G 1 1).map Complex.re

@[simp] theorem exactRho_apply {Γ : Type*} (G : CMat Γ) (p q : SpinSite Γ) :
    exactRho G p q = (G (0, p.1, p.2) (1, q.1, q.2)).re := by
  unfold exactRho; simp [flavorBlock_apply]

theorem exactRho_def {Γ : Type*} (G : CMat Γ) :
    exactRho G = (flavorBlock G 0 1).map Complex.re := by unfold exactRho; rfl

@[simp] theorem exactFa_apply {Γ : Type*} (G : CMat Γ) (p q : SpinSite Γ) :
    exactFa G p q = (G (0, p.1, p.2) (0, q.1, q.2)).im := by
  unfold exactFa; simp [flavorBlock_apply]

theorem exactFa_def {Γ : Type*} (G : CMat Γ) :
    exactFa G = ((-Complex.I) • flavorBlock G 0 0).map Complex.re := by unfold exactFa; rfl

@[simp] theorem exactFb_apply {Γ : Type*} (G : CMat Γ) (p q : SpinSite Γ) :
    exactFb G p q = (G (1, p.1, p.2) (1, q.1, q.2)).im := by
  unfold exactFb; simp [flavorBlock_apply]

theorem exactFb_def {Γ : Type*} (G : CMat Γ) :
    exactFb G = ((-Complex.I) • flavorBlock G 1 1).map Complex.re := by unfold exactFb; rfl

private def sabFlipMat {Γ : Type*} [DecidableEq Γ] : CMat Γ :=
  ofFlavorBlocks 1 0 0 (-1)

private lemma sabFlipMat_mul_self {Γ : Type*} [Fintype Γ] [DecidableEq Γ] :
    sabFlipMat (Γ := Γ) * sabFlipMat = 1 := by
  rw [sabFlipMat, ofFlavorBlocks_mul]
  simp [ofFlavorBlocks_one]

private lemma sabFlipMat_conj_ofFlavorBlocks {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (A B C D : SMat Γ ℂ) :
    sabFlipMat * ofFlavorBlocks A B C D * sabFlipMat = ofFlavorBlocks A (-B) (-C) D := by
  simp only [sabFlipMat, ofFlavorBlocks_mul, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_mul_neg]

private lemma realPack_of_sab_skew {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {G : CMat Γ}
    (hsab : sabFlipMat * G * sabFlipMat = -(G.map star)) (hskew : Gᵀ = -G) :
    G = realPack (exactRho G) (exactFa G) (exactFb G) ∧
      (exactFa G)ᵀ = -exactFa G ∧ (exactFb G)ᵀ = -exactFb G := by
  have hof : G = ofFlavorBlocks (flavorBlock G 0 0) (flavorBlock G 0 1)
      (flavorBlock G 1 0) (flavorBlock G 1 1) := by
    ext ⟨f₁, p⟩ ⟨f₂, q⟩
    fin_cases f₁ <;> fin_cases f₂ <;>
      simp only [Fin.zero_eta, Fin.mk_one, ofFlavorBlocks_00, ofFlavorBlocks_01,
        ofFlavorBlocks_10, ofFlavorBlocks_11, flavorBlock_apply, Prod.eta]
  have hL := sabFlipMat_conj_ofFlavorBlocks (flavorBlock G 0 0) (flavorBlock G 0 1)
    (flavorBlock G 1 0) (flavorBlock G 1 1)
  rw [← hof, hsab] at hL
  have h00_re : ∀ p q, (G (0, p) (0, q)).re = 0 := fun p q ↦ by
    have hc := congrArg Complex.re (congr_fun (congr_fun hL (0, p)) (0, q))
    simp only [ofFlavorBlocks_00, Matrix.neg_apply, Matrix.map_apply, Complex.star_def,
      Complex.conj_re, Complex.neg_re, flavorBlock_apply] at hc
    linarith
  have h11_re : ∀ p q, (G (1, p) (1, q)).re = 0 := fun p q ↦ by
    have hc := congrArg Complex.re (congr_fun (congr_fun hL (1, p)) (1, q))
    simp only [ofFlavorBlocks_11, Matrix.neg_apply, Matrix.map_apply, Complex.star_def,
      Complex.conj_re, Complex.neg_re, flavorBlock_apply] at hc
    linarith
  have h01_im : ∀ p q, (G (0, p) (1, q)).im = 0 := fun p q ↦ by
    have hc := congrArg Complex.im (congr_fun (congr_fun hL (0, p)) (1, q))
    simp only [ofFlavorBlocks_01, Matrix.neg_apply, Matrix.map_apply, Complex.star_def,
      Complex.conj_im, Complex.neg_im, neg_neg, flavorBlock_apply] at hc
    linarith
  have hskew_10 : ∀ p q, G (1, p) (0, q) = -G (0, q) (1, p) := fun p q ↦ by
    simpa using congr_fun (congr_fun hskew (0, q)) (1, p)
  have hpack : G = realPack (exactRho G) (exactFa G) (exactFb G) := by
    ext ⟨f₁, σ₁, i⟩ ⟨f₂, σ₂, j⟩
    fin_cases f₁ <;> fin_cases f₂ <;> simp only [Fin.zero_eta, Fin.mk_one, realPack_def]
    · simp only [ofFlavorBlocks_00, Matrix.smul_apply, Matrix.map_apply, Complex.coe_algebraMap,
        smul_eq_mul, exactFa_apply]
      exact Complex.ext (by simp [h00_re (σ₁, i) (σ₂, j)]) (by simp)
    · simp only [ofFlavorBlocks_01, Matrix.map_apply, Complex.coe_algebraMap, exactRho_apply]
      exact Complex.ext rfl (h01_im (σ₁, i) (σ₂, j))
    · simp only [ofFlavorBlocks_10, Matrix.neg_apply, Matrix.map_apply, Matrix.transpose_apply,
        Complex.coe_algebraMap, exactRho_apply]
      rw [hskew_10 (σ₁, i) (σ₂, j)]
      exact Complex.ext (by simp) (by simp [h01_im (σ₂, j) (σ₁, i)])
    · simp only [ofFlavorBlocks_11, Matrix.smul_apply, Matrix.map_apply, Complex.coe_algebraMap,
        smul_eq_mul, exactFb_apply]
      exact Complex.ext (by simp [h11_re (σ₁, i) (σ₂, j)]) (by simp)
  have hFaT : (exactFa G)ᵀ = -exactFa G := by
    ext p q
    have hk := congr_fun (congr_fun hskew (0, q)) (0, p)
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hk ⊢
    rw [exactFa_apply, exactFa_apply, Prod.eta, Prod.eta, hk, Complex.neg_im, neg_neg]
  have hFbT : (exactFb G)ᵀ = -exactFb G := by
    ext p q
    have hk := congr_fun (congr_fun hskew (1, q)) (1, p)
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hk ⊢
    rw [exactFb_apply, exactFb_apply, Prod.eta, Prod.eta, hk, Complex.neg_im, neg_neg]
  exact ⟨hpack, hFaT, hFbT⟩

private lemma realPack_eq_inj {Γ : Type*} {ρ₁ ρ₂ Fa₁ Fa₂ Fb₁ Fb₂ : RMat Γ}
    (h : realPack ρ₁ Fa₁ Fb₁ = realPack ρ₂ Fa₂ Fb₂) :
    ρ₁ = ρ₂ ∧ Fa₁ = Fa₂ ∧ Fb₁ = Fb₂ := by
  refine ⟨?_, ?_, ?_⟩
  · ext p q
    have := congrArg Complex.re (congr_fun (congr_fun h (0, p)) (1, q))
    simpa [realPack_def] using this
  · ext p q
    have := congrArg Complex.im (congr_fun (congr_fun h (0, p)) (0, q))
    simpa [realPack_def] using this
  · ext p q
    have := congrArg Complex.im (congr_fun (congr_fun h (1, p)) (1, q))
    simpa [realPack_def] using this

private lemma conj_diag_ofFlavorBlocks {Γ : Type*} [Fintype Γ]
    (S₁ S₂ : SMat Γ ℂ) (A B C D : SMat Γ ℂ) :
    ofFlavorBlocks S₁ 0 0 S₂ * ofFlavorBlocks A B C D * ofFlavorBlocks S₁ 0 0 S₂ =
      ofFlavorBlocks (S₁ * A * S₁) (S₁ * B * S₂) (S₂ * C * S₁) (S₂ * D * S₂) := by
  simp only [ofFlavorBlocks_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

private lemma mul_diag_ofFlavorBlocks {Γ : Type*} [Fintype Γ]
    (S₁ S₂ T₁ T₂ : SMat Γ ℂ) :
    ofFlavorBlocks S₁ 0 0 S₂ * ofFlavorBlocks T₁ 0 0 T₂ =
      ofFlavorBlocks (S₁ * T₁) 0 0 (S₂ * T₂) := by
  simp only [ofFlavorBlocks_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

private lemma conj_off_ofFlavorBlocks {Γ : Type*} [Fintype Γ]
    (P : SMat Γ ℂ) (A B C D : SMat Γ ℂ) :
    ofFlavorBlocks 0 (-P) P 0 * ofFlavorBlocks A B C D * ofFlavorBlocks 0 P (-P) 0 =
      ofFlavorBlocks (P * D * P) (-(P * C * P)) (-(P * B * P)) (P * A * P) := by
  simp only [ofFlavorBlocks_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg]

private lemma swapPC_mul_self {Γ : Type*} [Fintype Γ] [DecidableEq Γ] :
    ((swapP (Γ := Γ)).map mℂ) * ((swapP (Γ := Γ)).map mℂ) = 1 := by
  rw [← map_mℂ_mul, swapP_mul_self, map_mℂ_one]

private lemma realPack_conj_diag {Γ : Type*} [Fintype Γ]
    {S₁ S₂ : RMat Γ} (hS₁ : S₁ᵀ = S₁) (hS₂ : S₂ᵀ = S₂) (ρ Fa Fb : RMat Γ) :
    ofFlavorBlocks (S₁.map mℂ) 0 0 (S₂.map mℂ) * realPack ρ Fa Fb *
        ofFlavorBlocks (S₁.map mℂ) 0 0 (S₂.map mℂ) =
      realPack (S₁ * ρ * S₂) (S₁ * Fa * S₁) (S₂ * Fb * S₂) := by
  rw [realPack_def, realPack_def, conj_diag_ofFlavorBlocks]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.transpose_mul, hS₁, hS₂, ← map_mℂ_mul, Matrix.mul_assoc]

private lemma dh1Mat_zero {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (sqrtU : ℂ) (ε₁ dt : ℝ) (φ : Γ → ℝ) : dh1Mat sqrtU 0 ε₁ dt φ = 0 := by
  rw [dh1Mat_eq]; refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [chanD_def]; simp

private lemma dh2Mat_zero {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (sqrtU : ℂ) (ε₂ dt : ℝ) (ξ : Γ → ℝ) : dh2Mat sqrtU 0 ε₂ dt ξ = 0 := by
  rw [dh2Mat_eq]; refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [chanE_def]; simp

private lemma dh3Mat_zero {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (sqrtU : ℂ) (ε₃ dt : ℝ) (θ : Γ → ℝ) : dh3Mat sqrtU 0 ε₃ dt θ = 0 := by
  rw [dh3Mat_eq]; refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [chanF_def]; simp

private lemma dh1Mat_eq_ofFlavorBlocks {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (sqrtU ν₁ : ℂ) (ε₁ dt : ℝ) (φ : Γ → ℝ) :
    let D := ∑ j : Γ, (sqrtU * ν₁ * ((Real.sqrt dt : ℝ) : ℂ) * (φ j : ℂ)) • unitDiag j
    Complex.I • dh1Mat sqrtU ν₁ ε₁ dt φ = ofFlavorBlocks 0
      (Complex.I • ofSpinBlocks D 0 0 (-((ε₁ : ℂ) • D)))
      (Complex.I • ofSpinBlocks (-D) 0 0 ((ε₁ : ℂ) • D)) 0 := by
  intro D
  have hc (j : Γ) : (sqrtU * ((Real.sqrt dt : ℝ) : ℂ) * (φ j : ℂ)) • chanD ν₁ (ε₁ : ℂ) j =
      let d := (sqrtU * ν₁ * ((Real.sqrt dt : ℝ) : ℂ) * (φ j : ℂ)) • unitDiag j
      ofFlavorBlocks 0 (ofSpinBlocks d 0 0 (-((ε₁ : ℂ) • d)))
        (ofSpinBlocks (-d) 0 0 ((ε₁ : ℂ) • d)) 0 := by
    have hmul : sqrtU * ((Real.sqrt dt : ℝ) : ℂ) * (φ j : ℂ) * ν₁ =
        sqrtU * ν₁ * ((Real.sqrt dt : ℝ) : ℂ) * (φ j : ℂ) := by ring
    rw [chanD_def, smul_smul, hmul, ofFlavorBlocks_smul, ofSpinBlocks_smul, ofSpinBlocks_smul]
    simp only [smul_zero, smul_neg, smul_comm (sqrtU * ν₁ * ((Real.sqrt dt : ℝ) : ℂ) * (φ j : ℂ))
      (ε₁ : ℂ)]
  rw [dh1Mat_eq]
  simp_rw [hc, ofFlavorBlocks_sum, Finset.sum_const_zero, ofSpinBlocks_sum,
    Finset.sum_neg_distrib, ← Finset.smul_sum, Finset.sum_const_zero, ofFlavorBlocks_smul]
  simp only [smul_zero]
  rfl

private lemma dh2Mat_eq_ofFlavorBlocks {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (sqrtU ν₂ : ℂ) (ε₂ dt : ℝ) (ξ : Γ → ℝ) :
    let E := ∑ j : Γ, (sqrtU * ν₂ * ((Real.sqrt dt : ℝ) : ℂ) * (ξ j : ℂ)) • unitDiag j
    Complex.I • dh2Mat sqrtU ν₂ ε₂ dt ξ = ofFlavorBlocks 0
      (Complex.I • ofSpinBlocks 0 E ((ε₂ : ℂ) • E) 0)
      (Complex.I • ofSpinBlocks 0 (-((ε₂ : ℂ) • E)) (-E) 0) 0 := by
  intro E
  have hc (j : Γ) : (sqrtU * ((Real.sqrt dt : ℝ) : ℂ) * (ξ j : ℂ)) • chanE ν₂ (ε₂ : ℂ) j =
      let e := (sqrtU * ν₂ * ((Real.sqrt dt : ℝ) : ℂ) * (ξ j : ℂ)) • unitDiag j
      ofFlavorBlocks 0 (ofSpinBlocks 0 e ((ε₂ : ℂ) • e) 0)
        (ofSpinBlocks 0 (-((ε₂ : ℂ) • e)) (-e) 0) 0 := by
    have hmul : sqrtU * ((Real.sqrt dt : ℝ) : ℂ) * (ξ j : ℂ) * ν₂ =
        sqrtU * ν₂ * ((Real.sqrt dt : ℝ) : ℂ) * (ξ j : ℂ) := by ring
    rw [chanE_def, smul_smul, hmul, ofFlavorBlocks_smul, ofSpinBlocks_smul, ofSpinBlocks_smul]
    simp only [smul_zero, smul_neg, smul_comm (sqrtU * ν₂ * ((Real.sqrt dt : ℝ) : ℂ) * (ξ j : ℂ))
      (ε₂ : ℂ)]
  rw [dh2Mat_eq]
  simp_rw [hc, ofFlavorBlocks_sum, Finset.sum_const_zero, ofSpinBlocks_sum,
    Finset.sum_neg_distrib, ← Finset.smul_sum, Finset.sum_const_zero, ofFlavorBlocks_smul]
  simp only [smul_zero]
  rfl

private lemma hubbardStepList_sab_star {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ) (sqrtU ν₁ ν₂ ν₃ : ℂ)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hεu : εu ^ 2 = 1) (hu : u = εu * |u|)
    (hsqrtU : sqrtU ^ 2 = (u : ℂ)) (hν₁ : ν₁ ^ 2 = ((w₁ * εu : ℝ) : ℂ))
    (hν₂ : ν₂ ^ 2 = ((w₂ * εu : ℝ) : ℂ)) (hν₃ : ν₃ = 0) (step : HubbardStepNoise Γ) :
    ∀ h ∈ hubbardStepList ε μ r s sqrtU ν₁ ν₂ ν₃ εu εu 0 dt step,
      sabFlipMat * h * sabFlipMat = h.map star := by
  have him1 : (sqrtU * ν₁).im = 0 := by
    refine complex_real_of_sq_nonneg (mul_nonneg (abs_nonneg u) hw₁) ?_
    rw [mul_pow, hsqrtU, hν₁]
    nth_rw 1 [hu]
    push_cast
    have hεc : (εu : ℂ) ^ 2 = 1 := by exact_mod_cast hεu
    linear_combination (|u| * w₁ : ℂ) * hεc
  have him2 : (sqrtU * ν₂).im = 0 := by
    refine complex_real_of_sq_nonneg (mul_nonneg (abs_nonneg u) hw₂) ?_
    rw [mul_pow, hsqrtU, hν₂]
    nth_rw 1 [hu]
    push_cast
    have hεc : (εu : ℂ) ^ 2 = 1 := by exact_mod_cast hεu
    linear_combination (|u| * w₂ : ℂ) * hεc
  have hstar1 : star (sqrtU * ν₁) = sqrtU * ν₁ := Complex.conj_eq_iff_im.mpr him1
  have hstar2 : star (sqrtU * ν₂) = sqrtU * ν₂ := Complex.conj_eq_iff_im.mpr him2
  have hstar_ofReal (x : ℝ) : star (x : ℂ) = x := by simp
  have hmap_unitDiag (j : Γ) : (unitDiag (R := ℂ) j).map star = unitDiag j := by
    ext x y; by_cases h : x = y ∧ y = j <;> simp [unitDiag_apply, h]
  intro h hh
  simp only [hubbardStepList_eq, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl
  · rw [h0Matrix_def, smul_smul, ofFlavorBlocks_smul, sabFlipMat_conj_ofFlavorBlocks,
      map_star_ofFlavorBlocks, smul_zero, map_star_zero, map_star_smul, map_star_smul, map_star_neg,
      map_star_transpose, map_star_mℂ, star_mul', star_I_eq, hstar_ofReal]
    simp only [neg_mul, neg_smul]
  · rw [dh1Mat_eq_ofFlavorBlocks, sabFlipMat_conj_ofFlavorBlocks, map_star_ofFlavorBlocks]
    set D := ∑ j : Γ, (sqrtU * ν₁ * ((Real.sqrt dt : ℝ) : ℂ) * (step.1 j : ℂ)) •
      unitDiag (R := ℂ) j
    have hDstar : D.map star = D := by
      ext x y
      simp only [D, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        star_sum, star_mul', hstar1]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 := congr_fun (congr_fun (hmap_unitDiag j) x) y
      simp only [Matrix.map_apply] at h1
      simp only [Complex.star_def, Complex.conj_ofReal] at h1 ⊢
      rw [h1]
    simp only [map_star_zero, map_star_smul, star_I_eq, neg_smul, map_star_ofSpinBlocks,
      map_star_neg, hDstar, hstar_ofReal]
  · rw [dh2Mat_eq_ofFlavorBlocks, sabFlipMat_conj_ofFlavorBlocks, map_star_ofFlavorBlocks]
    set E := ∑ j : Γ, (sqrtU * ν₂ * ((Real.sqrt dt : ℝ) : ℂ) * (step.2.1 j : ℂ)) •
      unitDiag (R := ℂ) j
    have hEstar : E.map star = E := by
      ext x y
      simp only [E, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        star_sum, star_mul', hstar2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 := congr_fun (congr_fun (hmap_unitDiag j) x) y
      simp only [Matrix.map_apply] at h1
      simp only [Complex.star_def, Complex.conj_ofReal] at h1 ⊢
      rw [h1]
    simp only [map_star_zero, map_star_smul, star_I_eq, neg_smul, map_star_ofSpinBlocks,
      map_star_neg, hEstar, hstar_ofReal]
  · rw [hν₃, dh3Mat_zero, smul_zero, Matrix.mul_zero, Matrix.zero_mul, map_star_zero]

/-- **Exact PfQMC Theorem 3.1**: whenever $w_3 = 0$,
$\varepsilon_1 = \varepsilon_2 = \varepsilon_u$,
$w_1, w_2 \ge 0$, and $\det(1 + U_k(\omega)) \ne 0$, the exact PfQMC correlation matrix satisfies
$i G_k(\omega) = \mathrm{realPack}(\rho, F^a, F^b)$ with real matrices $\rho, F^a, F^b$ and
skew-symmetric $F^a, F^b$. -/
theorem exactPfQMC_realPack_of_w3_zero {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ) (sqrtU ν₁ ν₂ ν₃ : ℂ)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hεu : εu ^ 2 = 1) (hu : u = εu * |u|)
    (hsqrtU : sqrtU ^ 2 = (u : ℂ)) (hν₁ : ν₁ ^ 2 = ((w₁ * εu : ℝ) : ℂ))
    (hν₂ : ν₂ ^ 2 = ((w₂ * εu : ℝ) : ℂ)) (hν₃ : ν₃ = 0) {k : ℕ}
    {ω : HubbardPathNoise Γ k}
    (hdet : (1 + hubbardThermoEvolution ε μ r s sqrtU ν₁ ν₂ ν₃ εu εu 0 dt ω).det ≠ 0) :
    let G := Complex.I • hubbardCorrWeight ε μ r s sqrtU ν₁ ν₂ ν₃ εu εu 0 dt ω
    G = realPack (exactRho G) (exactFa G) (exactFb G) ∧
      (exactFa G)ᵀ = -exactFa G ∧ (exactFb G)ᵀ = -exactFb G := by
  set hs := hubbardMatrixList ε μ r s sqrtU ν₁ ν₂ ν₃ εu εu 0 dt ω
  have hskew : ∀ h ∈ hs, hᵀ = -h :=
    hubbardMatrixList_skew ε μ r s sqrtU ν₁ ν₂ ν₃ εu εu 0 dt ω
  have hGskew : (Complex.I • ((2 : ℂ) • (1 + thermoEvolution hs)⁻¹ - 1))ᵀ =
      -(Complex.I • ((2 : ℂ) • (1 + thermoEvolution hs)⁻¹ - 1)) := by
    rw [Matrix.transpose_smul, cayley_skew_of_orth (thermoEvolution_mul_transpose hskew) hdet,
      smul_neg]
  have hsab : sabFlipMat * (Complex.I • ((2 : ℂ) • (1 + thermoEvolution hs)⁻¹ - 1)) *
      sabFlipMat = -((Complex.I • ((2 : ℂ) • (1 + thermoEvolution hs)⁻¹ - 1)).map star) := by
    refine conj_corr_star_of_list sabFlipMat_mul_self hdet fun h hh ↦ ?_
    rcases List.mem_flatMap.mp hh with ⟨ℓ, _, hmem⟩
    exact hubbardStepList_sab_star ε μ r s u w₁ w₂ εu dt sqrtU ν₁ ν₂ ν₃ hw₁ hw₂ hεu hu
      hsqrtU hν₁ hν₂ hν₃ (ω ℓ) h hmem
  exact realPack_of_sab_skew hsab hGskew

/-- **Exact PfQMC Theorem 3.2(a)**: in the $w_1 = 1, w_2 = w_3 = 0$ representation with symmetric
hopping $\varepsilon^T = \varepsilon$, at $r = 0$ one has $F^b = F^a$ and $\rho^T = \rho$, and at
$r = s = 0$ all matrices $\rho, F^a, F^b$ are additionally spin-diagonal. -/
theorem exactPfQMC_symm_w1 {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    {ε : Matrix Γ Γ ℝ} (hε : εᵀ = ε) (μ s u εu dt : ℝ) (sqrtU ν₁ : ℂ)
    (hεu : εu ^ 2 = 1) (hu : u = εu * |u|) (hsqrtU : sqrtU ^ 2 = (u : ℂ))
    (hν₁ : ν₁ ^ 2 = (εu : ℂ)) {k : ℕ} {ω : HubbardPathNoise Γ k}
    (hdet : (1 + hubbardThermoEvolution ε μ 0 s sqrtU ν₁ 0 0 εu εu 0 dt ω).det ≠ 0) :
    let G := Complex.I • hubbardCorrWeight ε μ 0 s sqrtU ν₁ 0 0 εu εu 0 dt ω
    let ρ := exactRho G
    let Fa := exactFa G
    let Fb := exactFb G
    G = realPack ρ Fa Fb ∧ Faᵀ = -Fa ∧ Fb = Fa ∧ ρᵀ = ρ ∧
      (s = 0 → spinBlock ρ .up .down = 0 ∧ spinBlock ρ .down .up = 0 ∧
        spinBlock Fa .up .down = 0 ∧ spinBlock Fa .down .up = 0) := by
  obtain ⟨hpack, hFaT, _⟩ := exactPfQMC_realPack_of_w3_zero ε μ 0 s u 1 0 εu dt sqrtU ν₁ 0 0
    zero_le_one le_rfl hεu hu hsqrtU (by simpa using hν₁) (by simp) rfl hdet
  set G := Complex.I • hubbardCorrWeight ε μ 0 s sqrtU ν₁ 0 0 εu εu 0 dt ω
  set ρ := exactRho G
  set Fa := exactFa G
  set Fb := exactFb G
  set hs := hubbardMatrixList ε μ 0 s sqrtU ν₁ 0 0 εu εu 0 dt ω
  have hdet' : (1 + thermoEvolution hs).det ≠ 0 := hdet
  let J : CMat Γ := ofFlavorBlocks 0 (-1) 1 0
  have hJ1 : J * (-J) = 1 := by
    simp only [J, ofFlavorBlocks_neg, neg_zero, neg_neg, ofFlavorBlocks_mul, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul, neg_mul_neg, ofFlavorBlocks_one]
  have hJ2 : (-J) * J = 1 := by
    simp only [J, ofFlavorBlocks_neg, neg_zero, neg_neg, ofFlavorBlocks_mul, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul, neg_mul_neg, ofFlavorBlocks_one]
  have hunit : IsUnit J := IsUnit.of_mul_eq_one (-J) hJ1
  have hJinv : J⁻¹ = -J := Matrix.inv_eq_right_inv hJ1
  have hJcomm : ∀ h ∈ hs, J * h * (-J) = h := by
    intro h hh
    rcases List.mem_flatMap.mp hh with ⟨ℓ, _, hmem⟩
    simp only [hubbardStepList_eq, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · have hh0T : (h0UpperReal ε μ 0 s)ᵀ = h0UpperReal ε μ 0 s := by
        rw [h0UpperReal_def, ofSpinBlocks_transpose]
        simp [hε, Matrix.transpose_sub, Matrix.transpose_smul, sub_zero, add_zero]
      have hsub : J * ofFlavorBlocks 0 ((h0UpperReal ε μ 0 s).map mℂ)
          (-((h0UpperReal ε μ 0 s).map mℂ)ᵀ) 0 * (-J) =
          ofFlavorBlocks 0 ((h0UpperReal ε μ 0 s).map mℂ)
          (-((h0UpperReal ε μ 0 s).map mℂ)ᵀ) 0 := by
        dsimp only [J]
        rw [ofFlavorBlocks_neg, neg_zero, neg_neg, conj_off_ofFlavorBlocks]
        simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, neg_neg,
          ← Matrix.transpose_map, hh0T]
      have h0eq := congrArg (fun M : CMat Γ ↦ Complex.I • ((dt : ℂ) • M)) hsub
      simpa [Matrix.mul_smul, Matrix.smul_mul, h0Matrix_def] using h0eq
    · rw [dh1Mat_eq_ofFlavorBlocks]
      dsimp only [J]
      rw [ofFlavorBlocks_neg, neg_zero, neg_neg, conj_off_ofFlavorBlocks]
      simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, ← smul_neg,
        ofSpinBlocks_neg, neg_neg, neg_zero]
    · rw [dh2Mat_zero, smul_zero, Matrix.mul_zero, Matrix.zero_mul]
    · rw [dh3Mat_zero, smul_zero, Matrix.mul_zero, Matrix.zero_mul]
  have hJU : J * thermoEvolution hs * (-J) = thermoEvolution hs := by
    have hind : ∀ l : List (CMat Γ), (∀ h ∈ l, J * h * (-J) = h) →
        J * thermoEvolution l * (-J) = thermoEvolution l := by
      intro l hl
      induction l with
      | nil => simp [thermoEvolution_nil, hJ1]
      | cons h t ih =>
        have hexp := Matrix.exp_conj J (-h) hunit
        rw [hJinv] at hexp
        have hhh : J * (-h) * (-J) = -h := by
          simpa [Matrix.mul_neg, Matrix.neg_mul] using
            congrArg Neg.neg (hl h (List.mem_cons_self ..))
        rw [thermoEvolution_cons]
        calc J * (NormedSpace.exp (-h) * thermoEvolution t) * (-J)
            = (J * NormedSpace.exp (-h) * (-J)) * (J * thermoEvolution t * (-J)) := by
              simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (-J) J, hJ2, Matrix.one_mul]
          _ = NormedSpace.exp (-h) * thermoEvolution t := by
              rw [← hexp, hhh, ih fun x hx ↦ hl x (List.mem_cons_of_mem h hx)]
    exact hind hs hJcomm
  have hJG : J * G * (-J) = G := by
    have hinv : J * (1 + thermoEvolution hs)⁻¹ * (-J) = (1 + thermoEvolution hs)⁻¹ := by
      have h1 : 1 + thermoEvolution hs = J * (1 + thermoEvolution hs) * (-J) := by
        calc 1 + thermoEvolution hs = J * (-J) + J * thermoEvolution hs * (-J) := by rw [hJ1, hJU]
          _ = J * (1 + thermoEvolution hs) * (-J) := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
      have hmul : (1 + thermoEvolution hs) * (J * (1 + thermoEvolution hs)⁻¹ * (-J)) = 1 := by
        conv_lhs => lhs; rw [h1]
        calc (J * (1 + thermoEvolution hs) * (-J)) * (J * (1 + thermoEvolution hs)⁻¹ * (-J))
            = J * (1 + thermoEvolution hs) * ((-J) * J) * (1 + thermoEvolution hs)⁻¹ * (-J) := by
              simp only [Matrix.mul_assoc]
          _ = J * ((1 + thermoEvolution hs) * (1 + thermoEvolution hs)⁻¹) * (-J) := by
              rw [hJ2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by
              rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet'), Matrix.mul_one, hJ1]
      exact (Matrix.inv_eq_right_inv hmul).symm
    rw [show G = Complex.I • ((2 : ℂ) • (1 + thermoEvolution hs)⁻¹ - 1) from rfl]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      hJ1, hinv]
  have hJG' := hJG
  nth_rw 1 [hpack] at hJG'
  rw [realPack_def] at hJG'
  dsimp only [J] at hJG'
  rw [ofFlavorBlocks_neg, neg_zero, neg_neg, conj_off_ofFlavorBlocks] at hJG'
  simp only [Matrix.one_mul, Matrix.mul_one, neg_neg] at hJG'
  have hpack_lhs : ofFlavorBlocks (Complex.I • Fb.map mℂ) (ρᵀ.map mℂ) (-(ρ.map mℂ))
      (Complex.I • Fa.map mℂ) = realPack ρᵀ Fb Fa := by
    simp [realPack_def]
  rw [hpack_lhs, hpack] at hJG'
  obtain ⟨hρT, hFbFa, _⟩ := realPack_eq_inj hJG'
  refine ⟨hpack, hFaT, hFbFa, hρT, fun hs0 ↦ ?_⟩
  subst hs0
  let Zs : RMat Γ := ofSpinBlocks 1 0 0 (-1)
  let Sz : CMat Γ := ofFlavorBlocks (Zs.map mℂ) 0 0 (Zs.map mℂ)
  have hZsT : Zsᵀ = Zs := by simp [Zs, ofSpinBlocks_transpose]
  have hZs2 : Zs * Zs = 1 := by simp [Zs, ofSpinBlocks_mul, ofSpinBlocks_one]
  have hSz2 : Sz * Sz = 1 := by
    rw [show Sz = ofFlavorBlocks (Zs.map mℂ) 0 0 (Zs.map mℂ) from rfl, mul_diag_ofFlavorBlocks,
      ← map_mℂ_mul, hZs2, map_mℂ_one, ofFlavorBlocks_one]
  have hSzG : Sz * G * Sz = G := by
    refine conj_corr_of_list hSz2 hdet fun h hh ↦ ?_
    rcases List.mem_flatMap.mp hh with ⟨ℓ, _, hmem⟩
    simp only [hubbardStepList_eq, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · have hZsH0 : Zs * h0UpperReal ε μ 0 0 * Zs = h0UpperReal ε μ 0 0 := by
        simp [Zs, h0UpperReal_def, ofSpinBlocks_mul]
      have hsub : Sz * ofFlavorBlocks 0 ((h0UpperReal ε μ 0 0).map mℂ)
          (-((h0UpperReal ε μ 0 0).map mℂ)ᵀ) 0 * Sz =
          ofFlavorBlocks 0 ((h0UpperReal ε μ 0 0).map mℂ)
          (-((h0UpperReal ε μ 0 0).map mℂ)ᵀ) 0 := by
        rw [show Sz = ofFlavorBlocks (Zs.map mℂ) 0 0 (Zs.map mℂ) from rfl,
          conj_diag_ofFlavorBlocks]
        simp only [Matrix.mul_zero, Matrix.zero_mul, ← map_mℂ_mul, hZsH0, Matrix.mul_neg,
          Matrix.neg_mul]
        congr 1
        have hT : Zs * (h0UpperReal ε μ 0 0)ᵀ * Zs = (h0UpperReal ε μ 0 0)ᵀ := by
          have htr := congrArg Matrix.transpose hZsH0
          simpa [Matrix.transpose_mul, hZsT, ← Matrix.mul_assoc] using htr
        rw [← Matrix.transpose_map, ← map_mℂ_mul, ← map_mℂ_mul, hT]
      have h0eq := congrArg (fun M : CMat Γ ↦ Complex.I • ((dt : ℂ) • M)) hsub
      simpa [Matrix.mul_smul, Matrix.smul_mul, h0Matrix_def] using h0eq
    · rw [dh1Mat_eq_ofFlavorBlocks,
        show Sz = ofFlavorBlocks (Zs.map mℂ) 0 0 (Zs.map mℂ) from rfl,
        conj_diag_ofFlavorBlocks]
      simp only [Zs, map_mℂ_ofSpinBlocks, map_mℂ_one, map_mℂ_zero, map_mℂ_neg,
        Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_smul, Matrix.smul_mul, ofSpinBlocks_mul,
        Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg,
        neg_mul_neg, neg_zero, smul_zero, smul_neg]
    · rw [dh2Mat_zero, smul_zero, Matrix.mul_zero, Matrix.zero_mul]
    · rw [dh3Mat_zero, smul_zero, Matrix.mul_zero, Matrix.zero_mul]
  have hSzG' := hSzG
  nth_rw 1 [hpack] at hSzG'
  rw [show Sz = ofFlavorBlocks (Zs.map mℂ) 0 0 (Zs.map mℂ) from rfl,
    realPack_conj_diag hZsT hZsT ρ Fa Fb, hpack] at hSzG'
  obtain ⟨hZρ, hZFa, _⟩ := realPack_eq_inj hSzG'
  have hdiag (M : RMat Γ) (hZM : Zs * M * Zs = M) :
      spinBlock M .up .down = 0 ∧ spinBlock M .down .up = 0 := by
    have hm : ofSpinBlocks (spinBlock M .up .up) (-spinBlock M .up .down)
        (-spinBlock M .down .up) (spinBlock M .down .down) = M := by
      simpa [Zs, diagSpin_conj_ofSpinBlocks] using hZM
    have h1 := congrArg (fun X ↦ spinBlock X .up .down) hm
    have h2 := congrArg (fun X ↦ spinBlock X .down .up) hm
    simp only [spinBlock_ofSpinBlocks_ud, spinBlock_ofSpinBlocks_du] at h1 h2
    refine ⟨?_, ?_⟩ <;> ext i j
    · exact eq_zero_of_neg_eq (congr_fun (congr_fun h1 i) j)
    · exact eq_zero_of_neg_eq (congr_fun (congr_fun h2 i) j)
  exact ⟨(hdiag ρ hZρ).1, (hdiag ρ hZρ).2, (hdiag Fa hZFa).1, (hdiag Fa hZFa).2⟩

/-- **Exact PfQMC Theorem 3.2(b)**: in the $w_2 = 1, w_1 = w_3 = 0$ representation with symmetric
hopping $\varepsilon^T = \varepsilon$, for arbitrary $\mu, r, s, u, dt$, the exact PfQMC correlation
matrix satisfies $F^b = P F^a P$ and $\rho^T = P \rho P$. -/
theorem exactPfQMC_symm_w2 {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    {ε : Matrix Γ Γ ℝ} (hε : εᵀ = ε) (μ r s u εu dt : ℝ) (sqrtU ν₂ : ℂ)
    (hεu : εu ^ 2 = 1) (hu : u = εu * |u|) (hsqrtU : sqrtU ^ 2 = (u : ℂ))
    (hν₂ : ν₂ ^ 2 = (εu : ℂ)) {k : ℕ} {ω : HubbardPathNoise Γ k}
    (hdet : (1 + hubbardThermoEvolution ε μ r s sqrtU 0 ν₂ 0 εu εu 0 dt ω).det ≠ 0) :
    let G := Complex.I • hubbardCorrWeight ε μ r s sqrtU 0 ν₂ 0 εu εu 0 dt ω
    let ρ := exactRho G
    let Fa := exactFa G
    let Fb := exactFb G
    G = realPack ρ Fa Fb ∧ Faᵀ = -Fa ∧ Fb = swapP * Fa * swapP ∧ ρᵀ = swapP * ρ * swapP := by
  obtain ⟨hpack, hFaT, _⟩ := exactPfQMC_realPack_of_w3_zero ε μ r s u 0 1 εu dt sqrtU 0 ν₂ 0
    le_rfl zero_le_one hεu hu hsqrtU (by simp) (by simpa using hν₂) rfl hdet
  set G := Complex.I • hubbardCorrWeight ε μ r s sqrtU 0 ν₂ 0 εu εu 0 dt ω
  set ρ := exactRho G
  set Fa := exactFa G
  set Fb := exactFb G
  set hs := hubbardMatrixList ε μ r s sqrtU 0 ν₂ 0 εu εu 0 dt ω
  have hdet' : (1 + thermoEvolution hs).det ≠ 0 := hdet
  let sw : SMat Γ ℂ := (swapP (Γ := Γ)).map mℂ
  let K : CMat Γ := ofFlavorBlocks 0 (-sw) sw 0
  have hKinv : K * (-K) = 1 ∧ (-K) * K = 1 := by
    simp only [K, ofFlavorBlocks_neg, neg_zero, neg_neg, ofFlavorBlocks_mul, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, neg_mul_neg]
    simp only [sw, swapPC_mul_self, ofFlavorBlocks_one, and_self]
  have hunit : IsUnit K := IsUnit.of_mul_eq_one (-K) hKinv.1
  have hKinv_eq : K⁻¹ = -K := Matrix.inv_eq_right_inv hKinv.1
  have hKcomm : ∀ h ∈ hs, K * h * (-K) = h := by
    intro h hh
    rcases List.mem_flatMap.mp hh with ⟨ℓ, _, hmem⟩
    simp only [hubbardStepList_eq, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · have hswH0_real : swapP * (h0UpperReal ε μ r s)ᵀ * swapP = h0UpperReal ε μ r s := by
        simp [swapP_def, h0UpperReal_def, ofSpinBlocks_transpose, ofSpinBlocks_mul,
          Matrix.transpose_sub, Matrix.transpose_smul, hε]
      have hswH0 : sw * ((h0UpperReal ε μ r s).map mℂ)ᵀ * sw =
          (h0UpperReal ε μ r s).map mℂ := by
        rw [← Matrix.transpose_map, show sw = (swapP (Γ := Γ)).map mℂ from rfl,
          ← map_mℂ_mul, ← map_mℂ_mul, hswH0_real]
      have hswH0T : sw * (h0UpperReal ε μ r s).map mℂ * sw =
          ((h0UpperReal ε μ r s).map mℂ)ᵀ := by
        have htr := congrArg Matrix.transpose hswH0
        simpa [sw, swapP_transpose, ← Matrix.transpose_map, Matrix.transpose_mul,
          ← Matrix.mul_assoc] using htr
      have h0eq : K * ofFlavorBlocks 0 ((h0UpperReal ε μ r s).map mℂ)
          (-((h0UpperReal ε μ r s).map mℂ)ᵀ) 0 * (-K) =
          ofFlavorBlocks 0 ((h0UpperReal ε μ r s).map mℂ)
          (-((h0UpperReal ε μ r s).map mℂ)ᵀ) 0 := by
        dsimp only [K]
        rw [ofFlavorBlocks_neg, neg_zero, neg_neg, conj_off_ofFlavorBlocks]
        simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
          hswH0, hswH0T]
      have h0eq' := congrArg (fun M : CMat Γ ↦ Complex.I • ((dt : ℂ) • M)) h0eq
      simpa [Matrix.mul_smul, Matrix.smul_mul, h0Matrix_def] using h0eq'
    · rw [dh1Mat_zero, smul_zero, Matrix.mul_zero, Matrix.zero_mul]
    · rw [dh2Mat_eq_ofFlavorBlocks]
      dsimp only [K]
      rw [ofFlavorBlocks_neg, neg_zero, neg_neg, conj_off_ofFlavorBlocks, Matrix.mul_zero,
        Matrix.zero_mul]
      simp only [sw, swapP_def, map_mℂ_ofSpinBlocks, map_mℂ_one, map_mℂ_zero,
        Matrix.mul_smul, Matrix.smul_mul, ofSpinBlocks_mul, Matrix.zero_mul, Matrix.mul_zero,
        add_zero, zero_add, Matrix.one_mul, Matrix.mul_one, neg_zero, smul_zero, Matrix.mul_neg,
        ← smul_neg, ofSpinBlocks_neg, neg_neg]
    · rw [dh3Mat_zero, smul_zero, Matrix.mul_zero, Matrix.zero_mul]
  have hKU : K * thermoEvolution hs * (-K) = thermoEvolution hs := by
    have hind : ∀ l : List (CMat Γ), (∀ h ∈ l, K * h * (-K) = h) →
        K * thermoEvolution l * (-K) = thermoEvolution l := by
      intro l hl
      induction l with
      | nil => simp [thermoEvolution_nil, hKinv.1]
      | cons h t ih =>
        have hexp := Matrix.exp_conj K (-h) hunit
        rw [hKinv_eq] at hexp
        have hhh : K * (-h) * (-K) = -h := by
          simpa [Matrix.mul_neg, Matrix.neg_mul] using
            congrArg Neg.neg (hl h (List.mem_cons_self ..))
        rw [thermoEvolution_cons]
        calc K * (NormedSpace.exp (-h) * thermoEvolution t) * (-K)
            = (K * NormedSpace.exp (-h) * (-K)) * (K * thermoEvolution t * (-K)) := by
              simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (-K) K, hKinv.2, Matrix.one_mul]
          _ = NormedSpace.exp (-h) * thermoEvolution t := by
              rw [← hexp, hhh, ih fun x hx ↦ hl x (List.mem_cons_of_mem h hx)]
    exact hind hs hKcomm
  have hKG : K * G * (-K) = G := by
    have hinv : K * (1 + thermoEvolution hs)⁻¹ * (-K) = (1 + thermoEvolution hs)⁻¹ := by
      have h1 : 1 + thermoEvolution hs = K * (1 + thermoEvolution hs) * (-K) := by
        calc 1 + thermoEvolution hs = K * (-K) + K * thermoEvolution hs * (-K) := by
              rw [hKinv.1, hKU]
          _ = K * (1 + thermoEvolution hs) * (-K) := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
      have hmul : (1 + thermoEvolution hs) * (K * (1 + thermoEvolution hs)⁻¹ * (-K)) = 1 := by
        conv_lhs => lhs; rw [h1]
        calc (K * (1 + thermoEvolution hs) * (-K)) * (K * (1 + thermoEvolution hs)⁻¹ * (-K))
            = K * (1 + thermoEvolution hs) * ((-K) * K) * (1 + thermoEvolution hs)⁻¹ * (-K) := by
              simp only [Matrix.mul_assoc]
          _ = K * ((1 + thermoEvolution hs) * (1 + thermoEvolution hs)⁻¹) * (-K) := by
              rw [hKinv.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by
              rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet'), Matrix.mul_one, hKinv.1]
      exact (Matrix.inv_eq_right_inv hmul).symm
    rw [show G = Complex.I • ((2 : ℂ) • (1 + thermoEvolution hs)⁻¹ - 1) from rfl]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      hKinv.1, hinv]
  have hKG' := hKG
  nth_rw 1 [hpack] at hKG'
  rw [realPack_def] at hKG'
  dsimp only [K] at hKG'
  rw [ofFlavorBlocks_neg, neg_zero, neg_neg, conj_off_ofFlavorBlocks] at hKG'
  have hpack_lhs : ofFlavorBlocks (sw * (Complex.I • Fb.map mℂ) * sw)
      (-(sw * (-(ρᵀ.map mℂ)) * sw)) (-(sw * (ρ.map mℂ) * sw)) (sw * (Complex.I • Fa.map mℂ) * sw) =
      realPack (swapP * ρᵀ * swapP) (swapP * Fb * swapP) (swapP * Fa * swapP) := by
    simp only [realPack_def, sw, ← map_mℂ_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
      Matrix.transpose_mul, swapP_transpose, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [hpack_lhs, hpack] at hKG'
  obtain ⟨hρT, _, hFb⟩ := realPack_eq_inj hKG'
  have hρT' : ρᵀ = swapP * ρ * swapP := by
    calc ρᵀ = swapP * (swapP * ρᵀ * swapP) * swapP := by
          simp only [Matrix.mul_assoc, ← Matrix.mul_assoc swapP swapP, swapP_mul_self,
            Matrix.one_mul, Matrix.mul_one]
      _ = swapP * ρ * swapP := by rw [hρT]
  exact ⟨hpack, hFaT, hFb.symm, hρT'⟩

/-- **Exact PfQMC Theorem 4.1**: in the half-filling ($\mu = 0$) $w_2 = 1$ representation on any
bipartite lattice `P` with `P.IsOffMatrix ε` and `εᵀ = ε`, every block of `exactRho G` and
`exactFa G` satisfies the exact bipartite on/off sublattice vanishing and uniform density identity
$\rho_{\sigma\sigma, jj} = 0$. -/
theorem exactPfQMC_symm_w2_halfFilling {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ} (hε : εᵀ = ε) (hε_off : P.IsOffMatrix ε)
    (r s u εu dt : ℝ) (sqrtU ν₂ : ℂ) (hεu : εu ^ 2 = 1) (hu : u = εu * |u|)
    (hsqrtU : sqrtU ^ 2 = (u : ℂ)) (hν₂ : ν₂ ^ 2 = (εu : ℂ)) {k : ℕ}
    {ω : HubbardPathNoise Γ k}
    (hdet : (1 + hubbardThermoEvolution ε 0 r s sqrtU 0 ν₂ 0 εu εu 0 dt ω).det ≠ 0) :
    let G := Complex.I • hubbardCorrWeight ε 0 r s sqrtU 0 ν₂ 0 εu εu 0 dt ω
    let ρ := exactRho G
    let Fa := exactFa G
    P.IsOffMatrix (spinBlock ρ .up .up) ∧ P.IsOffMatrix (spinBlock ρ .down .down) ∧
      P.IsOnMatrix (spinBlock ρ .up .down) ∧ P.IsOnMatrix (spinBlock ρ .down .up) ∧
      P.IsOnMatrix (spinBlock Fa .up .up) ∧ P.IsOnMatrix (spinBlock Fa .down .down) ∧
      P.IsOffMatrix (spinBlock Fa .up .down) ∧ P.IsOffMatrix (spinBlock Fa .down .up) ∧
      (∀ σ j, spinBlock ρ σ σ j j = 0) := by
  obtain ⟨hpack, _, _, _⟩ := exactPfQMC_symm_w2 hε 0 r s u εu dt sqrtU ν₂ hεu hu hsqrtU hν₂ hdet
  set G := Complex.I • hubbardCorrWeight ε 0 r s sqrtU 0 ν₂ 0 εu εu 0 dt ω
  set ρ := exactRho G
  set Fa := exactFa G
  set Fb := exactFb G
  set hs := hubbardMatrixList ε 0 r s sqrtU 0 ν₂ 0 εu εu 0 dt ω
  let SP : RMat Γ := ofSpinBlocks P.signMat 0 0 (-P.signMat)
  have hSPT : SPᵀ = SP := by
    simp [SP, ofSpinBlocks_transpose, P.signMat_transpose]
  let J41 : CMat Γ := ofFlavorBlocks (SP.map mℂ) 0 0 (-SP.map mℂ)
  have hSP2 : SP * SP = 1 := by
    simp [SP, ofSpinBlocks_mul, P.signMat_mul_self, ofSpinBlocks_one]
  have hJ41_2 : J41 * J41 = 1 := by
    rw [show J41 = ofFlavorBlocks (SP.map mℂ) 0 0 (-SP.map mℂ) from rfl, mul_diag_ofFlavorBlocks,
      neg_mul_neg, ← map_mℂ_mul, hSP2, map_mℂ_one, ofFlavorBlocks_one]
  have hSε : P.signMat * ε * P.signMat = -ε := (P.isOffMatrix_iff_signMat_conj ε).mp hε_off
  have hJ41_comm : ∀ h ∈ hs, J41 * h * J41 = h := by
    intro h hh
    rcases List.mem_flatMap.mp hh with ⟨ℓ, _, hmem⟩
    simp only [hubbardStepList_eq, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · have hSPh0 : -(SP * h0UpperReal ε 0 r s * SP) = h0UpperReal ε 0 r s := by
        simp only [SP, h0UpperReal_def, zero_smul, sub_zero, ofSpinBlocks_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
          Matrix.mul_neg, Matrix.neg_mul, P.signMat_mul_self, smul_zero, hSε, smul_neg,
          ofSpinBlocks_neg, neg_neg]
      have h0sub : J41 * ofFlavorBlocks 0 ((h0UpperReal ε 0 r s).map mℂ)
          (-((h0UpperReal ε 0 r s).map mℂ)ᵀ) 0 * J41 =
          ofFlavorBlocks 0 ((h0UpperReal ε 0 r s).map mℂ)
          (-((h0UpperReal ε 0 r s).map mℂ)ᵀ) 0 := by
        rw [show J41 = ofFlavorBlocks (SP.map mℂ) 0 0 (-SP.map mℂ) from rfl,
          conj_diag_ofFlavorBlocks]
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_zero, Matrix.zero_mul,
          ← map_mℂ_mul, neg_zero]
        have hT : SP * (h0UpperReal ε 0 r s)ᵀ * SP = -(h0UpperReal ε 0 r s)ᵀ := by
          have htr := congrArg Matrix.transpose hSPh0
          exact neg_eq_iff_eq_neg.mp
            (by simpa [Matrix.transpose_mul, hSPT, ← Matrix.mul_assoc] using htr)
        congr 1
        · rw [← map_mℂ_neg]; exact congrArg (Matrix.map · mℂ) hSPh0
        · rw [← Matrix.transpose_map, ← map_mℂ_mul, ← map_mℂ_mul, hT, map_mℂ_neg, neg_neg]
      have h0eq := congrArg (fun M : CMat Γ ↦ Complex.I • ((dt : ℂ) • M)) h0sub
      simpa [Matrix.mul_smul, Matrix.smul_mul, h0Matrix_def] using h0eq
    · rw [dh1Mat_zero, smul_zero, Matrix.mul_zero, Matrix.zero_mul]
    · rw [dh2Mat_eq_ofFlavorBlocks,
        show J41 = ofFlavorBlocks (SP.map mℂ) 0 0 (-SP.map mℂ) from rfl,
        conj_diag_ofFlavorBlocks]
      set E := ∑ j : Γ, (sqrtU * ν₂ * ((Real.sqrt dt : ℝ) : ℂ) * ((ω ℓ).2.1 j : ℂ)) •
        unitDiag (R := ℂ) j
      have hSE : P.signMat.map mℂ * E * P.signMat.map mℂ = E := by
        simp only [E, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [signMat_conj_unitDiag]
      simp only [SP, map_mℂ_ofSpinBlocks, map_mℂ_zero, map_mℂ_neg, Matrix.mul_zero,
        Matrix.zero_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul,
        ofSpinBlocks_mul, add_zero, zero_add, neg_mul_neg, neg_zero, smul_zero,
        ← smul_neg, ofSpinBlocks_neg, neg_neg, hSE]
    · rw [dh3Mat_zero, smul_zero, Matrix.mul_zero, Matrix.zero_mul]
  have hJG := conj_corr_of_list hJ41_2 hdet hJ41_comm
  change J41 * G * J41 = G at hJG
  nth_rw 1 [hpack] at hJG
  rw [show J41 = ofFlavorBlocks (SP.map mℂ) 0 0 ((-SP).map mℂ) from by
      simp [J41, Matrix.map_neg],
    realPack_conj_diag hSPT (by simp [hSPT]) ρ Fa Fb, hpack] at hJG
  obtain ⟨hρSP, hFaSP, _⟩ := realPack_eq_inj hJG
  have hρ_neg : SP * ρ * SP = -ρ := by
    calc SP * ρ * SP = -(SP * ρ * (-SP)) := by simp
      _ = -ρ := by rw [hρSP]
  have hρ_blocks : ofSpinBlocks (P.signMat * spinBlock ρ .up .up * P.signMat)
      (-(P.signMat * spinBlock ρ .up .down * P.signMat))
      (-(P.signMat * spinBlock ρ .down .up * P.signMat))
      (P.signMat * spinBlock ρ .down .down * P.signMat) = -ρ := by
    simpa [SP, diagSpin_conj_ofSpinBlocks, Matrix.mul_neg, Matrix.neg_mul, neg_mul_neg] using hρ_neg
  have hFa_blocks : ofSpinBlocks (P.signMat * spinBlock Fa .up .up * P.signMat)
      (-(P.signMat * spinBlock Fa .up .down * P.signMat))
      (-(P.signMat * spinBlock Fa .down .up * P.signMat))
      (P.signMat * spinBlock Fa .down .down * P.signMat) = Fa := by
    simpa [SP, diagSpin_conj_ofSpinBlocks, Matrix.mul_neg, Matrix.neg_mul, neg_mul_neg] using hFaSP
  have hOffuu : P.IsOffMatrix (spinBlock ρ .up .up) := by
    rw [P.isOffMatrix_iff_signMat_conj]
    have h0 := congrArg (fun X ↦ spinBlock X .up .up) hρ_blocks
    simpa only [spinBlock_ofSpinBlocks_uu, spinBlock_neg] using h0
  have hOffdd : P.IsOffMatrix (spinBlock ρ .down .down) := by
    rw [P.isOffMatrix_iff_signMat_conj]
    have h0 := congrArg (fun X ↦ spinBlock X .down .down) hρ_blocks
    simpa only [spinBlock_ofSpinBlocks_dd, spinBlock_neg] using h0
  have hOnud : P.IsOnMatrix (spinBlock ρ .up .down) := by
    rw [P.isOnMatrix_iff_signMat_conj]
    have h0 := congrArg (fun X ↦ spinBlock X .up .down) hρ_blocks
    simp only [spinBlock_ofSpinBlocks_ud, spinBlock_neg] at h0
    exact neg_inj.mp h0
  have hOndu : P.IsOnMatrix (spinBlock ρ .down .up) := by
    rw [P.isOnMatrix_iff_signMat_conj]
    have h0 := congrArg (fun X ↦ spinBlock X .down .up) hρ_blocks
    simp only [spinBlock_ofSpinBlocks_du, spinBlock_neg] at h0
    exact neg_inj.mp h0
  have hOnFuu : P.IsOnMatrix (spinBlock Fa .up .up) := by
    rw [P.isOnMatrix_iff_signMat_conj]
    have h0 := congrArg (fun X ↦ spinBlock X .up .up) hFa_blocks
    simpa only [spinBlock_ofSpinBlocks_uu] using h0
  have hOnFdd : P.IsOnMatrix (spinBlock Fa .down .down) := by
    rw [P.isOnMatrix_iff_signMat_conj]
    have h0 := congrArg (fun X ↦ spinBlock X .down .down) hFa_blocks
    simpa only [spinBlock_ofSpinBlocks_dd] using h0
  have hOffFud : P.IsOffMatrix (spinBlock Fa .up .down) := by
    rw [P.isOffMatrix_iff_signMat_conj]
    have h0 := congrArg (fun X ↦ spinBlock X .up .down) hFa_blocks
    simp only [spinBlock_ofSpinBlocks_ud] at h0
    exact neg_eq_iff_eq_neg.mp h0
  have hOffFdu : P.IsOffMatrix (spinBlock Fa .down .up) := by
    rw [P.isOffMatrix_iff_signMat_conj]
    have h0 := congrArg (fun X ↦ spinBlock X .down .up) hFa_blocks
    simp only [spinBlock_ofSpinBlocks_du] at h0
    exact neg_eq_iff_eq_neg.mp h0
  refine ⟨hOffuu, hOffdd, hOnud, hOndu, hOnFuu, hOnFdd, hOffFud, hOffFdu, fun σ j ↦ ?_⟩
  cases σ
  · exact P.isOffMatrix_diag_eq_zero hOffuu j
  · exact P.isOffMatrix_diag_eq_zero hOffdd j

private lemma onPart_conj_signMat {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (P : BipartitePartition Γ) (M : Matrix Γ Γ ℝ) :
    P.onPart (P.signMat * M * P.signMat) = P.onPart M := by
  rw [P.signMat_conj_eq_onPart_sub_offPart, P.onPart_sub,
    P.onPart_eq_self_of_isOn (P.isOnMatrix_onPart M),
    P.onPart_eq_zero_of_isOff (P.isOffMatrix_offPart M), sub_zero]

private lemma offPart_conj_signMat {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (P : BipartitePartition Γ) (M : Matrix Γ Γ ℝ) :
    P.offPart (P.signMat * M * P.signMat) = -P.offPart M := by
  rw [P.signMat_conj_eq_onPart_sub_offPart, P.offPart_sub,
    P.offPart_eq_zero_of_isOn (P.isOnMatrix_onPart M),
    P.offPart_eq_self_of_isOff (P.isOffMatrix_offPart M), zero_sub]

/-- **Exact PfQMC Theorem 4.2(a)**: at half-filling $\mu = r = s = 0$ with $w_1 = 1$, on a
bipartite lattice `P` with `P.IsOffMatrix ε` and `εᵀ = ε`, the exact PfQMC correlation matrix
satisfies the exact bipartite parity relations between spins $\uparrow$ and $\downarrow$. -/
theorem exactPfQMC_symm_w1_halfFilling_zeroRS {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ} (hε : εᵀ = ε) (hε_off : P.IsOffMatrix ε)
    (u εu dt : ℝ) (sqrtU ν₁ : ℂ) (hεu : εu ^ 2 = 1) (hu : u = εu * |u|)
    (hsqrtU : sqrtU ^ 2 = (u : ℂ)) (hν₁ : ν₁ ^ 2 = (εu : ℂ)) {k : ℕ}
    {ω : HubbardPathNoise Γ k}
    (hdet : (1 + hubbardThermoEvolution ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0 dt ω).det ≠ 0) :
    let G := Complex.I • hubbardCorrWeight ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0 dt ω
    let ρ := exactRho G
    let Fa := exactFa G
    let rU := spinBlock ρ .up .up
    let rD := spinBlock ρ .down .down
    let fU := spinBlock Fa .up .up
    let fD := spinBlock Fa .down .down
    ((εu = 1 ∧ rD = -(P.signMat * rU * P.signMat) ∧ fD = P.signMat * fU * P.signMat) ∨
      (εu = -1 ∧ rD = rU ∧ fD = fU)) ∧
    P.onPart rU = -εu • P.onPart rD ∧ P.offPart rU = P.offPart rD ∧
    P.offPart fU = -εu • P.offPart fD ∧ P.onPart fU = P.onPart fD := by
  dsimp only
  set G := Complex.I • hubbardCorrWeight ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0 dt ω
  set ρ := exactRho G
  set Fa := exactFa G
  set Fb := exactFb G
  obtain ⟨hpack, _, _, _, _⟩ := exactPfQMC_symm_w1 hε 0 0 u εu dt sqrtU ν₁ hεu hu hsqrtU hν₁ hdet
  have hpack' : G = realPack ρ Fa Fb := hpack
  set hs := hubbardMatrixList ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0 dt ω
  have hcore : ((εu = 1 ∧
      spinBlock ρ .down .down = -(P.signMat * spinBlock ρ .up .up * P.signMat) ∧
      spinBlock Fa .down .down = P.signMat * spinBlock Fa .up .up * P.signMat) ∨
      (εu = -1 ∧ spinBlock ρ .down .down = spinBlock ρ .up .up ∧
        spinBlock Fa .down .down = spinBlock Fa .up .up)) := by
    rcases sq_eq_one_iff.mp hεu with rfl | rfl
    · left
      let P1 : RMat Γ := ofSpinBlocks 0 P.signMat P.signMat 0
      have hP1T : P1ᵀ = P1 := by simp [P1, ofSpinBlocks_transpose, P.signMat_transpose]
      let X : CMat Γ := ofFlavorBlocks (P1.map mℂ) 0 0 (-P1.map mℂ)
      have hP1_2 : P1 * P1 = 1 := by
        simp [P1, ofSpinBlocks_mul, P.signMat_mul_self, ofSpinBlocks_one]
      have hX2 : X * X = 1 := by
        rw [show X = ofFlavorBlocks (P1.map mℂ) 0 0 (-P1.map mℂ) from rfl,
          mul_diag_ofFlavorBlocks, neg_mul_neg, ← map_mℂ_mul, hP1_2, map_mℂ_one,
          ofFlavorBlocks_one]
      have hSε : P.signMat * ε * P.signMat = -ε := (P.isOffMatrix_iff_signMat_conj ε).mp hε_off
      have hXcomm : ∀ h ∈ hs, X * h * X = h := by
        intro h hh
        rcases List.mem_flatMap.mp hh with ⟨ℓ, _, hmem⟩
        simp only [hubbardStepList_eq, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · have hP1h0 : -(P1 * h0UpperReal ε 0 0 0 * P1) = h0UpperReal ε 0 0 0 := by
            simp [P1, h0UpperReal_def, ofSpinBlocks_mul, hSε, ofSpinBlocks_neg]
          have h0sub : X * ofFlavorBlocks 0 ((h0UpperReal ε 0 0 0).map mℂ)
              (-((h0UpperReal ε 0 0 0).map mℂ)ᵀ) 0 * X =
              ofFlavorBlocks 0 ((h0UpperReal ε 0 0 0).map mℂ)
              (-((h0UpperReal ε 0 0 0).map mℂ)ᵀ) 0 := by
            rw [show X = ofFlavorBlocks (P1.map mℂ) 0 0 (-P1.map mℂ) from rfl,
              conj_diag_ofFlavorBlocks]
            simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_zero, Matrix.zero_mul,
              ← map_mℂ_mul, neg_zero]
            have hT : P1 * (h0UpperReal ε 0 0 0)ᵀ * P1 = -(h0UpperReal ε 0 0 0)ᵀ := by
              have htr := congrArg Matrix.transpose hP1h0
              exact neg_eq_iff_eq_neg.mp
                (by simpa [Matrix.transpose_mul, hP1T, ← Matrix.mul_assoc] using htr)
            congr 1
            · rw [← map_mℂ_neg]; exact congrArg (Matrix.map · mℂ) hP1h0
            · rw [← Matrix.transpose_map, ← map_mℂ_mul, ← map_mℂ_mul, hT, map_mℂ_neg, neg_neg]
          have h0eq := congrArg (fun M : CMat Γ ↦ Complex.I • ((dt : ℂ) • M)) h0sub
          simpa [Matrix.mul_smul, Matrix.smul_mul, h0Matrix_def] using h0eq
        · rw [dh1Mat_eq_ofFlavorBlocks,
            show X = ofFlavorBlocks (P1.map mℂ) 0 0 (-P1.map mℂ) from rfl,
            conj_diag_ofFlavorBlocks]
          set D := ∑ j : Γ, (sqrtU * ν₁ * ((Real.sqrt dt : ℝ) : ℂ) * ((ω ℓ).1 j : ℂ)) •
            unitDiag (R := ℂ) j
          have hSD : P.signMat.map mℂ * D * P.signMat.map mℂ = D := by
            simp only [D, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [signMat_conj_unitDiag]
          simp only [P1, map_mℂ_ofSpinBlocks, map_mℂ_zero, Complex.ofReal_one,
            one_smul, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_neg, Matrix.neg_mul,
            Matrix.mul_smul, Matrix.smul_mul, ofSpinBlocks_mul, add_zero, zero_add,
            neg_zero, ofSpinBlocks_neg, neg_neg, hSD]
        · rw [dh2Mat_zero, smul_zero, Matrix.mul_zero, Matrix.zero_mul]
        · rw [dh3Mat_zero, smul_zero, Matrix.mul_zero, Matrix.zero_mul]
      have hXG := conj_corr_of_list hX2 hdet hXcomm
      change X * G * X = G at hXG
      nth_rw 1 [hpack'] at hXG
      rw [show X = ofFlavorBlocks (P1.map mℂ) 0 0 ((-P1).map mℂ) from by
          simp [X, Matrix.map_neg],
        realPack_conj_diag hP1T (by simp [hP1T]) ρ Fa Fb, hpack'] at hXG
      obtain ⟨hXρ, hXFa, _⟩ := realPack_eq_inj hXG
      refine ⟨rfl, ?_, ?_⟩
      · have hneg : P1 * ρ * P1 = -ρ := by
          calc P1 * ρ * P1 = -(P1 * ρ * (-P1)) := by simp
            _ = -ρ := by rw [hXρ]
        have hblk := congrArg (fun M ↦ spinBlock M .down .down) hneg
        have hblk' : P.signMat * spinBlock ρ .up .up * P.signMat = -spinBlock ρ .down .down := by
          simpa [P1, offSpin_conj_ofSpinBlocks, spinBlock_ofSpinBlocks_dd, spinBlock_neg] using hblk
        exact neg_eq_iff_eq_neg.mp hblk'.symm
      · have hblk := congrArg (fun M ↦ spinBlock M .down .down) hXFa
        simpa [P1, offSpin_conj_ofSpinBlocks, spinBlock_ofSpinBlocks_dd] using hblk.symm
    · right
      let sw : CMat Γ := ofFlavorBlocks ((swapP (Γ := Γ)).map mℂ) 0 0 ((swapP (Γ := Γ)).map mℂ)
      have hsw2 : sw * sw = 1 := by
        rw [show sw = ofFlavorBlocks ((swapP (Γ := Γ)).map mℂ) 0 0 ((swapP (Γ := Γ)).map mℂ)
          from rfl, mul_diag_ofFlavorBlocks, swapPC_mul_self, ofFlavorBlocks_one]
      have hsw_comm : ∀ h ∈ hs, sw * h * sw = h := by
        intro h hh
        rcases List.mem_flatMap.mp hh with ⟨ℓ, _, hmem⟩
        simp only [hubbardStepList_eq, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · have hswH0 : swapP * h0UpperReal ε 0 0 0 * swapP = h0UpperReal ε 0 0 0 := by
            simp [swapP_def, h0UpperReal_def, ofSpinBlocks_mul]
          have hsub : sw * ofFlavorBlocks 0 ((h0UpperReal ε 0 0 0).map mℂ)
              (-((h0UpperReal ε 0 0 0).map mℂ)ᵀ) 0 * sw =
              ofFlavorBlocks 0 ((h0UpperReal ε 0 0 0).map mℂ)
              (-((h0UpperReal ε 0 0 0).map mℂ)ᵀ) 0 := by
            rw [show sw = ofFlavorBlocks ((swapP (Γ := Γ)).map mℂ) 0 0 ((swapP (Γ := Γ)).map mℂ)
              from rfl, conj_diag_ofFlavorBlocks]
            simp only [Matrix.mul_zero, Matrix.zero_mul, ← map_mℂ_mul, hswH0,
              Matrix.mul_neg, Matrix.neg_mul]
            congr 1
            have hT : swapP * (h0UpperReal ε 0 0 0)ᵀ * swapP = (h0UpperReal ε 0 0 0)ᵀ := by
              have htr := congrArg Matrix.transpose hswH0
              simpa [Matrix.transpose_mul, swapP_transpose, ← Matrix.mul_assoc] using htr
            rw [← Matrix.transpose_map, ← map_mℂ_mul, ← map_mℂ_mul, hT]
          have h0eq := congrArg (fun M : CMat Γ ↦ Complex.I • ((dt : ℂ) • M)) hsub
          simpa [Matrix.mul_smul, Matrix.smul_mul, h0Matrix_def] using h0eq
        · rw [dh1Mat_eq_ofFlavorBlocks,
            show sw = ofFlavorBlocks ((swapP (Γ := Γ)).map mℂ) 0 0 ((swapP (Γ := Γ)).map mℂ)
              from rfl, conj_diag_ofFlavorBlocks]
          simp only [swapP_def, map_mℂ_ofSpinBlocks, map_mℂ_zero, map_mℂ_one,
            Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, Matrix.mul_zero,
            Matrix.zero_mul, Matrix.mul_neg, Matrix.mul_smul, Matrix.smul_mul,
            ofSpinBlocks_mul, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, neg_neg,
            neg_zero]
        · rw [dh2Mat_zero, smul_zero, Matrix.mul_zero, Matrix.zero_mul]
        · rw [dh3Mat_zero, smul_zero, Matrix.mul_zero, Matrix.zero_mul]
      have hswG := conj_corr_of_list hsw2 hdet hsw_comm
      change sw * G * sw = G at hswG
      nth_rw 1 [hpack'] at hswG
      rw [show sw = ofFlavorBlocks ((swapP (Γ := Γ)).map mℂ) 0 0 ((swapP (Γ := Γ)).map mℂ)
        from rfl, realPack_conj_diag swapP_transpose swapP_transpose ρ Fa Fb, hpack'] at hswG
      obtain ⟨hswρ, hswFa, _⟩ := realPack_eq_inj hswG
      refine ⟨rfl, ?_, ?_⟩
      · have hblk := congrArg (fun M ↦ spinBlock M .down .down) hswρ
        simpa [swapP_def, offSpin_conj_ofSpinBlocks, spinBlock_ofSpinBlocks_dd, Matrix.one_mul,
          Matrix.mul_one] using hblk.symm
      · have hblk := congrArg (fun M ↦ spinBlock M .down .down) hswFa
        simpa [swapP_def, offSpin_conj_ofSpinBlocks, spinBlock_ofSpinBlocks_dd, Matrix.one_mul,
          Matrix.mul_one] using hblk.symm
  refine ⟨hcore, ?_, ?_, ?_, ?_⟩
  · rcases hcore with ⟨rfl, hrD, _⟩ | ⟨rfl, hrD, _⟩
    · rw [hrD, P.onPart_neg, onPart_conj_signMat]; simp
    · rw [hrD]; simp
  · rcases hcore with ⟨rfl, hrD, _⟩ | ⟨rfl, hrD, _⟩
    · rw [hrD, P.offPart_neg, offPart_conj_signMat, neg_neg]
    · rw [hrD]
  · rcases hcore with ⟨rfl, _, hfD⟩ | ⟨rfl, _, hfD⟩
    · rw [hfD, offPart_conj_signMat]; simp
    · rw [hfD]; simp
  · rcases hcore with ⟨rfl, _, hfD⟩ | ⟨rfl, _, hfD⟩
    · rw [hfD, onPart_conj_signMat]
    · rw [hfD]

/-- **Exact PfQMC Theorem 4.2(b)**: at $\mu = r = s = 0$ with $w_2 = 1$ and symmetric hopping
$\varepsilon^T = \varepsilon$, the exact PfQMC correlation matrix satisfies the $Q$-invariance
relations $\rho_{\downarrow\downarrow} = \rho_{\uparrow\uparrow}$,
$\rho_{\downarrow\uparrow} = \varepsilon_u \rho_{\uparrow\downarrow}$,
$F^a_{\downarrow\downarrow} = F^a_{\uparrow\uparrow}$, and
$F^a_{\downarrow\uparrow} = \varepsilon_u F^a_{\uparrow\downarrow}$. -/
theorem exactPfQMC_symm_w2_halfFilling_zeroRS {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    {ε : Matrix Γ Γ ℝ} (hε : εᵀ = ε) (μ u εu dt : ℝ) (sqrtU ν₂ : ℂ) (hεu : εu ^ 2 = 1)
    (hu : u = εu * |u|) (hsqrtU : sqrtU ^ 2 = (u : ℂ)) (hν₂ : ν₂ ^ 2 = (εu : ℂ)) {k : ℕ}
    {ω : HubbardPathNoise Γ k}
    (hdet : (1 + hubbardThermoEvolution ε μ 0 0 sqrtU 0 ν₂ 0 εu εu 0 dt ω).det ≠ 0) :
    let G := Complex.I • hubbardCorrWeight ε μ 0 0 sqrtU 0 ν₂ 0 εu εu 0 dt ω
    let ρ := exactRho G
    let Fa := exactFa G
    spinBlock ρ .down .down = spinBlock ρ .up .up ∧
      spinBlock ρ .down .up = εu • spinBlock ρ .up .down ∧
      spinBlock Fa .down .down = spinBlock Fa .up .up ∧
      spinBlock Fa .down .up = εu • spinBlock Fa .up .down := by
  dsimp only
  set G := Complex.I • hubbardCorrWeight ε μ 0 0 sqrtU 0 ν₂ 0 εu εu 0 dt ω
  set ρ := exactRho G
  set Fa := exactFa G
  set Fb := exactFb G
  obtain ⟨hpack, _, _, _⟩ := exactPfQMC_symm_w2 hε μ 0 0 u εu dt sqrtU ν₂ hεu hu hsqrtU hν₂ hdet
  have hpack' : G = realPack ρ Fa Fb := hpack
  set hs := hubbardMatrixList ε μ 0 0 sqrtU 0 ν₂ 0 εu εu 0 dt ω
  let Q : CMat Γ := ofFlavorBlocks (qMatC εu) 0 0 (qMatC εu)
  have hQ2 : Q * Q = 1 := by
    rw [show Q = ofFlavorBlocks (qMatC εu) 0 0 (qMatC εu) from rfl, mul_diag_ofFlavorBlocks,
      qMatC_mul_self hεu, ofFlavorBlocks_one]
  have hQcomm : ∀ h ∈ hs, Q * h * Q = h := by
    intro h hh
    rcases List.mem_flatMap.mp hh with ⟨ℓ, _, hmem⟩
    simp only [hubbardStepList_eq, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · have hQ0 : qMatC εu * (h0UpperReal ε μ 0 0).map mℂ * qMatC εu =
          (h0UpperReal ε μ 0 0).map mℂ := by
        rw [qMatC_conj_real hεu]
        congr 1
        simp [qConj_eq, h0UpperReal_def, spinBlock_ofSpinBlocks_uu, spinBlock_ofSpinBlocks_ud,
          spinBlock_ofSpinBlocks_du, spinBlock_ofSpinBlocks_dd]
      have h0sub : Q * ofFlavorBlocks 0 ((h0UpperReal ε μ 0 0).map mℂ)
          (-((h0UpperReal ε μ 0 0).map mℂ)ᵀ) 0 * Q =
          ofFlavorBlocks 0 ((h0UpperReal ε μ 0 0).map mℂ)
          (-((h0UpperReal ε μ 0 0).map mℂ)ᵀ) 0 := by
        rw [show Q = ofFlavorBlocks (qMatC εu) 0 0 (qMatC εu) from rfl, conj_diag_ofFlavorBlocks,
          Matrix.mul_zero, Matrix.zero_mul, hQ0, Matrix.mul_neg, Matrix.neg_mul]
        congr 1
        have hT : qMatC εu * ((h0UpperReal ε μ 0 0).map mℂ)ᵀ * qMatC εu =
            ((h0UpperReal ε μ 0 0).map mℂ)ᵀ := by
          have htr := congrArg Matrix.transpose hQ0
          simpa [Matrix.transpose_mul, qMatC_transpose hεu, Matrix.mul_smul, Matrix.smul_mul,
            smul_smul, ← sq, hεu, ← Matrix.mul_assoc] using htr
        rw [hT]
      have h0eq := congrArg (fun M : CMat Γ ↦ Complex.I • ((dt : ℂ) • M)) h0sub
      simpa [Matrix.mul_smul, Matrix.smul_mul, h0Matrix_def] using h0eq
    · rw [dh1Mat_zero, smul_zero, Matrix.mul_zero, Matrix.zero_mul]
    · rw [dh2Mat_eq_ofFlavorBlocks,
        show Q = ofFlavorBlocks (qMatC εu) 0 0 (qMatC εu) from rfl, conj_diag_ofFlavorBlocks]
      have hεu_sq : εu * εu = 1 := by simpa [sq] using hεu
      have hεc2 : (εu : ℂ) * (εu : ℂ) = 1 := by exact_mod_cast hεu_sq
      have hqE (E : Matrix Γ Γ ℂ) :
          qMatC εu * ofSpinBlocks 0 E ((εu : ℂ) • E) 0 * qMatC εu =
            ofSpinBlocks 0 E ((εu : ℂ) • E) 0 := by
        let c : ℂ := if εu = 1 then 1 else Complex.I
        have hc2 : c * c = (εu : ℂ) := by
          rcases sq_eq_one_iff.mp hεu with rfl | rfl
          · simp [c]
          · simp [c, show (-1 : ℝ) ≠ 1 by norm_num]
        change (c • ofSpinBlocks 0 1 ((εu : ℂ) • 1) 0) * ofSpinBlocks 0 E ((εu : ℂ) • E) 0 *
            (c • ofSpinBlocks 0 1 ((εu : ℂ) • 1) 0) = _
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hc2,
          offSpin_conj_ofSpinBlocks]
        simp only [spinBlock_ofSpinBlocks_uu, spinBlock_ofSpinBlocks_ud,
          spinBlock_ofSpinBlocks_du, spinBlock_ofSpinBlocks_dd, Matrix.mul_zero,
          Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hεc2,
          one_smul, ofSpinBlocks_smul, smul_zero]
      have hqE_neg (E : Matrix Γ Γ ℂ) :
          qMatC εu * ofSpinBlocks 0 (-((εu : ℂ) • E)) (-E) 0 * qMatC εu =
            ofSpinBlocks 0 (-((εu : ℂ) • E)) (-E) 0 := by
        have h1 : ofSpinBlocks 0 (-((εu : ℂ) • E)) (-E) 0 =
            (-((εu : ℂ))) • ofSpinBlocks 0 E ((εu : ℂ) • E) 0 := by
          ext ⟨σ, i⟩ ⟨τ, j⟩; cases σ <;> cases τ <;> simp
          linear_combination -E i j * hεc2
        rw [h1, Matrix.mul_smul, Matrix.smul_mul, hqE]
      simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_smul, Matrix.smul_mul, hqE, hqE_neg]
    · rw [dh3Mat_zero, smul_zero, Matrix.mul_zero, Matrix.zero_mul]
  have hQG := conj_corr_of_list hQ2 hdet hQcomm
  change Q * G * Q = G at hQG
  nth_rw 1 [hpack'] at hQG
  rw [realPack_def, show Q = ofFlavorBlocks (qMatC εu) 0 0 (qMatC εu) from rfl,
    conj_diag_ofFlavorBlocks] at hQG
  have h00 : qMatC εu * (Complex.I • Fa.map mℂ) * qMatC εu = Complex.I • (qConj εu Fa).map mℂ := by
    rw [Matrix.mul_smul, Matrix.smul_mul, qMatC_conj_real hεu]
  have h11 : qMatC εu * (Complex.I • Fb.map mℂ) * qMatC εu = Complex.I • (qConj εu Fb).map mℂ := by
    rw [Matrix.mul_smul, Matrix.smul_mul, qMatC_conj_real hεu]
  have h01 : qMatC εu * ρ.map mℂ * qMatC εu = (qConj εu ρ).map mℂ := qMatC_conj_real hεu _
  have h10 : qMatC εu * -(ρᵀ.map mℂ) * qMatC εu = -((qConj εu ρ)ᵀ.map mℂ) := by
    rw [Matrix.mul_neg, Matrix.neg_mul, qMatC_conj_real hεu, qConj_transpose]
  rw [h00, h01, h10, h11, ← realPack_def, hpack'] at hQG
  obtain ⟨hρQ, hFaQ, _⟩ := realPack_eq_inj hQG
  obtain ⟨hρ1, hρ2⟩ := (qConj_eq_self_iff_blocks hεu ρ).mp hρQ
  obtain ⟨hF1, hF2⟩ := (qConj_eq_self_iff_blocks hεu Fa).mp hFaQ
  exact ⟨hρ1, hρ2, hF1, hF2⟩

end Papers.arxiv_2511_13581
