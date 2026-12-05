module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Jon Ryu, Samuel Zhou, Gregory W.
   Wornell, "Revisiting Orbital Minimization Method for Neural Operator Decomposition",
   arXiv:2510.21952 (v1), https://arxiv.org/abs/2510.21952. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21952.Defs
public import Papers.arxiv_2510_21952.OperatorOMM
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Analysis.InnerProductSpace.Parseval
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Low-Rank Approximation Comparison and Laplacian Spectra

This module formalizes the low-rank approximation (LoRA) comparison and the spectral bounds for
Markov and normalized graph Laplacians:

1. The SVD LoRA objective `opLoraSvdObj`, finiteness of the Hilbert--Schmidt energy of finite
   rank-one sums, and the Hilbert--Schmidt error identities
   `hilbertSchmidt_sub_sum_rankOne_svd_eq` and `hilbertSchmidt_sub_sum_rankOne_eq_opLoraObj`.
2. Global lower bound, eigenbasis attainment, and minimizer characterization for `opLoraObj`
   (`opLoraObj_spectralGap_ge`, `opLoraObj_spectralGap_apply_eigenbasis`,
   `opLoraObj_spectralGap_eq_iff`), unified across both `m₀ = k, Λ ≥ 0` and `m₀ ≤ k, Λ = 0`,
   together with infinite-dimensional non-vacuity witnesses on `ℓ²(ℕ, ℝ)`
   (`exists_infDim_operator_lora_witness`, `exists_infDim_nonPSD_lora_witness`).
3. Lower and upper quadratic-form bounds for symmetric Markov transition Laplacians
   (`posSemidef_markovLaplacian`, `posSemidef_one_add_markovLaplacian`) and symmetrically
   normalized graph Laplacians (`normGraphLaplacian`, `normGraphLaplacian_rayleigh_bounds`,
   `posSemidef_normGraphLaplacian`).

For the unbounded inverse-operator trick and shifted-resolvent `(L + ε I)⁻¹` results (§3.2.2 and
footnote 3), see `Papers.«arxiv-2510.21952».InverseOperator`.

## Source correspondence

Formalizes Section 2.3.2 (`sec:lora`), Section 3.1, Appendix C.1 (shifted Markov Laplacian bound),
and Appendix C.3.2 (normalized graph Laplacian spectrum) of
`neurips_2025.tex` (`arXiv:2510.21952v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_21952

open Matrix Finset InnerProductSpace
open scoped InnerProductSpace ENNReal

/-! ### 1. Low-Rank Approximation (LoRA) and Hilbert-Schmidt Reformulation -/

section HilbertSchmidtLoRA

/-- The SVD low-rank approximation objective
`-2 \mathrm{tr}(M[f, T g]) + \mathrm{tr}(M[f] M[g])` for an operator `T : H₁ →ₗ[ℝ] H₀`
between real inner product spaces. -/
def opLoraSvdObj {H₀ H₁ κ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [Fintype κ]
    (T : H₁ →ₗ[ℝ] H₀) (f : κ → H₀) (g : κ → H₁) : ℝ :=
  -2 * (secondMoment f (T ∘ g)).trace + (secondMoment f f * secondMoment g g).trace

/-- Definitional unfolding for `opLoraSvdObj`. -/
theorem opLoraSvdObj_def {H₀ H₁ κ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [Fintype κ]
    (T : H₁ →ₗ[ℝ] H₀) (f : κ → H₀) (g : κ → H₁) :
    opLoraSvdObj T f g =
      -2 * (secondMoment f (T ∘ g)).trace + (secondMoment f f * secondMoment g g).trace :=
  (rfl)

/-- When `H₀ = H₁ = H` and `g = f`, `opLoraSvdObj` reduces to `opLoraObj`. -/
@[simp]
theorem opLoraSvdObj_self {H κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype κ] (T : H →ₗ[ℝ] H) (f : κ → H) :
    opLoraSvdObj T f f = opLoraObj T f := by
  rw [opLoraSvdObj_def, opLoraObj_def]

private lemma hasSum_hilbertBasis_norm_sq {H₀ H₁ ι : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℝ H₀] [CompleteSpace H₀] [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] (b : HilbertBasis ι ℝ H₁)
    (T : H₁ →L[ℝ] H₀) (hT : T.hilbertSchmidtEnergy b ≠ ⊤) :
    HasSum (fun j : ι ↦ ‖T (b j)‖ ^ 2) (T.hilbertSchmidtNorm ^ 2) := by
  have heq : T.hilbertSchmidtEnergy b = ∑' j : ι, ENNReal.ofReal (‖T (b j)‖ ^ 2) := by
    rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
    exact tsum_congr fun j ↦ by rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  have hs := ENNReal.hasSum_toReal (heq ▸ hT)
  have hval : (∑' j : ι, (ENNReal.ofReal (‖T (b j)‖ ^ 2)).toReal) =
      T.hilbertSchmidtNorm ^ 2 := by
    rw [← ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top), ← heq,
      T.sq_hilbertSchmidtNorm b]
  rw [hval] at hs
  exact hs.congr_fun fun j ↦ (ENNReal.toReal_ofReal (sq_nonneg _)).symm

private lemma hasSum_inner_sum_rankOne {H₀ H₁ ι κ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℝ H₀] [CompleteSpace H₀] [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [Fintype κ]
    (b : HilbertBasis ι ℝ H₁) (T : H₁ →L[ℝ] H₀) (f : κ → H₀) (g : κ → H₁) :
    let S : H₁ →L[ℝ] H₀ := ∑ i : κ, InnerProductSpace.rankOne ℝ (f i) (g i)
    HasSum (fun j : ι ↦ ⟪T (b j), S (b j)⟫_ℝ)
      (secondMoment f ((T : H₁ →ₗ[ℝ] H₀) ∘ g)).trace := by
  intro S
  have hterm : ∀ i : κ,
      HasSum (fun j : ι ↦ ⟪g i, b j⟫_ℝ * ⟪T (b j), f i⟫_ℝ) ⟪f i, T (g i)⟫_ℝ := fun i ↦ by
    have hparse := b.hasSum_inner_mul_inner (g i) (T.adjoint (f i))
    have hinner : ⟪g i, T.adjoint (f i)⟫_ℝ = ⟪f i, T (g i)⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    rw [hinner] at hparse
    exact hparse.congr_fun fun j ↦ by rw [ContinuousLinearMap.adjoint_inner_right]
  have hsum := hasSum_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  have htr : ∑ i : κ, ⟪f i, T (g i)⟫_ℝ =
      (secondMoment f ((T : H₁ →ₗ[ℝ] H₀) ∘ g)).trace := by
    simp [Matrix.trace, Matrix.diag, secondMoment_apply]
  rw [htr] at hsum
  refine hsum.congr_fun fun j ↦ ?_
  simp only [S, sum_apply, InnerProductSpace.rankOne_apply, inner_sum, inner_smul_right,
    mul_comm]

private lemma hasSum_sum_rankOne_norm_sq {H₀ H₁ ι κ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℝ H₀] [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [Fintype κ]
    (b : HilbertBasis ι ℝ H₁) (f : κ → H₀) (g : κ → H₁) :
    let S : H₁ →L[ℝ] H₀ := ∑ i : κ, InnerProductSpace.rankOne ℝ (f i) (g i)
    HasSum (fun j : ι ↦ ‖S (b j)‖ ^ 2) (secondMoment f f * secondMoment g g).trace := by
  intro S
  have hterm : ∀ p : κ × κ,
      HasSum (fun j : ι ↦ ⟪f p.1, f p.2⟫_ℝ * (⟪g p.1, b j⟫_ℝ * ⟪b j, g p.2⟫_ℝ))
        (⟪f p.1, f p.2⟫_ℝ * ⟪g p.1, g p.2⟫_ℝ) := fun p ↦
    (b.hasSum_inner_mul_inner (g p.1) (g p.2)).mul_left ⟪f p.1, f p.2⟫_ℝ
  have hsum := hasSum_sum fun p (_ : p ∈ (Finset.univ : Finset (κ × κ))) ↦ hterm p
  have htr : ∑ p : κ × κ, ⟪f p.1, f p.2⟫_ℝ * ⟪g p.1, g p.2⟫_ℝ =
      (secondMoment f f * secondMoment g g).trace := by
    rw [Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, secondMoment_apply]
    exact Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ by
      rw [real_inner_comm (g i₂) (g i₁)]
  rw [htr] at hsum
  refine hsum.congr_fun fun j ↦ ?_
  rw [← real_inner_self_eq_norm_sq]
  simp only [S, sum_apply, InnerProductSpace.rankOne_apply, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
  rw [real_inner_comm (f i₁) (f i₂), real_inner_comm (b j) (g i₂)]
  ring

private lemma hilbertSchmidtEnergy_of_hasSum {H₀ H₁ ι : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℝ H₀] [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    (b : HilbertBasis ι ℝ H₁) (S : H₁ →L[ℝ] H₀) {r : ℝ}
    (hs : HasSum (fun j : ι ↦ ‖S (b j)‖ ^ 2) r) :
    S.hilbertSchmidtEnergy b = ENNReal.ofReal r := by
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
  have hcongr : (fun j : ι ↦ ‖S (b j)‖ₑ ^ 2) =
      fun j : ι ↦ ENNReal.ofReal (‖S (b j)‖ ^ 2) :=
    funext fun j ↦ by rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hcongr, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs.summable, hs.tsum_eq]

/-- A finite sum of rank-one operators has finite Hilbert--Schmidt energy. -/
theorem sum_rankOne_hilbertSchmidtEnergy_ne_top {H₀ H₁ ι κ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℝ H₀] [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [Fintype κ]
    (b : HilbertBasis ι ℝ H₁) (f : κ → H₀) (g : κ → H₁) :
    (∑ i : κ, InnerProductSpace.rankOne ℝ (f i) (g i)).hilbertSchmidtEnergy b ≠ ⊤ := by
  rw [hilbertSchmidtEnergy_of_hasSum b _ (hasSum_sum_rankOne_norm_sq b f g)]
  exact ENNReal.ofReal_ne_top

/-- The squared Hilbert--Schmidt norm of a finite sum of rank-one operators
`∑ i, rankOne ℝ (f i) (g i)` equals `\mathrm{tr}(M[f] M[g])`. -/
theorem sum_rankOne_sq_hilbertSchmidtNorm {H₀ H₁ ι κ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℝ H₀] [CompleteSpace H₀] [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [Fintype κ]
    (b : HilbertBasis ι ℝ H₁) (f : κ → H₀) (g : κ → H₁) :
    (∑ i : κ, InnerProductSpace.rankOne ℝ (f i) (g i)).hilbertSchmidtNorm ^ 2 =
      (secondMoment f f * secondMoment g g).trace := by
  let S : H₁ →L[ℝ] H₀ := ∑ i : κ, InnerProductSpace.rankOne ℝ (f i) (g i)
  have hs := hasSum_sum_rankOne_norm_sq b f g
  rw [S.sq_hilbertSchmidtNorm b, hilbertSchmidtEnergy_of_hasSum b S hs,
    ENNReal.toReal_ofReal (hs.nonneg fun _ ↦ sq_nonneg _)]

/-- Hilbert--Schmidt reformulation of the SVD low-rank approximation objective:
`‖T - ∑ i, rankOne ℝ (f i) (g i)‖_HS² - ‖T‖_HS² = opLoraSvdObj T f g`. -/
theorem hilbertSchmidt_sub_sum_rankOne_svd_eq {H₀ H₁ ι κ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℝ H₀] [CompleteSpace H₀] [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [Fintype κ]
    (b : HilbertBasis ι ℝ H₁) (T : H₁ →L[ℝ] H₀) (hT_hs : T.hilbertSchmidtEnergy b ≠ ⊤)
    (f : κ → H₀) (g : κ → H₁) :
    let S : H₁ →L[ℝ] H₀ := ∑ i : κ, InnerProductSpace.rankOne ℝ (f i) (g i)
    (T - S).hilbertSchmidtNorm ^ 2 - T.hilbertSchmidtNorm ^ 2 =
      opLoraSvdObj (T : H₁ →ₗ[ℝ] H₀) f g := by
  intro S
  have hsub : HasSum (fun j : ι ↦ ‖(T - S) (b j)‖ ^ 2)
      (T.hilbertSchmidtNorm ^ 2 + opLoraSvdObj (T : H₁ →ₗ[ℝ] H₀) f g) := by
    have hcomb := ((hasSum_hilbertBasis_norm_sq b T hT_hs).sub
      ((hasSum_inner_sum_rankOne b T f g).mul_left 2)).add (hasSum_sum_rankOne_norm_sq b f g)
    have hval : T.hilbertSchmidtNorm ^ 2 -
        2 * (secondMoment f ((T : H₁ →ₗ[ℝ] H₀) ∘ g)).trace +
        (secondMoment f f * secondMoment g g).trace =
        T.hilbertSchmidtNorm ^ 2 + opLoraSvdObj (T : H₁ →ₗ[ℝ] H₀) f g := by
      rw [opLoraSvdObj_def]; ring
    rw [hval] at hcomb
    exact hcomb.congr_fun fun j ↦ by rw [sub_apply, norm_sub_sq_real]
  rw [(T - S).sq_hilbertSchmidtNorm b, hilbertSchmidtEnergy_of_hasSum b (T - S) hsub,
    ENNReal.toReal_ofReal (hsub.nonneg fun _ ↦ sq_nonneg _)]
  ring

/-- Hilbert--Schmidt reformulation of the symmetric LoRA objective:
`‖T - ∑ i, rankOne ℝ (f i) (f i)‖_HS² - ‖T‖_HS² = opLoraObj T f`. -/
theorem hilbertSchmidt_sub_sum_rankOne_eq_opLoraObj {H ι κ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Fintype κ]
    (b : HilbertBasis ι ℝ H) (T : H →L[ℝ] H) (hT_hs : T.hilbertSchmidtEnergy b ≠ ⊤)
    (f : κ → H) :
    let S : H →L[ℝ] H := ∑ i : κ, InnerProductSpace.rankOne ℝ (f i) (f i)
    (T - S).hilbertSchmidtNorm ^ 2 - T.hilbertSchmidtNorm ^ 2 =
      opLoraObj (T : H →ₗ[ℝ] H) f := by
  intro S
  simpa [opLoraSvdObj_self] using hilbertSchmidt_sub_sum_rankOne_svd_eq b T hT_hs f f

end HilbertSchmidtLoRA

/-! ### 2. LoRA Spectral-Gap Global Minimum, Minimizers, and Infinite-Dimensional Witness -/

section LoRASpectralGap

private lemma sub_fourier_mem_orthogonal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {k : ℕ} {φ : Fin k → H} (hφ : Orthonormal ℝ φ) (x : H) :
    x - ∑ i : Fin k, ⟪φ i, x⟫_ℝ • φ i ∈ (Submodule.span ℝ (Set.range φ))ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro v hv
  induction hv using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i, rfl⟩ := hu
    simp [inner_sub_right, inner_sum, inner_smul_right, orthonormal_iff_ite.mp hφ i]
  | zero => simp
  | add _ _ _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul _ _ _ hx => rw [inner_smul_left, hx, mul_zero]

private lemma opLoraObj_eq_sum_eigen {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {k m : ℕ} (T : H →L[ℝ] H)
    (f : Fin k → H) (u : Fin m → H) (μ : Fin m → ℝ) (hu_orth : Orthonormal ℝ u)
    (hu_eig : ∀ a, (∑ i : Fin k, InnerProductSpace.rankOne ℝ (f i) (f i)) (u a) = μ a • u a)
    (hf_exp : ∀ i : Fin k, f i = ∑ a : Fin m, ⟪u a, f i⟫_ℝ • u a) :
    opLoraObj (T : H →ₗ[ℝ] H) f = ∑ a : Fin m, (μ a ^ 2 - 2 * μ a * ⟪u a, T (u a)⟫_ℝ) := by
  let F : H →L[ℝ] H := ∑ i : Fin k, InnerProductSpace.rankOne ℝ (f i) (f i)
  have hF_apply : ∀ b : Fin m, (∑ i : Fin k, ⟪f i, u b⟫_ℝ • f i) = μ b • u b := fun b ↦ by
    simpa [F, sum_apply, InnerProductSpace.rankOne_apply] using hu_eig b
  have htr1 : (secondMoment f ((T : H →ₗ[ℝ] H) ∘ f)).trace =
      ∑ a : Fin m, μ a * ⟪u a, T (u a)⟫_ℝ := by
    have h0 := pow_secondMoment_mul_trace f ((T : H →ₗ[ℝ] H) ∘ f) 0
    simp only [pow_zero, one_mul, one_apply_eq_self, Function.comp_apply] at h0
    rw [h0]
    exact sum_inner_apply_self_eq_eigen f u μ hu_orth hF_apply hf_exp T
  have htr2 : (secondMoment f f * secondMoment f f).trace = ∑ a : Fin m, μ a ^ 2 := by
    have h1 := pow_secondMoment_mul_trace f f 1
    simp only [pow_one] at h1
    rw [h1]
    have hcomm : ∑ i : Fin k, ⟪F (f i), f i⟫_ℝ = ∑ i : Fin k, ⟪f i, F (f i)⟫_ℝ :=
      Finset.sum_congr rfl fun i _ ↦ real_inner_comm (f i) (F (f i))
    rw [hcomm, sum_inner_apply_self_eq_eigen f u μ hu_orth hF_apply hf_exp F]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hu_eig a, inner_smul_right, real_inner_self_eq_norm_sq, hu_orth.norm_eq_one a,
      one_pow, mul_one, sq]
  rw [opLoraObj_def, htr1, htr2, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

private lemma quad_convex_variance_identity {m₀ : ℕ} (lam c : Fin m₀ → ℝ) (Λ : ℝ) :
    let s := ∑ i : Fin m₀, c i
    let r := ∑ i : Fin m₀, lam i * c i + Λ * (1 - s)
    (∑ i : Fin m₀, lam i ^ 2 * c i + Λ ^ 2 * (1 - s)) - r ^ 2 =
      (1 / 2 : ℝ) * ∑ i : Fin m₀, ∑ j : Fin m₀, c i * c j * (lam i - lam j) ^ 2 +
        (1 - s) * ∑ i : Fin m₀, c i * (lam i - Λ) ^ 2 := by
  intro s r
  have h1 : ∑ i : Fin m₀, ∑ j : Fin m₀, c i * c j * (lam i - lam j) ^ 2 =
      2 * (s * ∑ i : Fin m₀, lam i ^ 2 * c i - (∑ i : Fin m₀, lam i * c i) ^ 2) := by
    have hexp : ∀ i j : Fin m₀, c i * c j * (lam i - lam j) ^ 2 =
        (lam i ^ 2 * c i) * c j - 2 * ((lam i * c i) * (lam j * c j)) +
          c i * (lam j ^ 2 * c j) := fun i j ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, s, sq]
    ring
  have h2 : (1 - s) * ∑ i : Fin m₀, c i * (lam i - Λ) ^ 2 =
      (1 - s) * (∑ i : Fin m₀, lam i ^ 2 * c i - 2 * Λ * ∑ i : Fin m₀, lam i * c i +
        Λ ^ 2 * s) := by
    congr 1
    have hexp : ∀ i : Fin m₀,
        c i * (lam i - Λ) ^ 2 = lam i ^ 2 * c i - 2 * Λ * (lam i * c i) + Λ ^ 2 * c i :=
      fun i ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, s]
  rw [h1, h2]
  dsimp only [r]
  ring

private lemma eig_span_mu_pos {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {k m : ℕ} (f : Fin k → H) (u : Fin m → H) (μ : Fin m → ℝ)
    (hu_orth : Orthonormal ℝ u) (hu_mem : ∀ a, u a ∈ Submodule.span ℝ (Set.range f))
    (hu_eig : ∀ a, (∑ i : Fin k, InnerProductSpace.rankOne ℝ (f i) (f i)) (u a) = μ a • u a)
    (a : Fin m) : 0 < μ a := by
  have h1 : μ a = ∑ i : Fin k, ⟪f i, u a⟫_ℝ ^ 2 := by
    have h2 : ⟪u a, (∑ i : Fin k, InnerProductSpace.rankOne ℝ (f i) (f i)) (u a)⟫_ℝ = μ a := by
      rw [hu_eig a, inner_smul_right, real_inner_self_eq_norm_sq, hu_orth.norm_eq_one a,
        one_pow, mul_one]
    rw [← h2]
    simp [InnerProductSpace.rankOne_apply, inner_sum, inner_smul_right, real_inner_comm (u a), sq]
  refine lt_of_le_of_ne (h1 ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun hzero ↦ ?_
  have hfi : ∀ i : Fin k, ⟪f i, u a⟫_ℝ = 0 := fun i ↦ sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (⟪f j, u a⟫_ℝ)).mp
      (h1 ▸ hzero.symm) i (Finset.mem_univ i))
  have hu_orth_span : u a ∈ (Submodule.span ℝ (Set.range f))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hfi i
    | zero => simp
    | add _ _ _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul _ _ _ hx => rw [inner_smul_left, hx, mul_zero]
  have huu : ⟪u a, u a⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal (hu_mem a) hu_orth_span
  rw [real_inner_self_eq_norm_sq, hu_orth.norm_eq_one a, one_pow] at huu
  norm_num at huu

private lemma lora_spectral_gap_telescope {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {m₀ k m : ℕ}
    (T : H →L[ℝ] H) (hT_sa : IsSelfAdjoint T)
    (φ : Fin m₀ → H) (hφ : Orthonormal ℝ φ) (lam : Fin m₀ → ℝ)
    (hlam_eig : ∀ i, T (φ i) = lam i • φ i)
    (Λ : ℝ) (hΛ_nonneg : 0 ≤ Λ) (hlam_gap : ∀ i, Λ < lam i)
    (h_orth_le : ∀ y ∈ (Submodule.span ℝ (Set.range φ))ᗮ, ⟪y, T y⟫_ℝ ≤ Λ * ‖y‖ ^ 2)
    (f : Fin k → H) (u : Fin m → H) (μ : Fin m → ℝ)
    (hu_orth : Orthonormal ℝ u) (hμ_nonneg : ∀ a, 0 ≤ μ a)
    (hu_eig : ∀ a, (∑ i : Fin k, InnerProductSpace.rankOne ℝ (f i) (f i)) (u a) = μ a • u a)
    (hf_exp : ∀ i : Fin k, f i = ∑ a : Fin m, ⟪u a, f i⟫_ℝ • u a) :
    let t : Fin m → ℝ := fun a ↦ ⟪u a, T (u a)⟫_ℝ
    let c : Fin m → Fin m₀ → ℝ := fun a i ↦ ⟪φ i, u a⟫_ℝ ^ 2
    let s : Fin m → ℝ := fun a ↦ ∑ i : Fin m₀, c a i
    let r : Fin m → ℝ := fun a ↦ ∑ i : Fin m₀, lam i * c a i + Λ * (1 - s a)
    (∑ i : Fin m₀, lam i ^ 2) + opLoraObj (T : H →ₗ[ℝ] H) f =
      ∑ a : Fin m, ((μ a - max (t a) 0) ^ 2 + 2 * μ a * (max (t a) 0 - t a)) +
      ∑ a : Fin m, (r a ^ 2 - (max (t a) 0) ^ 2) +
      ∑ a : Fin m, ((∑ i : Fin m₀, lam i ^ 2 * c a i + Λ ^ 2 * (1 - s a)) - r a ^ 2) +
      ∑ i : Fin m₀, (lam i ^ 2 - Λ ^ 2) * (1 - ∑ a : Fin m, c a i) +
      Λ ^ 2 * ((m₀ : ℝ) - m) ∧
    (∀ a, 0 ≤ (μ a - max (t a) 0) ^ 2 + 2 * μ a * (max (t a) 0 - t a)) ∧
    (∀ a, 0 ≤ r a ^ 2 - (max (t a) 0) ^ 2) ∧
    (∀ a, 0 ≤ (∑ i : Fin m₀, lam i ^ 2 * c a i + Λ ^ 2 * (1 - s a)) - r a ^ 2) ∧
    (∀ i, 0 ≤ (lam i ^ 2 - Λ ^ 2) * (1 - ∑ a : Fin m, c a i)) ∧
    (∀ a, s a ≤ 1) ∧ (∀ a, 0 ≤ r a) := by
  intro t c s r
  have hs_le : ∀ a : Fin m, s a ≤ 1 := fun a ↦ by
    simpa [s, c, hu_orth.norm_eq_one a] using hφ.sum_inner_products_le (u a) (s := Finset.univ)
  have hcol_le : ∀ i : Fin m₀, ∑ a : Fin m, c a i ≤ 1 := fun i ↦ by
    simpa [c, real_inner_comm, hφ.norm_eq_one i] using
      hu_orth.sum_inner_products_le (φ i) (s := Finset.univ)
  have hr_nonneg : ∀ a : Fin m, 0 ≤ r a := fun a ↦
    add_nonneg (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (le_trans hΛ_nonneg (hlam_gap i).le) (sq_nonneg _))
      (mul_nonneg hΛ_nonneg (sub_nonneg.mpr (hs_le a)))
  have hB1 : ∀ a : Fin m, 0 ≤ (μ a - max (t a) 0) ^ 2 + 2 * μ a * (max (t a) 0 - t a) :=
    fun a ↦ add_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg (by norm_num) (hμ_nonneg a)) (sub_nonneg.mpr (le_max_left _ _)))
  have hB2 : ∀ a : Fin m, 0 ≤ r a ^ 2 - (max (t a) 0) ^ 2 := fun a ↦ sub_nonneg.mpr
    (pow_le_pow_left₀ (le_max_right _ _)
      (max_le (inner_self_decomp_le T hT_sa φ hφ lam hlam_eig Λ h_orth_le u hu_orth a)
        (hr_nonneg a)) 2)
  have hB3 : ∀ a : Fin m, 0 ≤ (∑ i : Fin m₀, lam i ^ 2 * c a i + Λ ^ 2 * (1 - s a)) - r a ^ 2 :=
    fun a ↦ by
    rw [quad_convex_variance_identity]
    exact add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (sq_nonneg _)))
      (mul_nonneg (sub_nonneg.mpr (hs_le a))
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hB4 : ∀ i : Fin m₀, 0 ≤ (lam i ^ 2 - Λ ^ 2) * (1 - ∑ a : Fin m, c a i) := fun i ↦
    mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hΛ_nonneg (hlam_gap i).le 2))
      (sub_nonneg.mpr (hcol_le i))
  have hsum1 : ∑ a : Fin m, ((μ a - max (t a) 0) ^ 2 + 2 * μ a * (max (t a) 0 - t a)) =
      opLoraObj (T : H →ₗ[ℝ] H) f + ∑ a : Fin m, (max (t a) 0) ^ 2 := by
    rw [opLoraObj_eq_sum_eigen T f u μ hu_orth hu_eig hf_exp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rcases le_total (t a) 0 with hle | hge
    · rw [max_eq_right hle]; ring
    · rw [max_eq_left hge]; ring
  have hsum23 : ∑ a : Fin m, (r a ^ 2 - (max (t a) 0) ^ 2) +
      ∑ a : Fin m, ((∑ i : Fin m₀, lam i ^ 2 * c a i + Λ ^ 2 * (1 - s a)) - r a ^ 2) =
      ∑ a : Fin m, (∑ i : Fin m₀, lam i ^ 2 * c a i + Λ ^ 2 * (1 - s a)) -
        ∑ a : Fin m, (max (t a) 0) ^ 2 := by
    simp only [Finset.sum_sub_distrib]; ring
  have hrearrange :
      ∑ a : Fin m, (∑ i : Fin m₀, lam i ^ 2 * c a i + Λ ^ 2 * (1 - s a)) =
      ∑ i : Fin m₀, (lam i ^ 2 - Λ ^ 2) * (∑ a : Fin m, c a i) + Λ ^ 2 * (m : ℝ) := by
    calc
      ∑ a : Fin m, (∑ i : Fin m₀, lam i ^ 2 * c a i + Λ ^ 2 * (1 - s a))
        = (∑ a : Fin m, ∑ i : Fin m₀, lam i ^ 2 * c a i) +
            Λ ^ 2 * ((m : ℝ) - ∑ a : Fin m, ∑ i : Fin m₀, c a i) := by
            simp only [s, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      _ = (∑ i : Fin m₀, lam i ^ 2 * ∑ a : Fin m, c a i) +
            Λ ^ 2 * ((m : ℝ) - ∑ i : Fin m₀, ∑ a : Fin m, c a i) := by
            congr 1
            · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]
            · rw [Finset.sum_comm]
      _ = ∑ i : Fin m₀, (lam i ^ 2 - Λ ^ 2) * (∑ a : Fin m, c a i) + Λ ^ 2 * (m : ℝ) := by
            simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have hsum4 : ∑ i : Fin m₀, (lam i ^ 2 - Λ ^ 2) * (1 - ∑ a : Fin m, c a i) +
      Λ ^ 2 * ((m₀ : ℝ) - m) =
      ∑ i : Fin m₀, lam i ^ 2 -
        (∑ i : Fin m₀, (lam i ^ 2 - Λ ^ 2) * (∑ a : Fin m, c a i) + Λ ^ 2 * (m : ℝ)) := by
    simp [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]; ring
  refine ⟨?_, hB1, hB2, hB3, hB4, hs_le, hr_nonneg⟩
  linarith

/-- Global lower bound of the LoRA objective under a spectral gap: for `m₀ ≤ k` orthonormal
eigenvectors `φ` with eigenvalues `lam i > Λ ≥ 0` and `(m₀ = k ∨ Λ = 0)`,
`-(∑ i, lam i ^ 2) ≤ opLoraObj T f` for every `f : Fin k → H`. -/
theorem opLoraObj_spectralGap_ge {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {m₀ k : ℕ} (_hm₀ : m₀ ≤ k) (T : H →L[ℝ] H) (hT_sa : IsSelfAdjoint T)
    (φ : Fin m₀ → H) (hφ : Orthonormal ℝ φ) (lam : Fin m₀ → ℝ)
    (hlam_eig : ∀ i, T (φ i) = lam i • φ i)
    (Λ : ℝ) (hΛ_nonneg : 0 ≤ Λ) (hlam_gap : ∀ i, Λ < lam i)
    (h_orth_le : ∀ y ∈ (Submodule.span ℝ (Set.range φ))ᗮ, ⟪y, T y⟫_ℝ ≤ Λ * ‖y‖ ^ 2)
    (hm₀Λ : m₀ = k ∨ Λ = 0) (f : Fin k → H) :
    -(∑ i : Fin m₀, lam i ^ 2) ≤ opLoraObj (T : H →ₗ[ℝ] H) f := by
  obtain ⟨m, hm, u, μ, hu_orth, _, hμ_nonneg, hu_eig, hf_exp, _⟩ := exists_diag_span f
  obtain ⟨hid, hB1, hB2, hB3, hB4, _, _⟩ := lora_spectral_gap_telescope T hT_sa φ hφ lam
    hlam_eig Λ hΛ_nonneg hlam_gap h_orth_le f u μ hu_orth hμ_nonneg hu_eig hf_exp
  have htail : 0 ≤ Λ ^ 2 * ((m₀ : ℝ) - m) := by
    rcases hm₀Λ with rfl | rfl
    · exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr hm))
    · simp
  have h0 : 0 ≤ (∑ i : Fin m₀, lam i ^ 2) + opLoraObj (T : H →ₗ[ℝ] H) f := by
    rw [hid]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (Finset.sum_nonneg (s := Finset.univ) fun a _ ↦ hB1 a)
      (Finset.sum_nonneg (s := Finset.univ) fun a _ ↦ hB2 a))
      (Finset.sum_nonneg (s := Finset.univ) fun a _ ↦ hB3 a))
      (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ hB4 i)) htail
  linarith

/-- On the scaled eigenbasis tuple `f i = √(lam i) • φ i` (padded by `0` for `i ≥ m₀`),
`opLoraObj` achieves `-(∑ i : Fin m₀, lam i ^ 2)`. -/
theorem opLoraObj_spectralGap_apply_eigenbasis {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {m₀ k : ℕ} (hm₀ : m₀ ≤ k) (T : H →ₗ[ℝ] H) (φ : Fin m₀ → H)
    (hφ : Orthonormal ℝ φ) (lam : Fin m₀ → ℝ) (hlam_nonneg : ∀ i, 0 ≤ lam i)
    (hlam_eig : ∀ i, T (φ i) = lam i • φ i) :
    opLoraObj T (fun i : Fin k ↦
      if h : (i : ℕ) < m₀ then Real.sqrt (lam ⟨i, h⟩) • φ ⟨i, h⟩ else 0) =
      -(∑ i : Fin m₀, lam i ^ 2) := by
  classical
  let f : Fin k → H := fun i ↦
    if h : (i : ℕ) < m₀ then Real.sqrt (lam ⟨i, h⟩) • φ ⟨i, h⟩ else 0
  have hsum_cast : ∀ g : Fin m₀ → ℝ,
      ∑ i : Fin k, (if h : (i : ℕ) < m₀ then g ⟨i, h⟩ else 0) = ∑ j : Fin m₀, g j := by
    intro g
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm₀
    rw [Fin.sum_univ_add]
    have hleft : ∑ j : Fin m₀, (if h : ((Fin.castAdd d j : Fin (m₀ + d)) : ℕ) < m₀ then
        g ⟨(Fin.castAdd d j : ℕ), h⟩ else 0) = ∑ j : Fin m₀, g j :=
      Finset.sum_congr rfl fun j _ ↦ by simp [Fin.val_castAdd]
    have hright : ∑ j : Fin d, (if h : ((Fin.natAdd m₀ j : Fin (m₀ + d)) : ℕ) < m₀ then
        g ⟨(Fin.natAdd m₀ j : ℕ), h⟩ else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [Fin.val_natAdd]
    rw [hleft, hright, add_zero]
  have hM : secondMoment f f = Matrix.diagonal (fun i : Fin k ↦
      if h : (i : ℕ) < m₀ then lam ⟨i, h⟩ else 0) := by
    ext i j
    simp only [secondMoment_apply, Matrix.diagonal_apply, f]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      split_ifs with hi
      · rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          hφ.norm_eq_one _, mul_one, Real.sq_sqrt (hlam_nonneg _)]
      · simp
    · simp only [hij, ↓reduceIte]
      split_ifs with hi hj
      · have hne : (⟨i, hi⟩ : Fin m₀) ≠ ⟨j, hj⟩ :=
          fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h))
        simp [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp hφ, hne]
      all_goals simp
  have hN : secondMoment f (T ∘ f) = Matrix.diagonal (fun i : Fin k ↦
      if h : (i : ℕ) < m₀ then lam ⟨i, h⟩ ^ 2 else 0) := by
    ext i j
    simp only [secondMoment_apply, Function.comp_apply, Matrix.diagonal_apply, f]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      split_ifs with hi
      · rw [map_smul, hlam_eig, smul_smul, inner_smul_left, inner_smul_right, starRingEnd_apply,
          star_trivial, real_inner_self_eq_norm_sq, hφ.norm_eq_one _, one_pow, mul_one,
          ← mul_assoc, Real.mul_self_sqrt (hlam_nonneg _), sq]
      · simp
    · simp only [hij, ↓reduceIte]
      split_ifs with hi hj
      · have hne : (⟨i, hi⟩ : Fin m₀) ≠ ⟨j, hj⟩ :=
          fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h))
        simp [map_smul, hlam_eig, inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp hφ, hne]
      all_goals simp
  change opLoraObj T f = -(∑ i : Fin m₀, lam i ^ 2)
  rw [opLoraObj_def, hM, hN, Matrix.trace_diagonal, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal]
  have hsq : ∑ i : Fin k, (if h : (i : ℕ) < m₀ then lam ⟨i, h⟩ else 0) *
      (if h : (i : ℕ) < m₀ then lam ⟨i, h⟩ else 0) =
      ∑ i : Fin k, (if h : (i : ℕ) < m₀ then lam ⟨i, h⟩ ^ 2 else 0) :=
    Finset.sum_congr rfl fun i _ ↦ by by_cases h : (i : ℕ) < m₀ <;> simp [h, sq]
  rw [hsq, hsum_cast (fun j ↦ lam j ^ 2)]
  ring

private lemma span_eq_of_proj_eq_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {m₀ k m : ℕ} (hm_eq : m = m₀)
    (f : Fin k → H) (φ : Fin m₀ → H) (hφ : Orthonormal ℝ φ)
    (u : Fin m → H) (hu_orth : Orthonormal ℝ u) (hu_mem : ∀ a, u a ∈ Submodule.span ℝ (Set.range f))
    (hf_exp : ∀ i : Fin k, f i = ∑ a : Fin m, ⟪u a, f i⟫_ℝ • u a)
    (hs_col_eq : ∀ i : Fin m₀, ∑ a : Fin m, ⟪φ i, u a⟫_ℝ ^ 2 = 1) :
    Submodule.span ℝ (Set.range f) = Submodule.span ℝ (Set.range φ) := by
  have hφ_mem : ∀ i : Fin m₀, φ i ∈ Submodule.span ℝ (Set.range f) := fun i ↦ by
    have hsum_eq : ∑ a : Fin m, ⟪u a, φ i⟫_ℝ ^ 2 = 1 := by
      have hcomm : ∀ a : Fin m, ⟪u a, φ i⟫_ℝ ^ 2 = ⟪φ i, u a⟫_ℝ ^ 2 := fun a ↦ by
        rw [real_inner_comm]
      simp_rw [hcomm, hs_col_eq i]
    have h_norm_zero : ‖φ i - ∑ a : Fin m, ⟪u a, φ i⟫_ℝ • u a‖ ^ 2 = 0 := by
      have hcross : ⟪φ i, ∑ a : Fin m, ⟪u a, φ i⟫_ℝ • u a⟫_ℝ = 1 := by
        rw [inner_sum, ← hsum_eq]
        exact Finset.sum_congr rfl fun a _ ↦ by rw [inner_smul_right, real_inner_comm, sq]
      have hnorm_sum : ‖∑ a : Fin m, ⟪u a, φ i⟫_ℝ • u a‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, sum_inner, ← hsum_eq]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [inner_smul_left, starRingEnd_apply, star_trivial, inner_sum]
        simp [inner_smul_right, orthonormal_iff_ite.mp hu_orth a, sq]
      rw [norm_sub_sq_real, hcross, hnorm_sum, hφ.norm_eq_one i]
      ring
    rw [sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h_norm_zero))]
    exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (hu_mem a)
  have h_le : Submodule.span ℝ (Set.range φ) ≤ Submodule.span ℝ (Set.range f) :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hφ_mem)
  have hfin : FiniteDimensional ℝ (Submodule.span ℝ (Set.range f)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
  have h_span_u : Submodule.span ℝ (Set.range f) = Submodule.span ℝ (Set.range u) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.range_subset_iff.mpr hu_mem))
    refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ ?_)
    rw [hf_exp i]
    exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have hm_eq' : Module.finrank ℝ (Submodule.span ℝ (Set.range f)) = m := by
    rw [h_span_u, finrank_span_eq_card hu_orth.linearIndependent, Fintype.card_fin]
  have hcard : Module.finrank ℝ (Submodule.span ℝ (Set.range φ)) = m₀ := by
    rw [finrank_span_eq_card hφ.linearIndependent, Fintype.card_fin]
  refine (Submodule.eq_of_le_of_finrank_le h_le ?_).symm
  omega

private lemma five_add_eq_zero {a b c d e : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (h : a + b + c + d + e = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 :=
  ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Characterization of global minimizers of `opLoraObj` under a spectral gap: for `m₀ ≤ k`,
`0 ≤ Λ < lam i`, `m₀ = k ∨ Λ = 0`, `opLoraObj T f = -(∑ i, lam i ^ 2)` iff
`∑ i, rankOne ℝ (f i) (f i) = ∑ i, lam i • rankOne ℝ (φ i) (φ i)`. -/
theorem opLoraObj_spectralGap_eq_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {m₀ k : ℕ} (_hm₀ : m₀ ≤ k) (T : H →L[ℝ] H) (hT_sa : IsSelfAdjoint T)
    (φ : Fin m₀ → H) (hφ : Orthonormal ℝ φ) (lam : Fin m₀ → ℝ)
    (hlam_eig : ∀ i, T (φ i) = lam i • φ i)
    (Λ : ℝ) (hΛ_nonneg : 0 ≤ Λ) (hlam_gap : ∀ i, Λ < lam i)
    (h_orth_le : ∀ y ∈ (Submodule.span ℝ (Set.range φ))ᗮ, ⟪y, T y⟫_ℝ ≤ Λ * ‖y‖ ^ 2)
    (hm₀Λ : m₀ = k ∨ Λ = 0) (f : Fin k → H) :
    opLoraObj (T : H →ₗ[ℝ] H) f = -(∑ i : Fin m₀, lam i ^ 2) ↔
      ∑ i : Fin k, InnerProductSpace.rankOne ℝ (f i) (f i) =
        ∑ i : Fin m₀, lam i • InnerProductSpace.rankOne ℝ (φ i) (φ i) := by
  classical
  let F : H →L[ℝ] H := ∑ i : Fin k, InnerProductSpace.rankOne ℝ (f i) (f i)
  let Tφ : H →L[ℝ] H := ∑ i : Fin m₀, lam i • InnerProductSpace.rankOne ℝ (φ i) (φ i)
  constructor
  · intro heq
    obtain ⟨m, hm, u, μ, hu_orth, hu_mem, hμ_nonneg, hu_eig, hf_exp, hw_exp⟩ :=
      exists_diag_span f
    have hμ_pos : ∀ a : Fin m, 0 < μ a := eig_span_mu_pos f u μ hu_orth hu_mem hu_eig
    obtain ⟨hid, hB1, hB2, hB3, hB4, hs_le, hr_nonneg⟩ := lora_spectral_gap_telescope T hT_sa φ
      hφ lam hlam_eig Λ hΛ_nonneg hlam_gap h_orth_le f u μ hu_orth hμ_nonneg hu_eig hf_exp
    let t : Fin m → ℝ := fun a ↦ ⟪u a, T (u a)⟫_ℝ
    let c : Fin m → Fin m₀ → ℝ := fun a i ↦ ⟪φ i, u a⟫_ℝ ^ 2
    let s : Fin m → ℝ := fun a ↦ ∑ i : Fin m₀, c a i
    let r : Fin m → ℝ := fun a ↦ ∑ i : Fin m₀, lam i * c a i + Λ * (1 - s a)
    have htail : 0 ≤ Λ ^ 2 * ((m₀ : ℝ) - m) := by
      rcases hm₀Λ with rfl | rfl
      · exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr hm))
      · simp
    obtain ⟨hsum1, hsum2, hsum3, hsum4, htail_zero⟩ := five_add_eq_zero
      (Finset.sum_nonneg (s := Finset.univ) fun a _ ↦ hB1 a)
      (Finset.sum_nonneg (s := Finset.univ) fun a _ ↦ hB2 a)
      (Finset.sum_nonneg (s := Finset.univ) fun a _ ↦ hB3 a)
      (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ hB4 i)
      htail (by linarith [hid])
    have ht_eq_μ : ∀ a : Fin m, t a = μ a := fun a ↦ by
      have ha0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hB1 b).mp hsum1 a (Finset.mem_univ a)
      have hpos2 : 0 ≤ 2 * μ a * (max (t a) 0 - t a) :=
        mul_nonneg (mul_nonneg (by norm_num) (hμ_nonneg a)) (sub_nonneg.mpr (le_max_left _ _))
      have hmax_eq : max (t a) 0 = μ a := by
        have hsq0 : (μ a - max (t a) 0) ^ 2 = 0 := by linarith [sq_nonneg (μ a - max (t a) 0)]
        linarith [sq_eq_zero_iff.mp hsq0]
      have hmax_pos : 0 < max (t a) 0 := hmax_eq ▸ hμ_pos a
      have ht_nonneg : 0 ≤ t a := by
        by_contra hlt
        rw [max_eq_right (not_le.mp hlt).le] at hmax_pos
        exact lt_irrefl 0 hmax_pos
      rwa [max_eq_left ht_nonneg] at hmax_eq
    have hr_eq_μ : ∀ a : Fin m, r a = μ a := fun a ↦ by
      have ha0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hB2 b).mp hsum2 a (Finset.mem_univ a)
      have hmax_eq : r a = max (t a) 0 := by
        nlinarith [hr_nonneg a, le_max_right (t a) 0, sub_nonneg.mp (hB2 a)]
      rw [hmax_eq, ht_eq_μ a, max_eq_left (hμ_pos a).le]
    have hjensen_eq : ∀ a : Fin m,
        r a ^ 2 = ∑ i : Fin m₀, lam i ^ 2 * c a i + Λ ^ 2 * (1 - s a) := fun a ↦ by
      have ha0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hB3 b).mp hsum3 a (Finset.mem_univ a)
      linarith
    have hs_col_eq : ∀ i : Fin m₀, ∑ a : Fin m, c a i = 1 := fun i ↦ by
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hB4 j).mp hsum4 i (Finset.mem_univ i)
      rcases mul_eq_zero.mp hi0 with hgap0 | hs0
      · have hlam_pos : 0 < lam i := lt_of_le_of_lt hΛ_nonneg (hlam_gap i)
        have hlt : Λ ^ 2 < lam i ^ 2 := by nlinarith [hlam_gap i]
        linarith
      · linarith
    have hs_eq_one : ∀ a : Fin m, s a = 1 := by
      have hsum_s : ∑ a : Fin m, s a = m₀ := by rw [Finset.sum_comm]; simp [hs_col_eq]
      rcases hm₀Λ with rfl | rfl
      · have hm_eq_m₀ : (m : ℝ) = m₀ := by
          rcases eq_or_ne Λ 0 with rfl | hΛne
          · have hm_le : (m : ℝ) ≤ m₀ := by exact_mod_cast hm
            have hsum_le_m : ∑ a : Fin m, s a ≤ m :=
              (Finset.sum_le_sum fun a _ ↦ hs_le a).trans (by simp)
            linarith
          · by_contra hne
            have hdiff0 : (m₀ : ℝ) - m = 0 :=
              (mul_eq_zero.mp htail_zero).resolve_left (sq_pos_of_ne_zero hΛne).ne'
            exact hne (by linarith)
        have hsum_1_sub_s : ∑ a : Fin m, (1 - s a) = 0 := by
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one, hsum_s]
          linarith
        intro a
        have ha0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
          sub_nonneg.mpr (hs_le b)).mp hsum_1_sub_s a (Finset.mem_univ a)
        linarith
      · intro a
        have hid_var := quad_convex_variance_identity lam (c a) 0
        have heq0 := hjensen_eq a
        have hr_pos : 0 < r a := hr_eq_μ a ▸ hμ_pos a
        have h1 : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin m₀, ∑ j : Fin m₀,
            c a i * c a j * (lam i - lam j) ^ 2 :=
          mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
            mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
        have h2 : 0 ≤ (1 - s a) * ∑ i : Fin m₀, c a i * (lam i - 0) ^ 2 :=
          mul_nonneg (sub_nonneg.mpr (hs_le a))
            (Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
        have hprod0 : (1 - s a) * ∑ i : Fin m₀, c a i * (lam i - 0) ^ 2 = 0 := by linarith
        rcases mul_eq_zero.mp hprod0 with h1s | hsum_c
        · linarith
        · exfalso
          have hci : ∀ i : Fin m₀, c a i = 0 := fun i ↦ by
            have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
              mul_nonneg (sq_nonneg _) (sq_nonneg _)).mp hsum_c i (Finset.mem_univ i)
            rcases mul_eq_zero.mp hi with hc0 | hlam0
            · exact hc0
            · nlinarith [hlam_gap i, sq_eq_zero_iff.mp hlam0]
          have hr0 : r a = 0 := by simp [r, hci]
          linarith
    have hm_eq_m₀ : m = m₀ := by
      have hsum_cast : (m : ℝ) = m₀ := calc
        (m : ℝ) = ∑ _a : Fin m, (1 : ℝ) := by simp
        _ = ∑ a : Fin m, s a := Finset.sum_congr rfl fun a _ ↦ (hs_eq_one a).symm
        _ = ∑ i : Fin m₀, ∑ a : Fin m, c a i := Finset.sum_comm
        _ = m₀ := by simp [hs_col_eq]
      exact_mod_cast hsum_cast
    have h_span_eq := span_eq_of_proj_eq_one hm_eq_m₀ f φ hφ u hu_orth hu_mem hf_exp hs_col_eq
    have hu_exp : ∀ a : Fin m, u a = ∑ i : Fin m₀, ⟪φ i, u a⟫_ℝ • φ i := fun a ↦
      span_mem_eq_sum_inner hφ (h_span_eq ▸ hu_mem a)
    have hTua_eq : ∀ a : Fin m, T (u a) = μ a • u a := fun a ↦ by
      have hnorm0 : ‖T (u a) - μ a • u a‖ ^ 2 = 0 := by
        have hdiff : T (u a) - μ a • u a =
            ∑ i : Fin m₀, ((lam i - μ a) * ⟪φ i, u a⟫_ℝ) • φ i := by
          conv_lhs => rw [hu_exp a]
          simp only [map_sum, map_smul, hlam_eig, smul_smul, Finset.smul_sum,
            ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [← sub_smul]; congr 1; ring
        rw [hdiff, ← real_inner_self_eq_norm_sq, sum_inner]
        have hsum_diag : ∑ i : Fin m₀, ⟪((lam i - μ a) * ⟪φ i, u a⟫_ℝ) • φ i,
            ∑ j : Fin m₀, ((lam j - μ a) * ⟪φ j, u a⟫_ℝ) • φ j⟫_ℝ =
            ∑ i : Fin m₀, (lam i - μ a) ^ 2 * c a i :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [inner_smul_left, starRingEnd_apply, star_trivial, inner_sum]
            simp [inner_smul_right, orthonormal_iff_ite.mp hφ i, c]; ring
        have hr_a : ∑ i : Fin m₀, lam i * c a i = μ a := by
          have hr' := hr_eq_μ a; dsimp only [r] at hr'
          rw [hs_eq_one a, sub_self, mul_zero, add_zero] at hr'; exact hr'
        have hr2_a : ∑ i : Fin m₀, lam i ^ 2 * c a i = μ a ^ 2 := by
          have hj' := hjensen_eq a
          rw [hs_eq_one a, sub_self, mul_zero, add_zero, hr_eq_μ a] at hj'; exact hj'.symm
        have hexp : ∀ i : Fin m₀, (lam i - μ a) ^ 2 * c a i =
            lam i ^ 2 * c a i - 2 * μ a * (lam i * c a i) + μ a ^ 2 * c a i := fun i ↦ by ring
        rw [hsum_diag]
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          hr2_a, hr_a, show ∑ i : Fin m₀, c a i = s a from rfl, hs_eq_one a]
        ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
    ext x
    let x_par : H := ∑ a : Fin m, ⟪u a, x⟫_ℝ • u a
    let x_perp : H := x - x_par
    have hx_par_mem : x_par ∈ Submodule.span ℝ (Set.range f) :=
      Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (hu_mem a)
    have hx_perp_orth : x_perp ∈ (Submodule.span ℝ (Set.range f))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      rw [hw_exp w hw, sum_inner]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [inner_smul_left, starRingEnd_apply, star_trivial]
      have hua : ⟪u a, x_perp⟫_ℝ = 0 := by
        simp [x_perp, x_par, inner_sub_right, inner_sum, inner_smul_right,
          orthonormal_iff_ite.mp hu_orth a]
      rw [hua, mul_zero]
    have hx_split : x = x_par + x_perp := by simp [x_perp]
    have hFx_par : F x_par = T x_par := by
      simp only [x_par, map_sum, map_smul]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [hu_eig a, hTua_eq a]
    have hFx_perp : F x_perp = 0 := by
      simp only [F, sum_apply, InnerProductSpace.rankOne_apply]
      exact Finset.sum_eq_zero fun i _ ↦ by
        simp [Submodule.inner_right_of_mem_orthogonal
          (Submodule.subset_span (Set.mem_range_self i)) hx_perp_orth]
    have hTφx_par : Tφ x_par = T x_par := by
      have h_exp := span_mem_eq_sum_inner hφ (h_span_eq ▸ hx_par_mem)
      have hTφ_phi : ∀ j : Fin m₀, Tφ (φ j) = T (φ j) := fun j ↦ by
        rw [hlam_eig j]
        simp [Tφ, InnerProductSpace.rankOne_apply, orthonormal_iff_ite.mp hφ]
      conv_lhs => rw [h_exp]
      conv_rhs => rw [h_exp]
      simp only [map_sum, map_smul, hTφ_phi]
    have hTφx_perp : Tφ x_perp = 0 := by
      have hx_perp_phi : x_perp ∈ (Submodule.span ℝ (Set.range φ))ᗮ := h_span_eq ▸ hx_perp_orth
      simp only [Tφ, sum_apply, smul_apply, InnerProductSpace.rankOne_apply]
      exact Finset.sum_eq_zero fun i _ ↦ by
        simp [Submodule.inner_right_of_mem_orthogonal
          (Submodule.subset_span (Set.mem_range_self i)) hx_perp_phi]
    calc
      F x = F (x_par + x_perp) := by rw [← hx_split]
      _ = F x_par + F x_perp := map_add F x_par x_perp
      _ = T x_par := by rw [hFx_par, hFx_perp, add_zero]
      _ = Tφ x_par + Tφ x_perp := by rw [hTφx_par, hTφx_perp, add_zero]
      _ = Tφ (x_par + x_perp) := (map_add Tφ x_par x_perp).symm
      _ = Tφ x := by rw [← hx_split]
  · intro hF_eq
    have hF_eig : ∀ j : Fin m₀, F (φ j) = lam j • φ j := fun j ↦ by
      rw [show F = Tφ from hF_eq]
      simp [Tφ, InnerProductSpace.rankOne_apply, orthonormal_iff_ite.mp hφ]
    have hf_exp : ∀ i : Fin k, f i = ∑ j : Fin m₀, ⟪φ j, f i⟫_ℝ • φ j := fun i ↦ by
      set x_par : H := ∑ j : Fin m₀, ⟪φ j, f i⟫_ℝ • φ j
      set y : H := f i - x_par
      have hy_orth : y ∈ (Submodule.span ℝ (Set.range φ))ᗮ := sub_fourier_mem_orthogonal hφ (f i)
      have hPy : Tφ y = 0 := by
        simp only [Tφ, sum_apply, smul_apply, InnerProductSpace.rankOne_apply]
        exact Finset.sum_eq_zero fun j _ ↦ by
          simp [Submodule.inner_right_of_mem_orthogonal
            (Submodule.subset_span (Set.mem_range_self j)) hy_orth]
      have hsum_sq : ∑ l : Fin k, ⟪f l, y⟫_ℝ ^ 2 = 0 := by
        have h_inner : ⟪y, F y⟫_ℝ = ∑ l : Fin k, ⟪f l, y⟫_ℝ ^ 2 := by
          simp only [F, sum_apply, InnerProductSpace.rankOne_apply, inner_sum,
            inner_smul_right, real_inner_comm y (f _), sq]
        rw [show F = Tφ from hF_eq, hPy, inner_zero_right] at h_inner
        exact h_inner.symm
      have hfi_y : ⟪f i, y⟫_ℝ = 0 := sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ sq_nonneg (⟪f l, y⟫_ℝ)).mp
          hsum_sq i (Finset.mem_univ i))
      have hx_par_mem : x_par ∈ Submodule.span ℝ (Set.range φ) :=
        Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      have hyy : ⟪y, y⟫_ℝ = 0 := by
        rw [show y = f i - x_par from rfl, inner_sub_left, hfi_y,
          Submodule.inner_right_of_mem_orthogonal hx_par_mem hy_orth, sub_zero]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hyy)
    have hF_apply : ∀ b : Fin m₀, (∑ i : Fin k, ⟪f i, φ b⟫_ℝ • f i) = lam b • φ b := fun b ↦ by
      simpa [F, sum_apply, InnerProductSpace.rankOne_apply] using hF_eig b
    have htr1 : (secondMoment f ((T : H →ₗ[ℝ] H) ∘ f)).trace = ∑ i : Fin m₀, lam i ^ 2 := by
      have h0 := pow_secondMoment_mul_trace f ((T : H →ₗ[ℝ] H) ∘ f) 0
      simp only [pow_zero, one_mul, one_apply_eq_self, Function.comp_apply] at h0
      change (secondMoment f ((T : H →ₗ[ℝ] H) ∘ f)).trace = _
      rw [h0]
      change ∑ i : Fin k, ⟪f i, T (f i)⟫_ℝ = ∑ i : Fin m₀, lam i ^ 2
      rw [sum_inner_apply_self_eq_eigen f φ lam hφ hF_apply hf_exp T]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [hlam_eig i, inner_smul_right, real_inner_self_eq_norm_sq, hφ.norm_eq_one i,
          one_pow, mul_one, sq]
    have htr2 : (secondMoment f f * secondMoment f f).trace = ∑ i : Fin m₀, lam i ^ 2 := by
      have h1 := pow_secondMoment_mul_trace f f 1
      simp only [pow_one] at h1
      have hcomm : ∑ x : Fin k, ⟪F (f x), f x⟫_ℝ = ∑ x : Fin k, ⟪f x, F (f x)⟫_ℝ :=
        Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _
      rw [h1, show (∑ x : Fin k, ⟪(∑ i : Fin k, InnerProductSpace.rankOne ℝ (f i) (f i)) (f x),
          f x⟫_ℝ) = ∑ x : Fin k, ⟪f x, F (f x)⟫_ℝ from hcomm,
        sum_inner_apply_self_eq_eigen f φ lam hφ hF_apply hf_exp F]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [hF_eig i, inner_smul_right, real_inner_self_eq_norm_sq, hφ.norm_eq_one i,
          one_pow, mul_one, sq]
    rw [opLoraObj_def, htr1, htr2]
    ring

private lemma lp_single_orthonormal (k : ℕ) :
    Orthonormal ℝ (fun i : Fin k ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 (i : ℕ) (1 : ℝ)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [lp.inner_single_left, lp.coeFn_single]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
    simp [hij, Pi.single_eq_of_ne hne]

private lemma lp_shifted_rankOne_isSelfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {m₀ : ℕ} (a b : ℝ) (φ : Fin m₀ → H) :
    IsSelfAdjoint (a • ContinuousLinearMap.id ℝ H +
      b • ∑ i : Fin m₀, InnerProductSpace.rankOne ℝ (φ i) (φ i)) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪(a • ContinuousLinearMap.id ℝ H +
      b • ∑ i : Fin m₀, InnerProductSpace.rankOne ℝ (φ i) (φ i)) x, y⟫_ℝ =
    ⟪x, (a • ContinuousLinearMap.id ℝ H +
      b • ∑ i : Fin m₀, InnerProductSpace.rankOne ℝ (φ i) (φ i)) y⟫_ℝ
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, sum_apply,
    InnerProductSpace.rankOne_apply, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, starRingEnd_apply, star_trivial, sum_inner, inner_sum]
  refine congrArg₂ (· + ·) (by ring) (congrArg (b * ·) (Finset.sum_congr rfl fun i _ ↦ ?_))
  rw [real_inner_comm (φ i) x, mul_comm]

private lemma lp_shifted_proj_props {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {m₀ : ℕ} (a b : ℝ) (φ : Fin m₀ → H) (hφ : Orthonormal ℝ φ) :
    let T : H →L[ℝ] H := a • ContinuousLinearMap.id ℝ H +
      b • ∑ i : Fin m₀, InnerProductSpace.rankOne ℝ (φ i) (φ i)
    IsSelfAdjoint T ∧
    (∀ x : H, T x = a • x + b • ∑ i : Fin m₀, ⟪φ i, x⟫_ℝ • φ i) ∧
    (∀ i : Fin m₀, T (φ i) = (a + b) • φ i) ∧
    (∀ y ∈ (Submodule.span ℝ (Set.range φ))ᗮ, T y = a • y) := by
  intro T
  have hT_sa : IsSelfAdjoint T := lp_shifted_rankOne_isSelfAdjoint a b φ
  have hT_apply : ∀ x : H, T x = a • x + b • ∑ i : Fin m₀, ⟪φ i, x⟫_ℝ • φ i := fun x ↦ by
    simp [T, InnerProductSpace.rankOne_apply]
  refine ⟨hT_sa, hT_apply, fun i ↦ ?_, fun y hy ↦ ?_⟩
  · rw [hT_apply (φ i)]
    have hsum : ∑ j : Fin m₀, ⟪φ j, φ i⟫_ℝ • φ j = φ i := by simp [orthonormal_iff_ite.mp hφ]
    rw [hsum, add_smul]
  · rw [hT_apply y]
    have h0 : ∑ i : Fin m₀, ⟪φ i, y⟫_ℝ • φ i = 0 := Finset.sum_eq_zero fun i _ ↦ by
      simp [Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_range_self i)) hy]
    rw [h0, smul_zero, add_zero]

/-- Non-vacuity witness on `ℓ²(ℕ, ℝ)` showing that for every `1 ≤ k`, there exist a bounded
self-adjoint PSD operator `T` with spectral gap above `Λ ≥ 0` and optimal tuples `f_omm`,
`f_lora` whose rank-one approximations differ (`∑ rankOne φ φ ≠ ∑ lam_i • rankOne φ φ`). -/
theorem exists_infDim_operator_lora_witness {k : ℕ} (hk : 1 ≤ k) :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
    ∃ (T : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (φ : Fin k → lp (fun _ : ℕ ↦ ℝ) 2) (lam : Fin k → ℝ) (Λ : ℝ)
      (f_omm f_lora : Fin k → lp (fun _ : ℕ ↦ ℝ) 2),
      IsSelfAdjoint T ∧
      (∀ x : lp (fun _ : ℕ ↦ ℝ) 2, 0 ≤ ⟪x, T x⟫_ℝ) ∧
      Orthonormal ℝ φ ∧
      (∀ i : Fin k, T (φ i) = lam i • φ i) ∧
      0 ≤ Λ ∧
      (∀ i : Fin k, Λ < lam i) ∧
      (∀ y ∈ (Submodule.span ℝ (Set.range φ))ᗮ, ⟪y, T y⟫_ℝ ≤ Λ * ‖y‖ ^ 2) ∧
      (∀ p : ℕ, 1 ≤ p →
        opOmmObj (T : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) p f_omm =
          -(∑ i : Fin k, lam i)) ∧
      opLoraObj (T : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) f_lora =
        -(∑ i : Fin k, lam i ^ 2) ∧
      (∑ i : Fin k, InnerProductSpace.rankOne ℝ (f_omm i) (f_omm i) ≠
        ∑ i : Fin k, InnerProductSpace.rankOne ℝ (f_lora i) (f_lora i)) := by
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  let φ : Fin k → H := fun i ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 (i : ℕ) (1 : ℝ)
  let T : H →L[ℝ] H := (1 : ℝ) • ContinuousLinearMap.id ℝ H +
    (1 : ℝ) • ∑ i : Fin k, InnerProductSpace.rankOne ℝ (φ i) (φ i)
  let lam : Fin k → ℝ := fun _ ↦ 2
  let Λ : ℝ := 1
  let f_lora : Fin k → H := fun i ↦ Real.sqrt (lam i) • φ i
  have hφ : Orthonormal ℝ φ := lp_single_orthonormal k
  obtain ⟨hT_sa, hT_apply, hT_eig, hT_orth⟩ := lp_shifted_proj_props (1 : ℝ) 1 φ hφ
  have hT_pos : ∀ x : H, 0 ≤ ⟪x, T x⟫_ℝ := fun x ↦ by
    rw [hT_apply x, one_smul, one_smul, inner_add_right, inner_sum]
    refine add_nonneg real_inner_self_nonneg (Finset.sum_nonneg fun i _ ↦ ?_)
    rw [inner_smul_right, real_inner_comm x (φ i), ← sq]; exact sq_nonneg _
  have hlam_eig : ∀ i : Fin k, T (φ i) = lam i • φ i := fun i ↦ by
    dsimp only [lam]; rw [hT_eig i]; norm_num
  have h_orth_le : ∀ y ∈ (Submodule.span ℝ (Set.range φ))ᗮ, ⟪y, T y⟫_ℝ ≤ Λ * ‖y‖ ^ 2 :=
    fun y hy ↦ by rw [hT_orth y hy, one_smul, real_inner_self_eq_norm_sq]; simp [Λ]
  have homm : ∀ p : ℕ, 1 ≤ p → opOmmObj (T : H →ₗ[ℝ] H) p φ = -(∑ i : Fin k, lam i) :=
    fun _ hp ↦ opOmmObj_spectralGap_apply_eigenbasis (T : H →ₗ[ℝ] H) φ hφ lam hlam_eig hp
  have hlora : opLoraObj (T : H →ₗ[ℝ] H) f_lora = -(∑ i : Fin k, lam i ^ 2) := by
    simpa [f_lora] using opLoraObj_spectralGap_apply_eigenbasis le_rfl (T : H →ₗ[ℝ] H) φ hφ lam
      (fun _ ↦ by norm_num [lam]) hlam_eig
  have hne : ∑ i : Fin k, InnerProductSpace.rankOne ℝ (φ i) (φ i) ≠
      ∑ i : Fin k, InnerProductSpace.rankOne ℝ (f_lora i) (f_lora i) := by
    intro heq
    let i0 : Fin k := ⟨0, hk⟩
    have hL : (∑ i : Fin k, InnerProductSpace.rankOne ℝ (φ i) (φ i)) (φ i0) = φ i0 := by
      simp [sum_apply, InnerProductSpace.rankOne_apply, orthonormal_iff_ite.mp hφ]
    have hR : (∑ i : Fin k, InnerProductSpace.rankOne ℝ (f_lora i) (f_lora i)) (φ i0) =
        (2 : ℝ) • φ i0 := by
      simp only [sum_apply, InnerProductSpace.rankOne_apply, f_lora, lam]
      simp [inner_smul_left, orthonormal_iff_ite.mp hφ, smul_smul,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have heig : φ i0 = (2 : ℝ) • φ i0 := hL.symm.trans ((congrArg (· (φ i0)) heq).trans hR)
    have hinner := congrArg (⟪φ i0, ·⟫_ℝ) heig
    rw [inner_smul_right, real_inner_self_eq_norm_sq, hφ.norm_eq_one i0, one_pow, mul_one]
      at hinner
    norm_num at hinner
  exact ⟨lp_nat_real_not_finiteDimensional, T, φ, lam, Λ, φ, f_lora, hT_sa, hT_pos, hφ,
    hlam_eig, by norm_num [Λ], fun _ ↦ by norm_num [Λ, lam], h_orth_le, homm, hlora, hne⟩

/-- Non-vacuity witness on `ℓ²(ℕ, ℝ)` for the non-PSD regime `m₀ ≤ k`, `Λ = 0` of
`opLoraObj_spectralGap_ge` and `opLoraObj_spectralGap_eq_iff`, using `T = -I + 3 P_φ` with `m₀`
positive eigenvalues `2` and infinitely many negative eigenvalues `-1` on `(span φ)ᗮ`. -/
theorem exists_infDim_nonPSD_lora_witness {m₀ k : ℕ} (hm₀ : m₀ ≤ k) :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
    ∃ (T : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (φ : Fin m₀ → lp (fun _ : ℕ ↦ ℝ) 2) (lam : Fin m₀ → ℝ)
      (f_lora : Fin k → lp (fun _ : ℕ ↦ ℝ) 2),
      IsSelfAdjoint T ∧
      Orthonormal ℝ φ ∧
      (∀ i : Fin m₀, T (φ i) = lam i • φ i) ∧
      (∀ i : Fin m₀, 0 < lam i) ∧
      (∀ y ∈ (Submodule.span ℝ (Set.range φ))ᗮ, ⟪y, T y⟫_ℝ ≤ 0 * ‖y‖ ^ 2) ∧
      opLoraObj (T : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) f_lora =
        -(∑ i : Fin m₀, lam i ^ 2) := by
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  let φ : Fin m₀ → H := fun i ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 (i : ℕ) (1 : ℝ)
  let T : H →L[ℝ] H := (-1 : ℝ) • ContinuousLinearMap.id ℝ H +
    (3 : ℝ) • ∑ i : Fin m₀, InnerProductSpace.rankOne ℝ (φ i) (φ i)
  let lam : Fin m₀ → ℝ := fun _ ↦ 2
  let f_lora : Fin k → H := fun i ↦
    if h : (i : ℕ) < m₀ then Real.sqrt (lam ⟨i, h⟩) • φ ⟨i, h⟩ else 0
  have hφ : Orthonormal ℝ φ := lp_single_orthonormal m₀
  obtain ⟨hT_sa, _, hT_eig, hT_orth⟩ := lp_shifted_proj_props (-1 : ℝ) 3 φ hφ
  have hlam_eig : ∀ i : Fin m₀, T (φ i) = lam i • φ i := fun i ↦ by
    dsimp only [lam]; rw [hT_eig i]; norm_num
  have h_orth_le : ∀ y ∈ (Submodule.span ℝ (Set.range φ))ᗮ, ⟪y, T y⟫_ℝ ≤ 0 * ‖y‖ ^ 2 :=
    fun y hy ↦ by
      rw [hT_orth y hy, inner_smul_right, neg_mul, one_mul, zero_mul, neg_nonpos]
      exact real_inner_self_nonneg
  exact ⟨lp_nat_real_not_finiteDimensional, T, φ, lam, f_lora, hT_sa, hφ, hlam_eig,
    fun _ ↦ by norm_num [lam], h_orth_le,
    opLoraObj_spectralGap_apply_eigenbasis hm₀ (T : H →ₗ[ℝ] H) φ hφ lam
      (fun _ ↦ by norm_num [lam]) hlam_eig⟩

end LoRASpectralGap

/-! ### 3. Markov and Normalized Graph Laplacian Spectrum Bounds -/

section LaplacianSpectra

private lemma symm_nonneg_laplacian_bounds {ι : Type*} [Fintype ι]
    (W : Matrix ι ι ℝ) (hW_symm : W.IsSymm) (hW_nonneg : ∀ i j, 0 ≤ W i j) (y : ι → ℝ) :
    let q := ∑ i, (∑ j, W i j) * y i ^ 2 - ∑ i, ∑ j, W i j * (y i * y j)
    let n := ∑ i, (∑ j, W i j) * y i ^ 2
    0 ≤ q ∧ q ≤ 2 * n := by
  intro q n
  have hW_col : ∀ j : ι, ∑ i, W i j = ∑ i, W j i := fun j ↦
    Finset.sum_congr rfl fun i _ ↦ (congrFun (congrFun hW_symm.eq i) j).symm
  have h1 : ∑ i, ∑ j, W i j * y i ^ 2 = n :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul]
  have h2 : ∑ i, ∑ j, W i j * y j ^ 2 = n := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, hW_col j]
  have h_sos_sub : ∑ i, ∑ j, W i j * (y i - y j) ^ 2 = 2 * q := by
    have hexp : ∀ i j : ι,
        W i j * (y i - y j) ^ 2 = W i j * y i ^ 2 - 2 * (W i j * (y i * y j)) +
          W i j * y j ^ 2 := fun i j ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2]
    dsimp only [q]; ring
  have h_sos_add : ∑ i, ∑ j, W i j * (y i + y j) ^ 2 = 2 * (2 * n - q) := by
    have hexp : ∀ i j : ι,
        W i j * (y i + y j) ^ 2 = W i j * y i ^ 2 + 2 * (W i j * (y i * y j)) +
          W i j * y j ^ 2 := fun i j ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]
    dsimp only [q]; ring
  have hnonneg_sub : 0 ≤ ∑ i, ∑ j, W i j * (y i - y j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hW_nonneg i j) (sq_nonneg _)
  have hnonneg_add : 0 ≤ ∑ i, ∑ j, W i j * (y i + y j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hW_nonneg i j) (sq_nonneg _)
  constructor <;> linarith

/-- Positive semidefiniteness and `[0, 2]` Rayleigh-quotient bounds for the symmetric Markov
transition Laplacian `I - P`. -/
theorem posSemidef_markovLaplacian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (hP_nonneg : ∀ i j, 0 ≤ P i j) (hP_row : ∀ i, ∑ j, P i j = 1)
    (hP_symm : P.IsSymm) :
    (1 - P).PosSemidef ∧
    (∀ x : ι → ℝ, 0 ≤ x ⬝ᵥ ((1 - P) *ᵥ x) ∧ x ⬝ᵥ ((1 - P) *ᵥ x) ≤ 2 * (x ⬝ᵥ x)) := by
  have hsymm : (1 - P).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_eq_transpose_of_trivial, hP_symm.eq]
  have hquad : ∀ x : ι → ℝ, 0 ≤ x ⬝ᵥ ((1 - P) *ᵥ x) ∧ x ⬝ᵥ ((1 - P) *ᵥ x) ≤ 2 * (x ⬝ᵥ x) := by
    intro x
    have hn : ∑ i, (∑ j, P i j) * x i ^ 2 = x ⬝ᵥ x := by
      simp only [hP_row, one_mul, dotProduct, sq]
    have hq : x ⬝ᵥ ((1 - P) *ᵥ x) =
        ∑ i, (∑ j, P i j) * x i ^ 2 - ∑ i, ∑ j, P i j * (x i * x j) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← hn]
      congr 1
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simpa [hq, hn] using symm_nonneg_laplacian_bounds P hP_symm hP_nonneg x
  refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun x ↦ ?_, hquad⟩
  simpa using (hquad x).1

/-- Shifted Markov Laplacian lower bound and positive semidefiniteness (`Appendix C.1`):
for a symmetric row-stochastic matrix `P`, `-(1 : ℝ) * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((1 - P) *ᵥ x)` and
`((1 - P) + 1).PosSemidef`. -/
theorem posSemidef_one_add_markovLaplacian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (hP_nonneg : ∀ i j, 0 ≤ P i j) (hP_row : ∀ i, ∑ j, P i j = 1)
    (hP_symm : P.IsSymm) :
    (∀ x : ι → ℝ, -(1 : ℝ) * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((1 - P) *ᵥ x)) ∧
    ((1 - P) + (1 : Matrix ι ι ℝ)).PosSemidef := by
  obtain ⟨_, hquad⟩ := posSemidef_markovLaplacian P hP_nonneg hP_row hP_symm
  have hsymm : ((1 - P) + (1 : Matrix ι ι ℝ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, Matrix.conjTranspose_eq_transpose_of_trivial, hP_symm.eq]
  have hxx : ∀ x : ι → ℝ, 0 ≤ x ⬝ᵥ x := fun x ↦
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  refine ⟨fun x ↦ by linarith [(hquad x).1, hxx x],
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun x ↦ ?_⟩
  have hadd : star x ⬝ᵥ (((1 - P) + (1 : Matrix ι ι ℝ)) *ᵥ x) =
      x ⬝ᵥ ((1 - P) *ᵥ x) + x ⬝ᵥ x := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]; simp
  rw [hadd]
  linarith [(hquad x).1, hxx x]

/-- The symmetrically normalized graph Laplacian
`I - D^{-1/2} A D^{-1/2}` where `D_{ii} = \sum_l A_{il}`. -/
def normGraphLaplacian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  1 - Matrix.of fun i j ↦ A i j / Real.sqrt ((∑ l, A i l) * (∑ l, A j l))

/-- Definitional unfolding for `normGraphLaplacian`. -/
theorem normGraphLaplacian_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    normGraphLaplacian A =
      1 - Matrix.of fun i j ↦ A i j / Real.sqrt ((∑ l, A i l) * (∑ l, A j l)) :=
  (rfl)

/-- Entrywise evaluation of `normGraphLaplacian`. -/
@[simp]
theorem normGraphLaplacian_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (i j : ι) :
    normGraphLaplacian A i j =
      (if i = j then 1 else 0) - A i j / Real.sqrt ((∑ l, A i l) * (∑ l, A j l)) := by
  simp [normGraphLaplacian_def, Matrix.one_apply]

/-- Symmetry of the normalized graph Laplacian `normGraphLaplacian A` for symmetric `A`. -/
theorem normGraphLaplacian_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA_symm : A.IsSymm) :
    (normGraphLaplacian A).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, normGraphLaplacian_apply]
  have hij : A j i = A i j := (congrFun (congrFun hA_symm.eq j) i).symm
  by_cases h : j = i
  · subst h; simp
  · have h' : i ≠ j := Ne.symm h
    simp [h, h', hij, mul_comm (∑ l, A j l)]

/-- Rayleigh quotient spectrum bounds `[0, 2]` for the symmetrically normalized graph Laplacian
`normGraphLaplacian A` (`Appendix C.3.2`). -/
theorem normGraphLaplacian_rayleigh_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA_symm : A.IsSymm) (hA_nonneg : ∀ i j, 0 ≤ A i j)
    (hd_pos : ∀ i, 0 < ∑ j, A i j) (x : ι → ℝ) :
    0 ≤ x ⬝ᵥ (normGraphLaplacian A *ᵥ x) ∧
    x ⬝ᵥ (normGraphLaplacian A *ᵥ x) ≤ 2 * (x ⬝ᵥ x) := by
  let y : ι → ℝ := fun i ↦ x i / Real.sqrt (∑ l, A i l)
  have hsqrt_pos : ∀ i : ι, 0 < Real.sqrt (∑ l, A i l) := fun i ↦ Real.sqrt_pos.mpr (hd_pos i)
  have hn : ∑ i, (∑ l, A i l) * y i ^ 2 = x ⬝ᵥ x := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [y]
    rw [div_pow, Real.sq_sqrt (hd_pos i).le, mul_div_cancel₀ _ (hd_pos i).ne', sq]
  have hq : x ⬝ᵥ (normGraphLaplacian A *ᵥ x) =
      ∑ i, (∑ l, A i l) * y i ^ 2 - ∑ i, ∑ j, A i j * (y i * y j) := by
    rw [normGraphLaplacian_def, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hn]
    congr 1
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [y]
    rw [Real.sqrt_mul (hd_pos i).le]
    field_simp [(hsqrt_pos i).ne', (hsqrt_pos j).ne']
  simpa [hq, hn] using symm_nonneg_laplacian_bounds A hA_symm hA_nonneg y

/-- Positive semidefiniteness of `normGraphLaplacian A` and `2 • I - normGraphLaplacian A`. -/
theorem posSemidef_normGraphLaplacian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA_symm : A.IsSymm) (hA_nonneg : ∀ i j, 0 ≤ A i j)
    (hd_pos : ∀ i, 0 < ∑ j, A i j) :
    (normGraphLaplacian A).PosSemidef ∧
    ((2 : ℝ) • (1 : Matrix ι ι ℝ) - normGraphLaplacian A).PosSemidef := by
  have hsymm1 : (normGraphLaplacian A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      (normGraphLaplacian_isSymm hA_symm).eq]
  have hsymm2 : ((2 : ℝ) • (1 : Matrix ι ι ℝ) - normGraphLaplacian A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, star_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
      (normGraphLaplacian_isSymm hA_symm).eq]
  refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm1 fun x ↦ ?_,
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm2 fun x ↦ ?_⟩
  · simpa using (normGraphLaplacian_rayleigh_bounds A hA_symm hA_nonneg hd_pos x).1
  · have h2 : star x ⬝ᵥ (((2 : ℝ) • (1 : Matrix ι ι ℝ) - normGraphLaplacian A) *ᵥ x) =
        2 * (x ⬝ᵥ x) - x ⬝ᵥ (normGraphLaplacian A *ᵥ x) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]; simp
    rw [h2]
    linarith [(normGraphLaplacian_rayleigh_bounds A hA_symm hA_nonneg hd_pos x).2]

end LaplacianSpectra

end Papers.arxiv_2510_21952
