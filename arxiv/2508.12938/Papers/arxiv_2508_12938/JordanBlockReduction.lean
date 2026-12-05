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

public import Mathlib.Analysis.Convex.Integral
public import Papers.arxiv_2508_12938.JordanDecomposition
public import Papers.arxiv_2508_12938.TwoQubitSymmetry

import Mathlib.Analysis.Convex.Jensen

/-!
# Bipartite Jordan Block-Pinching Reduction and Convex Lower Bounds for `C*(S)`
Formalizes the bipartite Jordan block-pinching reduction (`eqn81`–`eqn89`) and convex lower-bound
theorem (`eqn2444`–`eqn2458`) of Bhattacharyya–Chatterjee–Agrawal–Deb (`arXiv:2508.12938v1`).
-/

public section
noncomputable section
open MeasureTheory
open scoped ComplexOrder ENNReal InnerProductSpace Kronecker Matrix

namespace Papers.arxiv_2508_12938
section BlockDiagonalAndInvariance
private def permUnitary (𝕜 : Type*) [Zero 𝕜] [One 𝕜] {d₁ d₂ : Type*} [DecidableEq d₂]
    (e : d₁ ≃ d₂) : Matrix d₁ d₂ 𝕜 := (1 : Matrix d₂ d₂ 𝕜).submatrix e id
variable {𝕜 : Type*} [RCLike 𝕜]
private lemma isHermitian_blockDiagonal' {ι : Type*} [DecidableEq ι] {n : ι → Type*}
    {M : ∀ α, Matrix (n α) (n α) 𝕜} (hM : ∀ α, (M α).IsHermitian) :
    (Matrix.blockDiagonal' M).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.blockDiagonal'_conjTranspose]; congr 1; funext α; exact (hM α).eq
private lemma posSemidef_blockDiagonal' {ι : Type*} [Finite ι] [DecidableEq ι] {n : ι → Type*}
    [∀ α, Finite (n α)] {M : ∀ α, Matrix (n α) (n α) 𝕜} (hM : ∀ α, (M α).PosSemidef) :
    (Matrix.blockDiagonal' M).PosSemidef := by
  have _ : Fintype ι := Fintype.ofFinite ι; have _ := fun α ↦ Fintype.ofFinite (n α)
  refine .of_dotProduct_mulVec_nonneg (isHermitian_blockDiagonal' fun α ↦ (hM α).isHermitian)
    fun x ↦ ?_
  have hmul (α : ι) (i : n α) : (Matrix.blockDiagonal' M *ᵥ x) ⟨α, i⟩ =
      (M α *ᵥ fun j ↦ x ⟨α, j⟩) i := by
    simp only [Matrix.mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma]
    rw [Fintype.sum_eq_single α]; · simp [Matrix.blockDiagonal'_apply_eq]
    intro β hβα; exact Finset.sum_eq_zero fun j _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne M i j hβα.symm, zero_mul]
  simpa only [dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma, Pi.star_apply, hmul] using
    Finset.sum_nonneg fun α (_ : α ∈ Finset.univ) ↦ (hM α).dotProduct_mulVec_nonneg _
/-- The Hermitian functional calculus distributes over `Matrix.blockDiagonal'`. -/
theorem cfc_blockDiagonal' {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → Type*}
    [∀ α, Fintype (n α)] [∀ α, DecidableEq (n α)] {M : ∀ α, Matrix (n α) (n α) 𝕜}
    (hM : ∀ α, (M α).IsHermitian) (f : ℝ → ℝ) :
    cfc f (Matrix.blockDiagonal' M) = Matrix.blockDiagonal' (fun α ↦ cfc f (M α)) := by
  let E (α : ι) := (1 : Matrix (Σ β, n β) (Σ β, n β) 𝕜).submatrix id (Sigma.mk α)
  have hXE (X : Matrix (Σ β, n β) (Σ β, n β) 𝕜) (α : ι) (x : Σ β, n β) (j : n α) :
      (X * E α) x j = X x ⟨α, j⟩ := by simp [E, Matrix.mul_apply, Matrix.one_apply]
  have hBE (N : ∀ α, Matrix (n α) (n α) 𝕜) (α : ι) : Matrix.blockDiagonal' N * E α = E α * N α := by
    ext ⟨β, i⟩ j; rw [hXE]; simp only [E, Matrix.mul_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply]; by_cases h : β = α
    · subst h; rw [Matrix.blockDiagonal'_apply_eq, Fintype.sum_eq_single i]; · simp
      intro k hk; simp [show (⟨β, i⟩ : Σ γ, n γ) ≠ ⟨β, k⟩ from
        fun h' ↦ hk (eq_of_heq (Sigma.mk.inj h').2).symm]
    · rw [Matrix.blockDiagonal'_apply_ne N i j h]; symm; exact Finset.sum_eq_zero fun k _ ↦ by
        simp [show (⟨β, i⟩ : Σ γ, n γ) ≠ ⟨α, k⟩ from fun h' ↦ h (congrArg Sigma.fst h')]
  ext x ⟨α, j⟩; calc (cfc f (Matrix.blockDiagonal' M)) x ⟨α, j⟩
      = (cfc f (Matrix.blockDiagonal' M) * E α) x j := (hXE _ α x j).symm
    _ = (Matrix.blockDiagonal' (fun γ ↦ cfc f (M γ)) * E α) x j := by
        rw [(isHermitian_blockDiagonal' hM).cfc_mul_eq_mul_cfc (hM α) (hBE M α) f, hBE]
    _ = (Matrix.blockDiagonal' (fun γ ↦ cfc f (M γ))) x ⟨α, j⟩ := hXE _ α x j
/-- Von Neumann entropy (in nats) is additive across Hermitian block-diagonal matrices. -/
theorem vonNeumannEntropy_blockDiagonal' {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → Type*}
    [∀ α, Fintype (n α)] [∀ α, DecidableEq (n α)] {M : ∀ α, Matrix (n α) (n α) 𝕜}
    (hM : ∀ α, (M α).IsHermitian) :
    (Matrix.blockDiagonal' M).vonNeumannEntropy = ∑ α, (M α).vonNeumannEntropy := by
  simp only [Matrix.vonNeumannEntropy_def, cfc_blockDiagonal' hM, Matrix.trace, Matrix.diag_apply,
    ← Finset.univ_sigma_univ, Finset.sum_sigma, Matrix.blockDiagonal'_apply_eq, map_sum]
/-- Positive-scalar scaling of pinching relative entropy: `Real.negMulLog c` cancels identically. -/
theorem relativeEntropyBits_pinchingChannel_smul {d ι : Type*} [Fintype d] [DecidableEq d]
    [Fintype ι] [DecidableEq ι] {P : ι → Matrix d d 𝕜} (hHerm : ∀ i, (P i).IsHermitian)
    (hOrth : ∀ i j, P i * P j = if i = j then P i else 0) (hSum : ∑ i : ι, P i = 1) {c : ℝ}
    (hc : 0 ≤ c) {ρ : Matrix d d 𝕜} (hρ : ρ.PosSemidef) :
    relativeEntropyBits (c • ρ) (pinchingChannel P (c • ρ)) =
      c * relativeEntropyBits ρ (pinchingChannel P ρ) := by
  rw [relativeEntropyBits_pinchingChannel_eq_sub hHerm hOrth hSum (hρ.smul hc),
    relativeEntropyBits_pinchingChannel_eq_sub hHerm hOrth hSum hρ, pinchingChannel_smul]
  simp_rw [vonNeumannEntropyBits_def]; rw [(isHermitian_pinchingChannel hHerm
    hρ.isHermitian).vonNeumannEntropy_smul c, hρ.isHermitian.vonNeumannEntropy_smul c,
    trace_pinchingChannel hOrth hSum ρ]; ring
private lemma sum_blockDiagonal'_eq_one {ι κ : Type*} [Fintype κ] [DecidableEq ι] {n : ι → Type*}
    [∀ α, DecidableEq (n α)] {P : ∀ α, κ → Matrix (n α) (n α) 𝕜} (hSum : ∀ α, ∑ x : κ, P α x = 1) :
    ∑ x : κ, Matrix.blockDiagonal' (fun α ↦ P α x) = 1 := by
  ext ⟨α, i⟩ ⟨β, j⟩; simp only [Matrix.sum_apply]; by_cases h : α = β
  · subst h; simp [Matrix.blockDiagonal'_apply_eq, ← Matrix.sum_apply, hSum α, Matrix.one_apply]
  · simp [Matrix.blockDiagonal'_apply_ne _ i j h, h]
private lemma pinchingChannel_blockDiagonal' {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {n : ι → Type*} [∀ α, Fintype (n α)] (P : ∀ α, κ → Matrix (n α) (n α) 𝕜)
    (A : ∀ α, Matrix (n α) (n α) 𝕜) :
    pinchingChannel (fun x ↦ Matrix.blockDiagonal' (fun α ↦ P α x)) (Matrix.blockDiagonal' A) =
      Matrix.blockDiagonal' (fun α ↦ pinchingChannel (P α) (A α)) := by
  ext ⟨α, i⟩ ⟨β, j⟩; simp only [pinchingChannel_def, ← Matrix.blockDiagonal'_mul, Matrix.sum_apply]
  by_cases h : α = β; · subst h; simp only [Matrix.blockDiagonal'_apply_eq, Matrix.sum_apply]
  · simp [Matrix.blockDiagonal'_apply_ne _ i j h]
/-- Block-diagonal additivity of pinching relative entropy (`eqn83`). -/
theorem relativeEntropyBits_pinchingChannel_blockDiagonal' {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {n : ι → Type*} [∀ α, Fintype (n α)] [∀ α, DecidableEq (n α)]
    {P : ∀ α, κ → Matrix (n α) (n α) 𝕜} (hHerm : ∀ α x, (P α x).IsHermitian)
    (hOrth : ∀ α x y, P α x * P α y = if x = y then P α x else 0) (hSum : ∀ α, ∑ x : κ, P α x = 1)
    {A : ∀ α, Matrix (n α) (n α) 𝕜} (hA : ∀ α, (A α).PosSemidef) :
    relativeEntropyBits (Matrix.blockDiagonal' A)
      (pinchingChannel (fun x ↦ Matrix.blockDiagonal' (fun α ↦ P α x)) (Matrix.blockDiagonal' A)) =
      ∑ α, relativeEntropyBits (A α) (pinchingChannel (P α) (A α)) := by
  let Ptot (x : κ) := Matrix.blockDiagonal' (fun α ↦ P α x)
  have hPtotO (x y : κ) : Ptot x * Ptot y = if x = y then Ptot x else 0 := by
    dsimp only [Ptot]; rw [← Matrix.blockDiagonal'_mul]; split_ifs with hxy
    · subst hxy; congr 1; funext α; simpa using hOrth α x x
    · rw [← Matrix.blockDiagonal'_zero]; congr 1; funext α; simp [hOrth α x y, hxy]
  rw [relativeEntropyBits_pinchingChannel_eq_sub (fun x ↦ isHermitian_blockDiagonal' (hHerm · x))
      hPtotO (sum_blockDiagonal'_eq_one hSum) (posSemidef_blockDiagonal' hA),
    pinchingChannel_blockDiagonal' P A, vonNeumannEntropyBits_def, vonNeumannEntropyBits_def,
    vonNeumannEntropy_blockDiagonal' fun α ↦ isHermitian_pinchingChannel (hHerm α)
      (hA α).isHermitian, vonNeumannEntropy_blockDiagonal' fun α ↦ (hA α).isHermitian,
    Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun α _ ↦ ((relativeEntropyBits_pinchingChannel_eq_sub (hHerm α)
    (hOrth α) (hSum α) (hA α)).trans (by simp_rw [vonNeumannEntropyBits_def])).symm
private lemma permUnitary_conj_eq_reindex {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₂]
    (e : d₁ ≃ d₂) (M : Matrix d₁ d₁ 𝕜) :
    (permUnitary 𝕜 e)ᴴ * M * permUnitary 𝕜 e = Matrix.reindex e e M := by
  ext i j; simp only [permUnitary, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.submatrix_apply, id_eq, Matrix.one_apply, Matrix.reindex_apply]
  rw [Fintype.sum_eq_single (e.symm j)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, mul_one]; rw [Fintype.sum_eq_single (e.symm i)]
    · simp
    · intro k hk; simp [show e k ≠ i from fun h ↦ hk (e.injective (by simpa using h))]
  · intro k hk; simp [show e k ≠ j from fun h ↦ hk (e.injective (by simpa using h))]
private lemma conjTranspose_mul_permUnitary {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₂]
    (e : d₁ ≃ d₂) : (permUnitary 𝕜 e)ᴴ * permUnitary 𝕜 e = 1 := by
  classical rw [← Matrix.mul_one (permUnitary 𝕜 e)ᴴ, permUnitary_conj_eq_reindex e 1]
  ext i j; simp [Matrix.reindex_apply, Matrix.one_apply, e.symm.injective.eq_iff]
private lemma mul_conjTranspose_permUnitary {d₁ d₂ : Type*} [DecidableEq d₁] [Fintype d₂]
    [DecidableEq d₂] (e : d₁ ≃ d₂) : permUnitary 𝕜 e * (permUnitary 𝕜 e)ᴴ = 1 := by
  have hct : permUnitary 𝕜 e = (permUnitary 𝕜 e.symm)ᴴ := by
    ext i j; simp only [permUnitary, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, Equiv.symm_apply_eq, @eq_comm _ j]; split_ifs <;> simp
  rw [hct, Matrix.conjTranspose_conjTranspose]; exact conjTranspose_mul_permUnitary e.symm
private lemma conj_density_trace {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₂]
    {W : Matrix d₁ d₂ 𝕜} (hW : Wᴴ * W = 1) {ρ C : Matrix d₂ d₂ 𝕜} (hρ : ρ.IsDensityMatrix) :
    (W * ρ * Wᴴ).IsDensityMatrix ∧ ((W * ρ * Wᴴ) * (W * C * Wᴴ)).trace = (ρ * C).trace := by
  refine ⟨hρ.conj_of_conjTranspose_mul_self hW, ?_⟩
  rw [show (W * ρ * Wᴴ) * (W * C * Wᴴ) = W * (ρ * C) * Wᴴ by
    simp only [Matrix.mul_assoc]; congr 1; congr 1; rw [← Matrix.mul_assoc Wᴴ W, hW,
      Matrix.one_mul], Matrix.trace_conj_of_conjTranspose_mul_self hW]
/-- Reindexing rows and columns by `e : d₁ ≃ d₂` preserves von Neumann entropy. -/
theorem vonNeumannEntropy_reindex {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype d₂]
    [DecidableEq d₂] (e : d₁ ≃ d₂) (ρ : Matrix d₁ d₁ 𝕜) :
    (Matrix.reindex e e ρ).vonNeumannEntropy = ρ.vonNeumannEntropy :=
  Matrix.vonNeumannEntropy_submatrix_equiv e.symm ρ
/-- Isometric conjugation `ρ ↦ W * ρ * Wᴴ` (`Wᴴ * W = 1`) preserves `relativeEntropyBits`. -/
theorem relativeEntropyBits_conj_of_conjTranspose_mul_self {d₁ d₂ : Type*} [Fintype d₁]
    [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂] {W : Matrix d₁ d₂ 𝕜} (hW : Wᴴ * W = 1)
    (ρ σ : Matrix d₂ d₂ 𝕜) :
    relativeEntropyBits (W * ρ * Wᴴ) (W * σ * Wᴴ) = relativeEntropyBits ρ σ := by
  rw [relativeEntropyBits_def, relativeEntropyBits_def,
    Matrix.cfc_conj_of_conjTranspose_mul_self hW Real.log_zero ρ,
    Matrix.cfc_conj_of_conjTranspose_mul_self hW Real.log_zero σ, show
      (W * ρ * Wᴴ) * (W * cfc Real.log ρ * Wᴴ - W * cfc Real.log σ * Wᴴ) =
        W * (ρ * (cfc Real.log ρ - cfc Real.log σ)) * Wᴴ by
      simp only [← Matrix.mul_sub, ← Matrix.sub_mul, Matrix.mul_assoc]
      congr 1; rw [← Matrix.mul_assoc Wᴴ W, hW, Matrix.one_mul],
    Matrix.trace_conj_of_conjTranspose_mul_self hW]
private lemma relativeEntropyBits_pinchingChannel_conj {d₁ d₂ ι : Type*} [Fintype d₁]
    [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂] [Fintype ι] {W : Matrix d₁ d₂ 𝕜}
    (hW : Wᴴ * W = 1) (Q : ι → Matrix d₂ d₂ 𝕜) (ρ : Matrix d₂ d₂ 𝕜) :
    relativeEntropyBits (W * ρ * Wᴴ) (pinchingChannel (fun x ↦ W * Q x * Wᴴ) (W * ρ * Wᴴ)) =
      relativeEntropyBits ρ (pinchingChannel Q ρ) := by
  rw [show pinchingChannel (fun x ↦ W * Q x * Wᴴ) (W * ρ * Wᴴ) = W * pinchingChannel Q ρ * Wᴴ by
      simp only [pinchingChannel_def, Matrix.mul_sum, Matrix.sum_mul]; refine Finset.sum_congr rfl
        fun x _ ↦ ?_; simp only [Matrix.mul_assoc]; congr 1; rw [← Matrix.mul_assoc Wᴴ W, hW,
        Matrix.one_mul]; congr 1; congr 1; rw [← Matrix.mul_assoc Wᴴ W, hW, Matrix.one_mul],
    relativeEntropyBits_conj_of_conjTranspose_mul_self hW]
/-- Reindexing rows and columns by `e : d₁ ≃ d₂` preserves `relativeEntropyBits`. -/
theorem relativeEntropyBits_reindex {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype d₂]
    [DecidableEq d₂] (e : d₁ ≃ d₂) (ρ σ : Matrix d₁ d₁ 𝕜) :
    relativeEntropyBits (Matrix.reindex e e ρ) (Matrix.reindex e e σ) =
      relativeEntropyBits ρ σ := by
  have hs (M : Matrix d₁ d₁ 𝕜) : Matrix.reindex e e M = (permUnitary 𝕜 e)ᴴ * M *
      ((permUnitary 𝕜 e)ᴴ)ᴴ := by
    rw [Matrix.conjTranspose_conjTranspose, permUnitary_conj_eq_reindex]
  rw [hs ρ, hs σ, relativeEntropyBits_conj_of_conjTranspose_mul_self
    (by rw [Matrix.conjTranspose_conjTranspose]; exact mul_conjTranspose_permUnitary e)]
private lemma permUnitary_kronecker {dA₁ dA₂ dB₁ dB₂ : Type*} [Fintype dA₁] [DecidableEq dA₂]
    [Fintype dB₁] [DecidableEq dB₂] (eA : dA₁ ≃ dA₂) (eB : dB₁ ≃ dB₂)
    (M : Matrix (dA₁ × dB₁) (dA₁ × dB₁) 𝕜) :
    (permUnitary 𝕜 eA ⊗ₖ permUnitary 𝕜 eB)ᴴ * M * (permUnitary 𝕜 eA ⊗ₖ permUnitary 𝕜 eB) =
      Matrix.reindex (eA.prodCongr eB) (eA.prodCongr eB) M := by
  rw [show permUnitary 𝕜 eA ⊗ₖ permUnitary 𝕜 eB = permUnitary 𝕜 (eA.prodCongr eB) by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp only [permUnitary, Matrix.kroneckerMap_apply,
      Matrix.submatrix_apply, id_eq, Matrix.one_apply, Equiv.prodCongr_apply, Prod.map_apply,
      Prod.mk.injEq]; by_cases ha : eA a₁ = a₂ <;> by_cases hb : eB b₁ = b₂ <;> simp [ha, hb],
    permUnitary_conj_eq_reindex]
private lemma mul_kronecker_conjTranspose {a₁ a₂ b₁ b₂ : Type*} [DecidableEq a₁] [Fintype a₂]
    [DecidableEq b₁] [Fintype b₂] {A : Matrix a₁ a₂ 𝕜} (hA : A * Aᴴ = 1) {B : Matrix b₁ b₂ 𝕜}
    (hB : B * Bᴴ = 1) : (A ⊗ₖ B) * (A ⊗ₖ B)ᴴ = 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hA, hB, Matrix.one_kronecker_one]
section LocalUnitary
variable {dA₁ dA₂ dB₁ dB₂ : Type*} [Fintype dA₁] [DecidableEq dA₁] [Fintype dA₂] [DecidableEq dA₂]
  [Fintype dB₁] [DecidableEq dB₁] [Fintype dB₂] [DecidableEq dB₂]
/-- Local unitary invariance of `relEntPinchingCost` under `UA ⊗ₖ UB`. -/
theorem relEntPinchingCost_conj_kronecker {UA : Matrix dA₁ dA₂ 𝕜} (hUA' : UA * UAᴴ = 1)
    {UB : Matrix dB₁ dB₂ 𝕜} (hUB : UBᴴ * UB = 1) (hUB' : UB * UBᴴ = 1) (lam : ℝ)
    (P0 P1 : Fin 2 → Matrix dA₁ dA₁ 𝕜) (ρ : Matrix (dA₁ × dB₁) (dA₁ × dB₁) 𝕜) :
    relEntPinchingCost lam (fun x ↦ UAᴴ * P0 x * UA) (fun x ↦ UAᴴ * P1 x * UA)
        ((UA ⊗ₖ UB)ᴴ * ρ * (UA ⊗ₖ UB)) = relEntPinchingCost lam P0 P1 ρ := by
  let W : Matrix (dA₂ × dB₂) (dA₁ × dB₁) 𝕜 := (UA ⊗ₖ UB)ᴴ
  have hW : Wᴴ * W = 1 := by simp [W, mul_kronecker_conjTranspose hUA' hUB']
  have hQ (P : Fin 2 → Matrix dA₁ dA₁ 𝕜) :
      bipartitePinchingProj (dB := dB₂) (fun x ↦ UAᴴ * P x * UA) =
        fun x ↦ W * bipartitePinchingProj (dB := dB₁) P x * Wᴴ := by
    funext x; simp [W, bipartitePinchingProj_def, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, hUB]
  rw [show (UA ⊗ₖ UB)ᴴ * ρ * (UA ⊗ₖ UB) = W * ρ * Wᴴ by simp [W], relEntPinchingCost_def, hQ P0,
    hQ P1, relativeEntropyBits_pinchingChannel_conj hW,
    relativeEntropyBits_pinchingChannel_conj hW, relEntPinchingCost_def]
/-- Local unitary invariance of the general-dimension optimal bound `cStar`. -/
theorem cStar_conj_kronecker {UA : Matrix dA₁ dA₂ 𝕜} (hUA : UAᴴ * UA = 1) (hUA' : UA * UAᴴ = 1)
    {UB : Matrix dB₁ dB₂ 𝕜} (hUB : UBᴴ * UB = 1) (hUB' : UB * UBᴴ = 1) (lam : ℝ)
    (P0 P1 : Fin 2 → Matrix dA₁ dA₁ 𝕜) (CHSH : Matrix (dA₁ × dB₁) (dA₁ × dB₁) 𝕜) (S : ℝ) :
    cStar lam (fun x ↦ UAᴴ * P0 x * UA) (fun x ↦ UAᴴ * P1 x * UA)
        ((UA ⊗ₖ UB)ᴴ * CHSH * (UA ⊗ₖ UB)) S = cStar lam P0 P1 CHSH S := by
  let U := UA ⊗ₖ UB
  have hUU : Uᴴ * U = 1 := by
    simp [U, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUA, hUB]
  have hUU' : (Uᴴ)ᴴ * Uᴴ = 1 := by simp [U, mul_kronecker_conjTranspose hUA' hUB']
  have hWM (M : Matrix (dA₁ × dB₁) (dA₁ × dB₁) 𝕜) : Uᴴ * M * U = Uᴴ * M * (Uᴴ)ᴴ := by simp
  rw [cStar_def, cStar_def]; congr 1; ext v; constructor
  · rintro ⟨σ, ⟨hσ, htr⟩, rfl⟩; let ρ := U * σ * Uᴴ
    have hinv : Uᴴ * ρ * U = σ := (by simp only [ρ, Matrix.mul_assoc] :
      Uᴴ * ρ * U = (Uᴴ * U) * σ * (Uᴴ * U)).trans (by rw [hUU, Matrix.one_mul, Matrix.mul_one])
    obtain ⟨_, htr'⟩ := conj_density_trace hUU' (C := CHSH) (hσ.conj_of_conjTranspose_mul_self hUU)
    rw [← hWM ρ, ← hWM CHSH, hinv] at htr'
    exact ⟨ρ, ⟨hσ.conj_of_conjTranspose_mul_self hUU, (congrArg RCLike.re htr').symm.trans htr⟩,
      (hinv ▸ relEntPinchingCost_conj_kronecker hUA' hUB hUB' lam P0 P1 ρ).symm⟩
  · rintro ⟨ρ, ⟨hρ, htr⟩, rfl⟩; obtain ⟨hρ', htr'⟩ := conj_density_trace hUU' (C := CHSH) hρ
    rw [← hWM ρ] at hρ'; rw [← hWM ρ, ← hWM CHSH] at htr'
    exact ⟨Uᴴ * ρ * U, ⟨hρ', (congrArg RCLike.re htr').trans htr⟩,
      relEntPinchingCost_conj_kronecker hUA' hUB hUB' lam P0 P1 ρ⟩
/-- Index-equivalence invariance of `relEntPinchingCost`. -/
theorem relEntPinchingCost_reindex (eA : dA₁ ≃ dA₂) (eB : dB₁ ≃ dB₂) (lam : ℝ)
    (P0 P1 : Fin 2 → Matrix dA₁ dA₁ 𝕜) (ρ : Matrix (dA₁ × dB₁) (dA₁ × dB₁) 𝕜) :
    relEntPinchingCost lam (fun x ↦ Matrix.reindex eA eA (P0 x))
      (fun x ↦ Matrix.reindex eA eA (P1 x)) (Matrix.reindex (eA.prodCongr eB) (eA.prodCongr eB) ρ) =
      relEntPinchingCost lam P0 P1 ρ := by
  simpa only [permUnitary_conj_eq_reindex, permUnitary_kronecker] using
    relEntPinchingCost_conj_kronecker (mul_conjTranspose_permUnitary eA)
      (conjTranspose_mul_permUnitary eB) (mul_conjTranspose_permUnitary eB) lam P0 P1 ρ
/-- Index-equivalence invariance of `cStar`. -/
theorem cStar_reindex (eA : dA₁ ≃ dA₂) (eB : dB₁ ≃ dB₂) (lam : ℝ)
    (P0 P1 : Fin 2 → Matrix dA₁ dA₁ 𝕜) (CHSH : Matrix (dA₁ × dB₁) (dA₁ × dB₁) 𝕜) (S : ℝ) :
    cStar lam (fun x ↦ Matrix.reindex eA eA (P0 x)) (fun x ↦ Matrix.reindex eA eA (P1 x))
        (Matrix.reindex (eA.prodCongr eB) (eA.prodCongr eB) CHSH) S = cStar lam P0 P1 CHSH S := by
  simpa only [permUnitary_conj_eq_reindex, permUnitary_kronecker] using
    cStar_conj_kronecker (conjTranspose_mul_permUnitary eA) (mul_conjTranspose_permUnitary eA)
      (conjTranspose_mul_permUnitary eB) (mul_conjTranspose_permUnitary eB) lam P0 P1 CHSH S
end LocalUnitary
end BlockDiagonalAndInvariance

/-- Bipartite CHSH operator associated with binary projective measurements `PA0, PA1, PB2, PB3`. -/
abbrev projMeasCHSH {𝕜 dA dB : Type*} [RCLike 𝕜]
    (PA0 PA1 : Fin 2 → Matrix dA dA 𝕜) (PB2 PB3 : Fin 2 → Matrix dB dB 𝕜) :
    Matrix (dA × dB) (dA × dB) 𝕜 :=
  generalCHSH (dichotomicObs (PA0 0) (PA0 1)) (dichotomicObs (PA1 0) (PA1 1))
    (dichotomicObs (PB2 0) (PB2 1)) (dichotomicObs (PB3 0) (PB3 1))

section BipartiteJordanReduction
private abbrev jordanDim {k₁ k₂ : ℕ} (b : Fin k₁ ⊕ Fin k₂) : Type := Fin (if b.isLeft then 1 else 2)
private def sigmaProdEquiv {BA BB : Type*} {nA : BA → Type*} {nB : BB → Type*} :
    ((Σ bA : BA, nA bA) × (Σ bB : BB, nB bB)) ≃ Σ p : BA × BB, nA p.1 × nB p.2 :=
  ⟨fun x ↦ ⟨(x.1.1, x.2.1), (x.1.2, x.2.2)⟩, fun y ↦ (⟨y.1.1, y.2.1⟩, ⟨y.1.2, y.2.2⟩),
    fun _ ↦ rfl, fun _ ↦ rfl⟩
private def sigmaBlockProj (𝕜 : Type*) [Zero 𝕜] [One 𝕜] {ι : Type*} [DecidableEq ι]
    (n : ι → Type*) [∀ α, DecidableEq (n α)] (α : ι) : Matrix (Σ β, n β) (Σ β, n β) 𝕜 :=
  Matrix.diagonal fun x ↦ if x.1 = α then 1 else 0
private lemma two_le_two_mul_sqrt_two : (2 : ℝ) ≤ 2 * Real.sqrt 2 := by
  have : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  linarith
/-- **Repaired sub-probability excess score inequality (`eqn85` / `eqn89` repair)**. -/
theorem excess_score_le_sum_pos_two {α : Type*} [Fintype α] {η s : α → ℝ} {ηComm SComm S : ℝ}
    (hη : ∀ p, 0 ≤ η p) (hηC : 0 ≤ ηComm) (hsum : (∑ p, η p) + ηComm = 1)
    (hS : (∑ p, η p * s p) + ηComm * SComm = S) (hComm : SComm ≤ 2) :
    (∑ p with 2 < s p, η p) ≤ 1 ∧ S - 2 ≤ ∑ p with 2 < s p, η p * (s p - 2) := by
  refine ⟨(Finset.sum_le_univ_sum_of_nonneg fun p ↦ hη p).trans
    ((le_add_of_nonneg_right hηC).trans_eq hsum), ?_⟩
  rw [show S - 2 = (∑ p : α, η p * (s p - 2)) + ηComm * (SComm - 2) by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; linarith [hS, hsum],
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p ↦ 2 < s p)]
  have hneg1 : ∑ p ∈ Finset.univ.filter (fun p ↦ ¬2 < s p), η p * (s p - 2) ≤ 0 :=
    Finset.sum_nonpos fun p hp ↦ mul_nonpos_of_nonneg_of_nonpos (hη p) (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp; linarith)
  linarith [mul_nonpos_of_nonneg_of_nonpos hηC (show SComm - 2 ≤ 0 by linarith)]
private lemma diracSum_props {α : Type*} (t : Finset α) {w x : α → ℝ} (hw : ∀ i ∈ t, 0 ≤ w i) :
    let μ : Measure ℝ := ∑ i ∈ t, ENNReal.ofReal (w i) • Measure.dirac (x i)
    μ Set.univ = ENNReal.ofReal (∑ i ∈ t, w i) ∧
      (∀ {S : Set ℝ}, MeasurableSet S → (∀ i ∈ t, x i ∈ S) → μ Sᶜ = 0) ∧
      ∀ f : ℝ → ℝ, Integrable f μ ∧ (∫ u, f u ∂μ) = ∑ i ∈ t, w i * f (x i) := by
  intro μ; refine ⟨?_, fun {S} hSm hmem ↦ ?_, fun f ↦ ?_⟩
  · simp only [μ, sum_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, ENNReal.ofReal_sum_of_nonneg hw]
  · simp only [μ, sum_apply, smul_apply, smul_eq_mul]; refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Measure.dirac_apply' _ hSm.compl, Set.indicator_of_notMem (by simpa using hmem i hi),
      mul_zero]
  · have hint : ∀ i ∈ t, Integrable f (ENNReal.ofReal (w i) • Measure.dirac (x i)) :=
      fun i _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    refine ⟨integrable_finsetSum_measure.mpr hint, ?_⟩
    rw [integral_finsetSum_measure hint]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw i hi), smul_eq_mul]
variable {𝕜 : Type*} [RCLike 𝕜]
private abbrev projMeas {d : Type*} [DecidableEq d] (M : Matrix d d 𝕜) := ![M, 1 - M]
private lemma isBinaryProjMeas_ite_bool {d : Type*} [Fintype d] [DecidableEq d] (p : Bool) :
    IsBinaryProjMeas (projMeas (if p then (1 : Matrix d d 𝕜) else 0)) := by
  rw [isBinaryProjMeas_iff]; refine ⟨fun i ↦ ?_, fun i j ↦ ?_, by simp [projMeas, Fin.sum_univ_two]⟩
  · fin_cases i <;> cases p <;> simp [projMeas, Matrix.isHermitian_one, Matrix.isHermitian_zero]
  · fin_cases i <;> fin_cases j <;> cases p <;> simp [projMeas]
private lemma isBinaryProjMeas_jordan0 {k₁ k₂ : ℕ} (p₁ : Fin k₁ → Bool) (b : Fin k₁ ⊕ Fin k₂) :
    IsBinaryProjMeas (projMeas (jordanBlockMat0 𝕜 p₁ b)) := by
  rcases b with k | i; · rw [jordanBlockMat0_inl]; exact isBinaryProjMeas_ite_bool (p₁ k)
  · rw [jordanBlockMat0_inr]; exact isBinaryProjMeas_angleProj (𝕜 := 𝕜) 0
private lemma isBinaryProjMeas_jordan1 {k₁ k₂ : ℕ} (q₁ : Fin k₁ → Bool) (φ : Fin k₂ → ℝ)
    (b : Fin k₁ ⊕ Fin k₂) : IsBinaryProjMeas (projMeas (jordanBlockMat1 𝕜 q₁ φ b)) := by
  rcases b with k | i; · rw [jordanBlockMat1_inl]; exact isBinaryProjMeas_ite_bool (q₁ k)
  · rw [jordanBlockMat1_inr]; exact isBinaryProjMeas_angleProj (𝕜 := 𝕜) (φ i)
private lemma conj_sigmaProd_kronecker {dA dB BA BB : Type*} [Fintype dA] [Fintype dB]
    [DecidableEq BA] [DecidableEq BB] {nA : BA → Type*} {nB : BB → Type*}
    (UA : Matrix dA (Σ bA, nA bA) 𝕜) (UB : Matrix dB (Σ bB, nB bB) 𝕜) {X : Matrix dA dA 𝕜}
    {MX : ∀ bA, Matrix (nA bA) (nA bA) 𝕜} (hX : UAᴴ * X * UA = Matrix.blockDiagonal' MX)
    {Y : Matrix dB dB 𝕜} {MY : ∀ bB, Matrix (nB bB) (nB bB) 𝕜}
    (hY : UBᴴ * Y * UB = Matrix.blockDiagonal' MY) :
    let U : Matrix (dA × dB) (Σ p : BA × BB, nA p.1 × nB p.2) 𝕜 :=
      (UA ⊗ₖ UB).submatrix id sigmaProdEquiv.symm
    Uᴴ * (X ⊗ₖ Y) * U = Matrix.blockDiagonal' (fun p : BA × BB ↦ MX p.1 ⊗ₖ MY p.2) := by
  intro U; let K := UA ⊗ₖ UB; let F (p : BA × BB) := MX p.1 ⊗ₖ MY p.2
  have hsub : Uᴴ * (X ⊗ₖ Y) * U =
      (Kᴴ * (X ⊗ₖ Y) * K).submatrix sigmaProdEquiv.symm sigmaProdEquiv.symm := by
    ext u v; simp [U, K, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
  rw [hsub, show Kᴴ * (X ⊗ₖ Y) * K = Matrix.blockDiagonal' MX ⊗ₖ Matrix.blockDiagonal' MY by
    dsimp only [K]; rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, hX, hY]]; change _ = Matrix.blockDiagonal' F
  ext ⟨⟨bA, bB⟩, ⟨iA, iB⟩⟩ ⟨⟨bA', bB'⟩, ⟨jA, jB⟩⟩
  simp only [Matrix.submatrix_apply, sigmaProdEquiv, Equiv.coe_fn_symm_mk,
    Matrix.kroneckerMap_apply]; by_cases hA : bA = bA'
  · subst hA; by_cases hB : bB = bB'
    · subst hB; simp [F, Matrix.blockDiagonal'_apply_eq]
    · simp [Matrix.blockDiagonal'_apply_ne MY iB jB hB,
        Matrix.blockDiagonal'_apply_ne F (iA, iB) (jA, jB) (by simp [hB])]
  · simp [Matrix.blockDiagonal'_apply_ne MX iA jA hA,
      Matrix.blockDiagonal'_apply_ne F (iA, iB) (jA, jB) (by simp [hA])]
private lemma sigmaBlockProj_props {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → Type*}
    [∀ α, Fintype (n α)] [∀ α, DecidableEq (n α)] :
    (∀ α, (sigmaBlockProj 𝕜 n α).IsHermitian) ∧
      (∀ α β, sigmaBlockProj 𝕜 n α * sigmaBlockProj 𝕜 n β =
        if α = β then sigmaBlockProj 𝕜 n α else 0) ∧ (∑ α : ι, sigmaBlockProj 𝕜 n α = 1) ∧
      (∀ (α : ι) (F : ∀ β, Matrix (n β) (n β) 𝕜), sigmaBlockProj 𝕜 n α * Matrix.blockDiagonal' F =
        Matrix.blockDiagonal' F * sigmaBlockProj 𝕜 n α) ∧ ∀ M : Matrix (Σ α, n α) (Σ α, n α) 𝕜,
        pinchingChannel (sigmaBlockProj 𝕜 n) M = Matrix.blockDiagonal' M.blockDiag' := by
  refine ⟨fun α ↦ Matrix.isHermitian_diagonal_iff.mpr fun x ↦ by split_ifs <;> simp,
    fun α β ↦ ?_, ?_, fun α F ↦ ?_, fun M ↦ ?_⟩
  · rw [sigmaBlockProj, sigmaBlockProj, Matrix.diagonal_mul_diagonal]; split_ifs with h
    · subst h; congr 1; ext x; split_ifs <;> simp
    · rw [← Matrix.diagonal_zero]; congr 1; ext x; by_cases hx : x.1 = α <;> simp [hx, h]
  · ext x y; simp only [sigmaBlockProj, Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : x = y <;> simp [h]
  · ext ⟨β, i⟩ ⟨γ, j⟩; simp only [sigmaBlockProj, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : β = γ; · subst h; by_cases hβα : β = α <;> simp [hβα]
    · simp [Matrix.blockDiagonal'_apply_ne F i j h]
  · ext ⟨β, i⟩ ⟨γ, j⟩; simp only [pinchingChannel_def, sigmaBlockProj, Matrix.sum_apply,
      Matrix.diagonal_mul, Matrix.mul_diagonal]; by_cases h : β = γ
    · subst h; rw [Matrix.blockDiagonal'_apply_eq, Matrix.blockDiag'_apply, Fintype.sum_eq_single β]
      · simp
      · intro α hαβ; simp [hαβ.symm]
    · rw [Matrix.blockDiagonal'_apply_ne _ i j h]; refine Finset.sum_eq_zero fun α _ ↦ ?_
      by_cases hβα : β = α; · subst hβα; simp [Ne.symm h]
      · simp [hβα]
private lemma trace_mul_blockDiagonal' {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → Type*}
    [∀ α, Fintype (n α)] (M : Matrix (Σ α, n α) (Σ α, n α) 𝕜) (N : ∀ α, Matrix (n α) (n α) 𝕜) :
    (M * Matrix.blockDiagonal' N).trace = ∑ α : ι, (M.blockDiag' α * N α).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ← Finset.univ_sigma_univ,
    Finset.sum_sigma, Matrix.blockDiag'_apply]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_eq_single α]; · simp [Matrix.blockDiagonal'_apply_eq]
  intro β hβα; exact Finset.sum_eq_zero fun j _ ↦ by
    rw [Matrix.blockDiagonal'_apply_ne N j i hβα, mul_zero]
private def normState {d : Type*} [Fintype d] [DecidableEq d] (A : Matrix d d 𝕜) : Matrix d d 𝕜 :=
  if RCLike.re A.trace = 0 then (Fintype.card d : ℝ)⁻¹ • 1 else (RCLike.re A.trace)⁻¹ • A
private lemma normState_props {d : Type*} [Nonempty d] [Fintype d] [DecidableEq d]
    {A : Matrix d d 𝕜} (hA : A.PosSemidef) :
    0 ≤ RCLike.re A.trace ∧ (normState A).IsDensityMatrix ∧
      A = RCLike.re A.trace • normState A := by
  let r := RCLike.re A.trace
  have hr : 0 ≤ r := by
    dsimp only [r]; rw [← hA.traceNorm_eq_re_trace]; exact Matrix.traceNorm_nonneg _
  refine ⟨hr, ?_⟩; by_cases hz : r = 0
  · simp only [normState, r, hz, ↓reduceIte, zero_smul]
    exact ⟨Matrix.isDensityMatrix_inv_card_smul_one, hA.re_trace_eq_zero_iff.mp hz⟩
  · have hp : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
    have htr : A.trace = (r : 𝕜) := (RCLike.conj_eq_iff_re.mp (by
      simpa [Matrix.trace, RCLike.star_def] using congrArg Matrix.trace hA.isHermitian.eq)).symm
    simp only [normState, r, hz, ↓reduceIte, smul_smul, mul_inv_cancel₀ hz, one_smul]
    refine ⟨Matrix.isDensityMatrix_iff.mpr ⟨hA.smul (inv_nonneg.mpr hp.le), ?_⟩, trivial⟩
    change (r⁻¹ • A).trace = 1; rw [Matrix.trace_smul, htr, RCLike.real_smul_eq_coe_mul,
      ← map_mul, inv_mul_cancel₀ hp.ne', map_one]
private lemma conj_binaryProjMeas_blockDiagonal' {d ι : Type*} [Fintype d] [DecidableEq d]
    [DecidableEq ι] {n : ι → Type*} [∀ b, DecidableEq (n b)] {P : Fin 2 → Matrix d d 𝕜}
    (hP : IsBinaryProjMeas P) {U : Matrix d (Σ b, n b) 𝕜} (hU : Uᴴ * U = 1)
    {M : ∀ b, Matrix (n b) (n b) 𝕜} (h0 : Uᴴ * P 0 * U = Matrix.blockDiagonal' M) (x : Fin 2) :
    Uᴴ * P x * U = Matrix.blockDiagonal' (fun b ↦ projMeas (M b) x) := by
  have hP1 : P 1 = 1 - P 0 := eq_sub_of_add_eq' (by simpa [Fin.sum_univ_two] using hP.sum_eq_one)
  fin_cases x; · exact h0
  simp only [projMeas, Fin.mk_one, hP1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU, h0,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, ← Matrix.blockDiagonal'_one,
    ← Matrix.blockDiagonal'_sub]; rfl
private lemma conj_dichotomicObs_blockDiagonal' {d ι : Type*} [Fintype d] [DecidableEq ι]
    {n : ι → Type*} {P : Fin 2 → Matrix d d 𝕜} {U : Matrix d (Σ b, n b) 𝕜}
    {F : ∀ b, Fin 2 → Matrix (n b) (n b) 𝕜}
    (hF : ∀ x, Uᴴ * P x * U = Matrix.blockDiagonal' (fun b ↦ F b x)) :
    Uᴴ * dichotomicObs (P 0) (P 1) * U =
      Matrix.blockDiagonal' (fun b ↦ dichotomicObs (F b 0) (F b 1)) := by
  simp only [dichotomicObs_def, Matrix.mul_sub, Matrix.sub_mul, hF, ← Matrix.blockDiagonal'_sub]
  rfl
private lemma dichotomicObs_props {d : Type*} [Fintype d] [DecidableEq d]
    {P : Fin 2 → Matrix d d 𝕜} (hP : IsBinaryProjMeas P) : (dichotomicObs (P 0) (P 1)).IsHermitian ∧
      dichotomicObs (P 0) (P 1) * dichotomicObs (P 0) (P 1) = 1 :=
  ⟨isHermitian_dichotomicObs (hP.isHermitian 0) (hP.isHermitian 1), dichotomicObs_sq_eq_one
    (by simpa using hP.orth 0 0) (by simpa [Fin.sum_univ_two] using hP.sum_eq_one)⟩
variable {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
  {PA0 PA1 : Fin 2 → Matrix dA dA 𝕜} {PB2 PB3 : Fin 2 → Matrix dB dB 𝕜}
/-- **Simultaneous bipartite Jordan block-pinching reduction (`eqn81`–`eqn88`)**: pinching `ρ` onto
joint Jordan blocks yields two-qubit blocks on `(0, π)²` plus a commuting sector `|SComm| ≤ 2`. -/
theorem exists_bipartite_jordan_block_decomp {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hPA0 : IsBinaryProjMeas PA0) (hPA1 : IsBinaryProjMeas PA1) (hPB2 : IsBinaryProjMeas PB2)
    (hPB3 : IsBinaryProjMeas PB3) {ρ : Matrix (dA × dB) (dA × dB) 𝕜} (hρ : ρ.IsDensityMatrix) :
    ∃ (kA kB : ℕ) (φA : Fin kA → ℝ) (φB : Fin kB → ℝ) (η : Fin kA × Fin kB → ℝ)
      (ρBlock : Fin kA × Fin kB → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) (ηComm SComm : ℝ),
      (∀ p, 0 ≤ η p) ∧ 0 ≤ ηComm ∧ (∑ p, η p) + ηComm = 1 ∧ (∀ i, φA i ∈ Set.Ioo 0 Real.pi) ∧
      (∀ j, φB j ∈ Set.Ioo 0 Real.pi) ∧ (∀ p, (ρBlock p).IsDensityMatrix) ∧
      (∑ p, η p * RCLike.re (ρBlock p * twoQubitCHSH 𝕜 (φA p.1) (φB p.2)).trace) + ηComm * SComm =
        RCLike.re (ρ * projMeasCHSH PA0 PA1 PB2 PB3).trace ∧ |SComm| ≤ 2 ∧
      ∑ p, η p * relEntPinchingCost lam ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
          ![angleProj 𝕜 (φA p.1), 1 - angleProj 𝕜 (φA p.1)] (ρBlock p) ≤
        relEntPinchingCost lam PA0 PA1 ρ ∧
      ∑ p, η p * cStarTwoQubitFull 𝕜 lam
          (RCLike.re (ρBlock p * twoQubitCHSH 𝕜 (φA p.1) (φB p.2)).trace) ≤
        relEntPinchingCost lam PA0 PA1 ρ := by
  obtain ⟨kA₁, kA₂, pA, qA, φA, UA, _, hφA, hUA, hUA', hPA0_eq, hPA1_eq⟩ :=
    jordan_two_projector_decomp (hPA0.isHermitian 0) (by simpa using hPA0.orth 0 0)
      (hPA1.isHermitian 0) (by simpa using hPA1.orth 0 0)
  obtain ⟨kB₁, kB₂, pB, qB, φB, UB, _, hφB, hUB, hUB', hPB2_eq, hPB3_eq⟩ :=
    jordan_two_projector_decomp (hPB2.isHermitian 0) (by simpa using hPB2.orth 0 0)
      (hPB3.isHermitian 0) (by simpa using hPB3.orth 0 0)
  let BA := Fin kA₁ ⊕ Fin kA₂; let BB := Fin kB₁ ⊕ Fin kB₂
  let n (p : BA × BB) := jordanDim p.1 × jordanDim p.2
  have _ (p : BA × BB) : Nonempty (n p) := by
    rcases p with ⟨_ | _, _ | _⟩ <;> dsimp [n, jordanDim] <;> infer_instance
  have hPA0_m := conj_binaryProjMeas_blockDiagonal' hPA0 hUA hPA0_eq
  have hPA1_m := conj_binaryProjMeas_blockDiagonal' hPA1 hUA hPA1_eq
  let jmA0 (b : BA) := projMeas (jordanBlockMat0 𝕜 pA b)
  let jmA1 (b : BA) := projMeas (jordanBlockMat1 𝕜 qA φA b)
  let jmB2 (b : BB) := projMeas (jordanBlockMat0 𝕜 pB b)
  let jmB3 (b : BB) := projMeas (jordanBlockMat1 𝕜 qB φB b)
  let chshBlk (p : BA × BB) := projMeasCHSH (jmA0 p.1) (jmA1 p.1) (jmB2 p.2) (jmB3 p.2)
  let U : Matrix (dA × dB) (Σ p, n p) 𝕜 := (UA ⊗ₖ UB).submatrix id sigmaProdEquiv.symm; let W := Uᴴ
  have hW : Wᴴ * W = 1 := by
    dsimp only [W]; rw [Matrix.conjTranspose_conjTranspose, show U * Uᴴ =
      (UA ⊗ₖ UB) * (UA ⊗ₖ UB)ᴴ by ext a b; simp only [U, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]; exact
          sigmaProdEquiv.symm.sum_comp (fun y ↦ (UA ⊗ₖ UB) a y * star ((UA ⊗ₖ UB) b y))]
    exact mul_kronecker_conjTranspose hUA' hUB'
  let C₀ := projMeasCHSH PA0 PA1 PB2 PB3; let ρ' : Matrix (Σ p, n p) (Σ p, n p) 𝕜 := W * ρ * Wᴴ
  have hWM (M : Matrix (dA × dB) (dA × dB) 𝕜) : Uᴴ * M * U = W * M * Wᴴ := by simp [W]
  obtain ⟨hρ', htr_W⟩ := conj_density_trace hW (C := C₀) hρ
  have hOB2 := conj_dichotomicObs_blockDiagonal'
    (conj_binaryProjMeas_blockDiagonal' hPB2 hUB hPB2_eq)
  have hOB3 := conj_dichotomicObs_blockDiagonal'
    (conj_binaryProjMeas_blockDiagonal' hPB3 hUB hPB3_eq)
  have hUC₀ : Uᴴ * C₀ * U = Matrix.blockDiagonal' chshBlk := by
    dsimp only [C₀, projMeasCHSH]; rw [generalCHSH_def]; simp only [Matrix.mul_sub, Matrix.sub_mul]
    rw [conj_sigmaProd_kronecker UA UB (conj_dichotomicObs_blockDiagonal' hPA1_m) hOB2,
      conj_sigmaProd_kronecker UA UB (conj_dichotomicObs_blockDiagonal' hPA0_m) hOB2,
      conj_sigmaProd_kronecker UA UB (conj_dichotomicObs_blockDiagonal' hPA0_m) hOB3,
      conj_sigmaProd_kronecker UA UB (conj_dichotomicObs_blockDiagonal' hPA1_m) hOB3]
    simp only [← Matrix.blockDiagonal'_sub]; congr 1; funext p
    simp [chshBlk, projMeasCHSH, generalCHSH_def, jmA0, jmA1, jmB2, jmB3]
  have htr_eq : RCLike.re (ρ' * Matrix.blockDiagonal' chshBlk).trace = RCLike.re (ρ * C₀).trace :=
    congrArg RCLike.re (by rw [← hUC₀, hWM C₀]; exact htr_W)
  let A : ∀ p : BA × BB, Matrix (n p) (n p) 𝕜 := ρ'.blockDiag'
  have hA_psd (p : BA × BB) : (A p).PosSemidef := hρ'.posSemidef.submatrix (Sigma.mk p)
  obtain ⟨hsH, hsO, hsS, hsC, hsP⟩ := sigmaBlockProj_props (𝕜 := 𝕜) (n := n)
  have hcost_dpi : ∑ p : BA × BB, relEntPinchingCost lam (jmA0 p.1) (jmA1 p.1) (A p) ≤
      relEntPinchingCost lam PA0 PA1 ρ := by
    have hUB_one : UBᴴ * (1 : Matrix dB dB 𝕜) * UB = Matrix.blockDiagonal'
        (fun bB : BB ↦ (1 : Matrix (jordanDim bB) (jordanDim bB) 𝕜)) := by
      rw [Matrix.mul_one, hUB, ← Matrix.blockDiagonal'_one]; rfl
    have hterm_le (P : Fin 2 → Matrix dA dA 𝕜)
        (JM : ∀ bA : BA, Fin 2 → Matrix (jordanDim bA) (jordanDim bA) 𝕜)
        (hJM : ∀ bA, IsBinaryProjMeas (JM bA))
        (hUJM : ∀ x, UAᴴ * P x * UA = Matrix.blockDiagonal' (fun bA ↦ JM bA x)) :
        ∑ p : BA × BB, relativeEntropyBits (A p)
            (pinchingChannel (bipartitePinchingProj (dB := jordanDim p.2) (JM p.1)) (A p)) ≤
          relativeEntropyBits ρ (pinchingChannel (bipartitePinchingProj (dB := dB) P) ρ) := by
      let E (p : BA × BB) := bipartitePinchingProj (dB := jordanDim p.2) (JM p.1)
      let Etot (x : Fin 2) := Matrix.blockDiagonal' (fun p ↦ E p x)
      have hUE : Etot = fun x ↦ W * bipartitePinchingProj (dB := dB) P x * Wᴴ := by
        funext x; rw [← hWM]; simp only [Etot, E, bipartitePinchingProj_def]
        exact (conj_sigmaProd_kronecker UA UB (hUJM x) hUB_one).symm
      have hEH (p : BA × BB) := isHermitian_bipartitePinchingProj (dB := jordanDim p.2)
        (hJM p.1).isHermitian
      have hES (p : BA × BB) := sum_bipartitePinchingProj (dB := jordanDim p.2) (hJM p.1).sum_eq_one
      have hEtotH (x : Fin 2) : (Etot x).IsHermitian := isHermitian_blockDiagonal' (hEH · x)
      have hcomm : pinchingChannel (sigmaBlockProj 𝕜 n) (pinchingChannel Etot ρ') =
          pinchingChannel Etot (Matrix.blockDiagonal' A) := by
        rw [show Matrix.blockDiagonal' A = pinchingChannel (sigmaBlockProj 𝕜 n) ρ' from
          (hsP ρ').symm]; simp only [pinchingChannel_def, Matrix.mul_sum, Matrix.sum_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun p _ ↦
          by simpa only [Matrix.mul_assoc] using
            congr_arg₂ (· * ·) (congr_arg (· * ρ') (hsC p (E · x))) (hsC p (E · x)).symm
      have hdpi := relativeEntropyBits_pinchingChannel_le hsH hsO hsS hρ'.posSemidef
        (posSemidef_pinchingChannel hEtotH hρ'.posSemidef)
        (ker_pinchingChannel_le hEtotH (sum_blockDiagonal'_eq_one hES) hρ'.posSemidef)
      change relativeEntropyBits _ (pinchingChannel _ _) ≤ _ at hdpi
      rw [hsP] at hdpi; change relativeEntropyBits (Matrix.blockDiagonal' A) _ ≤
        relativeEntropyBits (W * ρ * Wᴴ) (pinchingChannel Etot (W * ρ * Wᴴ)) at hdpi
      rw [hcomm, relativeEntropyBits_pinchingChannel_blockDiagonal' hEH
        (fun p ↦ mul_bipartitePinchingProj (dB := jordanDim p.2) (hJM p.1).orth) hES hA_psd, hUE,
        relativeEntropyBits_pinchingChannel_conj hW] at hdpi; exact hdpi
    simp only [relEntPinchingCost_def, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (hterm_le PA0 jmA0
      (isBinaryProjMeas_jordan0 pA) hPA0_m) h0) (mul_le_mul_of_nonneg_left
      (hterm_le PA1 jmA1 (isBinaryProjMeas_jordan1 qA φA) hPA1_m) (sub_nonneg.mpr h1))
  let w (p : BA × BB) := RCLike.re (A p).trace
  have hw_nn (p : BA × BB) : 0 ≤ w p := (normState_props (hA_psd p)).1
  have hw_sum : ∑ p : BA × BB, w p = 1 := by
    have h2 := congrArg RCLike.re (show ρ'.trace = ∑ p : BA × BB, (A p).trace by
      simp [Matrix.trace, ← Finset.univ_sigma_univ, Finset.sum_sigma, A, Matrix.blockDiag'_apply])
    rw [hρ'.re_trace, map_sum] at h2; exact h2.symm
  let emb : Fin kA₂ × Fin kB₂ ↪ BA × BB := ⟨fun q ↦ (.inr q.1, .inr q.2), fun _ _ h ↦
    Prod.ext (Sum.inr.inj (Prod.mk.inj h).1) (Sum.inr.inj (Prod.mk.inj h).2)⟩
  let qubitSet : Finset (BA × BB) := Finset.univ.map emb; let commSet := qubitSetᶜ
  let Aq : Fin kA₂ × Fin kB₂ → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 :=
    fun q ↦ A (.inr q.1, .inr q.2)
  let η (q : Fin kA₂ × Fin kB₂) := RCLike.re (Aq q).trace; let ρBlock (q) := normState (Aq q)
  have hAq_pr (q : Fin kA₂ × Fin kB₂) := normState_props (A := Aq q) (hA_psd (.inr q.1, .inr q.2))
  let TComm := ∑ p ∈ commSet, RCLike.re (A p * chshBlk p).trace
  let ηComm : ℝ := ∑ p ∈ commSet, w p; let SComm := if ηComm = 0 then 0 else TComm / ηComm
  have hsplit_sum (f : BA × BB → ℝ) : ∑ p : BA × BB, f p =
      (∑ q : Fin kA₂ × Fin kB₂, f (.inr q.1, .inr q.2)) + ∑ p ∈ commSet, f p := by
    rw [← Finset.sum_add_sum_compl qubitSet f, Finset.sum_map]; rfl
  have hcomm_tr_le (p : BA × BB) (hp : p ∈ commSet) :
      |RCLike.re (A p * chshBlk p).trace| ≤ 2 * w p := by
    obtain ⟨hw0, hdm_p, hAp⟩ := normState_props (hA_psd p)
    have h1d {M N : Matrix (Fin 1) (Fin 1) 𝕜} : M * N = N * M := by
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, mul_comm]
    obtain ⟨hA0h, hA0s⟩ := dichotomicObs_props (isBinaryProjMeas_jordan0 (𝕜 := 𝕜) pA p.1)
    obtain ⟨hA1h, hA1s⟩ := dichotomicObs_props (isBinaryProjMeas_jordan1 (𝕜 := 𝕜) qA φA p.1)
    obtain ⟨hB2h, hB2s⟩ := dichotomicObs_props (isBinaryProjMeas_jordan0 (𝕜 := 𝕜) pB p.2)
    obtain ⟨hB3h, hB3s⟩ := dichotomicObs_props (isBinaryProjMeas_jordan1 (𝕜 := 𝕜) qB φB p.2)
    have hbd : |RCLike.re (normState (A p) * chshBlk p).trace| ≤ 2 := by
      refine abs_re_trace_mul_generalCHSH_le_two_of_commute hA0h hA1h hB2h hB3h
        hA0s hA1s hB2s hB3s ?_ hdm_p
      rcases p with ⟨k | i, l | j⟩ <;> [exact .inl h1d; exact .inl h1d; exact .inr h1d;
        exact False.elim ((Finset.mem_compl.mp hp)
          (Finset.mem_map.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩))]
    rw [hAp, Matrix.smul_mul, Matrix.trace_smul, RCLike.smul_re, abs_mul, abs_of_nonneg hw0,
      mul_comm]; exact mul_le_mul_of_nonneg_right hbd hw0
  have hTComm_abs : |TComm| ≤ 2 * ηComm := (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum hcomm_tr_le).trans_eq (Finset.mul_sum _ _ _).symm)
  have hηSComm : ηComm * SComm = TComm := by
    dsimp only [SComm]; split_ifs with h0c; · exact (abs_eq_zero.mp (le_antisymm
      (hTComm_abs.trans_eq (by rw [h0c, mul_zero])) (abs_nonneg _))).symm ▸ mul_zero ηComm
    · exact mul_div_cancel₀ TComm h0c
  have hSComm_le : |SComm| ≤ 2 := by
    dsimp only [SComm]; split_ifs with h0c; · norm_num
    have hpos : 0 < ηComm := lt_of_le_of_ne (Finset.sum_nonneg fun p _ ↦ hw_nn p) (Ne.symm h0c)
    rwa [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  have hcost_two_qubit : ∑ q : Fin kA₂ × Fin kB₂,
      η q * relEntPinchingCost lam ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
        ![angleProj 𝕜 (φA q.1), 1 - angleProj 𝕜 (φA q.1)] (ρBlock q) ≤
      relEntPinchingCost lam PA0 PA1 ρ := by
    have hcomm_nn : 0 ≤ ∑ p ∈ commSet, relEntPinchingCost lam (jmA0 p.1) (jmA1 p.1) (A p) :=
      Finset.sum_nonneg fun p _ ↦ relEntPinchingCost_nonneg h0 h1
        (isBinaryProjMeas_jordan0 pA p.1) (isBinaryProjMeas_jordan1 qA φA p.1) (hA_psd p)
    have hB (θ : ℝ) := isBinaryProjMeas_angleProj (𝕜 := 𝕜) θ
    have hsmul (q : Fin kA₂ × Fin kB₂) (θ : ℝ) := relativeEntropyBits_pinchingChannel_smul
      (isHermitian_bipartitePinchingProj (dB := Fin 2) (hB θ).isHermitian)
      (mul_bipartitePinchingProj (dB := Fin 2) (hB θ).orth)
      (sum_bipartitePinchingProj (dB := Fin 2) (hB θ).sum_eq_one)
      (hAq_pr q).1 (hAq_pr q).2.1.posSemidef
    refine (le_add_of_le_of_nonneg (le_of_eq <| Finset.sum_congr rfl fun q _ ↦ ?_)
      hcomm_nn).trans ((hsplit_sum _).symm.trans_le hcost_dpi)
    change _ = relEntPinchingCost (dA := Fin 2) (dB := Fin 2) lam
      (projMeas (jordanBlockMat0 𝕜 pA (.inr q.1)))
      (projMeas (jordanBlockMat1 𝕜 qA φA (.inr q.1))) (Aq q)
    rw [jordanBlockMat0_inr, jordanBlockMat1_inr, (hAq_pr q).2.2, relEntPinchingCost_def,
      relEntPinchingCost_def, hsmul q 0, hsmul q (φA q.1)]; ring
  refine ⟨kA₂, kB₂, φA, φB, η, ρBlock, ηComm, SComm, fun q ↦ (hAq_pr q).1,
    Finset.sum_nonneg fun p _ ↦ hw_nn p, (hsplit_sum w).symm.trans hw_sum, hφA, hφB,
    fun q ↦ (hAq_pr q).2.1, ?_, hSComm_le, hcost_two_qubit, ?_⟩
  · rw [← htr_eq, trace_mul_blockDiagonal', map_sum, hsplit_sum, hηSComm]
    congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_
    let Cq : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 := chshBlk (.inr q.1, .inr q.2)
    have hCq : Cq = twoQubitCHSH 𝕜 (φA q.1) (φB q.2) := by
      dsimp only [Cq, chshBlk, projMeasCHSH, n, jordanDim, jmA0, jmA1, jmB2, jmB3, projMeas]
      rw [jordanBlockMat0_inr, jordanBlockMat1_inr, jordanBlockMat0_inr, jordanBlockMat1_inr,
        twoQubitCHSH_def, angleObs_def, angleObs_def, angleObs_def]; rfl
    change η q * RCLike.re (ρBlock q * twoQubitCHSH 𝕜 (φA q.1) (φB q.2)).trace =
      RCLike.re (Aq q * Cq).trace
    rw [hCq, (hAq_pr q).2.2, Matrix.smul_mul, Matrix.trace_smul, RCLike.smul_re]
  · exact (Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left
      (cStarTwoQubitFull_le_relEntPinchingCost ⟨(hφA q.1).1.le, (hφA q.1).2.le⟩
        ⟨(hφB q.2).1.le, (hφB q.2).2.le⟩ (hAq_pr q).2.1 rfl h0 h1) (hAq_pr q).1).trans
      hcost_two_qubit
private lemma exists_score_ensemble {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hPA0 : IsBinaryProjMeas PA0) (hPA1 : IsBinaryProjMeas PA1) (hPB2 : IsBinaryProjMeas PB2)
    (hPB3 : IsBinaryProjMeas PB3) {ρ : Matrix (dA × dB) (dA × dB) 𝕜} (hρ : ρ.IsDensityMatrix) :
    ∃ (kA kB : ℕ) (w s : Option (Fin kA × Fin kB) → ℝ), (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      (∀ i, s i ∈ Set.Icc (-2 * Real.sqrt 2) (2 * Real.sqrt 2)) ∧
      (∑ i, w i * s i = RCLike.re (ρ * projMeasCHSH PA0 PA1 PB2 PB3).trace) ∧
      (∑ i, w i * (if 2 < s i then cStarTwoQubitFull 𝕜 lam (s i) else 0)) ≤
        relEntPinchingCost lam PA0 PA1 ρ := by
  obtain ⟨kA, kB, φA, φB, η, ρB, ηC, SC, hη, hηC, hsum, _, _, hdm, hS, hSC, _, hcost⟩ :=
    exists_bipartite_jordan_block_decomp h0 h1 hPA0 hPA1 hPB2 hPB3 hρ
  let sb (p : Fin kA × Fin kB) := RCLike.re (ρB p * twoQubitCHSH 𝕜 (φA p.1) (φB p.2)).trace
  let g (u : ℝ) := if 2 < u then cStarTwoQubitFull 𝕜 lam u else 0
  refine ⟨kA, kB, fun o ↦ Option.elim o ηC η, fun o ↦ Option.elim o SC sb,
    fun o ↦ by cases o <;> [exact hηC; exact hη _],
    by simp [Fintype.sum_option]; linarith [hsum], fun o ↦ ?_,
    by simp [Fintype.sum_option, sb]; linarith [hS], ?_⟩
  · have h2 := two_le_two_mul_sqrt_two; cases o with
    | none => obtain ⟨hl, hu⟩ := abs_le.mp hSC; exact ⟨by dsimp; linarith, by dsimp; linarith⟩
    | some p =>
      obtain ⟨hl, hu⟩ := abs_le.mp (abs_re_trace_mul_twoQubitCHSH_le (hdm p) _ _)
      exact ⟨by dsimp [sb]; linarith, hu⟩
  · change (∑ o, Option.elim o ηC η * g (Option.elim o SC sb)) ≤ _
    rw [Fintype.sum_option, Option.elim_none, Option.elim_none, show ηC * g SC = 0 by
      simp [g, not_lt.mpr (abs_le.mp hSC).2], zero_add]
    refine le_trans (Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left ?_ (hη p)) hcost
    dsimp only [Option.elim_some, g]; split_ifs <;>
      [exact le_rfl; exact cStarTwoQubitFull_nonneg h0 h1 (sb p)]
/-- **General-dimension Tsirelson bound**: `|Re Tr(ρ CHSH)| ≤ 2 √2` for any bipartite state `ρ`. -/
theorem abs_re_trace_mul_generalCHSH_le_tsirelson (hPA0 : IsBinaryProjMeas PA0)
    (hPA1 : IsBinaryProjMeas PA1) (hPB2 : IsBinaryProjMeas PB2) (hPB3 : IsBinaryProjMeas PB3)
    {ρ : Matrix (dA × dB) (dA × dB) 𝕜} (hρ : ρ.IsDensityMatrix) :
    |RCLike.re (ρ * projMeasCHSH PA0 PA1 PB2 PB3).trace| ≤ 2 * Real.sqrt 2 := by
  obtain ⟨kA, kB, w, s, hw, hsum, hs, hS, _⟩ :=
    exists_score_ensemble (lam := 1 / 2) (by norm_num) (by norm_num) hPA0 hPA1 hPB2 hPB3 hρ
  rw [← hS]; refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (by rw [← Finset.sum_mul, hsum, one_mul]))
  rw [abs_mul, abs_of_nonneg (hw i)]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [(hs i).1], (hs i).2⟩) (hw i)
/-- **Repaired atomic sub-probability measure reduction (`eqn89` repaired)**. -/
theorem exists_subprob_measure_jordan_reduction {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hPA0 : IsBinaryProjMeas PA0) (hPA1 : IsBinaryProjMeas PA1) (hPB2 : IsBinaryProjMeas PB2)
    (hPB3 : IsBinaryProjMeas PB3) {ρ : Matrix (dA × dB) (dA × dB) 𝕜} (hρ : ρ.IsDensityMatrix) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ (Set.Ioc 2 (2 * Real.sqrt 2))ᶜ = 0 ∧ μ Set.univ ≤ 1 ∧
      Integrable (fun x : ℝ ↦ x - 2) μ ∧
      RCLike.re (ρ * projMeasCHSH PA0 PA1 PB2 PB3).trace - 2 ≤ ∫ x, (x - 2) ∂μ ∧
      Integrable (cStarTwoQubitFull 𝕜 lam) μ ∧
      ∫ x, cStarTwoQubitFull 𝕜 lam x ∂μ ≤ relEntPinchingCost lam PA0 PA1 ρ := by
  obtain ⟨kA, kB, w, s, hw, hsum, hs, hS, hcost⟩ :=
    exists_score_ensemble h0 h1 hPA0 hPA1 hPB2 hPB3 hρ
  let t := Finset.univ.filter (fun i ↦ 2 < s i)
  obtain ⟨hw_le1, hexcess⟩ := excess_score_le_sum_pos_two (η := w) (s := s) (ηComm := 0)
    (SComm := 0) hw le_rfl (by simpa using hsum) (by simpa using hS) (by norm_num)
  obtain ⟨hμ_u, hsupp_fn, hint_fn⟩ := diracSum_props t (w := w) (x := s) (fun i _ ↦ hw i)
  have hμ_le1 : (∑ i ∈ t, ENNReal.ofReal (w i) • Measure.dirac (s i)) Set.univ ≤ 1 := by
    rw [hμ_u, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hw_le1
  refine ⟨_, ⟨lt_of_le_of_lt hμ_le1 ENNReal.one_lt_top⟩,
    hsupp_fn measurableSet_Ioc (fun i hi ↦ ⟨(Finset.mem_filter.mp hi).2, (hs i).2⟩),
    hμ_le1, (hint_fn _).1, (hint_fn (fun x ↦ x - 2)).2.symm ▸ hexcess, (hint_fn _).1, ?_⟩
  rw [(hint_fn _).2, show ∑ i ∈ t, w i * cStarTwoQubitFull 𝕜 lam (s i) =
    ∑ i ∈ t, w i * (if 2 < s i then cStarTwoQubitFull 𝕜 lam (s i) else 0) from
      Finset.sum_congr rfl fun i hi ↦ by have := (Finset.mem_filter.mp hi).2; split_ifs; rfl]
  exact (Finset.sum_le_univ_sum_of_nonneg fun i ↦ mul_nonneg (hw i) (by
    split_ifs <;> [exact cStarTwoQubitFull_nonneg h0 h1 _; exact le_rfl])).trans hcost
/-- **Full probability-measure Jordan reduction** on `[-2√2, 2√2]` with exact first moment `S`. -/
theorem exists_prob_measure_jordan_reduction {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hPA0 : IsBinaryProjMeas PA0) (hPA1 : IsBinaryProjMeas PA1) (hPB2 : IsBinaryProjMeas PB2)
    (hPB3 : IsBinaryProjMeas PB3) {ρ : Matrix (dA × dB) (dA × dB) 𝕜} (hρ : ρ.IsDensityMatrix) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      ν (Set.Icc (-2 * Real.sqrt 2) (2 * Real.sqrt 2))ᶜ = 0 ∧ Integrable id ν ∧
      (∫ x, x ∂ν) = RCLike.re (ρ * projMeasCHSH PA0 PA1 PB2 PB3).trace ∧
      Integrable (fun x : ℝ ↦ if 2 < x then cStarTwoQubitFull 𝕜 lam x else 0) ν ∧
      (∫ x, (if 2 < x then cStarTwoQubitFull 𝕜 lam x else 0) ∂ν) ≤
        relEntPinchingCost lam PA0 PA1 ρ := by
  obtain ⟨kA, kB, w, s, hw, hsum, hs, hS, hcost⟩ :=
    exists_score_ensemble h0 h1 hPA0 hPA1 hPB2 hPB3 hρ
  obtain ⟨hν_u, hsupp_fn, hint_fn⟩ := diracSum_props Finset.univ (w := w) (x := s) (fun i _ ↦ hw i)
  let g (u : ℝ) := if 2 < u then cStarTwoQubitFull 𝕜 lam u else 0
  refine ⟨_, ⟨by rw [hν_u, hsum, ENNReal.ofReal_one]⟩,
    hsupp_fn measurableSet_Icc (fun i _ ↦ hs i), (hint_fn id).1, ?_, (hint_fn g).1,
    (hint_fn g).2.trans_le hcost⟩
  change ∫ u, id u ∂_ = _; rw [(hint_fn id).2]; simpa only [id_eq] using hS
/-- **State-level convex lower-bound theorem (`eqn2444`–`eqn2458`)**. -/
theorem le_relEntPinchingCost_of_convex_lower_bound {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {Cbar : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Icc (-2 * Real.sqrt 2) (2 * Real.sqrt 2)) Cbar)
    (hle_two : ∀ s ∈ Set.Icc (-2 * Real.sqrt 2) 2, Cbar s ≤ 0)
    (hgt_two : ∀ s ∈ Set.Ioc 2 (2 * Real.sqrt 2), Cbar s ≤ cStarTwoQubitFull 𝕜 lam s)
    (hPA0 : IsBinaryProjMeas PA0) (hPA1 : IsBinaryProjMeas PA1) (hPB2 : IsBinaryProjMeas PB2)
    (hPB3 : IsBinaryProjMeas PB3) {ρ : Matrix (dA × dB) (dA × dB) 𝕜} (hρ : ρ.IsDensityMatrix) :
    Cbar (RCLike.re (ρ * projMeasCHSH PA0 PA1 PB2 PB3).trace) ≤
      relEntPinchingCost lam PA0 PA1 ρ := by
  obtain ⟨kA, kB, w, s, hw, hsum, hs, hS, hcost⟩ :=
    exists_score_ensemble h0 h1 hPA0 hPA1 hPB2 hPB3 hρ
  have hjensen := hconv.map_sum_le (t := Finset.univ) (fun i _ ↦ hw i) hsum (fun i _ ↦ hs i)
  simp only [smul_eq_mul] at hjensen; rw [← hS]
  refine hjensen.trans ((Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw i)).trans
    hcost); split_ifs with hi
  · exact hgt_two (s i) ⟨hi, (hs i).2⟩
  · exact hle_two (s i) ⟨(hs i).1, not_lt.mp hi⟩
/-- **General-dimension `C*(S)` convex lower-bound theorem (`eqn2457`–`eqn2458`)**. -/
theorem cStar_ge_of_convex_lower_bound {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {Cbar : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Icc (-2 * Real.sqrt 2) (2 * Real.sqrt 2)) Cbar)
    (hle_two : ∀ s ∈ Set.Icc (-2 * Real.sqrt 2) 2, Cbar s ≤ 0)
    (hgt_two : ∀ s ∈ Set.Ioc 2 (2 * Real.sqrt 2), Cbar s ≤ cStarTwoQubitFull 𝕜 lam s)
    (hPA0 : IsBinaryProjMeas PA0) (hPA1 : IsBinaryProjMeas PA1) (hPB2 : IsBinaryProjMeas PB2)
    (hPB3 : IsBinaryProjMeas PB3) {S : ℝ} (hfeas : ∃ ρ : Matrix (dA × dB) (dA × dB) 𝕜,
      ρ.IsDensityMatrix ∧ RCLike.re (ρ * projMeasCHSH PA0 PA1 PB2 PB3).trace = S) :
    Cbar S ≤ cStar lam PA0 PA1 (projMeasCHSH PA0 PA1 PB2 PB3) S := by
  obtain ⟨ρ₀, hρ₀, hS₀⟩ := hfeas; rw [cStar_def]
  refine le_csInf ⟨_, ⟨ρ₀, ⟨hρ₀, hS₀⟩, rfl⟩⟩ ?_; rintro _ ⟨ρ, ⟨hρ, rfl⟩, rfl⟩
  exact le_relEntPinchingCost_of_convex_lower_bound h0 h1 hconv hle_two hgt_two
    hPA0 hPA1 hPB2 hPB3 hρ
/-- Specialization of `cStar_ge_of_convex_lower_bound` to uniform basis choice `λ = 1 / 2`. -/
theorem cStar_half_ge_of_convex_lower_bound {Cbar : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Icc (-2 * Real.sqrt 2) (2 * Real.sqrt 2)) Cbar)
    (hle_two : ∀ s ∈ Set.Icc (-2 * Real.sqrt 2) 2, Cbar s ≤ 0)
    (hgt_two : ∀ s ∈ Set.Ioc 2 (2 * Real.sqrt 2), Cbar s ≤ cStarTwoQubit 𝕜 (1 / 2) s)
    (hPA0 : IsBinaryProjMeas PA0) (hPA1 : IsBinaryProjMeas PA1) (hPB2 : IsBinaryProjMeas PB2)
    (hPB3 : IsBinaryProjMeas PB3) {S : ℝ} (hfeas : ∃ ρ : Matrix (dA × dB) (dA × dB) 𝕜,
      ρ.IsDensityMatrix ∧ RCLike.re (ρ * projMeasCHSH PA0 PA1 PB2 PB3).trace = S) :
    Cbar S ≤ cStar (1 / 2) PA0 PA1 (projMeasCHSH PA0 PA1 PB2 PB3) S := by
  refine cStar_ge_of_convex_lower_bound (by norm_num) (by norm_num) hconv hle_two (fun s hs ↦ ?_)
    hPA0 hPA1 hPB2 hPB3 hfeas
  rw [cStarTwoQubitFull_two_inv ⟨by linarith [hs.1, Real.sqrt_nonneg 2], hs.2⟩]; exact hgt_two s hs
end BipartiteJordanReduction
end Papers.arxiv_2508_12938
end
