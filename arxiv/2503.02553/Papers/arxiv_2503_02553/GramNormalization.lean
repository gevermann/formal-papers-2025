module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Wang, Lasha Ephremidze, Ronaldo
   García Reyes, Pedro Valdes-Sosa, "Exponential Speedup of the Janashia-Lagvilava Matrix
   Spectral Factorization Algorithm", arXiv:2503.02553v1, https://arxiv.org/abs/2503.02553.
   Original paper copyright © 2025 Ying Wang, Lasha Ephremidze, Ronaldo García Reyes,
   Pedro Valdes-Sosa, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5; https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02553.HankelSystem

/-!
# Positive Definiteness and Normalization of the Gram Matrix (`arXiv:2503.02553`)

This module proves that the constant block-diagonal Gram matrix
$C_{\mathrm{raw}} = \widetilde{U_{\mathrm{raw}}}(z) U_{\mathrm{raw}}(z)$ constructed from the
block-Hankel linear system in `HankelSystem.lean` is Hermitian positive definite, constructs the
Hermitian inverse square root $A^{-1/2}$ of a positive-definite complex matrix via the spectral
theorem, and normalizes the raw polynomial solutions $U_{\mathrm{raw}}(z)$ to produce a
para-unitary matrix function $U(z)$ of the form (4.2) with $\det U(z) = 1$ for the base case
$f(z) = I_M$ of Theorem 1 (`main.tex:340-398`).
-/

public section

namespace Papers.arxiv_2503_02553

open Matrix LaurentPolynomial Complex
open scoped ComplexOrder

/-! ## Positive Definiteness of `jlRawGram` -/

private theorem coeff_zero_mul_laurentScalarAdjoint (p : LaurentPolynomial ℂ) :
    (p * laurentScalarAdjoint p).coeff 0 =
      ∑ m ∈ p.coeff.support, (Complex.normSq (p.coeff m) : ℂ) := by
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finsupp.sum]
  by_cases hmem : -m ∈ (laurentScalarAdjoint p).coeff.support
  · rw [Finset.sum_eq_single (-m)]
    · simp [Complex.mul_conj]
    · intro b _ hbm
      have hne : m + b ≠ 0 := by omega
      simp [hne]
    · intro hnot
      exact False.elim (hnot hmem)
  · exfalso
    apply hmem
    rw [Finsupp.mem_support_iff, coeff_laurentScalarAdjoint, neg_neg, star_ne_zero]
    exact Finsupp.mem_support_iff.mp hm

private theorem re_coeff_zero_laurentScalarAdjoint_mul_nonneg (p : LaurentPolynomial ℂ) :
    0 ≤ ((laurentScalarAdjoint p * p).coeff 0).re := by
  rw [mul_comm, coeff_zero_mul_laurentScalarAdjoint, Complex.re_sum]
  refine Finset.sum_nonneg fun m _ => ?_
  simp [Complex.normSq_nonneg]

private theorem eq_zero_of_re_coeff_zero_laurentScalarAdjoint_mul_eq_zero
    {p : LaurentPolynomial ℂ}
    (h : ((laurentScalarAdjoint p * p).coeff 0).re = 0) :
    p = 0 := by
  rw [mul_comm, coeff_zero_mul_laurentScalarAdjoint, Complex.re_sum] at h
  have hall : ∀ m ∈ p.coeff.support, Complex.normSq (p.coeff m) = 0 := by
    have hsum :
        (∑ m ∈ p.coeff.support, Complex.normSq (p.coeff m)) = 0 := by
      simpa using h
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun m _ => Complex.normSq_nonneg _)).mp hsum
  ext m
  by_cases hm : m ∈ p.coeff.support
  · exact Complex.normSq_eq_zero.mp (hall m hm)
  ·simpa using Finsupp.notMem_support_iff.mp hm

private theorem coeff_finset_sum_zero {ι : Type*} (s : Finset ι)
    (f : ι → LaurentPolynomial ℂ) :
    (∑ x ∈ s, f x).coeff 0 = ∑ x ∈ s, (f x).coeff 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha _ => simp

/-- If a sum of terms $\widetilde{W_i} W_i$ vanishes, then every $W_i$ is the zero Laurent
matrix polynomial. -/
theorem eq_zero_of_sum_laurentAdjoint_mul_eq_zero {ι : Type*} [Fintype ι] {M : ℕ}
    {W : ι → LaurentMatrix M}
    (hW : (∑ i : ι, laurentAdjoint (W i) * W i) = 0) :
    ∀ i : ι, W i = 0 := by
  intro i₀
  refine Matrix.ext fun a b => ?_
  have h0 : (((∑ i : ι, laurentAdjoint (W i) * W i) b b).coeff 0).re = 0 := by
    rw [hW]
    rfl
  simp only [Matrix.sum_apply, Matrix.mul_apply, laurentAdjoint_apply,
    coeff_finset_sum_zero, Complex.re_sum] at h0
  have houter :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun x _ =>
        re_coeff_zero_laurentScalarAdjoint_mul_nonneg (W i x b)).mp h0
  have hinner :=
    (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
      re_coeff_zero_laurentScalarAdjoint_mul_nonneg (W i₀ x b)).mp
      (houter i₀ (Finset.mem_univ _))
  exact eq_zero_of_re_coeff_zero_laurentScalarAdjoint_mul_eq_zero
    (hinner a (Finset.mem_univ _))

/-- If a constant block combination $\sum_j U_{\mathrm{raw}}(z)_{r,j} V_j$ vanishes for every
block row $r$, then $V_j = 0$ for all $j$. -/
theorem eq_zero_of_jlRawBlockMatrix_mul_laurentConst_eq_zero {M k : ℕ} (N : ℕ)
    {ζ : Fin k → LaurentMatrix M} (hζ : ∀ i : Fin k, ζ i ∈ laurentMinusN M N)
    {V : Fin (k + 1) → Matrix (Fin M) (Fin M) ℂ}
    (hV : ∀ r : Fin (k + 1),
      (∑ j : Fin (k + 1), jlRawBlockMatrix N ζ r j * laurentConst (V j)) = 0) :
    ∀ j : Fin (k + 1), V j = 0 := by
  have htop : ∀ i : Fin k,
      (∑ j : Fin (k + 1), jlRawPolys N ζ i.castSucc j * laurentConst (V j)) = 0 := by
    intro i
    have hi := hV i.castSucc
    simp only [jlRawBlockMatrix_castSucc] at hi
    exact hi
  have hlast :
      (∑ j : Fin (k + 1),
        laurentAdjoint (jlRawPolys N ζ (Fin.last k) j) * laurentConst (V j)) = 0 := by
    have hl := hV (Fin.last k)
    simp only [jlRawBlockMatrix_last] at hl
    exact hl
  have htop_adj : ∀ i : Fin k,
      (∑ j : Fin (k + 1),
        laurentConst (V j)ᴴ * laurentAdjoint (jlRawPolys N ζ i.castSucc j)) = 0 := by
    intro i
    have hadj := congr_arg laurentAdjoint (htop i)
    simp only [laurentAdjoint_sum, laurentAdjoint_mul, laurentAdjoint_laurentConst,
      laurentAdjoint_zero] at hadj
    exact hadj
  have hlast_adj :
      (∑ j : Fin (k + 1),
        laurentConst (V j)ᴴ * jlRawPolys N ζ (Fin.last k) j) = 0 := by
    have hadj := congr_arg laurentAdjoint hlast
    simp only [laurentAdjoint_sum, laurentAdjoint_mul, laurentAdjoint_laurentConst,
      laurentAdjoint_laurentAdjoint, laurentAdjoint_zero] at hadj
    exact hadj
  have h0 : -((0 : Fin (N + 1)).val : ℤ) = 0 := rfl
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · have h1 :
        laurentCoeff 0
          ((∑ i : Fin k,
              ζ i * (∑ j : Fin (k + 1), jlRawPolys N ζ i.castSucc j * laurentConst (V j))) +
            (∑ j : Fin (k + 1),
              laurentAdjoint (jlRawPolys N ζ (Fin.last k) j) * laurentConst (V j))) = 0 := by
      simp only [htop, hlast, mul_zero, Finset.sum_const_zero, add_zero, laurentCoeff_zero]
    have h2 :
        ((∑ i : Fin k,
            ζ i * (∑ j : Fin (k + 1), jlRawPolys N ζ i.castSucc j * laurentConst (V j))) +
          (∑ j : Fin (k + 1),
            laurentAdjoint (jlRawPolys N ζ (Fin.last k) j) * laurentConst (V j))) =
        ∑ j : Fin (k + 1),
          ((∑ i : Fin k, ζ i * jlRawPolys N ζ i.castSucc j) +
            laurentAdjoint (jlRawPolys N ζ (Fin.last k) j)) * laurentConst (V j) := by
      have hswap :
          (∑ i : Fin k,
            ζ i * (∑ j : Fin (k + 1), jlRawPolys N ζ i.castSucc j * laurentConst (V j))) =
          ∑ j : Fin (k + 1),
            (∑ i : Fin k, ζ i * jlRawPolys N ζ i.castSucc j) * laurentConst (V j) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      rw [hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [add_mul]
    rw [h2, laurentCoeff_sum] at h1
    have h3 :
        (∑ j : Fin (k + 1),
          laurentCoeff 0
            (((∑ i : Fin k, ζ i * jlRawPolys N ζ i.castSucc j) +
              laurentAdjoint (jlRawPolys N ζ (Fin.last k) j)) * laurentConst (V j))) =
        V (Fin.last k) := by
      rw [Finset.sum_eq_single (Fin.last k)]
      · rw [laurentCoeff_mul_laurentConst, ← h0,
          laurentCoeff_neg_jlRawPolys_last N hζ (Fin.last k) 0]
        simp
      · intro s _ hs
        rw [laurentCoeff_mul_laurentConst, ← h0,
          laurentCoeff_neg_jlRawPolys_last N hζ s 0]
        have hne : Fin.last k ≠ s := Ne.symm hs
        simp [hne]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))
    rw [← h3, h1]
  · have h1 :
        laurentCoeff 0
          ((∑ j : Fin (k + 1), laurentConst (V j)ᴴ * jlRawPolys N ζ (Fin.last k) j) * ζ i -
            (∑ j : Fin (k + 1),
              laurentConst (V j)ᴴ * laurentAdjoint (jlRawPolys N ζ i.castSucc j))) = 0 := by
      simp only [hlast_adj, htop_adj i, zero_mul, sub_self, laurentCoeff_zero]
    have h2 :
        ((∑ j : Fin (k + 1), laurentConst (V j)ᴴ * jlRawPolys N ζ (Fin.last k) j) * ζ i -
          (∑ j : Fin (k + 1),
            laurentConst (V j)ᴴ * laurentAdjoint (jlRawPolys N ζ i.castSucc j))) =
        ∑ j : Fin (k + 1),
          laurentConst (V j)ᴴ *
            (jlRawPolys N ζ (Fin.last k) j * ζ i -
              laurentAdjoint (jlRawPolys N ζ i.castSucc j)) := by
      simp only [Finset.sum_mul, ← Finset.sum_sub_distrib, mul_sub, mul_assoc]
    rw [h2, laurentCoeff_sum] at h1
    have h3 :
        (∑ j : Fin (k + 1),
          laurentCoeff 0
            (laurentConst (V j)ᴴ *
              (jlRawPolys N ζ (Fin.last k) j * ζ i -
                laurentAdjoint (jlRawPolys N ζ i.castSucc j)))) =
        -(V i.castSucc)ᴴ := by
      rw [Finset.sum_eq_single i.castSucc]
      · rw [laurentCoeff_laurentConst_mul, ← h0,
          laurentCoeff_neg_jlRawPolys_first N hζ i.castSucc i 0]
        simp
      · intro s _ hs
        rw [laurentCoeff_laurentConst_mul, ← h0,
          laurentCoeff_neg_jlRawPolys_first N hζ s i 0]
        have hne : i.castSucc ≠ s := Ne.symm hs
        simp [hne]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))
    rw [h3, neg_eq_zero, Matrix.conjTranspose_eq_zero] at h1
    exact h1

/-- The flattened Gram matrix `flattenBlock (jlRawGram N ζ)` is positive semidefinite. -/
theorem flattenBlock_jlRawGram_posSemidef {M k : ℕ} (N : ℕ)
    {ζ : Fin k → LaurentMatrix M} (hζ : ∀ i : Fin k, ζ i ∈ laurentMinusN M N) :
    (flattenBlock (jlRawGram N ζ)).PosSemidef := by
  have h1 : (1 : ℂ) ≠ 0 := one_ne_zero
  have hnorm1 : ‖(1 : ℂ)‖ = 1 := norm_one
  have hblock :
      blockLaurentAdjoint (jlRawBlockMatrix N ζ) * jlRawBlockMatrix N ζ =
        Matrix.of fun r j => laurentConst (jlRawGram N ζ r j) := by
    refine Matrix.ext fun r j => ?_
    exact blockLaurentAdjoint_mul_jlRawBlockMatrix_apply N hζ r j
  have hflat :
      laurentEval
          (flattenBlock (blockLaurentAdjoint (jlRawBlockMatrix N ζ) * jlRawBlockMatrix N ζ)) 1 =
        flattenBlock (jlRawGram N ζ) := by
    rw [hblock]
    ext ⟨r, a⟩ ⟨j, b⟩
    simp only [laurentEval_apply, flattenBlock_apply, Matrix.of_apply]
    rw [← laurentEval_apply, laurentEval_laurentConst]
  rw [flattenBlock_mul, flattenBlock_blockLaurentAdjoint,
    laurentEval_mul _ _ h1, laurentEval_laurentAdjoint_of_norm_eq_one _ hnorm1] at hflat
  rw [← hflat]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- The flattened Gram matrix `flattenBlock (jlRawGram N ζ)` is Hermitian positive definite. -/
theorem flattenBlock_jlRawGram_posDef {M k : ℕ} (N : ℕ)
    {ζ : Fin k → LaurentMatrix M} (hζ : ∀ i : Fin k, ζ i ∈ laurentMinusN M N) :
    (flattenBlock (jlRawGram N ζ)).PosDef := by
  rw [(flattenBlock_jlRawGram_posSemidef N hζ).posDef_iff_mulVec_injective]
  intro v₁ v₂ hv
  have hv0 : (flattenBlock (jlRawGram N ζ)).mulVec (v₁ - v₂) = 0 := by
    rw [Matrix.mulVec_sub, hv, sub_self]
  suffices hdiff : v₁ - v₂ = 0 by exact sub_eq_zero.mp hdiff
  generalize v₁ - v₂ = v at hv0
  ext ⟨j₀, a₀⟩
  let V : Fin (k + 1) → Matrix (Fin M) (Fin M) ℂ :=
    fun j => Matrix.of fun a b => if b = a₀ then v (j, a) else 0
  have hCV : ∀ r : Fin (k + 1), (∑ j : Fin (k + 1), jlRawGram N ζ r j * V j) = 0 := by
    intro r
    ext a b
    simp only [Matrix.sum_apply, Matrix.mul_apply, V, Matrix.of_apply, Matrix.zero_apply]
    by_cases hb : b = a₀
    · subst hb
      simp only [↓reduceIte]
      have hrow := congr_fun hv0 (r, a)
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, flattenBlock_apply,
        Pi.zero_apply] at hrow
      exact hrow
    · simp [hb]
  let W : Fin (k + 1) → LaurentMatrix M :=
    fun i => ∑ j : Fin (k + 1), jlRawBlockMatrix N ζ i j * laurentConst (V j)
  have hW_sum : (∑ i : Fin (k + 1), laurentAdjoint (W i) * W i) = 0 := by
    have hcalc :
        (∑ i : Fin (k + 1), laurentAdjoint (W i) * W i) =
          ∑ r : Fin (k + 1),
            laurentConst (V r)ᴴ *
              (∑ j : Fin (k + 1),
                (∑ i : Fin (k + 1),
                  laurentAdjoint (jlRawBlockMatrix N ζ i r) * jlRawBlockMatrix N ζ i j) *
                  laurentConst (V j)) := by
      simp_rw [W, laurentAdjoint_sum, laurentAdjoint_mul, laurentAdjoint_laurentConst,
        Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
    rw [hcalc]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hinner :
        (∑ j : Fin (k + 1),
          (∑ i : Fin (k + 1),
            laurentAdjoint (jlRawBlockMatrix N ζ i r) * jlRawBlockMatrix N ζ i j) *
            laurentConst (V j)) =
          laurentConst (∑ j : Fin (k + 1), jlRawGram N ζ r j * V j) := by
      simp_rw [sum_laurentAdjoint_jlRawBlockMatrix_mul N hζ r, ← laurentConst_mul]
      induction (Finset.univ : Finset (Fin (k + 1))) using Finset.cons_induction with
      | empty => simp
      | cons j s hj ih => rw [Finset.sum_cons, Finset.sum_cons, laurentConst_add, ih]
    rw [hinner, hCV r, laurentConst_zero, mul_zero]
  have hW0 : ∀ i : Fin (k + 1), W i = 0 :=
    eq_zero_of_sum_laurentAdjoint_mul_eq_zero hW_sum
  have hV0 : ∀ j : Fin (k + 1), V j = 0 :=
    eq_zero_of_jlRawBlockMatrix_mul_laurentConst_eq_zero N hζ hW0
  have hja := congr_fun (congr_fun (hV0 j₀) a₀) a₀
  simpa [V] using hja

/-- The top-left $k \times k$ block submatrix $C_{\mathrm{top}}$ of `jlRawGram N ζ`. -/
noncomputable def jlTopGram {M k : ℕ} (N : ℕ) (ζ : Fin k → LaurentMatrix M) :
    Matrix (Fin k) (Fin k) (Matrix (Fin M) (Fin M) ℂ) :=
  Matrix.of fun i j => jlRawGram N ζ i.castSucc j.castSucc

/-- The bottom-right $M \times M$ block $a_{mm,0}$ of `jlRawGram N ζ`. -/
noncomputable def jlBotGram {M k : ℕ} (N : ℕ) (ζ : Fin k → LaurentMatrix M) :
    Matrix (Fin M) (Fin M) ℂ :=
  jlRawGram N ζ (Fin.last k) (Fin.last k)

theorem flattenBlock_jlTopGram_posDef {M k : ℕ} (N : ℕ)
    {ζ : Fin k → LaurentMatrix M} (hζ : ∀ i : Fin k, ζ i ∈ laurentMinusN M N) :
    (flattenBlock (jlTopGram N ζ)).PosDef := by
  let e : Fin k × Fin M → Fin (k + 1) × Fin M := fun ia => (ia.1.castSucc, ia.2)
  have he : Function.Injective e := by
    intro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ h
    simp only [e, Prod.mk.injEq, Fin.castSucc_inj] at h
    ext <;> simp [h]
  have hsub :
      (flattenBlock (jlRawGram N ζ)).submatrix e e = flattenBlock (jlTopGram N ζ) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp [jlTopGram, e]
  rw [← hsub]
  exact (flattenBlock_jlRawGram_posDef N hζ).submatrix he

theorem jlBotGram_posDef {M k : ℕ} (N : ℕ)
    {ζ : Fin k → LaurentMatrix M} (hζ : ∀ i : Fin k, ζ i ∈ laurentMinusN M N) :
    (jlBotGram N ζ).PosDef := by
  let e : Fin M → Fin (k + 1) × Fin M := fun a => (Fin.last k, a)
  have he : Function.Injective e := by
    intro a₁ a₂ h
    exact (Prod.mk.injEq _ _ _ _).mp h |>.2
  have hsub :
      (flattenBlock (jlRawGram N ζ)).submatrix e e = jlBotGram N ζ := by
    ext a b
    simp [jlBotGram, e]
  rw [← hsub]
  exact (flattenBlock_jlRawGram_posDef N hζ).submatrix he

/-! ## Hermitian Inverse Square Root of a Positive-Definite Matrix -/

/-- The Hermitian inverse square root $A^{-1/2} = U \mathrm{diag}(\lambda_i^{-1/2}) U^H$
of a positive-definite complex matrix $A$ constructed via the spectral theorem. -/
noncomputable def posDefInvSqrt {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) : Matrix n n ℂ :=
  (hA.1.eigenvectorUnitary : Matrix n n ℂ) *
    Matrix.diagonal (fun i => ((Real.sqrt (hA.1.eigenvalues i))⁻¹ : ℂ)) *
    (hA.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ

@[simp]
theorem conjTranspose_posDefInvSqrt {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) :
    (posDefInvSqrt hA)ᴴ = posDefInvSqrt hA := by
  dsimp [posDefInvSqrt]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hdiag :
      (Matrix.diagonal (fun i : n => ((Real.sqrt (hA.1.eigenvalues i))⁻¹ : ℂ)))ᴴ =
        Matrix.diagonal (fun i : n => ((Real.sqrt (hA.1.eigenvalues i))⁻¹ : ℂ)) := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp
    · have hji : j ≠ i := Ne.symm h
      simp [h, hji]
  rw [hdiag]

theorem conjTranspose_posDefInvSqrt_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) :
    (posDefInvSqrt hA)ᴴ * A * posDefInvSqrt hA = 1 := by
  rw [conjTranspose_posDefInvSqrt]
  let U : Matrix n n ℂ := (hA.1.eigenvectorUnitary : Matrix n n ℂ)
  let D : Matrix n n ℂ :=
    Matrix.diagonal (fun i : n => ((Real.sqrt (hA.1.eigenvalues i))⁻¹ : ℂ))
  let Λ : Matrix n n ℂ :=
    Matrix.diagonal (fun i : n => (hA.1.eigenvalues i : ℂ))
  have hspec : A = U * Λ * Uᴴ := by
    have hs := hA.1.spectral_theorem
    simpa [U, Λ, Function.comp_def, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using hs
  have hU_star_mul : Uᴴ * U = 1 := by
    change star (hA.1.eigenvectorUnitary : Matrix n n ℂ) *
      (hA.1.eigenvectorUnitary : Matrix n n ℂ) = 1
    exact Unitary.coe_star_mul_self hA.1.eigenvectorUnitary
  have hU_mul_star : U * Uᴴ = 1 := by
    change (hA.1.eigenvectorUnitary : Matrix n n ℂ) *
      star (hA.1.eigenvectorUnitary : Matrix n n ℂ) = 1
    exact Unitary.coe_mul_star_self hA.1.eigenvectorUnitary
  have hDΛD : D * Λ * D = 1 := by
    dsimp [D, Λ]
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    have hdiag1 :
        (fun i : n =>
          ((Real.sqrt (hA.1.eigenvalues i))⁻¹ : ℂ) *
            (hA.1.eigenvalues i : ℂ) *
            ((Real.sqrt (hA.1.eigenvalues i))⁻¹ : ℂ)) =
        fun _ => (1 : ℂ) := by
      funext i
      have hpos : 0 < hA.1.eigenvalues i := hA.eigenvalues_pos i
      have hsqrt_ne : (Real.sqrt (hA.1.eigenvalues i) : ℂ) ≠ 0 := by
        exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr hpos)
      have hsq :
          (Real.sqrt (hA.1.eigenvalues i) : ℂ) *
            (Real.sqrt (hA.1.eigenvalues i) : ℂ) =
          (hA.1.eigenvalues i : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (le_of_lt hpos)
      rw [← hsq]
      field_simp [hsqrt_ne]
    rw [hdiag1, Matrix.diagonal_one]
  change (U * D * Uᴴ) * A * (U * D * Uᴴ) = 1
  rw [hspec]
  calc
    (U * D * Uᴴ) * (U * Λ * Uᴴ) * (U * D * Uᴴ)
        = U * D * (Uᴴ * U) * Λ * (Uᴴ * U) * D * Uᴴ := by
          simp only [Matrix.mul_assoc]
    _ = U * (D * Λ * D) * Uᴴ := by
          rw [hU_star_mul, Matrix.mul_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [hDΛD, Matrix.mul_one, hU_mul_star]

theorem det_posDefInvSqrt_pos_real {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) :
    ∃ r : ℝ, 0 < r ∧ (posDefInvSqrt hA).det = (r : ℂ) := by
  let U : Matrix n n ℂ := (hA.1.eigenvectorUnitary : Matrix n n ℂ)
  let D : Matrix n n ℂ :=
    Matrix.diagonal (fun i : n => ((Real.sqrt (hA.1.eigenvalues i))⁻¹ : ℂ))
  refine ⟨∏ i : n, (Real.sqrt (hA.1.eigenvalues i))⁻¹, ?_, ?_⟩
  · refine Finset.prod_pos fun i _ => ?_
    exact inv_pos.mpr (Real.sqrt_pos.mpr (hA.eigenvalues_pos i))
  · change (U * D * Uᴴ).det = _
    have hU_mul_star : U * Uᴴ = 1 := by
      change (hA.1.eigenvectorUnitary : Matrix n n ℂ) *
        star (hA.1.eigenvectorUnitary : Matrix n n ℂ) = 1
      exact Unitary.coe_mul_star_self hA.1.eigenvectorUnitary
    have hdetU : U.det * Uᴴ.det = 1 := by
      rw [← Matrix.det_mul, hU_mul_star, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, hdetU, one_mul]
    dsimp [D]
    rw [Matrix.det_diagonal]
    push_cast
    rfl

theorem det_posDef_pos_real {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) :
    ∃ r : ℝ, 0 < r ∧ A.det = (r : ℂ) := by
  let U : Matrix n n ℂ := (hA.1.eigenvectorUnitary : Matrix n n ℂ)
  let Λ : Matrix n n ℂ :=
    Matrix.diagonal (fun i : n => (hA.1.eigenvalues i : ℂ))
  have hspec : A = U * Λ * Uᴴ := by
    have hs := hA.1.spectral_theorem
    simpa [U, Λ, Function.comp_def, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using hs
  refine ⟨∏ i : n, hA.1.eigenvalues i, ?_, ?_⟩
  · refine Finset.prod_pos fun i _ => hA.eigenvalues_pos i
  · have hdetA : A.det = (U * Λ * Uᴴ).det := congr_arg Matrix.det hspec
    rw [hdetA]
    have hU_mul_star : U * Uᴴ = 1 := by
      change (hA.1.eigenvectorUnitary : Matrix n n ℂ) *
        star (hA.1.eigenvectorUnitary : Matrix n n ℂ) = 1
      exact Unitary.coe_mul_star_self hA.1.eigenvectorUnitary
    have hdetU : U.det * Uᴴ.det = 1 := by
      rw [← Matrix.det_mul, hU_mul_star, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, hdetU, one_mul]
    dsimp [Λ]
    rw [Matrix.det_diagonal]
    push_cast
    rfl

/-! ## Normalized Para-Unitary Polynomial Block Matrix $U_0(z)$ -/

/-- The constant block-matrix normalization factor
$C_{\mathrm{raw}}^{-1/2} =
\mathrm{unflattenBlock}\big((\mathrm{flattenBlock}(C_{\mathrm{raw}}))^{-1/2}\big)$. -/
noncomputable def jlNormFactor {M k : ℕ} (N : ℕ)
    {ζ : Fin k → LaurentMatrix M} (hζ : ∀ i : Fin k, ζ i ∈ laurentMinusN M N) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) (Matrix (Fin M) (Fin M) ℂ) :=
  unflattenBlock (posDefInvSqrt (flattenBlock_jlRawGram_posDef N hζ))

@[simp]
theorem flattenBlock_jlNormFactor {M k : ℕ} (N : ℕ)
    {ζ : Fin k → LaurentMatrix M} (hζ : ∀ i : Fin k, ζ i ∈ laurentMinusN M N) :
    flattenBlock (jlNormFactor N hζ) =
      posDefInvSqrt (flattenBlock_jlRawGram_posDef N hζ) := by
  simp [jlNormFactor]

theorem conjTranspose_flattenBlock_jlNormFactor_mul_jlRawGram {M k : ℕ} (N : ℕ)
    {ζ : Fin k → LaurentMatrix M} (hζ : ∀ i : Fin k, ζ i ∈ laurentMinusN M N) :
    (flattenBlock (jlNormFactor N hζ))ᴴ *
      flattenBlock (jlRawGram N ζ) *
      flattenBlock (jlNormFactor N hζ) = 1 := by
  rw [flattenBlock_jlNormFactor]
  exact conjTranspose_posDefInvSqrt_mul_self (flattenBlock_jlRawGram_posDef N hζ)

theorem det_flattenBlock_jlNormFactor_pos_real {M k : ℕ} (N : ℕ)
    {ζ : Fin k → LaurentMatrix M} (hζ : ∀ i : Fin k, ζ i ∈ laurentMinusN M N) :
    ∃ r : ℝ, 0 < r ∧ (flattenBlock (jlNormFactor N hζ)).det = (r : ℂ) := by
  rw [flattenBlock_jlNormFactor]
  exact det_posDefInvSqrt_pos_real (flattenBlock_jlRawGram_posDef N hζ)

/-- The normalized polynomial blocks $u_{i,j}(z) \in \mathcal{P}^+_N(M)$ obtained by multiplying
`jlRawBlockMatrix N ζ` on the right by the constant matrix `jlNormFactor N hζ`. -/
noncomputable def jlNormPolys {M k : ℕ} (N : ℕ)
    {ζ : Fin k → LaurentMatrix M} (hζ : ∀ i : Fin k, ζ i ∈ laurentMinusN M N)
    (i j : Fin (k + 1)) : LaurentMatrix M :=
  if i.val < k then
    ∑ r : Fin (k + 1),
      jlRawPolys N ζ i r * laurentConst (jlNormFactor N hζ r j)
  else
    ∑ r : Fin (k + 1),
      laurentConst ((jlNormFactor N hζ r j)ᴴ) * jlRawPolys N ζ i r

theorem mul_laurentConst_mem_laurentPlusN {M N : ℕ} {P : LaurentMatrix M}
    (hP : P ∈ laurentPlusN M N) (A : Matrix (Fin M) (Fin M) ℂ) :
    P * laurentConst A ∈ laurentPlusN M N := by
  have h1 : P ∈ laurentPolySet M 0 N := by
    rw [mem_laurentPolySet_iff]
    simpa using (mem_laurentPlusN_iff.mp hP)
  have h2 : laurentConst A ∈ laurentPolySet M 0 0 := laurentConst_mem_laurentPolySet M 0 0 A
  have hmul := mul_mem_laurentPolySet h1 h2
  rw [mem_laurentPlusN_iff]
  simpa using (mem_laurentPolySet_iff.mp hmul)

theorem laurentConst_mul_mem_laurentPlusN {M N : ℕ} (A : Matrix (Fin M) (Fin M) ℂ)
    {P : LaurentMatrix M} (hP : P ∈ laurentPlusN M N) :
    laurentConst A * P ∈ laurentPlusN M N := by
  have h1 : laurentConst A ∈ laurentPolySet M 0 0 := laurentConst_mem_laurentPolySet M 0 0 A
  have h2 : P ∈ laurentPolySet M 0 N := by
    rw [mem_laurentPolySet_iff]
    simpa using (mem_laurentPlusN_iff.mp hP)
  have hmul := mul_mem_laurentPolySet h1 h2
  rw [mem_laurentPlusN_iff]
  simpa using (mem_laurentPolySet_iff.mp hmul)

theorem sum_mem_laurentPlusN {ι : Type*} {M N : ℕ} (s : Finset ι)
    {f : ι → LaurentMatrix M} (hf : ∀ i ∈ s, f i ∈ laurentPlusN M N) :
    (∑ i ∈ s, f i) ∈ laurentPlusN M N := by
  rw [mem_laurentPlusN_iff]
  intro n hn
  rw [laurentCoeff_sum, Finset.sum_eq_zero]
  intro i hi
  exact (mem_laurentPlusN_iff.mp (hf i hi)) n hn

theorem jlNormPolys_mem_laurentPlusN {M k : ℕ} (N : ℕ)
    {ζ : Fin k → LaurentMatrix M} (hζ : ∀ i : Fin k, ζ i ∈ laurentMinusN M N)
    (i j : Fin (k + 1)) :
    jlNormPolys N hζ i j ∈ laurentPlusN M N := by
  dsimp [jlNormPolys]
  split_ifs
  · refine sum_mem_laurentPlusN Finset.univ fun r _ => ?_
    exact mul_laurentConst_mem_laurentPlusN (jlRawPolys_mem_laurentPlusN N ζ i r) _
  · refine sum_mem_laurentPlusN Finset.univ fun r _ => ?_
    exact laurentConst_mul_mem_laurentPlusN _ (jlRawPolys_mem_laurentPlusN N ζ i r)

/-- The block matrix `jlParaUnitaryBlockMatrix (jlNormPolys N hζ)` of Equation (4.2) equals
`jlRawBlockMatrix N ζ * (jlNormFactor N hζ).map laurentConst`. -/
theorem jlParaUnitaryBlockMatrix_jlNormPolys {M k : ℕ} (N : ℕ)
    {ζ : Fin k → LaurentMatrix M} (hζ : ∀ i : Fin k, ζ i ∈ laurentMinusN M N) :
    jlParaUnitaryBlockMatrix (jlNormPolys N hζ) =
      jlRawBlockMatrix N ζ * (jlNormFactor N hζ).map laurentConst := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply]
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i₀, rfl⟩ | rfl
  · simp [jlParaUnitaryBlockMatrix_castSucc, jlNormPolys, i₀.isLt, jlRawBlockMatrix_castSucc]
  · rw [jlParaUnitaryBlockMatrix_last]
    dsimp [jlNormPolys]
    simp only [lt_self_iff_false, ↓reduceIte, laurentAdjoint_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [laurentAdjoint_mul, laurentAdjoint_laurentConst, Matrix.conjTranspose_conjTranspose,
      jlRawBlockMatrix_last]

@[simp]
theorem flattenBlock_map_laurentConst {m n p q : Type*}
    (W : Matrix m n (Matrix p q ℂ)) :
    flattenBlock (W.map laurentConst) = laurentConst (flattenBlock W) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp

theorem laurentAdjoint_flattenBlock_jlRawBlockMatrix_mul_self {M k : ℕ} (N : ℕ)
    {ζ : Fin k → LaurentMatrix M} (hζ : ∀ i : Fin k, ζ i ∈ laurentMinusN M N) :
    laurentAdjoint (flattenBlock (jlRawBlockMatrix N ζ)) *
      flattenBlock (jlRawBlockMatrix N ζ) =
        laurentConst (flattenBlock (jlRawGram N ζ)) := by
  refine Matrix.ext fun ⟨r, a⟩ ⟨j, b⟩ => ?_
  have h := sum_laurentAdjoint_jlRawBlockMatrix_mul N hζ r j
  have h1 := congr_fun (congr_fun h a) b
  simpa [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type] using h1

theorem laurentAdjoint_flattenBlock_jlParaUnitaryBlockMatrix_jlNormPolys_mul_self
    {M k : ℕ} (N : ℕ)
    {ζ : Fin k → LaurentMatrix M} (hζ : ∀ i : Fin k, ζ i ∈ laurentMinusN M N) :
    laurentAdjoint (flattenBlock (jlParaUnitaryBlockMatrix (jlNormPolys N hζ))) *
      flattenBlock (jlParaUnitaryBlockMatrix (jlNormPolys N hζ)) = 1 := by
  rw [jlParaUnitaryBlockMatrix_jlNormPolys N hζ, flattenBlock_mul,
    flattenBlock_map_laurentConst, laurentAdjoint_mul, laurentAdjoint_laurentConst]
  have hassoc :
      laurentConst (flattenBlock (jlNormFactor N hζ))ᴴ *
          laurentAdjoint (flattenBlock (jlRawBlockMatrix N ζ)) *
          (flattenBlock (jlRawBlockMatrix N ζ) *
            laurentConst (flattenBlock (jlNormFactor N hζ))) =
        laurentConst (flattenBlock (jlNormFactor N hζ))ᴴ *
          (laurentAdjoint (flattenBlock (jlRawBlockMatrix N ζ)) *
            flattenBlock (jlRawBlockMatrix N ζ)) *
          laurentConst (flattenBlock (jlNormFactor N hζ)) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, laurentAdjoint_flattenBlock_jlRawBlockMatrix_mul_self N hζ,
    ← laurentConst_mul, ← laurentConst_mul,
    conjTranspose_flattenBlock_jlNormFactor_mul_jlRawGram N hζ, laurentConst_one]

/-- The flattened normalized block matrix `jlParaUnitaryBlockMatrix (jlNormPolys N hζ)` is
para-unitary (`main.tex:283-290`). -/
theorem isParaUnitary_flattenBlock_jlParaUnitaryBlockMatrix_jlNormPolys
    {M k : ℕ} (N : ℕ)
    {ζ : Fin k → LaurentMatrix M} (hζ : ∀ i : Fin k, ζ i ∈ laurentMinusN M N) :
    IsParaUnitary (flattenBlock (jlParaUnitaryBlockMatrix (jlNormPolys N hζ))) := by
  have h1 := laurentAdjoint_flattenBlock_jlParaUnitaryBlockMatrix_jlNormPolys_mul_self N hζ
  exact isParaUnitary_of_mul_laurentAdjoint_eq_one (mul_eq_one_comm.mp h1) h1

end Papers.arxiv_2503_02553

