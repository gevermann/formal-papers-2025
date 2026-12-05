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

public import Papers.arxiv_2503_02553.GramNormalization

/-!
# Section 4: Proof of Theorem 1 and Remark 1 ($m = 2$)

This module completes the proof of **Theorem 1** (`main.tex:268-398`) and **Remark 1**
(`main.tex:302-304`) of `arXiv:2503.02553v1`:

1. For $f = I_M$, we show that the normalized block matrix
   $U_0 = \mathrm{jlParaUnitaryBlockMatrix}(\mathrm{jlNormPolys}\ N\ h\zeta)$ satisfies
   $F_0 U_0 \in (\mathcal{P}^+_N(M))^{m \times m}$ and $\det U_0(z) = 1$ for all
   $z \in \mathbb{C} \setminus \{0\}$.
2. For general $f \in \mathcal{P}^+_N(M)$ with $\det C_0\{f\} \neq 0$, we formalize the
   truncated formal power-series inverse reduction (`main.tex:307-340`) decomposing
   $f^{-1} \zeta_j = \zeta_j^+ + \zeta_j^-$ with $\zeta_j^- \in \mathcal{P}^-_N(M)$ and
   $\zeta_j^+ \in \mathcal{P}^+(M)$, and prove **Theorem 1**
   (`theorem1_block_paraUnitary_factorization`) and **Remark 1** (`theorem1_m_eq_two`).
3. We provide a concrete non-degenerate $M = 2, N = 1, m = 2$ non-vacuity witness with
   non-commuting, non-constant matrix polynomials $\zeta_1$ and $f$ (`theorem1_nonvacuity`).
-/

public section

namespace Papers.arxiv_2503_02553

open Matrix
open scoped BigOperators Matrix ComplexOrder

/-! ## Scalar Laurent Polynomial Determinant Normalization Lemmas -/

private theorem scalar_coeff_finset_prod_of_nonneg {ι : Type*} (s : Finset ι)
    (f : ι → LaurentPolynomial ℂ)
    (hf : ∀ i ∈ s, ∀ m : ℤ, m < 0 → (f i).coeff m = 0) :
    (∀ m : ℤ, m < 0 → (∏ i ∈ s, f i).coeff m = 0) ∧
      (∏ i ∈ s, f i).coeff 0 = ∏ i ∈ s, (f i).coeff 0 := by
  induction s using Finset.cons_induction with
  | empty =>
    refine ⟨fun m hm => ?_, ?_⟩
    · have hne : m ≠ 0 := ne_of_lt hm
      rw [Finset.prod_empty, ← map_one LaurentPolynomial.C, LaurentPolynomial.C_apply]
      simp [hne]
    · simp
  | cons a s ha ih =>
    have hfa : ∀ m : ℤ, m < 0 → (f a).coeff m = 0 :=
      hf a (Finset.mem_cons_self a s)
    have hfs : ∀ i ∈ s, ∀ m : ℤ, m < 0 → (f i).coeff m = 0 :=
      fun i hi => hf i (Finset.mem_cons_of_mem hi)
    rcases ih hfs with ⟨ih_neg, ih_zero⟩
    refine ⟨fun m hm => ?_, ?_⟩
    · rw [Finset.prod_cons]
      exact scalar_coeff_mul_eq_zero_of_neg hfa ih_neg hm
    · rw [Finset.prod_cons, Finset.prod_cons,
        scalar_coeff_zero_mul_of_nonneg hfa ih_neg, ih_zero]

private theorem det_coeff_of_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n (LaurentPolynomial ℂ))
    (hB : ∀ i j : n, ∀ m : ℤ, m < 0 → (B i j).coeff m = 0) :
    (∀ m : ℤ, m < 0 → B.det.coeff m = 0) ∧
      B.det.coeff 0 = (laurentCoeff 0 B).det := by
  have hprod :
      ∀ σ : Equiv.Perm n,
        (∀ m : ℤ, m < 0 → (∏ i : n, B (σ i) i).coeff m = 0) ∧
          (∏ i : n, B (σ i) i).coeff 0 = ∏ i : n, (B (σ i) i).coeff 0 := by
    intro σ
    exact scalar_coeff_finset_prod_of_nonneg Finset.univ (fun i => B (σ i) i)
      (fun i _ m hm => hB (σ i) i m hm)
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [Matrix.det_apply, coeff_finset_sum]
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [Units.smul_def, AddMonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, (hprod σ).1 m hm, smul_zero]
  · rw [Matrix.det_apply, Matrix.det_apply, coeff_finset_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, Units.smul_def, AddMonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, (hprod σ).2]
    simp only [laurentCoeff_apply]

/-- Any scalar Laurent polynomial $p \in \mathbb{C}[T; T^{-1}]$ with no negative powers of $T$,
satisfying $\widetilde{p} p = 1$ and having a positive real constant term $p_0 > 0$,
is identically $1$. -/
theorem eq_one_of_nonneg_of_laurentScalarAdjoint_mul_self_of_pos_real
    {p : LaurentPolynomial ℂ}
    (hplus : ∀ n : ℤ, n < 0 → p.coeff n = 0)
    (hunit : laurentScalarAdjoint p * p = 1)
    (hpos : ∃ r : ℝ, 0 < r ∧ p.coeff 0 = (r : ℂ)) :
    p = 1 := by
  rcases hpos with ⟨r, hr, hr0⟩
  have hp0_ne : p.coeff 0 ≠ 0 := by
    rw [hr0]
    exact_mod_cast ne_of_gt hr
  have hsupp_le : ∀ n ∈ p.coeff.support, n ≤ 0 := by
    by_contra hnot
    rw [not_forall] at hnot
    rcases hnot with ⟨n₀, hn₀⟩
    rw [not_imp, not_le] at hn₀
    rcases hn₀ with ⟨hn₀_mem, hn₀_pos⟩
    let d := p.coeff.support.max' ⟨n₀, hn₀_mem⟩
    have hd_mem : d ∈ p.coeff.support := Finset.max'_mem p.coeff.support ⟨n₀, hn₀_mem⟩
    have hd_pos : 0 < d := lt_of_lt_of_le hn₀_pos (Finset.le_max' p.coeff.support n₀ hn₀_mem)
    have hcoeff_neg_d : (laurentScalarAdjoint p * p).coeff (-d) = 0 := by
      rw [hunit, ← map_one LaurentPolynomial.C, LaurentPolynomial.C_apply]
      have hne : -d ≠ 0 := by omega
      simp [hne]
    have hmul_neg_d :
        (laurentScalarAdjoint p * p).coeff (-d) = star (p.coeff d) * p.coeff 0 := by
      rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
      rw [Finset.sum_eq_single (-d)]
      · rw [Finsupp.sum, Finset.sum_eq_single 0]
        · simp [coeff_laurentScalarAdjoint]
        · intro b _ hb0
          have hne : -d + b ≠ -d := by omega
          simp [hne]
        · intro h0_not
          exact False.elim (h0_not (Finsupp.mem_support_iff.mpr hp0_ne))
      · intro a ha had
        rw [Finsupp.sum]
        refine Finset.sum_eq_zero fun b hb => ?_
        split_ifs with hsum
        · have hb_nonneg : 0 ≤ b := by
            by_contra hb_neg
            exact Finsupp.mem_support_iff.mp hb (hplus b (not_le.mp hb_neg))
          have ha_supp : -a ∈ p.coeff.support := by
            rw [Finsupp.mem_support_iff] at ha ⊢
            intro hzero
            apply ha
            change (laurentScalarAdjoint p).coeff a = 0
            rw [coeff_laurentScalarAdjoint, hzero, star_zero]
          have h_neg_a_le : -a ≤ d := Finset.le_max' p.coeff.support (-a) ha_supp
          omega
        · rfl
      · intro hnot_mem
        have hzero : (laurentScalarAdjoint p).coeff (-d) = 0 :=
          Finsupp.notMem_support_iff.mp hnot_mem
        rw [coeff_laurentScalarAdjoint, neg_neg] at hzero
        simp [hzero]
    rw [hmul_neg_d] at hcoeff_neg_d
    rcases mul_eq_zero.mp hcoeff_neg_d with hstar0 | hp0
    · exact Finsupp.mem_support_iff.mp hd_mem (star_eq_zero.mp hstar0)
    · exact hp0_ne hp0
  have hp_nonZero_eq_zero : ∀ n : ℤ, n ≠ 0 → p.coeff n = 0 := by
    intro n hn
    by_cases hneg : n < 0
    · exact hplus n hneg
    · have hgt : 0 < n := by omega
      by_contra hne
      have hle := hsupp_le n (Finsupp.mem_support_iff.mpr hne)
      omega
  have hp_eq_C : p = LaurentPolynomial.C (p.coeff 0) := by
    ext n
    by_cases hn : n = 0
    · subst hn
      simp [LaurentPolynomial.C_apply]
    · rw [hp_nonZero_eq_zero n hn]
      simp [LaurentPolynomial.C_apply, hn]
  have hunit0 : (laurentScalarAdjoint p * p).coeff 0 = 1 := by
    rw [hunit]
    simp
  rw [hp_eq_C, laurentScalarAdjoint_C, ← map_mul, hr0,
    LaurentPolynomial.C_apply] at hunit0
  have hunit0' : (r : ℂ) * (r : ℂ) = 1 := by
    simpa [Complex.star_def] using hunit0
  have hr_sq : r * r = 1 := by exact_mod_cast hunit0'
  have hr_eq_one : r = 1 := by
    nlinarith
  rw [hp_eq_C, hr0, hr_eq_one, Complex.ofReal_one, map_one]

/-! ## Case $f = I_M$ of Theorem 1 -/

/-- For $f = I_M$, every block of $F_0(z) U_{\mathrm{raw}}(z)$ lies in $\mathcal{P}^+_N(M)$. -/
theorem jlInputBlockMatrix_one_mul_jlRawBlockMatrix_mem_laurentPlusN
    {M k : ℕ} (N : ℕ)
    {ζ : Fin k → LaurentMatrix M} (hζ : ∀ i : Fin k, ζ i ∈ laurentMinusN M N)
    (i j : Fin (k + 1)) :
    (jlInputBlockMatrix ζ 1 * jlRawBlockMatrix N ζ) i j ∈ laurentPlusN M N := by
  have hsol := jlRawPolys_isJLSolution N hζ j
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i₀, rfl⟩ | rfl
  · rw [jlInputBlockMatrix_mul_castSucc, jlRawBlockMatrix_castSucc]
    exact hsol.mem_plusN i₀
  · have hraw : jlRawBlockMatrix N ζ = jlParaUnitaryBlockMatrix (jlRawPolys N ζ) := by
      refine Matrix.ext fun r s => ?_
      rcases Fin.eq_castSucc_or_eq_last r with ⟨r₀, rfl⟩ | rfl
      · simp [jlRawBlockMatrix_castSucc, jlParaUnitaryBlockMatrix_castSucc]
      · simp [jlRawBlockMatrix_last, jlParaUnitaryBlockMatrix_last]
    rw [hraw, jlInputBlockMatrix_mul_last, one_mul]
    exact hsol.last_cond_mem_plusN hζ

/-- For $f = I_M$, every block of $F_0(z) U_0(z)$ lies in $\mathcal{P}^+_N(M)$. -/
theorem jlInputBlockMatrix_one_mul_jlNormPolys_mem_laurentPlusN
    {M k : ℕ} (N : ℕ)
    {ζ : Fin k → LaurentMatrix M} (hζ : ∀ i : Fin k, ζ i ∈ laurentMinusN M N)
    (i j : Fin (k + 1)) :
    (jlInputBlockMatrix ζ 1 * jlParaUnitaryBlockMatrix (jlNormPolys N hζ)) i j ∈
      laurentPlusN M N := by
  rw [jlParaUnitaryBlockMatrix_jlNormPolys N hζ, ← Matrix.mul_assoc, Matrix.mul_apply]
  refine sum_mem_laurentPlusN Finset.univ fun r _ => ?_
  rw [Matrix.map_apply]
  exact mul_laurentConst_mem_laurentPlusN
    (jlInputBlockMatrix_one_mul_jlRawBlockMatrix_mem_laurentPlusN N hζ i r) _

private def finSuccSplitEquiv (k M : ℕ) : (Fin k × Fin M) ⊕ Fin M ≃ Fin (k + 1) × Fin M where
  toFun
    | Sum.inl (i, a) => (i.castSucc, a)
    | Sum.inr a => (Fin.last k, a)
  invFun p :=
    if h : p.1.val < k then
      Sum.inl (⟨p.1.val, h⟩, p.2)
    else
      Sum.inr p.2
  left_inv x := by
    rcases x with ⟨i, a⟩ | a
    · simp [i.isLt]
    · simp
  right_inv := fun ⟨i, a⟩ => by
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i₀, rfl⟩ | rfl
    · simp [i₀.isLt]
    · simp

@[simp]
private theorem finSuccSplitEquiv_inl (k M : ℕ) (p : Fin k × Fin M) :
    finSuccSplitEquiv k M (Sum.inl p) = (p.1.castSucc, p.2) := by
  rfl

@[simp]
private theorem finSuccSplitEquiv_inr (k M : ℕ) (a : Fin M) :
    finSuccSplitEquiv k M (Sum.inr a) = (Fin.last k, a) := by
  rfl

private theorem jlInputBlockMatrix_castSucc_apply {M k : ℕ}
    (ζ : Fin k → LaurentMatrix M) (f : LaurentMatrix M)
    (i : Fin k) (j : Fin (k + 1)) :
    jlInputBlockMatrix ζ f i.castSucc j = if i.castSucc = j then 1 else 0 := by
  have h := jlInputBlockMatrix_mul_castSucc ζ f 1 i j
  rw [Matrix.mul_one] at h
  simpa [Matrix.one_apply] using h

private theorem jlInputBlockMatrix_last_apply {M k : ℕ}
    (ζ : Fin k → LaurentMatrix M) (f : LaurentMatrix M)
    (j : Fin (k + 1)) :
    jlInputBlockMatrix ζ f (Fin.last k) j =
      (∑ r : Fin k, ζ r * (if r.castSucc = j then 1 else 0)) +
        f * (if Fin.last k = j then 1 else 0) := by
  let uId : Fin (k + 1) → Fin (k + 1) → LaurentMatrix M :=
    fun r s => if r = s then 1 else 0
  have huId : jlParaUnitaryBlockMatrix uId = 1 := by
    refine Matrix.ext fun r s => ?_
    rcases Fin.eq_castSucc_or_eq_last r with ⟨r₀, rfl⟩ | rfl
    · simp [jlParaUnitaryBlockMatrix_castSucc, uId, Matrix.one_apply]
    · rw [jlParaUnitaryBlockMatrix_last]
      dsimp [uId]
      split_ifs with h
      · subst h
        simp
      · simp [h]
  have h := jlInputBlockMatrix_mul_last ζ f uId j
  rw [huId, Matrix.mul_one] at h
  rw [h]
  congr 2
  dsimp [uId]
  split_ifs <;> simp

/-- For $f = I_M$, the block lower-triangular matrix
$F_0(z) = \mathrm{jlInputBlockMatrix}\ \zeta\ 1$ has determinant $1$. -/
theorem det_flattenBlock_jlInputBlockMatrix_one {M k : ℕ}
    (ζ : Fin k → LaurentMatrix M) :
    (flattenBlock (jlInputBlockMatrix ζ 1)).det = 1 := by
  let e := finSuccSplitEquiv k M
  let Z : Matrix (Fin M) (Fin k × Fin M) (LaurentPolynomial ℂ) :=
    Matrix.of fun a (j, b) => ζ j a b
  have hsub :
      (flattenBlock (jlInputBlockMatrix ζ 1)).submatrix e e =
        Matrix.fromBlocks 1 0 Z 1 := by
    refine Matrix.ext fun x y => ?_
    rcases x with ⟨i, a⟩ | a <;> rcases y with ⟨j, b⟩ | b
    · simp only [e, Matrix.submatrix_apply, finSuccSplitEquiv_inl, flattenBlock_apply,
        jlInputBlockMatrix_castSucc_apply, Matrix.fromBlocks_apply₁₁]
      by_cases hij : i = j
      · subst hij
        simp [Matrix.one_apply]
      · have hne : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_inj.mp h)
        have hpair : (i, a) ≠ (j, b) := fun h => hij (Prod.mk.injEq _ _ _ _ |>.mp h |>.1)
        simp [hne, hpair]
    · have hne : i.castSucc ≠ Fin.last k := Fin.castSucc_ne_last i
      simp [e, jlInputBlockMatrix_castSucc_apply, hne]
    · simp only [e, Matrix.submatrix_apply, finSuccSplitEquiv_inr, finSuccSplitEquiv_inl,
        flattenBlock_apply, jlInputBlockMatrix_last_apply, Matrix.fromBlocks_apply₂₁, Z,
        Matrix.of_apply]
      have hne_last : Fin.last k ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
      simp only [hne_last, ↓reduceIte, mul_zero, add_zero]
      rw [Finset.sum_eq_single j]
      · simp
      · intro r _ hrj
        have hne : r.castSucc ≠ j.castSucc := fun h => hrj (Fin.castSucc_inj.mp h)
        simp [hne]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ j))
    · simp only [e, Matrix.submatrix_apply, finSuccSplitEquiv_inr, flattenBlock_apply,
        jlInputBlockMatrix_last_apply, Matrix.fromBlocks_apply₂₂]
      have hsum0 :
          (∑ r : Fin k, ζ r * (if r.castSucc = Fin.last k then (1 : LaurentMatrix M) else 0)) =
            0 := by
        refine Finset.sum_eq_zero fun r _ => ?_
        have hne : r.castSucc ≠ Fin.last k := Fin.castSucc_ne_last r
        simp [hne]
      rw [hsum0, zero_add]
      simp
  rw [← Matrix.det_submatrix_equiv_self e (flattenBlock (jlInputBlockMatrix ζ 1)),
    hsub, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]

/-- The degree-0 coefficient matrix of $\mathrm{flattenBlock}(F_0 U_{\mathrm{raw}})$ has strictly
positive real determinant. -/
theorem det_laurentCoeff_zero_flattenBlock_jlInputBlockMatrix_one_mul_jlRawBlockMatrix_pos_real
    {M k : ℕ} (N : ℕ)
    {ζ : Fin k → LaurentMatrix M} (hζ : ∀ i : Fin k, ζ i ∈ laurentMinusN M N) :
    ∃ r : ℝ, 0 < r ∧
      (laurentCoeff 0
        (flattenBlock (jlInputBlockMatrix ζ 1 * jlRawBlockMatrix N ζ))).det = (r : ℂ) := by
  let e := finSuccSplitEquiv k M
  let L := laurentCoeff 0 (flattenBlock (jlInputBlockMatrix ζ 1 * jlRawBlockMatrix N ζ))
  let Gtop : Matrix (Fin k × Fin M) (Fin k × Fin M) ℂ :=
    Matrix.of fun (i, a) (j, b) => jlRawGram N ζ i.castSucc j.castSucc a b
  let B : Matrix (Fin k × Fin M) (Fin M) ℂ :=
    Matrix.of fun (i, a) b => L (i.castSucc, a) (Fin.last k, b)
  have hraw : jlRawBlockMatrix N ζ = jlParaUnitaryBlockMatrix (jlRawPolys N ζ) := by
    refine Matrix.ext fun r s => ?_
    rcases Fin.eq_castSucc_or_eq_last r with ⟨r₀, rfl⟩ | rfl
    · simp [jlRawBlockMatrix_castSucc, jlParaUnitaryBlockMatrix_castSucc]
    · simp [jlRawBlockMatrix_last, jlParaUnitaryBlockMatrix_last]
  have hsub :
      L.submatrix e e =
        Matrix.fromBlocks Gtop B 0 1 := by
    ext x y
    rcases x with ⟨i, a⟩ | a <;> rcases y with ⟨j, b⟩ | b
    · have h1 := jlInputBlockMatrix_mul_castSucc ζ 1 (jlRawBlockMatrix N ζ) i j.castSucc
      rw [jlRawBlockMatrix_castSucc] at h1
      have h2 := congr_fun (congr_fun (congr_arg (laurentCoeff 0) h1) a) b
      have h3 := congr_fun (congr_fun (jlRawGram_castSucc_castSucc N hζ i j) a) b
      simp only [e, L, Gtop, Matrix.submatrix_apply, finSuccSplitEquiv_inl,
        Matrix.fromBlocks_apply₁₁, laurentCoeff_apply, flattenBlock_apply,
        Matrix.of_apply] at h2 h3 ⊢
      rw [h2, ← h3]
    · rfl
    · have h0 : -((0 : Fin (N + 1)).val : ℤ) = 0 := rfl
      have hlast := laurentCoeff_neg_jlRawPolys_last N hζ j.castSucc 0
      rw [h0] at hlast
      have h1 := jlInputBlockMatrix_mul_last ζ 1 (jlRawPolys N ζ) j.castSucc
      rw [one_mul, ← hraw] at h1
      have h3 := congr_fun (congr_fun (congr_arg (laurentCoeff 0) h1) a) b
      have hne : Fin.last k ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
      simp only [hne, ↓reduceIte] at hlast
      rw [hlast] at h3
      simpa [-flattenBlock_mul, e, L] using h3
    · have h0 : -((0 : Fin (N + 1)).val : ℤ) = 0 := rfl
      have hlast := laurentCoeff_neg_jlRawPolys_last N hζ (Fin.last k) 0
      rw [h0] at hlast
      have h1 := jlInputBlockMatrix_mul_last ζ 1 (jlRawPolys N ζ) (Fin.last k)
      rw [one_mul, ← hraw] at h1
      have h3 := congr_fun (congr_fun (congr_arg (laurentCoeff 0) h1) a) b
      simp only [↓reduceIte] at hlast
      rw [hlast] at h3
      simpa [-flattenBlock_mul, e, L] using h3
  have hGtop_posDef : Gtop.PosDef := by
    let emb : Fin k × Fin M → Fin (k + 1) × Fin M := fun p => (p.1.castSucc, p.2)
    have hemb : Function.Injective emb := by
      intro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ h
      have h1 := Prod.mk.injEq _ _ _ _ |>.mp h
      exact Prod.ext (Fin.castSucc_inj.mp h1.1) h1.2
    have hGsub : (flattenBlock (jlRawGram N ζ)).submatrix emb emb = Gtop := by
      ext ⟨i, a⟩ ⟨j, b⟩
      simp [Gtop, emb]
    rw [← hGsub]
    exact (flattenBlock_jlRawGram_posDef N hζ).submatrix hemb
  rcases det_posDef_pos_real hGtop_posDef with ⟨r, hr, hdetG⟩
  refine ⟨r, hr, ?_⟩
  change L.det = (r : ℂ)
  rw [← Matrix.det_submatrix_equiv_self e L, hsub, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, mul_one, hdetG]

theorem laurentScalarAdjoint_det {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n (LaurentPolynomial ℂ)) :
    laurentScalarAdjoint A.det = (laurentAdjoint A).det := by
  have hA : laurentAdjoint A = (laurentScalarAdjoint.mapMatrix A)ᵀ := by
    ext i j
    simp
  rw [hA, Matrix.det_transpose]
  exact RingHom.map_det laurentScalarAdjoint A

/-- The determinant of the flattened normalized para-unitary block matrix
$\mathrm{jlParaUnitaryBlockMatrix}(\mathrm{jlNormPolys}\ N\ h\zeta)$ is identically $1$ in
$\mathbb{C}[T; T^{-1}]$ (`main.tex:295`). -/
theorem det_flattenBlock_jlParaUnitaryBlockMatrix_jlNormPolys
    {M k : ℕ} (N : ℕ)
    {ζ : Fin k → LaurentMatrix M} (hζ : ∀ i : Fin k, ζ i ∈ laurentMinusN M N) :
    (flattenBlock (jlParaUnitaryBlockMatrix (jlNormPolys N hζ))).det = 1 := by
  let U₀ := flattenBlock (jlParaUnitaryBlockMatrix (jlNormPolys N hζ))
  let F₀ := flattenBlock (jlInputBlockMatrix ζ 1)
  let B := flattenBlock (jlInputBlockMatrix ζ 1 * jlParaUnitaryBlockMatrix (jlNormPolys N hζ))
  have hB_eq : B = F₀ * U₀ := by
    dsimp [B, F₀, U₀]
    exact flattenBlock_mul _ _
  have hdet_eq : U₀.det = B.det := by
    rw [hB_eq, Matrix.det_mul, det_flattenBlock_jlInputBlockMatrix_one ζ, one_mul]
  have hB_nonneg : ∀ x y : Fin (k + 1) × Fin M, ∀ m : ℤ, m < 0 → (B x y).coeff m = 0 := by
    intro ⟨i, a⟩ ⟨j, b⟩ m hm
    have hmem := jlInputBlockMatrix_one_mul_jlNormPolys_mem_laurentPlusN N hζ i j
    have hzero := congr_fun (congr_fun ((mem_laurentPlusN_iff.mp hmem) m (Or.inl hm)) a) b
    simpa [-flattenBlock_mul, B, laurentCoeff_apply, flattenBlock_apply] using hzero
  rcases det_coeff_of_nonneg B hB_nonneg with ⟨hdet_neg, hdet_zero⟩
  apply eq_one_of_nonneg_of_laurentScalarAdjoint_mul_self_of_pos_real
  · intro m hm
    rw [hdet_eq]
    exact hdet_neg m hm
  · rw [laurentScalarAdjoint_det, ← Matrix.det_mul,
      laurentAdjoint_flattenBlock_jlParaUnitaryBlockMatrix_jlNormPolys_mul_self N hζ,
      Matrix.det_one]
  · rw [hdet_eq, hdet_zero]
    have hB_raw :
        laurentCoeff 0 B =
          laurentCoeff 0 (flattenBlock (jlInputBlockMatrix ζ 1 * jlRawBlockMatrix N ζ)) *
            flattenBlock (jlNormFactor N hζ) := by
      dsimp [B]
      rw [jlParaUnitaryBlockMatrix_jlNormPolys N hζ, ← Matrix.mul_assoc,
        flattenBlock_mul, flattenBlock_map_laurentConst, laurentCoeff_mul_laurentConst]
    rw [hB_raw, Matrix.det_mul]
    rcases
      det_laurentCoeff_zero_flattenBlock_jlInputBlockMatrix_one_mul_jlRawBlockMatrix_pos_real N hζ
      with ⟨r₁, hr₁, hdet₁⟩
    rcases det_flattenBlock_jlNormFactor_pos_real N hζ with ⟨r₂, hr₂, hdet₂⟩
    refine ⟨r₁ * r₂, mul_pos hr₁ hr₂, ?_⟩
    rw [hdet₁, hdet₂]
    push_cast
    rfl

theorem det_laurentEval_flattenBlock_jlParaUnitaryBlockMatrix_jlNormPolys
    {M k : ℕ} (N : ℕ)
    {ζ : Fin k → LaurentMatrix M} (hζ : ∀ i : Fin k, ζ i ∈ laurentMinusN M N)
    {z : ℂ} (hz : z ≠ 0) :
    (laurentEval
      (flattenBlock (jlParaUnitaryBlockMatrix (jlNormPolys N hζ))) z).det = 1 := by
  rw [det_laurentEval _ hz,
    det_flattenBlock_jlParaUnitaryBlockMatrix_jlNormPolys N hζ,
    laurentScalarEval_eq_eval₂ _ hz, map_one]

/-! ## Formal Power Series Inverse Truncation for General $f \in \mathcal{P}^+_N(M)$ -/

theorem laurentMonomial_mem_laurentPlusN {M N : ℕ} {d : ℕ} (hd : d ≤ N)
    (A : Matrix (Fin M) (Fin M) ℂ) :
    laurentMonomial (d : ℤ) A ∈ laurentPlusN M N := by
  rw [mem_laurentPlusN_iff]
  intro n hn
  rw [laurentCoeff_laurentMonomial]
  have hne : (d : ℤ) ≠ n := by
    rcases hn with hlt | hgt <;> omega
  simp [hne]

theorem laurentPlusN_mono {M : ℕ} {d N : ℕ} (hd : d ≤ N) :
    laurentPlusN M d ⊆ laurentPlusN M N := by
  intro P hP
  rw [mem_laurentPlusN_iff] at hP ⊢
  intro n hn
  apply hP n
  rcases hn with hlt | hgt
  · exact Or.inl hlt
  · exact Or.inr (by omega)

/-- For any $f \in \mathcal{P}^+(M)$ with $\det C_0\{f\} \neq 0$ and any degree $d \in \mathbb{N}$,
there exists a degree-$d$ polynomial $g \in \mathcal{P}^+_d(M)$ such that $f(z) g(z) - I_M$ has
zero Fourier coefficients in all degrees $n \le d$ (`main.tex:322`). -/
theorem exists_truncated_right_inv {M : ℕ}
    {f : LaurentMatrix M} (hf : f ∈ laurentPlus M)
    (hdet : (laurentCoeff 0 f).det ≠ 0) (d : ℕ) :
    ∃ g ∈ laurentPlusN M d,
      ∀ n : ℤ, n ≤ (d : ℤ) → laurentCoeff n (f * g - 1) = 0 := by
  have hunit : IsUnit (laurentCoeff 0 f).det := isUnit_iff_ne_zero.mpr hdet
  have hmul_inv : laurentCoeff 0 f * (laurentCoeff 0 f)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (laurentCoeff 0 f) hunit
  induction d with
  | zero =>
    let g₀ : LaurentMatrix M := laurentConst (laurentCoeff 0 f)⁻¹
    have hg₀ : g₀ ∈ laurentPlusN M 0 := by
      have h1 := mem_laurentPolySet_iff.mp
        (laurentConst_mem_laurentPolySet M 0 0 (laurentCoeff 0 f)⁻¹)
      rw [mem_laurentPlusN_iff]
      intro n hn
      exact h1 n (by simpa using hn)
    refine ⟨g₀, hg₀, fun n hn => ?_⟩
    by_cases hneg : n < 0
    · have hfg_plus : f * g₀ - 1 ∈ laurentPlus M :=
        sub_mem_laurentPlus
          (mul_mem_laurentPlus hf (laurentConst_mem_laurentPlus M _))
          (one_mem_laurentPlus M)
      exact (mem_laurentPlus_iff.mp hfg_plus) n hneg
    · have hn0 : n = 0 := by omega
      subst hn0
      rw [laurentCoeff_sub,
        laurentCoeff_zero_mul_of_mem_laurentPlus hf (laurentConst_mem_laurentPlus M _),
        laurentCoeff_laurentConst, laurentCoeff_one]
      simp [hmul_inv]
  | succ d ih =>
    rcases ih with ⟨gd, hgd_mem, hgd_eq⟩
    let Rd := laurentCoeff ((d : ℤ) + 1) (f * gd - 1)
    let Δ := laurentMonomial ((d : ℤ) + 1) ((laurentCoeff 0 f)⁻¹ * Rd)
    let g_next := gd - Δ
    have hg_next_mem : g_next ∈ laurentPlusN M (d + 1) := by
      have h1 : gd ∈ laurentPlusN M (d + 1) := laurentPlusN_mono (Nat.le_succ d) hgd_mem
      have h2 : Δ ∈ laurentPlusN M (d + 1) := by
        have hcast : ((d : ℤ) + 1) = ((d + 1 : ℕ) : ℤ) := by push_cast; rfl
        dsimp [Δ]
        rw [hcast]
        exact laurentMonomial_mem_laurentPlusN (le_refl (d + 1)) _
      rw [mem_laurentPlusN_iff] at h1 h2 ⊢
      intro n hn
      simp [g_next, h1 n hn, h2 n hn]
    refine ⟨g_next, hg_next_mem, fun n hn => ?_⟩
    have hrew : f * g_next - 1 = (f * gd - 1) - f * Δ := by
      dsimp [g_next]
      rw [mul_sub, sub_right_comm]
    rw [hrew, laurentCoeff_sub]
    dsimp [Δ]
    rw [laurentCoeff_mul_laurentMonomial]
    by_cases hle : n ≤ (d : ℤ)
    · have hneg : n - ((d : ℤ) + 1) < 0 := by omega
      rw [hgd_eq n hle, (mem_laurentPlus_iff.mp hf) _ hneg, zero_mul, sub_zero]
    · have hneq : n = (d : ℤ) + 1 := by omega
      subst hneq
      rw [sub_self, ← Matrix.mul_assoc, hmul_inv, one_mul, sub_self]

/-- The degree-$\{ -N, 0 \}$ anti-causal projection
$\zeta^-(z) = \sum_{n=-N}^0 C_n\{P\} z^n \in \mathcal{P}^-_N(M)$ (`main.tex:322`). -/
noncomputable def laurentMinusPart {M : ℕ} (N : ℕ) (P : LaurentMatrix M) :
    LaurentMatrix M :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) 0, laurentMonomial n (laurentCoeff n P)

theorem laurentMinusPart_mem_laurentMinusN {M : ℕ} (N : ℕ) (P : LaurentMatrix M) :
    laurentMinusPart N P ∈ laurentMinusN M N := by
  rw [mem_laurentMinusN_iff]
  have hmem : laurentMinusPart N P ∈ laurentPolySet M N 0 := by
    rw [mem_laurentPolySet_iff_exists_sum]
    exact ⟨fun n => laurentCoeff n P, rfl⟩
  simpa using (mem_laurentPolySet_iff.mp hmem)

theorem sub_laurentMinusPart_mem_laurentPlus {M N n₂ : ℕ}
    {P : LaurentMatrix M} (hP : P ∈ laurentPolySet M N n₂) :
    P - laurentMinusPart N P ∈ laurentPlus M := by
  rw [mem_laurentPlus_iff]
  intro n hn
  rw [laurentCoeff_sub]
  dsimp [laurentMinusPart]
  rw [laurentCoeff_sum]
  by_cases hge : -(N : ℤ) ≤ n
  · have hmem : n ∈ Finset.Icc (-(N : ℤ)) 0 :=
      Finset.mem_Icc.mpr ⟨hge, le_of_lt hn⟩
    rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hbn
      simp [hbn]
    · intro hnot
      exact False.elim (hnot hmem)
  · have hlt : n < -(N : ℤ) := not_le.mp hge
    rw [(mem_laurentPolySet_iff.mp hP) n (Or.inl hlt), Finset.sum_eq_zero]
    · exact sub_zero 0
    · intro b hb
      have hne : b ≠ n := by
        have hb1 := (Finset.mem_Icc.mp hb).1
        omega
      simp [hne]

/-- **Theorem 1** (`main.tex:268-300`, Equations (S8), (S9), (4.2)):
For any $M \times M$ block matrix function $F(z) = \mathrm{jlInputBlockMatrix}\ \zeta\ f$ with
$\zeta_j \in \mathcal{P}^-_N(M)$ ($j = 1, \dots, m-1$) and $f \in \mathcal{P}^+_N(M)$ satisfying
$\det C_0\{f\} \neq 0$, there exist polynomial blocks $u_{ij}(z) \in \mathcal{P}^+_N(M)$
($1 \le i, j \le m = k + 1$) such that $U(z) = \mathrm{jlParaUnitaryBlockMatrix}\ u$ is
para-unitary with $\det U(z) = 1$ for every $z \in \mathbb{C} \setminus \{0\}$ and
$F(z) U(z) \in (\mathcal{P}^+_N(M))^{m \times m}$. -/
theorem theorem1_block_paraUnitary_factorization {M N k : ℕ}
    {ζ : Fin k → LaurentMatrix M} (hζ : ∀ i : Fin k, ζ i ∈ laurentMinusN M N)
    {f : LaurentMatrix M} (hf : f ∈ laurentPlusN M N)
    (hf0 : (laurentCoeff 0 f).det ≠ 0) :
    ∃ u : Fin (k + 1) → Fin (k + 1) → LaurentMatrix M,
      (∀ i j : Fin (k + 1), u i j ∈ laurentPlusN M N) ∧
      IsParaUnitary (flattenBlock (jlParaUnitaryBlockMatrix u)) ∧
      (flattenBlock (jlParaUnitaryBlockMatrix u)).det = 1 ∧
      (∀ z : ℂ, z ≠ 0 →
        (laurentEval (flattenBlock (jlParaUnitaryBlockMatrix u)) z).det = 1) ∧
      (∀ i j : Fin (k + 1),
        (jlInputBlockMatrix ζ f * jlParaUnitaryBlockMatrix u) i j ∈
          laurentPlusN M N) := by
  have hf_plus : f ∈ laurentPlus M := laurentPlusN_subset_laurentPlus M N hf
  rcases exists_truncated_right_inv hf_plus hf0 N with ⟨g, hg_mem, hfg_zero⟩
  let ζMinus : Fin k → LaurentMatrix M := fun r => laurentMinusPart N (g * ζ r)
  have hζMinus : ∀ r : Fin k, ζMinus r ∈ laurentMinusN M N :=
    fun r => laurentMinusPart_mem_laurentMinusN N (g * ζ r)
  let u := jlNormPolys N hζMinus
  refine ⟨u, jlNormPolys_mem_laurentPlusN N hζMinus,
    isParaUnitary_flattenBlock_jlParaUnitaryBlockMatrix_jlNormPolys N hζMinus,
    det_flattenBlock_jlParaUnitaryBlockMatrix_jlNormPolys N hζMinus,
    fun z hz =>
      det_laurentEval_flattenBlock_jlParaUnitaryBlockMatrix_jlNormPolys N hζMinus hz,
    fun i j => ?_⟩
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i₀, rfl⟩ | rfl
  · rw [jlInputBlockMatrix_mul_castSucc, jlParaUnitaryBlockMatrix_castSucc]
    exact jlNormPolys_mem_laurentPlusN N hζMinus i₀.castSucc j
  · rw [jlInputBlockMatrix_mul_last]
    have hpoly :
        (∑ r : Fin k, ζ r * u r.castSucc j) + f * laurentAdjoint (u (Fin.last k) j) ∈
          laurentPolySet M N N := by
      refine add_mem_laurentPolySet ?_ ?_
      · refine sum_mem_laurentPolySet Finset.univ fun r _ => ?_
        have h1 : ζ r ∈ laurentPolySet M N 0 := by
          rw [mem_laurentPolySet_iff]
          simpa using (mem_laurentMinusN_iff.mp (hζ r))
        have h2 : u r.castSucc j ∈ laurentPolySet M 0 N := by
          rw [mem_laurentPolySet_iff]
          simpa using
            (mem_laurentPlusN_iff.mp (jlNormPolys_mem_laurentPlusN N hζMinus r.castSucc j))
        simpa using mul_mem_laurentPolySet h1 h2
      · have h1 : f ∈ laurentPolySet M 0 N := by
          rw [mem_laurentPolySet_iff]
          simpa using (mem_laurentPlusN_iff.mp hf)
        have h2_plus : u (Fin.last k) j ∈ laurentPlusN M N :=
          jlNormPolys_mem_laurentPlusN N hζMinus (Fin.last k) j
        have h2 : laurentAdjoint (u (Fin.last k) j) ∈ laurentPolySet M N 0 := by
          rw [mem_laurentPolySet_iff]
          simpa using (mem_laurentMinusN_iff.mp
            (mem_laurentMinusN_laurentAdjoint_iff.mpr h2_plus))
        simpa using mul_mem_laurentPolySet h1 h2
    refine mem_laurentPlusN_of_mem_laurentPolySet_of_mem_laurentPlus hpoly ?_
    have hdecomp :
        (∑ r : Fin k, ζ r * u r.castSucc j) + f * laurentAdjoint (u (Fin.last k) j) =
          f * ((jlInputBlockMatrix ζMinus 1 * jlParaUnitaryBlockMatrix u) (Fin.last k) j) +
            ∑ r : Fin k, (ζ r - f * ζMinus r) * u r.castSucc j := by
      rw [jlInputBlockMatrix_mul_last, one_mul, mul_add, Finset.mul_sum,
        add_right_comm, ← Finset.sum_add_distrib]
      have hsum_eq :
          (∑ r : Fin k,
            (f * (ζMinus r * u r.castSucc j) + (ζ r - f * ζMinus r) * u r.castSucc j)) =
            ∑ r : Fin k, ζ r * u r.castSucc j := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [sub_mul, ← Matrix.mul_assoc, add_sub_cancel]
      rw [hsum_eq]
    rw [hdecomp]
    refine add_mem_laurentPlus ?_ ?_
    · refine mul_mem_laurentPlus hf_plus ?_
      exact laurentPlusN_subset_laurentPlus M N
        (jlInputBlockMatrix_one_mul_jlNormPolys_mem_laurentPlusN N hζMinus (Fin.last k) j)
    · refine sum_mem_laurentPlus Finset.univ fun r _ => ?_
      refine mul_mem_laurentPlus ?_
        (laurentPlusN_subset_laurentPlus M N (jlNormPolys_mem_laurentPlusN N hζMinus r.castSucc j))
      have hdiff :
          ζ r - f * ζMinus r =
            f * (g * ζ r - ζMinus r) - (f * g - 1) * ζ r := by
        rw [mul_sub, sub_mul, one_mul, Matrix.mul_assoc]
        abel
      rw [hdiff]
      refine sub_mem_laurentPlus ?_ ?_
      · refine mul_mem_laurentPlus hf_plus ?_
        have hg_poly : g ∈ laurentPolySet M 0 N := by
          rw [mem_laurentPolySet_iff]
          simpa using (mem_laurentPlusN_iff.mp hg_mem)
        have hζ_poly : ζ r ∈ laurentPolySet M N 0 := by
          rw [mem_laurentPolySet_iff]
          simpa using (mem_laurentMinusN_iff.mp (hζ r))
        have hprod_poly : g * ζ r ∈ laurentPolySet M N N := by
          simpa using mul_mem_laurentPolySet hg_poly hζ_poly
        exact sub_laurentMinusPart_mem_laurentPlus hprod_poly
      · rw [mem_laurentPlus_iff]
        intro n hn
        have hζ_poly : ζ r ∈ laurentPolySet M N 0 := by
          rw [mem_laurentPolySet_iff]
          simpa using (mem_laurentMinusN_iff.mp (hζ r))
        rw [laurentCoeff_mul_of_mem_laurentPolySet_right (f * g - 1) hζ_poly n]
        refine Finset.sum_eq_zero fun b hb => ?_
        have hb_ge : -(N : ℤ) ≤ b := (Finset.mem_Icc.mp hb).1
        have hnb_le : n - b ≤ (N : ℤ) := by omega
        rw [hfg_zero (n - b) hnb_le, zero_mul]

/-- **Remark 1** ($m = 2$, `main.tex:302-304`):
Specialization of **Theorem 1** to $2 \times 2$ block matrices ($k = 1$), used in the parallel
doubling steps of the new matrix spectral factorization algorithm in Section 6. -/
theorem theorem1_m_eq_two {M N : ℕ}
    {ζ₁ f : LaurentMatrix M} (hζ₁ : ζ₁ ∈ laurentMinusN M N)
    (hf : f ∈ laurentPlusN M N) (hf0 : (laurentCoeff 0 f).det ≠ 0) :
    ∃ u : Fin 2 → Fin 2 → LaurentMatrix M,
      (∀ i j : Fin 2, u i j ∈ laurentPlusN M N) ∧
      IsParaUnitary (flattenBlock (jlParaUnitaryBlockMatrix u)) ∧
      (flattenBlock (jlParaUnitaryBlockMatrix u)).det = 1 ∧
      (∀ z : ℂ, z ≠ 0 →
        (laurentEval (flattenBlock (jlParaUnitaryBlockMatrix u)) z).det = 1) ∧
      (∀ i j : Fin 2,
        (jlInputBlockMatrix (fun _ : Fin 1 => ζ₁) f * jlParaUnitaryBlockMatrix u) i j ∈
          laurentPlusN M N) := by
  exact theorem1_block_paraUnitary_factorization (fun _ : Fin 1 => hζ₁) hf hf0

/-! ## Non-Vacuity Witness for Theorem 1 -/

/-- Non-vacuity witness for **Theorem 1** and **Remark 1** with $M = 2, N = 1, m = 2$ ($k = 1$),
using non-constant, non-commuting $2 \times 2$ matrix polynomials
$\zeta_1(z) = I_2 + A z^{-1} \in \mathcal{P}^-_1(2)$ and
$f(z) = I_2 + B z \in \mathcal{P}^+_1(2)$ with $A B \neq B A$,
$C_{-1}\{\zeta_1\} \neq 0$, $C_1\{f\} \neq 0$, and $\det C_0\{f\} \neq 0$. -/
theorem theorem1_nonvacuity :
    ∃ (ζ₁ f : LaurentMatrix 2),
      ζ₁ ∈ laurentMinusN 2 1 ∧
      laurentCoeff (-1) ζ₁ ≠ 0 ∧
      f ∈ laurentPlusN 2 1 ∧
      laurentCoeff 1 f ≠ 0 ∧
      (laurentCoeff 0 f).det ≠ 0 ∧
      laurentCoeff (-1) ζ₁ * laurentCoeff 1 f ≠ laurentCoeff 1 f * laurentCoeff (-1) ζ₁ ∧
      ∃ u : Fin 2 → Fin 2 → LaurentMatrix 2,
        (∀ i j : Fin 2, u i j ∈ laurentPlusN 2 1) ∧
        IsParaUnitary (flattenBlock (jlParaUnitaryBlockMatrix u)) ∧
        (flattenBlock (jlParaUnitaryBlockMatrix u)).det = 1 ∧
        (∀ i j : Fin 2,
          (jlInputBlockMatrix (fun _ : Fin 1 => ζ₁) f * jlParaUnitaryBlockMatrix u) i j ∈
            laurentPlusN 2 1) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![0, 0]]
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 0], ![1, 0]]
  let ζ₁ : LaurentMatrix 2 := 1 + laurentMonomial (-1) A
  let f : LaurentMatrix 2 := 1 + laurentMonomial 1 B
  have hζ₁ : ζ₁ ∈ laurentMinusN 2 1 := by
    rw [mem_laurentMinusN_iff]
    intro n hn
    dsimp [ζ₁]
    rw [laurentCoeff_add, laurentCoeff_one, laurentCoeff_laurentMonomial]
    have h0 : n ≠ 0 := by rcases hn with hlt | hgt <;> omega
    have h1 : (-1 : ℤ) ≠ n := by rcases hn with hlt | hgt <;> omega
    simp [h0, h1]
  have hζ₁_coeff : laurentCoeff (-1) ζ₁ = A := by
    dsimp [ζ₁]
    rw [laurentCoeff_add, laurentCoeff_one, laurentCoeff_laurentMonomial]
    simp
  have hζ₁_ne : laurentCoeff (-1) ζ₁ ≠ 0 := by
    rw [hζ₁_coeff]
    intro h0
    have h01 := congr_fun (congr_fun h0 0) 1
    simp [A] at h01
  have hf : f ∈ laurentPlusN 2 1 := by
    rw [mem_laurentPlusN_iff]
    intro n hn
    dsimp [f]
    rw [laurentCoeff_add, laurentCoeff_one, laurentCoeff_laurentMonomial]
    have h0 : n ≠ 0 := by rcases hn with hlt | hgt <;> omega
    have h1 : (1 : ℤ) ≠ n := by rcases hn with hlt | hgt <;> omega
    simp [h0, h1]
  have hf_coeff : laurentCoeff 1 f = B := by
    dsimp [f]
    rw [laurentCoeff_add, laurentCoeff_one, laurentCoeff_laurentMonomial]
    simp
  have hf_ne : laurentCoeff 1 f ≠ 0 := by
    rw [hf_coeff]
    intro h0
    have h10 := congr_fun (congr_fun h0 1) 0
    simp [B] at h10
  have hf0 : (laurentCoeff 0 f).det ≠ 0 := by
    have h0 : laurentCoeff 0 f = 1 := by
      dsimp [f]
      rw [laurentCoeff_add, laurentCoeff_one, laurentCoeff_laurentMonomial]
      simp
    rw [h0]
    simp
  have hnoncomm :
      laurentCoeff (-1) ζ₁ * laurentCoeff 1 f ≠ laurentCoeff 1 f * laurentCoeff (-1) ζ₁ := by
    rw [hζ₁_coeff, hf_coeff]
    intro hcomm
    have h00 := congr_fun (congr_fun hcomm 0) 0
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h00
  rcases theorem1_m_eq_two hζ₁ hf hf0 with ⟨u, hu_plus, hu_unit, hu_det, _, hFU⟩
  exact ⟨ζ₁, f, hζ₁, hζ₁_ne, hf, hf_ne, hf0, hnoncomm, u, hu_plus, hu_unit, hu_det, hFU⟩

end Papers.arxiv_2503_02553
