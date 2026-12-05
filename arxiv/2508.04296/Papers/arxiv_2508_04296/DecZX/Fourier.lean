module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Titouan Carette, Daniela Cojocaru, Renaud
   Vilmart, "The decohered ZX-calculus", arXiv:2508.04296, https://arxiv.org/abs/2508.04296.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_04296.DecZX.GreenEffects

/-!
# Diagrammatic Fourier Transform and Fourier Normal Form (Section 5.2, Part 1)

This module formalizes the core Fourier normal form infrastructure from Section 5.2 of Carette,
Cojocaru, and Vilmart (`main.tex:380-405`):
- `fnf`: Fourier normal form `0 → n` (`main.tex:384-386`) and its evaluation `interp_fnf`.
- `prop_uniquefnf`: Proposition 7 (`prop:uniquefnf`, `main.tex:390-392`) — unique FNF
  representation of every full-support vector `v : 𝔽₂ⁿ → ℝ≥0`.
- First three cases of Proposition 8 (`prop:lfnf`, `main.tex:396-398`): `gState_eq_fnf`,
  `gSpider_rSpider_eq_fnf`, `fnf_postselect_last`, `fnf_postselect_rZeroEffect`, `fnf_rShift`,
  and tensor product `fnf_par` (the fourth Rule-`L` discard case is in `DecZX.FourierDiscard`).
- `prop_perm`: Proposition 9 (`prop:perm`, `main.tex:402-404`) — action of invertible matrix
  arrows `GL_n(𝔽₂)` on Fourier normal forms.
-/

public section

namespace Papers.arxiv_2508_04296

open scoped Matrix NNReal

namespace DecZX

open scoped Papers.arxiv_2508_04296.DecZX

/-! ### Fourier normal form definition and Proposition 7 (`prop:uniquefnf`) -/

/-- Fourier normal form diagram `0 → n` (`main.tex:384-386`):
`Λ · (gUniform n ; gCopy n ; (idDiag n ⊗ (matArrow (subsetMat n)ᵀ ; gEffects lam)))`. -/
@[expose] noncomputable def fnf {n : ℕ} (Λ : ℝ≥0) (lam : Fin (2 ^ n - 1) → ℝ≥0) : DecZX 0 n :=
  scaleDiag Λ
    (seq (gUniform n)
      (seq (gCopy n)
        (castDiag rfl (Nat.add_zero n)
          (par (idDiag n) (seq (matArrow (subsetMat n)ᵀ) (gEffects lam))))))

theorem fnf_eq_scaleDiag {n : ℕ} (Λ : ℝ≥0) (lam : Fin (2 ^ n - 1) → ℝ≥0) :
    fnf Λ lam =
      scaleDiag Λ
        (seq (gUniform n)
          (seq (gCopy n)
            (castDiag rfl (Nat.add_zero n)
              (par (idDiag n) (seq (matArrow (subsetMat n)ᵀ) (gEffects lam)))))) := by rfl

/-- Interpretation of a Fourier normal form (`main.tex:388`). -/
theorem interp_fnf {n : ℕ} (Λ : ℝ≥0) (lam : Fin (2 ^ n - 1) → ℝ≥0)
    (u : QubitBasis n) (z : QubitBasis 0) :
    (fnf Λ lam).interp u z =
      Λ * ∏ j : Fin (2 ^ n - 1), lam j ^ (bitDot u (nonzeroBasisEquiv n j).1).val := by
  have hE : ∀ (w : QubitBasis n) (v0 : QubitBasis 0),
      (seq (matArrow (subsetMat n)ᵀ) (gEffects lam)).interp v0 w =
        ∏ j : Fin (2 ^ n - 1), lam j ^ (bitDot w (nonzeroBasisEquiv n j).1).val := by
    intro w v0
    simp only [interp_seq, Matrix.mul_apply, interp_matArrow, interp_gEffects, detMatNNReal_apply]
    rw [Finset.sum_eq_single ((subsetMat n)ᵀ.mulVec w)]
    · simp only [↓reduceIte, mul_one, subsetMat_transpose_mulVec]
    · intro b _ hb; simp [hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp only [fnf, interp_scaleDiag, Matrix.smul_apply, smul_eq_mul, interp_seq]
  congr 1
  simp only [Matrix.mul_apply, interp_gUniform, mul_one]
  trans ∑ w : QubitBasis n,
      (castDiag rfl (Nat.add_zero n)
        (par (idDiag n) (seq (matArrow (subsetMat n)ᵀ) (gEffects lam)))).interp u
          ((splitBasis n n).symm (w, w))
  · apply Finset.sum_congr rfl; intro w _
    rw [Finset.sum_eq_single ((splitBasis n n).symm (w, w))]
    · simp [interp_gCopy, detMatNNReal_apply]
    · intro b _ hb; simp [interp_gCopy, detMatNNReal_apply, hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [Finset.sum_eq_single u]
    · simp only [interp_castDiag, interp_par, interp_idDiag, castMat_apply, tensorMat_apply,
        Matrix.one_apply, hE]
      have hrf1 : (castBasis (rfl : n + n = n + n)).symm ((splitBasis n n).symm (u, u)) =
          (splitBasis n n).symm (u, u) := by
        funext i; rw [castBasis_symm_apply]; rfl
      have hrf2 : (splitBasis n 0 ((castBasis (Nat.add_zero n)).symm u)).1 = u := by
        funext i; rw [splitBasis_apply_fst, castBasis_symm_apply]; rfl
      rw [hrf1, Equiv.apply_symm_apply, hrf2]
      simp
    · intro w _ hw
      simp only [interp_castDiag, interp_par, interp_idDiag, castMat_apply, tensorMat_apply,
        Matrix.one_apply]
      have hrf1 : (castBasis (rfl : n + n = n + n)).symm ((splitBasis n n).symm (w, w)) =
          (splitBasis n n).symm (w, w) := by
        funext i; rw [castBasis_symm_apply]; rfl
      have hrf2 : (splitBasis n 0 ((castBasis (Nat.add_zero n)).symm u)).1 = u := by
        funext i; rw [splitBasis_apply_fst, castBasis_symm_apply]; rfl
      rw [hrf1, Equiv.apply_symm_apply, hrf2]
      simp [hw.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim

private theorem prod_nonzeroBasisEquiv {n : ℕ} (f : QubitBasis n → ℝ≥0) (hf0 : f 0 = 1) :
    (∏ j : Fin (2 ^ n - 1), f (nonzeroBasisEquiv n j).1) = ∏ y : QubitBasis n, f y := by
  have h1 : (∏ j : Fin (2 ^ n - 1), f (nonzeroBasisEquiv n j).1) =
      ∏ y : { x : QubitBasis n // x ≠ 0 }, f y.1 :=
    Fintype.prod_equiv (nonzeroBasisEquiv n) _ (fun y ↦ f y.1) (fun _ ↦ rfl)
  rw [h1, ← Finset.prod_subtype (Finset.univ.erase (0 : QubitBasis n)) (by simp)]
  have h2 := Finset.mul_prod_erase (Finset.univ : Finset (QubitBasis n)) f
    (Finset.mem_univ (0 : QubitBasis n))
  rw [hf0, one_mul] at h2
  exact h2

/-- Explicit Walsh–Fourier inversion for `fnf` (`prop:uniquefnf`, `main.tex:391`). -/
theorem fnf_fourierParam_interp {n : ℕ} (v : QubitBasis n → ℝ≥0) (hv : ∀ x, 0 < v x)
    (u : QubitBasis n) :
    (fnf (v 0) (fourierParamNNReal v)).interp u 0 = v u := by
  rw [interp_fnf]
  have hprod : (∏ j : Fin (2 ^ n - 1),
        (fourierParamNNReal v j) ^ (bitDot u (nonzeroBasisEquiv n j).1).val) =
      ∏ y : QubitBasis n, (fourierParam v y) ^ (bitDot u y).val :=
    prod_nonzeroBasisEquiv (fun y ↦ (fourierParam v y) ^ (bitDot u y).val)
      (by simp [fourierParam_zero])
  rw [hprod]
  exact fourier_mul_inversion hv u

/-- Proposition 7 (`prop:uniquefnf`, `main.tex:390-392`): every full-support vector
`v : 𝔽₂ⁿ → ℝ≥0` has a unique representation in Fourier normal form with `Λ > 0` and
`∀ j, lam j > 0`. -/
theorem prop_uniquefnf {n : ℕ} (v : QubitBasis n → ℝ≥0) (hv : ∀ x, 0 < v x) :
    ∃! p : { Λ : ℝ≥0 // 0 < Λ } × { lam : Fin (2 ^ n - 1) → ℝ≥0 // ∀ j, 0 < lam j },
      ∀ u, (fnf p.1.1 p.2.1).interp u 0 = v u := by
  refine ⟨(⟨v 0, hv 0⟩, ⟨fourierParamNNReal v, fun j ↦ fourierParam_pos hv _⟩),
    fun u ↦ fnf_fourierParam_interp v hv u, ?_⟩
  rintro ⟨⟨Λ, hΛ⟩, ⟨lam, hlam⟩⟩ hEq
  let μ : QubitBasis n → ℝ≥0 := fun y ↦
    if hy : y = 0 then 1 else lam ((nonzeroBasisEquiv n).symm ⟨y, hy⟩)
  have hμ0 : μ 0 = 1 := by simp [μ]
  have hμ : ∀ y, 0 < μ y := by
    intro y
    by_cases hy : y = 0
    · simp [μ, hy]
    · simp only [μ, hy, ↓reduceDIte]; exact hlam _
  have hmul : ∀ x : QubitBasis n, Λ * ∏ y : QubitBasis n, μ y ^ (bitDot x y).val = v x := by
    intro x
    have h0 := hEq x
    rw [interp_fnf] at h0
    rw [← h0]
    congr 1
    rw [← prod_nonzeroBasisEquiv (fun y ↦ μ y ^ (bitDot x y).val) (by simp [hμ0])]
    apply Finset.prod_congr rfl
    intro j _
    have hne : (nonzeroBasisEquiv n j).1 ≠ 0 := (nonzeroBasisEquiv n j).2
    simp only [μ, hne, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
  obtain ⟨hΛ_eq, hμ_eq⟩ := fourier_mul_unique hv hΛ hμ0 hμ hmul
  apply Prod.ext
  · exact Subtype.ext hΛ_eq
  · apply Subtype.ext
    funext j
    have hne : (nonzeroBasisEquiv n j).1 ≠ 0 := (nonzeroBasisEquiv n j).2
    have h1 := congr_fun hμ_eq (nonzeroBasisEquiv n j).1
    simp only [μ, hne, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply] at h1
    exact h1

/-! ### Permutation induced by `GL_n(𝔽₂)` on nonzero vectors (`prop:perm`) -/

/-- Action of an invertible matrix `A ∈ GL_n(𝔽₂)` on nonzero vectors via `x ↦ Aᵀ x`,
encoded as a permutation of `Fin (2 ^ n - 1)`. -/
noncomputable def subsetPerm {n : ℕ} {A : Matrix (Fin n) (Fin n) (ZMod 2)} (hA : IsUnit A) :
    Equiv.Perm (Fin (2 ^ n - 1)) :=
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  let f : { x : QubitBasis n // x ≠ 0 } → { x : QubitBasis n // x ≠ 0 } := fun x ↦
    ⟨Aᵀ.mulVec x.1, fun h0 ↦ x.2 (by
      have h1 := congrArg (fun v ↦ (A⁻¹)ᵀ.mulVec v) h0
      rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
        Matrix.mul_nonsing_inv A hdet, Matrix.transpose_one, Matrix.one_mulVec] at h1
      exact h1)⟩
  let g : { x : QubitBasis n // x ≠ 0 } → { x : QubitBasis n // x ≠ 0 } := fun x ↦
    ⟨(A⁻¹)ᵀ.mulVec x.1, fun h0 ↦ x.2 (by
      have h1 := congrArg (fun v ↦ Aᵀ.mulVec v) h0
      rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
        Matrix.nonsing_inv_mul A hdet, Matrix.transpose_one, Matrix.one_mulVec] at h1
      exact h1)⟩
  let eSub : Equiv.Perm { x : QubitBasis n // x ≠ 0 } :=
    { toFun := f
      invFun := g
      left_inv := fun x ↦ Subtype.ext (by
        simp only [f, g, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
          Matrix.mul_nonsing_inv A hdet, Matrix.transpose_one, Matrix.one_mulVec])
      right_inv := fun x ↦ Subtype.ext (by
        simp only [f, g, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
          Matrix.nonsing_inv_mul A hdet, Matrix.transpose_one, Matrix.one_mulVec]) }
  ((nonzeroBasisEquiv n).trans eSub).trans (nonzeroBasisEquiv n).symm

theorem subsetPerm_apply {n : ℕ} {A : Matrix (Fin n) (Fin n) (ZMod 2)} (hA : IsUnit A)
    (j : Fin (2 ^ n - 1)) :
    (nonzeroBasisEquiv n (subsetPerm hA j)).1 = Aᵀ.mulVec (nonzeroBasisEquiv n j).1 := by
  simp [subsetPerm]

theorem subsetPerm_symm_apply {n : ℕ} {A : Matrix (Fin n) (Fin n) (ZMod 2)} (hA : IsUnit A)
    (j : Fin (2 ^ n - 1)) :
    (nonzeroBasisEquiv n ((subsetPerm hA).symm j)).1 =
      (A⁻¹)ᵀ.mulVec (nonzeroBasisEquiv n j).1 := by
  simp [subsetPerm]

theorem subsetMat_transpose_mul_inv {n : ℕ} {A : Matrix (Fin n) (Fin n) (ZMod 2)} (hA : IsUnit A) :
    (subsetMat n)ᵀ * A⁻¹ = permMat (subsetPerm hA) * (subsetMat n)ᵀ := by
  ext j i
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single ((subsetPerm hA).symm j)]
  · simp only [permMat_apply, Equiv.apply_symm_apply, ↓reduceIte, one_mul,
      Matrix.transpose_apply, subsetMat_apply, subsetPerm_symm_apply, Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl; intro k _; exact mul_comm _ _
  · intro k _ hk
    have hne : j ≠ subsetPerm hA k := fun h ↦ hk (by rw [h, Equiv.symm_apply_apply])
    simp [permMat_apply, hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

namespace DiagramEq

/-! ### Helper algebraic rules for Fourier normal form reductions -/

theorem rXor_rZeroState_right (m : ℕ) :
    seq (castDiag (Nat.add_zero m) rfl (par (idDiag m) (rZeroState m))) (rXor m) ≋ idDiag m := by
  induction m with
  | zero =>
    exact trans (seq_cong (par_empty_right empty) (refl empty)) (seq_id_left empty)
  | succ m ih =>
    have hL : castDiag (Nat.add_zero (m + 1)) rfl (par (idDiag (m + 1)) (rZeroState (m + 1))) ≋
        seq (par (castDiag (Nat.add_zero m) rfl (par (idDiag m) (rZeroState m)))
              (castDiag (Nat.add_zero 1) rfl (par wire (rSpider 0 1 Prob.zero))))
            (midSwapBlock m m 1 1) := by
      have hid : idDiag (m + 1) ≋ par (idDiag m) wire :=
        trans (symm (idDiag_add m 1)) (par_cong (refl (idDiag m)) idDiag_one)
      have hrz : rZeroState (m + 1) ≋ castDiag (by omega : 0 + 0 = 0) rfl
          (par (rZeroState m) (rSpider 0 1 Prob.zero)) := refl _
      have hnat := midSwapBlock_nat (idDiag m) (rZeroState m) wire (rSpider 0 1 Prob.zero)
      have hms0 : midSwapBlock m 0 1 0 ≋
          castDiag rfl (by omega : (m + 0) + (1 + 0) = (m + 1) + (0 + 0))
            (idDiag ((m + 0) + (1 + 0))) := midSwapBlock_zero_b m 1 0
      have h1 := trans (seq_cong (symm hms0) (refl _)) (symm hnat)
      have h2 := castDiag_cong (by omega : (m + 0) + (1 + 0) = m + 1) rfl h1
      rw [castDiag_seq (by omega : (m + 0) + (1 + 0) = m + 1)
        (by omega : (m + 1) + (0 + 0) = (m + 1) + (0 + 0)) rfl, castDiag_comp] at h2
      have hid_cast : seq (castDiag (by omega : (m + 0) + (1 + 0) = m + 1)
            (by omega : (m + 1) + (0 + 0) = (m + 1) + (0 + 0))
            (castDiag rfl (by omega : (m + 0) + (1 + 0) = (m + 1) + (0 + 0))
              (idDiag ((m + 0) + (1 + 0)))))
            (par (par (idDiag m) wire) (par (rZeroState m) (rSpider 0 1 Prob.zero))) ≋
          castDiag (by omega : (m + 1) + (0 + 0) = m + 1) rfl
            (par (par (idDiag m) wire) (par (rZeroState m) (rSpider 0 1 Prob.zero))) := by
        rw [castDiag_comp]
        have heq : castDiag (by omega : (m + 0) + (1 + 0) = m + 1)
              (by omega : (m + 0) + (1 + 0) = (m + 1) + (0 + 0)) (idDiag ((m + 0) + (1 + 0))) =
            castDiag (by omega : (m + 1) + (0 + 0) = m + 1) rfl (idDiag ((m + 1) + (0 + 0))) := by
          have hi : ∀ {a b c : ℕ} (h1 : a = b) (h2 : a = c),
              castDiag h1 h2 (idDiag a) = castDiag (h2.symm.trans h1) rfl (idDiag c) := by
            intro a b c h1 h2; subst h1; subst h2; rfl
          exact hi _ _
        have hcs : castDiag (by omega : (m + 1) + (0 + 0) = m + 1) rfl
              (seq (idDiag ((m + 1) + (0 + 0)))
                (par (par (idDiag m) wire) (par (rZeroState m) (rSpider 0 1 Prob.zero)))) =
            seq (castDiag (by omega : (m + 1) + (0 + 0) = m + 1) rfl (idDiag ((m + 1) + (0 + 0))))
              (par (par (idDiag m) wire) (par (rZeroState m) (rSpider 0 1 Prob.zero))) :=
          castDiag_seq (by omega : (m + 1) + (0 + 0) = m + 1) rfl rfl _ _
        rw [heq, ← hcs]
        exact castDiag_cong _ rfl (seq_id_left _)
      have hpc := castDiag_par (Nat.add_zero m) (rfl : m + m = m + m)
        (Nat.add_zero 1) (rfl : 1 + 1 = 1 + 1)
        (par (idDiag m) (rZeroState m)) (par wire (rSpider 0 1 Prob.zero))
      have hRHS : castDiag (by omega : (m + 0) + (1 + 0) = m + 1) rfl
            (seq (par (par (idDiag m) (rZeroState m)) (par wire (rSpider 0 1 Prob.zero)))
              (midSwapBlock m m 1 1)) =
          seq (par (castDiag (Nat.add_zero m) rfl (par (idDiag m) (rZeroState m)))
                (castDiag (Nat.add_zero 1) rfl (par wire (rSpider 0 1 Prob.zero))))
              (midSwapBlock m m 1 1) := by
        rw [castDiag_seq (by omega : (m + 0) + (1 + 0) = m + 1) rfl rfl, hpc]
        rfl
      rw [hRHS] at h2
      have hLHS : castDiag (Nat.add_zero (m + 1)) rfl (par (idDiag (m + 1)) (rZeroState (m + 1))) ≋
          castDiag (by omega : (m + 1) + (0 + 0) = m + 1) rfl
            (par (par (idDiag m) wire) (par (rZeroState m) (rSpider 0 1 Prob.zero))) :=
        castDiag_cong (Nat.add_zero (m + 1)) rfl (par_cong hid hrz)
      exact trans hLHS (trans (symm hid_cast) h2)
    have h1x : seq (castDiag (Nat.add_zero 1) rfl (par wire (rSpider 0 1 Prob.zero)))
        (rSpider 2 1 Prob.zero) ≋ wire := rSpider_xor_zero_right
    calc seq (castDiag (Nat.add_zero (m + 1)) rfl (par (idDiag (m + 1)) (rZeroState (m + 1))))
            (rXor (m + 1))
        ≋ seq (seq (par (castDiag (Nat.add_zero m) rfl (par (idDiag m) (rZeroState m)))
                (castDiag (Nat.add_zero 1) rfl (par wire (rSpider 0 1 Prob.zero))))
              (midSwapBlock m m 1 1))
            (seq (midSwapBlock m 1 m 1) (par (rXor m) (rSpider 2 1 Prob.zero))) :=
          seq_cong hL (rXor_succ_eq m)
      _ ≋ seq (par (castDiag (Nat.add_zero m) rfl (par (idDiag m) (rZeroState m)))
              (castDiag (Nat.add_zero 1) rfl (par wire (rSpider 0 1 Prob.zero))))
            (seq (seq (midSwapBlock m m 1 1) (midSwapBlock m 1 m 1))
              (par (rXor m) (rSpider 2 1 Prob.zero))) :=
          trans (seq_assoc _ _ _) (seq_cong (refl _) (symm (seq_assoc _ _ _)))
      _ ≋ seq (par (castDiag (Nat.add_zero m) rfl (par (idDiag m) (rZeroState m)))
              (castDiag (Nat.add_zero 1) rfl (par wire (rSpider 0 1 Prob.zero))))
            (par (rXor m) (rSpider 2 1 Prob.zero)) :=
          seq_cong (refl _) (trans (seq_cong (midSwapBlock_self m m 1 1) (refl _)) (seq_id_left _))
      _ ≋ par (seq (castDiag (Nat.add_zero m) rfl (par (idDiag m) (rZeroState m))) (rXor m))
            (seq (castDiag (Nat.add_zero 1) rfl (par wire (rSpider 0 1 Prob.zero)))
              (rSpider 2 1 Prob.zero)) := interchange _ _ _ _
      _ ≋ par (idDiag m) wire := par_cong ih h1x
      _ ≋ idDiag (m + 1) := trans (par_cong (refl _) (symm idDiag_one)) (idDiag_add m 1)

theorem matArrow_stackCols_rZeroState_right {m n₁ n₂ : ℕ}
    (A : Matrix (Fin m) (Fin n₁) (ZMod 2)) (B : Matrix (Fin m) (Fin n₂) (ZMod 2)) :
    seq (castDiag (Nat.add_zero n₁) rfl (par (idDiag n₁) (rZeroState n₂)))
      (matArrow (stackCols A B)) ≋ matArrow A := by
  calc seq (castDiag (Nat.add_zero n₁) rfl (par (idDiag n₁) (rZeroState n₂)))
          (matArrow (stackCols A B))
      ≋ seq (seq (castDiag (Nat.add_zero n₁) rfl (par (idDiag n₁) (rZeroState n₂)))
            (par (matArrow A) (matArrow B))) (rXor m) :=
        trans (seq_cong (refl _) (matArrow_colStack A B)) (symm (seq_assoc _ _ _))
    _ ≋ seq (castDiag (Nat.add_zero n₁) rfl
            (par (seq (idDiag n₁) (matArrow A)) (seq (rZeroState n₂) (matArrow B)))) (rXor m) := by
        have hc : seq (castDiag (Nat.add_zero n₁) rfl (par (idDiag n₁) (rZeroState n₂)))
              (par (matArrow A) (matArrow B)) =
            castDiag (Nat.add_zero n₁) rfl
              (seq (par (idDiag n₁) (rZeroState n₂)) (par (matArrow A) (matArrow B))) :=
          (castDiag_seq (Nat.add_zero n₁) rfl rfl _ _).symm
        rw [hc]
        exact seq_cong (castDiag_cong (Nat.add_zero n₁) rfl (interchange _ _ _ _)) (refl _)
    _ ≋ seq (castDiag (Nat.add_zero n₁) rfl (par (matArrow A) (rZeroState m))) (rXor m) :=
        seq_cong (castDiag_cong (Nat.add_zero n₁) rfl
          (par_cong (seq_id_left _) (matArrow_rZeroState B))) (refl _)
    _ ≋ seq (matArrow A)
          (seq (castDiag (Nat.add_zero m) rfl (par (idDiag m) (rZeroState m))) (rXor m)) := by
        have hfac : castDiag (Nat.add_zero n₁) rfl (par (matArrow A) (rZeroState m)) ≋
            seq (matArrow A) (castDiag (Nat.add_zero m) rfl (par (idDiag m) (rZeroState m))) := by
          have h1 : par (matArrow A) (rZeroState m) ≋
              seq (par (matArrow A) empty) (par (idDiag m) (rZeroState m)) :=
            trans (par_cong (symm (seq_id_right _)) (symm (seq_id_left _)))
              (symm (interchange _ _ _ _))
          have hc := castDiag_cong (Nat.add_zero n₁) rfl h1
          rw [castDiag_seq (Nat.add_zero n₁) (Nat.add_zero m) rfl] at hc
          exact trans hc (seq_cong (par_empty_right _) (refl _))
        exact trans (seq_cong hfac (refl _)) (seq_assoc _ _ _)
    _ ≋ seq (matArrow A) (idDiag m) := seq_cong (refl _) (rXor_rZeroState_right m)
    _ ≋ matArrow A := seq_id_right _

theorem fnf_scale {n : ℕ} (s Λ : ℝ≥0) (lam : Fin (2 ^ n - 1) → ℝ≥0) :
    scaleDiag s (fnf Λ lam) ≋ fnf (s * Λ) lam :=
  scaleDiag_mul s Λ _

/-- Master compression lemma: any diagram
`Λ · (gUniform n ; gCopy n ; (id ⊗ (matArrow A ; gEffects μ)))` reduces syntactically to a
Fourier normal form `fnf Λ lam`. -/
theorem fnf_of_matArrow_gEffects {m n : ℕ} (Λ : ℝ≥0) (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (μ : Fin m → ℝ≥0) :
    scaleDiag Λ
      (seq (gUniform n)
        (seq (gCopy n)
          (castDiag rfl (Nat.add_zero n) (par (idDiag n) (seq (matArrow A) (gEffects μ)))))) ≋
      fnf Λ (fun k ↦ ∏ i : Fin m,
        if (fun j ↦ A i j) = (nonzeroBasisEquiv n k).1 then μ i else 1) :=
  scaleDiag_cong Λ (seq_cong (refl _) (seq_cong (refl _)
    (castDiag_cong rfl (Nat.add_zero n) (par_cong (refl _) (matArrow_gEffects_to_subsetMat A μ)))))

/-- Applying a 1-qubit effect `e₁` to the last wire of an `(n + 1)`-qubit
`gUniform ; gCopy ; (id ⊗ E)` diagram splits off a 1-qubit state feeding into `E`. -/
theorem gUniform_gCopy_apply_last_effect {n : ℕ} (e₁ : DecZX 1 0) (E : DecZX (n + 1) 0) :
    seq (gUniform (n + 1))
      (seq (gCopy (n + 1))
        (seq (castDiag rfl (Nat.add_zero (n + 1)) (par (idDiag (n + 1)) E))
          (castDiag rfl (Nat.add_zero n) (par (idDiag n) e₁)))) ≋
    seq (gUniform n)
      (seq (gCopy n)
        (castDiag rfl (Nat.add_zero n)
          (par (idDiag n)
            (seq (castDiag (Nat.add_zero n) rfl
              (par (idDiag n)
                (seq (gUniform 1)
                  (seq (gCopy 1) (castDiag rfl (Nat.zero_add 1) (par e₁ wire))))))
              E)))) := by
  set S₁ : DecZX 0 1 :=
    seq (gUniform 1) (seq (gCopy 1) (castDiag rfl (Nat.zero_add 1) (par e₁ wire)))
  have hid : idDiag (n + 1) ≋ par (idDiag n) wire :=
    trans (symm (idDiag_add n 1)) (par_cong (refl (idDiag n)) idDiag_one)
  have h1 : seq (castDiag rfl (Nat.add_zero (n + 1)) (par (idDiag (n + 1)) E))
        (castDiag rfl (Nat.add_zero n) (par (idDiag n) e₁)) ≋
      seq (par (par (idDiag n) e₁) (par (idDiag n) wire))
        (castDiag (by omega : (n + 0) + (n + 1) = n + (n + 1)) (Nat.add_zero n)
          (par (idDiag n) E)) := by
    have hstep1 : seq (castDiag rfl (Nat.add_zero (n + 1)) (par (idDiag (n + 1)) E))
          (castDiag rfl (Nat.add_zero n) (par (idDiag n) e₁)) ≋
        castDiag rfl (by omega : (n + 0) + 0 = n) (par (par (idDiag n) e₁) E) := by
      have hpe : castDiag rfl (Nat.add_zero n) (par (idDiag n) e₁) ≋
          castDiag (Nat.add_zero (n + 1)) (by omega : (n + 0) + 0 = n)
            (par (par (idDiag n) e₁) empty) := by
        have h := castDiag_cong (Nat.add_zero (n + 1)) (Nat.add_zero n)
          (symm (par_empty_right (par (idDiag n) e₁)))
        rw [castDiag_comp] at h
        exact h
      calc seq (castDiag rfl (Nat.add_zero (n + 1)) (par (idDiag (n + 1)) E))
              (castDiag rfl (Nat.add_zero n) (par (idDiag n) e₁))
          ≋ seq (castDiag rfl (Nat.add_zero (n + 1)) (par (idDiag (n + 1)) E))
              (castDiag (Nat.add_zero (n + 1)) (by omega : (n + 0) + 0 = n)
                (par (par (idDiag n) e₁) empty)) := seq_cong (refl _) hpe
        _ = castDiag rfl (by omega : (n + 0) + 0 = n)
              (seq (par (idDiag (n + 1)) E) (par (par (idDiag n) e₁) empty)) :=
            (castDiag_seq rfl (Nat.add_zero (n + 1)) (by omega : (n + 0) + 0 = n) _ _).symm
        _ ≋ castDiag rfl (by omega : (n + 0) + 0 = n)
              (par (seq (idDiag (n + 1)) (par (idDiag n) e₁)) (seq E empty)) :=
            castDiag_cong rfl _ (interchange _ _ _ _)
        _ ≋ castDiag rfl (by omega : (n + 0) + 0 = n) (par (par (idDiag n) e₁) E) :=
            castDiag_cong rfl _ (par_cong (seq_id_left _) (seq_id_right _))
    have hstep2 : par (par (idDiag n) e₁) E ≋
        seq (par (par (idDiag n) e₁) (par (idDiag n) wire))
          (par (castDiag (Nat.add_zero n).symm rfl (idDiag n)) E) := by
      have hL : par (idDiag n) e₁ ≋
          seq (par (idDiag n) e₁) (castDiag (Nat.add_zero n).symm rfl (idDiag n)) := by
        have h := symm (seq_id_right (castDiag rfl (Nat.add_zero n) (par (idDiag n) e₁)))
        have hc := castDiag_cong rfl (Nat.add_zero n).symm h
        rw [castDiag_comp, castDiag_seq rfl (Nat.add_zero n).symm (Nat.add_zero n).symm,
          castDiag_comp] at hc
        exact hc
      have hR : E ≋ seq (par (idDiag n) wire) E :=
        trans (symm (seq_id_left E)) (seq_cong (symm hid) (refl E))
      exact trans (par_cong hL hR) (symm (interchange _ _ _ _))
    have hc := castDiag_cong rfl (by omega : (n + 0) + 0 = n) hstep2
    rw [castDiag_seq rfl rfl (by omega : (n + 0) + 0 = n)] at hc
    have hp : castDiag (by omega : n + (n + 1) = (n + 0) + (n + 1)) rfl (par (idDiag n) E) =
        par (castDiag (Nat.add_zero n).symm rfl (idDiag n)) E :=
      castDiag_par (Nat.add_zero n).symm (rfl : n = n) (rfl : n + 1 = n + 1)
        (rfl : 0 = 0) (idDiag n) E
    have hpc : castDiag rfl (by omega : (n + 0) + 0 = n)
          (par (castDiag (Nat.add_zero n).symm rfl (idDiag n)) E) =
        castDiag (by omega : (n + 0) + (n + 1) = n + (n + 1)) (Nat.add_zero n)
          (par (idDiag n) E) := by
      rw [← hp, castDiag_comp]
    rw [hpc] at hc
    exact trans hstep1 hc
  have hnat := symm (midSwapBlock_nat (idDiag n) (idDiag n) e₁ wire)
  have hms0 : midSwapBlock n n 0 1 ≋
      castDiag rfl (by omega : (n + n) + (0 + 1) = (n + 0) + (n + 1))
        (idDiag ((n + n) + (0 + 1))) := midSwapBlock_zero_c n n 1
  have hmid : seq (midSwapBlock n n 1 1) (par (par (idDiag n) e₁) (par (idDiag n) wire)) ≋
      castDiag rfl (by omega : (n + n) + (0 + 1) = (n + 0) + (n + 1))
        (par (par (idDiag n) (idDiag n)) (par e₁ wire)) := by
    have h := trans hnat (seq_cong (refl _) hms0)
    rw [seq_castDiag_id_right] at h
    exact trans h (castDiag_cong rfl _ (seq_id_right _))
  have htop : seq (gUniform (n + 1))
        (seq (gCopy (n + 1)) (par (par (idDiag n) e₁) (par (idDiag n) wire))) ≋
      castDiag (by omega : 0 + 0 = 0) (by omega : (n + n) + 1 = (n + 0) + (n + 1))
        (par (seq (gUniform n) (gCopy n)) S₁) := by
    have hgu : gUniform (n + 1) ≋
        castDiag (by omega : 0 + 0 = 0) rfl (par (gUniform n) (gUniform 1)) := gUniform_add n 1
    calc seq (gUniform (n + 1))
            (seq (gCopy (n + 1)) (par (par (idDiag n) e₁) (par (idDiag n) wire)))
        ≋ seq (castDiag (by omega : 0 + 0 = 0) rfl (par (gUniform n) (gUniform 1)))
            (seq (par (gCopy n) (gCopy 1))
              (castDiag rfl (by omega : (n + n) + (0 + 1) = (n + 0) + (n + 1))
                (par (par (idDiag n) (idDiag n)) (par e₁ wire)))) :=
          seq_cong hgu (trans (seq_cong (gCopy_par n 1) (refl _))
            (trans (seq_assoc _ _ _) (seq_cong (refl _) hmid)))
      _ = castDiag (by omega : 0 + 0 = 0) (by omega : (n + n) + (0 + 1) = (n + 0) + (n + 1))
            (seq (par (gUniform n) (gUniform 1))
              (seq (par (gCopy n) (gCopy 1)) (par (par (idDiag n) (idDiag n)) (par e₁ wire)))) := by
          rw [castDiag_seq (by omega : 0 + 0 = 0) rfl
            (by omega : (n + n) + (0 + 1) = (n + 0) + (n + 1)),
            castDiag_seq rfl rfl (by omega : (n + n) + (0 + 1) = (n + 0) + (n + 1))]
          rfl
      _ ≋ castDiag (by omega : 0 + 0 = 0) (by omega : (n + n) + (0 + 1) = (n + 0) + (n + 1))
            (par (seq (gUniform n) (seq (gCopy n) (par (idDiag n) (idDiag n))))
              (seq (gUniform 1) (seq (gCopy 1) (par e₁ wire)))) :=
          castDiag_cong _ _ (trans (seq_cong (refl _) (interchange _ _ _ _)) (interchange _ _ _ _))
      _ ≋ castDiag (by omega : 0 + 0 = 0) (by omega : (n + n) + 1 = (n + 0) + (n + 1))
            (par (seq (gUniform n) (gCopy n)) S₁) := by
          have hid2 : par (idDiag n) (idDiag n) ≋ idDiag (n + n) := idDiag_add n n
          have hL := seq_cong (refl (gUniform n))
            (trans (seq_cong (refl (gCopy n)) hid2) (seq_id_right _))
          have hR : seq (gUniform 1) (seq (gCopy 1) (par e₁ wire)) =
              castDiag rfl (Nat.zero_add 1).symm S₁ := by
            rw [castDiag_seq rfl rfl (Nat.zero_add 1).symm,
              castDiag_seq rfl rfl (Nat.zero_add 1).symm, castDiag_comp]
            rfl
          have hpc : castDiag rfl (by omega : (n + n) + 1 = (n + n) + (0 + 1))
                (par (seq (gUniform n) (gCopy n)) S₁) =
              par (seq (gUniform n) (gCopy n)) (castDiag rfl (Nat.zero_add 1).symm S₁) :=
            castDiag_par (rfl : 0 = 0) (rfl : n + n = n + n)
              (rfl : 0 = 0) (Nat.zero_add 1).symm (seq (gUniform n) (gCopy n)) S₁
          have h2 := castDiag_cong (by omega : 0 + 0 = 0)
            (by omega : (n + n) + (0 + 1) = (n + 0) + (n + 1))
            (par_cong hL (refl (seq (gUniform 1) (seq (gCopy 1) (par e₁ wire)))))
          rw [hR, ← hpc, castDiag_comp] at h2
          exact h2
  have hfin : seq (castDiag (by omega : 0 + 0 = 0) (by omega : (n + n) + 1 = (n + 0) + (n + 1))
          (par (seq (gUniform n) (gCopy n)) S₁))
        (castDiag (by omega : (n + 0) + (n + 1) = n + (n + 1)) (Nat.add_zero n)
          (par (idDiag n) E)) ≋
      seq (gUniform n)
        (seq (gCopy n)
          (castDiag rfl (Nat.add_zero n)
            (par (idDiag n) (seq (castDiag (Nat.add_zero n) rfl (par (idDiag n) S₁)) E)))) := by
    have hL : castDiag (by omega : 0 + 0 = 0) (Nat.add_assoc n n 1)
          (par (seq (gUniform n) (gCopy n)) S₁) ≋
        seq (gUniform n)
          (seq (gCopy n) (par (idDiag n) (castDiag (Nat.add_zero n) rfl (par (idDiag n) S₁)))) := by
      have h1 : par (seq (gUniform n) (gCopy n)) S₁ ≋
          seq (par (seq (gUniform n) (gCopy n)) empty) (par (par (idDiag n) (idDiag n)) S₁) := by
        have h := symm (interchange (seq (gUniform n) (gCopy n)) empty
          (par (idDiag n) (idDiag n)) S₁)
        exact trans (par_cong (symm (trans (seq_cong (refl _) (idDiag_add n n)) (seq_id_right _)))
          (symm (seq_id_left S₁))) h
      have h2 := castDiag_cong (by omega : 0 + 0 = 0) (Nat.add_assoc n n 1) h1
      rw [castDiag_seq (by omega : 0 + 0 = 0) (Nat.add_zero (n + n)) (Nat.add_assoc n n 1)] at h2
      have hpa := par_assoc (idDiag n) (idDiag n) S₁
      have hpc : castDiag (by omega : n + (n + 0) = n + n) rfl
            (par (idDiag n) (par (idDiag n) S₁)) =
          par (idDiag n) (castDiag (Nat.add_zero n) rfl (par (idDiag n) S₁)) :=
        castDiag_par (rfl : n = n) (rfl : n = n) (Nat.add_zero n) (rfl : n + 1 = n + 1)
          (idDiag n) (par (idDiag n) S₁)
      have h3 : castDiag (Nat.add_zero (n + n)) (Nat.add_assoc n n 1)
            (par (par (idDiag n) (idDiag n)) S₁) ≋
          par (idDiag n) (castDiag (Nat.add_zero n) rfl (par (idDiag n) S₁)) := by
        have hc := castDiag_cong (by omega : n + (n + 0) = n + n) rfl hpa
        rw [castDiag_comp, hpc] at hc
        exact hc
      exact trans h2 (trans (seq_cong (par_empty_right _) h3) (seq_assoc _ _ _))
    calc seq (castDiag (by omega : 0 + 0 = 0) (by omega : (n + n) + 1 = (n + 0) + (n + 1))
            (par (seq (gUniform n) (gCopy n)) S₁))
          (castDiag (by omega : (n + 0) + (n + 1) = n + (n + 1)) (Nat.add_zero n)
            (par (idDiag n) E))
        = seq (castDiag (by omega : 0 + 0 = 0) (Nat.add_assoc n n 1)
            (par (seq (gUniform n) (gCopy n)) S₁))
          (castDiag rfl (Nat.add_zero n) (par (idDiag n) E)) := by
          rw [seq_castDiag_mid (by omega : (n + 0) + (n + 1) = n + (n + 1)), castDiag_comp]
      _ ≋ seq (gUniform n)
            (seq (gCopy n)
              (seq (par (idDiag n) (castDiag (Nat.add_zero n) rfl (par (idDiag n) S₁)))
                (castDiag rfl (Nat.add_zero n) (par (idDiag n) E)))) :=
          trans (seq_cong hL (refl _))
            (trans (seq_assoc _ _ _) (seq_cong (refl _) (seq_assoc _ _ _)))
      _ ≋ seq (gUniform n)
            (seq (gCopy n)
              (castDiag rfl (Nat.add_zero n)
                (par (idDiag n) (seq (castDiag (Nat.add_zero n) rfl (par (idDiag n) S₁)) E)))) := by
          have hc : seq (par (idDiag n) (castDiag (Nat.add_zero n) rfl (par (idDiag n) S₁)))
                (castDiag rfl (Nat.add_zero n) (par (idDiag n) E)) =
              castDiag rfl (Nat.add_zero n)
                (seq (par (idDiag n) (castDiag (Nat.add_zero n) rfl (par (idDiag n) S₁)))
                  (par (idDiag n) E)) :=
            (castDiag_seq rfl rfl (Nat.add_zero n) _ _).symm
          rw [hc]
          exact seq_cong (refl _) (seq_cong (refl _) (castDiag_cong rfl (Nat.add_zero n)
            (trans (interchange _ _ _ _) (par_cong (seq_id_left _) (refl _)))))
  calc seq (gUniform (n + 1))
          (seq (gCopy (n + 1))
            (seq (castDiag rfl (Nat.add_zero (n + 1)) (par (idDiag (n + 1)) E))
              (castDiag rfl (Nat.add_zero n) (par (idDiag n) e₁))))
      ≋ seq (seq (gUniform (n + 1))
            (seq (gCopy (n + 1)) (par (par (idDiag n) e₁) (par (idDiag n) wire))))
          (castDiag (by omega : (n + 0) + (n + 1) = n + (n + 1)) (Nat.add_zero n)
            (par (idDiag n) E)) :=
        trans (seq_cong (refl _) (seq_cong (refl _) h1))
          (trans (seq_cong (refl _) (symm (seq_assoc _ _ _))) (symm (seq_assoc _ _ _)))
    _ ≋ seq (castDiag (by omega : 0 + 0 = 0) (by omega : (n + n) + 1 = (n + 0) + (n + 1))
            (par (seq (gUniform n) (gCopy n)) S₁))
          (castDiag (by omega : (n + 0) + (n + 1) = n + (n + 1)) (Nat.add_zero n)
            (par (idDiag n) E)) := seq_cong htop (refl _)
    _ ≋ _ := hfin

/-- Feeding `id_n ⊗ S₁` into `gCopy (n + 1) ; ((E_L1 ⊗ E_L2) ⊗ E_R)` splits off `E_L1` on the left
copy of the `n` wires and applies `E_L2` to the left copy of `S₁`. -/
theorem gCopy_add_par_effects {n : ℕ} (S₁ : DecZX 0 1) (E_L1 : DecZX n 0)
    (E_L2 : DecZX 1 0) (E_R : DecZX (n + 1) 0) :
    seq (castDiag (Nat.add_zero n) rfl (par (idDiag n) S₁))
      (seq (gCopy (n + 1))
        (castDiag rfl (by omega : 0 + 0 = 0)
          (par (castDiag rfl (by omega : 0 + 0 = 0) (par E_L1 E_L2)) E_R))) ≋
    seq (gCopy n)
      (castDiag rfl (by omega : 0 + 0 = 0)
        (par E_L1
          (seq (castDiag (Nat.add_zero n) rfl
            (par (idDiag n)
              (seq S₁ (seq (gCopy 1) (castDiag rfl (Nat.zero_add 1) (par E_L2 wire))))))
            E_R))) := by
  set S₁' : DecZX 0 1 := seq S₁ (seq (gCopy 1) (castDiag rfl (Nat.zero_add 1) (par E_L2 wire)))
  have hid : idDiag (n + 1) ≋ par (idDiag n) wire :=
    trans (symm (idDiag_add n 1)) (par_cong (refl (idDiag n)) idDiag_one)
  have hbot : castDiag rfl (by omega : 0 + 0 = 0)
        (par (castDiag rfl (by omega : 0 + 0 = 0) (par E_L1 E_L2)) E_R) ≋
      seq (par (par (idDiag n) E_L2) (par (idDiag n) wire))
        (castDiag (by omega : (n + 0) + (n + 1) = n + (n + 1)) (by omega : 0 + 0 = 0)
          (par E_L1 E_R)) := by
    have h1 : par (castDiag rfl (by omega : 0 + 0 = 0) (par E_L1 E_L2)) E_R ≋
        seq (par (par (idDiag n) E_L2) (par (idDiag n) wire))
          (par (castDiag (Nat.add_zero n).symm rfl E_L1) E_R) := by
      have hL : castDiag rfl (by omega : 0 + 0 = 0) (par E_L1 E_L2) ≋
          seq (par (idDiag n) E_L2) (castDiag (Nat.add_zero n).symm rfl E_L1) := by
        have hp : par E_L1 E_L2 ≋ seq (par (idDiag n) E_L2) (par E_L1 empty) :=
          trans (par_cong (symm (seq_id_left E_L1)) (symm (seq_id_right E_L2)))
            (symm (interchange _ _ _ _))
        have hc := castDiag_cong rfl (by omega : 0 + 0 = 0) hp
        rw [castDiag_seq rfl (Nat.add_zero n) (by omega : 0 + 0 = 0)] at hc
        have hpe : castDiag (Nat.add_zero n) (by omega : 0 + 0 = 0) (par E_L1 empty) ≋ E_L1 :=
          par_empty_right E_L1
        have hpe' := castDiag_cong (Nat.add_zero n).symm rfl hpe
        rw [castDiag_comp] at hpe'
        have hseq := seq_castDiag_mid (Nat.add_zero n) (par (idDiag n) E_L2)
          (castDiag (Nat.add_zero n) (by omega : 0 + 0 = 0) (par E_L1 empty))
        rw [castDiag_comp] at hseq
        rw [hseq] at hc
        exact trans hc (seq_cong (refl _) hpe')
      have hR : E_R ≋ seq (par (idDiag n) wire) E_R :=
        trans (symm (seq_id_left E_R)) (seq_cong (symm hid) (refl E_R))
      exact trans (par_cong hL hR) (symm (interchange _ _ _ _))
    have hc := castDiag_cong rfl (by omega : 0 + 0 = 0) h1
    rw [castDiag_seq rfl rfl (by omega : 0 + 0 = 0)] at hc
    have hp : castDiag (by omega : n + (n + 1) = (n + 0) + (n + 1)) rfl (par E_L1 E_R) =
        par (castDiag (Nat.add_zero n).symm rfl E_L1) E_R :=
      castDiag_par (Nat.add_zero n).symm (rfl : 0 = 0) (rfl : n + 1 = n + 1)
        (rfl : 0 = 0) E_L1 E_R
    rw [← hp, castDiag_comp] at hc
    exact hc
  have hnat := symm (midSwapBlock_nat (idDiag n) (idDiag n) E_L2 wire)
  have hms0 : midSwapBlock n n 0 1 ≋
      castDiag rfl (by omega : (n + n) + (0 + 1) = (n + 0) + (n + 1))
        (idDiag ((n + n) + (0 + 1))) := midSwapBlock_zero_c n n 1
  have hmid : seq (midSwapBlock n n 1 1) (par (par (idDiag n) E_L2) (par (idDiag n) wire)) ≋
      castDiag rfl (by omega : (n + n) + (0 + 1) = (n + 0) + (n + 1))
        (par (par (idDiag n) (idDiag n)) (par E_L2 wire)) := by
    have h := trans hnat (seq_cong (refl _) hms0)
    rw [seq_castDiag_id_right] at h
    exact trans h (castDiag_cong rfl _ (seq_id_right _))
  have htop : seq (castDiag (Nat.add_zero n) rfl (par (idDiag n) S₁))
        (seq (gCopy (n + 1)) (par (par (idDiag n) E_L2) (par (idDiag n) wire))) ≋
      castDiag (Nat.add_zero n) (by omega : (n + n) + 1 = (n + 0) + (n + 1))
        (par (gCopy n) S₁') := by
    calc seq (castDiag (Nat.add_zero n) rfl (par (idDiag n) S₁))
            (seq (gCopy (n + 1)) (par (par (idDiag n) E_L2) (par (idDiag n) wire)))
        ≋ seq (castDiag (Nat.add_zero n) rfl (par (idDiag n) S₁))
            (seq (par (gCopy n) (gCopy 1))
              (castDiag rfl (by omega : (n + n) + (0 + 1) = (n + 0) + (n + 1))
                (par (par (idDiag n) (idDiag n)) (par E_L2 wire)))) :=
          seq_cong (refl _) (trans (seq_cong (gCopy_par n 1) (refl _))
            (trans (seq_assoc _ _ _) (seq_cong (refl _) hmid)))
      _ = castDiag (Nat.add_zero n) (by omega : (n + n) + (0 + 1) = (n + 0) + (n + 1))
            (seq (par (idDiag n) S₁)
              (seq (par (gCopy n) (gCopy 1))
                (par (par (idDiag n) (idDiag n)) (par E_L2 wire)))) := by
          rw [castDiag_seq (Nat.add_zero n) rfl
            (by omega : (n + n) + (0 + 1) = (n + 0) + (n + 1)),
            castDiag_seq rfl rfl (by omega : (n + n) + (0 + 1) = (n + 0) + (n + 1))]
          rfl
      _ ≋ castDiag (Nat.add_zero n) (by omega : (n + n) + (0 + 1) = (n + 0) + (n + 1))
            (par (seq (idDiag n) (seq (gCopy n) (par (idDiag n) (idDiag n))))
              (seq S₁ (seq (gCopy 1) (par E_L2 wire)))) :=
          castDiag_cong _ _ (trans (seq_cong (refl _) (interchange _ _ _ _)) (interchange _ _ _ _))
      _ ≋ castDiag (Nat.add_zero n) (by omega : (n + n) + 1 = (n + 0) + (n + 1))
            (par (gCopy n) S₁') := by
          have hid2 : par (idDiag n) (idDiag n) ≋ idDiag (n + n) := idDiag_add n n
          have hL : seq (idDiag n) (seq (gCopy n) (par (idDiag n) (idDiag n))) ≋ gCopy n :=
            trans (seq_id_left _) (trans (seq_cong (refl _) hid2) (seq_id_right _))
          have hR : seq S₁ (seq (gCopy 1) (par E_L2 wire)) =
              castDiag rfl (Nat.zero_add 1).symm S₁' := by
            rw [castDiag_seq rfl rfl (Nat.zero_add 1).symm,
              castDiag_seq rfl rfl (Nat.zero_add 1).symm, castDiag_comp]
            rfl
          have hpc : castDiag rfl (by omega : (n + n) + 1 = (n + n) + (0 + 1))
                (par (gCopy n) S₁') =
              par (gCopy n) (castDiag rfl (Nat.zero_add 1).symm S₁') :=
            castDiag_par (rfl : n = n) (rfl : n + n = n + n)
              (rfl : 0 = 0) (Nat.zero_add 1).symm (gCopy n) S₁'
          have h2 := castDiag_cong (Nat.add_zero n)
            (by omega : (n + n) + (0 + 1) = (n + 0) + (n + 1))
            (par_cong hL (refl (seq S₁ (seq (gCopy 1) (par E_L2 wire)))))
          rw [hR, ← hpc, castDiag_comp] at h2
          exact h2
  have hL : castDiag (Nat.add_zero n) (Nat.add_assoc n n 1) (par (gCopy n) S₁') ≋
      seq (gCopy n) (par (idDiag n) (castDiag (Nat.add_zero n) rfl (par (idDiag n) S₁'))) := by
    have h1 : par (gCopy n) S₁' ≋
        seq (par (gCopy n) empty) (par (par (idDiag n) (idDiag n)) S₁') :=
      trans (par_cong (symm (trans (seq_cong (refl _) (idDiag_add n n)) (seq_id_right _)))
        (symm (seq_id_left S₁'))) (symm (interchange _ _ _ _))
    have h2 := castDiag_cong (Nat.add_zero n) (Nat.add_assoc n n 1) h1
    rw [castDiag_seq (Nat.add_zero n) (Nat.add_zero (n + n)) (Nat.add_assoc n n 1)] at h2
    have hpa := par_assoc (idDiag n) (idDiag n) S₁'
    have hpc : castDiag (by omega : n + (n + 0) = n + n) rfl
          (par (idDiag n) (par (idDiag n) S₁')) =
        par (idDiag n) (castDiag (Nat.add_zero n) rfl (par (idDiag n) S₁')) :=
      castDiag_par (rfl : n = n) (rfl : n = n) (Nat.add_zero n) (rfl : n + 1 = n + 1)
        (idDiag n) (par (idDiag n) S₁')
    have h3 : castDiag (Nat.add_zero (n + n)) (Nat.add_assoc n n 1)
          (par (par (idDiag n) (idDiag n)) S₁') ≋
        par (idDiag n) (castDiag (Nat.add_zero n) rfl (par (idDiag n) S₁')) := by
      have hc := castDiag_cong (by omega : n + (n + 0) = n + n) rfl hpa
      rw [castDiag_comp, hpc] at hc
      exact hc
    exact trans h2 (seq_cong (par_empty_right _) h3)
  calc seq (castDiag (Nat.add_zero n) rfl (par (idDiag n) S₁))
          (seq (gCopy (n + 1))
            (castDiag rfl (by omega : 0 + 0 = 0)
              (par (castDiag rfl (by omega : 0 + 0 = 0) (par E_L1 E_L2)) E_R)))
      ≋ seq (seq (castDiag (Nat.add_zero n) rfl (par (idDiag n) S₁))
            (seq (gCopy (n + 1)) (par (par (idDiag n) E_L2) (par (idDiag n) wire))))
          (castDiag (by omega : (n + 0) + (n + 1) = n + (n + 1)) (by omega : 0 + 0 = 0)
            (par E_L1 E_R)) :=
        trans (seq_cong (refl _) (trans (seq_cong (refl _) hbot) (symm (seq_assoc _ _ _))))
          (symm (seq_assoc _ _ _))
    _ ≋ seq (castDiag (Nat.add_zero n) (by omega : (n + n) + 1 = (n + 0) + (n + 1))
            (par (gCopy n) S₁'))
          (castDiag (by omega : (n + 0) + (n + 1) = n + (n + 1)) (by omega : 0 + 0 = 0)
            (par E_L1 E_R)) := seq_cong htop (refl _)
    _ = seq (castDiag (Nat.add_zero n) (Nat.add_assoc n n 1) (par (gCopy n) S₁'))
          (castDiag rfl (by omega : 0 + 0 = 0) (par E_L1 E_R)) := by
        rw [seq_castDiag_mid (by omega : (n + 0) + (n + 1) = n + (n + 1)), castDiag_comp]
    _ ≋ seq (gCopy n)
          (seq (par (idDiag n) (castDiag (Nat.add_zero n) rfl (par (idDiag n) S₁')))
            (castDiag rfl (by omega : 0 + 0 = 0) (par E_L1 E_R))) :=
        trans (seq_cong hL (refl _)) (seq_assoc _ _ _)
    _ ≋ seq (gCopy n)
          (castDiag rfl (by omega : 0 + 0 = 0)
            (par E_L1 (seq (castDiag (Nat.add_zero n) rfl (par (idDiag n) S₁')) E_R))) := by
        have hc : seq (par (idDiag n) (castDiag (Nat.add_zero n) rfl (par (idDiag n) S₁')))
              (castDiag rfl (by omega : 0 + 0 = 0) (par E_L1 E_R)) =
            castDiag rfl (by omega : 0 + 0 = 0)
              (seq (par (idDiag n) (castDiag (Nat.add_zero n) rfl (par (idDiag n) S₁')))
                (par E_L1 E_R)) :=
          (castDiag_seq rfl rfl (by omega : 0 + 0 = 0) _ _).symm
        rw [hc]
        exact seq_cong (refl _) (castDiag_cong rfl _
          (trans (interchange _ _ _ _) (par_cong (seq_id_left _) (refl _))))

/-! ### Proposition 8 (`prop:lfnf`, Cases 1–3) and FNF closure properties -/

/-- Case 1a of Proposition 8 (`prop:lfnf`): any tensor of green states `gState μ` reduces to
Fourier normal form. -/
theorem gState_eq_fnf {n : ℕ} (μ : Fin n → ℝ≥0) :
    gState μ ≋
      fnf (((2 : ℝ≥0) ^ n)⁻¹)
        (fun k ↦ ∏ i : Fin n,
          if Pi.single i (1 : ZMod 2) = (nonzeroBasisEquiv n k).1 then μ i else 1) := by
  have hpre : gState μ ≋
      scaleDiag (((2 : ℝ≥0) ^ n)⁻¹)
        (seq (gUniform n)
          (seq (gCopy n) (castDiag rfl (Nat.add_zero n) (par (idDiag n) (gEffects μ))))) := by
    have hcore : gState μ ≋
        seq (gStateOne n)
          (seq (gCopy n) (castDiag rfl (Nat.add_zero n) (par (idDiag n) (gEffects μ)))) := by
      induction n with
      | zero =>
        exact symm (trans (seq_id_left _) (trans (seq_id_left _) (par_empty_right empty)))
      | succ n ih =>
        set μ' : Fin n → ℝ≥0 := fun i ↦ μ (Fin.castAdd 1 i)
        set c : ℝ≥0 := μ (Fin.natAdd n 0)
        have h1 : gSpider 0 1 c ≋
            seq (gSpider 0 1 1)
              (seq (gSpider 1 2 1)
                (castDiag rfl (Nat.add_zero 1) (par wire (gSpider 1 0 c)))) := by
          have hf1 : seq (gSpider 0 1 1) (gSpider 1 2 1) ≋ gSpider 0 2 1 := by
            have h := f1 0 0 0 2 1 1
            rw [one_mul] at h
            exact trans (seq_cong (symm (par_empty_right _)) (symm (par_empty_left _))) h
          have hf2 : seq (gSpider 0 2 1)
              (castDiag rfl (Nat.add_zero 1) (par wire (gSpider 1 0 c))) ≋ gSpider 0 1 c := by
            have h := f1 0 1 0 0 1 c
            rw [one_mul] at h
            have hL : par (gSpider 0 2 1) (idDiag 0) ≋ gSpider 0 2 1 := par_empty_right _
            have hR : par (idDiag 1) (gSpider 1 0 c) ≋ par wire (gSpider 1 0 c) :=
              par_cong idDiag_one (refl _)
            have hc := castDiag_cong (Nat.add_zero 0) (Nat.add_zero 1)
              (trans (seq_cong (symm hL) (castDiag_cong _ _ (symm hR))) h)
            rw [castDiag_seq (Nat.add_zero 0) rfl (Nat.add_zero 1)] at hc
            exact hc
          exact symm (trans (symm (seq_assoc _ _ _)) (trans (seq_cong hf1 (refl _)) hf2))
        have hid : idDiag (n + 1) ≋ par (idDiag n) wire :=
          trans (symm (idDiag_add n 1)) (par_cong (refl (idDiag n)) idDiag_one)
        have hpar_e : castDiag rfl (Nat.add_zero (n + 1)) (par (idDiag (n + 1)) (gEffects μ)) ≋
            castDiag rfl (by omega : (n + 1) + (0 + 0) = n + 1)
              (par (par (idDiag n) wire) (par (gEffects μ') (gSpider 1 0 c))) :=
          castDiag_cong rfl (Nat.add_zero (n + 1)) (par_cong hid (refl _))
        have hnat := symm (midSwapBlock_nat (idDiag n) (gEffects μ') wire (gSpider 1 0 c))
        have hms0 : midSwapBlock n 0 1 0 ≋
            castDiag rfl (by omega : (n + 0) + (1 + 0) = (n + 1) + (0 + 0))
              (idDiag ((n + 0) + (1 + 0))) := midSwapBlock_zero_b n 1 0
        have hmid : seq (midSwapBlock n n 1 1)
              (castDiag rfl (by omega : (n + 1) + (0 + 0) = n + 1)
                (par (par (idDiag n) wire) (par (gEffects μ') (gSpider 1 0 c)))) ≋
            par (castDiag rfl (Nat.add_zero n) (par (idDiag n) (gEffects μ')))
              (castDiag rfl (Nat.add_zero 1) (par wire (gSpider 1 0 c))) := by
          have h := trans hnat (seq_cong (refl _) hms0)
          rw [seq_castDiag_id_right] at h
          have hc := castDiag_cong rfl (by omega : (n + 1) + (0 + 0) = n + 1)
            (trans h (castDiag_cong rfl _ (seq_id_right _)))
          rw [castDiag_seq rfl rfl (by omega : (n + 1) + (0 + 0) = n + 1), castDiag_comp] at hc
          have hpc := castDiag_par (rfl : n + n = n + n) (Nat.add_zero n)
            (rfl : 1 + 1 = 1 + 1) (Nat.add_zero 1)
            (par (idDiag n) (gEffects μ')) (par wire (gSpider 1 0 c))
          rw [hpc] at hc
          exact hc
        calc gState μ
            = castDiag (by omega : 0 + 0 = 0) rfl (par (gState μ') (gSpider 0 1 c)) := rfl
          _ ≋ castDiag (by omega : 0 + 0 = 0) rfl
                (par (seq (gStateOne n) (seq (gCopy n)
                    (castDiag rfl (Nat.add_zero n) (par (idDiag n) (gEffects μ')))))
                  (seq (gSpider 0 1 1) (seq (gSpider 1 2 1)
                    (castDiag rfl (Nat.add_zero 1) (par wire (gSpider 1 0 c)))))) :=
              castDiag_cong _ rfl (par_cong (ih μ') h1)
          _ ≋ seq (gStateOne (n + 1))
                (seq (par (gCopy n) (gSpider 1 2 1))
                  (par (castDiag rfl (Nat.add_zero n) (par (idDiag n) (gEffects μ')))
                    (castDiag rfl (Nat.add_zero 1) (par wire (gSpider 1 0 c))))) := by
              have hi := symm (interchange (gStateOne n) (gSpider 0 1 1)
                (seq (gCopy n) (castDiag rfl (Nat.add_zero n) (par (idDiag n) (gEffects μ'))))
                (seq (gSpider 1 2 1)
                  (castDiag rfl (Nat.add_zero 1) (par wire (gSpider 1 0 c)))))
              have hi2 := symm (interchange (gCopy n) (gSpider 1 2 1)
                (castDiag rfl (Nat.add_zero n) (par (idDiag n) (gEffects μ')))
                (castDiag rfl (Nat.add_zero 1) (par wire (gSpider 1 0 c))))
              have hc := castDiag_cong (by omega : 0 + 0 = 0) rfl
                (trans hi (seq_cong (refl _) hi2))
              rw [castDiag_seq (by omega : 0 + 0 = 0) rfl rfl] at hc
              exact hc
          _ ≋ seq (gStateOne (n + 1))
                (seq (gCopy (n + 1))
                  (castDiag rfl (Nat.add_zero (n + 1)) (par (idDiag (n + 1)) (gEffects μ)))) :=
              seq_cong (refl _)
                (trans (seq_cong (refl _) (symm hmid))
                  (trans (symm (seq_assoc _ _ _))
                    (seq_cong (symm (gCopy_succ_eq n)) (symm hpar_e))))
    have hmul : (((2 : ℝ≥0) ^ n)⁻¹) * (2 : ℝ≥0) ^ n = 1 :=
      inv_mul_cancel₀ (pow_ne_zero n (by norm_num))
    calc gState μ
        ≋ scaleDiag 1 (gState μ) := symm (scaleDiag_one _)
      _ = scaleDiag ((((2 : ℝ≥0) ^ n)⁻¹) * (2 : ℝ≥0) ^ n) (gState μ) := by rw [hmul]
      _ ≋ scaleDiag (((2 : ℝ≥0) ^ n)⁻¹) (scaleDiag ((2 : ℝ≥0) ^ n) (gState μ)) :=
          symm (scaleDiag_mul _ _ _)
      _ ≋ scaleDiag (((2 : ℝ≥0) ^ n)⁻¹)
            (scaleDiag ((2 : ℝ≥0) ^ n)
              (seq (gStateOne n)
                (seq (gCopy n) (castDiag rfl (Nat.add_zero n) (par (idDiag n) (gEffects μ)))))) :=
          scaleDiag_cong _ (scaleDiag_cong _ hcore)
      _ ≋ scaleDiag (((2 : ℝ≥0) ^ n)⁻¹)
            (seq (gUniform n)
              (seq (gCopy n) (castDiag rfl (Nat.add_zero n) (par (idDiag n) (gEffects μ))))) :=
          scaleDiag_cong _ (symm (scaleDiag_seq_left _ _ _))
  have h1 : gEffects μ ≋ seq (matArrow (1 : Matrix (Fin n) (Fin n) (ZMod 2))) (gEffects μ) :=
    symm (trans (seq_cong (matArrow_one n) (refl _)) (seq_id_left _))
  have hmat : ∀ (k : Fin (2 ^ n - 1)),
      (∏ i : Fin n,
        if (fun j : Fin n ↦ (1 : Matrix (Fin n) (Fin n) (ZMod 2)) i j) = (nonzeroBasisEquiv n k).1
        then μ i else 1) =
      ∏ i : Fin n, if Pi.single i (1 : ZMod 2) = (nonzeroBasisEquiv n k).1 then μ i else 1 := by
    intro k
    apply Finset.prod_congr rfl; intro i _
    have hrow : (fun j : Fin n ↦ (1 : Matrix (Fin n) (Fin n) (ZMod 2)) i j) =
        Pi.single i (1 : ZMod 2) := by
      funext j; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [hrow]
  calc gState μ
      ≋ scaleDiag (((2 : ℝ≥0) ^ n)⁻¹)
          (seq (gUniform n)
            (seq (gCopy n)
              (castDiag rfl (Nat.add_zero n)
                (par (idDiag n)
                  (seq (matArrow (1 : Matrix (Fin n) (Fin n) (ZMod 2))) (gEffects μ)))))) :=
        trans hpre (scaleDiag_cong _ (seq_cong (refl _) (seq_cong (refl _)
          (castDiag_cong rfl (Nat.add_zero n) (par_cong (refl _) h1)))))
    _ ≋ fnf (((2 : ℝ≥0) ^ n)⁻¹)
          (fun k ↦ ∏ i : Fin n,
            if Pi.single i (1 : ZMod 2) = (nonzeroBasisEquiv n k).1 then μ i else 1) := by
        have h := fnf_of_matArrow_gEffects (((2 : ℝ≥0) ^ n)⁻¹)
          (1 : Matrix (Fin n) (Fin n) (ZMod 2)) μ
        have hf : (fun k ↦ ∏ i : Fin n,
              if (fun j : Fin n ↦ (1 : Matrix (Fin n) (Fin n) (ZMod 2)) i j) =
                (nonzeroBasisEquiv n k).1 then μ i else 1) =
            fun k ↦ ∏ i : Fin n,
              if Pi.single i (1 : ZMod 2) = (nonzeroBasisEquiv n k).1 then μ i else 1 :=
          funext hmat
        rw [hf] at h
        exact h

/-- Case 1b of Proposition 8 (`prop:lfnf`, `main.tex:543`): a positive green state followed by an
arbitrary red spider `rSpider 1 1 p` reduces to a 1-qubit Fourier normal form with positive
parameters. -/
theorem gSpider_rSpider_eq_fnf {μ : ℝ≥0} (hμ : 0 < μ) (p : Prob) :
    ∃ (Λ : ℝ≥0) (lam : Fin (2 ^ 1 - 1) → ℝ≥0),
      0 < Λ ∧ (∀ j, 0 < lam j) ∧ seq (gSpider 0 1 μ) (rSpider 1 1 p) ≋ fnf Λ lam := by
  set q : Prob := (Prob.fromParam μ).xor p
  have hfp_pos : 0 < (Prob.fromParam μ).val := by
    rw [Prob.fromParam_val]; exact div_pos hμ (by positivity)
  have hfp_compl_pos : 0 < (Prob.fromParam μ).compl.val := by
    rw [Prob.fromParam_compl_val]; exact div_pos zero_lt_one (by positivity)
  have hq_pos : 0 < q.val := by
    rw [Prob.xor_val]
    by_cases hp0 : p.val = 0
    · have hpc : p.compl.val = 1 := by
        have h := p.add_compl_val; rw [hp0, zero_add] at h; exact h
      rw [hpc, mul_one]; exact lt_of_lt_of_le hfp_pos le_self_add
    · exact lt_of_lt_of_le (mul_pos hfp_compl_pos (pos_iff_ne_zero.mpr hp0)) le_add_self
  have hq_compl_pos : 0 < q.compl.val := by
    have hpc : p.compl.compl.val = p.val := by
      have h4 := p.compl.add_compl_val
      have h5 := p.add_compl_val
      exact add_left_cancel (h4.trans (by rw [add_comm]; exact h5.symm))
    have hq_c : q.compl = (Prob.fromParam μ).xor p.compl := by
      apply Prob.ext
      have h1 := q.add_compl_val
      have h2 := p.add_compl_val
      have h3 := (Prob.fromParam μ).add_compl_val
      rw [Prob.xor_val] at h1 ⊢
      have hsum : (Prob.fromParam μ).val * p.compl.val + (Prob.fromParam μ).compl.val * p.val +
          ((Prob.fromParam μ).val * p.val + (Prob.fromParam μ).compl.val * p.compl.val) = 1 := by
        calc _ = ((Prob.fromParam μ).val + (Prob.fromParam μ).compl.val) *
              (p.val + p.compl.val) := by ring
          _ = 1 * 1 := by rw [h3, h2]
          _ = 1 := one_mul 1
      rw [hpc]
      exact add_left_cancel (h1.trans hsum.symm)
    rw [hq_c, Prob.xor_val, hpc]
    by_cases hp0 : p.val = 0
    · have hpc1 : p.compl.val = 1 := by
        have h := p.add_compl_val; rw [hp0, zero_add] at h; exact h
      rw [hpc1, mul_one]; exact lt_of_lt_of_le hfp_compl_pos le_add_self
    · exact lt_of_lt_of_le (mul_pos hfp_pos (pos_iff_ne_zero.mpr hp0)) le_self_add
  have hq_ne_one : q ≠ Prob.one := fun h1 ↦
    ne_of_gt hq_compl_pos (by rw [h1, Prob.compl_one, Prob.zero_val])
  set s : ℝ≥0 := ((1 + μ) / 2) * (2 * q.compl.val)
  set ν : ℝ≥0 := q.val / q.compl.val
  have hs_pos : 0 < s := mul_pos (div_pos (by positivity) two_pos) (mul_pos two_pos hq_compl_pos)
  have hν_pos : 0 < ν := div_pos hq_pos hq_compl_pos
  have hf2 : seq (rSpider 0 1 (Prob.fromParam μ)) (rSpider 1 1 p) ≋ rSpider 0 1 q :=
    trans (seq_cong (symm (par_empty_right _)) (symm (par_empty_left _)))
      (f2 0 0 0 1 (Prob.fromParam μ) p)
  have hg1 : gSpider 0 1 ν ≋ gState (fun _ : Fin 1 ↦ ν) := symm (par_empty_left (gSpider 0 1 ν))
  have hred : seq (gSpider 0 1 μ) (rSpider 1 1 p) ≋
      fnf (s * ((2 : ℝ≥0) ^ 1)⁻¹)
        (fun k ↦ ∏ i : Fin 1,
          if Pi.single i (1 : ZMod 2) = (nonzeroBasisEquiv 1 k).1 then ν else 1) :=
    calc seq (gSpider 0 1 μ) (rSpider 1 1 p)
        ≋ scaleDiag ((1 + μ) / 2) (seq (rSpider 0 1 (Prob.fromParam μ)) (rSpider 1 1 p)) :=
          trans (seq_cong (rule_m μ) (refl _)) (scaleDiag_seq_left _ _ _)
      _ ≋ scaleDiag ((1 + μ) / 2) (rSpider 0 1 q) := scaleDiag_cong _ hf2
      _ ≋ scaleDiag s (gSpider 0 1 ν) :=
          trans (scaleDiag_cong _ (rule_m_rev hq_ne_one)) (scaleDiag_mul _ _ _)
      _ ≋ scaleDiag s (gState (fun _ : Fin 1 ↦ ν)) := scaleDiag_cong _ hg1
      _ ≋ fnf (s * ((2 : ℝ≥0) ^ 1)⁻¹) _ :=
          trans (scaleDiag_cong _ (gState_eq_fnf (fun _ : Fin 1 ↦ ν))) (fnf_scale _ _ _)
  refine ⟨s * ((2 : ℝ≥0) ^ 1)⁻¹, _, mul_pos hs_pos (by norm_num), ?_, hred⟩
  intro k; apply Finset.prod_pos; intro i _; split_ifs; exacts [hν_pos, zero_lt_one]

/-- Tensor product of two Fourier normal forms reduces to a Fourier normal form. -/
theorem fnf_par {n₁ n₂ : ℕ} (Λ₁ Λ₂ : ℝ≥0)
    (lam₁ : Fin (2 ^ n₁ - 1) → ℝ≥0) (lam₂ : Fin (2 ^ n₂ - 1) → ℝ≥0) :
    ∃ (lam : Fin (2 ^ (n₁ + n₂) - 1) → ℝ≥0),
      ((∀ j, 0 < lam₁ j) → (∀ j, 0 < lam₂ j) → ∀ j, 0 < lam j) ∧
      castDiag (by omega : 0 + 0 = 0) rfl (par (fnf Λ₁ lam₁) (fnf Λ₂ lam₂)) ≋
        fnf (Λ₁ * Λ₂) lam := by
  set E₁ : DecZX n₁ 0 := seq (matArrow (subsetMat n₁)ᵀ) (gEffects lam₁)
  set E₂ : DecZX n₂ 0 := seq (matArrow (subsetMat n₂)ᵀ) (gEffects lam₂)
  let M : Matrix (Fin ((2 ^ n₁ - 1) + (2 ^ n₂ - 1))) (Fin (n₁ + n₂)) (ZMod 2) :=
    blockDiag (subsetMat n₁)ᵀ (subsetMat n₂)ᵀ
  let μ : Fin ((2 ^ n₁ - 1) + (2 ^ n₂ - 1)) → ℝ≥0 := fun i ↦
    if hi : i.val < 2 ^ n₁ - 1 then lam₁ ⟨i.val, hi⟩
    else lam₂ ⟨i.val - (2 ^ n₁ - 1), by omega⟩
  have hμ1 : (fun i : Fin (2 ^ n₁ - 1) ↦ μ (Fin.castAdd (2 ^ n₂ - 1) i)) = lam₁ := by
    funext i; simp [μ, i.isLt]
  have hμ2 : (fun j : Fin (2 ^ n₂ - 1) ↦ μ (Fin.natAdd (2 ^ n₁ - 1) j)) = lam₂ := by
    funext j; simp [μ]
  have hE12 : castDiag rfl (by omega : 0 + 0 = 0) (par E₁ E₂) ≋
      seq (matArrow M) (gEffects μ) := by
    have hg : gEffects μ ≋
        castDiag rfl (by omega : 0 + 0 = 0) (par (gEffects lam₁) (gEffects lam₂)) := by
      have h := gEffects_add (a := 2 ^ n₁ - 1) (b := 2 ^ n₂ - 1) μ
      rw [hμ1, hμ2] at h; exact h
    calc castDiag rfl (by omega : 0 + 0 = 0) (par E₁ E₂)
        ≋ castDiag rfl (by omega : 0 + 0 = 0)
            (seq (par (matArrow (subsetMat n₁)ᵀ) (matArrow (subsetMat n₂)ᵀ))
              (par (gEffects lam₁) (gEffects lam₂))) :=
          castDiag_cong rfl _ (symm (interchange _ _ _ _))
      _ = seq (par (matArrow (subsetMat n₁)ᵀ) (matArrow (subsetMat n₂)ᵀ))
            (castDiag rfl (by omega : 0 + 0 = 0) (par (gEffects lam₁) (gEffects lam₂))) :=
          castDiag_seq rfl rfl (by omega : 0 + 0 = 0) _ _
      _ ≋ seq (matArrow M) (gEffects μ) := seq_cong (symm (matArrow_par _ _)) (symm hg)
  have hnat := symm (midSwapBlock_nat (idDiag n₁) E₁ (idDiag n₂) E₂)
  have hms0 : midSwapBlock n₁ 0 n₂ 0 ≋
      castDiag rfl (by omega : (n₁ + 0) + (n₂ + 0) = (n₁ + n₂) + (0 + 0))
        (idDiag ((n₁ + 0) + (n₂ + 0))) := midSwapBlock_zero_b n₁ n₂ 0
  have hmid : seq (midSwapBlock n₁ n₁ n₂ n₂)
        (castDiag rfl (Nat.add_zero (n₁ + n₂))
          (par (idDiag (n₁ + n₂)) (castDiag rfl (by omega : 0 + 0 = 0) (par E₁ E₂)))) ≋
      par (castDiag rfl (Nat.add_zero n₁) (par (idDiag n₁) E₁))
        (castDiag rfl (Nat.add_zero n₂) (par (idDiag n₂) E₂)) := by
    have hpar_eq : castDiag rfl (Nat.add_zero (n₁ + n₂))
          (par (idDiag (n₁ + n₂)) (castDiag rfl (by omega : 0 + 0 = 0) (par E₁ E₂))) ≋
        castDiag rfl (by omega : (n₁ + n₂) + (0 + 0) = n₁ + n₂)
          (par (par (idDiag n₁) (idDiag n₂)) (par E₁ E₂)) :=
      castDiag_cong rfl (Nat.add_zero (n₁ + n₂)) (par_cong (symm (idDiag_add n₁ n₂)) (refl _))
    have h := trans hnat (seq_cong (refl _) hms0)
    rw [seq_castDiag_id_right] at h
    have hc := castDiag_cong rfl (by omega : (n₁ + n₂) + (0 + 0) = n₁ + n₂)
      (trans h (castDiag_cong rfl _ (seq_id_right _)))
    rw [castDiag_seq rfl rfl (by omega : (n₁ + n₂) + (0 + 0) = n₁ + n₂), castDiag_comp] at hc
    have hpc := castDiag_par (rfl : n₁ + n₁ = n₁ + n₁) (Nat.add_zero n₁)
      (rfl : n₂ + n₂ = n₂ + n₂) (Nat.add_zero n₂)
      (par (idDiag n₁) E₁) (par (idDiag n₂) E₂)
    rw [hpc] at hc
    exact trans (seq_cong (refl _) hpar_eq) hc
  have hcore : castDiag (by omega : 0 + 0 = 0) rfl
        (par (seq (gUniform n₁)
              (seq (gCopy n₁) (castDiag rfl (Nat.add_zero n₁) (par (idDiag n₁) E₁))))
          (seq (gUniform n₂)
              (seq (gCopy n₂) (castDiag rfl (Nat.add_zero n₂) (par (idDiag n₂) E₂))))) ≋
      seq (gUniform (n₁ + n₂))
        (seq (gCopy (n₁ + n₂))
          (castDiag rfl (Nat.add_zero (n₁ + n₂))
            (par (idDiag (n₁ + n₂)) (seq (matArrow M) (gEffects μ))))) := by
    have hi1 := symm (interchange (gUniform n₁) (gUniform n₂)
      (seq (gCopy n₁) (castDiag rfl (Nat.add_zero n₁) (par (idDiag n₁) E₁)))
      (seq (gCopy n₂) (castDiag rfl (Nat.add_zero n₂) (par (idDiag n₂) E₂))))
    have hi2 := symm (interchange (gCopy n₁) (gCopy n₂)
      (castDiag rfl (Nat.add_zero n₁) (par (idDiag n₁) E₁))
      (castDiag rfl (Nat.add_zero n₂) (par (idDiag n₂) E₂)))
    have hc := castDiag_cong (by omega : 0 + 0 = 0) rfl (trans hi1 (seq_cong (refl _) hi2))
    rw [castDiag_seq (by omega : 0 + 0 = 0) rfl rfl] at hc
    calc castDiag (by omega : 0 + 0 = 0) rfl _
        ≋ seq (castDiag (by omega : 0 + 0 = 0) rfl (par (gUniform n₁) (gUniform n₂)))
            (seq (par (gCopy n₁) (gCopy n₂))
              (par (castDiag rfl (Nat.add_zero n₁) (par (idDiag n₁) E₁))
                (castDiag rfl (Nat.add_zero n₂) (par (idDiag n₂) E₂)))) := hc
      _ ≋ seq (gUniform (n₁ + n₂))
            (seq (par (gCopy n₁) (gCopy n₂))
              (seq (midSwapBlock n₁ n₁ n₂ n₂)
                (castDiag rfl (Nat.add_zero (n₁ + n₂))
                  (par (idDiag (n₁ + n₂)) (castDiag rfl (by omega : 0 + 0 = 0) (par E₁ E₂)))))) :=
          seq_cong (symm (gUniform_add n₁ n₂)) (seq_cong (refl _) (symm hmid))
      _ ≋ seq (gUniform (n₁ + n₂))
            (seq (gCopy (n₁ + n₂))
              (castDiag rfl (Nat.add_zero (n₁ + n₂))
                (par (idDiag (n₁ + n₂)) (seq (matArrow M) (gEffects μ))))) :=
          seq_cong (refl _) (trans (symm (seq_assoc _ _ _))
            (seq_cong (symm (gCopy_par n₁ n₂))
              (castDiag_cong rfl (Nat.add_zero (n₁ + n₂)) (par_cong (refl _) hE12))))
  refine ⟨fun k ↦ ∏ i : Fin ((2 ^ n₁ - 1) + (2 ^ n₂ - 1)),
    if (fun j ↦ M i j) = (nonzeroBasisEquiv (n₁ + n₂) k).1 then μ i else 1, ?_, ?_⟩
  · intro h1 h2 k
    apply Finset.prod_pos; intro i _
    split_ifs
    · dsimp only [μ]; split_ifs
      · exact h1 _
      · exact h2 _
    · exact zero_lt_one
  · unfold fnf
    calc castDiag (by omega : 0 + 0 = 0) rfl (par (scaleDiag Λ₁ _) (scaleDiag Λ₂ _))
        ≋ castDiag (by omega : 0 + 0 = 0) rfl (scaleDiag (Λ₁ * Λ₂) (par _ _)) :=
          castDiag_cong _ rfl (trans (scaleDiag_par_left _ _ _)
            (trans (scaleDiag_cong _ (scaleDiag_par_right _ _ _)) (scaleDiag_mul _ _ _)))
      _ = scaleDiag (Λ₁ * Λ₂) (castDiag (by omega : 0 + 0 = 0) rfl (par _ _)) :=
          scaleDiag_cast _ _ _ _
      _ ≋ scaleDiag (Λ₁ * Λ₂)
            (seq (gUniform (n₁ + n₂))
              (seq (gCopy (n₁ + n₂))
                (castDiag rfl (Nat.add_zero (n₁ + n₂))
                  (par (idDiag (n₁ + n₂)) (seq (matArrow M) (gEffects μ)))))) :=
          scaleDiag_cong _ hcore
      _ ≋ fnf (Λ₁ * Λ₂) _ := fnf_of_matArrow_gEffects (Λ₁ * Λ₂) M μ

/-- Case 2 of Proposition 8 (`prop:lfnf`, `main.tex:396-398`): post-selecting the last wire of a
Fourier normal form by `rSpider 1 0 Prob.zero` reduces to a Fourier normal form on `n` wires. -/
theorem fnf_postselect_last {n : ℕ} (Λ : ℝ≥0) (lam : Fin (2 ^ (n + 1) - 1) → ℝ≥0) :
    ∃ (lam' : Fin (2 ^ n - 1) → ℝ≥0),
      ((∀ j, 0 < lam j) → ∀ j, 0 < lam' j) ∧
      seq (fnf Λ lam) (castDiag rfl (Nat.add_zero n) (par (idDiag n) (rSpider 1 0 Prob.zero))) ≋
        fnf (Λ * 2) lam' := by
  let A : Matrix (Fin (2 ^ (n + 1) - 1)) (Fin n) (ZMod 2) :=
    Matrix.of fun i j ↦ (subsetMat (n + 1))ᵀ i (Fin.castAdd 1 j)
  let c : Matrix (Fin (2 ^ (n + 1) - 1)) (Fin 1) (ZMod 2) :=
    Matrix.of fun i j ↦ (subsetMat (n + 1))ᵀ i (Fin.natAdd n j)
  have hst : (subsetMat (n + 1))ᵀ = stackCols A c := by
    ext i j
    simp only [stackCols_apply, A, c, Matrix.of_apply]
    split_ifs with hj
    · congr 1
    · congr 1; exact Fin.ext (by simp; omega)
  have hS1 : seq (gUniform 1)
        (seq (gCopy 1) (castDiag rfl (Nat.zero_add 1) (par (rSpider 1 0 Prob.zero) wire))) ≋
      scaleDiag 2 (rZeroState 1) := by
    have hgu1 : gUniform 1 ≋ scaleDiag 2 (gSpider 0 1 1) := gUniform_one_eq
    have hg1 : gCopy 1 ≋ gSpider 1 2 1 :=
      trans (gCopy_succ_eq 0) (trans (seq_cong (par_empty_left _) (midSwapBlock_zero_b 0 1 1))
        (seq_id_right _))
    have hcopy : seq (gSpider 1 2 1)
        (castDiag rfl (Nat.zero_add 1) (par (rSpider 1 0 Prob.zero) wire)) ≋
        seq (rSpider 1 0 Prob.zero) (rSpider 0 1 Prob.zero) := gSpider_copy_rZeroEffect_left
    have hrz1 : rSpider 0 1 Prob.zero ≋ rZeroState 1 := symm (par_empty_left _)
    calc seq (gUniform 1)
            (seq (gCopy 1) (castDiag rfl (Nat.zero_add 1) (par (rSpider 1 0 Prob.zero) wire)))
        ≋ scaleDiag 2
            (seq (gSpider 0 1 1) (seq (rSpider 1 0 Prob.zero) (rSpider 0 1 Prob.zero))) :=
          trans (seq_cong hgu1 (trans (seq_cong hg1 (refl _)) hcopy)) (scaleDiag_seq_left _ _ _)
      _ ≋ scaleDiag 2 (seq (seq (gSpider 0 1 1) (rSpider 1 0 Prob.zero)) (rSpider 0 1 Prob.zero)) :=
          scaleDiag_cong 2 (symm (seq_assoc _ _ _))
      _ ≋ scaleDiag 2 (rZeroState 1) :=
          scaleDiag_cong 2 (trans (seq_cong b4_erase (refl _)) (trans (seq_id_left _) hrz1))
  have hE : seq (castDiag (Nat.add_zero n) rfl
        (par (idDiag n) (seq (gUniform 1)
          (seq (gCopy 1) (castDiag rfl (Nat.zero_add 1) (par (rSpider 1 0 Prob.zero) wire))))))
        (seq (matArrow (subsetMat (n + 1))ᵀ) (gEffects lam)) ≋
      scaleDiag 2 (seq (matArrow A) (gEffects lam)) := by
    calc seq (castDiag (Nat.add_zero n) rfl (par (idDiag n) _))
            (seq (matArrow (subsetMat (n + 1))ᵀ) (gEffects lam))
        ≋ seq (castDiag (Nat.add_zero n) rfl (par (idDiag n) (scaleDiag 2 (rZeroState 1))))
            (seq (matArrow (stackCols A c)) (gEffects lam)) := by
          rw [hst]
          exact seq_cong (castDiag_cong (Nat.add_zero n) rfl (par_cong (refl _) hS1)) (refl _)
      _ ≋ scaleDiag 2
            (seq (castDiag (Nat.add_zero n) rfl (par (idDiag n) (rZeroState 1)))
              (seq (matArrow (stackCols A c)) (gEffects lam))) := by
          have hs := trans (castDiag_cong (Nat.add_zero n) rfl (scaleDiag_par_right 2 (idDiag n)
            (rZeroState 1))) (by rw [scaleDiag_cast]; exact refl _)
          exact trans (seq_cong hs (refl _)) (scaleDiag_seq_left _ _ _)
      _ ≋ scaleDiag 2 (seq (matArrow A) (gEffects lam)) :=
          scaleDiag_cong 2 (trans (symm (seq_assoc _ _ _))
            (seq_cong (matArrow_stackCols_rZeroState_right A c) (refl _)))
  refine ⟨fun k ↦ ∏ i : Fin (2 ^ (n + 1) - 1),
    if (fun j ↦ A i j) = (nonzeroBasisEquiv n k).1 then lam i else 1, ?_, ?_⟩
  · intro hlam k
    apply Finset.prod_pos; intro i _
    split_ifs; exacts [hlam i, zero_lt_one]
  · unfold fnf
    calc seq (scaleDiag Λ (seq (gUniform (n + 1)) (seq (gCopy (n + 1))
              (castDiag rfl (Nat.add_zero (n + 1))
                (par (idDiag (n + 1)) (seq (matArrow (subsetMat (n + 1))ᵀ) (gEffects lam)))))))
            (castDiag rfl (Nat.add_zero n) (par (idDiag n) (rSpider 1 0 Prob.zero)))
        ≋ scaleDiag Λ
            (seq (gUniform (n + 1))
              (seq (gCopy (n + 1))
                (seq (castDiag rfl (Nat.add_zero (n + 1))
                    (par (idDiag (n + 1)) (seq (matArrow (subsetMat (n + 1))ᵀ) (gEffects lam))))
                  (castDiag rfl (Nat.add_zero n) (par (idDiag n) (rSpider 1 0 Prob.zero)))))) :=
          trans (scaleDiag_seq_left _ _ _) (scaleDiag_cong Λ
            (trans (seq_assoc _ _ _) (seq_cong (refl _) (seq_assoc _ _ _))))
      _ ≋ scaleDiag Λ
            (seq (gUniform n)
              (seq (gCopy n)
                (castDiag rfl (Nat.add_zero n)
                  (par (idDiag n) (scaleDiag 2 (seq (matArrow A) (gEffects lam))))))) :=
          scaleDiag_cong Λ (trans (gUniform_gCopy_apply_last_effect _ _)
            (seq_cong (refl _) (seq_cong (refl _)
              (castDiag_cong rfl (Nat.add_zero n) (par_cong (refl _) hE)))))
      _ ≋ scaleDiag (Λ * 2)
            (seq (gUniform n)
              (seq (gCopy n)
                (castDiag rfl (Nat.add_zero n)
                  (par (idDiag n) (seq (matArrow A) (gEffects lam)))))) := by
          have hs1 : castDiag rfl (Nat.add_zero n)
                (par (idDiag n) (scaleDiag 2 (seq (matArrow A) (gEffects lam)))) ≋
              scaleDiag 2 (castDiag rfl (Nat.add_zero n)
                (par (idDiag n) (seq (matArrow A) (gEffects lam)))) :=
            trans (castDiag_cong rfl (Nat.add_zero n) (scaleDiag_par_right _ _ _))
              (by rw [scaleDiag_cast]; exact refl _)
          have hs2 := trans (seq_cong (refl (gCopy n)) hs1) (scaleDiag_seq_right _ _ _)
          have hs3 := trans (seq_cong (refl (gUniform n)) hs2) (scaleDiag_seq_right _ _ _)
          exact trans (scaleDiag_cong Λ hs3) (scaleDiag_mul Λ 2 _)
      _ ≋ fnf (Λ * 2) _ := fnf_of_matArrow_gEffects (Λ * 2) A lam

/-- Helper to split a parallel effect `(idDiag n ⊗ (E_m ⊗ e₁))` into sequential application of
`(idDiag (n + m) ⊗ e₁)` followed by `(idDiag n ⊗ E_m)`. -/
theorem par_idDiag_effect_succ {n m : ℕ} (E : DecZX m 0) (e₁ : DecZX 1 0) :
    castDiag rfl (Nat.add_zero n)
      (par (idDiag n) (castDiag rfl (by omega : 0 + 0 = 0) (par E e₁))) ≋
    seq (castDiag (Nat.add_assoc n m 1) (Nat.add_zero (n + m)) (par (idDiag (n + m)) e₁))
      (castDiag rfl (Nat.add_zero n) (par (idDiag n) E)) := by
  have hi := symm (interchange (par (idDiag n) (idDiag m)) e₁ (par (idDiag n) E) empty)
  have hl : seq (par (idDiag n) (idDiag m)) (par (idDiag n) E) ≋ par (idDiag n) E :=
    trans (interchange _ _ _ _) (par_cong (seq_id_left _) (seq_id_left _))
  have hstep : par (par (idDiag n) E) e₁ ≋
      seq (par (par (idDiag n) (idDiag m)) e₁) (par (par (idDiag n) E) empty) :=
    trans (par_cong (symm hl) (symm (seq_id_right e₁))) hi
  have hpc : castDiag rfl (by omega : n + (0 + 0) = n + 0) (par (idDiag n) (par E e₁)) =
      par (idDiag n) (castDiag rfl (by omega : 0 + 0 = 0) (par E e₁)) :=
    castDiag_par (rfl : n = n) (rfl : n = n) (rfl : m + 1 = m + 1)
      (by omega : 0 + 0 = 0) (idDiag n) (par E e₁)
  have h1 : castDiag rfl (Nat.add_zero n)
        (par (idDiag n) (castDiag rfl (by omega : 0 + 0 = 0) (par E e₁))) ≋
      castDiag (Nat.add_assoc n m 1) (by omega : (n + 0) + 0 = n)
        (seq (par (par (idDiag n) (idDiag m)) e₁) (par (par (idDiag n) E) empty)) := by
    rw [← hpc, castDiag_comp]
    have ha := castDiag_cong rfl (by omega : n + (0 + 0) = n) (symm (par_assoc (idDiag n) E e₁))
    rw [castDiag_comp] at ha
    exact trans ha (castDiag_cong (Nat.add_assoc n m 1) (by omega : (n + 0) + 0 = n) hstep)
  rw [castDiag_seq (Nat.add_assoc n m 1) (by omega : (n + m) + 0 = n + m)
    (by omega : (n + 0) + 0 = n)] at h1
  have hA : castDiag (Nat.add_assoc n m 1) (by omega : (n + m) + 0 = n + m)
        (par (par (idDiag n) (idDiag m)) e₁) ≋
      castDiag (Nat.add_assoc n m 1) (Nat.add_zero (n + m)) (par (idDiag (n + m)) e₁) :=
    castDiag_cong (Nat.add_assoc n m 1) (Nat.add_zero (n + m)) (par_cong (idDiag_add n m) (refl _))
  have hB : castDiag (by omega : (n + m) + 0 = n + m) (by omega : (n + 0) + 0 = n)
        (par (par (idDiag n) E) empty) ≋
      castDiag rfl (Nat.add_zero n) (par (idDiag n) E) := by
    have hp := castDiag_cong (Nat.add_zero (n + m)) (Nat.add_zero n)
      (par_empty_right (par (idDiag n) E))
    rw [castDiag_comp] at hp
    exact hp
  exact trans h1 (seq_cong hA hB)

/-- Generalized Case 2 of Proposition 8: post-selecting the last `m` wires of a Fourier normal
form by `rZeroEffect m` reduces to a Fourier normal form on `n` wires. -/
theorem fnf_postselect_rZeroEffect {n m : ℕ} (Λ : ℝ≥0) (hΛ : 0 < Λ)
    (lam : Fin (2 ^ (n + m) - 1) → ℝ≥0) (hlam : ∀ j, 0 < lam j) :
    ∃ (Λ' : ℝ≥0) (lam' : Fin (2 ^ n - 1) → ℝ≥0),
      0 < Λ' ∧ (∀ j, 0 < lam' j) ∧
      seq (fnf Λ lam) (castDiag rfl (Nat.add_zero n) (par (idDiag n) (rZeroEffect m))) ≋
        fnf Λ' lam' := by
  induction m generalizing Λ with
  | zero =>
    refine ⟨Λ, lam, hΛ, hlam, ?_⟩
    exact trans (seq_cong (refl _) (par_empty_right (idDiag n))) (seq_id_right _)
  | succ m ih =>
    have hsplit := par_idDiag_effect_succ (n := n) (m := m) (rZeroEffect m) (rSpider 1 0 Prob.zero)
    have hfnf_cast : castDiag rfl (Nat.add_assoc n m 1).symm (fnf Λ lam) =
        fnf Λ (lam ∘ finCongr (by rw [Nat.add_assoc])) := by
      have hc : ∀ {a b : ℕ} (h : a = b) (μ : Fin (2 ^ b - 1) → ℝ≥0),
          castDiag rfl h.symm (fnf Λ μ) = fnf Λ (μ ∘ finCongr (by rw [h])) := by
        intro a b h μ; subst h; rfl
      exact hc (Nat.add_assoc n m 1) lam
    obtain ⟨lam₁, hlam₁_pos, hstep1⟩ := fnf_postselect_last Λ
      (lam ∘ finCongr (by rw [Nat.add_assoc n m 1]))
    obtain ⟨Λ', lam', hΛ', hlam', hstep2⟩ :=
      ih (Λ * 2) (mul_pos hΛ two_pos) lam₁ (hlam₁_pos fun j ↦ hlam _)
    refine ⟨Λ', lam', hΛ', hlam', ?_⟩
    calc seq (fnf Λ lam) (castDiag rfl (Nat.add_zero n) (par (idDiag n) (rZeroEffect (m + 1))))
        ≋ seq (seq (fnf Λ lam)
              (castDiag (Nat.add_assoc n m 1) (Nat.add_zero (n + m))
                (par (idDiag (n + m)) (rSpider 1 0 Prob.zero))))
            (castDiag rfl (Nat.add_zero n) (par (idDiag n) (rZeroEffect m))) :=
          trans (seq_cong (refl _) hsplit) (symm (seq_assoc _ _ _))
      _ = seq (seq (castDiag rfl (Nat.add_assoc n m 1).symm (fnf Λ lam))
              (castDiag rfl (Nat.add_zero (n + m))
                (par (idDiag (n + m)) (rSpider 1 0 Prob.zero))))
            (castDiag rfl (Nat.add_zero n) (par (idDiag n) (rZeroEffect m))) := by
          rw [seq_castDiag_mid (Nat.add_assoc n m 1).symm (fnf Λ lam)
            (castDiag rfl (Nat.add_zero (n + m)) (par (idDiag (n + m)) (rSpider 1 0 Prob.zero)))]
          rfl
      _ ≋ seq (fnf (Λ * 2) lam₁)
            (castDiag rfl (Nat.add_zero n) (par (idDiag n) (rZeroEffect m))) := by
          rw [hfnf_cast]
          exact seq_cong hstep1 (refl _)
      _ ≋ fnf Λ' lam' := hstep2

/-- Case 3 of Proposition 8 (`prop:lfnf`, `main.tex:396-398`): applying a bit-flip shift
`rShift x` to a Fourier normal form with nonzero parameters reduces directly to a Fourier normal
form. -/
theorem fnf_rShift {n : ℕ} (Λ : ℝ≥0) (lam : Fin (2 ^ n - 1) → ℝ≥0) (hlam : ∀ j, lam j ≠ 0)
    (x : QubitBasis n) :
    seq (fnf Λ lam) (rShift x) ≋
      fnf (Λ * ∏ j : Fin (2 ^ n - 1), if ((subsetMat n)ᵀ.mulVec x) j = 0 then 1 else lam j)
        (fun j ↦ if ((subsetMat n)ᵀ.mulVec x) j = 0 then lam j else (lam j)⁻¹) := by
  have hxx : x + x = 0 := by
    funext i
    simp only [Pi.add_apply, Pi.zero_apply]
    rcases zmod2_eq_zero_or_one (x i) with h | h <;> rw [h] <;> decide
  have hself : seq (rShift x) (rShift x) ≋ idDiag n :=
    trans (rShift_add x x) (by rw [hxx]; exact rShift_zero n)
  set E : DecZX n 0 := seq (matArrow (subsetMat n)ᵀ) (gEffects lam)
  set s : ℝ≥0 := ∏ j : Fin (2 ^ n - 1), if ((subsetMat n)ᵀ.mulVec x) j = 0 then 1 else lam j
  set lam' : Fin (2 ^ n - 1) → ℝ≥0 :=
    fun j ↦ if ((subsetMat n)ᵀ.mulVec x) j = 0 then lam j else (lam j)⁻¹
  have hE_shift : seq (rShift x) E ≋ scaleDiag s (seq (matArrow (subsetMat n)ᵀ) (gEffects lam')) :=
    calc seq (rShift x) (seq (matArrow (subsetMat n)ᵀ) (gEffects lam))
        ≋ seq (seq (rShift x) (matArrow (subsetMat n)ᵀ)) (gEffects lam) := symm (seq_assoc _ _ _)
      _ ≋ seq (seq (matArrow (subsetMat n)ᵀ) (rShift ((subsetMat n)ᵀ.mulVec x))) (gEffects lam) :=
          seq_cong (matArrow_rShift _ x) (refl _)
      _ ≋ seq (matArrow (subsetMat n)ᵀ) (seq (rShift ((subsetMat n)ᵀ.mulVec x)) (gEffects lam)) :=
          seq_assoc _ _ _
      _ ≋ seq (matArrow (subsetMat n)ᵀ) (scaleDiag s (gEffects lam')) :=
          seq_cong (refl _) (gEffects_rShift _ lam hlam)
      _ ≋ scaleDiag s (seq (matArrow (subsetMat n)ᵀ) (gEffects lam')) := scaleDiag_seq_right _ _ _
  have hcore : seq (gUniform n)
        (seq (gCopy n) (seq (castDiag rfl (Nat.add_zero n) (par (idDiag n) E)) (rShift x))) ≋
      scaleDiag s
        (seq (gUniform n)
          (seq (gCopy n)
            (castDiag rfl (Nat.add_zero n)
              (par (idDiag n) (seq (matArrow (subsetMat n)ᵀ) (gEffects lam')))))) := by
    have hslide : seq (castDiag rfl (Nat.add_zero n) (par (idDiag n) E)) (rShift x) ≋
        castDiag rfl (Nat.add_zero n) (par (rShift x) E) := by
      calc seq (castDiag rfl (Nat.add_zero n) (par (idDiag n) E)) (rShift x)
          ≋ seq (castDiag rfl (Nat.add_zero n) (par (idDiag n) E))
              (castDiag (Nat.add_zero n) (Nat.add_zero n) (par (rShift x) empty)) :=
            seq_cong (refl _) (symm (par_empty_right (rShift x)))
        _ = castDiag rfl (Nat.add_zero n) (seq (par (idDiag n) E) (par (rShift x) empty)) :=
            (castDiag_seq rfl (Nat.add_zero n) (Nat.add_zero n) _ _).symm
        _ ≋ castDiag rfl (Nat.add_zero n) (par (seq (idDiag n) (rShift x)) (seq E empty)) :=
            castDiag_cong rfl (Nat.add_zero n) (interchange _ _ _ _)
        _ ≋ castDiag rfl (Nat.add_zero n) (par (rShift x) E) :=
            castDiag_cong rfl (Nat.add_zero n) (par_cong (seq_id_left _) (seq_id_right _))
    calc seq (gUniform n)
            (seq (gCopy n) (seq (castDiag rfl (Nat.add_zero n) (par (idDiag n) E)) (rShift x)))
        ≋ seq (seq (gUniform n) (rShift x))
            (seq (gCopy n) (castDiag rfl (Nat.add_zero n) (par (rShift x) E))) :=
          seq_cong (symm (rShift_gUniform x)) (seq_cong (refl _) hslide)
      _ ≋ seq (gUniform n)
            (seq (seq (rShift x) (gCopy n)) (castDiag rfl (Nat.add_zero n) (par (rShift x) E))) :=
          trans (seq_assoc _ _ _) (seq_cong (refl _) (symm (seq_assoc _ _ _)))
      _ ≋ seq (gUniform n)
            (seq (gCopy n)
              (seq (par (rShift x) (rShift x))
                (castDiag rfl (Nat.add_zero n) (par (rShift x) E)))) :=
          seq_cong (refl _) (trans (seq_cong (rShift_gCopy x) (refl _)) (seq_assoc _ _ _))
      _ ≋ seq (gUniform n)
            (seq (gCopy n)
              (castDiag rfl (Nat.add_zero n)
                (par (idDiag n)
                  (scaleDiag s (seq (matArrow (subsetMat n)ᵀ) (gEffects lam')))))) := by
          have hc : seq (par (rShift x) (rShift x))
                (castDiag rfl (Nat.add_zero n) (par (rShift x) E)) =
              castDiag rfl (Nat.add_zero n)
                (seq (par (rShift x) (rShift x)) (par (rShift x) E)) :=
            (castDiag_seq rfl rfl (Nat.add_zero n) _ _).symm
          rw [hc]
          exact seq_cong (refl _) (seq_cong (refl _) (castDiag_cong rfl (Nat.add_zero n)
            (trans (interchange _ _ _ _) (par_cong hself hE_shift))))
      _ ≋ scaleDiag s
            (seq (gUniform n)
              (seq (gCopy n)
                (castDiag rfl (Nat.add_zero n)
                  (par (idDiag n) (seq (matArrow (subsetMat n)ᵀ) (gEffects lam')))))) := by
          have hs1 : castDiag rfl (Nat.add_zero n)
                (par (idDiag n) (scaleDiag s (seq (matArrow (subsetMat n)ᵀ) (gEffects lam')))) ≋
              scaleDiag s (castDiag rfl (Nat.add_zero n)
                (par (idDiag n) (seq (matArrow (subsetMat n)ᵀ) (gEffects lam')))) :=
            trans (castDiag_cong rfl (Nat.add_zero n) (scaleDiag_par_right _ _ _))
              (by rw [scaleDiag_cast]; exact refl _)
          have hs2 := trans (seq_cong (refl (gCopy n)) hs1) (scaleDiag_seq_right _ _ _)
          exact trans (seq_cong (refl (gUniform n)) hs2) (scaleDiag_seq_right _ _ _)
  unfold fnf
  calc seq (scaleDiag Λ (seq (gUniform n) (seq (gCopy n)
            (castDiag rfl (Nat.add_zero n) (par (idDiag n) E))))) (rShift x)
      ≋ scaleDiag Λ
          (seq (gUniform n)
            (seq (gCopy n)
              (seq (castDiag rfl (Nat.add_zero n) (par (idDiag n) E)) (rShift x)))) :=
        trans (scaleDiag_seq_left _ _ _) (scaleDiag_cong Λ
          (trans (seq_assoc _ _ _) (seq_cong (refl _) (seq_assoc _ _ _))))
    _ ≋ scaleDiag (Λ * s)
          (seq (gUniform n)
            (seq (gCopy n)
              (castDiag rfl (Nat.add_zero n)
                (par (idDiag n) (seq (matArrow (subsetMat n)ᵀ) (gEffects lam')))))) :=
        trans (scaleDiag_cong Λ hcore) (scaleDiag_mul Λ s _)

/-! ### Proposition 9 (`prop:perm`, `main.tex:402-404`): `GL_n(𝔽₂)` action on FNF -/

/-- Proposition 9 (`prop:perm`, `main.tex:402-404`): composing a Fourier normal form with an
invertible matrix arrow `matArrow A` (`A ∈ GL_n(𝔽₂)`) permutes the Fourier parameters by
`subsetPerm hA`. -/
theorem prop_perm {n : ℕ} (Λ : ℝ≥0) (lam : Fin (2 ^ n - 1) → ℝ≥0)
    {A : Matrix (Fin n) (Fin n) (ZMod 2)} (hA : IsUnit A) :
    seq (fnf Λ lam) (matArrow A) ≋ fnf Λ (lam ∘ subsetPerm hA) := by
  have hAinv : IsUnit A⁻¹ := by
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
    exact ⟨⟨A⁻¹, A, Matrix.nonsing_inv_mul A hdet, Matrix.mul_nonsing_inv A hdet⟩, rfl⟩
  set E : DecZX n 0 := seq (matArrow (subsetMat n)ᵀ) (gEffects lam)
  have hE_inv : seq (matArrow A⁻¹) E ≋
      seq (matArrow (subsetMat n)ᵀ) (gEffects (lam ∘ subsetPerm hA)) :=
    calc seq (matArrow A⁻¹) (seq (matArrow (subsetMat n)ᵀ) (gEffects lam))
        ≋ seq (seq (matArrow A⁻¹) (matArrow (subsetMat n)ᵀ)) (gEffects lam) :=
          symm (seq_assoc _ _ _)
      _ ≋ seq (matArrow ((subsetMat n)ᵀ * A⁻¹)) (gEffects lam) :=
          seq_cong (matArrow_mul _ _) (refl _)
      _ = seq (matArrow (permMat (subsetPerm hA) * (subsetMat n)ᵀ)) (gEffects lam) := by
          rw [subsetMat_transpose_mul_inv hA]
      _ ≋ seq (matArrow (subsetMat n)ᵀ) (seq (permDiag (subsetPerm hA)) (gEffects lam)) :=
          trans (seq_cong (trans (symm (matArrow_mul _ _))
            (seq_cong (refl _) (matArrow_perm _))) (refl _)) (seq_assoc _ _ _)
      _ ≋ seq (matArrow (subsetMat n)ᵀ) (gEffects (lam ∘ subsetPerm hA)) :=
          seq_cong (refl _) (gEffects_perm (subsetPerm hA) lam)
  have hslide : seq (castDiag rfl (Nat.add_zero n) (par (idDiag n) E)) (matArrow A) ≋
      castDiag rfl (Nat.add_zero n) (par (matArrow A) E) := by
    calc seq (castDiag rfl (Nat.add_zero n) (par (idDiag n) E)) (matArrow A)
        ≋ seq (castDiag rfl (Nat.add_zero n) (par (idDiag n) E))
            (castDiag (Nat.add_zero n) (Nat.add_zero n) (par (matArrow A) empty)) :=
          seq_cong (refl _) (symm (par_empty_right (matArrow A)))
      _ = castDiag rfl (Nat.add_zero n) (seq (par (idDiag n) E) (par (matArrow A) empty)) :=
          (castDiag_seq rfl (Nat.add_zero n) (Nat.add_zero n) _ _).symm
      _ ≋ castDiag rfl (Nat.add_zero n) (par (seq (idDiag n) (matArrow A)) (seq E empty)) :=
          castDiag_cong rfl (Nat.add_zero n) (interchange _ _ _ _)
      _ ≋ castDiag rfl (Nat.add_zero n) (par (matArrow A) E) :=
          castDiag_cong rfl (Nat.add_zero n) (par_cong (seq_id_left _) (seq_id_right _))
  unfold fnf
  calc seq (scaleDiag Λ (seq (gUniform n) (seq (gCopy n)
            (castDiag rfl (Nat.add_zero n) (par (idDiag n) E))))) (matArrow A)
      ≋ scaleDiag Λ
          (seq (gUniform n)
            (seq (gCopy n)
              (seq (castDiag rfl (Nat.add_zero n) (par (idDiag n) E)) (matArrow A)))) :=
        trans (scaleDiag_seq_left _ _ _) (scaleDiag_cong Λ
          (trans (seq_assoc _ _ _) (seq_cong (refl _) (seq_assoc _ _ _))))
    _ ≋ scaleDiag Λ
          (seq (seq (gUniform n) (matArrow A⁻¹))
            (seq (gCopy n) (castDiag rfl (Nat.add_zero n) (par (matArrow A) E)))) :=
        scaleDiag_cong Λ (seq_cong (symm (matArrow_gUniform_of_isUnit hAinv))
          (seq_cong (refl _) hslide))
    _ ≋ scaleDiag Λ
          (seq (gUniform n)
            (seq (seq (matArrow A⁻¹) (gCopy n))
              (castDiag rfl (Nat.add_zero n) (par (matArrow A) E)))) :=
        scaleDiag_cong Λ (trans (seq_assoc _ _ _) (seq_cong (refl _) (symm (seq_assoc _ _ _))))
    _ ≋ scaleDiag Λ
          (seq (gUniform n)
            (seq (gCopy n)
              (seq (par (matArrow A⁻¹) (matArrow A⁻¹))
                (castDiag rfl (Nat.add_zero n) (par (matArrow A) E))))) :=
        scaleDiag_cong Λ (seq_cong (refl _)
          (trans (seq_cong (matArrow_gCopy A⁻¹) (refl _)) (seq_assoc _ _ _)))
    _ ≋ scaleDiag Λ
          (seq (gUniform n)
            (seq (gCopy n)
              (castDiag rfl (Nat.add_zero n)
                (par (idDiag n) (seq (matArrow (subsetMat n)ᵀ)
                  (gEffects (lam ∘ subsetPerm hA))))))) := by
        have hc : seq (par (matArrow A⁻¹) (matArrow A⁻¹))
              (castDiag rfl (Nat.add_zero n) (par (matArrow A) E)) =
            castDiag rfl (Nat.add_zero n)
              (seq (par (matArrow A⁻¹) (matArrow A⁻¹)) (par (matArrow A) E)) :=
          (castDiag_seq rfl rfl (Nat.add_zero n) _ _).symm
        rw [hc]
        exact scaleDiag_cong Λ (seq_cong (refl _) (seq_cong (refl _)
          (castDiag_cong rfl (Nat.add_zero n)
            (trans (interchange _ _ _ _) (par_cong (matArrow_inv_right hA) hE_inv)))))

end DiagramEq
end DecZX
end Papers.arxiv_2508_04296
