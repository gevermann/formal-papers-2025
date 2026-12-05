module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadej Starčić, "Isotropy groups of the
   action of orthogonal similarity on skew-symmetric and on complex orthogonal matrices",
   arXiv:2512.14871 (v1, 2025-12-16), https://arxiv.org/abs/2512.14871. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2512_14871.Blocks
public import Papers.arxiv_2512_14871.Defs
public import Papers.arxiv_2512_14871.SylvesterBlocks
public import Papers.arxiv_2512_14871.ToeplitzDefs
public import Papers.arxiv_2512_14871.TransitionAndGeneric

/-!
# Real Orthogonal Isotropy Groups (Corollary 2.7) and Counterexamples

Realified unitary embedding `U(m) ↪ O_{2m}(ℝ)`, explicit real orthogonal permutation conjugation
and group isomorphisms for real skew-symmetric and real orthogonal canonical forms (Corollary 2.7),
and standalone genuine-carrier counterexamples documenting the repaired hypotheses in
`arXiv:2512.14871v1`.

## Main declarations

- `Papers.arxiv_2512_14871.realifyMatrix`, `Papers.arxiv_2512_14871.realifiedUnitarySubgroup`,
  `Papers.arxiv_2512_14871.realifiedUnitaryMulEquiv`: realified unitary embedding into
  `O_{m+m}(ℝ)`.
- `Papers.arxiv_2512_14871.realSkewNormalForm`, `Papers.arxiv_2512_14871.cor_stabr_skew`,
  `Papers.arxiv_2512_14871.cor_stabr_skew_mulEquiv`: Corollary 2.7(1).
- `Papers.arxiv_2512_14871.realOrthNormalForm`, `Papers.arxiv_2512_14871.cor_stabr_orth`,
  `Papers.arxiv_2512_14871.cor_stabr_orth_mulEquiv`: Corollary 2.7(2).
- `Papers.arxiv_2512_14871.errata_counterexample_thm_stabw1_imag_pi`,
  `Papers.arxiv_2512_14871.errata_counterexample_cor_stabr_skew_opposite_sign`,
  `Papers.arxiv_2512_14871.errata_counterexample_cor_stabr_orth_period`,
  `Papers.arxiv_2512_14871.errata_counterexample_toeplitz_dim_subscript`: genuine-carrier
  counterexamples for `README.md` (`## Formalization Notes`).

## Source correspondence

- Corollary 2.7 and its proof.

## Source notes

- Corollary 2.7(1) requires `σ_i ≠ -σ_j` for `i ≠ j`, and Corollary 2.7(2) requires
  `cos φ_i ≠ cos φ_j` (`e^{i φ_i} ≠ e^{± i φ_j}`) for `i ≠ j` so conjugate eigenvalue pairs do not
  collide; Theorem 2.5(1) requires `λ ∉ i π ℤ` rather than `λ ∉ π ℤ`; and the Toeplitz dimension
  formula uses `α_r m_s` rather than `α_s m_s`. See `README.md` (`## Formalization Notes`) and
  Section 3 below.
-/

public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2512_14871

open Matrix

/-! ### 1. Realified unitary embedding and single-frequency real isotropy -/

/-- Realified `2m × 2m` matrix `[[Re Q, Im Q], [-Im Q, Re Q]]` on `Fin (m + m)`. -/
def realifyMatrix {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin (m + m)) (Fin (m + m)) ℝ :=
  (Matrix.fromBlocks (Q.map Complex.re) (Q.map Complex.im)
    (-Q.map Complex.im) (Q.map Complex.re)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- Unfolding characterization of `realifyMatrix`. -/
theorem realifyMatrix_def {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℂ) :
    realifyMatrix Q =
      (Matrix.fromBlocks (Q.map Complex.re) (Q.map Complex.im)
        (-Q.map Complex.im) (Q.map Complex.re)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm :=
  by rfl

/-- `realifyMatrix` maps the complex identity matrix to the real identity matrix. -/
@[simp]
theorem realifyMatrix_one (m : ℕ) : realifyMatrix (1 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
  have hre : (1 : Matrix (Fin m) (Fin m) ℂ).map Complex.re = 1 := by
    ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  have him : (1 : Matrix (Fin m) (Fin m) ℂ).map Complex.im = 0 := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [realifyMatrix_def, hre, him, neg_zero, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

/-- `realifyMatrix` preserves matrix multiplication. -/
theorem realifyMatrix_mul {m : ℕ} (Q₁ Q₂ : Matrix (Fin m) (Fin m) ℂ) :
    realifyMatrix (Q₁ * Q₂) = realifyMatrix Q₁ * realifyMatrix Q₂ := by
  have hre : (Q₁ * Q₂).map Complex.re =
      Q₁.map Complex.re * Q₂.map Complex.re - Q₁.map Complex.im * Q₂.map Complex.im := by
    ext i j; simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.mul_apply, Complex.re_sum,
      Complex.mul_re, Finset.sum_sub_distrib]
  have him : (Q₁ * Q₂).map Complex.im =
      Q₁.map Complex.re * Q₂.map Complex.im + Q₁.map Complex.im * Q₂.map Complex.re := by
    ext i j; simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, Complex.im_sum,
      Complex.mul_im, Finset.sum_add_distrib]
  rw [realifyMatrix_def, realifyMatrix_def, realifyMatrix_def, Matrix.submatrix_mul_equiv,
    Matrix.fromBlocks_multiply, hre, him]
  congr 1; simp only [Matrix.mul_neg, Matrix.neg_mul, neg_add_rev, sub_eq_add_neg]; abel_nf

/-- `realifyMatrix` intertwines conjugate transpose `star` with real transpose. -/
theorem realifyMatrix_star {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℂ) :
    realifyMatrix (star Q) = (realifyMatrix Q)ᵀ := by
  have hre : (star Q).map Complex.re = (Q.map Complex.re)ᵀ := by ext i j; simp [Matrix.star_apply]
  have him : (star Q).map Complex.im = -(Q.map Complex.im)ᵀ := by ext i j; simp [Matrix.star_apply]
  rw [realifyMatrix_def, realifyMatrix_def, Matrix.transpose_submatrix,
    Matrix.fromBlocks_transpose, Matrix.transpose_neg, hre, him, neg_neg]

/-- `realifyMatrix` is injective. -/
theorem realifyMatrix_injective (m : ℕ) : Function.Injective (realifyMatrix (m := m)) := by
  intro Q₁ Q₂ h; ext i j
  have hre := congr_fun (congr_fun h (finSumFinEquiv (Sum.inl i))) (finSumFinEquiv (Sum.inl j))
  have him := congr_fun (congr_fun h (finSumFinEquiv (Sum.inl i))) (finSumFinEquiv (Sum.inr j))
  simp only [realifyMatrix_def, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.map_apply] at hre him
  exact Complex.ext hre him

/-- `realifyMatrix Q` is real orthogonal iff `Q` is complex unitary. -/
theorem realifyMatrix_mem_orthogonalGroup_iff {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℂ) :
    realifyMatrix Q ∈ Matrix.orthogonalGroup (Fin (m + m)) ℝ ↔
      Q ∈ Matrix.unitaryGroup (Fin m) ℂ := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.mem_unitaryGroup_iff, ← realifyMatrix_star,
    ← realifyMatrix_mul, ← realifyMatrix_one m, (realifyMatrix_injective m).eq_iff]

private theorem coe_inv_orthogonalGroup {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ) :
    ((R⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) =
      (R : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
  calc ((R⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)
      = (R : Matrix (Fin d) (Fin d) ℝ)ᵀ *
          ((R * R⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) := by
        rw [Submonoid.coe_mul, ← Matrix.mul_assoc,
          (Matrix.mem_orthogonalGroup_iff' _ _).mp R.2, Matrix.one_mul]
    _ = (R : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
        rw [mul_inv_cancel, Submonoid.coe_one, Matrix.mul_one]

/-- Subgroup of `O_{m+m}(ℝ)` consisting of realified unitary matrices `realifyMatrix Q`. -/
def realifiedUnitarySubgroup (m : ℕ) : Subgroup (Matrix.orthogonalGroup (Fin (m + m)) ℝ) where
  carrier := {R | ∃ Q ∈ Matrix.unitaryGroup (Fin m) ℂ,
    (R : Matrix (Fin (m + m)) (Fin (m + m)) ℝ) = realifyMatrix Q}
  mul_mem' := by
    rintro R₁ R₂ ⟨Q₁, hQ₁, h₁⟩ ⟨Q₂, hQ₂, h₂⟩
    exact ⟨Q₁ * Q₂, Submonoid.mul_mem _ hQ₁ hQ₂,
      by rw [Submonoid.coe_mul, h₁, h₂, realifyMatrix_mul]⟩
  one_mem' := ⟨1, Submonoid.one_mem _, by simp⟩
  inv_mem' := by
    rintro R ⟨Q, hQ, hR⟩
    have hstar : star Q ∈ Matrix.unitaryGroup (Fin m) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, star_star]; exact Matrix.mem_unitaryGroup_iff'.mp hQ
    exact ⟨star Q, hstar, by rw [coe_inv_orthogonalGroup, hR, realifyMatrix_star]⟩

/-- Membership characterization for `realifiedUnitarySubgroup m`. -/
@[simp]
theorem mem_realifiedUnitarySubgroup_iff {m : ℕ}
    (R : Matrix.orthogonalGroup (Fin (m + m)) ℝ) :
    R ∈ realifiedUnitarySubgroup m ↔
      ∃ Q ∈ Matrix.unitaryGroup (Fin m) ℂ,
        (R : Matrix (Fin (m + m)) (Fin (m + m)) ℝ) = realifyMatrix Q := by rfl

/-- Canonical group isomorphism `U(m) ≃* realifiedUnitarySubgroup m`. -/
noncomputable def realifiedUnitaryMulEquiv (m : ℕ) :
    Matrix.unitaryGroup (Fin m) ℂ ≃* realifiedUnitarySubgroup m :=
  MulEquiv.ofBijective
    ({ toFun := fun Q => ⟨⟨realifyMatrix Q.1, (realifyMatrix_mem_orthogonalGroup_iff Q.1).mpr Q.2⟩,
         ⟨Q.1, Q.2, rfl⟩⟩
       map_one' := Subtype.ext <| Subtype.ext <| realifyMatrix_one m
       map_mul' := fun Q₁ Q₂ => Subtype.ext <| Subtype.ext <| realifyMatrix_mul Q₁.1 Q₂.1 } :
      Matrix.unitaryGroup (Fin m) ℂ →* realifiedUnitarySubgroup m)
    ⟨fun _ _ h => Subtype.ext <| realifyMatrix_injective m
      (congrArg Subtype.val (congrArg Subtype.val h)),
     fun ⟨_, Q, hQ, hR⟩ => ⟨⟨Q, hQ⟩, Subtype.ext <| Subtype.ext hR.symm⟩⟩

/-- Canonical `2 × 2` real skew-symmetric block `[[0, σ], [-σ, 0]]`. -/
def realSkewBlock2 (σ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, σ], ![-σ, 0]]

/-- Unfolding characterization of `realSkewBlock2`. -/
theorem realSkewBlock2_def (σ : ℝ) : realSkewBlock2 σ = Matrix.of ![![0, σ], ![-σ, 0]] := by rfl

/-- Canonical `2 × 2` real rotation block `[[cos φ, sin φ], [-sin φ, cos φ]]`. -/
noncomputable def realRotBlock2 (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos φ, Real.sin φ], ![-Real.sin φ, Real.cos φ]]

/-- Unfolding characterization of `realRotBlock2`. -/
theorem realRotBlock2_def (φ : ℝ) :
    realRotBlock2 φ = Matrix.of ![![Real.cos φ, Real.sin φ], ![-Real.sin φ, Real.cos φ]] := by rfl

/-- Equivalence `Fin (m * 2) ≃ Fin (m + m)` induced by `permEvenOddEquiv m 1`. -/
def realifyPermEquiv (m : ℕ) : Fin (m * 2) ≃ Fin (m + m) :=
  (finCongr (by omega : m * 2 = m * (2 * 1))).trans <|
    (permEvenOddEquiv m 1).trans (finCongr (by omega : m * 1 + m * 1 = m + m))

/-- Real permutation matrix `Ω_{2,m}` (`permEvenOdd m 1 ℝ`) on `Fin (m * 2) × Fin (m + m)`. -/
def realifyPerm (m : ℕ) : Matrix (Fin (m * 2)) (Fin (m + m)) ℝ :=
  (permEvenOdd m 1 ℝ).submatrix (finCongr (by omega : m * 2 = m * (2 * 1)))
    (finCongr (by omega : m * 1 + m * 1 = m + m)).symm

/-- Square real orthogonal permutation matrix `Ω_{2,m}` on `Fin (m * 2) × Fin (m * 2)`. -/
def realifyPermSq (m : ℕ) : Matrix (Fin (m * 2)) (Fin (m * 2)) ℝ :=
  (realifyPerm m).submatrix id (finCongr (Nat.mul_two m))

private theorem realifyPerm_apply (m : ℕ) (i : Fin (m * 2)) (j : Fin (m + m)) :
    realifyPerm m i j = if realifyPermEquiv m i = j then 1 else 0 := by
  simp only [realifyPerm, realifyPermEquiv, Matrix.submatrix_apply, permEvenOdd_apply,
    Equiv.trans_apply, Equiv.eq_symm_apply]; rfl

@[simp]
private theorem realifyPerm_transpose_mul_self (m : ℕ) :
    (realifyPerm m)ᵀ * realifyPerm m = 1 := by
  rw [realifyPerm, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
    permEvenOdd_transpose_mul_self, Matrix.submatrix_one_equiv]

@[simp]
private theorem realifyPerm_mul_transpose_self (m : ℕ) :
    realifyPerm m * (realifyPerm m)ᵀ = 1 := by
  rw [realifyPerm, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
    permEvenOdd_mul_transpose_self, Matrix.submatrix_one_equiv]

/-- `realifyPermSq m` lies in `O_{m*2}(ℝ)`. -/
theorem realifyPermSq_mem_orthogonalGroup (m : ℕ) :
    realifyPermSq m ∈ Matrix.orthogonalGroup (Fin (m * 2)) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, realifyPermSq, Matrix.transpose_submatrix,
    Matrix.submatrix_mul_equiv, realifyPerm_mul_transpose_self, Matrix.submatrix_id_id]

private theorem mul_conj_cancel {m n : ℕ} {P : Matrix (Fin m) (Fin n) ℝ}
    (hP : P * Pᵀ = 1) (X : Matrix (Fin m) (Fin m) ℝ) :
    P * (Pᵀ * X * P) * Pᵀ = X := by
  calc P * (Pᵀ * X * P) * Pᵀ = (P * Pᵀ) * X * (P * Pᵀ) := by simp only [Matrix.mul_assoc]
    _ = X := by rw [hP, Matrix.one_mul, Matrix.mul_one]

private theorem transpose_mul_conj_cancel {m n : ℕ} {P : Matrix (Fin m) (Fin n) ℝ}
    (hP : Pᵀ * P = 1) (D : Matrix (Fin n) (Fin n) ℝ) :
    Pᵀ * (P * D * Pᵀ) * P = D := by
  calc Pᵀ * (P * D * Pᵀ) * P = (Pᵀ * P) * D * (Pᵀ * P) := by simp only [Matrix.mul_assoc]
    _ = D := by rw [hP, Matrix.one_mul, Matrix.mul_one]

private theorem twoMulFinEquiv_symm_zero :
    (twoMulFinEquiv 1).symm (finCongr (by omega : 2 = 2 * 1) ⟨0, by omega⟩) = Sum.inl 0 := by
  decide

private theorem twoMulFinEquiv_symm_one :
    (twoMulFinEquiv 1).symm (finCongr (by omega : 2 = 2 * 1) ⟨1, by omega⟩) = Sum.inr 0 := by
  decide

private theorem realifyPermEquiv_apply_mulFinEquiv (m : ℕ) (j : Fin m) (b : Fin 2) :
    realifyPermEquiv m (mulFinEquiv m 2 (j, b)) =
      finSumFinEquiv (if (b : ℕ) = 0 then Sum.inl j else Sum.inr j) := by
  have hc : finCongr (by omega : m * 2 = m * (2 * 1)) (mulFinEquiv m 2 (j, b)) =
      mulFinEquiv m (2 * 1) (j, finCongr (by omega : 2 = 2 * 1) b) := by
    ext; change (finProdFinEquiv (j, b) : ℕ) = (finProdFinEquiv (j, finCongr _ b) : ℕ)
    simp [finProdFinEquiv]
  rw [realifyPermEquiv, Equiv.trans_apply, Equiv.trans_apply, hc]
  change finCongr (by omega : m * 1 + m * 1 = m + m)
    (finSumFinEquiv (Equiv.sumCongr (mulFinEquiv m 1) (mulFinEquiv m 1)
      (Equiv.prodSumDistrib (Fin m) (Fin 1) (Fin 1)
        ((Equiv.prodCongr (Equiv.refl (Fin m)) (twoMulFinEquiv 1).symm)
          ((mulFinEquiv m (2 * 1)).symm
            (mulFinEquiv m (2 * 1) (j, finCongr (by omega : 2 = 2 * 1) b))))))) = _
  rw [Equiv.symm_apply_apply]
  fin_cases b
  · dsimp only
    rw [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, twoMulFinEquiv_symm_zero]; ext
    change (finSumFinEquiv (m := m * 1) (n := m * 1)
      (Sum.inl (finProdFinEquiv (j, (0 : Fin 1)))) : ℕ) = _
    simp [finProdFinEquiv, finSumFinEquiv_apply_left]
  · dsimp only
    rw [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, twoMulFinEquiv_symm_one]; ext
    change (finSumFinEquiv (Sum.inr (finProdFinEquiv (j, (0 : Fin 1)))) : ℕ) = _
    simp [finProdFinEquiv, finSumFinEquiv_apply_right]

private theorem realifyPerm_conj_block2 (m : ℕ) (c s : ℝ) :
    (realifyPerm m)ᵀ *
      (hBlockMatrix fun (a b : Fin m) => if a = b then Matrix.of ![![c, s], ![-s, c]] else 0) *
      realifyPerm m =
      c • (1 : Matrix (Fin (m + m)) (Fin (m + m)) ℝ) +
        (Matrix.fromBlocks 0 (s • (1 : Matrix (Fin m) (Fin m) ℝ))
          (-(s • (1 : Matrix (Fin m) (Fin m) ℝ))) 0).submatrix
            finSumFinEquiv.symm finSumFinEquiv.symm := by
  rw [perm_transpose_mul_mul (realifyPermEquiv m) (realifyPermEquiv m) (realifyPerm m)
    (realifyPerm m) (realifyPerm_apply m) (realifyPerm_apply m)]
  have hsymm_inl : ∀ j : Fin m, (realifyPermEquiv m).symm (finSumFinEquiv (Sum.inl j)) =
      mulFinEquiv m 2 (j, 0) := fun j =>
    (Equiv.symm_apply_eq _).mpr (realifyPermEquiv_apply_mulFinEquiv m j 0).symm
  have hsymm_inr : ∀ j : Fin m, (realifyPermEquiv m).symm (finSumFinEquiv (Sum.inr j)) =
      mulFinEquiv m 2 (j, 1) := fun j =>
    (Equiv.symm_apply_eq _).mpr (realifyPermEquiv_apply_mulFinEquiv m j 1).symm
  ext u v; obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective u
  obtain ⟨q, rfl⟩ := finSumFinEquiv.surjective v
  rcases p with i | i <;> rcases q with j | j <;>
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, hsymm_inl, hsymm_inr,
      hBlockMatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      finSumFinEquiv.injective.eq_iff, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply,
      reduceCtorEq] <;>
    by_cases hij : i = j <;> simp [hij]

private theorem commute_fromBlocks_skewId_iff_exists_realify {m : ℕ} (c : ℝ) {s : ℝ} (hs : s ≠ 0)
    (R : Matrix (Fin (m + m)) (Fin (m + m)) ℝ) :
    (c • (1 : Matrix (Fin (m + m)) (Fin (m + m)) ℝ) +
        (Matrix.fromBlocks 0 (s • (1 : Matrix (Fin m) (Fin m) ℝ))
          (-(s • (1 : Matrix (Fin m) (Fin m) ℝ))) 0).submatrix
            finSumFinEquiv.symm finSumFinEquiv.symm) * R =
      R * (c • (1 : Matrix (Fin (m + m)) (Fin (m + m)) ℝ) +
        (Matrix.fromBlocks 0 (s • (1 : Matrix (Fin m) (Fin m) ℝ))
          (-(s • (1 : Matrix (Fin m) (Fin m) ℝ))) 0).submatrix
            finSumFinEquiv.symm finSumFinEquiv.symm) ↔
      ∃ Q : Matrix (Fin m) (Fin m) ℂ, R = realifyMatrix Q := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, add_right_inj]
  let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j =>
    R (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j))
  let B : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j =>
    R (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j))
  let C : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j =>
    R (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j))
  let D : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j =>
    R (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inr j))
  have hR : R = (Matrix.fromBlocks A B C D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext u v; obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective u
    obtain ⟨q, rfl⟩ := finSumFinEquiv.surjective v
    rcases p with i | i <;> rcases q with j | j <;>
      simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        A, B, C, D, Matrix.of_apply]
  constructor
  · intro hcomm
    rw [hR, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv] at hcomm
    have hfb : Matrix.fromBlocks 0 (s • (1 : Matrix (Fin m) (Fin m) ℝ)) (-(s • 1)) 0 *
        Matrix.fromBlocks A B C D = Matrix.fromBlocks A B C D *
          Matrix.fromBlocks 0 (s • (1 : Matrix (Fin m) (Fin m) ℝ)) (-(s • 1)) 0 := by
      ext p q; simpa using congr_fun (congr_fun hcomm (finSumFinEquiv p)) (finSumFinEquiv q)
    simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg, Matrix.one_mul,
      Matrix.mul_one] at hfb
    have hCB : C = -B := by
      have h11 : s • C = -(s • B) := congr_arg Matrix.toBlocks₁₁ hfb
      rw [← smul_neg] at h11; exact smul_right_injective _ hs h11
    have hDA : D = A := smul_right_injective _ hs (congr_arg Matrix.toBlocks₁₂ hfb)
    refine ⟨Matrix.of fun i j => (⟨A i j, B i j⟩ : ℂ), ?_⟩
    rw [hR, hCB, hDA, realifyMatrix_def]; congr 1
  · rintro ⟨Q, rfl⟩
    rw [realifyMatrix_def, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]; congr 1
    simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg, Matrix.one_mul,
      Matrix.mul_one, smul_neg, neg_zero]

private theorem mem_realIsotropySubgroup_block2_iff {m : ℕ} (c : ℝ) {s : ℝ} (hs : s ≠ 0)
    (Q : Matrix.orthogonalGroup (Fin (m * 2)) ℝ) :
    Q ∈ realIsotropySubgroup
        (hBlockMatrix fun (a b : Fin m) => if a = b then Matrix.of ![![c, s], ![-s, c]] else 0) ↔
      ∃ U ∈ Matrix.unitaryGroup (Fin m) ℂ,
        (realifyPerm m)ᵀ * (Q : Matrix _ _ ℝ) * realifyPerm m = realifyMatrix U := by
  let P := realifyPerm m
  let M := hBlockMatrix fun (a b : Fin m) => if a = b then Matrix.of ![![c, s], ![-s, c]] else 0
  have hP1 : P * Pᵀ = 1 := realifyPerm_mul_transpose_self m
  have hP2 : Pᵀ * P = 1 := realifyPerm_transpose_mul_self m
  rw [realIsotropySubgroup_eq_isotropySubgroup, mem_isotropySubgroup_iff_commute]
  have hcomm_iff : M * (Q : Matrix _ _ ℝ) = (Q : Matrix _ _ ℝ) * M ↔
      (Pᵀ * M * P) * (Pᵀ * (Q : Matrix _ _ ℝ) * P) =
        (Pᵀ * (Q : Matrix _ _ ℝ) * P) * (Pᵀ * M * P) := by
    constructor <;> intro h
    · calc (Pᵀ * M * P) * (Pᵀ * (Q : Matrix _ _ ℝ) * P)
          = Pᵀ * (M * (P * Pᵀ) * (Q : Matrix _ _ ℝ)) * P := by simp only [Matrix.mul_assoc]
        _ = Pᵀ * ((Q : Matrix _ _ ℝ) * (P * Pᵀ) * M) * P := by simp only [hP1, Matrix.mul_one, h]
        _ = (Pᵀ * (Q : Matrix _ _ ℝ) * P) * (Pᵀ * M * P) := by simp only [Matrix.mul_assoc]
    · calc M * (Q : Matrix _ _ ℝ)
          = P * (Pᵀ * (M * (P * Pᵀ) * (Q : Matrix _ _ ℝ)) * P) * Pᵀ := by
            rw [hP1, Matrix.mul_one, mul_conj_cancel hP1]
        _ = P * ((Pᵀ * M * P) * (Pᵀ * (Q : Matrix _ _ ℝ) * P)) * Pᵀ := by
            simp only [Matrix.mul_assoc]
        _ = P * ((Pᵀ * (Q : Matrix _ _ ℝ) * P) * (Pᵀ * M * P)) * Pᵀ := by rw [h]
        _ = P * (Pᵀ * ((Q : Matrix _ _ ℝ) * (P * Pᵀ) * M) * P) * Pᵀ := by
            simp only [Matrix.mul_assoc]
        _ = (Q : Matrix _ _ ℝ) * M := by rw [hP1, Matrix.mul_one, mul_conj_cancel hP1]
  rw [hcomm_iff, realifyPerm_conj_block2 m c s,
    commute_fromBlocks_skewId_iff_exists_realify c hs]
  refine ⟨fun ⟨U, hU⟩ => ⟨U, (realifyMatrix_mem_orthogonalGroup_iff U).mp ?_, hU⟩,
    fun ⟨U, _, hU⟩ => ⟨U, hU⟩⟩
  rw [← hU, Matrix.mem_orthogonalGroup_iff, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  calc (Pᵀ * (Q : Matrix _ _ ℝ) * P) * (Pᵀ * ((Q : Matrix _ _ ℝ)ᵀ * P))
      = Pᵀ * ((Q : Matrix _ _ ℝ) * (P * Pᵀ) * (Q : Matrix _ _ ℝ)ᵀ) * P := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [hP1, Matrix.mul_one, (Matrix.mem_orthogonalGroup_iff _ _).mp Q.2, Matrix.mul_one, hP2]

/-- Single-frequency real skew-symmetric isotropy characterization: for `σ ≠ 0`,
conjugation by `realifyPerm m` identifies `realIsotropySubgroup` with `realifiedUnitarySubgroup m`.
-/
theorem mem_realIsotropySubgroup_skewSingle_iff {m : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (Q : Matrix.orthogonalGroup (Fin (m * 2)) ℝ) :
    Q ∈ realIsotropySubgroup
        (hBlockMatrix fun (a b : Fin m) => if a = b then realSkewBlock2 σ else 0) ↔
      ∃ U ∈ Matrix.unitaryGroup (Fin m) ℂ,
        (realifyPerm m)ᵀ * (Q : Matrix _ _ ℝ) * realifyPerm m = realifyMatrix U :=
  mem_realIsotropySubgroup_block2_iff 0 hσ Q

/-- Single-frequency real orthogonal isotropy characterization: for `φ ∉ π ℤ`,
conjugation by `realifyPerm m` identifies `realIsotropySubgroup` with `realifiedUnitarySubgroup m`.
-/
theorem mem_realIsotropySubgroup_orthSingle_iff {m : ℕ} {φ : ℝ}
    (hφ : ∀ k : ℤ, φ ≠ k * Real.pi) (Q : Matrix.orthogonalGroup (Fin (m * 2)) ℝ) :
    Q ∈ realIsotropySubgroup
        (hBlockMatrix fun (a b : Fin m) => if a = b then realRotBlock2 φ else 0) ↔
      ∃ U ∈ Matrix.unitaryGroup (Fin m) ℂ,
        (realifyPerm m)ᵀ * (Q : Matrix _ _ ℝ) * realifyPerm m = realifyMatrix U :=
  mem_realIsotropySubgroup_block2_iff (Real.cos φ)
    (fun hs => by obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs; exact hφ k hk.symm) Q

/-! ### 2. Corollary 2.7(1) and 2.7(2): multi-frequency real isotropy groups -/

/-- Two-block direct sum `A ⊕ B` on `Fin (n₁ + n₂)`. -/
def directSumFin {n₁ n₂ : ℕ} {R : Type*} [Zero R]
    (A : Matrix (Fin n₁) (Fin n₁) R) (B : Matrix (Fin n₂) (Fin n₂) R) :
    Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) R :=
  (Matrix.fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- Unfolding characterization of `directSumFin`. -/
theorem directSumFin_def {n₁ n₂ : ℕ} {R : Type*} [Zero R]
    (A : Matrix (Fin n₁) (Fin n₁) R) (B : Matrix (Fin n₂) (Fin n₂) R) :
    directSumFin A B =
      (Matrix.fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by rfl

/-- `directSumFin 1 1 = 1`. -/
@[simp]
theorem directSumFin_one (n₁ n₂ : ℕ) {R : Type*} [Zero R] [One R] :
    directSumFin (1 : Matrix (Fin n₁) (Fin n₁) R) (1 : Matrix (Fin n₂) (Fin n₂) R) = 1 := by
  rw [directSumFin_def, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

/-- `directSumFin` multiplies blockwise. -/
theorem directSumFin_mul {n₁ n₂ : ℕ} {R : Type*} [Semiring R]
    (A₁ : Matrix (Fin n₁) (Fin n₁) R) (B₁ : Matrix (Fin n₂) (Fin n₂) R)
    (A₂ : Matrix (Fin n₁) (Fin n₁) R) (B₂ : Matrix (Fin n₂) (Fin n₂) R) :
    directSumFin A₁ B₁ * directSumFin A₂ B₂ = directSumFin (A₁ * A₂) (B₁ * B₂) := by
  rw [directSumFin_def, directSumFin_def, directSumFin_def, Matrix.submatrix_mul_equiv]
  congr 1; simp [Matrix.fromBlocks_multiply]

/-- `directSumFin` commutes with transpose. -/
theorem directSumFin_transpose {n₁ n₂ : ℕ} {R : Type*} [Zero R]
    (A : Matrix (Fin n₁) (Fin n₁) R) (B : Matrix (Fin n₂) (Fin n₂) R) :
    (directSumFin A B)ᵀ = directSumFin Aᵀ Bᵀ := by
  rw [directSumFin_def, directSumFin_def, Matrix.transpose_submatrix,
    Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_zero]

private theorem directSumFin_inj {n₁ n₂ : ℕ} {R : Type*} [Zero R]
    {A₁ A₂ : Matrix (Fin n₁) (Fin n₁) R} {B₁ B₂ : Matrix (Fin n₂) (Fin n₂) R}
    (h : directSumFin A₁ B₁ = directSumFin A₂ B₂) : A₁ = A₂ ∧ B₁ = B₂ := by
  refine ⟨?_, ?_⟩
  · ext i j
    have hij := congr_fun (congr_fun h (finSumFinEquiv (Sum.inl i))) (finSumFinEquiv (Sum.inl j))
    simpa only [directSumFin_def, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.fromBlocks_apply₁₁] using hij
  · ext i j
    have hij := congr_fun (congr_fun h (finSumFinEquiv (Sum.inr i))) (finSumFinEquiv (Sum.inr j))
    simpa only [directSumFin_def, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.fromBlocks_apply₂₂] using hij

/-- `directSumFin A B` is orthogonal iff both `A` and `B` are orthogonal. -/
theorem directSumFin_mem_orthogonalGroup_iff {n₁ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₁) ℝ) (B : Matrix (Fin n₂) (Fin n₂) ℝ) :
    directSumFin A B ∈ Matrix.orthogonalGroup (Fin (n₁ + n₂)) ℝ ↔
      A ∈ Matrix.orthogonalGroup (Fin n₁) ℝ ∧ B ∈ Matrix.orthogonalGroup (Fin n₂) ℝ := by
  simp only [Matrix.mem_orthogonalGroup_iff, directSumFin_transpose, directSumFin_mul,
    ← directSumFin_one n₁ n₂ (R := ℝ)]
  exact ⟨directSumFin_inj, fun ⟨hA, hB⟩ => by rw [hA, hB]⟩

private theorem blockDiagFin_mem_real_orthogonalGroup_iff {n : ℕ} {dims : Fin n → ℕ}
    (Qpart : ∀ j : Fin n, Matrix (Fin (dims j)) (Fin (dims j)) ℝ) :
    blockDiagFin Qpart ∈ Matrix.orthogonalGroup (Fin (sumDims dims)) ℝ ↔
      ∀ j : Fin n, Qpart j ∈ Matrix.orthogonalGroup (Fin (dims j)) ℝ := by
  simp only [Matrix.mem_orthogonalGroup_iff, blockDiagFin_transpose, blockDiagFin_mul,
    ← blockDiagFin_one (dims := dims) (R := ℝ)]
  refine ⟨fun h j => ?_, fun h => by congr 1; funext j; exact h j⟩
  rw [blockDiagFin_eq_blockMatrixFin, blockDiagFin_eq_blockMatrixFin] at h
  simpa using blockMatrixFin_ext h j j

private theorem directSum_decouple {n₁ n₂ : ℕ}
    {A : Matrix (Fin n₁) (Fin n₁) ℝ} {B : Matrix (Fin n₂) (Fin n₂) ℝ}
    (h12 : ∀ Y : Matrix (Fin n₁) (Fin n₂) ℝ, A * Y = Y * B → Y = 0)
    (h21 : ∀ Z : Matrix (Fin n₂) (Fin n₁) ℝ, B * Z = Z * A → Z = 0)
    (X : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℝ)
    (hcomm : directSumFin A B * X = X * directSumFin A B) :
    ∃ (X₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (X₂ : Matrix (Fin n₂) (Fin n₂) ℝ),
      X = directSumFin X₁ X₂ ∧ A * X₁ = X₁ * A ∧ B * X₂ = X₂ * B := by
  let X₁₁ : Matrix (Fin n₁) (Fin n₁) ℝ := Matrix.of fun i j =>
    X (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j))
  let X₁₂ : Matrix (Fin n₁) (Fin n₂) ℝ := Matrix.of fun i j =>
    X (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j))
  let X₂₁ : Matrix (Fin n₂) (Fin n₁) ℝ := Matrix.of fun i j =>
    X (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j))
  let X₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ := Matrix.of fun i j =>
    X (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inr j))
  have hX : X = (Matrix.fromBlocks X₁₁ X₁₂ X₂₁ X₂₂).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext u v; obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective u
    obtain ⟨q, rfl⟩ := finSumFinEquiv.surjective v
    rcases p with i | i <;> rcases q with j | j <;>
      simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        X₁₁, X₁₂, X₂₁, X₂₂, Matrix.of_apply]
  have hfb : Matrix.fromBlocks A 0 0 B * Matrix.fromBlocks X₁₁ X₁₂ X₂₁ X₂₂ =
      Matrix.fromBlocks X₁₁ X₁₂ X₂₁ X₂₂ * Matrix.fromBlocks A 0 0 B := by
    rw [directSumFin_def, hX, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv] at hcomm
    ext p q; simpa using congr_fun (congr_fun hcomm (finSumFinEquiv p)) (finSumFinEquiv q)
  simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero,
    zero_add] at hfb
  rw [hX, h12 X₁₂ (congr_arg Matrix.toBlocks₁₂ hfb), h21 X₂₁ (congr_arg Matrix.toBlocks₂₁ hfb),
    ← directSumFin_def]
  exact ⟨X₁₁, X₂₂, rfl, congr_arg Matrix.toBlocks₁₁ hfb, congr_arg Matrix.toBlocks₂₂ hfb⟩

private theorem directSum_intertwine_right_eq_zero {n₁ n₂ m : ℕ}
    {A : Matrix (Fin n₁) (Fin n₁) ℝ} {B : Matrix (Fin n₂) (Fin n₂) ℝ}
    {C : Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ Y : Matrix (Fin n₁) (Fin m) ℝ, A * Y = Y * C → Y = 0)
    (hB : ∀ Y : Matrix (Fin n₂) (Fin m) ℝ, B * Y = Y * C → Y = 0)
    (Y : Matrix (Fin (n₁ + n₂)) (Fin m) ℝ) (hY : directSumFin A B * Y = Y * C) : Y = 0 := by
  let Y₁ : Matrix (Fin n₁) (Fin m) ℝ := Matrix.of fun i j => Y (finSumFinEquiv (Sum.inl i)) j
  let Y₂ : Matrix (Fin n₂) (Fin m) ℝ := Matrix.of fun i j => Y (finSumFinEquiv (Sum.inr i)) j
  have hY₁ : Y₁ = 0 := hA Y₁ <| by
    ext i j; have h := congr_fun (congr_fun hY (finSumFinEquiv (Sum.inl i))) j
    simp only [directSumFin_def, Matrix.mul_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply] at h
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type] at h
    simpa only [Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Y₁, Matrix.mul_apply,
      Matrix.of_apply] using h
  have hY₂ : Y₂ = 0 := hB Y₂ <| by
    ext i j; have h := congr_fun (congr_fun hY (finSumFinEquiv (Sum.inr i))) j
    simp only [directSumFin_def, Matrix.mul_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply] at h
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type] at h
    simpa only [Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, Y₂, Matrix.mul_apply,
      Matrix.of_apply] using h
  ext u j; obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective u
  rcases p with i | i <;> [exact congr_fun (congr_fun hY₁ i) j; exact congr_fun (congr_fun hY₂ i) j]

private theorem directSum_intertwine_left_eq_zero {m n₁ n₂ : ℕ}
    {C : Matrix (Fin m) (Fin m) ℝ}
    {A : Matrix (Fin n₁) (Fin n₁) ℝ} {B : Matrix (Fin n₂) (Fin n₂) ℝ}
    (hA : ∀ Z : Matrix (Fin m) (Fin n₁) ℝ, C * Z = Z * A → Z = 0)
    (hB : ∀ Z : Matrix (Fin m) (Fin n₂) ℝ, C * Z = Z * B → Z = 0)
    (Z : Matrix (Fin m) (Fin (n₁ + n₂)) ℝ) (hZ : C * Z = Z * directSumFin A B) : Z = 0 := by
  let Z₁ : Matrix (Fin m) (Fin n₁) ℝ := Matrix.of fun i j => Z i (finSumFinEquiv (Sum.inl j))
  let Z₂ : Matrix (Fin m) (Fin n₂) ℝ := Matrix.of fun i j => Z i (finSumFinEquiv (Sum.inr j))
  have hZ₁ : Z₁ = 0 := hA Z₁ <| by
    ext i j; have h := congr_fun (congr_fun hZ i) (finSumFinEquiv (Sum.inl j))
    simp only [directSumFin_def, Matrix.mul_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply] at h
    rw [eq_comm, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type, eq_comm] at h
    simpa only [Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
      Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, Z₁, Matrix.mul_apply,
      Matrix.of_apply] using h
  have hZ₂ : Z₂ = 0 := hB Z₂ <| by
    ext i j; have h := congr_fun (congr_fun hZ i) (finSumFinEquiv (Sum.inr j))
    simp only [directSumFin_def, Matrix.mul_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply] at h
    rw [eq_comm, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type, eq_comm] at h
    simpa only [Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, Z₂, Matrix.mul_apply,
      Matrix.of_apply] using h
  ext i u; obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective u
  rcases p with j | j <;> [exact congr_fun (congr_fun hZ₁ i) j; exact congr_fun (congr_fun hZ₂ i) j]

private theorem blockDiag_intertwine_right_eq_zero {N m : ℕ} {dims : Fin N → ℕ}
    {Apart : ∀ r : Fin N, Matrix (Fin (dims r)) (Fin (dims r)) ℝ}
    {C : Matrix (Fin m) (Fin m) ℝ}
    (h : ∀ r (Y : Matrix (Fin (dims r)) (Fin m) ℝ), Apart r * Y = Y * C → Y = 0)
    (Y : Matrix (Fin (sumDims dims)) (Fin m) ℝ)
    (hY : blockDiagFin Apart * Y = Y * C) : Y = 0 := by
  ext i b; obtain ⟨⟨r, a⟩, rfl⟩ := (blockFinEquiv dims).surjective i
  let Yr : Matrix (Fin (dims r)) (Fin m) ℝ := Matrix.of fun x y => Y (blockFinEquiv dims ⟨r, x⟩) y
  have hYr : Yr = 0 := h r Yr <| by
    ext x y; have hxy := congr_fun (congr_fun hY (blockFinEquiv dims ⟨r, x⟩)) y
    rw [Matrix.mul_apply, ← (blockFinEquiv dims).sum_comp, Fintype.sum_sigma,
      Finset.sum_eq_single r] at hxy
    · simpa [Yr, Matrix.mul_apply] using hxy
    · intro u _ hur; exact Finset.sum_eq_zero fun z _ => by simp [hur.symm]
    · simp
  exact congr_fun (congr_fun hYr a) b

private theorem blockDiag_intertwine_left_eq_zero {N m : ℕ} {dims : Fin N → ℕ}
    {C : Matrix (Fin m) (Fin m) ℝ}
    {Bpart : ∀ r : Fin N, Matrix (Fin (dims r)) (Fin (dims r)) ℝ}
    (h : ∀ r (Z : Matrix (Fin m) (Fin (dims r)) ℝ), C * Z = Z * Bpart r → Z = 0)
    (Z : Matrix (Fin m) (Fin (sumDims dims)) ℝ)
    (hZ : C * Z = Z * blockDiagFin Bpart) : Z = 0 := by
  ext b i; obtain ⟨⟨r, a⟩, rfl⟩ := (blockFinEquiv dims).surjective i
  let Zr : Matrix (Fin m) (Fin (dims r)) ℝ := Matrix.of fun x y => Z x (blockFinEquiv dims ⟨r, y⟩)
  have hZr : Zr = 0 := h r Zr <| by
    ext x y; have hxy := congr_fun (congr_fun hZ x) (blockFinEquiv dims ⟨r, y⟩)
    rw [eq_comm, Matrix.mul_apply, ← (blockFinEquiv dims).sum_comp, Fintype.sum_sigma,
      Finset.sum_eq_single r, eq_comm] at hxy
    · simpa [Zr, Matrix.mul_apply] using hxy
    · intro u _ hur; exact Finset.sum_eq_zero fun z _ => by simp [hur]
    · simp
  exact congr_fun (congr_fun hZr b) a

private theorem sq_intertwine_eq_zero {n₁ n₂ : ℕ}
    {B₁ : Matrix (Fin n₁) (Fin n₁) ℝ} {B₂ : Matrix (Fin n₂) (Fin n₂) ℝ} {c₁ c₂ : ℝ}
    {Y : Matrix (Fin n₁) (Fin n₂) ℝ}
    (h₁ : B₁ * B₁ = c₁ • (1 : Matrix (Fin n₁) (Fin n₁) ℝ))
    (h₂ : B₂ * B₂ = c₂ • (1 : Matrix (Fin n₂) (Fin n₂) ℝ))
    (hne : c₁ ≠ c₂) (hY : B₁ * Y = Y * B₂) : Y = 0 := by
  have hsq : c₁ • Y = c₂ • Y := by
    calc c₁ • Y = c₁ • ((1 : Matrix (Fin n₁) (Fin n₁) ℝ) * Y) := by rw [Matrix.one_mul]
      _ = (c₁ • (1 : Matrix (Fin n₁) (Fin n₁) ℝ)) * Y := (Matrix.smul_mul _ _ _).symm
      _ = B₁ * (B₁ * Y) := by rw [← h₁, Matrix.mul_assoc]
      _ = B₁ * (Y * B₂) := by rw [hY]
      _ = (B₁ * Y) * B₂ := (Matrix.mul_assoc _ _ _).symm
      _ = Y * (B₂ * B₂) := by rw [hY, Matrix.mul_assoc]
      _ = c₂ • Y := by rw [h₂, Matrix.mul_smul, Matrix.mul_one]
  ext i j; have hij := congr_fun (congr_fun hsq i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  exact (mul_eq_zero.mp (by linear_combination hij : (c₁ - c₂) * Y i j = 0)).resolve_left
    (sub_ne_zero.mpr hne)

private theorem orth_symm_intertwine_eq_zero {n₁ n₂ : ℕ}
    {B₁ : Matrix (Fin n₁) (Fin n₁) ℝ} {B₂ : Matrix (Fin n₂) (Fin n₂) ℝ} {c₁ c₂ : ℝ}
    {Y : Matrix (Fin n₁) (Fin n₂) ℝ}
    (ho₁ : B₁ᵀ * B₁ = 1) (ho₂ : B₂ * B₂ᵀ = 1)
    (hs₁ : B₁ + B₁ᵀ = c₁ • (1 : Matrix (Fin n₁) (Fin n₁) ℝ))
    (hs₂ : B₂ + B₂ᵀ = c₂ • (1 : Matrix (Fin n₂) (Fin n₂) ℝ))
    (hne : c₁ ≠ c₂) (hY : B₁ * Y = Y * B₂) : Y = 0 := by
  have hYT : B₁ᵀ * Y = Y * B₂ᵀ := by
    calc B₁ᵀ * Y = B₁ᵀ * Y * (B₂ * B₂ᵀ) := by rw [ho₂, Matrix.mul_one]
      _ = B₁ᵀ * (Y * B₂) * B₂ᵀ := by simp only [Matrix.mul_assoc]
      _ = (B₁ᵀ * B₁) * Y * B₂ᵀ := by rw [← hY]; simp only [Matrix.mul_assoc]
      _ = Y * B₂ᵀ := by rw [ho₁, Matrix.one_mul]
  have hsum : c₁ • Y = c₂ • Y := by
    calc c₁ • Y = (B₁ + B₁ᵀ) * Y := by rw [hs₁, Matrix.smul_mul, Matrix.one_mul]
      _ = Y * (B₂ + B₂ᵀ) := by rw [Matrix.add_mul, Matrix.mul_add, hY, hYT]
      _ = c₂ • Y := by rw [hs₂, Matrix.mul_smul, Matrix.mul_one]
  ext i j; have hij := congr_fun (congr_fun hsum i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  exact (mul_eq_zero.mp (by linear_combination hij : (c₁ - c₂) * Y i j = 0)).resolve_left
    (sub_ne_zero.mpr hne)

private theorem hBlockMatrix_diag_mul {m d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℝ) :
    (hBlockMatrix fun (a b : Fin m) => if a = b then X else 0) *
      (hBlockMatrix fun (a b : Fin m) => if a = b then Y else 0) =
      hBlockMatrix fun (a b : Fin m) => if a = b then X * Y else 0 := by
  rw [hBlockMatrix_mul]; congr 1; funext a b
  rw [Finset.sum_eq_single a]
  · by_cases hab : a = b <;> simp [hab]
  · intro k _ hka; simp [hka.symm]
  · simp

private theorem hBlockMatrix_diag_transpose {m d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) :
    (hBlockMatrix fun (a b : Fin m) => if a = b then X else 0)ᵀ =
      hBlockMatrix fun (a b : Fin m) => if a = b then Xᵀ else 0 := by
  rw [hBlockMatrix_transpose]; congr 1; funext a b
  by_cases hab : a = b
  · subst hab; simp
  · have hba : b ≠ a := Ne.symm hab; simp [hab, hba]

private theorem hBlockMatrix_diag_smul_one {m d : ℕ} (c : ℝ) :
    hBlockMatrix (fun (a b : Fin m) => if a = b then c • (1 : Matrix (Fin d) (Fin d) ℝ) else 0) =
      c • 1 := by
  ext p q; obtain ⟨⟨a, x⟩, rfl⟩ := (mulFinEquiv m d).surjective p
  obtain ⟨⟨b, y⟩, rfl⟩ := (mulFinEquiv m d).surjective q
  rw [← hBlockMatrix_one (α := m) (m := d) (R := ℝ)]
  simp only [hBlockMatrix_apply, Matrix.smul_apply]
  by_cases hab : a = b <;> simp [hab]

private theorem hBlockMatrix_realSkewBlock2_sq (m : ℕ) (σ : ℝ) :
    (hBlockMatrix fun (a b : Fin m) => if a = b then realSkewBlock2 σ else 0) *
      (hBlockMatrix fun (a b : Fin m) => if a = b then realSkewBlock2 σ else 0) =
      (-(σ ^ 2)) • 1 := by
  have hb : realSkewBlock2 σ * realSkewBlock2 σ = (-(σ ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [realSkewBlock2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [hBlockMatrix_diag_mul, hb, hBlockMatrix_diag_smul_one]

private theorem hBlockMatrix_realRotBlock2_props (m : ℕ) (φ : ℝ) :
    let O := hBlockMatrix fun (a b : Fin m) => if a = b then realRotBlock2 φ else 0
    Oᵀ * O = 1 ∧ O * Oᵀ = 1 ∧ O + Oᵀ = (2 * Real.cos φ) • 1 := by
  have ho1 : (realRotBlock2 φ)ᵀ * realRotBlock2 φ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [realRotBlock2, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination Real.cos_sq_add_sin_sq φ
    · ring
    · ring
    · linear_combination Real.cos_sq_add_sin_sq φ
  have ho2 : realRotBlock2 φ * (realRotBlock2 φ)ᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [realRotBlock2, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination Real.cos_sq_add_sin_sq φ
    · ring
    · ring
    · linear_combination Real.cos_sq_add_sin_sq φ
  have hs : realRotBlock2 φ + (realRotBlock2 φ)ᵀ = (2 * Real.cos φ) • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [realRotBlock2] <;> ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hBlockMatrix_diag_transpose, hBlockMatrix_diag_mul, ho1, hBlockMatrix_one]
  · rw [hBlockMatrix_diag_transpose, hBlockMatrix_diag_mul, ho2, hBlockMatrix_one]
  · rw [hBlockMatrix_diag_transpose, hBlockMatrix_add, ← hBlockMatrix_diag_smul_one]
    congr 1; funext a b; by_cases hab : a = b <;> simp [hab, hs]

private theorem realifyPermSq_conj_eq_submatrix_realifyPerm {m : ℕ}
    (A : Matrix (Fin (m * 2)) (Fin (m * 2)) ℝ) :
    (realifyPermSq m)ᵀ * A * realifyPermSq m =
      ((realifyPerm m)ᵀ * A * realifyPerm m).submatrix
        (finCongr (Nat.mul_two m)) (finCongr (Nat.mul_two m)) := by
  ext i j; simp [realifyPermSq, Matrix.mul_apply]

private theorem submatrix_mul_two_eq_iff {m : ℕ}
    (X Y : Matrix (Fin (m + m)) (Fin (m + m)) ℝ) :
    X.submatrix (finCongr (Nat.mul_two m)) (finCongr (Nat.mul_two m)) =
      Y.submatrix (finCongr (Nat.mul_two m)) (finCongr (Nat.mul_two m)) ↔ X = Y :=
  ⟨fun h => by
    ext i j; simpa using congr_fun (congr_fun h ((finCongr (Nat.mul_two m)).symm i))
      ((finCongr (Nat.mul_two m)).symm j),
   fun h => h ▸ rfl⟩

private def realifyOrthHom (m : ℕ) :
    Matrix.unitaryGroup (Fin m) ℂ →* Matrix.orthogonalGroup (Fin (m * 2)) ℝ where
  toFun U := ⟨(realifyMatrix U.1).submatrix (finCongr (Nat.mul_two m)) (finCongr (Nat.mul_two m)),
    by rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
      (Matrix.mem_orthogonalGroup_iff _ _).mp ((realifyMatrix_mem_orthogonalGroup_iff U.1).mpr U.2),
      Matrix.submatrix_one_equiv]⟩
  map_one' := Subtype.ext <| by
    change (realifyMatrix 1).submatrix _ _ = 1
    rw [realifyMatrix_one, Matrix.submatrix_one_equiv]
  map_mul' U₁ U₂ := Subtype.ext <| by
    simp only [Submonoid.coe_mul, realifyMatrix_mul, Matrix.submatrix_mul_equiv]

private theorem realifyOrthHom_injective (m : ℕ) : Function.Injective (realifyOrthHom m) := by
  intro U₁ U₂ h; apply Subtype.ext; apply realifyMatrix_injective m
  exact (submatrix_mul_two_eq_iff _ _).mp (congrArg Subtype.val h)

private def directSumOrthHom (n₁ n₂ : ℕ) :
    Matrix.orthogonalGroup (Fin n₁) ℝ × Matrix.orthogonalGroup (Fin n₂) ℝ →*
      Matrix.orthogonalGroup (Fin (n₁ + n₂)) ℝ where
  toFun x := ⟨directSumFin x.1.1 x.2.1,
    (directSumFin_mem_orthogonalGroup_iff _ _).mpr ⟨x.1.2, x.2.2⟩⟩
  map_one' := Subtype.ext <| directSumFin_one n₁ n₂
  map_mul' _ _ := Subtype.ext <| (directSumFin_mul _ _ _ _).symm

private theorem directSumOrthHom_injective (n₁ n₂ : ℕ) :
    Function.Injective (directSumOrthHom n₁ n₂) := by
  rintro ⟨A₁, B₁⟩ ⟨A₂, B₂⟩ h
  rcases directSumFin_inj (congrArg Subtype.val h) with ⟨hA, hB⟩
  exact Prod.ext (Subtype.ext hA) (Subtype.ext hB)

private def blockDiagOrthHom {N : ℕ} (d : Fin N → ℕ) :
    (∀ j : Fin N, Matrix.orthogonalGroup (Fin (d j)) ℝ) →*
      Matrix.orthogonalGroup (Fin (sumDims d)) ℝ where
  toFun f := ⟨blockDiagFin fun j => (f j).1,
    (blockDiagFin_mem_real_orthogonalGroup_iff _).mpr fun j => (f j).2⟩
  map_one' := Subtype.ext <| blockDiagFin_one
  map_mul' _ _ := Subtype.ext <| (blockDiagFin_mul _ _).symm

private theorem blockDiagOrthHom_injective {N : ℕ} (d : Fin N → ℕ) :
    Function.Injective (blockDiagOrthHom d) := by
  intro f g h; funext j; apply Subtype.ext
  have hm := congrArg Subtype.val h
  dsimp only [blockDiagOrthHom, MonoidHom.coe_mk, OneHom.coe_mk] at hm
  rw [blockDiagFin_eq_blockMatrixFin, blockDiagFin_eq_blockMatrixFin] at hm
  simpa using blockMatrixFin_ext hm j j

private theorem realifyPermSq_conj_realify_mem_isotropy {m : ℕ} (c : ℝ) {s : ℝ} (hs : s ≠ 0)
    {U : Matrix (Fin m) (Fin m) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) :
    let B := hBlockMatrix fun (a b : Fin m) => if a = b then Matrix.of ![![c, s], ![-s, c]] else 0
    let Qj := realifyPermSq m *
      (realifyMatrix U).submatrix (finCongr (Nat.mul_two m)) (finCongr (Nat.mul_two m)) *
      (realifyPermSq m)ᵀ
    B * Qj = Qj * B := by
  let P : Matrix.orthogonalGroup (Fin (m * 2)) ℝ :=
    ⟨realifyPermSq m, realifyPermSq_mem_orthogonalGroup m⟩
  let Qorth : Matrix.orthogonalGroup (Fin (m * 2)) ℝ := P * realifyOrthHom m ⟨U, hU⟩ * P⁻¹
  have hQ_coe : (Qorth : Matrix _ _ ℝ) = realifyPermSq m *
      (realifyMatrix U).submatrix (finCongr (Nat.mul_two m)) (finCongr (Nat.mul_two m)) *
      (realifyPermSq m)ᵀ := by
    simp only [Qorth, Submonoid.coe_mul, coe_inv_orthogonalGroup]; rfl
  have hiso : Qorth ∈ realIsotropySubgroup
      (hBlockMatrix fun (a b : Fin m) => if a = b then Matrix.of ![![c, s], ![-s, c]] else 0) := by
    rw [mem_realIsotropySubgroup_block2_iff c hs]
    refine ⟨U, hU, ?_⟩
    rw [← submatrix_mul_two_eq_iff, ← realifyPermSq_conj_eq_submatrix_realifyPerm, hQ_coe]
    exact transpose_mul_conj_cancel
      ((Matrix.mem_orthogonalGroup_iff' _ _).mp (realifyPermSq_mem_orthogonalGroup m)) _
  rw [realIsotropySubgroup_eq_isotropySubgroup, mem_isotropySubgroup_iff_commute, hQ_coe] at hiso
  exact hiso

private noncomputable def isotropyMulEquivOfConj {n : ℕ} {G : Type*} [Group G]
    (A : Matrix (Fin n) (Fin n) ℝ) (P : Matrix.orthogonalGroup (Fin n) ℝ)
    (embD : G →* Matrix.orthogonalGroup (Fin n) ℝ) (hinj : Function.Injective embD)
    (hiff : ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ, Q ∈ realIsotropySubgroup A ↔
      ∃ g : G, (P : Matrix (Fin n) (Fin n) ℝ)ᵀ * (Q : Matrix (Fin n) (Fin n) ℝ) *
        (P : Matrix (Fin n) (Fin n) ℝ) = (embD g).1) :
    realIsotropySubgroup A ≃* G := by
  have hP1 := (Matrix.mem_orthogonalGroup_iff _ _).mp P.2
  have hP2 := (Matrix.mem_orthogonalGroup_iff' _ _).mp P.2
  let phi : G →* Matrix.orthogonalGroup (Fin n) ℝ := (MulAut.conj P).toMonoidHom.comp embD
  have hphi_mem : ∀ g : G, phi g ∈ realIsotropySubgroup A := fun g =>
    (hiff (phi g)).mpr ⟨g, by
      simp only [phi, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        Submonoid.coe_mul, coe_inv_orthogonalGroup]
      exact transpose_mul_conj_cancel hP2 _⟩
  refine (MulEquiv.ofBijective (phi.codRestrict (realIsotropySubgroup A) hphi_mem) ⟨?_, ?_⟩).symm
  · intro g₁ g₂ h
    exact ((MulAut.conj P).injective.comp hinj) (congrArg Subtype.val h)
  · rintro ⟨Q, hQ⟩
    rcases (hiff Q).mp hQ with ⟨g, hconj⟩
    refine ⟨g, Subtype.ext <| Subtype.ext ?_⟩
    simp only [MonoidHom.codRestrict_apply, phi, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply, Submonoid.coe_mul, coe_inv_orthogonalGroup]
    change (P : Matrix _ _ ℝ) * (embD g).1 * (P : Matrix _ _ ℝ)ᵀ = (Q : Matrix _ _ ℝ)
    rw [← hconj]; exact mul_conj_cancel hP1 _

/-- Real skew-symmetric normal form `𝒦 = (⨁_j ⨁_{k=1}^{m_j} [[0, σ_j], [-σ_j, 0]]) ⊕ 0_M` in
Corollary 2.7(1). -/
def realSkewNormalForm {N : ℕ} (m : Fin N → ℕ) (σ : Fin N → ℝ) (M : ℕ) :
    Matrix (Fin (sumDims (fun j => m j * 2) + M)) (Fin (sumDims (fun j => m j * 2) + M)) ℝ :=
  directSumFin
    (blockDiagFin fun j =>
      hBlockMatrix fun (a b : Fin (m j)) => if a = b then realSkewBlock2 (σ j) else 0)
    (0 : Matrix (Fin M) (Fin M) ℝ)

/-- Canonical real orthogonal permutation matrix `(⨁_j Ω_{2,m_j}) ⊕ I_M` for Corollary 2.7(1). -/
def realSkewPerm {N : ℕ} (m : Fin N → ℕ) (M : ℕ) :
    Matrix.orthogonalGroup (Fin (sumDims (fun j => m j * 2) + M)) ℝ :=
  directSumOrthHom _ M
    (blockDiagOrthHom (fun j => m j * 2)
      (fun j => ⟨realifyPermSq (m j), realifyPermSq_mem_orthogonalGroup (m j)⟩), 1)

/-- Corollary 2.7(1): real orthogonal permutation conjugation of
`realIsotropySubgroup (realSkewNormalForm m σ M)` under `σ_j ≠ 0` and `σ_i ≠ ±σ_j` (`i ≠ j`). -/
theorem cor_stabr_skew {N : ℕ} {m : Fin N → ℕ} {σ : Fin N → ℝ} {M : ℕ}
    (hσ_ne : ∀ j : Fin N, σ j ≠ 0)
    (hσ_dist : ∀ ⦃i j : Fin N⦄, i ≠ j → σ i ≠ σ j ∧ σ i ≠ -σ j)
    (Q : Matrix.orthogonalGroup (Fin (sumDims (fun j => m j * 2) + M)) ℝ) :
    Q ∈ realIsotropySubgroup (realSkewNormalForm m σ M) ↔
      ∃ (U : ∀ j : Fin N, Matrix (Fin (m j)) (Fin (m j)) ℂ) (Q₀ : Matrix (Fin M) (Fin M) ℝ),
        (∀ j, U j ∈ Matrix.unitaryGroup (Fin (m j)) ℂ) ∧
          Q₀ ∈ Matrix.orthogonalGroup (Fin M) ℝ ∧
          (realSkewPerm m M : Matrix _ _ ℝ)ᵀ * (Q : Matrix _ _ ℝ) *
            (realSkewPerm m M : Matrix _ _ ℝ) =
            directSumFin
              (blockDiagFin fun j =>
                (realifyMatrix (U j)).submatrix
                  (finCongr (Nat.mul_two (m j))) (finCongr (Nat.mul_two (m j))))
              Q₀ := by
  rw [realIsotropySubgroup_eq_isotropySubgroup, mem_isotropySubgroup_iff_commute]
  constructor
  · intro hcomm
    rw [realSkewNormalForm] at hcomm
    obtain ⟨A₁₁, Q₀, hQ_ds, h11, _⟩ := directSum_decouple
      (blockDiag_intertwine_right_eq_zero (dims := fun j => m j * 2) fun r _ hY =>
        sq_intertwine_eq_zero (hBlockMatrix_realSkewBlock2_sq (m r) (σ r))
          (by simp : (0 : Matrix (Fin M) (Fin M) ℝ) * 0 = (0 : ℝ) • 1)
          (neg_ne_zero.mpr (pow_ne_zero 2 (hσ_ne r))) hY)
      (blockDiag_intertwine_left_eq_zero (dims := fun j => m j * 2) fun r _ hZ =>
        sq_intertwine_eq_zero (by simp : (0 : Matrix (Fin M) (Fin M) ℝ) * 0 = (0 : ℝ) • 1)
          (hBlockMatrix_realSkewBlock2_sq (m r) (σ r))
          (neg_ne_zero.mpr (pow_ne_zero 2 (hσ_ne r))).symm hZ)
      (Q : Matrix _ _ ℝ) hcomm
    let Qblk := fun r s : Fin N => Matrix.of fun a b =>
      A₁₁ (blockFinEquiv (fun j => m j * 2) ⟨r, a⟩) (blockFinEquiv (fun j => m j * 2) ⟨s, b⟩)
    have hA₁₁ : A₁₁ = blockMatrixFin Qblk := eq_blockMatrixFin_extract A₁₁
    rw [hA₁₁, blockDiagFin_mul_blockMatrixFin, blockMatrixFin_mul_blockDiagFin] at h11
    have hA₁₁_diag : A₁₁ = blockDiagFin (fun j => Qblk j j) := by
      rw [hA₁₁, blockDiagFin_eq_blockMatrixFin]; congr 1; funext r s
      by_cases hrs : r = s
      · subst hrs; simp
      · simp only [hrs, ↓reduceDIte]
        exact sq_intertwine_eq_zero (hBlockMatrix_realSkewBlock2_sq (m r) (σ r))
          (hBlockMatrix_realSkewBlock2_sq (m s) (σ s)) (fun heq => by
            rcases hσ_dist hrs with ⟨h1, h2⟩
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp (neg_inj.mp heq) with h | h <;> contradiction)
          (blockMatrixFin_ext h11 r s)
    rcases (directSumFin_mem_orthogonalGroup_iff A₁₁ Q₀).mp (hQ_ds ▸ Q.2) with ⟨hA₁₁_orth, hQ₀⟩
    have hQj_orth := (blockDiagFin_mem_real_orthogonalGroup_iff _).mp (hA₁₁_diag ▸ hA₁₁_orth)
    have hUj : ∀ j : Fin N, ∃ U ∈ Matrix.unitaryGroup (Fin (m j)) ℂ,
        (realifyPerm (m j))ᵀ * Qblk j j * realifyPerm (m j) = realifyMatrix U := fun j =>
      (mem_realIsotropySubgroup_skewSingle_iff (hσ_ne j) ⟨Qblk j j, hQj_orth j⟩).mp <| by
        rw [realIsotropySubgroup_eq_isotropySubgroup, mem_isotropySubgroup_iff_commute]
        exact blockMatrixFin_ext h11 j j
    choose U hU_unit hU_eq using hUj
    refine ⟨U, Q₀, hU_unit, hQ₀, ?_⟩
    rw [realSkewPerm, hQ_ds, hA₁₁_diag]; dsimp only [directSumOrthHom, blockDiagOrthHom,
      MonoidHom.coe_mk, OneHom.coe_mk, Submonoid.coe_one]
    rw [directSumFin_transpose, directSumFin_mul, directSumFin_mul, Matrix.transpose_one,
      Matrix.one_mul, Matrix.mul_one, blockDiagFin_transpose, blockDiagFin_mul, blockDiagFin_mul]
    congr 1; congr 1; funext j; rw [realifyPermSq_conj_eq_submatrix_realifyPerm, hU_eq j]
  · rintro ⟨U, Q₀, hU, _, hconj⟩
    have hP1 := (Matrix.mem_orthogonalGroup_iff _ _).mp (realSkewPerm m M).2
    have hQ_eq := (mul_conj_cancel hP1 (Q : Matrix _ _ ℝ)).symm.trans (by rw [hconj])
    rw [hQ_eq, realSkewPerm, realSkewNormalForm]; dsimp only [directSumOrthHom, blockDiagOrthHom,
      MonoidHom.coe_mk, OneHom.coe_mk, Submonoid.coe_one]
    simp only [directSumFin_transpose, directSumFin_mul, Matrix.transpose_one, Matrix.one_mul,
      Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, blockDiagFin_transpose, blockDiagFin_mul]
    congr 1; congr 1; funext j
    exact realifyPermSq_conj_realify_mem_isotropy 0 (hσ_ne j) (hU j)

/-- Corollary 2.7(1) (`\label{stabr}`, group isomorphism):
`Σ_𝒦 ∩ O_n(ℝ) ≃* (∏_j U(m_j)) × O_M(ℝ)` under `σ_j ≠ 0` and `σ_i ≠ ±σ_j` (`i ≠ j`). -/
noncomputable def cor_stabr_skew_mulEquiv {N : ℕ} (m : Fin N → ℕ) (σ : Fin N → ℝ) (M : ℕ)
    (hσ_ne : ∀ j : Fin N, σ j ≠ 0)
    (hσ_dist : ∀ ⦃i j : Fin N⦄, i ≠ j → σ i ≠ σ j ∧ σ i ≠ -σ j) :
    realIsotropySubgroup (realSkewNormalForm m σ M) ≃*
      ((∀ j : Fin N, Matrix.unitaryGroup (Fin (m j)) ℂ) × Matrix.orthogonalGroup (Fin M) ℝ) :=
  isotropyMulEquivOfConj (realSkewNormalForm m σ M) (realSkewPerm m M)
    { toFun := fun x => directSumOrthHom _ M
        (blockDiagOrthHom (fun j => m j * 2) (fun j => realifyOrthHom (m j) (x.1 j)), x.2)
      map_one' := Subtype.ext <| by
        change directSumFin (blockDiagFin fun j => (realifyMatrix 1).submatrix _ _) 1 = 1
        simp only [realifyMatrix_one, Matrix.submatrix_one_equiv, blockDiagFin_one,
          directSumFin_one]
      map_mul' := fun x y => Subtype.ext <| by
        change directSumFin (blockDiagFin fun j =>
          (realifyMatrix ((x.1 j).1 * (y.1 j).1)).submatrix _ _) (x.2.1 * y.2.1) =
          directSumFin (blockDiagFin fun j => (realifyMatrix (x.1 j).1).submatrix _ _) x.2.1 *
          directSumFin (blockDiagFin fun j => (realifyMatrix (y.1 j).1).submatrix _ _) y.2.1
        simp only [realifyMatrix_mul, Matrix.submatrix_mul_equiv, blockDiagFin_mul,
          directSumFin_mul] }
    (fun ⟨U₁, Q₀₁⟩ ⟨U₂, Q₀₂⟩ h => by
      rcases Prod.mk.inj (directSumOrthHom_injective _ M h) with ⟨hbd, hQ₀⟩
      exact Prod.ext (funext fun j => realifyOrthHom_injective (m j)
        (congr_fun (blockDiagOrthHom_injective _ hbd) j)) hQ₀)
    fun Q => (cor_stabr_skew hσ_ne hσ_dist Q).trans
      ⟨fun ⟨U, Q₀, hU, hQ₀, hc⟩ => ⟨(fun j => ⟨U j, hU j⟩, ⟨Q₀, hQ₀⟩), hc⟩,
       fun ⟨⟨U, Q₀⟩, hc⟩ => ⟨fun j => (U j).1, Q₀.1, fun j => (U j).2, Q₀.2, hc⟩⟩

/-- Real orthogonal normal form `𝒪 = (⨁_j ⨁_{k=1}^{m_j} R(φ_j)) ⊕ I_{M₁} ⊕ (-I_{M₂})` in
Corollary 2.7(2). -/
noncomputable def realOrthNormalForm {N : ℕ} (m : Fin N → ℕ) (φ : Fin N → ℝ) (M₁ M₂ : ℕ) :
    Matrix (Fin (sumDims (fun j => m j * 2) + M₁ + M₂))
      (Fin (sumDims (fun j => m j * 2) + M₁ + M₂)) ℝ :=
  directSumFin
    (directSumFin
      (blockDiagFin fun j =>
        hBlockMatrix fun (a b : Fin (m j)) => if a = b then realRotBlock2 (φ j) else 0)
      (1 : Matrix (Fin M₁) (Fin M₁) ℝ))
    (-(1 : Matrix (Fin M₂) (Fin M₂) ℝ))

/-- Canonical real orthogonal permutation matrix `(⨁_j Ω_{2,m_j}) ⊕ I_{M₁} ⊕ I_{M₂}` for
Corollary 2.7(2). -/
def realOrthPerm {N : ℕ} (m : Fin N → ℕ) (M₁ M₂ : ℕ) :
    Matrix.orthogonalGroup (Fin (sumDims (fun j => m j * 2) + M₁ + M₂)) ℝ :=
  directSumOrthHom _ M₂ (realSkewPerm m M₁, 1)

private theorem two_cos_ne_pm_two {φ : ℝ} (hφ : ∀ k : ℤ, φ ≠ k * Real.pi) :
    2 * Real.cos φ ≠ 2 ∧ 2 * Real.cos φ ≠ -2 := by
  have hsin : Real.sin φ ≠ 0 := fun hs => by
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs; exact hφ k hk.symm
  have hsq := Real.cos_sq_add_sin_sq φ
  refine ⟨fun h1 => hsin ?_, fun h2 => hsin ?_⟩
  · have : Real.cos φ = 1 := by linarith
    exact sq_eq_zero_iff.mp (by nlinarith)
  · have : Real.cos φ = -1 := by linarith
    exact sq_eq_zero_iff.mp (by nlinarith)

/-- Corollary 2.7(2): real orthogonal permutation conjugation of
`realIsotropySubgroup (realOrthNormalForm m φ M₁ M₂)` under `φ_j ∉ π ℤ` and `cos φ_i ≠ cos φ_j`
(`i ≠ j`). -/
theorem cor_stabr_orth {N : ℕ} {m : Fin N → ℕ} {φ : Fin N → ℝ} {M₁ M₂ : ℕ}
    (hφ_nontriv : ∀ (j : Fin N) (k : ℤ), φ j ≠ k * Real.pi)
    (hφ_dist : ∀ ⦃i j : Fin N⦄, i ≠ j → Real.cos (φ i) ≠ Real.cos (φ j))
    (Q : Matrix.orthogonalGroup (Fin (sumDims (fun j => m j * 2) + M₁ + M₂)) ℝ) :
    Q ∈ realIsotropySubgroup (realOrthNormalForm m φ M₁ M₂) ↔
      ∃ (U : ∀ j : Fin N, Matrix (Fin (m j)) (Fin (m j)) ℂ)
        (Q₁ : Matrix (Fin M₁) (Fin M₁) ℝ) (Q₂ : Matrix (Fin M₂) (Fin M₂) ℝ),
        (∀ j, U j ∈ Matrix.unitaryGroup (Fin (m j)) ℂ) ∧
          Q₁ ∈ Matrix.orthogonalGroup (Fin M₁) ℝ ∧
          Q₂ ∈ Matrix.orthogonalGroup (Fin M₂) ℝ ∧
          (realOrthPerm m M₁ M₂ : Matrix _ _ ℝ)ᵀ * (Q : Matrix _ _ ℝ) *
            (realOrthPerm m M₁ M₂ : Matrix _ _ ℝ) =
            directSumFin
              (directSumFin
                (blockDiagFin fun j =>
                  (realifyMatrix (U j)).submatrix
                    (finCongr (Nat.mul_two (m j))) (finCongr (Nat.mul_two (m j))))
                Q₁)
              Q₂ := by
  have hOp := fun j => hBlockMatrix_realRotBlock2_props (m j) (φ j)
  have h1_sum : ∀ d : ℕ, (1 : Matrix (Fin d) (Fin d) ℝ) + 1ᵀ = (2 : ℝ) • 1 := fun d => by
    rw [Matrix.transpose_one, ← two_smul ℝ (1 : Matrix (Fin d) (Fin d) ℝ)]
  have hn1_sum : ∀ d : ℕ, (-1 : Matrix (Fin d) (Fin d) ℝ) + (-1)ᵀ = (-2 : ℝ) • 1 := fun d => by
    rw [Matrix.transpose_neg, Matrix.transpose_one]
    ext u v; by_cases h : u = v; · subst h; norm_num
    · simp [h]
  rw [realIsotropySubgroup_eq_isotropySubgroup, mem_isotropySubgroup_iff_commute]
  constructor
  · intro hcomm
    rw [realOrthNormalForm] at hcomm
    obtain ⟨Qtop, Q₂, hQ_s1, hcomm_top, _⟩ := directSum_decouple
      (directSum_intertwine_right_eq_zero
        (blockDiag_intertwine_right_eq_zero (dims := fun j => m j * 2) fun r _ hY =>
          orth_symm_intertwine_eq_zero (hOp r).1 (by simp) (hOp r).2.2 (hn1_sum M₂)
            (two_cos_ne_pm_two (hφ_nontriv r)).2 hY)
        (fun _ hY => orth_symm_intertwine_eq_zero (by simp) (by simp) (h1_sum M₁) (hn1_sum M₂)
          (by norm_num) hY))
      (directSum_intertwine_left_eq_zero
        (blockDiag_intertwine_left_eq_zero (dims := fun j => m j * 2) fun r _ hZ =>
          orth_symm_intertwine_eq_zero (by simp) (hOp r).2.1 (hn1_sum M₂) (hOp r).2.2
            (two_cos_ne_pm_two (hφ_nontriv r)).2.symm hZ)
        (fun _ hZ => orth_symm_intertwine_eq_zero (by simp) (by simp) (hn1_sum M₂) (h1_sum M₁)
          (by norm_num) hZ))
      (Q : Matrix _ _ ℝ) hcomm
    obtain ⟨A₁₁, Q₁, hQ_s2, h11, _⟩ := directSum_decouple
      (blockDiag_intertwine_right_eq_zero (dims := fun j => m j * 2) fun r _ hY =>
        orth_symm_intertwine_eq_zero (hOp r).1 (by simp) (hOp r).2.2 (h1_sum M₁)
          (two_cos_ne_pm_two (hφ_nontriv r)).1 hY)
      (blockDiag_intertwine_left_eq_zero (dims := fun j => m j * 2) fun r _ hZ =>
        orth_symm_intertwine_eq_zero (by simp) (hOp r).2.1 (h1_sum M₁) (hOp r).2.2
          (two_cos_ne_pm_two (hφ_nontriv r)).1.symm hZ)
      Qtop hcomm_top
    let Qblk := fun r s : Fin N => Matrix.of fun a b =>
      A₁₁ (blockFinEquiv (fun j => m j * 2) ⟨r, a⟩) (blockFinEquiv (fun j => m j * 2) ⟨s, b⟩)
    have hA₁₁ : A₁₁ = blockMatrixFin Qblk := eq_blockMatrixFin_extract A₁₁
    rw [hA₁₁, blockDiagFin_mul_blockMatrixFin, blockMatrixFin_mul_blockDiagFin] at h11
    have hA₁₁_diag : A₁₁ = blockDiagFin (fun j => Qblk j j) := by
      rw [hA₁₁, blockDiagFin_eq_blockMatrixFin]; congr 1; funext r s
      by_cases hrs : r = s
      · subst hrs; simp
      · simp only [hrs, ↓reduceDIte]
        exact orth_symm_intertwine_eq_zero (hOp r).1 (hOp s).2.1 (hOp r).2.2 (hOp s).2.2
          (fun heq => hφ_dist hrs (by linarith)) (blockMatrixFin_ext h11 r s)
    rcases (directSumFin_mem_orthogonalGroup_iff Qtop Q₂).mp (hQ_s1 ▸ Q.2) with ⟨htop_orth, hQ₂⟩
    rcases (directSumFin_mem_orthogonalGroup_iff A₁₁ Q₁).mp (hQ_s2 ▸ htop_orth)
      with ⟨hA₁₁_orth, hQ₁⟩
    have hQj_orth := (blockDiagFin_mem_real_orthogonalGroup_iff _).mp (hA₁₁_diag ▸ hA₁₁_orth)
    have hUj : ∀ j : Fin N, ∃ U ∈ Matrix.unitaryGroup (Fin (m j)) ℂ,
        (realifyPerm (m j))ᵀ * Qblk j j * realifyPerm (m j) = realifyMatrix U := fun j =>
      (mem_realIsotropySubgroup_orthSingle_iff (hφ_nontriv j) ⟨Qblk j j, hQj_orth j⟩).mp <| by
        rw [realIsotropySubgroup_eq_isotropySubgroup, mem_isotropySubgroup_iff_commute]
        exact blockMatrixFin_ext h11 j j
    choose U hU_unit hU_eq using hUj
    refine ⟨U, Q₁, Q₂, hU_unit, hQ₁, hQ₂, ?_⟩
    rw [realOrthPerm, realSkewPerm, hQ_s1, hQ_s2, hA₁₁_diag]
    dsimp only [directSumOrthHom, blockDiagOrthHom, MonoidHom.coe_mk, OneHom.coe_mk,
      Submonoid.coe_one]
    simp only [directSumFin_transpose, directSumFin_mul, Matrix.transpose_one, Matrix.one_mul,
      Matrix.mul_one, blockDiagFin_transpose, blockDiagFin_mul]
    congr 1; congr 1; congr 1; funext j
    rw [realifyPermSq_conj_eq_submatrix_realifyPerm, hU_eq j]
  · rintro ⟨U, Q₁, Q₂, hU, _, _, hconj⟩
    have hP1 := (Matrix.mem_orthogonalGroup_iff _ _).mp (realOrthPerm m M₁ M₂).2
    have hQ_eq := (mul_conj_cancel hP1 (Q : Matrix _ _ ℝ)).symm.trans (by rw [hconj])
    rw [hQ_eq, realOrthPerm, realSkewPerm, realOrthNormalForm]
    dsimp only [directSumOrthHom, blockDiagOrthHom, MonoidHom.coe_mk, OneHom.coe_mk,
      Submonoid.coe_one]
    simp only [directSumFin_transpose, directSumFin_mul, Matrix.transpose_one, Matrix.one_mul,
      Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, blockDiagFin_transpose, blockDiagFin_mul]
    congr 1; congr 1; congr 1; funext j
    have hsin : Real.sin (φ j) ≠ 0 := fun hs => by
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs; exact hφ_nontriv j k hk.symm
    exact realifyPermSq_conj_realify_mem_isotropy (Real.cos (φ j)) hsin (hU j)

/-- Corollary 2.7(2) (`\label{stabr}`, group isomorphism):
`Σ_𝒪 ∩ O_n(ℝ) ≃* (∏_j U(m_j)) × O_{M₁}(ℝ) × O_{M₂}(ℝ)` under `φ_j ∉ π ℤ` and
`cos φ_i ≠ cos φ_j` (`i ≠ j`). -/
noncomputable def cor_stabr_orth_mulEquiv {N : ℕ} (m : Fin N → ℕ) (φ : Fin N → ℝ) (M₁ M₂ : ℕ)
    (hφ_nontriv : ∀ (j : Fin N) (k : ℤ), φ j ≠ k * Real.pi)
    (hφ_dist : ∀ ⦃i j : Fin N⦄, i ≠ j → Real.cos (φ i) ≠ Real.cos (φ j)) :
    realIsotropySubgroup (realOrthNormalForm m φ M₁ M₂) ≃*
      ((∀ j : Fin N, Matrix.unitaryGroup (Fin (m j)) ℂ) ×
        Matrix.orthogonalGroup (Fin M₁) ℝ × Matrix.orthogonalGroup (Fin M₂) ℝ) :=
  isotropyMulEquivOfConj (realOrthNormalForm m φ M₁ M₂) (realOrthPerm m M₁ M₂)
    { toFun := fun x => directSumOrthHom _ M₂
        (directSumOrthHom _ M₁
          (blockDiagOrthHom (fun j => m j * 2) (fun j => realifyOrthHom (m j) (x.1 j)), x.2.1),
         x.2.2)
      map_one' := Subtype.ext <| by
        change directSumFin (directSumFin (blockDiagFin fun j =>
          (realifyMatrix 1).submatrix _ _) 1) 1 = 1
        simp only [realifyMatrix_one, Matrix.submatrix_one_equiv, blockDiagFin_one,
          directSumFin_one]
      map_mul' := fun x y => Subtype.ext <| by
        change directSumFin (directSumFin (blockDiagFin fun j =>
          (realifyMatrix ((x.1 j).1 * (y.1 j).1)).submatrix _ _) (x.2.1.1 * y.2.1.1))
          (x.2.2.1 * y.2.2.1) =
          directSumFin (directSumFin (blockDiagFin fun j =>
            (realifyMatrix (x.1 j).1).submatrix _ _) x.2.1.1) x.2.2.1 *
          directSumFin (directSumFin (blockDiagFin fun j =>
            (realifyMatrix (y.1 j).1).submatrix _ _) y.2.1.1) y.2.2.1
        simp only [realifyMatrix_mul, Matrix.submatrix_mul_equiv, blockDiagFin_mul,
          directSumFin_mul] }
    (fun ⟨U₁, Q₁₁, Q₂₁⟩ ⟨U₂, Q₁₂, Q₂₂⟩ h => by
      rcases Prod.mk.inj (directSumOrthHom_injective _ M₂ h) with ⟨htop, hQ₂⟩
      rcases Prod.mk.inj (directSumOrthHom_injective _ M₁ htop) with ⟨hbd, hQ₁⟩
      exact Prod.ext (funext fun j => realifyOrthHom_injective (m j)
        (congr_fun (blockDiagOrthHom_injective _ hbd) j)) (Prod.ext hQ₁ hQ₂))
    fun Q => (cor_stabr_orth hφ_nontriv hφ_dist Q).trans
      ⟨fun ⟨U, Q₁, Q₂, hU, hQ₁, hQ₂, hc⟩ => ⟨(fun j => ⟨U j, hU j⟩, ⟨Q₁, hQ₁⟩, ⟨Q₂, hQ₂⟩), hc⟩,
       fun ⟨⟨U, Q₁, Q₂⟩, hc⟩ => ⟨fun j => (U j).1, Q₁.1, Q₂.1, fun j => (U j).2, Q₁.2, Q₂.2, hc⟩⟩

/-! ### 3. Genuine-carrier counterexamples for `README.md` (`## Formalization Notes`) -/

/-- Counterexample for `README.md` (`## Formalization Notes`, Theorem 2.5(1) `\label{stabw1}`):
`z = i π` satisfies `z ∉ π ℤ`, yet `exp(K_1(i π)) = -1`, so `diag(1, -1)` lies in
`Σ_{exp(K_1(i π))}` but not in `Σ_{K_1(i π)}`. -/
theorem errata_counterexample_thm_stabw1_imag_pi :
    let z : ℂ := Complex.I * Real.pi
    (∀ k : ℤ, z ≠ (k : ℂ) * Real.pi) ∧
      NormedSpace.exp (skewCanonicalPair 1 z) = -1 ∧
      (∃ D : Matrix.orthogonalGroup (Fin (2 * 1)) ℂ,
        (D : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ) = Matrix.diagonal ![1, -1] ∧
          D ∈ isotropySubgroup (NormedSpace.exp (skewCanonicalPair 1 z)) ∧
          D ∉ isotropySubgroup (skewCanonicalPair 1 z)) ∧
      isotropySubgroup (skewCanonicalPair 1 z) ≠
        isotropySubgroup (NormedSpace.exp (skewCanonicalPair 1 z)) := by
  dsimp only
  set z : ℂ := Complex.I * Real.pi
  have hz_not_pi : ∀ k : ℤ, z ≠ (k : ℂ) * Real.pi := fun k hk => by
    have him := congr_arg Complex.im hk; simp [z, Real.pi_ne_zero] at him
  have hexp_K : NormedSpace.exp (skewCanonicalPair 1 z) = -1 := by
    have hexp_z : Complex.exp z = -1 := by
      rw [show z = (Real.pi : ℂ) * Complex.I by dsimp [z]; ring, Complex.exp_pi_mul_I]
    have hexp_nz : Complex.exp (-z) = -1 := by rw [Complex.exp_neg, hexp_z, inv_neg, inv_one]
    have hj0 : NormedSpace.exp (jordanBlock 1 0) = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [exp_jordanBlock_zero_apply]
    have hjz : NormedSpace.exp (jordanBlock 1 z) = -1 := by
      rw [exp_jordanBlock_eq, hexp_z, hj0, neg_one_smul]
    have hjnz : NormedSpace.exp (jordanBlock 1 (-z)) = -1 := by
      rw [exp_jordanBlock_eq, hexp_nz, hj0, neg_one_smul]
    have hfb : (Matrix.fromBlocks (-1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 (-1)).submatrix
        (twoMulFinEquiv 1).symm (twoMulFinEquiv 1).symm = -1 := by
      have h1 : Matrix.fromBlocks (-1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0
          (-1 : Matrix (Fin 1) (Fin 1) ℂ) = -1 := by
        ext p q; rcases p with i | i <;> rcases q with j | j <;>
          simp [Matrix.one_apply (n := Fin 1), Matrix.one_apply (n := Fin 1 ⊕ Fin 1)]
      rw [h1]; ext i j; by_cases hij : i = j <;> simp [hij]
    rw [← sylvesterS_even_conj_exp_jordanPair 1 z, hjz, hjnz, hfb, Matrix.mul_neg, Matrix.mul_one,
      Matrix.neg_mul, Matrix.nonsing_inv_mul _ (isUnit_det_sylvesterS _)]
  have hD_orth : (Matrix.diagonal ![(1 : ℂ), -1] : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ) ∈
      Matrix.orthogonalGroup (Fin (2 * 1)) ℂ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  let D : Matrix.orthogonalGroup (Fin (2 * 1)) ℂ := ⟨Matrix.diagonal ![1, -1], hD_orth⟩
  have hD_in : D ∈ isotropySubgroup (NormedSpace.exp (skewCanonicalPair 1 z)) := by
    rw [hexp_K, mem_isotropySubgroup_iff_commute]; simp
  have hD_not : D ∉ isotropySubgroup (skewCanonicalPair 1 z) := fun hmem => by
    have hz0 : z ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hSO := (mem_isotropySubgroup_skewCanonicalPair_one_iff hz0 D).mp hmem
    rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff] at hSO
    have h01 : (1 : ℂ) = -1 := hSO.1; norm_num at h01
  exact ⟨hz_not_pi, hexp_K, ⟨D, rfl, hD_in, hD_not⟩, fun heq => hD_not (heq ▸ hD_in)⟩

private def errataJ4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]

private def errataG4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, -1, 0, 0]

private def errataH4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]

private theorem errata_four_noncomm :
    errataG4 ∈ Matrix.orthogonalGroup (Fin 4) ℝ ∧
      errataH4 ∈ Matrix.orthogonalGroup (Fin 4) ℝ ∧
      errataJ4 * errataG4 = errataG4 * errataJ4 ∧
      errataJ4 * errataH4 = errataH4 * errataJ4 ∧
      errataG4 * errataH4 ≠ errataH4 * errataG4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [errataG4, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]
  · rw [Matrix.mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [errataH4, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [errataJ4, errataG4, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [errataJ4, errataH4, Matrix.mul_apply, Fin.sum_univ_four]
  · intro h; have h02 := congr_fun (congr_fun h 0) 2
    norm_num [errataG4, errataH4, Matrix.mul_apply, Fin.sum_univ_four] at h02

private theorem noncomm_of_submatrix_errataJ4 {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hn : n = 4) (hM : M.submatrix (finCongr hn).symm (finCongr hn).symm = errataJ4) :
    ∃ g h : realIsotropySubgroup M, g * h ≠ h * g := by
  rcases errata_four_noncomm with ⟨hGo, hHo, hGJ, hHJ, hGH_ne⟩
  let e := finCongr hn
  have hM' : M = errataJ4.submatrix e e := by rw [← hM]; ext i j; simp [e]
  let gMat : Matrix (Fin n) (Fin n) ℝ := errataG4.submatrix e e
  let hMat : Matrix (Fin n) (Fin n) ℝ := errataH4.submatrix e e
  have hg_orth : gMat ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
      (Matrix.mem_orthogonalGroup_iff _ _).mp hGo, Matrix.submatrix_one_equiv]
  have hh_orth : hMat ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
      (Matrix.mem_orthogonalGroup_iff _ _).mp hHo, Matrix.submatrix_one_equiv]
  have hg_iso : (⟨gMat, hg_orth⟩ : Matrix.orthogonalGroup (Fin n) ℝ) ∈ realIsotropySubgroup M := by
    rw [realIsotropySubgroup_eq_isotropySubgroup, mem_isotropySubgroup_iff_commute, hM']
    dsimp only [gMat]; rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hGJ]
  have hh_iso : (⟨hMat, hh_orth⟩ : Matrix.orthogonalGroup (Fin n) ℝ) ∈ realIsotropySubgroup M := by
    rw [realIsotropySubgroup_eq_isotropySubgroup, mem_isotropySubgroup_iff_commute, hM']
    dsimp only [hMat]; rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hHJ]
  refine ⟨⟨⟨gMat, hg_orth⟩, hg_iso⟩, ⟨⟨hMat, hh_orth⟩, hh_iso⟩, fun heq => hGH_ne ?_⟩
  have hm := congrArg Subtype.val (congrArg Subtype.val heq)
  dsimp only [Subgroup.coe_mul, Submonoid.coe_mul, gMat, hMat] at hm
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv] at hm
  ext i j; simpa using congr_fun (congr_fun hm (e.symm i)) (e.symm j)

private theorem mul_comm_unitary_fin_one (u v : Matrix.unitaryGroup (Fin 1) ℂ) :
    u * v = v * u := by
  apply Subtype.ext; ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp only [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_one, mul_comm]

private def errataIdx4 (m : Fin 2 → ℕ) (hm0 : 0 < m 0) (hm1 : 0 < m 1) :
    Fin 4 → Σ j : Fin 2, Fin (m j * 2)
  | ⟨0, _⟩ => ⟨0, mulFinEquiv (m 0) 2 (⟨0, hm0⟩, 0)⟩
  | ⟨1, _⟩ => ⟨0, mulFinEquiv (m 0) 2 (⟨0, hm0⟩, 1)⟩
  | ⟨2, _⟩ => ⟨1, mulFinEquiv (m 1) 2 (⟨0, hm1⟩, 0)⟩
  | ⟨3, _⟩ => ⟨1, mulFinEquiv (m 1) 2 (⟨0, hm1⟩, 1)⟩

private theorem errataIdx4_val (k : Fin 4) :
    (blockFinEquiv (fun j : Fin 2 => ((![1, 1] : Fin 2 → ℕ) j) * 2)
      (errataIdx4 ![1, 1] (by decide) (by decide) k) : ℕ) = k := by
  fin_cases k <;> decide

/-- Counterexample for `README.md` (`## Formalization Notes`, Corollary 2.7(1) `\label{stabr}`):
`σ = ![1, -1]` has pairwise distinct nonzero entries, yet
`realIsotropySubgroup (realSkewNormalForm ![1, 1] ![1, -1] 0)` is non-commutative and therefore
not isomorphic to `U(1)² × O_0(ℝ)`. -/
theorem errata_counterexample_cor_stabr_skew_opposite_sign :
    let m : Fin 2 → ℕ := ![1, 1]
    let σ : Fin 2 → ℝ := ![1, -1]
    Function.Injective σ ∧ (∀ j : Fin 2, σ j ≠ 0) ∧
      (∃ g h : realIsotropySubgroup (realSkewNormalForm m σ 0), g * h ≠ h * g) ∧
      IsEmpty (realIsotropySubgroup (realSkewNormalForm m σ 0) ≃*
        ((∀ j : Fin 2, Matrix.unitaryGroup (Fin (m j)) ℂ) × Matrix.orthogonalGroup (Fin 0) ℝ)) := by
  dsimp only
  let m : Fin 2 → ℕ := ![1, 1]
  let σ : Fin 2 → ℝ := ![1, -1]
  have hinj : Function.Injective σ := by
    intro i j hij; fin_cases i <;> fin_cases j
    · rfl
    · norm_num [σ] at hij
    · norm_num [σ] at hij
    · rfl
  have hne0 : ∀ j : Fin 2, σ j ≠ 0 := fun j => by fin_cases j <;> norm_num [σ]
  have hn : sumDims (fun j : Fin 2 => m j * 2) + 0 = 4 := by
    rw [sumDims_def, Fin.sum_univ_two]; rfl
  have hsub : (realSkewNormalForm m σ 0).submatrix (finCongr hn).symm (finCongr hn).symm =
      errataJ4 := by
    let idx := errataIdx4 m (by decide) (by decide)
    have hidx : ∀ k : Fin 4, (finCongr hn).symm k = finSumFinEquiv (Sum.inl
        (blockFinEquiv (fun j : Fin 2 => m j * 2) (idx k))) := fun k => by
      ext; simpa only [finCongr_symm_apply, Fin.val_cast, finSumFinEquiv_apply_left,
        Fin.val_castAdd] using (errataIdx4_val k).symm
    ext a b; rw [Matrix.submatrix_apply, hidx a, hidx b]
    fin_cases a <;> fin_cases b <;>
      simp only [idx, errataIdx4, realSkewNormalForm, directSumFin_def, Matrix.submatrix_apply,
        Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, blockDiagFin_apply, ↓reduceDIte,
        hBlockMatrix_apply, ↓reduceIte] <;>
      norm_num [realSkewBlock2, errataJ4, σ]
  obtain ⟨g, h, hgh⟩ := noncomm_of_submatrix_errataJ4 hn hsub
  refine ⟨hinj, hne0, ⟨g, h, hgh⟩, ⟨fun e => hgh (e.injective ?_)⟩⟩
  rw [map_mul, map_mul]
  refine Prod.ext (funext fun j => ?_) (Subtype.ext <| by ext i; exact Fin.elim0 i)
  simp only [Prod.fst_mul, Pi.mul_apply]
  fin_cases j <;> exact mul_comm_unitary_fin_one _ _

/-- Counterexample for `README.md` (`## Formalization Notes`, Corollary 2.7(2) `\label{stabr}`):
`φ = ![π / 2, -π / 2]` has pairwise distinct entries in `ℝ \ π ℤ`, yet
`realIsotropySubgroup (realOrthNormalForm ![1, 1] ![π / 2, -π / 2] 0 0)` is non-commutative and
therefore not isomorphic to `U(1)² × O_0(ℝ) × O_0(ℝ)`. -/
theorem errata_counterexample_cor_stabr_orth_period :
    let m : Fin 2 → ℕ := ![1, 1]
    let φ : Fin 2 → ℝ := ![Real.pi / 2, -Real.pi / 2]
    Function.Injective φ ∧ (∀ (j : Fin 2) (k : ℤ), φ j ≠ k * Real.pi) ∧
      (∃ g h : realIsotropySubgroup (realOrthNormalForm m φ 0 0), g * h ≠ h * g) ∧
      IsEmpty (realIsotropySubgroup (realOrthNormalForm m φ 0 0) ≃*
        ((∀ j : Fin 2, Matrix.unitaryGroup (Fin (m j)) ℂ) ×
          Matrix.orthogonalGroup (Fin 0) ℝ × Matrix.orthogonalGroup (Fin 0) ℝ)) := by
  dsimp only
  let m : Fin 2 → ℕ := ![1, 1]
  let φ : Fin 2 → ℝ := ![Real.pi / 2, -Real.pi / 2]
  have hpi := Real.pi_pos
  have hinj : Function.Injective φ := by
    intro i j hij; fin_cases i <;> fin_cases j
    · rfl
    · simp [φ] at hij; linarith
    · simp [φ] at hij; linarith
    · rfl
  have hnontriv : ∀ (j : Fin 2) (k : ℤ), φ j ≠ k * Real.pi := by
    intro j k hk; fin_cases j
    · have h1 : ((2 * k : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
        push_cast; exact mul_right_cancel₀ Real.pi_ne_zero (by dsimp [φ] at hk; linarith)
      have := Int.cast_injective h1; omega
    · have h1 : ((2 * k : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by
        push_cast; exact mul_right_cancel₀ Real.pi_ne_zero (by dsimp [φ] at hk; linarith)
      have := Int.cast_injective h1; omega
  have hn : sumDims (fun j : Fin 2 => m j * 2) + 0 + 0 = 4 := by
    rw [sumDims_def, Fin.sum_univ_two]; rfl
  have hsub : (realOrthNormalForm m φ 0 0).submatrix (finCongr hn).symm (finCongr hn).symm =
      errataJ4 := by
    let idx := errataIdx4 m (by decide) (by decide)
    have hidx : ∀ k : Fin 4, (finCongr hn).symm k = finSumFinEquiv (Sum.inl (finSumFinEquiv
        (Sum.inl (blockFinEquiv (fun j : Fin 2 => m j * 2) (idx k))))) := fun k => by
      ext; simpa only [finCongr_symm_apply, Fin.val_cast, finSumFinEquiv_apply_left,
        Fin.val_castAdd] using (errataIdx4_val k).symm
    ext a b; rw [Matrix.submatrix_apply, hidx a, hidx b]
    fin_cases a <;> fin_cases b <;>
      simp only [idx, errataIdx4, realOrthNormalForm, directSumFin_def, Matrix.submatrix_apply,
        Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, blockDiagFin_apply, ↓reduceDIte,
        hBlockMatrix_apply, ↓reduceIte] <;>
      simp [realRotBlock2, errataJ4, φ, neg_div]
  obtain ⟨g, h, hgh⟩ := noncomm_of_submatrix_errataJ4 hn hsub
  refine ⟨hinj, hnontriv, ⟨g, h, hgh⟩, ⟨fun e => hgh (e.injective ?_)⟩⟩
  rw [map_mul, map_mul]
  refine Prod.ext (funext fun j => ?_)
    (Prod.ext (Subtype.ext <| by ext i; exact Fin.elim0 i)
      (Subtype.ext <| by ext i; exact Fin.elim0 i))
  simp only [Prod.fst_mul, Pi.mul_apply]
  fin_cases j <;> exact mul_comm_unitary_fin_one _ _

/-- Counterexample for `README.md` (`## Formalization Notes`, Section 2.1 Toeplitz dimension
formula): for `α = ![3, 1]` and `μ = ![1, 1]`, `StrictAnti α` holds and
`finrank ℂ (blockUpperToeplitzSubmodule α μ) = 6`, whereas the printed subscript `α_s μ_s`
evaluates to `10 ≠ 6`. -/
theorem errata_counterexample_toeplitz_dim_subscript :
    let α : Fin 2 → ℕ := ![3, 1]
    let μ : Fin 2 → ℕ := ![1, 1]
    StrictAnti α ∧
      Module.finrank ℂ (blockUpperToeplitzSubmodule α μ) = 6 ∧
      (∑ r : Fin 2, μ r * (α r * μ r + 2 * ∑ s ∈ Finset.univ.filter (· < r), α s * μ s)) = 10 ∧
      Module.finrank ℂ (blockUpperToeplitzSubmodule α μ) ≠
        ∑ r : Fin 2, μ r * (α r * μ r + 2 * ∑ s ∈ Finset.univ.filter (· < r), α s * μ s) := by
  dsimp only
  let α : Fin 2 → ℕ := ![3, 1]
  let μ : Fin 2 → ℕ := ![1, 1]
  have hα : StrictAnti α := fun i j hij => by fin_cases i <;> fin_cases j <;> simp [α] at hij ⊢
  have hfin : Module.finrank ℂ (blockUpperToeplitzSubmodule α μ) = 6 := by
    rw [finrank_blockUpperToeplitzSubmodule α μ hα]; decide
  have hprint :
      (∑ r : Fin 2, μ r * (α r * μ r + 2 * ∑ s ∈ Finset.univ.filter (· < r), α s * μ s)) = 10 := by
    decide
  exact ⟨hα, hfin, hprint, by rw [hfin, hprint]; decide⟩

end Papers.arxiv_2512_14871
