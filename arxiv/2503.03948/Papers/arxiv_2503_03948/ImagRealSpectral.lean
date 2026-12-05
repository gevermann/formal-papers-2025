module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ki Young Lee, Stephan Wong, Sachin Vaidya,
   Terry A. Loring, Alexander Cerjan, "Classification of Fragile Topology Enabled by Matrix
   Homotopy", arXiv:2503.03948 (v1), https://arxiv.org/abs/2503.03948, DOI:
   https://doi.org/10.1103/5rqd-bp11. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_03948.RealNormalSpectral

/-!
# Imaginary-Imaginary-Real Simultaneous Spectral Theorem

This module formalizes $2 \times 2$ purely imaginary Hermitian blocks, $2 \times 2$
block-diagonal matrices, and the simultaneous special-orthogonal block-diagonalization theorem
for commuting $\mathcal{K}^{(-,-,+)}$-symmetric triples $(X, Y, H)$ from Lee, Wong, Vaidya,
Loring, and Cerjan, *Classification of Fragile Topology Enabled by Matrix Homotopy*
(`arXiv:2503.03948v1`).

## Source correspondence

* $2 \times 2$ purely imaginary Hermitian blocks $\begin{bmatrix} 0 & -ib \\ ib & 0 \end{bmatrix}$
  and $2 \times 2$ block-diagonal matrices (`imagHermitianBlock2`, `blockDiag2`): Section SI.C,
  Eq. (S13).
* Simultaneous special-orthogonal block diagonalization of commuting
  $\mathcal{K}^{(-,-,+)}$-symmetric triples (`exists_specialOrthogonal_conj_imag_imag_real`,
  `exists_specialOrthogonal_conj_isConjSymmetricTriple`,
  `blockDiag2_imagHermitianBlock2_commute_diagonal_iff`): Section SI.C, Theorem SI.5, and
  block-commutativity dichotomy used in Section SI.D, Proposition SI.9.
-/

namespace Papers.arxiv_2503_03948

open scoped Matrix

public section

/-! ### $2 \times 2$ purely imaginary Hermitian blocks -/

/-- A $2 \times 2$ purely imaginary Hermitian block
$\begin{bmatrix} 0 & -i b \\ i b & 0 \end{bmatrix} = b \sigma_y$. -/
def imagHermitianBlock2 (b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -Complex.I * (b : ℂ); Complex.I * (b : ℂ), 0]

theorem imagHermitianBlock2_def (b : ℝ) :
    imagHermitianBlock2 b = !![0, -Complex.I * (b : ℂ); Complex.I * (b : ℂ), 0] := by
  unfold imagHermitianBlock2
  rfl

@[simp]
theorem imagHermitianBlock2_zero_zero (b : ℝ) : imagHermitianBlock2 b 0 0 = 0 := by
  rw [imagHermitianBlock2_def]; rfl

@[simp]
theorem imagHermitianBlock2_zero_one (b : ℝ) :
    imagHermitianBlock2 b 0 1 = -Complex.I * (b : ℂ) := by
  rw [imagHermitianBlock2_def]; rfl

@[simp]
theorem imagHermitianBlock2_one_zero (b : ℝ) :
    imagHermitianBlock2 b 1 0 = Complex.I * (b : ℂ) := by
  rw [imagHermitianBlock2_def]; rfl

@[simp]
theorem imagHermitianBlock2_one_one (b : ℝ) : imagHermitianBlock2 b 1 1 = 0 := by
  rw [imagHermitianBlock2_def]; rfl

theorem imagHermitianBlock2_eq_smul_sigmaY (b : ℝ) :
    imagHermitianBlock2 b = (b : ℂ) • sigmaY := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaY_eq] <;> ring

theorem imagHermitianBlock2_isHermitian (b : ℝ) :
    (imagHermitianBlock2 b).IsHermitian := by
  rw [imagHermitianBlock2_eq_smul_sigmaY]
  change ((b : ℂ) • sigmaY)ᴴ = (b : ℂ) • sigmaY
  rw [Matrix.conjTranspose_smul, sigmaY_isHermitian.eq]
  simp

@[simp]
theorem imagHermitianBlock2_transpose (b : ℝ) :
    (imagHermitianBlock2 b)ᵀ = -imagHermitianBlock2 b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem imagHermitianBlock2_re_eq_zero (b : ℝ) (i j : Fin 2) :
    (imagHermitianBlock2 b i j).re = 0 := by
  fin_cases i <;> fin_cases j <;> simp

theorem imagHermitianBlock2_eq_I_smul_map (b : ℝ) :
    imagHermitianBlock2 b = Complex.I • (realNormalBlock2 0 b).map (algebraMap ℝ ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-! ### Block-diagonal matrices with $2 \times 2$ blocks -/

/-- A $2m \times 2m$ block-diagonal matrix formed from $m$ blocks of size $2 \times 2$. -/
def blockDiag2 {R : Type*} [Zero R] {m : ℕ}
    (B : Fin m → Matrix (Fin 2) (Fin 2) R) : Matrix (Fin (2 * m)) (Fin (2 * m)) R :=
  Matrix.of fun i j ↦
    if _ : i.1 / 2 = j.1 / 2 then
      B ⟨i.1 / 2, by omega⟩ ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩
    else
      0

theorem blockDiag2_def {R : Type*} [Zero R] {m : ℕ}
    (B : Fin m → Matrix (Fin 2) (Fin 2) R) :
    blockDiag2 B = Matrix.of fun i j ↦
      if _ : i.1 / 2 = j.1 / 2 then
        B ⟨i.1 / 2, by omega⟩ ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩
      else
        0 := by
  unfold blockDiag2
  rfl

@[simp]
theorem blockDiag2_apply {R : Type*} [Zero R] {m : ℕ}
    (B : Fin m → Matrix (Fin 2) (Fin 2) R) (i j : Fin (2 * m)) :
    blockDiag2 B i j =
      if _ : i.1 / 2 = j.1 / 2 then
        B ⟨i.1 / 2, by omega⟩ ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩
      else
        0 := by
  rw [blockDiag2_def]; rfl

theorem blockDiag2_even_even {R : Type*} [Zero R] {m : ℕ}
    (B : Fin m → Matrix (Fin 2) (Fin 2) R) (p : Fin m) :
    blockDiag2 B ⟨2 * p.1, by omega⟩ ⟨2 * p.1, by omega⟩ = B p 0 0 := by
  have h1 : (2 * p.1) / 2 = p.1 := by omega
  have h2 : (2 * p.1) % 2 = 0 := by omega
  simp [h1, h2]

theorem blockDiag2_even_odd {R : Type*} [Zero R] {m : ℕ}
    (B : Fin m → Matrix (Fin 2) (Fin 2) R) (p : Fin m) :
    blockDiag2 B ⟨2 * p.1, by omega⟩ ⟨2 * p.1 + 1, by omega⟩ = B p 0 1 := by
  have h1 : (2 * p.1) / 2 = p.1 := by omega
  have h2 : (2 * p.1 + 1) / 2 = p.1 := by omega
  have h3 : (2 * p.1) % 2 = 0 := by omega
  have h4 : (2 * p.1 + 1) % 2 = 1 := by omega
  simp [h1, h2, h3, h4]

theorem blockDiag2_odd_even {R : Type*} [Zero R] {m : ℕ}
    (B : Fin m → Matrix (Fin 2) (Fin 2) R) (p : Fin m) :
    blockDiag2 B ⟨2 * p.1 + 1, by omega⟩ ⟨2 * p.1, by omega⟩ = B p 1 0 := by
  have h1 : (2 * p.1) / 2 = p.1 := by omega
  have h2 : (2 * p.1 + 1) / 2 = p.1 := by omega
  have h3 : (2 * p.1) % 2 = 0 := by omega
  have h4 : (2 * p.1 + 1) % 2 = 1 := by omega
  simp [h1, h2, h3, h4]

theorem blockDiag2_odd_odd {R : Type*} [Zero R] {m : ℕ}
    (B : Fin m → Matrix (Fin 2) (Fin 2) R) (p : Fin m) :
    blockDiag2 B ⟨2 * p.1 + 1, by omega⟩ ⟨2 * p.1 + 1, by omega⟩ = B p 1 1 := by
  have h1 : (2 * p.1 + 1) / 2 = p.1 := by omega
  have h2 : (2 * p.1 + 1) % 2 = 1 := by omega
  simp [h1, h2]

theorem blockDiag2_transpose {R : Type*} [Zero R] {m : ℕ}
    (B : Fin m → Matrix (Fin 2) (Fin 2) R) :
    (blockDiag2 B)ᵀ = blockDiag2 (fun p ↦ (B p)ᵀ) := by
  ext i j
  simp only [Matrix.transpose_apply, blockDiag2_apply]
  split_ifs with h1 h2 h2
  · have hp : (⟨j.1 / 2, by omega⟩ : Fin m) = ⟨i.1 / 2, by omega⟩ := Fin.ext h1
    simp [hp]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

theorem blockDiag2_conjTranspose {m : ℕ}
    (B : Fin m → Matrix (Fin 2) (Fin 2) ℂ) :
    (blockDiag2 B)ᴴ = blockDiag2 (fun p ↦ (B p)ᴴ) := by
  ext i j
  simp only [Matrix.conjTranspose_apply, blockDiag2_apply]
  split_ifs with h1 h2 h2
  · have hp : (⟨j.1 / 2, by omega⟩ : Fin m) = ⟨i.1 / 2, by omega⟩ := Fin.ext h1
    simp [hp]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

theorem blockDiag2_map {R S : Type*} [Zero R] [Zero S] {m : ℕ}
    (f : R → S) (hf : f 0 = 0) (B : Fin m → Matrix (Fin 2) (Fin 2) R) :
    (blockDiag2 B).map f = blockDiag2 (fun p ↦ (B p).map f) := by
  ext i j
  simp only [Matrix.map_apply, blockDiag2_apply]
  split_ifs
  · rfl
  · exact hf

theorem blockDiag2_smul {R S : Type*} [Monoid R] [AddMonoid S] [DistribMulAction R S] {m : ℕ}
    (c : R) (B : Fin m → Matrix (Fin 2) (Fin 2) S) :
    c • blockDiag2 B = blockDiag2 (fun p ↦ c • B p) := by
  ext i j
  simp only [Matrix.smul_apply, blockDiag2_apply]
  split_ifs
  · rfl
  · exact smul_zero c

theorem blockDiag2_imagHermitianBlock2_isHermitian {m : ℕ} (b : Fin m → ℝ) :
    (blockDiag2 (fun p ↦ imagHermitianBlock2 (b p))).IsHermitian := by
  change (blockDiag2 (fun p ↦ imagHermitianBlock2 (b p)))ᴴ =
    blockDiag2 (fun p ↦ imagHermitianBlock2 (b p))
  rw [blockDiag2_conjTranspose]
  ext i j
  simp only [blockDiag2_apply]
  split_ifs
  · exact congrFun (congrFun (imagHermitianBlock2_isHermitian _).eq _) _
  · rfl

theorem blockDiag2_imagHermitianBlock2_transpose {m : ℕ} (b : Fin m → ℝ) :
    (blockDiag2 (fun p ↦ imagHermitianBlock2 (b p)))ᵀ =
      -blockDiag2 (fun p ↦ imagHermitianBlock2 (b p)) := by
  rw [blockDiag2_transpose]
  ext i j
  simp only [imagHermitianBlock2_transpose, blockDiag2_apply, Matrix.neg_apply]
  split_ifs <;> simp

theorem blockDiag2_imagHermitianBlock2_re_eq_zero {m : ℕ} (b : Fin m → ℝ) (i j : Fin (2 * m)) :
    (blockDiag2 (fun p ↦ imagHermitianBlock2 (b p)) i j).re = 0 := by
  simp only [blockDiag2_apply]
  split_ifs
  · exact imagHermitianBlock2_re_eq_zero _ _ _
  · simp

/-- Commutation of a $2 \times 2$ imaginary Hermitian block-diagonal matrix with a real diagonal
matrix holds if and only if each active $2 \times 2$ block has equal diagonal energies. -/
theorem blockDiag2_imagHermitianBlock2_commute_diagonal_iff {m : ℕ}
    (b : Fin m → ℝ) (d : Fin (2 * m) → ℝ) :
    Commute (Matrix.diagonal (fun i ↦ (d i : ℂ)))
        (blockDiag2 (fun p ↦ imagHermitianBlock2 (b p))) ↔
      ∀ p : Fin m, b p = 0 ∨ d ⟨2 * p.1, by omega⟩ = d ⟨2 * p.1 + 1, by omega⟩ := by
  constructor
  · intro hcomm p
    have h01 := congrFun (congrFun hcomm ⟨2 * p.1, by omega⟩) ⟨2 * p.1 + 1, by omega⟩
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq',
      blockDiag2_even_odd, imagHermitianBlock2_zero_one] at h01
    have hprod : ((d ⟨2 * p.1, by omega⟩ : ℂ) - (d ⟨2 * p.1 + 1, by omega⟩ : ℂ)) *
        (-Complex.I * (b p : ℂ)) = 0 := by
      linear_combination h01
    rcases mul_eq_zero.mp hprod with hdiff | hb
    · right
      exact Complex.ofReal_injective (sub_eq_zero.mp hdiff)
    · left
      rcases mul_eq_zero.mp hb with hI | hbC
      · exfalso
        exact neg_ne_zero.mpr Complex.I_ne_zero hI
      · exact Complex.ofReal_eq_zero.mp hbC
  · intro h
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq', blockDiag2_apply]
    split_ifs with hp
    · rcases h ⟨i.1 / 2, by omega⟩ with hb0 | hd
      · have hbi : b ⟨i.1 / 2, by omega⟩ = 0 := hb0
        have hzero : ∀ r s : Fin 2, imagHermitianBlock2 0 r s = 0 := by
          intro r s; fin_cases r <;> fin_cases s <;> simp
        rw [hbi, hzero, mul_zero, zero_mul]
      · have hi_cases : i.1 = 2 * (i.1 / 2) ∨ i.1 = 2 * (i.1 / 2) + 1 := by omega
        have hj_cases : j.1 = 2 * (i.1 / 2) ∨ j.1 = 2 * (i.1 / 2) + 1 := by omega
        have hdi : d i = d ⟨2 * (i.1 / 2), by omega⟩ := by
          rcases hi_cases with hi0 | hi1
          · congr 1; exact Fin.ext hi0
          · rw [hd]; congr 1; exact Fin.ext hi1
        have hdj : d j = d ⟨2 * (i.1 / 2), by omega⟩ := by
          rcases hj_cases with hj0 | hj1
          · congr 1; exact Fin.ext hj0
          · rw [hd]; congr 1; exact Fin.ext hj1
        rw [hdi, hdj, mul_comm]
    · simp

/-! ### Simultaneous spectral theorem for commuting $(X, Y, H)$ with
$\mathcal{K}^{(-,-,+)}$-symmetry -/

private lemma skew_realNormalBlockDiag_eq_blockDiag2 {m r s : ℕ} (hdim : 2 * r + s = 2 * m)
    {a b : Fin r → ℝ} {c : Fin s → ℝ}
    (hskew : (realNormalBlockDiag r s hdim a b c)ᵀ = -realNormalBlockDiag r s hdim a b c) :
    realNormalBlockDiag r s hdim a b c =
      blockDiag2 (fun p : Fin m ↦
        realNormalBlock2 0 (if hp : p.1 < r then b ⟨p.1, hp⟩ else 0)) := by
  have ha0 : ∀ p : Fin r, a p = 0 := by
    intro p
    have hdiag := congrFun (congrFun hskew ⟨2 * p.1, by omega⟩) ⟨2 * p.1, by omega⟩
    rw [realNormalBlockDiag_def] at hdiag
    have hi : 2 * p.1 < 2 * r := by omega
    have hm : (⟨(2 * p.1) % 2, by omega⟩ : Fin 2) = 0 := Fin.ext (by simp)
    have hd : (⟨(2 * p.1) / 2, by omega⟩ : Fin r) = p := Fin.ext (by simp)
    simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply, hi, ↓reduceDIte,
      hm, hd, realNormalBlock2_zero_zero] at hdiag
    linarith
  have hc0 : ∀ q : Fin s, c q = 0 := by
    intro q
    have hdiag := congrFun (congrFun hskew ⟨2 * r + q.1, by omega⟩) ⟨2 * r + q.1, by omega⟩
    rw [realNormalBlockDiag_def] at hdiag
    have hi : ¬ 2 * r + q.1 < 2 * r := by omega
    have hidx : (⟨2 * r + q.1 - 2 * r, by omega⟩ : Fin s) = q := Fin.ext (by simp)
    simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply, hi, ↓reduceDIte,
      hidx] at hdiag
    linarith
  rw [realNormalBlockDiag_def]
  ext i j
  simp only [Matrix.of_apply, blockDiag2_apply]
  by_cases hi : i.1 < 2 * r
  · simp only [hi, ↓reduceDIte]
    by_cases hj : j.1 < 2 * r
    · simp only [hj, ↓reduceDIte]
      by_cases hp : i.1 / 2 = j.1 / 2
      · have hir : i.1 / 2 < r := by omega
        have hjr : j.1 / 2 < r := by omega
        have hidx_eq : (⟨j.1 / 2, hjr⟩ : Fin r) = ⟨i.1 / 2, hir⟩ := Fin.ext hp.symm
        simp [hp, ha0, hjr, hidx_eq]
      · simp [hp]
    · have hp : i.1 / 2 ≠ j.1 / 2 := by omega
      simp [hj, hp]
  · simp only [hi, ↓reduceDIte]
    by_cases hij : i = j
    · subst hij
      have hp_ge : ¬ i.1 / 2 < r := by omega
      have h00 : ∀ p : Fin 2, realNormalBlock2 0 0 p p = 0 := by
        intro p; fin_cases p <;> simp
      simp [hc0, hp_ge, h00]
    · by_cases hp : i.1 / 2 = j.1 / 2
      · have hpi_ge : ¬ j.1 / 2 < r := by omega
        have h00 : ∀ p q : Fin 2, realNormalBlock2 0 0 p q = 0 := by
          intro p q; fin_cases p <;> fin_cases q <;> simp
        simp [hij, hp, hpi_ge, h00]
      · simp [hij, hp]

private lemma symm_realNormalBlockDiag_eq_diagonal {n r s : ℕ} (hdim : 2 * r + s = n)
    {a b : Fin r → ℝ} {c : Fin s → ℝ}
    (hsymm : (realNormalBlockDiag r s hdim a b c)ᵀ = realNormalBlockDiag r s hdim a b c) :
    realNormalBlockDiag r s hdim a b c =
      Matrix.diagonal fun i : Fin n ↦
        if hi : i.1 < 2 * r then
          a ⟨i.1 / 2, by omega⟩
        else
          c ⟨i.1 - 2 * r, by omega⟩ := by
  have hb0 : ∀ p : Fin r, b p = 0 := by
    intro p
    have hoff := congrFun (congrFun hsymm ⟨2 * p.1, by omega⟩) ⟨2 * p.1 + 1, by omega⟩
    rw [realNormalBlockDiag_def] at hoff
    have hi : 2 * p.1 < 2 * r := by omega
    have hj : 2 * p.1 + 1 < 2 * r := by omega
    have hdiv : (2 * p.1 + 1) / 2 = (2 * p.1) / 2 := by omega
    have hm0 : (⟨(2 * p.1) % 2, by omega⟩ : Fin 2) = 0 := Fin.ext (by simp)
    have hm1 : (⟨(2 * p.1 + 1) % 2, by omega⟩ : Fin 2) = 1 := Fin.ext (by simp)
    have hd : (⟨(2 * p.1) / 2, by omega⟩ : Fin r) = p := Fin.ext (by simp)
    simp only [Matrix.transpose_apply, Matrix.of_apply, hi, hj, hdiv, ↓reduceDIte,
      hm0, hm1, hd, realNormalBlock2_one_zero, realNormalBlock2_zero_one] at hoff
    linarith
  rw [realNormalBlockDiag_def]
  ext i j
  simp only [Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hi : i.1 < 2 * r
  · simp only [hi, ↓reduceDIte]
    by_cases hij : i = j
    · subst hij
      have hdiag : ∀ (x : ℝ) (p : Fin 2), realNormalBlock2 x 0 p p = x := by
        intro x p; fin_cases p <;> simp
      simp [hi, hb0, hdiag]
    · by_cases hj : j.1 < 2 * r
      · simp only [hj, ↓reduceDIte]
        by_cases hp : i.1 / 2 = j.1 / 2
        · have hmod_ne : (⟨i.1 % 2, by omega⟩ : Fin 2) ≠ ⟨j.1 % 2, by omega⟩ := by
            intro h
            apply hij
            have hv := congrArg Fin.val h
            dsimp at hv
            exact Fin.ext (by omega)
          have hoff : ∀ (x : ℝ) {p q : Fin 2}, p ≠ q → realNormalBlock2 x 0 p q = 0 := by
            intro x p q hpq; fin_cases p <;> fin_cases q <;> simp_all
          simp [hij, hp, hb0, hoff _ hmod_ne]
        · simp [hij, hp]
      · simp [hij, hj]
  · simp only [hi, ↓reduceDIte]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij]

private lemma conj_map_of_orthogonal_conj {n : ℕ}
    {UR N D : Matrix (Fin n) (Fin n) ℝ}
    (hUU : UR * URᵀ = 1) (hD : URᵀ * N * UR = D) :
    let UC : Matrix (Fin n) (Fin n) ℂ := UR.map (algebraMap ℝ ℂ)
    N.map (algebraMap ℝ ℂ) = UC * D.map (algebraMap ℝ ℂ) * UCᴴ := by
  intro UC
  have hUCH : UCᴴ = URᵀ.map (algebraMap ℝ ℂ) := by
    ext i j
    simp [UC]
  have hN_conj : N = UR * D * URᵀ := by
    calc
      N = (UR * URᵀ) * N * (UR * URᵀ) := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
      _ = UR * (URᵀ * N * UR) * URᵀ := by simp [Matrix.mul_assoc]
      _ = UR * D * URᵀ := by rw [hD]
  rw [hN_conj, Matrix.map_mul, Matrix.map_mul, hUCH]

/-- **Imaginary-Imaginary-Real Simultaneous Spectral Theorem**: If $X, Y, H$ are commuting
$2m \times 2m$ Hermitian matrices with $X, Y$ purely imaginary and $H$ real, then there exists a
real special orthogonal matrix $U \in \mathrm{SO}(2m)$ such that
$X = U X_D U^\dagger$, $Y = U Y_D U^\dagger$, and $H = U H_D U^\dagger$, where $H_D$ is real
diagonal and $X_D, Y_D$ are block diagonal with $2 \times 2$ blocks
$\begin{bmatrix} 0 & -i b_p \\ i b_p & 0 \end{bmatrix}$. -/
theorem exists_specialOrthogonal_conj_imag_imag_real {m : ℕ}
    {X Y H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hH : H.IsHermitian)
    (hXim : ∀ i j, (X i j).re = 0)
    (hYim : ∀ i j, (Y i j).re = 0)
    (hHre : ∀ i j, (H i j).im = 0)
    (hXY : Commute X Y) (hHX : Commute H X) (hHY : Commute H Y) :
    ∃ (U : Matrix.specialOrthogonalGroup (Fin (2 * m)) ℝ)
      (bX bY : Fin m → ℝ) (dH : Fin (2 * m) → ℝ),
      let UC : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
        (U : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ).map (algebraMap ℝ ℂ)
      X = UC * blockDiag2 (fun p ↦ imagHermitianBlock2 (bX p)) * UCᴴ ∧
      Y = UC * blockDiag2 (fun p ↦ imagHermitianBlock2 (bY p)) * UCᴴ ∧
      H = UC * Matrix.diagonal (fun i ↦ (dH i : ℂ)) * UCᴴ := by
  let N₀ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := Matrix.of fun i j ↦ -(X i j).im
  let N₁ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := Matrix.of fun i j ↦ -(Y i j).im
  let N₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := Matrix.of fun i j ↦ (H i j).re
  have hN₀_map : N₀.map (algebraMap ℝ ℂ) = Complex.I • X := by
    ext i j
    simp only [N₀, Matrix.map_apply, Complex.coe_algebraMap, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul]
    apply Complex.ext
    · simp
    · simp [hXim i j]
  have hN₁_map : N₁.map (algebraMap ℝ ℂ) = Complex.I • Y := by
    ext i j
    simp only [N₁, Matrix.map_apply, Complex.coe_algebraMap, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul]
    apply Complex.ext
    · simp
    · simp [hYim i j]
  have hN₂_map : N₂.map (algebraMap ℝ ℂ) = H := by
    ext i j
    simp only [N₂, Matrix.map_apply, Complex.coe_algebraMap, Matrix.of_apply]
    exact Complex.ext rfl (hHre i j).symm
  have hN₀_skew : N₀ᵀ = -N₀ := by
    ext i j
    have h := congrArg Complex.im (congrFun (congrFun hX.eq i) j)
    simp only [N₀, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
    simp only [Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_im] at h
    linarith
  have hN₁_skew : N₁ᵀ = -N₁ := by
    ext i j
    have h := congrArg Complex.im (congrFun (congrFun hY.eq i) j)
    simp only [N₁, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
    simp only [Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_im] at h
    linarith
  have hN₂_symm : N₂ᵀ = N₂ := by
    ext i j
    have h := congrArg Complex.re (congrFun (congrFun hH.eq i) j)
    simp only [N₂, Matrix.transpose_apply, Matrix.of_apply]
    simp only [Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_re] at h
    exact h
  have hmap_inj : Function.Injective
      (Matrix.map · (algebraMap ℝ ℂ) :
        Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) := by
    intro A B hAB
    ext i j
    exact Complex.ofReal_injective (congrFun (congrFun hAB i) j)
  let N : Fin 3 → Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := ![N₀, N₁, N₂]
  have hN_norm : ∀ t : Fin 3, IsStarNormal (N t) := by
    intro t
    rw [isStarNormal_iff]
    change (N t)ᵀ * N t = N t * (N t)ᵀ
    fin_cases t
    · simp [N, hN₀_skew]
    · simp [N, hN₁_skew]
    · simp [N, hN₂_symm]
  have hN_comm : Pairwise fun s t : Fin 3 ↦ Commute (N s) (N t) := by
    have hc01 : Commute N₀ N₁ := by
      apply hmap_inj
      change (N₀ * N₁).map (algebraMap ℝ ℂ) = (N₁ * N₀).map (algebraMap ℝ ℂ)
      simp only [Matrix.map_mul, hN₀_map, hN₁_map]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hXY.eq]
    have hc20 : Commute N₂ N₀ := by
      apply hmap_inj
      change (N₂ * N₀).map (algebraMap ℝ ℂ) = (N₀ * N₂).map (algebraMap ℝ ℂ)
      simp only [Matrix.map_mul, hN₂_map, hN₀_map]
      simp only [Matrix.smul_mul, Matrix.mul_smul, hHX.eq]
    have hc21 : Commute N₂ N₁ := by
      apply hmap_inj
      change (N₂ * N₁).map (algebraMap ℝ ℂ) = (N₁ * N₂).map (algebraMap ℝ ℂ)
      simp only [Matrix.map_mul, hN₂_map, hN₁_map]
      simp only [Matrix.smul_mul, Matrix.mul_smul, hHY.eq]
    intro s t hst
    fin_cases s <;> fin_cases t
    · exact absurd rfl hst
    · exact hc01
    · exact hc20.symm
    · exact hc01.symm
    · exact absurd rfl hst
    · exact hc21.symm
    · exact hc20
    · exact hc21
    · exact absurd rfl hst
  obtain ⟨U, r, s, hdim, hdiag⟩ := exists_specialOrthogonal_realNormalBlockDiag N hN_norm hN_comm
  have hU_mem := U.2
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_unitaryGroup_iff'] at hU_mem
  have hUU' : (U : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)ᵀ *
      (U : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) = 1 := hU_mem.1
  have hUU : (U : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) *
      (U : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)ᵀ = 1 := mul_eq_one_comm.mp hUU'
  obtain ⟨a₀, b₀, c₀, hD₀⟩ := (isRealNormalBlockDiag_iff _ _ _ _).mp (hdiag 0)
  obtain ⟨a₁, b₁, c₁, hD₁⟩ := (isRealNormalBlockDiag_iff _ _ _ _).mp (hdiag 1)
  obtain ⟨a₂, b₂, c₂, hD₂⟩ := (isRealNormalBlockDiag_iff _ _ _ _).mp (hdiag 2)
  have hD₀_skew : (realNormalBlockDiag r s hdim a₀ b₀ c₀)ᵀ =
      -realNormalBlockDiag r s hdim a₀ b₀ c₀ := by
    rw [← hD₀]
    simp [N, Matrix.transpose_mul, hN₀_skew, Matrix.mul_assoc]
  have hD₁_skew : (realNormalBlockDiag r s hdim a₁ b₁ c₁)ᵀ =
      -realNormalBlockDiag r s hdim a₁ b₁ c₁ := by
    rw [← hD₁]
    simp [N, Matrix.transpose_mul, hN₁_skew, Matrix.mul_assoc]
  have hD₂_symm : (realNormalBlockDiag r s hdim a₂ b₂ c₂)ᵀ =
      realNormalBlockDiag r s hdim a₂ b₂ c₂ := by
    rw [← hD₂]
    simp [N, Matrix.transpose_mul, hN₂_symm, Matrix.mul_assoc]
  have hD₀_b2 := skew_realNormalBlockDiag_eq_blockDiag2 hdim hD₀_skew
  have hD₁_b2 := skew_realNormalBlockDiag_eq_blockDiag2 hdim hD₁_skew
  have hD₂_diag := symm_realNormalBlockDiag_eq_diagonal hdim hD₂_symm
  let bX : Fin m → ℝ := fun p ↦ -(if hp : p.1 < r then b₀ ⟨p.1, hp⟩ else 0)
  let bY : Fin m → ℝ := fun p ↦ -(if hp : p.1 < r then b₁ ⟨p.1, hp⟩ else 0)
  let dH : Fin (2 * m) → ℝ := fun i ↦
    if hi : i.1 < 2 * r then a₂ ⟨i.1 / 2, by omega⟩ else c₂ ⟨i.1 - 2 * r, by omega⟩
  have hblk_mul : ∀ (v : ℝ) (p q : Fin 2),
      -Complex.I * (realNormalBlock2 0 v p q : ℂ) = imagHermitianBlock2 (-v) p q := by
    intro v p q
    fin_cases p <;> fin_cases q <;> simp
  refine ⟨U, bX, bY, dH, ?_, ?_, ?_⟩
  · have hIX := hN₀_map.symm.trans (conj_map_of_orthogonal_conj hUU hD₀)
    have hblock_X : (-Complex.I) • (realNormalBlockDiag r s hdim a₀ b₀ c₀).map
        (algebraMap ℝ ℂ) = blockDiag2 (fun p ↦ imagHermitianBlock2 (bX p)) := by
      rw [hD₀_b2, blockDiag2_map _ (map_zero _), blockDiag2_smul]
      ext i j
      simp only [blockDiag2_apply, Matrix.smul_apply, Matrix.map_apply, Complex.coe_algebraMap,
        smul_eq_mul, bX]
      split_ifs with hp
      · exact hblk_mul _ _ _
      · simpa only [neg_zero] using hblk_mul 0 _ _
      · rfl
    calc
      X = (-Complex.I) • (Complex.I • X) := by
        rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
      _ = _ := by
        rw [hIX, ← Matrix.smul_mul, ← Matrix.mul_smul, hblock_X]
  · have hIY := hN₁_map.symm.trans (conj_map_of_orthogonal_conj hUU hD₁)
    have hblock_Y : (-Complex.I) • (realNormalBlockDiag r s hdim a₁ b₁ c₁).map
        (algebraMap ℝ ℂ) = blockDiag2 (fun p ↦ imagHermitianBlock2 (bY p)) := by
      rw [hD₁_b2, blockDiag2_map _ (map_zero _), blockDiag2_smul]
      ext i j
      simp only [blockDiag2_apply, Matrix.smul_apply, Matrix.map_apply, Complex.coe_algebraMap,
        smul_eq_mul, bY]
      split_ifs with hp
      · exact hblk_mul _ _ _
      · simpa only [neg_zero] using hblk_mul 0 _ _
      · rfl
    calc
      Y = (-Complex.I) • (Complex.I • Y) := by
        rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
      _ = _ := by
        rw [hIY, ← Matrix.smul_mul, ← Matrix.mul_smul, hblock_Y]
  · have hIH := hN₂_map.symm.trans (conj_map_of_orthogonal_conj hUU hD₂)
    have hdiag_H : (realNormalBlockDiag r s hdim a₂ b₂ c₂).map (algebraMap ℝ ℂ) =
        Matrix.diagonal (fun i ↦ (dH i : ℂ)) := by
      rw [hD₂_diag]
      ext i j
      simp only [Matrix.map_apply, Complex.coe_algebraMap, Matrix.diagonal_apply, dH]
      split_ifs <;> simp
    rw [hIH, hdiag_H]

/-- Simultaneous special-orthogonal block diagonalization for a commuting
$\mathcal{K}^{(-,-,+)}$-symmetric triple $(X, Y, H)$, together with the block-commutativity
dichotomy $(b_{X,p} = 0 \land b_{Y,p} = 0) \lor d_{H,2p} = d_{H,2p+1}$ on each $2 \times 2$
block. -/
theorem exists_specialOrthogonal_conj_isConjSymmetricTriple {m : ℕ}
    {X Y H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ}
    (hSymm : IsConjSymmetricTriple X Y H)
    (hXY : Commute X Y) (hHX : Commute H X) (hHY : Commute H Y) :
    ∃ (U : Matrix.specialOrthogonalGroup (Fin (2 * m)) ℝ)
      (bX bY : Fin m → ℝ) (dH : Fin (2 * m) → ℝ),
      let UC : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
        (U : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ).map (algebraMap ℝ ℂ)
      X = UC * blockDiag2 (fun p ↦ imagHermitianBlock2 (bX p)) * UCᴴ ∧
      Y = UC * blockDiag2 (fun p ↦ imagHermitianBlock2 (bY p)) * UCᴴ ∧
      H = UC * Matrix.diagonal (fun i ↦ (dH i : ℂ)) * UCᴴ ∧
      ∀ p : Fin m, (bX p = 0 ∧ bY p = 0) ∨ dH ⟨2 * p.1, by omega⟩ = dH ⟨2 * p.1 + 1, by omega⟩ := by
  obtain ⟨hX, hY, hH, hXim, hYim, hHre⟩ := (isConjSymmetricTriple_iff_real_imag X Y H).mp hSymm
  obtain ⟨U, bX, bY, dH, hXU, hYU, hHU⟩ :=
    exists_specialOrthogonal_conj_imag_imag_real hX hY hH hXim hYim hHre hXY hHX hHY
  refine ⟨U, bX, bY, dH, hXU, hYU, hHU, ?_⟩
  let UR : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := U.1
  let UC : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := UR.map (algebraMap ℝ ℂ)
  have hU_mem := U.2
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_unitaryGroup_iff'] at hU_mem
  have hUU' : URᵀ * UR = 1 := hU_mem.1
  have hUCH : UCᴴ = URᵀ.map (algebraMap ℝ ℂ) := by
    ext i j
    simp [UC]
  have hUC_mul' : UCᴴ * UC = 1 := by
    rw [hUCH, ← Matrix.map_mul, hUU']
    ext i j; simp [Matrix.one_apply]; split_ifs <;> simp
  have hUC_mul : UC * UCᴴ = 1 := mul_eq_one_comm.mp hUC_mul'
  have hcomm_BX : Commute (Matrix.diagonal (fun i ↦ (dH i : ℂ)))
      (blockDiag2 (fun p ↦ imagHermitianBlock2 (bX p))) := by
    have hBX_eq : blockDiag2 (fun p ↦ imagHermitianBlock2 (bX p)) = UCᴴ * X * UC := by
      calc
        blockDiag2 (fun p ↦ imagHermitianBlock2 (bX p))
            = (UCᴴ * UC) * blockDiag2 (fun p ↦ imagHermitianBlock2 (bX p)) * (UCᴴ * UC) := by
          rw [hUC_mul', Matrix.one_mul, Matrix.mul_one]
        _ = UCᴴ * (UC * blockDiag2 (fun p ↦ imagHermitianBlock2 (bX p)) * UCᴴ) * UC := by
          simp [Matrix.mul_assoc]
        _ = UCᴴ * X * UC := by rw [← hXU]
    have hDH_eq : Matrix.diagonal (fun i ↦ (dH i : ℂ)) = UCᴴ * H * UC := by
      calc
        Matrix.diagonal (fun i ↦ (dH i : ℂ))
            = (UCᴴ * UC) * Matrix.diagonal (fun i ↦ (dH i : ℂ)) * (UCᴴ * UC) := by
          rw [hUC_mul', Matrix.one_mul, Matrix.mul_one]
        _ = UCᴴ * (UC * Matrix.diagonal (fun i ↦ (dH i : ℂ)) * UCᴴ) * UC := by
          simp [Matrix.mul_assoc]
        _ = UCᴴ * H * UC := by rw [← hHU]
    rw [hBX_eq, hDH_eq]
    change (UCᴴ * H * UC) * (UCᴴ * X * UC) = (UCᴴ * X * UC) * (UCᴴ * H * UC)
    calc
      (UCᴴ * H * UC) * (UCᴴ * X * UC)
          = UCᴴ * (H * (UC * UCᴴ) * X) * UC := by simp [Matrix.mul_assoc]
      _ = UCᴴ * (H * X) * UC := by rw [hUC_mul, Matrix.mul_one]
      _ = UCᴴ * (X * H) * UC := by rw [hHX.eq]
      _ = UCᴴ * (X * (UC * UCᴴ) * H) * UC := by rw [hUC_mul, Matrix.mul_one]
      _ = (UCᴴ * X * UC) * (UCᴴ * H * UC) := by simp [Matrix.mul_assoc]
  have hcomm_BY : Commute (Matrix.diagonal (fun i ↦ (dH i : ℂ)))
      (blockDiag2 (fun p ↦ imagHermitianBlock2 (bY p))) := by
    have hBY_eq : blockDiag2 (fun p ↦ imagHermitianBlock2 (bY p)) = UCᴴ * Y * UC := by
      calc
        blockDiag2 (fun p ↦ imagHermitianBlock2 (bY p))
            = (UCᴴ * UC) * blockDiag2 (fun p ↦ imagHermitianBlock2 (bY p)) * (UCᴴ * UC) := by
          rw [hUC_mul', Matrix.one_mul, Matrix.mul_one]
        _ = UCᴴ * (UC * blockDiag2 (fun p ↦ imagHermitianBlock2 (bY p)) * UCᴴ) * UC := by
          simp [Matrix.mul_assoc]
        _ = UCᴴ * Y * UC := by rw [← hYU]
    have hDH_eq : Matrix.diagonal (fun i ↦ (dH i : ℂ)) = UCᴴ * H * UC := by
      calc
        Matrix.diagonal (fun i ↦ (dH i : ℂ))
            = (UCᴴ * UC) * Matrix.diagonal (fun i ↦ (dH i : ℂ)) * (UCᴴ * UC) := by
          rw [hUC_mul', Matrix.one_mul, Matrix.mul_one]
        _ = UCᴴ * (UC * Matrix.diagonal (fun i ↦ (dH i : ℂ)) * UCᴴ) * UC := by
          simp [Matrix.mul_assoc]
        _ = UCᴴ * H * UC := by rw [← hHU]
    rw [hBY_eq, hDH_eq]
    change (UCᴴ * H * UC) * (UCᴴ * Y * UC) = (UCᴴ * Y * UC) * (UCᴴ * H * UC)
    calc
      (UCᴴ * H * UC) * (UCᴴ * Y * UC)
          = UCᴴ * (H * (UC * UCᴴ) * Y) * UC := by simp [Matrix.mul_assoc]
      _ = UCᴴ * (H * Y) * UC := by rw [hUC_mul, Matrix.mul_one]
      _ = UCᴴ * (Y * H) * UC := by rw [hHY.eq]
      _ = UCᴴ * (Y * (UC * UCᴴ) * H) * UC := by rw [hUC_mul, Matrix.mul_one]
      _ = (UCᴴ * Y * UC) * (UCᴴ * H * UC) := by simp [Matrix.mul_assoc]
  have h1 := (blockDiag2_imagHermitianBlock2_commute_diagonal_iff bX dH).mp hcomm_BX
  have h2 := (blockDiag2_imagHermitianBlock2_commute_diagonal_iff bY dH).mp hcomm_BY
  intro p
  rcases h1 p with hx0 | hdx
  · rcases h2 p with hy0 | hdy
    · exact Or.inl ⟨hx0, hy0⟩
    · exact Or.inr hdy
  · exact Or.inr hdx

end

end Papers.arxiv_2503_03948
