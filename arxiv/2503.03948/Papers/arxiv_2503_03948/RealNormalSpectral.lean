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

public import Papers.arxiv_2503_03948.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.Normal

/-!
# Real Normal Simultaneous Spectral Theorem

This module formalizes $2 \times 2$ real normal blocks, block-diagonal real normal normal forms,
and the simultaneous special-orthogonal block-diagonalization theorem for commuting real normal
matrices from Lee, Wong, Vaidya, Loring, and Cerjan, *Classification of Fragile Topology Enabled
by Matrix Homotopy* (`arXiv:2503.03948v1`).

## Source correspondence

* $2 \times 2$ real normal blocks $\begin{bmatrix} a & -b \\ b & a \end{bmatrix}$ and
  block-diagonal real normal normal forms (`realNormalBlock2`, `realNormalBlockDiag`,
  `IsRealNormalBlockDiag`): Section SI.C, Theorem SI.4.
* Simultaneous special-orthogonal block diagonalization of commuting real normal matrices
  (`exists_specialOrthogonal_realNormalBlockDiag`,
  `exists_specialOrthogonal_realNormalBlockDiag_factor`): Section SI.C, Theorem SI.4.
-/

namespace Papers.arxiv_2503_03948

open scoped InnerProductSpace Matrix

public section

/-! ### $2 \times 2$ real normal blocks and block-diagonal normal forms -/

/-- A $2 \times 2$ real normal block $\begin{bmatrix} a & -b \\ b & a \end{bmatrix}$
representing a complex-conjugate eigenvalue pair $a \pm i b$. -/
def realNormalBlock2 (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a, -b; b, a]

theorem realNormalBlock2_def (a b : ℝ) :
    realNormalBlock2 a b = !![a, -b; b, a] := by
  unfold realNormalBlock2
  rfl

@[simp]
theorem realNormalBlock2_zero_zero (a b : ℝ) : realNormalBlock2 a b 0 0 = a := by
  rw [realNormalBlock2_def]; rfl

@[simp]
theorem realNormalBlock2_zero_one (a b : ℝ) : realNormalBlock2 a b 0 1 = -b := by
  rw [realNormalBlock2_def]; rfl

@[simp]
theorem realNormalBlock2_one_zero (a b : ℝ) : realNormalBlock2 a b 1 0 = b := by
  rw [realNormalBlock2_def]; rfl

@[simp]
theorem realNormalBlock2_one_one (a b : ℝ) : realNormalBlock2 a b 1 1 = a := by
  rw [realNormalBlock2_def]; rfl

@[simp]
theorem realNormalBlock2_transpose (a b : ℝ) :
    (realNormalBlock2 a b)ᵀ = realNormalBlock2 a (-b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem realNormalBlock2_isStarNormal (a b : ℝ) :
    IsStarNormal (realNormalBlock2 a b) := by
  rw [isStarNormal_iff]
  change (realNormalBlock2 a b)ᵀ * realNormalBlock2 a b =
    realNormalBlock2 a b * (realNormalBlock2 a b)ᵀ
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem realNormalBlock2_diag_neg_one_conj (a b : ℝ) :
    !![(-1 : ℝ), 0; 0, 1] * realNormalBlock2 a b * !![(-1 : ℝ), 0; 0, 1] =
      realNormalBlock2 a (-b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

/-- Explicit $n \times n$ real normal block-diagonal matrix with $r$ blocks of size $2 \times 2$
given by `realNormalBlock2 (a p) (b p)` followed by $s$ diagonal entries `c q` ($2r + s = n$). -/
def realNormalBlockDiag {n : ℕ} (r s : ℕ) (hdim : 2 * r + s = n)
    (a b : Fin r → ℝ) (c : Fin s → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.1 < 2 * r then
      if hj : j.1 < 2 * r then
        if _ : i.1 / 2 = j.1 / 2 then
          realNormalBlock2 (a ⟨i.1 / 2, by omega⟩) (b ⟨i.1 / 2, by omega⟩)
            ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩
        else
          0
      else
        0
    else if hij : i = j then
      c ⟨i.1 - 2 * r, by omega⟩
    else
      0

theorem realNormalBlockDiag_def {n : ℕ} (r s : ℕ) (hdim : 2 * r + s = n)
    (a b : Fin r → ℝ) (c : Fin s → ℝ) :
    realNormalBlockDiag r s hdim a b c =
      Matrix.of fun i j ↦
        if hi : i.1 < 2 * r then
          if hj : j.1 < 2 * r then
            if _ : i.1 / 2 = j.1 / 2 then
              realNormalBlock2 (a ⟨i.1 / 2, by omega⟩) (b ⟨i.1 / 2, by omega⟩)
                ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩
            else
              0
          else
            0
        else if hij : i = j then
          c ⟨i.1 - 2 * r, by omega⟩
        else
          0 := by
  unfold realNormalBlockDiag
  rfl

/-- Predicate stating that an $n \times n$ real matrix is block-diagonal with $r$ blocks of
$2 \times 2$ real normal form $\begin{bmatrix} a_p & -b_p \\ b_p & a_p \end{bmatrix}$ and $s$
real $1 \times 1$ diagonal blocks ($2r + s = n$). -/
def IsRealNormalBlockDiag {n : ℕ} (r s : ℕ) (hdim : 2 * r + s = n)
    (D : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (a b : Fin r → ℝ) (c : Fin s → ℝ), D = realNormalBlockDiag r s hdim a b c

theorem isRealNormalBlockDiag_iff {n : ℕ} (r s : ℕ) (hdim : 2 * r + s = n)
    (D : Matrix (Fin n) (Fin n) ℝ) :
    IsRealNormalBlockDiag r s hdim D ↔
      ∃ (a b : Fin r → ℝ) (c : Fin s → ℝ), D = realNormalBlockDiag r s hdim a b c := by
  unfold IsRealNormalBlockDiag
  rfl

/-! ### Simultaneous real normal spectral theorem -/

private lemma isStarNormal_map_ofReal {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : IsStarNormal M) :
    IsStarNormal (M.map (algebraMap ℝ ℂ)) := by
  rw [isStarNormal_iff] at hM ⊢
  change (M.map (algebraMap ℝ ℂ))ᴴ * (M.map (algebraMap ℝ ℂ)) =
    (M.map (algebraMap ℝ ℂ)) * (M.map (algebraMap ℝ ℂ))ᴴ
  have hstar : (M.map (algebraMap ℝ ℂ))ᴴ = Mᵀ.map (algebraMap ℝ ℂ) := by
    ext i j
    simp
  rw [hstar, ← Matrix.map_mul, ← Matrix.map_mul]
  exact congrArg (Matrix.map · (algebraMap ℝ ℂ)) hM

private lemma real_mulVec_of_complex_mulVec {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℂ) (μ : ℂ)
    (hv : M.map (algebraMap ℝ ℂ) *ᵥ v = μ • v) :
    M *ᵥ (fun k ↦ (v k).re) = μ.re • (fun k ↦ (v k).re) - μ.im • (fun k ↦ (v k).im) ∧
    M *ᵥ (fun k ↦ (v k).im) = μ.im • (fun k ↦ (v k).re) + μ.re • (fun k ↦ (v k).im) := by
  constructor <;> ext k
  · have hk := congrArg Complex.re (congrFun hv k)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
      Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hk ⊢
    exact hk
  · have hk := congrArg Complex.im (congrFun hv k)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
      Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hk ⊢
    rw [hk, add_comm]

private lemma dotProduct_self_pos_of_ne_zero {n : ℕ} {w : Fin n → ℝ} (hw : w ≠ 0) :
    0 < w ⬝ᵥ w := by
  have hnonneg : 0 ≤ w ⬝ᵥ w := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (w k)
  refine lt_of_le_of_ne hnonneg (Ne.symm ?_)
  intro h0
  apply hw
  ext k
  simp only [dotProduct] at h0
  have hk := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (w i)).mp h0
    k (Finset.mem_univ k)
  exact mul_self_eq_zero.mp hk

private lemma exists_common_real_inv_subspace {ι : Type*} {m : ℕ}
    (N : ι → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hN : ∀ j, IsStarNormal (N j))
    (hC : Pairwise fun i j ↦ Commute (N i) (N j)) :
    (∃ (u : Fin (m + 1) → ℝ) (α : ι → ℝ),
      u ⬝ᵥ u = 1 ∧ (∀ j, N j *ᵥ u = α j • u) ∧ (∀ j, (N j)ᵀ *ᵥ u = α j • u)) ∨
    (∃ (u₀ u₁ : Fin (m + 1) → ℝ) (α β : ι → ℝ),
      u₀ ⬝ᵥ u₀ = 1 ∧ u₁ ⬝ᵥ u₁ = 1 ∧ u₀ ⬝ᵥ u₁ = 0 ∧
      (∀ j, N j *ᵥ u₀ = α j • u₀ - β j • u₁) ∧
      (∀ j, N j *ᵥ u₁ = β j • u₀ + α j • u₁) ∧
      (∀ j, (N j)ᵀ *ᵥ u₀ = α j • u₀ + β j • u₁) ∧
      (∀ j, (N j)ᵀ *ᵥ u₁ = -β j • u₀ + α j • u₁)) := by
  let A : ι → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    fun j ↦ (N j).map (algebraMap ℝ ℂ)
  have hA_norm : ∀ j, IsStarNormal (A j) := fun j ↦ isStarNormal_map_ofReal (hN j)
  have hA_comm : Pairwise fun i j ↦ Commute (A i) (A j) := by
    intro i j hij
    change A i * A j = A j * A i
    have h1 := congrArg (Matrix.map · (algebraMap ℝ ℂ)) (hC hij).eq
    rw [Matrix.map_mul, Matrix.map_mul] at h1
    exact h1
  obtain ⟨W, hW, d, hd⟩ :=
    TauCeti.exists_mem_unitaryGroup_forall_star_mul_mul_eq_diagonal A hA_norm hA_comm
  have hWW : W * star W = 1 := Matrix.mem_unitaryGroup_iff.mp hW
  have hWW' : star W * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW
  let v : Fin (m + 1) → ℂ := fun k ↦ W k 0
  let μ : ι → ℂ := fun j ↦ d j 0
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h00 := congrFun (congrFun hWW' 0) 0
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h00
    have hsum0 : ∑ k : Fin (m + 1), star (v k) * v k = 0 := by
      simp [hv0]
    change ∑ k : Fin (m + 1), star (v k) * v k = 1 at h00
    rw [hsum0] at h00
    exact zero_ne_one h00
  have hAv : ∀ j, A j *ᵥ v = μ j • v := by
    intro j
    have hmul : A j * W = W * Matrix.diagonal (d j) := by
      calc
        A j * W = (W * star W) * A j * W := by rw [hWW, Matrix.one_mul]
        _ = W * (star W * A j * W) := by simp [Matrix.mul_assoc]
        _ = W * Matrix.diagonal (d j) := by rw [hd j]
    ext k
    have hk := congrFun (congrFun hmul k) 0
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hk
    simp only [v, μ, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [hk, mul_comm]
  have hAtv : ∀ j, (N j)ᵀ.map (algebraMap ℝ ℂ) *ᵥ v = star (μ j) • v := by
    intro j
    have hstarA : star (A j) = (N j)ᵀ.map (algebraMap ℝ ℂ) := by
      ext a b
      simp [A]
    have hd_star : star W * (N j)ᵀ.map (algebraMap ℝ ℂ) * W = Matrix.diagonal (star (d j)) := by
      have h1 := congrArg star (hd j)
      simp only [star_mul, star_star, hstarA, ← Matrix.mul_assoc] at h1
      ext a b
      by_cases h : a = b
      · subst h
        have haa := congrFun (congrFun h1 a) a
        simp only [Matrix.star_apply, Matrix.diagonal_apply, ↓reduceIte, Pi.star_apply] at haa ⊢
        exact haa
      · have hab := congrFun (congrFun h1 a) b
        have hba : b ≠ a := Ne.symm h
        simp only [Matrix.star_apply, Matrix.diagonal_apply, h, hba, ↓reduceIte,
          star_zero] at hab ⊢
        exact hab
    have hmul : (N j)ᵀ.map (algebraMap ℝ ℂ) * W = W * Matrix.diagonal (star (d j)) := by
      calc
        (N j)ᵀ.map (algebraMap ℝ ℂ) * W
            = (W * star W) * (N j)ᵀ.map (algebraMap ℝ ℂ) * W := by rw [hWW, Matrix.one_mul]
        _ = W * (star W * (N j)ᵀ.map (algebraMap ℝ ℂ) * W) := by simp [Matrix.mul_assoc]
        _ = W * Matrix.diagonal (star (d j)) := by rw [hd_star]
    ext k
    have hk := congrFun (congrFun hmul k) 0
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hk
    simp only [v, μ, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [hk, Pi.star_apply, mul_comm]
  let x : Fin (m + 1) → ℝ := fun k ↦ (v k).re
  let y : Fin (m + 1) → ℝ := fun k ↦ (v k).im
  let α : ι → ℝ := fun j ↦ (μ j).re
  let β : ι → ℝ := fun j ↦ (μ j).im
  have hNx : ∀ j, N j *ᵥ x = α j • x - β j • y := fun j ↦
    (real_mulVec_of_complex_mulVec (N j) v (μ j) (hAv j)).1
  have hNy : ∀ j, N j *ᵥ y = β j • x + α j • y := fun j ↦
    (real_mulVec_of_complex_mulVec (N j) v (μ j) (hAv j)).2
  have hNtx : ∀ j, (N j)ᵀ *ᵥ x = α j • x + β j • y := by
    intro j
    have h := (real_mulVec_of_complex_mulVec (N j)ᵀ v (star (μ j)) (hAtv j)).1
    simpa [α, β, sub_neg_eq_add] using h
  have hNty : ∀ j, (N j)ᵀ *ᵥ y = -β j • x + α j • y := by
    intro j
    have h := (real_mulVec_of_complex_mulVec (N j)ᵀ v (star (μ j)) (hAtv j)).2
    simpa [α, β] using h
  have hxy_ne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hv_ne
    ext k
    apply Complex.ext
    · exact congrFun hboth.1 k
    · exact congrFun hboth.2 k
  by_cases hβ : ∀ j, β j = 0
  · left
    let w : Fin (m + 1) → ℝ := if x ≠ 0 then x else y
    have hw_ne : w ≠ 0 := by
      simp only [w]
      split_ifs with hx
      · exact hx
      · exact hxy_ne.resolve_left hx
    have hNw : ∀ j, N j *ᵥ w = α j • w := by
      intro j
      simp only [w]
      split_ifs
      · simp [hNx j, hβ j]
      · simp [hNy j, hβ j]
    have hNtw : ∀ j, (N j)ᵀ *ᵥ w = α j • w := by
      intro j
      simp only [w]
      split_ifs
      · simp [hNtx j, hβ j]
      · simp [hNty j, hβ j]
    have hww : 0 < w ⬝ᵥ w := dotProduct_self_pos_of_ne_zero hw_ne
    let c : ℝ := Real.sqrt (w ⬝ᵥ w)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr hww
    have hc_sq : c ^ 2 = w ⬝ᵥ w := Real.sq_sqrt (le_of_lt hww)
    refine ⟨(1 / c) • w, α, ?_, ?_, ?_⟩
    · simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
      calc
        (1 / c) * ((1 / c) * (w ⬝ᵥ w)) = (w ⬝ᵥ w) / c ^ 2 := by ring
        _ = 1 := by rw [hc_sq, div_self (ne_of_gt hww)]
    · intro j
      rw [Matrix.mulVec_smul, hNw j, smul_comm]
    · intro j
      rw [Matrix.mulVec_smul, hNtw j, smul_comm]
  · right
    push Not at hβ
    obtain ⟨j₀, hj₀⟩ := hβ
    have hA_star : A j₀ *ᵥ star v = star (μ j₀) • star v := by
      ext k
      have hk := congrArg star (congrFun (hAv j₀) k)
      simpa [A, Matrix.mulVec, dotProduct] using hk
    have hAt_star : (N j₀)ᵀ.map (algebraMap ℝ ℂ) *ᵥ star v = μ j₀ • star v := by
      ext k
      have hk := congrArg star (congrFun (hAtv j₀) k)
      simpa [Matrix.mulVec, dotProduct] using hk
    have hdot1 : star v ⬝ᵥ (A j₀ *ᵥ star v) = star (μ j₀) * (star v ⬝ᵥ star v) := by
      rw [hA_star, dotProduct_smul, smul_eq_mul]
    have hdot2 : star v ⬝ᵥ (A j₀ *ᵥ star v) = μ j₀ * (star v ⬝ᵥ star v) := by
      have htrans : (A j₀)ᵀ = (N j₀)ᵀ.map (algebraMap ℝ ℂ) := by
        ext a b
        rfl
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, htrans, hAt_star,
        smul_dotProduct, smul_eq_mul]
    have hμ_ne : μ j₀ ≠ star (μ j₀) := by
      intro heq
      have him := congrArg Complex.im heq
      simp only [RCLike.star_def, Complex.conj_im] at him
      exact hj₀ (by linarith)
    have hvv : star v ⬝ᵥ star v = 0 := by
      have hsub : (μ j₀ - star (μ j₀)) * (star v ⬝ᵥ star v) = 0 := by
        rw [sub_mul, ← hdot2, ← hdot1, sub_self]
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hμ_ne)
    have hxx_yy : x ⬝ᵥ x = y ⬝ᵥ y := by
      have hre := congrArg Complex.re hvv
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.mul_re,
        RCLike.star_def, Complex.conj_re, Complex.conj_im, mul_neg, neg_mul,
        neg_neg, Complex.zero_re] at hre
      have hsum : (∑ k : Fin (m + 1), x k * x k) - (∑ k : Fin (m + 1), y k * y k) = 0 := by
        rw [← Finset.sum_sub_distrib]
        exact hre
      exact sub_eq_zero.mp hsum
    have hxy : x ⬝ᵥ y = 0 := by
      have him := congrArg Complex.im hvv
      simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.mul_im,
        RCLike.star_def, Complex.conj_re, Complex.conj_im, mul_neg, neg_mul,
        Complex.zero_im] at him
      have hsum : (-2 : ℝ) * ∑ k : Fin (m + 1), x k * y k = 0 := by
        calc
          (-2 : ℝ) * ∑ k : Fin (m + 1), x k * y k
              = ∑ k : Fin (m + 1), (-((v k).re * (v k).im) + -((v k).im * (v k).re)) := by
                rw [Finset.mul_sum]
                congr 1
                ext k
                dsimp only [x, y]
                ring
          _ = 0 := him
      exact (mul_eq_zero.mp hsum).resolve_left (by norm_num)
    have hxx_pos : 0 < x ⬝ᵥ x := by
      rcases hxy_ne with hx | hy
      · exact dotProduct_self_pos_of_ne_zero hx
      · rw [hxx_yy]
        exact dotProduct_self_pos_of_ne_zero hy
    let c : ℝ := Real.sqrt (x ⬝ᵥ x)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr hxx_pos
    have hc_sq : c ^ 2 = x ⬝ᵥ x := Real.sq_sqrt (le_of_lt hxx_pos)
    refine ⟨(1 / c) • x, (1 / c) • y, α, β, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
      calc
        (1 / c) * ((1 / c) * (x ⬝ᵥ x)) = (x ⬝ᵥ x) / c ^ 2 := by ring
        _ = 1 := by rw [hc_sq, div_self (ne_of_gt hxx_pos)]
    · simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, ← hxx_yy]
      calc
        (1 / c) * ((1 / c) * (x ⬝ᵥ x)) = (x ⬝ᵥ x) / c ^ 2 := by ring
        _ = 1 := by rw [hc_sq, div_self (ne_of_gt hxx_pos)]
    · simp [dotProduct_smul, smul_dotProduct, hxy]
    · intro j
      rw [Matrix.mulVec_smul, hNx j, smul_sub, smul_comm (1 / c) (α j), smul_comm (1 / c) (β j)]
    · intro j
      rw [Matrix.mulVec_smul, hNy j, smul_add, smul_comm (1 / c) (β j), smul_comm (1 / c) (α j)]
    · intro j
      rw [Matrix.mulVec_smul, hNtx j, smul_add, smul_comm (1 / c) (α j), smul_comm (1 / c) (β j)]
    · intro j
      rw [Matrix.mulVec_smul, hNty j, smul_add, smul_comm (1 / c) (-β j), smul_comm (1 / c) (α j)]

private lemma exists_orthogonal_col0 {m : ℕ} (u : Fin (m + 1) → ℝ) (hu : u ⬝ᵥ u = 1) :
    ∃ Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ, Qᵀ * Q = 1 ∧ ∀ k, Q k 0 = u k := by
  let eu : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 u
  have heu : ‖eu‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simpa [eu, dotProduct, sq] using hu
  let s : Set (Fin (m + 1)) := {0}
  let f : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) := fun i ↦ if i = 0 then eu else 0
  have hon : Orthonormal ℝ (s.domRestrict f) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [s, Set.mem_singleton_iff] at hi hj
    subst hi hj
    simp [f, heu]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (by simp) hon
  have hb0 : b 0 = eu := by simpa [f] using hb 0 (Set.mem_singleton 0)
  refine ⟨Matrix.of fun i j ↦ (b j).ofLp i, ?_, fun k ↦ by simp [hb0, eu]⟩
  ext i j
  have hij := orthonormal_iff_ite.mp b.orthonormal i j
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at hij
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [← hij]
  congr 1
  ext k
  exact mul_comm _ _

private lemma exists_orthogonal_col01 {m : ℕ} (u₀ u₁ : Fin (m + 2) → ℝ)
    (hu₀ : u₀ ⬝ᵥ u₀ = 1) (hu₁ : u₁ ⬝ᵥ u₁ = 1) (hu₀₁ : u₀ ⬝ᵥ u₁ = 0) :
    ∃ Q : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ,
      Qᵀ * Q = 1 ∧ (∀ k, Q k 0 = u₀ k) ∧ (∀ k, Q k 1 = u₁ k) := by
  let eu₀ : EuclideanSpace ℝ (Fin (m + 2)) := WithLp.toLp 2 u₀
  let eu₁ : EuclideanSpace ℝ (Fin (m + 2)) := WithLp.toLp 2 u₁
  have heu₀ : ‖eu₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simpa [eu₀, dotProduct, sq] using hu₀
  have heu₁ : ‖eu₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simpa [eu₁, dotProduct, sq] using hu₁
  have hinner₀₁ : ⟪eu₀, eu₁⟫_ℝ = 0 := by
    simp only [eu₀, eu₁, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    rw [← hu₀₁]
    congr 1
    ext k
    exact mul_comm _ _
  have hinner₁₀ : ⟪eu₁, eu₀⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact hinner₀₁
  let s : Set (Fin (m + 2)) := {0, 1}
  let f : Fin (m + 2) → EuclideanSpace ℝ (Fin (m + 2)) := fun i ↦ if i = 0 then eu₀ else eu₁
  have h01 : (0 : Fin (m + 2)) ≠ 1 := Fin.ne_of_val_ne (by simp)
  have hon : Orthonormal ℝ (s.domRestrict f) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [s, Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · simp [f, heu₀]
    · simp [f, h01, hinner₀₁]
    · simp [f, hinner₁₀]
    · simp [f, heu₁]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (by simp) hon
  have hb0 : b 0 = eu₀ := by simpa [f] using hb 0 (by simp [s])
  have hb1 : b 1 = eu₁ := by simpa [f, h01] using hb 1 (by simp [s])
  refine ⟨Matrix.of fun i j ↦ (b j).ofLp i, ?_,
    fun k ↦ by simp [hb0, eu₀], fun k ↦ by simp [hb1, eu₁]⟩
  ext i j
  have hij := orthonormal_iff_ite.mp b.orthonormal i j
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at hij
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [← hij]
  congr 1
  ext k
  exact mul_comm _ _

private lemma orthogonal_submatrix_normal_commute {n m : ℕ} (f : Fin m ↪ Fin n)
    {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ}
    (h1 : IsStarNormal M₁) (hc : Commute M₁ M₂)
    (hblock1 : ∀ i j, i ∈ Set.range f → j ∉ Set.range f → M₁ i j = 0 ∧ M₁ j i = 0)
    (hblock2 : ∀ i j, i ∈ Set.range f → j ∉ Set.range f → M₂ i j = 0 ∧ M₂ j i = 0) :
    IsStarNormal (M₁.submatrix f f) ∧ Commute (M₁.submatrix f f) (M₂.submatrix f f) := by
  have hmul : ∀ (A B : Matrix (Fin n) (Fin n) ℝ),
      (∀ i j, i ∈ Set.range f → j ∉ Set.range f → A i j = 0 ∧ A j i = 0) →
      (A.submatrix f f) * (B.submatrix f f) = (A * B).submatrix f f := by
    intro A B hA
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    have hsum : ∑ c : Fin m, A (f a) (f c) * B (f c) (f b) =
        ∑ k ∈ Finset.univ.image f, A (f a) k * B k (f b) := by
      rw [Finset.sum_image fun x _ y _ hxy ↦ f.injective hxy]
    rw [hsum]
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    have hk_not : k ∉ Set.range f := by
      simpa using hk
    simp [(hA (f a) k ⟨a, rfl⟩ hk_not).1]
  have hT1 : (M₁.submatrix f f)ᵀ = M₁ᵀ.submatrix f f := rfl
  have hT_block1 : ∀ i j, i ∈ Set.range f → j ∉ Set.range f → M₁ᵀ i j = 0 ∧ M₁ᵀ j i = 0 :=
    fun i j hi hj ↦ ⟨(hblock1 i j hi hj).2, (hblock1 i j hi hj).1⟩
  refine ⟨?_, ?_⟩
  · rw [isStarNormal_iff] at h1 ⊢
    change (M₁.submatrix f f)ᵀ * (M₁.submatrix f f) = (M₁.submatrix f f) * (M₁.submatrix f f)ᵀ
    rw [hT1, hmul M₁ᵀ M₁ hT_block1, hmul M₁ M₁ᵀ hblock1]
    change (star M₁ * M₁).submatrix f f = (M₁ * star M₁).submatrix f f
    rw [h1]
  · change (M₁.submatrix f f) * (M₂.submatrix f f) = (M₂.submatrix f f) * (M₁.submatrix f f)
    rw [hmul M₁ M₂ hblock1, hmul M₂ M₁ hblock2, hc.eq]

private lemma exists_orthogonal_realNormalBlockDiag :
    ∀ (n : ℕ) {ι : Type*} (N : ι → Matrix (Fin n) (Fin n) ℝ),
      (∀ j, IsStarNormal (N j)) →
      (Pairwise fun i j ↦ Commute (N i) (N j)) →
      ∃ (U : Matrix (Fin n) (Fin n) ℝ) (r s : ℕ) (hdim : 2 * r + s = n),
        Uᵀ * U = 1 ∧ ∀ j, IsRealNormalBlockDiag r s hdim (Uᵀ * N j * U) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ι N hN hC
    cases n with
    | zero =>
      refine ⟨1, 0, 0, rfl, by simp, fun j ↦ ⟨fun p ↦ p.elim0, fun p ↦ p.elim0,
        fun p ↦ p.elim0, ?_⟩⟩
      ext i
      exact i.elim0
    | succ m =>
      rcases exists_common_real_inv_subspace N hN hC with
        ⟨u, α, hu, hNu, hNtu⟩ | ⟨u₀, u₁, α, β, hu₀, hu₁, hu₀₁, hNu₀, hNu₁, hNtu₀, hNtu₁⟩
      · obtain ⟨Q, hQQ, hQ0⟩ := exists_orthogonal_col0 u hu
        have hQ_block : ∀ j (i : Fin m),
            (Qᵀ * N j * Q) i.succ 0 = 0 ∧ (Qᵀ * N j * Q) 0 i.succ = 0 := by
          intro j i
          have hcol0 : ∀ k, (N j * Q) k 0 = α j * Q k 0 := by
            intro k
            have hk := congrFun (hNu j) k
            simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hQ0] using hk
          have hrow0 : ∀ k, (Qᵀ * N j) 0 k = α j * Q k 0 := by
            intro k
            have hk := congrFun (hNtu j) k
            simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hQ0, mul_comm] using hk
          have horth : (Qᵀ * Q) i.succ 0 = 0 ∧ (Qᵀ * Q) 0 i.succ = 0 := by
            rw [hQQ]
            simp [Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]
          constructor
          · calc
              (Qᵀ * N j * Q) i.succ 0 = ∑ k, Q k i.succ * (N j * Q) k 0 := by
                rw [Matrix.mul_assoc]
                simp only [Matrix.mul_apply, Matrix.transpose_apply]
              _ = α j * ∑ k, Q k i.succ * Q k 0 := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [hcol0]
                ring
              _ = α j * (Qᵀ * Q) i.succ 0 := by
                simp only [Matrix.mul_apply, Matrix.transpose_apply]
              _ = 0 := by rw [horth.1, mul_zero]
          · calc
              (Qᵀ * N j * Q) 0 i.succ = ∑ k, (Qᵀ * N j) 0 k * Q k i.succ := by
                simp only [Matrix.mul_apply]
              _ = α j * ∑ k, Q k 0 * Q k i.succ := by
                simp_rw [hrow0, mul_assoc, ← Finset.mul_sum]
              _ = α j * (Qᵀ * Q) 0 i.succ := by
                simp only [Matrix.mul_apply, Matrix.transpose_apply]
              _ = 0 := by rw [horth.2, mul_zero]
        have hQ_diag0 : ∀ j, (Qᵀ * N j * Q) 0 0 = α j := by
          intro j
          have hcol0 : ∀ k, (N j * Q) k 0 = α j * Q k 0 := by
            intro k
            have hk := congrFun (hNu j) k
            simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hQ0] using hk
          calc
            (Qᵀ * N j * Q) 0 0 = ∑ k, Q k 0 * (N j * Q) k 0 := by
              rw [Matrix.mul_assoc]
              simp only [Matrix.mul_apply, Matrix.transpose_apply]
            _ = α j * ∑ k, Q k 0 * Q k 0 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [hcol0]
              ring
            _ = α j * (Qᵀ * Q) 0 0 := by
              simp only [Matrix.mul_apply, Matrix.transpose_apply]
            _ = α j := by rw [hQQ]; simp
        let f : Fin m ↪ Fin (m + 1) := ⟨Fin.succ, Fin.succ_injective m⟩
        have h_conj_norm : ∀ j, IsStarNormal (Qᵀ * N j * Q) := by
          intro j
          have h1 := hN j
          rw [isStarNormal_iff] at h1 ⊢
          change (Qᵀ * N j * Q)ᵀ * (Qᵀ * N j * Q) = (Qᵀ * N j * Q) * (Qᵀ * N j * Q)ᵀ
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
          have hQQT : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQQ
          calc
            Qᵀ * ((N j)ᵀ * (Q * (Qᵀ * (N j * Q))))
                = Qᵀ * ((N j)ᵀ * ((Q * Qᵀ) * (N j * Q))) := by simp only [Matrix.mul_assoc]
            _ = Qᵀ * ((N j)ᵀ * N j) * Q := by
              rw [hQQT, Matrix.one_mul]; simp only [Matrix.mul_assoc]
            _ = Qᵀ * (N j * (N j)ᵀ) * Q := by
              have h1' : (N j)ᵀ * N j = N j * (N j)ᵀ := h1
              rw [h1']
            _ = Qᵀ * (N j * ((Q * Qᵀ) * ((N j)ᵀ * Q))) := by
              rw [hQQT, Matrix.one_mul]; simp only [Matrix.mul_assoc]
            _ = Qᵀ * (N j * (Q * (Qᵀ * ((N j)ᵀ * Q)))) := by simp only [Matrix.mul_assoc]
        have h_conj_comm : Pairwise fun i j ↦ Commute (Qᵀ * N i * Q) (Qᵀ * N j * Q) := by
          intro i j hij
          have hQQT : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQQ
          change (Qᵀ * N i * Q) * (Qᵀ * N j * Q) = (Qᵀ * N j * Q) * (Qᵀ * N i * Q)
          calc
            (Qᵀ * N i * Q) * (Qᵀ * N j * Q)
                = Qᵀ * (N i * (Q * Qᵀ) * N j) * Q := by simp [Matrix.mul_assoc]
            _ = Qᵀ * (N i * N j) * Q := by rw [hQQT, Matrix.mul_one]
            _ = Qᵀ * (N j * N i) * Q := by rw [(hC hij).eq]
            _ = Qᵀ * (N j * (Q * Qᵀ) * N i) * Q := by rw [hQQT, Matrix.mul_one]
            _ = (Qᵀ * N j * Q) * (Qᵀ * N i * Q) := by simp [Matrix.mul_assoc]
        let M : ι → Matrix (Fin m) (Fin m) ℝ := fun j ↦ (Qᵀ * N j * Q).submatrix f f
        have h_sub : ∀ j, IsStarNormal (M j) ∧
            ∀ k, j ≠ k → Commute (M j) (M k) := by
          intro j
          have hbj : ∀ a b, a ∈ Set.range f → b ∉ Set.range f →
              (Qᵀ * N j * Q) a b = 0 ∧ (Qᵀ * N j * Q) b a = 0 := by
            rintro a b ⟨i, rfl⟩ hb
            have hb0 : b = 0 := Fin.ext (by
              by_contra hne
              simp only [Fin.val_zero] at hne
              exact hb ⟨⟨b.1 - 1, by omega⟩, Fin.ext (by dsimp [f]; omega)⟩)
            subst hb0
            exact ⟨(hQ_block j i).1, (hQ_block j i).2⟩
          refine ⟨(orthogonal_submatrix_normal_commute f (h_conj_norm j)
            (Commute.refl _) hbj hbj).1, fun k hjk ↦ ?_⟩
          have hbk : ∀ a b, a ∈ Set.range f → b ∉ Set.range f →
              (Qᵀ * N k * Q) a b = 0 ∧ (Qᵀ * N k * Q) b a = 0 := by
            rintro a b ⟨i, rfl⟩ hb
            have hb0 : b = 0 := Fin.ext (by
              by_contra hne
              simp only [Fin.val_zero] at hne
              exact hb ⟨⟨b.1 - 1, by omega⟩, Fin.ext (by dsimp [f]; omega)⟩)
            subst hb0
            exact ⟨(hQ_block k i).1, (hQ_block k i).2⟩
          exact (orthogonal_submatrix_normal_commute f (h_conj_norm j)
            (h_conj_comm hjk) hbj hbk).2
        obtain ⟨U₁, r, s₁, hdim₁, hU₁U₁, hM_diag⟩ :=
          ih m (Nat.lt_succ_self m) M (fun j ↦ (h_sub j).1) (fun i j hij ↦ (h_sub i).2 j hij)
        let P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
          Matrix.of fun i j ↦
            if hi : i.1 = 0 then
              if hj : j.1 = m then 1 else 0
            else if hj : j.1 < m then
              U₁ ⟨i.1 - 1, by omega⟩ ⟨j.1, hj⟩
            else
              0
        have hP_col_m : ∀ k : Fin (m + 1),
            P k ⟨m, Nat.lt_succ_self m⟩ = if k = 0 then 1 else 0 := by
          intro k
          by_cases hk : k = 0
          · subst hk; simp [P]
          · simp [P, hk]
        have hP_col_lt : ∀ (k : Fin (m + 1)) (j₀ : Fin m),
            P k j₀.castSucc = if k = 0 then 0 else
              U₁ ⟨k.1 - 1, by have hk2 := k.2; have hj2 := j₀.2; omega⟩ j₀ := by
          intro k j₀
          by_cases hk : k = 0
          · subst hk; simp [P, Nat.ne_of_lt j₀.2]
          · simp [P, hk, j₀.2]
        have hPP : Pᵀ * P = 1 := by
          ext i j
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
          by_cases hi : i.1 = m <;> by_cases hj : j.1 = m
          · have hi_eq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hi
            have hj_eq : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hj
            have hij : i = j := hi_eq.trans hj_eq.symm
            rw [hi_eq, hj_eq]
            simp [hP_col_m]
          · have hi_eq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hi
            have hj_lt : j.1 < m := by omega
            have hj_eq : j = (⟨j.1, hj_lt⟩ : Fin m).castSucc := Fin.ext rfl
            have hij : i ≠ j := fun h ↦ hj (congrArg Fin.val h ▸ hi)
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), hi_eq, hj_eq, Fin.sum_univ_succ]
            simp only [hP_col_m, hP_col_lt, ↓reduceIte, Fin.succ_ne_zero, one_mul,
              zero_mul, Finset.sum_const_zero, add_zero]
          · have hi_lt : i.1 < m := by omega
            have hi_eq : i = (⟨i.1, hi_lt⟩ : Fin m).castSucc := Fin.ext rfl
            have hj_eq : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hj
            have hij : i ≠ j := fun h ↦ hi (congrArg Fin.val h ▸ hj)
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), hi_eq, hj_eq, Fin.sum_univ_succ]
            simp only [hP_col_m, hP_col_lt, ↓reduceIte, Fin.succ_ne_zero, zero_mul,
              mul_zero, Finset.sum_const_zero, add_zero]
          · have hi_lt : i.1 < m := by omega
            have hj_lt : j.1 < m := by omega
            have hi_eq : i = (⟨i.1, hi_lt⟩ : Fin m).castSucc := Fin.ext rfl
            have hj_eq : j = (⟨j.1, hj_lt⟩ : Fin m).castSucc := Fin.ext rfl
            have hU := congrFun (congrFun hU₁U₁ ⟨i.1, hi_lt⟩) ⟨j.1, hj_lt⟩
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hU
            rw [hi_eq, hj_eq, Fin.sum_univ_succ]
            simp only [hP_col_lt, ↓reduceIte, Fin.succ_ne_zero, Fin.val_succ,
              Nat.add_sub_cancel, zero_mul, zero_add]
            rw [hU]
            by_cases hij : i = j
            · subst hij; simp
            · have hij' : (⟨i.1, hi_lt⟩ : Fin m) ≠ ⟨j.1, hj_lt⟩ :=
                fun h ↦ hij (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
              simp [hij, hij']
        have h2r_le : 2 * r ≤ m := by omega
        refine ⟨Q * P, r, s₁ + 1, by omega, ?_, ?_⟩
        · calc
            (Q * P)ᵀ * (Q * P) = Pᵀ * (Qᵀ * Q) * P := by
              simp [Matrix.transpose_mul, Matrix.mul_assoc]
            _ = 1 := by rw [hQQ, Matrix.mul_one, hPP]
        · intro j
          obtain ⟨a, b, c₁, hMj⟩ := hM_diag j
          refine ⟨a, b, Fin.snoc c₁ (α j), ?_⟩
          have hconj : (Q * P)ᵀ * N j * (Q * P) = Pᵀ * (Qᵀ * N j * Q) * P := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
          rw [hconj, realNormalBlockDiag_def]
          ext i l
          by_cases hi_lt : i.1 < m <;> by_cases hl_lt : l.1 < m
          · have hi_eq : i = (⟨i.1, hi_lt⟩ : Fin m).castSucc := Fin.ext rfl
            have hl_eq : l = (⟨l.1, hl_lt⟩ : Fin m).castSucc := Fin.ext rfl
            have hlhs : (Pᵀ * (Qᵀ * N j * Q) * P) i l =
                (U₁ᵀ * M j * U₁) ⟨i.1, hi_lt⟩ ⟨l.1, hl_lt⟩ := by
              conv_lhs => rw [hi_eq, hl_eq]
              simp only [Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.submatrix_apply,
                f, Function.Embedding.coeFn_mk]
              rw [Fin.sum_univ_succ]
              simp only [hP_col_lt, ↓reduceIte, mul_zero, Fin.succ_ne_zero, Fin.val_succ,
                Nat.add_sub_cancel, zero_add]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [Fin.sum_univ_succ]
              simp
            rw [hlhs, hMj, realNormalBlockDiag_def]
            simp only [Matrix.of_apply]
            by_cases hi2 : i.1 < 2 * r
            · simp only [hi2, ↓reduceDIte]
            · simp only [hi2, ↓reduceDIte]
              by_cases hil : i = l
              · simp only [hil, ↓reduceDIte]
                have hidx : (⟨l.1 - 2 * r, by omega⟩ : Fin (s₁ + 1)) =
                    (⟨l.1 - 2 * r, by omega⟩ : Fin s₁).castSucc := Fin.ext rfl
                rw [hidx, Fin.snoc_castSucc]
              · have hil' : (⟨i.1, hi_lt⟩ : Fin m) ≠ ⟨l.1, hl_lt⟩ :=
                  fun h ↦ hil (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
                simp only [hil, hil', ↓reduceDIte]
          · have hl_m : l.1 = m := by omega
            have hl_not_2r : ¬ l.1 < 2 * r := by omega
            have hi_eq : i = (⟨i.1, hi_lt⟩ : Fin m).castSucc := Fin.ext rfl
            have hl_eq : l = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hl_m
            have hil : i ≠ l := fun h ↦ by
              have hval : i.1 = l.1 := congrArg Fin.val h
              omega
            have hlhs : (Pᵀ * (Qᵀ * N j * Q) * P) i l = 0 := by
              rw [hi_eq, hl_eq, Matrix.mul_apply, Fin.sum_univ_succ]
              simp only [hP_col_m, ↓reduceIte, mul_one, Fin.succ_ne_zero, mul_zero,
                Finset.sum_const_zero, add_zero]
              rw [Matrix.mul_apply, Fin.sum_univ_succ]
              simp only [Matrix.transpose_apply, hP_col_lt, ↓reduceIte, zero_mul,
                Fin.succ_ne_zero, zero_add]
              exact Finset.sum_eq_zero fun x _ ↦ by rw [(hQ_block j x).1, mul_zero]
            rw [hlhs]
            simp only [Matrix.of_apply, hl_not_2r, hil, ↓reduceDIte]
            split_ifs <;> rfl
          · have hi_m : i.1 = m := by omega
            have hi_not_2r : ¬ i.1 < 2 * r := by omega
            have hi_eq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hi_m
            have hl_eq : l = (⟨l.1, hl_lt⟩ : Fin m).castSucc := Fin.ext rfl
            have hil : i ≠ l := fun h ↦ by
              have hval : i.1 = l.1 := congrArg Fin.val h
              omega
            have hlhs : (Pᵀ * (Qᵀ * N j * Q) * P) i l = 0 := by
              rw [hi_eq, hl_eq, Matrix.mul_apply, Fin.sum_univ_succ]
              simp only [hP_col_lt, ↓reduceIte, mul_zero, Fin.succ_ne_zero, zero_add]
              refine Finset.sum_eq_zero fun x _ ↦ ?_
              have hrow : (Pᵀ * (Qᵀ * N j * Q)) ⟨m, Nat.lt_succ_self m⟩ x.succ =
                  (Qᵀ * N j * Q) 0 x.succ := by
                rw [Matrix.mul_apply, Fin.sum_univ_succ]
                simp only [Matrix.transpose_apply, hP_col_m, ↓reduceIte, one_mul,
                  Fin.succ_ne_zero, zero_mul, Finset.sum_const_zero, add_zero]
              rw [hrow, (hQ_block j x).2, zero_mul]
            rw [hlhs]
            simp only [Matrix.of_apply, hi_not_2r, hil, ↓reduceDIte]
          · have hi_m : i.1 = m := by omega
            have hl_m : l.1 = m := by omega
            have hi_not_2r : ¬ i.1 < 2 * r := by omega
            have hi_eq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hi_m
            have hl_eq : l = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hl_m
            have hil : i = l := hi_eq.trans hl_eq.symm
            have hlhs : (Pᵀ * (Qᵀ * N j * Q) * P) i l = α j := by
              rw [hi_eq, hl_eq]
              have hP_left : (Pᵀ * (Qᵀ * N j * Q)) ⟨m, Nat.lt_succ_self m⟩ 0 =
                  (Qᵀ * N j * Q) 0 0 := by
                simp only [Matrix.mul_apply, Matrix.transpose_apply]
                rw [Fin.sum_univ_succ]
                simp only [hP_col_m, ↓reduceIte, one_mul, Fin.succ_ne_zero, zero_mul,
                  Finset.sum_const_zero, add_zero]
              rw [Matrix.mul_apply, Fin.sum_univ_succ]
              simp only [hP_col_m, ↓reduceIte, mul_one, Fin.succ_ne_zero, mul_zero,
                Finset.sum_const_zero, add_zero]
              rw [hP_left, hQ_diag0 j]
            rw [hlhs]
            simp only [Matrix.of_apply, hi_not_2r, ↓reduceDIte]
            split_ifs
            have hidx : (⟨i.1 - 2 * r, by omega⟩ : Fin (s₁ + 1)) = Fin.last s₁ :=
              Fin.ext (by simp; omega)
            rw [hidx, Fin.snoc_last]
      · have hm_ne : m ≠ 0 := by
          rintro rfl
          simp only [dotProduct, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
            add_zero] at hu₀ hu₁ hu₀₁
          rcases mul_eq_zero.mp hu₀₁ with h0 | h1
          · rw [h0, zero_mul] at hu₀; norm_num at hu₀
          · rw [h1, zero_mul] at hu₁; norm_num at hu₁
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        obtain ⟨Q, hQQ, hQ0, hQ1⟩ := exists_orthogonal_col01 u₀ u₁ hu₀ hu₁ hu₀₁
        have hcol0 : ∀ j k, (N j * Q) k 0 = α j * Q k 0 - β j * Q k 1 := by
          intro j k
          have hk := congrFun (hNu₀ j) k
          simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hQ0, hQ1] using hk
        have hcol1 : ∀ j k, (N j * Q) k 1 = β j * Q k 0 + α j * Q k 1 := by
          intro j k
          have hk := congrFun (hNu₁ j) k
          simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hQ0, hQ1] using hk
        have hrow0 : ∀ j k, (Qᵀ * N j) 0 k = α j * Q k 0 + β j * Q k 1 := by
          intro j k
          have hk := congrFun (hNtu₀ j) k
          simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hQ0, hQ1, mul_comm] using hk
        have hrow1 : ∀ j k, (Qᵀ * N j) 1 k = -β j * Q k 0 + α j * Q k 1 := by
          intro j k
          have hk := congrFun (hNtu₁ j) k
          simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hQ0, hQ1, mul_comm] using hk
        have h01_ne : (0 : Fin (m' + 1 + 1)) ≠ 1 := Fin.ne_of_val_ne (by simp)
        have h10_ne : (1 : Fin (m' + 1 + 1)) ≠ 0 := h01_ne.symm
        have hQ_00 : ∀ j, (Qᵀ * N j * Q) 0 0 = α j := by
          intro j
          have h00 := congrFun (congrFun hQQ 0) 0
          have h01 := congrFun (congrFun hQQ 0) 1
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h00
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_ne h01_ne] at h01
          calc
            (Qᵀ * N j * Q) 0 0 = ∑ k, Q k 0 * (N j * Q) k 0 := by
              rw [Matrix.mul_assoc]
              simp only [Matrix.mul_apply, Matrix.transpose_apply]
            _ = α j * (∑ k, Q k 0 * Q k 0) - β j * (∑ k, Q k 0 * Q k 1) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [hcol0]
              ring
            _ = α j := by rw [h00, h01]; ring
        have hQ_10 : ∀ j, (Qᵀ * N j * Q) 1 0 = -β j := by
          intro j
          have h10 := congrFun (congrFun hQQ 1) 0
          have h11 := congrFun (congrFun hQQ 1) 1
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_ne h10_ne] at h10
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h11
          calc
            (Qᵀ * N j * Q) 1 0 = ∑ k, Q k 1 * (N j * Q) k 0 := by
              rw [Matrix.mul_assoc]
              simp only [Matrix.mul_apply, Matrix.transpose_apply]
            _ = α j * (∑ k, Q k 1 * Q k 0) - β j * (∑ k, Q k 1 * Q k 1) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [hcol0]
              ring
            _ = -β j := by rw [h10, h11]; ring
        have hQ_01 : ∀ j, (Qᵀ * N j * Q) 0 1 = β j := by
          intro j
          have h00 := congrFun (congrFun hQQ 0) 0
          have h01 := congrFun (congrFun hQQ 0) 1
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h00
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_ne h01_ne] at h01
          calc
            (Qᵀ * N j * Q) 0 1 = ∑ k, Q k 0 * (N j * Q) k 1 := by
              rw [Matrix.mul_assoc]
              simp only [Matrix.mul_apply, Matrix.transpose_apply]
            _ = β j * (∑ k, Q k 0 * Q k 0) + α j * (∑ k, Q k 0 * Q k 1) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [hcol1]
              ring
            _ = β j := by rw [h00, h01]; ring
        have hQ_11 : ∀ j, (Qᵀ * N j * Q) 1 1 = α j := by
          intro j
          have h10 := congrFun (congrFun hQQ 1) 0
          have h11 := congrFun (congrFun hQQ 1) 1
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_ne h10_ne] at h10
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h11
          calc
            (Qᵀ * N j * Q) 1 1 = ∑ k, Q k 1 * (N j * Q) k 1 := by
              rw [Matrix.mul_assoc]
              simp only [Matrix.mul_apply, Matrix.transpose_apply]
            _ = β j * (∑ k, Q k 1 * Q k 0) + α j * (∑ k, Q k 1 * Q k 1) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [hcol1]
              ring
            _ = α j := by rw [h10, h11]; ring
        let f : Fin m' ↪ Fin (m' + 1 + 1) :=
          ⟨fun i ↦ ⟨i.1 + 2, by omega⟩, fun a b h ↦ Fin.ext (by
            have := congrArg Fin.val h
            dsimp at this
            omega)⟩
        have hf_val : ∀ i : Fin m', (f i).1 = i.1 + 2 := fun _ ↦ rfl
        have hQ_off : ∀ j (i : Fin m'),
            (Qᵀ * N j * Q) (f i) 0 = 0 ∧ (Qᵀ * N j * Q) (f i) 1 = 0 ∧
            (Qᵀ * N j * Q) 0 (f i) = 0 ∧ (Qᵀ * N j * Q) 1 (f i) = 0 := by
          intro j i
          have hi0 : f i ≠ 0 := fun h ↦ by
            have := congrArg Fin.val h
            rw [hf_val] at this
            exact absurd this (by simp)
          have hi1 : f i ≠ 1 := fun h ↦ by
            have := congrArg Fin.val h
            rw [hf_val] at this
            have h1 : (1 : Fin (m' + 1 + 1)).1 = 1 :=
              Nat.mod_eq_of_lt (by omega : 1 < m' + 1 + 1)
            omega
          have h_i0 : ∑ k, Q k (f i) * Q k 0 = 0 := by
            have h := congrFun (congrFun hQQ (f i)) 0
            simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_ne hi0] using h
          have h_i1 : ∑ k, Q k (f i) * Q k 1 = 0 := by
            have h := congrFun (congrFun hQQ (f i)) 1
            simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_ne hi1] using h
          have h_0i : ∑ k, Q k 0 * Q k (f i) = 0 := by
            have h := congrFun (congrFun hQQ 0) (f i)
            simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_ne hi0.symm] using h
          have h_1i : ∑ k, Q k 1 * Q k (f i) = 0 := by
            have h := congrFun (congrFun hQQ 1) (f i)
            simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_ne hi1.symm] using h
          refine ⟨?_, ?_, ?_, ?_⟩
          · calc
              (Qᵀ * N j * Q) (f i) 0 = ∑ k, Q k (f i) * (N j * Q) k 0 := by
                rw [Matrix.mul_assoc]
                simp only [Matrix.mul_apply, Matrix.transpose_apply]
              _ = α j * (∑ k, Q k (f i) * Q k 0) - β j * (∑ k, Q k (f i) * Q k 1) := by
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [hcol0]
                ring
              _ = 0 := by rw [h_i0, h_i1]; ring
          · calc
              (Qᵀ * N j * Q) (f i) 1 = ∑ k, Q k (f i) * (N j * Q) k 1 := by
                rw [Matrix.mul_assoc]
                simp only [Matrix.mul_apply, Matrix.transpose_apply]
              _ = β j * (∑ k, Q k (f i) * Q k 0) + α j * (∑ k, Q k (f i) * Q k 1) := by
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [hcol1]
                ring
              _ = 0 := by rw [h_i0, h_i1]; ring
          · calc
              (Qᵀ * N j * Q) 0 (f i) = ∑ k, (Qᵀ * N j) 0 k * Q k (f i) := by
                simp only [Matrix.mul_apply]
              _ = α j * (∑ k, Q k 0 * Q k (f i)) + β j * (∑ k, Q k 1 * Q k (f i)) := by
                simp_rw [hrow0, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
              _ = 0 := by rw [h_0i, h_1i]; ring
          · calc
              (Qᵀ * N j * Q) 1 (f i) = ∑ k, (Qᵀ * N j) 1 k * Q k (f i) := by
                simp only [Matrix.mul_apply]
              _ = -β j * (∑ k, Q k 0 * Q k (f i)) + α j * (∑ k, Q k 1 * Q k (f i)) := by
                simp_rw [hrow1, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
              _ = 0 := by rw [h_0i, h_1i]; ring
        have h_conj_norm : ∀ j, IsStarNormal (Qᵀ * N j * Q) := by
          intro j
          have h1 := hN j
          rw [isStarNormal_iff] at h1 ⊢
          change (Qᵀ * N j * Q)ᵀ * (Qᵀ * N j * Q) = (Qᵀ * N j * Q) * (Qᵀ * N j * Q)ᵀ
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
          have hQQT : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQQ
          calc
            Qᵀ * ((N j)ᵀ * (Q * (Qᵀ * (N j * Q))))
                = Qᵀ * ((N j)ᵀ * ((Q * Qᵀ) * (N j * Q))) := by simp only [Matrix.mul_assoc]
            _ = Qᵀ * ((N j)ᵀ * N j) * Q := by
              rw [hQQT, Matrix.one_mul]; simp only [Matrix.mul_assoc]
            _ = Qᵀ * (N j * (N j)ᵀ) * Q := by
              have h1' : (N j)ᵀ * N j = N j * (N j)ᵀ := h1
              rw [h1']
            _ = Qᵀ * (N j * ((Q * Qᵀ) * ((N j)ᵀ * Q))) := by
              rw [hQQT, Matrix.one_mul]; simp only [Matrix.mul_assoc]
            _ = Qᵀ * (N j * (Q * (Qᵀ * ((N j)ᵀ * Q)))) := by simp only [Matrix.mul_assoc]
        have h_conj_comm : Pairwise fun i j ↦ Commute (Qᵀ * N i * Q) (Qᵀ * N j * Q) := by
          intro i j hij
          have hQQT : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQQ
          change (Qᵀ * N i * Q) * (Qᵀ * N j * Q) = (Qᵀ * N j * Q) * (Qᵀ * N i * Q)
          calc
            (Qᵀ * N i * Q) * (Qᵀ * N j * Q)
                = Qᵀ * (N i * (Q * Qᵀ) * N j) * Q := by simp [Matrix.mul_assoc]
            _ = Qᵀ * (N i * N j) * Q := by rw [hQQT, Matrix.mul_one]
            _ = Qᵀ * (N j * N i) * Q := by rw [(hC hij).eq]
            _ = Qᵀ * (N j * (Q * Qᵀ) * N i) * Q := by rw [hQQT, Matrix.mul_one]
            _ = (Qᵀ * N j * Q) * (Qᵀ * N i * Q) := by simp [Matrix.mul_assoc]
        let M : ι → Matrix (Fin m') (Fin m') ℝ := fun j ↦ (Qᵀ * N j * Q).submatrix f f
        have h_sub : ∀ j, IsStarNormal (M j) ∧ ∀ k, j ≠ k → Commute (M j) (M k) := by
          intro j
          have hbj : ∀ a b, a ∈ Set.range f → b ∉ Set.range f →
              (Qᵀ * N j * Q) a b = 0 ∧ (Qᵀ * N j * Q) b a = 0 := by
            rintro a b ⟨i, rfl⟩ hb
            have hb01 : b = 0 ∨ b = 1 := by
              have hb_lt : b.1 < 2 := by
                by_contra hge
                have hb2 := b.2
                exact hb ⟨⟨b.1 - 2, by omega⟩,
                  Fin.ext (show (b.1 - 2) + 2 = b.1 by omega)⟩
              have : b.1 = 0 ∨ b.1 = 1 := by omega
              rcases this with h0 | h1
              · left; exact Fin.ext h0
              · right; exact Fin.ext h1
            rcases hb01 with rfl | rfl
            · exact ⟨(hQ_off j i).1, (hQ_off j i).2.2.1⟩
            · exact ⟨(hQ_off j i).2.1, (hQ_off j i).2.2.2⟩
          refine ⟨(orthogonal_submatrix_normal_commute f (h_conj_norm j)
            (Commute.refl _) hbj hbj).1, fun k hjk ↦ ?_⟩
          have hbk : ∀ a b, a ∈ Set.range f → b ∉ Set.range f →
              (Qᵀ * N k * Q) a b = 0 ∧ (Qᵀ * N k * Q) b a = 0 := by
            rintro a b ⟨i, rfl⟩ hb
            have hb01 : b = 0 ∨ b = 1 := by
              have hb_lt : b.1 < 2 := by
                by_contra hge
                have hb2 := b.2
                exact hb ⟨⟨b.1 - 2, by omega⟩,
                  Fin.ext (show (b.1 - 2) + 2 = b.1 by omega)⟩
              have : b.1 = 0 ∨ b.1 = 1 := by omega
              rcases this with h0 | h1
              · left; exact Fin.ext h0
              · right; exact Fin.ext h1
            rcases hb01 with rfl | rfl
            · exact ⟨(hQ_off k i).1, (hQ_off k i).2.2.1⟩
            · exact ⟨(hQ_off k i).2.1, (hQ_off k i).2.2.2⟩
          exact (orthogonal_submatrix_normal_commute f (h_conj_norm j)
            (h_conj_comm hjk) hbj hbk).2
        obtain ⟨U₁, r₁, s, hdim₁, hU₁U₁, hM_diag⟩ :=
          ih m' (by omega) M (fun j ↦ (h_sub j).1) (fun i j hij ↦ (h_sub i).2 j hij)
        let P : Matrix (Fin (m' + 1 + 1)) (Fin (m' + 1 + 1)) ℝ :=
          Matrix.of fun i j ↦
            if hi : i.1 < 2 then
              if hj : j.1 < 2 then
                if i = j then 1 else 0
              else 0
            else if hj : 2 ≤ j.1 then
              U₁ ⟨i.1 - 2, by omega⟩ ⟨j.1 - 2, by omega⟩
            else 0
        have hP_col0 : ∀ k : Fin (m' + 1 + 1), P k 0 = if k = 0 then 1 else 0 := by
          intro k
          by_cases hk : k = 0
          · subst hk; simp [P]
          · simp [P, hk]
        have hP_col1 : ∀ k : Fin (m' + 1 + 1), P k 1 = if k = 1 then 1 else 0 := by
          intro k
          by_cases hk : k = 1
          · subst hk; simp [P]
          · simp [P, hk]
        have hP_col_ge2 : ∀ (k : Fin (m' + 1 + 1)) (j₀ : Fin m'),
            P k (f j₀) =
              if k.1 < 2 then 0 else U₁ ⟨k.1 - 2, by
                have hk2 := k.2; have hj2 := j₀.2; omega⟩ j₀ := by
          intro k j₀
          have hfj_val : (f j₀).1 = j₀.1 + 2 := hf_val j₀
          have hfj_ge2 : 2 ≤ (f j₀).1 := by omega
          have hfj_not_lt2 : ¬ (f j₀).1 < 2 := by omega
          by_cases hk2 : k.1 < 2
          · simp only [P, Matrix.of_apply, hk2, hfj_not_lt2, ↓reduceDIte, ↓reduceIte]
          · have hidx : (⟨(f j₀).1 - 2, by have hj2 := (f j₀).2; omega⟩ : Fin m') = j₀ :=
              Fin.ext (show (f j₀).1 - 2 = j₀.1 by rw [hfj_val]; omega)
            simp only [P, Matrix.of_apply, hk2, hfj_ge2, ↓reduceDIte, ↓reduceIte, hidx]
        have hPP : Pᵀ * P = 1 := by
          ext i j
          simp only [Matrix.mul_apply, Matrix.transpose_apply, P, Matrix.of_apply,
            Matrix.one_apply]
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
          by_cases hi : i.1 < 2 <;> by_cases hj : j.1 < 2
          · have hi_cases : i = 0 ∨ i = 1 := by
              have : i.1 = 0 ∨ i.1 = 1 := by omega
              rcases this with h0 | h1
              · left; exact Fin.ext h0
              · right; exact Fin.ext h1
            have hj_cases : j = 0 ∨ j = 1 := by
              have : j.1 = 0 ∨ j.1 = 1 := by omega
              rcases this with h0 | h1
              · left; exact Fin.ext h0
              · right; exact Fin.ext h1
            rcases hi_cases with rfl | rfl <;> rcases hj_cases with rfl | rfl <;> simp
          · have hij : i ≠ j := fun h ↦ hj (congrArg Fin.val h ▸ hi)
            simp [hi, hj, hij]
          · have hij : i ≠ j := fun h ↦ hi (congrArg Fin.val h ▸ hj)
            simp [hi, hj, hij]
          · have hi2 : 2 ≤ i.1 := by omega
            have hj2 : 2 ≤ j.1 := by omega
            have hU := congrFun (congrFun hU₁U₁ ⟨i.1 - 2, by omega⟩) ⟨j.1 - 2, by omega⟩
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hU
            simp only [Fin.val_zero, Nat.ofNat_pos, ↓reduceDIte, Fin.val_succ, zero_add,
              Nat.one_lt_ofNat, hi, hj, hi2, hj2, zero_mul, zero_add]
            by_cases hij : i = j
            · subst hij
              simp [hU]
            · have hij' : (⟨i.1 - 2, by omega⟩ : Fin m') ≠ ⟨j.1 - 2, by omega⟩ :=
                fun h ↦ hij (Fin.ext (by
                  have := congrArg (Fin.val : Fin m' → ℕ) h; dsimp at this; omega))
              simp [hij, hij', hU]
        have hPA_row0 : ∀ (A : Matrix (Fin (m' + 1 + 1)) (Fin (m' + 1 + 1)) ℝ) k,
            (Pᵀ * A) 0 k = A 0 k := by
          intro A k
          simp only [Matrix.mul_apply, Matrix.transpose_apply]
          rw [Fin.sum_univ_succ]
          simp only [hP_col0, ↓reduceIte, one_mul, Fin.succ_ne_zero, zero_mul,
            Finset.sum_const_zero, add_zero]
        have hPA_row1 : ∀ (A : Matrix (Fin (m' + 1 + 1)) (Fin (m' + 1 + 1)) ℝ) k,
            (Pᵀ * A) 1 k = A 1 k := by
          intro A k
          rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
          simp only [Matrix.transpose_apply, hP_col1, h01_ne, ↓reduceIte, zero_mul, zero_add,
            Fin.succ_zero_eq_one, one_mul]
          have hrest : ∑ x : Fin m',
              (if x.succ.succ = 1 then (1 : ℝ) else 0) * A x.succ.succ k = 0 :=
            Finset.sum_eq_zero fun x _ ↦ by
              have hx1 : x.succ.succ ≠ 1 := fun h ↦ by
                have hval := congrArg Fin.val h
                simp at hval
              simp [hx1]
          rw [hrest, add_zero]
        have hAP_col0 : ∀ (A : Matrix (Fin (m' + 1 + 1)) (Fin (m' + 1 + 1)) ℝ) k,
            (A * P) k 0 = A k 0 := by
          intro A k
          simp only [Matrix.mul_apply]
          rw [Fin.sum_univ_succ]
          simp only [hP_col0, ↓reduceIte, mul_one, Fin.succ_ne_zero, mul_zero,
            Finset.sum_const_zero, add_zero]
        have hAP_col1 : ∀ (A : Matrix (Fin (m' + 1 + 1)) (Fin (m' + 1 + 1)) ℝ) k,
            (A * P) k 1 = A k 1 := by
          intro A k
          rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
          simp only [hP_col1, h01_ne, ↓reduceIte, mul_zero, zero_add, Fin.succ_zero_eq_one,
            mul_one]
          have hrest : ∑ x : Fin m',
              A k x.succ.succ * (if x.succ.succ = 1 then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun x _ ↦ by
              have hx1 : x.succ.succ ≠ 1 := fun h ↦ by
                have hval := congrArg Fin.val h
                simp at hval
              simp [hx1]
          rw [hrest, add_zero]
        have hPA_row_ge2 : ∀ (A : Matrix (Fin (m' + 1 + 1)) (Fin (m' + 1 + 1)) ℝ)
            (i₀ : Fin m') k, (Pᵀ * A) (f i₀) k = ∑ x : Fin m', U₁ x i₀ * A (f x) k := by
          intro A i₀ k
          rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
          simp only [Matrix.transpose_apply, Fin.succ_zero_eq_one]
          have h0 : P 0 (f i₀) = 0 := by rw [hP_col_ge2]; simp
          have h1 : P 1 (f i₀) = 0 := by rw [hP_col_ge2]; simp
          rw [h0, h1, zero_mul, zero_mul, zero_add, zero_add]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have hfx : x.succ.succ = f x := Fin.ext (by rw [hf_val]; simp)
          have hnot : ¬ (f x).1 < 2 := by rw [hf_val]; omega
          rw [hfx, hP_col_ge2, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
          congr 2
        have hAP_col_ge2 : ∀ (A : Matrix (Fin (m' + 1 + 1)) (Fin (m' + 1 + 1)) ℝ)
            k (l₀ : Fin m'), (A * P) k (f l₀) = ∑ x : Fin m', A k (f x) * U₁ x l₀ := by
          intro A k l₀
          rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
          simp only [Fin.succ_zero_eq_one]
          have h0 : P 0 (f l₀) = 0 := by rw [hP_col_ge2]; simp
          have h1 : P 1 (f l₀) = 0 := by rw [hP_col_ge2]; simp
          rw [h0, h1, mul_zero, mul_zero, zero_add, zero_add]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have hfx : x.succ.succ = f x := Fin.ext (by rw [hf_val]; simp)
          have hnot : ¬ (f x).1 < 2 := by rw [hf_val]; omega
          rw [hfx, hP_col_ge2, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
          congr 2
        have h0_2r : (0 : ℕ) < 2 * (r₁ + 1) := by omega
        have h1_2r : (1 : ℕ) < 2 * (r₁ + 1) := by omega
        refine ⟨Q * P, r₁ + 1, s, by omega, ?_, ?_⟩
        · calc
            (Q * P)ᵀ * (Q * P) = Pᵀ * (Qᵀ * Q) * P := by
              simp [Matrix.transpose_mul, Matrix.mul_assoc]
            _ = 1 := by rw [hQQ, Matrix.mul_one, hPP]
        · intro j
          obtain ⟨a₁, b₁, c, hMj⟩ := hM_diag j
          refine ⟨Fin.cons (α j) a₁, Fin.cons (-β j) b₁, c, ?_⟩
          have hconj : (Q * P)ᵀ * N j * (Q * P) = Pᵀ * (Qᵀ * N j * Q) * P := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
          rw [hconj, realNormalBlockDiag_def]
          ext i l
          by_cases hi : i.1 < 2 <;> by_cases hl : l.1 < 2
          · have hi_cases : i = 0 ∨ i = 1 := by
              have : i.1 = 0 ∨ i.1 = 1 := by omega
              rcases this with h0 | h1
              · left; exact Fin.ext h0
              · right; exact Fin.ext h1
            have hl_cases : l = 0 ∨ l = 1 := by
              have : l.1 = 0 ∨ l.1 = 1 := by omega
              rcases this with h0 | h1
              · left; exact Fin.ext h0
              · right; exact Fin.ext h1
            rcases hi_cases with rfl | rfl <;> rcases hl_cases with rfl | rfl
            · rw [hAP_col0, hPA_row0, hQ_00 j]
              simp [Matrix.of_apply, h0_2r]
            · rw [hAP_col1, hPA_row0, hQ_01 j]
              simp [Matrix.of_apply, h0_2r, h1_2r]
            · rw [hAP_col0, hPA_row1, hQ_10 j]
              simp [Matrix.of_apply, h0_2r, h1_2r]
            · rw [hAP_col1, hPA_row1, hQ_11 j]
              simp [Matrix.of_apply, h1_2r]
          · have hi2r : i.1 < 2 * (r₁ + 1) := by omega
            have hl_lt : l.1 - 2 < m' := by have hl2 := l.2; omega
            have hl_eq : l = f ⟨l.1 - 2, hl_lt⟩ :=
              Fin.ext (show l.1 = (l.1 - 2) + 2 by omega)
            have hi_cases : i = 0 ∨ i = 1 := by
              have : i.1 = 0 ∨ i.1 = 1 := by omega
              rcases this with h0 | h1
              · left; exact Fin.ext h0
              · right; exact Fin.ext h1
            rcases hi_cases with rfl | rfl
            · have hlhs : (Pᵀ * (Qᵀ * N j * Q) * P) 0 l =
                  ∑ x : Fin m', (Qᵀ * N j * Q) 0 (f x) * U₁ x ⟨l.1 - 2, hl_lt⟩ := by
                conv_lhs => rw [hl_eq]
                rw [hAP_col_ge2]
                exact Finset.sum_congr rfl fun x _ ↦ by rw [hPA_row0]
              rw [hlhs]
              have hsum0 : ∑ x : Fin m',
                  (Qᵀ * N j * Q) 0 (f x) * U₁ x ⟨l.1 - 2, hl_lt⟩ = 0 :=
                Finset.sum_eq_zero fun x _ ↦ by rw [(hQ_off j x).2.2.1, zero_mul]
              rw [hsum0]
              simp only [Matrix.of_apply, hi2r, ↓reduceDIte]
              split_ifs <;> first | rfl | omega
            · have hlhs : (Pᵀ * (Qᵀ * N j * Q) * P) 1 l =
                  ∑ x : Fin m', (Qᵀ * N j * Q) 1 (f x) * U₁ x ⟨l.1 - 2, hl_lt⟩ := by
                conv_lhs => rw [hl_eq]
                rw [hAP_col_ge2]
                exact Finset.sum_congr rfl fun x _ ↦ by rw [hPA_row1]
              rw [hlhs]
              have hsum0 : ∑ x : Fin m',
                  (Qᵀ * N j * Q) 1 (f x) * U₁ x ⟨l.1 - 2, hl_lt⟩ = 0 :=
                Finset.sum_eq_zero fun x _ ↦ by rw [(hQ_off j x).2.2.2, zero_mul]
              rw [hsum0]
              simp only [Matrix.of_apply, hi2r, ↓reduceDIte]
              split_ifs <;> first | rfl | omega
          · have hi_ge2 : 2 ≤ i.1 := by omega
            have hi_lt : i.1 - 2 < m' := by have hi2 := i.2; omega
            have hi_eq : i = f ⟨i.1 - 2, hi_lt⟩ :=
              Fin.ext (show i.1 = (i.1 - 2) + 2 by omega)
            have hl_cases : l = 0 ∨ l = 1 := by
              have : l.1 = 0 ∨ l.1 = 1 := by omega
              rcases this with h0 | h1
              · left; exact Fin.ext h0
              · right; exact Fin.ext h1
            rcases hl_cases with rfl | rfl
            · have hlhs : (Pᵀ * (Qᵀ * N j * Q) * P) i 0 =
                  ∑ x : Fin m', U₁ x ⟨i.1 - 2, hi_lt⟩ * (Qᵀ * N j * Q) (f x) 0 := by
                conv_lhs => rw [hi_eq]
                rw [hAP_col0, hPA_row_ge2]
              rw [hlhs]
              have hsum0 : ∑ x : Fin m',
                  U₁ x ⟨i.1 - 2, hi_lt⟩ * (Qᵀ * N j * Q) (f x) 0 = 0 :=
                Finset.sum_eq_zero fun x _ ↦ by rw [(hQ_off j x).1, mul_zero]
              rw [hsum0]
              by_cases hi2r : i.1 < 2 * (r₁ + 1)
              · have hdiv_ne : i.1 / 2 ≠ (0 : Fin (m' + 1 + 1)).1 / 2 := by simp; omega
                simp only [Matrix.of_apply, hi2r, hdiv_ne, ↓reduceDIte]
                split_ifs <;> rfl
              · have hi0 : i ≠ 0 := fun h ↦ hi (by simp [h])
                simp only [Matrix.of_apply, hi2r, hi0, ↓reduceDIte]
            · have hlhs : (Pᵀ * (Qᵀ * N j * Q) * P) i 1 =
                  ∑ x : Fin m', U₁ x ⟨i.1 - 2, hi_lt⟩ * (Qᵀ * N j * Q) (f x) 1 := by
                conv_lhs => rw [hi_eq]
                rw [hAP_col1, hPA_row_ge2]
              rw [hlhs]
              have hsum0 : ∑ x : Fin m',
                  U₁ x ⟨i.1 - 2, hi_lt⟩ * (Qᵀ * N j * Q) (f x) 1 = 0 :=
                Finset.sum_eq_zero fun x _ ↦ by rw [(hQ_off j x).2.1, mul_zero]
              rw [hsum0]
              by_cases hi2r : i.1 < 2 * (r₁ + 1)
              · have h1v : (1 : Fin (m' + 1 + 1)).1 = 1 :=
                  (Fin.val_one' _).trans (Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.succ_pos m')))
                have hdiv_ne : i.1 / 2 ≠ (1 : Fin (m' + 1 + 1)).1 / 2 := by
                  rw [h1v]
                  exact Nat.ne_of_gt (by omega)
                simp only [Matrix.of_apply, hi2r, hdiv_ne, ↓reduceDIte]
                split_ifs <;> rfl
              · have hi1 : i ≠ 1 := fun h ↦ by
                  have h1val : (1 : Fin (m' + 1 + 1)).1 = 1 :=
                    (Fin.val_one' _).trans (Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.succ_pos m')))
                  have hv := congrArg Fin.val h
                  omega
                simp only [Matrix.of_apply, hi2r, hi1, ↓reduceDIte]
          · have hi_lt : i.1 - 2 < m' := by have hi2 := i.2; omega
            have hl_lt : l.1 - 2 < m' := by have hl2 := l.2; omega
            have hi_eq : i = f ⟨i.1 - 2, hi_lt⟩ :=
              Fin.ext (show i.1 = (i.1 - 2) + 2 by omega)
            have hl_eq : l = f ⟨l.1 - 2, hl_lt⟩ :=
              Fin.ext (show l.1 = (l.1 - 2) + 2 by omega)
            have hlhs : (Pᵀ * (Qᵀ * N j * Q) * P) i l =
                (U₁ᵀ * M j * U₁) ⟨i.1 - 2, hi_lt⟩ ⟨l.1 - 2, hl_lt⟩ := by
              conv_lhs => rw [hi_eq, hl_eq]
              rw [hAP_col_ge2, Matrix.mul_apply]
              simp only [hPA_row_ge2]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              simp [Matrix.mul_apply, Matrix.transpose_apply, M]
            rw [hlhs, hMj, realNormalBlockDiag_def]
            simp only [Matrix.of_apply]
            by_cases hi_2r : i.1 - 2 < 2 * r₁
            · have hi_2r' : i.1 < 2 * (r₁ + 1) := by omega
              simp only [hi_2r, hi_2r', ↓reduceDIte]
              by_cases hl_2r : l.1 - 2 < 2 * r₁
              · have hl_2r' : l.1 < 2 * (r₁ + 1) := by omega
                simp only [hl_2r, hl_2r', ↓reduceDIte]
                by_cases hdiv : (i.1 - 2) / 2 = (l.1 - 2) / 2
                · have hdiv' : i.1 / 2 = l.1 / 2 := by omega
                  have hidx_l : (⟨l.1 / 2, by omega⟩ : Fin (r₁ + 1)) =
                      (⟨(l.1 - 2) / 2, by omega⟩ : Fin r₁).succ := Fin.ext (by simp; omega)
                  have hmod_i : (⟨i.1 % 2, by omega⟩ : Fin 2) = ⟨(i.1 - 2) % 2, by omega⟩ :=
                    Fin.ext (by simp; omega)
                  have hmod_l : (⟨l.1 % 2, by omega⟩ : Fin 2) = ⟨(l.1 - 2) % 2, by omega⟩ :=
                    Fin.ext (by simp; omega)
                  simp only [hdiv, hdiv', ↓reduceDIte, hmod_i, hmod_l]
                  congr 1
                  · rw [hidx_l, Fin.cons_succ]
                  · rw [hidx_l, Fin.cons_succ]
                · have hdiv' : i.1 / 2 ≠ l.1 / 2 := by omega
                  simp only [hdiv, hdiv', ↓reduceDIte]
              · have hl_2r' : ¬ l.1 < 2 * (r₁ + 1) := by omega
                simp only [hl_2r, hl_2r', ↓reduceDIte]
            · have hi_2r' : ¬ i.1 < 2 * (r₁ + 1) := by omega
              simp only [hi_2r, hi_2r', ↓reduceDIte]
              by_cases hil : i = l
              · simp only [hil, ↓reduceDIte]
                congr 1
                exact Fin.ext (show l.1 - 2 - 2 * r₁ = l.1 - 2 * (r₁ + 1) by omega)
              · have hil' : (⟨i.1 - 2, hi_lt⟩ : Fin m') ≠ ⟨l.1 - 2, hl_lt⟩ :=
                  fun h ↦ hil (Fin.ext (by
                    have := congrArg (Fin.val : Fin m' → ℕ) h; dsimp at this; omega))
                simp only [hil, hil', ↓reduceDIte]

private lemma orthogonal_neg_first_col_realNormalBlockDiag {n r s : ℕ} (hdim : 2 * r + s = n)
    (a b : Fin r → ℝ) (c : Fin s → ℝ) :
    let S : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.diagonal (fun i : Fin n ↦ if i.1 = 0 then (-1 : ℝ) else 1)
    S * realNormalBlockDiag r s hdim a b c * S =
      realNormalBlockDiag r s hdim a (fun p ↦ if p.1 = 0 then -b p else b p) c := by
  intro S
  rw [realNormalBlockDiag_def, realNormalBlockDiag_def]
  ext i j
  simp only [S, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.of_apply]
  by_cases hi : i.1 < 2 * r
  · simp only [hi, ↓reduceDIte]
    by_cases hj : j.1 < 2 * r
    · simp only [hj, ↓reduceDIte]
      by_cases hp : i.1 / 2 = j.1 / 2
      · simp only [hp, ↓reduceDIte]
        by_cases hp0 : i.1 / 2 = 0
        · have hi01 : i.1 = 0 ∨ i.1 = 1 := by omega
          have hj01 : j.1 = 0 ∨ j.1 = 1 := by omega
          rcases hi01 with hi0 | hi1 <;> rcases hj01 with hj0 | hj1
          · simp [hi0, hj0]
          · simp [hi0, hj1]
          · simp [hi1, hj0]
          · simp [hi1, hj1]
        · have hi_ne0 : i.1 ≠ 0 := by omega
          have hj_ne0 : j.1 ≠ 0 := by omega
          have hj_not_le1 : ¬ j.1 ≤ 1 := by omega
          simp [hi_ne0, hj_ne0, hj_not_le1]
      · simp [hp]
    · simp [hj]
  · simp only [hi, ↓reduceDIte]
    by_cases hij : i = j
    · subst hij
      by_cases hi0 : i.1 = 0
      · simp [hi0]
      · simp [hi0]
    · simp [hij]

/-- **Simultaneous Real Normal Spectral Theorem**: Any commuting family of real normal
$n \times n$ matrices $N_j$ can be simultaneously block-diagonalized via a real special
orthogonal matrix $U \in \mathrm{SO}(n)$ ($U^\top U = I$, $\det U = 1$) into a shared block
structure of $2 \times 2$ blocks $\begin{bmatrix} a_p & -b_p \\ b_p & a_p \end{bmatrix}$ and
$1 \times 1$ real diagonal entries. -/
theorem exists_specialOrthogonal_realNormalBlockDiag {n : ℕ} {ι : Type*}
    (N : ι → Matrix (Fin n) (Fin n) ℝ)
    (hN : ∀ j, IsStarNormal (N j))
    (hC : Pairwise fun i j ↦ Commute (N i) (N j)) :
    ∃ (U : Matrix.specialOrthogonalGroup (Fin n) ℝ) (r s : ℕ) (hdim : 2 * r + s = n),
      ∀ j, IsRealNormalBlockDiag r s hdim
        ((U : Matrix (Fin n) (Fin n) ℝ)ᵀ * N j * (U : Matrix (Fin n) (Fin n) ℝ)) := by
  obtain ⟨U, r, s, hdim, hUU, hdiag⟩ := exists_orthogonal_realNormalBlockDiag n N hN hC
  have hdet_sq : U.det ^ 2 = 1 := by
    have h1 := congrArg Matrix.det hUU
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    linarith [sq U.det]
  rcases sq_eq_one_iff.mp hdet_sq with hdet1 | hdet_neg1
  · have hU_mem : U ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
      rw [Matrix.mem_specialOrthogonalGroup_iff]
      refine ⟨?_, hdet1⟩
      rw [Matrix.mem_unitaryGroup_iff']
      exact hUU
    exact ⟨⟨U, hU_mem⟩, r, s, hdim, hdiag⟩
  · have hn : 0 < n := by
      by_contra hn0
      have h0 : n = 0 := by omega
      subst h0
      have h1 : U.det = 1 := Matrix.det_eq_one_of_card_eq_zero (by simp)
      linarith
    let S : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.diagonal (fun i : Fin n ↦ if i.1 = 0 then (-1 : ℝ) else 1)
    have hST : Sᵀ = S := Matrix.diagonal_transpose _
    have hSS : S * S = 1 := by
      simp only [S, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      ext i
      split_ifs <;> norm_num
    have hSdet : S.det = -1 := by
      simp only [S, Matrix.det_diagonal]
      have h0 : (⟨0, hn⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
      rw [← Finset.mul_prod_erase Finset.univ _ h0]
      have hprod1 : ∏ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
          (if i.1 = 0 then (-1 : ℝ) else 1) = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        have hi0 : i.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
        simp [hi0]
      simp [hprod1]
    let U' : Matrix (Fin n) (Fin n) ℝ := U * S
    have hU'U' : U'ᵀ * U' = 1 := by
      calc
        U'ᵀ * U' = Sᵀ * (Uᵀ * U) * S := by simp [U', Matrix.transpose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hUU, Matrix.mul_one, hST, hSS]
    have hU'det : U'.det = 1 := by
      simp [U', Matrix.det_mul, hdet_neg1, hSdet]
    have hU'_mem : U' ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
      rw [Matrix.mem_specialOrthogonalGroup_iff]
      refine ⟨?_, hU'det⟩
      rw [Matrix.mem_unitaryGroup_iff']
      exact hU'U'
    refine ⟨⟨U', hU'_mem⟩, r, s, hdim, fun j ↦ ?_⟩
    obtain ⟨a, b, c, hDj⟩ := hdiag j
    refine ⟨a, fun p ↦ if p.1 = 0 then -b p else b p, c, ?_⟩
    calc
      U'ᵀ * N j * U' = S * (Uᵀ * N j * U) * S := by
        simp [U', Matrix.transpose_mul, hST, Matrix.mul_assoc]
      _ = S * realNormalBlockDiag r s hdim a b c * S := by rw [hDj]
      _ = realNormalBlockDiag r s hdim a (fun p ↦ if p.1 = 0 then -b p else b p) c :=
        orthogonal_neg_first_col_realNormalBlockDiag hdim a b c

/-- Direct-factorization form of the simultaneous real normal spectral theorem:
$N_j = U D_j U^\top$ with $U \in \mathrm{SO}(n)$ and $D_j$ sharing a common real normal block
structure. -/
theorem exists_specialOrthogonal_realNormalBlockDiag_factor {n : ℕ} {ι : Type*}
    (N : ι → Matrix (Fin n) (Fin n) ℝ)
    (hN : ∀ j, N j * (N j)ᵀ = (N j)ᵀ * N j)
    (hC : Pairwise fun i j ↦ Commute (N i) (N j)) :
    ∃ (U : Matrix.specialOrthogonalGroup (Fin n) ℝ) (r s : ℕ) (hdim : 2 * r + s = n),
      ∀ j, ∃ (a b : Fin r → ℝ) (c : Fin s → ℝ),
        N j = (U : Matrix (Fin n) (Fin n) ℝ) * realNormalBlockDiag r s hdim a b c *
          (U : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  have hN' : ∀ j, IsStarNormal (N j) := by
    intro j
    rw [isStarNormal_iff]
    exact (hN j).symm
  obtain ⟨U, r, s, hdim, hdiag⟩ := exists_specialOrthogonal_realNormalBlockDiag N hN' hC
  have hU_mem := U.2
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_unitaryGroup_iff'] at hU_mem
  have hUU : (U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 :=
    mul_eq_one_comm.mp hU_mem.1
  refine ⟨U, r, s, hdim, fun j ↦ ?_⟩
  obtain ⟨a, b, c, hDj⟩ := hdiag j
  refine ⟨a, b, c, ?_⟩
  calc
    N j = ((U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ) * N j *
        ((U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
      rw [hUU, Matrix.one_mul, Matrix.mul_one]
    _ = (U : Matrix (Fin n) (Fin n) ℝ) *
        ((U : Matrix (Fin n) (Fin n) ℝ)ᵀ * N j * (U : Matrix (Fin n) (Fin n) ℝ)) *
        (U : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
      simp [Matrix.mul_assoc]
    _ = (U : Matrix (Fin n) (Fin n) ℝ) * realNormalBlockDiag r s hdim a b c *
        (U : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
      rw [hDj]

end

end Papers.arxiv_2503_03948
