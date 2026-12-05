module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hari Krishan Malhotra, Manisha Chhillar,
   Lalit Kumar Vashisht, "Discrete frames of non-uniform shifts in frequency domain",
   arXiv:2508.00389, https://arxiv.org/abs/2508.00389. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00389.FrequencyFolding

/-!
# Sufficient and Necessary Bessel Conditions (`arXiv:2508.00389v1`)

Sufficient and necessary Fourier-domain Bessel conditions in $\ell^2(\Lambda, \mathcal{M}_n)$, the
`8`-generator Bessel family on $\Omega = [0, 1/2) \cup [1, 3/2)$, and a two-generator family
showing that a uniform Fourier bound does not imply a lower frame bound.

## Main declarations

- `prop_Bes1`, `lem_Blem1`, `thm_thmM1`, `thm_RefH1`, `lem_RefH2`, `thm_thmM2_sqrt`, `thm_thmM2`,
  `cor_corM3`
- `matTwo`, `exam1Seq`, `exam1FourierMat`, `fourierEquiv_exam1Seq_ae`,
  `norm_fourierEquiv_exam1Seq_le`, `isMatrixBessel_exam1Seq`
- `remarkFourierMat`, `remarkSeq`, `fourierEquiv_remarkSeq_ae`, `norm_fourierEquiv_remarkSeq_le`,
  `isMatrixBessel_remarkSeq`, `not_exists_lowerFrame_remarkSeq`, `not_isMatrixDFNS_remarkSeq`

## Source correspondence

- `lalitkv-2.tex` L197–233 (Prop. 2.2 `\label{Bes1}`, Lemma 2.3 `\label{Blem1}`, Theorem 2.4
  `\label{thmM1}`): `prop_Bes1`, `lem_Blem1`, `thm_thmM1`
- `lalitkv-2.tex` L235–360 (Example 2.5 `\label{Exam1}`): `exam1Seq`, `exam1FourierMat`,
  `fourierEquiv_exam1Seq_ae`, `norm_fourierEquiv_exam1Seq_le`, `isMatrixBessel_exam1Seq`
- `lalitkv-2.tex` L361–420 (Theorem 2.6 `\label{RefH1}`, Lemma 2.7 `\label{RefH2}`, Theorem 2.8
  `\label{thmM2}`, Cor. 2.9 `\label{corM3}`): `thm_RefH1`, `lem_RefH2`, `thm_thmM2_sqrt`,
  `thm_thmM2`, `cor_corM3`
- `lalitkv-2.tex` L421–476 (Remark 2.10): `remarkFourierMat`, `remarkSeq`,
  `isMatrixBessel_remarkSeq`, `not_exists_lowerFrame_remarkSeq`, `not_isMatrixDFNS_remarkSeq`

## Formalization Notes

None in this module.
-/

public noncomputable section

namespace Papers.arxiv_2508_00389

open Filter MeasureTheory Set Topology ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Matrix Matrix.Norms.Frobenius lp

/-! ### 1. Finite-Sum Bessel Criterion and Sufficient Bound -/

/-- A finite-sequence synthesis bound implies unconditional synthesis convergence on $\ell^2(\iota)$
and the Bessel property with bound `b₀`. -/
theorem prop_Bes1 {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {g : ι → H} {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hfin : ∀ (s : Finset ι) (a : ι → ℂ), ‖∑ k ∈ s, a k • g k‖ ^ 2 ≤ b₀ * ∑ k ∈ s, ‖a k‖ ^ 2) :
    (∀ a : lp (fun _ : ι ↦ ℂ) 2, Summable (fun k ↦ a k • g k)) ∧
      InnerProductSpace.IsBesselFamily ℂ g b₀ :=
  ⟨InnerProductSpace.summable_smul_of_finset_norm_sum_sq_le hb₀.le hfin,
    InnerProductSpace.isBesselFamily_of_finset_norm_sum_sq_le hb₀.le hfin⟩

/-- Power-of-two upper bound on the squared modulus of the sum of `t` complex numbers. -/
theorem lem_Blem1 {t : ℕ} (w : Fin t → ℂ) :
    ‖∑ k : Fin t, w k‖ ^ 2 ≤ (2 : ℝ) ^ (t - 1) * ∑ k : Fin t, ‖w k‖ ^ 2 :=
  InnerProductSpace.norm_sum_fin_sq_le_two_pow w

private lemma inner_l2Matrix_smul_right_aux {N : ℕ} {r : ℤ} {n : ℕ}
    (y u : l2Matrix N r n) (z : ℂ) : ⟪y, z • u⟫_ℂ = z * ⟪y, u⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun μ ↦ ?_
  change ⟪y μ, z • u μ⟫_ℂ = z * ⟪y μ, u μ⟫_ℂ
  rw [Matrix.frobenius_inner_eq_sum_conj_mul, Matrix.frobenius_inner_eq_sum_conj_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp only [Matrix.smul_apply, smul_eq_mul]; ring

private lemma coeFn_lp_finset_sum_smul {ι α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℂ E] {μ : Measure α} (s : Finset ι) (d : ι → ℂ) (φ : ι → Lp E 2 μ) :
    (((∑ i ∈ s, d i • φ i) : Lp E 2 μ) : α → E) =ᵐ[μ] fun x ↦ ∑ i ∈ s, d i • (φ i : α → E) x := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero E 2 μ] with x hx; simpa using hx
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (d a • φ a) (∑ i ∈ s, d i • φ i),
      Lp.coeFn_smul (d a) (φ a), ih] with x hx_add hx_smul hx_ih
    rw [hx_add, Pi.add_apply, hx_smul, Pi.smul_apply, hx_ih, Finset.sum_insert ha]

private lemma norm_sum_orthonormal_sq {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {e : ι → H} (he : Orthonormal ℂ e) (s : Finset ι) (d : ι → ℂ) :
    ‖∑ i ∈ s, d i • e i‖ ^ 2 = ∑ i ∈ s, ‖d i‖ ^ 2 := by
  classical
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner]
  have ht : ∀ i ∈ s, ⟪d i • e i, ∑ j ∈ s, d j • e j⟫_ℂ = ((‖d i‖ ^ 2 : ℝ) : ℂ) := fun i hi ↦ by
    rw [inner_sum, Finset.sum_eq_single i (fun j _ hji ↦ by
      rw [inner_smul_left, inner_smul_right, he.2 (Ne.symm hji), mul_zero, mul_zero])
      (fun h ↦ absurd hi h), inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp he i i]
    simp only [↓reduceIte, mul_one, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Finset.sum_congr rfl ht, ← Complex.ofReal_sum, RCLike.re_to_complex, Complex.ofReal_re]

private lemma sum_prod_fin_eq {α M : Type*} [DecidableEq α] [AddCommMonoid M] {p : ℕ}
    (s : Finset (α × Fin p)) (φ : α × Fin p → M) :
    ∑ idx ∈ s, φ idx = ∑ j : Fin p, ∑ a ∈ s.image Prod.fst, if (a, j) ∈ s then φ (a, j) else 0 := by
  have hsub : s ⊆ s.image Prod.fst ×ˢ (Finset.univ : Finset (Fin p)) := fun idx h ↦
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ h, Finset.mem_univ _⟩
  have h1 : ∑ idx ∈ s, φ idx = ∑ idx ∈ s.image Prod.fst ×ˢ (Finset.univ : Finset (Fin p)),
      if idx ∈ s then φ idx else 0 := by
    rw [← Finset.sum_subset hsub (fun _ _ h ↦ by simp [h])]
    exact Finset.sum_congr rfl fun _ h ↦ by simp [h]
  rw [h1, Finset.sum_product_right]

private lemma integrable_norm_lp_sq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (u : Lp E 2 μ) : Integrable (fun x ↦ ‖(u : α → E) x‖ ^ 2) μ := by
  simpa only [show ((2 : ℝ≥0∞).toReal : ℝ) = 2 by norm_num, Real.rpow_two] using
    (Lp.memLp u).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top

/-- Sufficient Fourier-domain condition for a matrix-valued discrete Bessel sequence of nonuniform
shifts with bound $2^{p-1} b_0^2 n^2$. -/
theorem thm_thmM1 {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) {n p : ℕ}
    (hn : 0 < n) {f : Fin p → l2Matrix N r n} {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hF : ∀ j : Fin p, ∀ᵐ x ∂volume.restrict (omegaSet N),
      ‖(fourierEquiv hN hr (f j) : ℝ → Mat n) x‖ ≤ b₀) :
    IsMatrixBessel f ((2 : ℝ) ^ (p - 1) * b₀ ^ 2 * (n : ℝ) ^ 2) := by
  classical
  have hB : 0 < (2 : ℝ) ^ (p - 1) * b₀ ^ 2 * (n : ℝ) ^ 2 := by positivity
  rw [isMatrixBessel_def]; refine ⟨hB, (prop_Bes1 hB fun s c ↦ ?_).2⟩
  refine le_of_eq_of_le (b := ‖∑ idx ∈ s, c idx • shiftOp N r idx.1 (f idx.2)‖ ^ 2)
    (congrArg (fun u : l2Matrix N r n ↦ ‖u‖ ^ 2)
      (Finset.sum_congr rfl fun idx _ ↦ ext_inner_left ℂ fun y ↦ by
        rw [inner_smul_right, shiftSystem_apply, inner_l2Matrix_smul_right_aux])) ?_
  let S : Finset (Lambda N r) := s.image Prod.fst
  let c' : Lambda N r → Fin p → ℂ := fun μ j ↦ if (μ, j) ∈ s then c (μ, j) else 0
  have hsum_vec : ∑ idx ∈ s, c idx • shiftOp N r idx.1 (f idx.2) =
      ∑ j : Fin p, ∑ μ ∈ S, c' μ j • shiftOp N r μ (f j) :=
    (sum_prod_fin_eq s _).trans (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun μ _ ↦ by
      by_cases h : (μ, j) ∈ s <;> simp [c', h])
  have hsum_scal : ∑ j : Fin p, ∑ μ ∈ S, ‖c' μ j‖ ^ 2 = ∑ idx ∈ s, ‖c idx‖ ^ 2 :=
    ((sum_prod_fin_eq s _).trans (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun μ _ ↦ by
      by_cases h : (μ, j) ∈ s <;> simp [c', h])).symm
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let e : Lambda N r → Lp ℂ 2 (volume.restrict (omegaSet N)) := fun μ ↦
    MeasureTheory.expFreqLp (omegaSet N) (volume_omegaSet_ne_top N) (2 * (N : ℝ) * (μ : ℝ))
  have hj_sq : ∀ j : Fin p, ‖∑ μ ∈ S, c' μ j • shiftOp N r μ (f j)‖ ^ 2 ≤
      ((n : ℝ) * b₀) ^ 2 * ∑ μ ∈ S, ‖c' μ j‖ ^ 2 := fun j ↦ by
    let Gj : L2Matrix N n := ∑ μ ∈ S, c' μ j • fourierEquiv hN hr (shiftOp N r μ (f j))
    let ψj : Lp ℂ 2 (volume.restrict (omegaSet N)) := ∑ μ ∈ S, c' μ j • e μ
    have hshift_all := (ae_ball_iff S.countable_toSet).mpr fun μ _ ↦
      fourierEquiv_shiftOp_ae hN hr μ (f j)
    have hexp_all : ∀ᵐ x ∂volume.restrict (omegaSet N), ∀ μ ∈ S,
        (e μ : ℝ → ℂ) x = Complex.exp (4 * Real.pi * Complex.I * (N : ℝ) * (μ : ℝ) * x) :=
      (ae_ball_iff S.countable_toSet).mpr fun μ _ ↦ by
        filter_upwards [MeasureTheory.coeFn_expFreqLp (omegaSet N) (volume_omegaSet_ne_top N)
          (2 * (N : ℝ) * (μ : ℝ))] with x hx
        rw [hx, MeasureTheory.expFreqFun_def]; congr 1; push_cast; ring
    have hae_le : ∀ᵐ x ∂volume.restrict (omegaSet N),
        ‖(Gj : ℝ → Mat n) x‖ ^ 2 ≤ ((n : ℝ) * b₀) ^ 2 * ‖(ψj : ℝ → ℂ) x‖ ^ 2 := by
      filter_upwards [coeFn_lp_finset_sum_smul S (c' · j)
          (fun μ ↦ fourierEquiv hN hr (shiftOp N r μ (f j))),
        coeFn_lp_finset_sum_smul S (c' · j) e, hshift_all, hexp_all, hF j]
        with x hxG hxψ hsh hexp hFj
      have hGx : (Gj : ℝ → Mat n) x =
          ((ψj : ℝ → ℂ) x) • (fourierEquiv hN hr (f j) : ℝ → Mat n) x := by
        rw [hxG, hxψ, Finset.sum_smul]
        exact Finset.sum_congr rfl fun μ hμ ↦ by rw [hsh μ hμ, hexp μ hμ, smul_smul, smul_eq_mul]
      have hnorm_le : ‖(Gj : ℝ → Mat n) x‖ ≤ ((n : ℝ) * b₀) * ‖(ψj : ℝ → ℂ) x‖ := by
        rw [hGx, norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hFj.trans (le_mul_of_one_le_left hb₀.le hn1))
          (norm_nonneg _)
      exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans_eq (mul_pow _ _ 2)
    rw [← norm_fourierEquiv hN hr, show fourierEquiv hN hr _ = Gj by simp only [Gj, map_sum,
      map_smul], norm_L2Matrix_sq Gj,
      ← norm_sum_orthonormal_sq (orthonormal_dilatedExp_omegaSet hN hr) S (c' · j),
      MeasureTheory.norm_Lp_sq_eq_integral ψj, ← integral_const_mul]
    exact integral_mono_ae (integrable_norm_lp_sq Gj)
      ((integrable_norm_lp_sq ψj).const_mul _) hae_le
  calc ‖∑ idx ∈ s, c idx • shiftOp N r idx.1 (f idx.2)‖ ^ 2
      = ‖∑ j : Fin p, ∑ μ ∈ S, c' μ j • shiftOp N r μ (f j)‖ ^ 2 := by rw [hsum_vec]
    _ ≤ (2 : ℝ) ^ (p - 1) * ∑ j : Fin p, ‖∑ μ ∈ S, c' μ j • shiftOp N r μ (f j)‖ ^ 2 :=
        InnerProductSpace.norm_sum_fin_sq_le_two_pow _
    _ ≤ (2 : ℝ) ^ (p - 1) * ∑ j : Fin p, ((n : ℝ) * b₀) ^ 2 * ∑ μ ∈ S, ‖c' μ j‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hj_sq j) (by positivity)
    _ = ((2 : ℝ) ^ (p - 1) * b₀ ^ 2 * (n : ℝ) ^ 2) * ∑ idx ∈ s, ‖c idx‖ ^ 2 := by
        rw [← Finset.mul_sum, hsum_scal]; ring

/-! ### 2. Concrete `8`-Generator Bessel Family -/

/-- Explicit `2 × 2` complex matrix with entries `[[a, b], [c, d]]`. -/
def matTwo (a b c d : ℂ) : Mat 2 :=
  Matrix.of fun m k : Fin 2 ↦ if m = 0 then (if k = 0 then a else b) else (if k = 0 then c else d)

/-- Entrywise evaluation of `matTwo`. -/
@[simp]
theorem matTwo_apply (a b c d : ℂ) (m k : Fin 2) :
    matTwo a b c d m k =
      if m = 0 then (if k = 0 then a else b) else (if k = 0 then c else d) := by rfl

/-- Squared Frobenius norm of `matTwo a b c d`. -/
theorem norm_matTwo_sq (a b c d : ℂ) :
    ‖matTwo a b c d‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2 := by
  have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
  rw [norm_mat_sq, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, matTwo, Matrix.of_apply, h10, ↓reduceIte]; ring

/-- Linear combination of `matTwo` matrices. -/
theorem smul_add_smul_matTwo (u v a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    u • matTwo a₁ b₁ c₁ d₁ + v • matTwo a₂ b₂ c₂ d₂ =
      matTwo (u * a₁ + v * a₂) (u * b₁ + v * b₂) (u * c₁ + v * c₂) (u * d₁ + v * d₂) := by
  ext m k; fin_cases m <;> fin_cases k <;> simp [matTwo]

/-- Concrete `8`-element sequence in $\ell^2(\{0, 1/2\} + 2\mathbb{Z}, \mathcal{M}_2)$. -/
def exam1Seq (j : Fin 8) : l2Matrix 2 1 2 :=
  let s := @l2MatrixSingle 2 1 2
  let μ0 := lambdaEven 2 1 0; let μ4 := lambdaEven 2 1 2
  let ν0 := lambdaCoset 2 1 0; let ν4 := lambdaCoset 2 1 2
  match j with
  | ⟨0, _⟩ => s μ0 (matTwo 1 0 0 1) + s μ4 (matTwo 0 1 1 0)
  | ⟨1, _⟩ => s μ0 (matTwo 1 0 0 (-1)) + s μ4 (matTwo 0 (-Complex.I) Complex.I 0)
  | ⟨2, _⟩ => s μ0 (matTwo 0 Complex.I (-Complex.I) 0) + s μ4 (matTwo 0 1 1 0)
  | ⟨3, _⟩ => s μ0 (matTwo 0 1 1 0) + s μ4 (matTwo 1 0 0 (-1))
  | ⟨4, _⟩ => s ν0 (matTwo 1 0 0 1) + s ν4 (matTwo 0 1 1 0)
  | ⟨5, _⟩ => s ν0 (matTwo 1 0 0 (-1)) + s ν4 (matTwo 0 (-Complex.I) Complex.I 0)
  | ⟨6, _⟩ => s ν0 (matTwo 0 Complex.I (-Complex.I) 0) + s ν4 (matTwo 0 1 1 0)
  | ⟨7, _⟩ => s ν0 (matTwo 0 1 1 0) + s ν4 (matTwo 1 0 0 (-1))

/-- Explicit two-mode support formula for `exam1Seq 2`. -/
theorem exam1Seq_two :
    exam1Seq 2 =
      l2MatrixSingle (lambdaEven 2 1 0) (matTwo 0 Complex.I (-Complex.I) 0) +
        l2MatrixSingle (lambdaEven 2 1 2) (matTwo 0 1 1 0) := by rfl

/-- Explicit `2 × 2` Fourier matrix representatives for `exam1Seq`. -/
def exam1FourierMat (j : Fin 8) (x : ℝ) : Mat 2 :=
  let e1 : ℂ := Complex.exp (Real.pi * Complex.I * x)
  let e8 : ℂ := Complex.exp (8 * Real.pi * Complex.I * x)
  let e9 : ℂ := Complex.exp (9 * Real.pi * Complex.I * x)
  match j with
  | ⟨0, _⟩ => matTwo 1 e8 e8 1
  | ⟨1, _⟩ => matTwo 1 (-Complex.I * e8) (Complex.I * e8) (-1)
  | ⟨2, _⟩ => matTwo 0 (Complex.I + e8) (-Complex.I + e8) 0
  | ⟨3, _⟩ => matTwo e8 1 1 (-e8)
  | ⟨4, _⟩ => matTwo e1 e9 e9 e1
  | ⟨5, _⟩ => matTwo e1 (-Complex.I * e9) (Complex.I * e9) (-e1)
  | ⟨6, _⟩ => matTwo 0 (Complex.I * e1 + e9) (-Complex.I * e1 + e9) 0
  | ⟨7, _⟩ => matTwo e9 e1 e1 (-e9)

/-- Diagonal inner-product sum $\sum_{j=0}^7 (\text{exam1FourierMat}_j(x))_{0,0}\,
\overline{(\text{exam1FourierMat}_j(x))_{1,1}} = -2$. -/
theorem sum_exam1FourierMat_diag_mul_star (x : ℝ) :
    (∑ j : Fin 8, exam1FourierMat j x 0 0 * star (exam1FourierMat j x 1 1)) = -2 := by
  have he (c : ℝ) :
      Complex.exp (((c * Real.pi * x : ℝ) : ℂ) * Complex.I) *
        star (Complex.exp (((c * Real.pi * x : ℝ) : ℂ) * Complex.I)) = 1 := by
    rw [RCLike.star_def, Complex.mul_conj', Complex.norm_exp_ofReal_mul_I]; simp
  have he1 : Complex.exp (Real.pi * Complex.I * x) *
      star (Complex.exp (Real.pi * Complex.I * x)) = 1 := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using he 1
  have he8 : Complex.exp (8 * Real.pi * Complex.I * x) *
      star (Complex.exp (8 * Real.pi * Complex.I * x)) = 1 := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using he 8
  have he9 : Complex.exp (9 * Real.pi * Complex.I * x) *
      star (Complex.exp (9 * Real.pi * Complex.I * x)) = 1 := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using he 9
  rw [Fin.sum_univ_eight]
  simp only [exam1FourierMat, matTwo_apply, ↓reduceIte, Fin.isValue, show ((1 : Fin 2) = 0) ↔ False
    by decide, star_one, star_neg, star_zero, mul_neg, mul_one, mul_zero, he1, he8, he9]
  ring

private lemma fourierEquiv_add_l2MatrixSingle_ae {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r)
    {n : ℕ} (μ₁ μ₂ : Lambda N r) (A B : Mat n) :
    (fourierEquiv hN hr (l2MatrixSingle μ₁ A + l2MatrixSingle μ₂ B) : ℝ → Mat n)
      =ᵐ[volume.restrict (omegaSet N)] fun x ↦
        Complex.exp (2 * Real.pi * Complex.I * ((μ₁ : ℝ) * x)) • A +
          Complex.exp (2 * Real.pi * Complex.I * ((μ₂ : ℝ) * x)) • B := by
  rw [map_add]
  filter_upwards [Lp.coeFn_add (fourierEquiv hN hr (l2MatrixSingle μ₁ A))
      (fourierEquiv hN hr (l2MatrixSingle μ₂ B)), fourierEquiv_l2MatrixSingle_ae hN hr μ₁ A,
    fourierEquiv_l2MatrixSingle_ae hN hr μ₂ B] with x hx_add hx1 hx2
  rw [hx_add, Pi.add_apply, hx1, hx2]

/-- Almost-everywhere identification of `fourierEquiv _ _ (exam1Seq j)` with `exam1FourierMat j`
on `omegaSet 2`. -/
theorem fourierEquiv_exam1Seq_ae {hN : 0 < 2} {hr : Odd (1 : ℤ)} (j : Fin 8) :
    (fourierEquiv hN hr (exam1Seq j) : ℝ → Mat 2) =ᵐ[volume.restrict (omegaSet 2)]
      exam1FourierMat j := by
  have hexp0 (x : ℝ) :
      Complex.exp (2 * Real.pi * Complex.I * (((lambdaEven 2 1 0 : Lambda 2 1) : ℝ) * x)) = 1 := by
    rw [coe_lambdaEven]; simp
  have hexp4 (x : ℝ) :
      Complex.exp (2 * Real.pi * Complex.I * (((lambdaEven 2 1 2 : Lambda 2 1) : ℝ) * x)) =
        Complex.exp (8 * Real.pi * Complex.I * x) := by
    rw [coe_lambdaEven]; congr 1; push_cast; ring
  have hexp1 (x : ℝ) :
      Complex.exp (2 * Real.pi * Complex.I * (((lambdaCoset 2 1 0 : Lambda 2 1) : ℝ) * x)) =
        Complex.exp (Real.pi * Complex.I * x) := by rw [coe_lambdaCoset]; congr 1; push_cast; ring
  have hexp9 (x : ℝ) :
      Complex.exp (2 * Real.pi * Complex.I * (((lambdaCoset 2 1 2 : Lambda 2 1) : ℝ) * x)) =
        Complex.exp (9 * Real.pi * Complex.I * x) := by
    rw [coe_lambdaCoset]; congr 1; push_cast; ring
  fin_cases j <;>
    refine (fourierEquiv_add_l2MatrixSingle_ae hN hr _ _ _ _).trans (ae_of_all _ fun x ↦ ?_) <;>
    (simp only [hexp0, hexp4, hexp1, hexp9, exam1FourierMat, smul_add_smul_matTwo];
      congr 1 <;> ring)

private lemma norm_add_sq_add_norm_neg_add_sq (a b : ℂ) :
    ‖a + b‖ ^ 2 + ‖-a + b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im]; ring

private lemma norm_cexp_of_re_zero {z : ℂ} (hz : z.re = 0) : ‖Complex.exp z‖ = 1 := by
  rw [Complex.norm_exp, hz, Real.exp_zero]

/-- Uniform Frobenius norm bound `‖fourierEquiv _ _ (exam1Seq j) x‖ ≤ 2` almost everywhere on
`omegaSet 2`. -/
theorem norm_fourierEquiv_exam1Seq_le :
    ∀ j : Fin 8, ∀ᵐ x ∂volume.restrict (omegaSet 2),
      ‖(fourierEquiv (by decide) odd_one (exam1Seq j) : ℝ → Mat 2) x‖ ≤ 2 := fun j ↦ by
  filter_upwards [fourierEquiv_exam1Seq_ae (hN := by decide) (hr := odd_one) j] with x hx
  rw [hx]
  have he1 : ‖Complex.exp (Real.pi * Complex.I * (x : ℂ))‖ = 1 := norm_cexp_of_re_zero (by simp)
  have he8 : ‖Complex.exp (8 * Real.pi * Complex.I * (x : ℂ))‖ = 1 := norm_cexp_of_re_zero (by simp)
  have he9 : ‖Complex.exp (9 * Real.pi * Complex.I * (x : ℂ))‖ = 1 := norm_cexp_of_re_zero (by simp)
  have hsq : ‖exam1FourierMat j x‖ ^ 2 = (2 : ℝ) ^ 2 := by
    fin_cases j <;>
      simp only [exam1FourierMat, norm_matTwo_sq, norm_zero, norm_one, norm_neg, norm_mul,
        Complex.norm_I, he1, he8, he9] <;>
      norm_num
    · have hp := norm_add_sq_add_norm_neg_add_sq Complex.I
        (Complex.exp (8 * Real.pi * Complex.I * (x : ℂ)))
      rw [Complex.norm_I, he8] at hp; linarith
    · have hp := norm_add_sq_add_norm_neg_add_sq
        (Complex.I * Complex.exp (Real.pi * Complex.I * (x : ℂ)))
        (Complex.exp (9 * Real.pi * Complex.I * (x : ℂ)))
      rw [norm_mul, Complex.norm_I, he1, he9] at hp; linarith
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (by positivity)]

/-- The `8`-element family `exam1Seq` generates a matrix-valued discrete Bessel sequence of
nonuniform shifts with Bessel bound $2^{11}$. -/
theorem isMatrixBessel_exam1Seq : IsMatrixBessel exam1Seq (2 ^ 11) := by
  have h := thm_thmM1 (N := 2) (by decide) (r := 1) odd_one (n := 2) (p := 8) (by decide)
    (f := exam1Seq) (b₀ := 2) zero_lt_two norm_fourierEquiv_exam1Seq_le
  rwa [show (2 : ℝ) ^ (8 - 1) * (2 : ℝ) ^ 2 * ((2 : ℕ) : ℝ) ^ 2 = (2 : ℝ) ^ 11 by norm_num] at h

/-! ### 3. Pre-Frame & Exponential Basis Prerequisites -/

/-- Bounded synthesis-operator characterization of Bessel sequences in a complex Hilbert space. -/
theorem thm_RefH1 {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (g : ι → H) (b₀ : ℝ) :
    InnerProductSpace.IsBesselFamily ℂ g b₀ ↔
      ∃ T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] H,
        (∀ a : lp (fun _ : ι ↦ ℂ) 2, HasSum (fun k ↦ a k • g k) (T a)) ∧ ‖T‖ ^ 2 ≤ b₀ :=
  InnerProductSpace.isBesselFamily_iff_exists_norm_synthesisCLM_sq_le

/-- Orthonormality and dense linear span of
$\{\sqrt{b}\, e^{2\pi i b l (\xi + c_0)}\}_{l \in \mathbb{Z}}$ in $L^2(0, 1/b)$. -/
theorem lem_RefH2 {b : ℝ} (hb : 0 < b) (c₀ : ℝ) :
    Orthonormal ℂ (MeasureTheory.expScaledIooHilbertBasis hb c₀) ∧
      (Submodule.span ℂ
        (Set.range (MeasureTheory.expScaledIooHilbertBasis hb c₀))).topologicalClosure = ⊤ :=
  ⟨(MeasureTheory.expScaledIooHilbertBasis hb c₀).orthonormal,
    (MeasureTheory.expScaledIooHilbertBasis hb c₀).dense_span⟩

/-! ### 4. Necessary Fourier Bound and Bessel Characterization -/

private lemma integrable_of_bdd {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {μ : Measure α}
    [IsFiniteMeasure μ] {φ : α → E} (hφ : Measurable φ) (C : ℝ) (hb : ∀ x, ‖φ x‖ ≤ C) :
    Integrable φ μ :=
  Integrable.of_bound hφ.aestronglyMeasurable C (ae_of_all _ hb)

private lemma integral_finset_sum_aux {ι α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} (s : Finset ι) {φ : ι → α → E}
    (hφ : ∀ i ∈ s, Integrable (φ i) μ) :
    (∫ x, (∑ i ∈ s, φ i x) ∂μ) = ∑ i ∈ s, ∫ x, φ i x ∂μ := by
  classical
  suffices Integrable (fun x ↦ ∑ i ∈ s, φ i x) μ ∧
      (∫ x, (∑ i ∈ s, φ i x) ∂μ) = ∑ i ∈ s, ∫ x, φ i x ∂μ from this.2
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)
    have ha_int := hφ a (Finset.mem_insert_self a s)
    simp_rw [Finset.sum_insert ha]
    exact ⟨ha_int.add hs_int, by rw [integral_add ha_int hs_int, hs_eq]⟩

private lemma integrable_indicator_mul_exp {S : Set ℝ} (hS : MeasurableSet S) {μ : Measure ℝ}
    [IsFiniteMeasure μ] {φ : ℝ → ℝ} (hφ : Measurable φ) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ x ∈ S, 0 ≤ φ x ∧ φ x ≤ M) {θ : ℝ → ℂ} (hθ : Measurable θ) (hθ1 : ∀ x, ‖θ x‖ = 1) :
    Integrable (fun x ↦ ((S.indicator φ x : ℝ) : ℂ) * θ x) μ :=
  integrable_of_bdd ((Complex.measurable_ofReal.comp (hφ.indicator hS)).mul hθ) M fun x ↦ by
    rw [norm_mul, hθ1 x, mul_one, Complex.norm_real]
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (hb x hx).1]; exact (hb x hx).2
    · rw [Set.indicator_of_notMem hx, norm_zero]; exact hM

private abbrev foldIoo (N : ℕ) : Set ℝ := Set.Ioo (0 : ℝ) (1 / (4 * (N : ℝ)))

private def foldLiftSet (N : ℕ) (E : Set ℝ) : Set ℝ :=
  ⋃ idx : Fin (4 * N), (fun y : ℝ ↦ y - omegaFoldOffset N idx) ⁻¹' E

private lemma measurableSet_foldLiftSet (N : ℕ) {E : Set ℝ} (hE : MeasurableSet E) :
    MeasurableSet (foldLiftSet N E) :=
  MeasurableSet.iUnion fun idx ↦ measurable_sub_const (omegaFoldOffset N idx) hE

private lemma exists_int_omegaFoldOffset {N : ℕ} (hN : 0 < N) (idx : Fin (4 * N)) :
    ∃ m : ℤ, omegaFoldOffset N idx = (m : ℝ) / (4 * (N : ℝ)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h0 : omegaFoldOffset N idx = omegaFoldPt N 0 idx := by
    linarith [omegaFoldPt_eq_add_offset N 0 idx]
  by_cases hlt : idx.1 < 2 * N
  · exact ⟨idx.1, by rw [h0, omegaFoldPt_of_lt 0 hlt]; push_cast; ring⟩
  · refine ⟨2 * (N : ℤ) ^ 2 + (idx.1 - 2 * N : ℕ), ?_⟩
    rw [h0, omegaFoldPt_of_ge 0 (not_lt.mp hlt)]; push_cast; field_simp [hN0]; ring

private lemma omegaFoldPt_mem_foldLiftSet_iff {N : ℕ} (hN : 0 < N) {E : Set ℝ}
    (hE : E ⊆ Set.Ico (0 : ℝ) (1 / (4 * (N : ℝ)))) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) (1 / (4 * (N : ℝ)))) (idx : Fin (4 * N)) :
    omegaFoldPt N x idx ∈ foldLiftSet N E ↔ x ∈ E := by
  refine ⟨fun hmem ↦ ?_, fun hxE ↦ Set.mem_iUnion.mpr ⟨idx, by
    simpa only [Set.mem_preimage, omegaFoldPt_eq_add_offset, add_sub_cancel_right] using hxE⟩⟩
  obtain ⟨idx', hx'⟩ := Set.mem_iUnion.mp hmem; simp only [Set.mem_preimage] at hx'
  obtain ⟨m, hm⟩ := exists_int_omegaFoldOffset hN idx
  obtain ⟨m', hm'⟩ := exists_int_omegaFoldOffset hN idx'
  have hc : (0 : ℝ) < 4 * (N : ℝ) := by positivity
  have hc0 : 4 * (N : ℝ) ≠ 0 := hc.ne'
  have hy := hE hx'
  have heq : omegaFoldPt N x idx - omegaFoldOffset N idx' =
      x + ((m - m' : ℤ) : ℝ) / (4 * (N : ℝ)) := by
    rw [omegaFoldPt_eq_add_offset, hm, hm']; push_cast; ring
  have hmul_eq : 4 * (N : ℝ) * (x + ((m - m' : ℤ) : ℝ) / (4 * (N : ℝ))) =
      4 * (N : ℝ) * x + ((m - m' : ℤ) : ℝ) := by field_simp [hc0]
  have hx1 := (lt_div_iff₀' hc).mp hx.2; have hx0 := mul_nonneg hc.le hx.1
  have hy1 := (lt_div_iff₀' hc).mp (heq ▸ hy.2); have hy0 := mul_nonneg hc.le (heq ▸ hy.1)
  have hz1 : m - m' < 1 := by exact_mod_cast (by linarith : ((m - m' : ℤ) : ℝ) < 1)
  have hz2 : (-1 : ℤ) < m - m' := by exact_mod_cast (by linarith : (-1 : ℝ) < ((m - m' : ℤ) : ℝ))
  have hm0 : m - m' = 0 := by omega
  have hxy : omegaFoldPt N x idx - omegaFoldOffset N idx' = x := by rw [heq, hm0]; simp
  rwa [← hxy]

private abbrev expScaledZero (N : ℕ) (l : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (-(2 * Real.pi * Complex.I * (((4 * (N : ℝ)) * (l : ℝ) * (x + 0) : ℝ) : ℂ)))

private lemma exp_even_omegaFoldPt (N : ℕ) (l : ℤ) (x : ℝ) (idx : Fin (4 * N)) :
    Complex.exp
        (-(4 * Real.pi * Complex.I * (N : ℝ) * ((2 * (l : ℝ) : ℝ) : ℂ) * omegaFoldPt N x idx)) =
      expScaledZero N l x := by
  by_cases hN0 : N = 0
  · subst hN0; simp [expScaledZero]
  · have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
    by_cases hlt : idx.1 < 2 * N
    · rw [omegaFoldPt_of_lt x hlt, expScaledZero, Complex.exp_eq_exp_iff_exists_int]
      exact ⟨-(l * (idx.1 : ℤ)), by push_cast; field_simp [hN]; ring⟩
    · rw [omegaFoldPt_of_ge x (not_lt.mp hlt), expScaledZero, Complex.exp_eq_exp_iff_exists_int]
      exact ⟨-(l * (2 * (N : ℤ) ^ 2 + ((idx.1 - 2 * N : ℕ) : ℤ))),
        by push_cast; field_simp [hN]; ring⟩

private def foldEnergySum (N : ℕ) {n : ℕ} (Fmk : ℝ → Mat n) (x : ℝ) : ℝ :=
  ∑ idx : Fin (4 * N), ‖Fmk (omegaFoldPt N x idx)‖ ^ 2

private lemma measurable_omegaFoldPt (N : ℕ) (idx : Fin (4 * N)) :
    Measurable (fun x : ℝ ↦ omegaFoldPt N x idx) := by
  rw [funext fun x ↦ omegaFoldPt_eq_add_offset N x idx]; fun_prop

private lemma measurable_foldEnergySum (N : ℕ) {n : ℕ} {Fmk : ℝ → Mat n}
    (hFmk : StronglyMeasurable Fmk) : Measurable (foldEnergySum N Fmk) :=
  Finset.measurable_sum Finset.univ fun idx _ ↦
    (hFmk.comp_measurable (measurable_omegaFoldPt N idx)).norm.measurable.pow_const 2

private lemma volume_levelSet_foldEnergySum_eq_zero {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r)
    {n p : ℕ} {f : Fin p → l2Matrix N r n} {b₀ : ℝ} (hb : IsMatrixBessel f b₀) (j : Fin p)
    {Fmk : ℝ → Mat n} (hFmk_sm : StronglyMeasurable Fmk)
    (hFmk_ae : (fourierEquiv hN hr (f j) : ℝ → Mat n) =ᵐ[volume.restrict (omegaSet N)] Fmk)
    (M : ℕ) :
    volume ({x : ℝ | x ∈ foldIoo N ∧
      4 * (N : ℝ) * b₀ < foldEnergySum N Fmk x ∧ foldEnergySum N Fmk x ≤ (M : ℝ)}) = 0 := by
  have hb₀ : 0 < b₀ := (isMatrixBessel_iff.mp hb).1
  have h4N : (0 : ℝ) < 4 * (N : ℝ) := by positivity
  have hΦ_meas : Measurable (foldEnergySum N Fmk) := measurable_foldEnergySum N hFmk_sm
  have hI_fin : IsFiniteMeasure (volume.restrict (foldIoo N)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  let E : Set ℝ := {x : ℝ | x ∈ foldIoo N ∧
    4 * (N : ℝ) * b₀ < foldEnergySum N Fmk x ∧ foldEnergySum N Fmk x ≤ (M : ℝ)}
  have hE_sub_Ico : E ⊆ Set.Ico (0 : ℝ) (1 / (4 * (N : ℝ))) := fun _ hx ↦
    Set.Ioo_subset_Ico_self hx.1
  have hE_meas : MeasurableSet E := measurableSet_Ioo.inter
    ((measurableSet_lt measurable_const hΦ_meas).inter (measurableSet_le hΦ_meas measurable_const))
  have hlift_sq : ∀ y ∈ foldLiftSet N E, ‖Fmk y‖ ^ 2 ≤ (M : ℝ) := fun y hy ↦ by
    obtain ⟨idx, hxE⟩ := Set.mem_iUnion.mp hy; simp only [Set.mem_preimage] at hxE
    have hy_eq : omegaFoldPt N (y - omegaFoldOffset N idx) idx = y := by
      rw [omegaFoldPt_eq_add_offset]; ring
    rw [← hy_eq]
    exact (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖Fmk (omegaFoldPt N _ i)‖)
      (Finset.mem_univ idx)).trans hxE.2.2
  have hG_mem : MemLp ((foldLiftSet N E).indicator Fmk) 2 (volume.restrict (omegaSet N)) :=
    MemLp.of_bound (hFmk_sm.indicator (measurableSet_foldLiftSet N hE_meas)).aestronglyMeasurable
      (Real.sqrt (M : ℝ)) (ae_of_all _ fun y ↦ by
        by_cases hy : y ∈ foldLiftSet N E
        · rw [Set.indicator_of_mem hy, ← Real.sqrt_sq (norm_nonneg (Fmk y))]
          exact Real.sqrt_le_sqrt (hlift_sq y hy)
        · rw [Set.indicator_of_notMem hy, norm_zero]; exact Real.sqrt_nonneg _)
  let G : L2Matrix N n := hG_mem.toLp ((foldLiftSet N E).indicator Fmk)
  let g : l2Matrix N r n := (fourierEquiv hN hr).symm G
  have hg_fourier : fourierEquiv hN hr g = G := LinearIsometryEquiv.apply_symm_apply _ G
  let u : ℝ → ℝ := E.indicator (foldEnergySum N Fmk)
  have hu_meas : Measurable u := hΦ_meas.indicator hE_meas
  have hu_nn : ∀ x, 0 ≤ u x := fun x ↦ by
    by_cases hxE : x ∈ E
    · simp only [u, Set.indicator_of_mem hxE]; linarith [hxE.2.1, mul_pos h4N hb₀]
    · simp [u, hxE]
  have hu_le : ∀ x, u x ≤ (M : ℝ) := fun x ↦ by
    by_cases hxE : x ∈ E
    · simpa [u, hxE] using hxE.2.2
    · simp [u, hxE]
  have hφM_mem : MemLp (fun x : ℝ ↦ (u x : ℂ)) 2 (volume.restrict (foldIoo N)) :=
    MemLp.of_bound (Complex.measurable_ofReal.comp hu_meas).aestronglyMeasurable (M : ℝ)
      (ae_of_all _ fun x ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (hu_nn x)]; exact hu_le x)
  have hinner_even : ∀ l : ℤ, ⟪shiftOp N r (lambdaEven N r l) (f j), g⟫_ℂ =
      ∫ x in foldIoo N, (u x : ℂ) * expScaledZero N l x := fun l ↦ by
    rw [inner_shiftOp_eq_integral hN hr (lambdaEven N r l) (f j) g, hg_fourier, coe_lambdaEven]
    let ψ : ℝ → ℂ := fun y ↦
      (((foldLiftSet N E).indicator (fun y ↦ ‖Fmk y‖ ^ 2) y : ℝ) : ℂ) *
        Complex.exp (-(4 * Real.pi * Complex.I * (N : ℝ) * ((2 * (l : ℝ) : ℝ) : ℂ) * y))
    have hψ_int : IntegrableOn ψ (omegaSet N) volume :=
      integrable_indicator_mul_exp (measurableSet_foldLiftSet N hE_meas)
        (hFmk_sm.norm.measurable.pow_const 2) (Nat.cast_nonneg M)
        (fun y hy ↦ ⟨sq_nonneg _, hlift_sq y hy⟩) (by fun_prop)
        (fun _ ↦ norm_cexp_of_re_zero (by simp))
    refine (integral_congr_ae (g := ψ) ?_).trans ?_
    · filter_upwards [hFmk_ae, hG_mem.coeFn_toLp] with y hyF hyG
      rw [hyF, hyG]; dsimp only [ψ]; congr 1
      by_cases hyU : y ∈ foldLiftSet N E
      · simp only [Set.indicator_of_mem hyU, norm_mat_sq, Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · simp [Set.indicator_of_notMem hyU]
    · rw [integral_omegaSet_eq_sum_Ioo hN hψ_int]
      have hidx_eq : ∀ idx : Fin (4 * N),
          (∫ x in foldIoo N, ψ (omegaFoldPt N x idx)) = ∫ x in foldIoo N,
            ((E.indicator (fun x ↦ ‖Fmk (omegaFoldPt N x idx)‖ ^ 2) x : ℝ) : ℂ) *
              expScaledZero N l x := fun idx ↦
        setIntegral_congr_fun measurableSet_Ioo fun x hxI ↦ by
          have hiff := omegaFoldPt_mem_foldLiftSet_iff hN hE_sub_Ico
            (Set.Ioo_subset_Ico_self hxI) idx
          dsimp only [ψ]; rw [exp_even_omegaFoldPt N l x idx]; congr 1
          by_cases hxE : x ∈ E
          · rw [Set.indicator_of_mem (hiff.mpr hxE), Set.indicator_of_mem hxE]
          · rw [Set.indicator_of_notMem (mt hiff.mp hxE), Set.indicator_of_notMem hxE]
      have hterm_cint : ∀ idx : Fin (4 * N), Integrable (fun x ↦
          ((E.indicator (fun x ↦ ‖Fmk (omegaFoldPt N x idx)‖ ^ 2) x : ℝ) : ℂ) * expScaledZero N l x)
          (volume.restrict (foldIoo N)) := fun idx ↦
        integrable_indicator_mul_exp hE_meas
          ((hFmk_sm.comp_measurable (measurable_omegaFoldPt N idx)).norm.measurable.pow_const 2)
          (Nat.cast_nonneg M) (fun x hxE ↦ ⟨sq_nonneg _, (Finset.single_le_sum
            (fun i _ ↦ sq_nonneg ‖Fmk (omegaFoldPt N x i)‖) (Finset.mem_univ idx)).trans hxE.2.2⟩)
          (by fun_prop) (fun _ ↦ norm_cexp_of_re_zero (by simp))
      rw [Finset.sum_congr rfl fun idx _ ↦ hidx_eq idx,
        ← integral_finset_sum_aux Finset.univ fun idx _ ↦ hterm_cint idx]
      refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
      rw [← Finset.sum_mul]; congr 1; by_cases hxE : x ∈ E <;> simp [u, foldEnergySum, hxE]
  have hg_norm_sq : ‖g‖ ^ 2 = ∫ x in foldIoo N, u x := by
    have hshift0 : shiftOp N r (lambdaEven N r 0) (f j) = f j := by
      ext μ m k; have hsub0 : lambdaShiftSub μ (lambdaEven N r 0) = μ := by ext; simp
      rw [shiftOp_apply, hsub0]
    have hFG : ⟪fourierEquiv hN hr (f j), G⟫_ℂ = ⟪G, G⟫_ℂ := by
      rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hFmk_ae, hG_mem.coeFn_toLp] with y hyF hyG
      rw [hyF, hyG]; by_cases hy : y ∈ foldLiftSet N E <;> simp [hy]
    have h0 := congrArg (RCLike.re (K := ℂ)) (hinner_even 0)
    rw [hshift0, ← inner_fourierEquiv hN hr (f j) g, hg_fourier, hFG,
      ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) G, ← hg_fourier,
      norm_fourierEquiv hN hr g, RCLike.re_to_complex,
      setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ (by simp [expScaledZero] :
        (u x : ℂ) * expScaledZero N 0 x = (u x : ℂ))] at h0
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using
      h0.trans (Complex.reCLM.integral_comp_comm (hφM_mem.integrable one_le_two)).symm
  have hparseval' : (∑' l : ℤ, ‖⟪shiftOp N r (lambdaEven N r l) (f j), g⟫_ℂ‖ ^ 2) =
      (1 / (4 * (N : ℝ))) * ∫ x in foldIoo N, u x ^ 2 := by
    rw [← setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ (by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs] : ‖(u x : ℂ)‖ ^ 2 = u x ^ 2),
      ← MeasureTheory.tsum_norm_sq_integral_expScaled_Ioo h4N 0 hφM_mem]
    refine tsum_congr fun l ↦ ?_; rw [hinner_even l]; congr 1; congr 1
    exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by rw [expScaledZero]; push_cast; rfl
  obtain ⟨hsum_all, htsum_le⟩ := (isMatrixBessel_iff.mp hb).2 g
  have hinj : Function.Injective (fun l : ℤ ↦ (lambdaEven N r l, j)) := fun l₁ l₂ heq ↦ by
    have hval := congrArg Subtype.val (congrArg Prod.fst heq)
    simp only [coe_lambdaEven, mul_eq_mul_left_iff, OfNat.ofNat_ne_zero, or_false] at hval
    exact Int.cast_injective hval
  have hle_all : (∑' l : ℤ, ‖⟪shiftOp N r (lambdaEven N r l) (f j), g⟫_ℂ‖ ^ 2) ≤
      ∑' idx : Lambda N r × Fin p, ‖⟪shiftOp N r idx.1 (f idx.2), g⟫_ℂ‖ ^ 2 :=
    le_of_tendsto (hsum_all.comp_injective hinj).hasSum (Filter.Eventually.of_forall fun s ↦ by
      change ∑ l ∈ s, ‖⟪shiftOp N r (lambdaEven N r l) (f j), g⟫_ℂ‖ ^ 2 ≤ _
      rw [(Finset.sum_image (g := fun l : ℤ ↦ (lambdaEven N r l, j))
        (f := fun idx : Lambda N r × Fin p ↦ ‖⟪shiftOp N r idx.1 (f idx.2), g⟫_ℂ‖ ^ 2)
        fun _ _ _ _ h ↦ hinj h).symm]
      exact hsum_all.sum_le_tsum _ fun _ _ ↦ sq_nonneg _)
  have hint_u2 : Integrable (fun x ↦ u x ^ 2) (volume.restrict (foldIoo N)) :=
    integrable_of_bdd (hu_meas.pow_const 2) ((M : ℝ) ^ 2) fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hu_nn x) (hu_le x) 2
  have hu_int : Integrable u (volume.restrict (foldIoo N)) :=
    integrable_of_bdd hu_meas (M : ℝ) fun x ↦ by
      rw [Real.norm_of_nonneg (hu_nn x)]; exact hu_le x
  have hdiff_le : ∫ x in foldIoo N, (u x ^ 2 - 4 * (N : ℝ) * b₀ * u x) ≤ 0 := by
    have hineq : (1 / (4 * (N : ℝ))) * ∫ x in foldIoo N, u x ^ 2 ≤ b₀ * ∫ x in foldIoo N, u x := by
      rw [← hparseval', ← hg_norm_sq]; exact hle_all.trans htsum_le
    have hmul := mul_le_mul_of_nonneg_left hineq h4N.le
    rw [← mul_assoc, mul_one_div_cancel h4N.ne', one_mul] at hmul
    rw [integral_sub hint_u2 (hu_int.const_mul _), integral_const_mul]; linarith
  have hdiff_nn : 0 ≤ᵐ[volume.restrict (foldIoo N)] fun x ↦ u x ^ 2 - 4 * (N : ℝ) * b₀ * u x :=
    ae_of_all _ fun x ↦ by
      change 0 ≤ u x ^ 2 - 4 * (N : ℝ) * b₀ * u x
      by_cases hxE : x ∈ E
      · have hgt : 4 * (N : ℝ) * b₀ < u x := by simpa [u, hxE] using hxE.2.1
        nlinarith [mul_pos h4N hb₀]
      · simp [u, hxE]
  have hae_zero : ∀ᵐ x ∂volume.restrict (foldIoo N), u x ^ 2 - 4 * (N : ℝ) * b₀ * u x = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hdiff_nn (hint_u2.sub (hu_int.const_mul _))).mp
      (le_antisymm hdiff_le (integral_nonneg_of_ae hdiff_nn))
  have hae_notE : ∀ᵐ x ∂volume.restrict (foldIoo N), x ∉ E := by
    filter_upwards [hae_zero] with x hx0 hxE
    have hgt : 4 * (N : ℝ) * b₀ < u x := by simpa [u, hxE] using hxE.2.1
    nlinarith [mul_pos h4N hb₀, hx0]
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo] at hae_notE
  convert hae_notE using 2; ext x; simp only [not_not, Set.mem_inter_iff, Set.mem_ofPred]
  exact ⟨fun h ↦ ⟨h, h.1⟩, fun h ↦ h.1⟩

/-- Sharp square-root necessary Fourier bound $\|\mathcal{F}(\mathbf{f}_j)(x)\|_{\mathcal{M}_n} \le
2\sqrt{N b_0}$ almost everywhere on $\Omega$. -/
theorem thm_thmM2_sqrt {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) {n p : ℕ}
    {f : Fin p → l2Matrix N r n} {b₀ : ℝ} (hb : IsMatrixBessel f b₀) (j : Fin p) :
    ∀ᵐ x ∂volume.restrict (omegaSet N),
      ‖(fourierEquiv hN hr (f j) : ℝ → Mat n) x‖ ≤ 2 * Real.sqrt ((N : ℝ) * b₀) := by
  have hb₀ : 0 ≤ b₀ := (isMatrixBessel_iff.mp hb).1.le
  have hF_asm := Lp.aestronglyMeasurable (fourierEquiv hN hr (f j))
  let Fmk : ℝ → Mat n := hF_asm.mk (fourierEquiv hN hr (f j))
  have hsub : {x : ℝ | x ∈ foldIoo N ∧ 4 * (N : ℝ) * b₀ < foldEnergySum N Fmk x} ⊆
      ⋃ M : ℕ, {x : ℝ | x ∈ foldIoo N ∧
        4 * (N : ℝ) * b₀ < foldEnergySum N Fmk x ∧ foldEnergySum N Fmk x ≤ (M : ℝ)} :=
    fun x ⟨hxI, hgt⟩ ↦ Set.mem_iUnion.mpr ⟨⌊foldEnergySum N Fmk x⌋₊ + 1, hxI, hgt,
      by exact_mod_cast (Nat.lt_floor_add_one (foldEnergySum N Fmk x)).le⟩
  have hnull_gt : volume ({x : ℝ | x ∈ foldIoo N ∧ 4 * (N : ℝ) * b₀ < foldEnergySum N Fmk x}) = 0 :=
    measure_mono_null hsub (measure_iUnion_null fun M ↦
      volume_levelSet_foldEnergySum_eq_zero hN hr hb j hF_asm.stronglyMeasurable_mk
        hF_asm.ae_eq_mk M)
  have hae_I : ∀ᵐ x ∂volume.restrict (foldIoo N), foldEnergySum N Fmk x ≤ 4 * (N : ℝ) * b₀ := by
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo]
    convert hnull_gt using 2; ext x; simp [not_le, and_comm]
  have hae_mk : ∀ᵐ y ∂volume.restrict (omegaSet N), ‖Fmk y‖ ≤ 2 * Real.sqrt ((N : ℝ) * b₀) := by
    rw [ae_omegaSet_iff_forall_omegaFoldPt_Ioo hN]
    intro idx; filter_upwards [hae_I] with x hx
    have hsq : ‖Fmk (omegaFoldPt N x idx)‖ ^ 2 ≤ (2 * Real.sqrt ((N : ℝ) * b₀)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖Fmk (omegaFoldPt N x i)‖)
        (Finset.mem_univ idx)).trans (hx.trans_eq (by ring))
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  filter_upwards [hF_asm.ae_eq_mk, hae_mk] with y hy_eq hy_le; rwa [hy_eq]

/-- Necessary Fourier bound $\|\mathcal{F}(\mathbf{f}_j)(x)\|_{\mathcal{M}_n} \le N + b_0$ almost
everywhere on $\Omega$. -/
theorem thm_thmM2 {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) {n p : ℕ}
    {f : Fin p → l2Matrix N r n} {b₀ : ℝ} (hb : IsMatrixBessel f b₀) (j : Fin p) :
    ∀ᵐ x ∂volume.restrict (omegaSet N),
      ‖(fourierEquiv hN hr (f j) : ℝ → Mat n) x‖ ≤ (N : ℝ) + b₀ := by
  have hb₀ : 0 ≤ b₀ := (isMatrixBessel_iff.mp hb).1.le
  have hN₀ : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hamgm : 2 * Real.sqrt ((N : ℝ) * b₀) ≤ (N : ℝ) + b₀ := by
    have hsq : 0 ≤ (Real.sqrt (N : ℝ) - Real.sqrt b₀) ^ 2 := sq_nonneg _
    rw [sub_sq, Real.sq_sqrt hN₀, Real.sq_sqrt hb₀, mul_assoc, ← Real.sqrt_mul hN₀] at hsq
    linarith
  filter_upwards [thm_thmM2_sqrt hN hr hb j] with x hx; exact hx.trans hamgm

/-- Complete Fourier-domain characterization of matrix-valued discrete Bessel sequences of
nonuniform shifts. -/
theorem cor_corM3 {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) {n p : ℕ}
    {f : Fin p → l2Matrix N r n} :
    (∃ b₀ : ℝ, IsMatrixBessel f b₀) ↔
      ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ j : Fin p, ∀ᵐ x ∂volume.restrict (omegaSet N),
        ‖(fourierEquiv hN hr (f j) : ℝ → Mat n) x‖ ≤ b₀ := by
  refine ⟨fun ⟨b₀, hb⟩ ↦ ?_, fun ⟨b₀, hb₀, hF⟩ ↦ ?_⟩
  · have hb₀ : 0 < b₀ := (isMatrixBessel_iff.mp hb).1
    exact ⟨(N : ℝ) + b₀, by positivity, fun j ↦ thm_thmM2 hN hr hb j⟩
  · by_cases hn : n = 0
    · subst hn; refine ⟨1, isMatrixBessel_iff.mpr ⟨zero_lt_one, fun g ↦ ?_⟩⟩
      have hg : g = 0 := by ext μ m; exact m.elim0
      simp [hg]
    · exact ⟨(2 : ℝ) ^ (p - 1) * b₀ ^ 2 * (n : ℝ) ^ 2,
        thm_thmM1 hN hr (Nat.pos_of_ne_zero hn) hb₀ hF⟩

/-! ### 5. Two-Generator Bessel Family Without a Lower Frame Bound -/

/-- Frequency-domain `2 × 2` matrix generators supported on `[0, 1 / (4 * N))`. -/
def remarkFourierMat (N : ℕ) (j : Fin 2) (x : ℝ) : Mat 2 :=
  (Set.Ico (0 : ℝ) (1 / (4 * (N : ℝ)))).indicator (fun _ ↦
    if j.1 = 0 then matTwo (Real.sqrt (2 * (N : ℝ))) 0 0 (Real.sqrt (2 * (N : ℝ)))
    else matTwo 0 (Real.sqrt (2 * (N : ℝ))) (Real.sqrt (2 * (N : ℝ))) 0) x

private lemma norm_remarkFourierMat_le (N : ℕ) (j : Fin 2) (x : ℝ) :
    ‖remarkFourierMat N j x‖ ≤ 2 * Real.sqrt (N : ℝ) := by
  by_cases hx : x ∈ Set.Ico (0 : ℝ) (1 / (4 * (N : ℝ)))
  · have h2N : (0 : ℝ) ≤ 2 * (N : ℝ) := by positivity
    have hsq : ‖remarkFourierMat N j x‖ ^ 2 = (2 * Real.sqrt (N : ℝ)) ^ 2 := by
      rw [remarkFourierMat, Set.indicator_of_mem hx, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      by_cases hj : j.1 = 0 <;>
        simp only [hj, ↓reduceIte, norm_matTwo_sq, norm_zero, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt h2N] <;> ring
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (by positivity)]
  · rw [remarkFourierMat, Set.indicator_of_notMem hx, norm_zero]; positivity

private lemma memLp_remarkFourierMat (N : ℕ) (j : Fin 2) :
    MemLp (remarkFourierMat N j) 2 (volume.restrict (omegaSet N)) :=
  MemLp.of_bound ((stronglyMeasurable_const.indicator measurableSet_Ico :
    StronglyMeasurable (remarkFourierMat N j))).aestronglyMeasurable
    (2 * Real.sqrt (N : ℝ)) (ae_of_all _ (norm_remarkFourierMat_le N j))

/-- Two-generator sequence in $\ell^2(\Lambda, \mathcal{M}_2)$ with Fourier matrices
`remarkFourierMat N`. -/
def remarkSeq {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) (j : Fin 2) : l2Matrix N r 2 :=
  (fourierEquiv hN hr).symm ((memLp_remarkFourierMat N j).toLp (remarkFourierMat N j))

/-- Almost-everywhere Fourier representation of `remarkSeq` on $\Omega$. -/
theorem fourierEquiv_remarkSeq_ae {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) (j : Fin 2) :
    (fourierEquiv hN hr (remarkSeq hN hr j) : ℝ → Mat 2) =ᵐ[volume.restrict (omegaSet N)]
      remarkFourierMat N j := by
  rw [remarkSeq, LinearIsometryEquiv.apply_symm_apply]
  exact (memLp_remarkFourierMat N j).coeFn_toLp

/-- Uniform Frobenius norm bound $\|\mathcal{F}(\mathbf{f}_j)(x)\|_{\mathcal{M}_2} \le 2\sqrt{N}$
almost everywhere on $\Omega$ for `remarkSeq`. -/
theorem norm_fourierEquiv_remarkSeq_le {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) (j : Fin 2) :
    ∀ᵐ x ∂volume.restrict (omegaSet N),
      ‖(fourierEquiv hN hr (remarkSeq hN hr j) : ℝ → Mat 2) x‖ ≤ 2 * Real.sqrt (N : ℝ) := by
  filter_upwards [fourierEquiv_remarkSeq_ae hN hr j] with x hx
  rw [hx]; exact norm_remarkFourierMat_le N j x

/-- `remarkSeq` generates a matrix-valued discrete Bessel sequence. -/
theorem isMatrixBessel_remarkSeq {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) :
    ∃ b₀ : ℝ, IsMatrixBessel (remarkSeq hN hr) b₀ :=
  (cor_corM3 hN hr).mpr ⟨2 * Real.sqrt (N : ℝ), by positivity, norm_fourierEquiv_remarkSeq_le hN hr⟩

/-- `remarkSeq` fails the lower frame inequality for every `a₀ > 0`. -/
theorem not_exists_lowerFrame_remarkSeq {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) :
    ¬ ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ g : l2Matrix N r 2,
      a₀ * ‖g‖ ^ 2 ≤
        ∑' idx : Lambda N r × Fin 2, ‖⟪shiftOp N r idx.1 (remarkSeq hN hr idx.2), g⟫_ℂ‖ ^ 2 := by
  rintro ⟨a₀, ha₀, hlow⟩
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let J : Set ℝ := Set.Ico (1 / (4 * (N : ℝ))) (2 / (4 * (N : ℝ)))
  have hJ_sub : J ⊆ omegaSet N := fun x hx ↦ by
    rw [omegaSet_def]; left
    have h2N : (2 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast Nat.mul_le_mul_left 2 hN
    exact ⟨le_trans (by positivity) hx.1, hx.2.trans_le
      ((div_le_div_of_nonneg_right h2N (by positivity)).trans_eq (by field_simp [hN0]; ring))⟩
  have hG_norm : ∀ x : ℝ,
      ‖(J.indicator fun _ ↦ matTwo 1 0 0 0) x‖ ^ 2 = J.indicator (fun _ ↦ (1 : ℝ)) x := fun x ↦ by
    by_cases hx : x ∈ J <;> simp [hx, norm_matTwo_sq]
  have hG_mem : MemLp (J.indicator fun _ ↦ matTwo 1 0 0 0) 2 (volume.restrict (omegaSet N)) :=
    MemLp.of_bound (stronglyMeasurable_const.indicator measurableSet_Ico).aestronglyMeasurable
      1 (ae_of_all _ fun x ↦ by
        rw [← Real.sqrt_sq (norm_nonneg _), hG_norm]
        exact (Real.sqrt_le_sqrt (y := 1)
          (by by_cases hx : x ∈ J <;> simp [hx])).trans_eq Real.sqrt_one)
  let G : L2Matrix N 2 := hG_mem.toLp (J.indicator fun _ ↦ matTwo 1 0 0 0)
  let g : l2Matrix N r 2 := (fourierEquiv hN hr).symm G
  have hg_pos : 0 < ‖g‖ ^ 2 := by
    rw [← norm_fourierEquiv hN hr g, LinearIsometryEquiv.apply_symm_apply, norm_L2Matrix_sq G,
      integral_congr_ae (hG_mem.coeFn_toLp.mono fun x hx ↦ by rw [hx, hG_norm]),
      setIntegral_indicator measurableSet_Ico, Set.inter_eq_self_of_subset_right hJ_sub,
      setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ico]
    have hdiff : (0 : ℝ) < 2 / (4 * (N : ℝ)) - 1 / (4 * (N : ℝ)) := by
      rw [show 2 / (4 * (N : ℝ)) - 1 / (4 * (N : ℝ)) = 1 / (4 * (N : ℝ)) by ring]; positivity
    rwa [ENNReal.toReal_ofReal hdiff.le]
  have hinner_zero : ∀ idx : Lambda N r × Fin 2,
      ⟪shiftOp N r idx.1 (remarkSeq hN hr idx.2), g⟫_ℂ = 0 := fun idx ↦ by
    rw [inner_shiftOp_eq_integral hN hr idx.1 (remarkSeq hN hr idx.2) g,
      LinearIsometryEquiv.apply_symm_apply, integral_congr_ae (g := fun _ ↦ (0 : ℂ)) ?_,
      integral_zero]
    filter_upwards [fourierEquiv_remarkSeq_ae hN hr idx.2, hG_mem.coeFn_toLp] with x hxF hxG
    rw [hxF, hxG]; by_cases hxJ : x ∈ J
    · rw [remarkFourierMat, Set.indicator_of_notMem
        (fun h : x ∈ Set.Ico 0 (1 / (4 * (N : ℝ))) ↦ not_lt_of_ge hxJ.1 h.2)]; simp
    · rw [Set.indicator_of_notMem hxJ]; simp
  have hspec := hlow g
  simp only [hinner_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    tsum_zero] at hspec
  linarith [mul_pos ha₀ hg_pos]

/-- `remarkSeq` is not a matrix-valued DFNS for any frame bounds `(a₀, b₀)`. -/
theorem not_isMatrixDFNS_remarkSeq {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) (a₀ b₀ : ℝ) :
    ¬ IsMatrixDFNS (remarkSeq hN hr) a₀ b₀ := fun hdfns ↦
  let ⟨ha₀, _, hall⟩ := isMatrixDFNS_iff.mp hdfns
  not_exists_lowerFrame_remarkSeq hN hr ⟨a₀, ha₀, fun g ↦ (hall g).2.1⟩

end Papers.arxiv_2508_00389
