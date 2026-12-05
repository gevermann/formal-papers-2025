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

public import Papers.arxiv_2508_00389.BesselConditions
public import Papers.arxiv_2508_00389.FrameCharacterization

/-!
# Perturbation of Matrix-Valued DFNS and Counterexamples (`arXiv:2508.00389v1`)

Fourier-sum and relative-error perturbation theorems for matrix-valued discrete frames of nonuniform
shifts, formal counterexamples to the oversights in Example 2.13, Example 3.2, and the line-1020
$\mathbb{N}_8$ subscript slip in Theorem 3.3, and genuine intended-domain perturbation witnesses on
`validParsevalSeq` ($N = 2, r = 1, n = 2, p = 16$).

## Main declarations

- `not_isMatrixDFNS_exam1Seq`, `gammaMat_exam1Seq_mul_conjTranspose_ae`,
  `not_gammaMat_exam1Seq_orthogonality`
- `isMatrixDFNS_add_of_isMatrixBessel`, `thm_PerMI`
- `pertExamSeq`, `pertExamFourierMat`, `fourierEquiv_pertExamSeq_ae`,
  `exam1Seq_add_pertExamSeq_two`, `not_norm_fourierEquiv_exam1Seq_add_pertExamSeq_le`,
  `norm_fourierEquiv_pertExamSeq_le`, `not_isMatrixDFNS_pertExamSeq`
- `thm_PerMIIx_mul`, `thm_PerMIIx`
- `pertValidSumSeq`, `isMatrixDFNS_pertValidSumSeq`, `pertValidRelSeq`,
  `isMatrixDFNS_pertValidRelSeq`, `not_isMatrixDFNS_pertValidRelSeq_fin8`

## Source correspondence

- `lalitkv-2.tex` L794–815 (Example 2.13 `\label{Ex3.10}`, eq. `(2.30)` `\label{exavv}`):
  `not_isMatrixDFNS_exam1Seq`, `gammaMat_exam1Seq_mul_conjTranspose_ae`,
  `not_gammaMat_exam1Seq_orthogonality`
- `lalitkv-2.tex` L822–863 (Theorem 3.1 `\label{PerMI}`): `isMatrixDFNS_add_of_isMatrixBessel`,
  `thm_PerMI`
- `lalitkv-2.tex` L865–997 (Example 3.2): `pertExamSeq`, `pertExamFourierMat`,
  `fourierEquiv_pertExamSeq_ae`, `exam1Seq_add_pertExamSeq_two`,
  `not_norm_fourierEquiv_exam1Seq_add_pertExamSeq_le`, `not_isMatrixDFNS_pertExamSeq`,
  `pertValidSumSeq`, `isMatrixDFNS_pertValidSumSeq`
- `lalitkv-2.tex` L1011–1056 (Theorem 3.3 `\label{PerMIIx}`): `thm_PerMIIx_mul`, `thm_PerMIIx`,
  `pertValidRelSeq`, `isMatrixDFNS_pertValidRelSeq`, `not_isMatrixDFNS_pertValidRelSeq_fin8`

## Formalization Notes

See `README.md#formalization-notes` §§1–3:
1. Example 2.13 and eq. `(2.30)` fail for $p = 8$ because
   $2p = 16 < 32 = 4 N n^2$ (`not_isMatrixDFNS_exam1Seq`) and
   $(\Gamma_{1,1}(x)\Gamma_{2,2}^*(x))_{0,0} = -4$ a.e. (`gammaMat_exam1Seq_mul_conjTranspose_ae`).
2. Example 3.2 (`L865–997`) has $\mathbf{g}_3(0)_{2,1} = -\frac{24}{25}i$, giving
   $\lVert\mathcal{F}(\mathbf{f}_3 + \mathbf{g}_3)(x)\rVert = \sqrt{2402}/25 > 1/25$ a.e.
   (`not_norm_fourierEquiv_exam1Seq_add_pertExamSeq_le`), and $p = 8$ again violates $2p \ge 32$
   (`not_isMatrixDFNS_pertExamSeq`); `pertValidSumSeq` ($p = 16$) provides a valid witness.
3. Line 1020 of Theorem 3.3 writes $\mathbb{N}_8$ instead of $\mathbb{N}_p$
   (`not_isMatrixDFNS_pertValidRelSeq_fin8` vs. `isMatrixDFNS_pertValidRelSeq`).
-/

public noncomputable section

namespace Papers.arxiv_2508_00389

open MeasureTheory Complex Matrix
open scoped ComplexOrder InnerProductSpace Matrix.Norms.Frobenius ENNReal

/-! ### 1. Counterexamples for `exam1Seq` ($N = 2, r = 1, n = 2, p = 8$) -/

/-- The `8`-generator family `exam1Seq` ($N = 2, r = 1, n = 2, p = 8$) does not form a matrix-valued
DFNS for any frame bounds `(a₀, b₀)` because $2p = 16 < 32 = 4 N n^2$. -/
theorem not_isMatrixDFNS_exam1Seq :
    ¬ ∃ a₀ b₀ : ℝ, IsMatrixDFNS exam1Seq a₀ b₀ :=
  not_isMatrixDFNS_of_two_mul_lt (N := 2) (by decide) (r := 1) odd_one (n := 2) (p := 8)
    (by decide) (by decide) zero_lt_two norm_fourierEquiv_exam1Seq_le

private lemma sum_fin_sixteen_even_odd (φ : Fin 16 → ℂ) :
    (∑ col : Fin 16, φ col) =
      ∑ j : Fin 8, (φ ⟨2 * j.1, by omega⟩ + φ ⟨2 * j.1 + 1, by omega⟩) := by
  rw [Fin.sum_univ_eight]
  simp [Fin.sum_univ_succ]
  ring

/-- Almost everywhere on $(0, 1/8)$, the $(0, 0)$ entry of
$\Gamma_{1,1}(x)\Gamma_{2,2}^*(x)$ for `exam1Seq` equals $-4$. -/
theorem gammaMat_exam1Seq_mul_conjTranspose_ae :
    ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) (1 / (4 * (2 : ℝ)))),
      (gammaMat (by decide) odd_one exam1Seq 0 0 x *
        (gammaMat (by decide) odd_one exam1Seq 1 1 x)ᴴ) 0 0 = -4 := by
  have hae_omega : ∀ᵐ y ∂volume.restrict (omegaSet 2),
      ∀ j : Fin 8, (fourierEquiv (by decide) odd_one (exam1Seq j) : ℝ → Mat 2) y =
        exam1FourierMat j y :=
    ae_all_iff.mpr fun j ↦ fourierEquiv_exam1Seq_ae (hN := by decide) (hr := odd_one) j
  have hae_fold :=
    (ae_omegaSet_iff_forall_omegaFoldPt_Ioo (N := 2) (by decide) _).mp hae_omega 0
  filter_upwards [hae_fold] with x hx
  rw [Matrix.mul_apply, sum_fin_sixteen_even_odd]
  have hphase : phaseVec 2 1 x 0 * star (phaseVec 2 1 x 0) = 1 := by
    rw [phaseVec_apply, RCLike.star_def, Complex.mul_conj', Complex.norm_exp]; simp
  have hterm : ∀ j : Fin 8,
      gammaMat (by decide) odd_one exam1Seq 0 0 x 0 ⟨2 * j.1, by omega⟩ *
          (gammaMat (by decide) odd_one exam1Seq 1 1 x)ᴴ ⟨2 * j.1, by omega⟩ 0 +
        gammaMat (by decide) odd_one exam1Seq 0 0 x 0 ⟨2 * j.1 + 1, by omega⟩ *
          (gammaMat (by decide) odd_one exam1Seq 1 1 x)ᴴ ⟨2 * j.1 + 1, by omega⟩ 0 =
        2 * (exam1FourierMat j (omegaFoldPt 2 x 0) 0 0 *
          star (exam1FourierMat j (omegaFoldPt 2 x 0) 1 1)) := fun j ↦ by
    simp only [Matrix.conjTranspose_apply, gammaMat_even_col, gammaMat_odd_col, psiVec_apply,
      upsilonVec_apply, hx j, star_mul]
    calc _ = (1 + phaseVec 2 1 x 0 * star (phaseVec 2 1 x 0)) *
            (exam1FourierMat j (omegaFoldPt 2 x 0) 0 0 *
              star (exam1FourierMat j (omegaFoldPt 2 x 0) 1 1)) := by ring
      _ = _ := by rw [hphase]; ring
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum,
    sum_exam1FourierMat_diag_mul_star]
  norm_num

/-- The off-diagonal block product $\Gamma_{1,1}(x)\Gamma_{2,2}^*(x)$ for `exam1Seq` does not
vanish almost everywhere on $(0, 1/8)$. -/
theorem not_gammaMat_exam1Seq_orthogonality :
    ¬ ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) (1 / (4 * (2 : ℝ)))),
      gammaMat (by decide) odd_one exam1Seq 0 0 x *
        (gammaMat (by decide) odd_one exam1Seq 1 1 x)ᴴ = 0 := fun hzero ↦ by
  have hfalse : ∀ᵐ _ ∂volume.restrict (Set.Ioo (0 : ℝ) (1 / (4 * (2 : ℝ)))), False := by
    filter_upwards [gammaMat_exam1Seq_mul_conjTranspose_ae, hzero] with x hx4 hx0
    rw [hx0, Matrix.zero_apply] at hx4
    norm_num at hx4
  rw [ae_iff] at hfalse
  simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hfalse
  have hpos : volume (Set.Ioo (0 : ℝ) (1 / (4 * (2 : ℝ)))) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_zero_iff.mpr (by norm_num)
  exact hpos hfalse

/-! ### 2. Fourier-Sum Perturbation Theorem -/

/-- General Bessel perturbation of a matrix-valued DFNS: if `f` is a DFNS with bounds `(a₀, b₀)` and
`d` is a Bessel sequence with bound `c₀ < a₀`, then `f + d` is a DFNS with bounds
`(√a₀ - √c₀)^2` and `2 c₀ + 2 b₀`. -/
theorem isMatrixDFNS_add_of_isMatrixBessel {N : ℕ} {r : ℤ} {n p : ℕ}
    {f d : Fin p → l2Matrix N r n} {a₀ b₀ c₀ : ℝ}
    (hf : IsMatrixDFNS f a₀ b₀) (hd : IsMatrixBessel d c₀) (hc₀ : c₀ < a₀) :
    IsMatrixDFNS (fun j ↦ f j + d j)
      ((Real.sqrt a₀ - Real.sqrt c₀) ^ 2) (2 * c₀ + 2 * b₀) := by
  have hbf : IsMatrixBessel f b₀ := hf.isMatrixBessel
  obtain ⟨ha₀, hab₀, hfh⟩ := isMatrixDFNS_iff.mp hf
  obtain ⟨hc₀_pos, hdh⟩ := isMatrixBessel_iff.mp hd
  have hsqrt_lt : Real.sqrt c₀ < Real.sqrt a₀ := Real.sqrt_lt_sqrt hc₀_pos.le hc₀
  have hdiff_pos : 0 < Real.sqrt a₀ - Real.sqrt c₀ := sub_pos.mpr hsqrt_lt
  have hlow_le_a₀ : (Real.sqrt a₀ - Real.sqrt c₀) ^ 2 ≤ a₀ := by
    have h1 : Real.sqrt a₀ - Real.sqrt c₀ ≤ Real.sqrt a₀ := sub_le_self _ (Real.sqrt_nonneg _)
    exact (pow_le_pow_left₀ hdiff_pos.le h1 2).trans_eq (Real.sq_sqrt ha₀.le)
  rw [isMatrixDFNS_iff]
  refine ⟨sq_pos_of_pos hdiff_pos, by linarith, fun h ↦ ?_⟩
  let U : l2Coeff N r p := analysisOp hbf h
  let W : l2Coeff N r p := analysisOp hd h
  have hUW_apply : ∀ idx : Lambda N r × Fin p,
      ((U + W : l2Coeff N r p) : Lambda N r × Fin p → ℂ) idx =
        ⟪shiftOp N r idx.1 (f idx.2 + d idx.2), h⟫_ℂ := fun idx ↦ by
    change (U : Lambda N r × Fin p → ℂ) idx + (W : Lambda N r × Fin p → ℂ) idx = _
    rw [analysisOp_apply, analysisOp_apply, map_add, inner_add_left]
  have hU_sq : ‖U‖ ^ 2 = ∑' idx : Lambda N r × Fin p, ‖⟪shiftOp N r idx.1 (f idx.2), h⟫_ℂ‖ ^ 2 := by
    rw [norm_l2Coeff_sq]; exact tsum_congr fun idx ↦ by rw [analysisOp_apply]
  have hW_sq : ‖W‖ ^ 2 = ∑' idx : Lambda N r × Fin p, ‖⟪shiftOp N r idx.1 (d idx.2), h⟫_ℂ‖ ^ 2 := by
    rw [norm_l2Coeff_sq]; exact tsum_congr fun idx ↦ by rw [analysisOp_apply]
  have hUW_sum : Summable (fun idx : Lambda N r × Fin p ↦
      ‖⟪shiftOp N r idx.1 (f idx.2 + d idx.2), h⟫_ℂ‖ ^ 2) := by
    have hs : Summable (fun idx : Lambda N r × Fin p ↦
        ‖((U + W : l2Coeff N r p) : Lambda N r × Fin p → ℂ) idx‖ ^ 2) := by
      simpa [show ((2 : ℝ≥0∞).toReal : ℝ) = 2 by norm_num, Real.rpow_two] using
        (U + W).2.summable (by norm_num)
    exact hs.congr fun idx ↦ by rw [hUW_apply]
  have hUW_sq :
      (∑' idx : Lambda N r × Fin p, ‖⟪shiftOp N r idx.1 (f idx.2 + d idx.2), h⟫_ℂ‖ ^ 2) =
        ‖U + W‖ ^ 2 := by
    rw [norm_l2Coeff_sq]; exact tsum_congr fun idx ↦ by rw [hUW_apply]
  have hU_low : a₀ * ‖h‖ ^ 2 ≤ ‖U‖ ^ 2 := by rw [hU_sq]; exact (hfh h).2.1
  have hU_up : ‖U‖ ^ 2 ≤ b₀ * ‖h‖ ^ 2 := by rw [hU_sq]; exact (hfh h).2.2
  have hW_up : ‖W‖ ^ 2 ≤ c₀ * ‖h‖ ^ 2 := by rw [hW_sq]; exact (hdh h).2
  have hU_norm_low : Real.sqrt a₀ * ‖h‖ ≤ ‖U‖ := by
    rw [← Real.sqrt_sq (norm_nonneg h), ← Real.sqrt_mul ha₀.le, ← Real.sqrt_sq (norm_nonneg U)]
    exact Real.sqrt_le_sqrt hU_low
  have hW_norm_up : ‖W‖ ≤ Real.sqrt c₀ * ‖h‖ := by
    rw [← Real.sqrt_sq (norm_nonneg h), ← Real.sqrt_mul hc₀_pos.le, ← Real.sqrt_sq (norm_nonneg W)]
    exact Real.sqrt_le_sqrt hW_up
  have htri_low : (Real.sqrt a₀ - Real.sqrt c₀) * ‖h‖ ≤ ‖U + W‖ := by
    have htri : ‖U‖ ≤ ‖U + W‖ + ‖W‖ := by
      simpa [add_sub_cancel_right] using norm_sub_le (U + W) W
    linarith
  have hlow : (Real.sqrt a₀ - Real.sqrt c₀) ^ 2 * ‖h‖ ^ 2 ≤ ‖U + W‖ ^ 2 := by
    have hmul_nonneg : 0 ≤ (Real.sqrt a₀ - Real.sqrt c₀) * ‖h‖ :=
      mul_nonneg hdiff_pos.le (norm_nonneg h)
    calc (Real.sqrt a₀ - Real.sqrt c₀) ^ 2 * ‖h‖ ^ 2
        = ((Real.sqrt a₀ - Real.sqrt c₀) * ‖h‖) ^ 2 := by ring
      _ ≤ ‖U + W‖ ^ 2 := pow_le_pow_left₀ hmul_nonneg htri_low 2
  have hup : ‖U + W‖ ^ 2 ≤ (2 * c₀ + 2 * b₀) * ‖h‖ ^ 2 := by
    have htri : ‖U + W‖ ≤ ‖U‖ + ‖W‖ := norm_add_le U W
    have hsq1 : ‖U + W‖ ^ 2 ≤ (‖U‖ + ‖W‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖U‖ - ‖W‖)]
  rw [hUW_sq]
  exact ⟨hUW_sum, hlow, hup⟩

private lemma isMatrixDFNS_neg {N : ℕ} {r : ℤ} {n p : ℕ} {f : Fin p → l2Matrix N r n}
    {a₀ b₀ : ℝ} (hf : IsMatrixDFNS f a₀ b₀) :
    IsMatrixDFNS (fun j ↦ -f j) a₀ b₀ := by
  rw [isMatrixDFNS_iff] at hf ⊢
  refine ⟨hf.1, hf.2.1, fun g ↦ ?_⟩
  have hterm : ∀ idx : Lambda N r × Fin p,
      ‖⟪shiftOp N r idx.1 (-f idx.2), g⟫_ℂ‖ ^ 2 = ‖⟪shiftOp N r idx.1 (f idx.2), g⟫_ℂ‖ ^ 2 :=
    fun idx ↦ by rw [map_neg, inner_neg_left, norm_neg]
  simp only [hterm]
  exact hf.2.2 g

private lemma pos_gen_of_isMatrixDFNS {N : ℕ} {r : ℤ} {n p : ℕ} (hn : 0 < n)
    {f : Fin p → l2Matrix N r n} {a₀ b₀ : ℝ} (hf : IsMatrixDFNS f a₀ b₀) : 0 < p := by
  by_contra hp
  have hp0 : p = 0 := Nat.eq_zero_of_not_pos hp
  subst hp0
  obtain ⟨ha₀, _, hall⟩ := isMatrixDFNS_iff.mp hf
  let g : l2Matrix N r n := l2MatrixSingle (lambdaEven N r 0) (1 : Mat n)
  have h1_pos : 0 < ‖(1 : Mat n)‖ ^ 2 := by
    rw [norm_mat_sq]
    exact Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      ⟨⟨0, hn⟩, Finset.mem_univ _, Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨⟨0, hn⟩, Finset.mem_univ _, by simp⟩⟩
  have hg_pos : 0 < ‖g‖ ^ 2 := by rw [norm_l2MatrixSingle]; exact h1_pos
  have hlow := (hall g).2.1
  have hzero : (∑' idx : Lambda N r × Fin 0, ‖⟪shiftOp N r idx.1 (f idx.2), g⟫_ℂ‖ ^ 2) = 0 := by
    have : IsEmpty (Lambda N r × Fin 0) := inferInstance
    exact tsum_empty
  rw [hzero] at hlow
  linarith [mul_pos ha₀ hg_pos]

/-- If `f` generates a matrix-valued DFNS with frame bounds `a₀` and `b₀`, and `g` satisfies
$\|\mathcal{F}(\mathbf{f}_j + \mathbf{g}_j)(x)\|_{\mathcal{M}_n} \le \varepsilon <
2^{p-1} \varepsilon^2 n^2 < a_0$ almost everywhere on $\Omega$, then `g` generates a matrix-valued
DFNS with frame bounds $(\sqrt{a_0} - \sqrt{2^{p-1}\varepsilon^2 n^2})^2$ and
$2^p \varepsilon^2 n^2 + 2 b_0$. -/
theorem thm_PerMI {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) {n p : ℕ} (hn : 0 < n)
    {f g : Fin p → l2Matrix N r n} {a₀ b₀ ε : ℝ} (hf : IsMatrixDFNS f a₀ b₀)
    (hFG : ∀ j : Fin p, ∀ᵐ x ∂volume.restrict (omegaSet N),
      ‖(fourierEquiv hN hr (f j + g j) : ℝ → Mat n) x‖ ≤ ε)
    (hε1 : ε < (2 : ℝ) ^ (p - 1) * ε ^ 2 * (n : ℝ) ^ 2)
    (hε2 : (2 : ℝ) ^ (p - 1) * ε ^ 2 * (n : ℝ) ^ 2 < a₀) :
    IsMatrixDFNS g
      ((Real.sqrt a₀ - Real.sqrt ((2 : ℝ) ^ (p - 1) * ε ^ 2 * (n : ℝ) ^ 2)) ^ 2)
      ((2 : ℝ) ^ p * ε ^ 2 * (n : ℝ) ^ 2 + 2 * b₀) := by
  have hp : 0 < p := pos_gen_of_isMatrixDFNS hn hf
  have hε_nonneg : 0 ≤ ε := by
    by_contra hneg
    push Not at hneg
    have hfalse : ∀ᵐ _ ∂volume.restrict (omegaSet N), False := by
      filter_upwards [hFG ⟨0, hp⟩] with x hx
      linarith [norm_nonneg ((fourierEquiv hN hr (f ⟨0, hp⟩ + g ⟨0, hp⟩) : ℝ → Mat n) x)]
    rw [ae_iff] at hfalse
    simp [volume_omegaSet hN] at hfalse
  have hε_ne : ε ≠ 0 := by
    rintro rfl
    simp at hε1
  have hε_pos : 0 < ε := lt_of_le_of_ne hε_nonneg hε_ne.symm
  have hd : IsMatrixBessel (fun j ↦ f j + g j) ((2 : ℝ) ^ (p - 1) * ε ^ 2 * (n : ℝ) ^ 2) :=
    thm_thmM1 hN hr hn hε_pos hFG
  have hpert := isMatrixDFNS_add_of_isMatrixBessel (isMatrixDFNS_neg hf) hd hε2
  have hfun : (fun j : Fin p ↦ -f j + (f j + g j)) = g := funext fun j ↦ neg_add_cancel_left _ _
  have hup_eq : 2 * ((2 : ℝ) ^ (p - 1) * ε ^ 2 * (n : ℝ) ^ 2) + 2 * b₀ =
      (2 : ℝ) ^ p * ε ^ 2 * (n : ℝ) ^ 2 + 2 * b₀ := by
    have h2p : (2 : ℝ) * (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ p := by
      cases p with
      | zero => cases Nat.not_lt_zero 0 hp
      | succ k => simp [pow_succ']
    calc 2 * ((2 : ℝ) ^ (p - 1) * ε ^ 2 * (n : ℝ) ^ 2) + 2 * b₀
        = ((2 : ℝ) * (2 : ℝ) ^ (p - 1)) * ε ^ 2 * (n : ℝ) ^ 2 + 2 * b₀ := by ring
      _ = (2 : ℝ) ^ p * ε ^ 2 * (n : ℝ) ^ 2 + 2 * b₀ := by rw [h2p]
  rwa [hfun, hup_eq] at hpert

/-! ### 3. Concrete `8`-Generator Perturbation Candidate and Counterexamples -/

/-- Concrete `8`-element candidate perturbation sequence in
$\ell^2(\{0, 1/2\} + 2\mathbb{Z}, \mathcal{M}_2)$. -/
def pertExamSeq (j : Fin 8) : l2Matrix 2 1 2 :=
  let s := @l2MatrixSingle 2 1 2
  let μ0 := lambdaEven 2 1 0; let μ4 := lambdaEven 2 1 2
  let ν0 := lambdaCoset 2 1 0; let ν4 := lambdaCoset 2 1 2
  let c24 : ℂ := -(24 / 25 : ℂ)
  match j with
  | ⟨0, _⟩ => s μ0 (matTwo c24 0 0 c24) + s μ4 (matTwo 0 (-1) (-1) 0)
  | ⟨1, _⟩ => s μ0 (matTwo c24 0 0 (-c24)) + s μ4 (matTwo 0 Complex.I (-Complex.I) 0)
  | ⟨2, _⟩ => s μ0 (matTwo 0 (c24 * Complex.I) (c24 * Complex.I) 0) + s μ4 (matTwo 0 (-1) (-1) 0)
  | ⟨3, _⟩ => s μ0 (matTwo 0 c24 c24 0) + s μ4 (matTwo (-1) 0 0 1)
  | ⟨4, _⟩ => s ν0 (matTwo (-1) 0 0 (-1)) + s ν4 (matTwo 0 (-1) (-1) 0)
  | ⟨5, _⟩ => s ν0 (matTwo (-1) 0 0 1) + s ν4 (matTwo 0 Complex.I (-Complex.I) 0)
  | ⟨6, _⟩ => s ν0 (matTwo 0 (-Complex.I) Complex.I 0) + s ν4 (matTwo 0 (-1) (-1) 0)
  | ⟨7, _⟩ => s ν0 (matTwo 0 (-1) (-1) 0) + s ν4 (matTwo (-1) 0 0 1)

/-- Explicit `2 × 2` Fourier matrix representatives for `pertExamSeq`. -/
def pertExamFourierMat (j : Fin 8) (x : ℝ) : Mat 2 :=
  let e1 : ℂ := Complex.exp (Real.pi * Complex.I * x)
  let e8 : ℂ := Complex.exp (8 * Real.pi * Complex.I * x)
  let e9 : ℂ := Complex.exp (9 * Real.pi * Complex.I * x)
  let c24 : ℂ := -(24 / 25 : ℂ)
  match j with
  | ⟨0, _⟩ => matTwo c24 (-e8) (-e8) c24
  | ⟨1, _⟩ => matTwo c24 (Complex.I * e8) (-Complex.I * e8) (-c24)
  | ⟨2, _⟩ => matTwo 0 (c24 * Complex.I - e8) (c24 * Complex.I - e8) 0
  | ⟨3, _⟩ => matTwo (-e8) c24 c24 e8
  | ⟨4, _⟩ => matTwo (-e1) (-e9) (-e9) (-e1)
  | ⟨5, _⟩ => matTwo (-e1) (Complex.I * e9) (-Complex.I * e9) e1
  | ⟨6, _⟩ => matTwo 0 (-Complex.I * e1 - e9) (Complex.I * e1 - e9) 0
  | ⟨7, _⟩ => matTwo (-e9) (-e1) (-e1) e9

private lemma fourierEquiv_add_single_ae {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r)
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

/-- Almost-everywhere identification of `fourierEquiv _ _ (pertExamSeq j)` with
`pertExamFourierMat j` on `omegaSet 2`. -/
theorem fourierEquiv_pertExamSeq_ae {hN : 0 < 2} {hr : Odd (1 : ℤ)} (j : Fin 8) :
    (fourierEquiv hN hr (pertExamSeq j) : ℝ → Mat 2) =ᵐ[volume.restrict (omegaSet 2)]
      pertExamFourierMat j := by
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
    refine (fourierEquiv_add_single_ae hN hr _ _ _ _).trans (ae_of_all _ fun x ↦ ?_) <;>
    (simp only [hexp0, hexp4, hexp1, hexp9, pertExamFourierMat, smul_add_smul_matTwo];
      congr 1 <;> ring)

/-- Explicit evaluation of `exam1Seq 2 + pertExamSeq 2`, supported at $\lambda = 0$ with
off-diagonal entries $\frac{1}{25}i$ and $-\frac{49}{25}i$. -/
theorem exam1Seq_add_pertExamSeq_two :
    exam1Seq 2 + pertExamSeq 2 =
      l2MatrixSingle (lambdaEven 2 1 0)
        (matTwo 0 ((1 / 25 : ℂ) * Complex.I) (-(49 / 25 : ℂ) * Complex.I) 0) := by
  have hadd : ∀ (u v : l2Matrix 2 1 2) (μ : Lambda 2 1),
      ((u + v : l2Matrix 2 1 2) : ∀ _ : Lambda 2 1, Mat 2) μ =
        (u : ∀ _ : Lambda 2 1, Mat 2) μ + (v : ∀ _ : Lambda 2 1, Mat 2) μ := fun _ _ _ ↦ rfl
  ext μ m k
  change ((exam1Seq 2 + pertExamSeq 2 : l2Matrix 2 1 2) : ∀ _ : Lambda 2 1, Mat 2) μ m k = _
  rw [hadd, exam1Seq_two, hadd]
  dsimp only [pertExamSeq]
  rw [hadd]
  simp only [Matrix.add_apply]
  by_cases h0 : μ = lambdaEven 2 1 0
  · rw [h0]
    have hne : lambdaEven 2 1 0 ≠ lambdaEven 2 1 2 := fun h ↦ by
      have hv := congrArg Subtype.val h; simp [coe_lambdaEven] at hv
    simp only [l2MatrixSingle_apply_self, l2MatrixSingle_apply_of_ne hne, Matrix.zero_apply,
      add_zero]
    fin_cases m <;> fin_cases k <;> simp [matTwo_apply] <;> ring
  · by_cases h4 : μ = lambdaEven 2 1 2
    · rw [h4]
      have hne0 : lambdaEven 2 1 2 ≠ lambdaEven 2 1 0 := by rwa [← h4]
      simp only [l2MatrixSingle_apply_self, l2MatrixSingle_apply_of_ne hne0, Matrix.zero_apply,
        zero_add]
      fin_cases m <;> fin_cases k <;> simp [matTwo_apply]
    · simp [l2MatrixSingle_apply_of_ne h0, l2MatrixSingle_apply_of_ne h4]

/-- The uniform bound `‖fourierEquiv _ _ (exam1Seq j + pertExamSeq j) x‖ ≤ 1 / 25` fails for
`j = 2`, where the Frobenius norm equals $\sqrt{2402}/25 > 1/25$ a.e. on `omegaSet 2`. -/
theorem not_norm_fourierEquiv_exam1Seq_add_pertExamSeq_le :
    ¬ ∀ j : Fin 8, ∀ᵐ x ∂volume.restrict (omegaSet 2),
      ‖(fourierEquiv (by decide) odd_one (exam1Seq j + pertExamSeq j) : ℝ → Mat 2) x‖ ≤
        1 / 25 := fun hall ↦ by
  have hae2 := hall 2
  rw [exam1Seq_add_pertExamSeq_two] at hae2
  have hsingle := fourierEquiv_l2MatrixSingle_ae (N := 2) (by decide) (r := 1) odd_one
    (lambdaEven 2 1 0) (matTwo 0 ((1 / 25 : ℂ) * Complex.I) (-(49 / 25 : ℂ) * Complex.I) 0)
  have hfalse : ∀ᵐ _ ∂volume.restrict (omegaSet 2), False := by
    filter_upwards [hae2, hsingle] with x hle hx
    rw [hx, norm_smul, coe_lambdaEven] at hle
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero,
      norm_one, one_mul] at hle
    have hsq_le : ‖matTwo 0 ((1 / 25 : ℂ) * Complex.I) (-(49 / 25 : ℂ) * Complex.I) 0‖ ^ 2 ≤
        (1 / 25 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [norm_matTwo_sq] at hsq_le
    simp only [norm_zero, norm_mul, norm_neg, Complex.norm_I] at hsq_le
    norm_num at hsq_le
  rw [ae_iff] at hfalse
  simp [volume_omegaSet (N := 2) (by decide)] at hfalse

/-- Uniform Frobenius norm bound `‖fourierEquiv _ _ (pertExamSeq j) x‖ ≤ 3` almost everywhere on
`omegaSet 2`. -/
theorem norm_fourierEquiv_pertExamSeq_le :
    ∀ j : Fin 8, ∀ᵐ x ∂volume.restrict (omegaSet 2),
      ‖(fourierEquiv (by decide) odd_one (pertExamSeq j) : ℝ → Mat 2) x‖ ≤ 3 := fun j ↦ by
  filter_upwards [fourierEquiv_pertExamSeq_ae (hN := by decide) (hr := odd_one) j] with x hx
  rw [hx]
  have hnorm_exp {z : ℂ} (hz : z.re = 0) : ‖Complex.exp z‖ = 1 := by
    rw [Complex.norm_exp, hz, Real.exp_zero]
  have he1 : ‖Complex.exp ((Real.pi : ℂ) * Complex.I * (x : ℂ))‖ = 1 := hnorm_exp (by simp)
  have he8 : ‖Complex.exp (8 * (Real.pi : ℂ) * Complex.I * (x : ℂ))‖ = 1 := hnorm_exp (by simp)
  have he9 : ‖Complex.exp (9 * (Real.pi : ℂ) * Complex.I * (x : ℂ))‖ = 1 := hnorm_exp (by simp)
  have hsq : ‖pertExamFourierMat j x‖ ^ 2 ≤ (3 : ℝ) ^ 2 := by
    fin_cases j
    · simp only [pertExamFourierMat, norm_matTwo_sq, norm_neg, he8]; norm_num
    · simp only [pertExamFourierMat, norm_matTwo_sq, norm_neg, norm_mul, Complex.norm_I, he8]
      norm_num
    · simp only [pertExamFourierMat, norm_matTwo_sq, norm_zero]
      have htri : ‖(-(24 / 25 : ℂ)) * Complex.I -
          Complex.exp (8 * (Real.pi : ℂ) * Complex.I * (x : ℂ))‖ ≤ 24 / 25 + 1 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, Complex.norm_I, mul_one, he8]; norm_num
      have hsq_tri := pow_le_pow_left₀ (norm_nonneg _) htri 2
      linarith
    · simp only [pertExamFourierMat, norm_matTwo_sq, norm_neg, he8]; norm_num
    · simp only [pertExamFourierMat, norm_matTwo_sq, norm_neg, he1, he9]; norm_num
    · simp only [pertExamFourierMat, norm_matTwo_sq, norm_neg, norm_mul, Complex.norm_I, he1, he9]
      norm_num
    · simp only [pertExamFourierMat, norm_matTwo_sq, norm_zero]
      have h1 : ‖-Complex.I * Complex.exp ((Real.pi : ℂ) * Complex.I * (x : ℂ)) -
          Complex.exp (9 * (Real.pi : ℂ) * Complex.I * (x : ℂ))‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_neg, Complex.norm_I, one_mul, he1, he9]; norm_num
      have h2 : ‖Complex.I * Complex.exp ((Real.pi : ℂ) * Complex.I * (x : ℂ)) -
          Complex.exp (9 * (Real.pi : ℂ) * Complex.I * (x : ℂ))‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, Complex.norm_I, one_mul, he1, he9]; norm_num
      linarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, pow_le_pow_left₀ (norm_nonneg _) h2 2]
    · simp only [pertExamFourierMat, norm_matTwo_sq, norm_neg, he1, he9]; norm_num
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 3)]
  exact Real.sqrt_le_sqrt hsq

/-- The `8`-generator family `pertExamSeq` ($N = 2, r = 1, n = 2, p = 8$) does not form a
matrix-valued DFNS for any frame bounds `(a₀, b₀)` because $2p = 16 < 32 = 4 N n^2$. -/
theorem not_isMatrixDFNS_pertExamSeq :
    ¬ ∃ a₀ b₀ : ℝ, IsMatrixDFNS pertExamSeq a₀ b₀ :=
  not_isMatrixDFNS_of_two_mul_lt (N := 2) (by decide) (r := 1) odd_one (n := 2) (p := 8)
    (by decide) (by decide) (by norm_num : (0 : ℝ) < 3) norm_fourierEquiv_pertExamSeq_le

/-! ### 4. Relative-Error Perturbation Theorem -/

/-- Multiplicative relative-error perturbation of a matrix-valued DFNS: if `f` generates a
matrix-valued DFNS with frame bounds `a₀` and `b₀`, and
$\|\mathcal{F}(\mathbf{g}_j)(x) - \mathcal{F}(\mathbf{f}_j)(x)\|_{\mathcal{M}_n} \le
\varepsilon \|\mathcal{F}(\mathbf{f}_j)(x)\|_{\mathcal{M}_n}$ almost everywhere on $\Omega$ with
$\varepsilon > 0$ and $\varepsilon^2 < a_0 / (2^{p-1} (N + b_0)^2 n^2)$, then `g` generates a
matrix-valued DFNS with frame bounds
$(\sqrt{a_0} - \sqrt{2^{p-1}\varepsilon^2 (N + b_0)^2 n^2})^2$ and
$2^p \varepsilon^2 (N + b_0)^2 n^2 + 2 b_0$. -/
theorem thm_PerMIIx_mul {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) {n p : ℕ} (hn : 0 < n)
    {f g : Fin p → l2Matrix N r n} {a₀ b₀ ε : ℝ} (hf : IsMatrixDFNS f a₀ b₀) (hε0 : 0 < ε)
    (hrel : ∀ j : Fin p, ∀ᵐ x ∂volume.restrict (omegaSet N),
      ‖(fourierEquiv hN hr (g j) : ℝ → Mat n) x -
        (fourierEquiv hN hr (f j) : ℝ → Mat n) x‖ ≤
        ε * ‖(fourierEquiv hN hr (f j) : ℝ → Mat n) x‖)
    (hε : ε ^ 2 < a₀ / ((2 : ℝ) ^ (p - 1) * ((N : ℝ) + b₀) ^ 2 * (n : ℝ) ^ 2)) :
    IsMatrixDFNS g
      ((Real.sqrt a₀ -
        Real.sqrt ((2 : ℝ) ^ (p - 1) * ε ^ 2 * ((N : ℝ) + b₀) ^ 2 * (n : ℝ) ^ 2)) ^ 2)
      ((2 : ℝ) ^ p * ε ^ 2 * ((N : ℝ) + b₀) ^ 2 * (n : ℝ) ^ 2 + 2 * b₀) := by
  have hp : 0 < p := pos_gen_of_isMatrixDFNS hn hf
  have hbf : IsMatrixBessel f b₀ := hf.isMatrixBessel
  have hb₀ : 0 < b₀ := (isMatrixBessel_iff.mp hbf).1
  have hNb_pos : 0 < (N : ℝ) + b₀ := add_pos (Nat.cast_pos.mpr hN) hb₀
  have hden_pos : 0 < (2 : ℝ) ^ (p - 1) * ((N : ℝ) + b₀) ^ 2 * (n : ℝ) ^ 2 :=
    mul_pos (mul_pos (by positivity) (sq_pos_of_pos hNb_pos)) (sq_pos_of_pos (Nat.cast_pos.mpr hn))
  have hc₀_lt : (2 : ℝ) ^ (p - 1) * (ε * ((N : ℝ) + b₀)) ^ 2 * (n : ℝ) ^ 2 < a₀ := by
    have hlt := (lt_div_iff₀ hden_pos).mp hε
    linarith [show (2 : ℝ) ^ (p - 1) * (ε * ((N : ℝ) + b₀)) ^ 2 * (n : ℝ) ^ 2 =
      ε ^ 2 * ((2 : ℝ) ^ (p - 1) * ((N : ℝ) + b₀) ^ 2 * (n : ℝ) ^ 2) by ring]
  have hdiff_bdd : ∀ j : Fin p, ∀ᵐ x ∂volume.restrict (omegaSet N),
      ‖(fourierEquiv hN hr (g j - f j) : ℝ → Mat n) x‖ ≤ ε * ((N : ℝ) + b₀) := fun j ↦ by
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (fourierEquiv hN hr (g j)) (fourierEquiv hN hr (f j)),
      hrel j, thm_thmM2 hN hr hbf j] with x hx_sub hx_rel hx_bdd
    rw [hx_sub, Pi.sub_apply]
    exact hx_rel.trans (mul_le_mul_of_nonneg_left hx_bdd hε0.le)
  have hd : IsMatrixBessel (fun j ↦ g j - f j)
      ((2 : ℝ) ^ (p - 1) * (ε * ((N : ℝ) + b₀)) ^ 2 * (n : ℝ) ^ 2) :=
    thm_thmM1 hN hr hn (mul_pos hε0 hNb_pos) hdiff_bdd
  have hpert := isMatrixDFNS_add_of_isMatrixBessel hf hd hc₀_lt
  have hfun : (fun j : Fin p ↦ f j + (g j - f j)) = g := funext fun j ↦ add_sub_cancel _ _
  have hc_eq : (2 : ℝ) ^ (p - 1) * (ε * ((N : ℝ) + b₀)) ^ 2 * (n : ℝ) ^ 2 =
      (2 : ℝ) ^ (p - 1) * ε ^ 2 * ((N : ℝ) + b₀) ^ 2 * (n : ℝ) ^ 2 := by ring
  have hup_eq : 2 * ((2 : ℝ) ^ (p - 1) * ε ^ 2 * ((N : ℝ) + b₀) ^ 2 * (n : ℝ) ^ 2) + 2 * b₀ =
      (2 : ℝ) ^ p * ε ^ 2 * ((N : ℝ) + b₀) ^ 2 * (n : ℝ) ^ 2 + 2 * b₀ := by
    have h2p : (2 : ℝ) * (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ p := by
      cases p with
      | zero => cases Nat.not_lt_zero 0 hp
      | succ k => simp [pow_succ']
    calc 2 * ((2 : ℝ) ^ (p - 1) * ε ^ 2 * ((N : ℝ) + b₀) ^ 2 * (n : ℝ) ^ 2) + 2 * b₀
        = ((2 : ℝ) * (2 : ℝ) ^ (p - 1)) * ε ^ 2 * ((N : ℝ) + b₀) ^ 2 * (n : ℝ) ^ 2 + 2 * b₀ := by
            ring
      _ = (2 : ℝ) ^ p * ε ^ 2 * ((N : ℝ) + b₀) ^ 2 * (n : ℝ) ^ 2 + 2 * b₀ := by rw [h2p]
  rwa [hfun, hc_eq, hup_eq] at hpert

/-- Quotient form of relative-error perturbation for a matrix-valued DFNS: if `f` generates a
matrix-valued DFNS with bounds `a₀` and `b₀`, $\mathcal{F}(\mathbf{f}_j)(x) \ne 0$ almost
everywhere on $\Omega$, and $\|\mathcal{F}(\mathbf{g}_j)(x) - \mathcal{F}(\mathbf{f}_j)(x)\| /
\|\mathcal{F}(\mathbf{f}_j)(x)\| \le \varepsilon$ almost everywhere on $\Omega$ with
$\varepsilon > 0$ and $\varepsilon^2 < a_0 / (2^{p-1} (N + b_0)^2 n^2)$, then `g` generates a
matrix-valued DFNS with bounds $(\sqrt{a_0} - \sqrt{2^{p-1}\varepsilon^2 (N + b_0)^2 n^2})^2$ and
$2^p \varepsilon^2 (N + b_0)^2 n^2 + 2 b_0$. -/
theorem thm_PerMIIx {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) {n p : ℕ} (hn : 0 < n)
    {f g : Fin p → l2Matrix N r n} {a₀ b₀ ε : ℝ} (hf : IsMatrixDFNS f a₀ b₀) (hε0 : 0 < ε)
    (hnz : ∀ j : Fin p, ∀ᵐ x ∂volume.restrict (omegaSet N),
      (fourierEquiv hN hr (f j) : ℝ → Mat n) x ≠ 0)
    (hrel : ∀ j : Fin p, ∀ᵐ x ∂volume.restrict (omegaSet N),
      ‖(fourierEquiv hN hr (g j) : ℝ → Mat n) x -
        (fourierEquiv hN hr (f j) : ℝ → Mat n) x‖ /
        ‖(fourierEquiv hN hr (f j) : ℝ → Mat n) x‖ ≤ ε)
    (hε : ε ^ 2 < a₀ / ((2 : ℝ) ^ (p - 1) * ((N : ℝ) + b₀) ^ 2 * (n : ℝ) ^ 2)) :
    IsMatrixDFNS g
      ((Real.sqrt a₀ -
        Real.sqrt ((2 : ℝ) ^ (p - 1) * ε ^ 2 * ((N : ℝ) + b₀) ^ 2 * (n : ℝ) ^ 2)) ^ 2)
      ((2 : ℝ) ^ p * ε ^ 2 * ((N : ℝ) + b₀) ^ 2 * (n : ℝ) ^ 2 + 2 * b₀) := by
  refine thm_PerMIIx_mul hN hr hn hf hε0 (fun j ↦ ?_) hε
  filter_upwards [hnz j, hrel j] with x hx_nz hx_rel
  exact (div_le_iff₀ (norm_pos_iff.mpr hx_nz)).mp hx_rel

/-! ### 5. Joint Intended-Domain Non-Vacuity Witnesses (`N = 2, r = 1, n = 2, p = 16`) -/

/-- Concrete `16`-generator sequence on $\ell^2(\{0, 1/2\} + 2\mathbb{Z}, \mathcal{M}_2)$
instantiating all hypotheses of `thm_PerMI` against `validParsevalSeq` (`ε = 1 / 500`). -/
def pertValidSumSeq (j : Fin 16) : l2Matrix 2 1 2 :=
  (-(499 / 500 : ℂ)) • validParsevalSeq j

/-- Non-vacuous intended-domain instantiation of `thm_PerMI` ($N = 2, r = 1, n = 2, p = 16$,
$a_0 = b_0 = 1$, $\varepsilon = 1/500$). -/
theorem isMatrixDFNS_pertValidSumSeq :
    IsMatrixDFNS pertValidSumSeq
      ((Real.sqrt 1 - Real.sqrt ((2 : ℝ) ^ (16 - 1) * (1 / 500 : ℝ) ^ 2 * ((2 : ℕ) : ℝ) ^ 2)) ^ 2)
      ((2 : ℝ) ^ 16 * (1 / 500 : ℝ) ^ 2 * ((2 : ℕ) : ℝ) ^ 2 + 2 * 1) := by
  refine thm_PerMI (N := 2) (by decide) (r := 1) odd_one (n := 2) (p := 16) (by decide)
    isMatrixDFNS_validParsevalSeq (fun j ↦ ?_) (by norm_num) (by norm_num)
  have hsum : validParsevalSeq j + pertValidSumSeq j = ((1 / 500 : ℂ)) • validParsevalSeq j := by
    calc validParsevalSeq j + pertValidSumSeq j
        = (1 : ℂ) • validParsevalSeq j + (-(499 / 500 : ℂ)) • validParsevalSeq j := by
            rw [one_smul]; rfl
      _ = ((1 : ℂ) + (-(499 / 500 : ℂ))) • validParsevalSeq j := (add_smul _ _ _).symm
      _ = ((1 / 500 : ℂ)) • validParsevalSeq j := by congr 1; norm_num
  rw [hsum, map_smul]
  filter_upwards [Lp.coeFn_smul ((1 / 500 : ℂ))
      (fourierEquiv (by decide : 0 < 2) odd_one (validParsevalSeq j)),
    norm_fourierEquiv_validParsevalSeq_ae j] with x hx_smul hx_norm
  rw [hx_smul, Pi.smul_apply, norm_smul, hx_norm]
  norm_num

/-- Concrete `16`-generator sequence on $\ell^2(\{0, 1/2\} + 2\mathbb{Z}, \mathcal{M}_2)$
instantiating all hypotheses of `thm_PerMIIx` against `validParsevalSeq` (`ε = 1 / 2000`). -/
def pertValidRelSeq (j : Fin 16) : l2Matrix 2 1 2 :=
  ((2001 / 2000 : ℂ)) • validParsevalSeq j

/-- Non-vacuous intended-domain instantiation of `thm_PerMIIx` ($N = 2, r = 1, n = 2, p = 16$,
$a_0 = b_0 = 1$, $\varepsilon = 1/2000$), verifying joint satisfiability of `IsMatrixDFNS`, the
almost-everywhere non-vanishing Fourier denominator guard, and the relative-error bound. -/
theorem isMatrixDFNS_pertValidRelSeq :
    IsMatrixDFNS pertValidRelSeq
      ((Real.sqrt 1 -
        Real.sqrt ((2 : ℝ) ^ (16 - 1) * (1 / 2000 : ℝ) ^ 2 *
          (((2 : ℕ) : ℝ) + 1) ^ 2 * ((2 : ℕ) : ℝ) ^ 2)) ^ 2)
      ((2 : ℝ) ^ 16 * (1 / 2000 : ℝ) ^ 2 * (((2 : ℕ) : ℝ) + 1) ^ 2 * ((2 : ℕ) : ℝ) ^ 2 +
        2 * 1) := by
  refine thm_PerMIIx (N := 2) (by decide) (r := 1) odd_one (n := 2) (p := 16) (by decide)
    isMatrixDFNS_validParsevalSeq (by norm_num) (fun j ↦ ?_) (fun j ↦ ?_) (by norm_num)
  · filter_upwards [norm_fourierEquiv_validParsevalSeq_ae j] with x hx
    exact norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)
  · have hdiff : pertValidRelSeq j - validParsevalSeq j =
        ((1 / 2000 : ℂ)) • validParsevalSeq j := by
      calc pertValidRelSeq j - validParsevalSeq j
          = ((2001 / 2000 : ℂ)) • validParsevalSeq j - (1 : ℂ) • validParsevalSeq j := by
              rw [one_smul]; rfl
        _ = (((2001 / 2000 : ℂ)) - (1 : ℂ)) • validParsevalSeq j := (sub_smul _ _ _).symm
        _ = ((1 / 2000 : ℂ)) • validParsevalSeq j := by congr 1; norm_num
    filter_upwards [Lp.coeFn_sub (fourierEquiv (by decide : 0 < 2) odd_one (pertValidRelSeq j))
        (fourierEquiv (by decide : 0 < 2) odd_one (validParsevalSeq j)),
      Lp.coeFn_smul ((1 / 2000 : ℂ))
        (fourierEquiv (by decide : 0 < 2) odd_one (validParsevalSeq j)),
      norm_fourierEquiv_validParsevalSeq_ae j] with x hx_sub hx_smul hx_norm
    have hsub_eq :
        (fourierEquiv (by decide : 0 < 2) odd_one (pertValidRelSeq j) : ℝ → Mat 2) x -
          (fourierEquiv (by decide : 0 < 2) odd_one (validParsevalSeq j) : ℝ → Mat 2) x =
          ((1 / 2000 : ℂ)) •
            (fourierEquiv (by decide : 0 < 2) odd_one (validParsevalSeq j) : ℝ → Mat 2) x := by
      have h1 := congrArg (fun F : L2Matrix 2 2 ↦ (F : ℝ → Mat 2) x)
        (by rw [← map_sub, hdiff, map_smul] :
          fourierEquiv (by decide : 0 < 2) odd_one (pertValidRelSeq j) -
            fourierEquiv (by decide : 0 < 2) odd_one (validParsevalSeq j) =
            ((1 / 2000 : ℂ)) • fourierEquiv (by decide : 0 < 2) odd_one (validParsevalSeq j))
      rwa [hx_sub, Pi.sub_apply, hx_smul, Pi.smul_apply] at h1
    rw [hsub_eq, norm_smul, hx_norm]
    norm_num

/-- Although `pertValidRelSeq` satisfies the relative-error perturbation hypotheses for `p = 16`
and forms a matrix-valued DFNS (`isMatrixDFNS_pertValidRelSeq`), restricting to its first `8`
generators fails to form a matrix-valued DFNS for any frame bounds `(a₀, b₀)` because
$2 \cdot 8 = 16 < 32 = 4 N n^2$. -/
theorem not_isMatrixDFNS_pertValidRelSeq_fin8 :
    ¬ ∃ a₀ b₀ : ℝ, IsMatrixDFNS (fun j : Fin 8 ↦ pertValidRelSeq ⟨j.1, by omega⟩) a₀ b₀ := by
  refine not_isMatrixDFNS_of_two_mul_lt (N := 2) (by decide) (r := 1) odd_one (n := 2) (p := 8)
    (by decide) (by decide) (b₀ := 2001 / 2000) (by norm_num) fun j ↦ ?_
  dsimp only [pertValidRelSeq]
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul ((2001 / 2000 : ℂ))
      (fourierEquiv (by decide : 0 < 2) odd_one (validParsevalSeq ⟨j.1, by omega⟩)),
    norm_fourierEquiv_validParsevalSeq_ae ⟨j.1, by omega⟩] with x hx_smul hx_norm
  rw [hx_smul, Pi.smul_apply, norm_smul, hx_norm]
  norm_num

end Papers.arxiv_2508_00389
