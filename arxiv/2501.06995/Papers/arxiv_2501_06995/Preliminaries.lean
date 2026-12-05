module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyajit Sahoo, Narayan Behera,
   "Generalized numerical radius inequalities for certain operator matrices",
   arXiv:2501.06995 (v1), https://arxiv.org/abs/2501.06995. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2501_06995.Defs
public import TauCeti.Analysis.InnerProductSpace.HilbertSum

import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Preliminaries on the `q`-Numerical Radius and Direct Sums

This module formalizes Lemmas 2.1–2.4 of Section 2 of Satyajit Sahoo and Narayan Behera,
*Generalized numerical radius inequalities for certain operator matrices* (`arXiv:2501.06995v1`),
together with the two-sided comparison between the `q`-numerical radius and the classical
numerical radius on spaces of rank at least `2` and finite block-diagonal counterparts,
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2501.06995».qNumericalRange_smul`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_smul`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_neg`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_add_le`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_unitary_conj`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_unitary_conj'`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_unit_mul_left`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_eq_norm_q`: Lemma 2.1 (scaling, triangle inequality,
  unitary conjugation invariance, and rotational symmetry in `q`).
- `Papers.«arxiv-2501.06995».qNumericalRadius_blockOp_offDiag_swap`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_blockOp_exp_smul`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_blockOp_diag_swap`: Lemma 2.2 (block swap and phase
  symmetries for `2 × 2` block operators on `WithLp 2 (H × H)`).
- `Papers.«arxiv-2501.06995».exists_ortho_unit_of_one_lt_rank`,
  `Papers.«arxiv-2501.06995».qNumericalRange_nonempty_of_one_lt_rank`,
  `Papers.«arxiv-2501.06995».qNumericalRange_one_op`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_one_op`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_ofReal_one_op`,
  `Papers.«arxiv-2501.06995».one_lt_rank_euclideanSpace_of_two_le`,
  `Papers.«arxiv-2501.06995».one_lt_rank_lp_nat_complex`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_le_add_two_sqrt_mul_numericalRadius`,
  `Papers.«arxiv-2501.06995».norm_mul_numericalRadius_le_qNumericalRadius`: existence of
  orthogonal unit pairs when `1 < Module.rank ℂ H`, identity `q`-numerical radius, and the sharp
  two-sided comparison between $w_q(A)$ and $w(A)$.
- `Papers.«arxiv-2501.06995».numericalRadius_mapCLM`,
  `Papers.«arxiv-2501.06995».numericalRadius_blockDiagOp_eq_sup'`,
  `Papers.«arxiv-2501.06995».iSup_qNumericalRadius_le_mapCLM`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_mapCLM_le`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_mapCLM_bounds`,
  `Papers.«arxiv-2501.06995».sup'_qNumericalRadius_le_blockDiagOp`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_blockDiagOp_bounds`: classical numerical radius of
  `lp.mapCLM` and `blockDiagOp`, Lemma 2.3 for countable Hilbert direct sums, and its finite
  block-diagonal counterpart.
- `Papers.«arxiv-2501.06995».max_le_qNumericalRadius_blockOp_diag`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_blockOp_diag_bounds`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_one_dim_counterexample`: Lemma 2.4 for diagonal
  `2 × 2` block operators and a `1`-dimensional counterexample showing sharpness of
  `1 < Module.rank ℂ H`.

## Source correspondence

- `main.tex`, Section 2:
  - Lemma 2.1 (`\label{Lem0000}`, lines 220–228): `qNumericalRadius_smul`,
    `qNumericalRadius_add_le`, `qNumericalRadius_unitary_conj`, `qNumericalRadius_unit_mul_left`.
  - Lemma 2.2 (`\label{lem0001}`, lines 230–255): `qNumericalRadius_blockOp_offDiag_swap`,
    `qNumericalRadius_blockOp_exp_smul`, `qNumericalRadius_blockOp_diag_swap`.
  - Lemma 2.3 (`\label{Lemma1.3}`, lines 258–261): `iSup_qNumericalRadius_le_mapCLM`,
    `qNumericalRadius_mapCLM_le`, `qNumericalRadius_mapCLM_bounds`.
  - Lemma 2.4 (`\label{Lemma1.4}`, lines 263–271): `max_le_qNumericalRadius_blockOp_diag`,
    `qNumericalRadius_blockOp_diag_bounds`.

## Dimension convention

Following standard convention in the `q`-numerical range literature, the tacit standing assumption
$\dim_{\mathbb{C}} \mathcal{H} \ge 2$ is made explicit as `1 < Module.rank ℂ H` for the upper
bounds in Lemmas 2.3 and 2.4; see `qNumericalRadius_one_dim_counterexample` for sharpness at
$\dim_{\mathbb{C}} \mathcal{H} = 1$.
-/

public section

open scoped InnerProductSpace ComplexConjugate ENNReal lp Pointwise

namespace Papers.arxiv_2501_06995

private lemma mul_star_eq_one_of_norm_eq_one {ζ : ℂ} (hζ : ‖ζ‖ = 1) : ζ * star ζ = 1 := by
  rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, hζ, one_pow, Complex.ofReal_one]

private lemma star_mul_eq_one_of_norm_eq_one {ζ : ℂ} (hζ : ‖ζ‖ = 1) : star ζ * ζ = 1 := by
  rw [mul_comm]
  exact mul_star_eq_one_of_norm_eq_one hζ

/-! ### Section 2.1: Elementary Properties of the `q`-Numerical Radius (Lemma 2.1) -/

section Lemma2_1

section Seminormed

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Scaling an operator by `λ : ℂ` scales its `q`-numerical range by `λ`. -/
theorem qNumericalRange_smul (q c : ℂ) (T : H →L[ℂ] H) :
    qNumericalRange q (c • T) = (c * ·) '' qNumericalRange q T := by
  ext z
  simp only [mem_qNumericalRange_iff, smul_apply, inner_smul_right, Set.mem_image]
  exact ⟨fun ⟨x, y, hx, hy, hxy, hz⟩ ↦ ⟨⟪y, T x⟫_ℂ, ⟨x, y, hx, hy, hxy, rfl⟩, hz⟩,
    fun ⟨_, ⟨x, y, hx, hy, hxy, rfl⟩, hz⟩ ↦ ⟨x, y, hx, hy, hxy, hz⟩⟩

/-- Negating an operator negates its `q`-numerical range. -/
@[simp]
theorem qNumericalRange_neg (q : ℂ) (T : H →L[ℂ] H) :
    qNumericalRange q (-T) = -qNumericalRange q T := by
  ext z
  simp only [mem_qNumericalRange_iff, neg_apply, inner_neg_right, Set.mem_neg, neg_eq_iff_eq_neg]

/-- Positive homogeneity of the `q`-numerical radius:
`qNumericalRadius q (λ • T) = ‖λ‖ * qNumericalRadius q T` for all `q, λ : ℂ` and `T : H →L[ℂ] H`. -/
theorem qNumericalRadius_smul (q c : ℂ) (T : H →L[ℂ] H) :
    qNumericalRadius q (c • T) = ‖c‖ * qNumericalRadius q T := by
  have hle : ∀ (a : ℂ) (S : H →L[ℂ] H),
      qNumericalRadius q (a • S) ≤ ‖a‖ * qNumericalRadius q S := by
    intro a S
    rw [qNumericalRadius_le_iff (mul_nonneg (norm_nonneg a) (qNumericalRadius_nonneg q S))]
    intro x y hx hy hxy
    rw [smul_apply, inner_smul_right, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_inner_le_qNumericalRadius S hx hy hxy) (norm_nonneg a)
  refine le_antisymm (hle c T) ?_
  by_cases hc : c = 0
  · simp [hc]
  · have hinv := hle c⁻¹ (c • T)
    rw [inv_smul_smul₀ hc, norm_inv] at hinv
    exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hc)).mp hinv

/-- Negation preserves the `q`-numerical radius. -/
@[simp]
theorem qNumericalRadius_neg (q : ℂ) (T : H →L[ℂ] H) :
    qNumericalRadius q (-T) = qNumericalRadius q T := by
  rw [← neg_one_smul ℂ T, qNumericalRadius_smul, norm_neg, norm_one, one_mul]

/-- Subadditivity (triangle inequality) of `qNumericalRadius`. -/
theorem qNumericalRadius_add_le (q : ℂ) (T S : H →L[ℂ] H) :
    qNumericalRadius q (T + S) ≤ qNumericalRadius q T + qNumericalRadius q S := by
  rw [qNumericalRadius_le_iff
    (add_nonneg (qNumericalRadius_nonneg q T) (qNumericalRadius_nonneg q S))]
  intro x y hx hy hxy
  rw [add_apply, inner_add_right]
  exact (norm_add_le _ _).trans <|
    add_le_add (norm_inner_le_qNumericalRadius T hx hy hxy)
      (norm_inner_le_qNumericalRadius S hx hy hxy)

/-- Triangle inequality for operator differences in `qNumericalRadius`. -/
theorem qNumericalRadius_sub_le (q : ℂ) (T S : H →L[ℂ] H) :
    qNumericalRadius q (T - S) ≤ qNumericalRadius q T + qNumericalRadius q S := by
  simpa [sub_eq_add_neg] using qNumericalRadius_add_le q T (-S)

/-- Multiplying `q` on the left by a unit-modulus scalar `λ` rotates `qNumericalRange q T` by
`λ`. -/
theorem qNumericalRange_unit_mul_left {c : ℂ} (hc : ‖c‖ = 1) (q : ℂ) (T : H →L[ℂ] H) :
    qNumericalRange (c * q) T = (c * ·) '' qNumericalRange q T := by
  have hcs : c * star c = 1 := mul_star_eq_one_of_norm_eq_one hc
  have hsc : star c * c = 1 := star_mul_eq_one_of_norm_eq_one hc
  have hsn : ‖star c‖ = 1 := by rwa [norm_star]
  ext z
  simp only [mem_qNumericalRange_iff, Set.mem_image]
  refine ⟨fun ⟨x, y, hx, hy, hxy, hz⟩ ↦ ?_, fun ⟨w, ⟨x, y, hx, hy, hxy, hw⟩, hz⟩ ↦ ?_⟩
  · refine ⟨star c * z, ⟨star c • x, y, ?_, hy, ?_, ?_⟩, ?_⟩
    · rw [norm_smul, hsn, one_mul, hx]
    · rw [inner_smul_right, hxy, ← mul_assoc, hsc, one_mul]
    · rw [map_smul, inner_smul_right, hz]
    · rw [← mul_assoc, hcs, one_mul]
  · refine ⟨c • x, y, ?_, hy, ?_, ?_⟩
    · rw [norm_smul, hc, one_mul, hx]
    · rw [inner_smul_right, hxy]
    · rw [map_smul, inner_smul_right, hw, hz]

/-- Rotational invariance in `q`: `qNumericalRadius (λ * q) T = qNumericalRadius q T` whenever
`‖λ‖ = 1`. -/
theorem qNumericalRadius_unit_mul_left {c : ℂ} (hc : ‖c‖ = 1) (q : ℂ) (T : H →L[ℂ] H) :
    qNumericalRadius (c * q) T = qNumericalRadius q T := by
  rw [qNumericalRadius_def, qNumericalRange_unit_mul_left hc]
  have himg : norm '' ((c * ·) '' qNumericalRange q T) = norm '' qNumericalRange q T := by
    ext r
    simp [hc]
  rw [himg, ← qNumericalRadius_def]

/-- Reduction of `qNumericalRadius q T` to the real nonnegative parameter `‖q‖`. -/
theorem qNumericalRadius_eq_norm_q (q : ℂ) (T : H →L[ℂ] H) :
    qNumericalRadius q T = qNumericalRadius (‖q‖ : ℂ) T := by
  by_cases hq : q = 0
  · subst hq
    simp
  · have hnorm : ‖(‖q‖ : ℂ) / q‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        div_self (norm_ne_zero_iff.mpr hq)]
    have hmul : ((‖q‖ : ℂ) / q) * q = (‖q‖ : ℂ) := div_mul_cancel₀ _ hq
    simpa [hmul] using (qNumericalRadius_unit_mul_left hnorm q T).symm

/-- Conjugating the parameter `q` preserves `qNumericalRadius`. -/
theorem qNumericalRadius_conj (q : ℂ) (T : H →L[ℂ] H) :
    qNumericalRadius (star q) T = qNumericalRadius q T := by
  rw [qNumericalRadius_eq_norm_q (star q), qNumericalRadius_eq_norm_q q, norm_star]

/-- Negating the parameter `q` preserves `qNumericalRadius`. -/
theorem qNumericalRadius_neg_q (q : ℂ) (T : H →L[ℂ] H) :
    qNumericalRadius (-q) T = qNumericalRadius q T := by
  simpa using qNumericalRadius_unit_mul_left (c := -1) (by simp) q T

end Seminormed

section UnitaryInvariance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Unitary conjugation invariance of `qNumericalRange` (`star U ∘L T ∘L U`). -/
theorem qNumericalRange_unitary_conj {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    (q : ℂ) (T : H →L[ℂ] H) :
    qNumericalRange q (star U ∘L T ∘L U) = qNumericalRange q T := by
  let V : H ≃ₗᵢ[ℂ] H := Unitary.linearIsometryEquiv ⟨U, hU⟩
  have h1 := qNumericalRange_linearIsometryEquiv_conj q V.symm T
  have hV : (V.symm : H →L[ℂ] H) = star U := ContinuousLinearMap.ext fun _ ↦ rfl
  have hVs : ((V.symm).symm : H →L[ℂ] H) = U := ContinuousLinearMap.ext fun _ ↦ rfl
  rwa [hV, hVs] at h1

/-- Conjugation by a unitary operator in `U ∘L T ∘L star U` orientation preserves
`qNumericalRange`. -/
theorem qNumericalRange_unitary_conj' {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    (q : ℂ) (T : H →L[ℂ] H) :
    qNumericalRange q (U ∘L T ∘L star U) = qNumericalRange q T := by
  simpa using qNumericalRange_unitary_conj (Unitary.star_mem hU) q T

/-- Unitary conjugation `star U ∘L T ∘L U` preserves `qNumericalRadius`. -/
theorem qNumericalRadius_unitary_conj {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    (q : ℂ) (T : H →L[ℂ] H) :
    qNumericalRadius q (star U ∘L T ∘L U) = qNumericalRadius q T := by
  rw [qNumericalRadius_def, qNumericalRange_unitary_conj hU, ← qNumericalRadius_def]

/-- Unitary conjugation `U ∘L T ∘L star U` preserves `qNumericalRadius`. -/
theorem qNumericalRadius_unitary_conj' {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    (q : ℂ) (T : H →L[ℂ] H) :
    qNumericalRadius q (U ∘L T ∘L star U) = qNumericalRadius q T := by
  rw [qNumericalRadius_def, qNumericalRange_unitary_conj' hU, ← qNumericalRadius_def]

end UnitaryInvariance

end Lemma2_1

/-! ### Section 2.2: `2 × 2` Block-Operator Symmetries (Lemma 2.2) -/

section Lemma2_2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable (H) in
private noncomputable def swapProdL2 :
    WithLp 2 (H × H) ≃ₗᵢ[ℂ] WithLp 2 (H × H) where
  toFun y := WithLp.toLp 2 (y.snd, y.fst)
  invFun y := WithLp.toLp 2 (y.snd, y.fst)
  map_add' _ _ := WithLp.ofLp_injective 2 <| Prod.ext rfl rfl
  map_smul' _ _ := WithLp.ofLp_injective 2 <| Prod.ext rfl rfl
  left_inv _ := WithLp.ofLp_injective 2 <| Prod.ext rfl rfl
  right_inv _ := WithLp.ofLp_injective 2 <| Prod.ext rfl rfl
  norm_map' y := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, add_comm]
    rfl

private lemma swapProdL2_apply (y : WithLp 2 (H × H)) :
    (swapProdL2 H : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) y = WithLp.toLp 2 (y.snd, y.fst) :=
  rfl

private lemma swapProdL2_symm_apply (y : WithLp 2 (H × H)) :
    ((swapProdL2 H).symm : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) y =
      WithLp.toLp 2 (y.snd, y.fst) :=
  rfl

variable (H) in
private noncomputable def twistSndL2 (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    WithLp 2 (H × H) ≃ₗᵢ[ℂ] WithLp 2 (H × H) where
  toFun y := WithLp.toLp 2 (y.fst, ζ • y.snd)
  invFun y := WithLp.toLp 2 (y.fst, star ζ • y.snd)
  map_add' _ _ := WithLp.ofLp_injective 2 <| Prod.ext rfl (smul_add _ _ _)
  map_smul' _ _ := WithLp.ofLp_injective 2 <| Prod.ext rfl (smul_comm _ _ _)
  left_inv y := WithLp.ofLp_injective 2 <| Prod.ext rfl <| by
    dsimp
    rw [smul_smul, ← Complex.star_def, star_mul_eq_one_of_norm_eq_one hζ, one_smul]
  right_inv y := WithLp.ofLp_injective 2 <| Prod.ext rfl <| by
    dsimp
    rw [smul_smul, ← Complex.star_def, mul_star_eq_one_of_norm_eq_one hζ, one_smul]
  norm_map' y := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp [norm_smul, hζ]

private lemma twistSndL2_apply (ζ : ℂ) (hζ : ‖ζ‖ = 1) (y : WithLp 2 (H × H)) :
    twistSndL2 H ζ hζ y = WithLp.toLp 2 (y.fst, ζ • y.snd) :=
  rfl

private lemma twistSndL2_symm_apply (ζ : ℂ) (hζ : ‖ζ‖ = 1) (y : WithLp 2 (H × H)) :
    (twistSndL2 H ζ hζ).symm y = WithLp.toLp 2 (y.fst, star ζ • y.snd) :=
  rfl

private lemma swapProdL2_conj_blockOp (A B C D : H →L[ℂ] H) :
    ((swapProdL2 H : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) ∘L
        ContinuousLinearMap.blockOp A B C D ∘L
        ((swapProdL2 H).symm : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))) =
      ContinuousLinearMap.blockOp D C B A := by
  ext y
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · simp only [ContinuousLinearMap.comp_apply, swapProdL2_apply, swapProdL2_symm_apply,
      ContinuousLinearMap.blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd]
    rw [add_comm]
  · simp only [ContinuousLinearMap.comp_apply, swapProdL2_apply, swapProdL2_symm_apply,
      ContinuousLinearMap.blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd]
    rw [add_comm]

/-- Swapping both coordinates of a `2 × 2` block operator preserves its `q`-numerical radius. -/
theorem qNumericalRadius_blockOp_swap (q : ℂ) (A B C D : H →L[ℂ] H) :
    qNumericalRadius q (ContinuousLinearMap.blockOp A B C D) =
      qNumericalRadius q (ContinuousLinearMap.blockOp D C B A) := by
  rw [← swapProdL2_conj_blockOp A B C D]
  exact (qNumericalRadius_linearIsometryEquiv_conj q (swapProdL2 H)
    (ContinuousLinearMap.blockOp A B C D)).symm

/-- Swapping the off-diagonal blocks of `blockOp 0 T S 0` preserves `qNumericalRadius`. -/
theorem qNumericalRadius_blockOp_offDiag_swap (q : ℂ) (T S : H →L[ℂ] H) :
    qNumericalRadius q (ContinuousLinearMap.blockOp 0 T S 0) =
      qNumericalRadius q (ContinuousLinearMap.blockOp 0 S T 0) :=
  qNumericalRadius_blockOp_swap q 0 T S 0

/-- Multiplying the lower-left off-diagonal block by a phase `e^{iθ}` preserves `qNumericalRadius`
of `blockOp 0 T S 0`. -/
theorem qNumericalRadius_blockOp_exp_smul (q : ℂ) (T S : H →L[ℂ] H) (θ : ℝ) :
    qNumericalRadius q
        (ContinuousLinearMap.blockOp 0 T (Complex.exp (θ * Complex.I) • S) 0) =
      qNumericalRadius q (ContinuousLinearMap.blockOp 0 T S 0) := by
  let ζ : ℂ := Complex.exp (((-(θ / 2) : ℝ) : ℂ) * Complex.I)
  have hζ : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I (-(θ / 2))
  have hstar : star ζ = Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) := by
    simp [ζ, ← Complex.exp_conj, map_ofNat]
  have hprod : ζ * Complex.exp ((θ : ℂ) * Complex.I) = star ζ := by
    rw [hstar, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hconj :
      ((twistSndL2 H ζ hζ : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) ∘L
          ContinuousLinearMap.blockOp 0 T (Complex.exp (θ * Complex.I) • S) 0 ∘L
          ((twistSndL2 H ζ hζ).symm : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))) =
        star ζ • ContinuousLinearMap.blockOp 0 T S 0 := by
    ext y
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
    · simp [twistSndL2_apply, twistSndL2_symm_apply, ContinuousLinearMap.blockOp_apply]
    · simp [twistSndL2_apply, twistSndL2_symm_apply, ContinuousLinearMap.blockOp_apply,
        smul_smul, hprod]
  have h1 := qNumericalRadius_linearIsometryEquiv_conj q (twistSndL2 H ζ hζ)
    (ContinuousLinearMap.blockOp 0 T (Complex.exp (θ * Complex.I) • S) 0)
  rw [hconj, qNumericalRadius_smul, norm_star, hζ, one_mul] at h1
  exact h1.symm

/-- Multiplying the lower-left off-diagonal block by any unit-modulus complex scalar preserves
`qNumericalRadius`. -/
theorem qNumericalRadius_blockOp_unit_smul (q : ℂ) (T S : H →L[ℂ] H) {μ : ℂ} (hμ : ‖μ‖ = 1) :
    qNumericalRadius q (ContinuousLinearMap.blockOp 0 T (μ • S) 0) =
      qNumericalRadius q (ContinuousLinearMap.blockOp 0 T S 0) := by
  have harg : Complex.exp ((Complex.arg μ : ℂ) * Complex.I) = μ := by
    simpa [hμ] using Complex.norm_mul_exp_arg_mul_I μ
  rw [← harg]
  exact qNumericalRadius_blockOp_exp_smul q T S (Complex.arg μ)

/-- Multiplying the upper-right off-diagonal block by a phase `e^{iθ}` preserves
`qNumericalRadius` of `blockOp 0 T S 0`. -/
theorem qNumericalRadius_blockOp_exp_smul_left (q : ℂ) (T S : H →L[ℂ] H) (θ : ℝ) :
    qNumericalRadius q
        (ContinuousLinearMap.blockOp 0 (Complex.exp (θ * Complex.I) • T) S 0) =
      qNumericalRadius q (ContinuousLinearMap.blockOp 0 T S 0) := by
  rw [qNumericalRadius_blockOp_offDiag_swap, qNumericalRadius_blockOp_exp_smul,
    qNumericalRadius_blockOp_offDiag_swap]

/-- Swapping the diagonal blocks of `blockOp T 0 0 S` preserves `qNumericalRadius`. -/
theorem qNumericalRadius_blockOp_diag_swap (q : ℂ) (T S : H →L[ℂ] H) :
    qNumericalRadius q (ContinuousLinearMap.blockOp T 0 0 S) =
      qNumericalRadius q (ContinuousLinearMap.blockOp S 0 0 T) :=
  qNumericalRadius_blockOp_swap q T 0 0 S

end Lemma2_2

/-! ### Section 2.3: Rank `≥ 2`, Identity `q`-Numerical Radius, and Sharp Classical Bridges -/

section RankTwoAndBridges

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A space with `1 < Module.rank ℂ H` is nontrivial. -/
private lemma nontrivial_of_one_lt_rank (hH : 1 < Module.rank ℂ H) : Nontrivial H := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  have hr : Module.rank ℂ H = 0 := rank_subsingleton' ℂ H
  rw [hr] at hH
  exact (zero_le_one' Cardinal).not_gt hH

/-- In any complex inner product space of rank greater than `1`, every unit vector `u` has an
orthogonal unit companion `v`. -/
theorem exists_ortho_unit_of_one_lt_rank (hH : 1 < Module.rank ℂ H) {u : H} (hu : ‖u‖ = 1) :
    ∃ v : H, ‖v‖ = 1 ∧ ⟪u, v⟫_ℂ = 0 := by
  have hnot : ¬ ∀ w : H, ∃ c : ℂ, c • u = w := fun h ↦
    (rank_le_one u h).not_gt hH
  push Not at hnot
  obtain ⟨w, hw⟩ := hnot
  let z : H := w - ⟪u, w⟫_ℂ • u
  have hz_ne : z ≠ 0 := sub_ne_zero.mpr (Ne.symm (hw ⟪u, w⟫_ℂ))
  have hz_orth : ⟪u, z⟫_ℂ = 0 := by
    simp only [z, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu,
      RCLike.ofReal_one, one_pow, mul_one, sub_self]
  have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz_ne)
  refine ⟨((‖z‖ : ℂ)⁻¹) • z, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz_ne)]
  · rw [inner_smul_right, hz_orth, mul_zero]

/-- Given orthonormal vectors `u, v` and `‖q‖ ≤ 1`, `y = star q • u + s * √(1 - ‖q‖²) • v` with
`s ∈ {1, -1}` is a unit vector satisfying `⟪y, u⟫_ℂ = q`. -/
private lemma unit_ortho_combo {u v : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℂ = 0)
    {q : ℂ} (hq : ‖q‖ ≤ 1) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    let y : H := star q • u + ((s * Real.sqrt (1 - ‖q‖ ^ 2) : ℝ) : ℂ) • v
    ‖y‖ = 1 ∧ ⟪y, u⟫_ℂ = q := by
  have h1q : 0 ≤ 1 - ‖q‖ ^ 2 := by nlinarith [norm_nonneg q]
  have hvu : ⟪v, u⟫_ℂ = 0 := by rw [← inner_conj_symm, huv, map_zero]
  have horth : ⟪star q • u, ((s * Real.sqrt (1 - ‖q‖ ^ 2) : ℝ) : ℂ) • v⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, huv, mul_zero, mul_zero]
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hnorm_sq :
      ‖star q • u + ((s * Real.sqrt (1 - ‖q‖ ^ 2) : ℝ) : ℂ) • v‖ ^ 2 = 1 := by
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq,
      norm_smul, norm_smul, norm_star, Complex.norm_real, Real.norm_eq_abs, hu, hv, mul_one,
      mul_one, abs_mul, mul_pow, sq_abs, hs_sq, one_mul, sq_abs, Real.sq_sqrt h1q]
    ring
  refine ⟨?_, ?_⟩
  · nlinarith [norm_nonneg (star q • u + ((s * Real.sqrt (1 - ‖q‖ ^ 2) : ℝ) : ℂ) • v)]
  · rw [inner_add_left, inner_smul_left, inner_smul_left, inner_self_eq_norm_sq_to_K, hu, hvu,
      RCLike.ofReal_one, one_pow, mul_one, mul_zero, add_zero, ← Complex.star_def, star_star]

/-- When `1 < Module.rank ℂ H` and `‖q‖ ≤ 1`, the `q`-numerical range of every operator on `H` is
nonempty. -/
theorem qNumericalRange_nonempty_of_one_lt_rank (hH : 1 < Module.rank ℂ H) {q : ℂ} (hq : ‖q‖ ≤ 1)
    (S : H →L[ℂ] H) : (qNumericalRange q S).Nonempty := by
  have : Nontrivial H := nontrivial_of_one_lt_rank hH
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : H)
  let u : H := ((‖u₀‖ : ℂ)⁻¹) • u₀
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀)]
  obtain ⟨v, hv, huv⟩ := exists_ortho_unit_of_one_lt_rank hH hu
  obtain ⟨hy_norm, hy_inner⟩ := unit_ortho_combo hu hv huv hq (Or.inl rfl)
  exact ⟨_, inner_mem_qNumericalRange S hu hy_norm hy_inner⟩

/-- When `1 < Module.rank ℂ H` and `‖q‖ ≤ 1`, the `q`-numerical range of the identity operator is
the singleton `{q}`. -/
theorem qNumericalRange_one_op (hH : 1 < Module.rank ℂ H) {q : ℂ} (hq : ‖q‖ ≤ 1) :
    qNumericalRange q (1 : H →L[ℂ] H) = {q} :=
  qNumericalRange_one_op_of_nonempty (qNumericalRange_nonempty_of_one_lt_rank hH hq 1)

/-- When `1 < Module.rank ℂ H` and `‖q‖ ≤ 1`, `qNumericalRadius q (1 : H →L[ℂ] H) = ‖q‖`. -/
theorem qNumericalRadius_one_op (hH : 1 < Module.rank ℂ H) {q : ℂ} (hq : ‖q‖ ≤ 1) :
    qNumericalRadius q (1 : H →L[ℂ] H) = ‖q‖ := by
  rw [qNumericalRadius_def, qNumericalRange_one_op hH hq, Set.image_singleton, csSup_singleton]

/-- Real-parameter form of `qNumericalRadius_one_op`: for `q ∈ [0, 1]` and `1 < Module.rank ℂ H`,
`qNumericalRadius (q : ℂ) (1 : H →L[ℂ] H) = q`. -/
theorem qNumericalRadius_ofReal_one_op (hH : 1 < Module.rank ℂ H) {q : ℝ} (hq : q ∈ Set.Icc 0 1) :
    qNumericalRadius (q : ℂ) (1 : H →L[ℂ] H) = q := by
  have hqn : ‖(q : ℂ)‖ = q := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq.1]
  rw [qNumericalRadius_one_op hH (hqn.symm ▸ hq.2), hqn]

/-- Scalar-multiple-of-identity formula when `1 < Module.rank ℂ H` and `‖q‖ ≤ 1`. -/
theorem qNumericalRadius_smul_one (hH : 1 < Module.rank ℂ H) {q : ℂ} (hq : ‖q‖ ≤ 1) (c : ℂ) :
    qNumericalRadius q (c • (1 : H →L[ℂ] H)) = ‖c‖ * ‖q‖ := by
  rw [qNumericalRadius_smul, qNumericalRadius_one_op hH hq]

/-- `EuclideanSpace ℂ (Fin d)` has rank greater than `1` whenever `2 ≤ d`. -/
theorem one_lt_rank_euclideanSpace_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    1 < Module.rank ℂ (EuclideanSpace ℂ (Fin d)) := by
  refine Module.one_lt_rank_of_one_lt_finrank ?_
  rw [finrank_euclideanSpace_fin]
  omega

/-- The infinite sequence space `lp (fun _ : ℕ ↦ ℂ) 2` has rank greater than `1`. -/
theorem one_lt_rank_lp_nat_complex : 1 < Module.rank ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  Cardinal.one_lt_aleph0.trans_le
    (lp.linearIndependent_single_one (ι := ℕ) (𝕜 := ℂ) (p := 2)).aleph0_le_rank

/-- **Upper comparison with classical numerical radius** (unconditional on any complex normed
inner product space `H`, with no rank assumption): for `‖q‖ ≤ 1`,
`w_q(A) ≤ (‖q‖ + 2 * √(1 - ‖q‖ ^ 2)) * w(A)`. -/
theorem qNumericalRadius_le_add_two_sqrt_mul_numericalRadius {q : ℂ} (hq : ‖q‖ ≤ 1)
    (A : H →L[ℂ] H) :
    qNumericalRadius q A ≤ (‖q‖ + 2 * Real.sqrt (1 - ‖q‖ ^ 2)) * A.numericalRadius := by
  have h1q : 0 ≤ 1 - ‖q‖ ^ 2 := by nlinarith [norm_nonneg q, hq]
  have hc : 0 ≤ (‖q‖ + 2 * Real.sqrt (1 - ‖q‖ ^ 2)) * A.numericalRadius :=
    mul_nonneg (by positivity) A.numericalRadius_nonneg
  rw [qNumericalRadius_le_iff hc]
  intro x y hx hy hxy
  let z : H := y - star q • x
  have hxy' : ⟪x, y⟫_ℂ = star q := by
    rw [← inner_conj_symm, hxy]
    rfl
  have hxz : ⟪star q • x, z⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hx,
      hxy', RCLike.ofReal_one, one_pow, mul_one, sub_self, mul_zero]
  have hz_sq : ‖z‖ ^ 2 = 1 - ‖q‖ ^ 2 := by
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (star q • x) z hxz
    have hy_eq : star q • x + z = y := by simp [z]
    rw [hy_eq, ← sq, ← sq, ← sq, hy, one_pow, norm_smul, norm_star, hx, mul_one] at hpyth
    linarith
  have hz_norm : ‖z‖ = Real.sqrt (1 - ‖q‖ ^ 2) :=
    ((Real.sqrt_eq_iff_eq_sq h1q (norm_nonneg z)).mpr hz_sq.symm).symm
  have hsplit : ⟪y, A x⟫_ℂ = q * ⟪x, A x⟫_ℂ + ⟪z, A x⟫_ℂ := by
    have hy_eq : y = star q • x + z := by simp [z]
    conv_lhs => rw [hy_eq]
    rw [inner_add_left, inner_smul_left, ← Complex.star_def, star_star]
  have hnum_x : ‖⟪x, A x⟫_ℂ‖ ≤ A.numericalRadius := by
    simpa [hx] using A.norm_inner_apply_self_le_numericalRadius x
  have hzAx : ‖⟪z, A x⟫_ℂ‖ ≤ Real.sqrt (1 - ‖q‖ ^ 2) * (2 * A.numericalRadius) := by
    calc ‖⟪z, A x⟫_ℂ‖ ≤ ‖z‖ * ‖A x‖ := norm_inner_le_norm z (A x)
      _ ≤ ‖z‖ * (‖A‖ * 1) :=
          mul_le_mul_of_nonneg_left ((A.le_opNorm x).trans (by rw [hx])) (norm_nonneg z)
      _ = Real.sqrt (1 - ‖q‖ ^ 2) * ‖A‖ := by rw [hz_norm, mul_one]
      _ ≤ Real.sqrt (1 - ‖q‖ ^ 2) * (2 * A.numericalRadius) :=
          mul_le_mul_of_nonneg_left A.opNorm_le_two_mul_numericalRadius (Real.sqrt_nonneg _)
  calc ‖⟪y, A x⟫_ℂ‖ = ‖q * ⟪x, A x⟫_ℂ + ⟪z, A x⟫_ℂ‖ := by rw [hsplit]
    _ ≤ ‖q * ⟪x, A x⟫_ℂ‖ + ‖⟪z, A x⟫_ℂ‖ := norm_add_le _ _
    _ = ‖q‖ * ‖⟪x, A x⟫_ℂ‖ + ‖⟪z, A x⟫_ℂ‖ := by rw [norm_mul]
    _ ≤ ‖q‖ * A.numericalRadius + Real.sqrt (1 - ‖q‖ ^ 2) * (2 * A.numericalRadius) :=
        add_le_add (mul_le_mul_of_nonneg_left hnum_x (norm_nonneg q)) hzAx
    _ = (‖q‖ + 2 * Real.sqrt (1 - ‖q‖ ^ 2)) * A.numericalRadius := by ring

/-- **Lower comparison with classical numerical radius** when `1 < Module.rank ℂ H` and `‖q‖ ≤ 1`:
`‖q‖ * w(A) ≤ w_q(A)`. -/
theorem norm_mul_numericalRadius_le_qNumericalRadius (hH : 1 < Module.rank ℂ H) {q : ℂ}
    (hq : ‖q‖ ≤ 1) (A : H →L[ℂ] H) :
    ‖q‖ * A.numericalRadius ≤ qNumericalRadius q A := by
  by_cases hq0 : q = 0
  · subst hq0
    simpa using qNumericalRadius_nonneg 0 A
  · have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
    have hnum_le : A.numericalRadius ≤ qNumericalRadius q A / ‖q‖ := by
      rw [A.numericalRadius_le_iff (div_nonneg (qNumericalRadius_nonneg q A) hq_pos.le)]
      intro u hu
      obtain ⟨v, hv, huv⟩ := exists_ortho_unit_of_one_lt_rank hH hu
      obtain ⟨hy1, hiy1⟩ := unit_ortho_combo hu hv huv hq (Or.inl rfl)
      obtain ⟨hy2, hiy2⟩ := unit_ortho_combo hu hv huv hq (Or.inr rfl)
      set y₁ : H := star q • u + ((1 * Real.sqrt (1 - ‖q‖ ^ 2) : ℝ) : ℂ) • v
      set y₂ : H := star q • u + ((-1 * Real.sqrt (1 - ‖q‖ ^ 2) : ℝ) : ℂ) • v
      have hsum_vec : y₁ + y₂ = (2 * star q) • u := by
        simp only [y₁, y₂, one_mul, neg_mul, Complex.ofReal_neg, neg_smul]
        module
      have hsum_inner : ⟪y₁, A u⟫_ℂ + ⟪y₂, A u⟫_ℂ = (2 * q) * ⟪u, A u⟫_ℂ := by
        rw [← inner_add_left, hsum_vec, inner_smul_left, map_mul, map_ofNat, ← Complex.star_def,
          star_star]
      have h2bound : 2 * (‖q‖ * ‖⟪u, A u⟫_ℂ‖) ≤ 2 * qNumericalRadius q A := by
        calc 2 * (‖q‖ * ‖⟪u, A u⟫_ℂ‖) = ‖(2 * q) * ⟪u, A u⟫_ℂ‖ := by
              rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, mul_assoc]
          _ = ‖⟪y₁, A u⟫_ℂ + ⟪y₂, A u⟫_ℂ‖ := by rw [hsum_inner]
          _ ≤ ‖⟪y₁, A u⟫_ℂ‖ + ‖⟪y₂, A u⟫_ℂ‖ := norm_add_le _ _
          _ ≤ qNumericalRadius q A + qNumericalRadius q A :=
              add_le_add (norm_inner_le_qNumericalRadius A hu hy1 hiy1)
                (norm_inner_le_qNumericalRadius A hu hy2 hiy2)
          _ = 2 * qNumericalRadius q A := by ring
      exact (le_div_iff₀' hq_pos).mpr (by linarith)
    exact (le_div_iff₀' hq_pos).mp hnum_le

end RankTwoAndBridges

/-! ### Section 2.4: Direct Sums (`lp.mapCLM` and `blockDiagOp`, Lemma 2.3) -/

section DirectSumBounds

private lemma norm_piLp_single {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] (i : ι) (v : E i) :
    ‖PiLp.single 2 i v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single i]
  · simp [PiLp.single_eq_same]
  · intro j _ hji
    simp [PiLp.single_eq_of_ne 2 hji]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

private lemma inner_piLp_single {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    (i : ι) (y x : E i) :
    ⟪PiLp.single 2 i y, PiLp.single 2 i x⟫_ℂ = ⟪y, x⟫_ℂ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp [PiLp.single_eq_same]
  · intro j _ hji
    simp [PiLp.single_eq_of_ne 2 hji]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Classical numerical radius of an `ℓ²` Hilbert direct sum `lp.mapCLM 2 T hK hTK`. -/
theorem numericalRadius_mapCLM {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    (T : ∀ i, E i →L[ℂ] E i) {K : ℝ} (hK : 0 ≤ K) (hTK : ∀ i, ‖T i‖ ≤ K) :
    (lp.mapCLM 2 T hK hTK).numericalRadius = ⨆ i, (T i).numericalRadius := by
  classical
  have hbdd : BddAbove (Set.range fun i ↦ (T i).numericalRadius) :=
    ⟨K, by rintro _ ⟨i, rfl⟩; exact (T i).numericalRadius_le_opNorm.trans (hTK i)⟩
  set M : ℝ := ⨆ i, (T i).numericalRadius
  have hM_nonneg : 0 ≤ M := Real.iSup_nonneg fun i ↦ (T i).numericalRadius_nonneg
  refine le_antisymm ?_ ?_
  · rw [ContinuousLinearMap.numericalRadius_le_iff hM_nonneg]
    intro x hx
    have hx_sum : Summable fun i ↦ ‖x i‖ ^ (2 : ℕ) := by
      simpa [Real.rpow_two] using (lp.memℓp x).summable (by norm_num)
    have hx_tsum : ∑' i, ‖x i‖ ^ (2 : ℕ) = ‖x‖ ^ 2 := by
      have h := (lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x).symm
      simpa [Real.rpow_two] using h
    have hterm_le : ∀ i, ‖⟪x i, T i (x i)⟫_ℂ‖ ≤ M * ‖x i‖ ^ (2 : ℕ) := fun i ↦
      ((T i).norm_inner_apply_self_le_numericalRadius (x i)).trans
        (mul_le_mul_of_nonneg_right (le_ciSup hbdd i) (sq_nonneg _))
    have hnorm_sum : Summable fun i ↦ ‖⟪x i, T i (x i)⟫_ℂ‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le (hx_sum.mul_left M)
    have hinner : ⟪x, lp.mapCLM 2 T hK hTK x⟫_ℂ = ∑' i, ⟪x i, T i (x i)⟫_ℂ := by
      rw [lp.inner_eq_tsum]
      congr 1
    calc ‖⟪x, lp.mapCLM 2 T hK hTK x⟫_ℂ‖ = ‖∑' i, ⟪x i, T i (x i)⟫_ℂ‖ := by rw [hinner]
      _ ≤ ∑' i, ‖⟪x i, T i (x i)⟫_ℂ‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' i, M * ‖x i‖ ^ (2 : ℕ) :=
          hnorm_sum.tsum_le_tsum hterm_le (hx_sum.mul_left M)
      _ = M * ∑' i, ‖x i‖ ^ (2 : ℕ) := tsum_mul_left
      _ = M := by rw [hx_tsum, hx, one_pow, mul_one]
  · refine Real.iSup_le (fun i ↦ ?_) (ContinuousLinearMap.numericalRadius_nonneg _)
    rw [(T i).numericalRadius_le_iff (ContinuousLinearMap.numericalRadius_nonneg _)]
    intro v hv
    let x : lp E 2 := lp.single 2 i v
    have hx : ‖x‖ = 1 := by
      rw [show x = lp.single 2 i v from rfl, lp.norm_single (E := E) (p := 2) (by norm_num) i v, hv]
    have hval : ⟪x, lp.mapCLM 2 T hK hTK x⟫_ℂ = ⟪v, T i v⟫_ℂ := by
      rw [show x = lp.single 2 i v from rfl, lp.mapCLM_single, lp.inner_single_left,
        lp.single_apply_self]
    simpa [hval, hx] using
      (lp.mapCLM 2 T hK hTK).norm_inner_apply_self_le_numericalRadius x

/-- Classical numerical radius of a finite block-diagonal direct sum `blockDiagOp S` on
`PiLp 2 E`. -/
theorem numericalRadius_blockDiagOp_eq_sup' {ι : Type*} [Fintype ι] [Nonempty ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    (S : ∀ i, E i →L[ℂ] E i) :
    (blockDiagOp S).numericalRadius =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (S i).numericalRadius) := by
  classical
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (S i).numericalRadius)
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨i0⟩ := ‹Nonempty ι›
    exact (S i0).numericalRadius_nonneg.trans
      (Finset.le_sup' (fun i ↦ (S i).numericalRadius) (Finset.mem_univ i0))
  refine le_antisymm ?_ ?_
  · rw [ContinuousLinearMap.numericalRadius_le_iff hM_nonneg]
    intro x hx
    rw [PiLp.inner_apply]
    calc ‖∑ i : ι, ⟪x i, (blockDiagOp S x) i⟫_ℂ‖
        ≤ ∑ i : ι, ‖⟪x i, S i (x i)⟫_ℂ‖ := by
          simp only [blockDiagOp_apply]
          exact norm_sum_le _ _
      _ ≤ ∑ i : ι, M * ‖x i‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact ((S i).norm_inner_apply_self_le_numericalRadius (x i)).trans
            (mul_le_mul_of_nonneg_right
              (Finset.le_sup' (fun j ↦ (S j).numericalRadius) (Finset.mem_univ i))
              (sq_nonneg _))
      _ = M * ∑ i : ι, ‖x i‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = M := by rw [← PiLp.norm_sq_eq_of_L2, hx, one_pow, mul_one]
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [(S i).numericalRadius_le_iff (ContinuousLinearMap.numericalRadius_nonneg _)]
    intro v hv
    let x : PiLp 2 E := PiLp.single 2 i v
    have hx : ‖x‖ = 1 := by
      rw [show x = PiLp.single 2 i v from rfl, norm_piLp_single, hv]
    have hval : ⟪x, blockDiagOp S x⟫_ℂ = ⟪v, S i v⟫_ℂ := by
      rw [show x = PiLp.single 2 i v from rfl, blockDiagOp_single, inner_piLp_single]
    simpa [hval, hx] using (blockDiagOp S).norm_inner_apply_self_le_numericalRadius x

/-- Unconditional lower bound for each summand of `lp.mapCLM 2 T hK hTK`. -/
theorem qNumericalRadius_le_mapCLM {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    (q : ℂ) (T : ∀ i, E i →L[ℂ] E i) {K : ℝ} (hK : 0 ≤ K) (hTK : ∀ i, ‖T i‖ ≤ K) (i : ι) :
    qNumericalRadius q (T i) ≤ qNumericalRadius q (lp.mapCLM 2 T hK hTK) := by
  classical
  rw [qNumericalRadius_le_iff (qNumericalRadius_nonneg _ _)]
  intro x y hx hy hxy
  have hx' : ‖lp.single 2 i x‖ = 1 := by
    rw [lp.norm_single (E := E) (p := 2) (by norm_num) i x, hx]
  have hy' : ‖lp.single 2 i y‖ = 1 := by
    rw [lp.norm_single (E := E) (p := 2) (by norm_num) i y, hy]
  have hxy' : ⟪lp.single 2 i y, lp.single 2 i x⟫_ℂ = q := by
    rw [lp.inner_single_left, lp.single_apply_self, hxy]
  have hval : ⟪lp.single 2 i y, lp.mapCLM 2 T hK hTK (lp.single 2 i x)⟫_ℂ = ⟪y, T i x⟫_ℂ := by
    rw [lp.mapCLM_single, lp.inner_single_left, lp.single_apply_self]
  rw [← hval]
  exact norm_inner_le_qNumericalRadius (lp.mapCLM 2 T hK hTK) hx' hy' hxy'

/-- Unconditional lower bound for countable Hilbert direct sums:
`⨆ n : ℕ, qNumericalRadius q (T n) ≤ qNumericalRadius q (lp.mapCLM 2 T hK hTK)`. -/
theorem iSup_qNumericalRadius_le_mapCLM {E : ℕ → Type*}
    [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℂ (E n)]
    (q : ℂ) (T : ∀ n, E n →L[ℂ] E n) {K : ℝ} (hK : 0 ≤ K) (hTK : ∀ n, ‖T n‖ ≤ K) :
    ⨆ n : ℕ, qNumericalRadius q (T n) ≤ qNumericalRadius q (lp.mapCLM 2 T hK hTK) :=
  Real.iSup_le (qNumericalRadius_le_mapCLM q T hK hTK) (qNumericalRadius_nonneg _ _)

/-- Upper bound for the `q`-numerical radius of a countable Hilbert direct sum
`lp.mapCLM 2 T hK hTK` when every summand has rank `> 1`, `q ≠ 0`, and `‖q‖ ≤ 1`. -/
theorem qNumericalRadius_mapCLM_le {E : ℕ → Type*}
    [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℂ (E n)]
    (hE : ∀ n, 1 < Module.rank ℂ (E n)) {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ ≤ 1)
    (T : ∀ n, E n →L[ℂ] E n) {K : ℝ} (hK : 0 ≤ K) (hTK : ∀ n, ‖T n‖ ≤ K) :
    qNumericalRadius q (lp.mapCLM 2 T hK hTK) ≤
      ((‖q‖ + 2 * Real.sqrt (1 - ‖q‖ ^ 2)) / ‖q‖) * ⨆ n : ℕ, qNumericalRadius q (T n) := by
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hbdd : BddAbove (Set.range fun n : ℕ ↦ qNumericalRadius q (T n)) :=
    ⟨K, by rintro _ ⟨n, rfl⟩; exact (qNumericalRadius_le_opNorm q (T n)).trans (hTK n)⟩
  have hsup_nonneg : 0 ≤ ⨆ n : ℕ, qNumericalRadius q (T n) :=
    Real.iSup_nonneg fun n ↦ qNumericalRadius_nonneg q (T n)
  have hnum_le : (lp.mapCLM 2 T hK hTK).numericalRadius ≤
      (⨆ n : ℕ, qNumericalRadius q (T n)) / ‖q‖ := by
    rw [numericalRadius_mapCLM]
    refine Real.iSup_le (fun n ↦ ?_) (div_nonneg hsup_nonneg hq_pos.le)
    rw [le_div_iff₀' hq_pos]
    exact (norm_mul_numericalRadius_le_qNumericalRadius (hE n) hq1 (T n)).trans
      (le_ciSup hbdd n)
  calc qNumericalRadius q (lp.mapCLM 2 T hK hTK)
      ≤ (‖q‖ + 2 * Real.sqrt (1 - ‖q‖ ^ 2)) * (lp.mapCLM 2 T hK hTK).numericalRadius :=
        qNumericalRadius_le_add_two_sqrt_mul_numericalRadius hq1 (lp.mapCLM 2 T hK hTK)
    _ ≤ (‖q‖ + 2 * Real.sqrt (1 - ‖q‖ ^ 2)) * ((⨆ n : ℕ, qNumericalRadius q (T n)) / ‖q‖) :=
        mul_le_mul_of_nonneg_left hnum_le (by positivity)
    _ = ((‖q‖ + 2 * Real.sqrt (1 - ‖q‖ ^ 2)) / ‖q‖) * ⨆ n : ℕ, qNumericalRadius q (T n) := by
        ring

/-- Two-sided `q`-numerical radius bounds for countable Hilbert direct sums
`lp.mapCLM 2 T hK hTK`. -/
theorem qNumericalRadius_mapCLM_bounds {E : ℕ → Type*}
    [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℂ (E n)]
    (hE : ∀ n, 1 < Module.rank ℂ (E n)) {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ ≤ 1)
    (T : ∀ n, E n →L[ℂ] E n) {K : ℝ} (hK : 0 ≤ K) (hTK : ∀ n, ‖T n‖ ≤ K) :
    ⨆ n : ℕ, qNumericalRadius q (T n) ≤ qNumericalRadius q (lp.mapCLM 2 T hK hTK) ∧
      qNumericalRadius q (lp.mapCLM 2 T hK hTK) ≤
        ((‖q‖ + 2 * Real.sqrt (1 - ‖q‖ ^ 2)) / ‖q‖) * ⨆ n : ℕ, qNumericalRadius q (T n) :=
  ⟨iSup_qNumericalRadius_le_mapCLM q T hK hTK,
    qNumericalRadius_mapCLM_le hE hq0 hq1 T hK hTK⟩

/-- Unconditional lower bound for finite `blockDiagOp S` on `PiLp 2 E`. -/
theorem sup'_qNumericalRadius_le_blockDiagOp {ι : Type*} [Fintype ι] [Nonempty ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    (q : ℂ) (S : ∀ i, E i →L[ℂ] E i) :
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦ qNumericalRadius q (S i)) ≤
      qNumericalRadius q (blockDiagOp S) := by
  classical
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  rw [qNumericalRadius_le_iff (qNumericalRadius_nonneg _ _)]
  intro x y hx hy hxy
  have hx' : ‖PiLp.single 2 i x‖ = 1 := by rw [norm_piLp_single, hx]
  have hy' : ‖PiLp.single 2 i y‖ = 1 := by rw [norm_piLp_single, hy]
  have hxy' : ⟪PiLp.single 2 i y, PiLp.single 2 i x⟫_ℂ = q := by
    rwa [inner_piLp_single]
  have hval : ⟪PiLp.single 2 i y, blockDiagOp S (PiLp.single 2 i x)⟫_ℂ = ⟪y, S i x⟫_ℂ := by
    rw [blockDiagOp_single, inner_piLp_single]
  rw [← hval]
  exact norm_inner_le_qNumericalRadius (blockDiagOp S) hx' hy' hxy'

/-- Complex-parameter upper bound for finite `blockDiagOp S` on `PiLp 2 E`. -/
theorem qNumericalRadius_blockDiagOp_le_of_complex {ι : Type*} [Fintype ι] [Nonempty ι]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    (hE : ∀ i, 1 < Module.rank ℂ (E i)) {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ ≤ 1)
    (S : ∀ i, E i →L[ℂ] E i) :
    qNumericalRadius q (blockDiagOp S) ≤
      ((‖q‖ + 2 * Real.sqrt (1 - ‖q‖ ^ 2)) / ‖q‖) *
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ qNumericalRadius q (S i)) := by
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hsup_nonneg :
      0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ qNumericalRadius q (S i)) := by
    obtain ⟨i0⟩ := ‹Nonempty ι›
    exact (qNumericalRadius_nonneg q (S i0)).trans
      (Finset.le_sup' (fun i ↦ qNumericalRadius q (S i)) (Finset.mem_univ i0))
  have hnum_le : (blockDiagOp S).numericalRadius ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ qNumericalRadius q (S i)) / ‖q‖ := by
    rw [numericalRadius_blockDiagOp_eq_sup']
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [le_div_iff₀' hq_pos]
    exact (norm_mul_numericalRadius_le_qNumericalRadius (hE i) hq1 (S i)).trans
      (Finset.le_sup' (fun j ↦ qNumericalRadius q (S j)) (Finset.mem_univ i))
  calc qNumericalRadius q (blockDiagOp S)
      ≤ (‖q‖ + 2 * Real.sqrt (1 - ‖q‖ ^ 2)) * (blockDiagOp S).numericalRadius :=
        qNumericalRadius_le_add_two_sqrt_mul_numericalRadius hq1 (blockDiagOp S)
    _ ≤ (‖q‖ + 2 * Real.sqrt (1 - ‖q‖ ^ 2)) *
          (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ qNumericalRadius q (S i)) / ‖q‖) :=
        mul_le_mul_of_nonneg_left hnum_le (by positivity)
    _ = ((‖q‖ + 2 * Real.sqrt (1 - ‖q‖ ^ 2)) / ‖q‖) *
          Finset.univ.sup' Finset.univ_nonempty (fun i ↦ qNumericalRadius q (S i)) := by
        ring

/-- Complex-parameter two-sided bounds for finite `blockDiagOp S` on `PiLp 2 E`. -/
theorem qNumericalRadius_blockDiagOp_bounds_of_complex {ι : Type*} [Fintype ι] [Nonempty ι]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    (hE : ∀ i, 1 < Module.rank ℂ (E i)) {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ ≤ 1)
    (S : ∀ i, E i →L[ℂ] E i) :
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦ qNumericalRadius q (S i)) ≤
        qNumericalRadius q (blockDiagOp S) ∧
      qNumericalRadius q (blockDiagOp S) ≤
        ((‖q‖ + 2 * Real.sqrt (1 - ‖q‖ ^ 2)) / ‖q‖) *
          Finset.univ.sup' Finset.univ_nonempty (fun i ↦ qNumericalRadius q (S i)) :=
  ⟨sup'_qNumericalRadius_le_blockDiagOp q S,
    qNumericalRadius_blockDiagOp_le_of_complex hE hq0 hq1 S⟩

/-- Two-sided `q`-numerical radius bounds for finite `blockDiagOp S` when `q ∈ (0, 1]`. -/
theorem qNumericalRadius_blockDiagOp_bounds {ι : Type*} [Fintype ι] [Nonempty ι]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    (hE : ∀ i, 1 < Module.rank ℂ (E i)) {q : ℝ} (hq : q ∈ Set.Ioc 0 1)
    (S : ∀ i, E i →L[ℂ] E i) :
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦ qNumericalRadius (q : ℂ) (S i)) ≤
        qNumericalRadius (q : ℂ) (blockDiagOp S) ∧
      qNumericalRadius (q : ℂ) (blockDiagOp S) ≤
        ((q + 2 * Real.sqrt (1 - q ^ 2)) / q) *
          Finset.univ.sup' Finset.univ_nonempty (fun i ↦ qNumericalRadius (q : ℂ) (S i)) := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.1.ne'
  have hqn : ‖(q : ℂ)‖ = q := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq.1]
  have hq1 : ‖(q : ℂ)‖ ≤ 1 := hqn.symm ▸ hq.2
  have hres := qNumericalRadius_blockDiagOp_bounds_of_complex hE hq0 hq1 S
  rwa [hqn] at hres

end DirectSumBounds

/-! ### Section 2.5: Diagonal `2 × 2` Block Operators (Lemma 2.4) & 1D Counterexample -/

section Lemma2_4

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma qNumericalRadius_blockOp_diag_eq_blockDiagOp (q : ℂ) (T S : H →L[ℂ] H) :
    qNumericalRadius q (ContinuousLinearMap.blockOp T 0 0 S) =
      qNumericalRadius q (blockDiagOp ![T, S]) := by
  have h := piLpFinTwoEquiv_conj_blockDiagOp ![T, S]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [← h]
  exact qNumericalRadius_linearIsometryEquiv_conj q (piLpFinTwoEquiv H) (blockDiagOp ![T, S])

private lemma sup'_fin2_qNumericalRadius (q : ℂ) (T S : H →L[ℂ] H) :
    Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦ qNumericalRadius q (![T, S] i)) =
      max (qNumericalRadius q T) (qNumericalRadius q S) := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le
      (Finset.le_sup' (fun i : Fin 2 ↦ qNumericalRadius q (![T, S] i)) (Finset.mem_univ 0))
      (Finset.le_sup' (fun i : Fin 2 ↦ qNumericalRadius q (![T, S] i)) (Finset.mem_univ 1))

/-- Unconditional lower bound for diagonal `2 × 2` block operators:
`max (qNumericalRadius q T) (qNumericalRadius q S) ≤ qNumericalRadius q (blockOp T 0 0 S)`. -/
theorem max_le_qNumericalRadius_blockOp_diag (q : ℂ) (T S : H →L[ℂ] H) :
    max (qNumericalRadius q T) (qNumericalRadius q S) ≤
      qNumericalRadius q (ContinuousLinearMap.blockOp T 0 0 S) := by
  rw [qNumericalRadius_blockOp_diag_eq_blockDiagOp, ← sup'_fin2_qNumericalRadius]
  exact sup'_qNumericalRadius_le_blockDiagOp q ![T, S]

/-- Complex-parameter two-sided `q`-numerical radius bounds for diagonal `2 × 2` block operators
`blockOp T 0 0 S` when `1 < Module.rank ℂ H`, `q ≠ 0`, and `‖q‖ ≤ 1`. -/
theorem qNumericalRadius_blockOp_diag_bounds_of_complex (hH : 1 < Module.rank ℂ H)
    {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ ≤ 1) (T S : H →L[ℂ] H) :
    max (qNumericalRadius q T) (qNumericalRadius q S) ≤
        qNumericalRadius q (ContinuousLinearMap.blockOp T 0 0 S) ∧
      qNumericalRadius q (ContinuousLinearMap.blockOp T 0 0 S) ≤
        ((‖q‖ + 2 * Real.sqrt (1 - ‖q‖ ^ 2)) / ‖q‖) *
          max (qNumericalRadius q T) (qNumericalRadius q S) := by
  rw [qNumericalRadius_blockOp_diag_eq_blockDiagOp, ← sup'_fin2_qNumericalRadius]
  exact qNumericalRadius_blockDiagOp_bounds_of_complex (fun _ ↦ hH) hq0 hq1 ![T, S]

/-- Two-sided `q`-numerical radius bounds for diagonal `2 × 2` block operators `blockOp T 0 0 S`
when `1 < Module.rank ℂ H` and `q ∈ (0, 1]`. -/
theorem qNumericalRadius_blockOp_diag_bounds (hH : 1 < Module.rank ℂ H)
    {q : ℝ} (hq : q ∈ Set.Ioc 0 1) (T S : H →L[ℂ] H) :
    max (qNumericalRadius (q : ℂ) T) (qNumericalRadius (q : ℂ) S) ≤
        qNumericalRadius (q : ℂ) (ContinuousLinearMap.blockOp T 0 0 S) ∧
      qNumericalRadius (q : ℂ) (ContinuousLinearMap.blockOp T 0 0 S) ≤
        ((q + 2 * Real.sqrt (1 - q ^ 2)) / q) *
          max (qNumericalRadius (q : ℂ) T) (qNumericalRadius (q : ℂ) S) := by
  rw [qNumericalRadius_blockOp_diag_eq_blockDiagOp, ← sup'_fin2_qNumericalRadius]
  exact qNumericalRadius_blockDiagOp_bounds (fun _ ↦ hH) hq ![T, S]

/-- On the `1`-dimensional space `ℂ`, `qNumericalRange q S` is empty whenever `‖q‖ ≠ 1`. -/
theorem qNumericalRange_complex_eq_empty {q : ℂ} (hq : ‖q‖ ≠ 1) (S : ℂ →L[ℂ] ℂ) :
    qNumericalRange q S = ∅ := by
  ext z
  simp only [mem_qNumericalRange_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro x y hx hy hxy _
  apply hq
  calc ‖q‖ = ‖⟪y, x⟫_ℂ‖ := by rw [hxy]
    _ = ‖x * star y‖ := by rw [RCLike.inner_apply, ← Complex.star_def]
    _ = ‖x‖ * ‖y‖ := by rw [norm_mul, norm_star]
    _ = 1 := by rw [hx, hy, mul_one]

/-- Sharp `1`-dimensional counterexample confirming that `1 < Module.rank ℂ H` is non-redundant in
the direct-sum upper bounds: for `q = 1/2` on `H = ℂ`, `w_{1/2}(1) = 0` while
`w_{1/2}(1 ⊕ 1) = 1/2`. -/
theorem qNumericalRadius_one_dim_counterexample :
    qNumericalRadius (1 / 2 : ℂ) (1 : ℂ →L[ℂ] ℂ) = 0 ∧
      qNumericalRadius (1 / 2 : ℂ)
        (ContinuousLinearMap.blockOp (1 : ℂ →L[ℂ] ℂ) 0 0 (1 : ℂ →L[ℂ] ℂ)) = 1 / 2 := by
  have hhalf_norm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have h1 : qNumericalRadius (1 / 2 : ℂ) (1 : ℂ →L[ℂ] ℂ) = 0 := by
    rw [qNumericalRadius_def, qNumericalRange_complex_eq_empty (by norm_num) 1,
      Set.image_empty, Real.sSup_empty]
  have hrank : 1 < Module.rank ℂ (WithLp 2 (ℂ × ℂ)) := by
    rw [← (piLpFinTwoEquiv ℂ).toLinearEquiv.rank_eq]
    exact one_lt_rank_euclideanSpace_of_two_le (d := 2) le_rfl
  have h2 : qNumericalRadius (1 / 2 : ℂ)
      (ContinuousLinearMap.blockOp (1 : ℂ →L[ℂ] ℂ) 0 0 (1 : ℂ →L[ℂ] ℂ)) = 1 / 2 := by
    rw [ContinuousLinearMap.blockOp_one, qNumericalRadius_one_op hrank (by norm_num), hhalf_norm]
  exact ⟨h1, h2⟩

/-- Explicit failure of the diagonal-block upper bound on the `1`-dimensional space `ℂ`. -/
theorem not_qNumericalRadius_blockOp_diag_le_on_complex :
    ¬ (qNumericalRadius (1 / 2 : ℂ)
          (ContinuousLinearMap.blockOp (1 : ℂ →L[ℂ] ℂ) 0 0 (1 : ℂ →L[ℂ] ℂ)) ≤
        ((1 / 2 + 2 * Real.sqrt (1 - (1 / 2 : ℝ) ^ 2)) / (1 / 2)) *
          max (qNumericalRadius (1 / 2 : ℂ) (1 : ℂ →L[ℂ] ℂ))
            (qNumericalRadius (1 / 2 : ℂ) (1 : ℂ →L[ℂ] ℂ))) := by
  rcases qNumericalRadius_one_dim_counterexample with ⟨h1, h2⟩
  rw [h1, h2]
  norm_num

end Lemma2_4

end Papers.arxiv_2501_06995
