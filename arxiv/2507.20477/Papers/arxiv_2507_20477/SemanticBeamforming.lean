module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maojun Zhang, Guangxu Zhu, Xiaoming Chen,
   Kaibin Huang, Zhaoyang Zhang, "Rethinking Multi-User Communication in Semantic Domain:
   Enhanced OMDMA by Shuffle-Based Orthogonalization and Diffusion Denoising", arXiv:2507.20477
   (v1), https://arxiv.org/abs/2507.20477. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2507_20477.SemanticUtility

/-!
# Semantic Performance-Aware Beamforming Design

Quadratic fractional transform, closed-form auxiliary and precoder updates, and majorization-
minimization monotone ascent in `SGDJSCC_arxiv.tex` Section III-C (Algorithm 2) of Zhang, Zhu,
Chen, Huang, and Zhang (`arXiv:2507.20477v1`), proved under standard Lean axioms.

## Main declarations
* `quadraticTransform_le`, `quadraticTransform_eq_opt`, `complexQuadraticTransform_le`,
  `complexQuadraticTransform_eq_opt`: scalar and complex real-part quadratic fractional transforms.
* `p5TermDenom`, `p5Objective`, `p4_p5_equivalence`, `optimalAuxVar`,
  `p5Objective_le_optimalAuxVar`, `unsquaredAuxVar_strictly_suboptimal`: multiple-ratio equivalence
  and global optimality of the squared-denominator auxiliary update.
* `beamformingMatrix`, `beamformingMatrix_posDef`, `beamformingMatrix_isUnit`, `beamformingUpdate`,
  `p5Objective_eq_beamformingMatrix_sum`, `p5Objective_le_beamformingUpdate`: Hermitian positive
  definiteness and unique global optimality of the closed-form precoder update.
* `mm_qt_step_monotone`, `exists_beamforming_iteration_witness`: one-step MM-QT monotone ascent
  and non-vacuous complex multi-user witness (`K = 2, Nt = 2, e = 2 > 1`).

## Source correspondence
* Section III-C, `P5`, `\label{eq: auxiliary variable update}`,
  `\label{eq: beamforming vector update}`, and Algorithm 2
  (`\label{algo:beamforming algorithm for uncorrelated data}`, `SGDJSCC_arxiv.tex`, lines 433–471):
  `quadraticTransform_le`, `quadraticTransform_eq_opt`, `complexQuadraticTransform_le`,
  `complexQuadraticTransform_eq_opt`, `p5TermDenom`, `p5Objective`, `p4_p5_equivalence`,
  `optimalAuxVar`, `p5Objective_le_optimalAuxVar`, `unsquaredAuxVar_strictly_suboptimal`,
  `beamformingMatrix`, `beamformingMatrix_posDef`, `beamformingMatrix_isUnit`, `beamformingUpdate`,
  `p5Objective_eq_beamformingMatrix_sum`, `p5Objective_le_beamformingUpdate`,
  `mm_qt_step_monotone`, `exists_beamforming_iteration_witness`.

## Mathematical notes
* **Auxiliary update (`SGDJSCC_arxiv.tex`, Section III-C, `\label{eq: auxiliary variable update}`,
  line 439, `arXiv:2507.20477v1`)**: The auxiliary update prints `F(Γ_k^0) |h_k^H v_k|` without the
  exponent `2` present in `P5` (`optimalAuxVar`, `p5Objective_le_optimalAuxVar`,
  `unsquaredAuxVar_strictly_suboptimal`).
-/

public section

namespace Papers.arxiv_2507_20477

open scoped BigOperators ComplexOrder InnerProductSpace Matrix

variable {K Nt : ℕ}

/-- Scalar quadratic fractional transform upper bound `2 * r * √A - r ^ 2 * B ≤ A / B`. -/
theorem quadraticTransform_le {A B r : ℝ} (hA : 0 ≤ A) (hB : 0 < B) :
    2 * r * Real.sqrt A - r ^ 2 * B ≤ A / B := by
  rw [le_div_iff₀ hB]; nlinarith [Real.sq_sqrt hA, sq_nonneg (Real.sqrt A - r * B)]

/-- Exact attainment of `A / B` in the scalar quadratic transform at `r = √A / B`. -/
theorem quadraticTransform_eq_opt {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B) :
    2 * (Real.sqrt A / B) * Real.sqrt A - (Real.sqrt A / B) ^ 2 * B = A / B := by
  rw [eq_div_iff hB.ne']; nlinarith [Real.sq_sqrt hA, div_mul_cancel₀ (Real.sqrt A) hB.ne']

/-- Complex real-part quadratic transform upper bound `2 * r * z.re - r ^ 2 * B ≤ ‖z‖ ^ 2 / B`. -/
theorem complexQuadraticTransform_le {z : ℂ} {B : ℝ} (hB : 0 < B) (r : ℝ) :
    2 * r * z.re - r ^ 2 * B ≤ ‖z‖ ^ 2 / B := by
  have hnorm : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [le_div_iff₀ hB]; nlinarith [sq_nonneg (z.re - r * B), sq_nonneg z.im]

/-- Exact attainment of `‖z‖ ^ 2 / B` in the complex quadratic transform when `z.im = 0`. -/
theorem complexQuadraticTransform_eq_opt {z : ℂ} {B : ℝ} (him : z.im = 0) (hB : 0 < B) :
    2 * (z.re / B) * z.re - (z.re / B) ^ 2 * B = ‖z‖ ^ 2 / B := by
  have hnorm : z.re ^ 2 = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him]; ring
  rw [eq_div_iff hB.ne']; nlinarith [div_mul_cancel₀ z.re hB.ne']

/-- Denominator of user `k`'s fractional surrogate term in the quadratic-transform objective. -/
noncomputable def p5TermDenom (h v : Fin K → EuclideanSpace ℂ (Fin Nt)) (F G : Fin K → ℝ)
    (σsq P_T : ℝ) (k : Fin K) : ℝ := F k * ‖inner ℂ (h k) (v k)‖ ^ 2 +
  G k * (∑ m ∈ Finset.univ.erase k, ‖inner ℂ (h k) (v m)‖ ^ 2 + (∑ j, ‖v j‖ ^ 2) / P_T * σsq)
theorem p5TermDenom_def (h v : Fin K → EuclideanSpace ℂ (Fin Nt)) (F G : Fin K → ℝ) (σsq P_T : ℝ)
    (k : Fin K) : p5TermDenom h v F G σsq P_T k = F k * ‖inner ℂ (h k) (v k)‖ ^ 2 + G k *
      (∑ m ∈ Finset.univ.erase k, ‖inner ℂ (h k) (v m)‖ ^ 2 + (∑ j, ‖v j‖ ^ 2) / P_T * σsq) := by
  rfl

/-- Weighted quadratic-transform objective over auxiliary scalars `r` and precoders `v`. -/
noncomputable def p5Objective (h : Fin K → EuclideanSpace ℂ (Fin Nt)) (E F G : Fin K → ℝ)
    (σsq P_T : ℝ) (r : Fin K → ℝ) (v : Fin K → EuclideanSpace ℂ (Fin Nt)) : ℝ :=
  ∑ k, E k * (2 * r k * (inner ℂ (h k) (v k)).re - r k ^ 2 * p5TermDenom h v F G σsq P_T k)
theorem p5Objective_def (h : Fin K → EuclideanSpace ℂ (Fin Nt)) (E F G : Fin K → ℝ)
    (σsq P_T : ℝ) (r : Fin K → ℝ) (v : Fin K → EuclideanSpace ℂ (Fin Nt)) :
    p5Objective h E F G σsq P_T r v = ∑ k, E k *
      (2 * r k * (inner ℂ (h k) (v k)).re - r k ^ 2 * p5TermDenom h v F G σsq P_T k) := by rfl

/-- Optimal auxiliary scalar update `r_k = Re(h_k^H v_k) / p5TermDenom h v F G σsq P_T k`. -/
noncomputable def optimalAuxVar (h v : Fin K → EuclideanSpace ℂ (Fin Nt)) (F G : Fin K → ℝ)
    (σsq P_T : ℝ) (k : Fin K) : ℝ := (inner ℂ (h k) (v k)).re / p5TermDenom h v F G σsq P_T k
theorem optimalAuxVar_def (h v : Fin K → EuclideanSpace ℂ (Fin Nt)) (F G : Fin K → ℝ)
    (σsq P_T : ℝ) : optimalAuxVar h v F G σsq P_T =
      fun k ↦ (inner ℂ (h k) (v k)).re / p5TermDenom h v F G σsq P_T k := by rfl
@[simp] theorem optimalAuxVar_apply (h v : Fin K → EuclideanSpace ℂ (Fin Nt)) (F G : Fin K → ℝ)
    (σsq P_T : ℝ) (k : Fin K) : optimalAuxVar h v F G σsq P_T k =
      (inner ℂ (h k) (v k)).re / p5TermDenom h v F G σsq P_T k := by rfl

/-- Equivalence between the multiple-ratio surrogate sum and `p5Objective` via phase alignment. -/
theorem p4_p5_equivalence (h v : Fin K → EuclideanSpace ℂ (Fin Nt)) {E F G : Fin K → ℝ}
    {σsq P_T : ℝ} (hE : ∀ k, 0 ≤ E k) (hDen : ∀ k, 0 < p5TermDenom h v F G σsq P_T k) :
    let vAligned : Fin K → EuclideanSpace ℂ (Fin Nt) := fun k ↦
      Complex.exp ((-(Complex.arg (inner ℂ (h k) (v k)) : ℂ)) * Complex.I) • v k
    (∀ r, p5Objective h E F G σsq P_T r v ≤
        ∑ k, E k * (‖inner ℂ (h k) (v k)‖ ^ 2 / p5TermDenom h v F G σsq P_T k)) ∧
      ∑ j, ‖vAligned j‖ ^ 2 = ∑ j, ‖v j‖ ^ 2 ∧
      (∀ k, equivSinr h vAligned σsq P_T k = equivSinr h v σsq P_T k) ∧
      p5Objective h E F G σsq P_T (optimalAuxVar h vAligned F G σsq P_T) vAligned =
        ∑ k, E k * (‖inner ℂ (h k) (v k)‖ ^ 2 / p5TermDenom h v F G σsq P_T k) := by
  intro vAligned
  have hIn : ∀ k m, ‖inner ℂ (h k) (vAligned m)‖ = ‖inner ℂ (h k) (v m)‖ := fun k m ↦ by
    simp [vAligned, inner_smul_right, ← Complex.ofReal_neg]
  have hSq : ∑ j, ‖vAligned j‖ ^ 2 = ∑ j, ‖v j‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by simp [vAligned, norm_smul, ← Complex.ofReal_neg]
  have hDenEq : ∀ k, p5TermDenom h vAligned F G σsq P_T k = p5TermDenom h v F G σsq P_T k :=
    fun k ↦ by simp_rw [p5TermDenom_def, hIn, hSq]
  refine ⟨fun r ↦ Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
    (complexQuadraticTransform_le (hDen k) (r k)) (hE k), hSq,
    fun k ↦ by simp_rw [equivSinr_def, hIn, hSq], Finset.sum_congr rfl fun k _ ↦ ?_⟩
  have hAl : inner ℂ (h k) (vAligned k) = (‖inner ℂ (h k) (v k)‖ : ℂ) := by
    dsimp only [vAligned]; rw [inner_smul_right]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (inner ℂ (h k) (v k))]
    rw [← mul_assoc, mul_comm (Complex.exp _) _, mul_assoc, ← Complex.exp_add]; simp
  have him : (inner ℂ (h k) (vAligned k)).im = 0 := by rw [hAl, Complex.ofReal_im]
  rw [optimalAuxVar_apply, complexQuadraticTransform_eq_opt him (hDenEq k ▸ hDen k), hIn, hDenEq]

/-- Global optimality and strict uniqueness (on positive-weight indices) of `optimalAuxVar`. -/
theorem p5Objective_le_optimalAuxVar (h v : Fin K → EuclideanSpace ℂ (Fin Nt))
    {E F G : Fin K → ℝ} {σsq P_T : ℝ} (hE : ∀ k, 0 ≤ E k)
    (hDen : ∀ k, 0 < p5TermDenom h v F G σsq P_T k) (r : Fin K → ℝ) :
    p5Objective h E F G σsq P_T r v ≤
        p5Objective h E F G σsq P_T (optimalAuxVar h v F G σsq P_T) v ∧
      ((∃ k, 0 < E k ∧ r k ≠ optimalAuxVar h v F G σsq P_T k) ↔
        p5Objective h E F G σsq P_T r v <
          p5Objective h E F G σsq P_T (optimalAuxVar h v F G σsq P_T) v) := by
  have hdiff : p5Objective h E F G σsq P_T (optimalAuxVar h v F G σsq P_T) v -
      p5Objective h E F G σsq P_T r v =
    ∑ k, E k * p5TermDenom h v F G σsq P_T k * (r k - optimalAuxVar h v F G σsq P_T k) ^ 2 := by
    rw [p5Objective_def, p5Objective_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hB : p5TermDenom h v F G σsq P_T k ≠ 0 := (hDen k).ne'
    rw [optimalAuxVar_apply]; field_simp [hB]; ring
  have hnn : ∀ k, 0 ≤ E k * p5TermDenom h v F G σsq P_T k *
      (r k - optimalAuxVar h v F G σsq P_T k) ^ 2 :=
    fun k ↦ mul_nonneg (mul_nonneg (hE k) (hDen k).le) (sq_nonneg _)
  refine ⟨by linarith [Finset.sum_nonneg (s := Finset.univ) fun k _ ↦ hnn k],
    ⟨fun ⟨k₀, hEk₀, hrk₀⟩ ↦ ?_, fun hlt ↦ ?_⟩⟩
  · have hk₀ := mul_pos (mul_pos hEk₀ (hDen k₀)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hrk₀))
    linarith [Finset.sum_pos' (fun k _ ↦ hnn k) ⟨k₀, Finset.mem_univ k₀, hk₀⟩]
  · by_contra! hnot
    have hzero : ∑ k, E k * p5TermDenom h v F G σsq P_T k *
        (r k - optimalAuxVar h v F G σsq P_T k) ^ 2 = 0 := Finset.sum_eq_zero fun k _ ↦ by
      rcases eq_or_lt_of_le (hE k) with h0 | hpos
      · simp [← h0]
      · simp [hnot k hpos]
    linarith

/-- Multi-user multi-antenna counterexample (`K = 2, Nt = 2, b = 1, c = 1, e = 1, σsq = 1, P_T = 2`)
with genuine surrogate coefficients `E k = mmCoeffE 1 1 1 (γ₀ k)`, `F k = mmCoeffF 1 1 (γ₀ k)`,
`G k = mmCoeffG 1 1 (γ₀ k)` (`γ₀ k = equivSinr h v 1 2 k = 4`), showing that omitting the square on
`‖inner ℂ (h k) (v k)‖` yields `2 / 3` instead of `2 / 5` and is strictly suboptimal. -/
theorem unsquaredAuxVar_strictly_suboptimal :
    let h : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
      ![EuclideanSpace.single 0 2, EuclideanSpace.single 1 2]
    let v : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
    let γ₀ : Fin 2 → ℝ := fun k ↦ equivSinr h v 1 2 k
    let E : Fin 2 → ℝ := fun k ↦ mmCoeffE 1 1 1 (γ₀ k)
    let F : Fin 2 → ℝ := fun k ↦ mmCoeffF 1 1 (γ₀ k)
    let G : Fin 2 → ℝ := fun k ↦ mmCoeffG 1 1 (γ₀ k)
    let rUnsquared : Fin 2 → ℝ := fun k ↦ (inner ℂ (h k) (v k)).re /
      (F k * ‖inner ℂ (h k) (v k)‖ + G k *
        (∑ m ∈ Finset.univ.erase k, ‖inner ℂ (h k) (v m)‖ ^ 2 + (∑ j, ‖v j‖ ^ 2) / 2 * 1))
    (∀ k, γ₀ k = 4) ∧ rUnsquared 0 = 2 / 3 ∧ optimalAuxVar h v F G 1 2 0 = 2 / 5 ∧
      p5Objective h E F G 1 2 rUnsquared v <
        p5Objective h E F G 1 2 (optimalAuxVar h v F G 1 2) v := by
  intro h v γ₀ E F G rUnsquared
  have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  have hIn00 : inner ℂ (h 0) (v 0) = 2 := by
    dsimp only [h, v]; simp [EuclideanSpace.inner_single_left, map_ofNat]
  have hIn01 : inner ℂ (h 0) (v 1) = 0 := by
    dsimp only [h, v]; simp [EuclideanSpace.inner_single_left]
  have hIn10 : inner ℂ (h 1) (v 0) = 0 := by
    dsimp only [h, v]; simp [EuclideanSpace.inner_single_left]
  have hIn11 : inner ℂ (h 1) (v 1) = 2 := by
    dsimp only [h, v]; simp [EuclideanSpace.inner_single_left, map_ofNat]
  have hvPow : ∑ j, ‖v j‖ ^ 2 = 2 := by
    rw [Fin.sum_univ_two]
    have hv0 : ‖v 0‖ = 1 := by
      dsimp only [v, EuclideanSpace.single]; rw [Matrix.cons_val_zero, PiLp.norm_single]; norm_num
    have hv1 : ‖v 1‖ = 1 := by
      dsimp only [v, EuclideanSpace.single]
      rw [Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.norm_single]; norm_num
    rw [hv0, hv1]; norm_num
  have hγ : ∀ k, γ₀ k = 4 := fun k ↦ by
    fin_cases k
    · change equivSinr h v 1 2 0 = 4
      rw [equivSinr_def, he0, Finset.sum_singleton, hIn00, hIn01, hvPow]; norm_num
    · change equivSinr h v 1 2 1 = 4
      rw [equivSinr_def, he1, Finset.sum_singleton, hIn11, hIn10, hvPow]; norm_num
  have hE1 : ∀ k, E k = 1 := fun k ↦ by simp [E, mmCoeffE_def]
  have hF1 : ∀ k, F k = 1 := fun k ↦ by simp [F, mmCoeffF_def]
  have hG1 : ∀ k, G k = 1 := fun k ↦ by simp [G, mmCoeffG_def]
  have hDen : ∀ k, p5TermDenom h v F G 1 2 k = 5 := fun k ↦ by
    fin_cases k
    · change p5TermDenom h v F G 1 2 0 = 5
      rw [p5TermDenom_def, hF1, hG1, he0, Finset.sum_singleton, hIn00, hIn01, hvPow]; norm_num
    · change p5TermDenom h v F G 1 2 1 = 5
      rw [p5TermDenom_def, hF1, hG1, he1, Finset.sum_singleton, hIn11, hIn10, hvPow]; norm_num
  have hrU : rUnsquared 0 = 2 / 3 := by
    dsimp only [rUnsquared]
    rw [hF1, hG1, he0, Finset.sum_singleton, hIn00, hIn01, hvPow]; norm_num
  have hrO : optimalAuxVar h v F G 1 2 0 = 2 / 5 := by
    rw [optimalAuxVar_apply, hIn00, hDen 0]; norm_num
  exact ⟨hγ, hrU, hrO, ((p5Objective_le_optimalAuxVar h v (fun k ↦ by rw [hE1 k]; norm_num)
    (fun k ↦ by rw [hDen k]; norm_num) rUnsquared).2).mp
    ⟨0, by rw [hE1 0]; norm_num, by rw [hrU, hrO]; norm_num⟩⟩

/-- Hermitian matrix inverted in the closed-form downlink beamforming update for user `k`. -/
noncomputable def beamformingMatrix (h : Fin K → EuclideanSpace ℂ (Fin Nt)) (r E F G : Fin K → ℝ)
    (σsq P_T : ℝ) (k : Fin K) : Matrix (Fin Nt) (Fin Nt) ℂ :=
  (r k ^ 2 * E k * F k) • Matrix.vecMulVec (h k).ofLp (star (h k).ofLp) +
    ∑ m ∈ Finset.univ.erase k,
      (r m ^ 2 * E m * G m) • Matrix.vecMulVec (h m).ofLp (star (h m).ofLp) +
    ((∑ j, r j ^ 2 * E j * G j) * (σsq / P_T)) • (1 : Matrix (Fin Nt) (Fin Nt) ℂ)
theorem beamformingMatrix_def (h : Fin K → EuclideanSpace ℂ (Fin Nt)) (r E F G : Fin K → ℝ)
    (σsq P_T : ℝ) (k : Fin K) : beamformingMatrix h r E F G σsq P_T k =
      (r k ^ 2 * E k * F k) • Matrix.vecMulVec (h k).ofLp (star (h k).ofLp) +
        ∑ m ∈ Finset.univ.erase k,
          (r m ^ 2 * E m * G m) • Matrix.vecMulVec (h m).ofLp (star (h m).ofLp) +
        ((∑ j, r j ^ 2 * E j * G j) * (σsq / P_T)) • (1 : Matrix (Fin Nt) (Fin Nt) ℂ) := by rfl

/-- Hermitian positive definiteness of `beamformingMatrix` when at least one `r j` is nonzero. -/
theorem beamformingMatrix_posDef (h : Fin K → EuclideanSpace ℂ (Fin Nt)) {r E F G : Fin K → ℝ}
    {σsq P_T : ℝ} (hP : 0 < P_T) (hσ : 0 < σsq) (hE : ∀ j, 0 < E j) (hF : ∀ j, 0 ≤ F j)
    (hG : ∀ j, 0 < G j) (hr : ∃ j, r j ≠ 0) (k : Fin K) :
    (beamformingMatrix h r E F G σsq P_T k).PosDef := by
  rw [beamformingMatrix_def]
  have h1 := (Matrix.posSemidef_vecMulVec_self_star (h k).ofLp).smul
    (mul_nonneg (mul_nonneg (sq_nonneg (r k)) (hE k).le) (hF k))
  have h2 := Matrix.posSemidef_sum (Finset.univ.erase k) fun m _ ↦
    (Matrix.posSemidef_vecMulVec_self_star (h m).ofLp).smul
      (mul_nonneg (mul_nonneg (sq_nonneg (r m)) (hE m).le) (hG m).le)
  rcases hr with ⟨j₀, hj₀⟩
  have hsum_pos := Finset.sum_pos'
    (fun j _ ↦ mul_nonneg (mul_nonneg (sq_nonneg (r j)) (hE j).le) (hG j).le)
    ⟨j₀, Finset.mem_univ j₀, mul_pos (mul_pos (sq_pos_of_ne_zero hj₀) (hE j₀)) (hG j₀)⟩
  exact Matrix.PosDef.posSemidef_add (h1.add h2)
    (Matrix.PosDef.one.smul (mul_pos hsum_pos (div_pos hσ hP)))
/-- Nonsingularity (`IsUnit`) of `beamformingMatrix`, guaranteeing existence of the inverse matrix
in `beamformingUpdate`. -/
theorem beamformingMatrix_isUnit (h : Fin K → EuclideanSpace ℂ (Fin Nt)) {r E F G : Fin K → ℝ}
    {σsq P_T : ℝ} (hP : 0 < P_T) (hσ : 0 < σsq) (hE : ∀ j, 0 < E j) (hF : ∀ j, 0 ≤ F j)
    (hG : ∀ j, 0 < G j) (hr : ∃ j, r j ≠ 0) (k : Fin K) :
    IsUnit (beamformingMatrix h r E F G σsq P_T k) :=
  (beamformingMatrix_posDef h hP hσ hE hF hG hr k).isUnit

/-- Closed-form precoder update `v_k = (r_k * E_k) • A_k⁻¹ h_k` maximizing `p5Objective`. -/
noncomputable def beamformingUpdate (h : Fin K → EuclideanSpace ℂ (Fin Nt)) (r E F G : Fin K → ℝ)
    (σsq P_T : ℝ) (k : Fin K) : EuclideanSpace ℂ (Fin Nt) :=
  (r k * E k : ℂ) • (EuclideanSpace.equiv (Fin Nt) ℂ).symm
    ((beamformingMatrix h r E F G σsq P_T k)⁻¹ *ᵥ (h k).ofLp)
theorem beamformingUpdate_def (h : Fin K → EuclideanSpace ℂ (Fin Nt)) (r E F G : Fin K → ℝ)
    (σsq P_T : ℝ) : beamformingUpdate h r E F G σsq P_T = fun k ↦ (r k * E k : ℂ) •
      (EuclideanSpace.equiv (Fin Nt) ℂ).symm ((beamformingMatrix h r E F G σsq P_T k)⁻¹ *ᵥ
        (h k).ofLp) := by rfl
@[simp] theorem beamformingUpdate_apply (h : Fin K → EuclideanSpace ℂ (Fin Nt))
    (r E F G : Fin K → ℝ) (σsq P_T : ℝ) (k : Fin K) : beamformingUpdate h r E F G σsq P_T k =
      (r k * E k : ℂ) • (EuclideanSpace.equiv (Fin Nt) ℂ).symm
        ((beamformingMatrix h r E F G σsq P_T k)⁻¹ *ᵥ (h k).ofLp) := by rfl

private lemma inner_eq_star_dotProduct (x y : EuclideanSpace ℂ (Fin Nt)) :
    inner ℂ x y = star x.ofLp ⬝ᵥ y.ofLp := by
  rw [PiLp.inner_apply, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [RCLike.inner_apply, mul_comm]; rfl
private lemma star_mul_self_re (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.normSq_apply, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]; ring
private lemma re_dotProduct_vecMulVec_self_star (x y : EuclideanSpace ℂ (Fin Nt)) :
    (star y.ofLp ⬝ᵥ (Matrix.vecMulVec x.ofLp (star x.ofLp) *ᵥ y.ofLp)).re =
      ‖inner ℂ x y‖ ^ 2 := by
  have hmv : Matrix.vecMulVec x.ofLp (star x.ofLp) *ᵥ y.ofLp =
      (star x.ofLp ⬝ᵥ y.ofLp) • x.ofLp := by
    ext i; simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply,
      Pi.star_apply, smul_eq_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hmv, dotProduct_smul, smul_eq_mul, Matrix.star_dotProduct y.ofLp x.ofLp,
    ← inner_eq_star_dotProduct x y, mul_comm, star_mul_self_re]
private lemma sum_erase_swap (f : Fin K → Fin K → ℝ) :
    ∑ k, ∑ m ∈ Finset.univ.erase k, f k m = ∑ k, ∑ m ∈ Finset.univ.erase k, f m k := by
  have herase : ∀ (k : Fin K) (g : Fin K → ℝ),
      ∑ m ∈ Finset.univ.erase k, g m = ∑ m, if m ≠ k then g m else 0 := fun k g ↦ by
    rw [← Finset.sum_filter]; congr 1; ext m; simp
  simp_rw [herase]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp_rw [ne_comm]

/-- Separable Hermitian-quadratic re-indexing of `p5Objective` in terms of `beamformingMatrix`. -/
theorem p5Objective_eq_beamformingMatrix_sum (h : Fin K → EuclideanSpace ℂ (Fin Nt))
    (E F G : Fin K → ℝ) (σsq P_T : ℝ) (r : Fin K → ℝ) (v : Fin K → EuclideanSpace ℂ (Fin Nt)) :
    p5Objective h E F G σsq P_T r v = ∑ k, (2 * r k * E k * (inner ℂ (h k) (v k)).re -
      (star (v k).ofLp ⬝ᵥ (beamformingMatrix h r E F G σsq P_T k *ᵥ (v k).ofLp)).re) := by
  have h1 : ∀ y : EuclideanSpace ℂ (Fin Nt),
      (star y.ofLp ⬝ᵥ ((1 : Matrix (Fin Nt) (Fin Nt) ℂ) *ᵥ y.ofLp)).re = ‖y‖ ^ 2 := fun y ↦ by
    rw [Matrix.one_mulVec, EuclideanSpace.norm_sq_eq, dotProduct, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ star_mul_self_re (y.ofLp i)
  have hquad : ∀ k,
      (star (v k).ofLp ⬝ᵥ (beamformingMatrix h r E F G σsq P_T k *ᵥ (v k).ofLp)).re =
        r k ^ 2 * E k * F k * ‖inner ℂ (h k) (v k)‖ ^ 2 +
          ∑ m ∈ Finset.univ.erase k, r m ^ 2 * E m * G m * ‖inner ℂ (h m) (v k)‖ ^ 2 +
          (∑ j, r j ^ 2 * E j * G j) * (σsq / P_T) * ‖v k‖ ^ 2 := fun k ↦ by
    simp only [beamformingMatrix_def, Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_sum, dotProduct_smul, Complex.add_re, Complex.re_sum,
      Complex.smul_re, smul_eq_mul, re_dotProduct_vecMulVec_self_star, h1]
  simp_rw [p5Objective_def, p5TermDenom_def, hquad, mul_sub, Finset.sum_sub_distrib]
  rw [show ∑ k, E k * (2 * r k * (inner ℂ (h k) (v k)).re) =
    ∑ k, 2 * r k * E k * (inner ℂ (h k) (v k)).re from Finset.sum_congr rfl fun _ _ ↦ by ring]
  congr 1; simp_rw [mul_add, Finset.sum_add_distrib]
  have hoff : ∑ k, E k * (r k ^ 2 * (G k *
      ∑ m ∈ Finset.univ.erase k, ‖inner ℂ (h k) (v m)‖ ^ 2)) =
        ∑ k, ∑ m ∈ Finset.univ.erase k, r m ^ 2 * E m * G m * ‖inner ℂ (h m) (v k)‖ ^ 2 := by
    simp_rw [show ∀ k, E k * (r k ^ 2 * (G k *
        ∑ m ∈ Finset.univ.erase k, ‖inner ℂ (h k) (v m)‖ ^ 2)) =
      ∑ m ∈ Finset.univ.erase k, r k ^ 2 * E k * G k * ‖inner ℂ (h k) (v m)‖ ^ 2 from fun _ ↦ by
      rw [← Finset.mul_sum]; ring]
    exact sum_erase_swap fun k m ↦ r k ^ 2 * E k * G k * ‖inner ℂ (h k) (v m)‖ ^ 2
  have hnoise : ∑ k, E k * (r k ^ 2 * (G k * ((∑ j, ‖v j‖ ^ 2) / P_T * σsq))) =
      ∑ k, (∑ j, r j ^ 2 * E j * G j) * (σsq / P_T) * ‖v k‖ ^ 2 := by
    rw [show ∑ k, E k * (r k ^ 2 * (G k * ((∑ j, ‖v j‖ ^ 2) / P_T * σsq))) =
      (∑ k, r k ^ 2 * E k * G k) * ((∑ j, ‖v j‖ ^ 2) * (σsq / P_T)) by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, ← Finset.mul_sum]; ring
  rw [show ∑ k, E k * (r k ^ 2 * (F k * ‖inner ℂ (h k) (v k)‖ ^ 2)) =
    ∑ k, r k ^ 2 * E k * F k * ‖inner ℂ (h k) (v k)‖ ^ 2 from
    Finset.sum_congr rfl fun _ _ ↦ by ring, hoff, hnoise, add_assoc]
private lemma hermitian_quad_completion {A : Matrix (Fin Nt) (Fin Nt) ℂ} (hA : A.PosDef)
    (u w : Fin Nt → ℂ) (c : ℝ) :
    let wStar : Fin Nt → ℂ := c • (A⁻¹ *ᵥ u)
    (2 * c * (star u ⬝ᵥ wStar).re - (star wStar ⬝ᵥ (A *ᵥ wStar)).re) -
        (2 * c * (star u ⬝ᵥ w).re - (star w ⬝ᵥ (A *ᵥ w)).re) =
      (star (w - wStar) ⬝ᵥ (A *ᵥ (w - wStar))).re := by
  intro wStar
  have hAw : A *ᵥ wStar = c • u := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit), Matrix.one_mulVec]
  have hident : ∀ x : Fin Nt → ℂ, (star (x - wStar) ⬝ᵥ (A *ᵥ (x - wStar))).re =
      (star x ⬝ᵥ (A *ᵥ x)).re - 2 * c * (star u ⬝ᵥ x).re + (star wStar ⬝ᵥ (A *ᵥ wStar)).re :=
    fun x ↦ by
      rw [Matrix.mulVec_sub, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        Complex.sub_re, Complex.sub_re, Complex.sub_re]
      have hc1 : (star x ⬝ᵥ (A *ᵥ wStar)).re = c * (star u ⬝ᵥ x).re := by
        rw [hAw, dotProduct_smul, Complex.smul_re, smul_eq_mul, Matrix.star_dotProduct x u,
          Complex.star_def, Complex.conj_re]
      have hc2 : (star wStar ⬝ᵥ (A *ᵥ x)).re = c * (star u ⬝ᵥ x).re := by
        rw [Matrix.dotProduct_mulVec, ← hA.isHermitian, Matrix.vecMul_conjTranspose, star_star,
          hAw, star_smul, star_trivial, smul_dotProduct, Complex.smul_re, smul_eq_mul]
      rw [hc1, hc2]; ring
  have hzero := hident wStar
  simp only [sub_self, Matrix.mulVec_zero, dotProduct_zero, Complex.zero_re] at hzero
  linarith [hident w]

/-- Unique global optimality of `beamformingUpdate` for maximizing `p5Objective` over `v`. -/
theorem p5Objective_le_beamformingUpdate (h : Fin K → EuclideanSpace ℂ (Fin Nt))
    {r E F G : Fin K → ℝ} {σsq P_T : ℝ} (hP : 0 < P_T) (hσ : 0 < σsq) (hE : ∀ j, 0 < E j)
    (hF : ∀ j, 0 ≤ F j) (hG : ∀ j, 0 < G j) (hr : ∃ j, r j ≠ 0)
    (v : Fin K → EuclideanSpace ℂ (Fin Nt)) :
    p5Objective h E F G σsq P_T r v ≤
        p5Objective h E F G σsq P_T r (beamformingUpdate h r E F G σsq P_T) ∧
      (p5Objective h E F G σsq P_T r v =
          p5Objective h E F G σsq P_T r (beamformingUpdate h r E F G σsq P_T) ↔
        v = beamformingUpdate h r E F G σsq P_T) := by
  set vStar := beamformingUpdate h r E F G σsq P_T
  have hA := beamformingMatrix_posDef h hP hσ hE hF hG hr
  have hofLp : ∀ k, (vStar k).ofLp =
      (r k * E k) • ((beamformingMatrix h r E F G σsq P_T k)⁻¹ *ᵥ (h k).ofLp) := fun k ↦ by
    change ((r k * E k : ℂ) • (EuclideanSpace.equiv (Fin Nt) ℂ).symm _).ofLp = _
    rw [← Complex.ofReal_mul, ← Complex.coe_smul]; rfl
  have hdiff : p5Objective h E F G σsq P_T r vStar - p5Objective h E F G σsq P_T r v =
      ∑ k, (star ((v k).ofLp - (vStar k).ofLp) ⬝ᵥ
        (beamformingMatrix h r E F G σsq P_T k *ᵥ ((v k).ofLp - (vStar k).ofLp))).re := by
    rw [p5Objective_eq_beamformingMatrix_sum h E F G σsq P_T r vStar,
      p5Objective_eq_beamformingMatrix_sum h E F G σsq P_T r v, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_eq_star_dotProduct (h k) (vStar k), inner_eq_star_dotProduct (h k) (v k), hofLp k]
    simpa only [mul_assoc] using hermitian_quad_completion (hA k) (h k).ofLp (v k).ofLp (r k * E k)
  have hq_nn : ∀ k, 0 ≤ (star ((v k).ofLp - (vStar k).ofLp) ⬝ᵥ
      (beamformingMatrix h r E F G σsq P_T k *ᵥ ((v k).ofLp - (vStar k).ofLp))).re := fun k ↦
    (Complex.nonneg_iff.mp ((hA k).posSemidef.dotProduct_mulVec_nonneg _)).1
  refine ⟨by linarith [Finset.sum_nonneg (s := Finset.univ) fun k _ ↦ hq_nn k],
    ⟨fun heq ↦ ?_, fun hveq ↦ by rw [hveq]⟩⟩
  have hk_zero := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hq_nn k).mp (by linarith)
  funext k; ext i; by_contra hne
  have hvec_ne : (v k).ofLp - (vStar k).ofLp ≠ 0 := fun hz ↦ hne (sub_eq_zero.mp (congr_fun hz i))
  exact ((Complex.pos_iff.mp ((hA k).dotProduct_mulVec_pos hvec_ne)).1).ne'
    (hk_zero k (Finset.mem_univ k))

/-- One full majorization-minimization and quadratic-transform beamforming iteration (phase-aligned
fractional surrogate, optimal auxiliary scalars `r`, closed-form `beamformingUpdate`, and
`normalizePower P_T`) monotonically increases the sum of `logisticUtility` over `equivSinr` and
yields a power-budget-saturating precoder improving the sum of `logisticUtility` over `userSinr`. -/
theorem mm_qt_step_monotone {a b c e σsq P_T : ℝ} (hK : 0 < K)
    (h v : Fin K → EuclideanSpace ℂ (Fin Nt)) (hb : 0 < b) (hc : 0 < c) (he : 0 < e)
    (hP : 0 < P_T) (hσ : 0 < σsq) (hv_pos : ∀ k, 0 < equivSinr h v σsq P_T k)
    (hden : ∀ k, 1 < e → 0 < c * (1 - e) * (equivSinr h v σsq P_T k) ^ e + 1) :
    let γ₀ : Fin K → ℝ := fun k ↦ equivSinr h v σsq P_T k
    let E : Fin K → ℝ := fun k ↦ mmCoeffE b c e (γ₀ k)
    let F : Fin K → ℝ := fun k ↦ mmCoeffF c e (γ₀ k)
    let G : Fin K → ℝ := fun k ↦ mmCoeffG c e (γ₀ k)
    let vAligned : Fin K → EuclideanSpace ℂ (Fin Nt) := fun k ↦
      Complex.exp ((-(Complex.arg (inner ℂ (h k) (v k)) : ℂ)) * Complex.I) • v k
    let r : Fin K → ℝ := optimalAuxVar h vAligned F G σsq P_T
    let vNext : Fin K → EuclideanSpace ℂ (Fin Nt) := beamformingUpdate h r E F G σsq P_T
    ∑ k, ‖normalizePower P_T vNext k‖ ^ 2 = P_T ∧
      ∑ k, logisticUtility a b c e (equivSinr h v σsq P_T k) ≤
        ∑ k, logisticUtility a b c e (equivSinr h vNext σsq P_T k) ∧
      ∑ k, logisticUtility a b c e (equivSinr h v σsq P_T k) ≤
        ∑ k, logisticUtility a b c e (userSinr h (normalizePower P_T vNext) σsq k) := by
  intro γ₀ E F G vAligned r vNext
  set D : Fin K → ℝ := fun k ↦ mmCoeffD a b c e (γ₀ k)
  have hCoeff : ∀ k, 0 < E k ∧ 0 ≤ F k ∧ 0 < G k :=
    fun k ↦ mmCoeff_pos hb hc he (hv_pos k) (hden k)
  have hvk_ne : ∀ k, v k ≠ 0 := fun k hz ↦ by
    have := hv_pos k; simp [equivSinr_def, hz] at this
  have hhh_ne : ∀ k, h k ≠ 0 := fun k hz ↦ by
    have := hv_pos k; simp [equivSinr_def, hz] at this
  have hv_pow : 0 < ∑ j, ‖v j‖ ^ 2 := by
    let k₀ : Fin K := ⟨0, hK⟩
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr (hvk_ne k₀)))
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖v j‖) (Finset.mem_univ k₀))
  have hB : ∀ w : Fin K → EuclideanSpace ℂ (Fin Nt), 0 < ∑ j, ‖w j‖ ^ 2 → ∀ k,
      0 < (∑ j, ‖w j‖ ^ 2) / P_T * σsq + ∑ m ∈ Finset.univ.erase k, ‖inner ℂ (h k) (w m)‖ ^ 2 :=
    fun w hw k ↦ add_pos_of_pos_of_nonneg (mul_pos (div_pos hw hP) hσ)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hDen_pos : ∀ w : Fin K → EuclideanSpace ℂ (Fin Nt), 0 < ∑ j, ‖w j‖ ^ 2 → ∀ k,
      0 < p5TermDenom h w F G σsq P_T k := fun w hw k ↦ by
    rw [p5TermDenom_def, add_comm (∑ m ∈ Finset.univ.erase k, _)]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (hCoeff k).2.1 (sq_nonneg _))
      (mul_pos (hCoeff k).2.2 (hB w hw k))
  have hr_pos : ∀ k, 0 < r k := fun k ↦ by
    have hAl : inner ℂ (h k) (vAligned k) = (‖inner ℂ (h k) (v k)‖ : ℂ) := by
      dsimp only [vAligned]; rw [inner_smul_right]
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (inner ℂ (h k) (v k))]
      rw [← mul_assoc, mul_comm (Complex.exp _) _, mul_assoc, ← Complex.exp_add]; simp
    have hre_pos : 0 < (inner ℂ (h k) (vAligned k)).re := by
      rw [hAl, Complex.ofReal_re]
      by_contra! hle
      have hn0 : ‖inner ℂ (h k) (v k)‖ = 0 := le_antisymm hle (norm_nonneg _)
      have := hv_pos k; simp [equivSinr_def, hn0] at this
    have hvAl_pow : 0 < ∑ j, ‖vAligned j‖ ^ 2 := by
      simpa only [vAligned, norm_smul, ← Complex.ofReal_neg,
        Complex.norm_exp_ofReal_mul_I, one_mul] using hv_pow
    exact div_pos hre_pos (hDen_pos vAligned hvAl_pow k)
  let k₀ : Fin K := ⟨0, hK⟩
  have hr_ex : ∃ j, r j ≠ 0 := ⟨k₀, (hr_pos k₀).ne'⟩
  have hvNext_ne : vNext k₀ ≠ 0 := fun hz ↦ by
    have hPD := beamformingMatrix_posDef h hP hσ (fun j ↦ (hCoeff j).1) (fun j ↦ (hCoeff j).2.1)
      (fun j ↦ (hCoeff j).2.2) hr_ex k₀
    have hsc : (r k₀ * E k₀ : ℂ) ≠ 0 := by exact_mod_cast (mul_pos (hr_pos k₀) (hCoeff k₀).1).ne'
    have hinv : (beamformingMatrix h r E F G σsq P_T k₀)⁻¹ *ᵥ (h k₀).ofLp = 0 := by
      have h0 := congrArg WithLp.ofLp hz
      dsimp only [vNext] at h0
      rw [beamformingUpdate_apply, WithLp.ofLp_smul, WithLp.ofLp_zero, smul_eq_zero] at h0
      exact h0.resolve_left hsc
    have hh0 : (h k₀).ofLp = 0 := by
      have hdet : IsUnit (beamformingMatrix h r E F G σsq P_T k₀).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp hPD.isUnit
      calc (h k₀).ofLp = (beamformingMatrix h r E F G σsq P_T k₀) *ᵥ
            ((beamformingMatrix h r E F G σsq P_T k₀)⁻¹ *ᵥ (h k₀).ofLp) := by
            rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
        _ = 0 := by rw [hinv, Matrix.mulVec_zero]
    exact hhh_ne k₀ (WithLp.ofLp_injective 2 hh0)
  have hvNext_pow : 0 < ∑ j, ‖vNext j‖ ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hvNext_ne))
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖vNext j‖) (Finset.mem_univ k₀))
  have h1 : ∑ k, logisticUtility a b c e (γ₀ k) =
      ∑ k, D k + p5Objective h E F G σsq P_T r vAligned := by
    have hself : ∀ k, logisticUtility a b c e (γ₀ k) =
        D k + E k * (‖inner ℂ (h k) (v k)‖ ^ 2 / p5TermDenom h v F G σsq P_T k) := fun k ↦ by
      have hcne : c + (γ₀ k) ^ (-e) ≠ 0 := (add_pos hc (Real.rpow_pos_of_pos (hv_pos k) _)).ne'
      dsimp only [γ₀]
      rw [← mmSurrogate_self (hv_pos k) hcne (fun h1e ↦ (hden k h1e).ne')]
      conv_lhs => arg 6; rw [equivSinr_def]
      dsimp only [D, E, F, G, γ₀]
      rw [mmSurrogate_div (hB v hv_pow k).ne', p5TermDenom_def,
        add_comm (∑ m ∈ Finset.univ.erase k, _), ← mul_div_assoc]
    rw [Finset.sum_congr rfl fun k _ ↦ hself k, Finset.sum_add_distrib,
      (p4_p5_equivalence h v (fun k ↦ (hCoeff k).1.le) (hDen_pos v hv_pow)).2.2.2]
  have h2 : ∑ k, D k + p5Objective h E F G σsq P_T r vAligned ≤
      ∑ k, D k + p5Objective h E F G σsq P_T r vNext :=
    add_le_add_right (p5Objective_le_beamformingUpdate h hP hσ (fun j ↦ (hCoeff j).1)
      (fun j ↦ (hCoeff j).2.1) (fun j ↦ (hCoeff j).2.2) hr_ex vAligned).1 _
  have h3 : ∑ k, D k + p5Objective h E F G σsq P_T r vNext ≤
      ∑ k, mmSurrogate a b c e (γ₀ k) (equivSinr h vNext σsq P_T k) := by
    have hle : p5Objective h E F G σsq P_T r vNext ≤
        ∑ k, E k * (‖inner ℂ (h k) (vNext k)‖ ^ 2 / p5TermDenom h vNext F G σsq P_T k) :=
      Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
        (complexQuadraticTransform_le (hDen_pos vNext hvNext_pow k) (r k)) (hCoeff k).1.le
    have hsurr : ∑ k, D k +
          ∑ k, E k * (‖inner ℂ (h k) (vNext k)‖ ^ 2 / p5TermDenom h vNext F G σsq P_T k) =
        ∑ k, mmSurrogate a b c e (γ₀ k) (equivSinr h vNext σsq P_T k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [D, E, F, G]
      rw [equivSinr_def, mmSurrogate_div (hB vNext hvNext_pow k).ne', p5TermDenom_def,
        add_comm (∑ m ∈ Finset.univ.erase k, _), ← mul_div_assoc]
    linarith
  have h4 : ∑ k, mmSurrogate a b c e (γ₀ k) (equivSinr h vNext σsq P_T k) ≤
      ∑ k, logisticUtility a b c e (equivSinr h vNext σsq P_T k) :=
    Finset.sum_le_sum fun k _ ↦ mmSurrogate_le_logisticUtility hb.le hc he (hv_pos k)
      (by rw [equivSinr_def]; exact div_nonneg (sq_nonneg _) (hB vNext hvNext_pow k).le) (hden k)
  have hmono : ∑ k, logisticUtility a b c e (γ₀ k) ≤
      ∑ k, logisticUtility a b c e (equivSinr h vNext σsq P_T k) :=
    le_trans (le_trans h1.le h2) (le_trans h3 h4)
  refine ⟨sum_norm_sq_normalizePower hP.le hvNext_pow, hmono, ?_⟩
  rwa [sum_logisticUtility_normalizePower a b c e σsq h hP hvNext_pow]

/-- Non-vacuous complex two-user witness (`K = 2, Nt = 2, e = 2 > 1`) jointly satisfying all
hypotheses of `mm_qt_step_monotone`, proving monotone improvement in the `1 < e` regime. -/
theorem exists_beamforming_iteration_witness :
    let h : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, Complex.I]]
    let γ₀ : Fin 2 → ℝ := fun k ↦ equivSinr h h 2 1 k
    let vAligned : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun k ↦
      Complex.exp ((-(Complex.arg (inner ℂ (h k) (h k)) : ℂ)) * Complex.I) • h k
    let r := optimalAuxVar h vAligned (fun k ↦ mmCoeffF 1 2 (γ₀ k))
      (fun k ↦ mmCoeffG 1 2 (γ₀ k)) 2 1
    let vNext := beamformingUpdate h r (fun k ↦ mmCoeffE 1 1 2 (γ₀ k))
      (fun k ↦ mmCoeffF 1 2 (γ₀ k)) (fun k ↦ mmCoeffG 1 2 (γ₀ k)) 2 1
    (∀ k, 0 < γ₀ k ∧ 0 < 1 * (1 - 2) * (γ₀ k) ^ (2 : ℝ) + 1) ∧
      ∑ k, ‖normalizePower 1 vNext k‖ ^ 2 = 1 ∧
      ∑ k, logisticUtility 0 1 1 2 (equivSinr h h 2 1 k) ≤
        ∑ k, logisticUtility 0 1 1 2 (userSinr h (normalizePower 1 vNext) 2 k) := by
  dsimp only
  set h : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, Complex.I]]
  have hinner : inner ℂ (h 0) (h 0) = 1 ∧ inner ℂ (h 1) (h 1) = 2 ∧ inner ℂ (h 0) (h 1) = 1 ∧
      inner ℂ (h 1) (h 0) = 1 ∧ ‖h 0‖ ^ 2 = 1 ∧ ‖h 1‖ ^ 2 = 2 := by
    have hn : ∀ x : EuclideanSpace ℂ (Fin 2), ‖x‖ ^ 2 = (inner ℂ x x).re := fun x ↦ by
      rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
    simp only [hn, EuclideanSpace.inner_eq_star_dotProduct, h, Fin.sum_univ_two, dotProduct,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hγ : equivSinr h h 2 1 0 = 1 / 7 ∧ equivSinr h h 2 1 1 = 4 / 7 := by
    rcases hinner with ⟨_, _, h01, h10, hn0, hn1⟩
    have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    exact ⟨by simp [equivSinr_def, he0, h01, hn0, hn1]; norm_num,
      by simp [equivSinr_def, he1, h10, hn0, hn1]; norm_num⟩
  have hv_pos : ∀ k, 0 < equivSinr h h 2 1 k := fun k ↦ by
    fin_cases k <;> simp [hγ]
  have hden : ∀ k, (1 : ℝ) < 2 → 0 < 1 * (1 - 2) * (equivSinr h h 2 1 k) ^ (2 : ℝ) + 1 :=
    fun k _ ↦ by fin_cases k <;> simp [hγ] <;> norm_num
  obtain ⟨hpow, _, hmono⟩ := mm_qt_step_monotone (K := 2) (Nt := 2) (a := 0) (b := 1) (c := 1)
    (e := 2) (σsq := 2) (P_T := 1) (by norm_num) h h zero_lt_one zero_lt_one (by norm_num)
    zero_lt_one (by norm_num) hv_pos hden
  exact ⟨fun k ↦ ⟨hv_pos k, hden k (by norm_num)⟩, hpow, hmono⟩

end Papers.arxiv_2507_20477
