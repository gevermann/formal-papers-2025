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

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2507_20477.SemanticBeamforming
public import Papers.arxiv_2507_20477.SymbolMapping

/-!
# Semantics-Weighted CoMP Beamforming and Phase Alignment

This module formalizes semantics-weighted SINR, power-budget absorption, closed-form CoMP
beamforming updates with one-step monotone ascent, two-user pairwise phase alignment, shared-shuffle
recovery, and the three-user alignment obstruction of `arXiv:2507.20477v1` (`SGDJSCC_arxiv.tex`,
Section IV-C, `\label{eq: beamforming vector update semantic correlated}`,
`\label{eq: received signal from same group}`, and Algorithm 4, lines 557–628), proved under
standard Lean axioms.

## Main declarations
* `weightedUserSinr`, `weightedEquivSinr`, `weighted_p2_maximizer_solves_p1`,
  `unsquaredWeightedSinrDenom_not_phase_invariant`: weighted SINR, `P1`–`P2` equivalence, and
  unsquared-denominator counterexample (lines 588–620).
* `weightedTermDenom`, `weightedP5Objective`, `weightedOptimalAuxVar`,
  `weightedP5Objective_le_optimalAuxVar`, `unsquaredWeightedAuxVar_strictly_suboptimal`:
  weighted quadratic-transform objective and auxiliary optimality (Algorithm 4 step 3, line 572).
* `weightedBeamformingMatrix`, `weightedBeamformingUpdate`, `weightedP5Objective_le_update`,
  `weighted_mm_qt_step_monotone`, `exists_weighted_beamforming_witness`: Hermitian CoMP update
  (`\label{eq: beamforming vector update semantic correlated}`, line 559), one-step ascent, and
  `K = 2, Nt = 2` witness.
* `compPairGainMatrix`, `comp_two_user_phase_alignment`, `compPairGainMatrix_phase_aligned`,
  `comp_two_user_arg_eq`, `cooperative_same_shuffle_aligned_recovery`,
  `mrt_two_user_phase_alignment_witness`, `not_exists_comp_three_user_phase_alignment`: two-user
  CoMP phase alignment (`(28)` at line 617), shared-shuffle recovery
  (`\label{eq: received signal from same group}`, line 624), and three-user obstruction (line 626).

## Mathematical notes
* **Algorithm 4 step 3 (`SGDJSCC_arxiv.tex`, line 572)**: prints `F(Γ_k^0) |h_k^H v_k|` without the
  square (`unsquaredWeightedAuxVar_strictly_suboptimal`).
* **Weighted SINR (`SGDJSCC_arxiv.tex`, line 592)**: omits modulus squares in numerator and
  interference (`unsquaredWeightedSinrDenom_not_phase_invariant`).
-/

public section

namespace Papers.arxiv_2507_20477

open scoped BigOperators ComplexOrder InnerProductSpace Matrix
variable {K Nt : ℕ}

private lemma inner_lp2 {𝕜 : Type*} [RCLike 𝕜] (a b c d : 𝕜) :
    inner 𝕜 (WithLp.toLp 2 ![a, b]) (WithLp.toLp 2 ![c, d]) = star a * c + star b * d := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [Fin.sum_univ_two, dotProduct]; ring
private lemma norm_sq_lp2 {𝕜 : Type*} [RCLike 𝕜] (a b : 𝕜) :
    ‖WithLp.toLp 2 ![a, b]‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]

/-! ### Semantics-Weighted SINR, Phase/Scale Invariance, and Power-Budget Equivalence -/

/-- Semantics-weighted downlink SINR for user `k` with inter-user interference weights `ω`. -/
noncomputable def weightedUserSinr (h v : Fin K → EuclideanSpace ℂ (Fin Nt))
    (ω : Fin K → Fin K → ℝ) (σsq : ℝ) (k : Fin K) : ℝ :=
  ‖inner ℂ (h k) (v k)‖ ^ 2 / (σsq + ∑ m ∈ Finset.univ.erase k, ω k m * ‖inner ℂ (h k) (v m)‖ ^ 2)
theorem weightedUserSinr_def (h v : Fin K → EuclideanSpace ℂ (Fin Nt)) (ω : Fin K → Fin K → ℝ)
    (σsq : ℝ) (k : Fin K) : weightedUserSinr h v ω σsq k = ‖inner ℂ (h k) (v k)‖ ^ 2 /
      (σsq + ∑ m ∈ Finset.univ.erase k, ω k m * ‖inner ℂ (h k) (v m)‖ ^ 2) := by rfl

/-- Nonnegativity of `weightedUserSinr` for nonnegative noise variance and interference weights. -/
theorem weightedUserSinr_nonneg (h v : Fin K → EuclideanSpace ℂ (Fin Nt)) (ω : Fin K → Fin K → ℝ)
    {σsq : ℝ} (k : Fin K) (hσ : 0 ≤ σsq) (hω : ∀ m, 0 ≤ ω k m) :
    0 ≤ weightedUserSinr h v ω σsq k := div_nonneg (sq_nonneg _)
  (add_nonneg hσ (Finset.sum_nonneg fun m _ ↦ mul_nonneg (hω m) (sq_nonneg _)))

/-- Unconstrained semantics-weighted SINR absorbing the transmit power budget `P_T`. -/
noncomputable def weightedEquivSinr (h v : Fin K → EuclideanSpace ℂ (Fin Nt))
    (ω : Fin K → Fin K → ℝ) (σsq P_T : ℝ) (k : Fin K) : ℝ := ‖inner ℂ (h k) (v k)‖ ^ 2 /
  ((∑ j, ‖v j‖ ^ 2) / P_T * σsq + ∑ m ∈ Finset.univ.erase k, ω k m * ‖inner ℂ (h k) (v m)‖ ^ 2)
theorem weightedEquivSinr_def (h v : Fin K → EuclideanSpace ℂ (Fin Nt)) (ω : Fin K → Fin K → ℝ)
    (σsq P_T : ℝ) (k : Fin K) : weightedEquivSinr h v ω σsq P_T k = ‖inner ℂ (h k) (v k)‖ ^ 2 /
      ((∑ j, ‖v j‖ ^ 2) / P_T * σsq +
        ∑ m ∈ Finset.univ.erase k, ω k m * ‖inner ℂ (h k) (v m)‖ ^ 2) := by rfl

/-- Scale invariance of `weightedEquivSinr` under any nonzero complex scalar multiple `t • v`. -/
theorem weightedEquivSinr_smul (h v : Fin K → EuclideanSpace ℂ (Fin Nt)) (ω : Fin K → Fin K → ℝ)
    (σsq P_T : ℝ) {t : ℂ} (ht : t ≠ 0) (k : Fin K) :
    weightedEquivSinr h (fun j ↦ t • v j) ω σsq P_T k = weightedEquivSinr h v ω σsq P_T k := by
  simp_rw [weightedEquivSinr_def, inner_smul_right, norm_mul, norm_smul, mul_pow,
    mul_left_comm (ω k _), ← Finset.mul_sum]
  rw [show ‖t‖ ^ 2 * (∑ j, ‖v j‖ ^ 2) / P_T * σsq + ‖t‖ ^ 2 * ∑ m ∈ Finset.univ.erase k,
      ω k m * ‖inner ℂ (h k) (v m)‖ ^ 2 = ‖t‖ ^ 2 * ((∑ j, ‖v j‖ ^ 2) / P_T * σsq +
      ∑ m ∈ Finset.univ.erase k, ω k m * ‖inner ℂ (h k) (v m)‖ ^ 2) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr ht))]

/-- Independent per-user unit-modulus phase rotations leave `weightedUserSinr` invariant. -/
theorem weightedUserSinr_phase_rotate (h v : Fin K → EuclideanSpace ℂ (Fin Nt))
    (ω : Fin K → Fin K → ℝ) (θ : Fin K → ℝ) (σsq : ℝ) (k : Fin K) :
    weightedUserSinr h (fun m ↦ Complex.exp ((θ m : ℂ) * Complex.I) • v m) ω σsq k =
      weightedUserSinr h v ω σsq k := by
  simp_rw [weightedUserSinr_def, inner_smul_right, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Independent per-user unit-modulus phase rotations leave `weightedEquivSinr` invariant. -/
theorem weightedEquivSinr_phase_rotate (h v : Fin K → EuclideanSpace ℂ (Fin Nt))
    (ω : Fin K → Fin K → ℝ) (θ : Fin K → ℝ) (σsq P_T : ℝ) (k : Fin K) :
    weightedEquivSinr h (fun m ↦ Complex.exp ((θ m : ℂ) * Complex.I) • v m) ω σsq P_T k =
      weightedEquivSinr h v ω σsq P_T k := by
  simp_rw [weightedEquivSinr_def, inner_smul_right, norm_smul, norm_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma sum_norm_sq_phase_rotate (v : Fin K → EuclideanSpace ℂ (Fin Nt)) (θ : Fin K → ℝ) :
    ∑ k, ‖Complex.exp ((θ k : ℂ) * Complex.I) • v k‖ ^ 2 = ∑ k, ‖v k‖ ^ 2 :=
  Finset.sum_congr rfl fun k _ ↦ by rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Constrained `weightedUserSinr` is bounded above by `weightedEquivSinr` when `∑ ‖v‖^2 ≤ P_T`. -/
theorem weightedUserSinr_le_weightedEquivSinr (h v : Fin K → EuclideanSpace ℂ (Fin Nt))
    (ω : Fin K → Fin K → ℝ) {σsq P_T : ℝ} (k : Fin K) (hP : 0 < P_T) (hσ : 0 ≤ σsq)
    (hω : ∀ m, 0 ≤ ω k m) (hv : ∑ j, ‖v j‖ ^ 2 ≤ P_T) :
    weightedUserSinr h v ω σsq k ≤ weightedEquivSinr h v ω σsq P_T k := by
  rw [weightedUserSinr_def, weightedEquivSinr_def]
  by_cases hnum : ‖inner ℂ (h k) (v k)‖ ^ 2 = 0; · simp [hnum]
  rcases eq_or_lt_of_le hσ with rfl | hσpos; · simp
  have hS : 0 < ∑ j, ‖v j‖ ^ 2 := lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr fun hz ↦ hnum
    (by simp [hz]))) (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖v j‖) (Finset.mem_univ k))
  exact div_le_div_of_nonneg_left (sq_nonneg _) (add_pos_of_pos_of_nonneg
    (mul_pos (div_pos hS hP) hσpos) (Finset.sum_nonneg fun m _ ↦ mul_nonneg (hω m) (sq_nonneg _)))
    (by nlinarith [(div_le_one hP).mpr hv])

/-- Power normalization matches constrained `weightedUserSinr` to `weightedEquivSinr`. -/
theorem weightedUserSinr_normalizePower (h : Fin K → EuclideanSpace ℂ (Fin Nt))
    {v : Fin K → EuclideanSpace ℂ (Fin Nt)} (ω : Fin K → Fin K → ℝ) (σsq : ℝ) {P_T : ℝ}
    (hP : 0 < P_T) (hv : 0 < ∑ j, ‖v j‖ ^ 2) (k : Fin K) :
    weightedUserSinr h (normalizePower P_T v) ω σsq k = weightedEquivSinr h v ω σsq P_T k := by
  have ht : (Real.sqrt (P_T / ∑ j, ‖v j‖ ^ 2) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (div_pos hP hv)).ne'
  rw [← weightedEquivSinr_smul h v ω σsq P_T ht k, ← normalizePower_def, weightedEquivSinr_def,
    weightedUserSinr_def, sum_norm_sq_normalizePower hP.le hv, div_self hP.ne', one_mul]

/-- Power-normalizing and rotating any nonzero maximizer of the unconstrained utility sum yields a
budget-saturating global maximizer under the total transmit power constraint. -/
theorem weighted_p2_maximizer_solves_p1 {a b c e σsq P_T : ℝ}
    (h : Fin K → EuclideanSpace ℂ (Fin Nt)) {v : Fin K → EuclideanSpace ℂ (Fin Nt)}
    (ω : Fin K → Fin K → ℝ) (θ : Fin K → ℝ) (hb : 0 ≤ b) (hc : 0 < c) (he : 0 < e)
    (hP : 0 < P_T) (hσ : 0 ≤ σsq) (hω : ∀ k m, 0 ≤ ω k m) (hv : 0 < ∑ j, ‖v j‖ ^ 2)
    (hmax : ∀ w : Fin K → EuclideanSpace ℂ (Fin Nt), 0 < ∑ j, ‖w j‖ ^ 2 →
      ∑ k, logisticUtility a b c e (weightedEquivSinr h w ω σsq P_T k) ≤
        ∑ k, logisticUtility a b c e (weightedEquivSinr h v ω σsq P_T k)) :
    let vStar := fun k ↦ Complex.exp ((θ k : ℂ) * Complex.I) • normalizePower P_T v k
    ∑ k, ‖vStar k‖ ^ 2 = P_T ∧ ∀ w : Fin K → EuclideanSpace ℂ (Fin Nt), ∑ k, ‖w k‖ ^ 2 ≤ P_T →
      ∑ k, logisticUtility a b c e (weightedUserSinr h w ω σsq k) ≤
        ∑ k, logisticUtility a b c e (weightedUserSinr h vStar ω σsq k) := by
  intro vStar
  refine ⟨by dsimp only [vStar]; rw [sum_norm_sq_phase_rotate, sum_norm_sq_normalizePower hP.le hv],
    fun w hw_pow ↦ ?_⟩
  have hsinr (k) : weightedUserSinr h vStar ω σsq k = weightedEquivSinr h v ω σsq P_T k := by
    dsimp only [vStar]
    rw [weightedUserSinr_phase_rotate, weightedUserSinr_normalizePower _ _ _ hP hv]
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg ‖w j‖) with
    hw0 | hw_pos
  · exact Finset.sum_le_sum fun k _ ↦ by
      have hwk : w k = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
        fun j _ ↦ sq_nonneg ‖w j‖).mp hw0.symm k (Finset.mem_univ k)))
      rw [show weightedUserSinr h w ω σsq k = 0 by simp [weightedUserSinr_def, hwk]]
      exact logisticUtility_mono_nonneg hb hc he le_rfl (weightedUserSinr_nonneg h _ ω k hσ (hω k))
  · simp_rw [hsinr]; exact (Finset.sum_le_sum fun k _ ↦ logisticUtility_mono_nonneg hb hc he
      (weightedUserSinr_nonneg h w ω k hσ (hω k))
      (weightedUserSinr_le_weightedEquivSinr h w ω k hP hσ (hω k) hw_pow)).trans (hmax w hw_pos)

/-- Counterexample (`K = 2, Nt = 2`, `0 < ω 0 1 < 1`) showing the unsquared weighted SINR
denominator varies and turns non-real under phase rotations while `weightedUserSinr` stays fixed. -/
theorem unsquaredWeightedSinrDenom_not_phase_invariant :
    let h : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, Complex.I]]
    let v := h
    let emb : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![1, 0]]
    let ω := semanticInterferenceWeight emb (fun _ _ ↦ true)
    let denom (w : Fin 2 → EuclideanSpace ℂ (Fin 2)) : ℂ :=
      (2 : ℂ) + ∑ m ∈ Finset.univ.erase (0 : Fin 2), (ω 0 m : ℂ) * inner ℂ (h 0) (w m)
    0 < ω 0 1 ∧ ω 0 1 < 1 ∧ denom v = ((2 + ω 0 1 : ℝ) : ℂ) ∧
      denom (fun m ↦ Complex.exp (((![0, Real.pi] m : ℝ) : ℂ) * Complex.I) • v m) =
        ((2 - ω 0 1 : ℝ) : ℂ) ∧
      denom (fun m ↦ Complex.exp (((![0, Real.pi] m : ℝ) : ℂ) * Complex.I) • v m) ≠ denom v ∧
      (denom (fun m ↦ Complex.exp (((![0, Real.pi / 2] m : ℝ) : ℂ) * Complex.I) • v m)).im =
        ω 0 1 ∧ ∀ θ : Fin 2 → ℝ,
        weightedUserSinr h (fun m ↦ Complex.exp ((θ m : ℂ) * Complex.I) • v m) ω 2 0 =
          weightedUserSinr h v ω 2 0 := by
  intro h v emb ω denom
  have her : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have hin : inner ℂ (h 0) (v 1) = 1 := by simp [h, v, inner_lp2]
  have hn0 : 1 < ‖emb 0‖ := by
    have : ‖emb 0‖ ^ 2 = 2 := by simp [emb, norm_sq_lp2]; norm_num
    nlinarith [norm_nonneg (emb 0)]
  have hn1 : ‖emb 1‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simp [emb, norm_sq_lp2])
  have hω : 0 < ω 0 1 ∧ ω 0 1 < 1 := by
    have h1 : inner ℝ (emb 0) (emb 1) = 1 := by simp [emb, inner_lp2]
    simp only [ω, semanticInterferenceWeight_def, ↓reduceIte, cosineSimilarity_def, h1, hn1,
      mul_one]
    exact ⟨by linarith [(div_lt_one (zero_lt_one.trans hn0)).mpr hn0],
      by linarith [div_pos zero_lt_one (zero_lt_one.trans hn0)]⟩
  have hv : denom v = ((2 + ω 0 1 : ℝ) : ℂ) := by simp [denom, her, hin, Complex.ofReal_add]
  have hpi : denom (fun m ↦ Complex.exp (((![0, Real.pi] m : ℝ) : ℂ) * Complex.I) • v m) =
      ((2 - ω 0 1 : ℝ) : ℂ) := by simp [denom, her, hin, sub_eq_add_neg]
  exact ⟨hω.1, hω.2, hv, hpi, fun heq ↦ by rw [hpi, hv] at heq; linarith [Complex.ofReal_inj.mp heq,
    hω.1], by simp [denom, her, inner_smul_right, hin],
    fun θ ↦ weightedUserSinr_phase_rotate h v ω θ 2 0⟩

/-! ### Semantics-Weighted Quadratic Transform Updates and Monotone Ascent -/

/-- Semantics-weighted denominator of user `k`'s quadratic-transform term. -/
noncomputable def weightedTermDenom (h v : Fin K → EuclideanSpace ℂ (Fin Nt))
    (ω : Fin K → Fin K → ℝ) (F G : Fin K → ℝ) (σsq P_T : ℝ) (k : Fin K) : ℝ :=
  F k * ‖inner ℂ (h k) (v k)‖ ^ 2 + G k * (∑ m ∈ Finset.univ.erase k,
    ω k m * ‖inner ℂ (h k) (v m)‖ ^ 2 + (∑ j, ‖v j‖ ^ 2) / P_T * σsq)
theorem weightedTermDenom_def (h v : Fin K → EuclideanSpace ℂ (Fin Nt)) (ω : Fin K → Fin K → ℝ)
    (F G : Fin K → ℝ) (σsq P_T : ℝ) (k : Fin K) : weightedTermDenom h v ω F G σsq P_T k =
      F k * ‖inner ℂ (h k) (v k)‖ ^ 2 + G k * (∑ m ∈ Finset.univ.erase k,
        ω k m * ‖inner ℂ (h k) (v m)‖ ^ 2 + (∑ j, ‖v j‖ ^ 2) / P_T * σsq) := by rfl

/-- Semantics-weighted quadratic-transform surrogate objective maximized over precoders `v`. -/
noncomputable def weightedP5Objective (h : Fin K → EuclideanSpace ℂ (Fin Nt))
    (ω : Fin K → Fin K → ℝ) (E F G : Fin K → ℝ) (σsq P_T : ℝ) (r : Fin K → ℝ)
    (v : Fin K → EuclideanSpace ℂ (Fin Nt)) : ℝ :=
  ∑ k, E k * (2 * r k * (inner ℂ (h k) (v k)).re - r k ^ 2 * weightedTermDenom h v ω F G σsq P_T k)
theorem weightedP5Objective_def (h : Fin K → EuclideanSpace ℂ (Fin Nt)) (ω : Fin K → Fin K → ℝ)
    (E F G : Fin K → ℝ) (σsq P_T : ℝ) (r : Fin K → ℝ) (v : Fin K → EuclideanSpace ℂ (Fin Nt)) :
    weightedP5Objective h ω E F G σsq P_T r v = ∑ k, E k * (2 * r k * (inner ℂ (h k) (v k)).re -
      r k ^ 2 * weightedTermDenom h v ω F G σsq P_T k) := by rfl

/-- Optimal auxiliary scalar `r_k = Re(h_k^H v_k) / weightedTermDenom h v ω F G σsq P_T k`. -/
noncomputable def weightedOptimalAuxVar (h v : Fin K → EuclideanSpace ℂ (Fin Nt))
    (ω : Fin K → Fin K → ℝ) (F G : Fin K → ℝ) (σsq P_T : ℝ) (k : Fin K) : ℝ :=
  (inner ℂ (h k) (v k)).re / weightedTermDenom h v ω F G σsq P_T k
theorem weightedOptimalAuxVar_def (h v : Fin K → EuclideanSpace ℂ (Fin Nt)) (ω : Fin K → Fin K → ℝ)
    (F G : Fin K → ℝ) (σsq P_T : ℝ) : weightedOptimalAuxVar h v ω F G σsq P_T =
      fun k ↦ (inner ℂ (h k) (v k)).re / weightedTermDenom h v ω F G σsq P_T k := by rfl
@[simp] theorem weightedOptimalAuxVar_apply (h v : Fin K → EuclideanSpace ℂ (Fin Nt))
    (ω : Fin K → Fin K → ℝ) (F G : Fin K → ℝ) (σsq P_T : ℝ) (k : Fin K) :
    weightedOptimalAuxVar h v ω F G σsq P_T k =
      (inner ℂ (h k) (v k)).re / weightedTermDenom h v ω F G σsq P_T k := by rfl

/-- Global optimality and strict uniqueness on positive-weight indices of the auxiliary update. -/
theorem weightedP5Objective_le_optimalAuxVar (h v : Fin K → EuclideanSpace ℂ (Fin Nt))
    (ω : Fin K → Fin K → ℝ) {E F G : Fin K → ℝ} {σsq P_T : ℝ} (hE : ∀ k, 0 ≤ E k)
    (hDen : ∀ k, 0 < weightedTermDenom h v ω F G σsq P_T k) (r : Fin K → ℝ) :
    weightedP5Objective h ω E F G σsq P_T r v ≤
        weightedP5Objective h ω E F G σsq P_T (weightedOptimalAuxVar h v ω F G σsq P_T) v ∧
      ((∃ k, 0 < E k ∧ r k ≠ weightedOptimalAuxVar h v ω F G σsq P_T k) ↔
        weightedP5Objective h ω E F G σsq P_T r v <
          weightedP5Objective h ω E F G σsq P_T (weightedOptimalAuxVar h v ω F G σsq P_T) v) := by
  set rOpt := weightedOptimalAuxVar h v ω F G σsq P_T
  have hdiff : weightedP5Objective h ω E F G σsq P_T rOpt v -
      weightedP5Objective h ω E F G σsq P_T r v = ∑ k, E k * weightedTermDenom h v ω F G σsq P_T k *
        (r k - rOpt k) ^ 2 := by
    rw [weightedP5Objective_def, weightedP5Objective_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      dsimp only [rOpt]; rw [weightedOptimalAuxVar_apply]; field_simp [(hDen k).ne']; ring
  have hnn (k) : 0 ≤ E k * weightedTermDenom h v ω F G σsq P_T k * (r k - rOpt k) ^ 2 :=
    mul_nonneg (mul_nonneg (hE k) (hDen k).le) (sq_nonneg _)
  refine ⟨by linarith [Finset.sum_nonneg (s := Finset.univ) fun k _ ↦ hnn k],
    ⟨fun ⟨k₀, hEk₀, hrk₀⟩ ↦ by linarith [Finset.sum_pos' (fun k _ ↦ hnn k) ⟨k₀, Finset.mem_univ k₀,
      mul_pos (mul_pos hEk₀ (hDen k₀)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hrk₀))⟩], fun hlt ↦ ?_⟩⟩
  by_contra! hnot; have hzero : ∑ k, E k * weightedTermDenom h v ω F G σsq P_T k *
      (r k - rOpt k) ^ 2 = 0 := Finset.sum_eq_zero fun k _ ↦ by
    rcases eq_or_lt_of_le (hE k) with h0 | hpos; · simp [← h0]
    · simp [hnot k hpos]
  linarith

/-- Counterexample (`K = 2, Nt = 2`) showing that omitting the square on `‖inner ℂ (h k) (v k)‖`
in the auxiliary denominator yields `2 / 3` instead of `2 / 5` and is strictly suboptimal. -/
theorem unsquaredWeightedAuxVar_strictly_suboptimal :
    let h : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
      ![WithLp.toLp 2 ![2, 1], WithLp.toLp 2 ![1, 2 * Complex.I]]
    let v : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, Complex.I]]
    let emb : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![3, 4], WithLp.toLp 2 ![5, 0]]
    let ω := semanticInterferenceWeight emb (fun _ _ ↦ true)
    let γ₀ := fun k ↦ weightedEquivSinr h v ω 3 10 k
    let E := fun k ↦ mmCoeffE 1 1 1 (γ₀ k); let F := fun k ↦ mmCoeffF 1 1 (γ₀ k)
    let G := fun k ↦ mmCoeffG 1 1 (γ₀ k)
    let rUnsq : Fin 2 → ℝ := fun k ↦ (inner ℂ (h k) (v k)).re / (F k * ‖inner ℂ (h k) (v k)‖ +
      G k * (∑ m ∈ Finset.univ.erase k, ω k m * ‖inner ℂ (h k) (v m)‖ ^ 2 +
        (∑ j, ‖v j‖ ^ 2) / 10 * 3))
    ω 0 1 = 2 / 5 ∧ (∀ k, γ₀ k = 4) ∧ rUnsq 0 = 2 / 3 ∧
      weightedOptimalAuxVar h v ω F G 3 10 0 = 2 / 5 ∧
      weightedP5Objective h ω E F G 3 10 rUnsq v <
        weightedP5Objective h ω E F G 3 10 (weightedOptimalAuxVar h v ω F G 3 10) v := by
  intro h v emb ω γ₀ E F G rUnsq
  have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  have hn (k) : ‖emb k‖ = 5 := (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp (by
    fin_cases k <;> [change ‖WithLp.toLp 2 ![3, 4]‖ ^ 2 = _;
      change ‖WithLp.toLp 2 ![5, 0]‖ ^ 2 = _] <;> rw [norm_sq_lp2] <;> norm_num)
  have hω01 : ω 0 1 = 2 / 5 := by
    dsimp only [ω]; rw [semanticInterferenceWeight_def, ite_eq_left_iff.mpr (by decide),
      cosineSimilarity_def, hn 0, hn 1, show emb 0 = WithLp.toLp 2 ![3, 4] by rfl,
      show emb 1 = WithLp.toLp 2 ![5, 0] by rfl, inner_lp2]; norm_num
  have hω10 : ω 1 0 = 2 / 5 := (semanticInterferenceWeight_symm emb (fun _ _ ↦ rfl) 1 0).trans hω01
  have h00 : inner ℂ (h 0) (v 0) = 2 := by simp [h, v, inner_lp2]
  have h01 : inner ℂ (h 0) (v 1) = Complex.I := by simp [h, v, inner_lp2]
  have h10 : inner ℂ (h 1) (v 0) = 1 := by simp [h, v, inner_lp2]
  have h11 : inner ℂ (h 1) (v 1) = 2 := by simp [h, v, inner_lp2, Complex.ext_iff]
  have hvPow : ∑ j, ‖v j‖ ^ 2 = 2 := by simp [Fin.sum_univ_two, v, norm_sq_lp2]; norm_num
  have hγ (k) : γ₀ k = 4 := by
    fin_cases k <;> [change weightedEquivSinr h v ω 3 10 0 = 4;
      change weightedEquivSinr h v ω 3 10 1 = 4] <;>
    simp [weightedEquivSinr_def, he0, he1, h00, h01, h10, h11, hω01, hω10, hvPow] <;> norm_num
  have hDen (k) : weightedTermDenom h v ω F G 3 10 k = 5 := by
    fin_cases k <;> [change weightedTermDenom h v ω F G 3 10 0 = 5;
      change weightedTermDenom h v ω F G 3 10 1 = 5] <;>
    simp [weightedTermDenom_def, F, G, mmCoeffF_def, mmCoeffG_def, he0, he1, h00, h01, h10, h11,
      hω01, hω10, hvPow] <;> norm_num
  have hrU : rUnsq 0 = 2 / 3 := by
    simp [rUnsq, F, G, mmCoeffF_def, mmCoeffG_def, h00, h01, hω01, hvPow]; norm_num
  have hrO : weightedOptimalAuxVar h v ω F G 3 10 0 = 2 / 5 := by
    rw [weightedOptimalAuxVar_apply, h00, hDen 0]; norm_num
  exact ⟨hω01, hγ, hrU, hrO, ((weightedP5Objective_le_optimalAuxVar h v ω
    (fun k ↦ by simp [E, mmCoeffE_def]) (fun k ↦ by rw [hDen k]; norm_num) rUnsq).2).mp
    ⟨0, by simp [E, mmCoeffE_def], by rw [hrU, hrO]; norm_num⟩⟩

/-- Semantics-weighted Hermitian matrix inverted in the CoMP beamforming update. -/
noncomputable def weightedBeamformingMatrix (h : Fin K → EuclideanSpace ℂ (Fin Nt))
    (ω : Fin K → Fin K → ℝ) (r E F G : Fin K → ℝ) (σsq P_T : ℝ) (k : Fin K) :
    Matrix (Fin Nt) (Fin Nt) ℂ :=
  (r k ^ 2 * E k * F k) • Matrix.vecMulVec (h k).ofLp (star (h k).ofLp) +
    ∑ m ∈ Finset.univ.erase k,
      (r m ^ 2 * ω m k * E m * G m) • Matrix.vecMulVec (h m).ofLp (star (h m).ofLp) +
    ((∑ j, r j ^ 2 * E j * G j) * (σsq / P_T)) • (1 : Matrix (Fin Nt) (Fin Nt) ℂ)
theorem weightedBeamformingMatrix_def (h : Fin K → EuclideanSpace ℂ (Fin Nt))
    (ω : Fin K → Fin K → ℝ) (r E F G : Fin K → ℝ) (σsq P_T : ℝ) (k : Fin K) :
    weightedBeamformingMatrix h ω r E F G σsq P_T k =
      (r k ^ 2 * E k * F k) • Matrix.vecMulVec (h k).ofLp (star (h k).ofLp) +
        ∑ m ∈ Finset.univ.erase k,
          (r m ^ 2 * ω m k * E m * G m) • Matrix.vecMulVec (h m).ofLp (star (h m).ofLp) +
        ((∑ j, r j ^ 2 * E j * G j) * (σsq / P_T)) • (1 : Matrix (Fin Nt) (Fin Nt) ℂ) := by rfl

/-- Positive definiteness of `weightedBeamformingMatrix` under nonnegative weights `0 ≤ ω m k`. -/
theorem weightedBeamformingMatrix_posDef (h : Fin K → EuclideanSpace ℂ (Fin Nt))
    {ω : Fin K → Fin K → ℝ} {r E F G : Fin K → ℝ} {σsq P_T : ℝ} (k : Fin K) (hP : 0 < P_T)
    (hσ : 0 < σsq) (hω : ∀ m, 0 ≤ ω m k) (hE : ∀ j, 0 < E j) (hF : ∀ j, 0 ≤ F j)
    (hG : ∀ j, 0 < G j) (hr : ∃ j, r j ≠ 0) :
    (weightedBeamformingMatrix h ω r E F G σsq P_T k).PosDef := by
  rw [weightedBeamformingMatrix_def]; rcases hr with ⟨j₀, hj₀⟩
  exact Matrix.PosDef.posSemidef_add (((Matrix.posSemidef_vecMulVec_self_star (h k).ofLp).smul
    (mul_nonneg (mul_nonneg (sq_nonneg (r k)) (hE k).le) (hF k))).add
    (Matrix.posSemidef_sum (Finset.univ.erase k) fun m _ ↦
      (Matrix.posSemidef_vecMulVec_self_star (h m).ofLp).smul
        (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg (r m)) (hω m)) (hE m).le) (hG m).le)))
    (Matrix.PosDef.one.smul (mul_pos (Finset.sum_pos' (fun j _ ↦ mul_nonneg (mul_nonneg
      (sq_nonneg _) (hE j).le) (hG j).le) ⟨j₀, Finset.mem_univ j₀, mul_pos (mul_pos
      (sq_pos_of_ne_zero hj₀) (hE j₀)) (hG j₀)⟩) (div_pos hσ hP)))

/-- Nonsingularity (`IsUnit`) of `weightedBeamformingMatrix`. -/
theorem weightedBeamformingMatrix_isUnit (h : Fin K → EuclideanSpace ℂ (Fin Nt))
    {ω : Fin K → Fin K → ℝ} {r E F G : Fin K → ℝ} {σsq P_T : ℝ} (k : Fin K) (hP : 0 < P_T)
    (hσ : 0 < σsq) (hω : ∀ m, 0 ≤ ω m k) (hE : ∀ j, 0 < E j) (hF : ∀ j, 0 ≤ F j)
    (hG : ∀ j, 0 < G j) (hr : ∃ j, r j ≠ 0) :
    IsUnit (weightedBeamformingMatrix h ω r E F G σsq P_T k) :=
  (weightedBeamformingMatrix_posDef h k hP hσ hω hE hF hG hr).isUnit

/-- Closed-form CoMP precoding vector update `vBar_k = r_k E_k M_k⁻¹ h_k`. -/
noncomputable def weightedBeamformingUpdate (h : Fin K → EuclideanSpace ℂ (Fin Nt))
    (ω : Fin K → Fin K → ℝ) (r E F G : Fin K → ℝ) (σsq P_T : ℝ) (k : Fin K) :
    EuclideanSpace ℂ (Fin Nt) := (r k * E k : ℂ) • (EuclideanSpace.equiv (Fin Nt) ℂ).symm
  ((weightedBeamformingMatrix h ω r E F G σsq P_T k)⁻¹ *ᵥ (h k).ofLp)
@[simp] theorem weightedBeamformingUpdate_apply (h : Fin K → EuclideanSpace ℂ (Fin Nt))
    (ω : Fin K → Fin K → ℝ) (r E F G : Fin K → ℝ) (σsq P_T : ℝ) (k : Fin K) :
    weightedBeamformingUpdate h ω r E F G σsq P_T k = (r k * E k : ℂ) •
      (EuclideanSpace.equiv (Fin Nt) ℂ).symm
        ((weightedBeamformingMatrix h ω r E F G σsq P_T k)⁻¹ *ᵥ (h k).ofLp) := by rfl
theorem weightedBeamformingUpdate_def (h : Fin K → EuclideanSpace ℂ (Fin Nt))
    (ω : Fin K → Fin K → ℝ) (r E F G : Fin K → ℝ) (σsq P_T : ℝ) :
    weightedBeamformingUpdate h ω r E F G σsq P_T = fun k ↦ (r k * E k : ℂ) •
      (EuclideanSpace.equiv (Fin Nt) ℂ).symm
        ((weightedBeamformingMatrix h ω r E F G σsq P_T k)⁻¹ *ᵥ (h k).ofLp) := by rfl

private lemma weightedBeamformingUpdate_ne_zero (h : Fin K → EuclideanSpace ℂ (Fin Nt))
    {ω : Fin K → Fin K → ℝ} {r E F G : Fin K → ℝ} {σsq P_T : ℝ} {k : Fin K}
    (hPD : (weightedBeamformingMatrix h ω r E F G σsq P_T k).PosDef)
    (hrE : r k * E k ≠ 0) (hh : h k ≠ 0) :
    weightedBeamformingUpdate h ω r E F G σsq P_T k ≠ 0 := fun hz ↦ hh <| by
  rw [weightedBeamformingUpdate_apply, smul_eq_zero] at hz
  have hinv := (EuclideanSpace.equiv (Fin Nt) ℂ).symm.map_eq_zero_iff.mp
    (hz.resolve_left (by exact_mod_cast hrE))
  apply WithLp.ofLp_injective 2
  calc (h k).ofLp = weightedBeamformingMatrix h ω r E F G σsq P_T k *ᵥ
        ((weightedBeamformingMatrix h ω r E F G σsq P_T k)⁻¹ *ᵥ (h k).ofLp) := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
          ((Matrix.isUnit_iff_isUnit_det _).mp hPD.isUnit), Matrix.one_mulVec]
    _ = 0 := by rw [hinv, Matrix.mulVec_zero]

private lemma weightedP5Objective_eq_quad_sum (h : Fin K → EuclideanSpace ℂ (Fin Nt))
    (ω : Fin K → Fin K → ℝ) (r E F G : Fin K → ℝ) (σsq P_T : ℝ)
    (v : Fin K → EuclideanSpace ℂ (Fin Nt)) : weightedP5Objective h ω E F G σsq P_T r v =
      ∑ k, (2 * (star (v k).ofLp ⬝ᵥ ((r k * E k : ℂ) • (h k).ofLp)).re - (star (v k).ofLp ⬝ᵥ
        (weightedBeamformingMatrix h ω r E F G σsq P_T k *ᵥ (v k).ofLp)).re) := by
  set qT := fun k m ↦ r k ^ 2 * ω k m * E k * G k * ‖inner ℂ (h k) (v m)‖ ^ 2
  have hin (u x : EuclideanSpace ℂ (Fin Nt)) : star u.ofLp ⬝ᵥ x.ofLp = inner ℂ u x := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hv1 (u x : EuclideanSpace ℂ (Fin Nt)) :
      (star x.ofLp ⬝ᵥ (Matrix.vecMulVec u.ofLp (star u.ofLp) *ᵥ x.ofLp)).re =
        ‖inner ℂ u x‖ ^ 2 := by
    have hmv : Matrix.vecMulVec u.ofLp (star u.ofLp) *ᵥ x.ofLp = (inner ℂ u x) • u.ofLp := by
      rw [← hin]; ext i; simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct,
        Pi.smul_apply, smul_eq_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmv, dotProduct_smul, smul_eq_mul, Matrix.star_dotProduct, hin, Complex.star_def,
      Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have h1 (x : EuclideanSpace ℂ (Fin Nt)) :
      (star x.ofLp ⬝ᵥ ((1 : Matrix (Fin Nt) (Fin Nt) ℂ) *ᵥ x.ofLp)).re = ‖x‖ ^ 2 := by
    rw [Matrix.one_mulVec, hin, inner_self_eq_norm_sq_to_K]; norm_cast
  have hlin (k) : E k * (2 * r k * (inner ℂ (h k) (v k)).re) =
      2 * (star (v k).ofLp ⬝ᵥ ((r k * E k : ℂ) • (h k).ofLp)).re := by
    rw [dotProduct_smul, smul_eq_mul, Matrix.star_dotProduct, hin, ← Complex.ofReal_mul,
      Complex.re_ofReal_mul, Complex.star_def, Complex.conj_re]; ring
  have hquad (k) : (star (v k).ofLp ⬝ᵥ (weightedBeamformingMatrix h ω r E F G σsq P_T k *ᵥ
      (v k).ofLp)).re = r k ^ 2 * E k * F k * ‖inner ℂ (h k) (v k)‖ ^ 2 +
      (∑ m ∈ Finset.univ.erase k, qT m k) +
      (∑ j, r j ^ 2 * E j * G j) * (σsq / P_T) * ‖v k‖ ^ 2 := by
    simp only [weightedBeamformingMatrix_def, Matrix.add_mulVec, Matrix.sum_mulVec,
      Matrix.smul_mulVec, dotProduct_add, dotProduct_sum, dotProduct_smul, Complex.add_re,
      Complex.re_sum, Complex.real_smul, Complex.re_ofReal_mul, hv1, h1]; rfl
  have hinterf : ∑ k, E k * (r k ^ 2 * (G k * ∑ m ∈ Finset.univ.erase k,
      ω k m * ‖inner ℂ (h k) (v m)‖ ^ 2)) = ∑ k, ∑ m ∈ Finset.univ.erase k, qT m k := by
    have her (k) (g : Fin K → ℝ) : ∑ m ∈ Finset.univ.erase k, g m =
        ∑ m, if m ≠ k then g m else 0 := by rw [← Finset.sum_filter]; congr 1; ext m; simp
    simp_rw [Finset.mul_sum, show ∀ k m, E k * (r k ^ 2 * (G k * (ω k m *
      ‖inner ℂ (h k) (v m)‖ ^ 2))) = qT k m from fun _ _ ↦ by dsimp only [qT]; ring, her]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp_rw [ne_comm]
  have hnoise : ∑ k, E k * (r k ^ 2 * (G k * ((∑ j, ‖v j‖ ^ 2) / P_T * σsq))) =
      ∑ k, (∑ j, r j ^ 2 * E j * G j) * (σsq / P_T) * ‖v k‖ ^ 2 := by
    rw [show ∑ k, E k * (r k ^ 2 * (G k * ((∑ j, ‖v j‖ ^ 2) / P_T * σsq))) =
      (∑ k, r k ^ 2 * E k * G k) * ((σsq / P_T) * ∑ j, ‖v j‖ ^ 2) by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring, ← mul_assoc, Finset.mul_sum]
  simp_rw [weightedP5Objective_def, weightedTermDenom_def, mul_sub, hlin, hquad,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [← hinterf, ← hnoise]; congr 1; simp_rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Global optimality and strict uniqueness of `weightedBeamformingUpdate`. -/
theorem weightedP5Objective_le_update (h : Fin K → EuclideanSpace ℂ (Fin Nt))
    {ω : Fin K → Fin K → ℝ} {r E F G : Fin K → ℝ} {σsq P_T : ℝ} (hP : 0 < P_T) (hσ : 0 < σsq)
    (hω : ∀ m k, 0 ≤ ω m k) (hE : ∀ j, 0 < E j) (hF : ∀ j, 0 ≤ F j) (hG : ∀ j, 0 < G j)
    (hr : ∃ j, r j ≠ 0) (v : Fin K → EuclideanSpace ℂ (Fin Nt)) :
    weightedP5Objective h ω E F G σsq P_T r v ≤
        weightedP5Objective h ω E F G σsq P_T r (weightedBeamformingUpdate h ω r E F G σsq P_T) ∧
      (weightedP5Objective h ω E F G σsq P_T r v = weightedP5Objective h ω E F G σsq P_T r
          (weightedBeamformingUpdate h ω r E F G σsq P_T) ↔
        v = weightedBeamformingUpdate h ω r E F G σsq P_T) := by
  set vOpt := weightedBeamformingUpdate h ω r E F G σsq P_T
  set A := weightedBeamformingMatrix h ω r E F G σsq P_T
  set d : Fin K → Fin Nt → ℂ := fun k ↦ (v k).ofLp - (vOpt k).ofLp
  have hA (k) := weightedBeamformingMatrix_posDef h k hP hσ (fun m ↦ hω m k) hE hF hG hr
  have hAx₀ (k) : A k *ᵥ (vOpt k).ofLp = (r k * E k : ℂ) • (h k).ofLp := by
    rw [show (vOpt k).ofLp = (A k)⁻¹ *ᵥ ((r k * E k : ℂ) • (h k).ofLp) by
      dsimp only [vOpt, A]; rw [weightedBeamformingUpdate_apply, WithLp.ofLp_smul,
        Matrix.mulVec_smul]; rfl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (hA k).isUnit), Matrix.one_mulVec]
  have hdiff : weightedP5Objective h ω E F G σsq P_T r vOpt -
      weightedP5Objective h ω E F G σsq P_T r v = ∑ k, (star (d k) ⬝ᵥ (A k *ᵥ d k)).re := by
    rw [weightedP5Objective_eq_quad_sum h ω r E F G σsq P_T vOpt,
      weightedP5Objective_eq_quad_sum h ω r E F G σsq P_T v, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcross : (star (vOpt k).ofLp ⬝ᵥ (A k *ᵥ (v k).ofLp)).re =
        (star (v k).ofLp ⬝ᵥ ((r k * E k : ℂ) • (h k).ofLp)).re := by
      rw [Matrix.star_dotProduct, Complex.star_def, Complex.conj_re, Matrix.star_mulVec,
        (hA k).isHermitian.eq, ← Matrix.dotProduct_mulVec, hAx₀]
    dsimp only [d]; rw [Matrix.mulVec_sub, dotProduct_sub, star_sub, sub_dotProduct,
      sub_dotProduct, Complex.sub_re, Complex.sub_re, Complex.sub_re, hAx₀, hcross]; ring
  have hnn (k) : 0 ≤ (star (d k) ⬝ᵥ (A k *ᵥ d k)).re :=
    (Complex.nonneg_iff.mp ((hA k).posSemidef.dotProduct_mulVec_nonneg _)).1
  refine ⟨by linarith [Finset.sum_nonneg (s := Finset.univ) fun k _ ↦ hnn k],
    ⟨fun heq ↦ ?_, fun hveq ↦ by rw [hveq]⟩⟩
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnn k).mp (by linarith)
  funext k; by_contra hne; exact ((Complex.pos_iff.mp ((hA k).dotProduct_mulVec_pos
    (sub_ne_zero.mpr fun hEq ↦ hne (WithLp.ofLp_injective 2 hEq)))).1).ne'
    (hall k (Finset.mem_univ k))

/-- One full iteration of phase-aligned MM-QT beamforming monotonically increases summed
`logisticUtility` and yields a power-budget-saturating precoder under phase rotations. -/
theorem weighted_mm_qt_step_monotone {a b c e σsq P_T : ℝ} (hK : 0 < K)
    (h v : Fin K → EuclideanSpace ℂ (Fin Nt)) (ω : Fin K → Fin K → ℝ) (θ : Fin K → ℝ)
    (hb : 0 < b) (hc : 0 < c) (he : 0 < e) (hP : 0 < P_T) (hσ : 0 < σsq)
    (hω : ∀ k m, 0 ≤ ω k m) (hv_pos : ∀ k, 0 < weightedEquivSinr h v ω σsq P_T k)
    (hden : ∀ k, 1 < e → 0 < c * (1 - e) * (weightedEquivSinr h v ω σsq P_T k) ^ e + 1) :
    let γ₀ := fun k ↦ weightedEquivSinr h v ω σsq P_T k
    let E := fun k ↦ mmCoeffE b c e (γ₀ k); let F := fun k ↦ mmCoeffF c e (γ₀ k)
    let G := fun k ↦ mmCoeffG c e (γ₀ k)
    let vAligned : Fin K → EuclideanSpace ℂ (Fin Nt) := fun k ↦
      Complex.exp ((-(Complex.arg (inner ℂ (h k) (v k)) : ℂ)) * Complex.I) • v k
    let r := weightedOptimalAuxVar h vAligned ω F G σsq P_T
    let vNext := weightedBeamformingUpdate h ω r E F G σsq P_T
    let vStar := fun k ↦ Complex.exp ((θ k : ℂ) * Complex.I) • normalizePower P_T vNext k
    ∑ k, ‖vStar k‖ ^ 2 = P_T ∧
      ∑ k, logisticUtility a b c e (weightedEquivSinr h v ω σsq P_T k) ≤
        ∑ k, logisticUtility a b c e (weightedEquivSinr h vNext ω σsq P_T k) ∧
      ∑ k, logisticUtility a b c e (weightedEquivSinr h v ω σsq P_T k) ≤
        ∑ k, logisticUtility a b c e (weightedUserSinr h vStar ω σsq k) := by
  intro γ₀ E F G vAligned r vNext vStar
  set D := fun k ↦ mmCoeffD a b c e (γ₀ k)
  have hC (k) := mmCoeff_pos hb hc he (hv_pos k) (hden k)
  let k₀ : Fin K := ⟨0, hK⟩
  have hv_pow : 0 < ∑ j, ‖v j‖ ^ 2 := lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr fun hz ↦
    by have := hv_pos k₀; simp [weightedEquivSinr_def, hz] at this))
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖v j‖) (Finset.mem_univ k₀))
  have hB (w : Fin K → EuclideanSpace ℂ (Fin Nt)) (hw : 0 < ∑ j, ‖w j‖ ^ 2) (k) :
      0 < (∑ j, ‖w j‖ ^ 2) / P_T * σsq + ∑ m ∈ Finset.univ.erase k,
        ω k m * ‖inner ℂ (h k) (w m)‖ ^ 2 := add_pos_of_pos_of_nonneg
    (mul_pos (div_pos hw hP) hσ) (Finset.sum_nonneg fun m _ ↦ mul_nonneg (hω k m) (sq_nonneg _))
  have hDen_pos (w : Fin K → EuclideanSpace ℂ (Fin Nt)) (hw : 0 < ∑ j, ‖w j‖ ^ 2) (k) :
      0 < weightedTermDenom h w ω F G σsq P_T k := by
    rw [weightedTermDenom_def, add_comm (∑ m ∈ Finset.univ.erase k, _)]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (hC k).2.1 (sq_nonneg _))
      (mul_pos (hC k).2.2 (hB w hw k))
  have hIn (k m) : ‖inner ℂ (h k) (vAligned m)‖ = ‖inner ℂ (h k) (v m)‖ := by
    simp [vAligned, inner_smul_right, ← Complex.ofReal_neg]
  have hSq : ∑ j, ‖vAligned j‖ ^ 2 = ∑ j, ‖v j‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by simp [vAligned, norm_smul, ← Complex.ofReal_neg]
  have hDenEq (k) : weightedTermDenom h vAligned ω F G σsq P_T k =
      weightedTermDenom h v ω F G σsq P_T k := by simp_rw [weightedTermDenom_def, hIn, hSq]
  have hAl (k) : inner ℂ (h k) (vAligned k) = (‖inner ℂ (h k) (v k)‖ : ℂ) := by
    dsimp only [vAligned]; rw [inner_smul_right]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (inner ℂ (h k) (v k))]
    rw [← mul_assoc, mul_comm (Complex.exp _) _, mul_assoc, ← Complex.exp_add]; simp
  have hr_pos (k) : 0 < r k := div_pos (by
    rw [hAl k, Complex.ofReal_re]; by_contra! hle
    have := hv_pos k; simp [weightedEquivSinr_def, le_antisymm hle (norm_nonneg _)] at this)
    (hDenEq k ▸ hDen_pos v hv_pow k)
  have hr_ex : ∃ j, r j ≠ 0 := ⟨k₀, (hr_pos k₀).ne'⟩
  have hvNext_pow : 0 < ∑ j, ‖vNext j‖ ^ 2 := lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr
    (weightedBeamformingUpdate_ne_zero h (weightedBeamformingMatrix_posDef h k₀ hP hσ
      (fun m ↦ hω m k₀) (fun j ↦ (hC j).1) (fun j ↦ (hC j).2.1) (fun j ↦ (hC j).2.2) hr_ex)
      (mul_pos (hr_pos k₀) (hC k₀).1).ne' fun hz ↦ by
        have := hv_pos k₀; simp [weightedEquivSinr_def, hz] at this)))
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖vNext j‖) (Finset.mem_univ k₀))
  have hsurr_eq (w : Fin K → EuclideanSpace ℂ (Fin Nt)) (hw : 0 < ∑ j, ‖w j‖ ^ 2) (k) :
      D k + E k * (‖inner ℂ (h k) (w k)‖ ^ 2 / weightedTermDenom h w ω F G σsq P_T k) =
        mmSurrogate a b c e (γ₀ k) (weightedEquivSinr h w ω σsq P_T k) := by
    dsimp only [D, E, F, G]; rw [weightedEquivSinr_def, mmSurrogate_div (hB w hw k).ne',
      weightedTermDenom_def, add_comm (∑ m ∈ Finset.univ.erase k, _), ← mul_div_assoc]
  have hmono : ∑ k, logisticUtility a b c e (γ₀ k) ≤
      ∑ k, logisticUtility a b c e (weightedEquivSinr h vNext ω σsq P_T k) := calc
    ∑ k, logisticUtility a b c e (γ₀ k) =
        ∑ k, D k + weightedP5Objective h ω E F G σsq P_T r vAligned := by
      rw [Finset.sum_congr rfl fun k _ ↦ by
          rw [← mmSurrogate_self (hv_pos k) (add_pos hc (Real.rpow_pos_of_pos (hv_pos k) _)).ne'
            (fun h1e ↦ (hden k h1e).ne'), ← hsurr_eq v hv_pow k], Finset.sum_add_distrib]
      congr 1; refine (Finset.sum_congr rfl fun k _ ↦ ?_).symm; dsimp only [r]
      rw [weightedOptimalAuxVar_apply, complexQuadraticTransform_eq_opt
        (by rw [hAl k, Complex.ofReal_im]) (hDenEq k ▸ hDen_pos v hv_pow k), hIn, hDenEq]
    _ ≤ ∑ k, D k + weightedP5Objective h ω E F G σsq P_T r vNext := add_le_add_right
        (weightedP5Objective_le_update h hP hσ hω (fun j ↦ (hC j).1) (fun j ↦ (hC j).2.1)
          (fun j ↦ (hC j).2.2) hr_ex vAligned).1 _
    _ ≤ ∑ k, mmSurrogate a b c e (γ₀ k) (weightedEquivSinr h vNext ω σsq P_T k) := by
      rw [weightedP5Objective_def, ← Finset.sum_congr rfl fun k _ ↦ hsurr_eq vNext hvNext_pow k,
        Finset.sum_add_distrib]
      exact add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
        (complexQuadraticTransform_le (z := inner ℂ (h k) (vNext k))
          (hDen_pos vNext hvNext_pow k) (r k)) (hC k).1.le)
    _ ≤ ∑ k, logisticUtility a b c e (weightedEquivSinr h vNext ω σsq P_T k) :=
      Finset.sum_le_sum fun k _ ↦ mmSurrogate_le_logisticUtility hb.le hc he (hv_pos k)
        (by rw [weightedEquivSinr_def]; exact div_nonneg (sq_nonneg _) (hB vNext hvNext_pow k).le)
        (hden k)
  refine ⟨by dsimp only [vStar]; rw [sum_norm_sq_phase_rotate,
    sum_norm_sq_normalizePower hP.le hvNext_pow], hmono, ?_⟩
  rwa [show ∑ k, logisticUtility a b c e (weightedUserSinr h vStar ω σsq k) =
    ∑ k, logisticUtility a b c e (weightedEquivSinr h vNext ω σsq P_T k) from
    Finset.sum_congr rfl fun k _ ↦ by dsimp only [vStar]; rw [weightedUserSinr_phase_rotate,
      weightedUserSinr_normalizePower h ω σsq hP hvNext_pow k]]

/-- Non-vacuous complex two-user witness (`K = 2, Nt = 2, d = 2`) jointly instantiating
`semanticInterferenceWeight_bounds`, `weightedBeamformingMatrix_posDef`, and update optimality. -/
theorem exists_weighted_beamforming_witness :
    let h : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, Complex.I]]
    let emb : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![1, 0]]
    let ω := semanticInterferenceWeight emb (fun _ _ ↦ true)
    let r : Fin 2 → ℝ := fun _ ↦ 1; let ones : Fin 2 → ℝ := fun _ ↦ 1
    (∀ i j, 0 ≤ ω i j ∧ ω i j ≤ 2) ∧ ω 0 1 < 1 ∧
      (∀ k, (weightedBeamformingMatrix h ω r ones ones ones 1 1 k).PosDef) ∧
      weightedBeamformingUpdate h ω r ones ones ones 1 1 0 ≠ 0 ∧
      ∀ v, weightedP5Objective h ω ones ones ones 1 1 r v ≤
        weightedP5Objective h ω ones ones ones 1 1 r
          (weightedBeamformingUpdate h ω r ones ones ones 1 1) := by
  intro h emb ω r ones
  have hω_pos := fun i j ↦ semanticInterferenceWeight_bounds emb (fun _ _ ↦ true) i j
  have hcos : 0 < cosineSimilarity (emb 0) (emb 1) := by
    have hnorm (k) : 0 < ‖emb k‖ := norm_pos_iff.mpr fun hz ↦ by
      have h0 := congrFun (congrArg WithLp.ofLp hz) 0; fin_cases k <;> norm_num [emb] at h0
    rw [cosineSimilarity_def, show inner ℝ (emb 0) (emb 1) = 1 by simp [emb, inner_lp2]]
    exact div_pos zero_lt_one (mul_pos (hnorm 0) (hnorm 1))
  have hPD (k) : (weightedBeamformingMatrix h ω r ones ones ones 1 1 k).PosDef :=
    weightedBeamformingMatrix_posDef h k zero_lt_one zero_lt_one (fun m ↦ (hω_pos m k).1)
      (fun _ ↦ zero_lt_one) (fun _ ↦ zero_le_one) (fun _ ↦ zero_lt_one) ⟨0, one_ne_zero⟩
  exact ⟨hω_pos, by simp only [ω, semanticInterferenceWeight_def, ↓reduceIte]; linarith, hPD,
    weightedBeamformingUpdate_ne_zero h (hPD 0) (by simp [r, ones]) fun hz ↦ by
      have h00 := congrFun (congrArg WithLp.ofLp hz) 0; norm_num [h] at h00,
    fun v ↦ (weightedP5Objective_le_update h zero_lt_one zero_lt_one (fun m k ↦ (hω_pos m k).1)
      (fun _ ↦ zero_lt_one) (fun _ ↦ zero_le_one) (fun _ ↦ zero_lt_one) ⟨0, one_ne_zero⟩ v).1⟩

/-! ### Two-User CoMP Phase Alignment, Signal Recovery, and Three-User Obstruction -/

/-- Two-by-two receiver-compensated cooperative channel-precoding gain matrix for `(i, j)`. -/
noncomputable def compPairGainMatrix (h_i h_j v_i v_j : EuclideanSpace ℂ (Fin Nt))
    (ψ_i ψ_j : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of
  ![![Complex.exp ((ψ_i : ℂ) * Complex.I) * inner ℂ h_i v_i,
      Complex.exp ((ψ_i : ℂ) * Complex.I) * inner ℂ h_i v_j],
    ![Complex.exp ((ψ_j : ℂ) * Complex.I) * inner ℂ h_j v_i,
      Complex.exp ((ψ_j : ℂ) * Complex.I) * inner ℂ h_j v_j]]
theorem compPairGainMatrix_def (h_i h_j v_i v_j : EuclideanSpace ℂ (Fin Nt)) (ψ_i ψ_j : ℝ) :
    compPairGainMatrix h_i h_j v_i v_j ψ_i ψ_j = Matrix.of
      ![![Complex.exp ((ψ_i : ℂ) * Complex.I) * inner ℂ h_i v_i,
          Complex.exp ((ψ_i : ℂ) * Complex.I) * inner ℂ h_i v_j],
        ![Complex.exp ((ψ_j : ℂ) * Complex.I) * inner ℂ h_j v_i,
          Complex.exp ((ψ_j : ℂ) * Complex.I) * inner ℂ h_j v_j]] := by rfl
section
variable (h_i h_j v_i v_j : EuclideanSpace ℂ (Fin Nt)) (ψ_i ψ_j : ℝ)
@[simp] theorem compPairGainMatrix_apply_zero_zero :
    compPairGainMatrix h_i h_j v_i v_j ψ_i ψ_j 0 0 =
      Complex.exp ((ψ_i : ℂ) * Complex.I) * inner ℂ h_i v_i := by rfl
@[simp] theorem compPairGainMatrix_apply_zero_one :
    compPairGainMatrix h_i h_j v_i v_j ψ_i ψ_j 0 1 =
      Complex.exp ((ψ_i : ℂ) * Complex.I) * inner ℂ h_i v_j := by rfl
@[simp] theorem compPairGainMatrix_apply_one_zero :
    compPairGainMatrix h_i h_j v_i v_j ψ_i ψ_j 1 0 =
      Complex.exp ((ψ_j : ℂ) * Complex.I) * inner ℂ h_j v_i := by rfl
@[simp] theorem compPairGainMatrix_apply_one_one :
    compPairGainMatrix h_i h_j v_i v_j ψ_i ψ_j 1 1 =
      Complex.exp ((ψ_j : ℂ) * Complex.I) * inner ℂ h_j v_j := by rfl
end

/-- Two-user CoMP phase alignment via precoder rotation `exp(φ_ji * I)` and receiver phase. -/
theorem comp_two_user_phase_alignment (h vBar : Fin K → EuclideanSpace ℂ (Fin Nt))
    {i j : Fin K} {φ_ij φ_ji : ℝ}
    (h_ii : inner ℂ (h i) (vBar i) = (‖inner ℂ (h i) (vBar i)‖ : ℂ))
    (h_jj : inner ℂ (h j) (vBar j) = (‖inner ℂ (h j) (vBar j)‖ : ℂ))
    (h_ij : inner ℂ (h i) (vBar j) =
      (‖inner ℂ (h i) (vBar j)‖ : ℂ) * Complex.exp ((φ_ij : ℂ) * Complex.I))
    (h_ji : inner ℂ (h j) (vBar i) =
      (‖inner ℂ (h j) (vBar i)‖ : ℂ) * Complex.exp ((φ_ji : ℂ) * Complex.I))
    (hφ : φ_ij + φ_ji = 0) :
    let v_i := vBar i; let v_j := Complex.exp ((φ_ji : ℂ) * Complex.I) • vBar j
    let ψ_i : ℝ := 0; let ψ_j : ℝ := φ_ij
    Complex.exp ((ψ_i : ℂ) * Complex.I) * inner ℂ (h i) v_i = (‖inner ℂ (h i) (vBar i)‖ : ℂ) ∧
      Complex.exp ((ψ_i : ℂ) * Complex.I) * inner ℂ (h i) v_j = (‖inner ℂ (h i) (vBar j)‖ : ℂ) ∧
      Complex.exp ((ψ_j : ℂ) * Complex.I) * inner ℂ (h j) v_i = (‖inner ℂ (h j) (vBar i)‖ : ℂ) ∧
      Complex.exp ((ψ_j : ℂ) * Complex.I) * inner ℂ (h j) v_j =
        (‖inner ℂ (h j) (vBar j)‖ : ℂ) := by
  have hexp : Complex.exp ((φ_ij : ℂ) * Complex.I) *
      Complex.exp ((φ_ji : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, show (φ_ij : ℂ) * Complex.I + (φ_ji : ℂ) * Complex.I =
      ((φ_ij + φ_ji : ℝ) : ℂ) * Complex.I by push_cast; ring, hφ]; simp
  refine ⟨by conv_lhs => rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, h_ii],
    by (conv_lhs => rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
        inner_smul_right, h_ij])
       linear_combination (‖inner ℂ (h i) (vBar j)‖ : ℂ) * hexp,
    by (conv_lhs => rw [h_ji]); linear_combination (‖inner ℂ (h j) (vBar i)‖ : ℂ) * hexp,
    by (conv_lhs => rw [inner_smul_right, h_jj])
       linear_combination (‖inner ℂ (h j) (vBar j)‖ : ℂ) * hexp⟩

/-- Matrix reformulation of two-user CoMP phase alignment on `compPairGainMatrix`. -/
theorem compPairGainMatrix_phase_aligned (h vBar : Fin K → EuclideanSpace ℂ (Fin Nt))
    {i j : Fin K} {φ_ij φ_ji : ℝ}
    (h_ii : inner ℂ (h i) (vBar i) = (‖inner ℂ (h i) (vBar i)‖ : ℂ))
    (h_jj : inner ℂ (h j) (vBar j) = (‖inner ℂ (h j) (vBar j)‖ : ℂ))
    (h_ij : inner ℂ (h i) (vBar j) =
      (‖inner ℂ (h i) (vBar j)‖ : ℂ) * Complex.exp ((φ_ij : ℂ) * Complex.I))
    (h_ji : inner ℂ (h j) (vBar i) =
      (‖inner ℂ (h j) (vBar i)‖ : ℂ) * Complex.exp ((φ_ji : ℂ) * Complex.I))
    (hφ : φ_ij + φ_ji = 0) :
    compPairGainMatrix (h i) (h j) (vBar i)
        (Complex.exp ((φ_ji : ℂ) * Complex.I) • vBar j) 0 φ_ij =
      Matrix.of ![![(‖inner ℂ (h i) (vBar i)‖ : ℂ), (‖inner ℂ (h i) (vBar j)‖ : ℂ)],
                  ![(‖inner ℂ (h j) (vBar i)‖ : ℂ), (‖inner ℂ (h j) (vBar j)‖ : ℂ)]] := by
  obtain ⟨e11, e12, e21, e22⟩ := comp_two_user_phase_alignment h vBar h_ii h_jj h_ij h_ji hφ
  rw [compPairGainMatrix_def, e11, e12, e21, e22]

/-- Direct complex-argument alignment at both cooperative users under two-user precoder rotation
when user `j` has nonzero effective gains. -/
theorem comp_two_user_arg_eq (h vBar : Fin K → EuclideanSpace ℂ (Fin Nt))
    {i j : Fin K} {φ_ij φ_ji : ℝ}
    (h_ii : inner ℂ (h i) (vBar i) = (‖inner ℂ (h i) (vBar i)‖ : ℂ))
    (h_jj : inner ℂ (h j) (vBar j) = (‖inner ℂ (h j) (vBar j)‖ : ℂ))
    (h_ij : inner ℂ (h i) (vBar j) =
      (‖inner ℂ (h i) (vBar j)‖ : ℂ) * Complex.exp ((φ_ij : ℂ) * Complex.I))
    (h_ji : inner ℂ (h j) (vBar i) =
      (‖inner ℂ (h j) (vBar i)‖ : ℂ) * Complex.exp ((φ_ji : ℂ) * Complex.I))
    (hφ : φ_ij + φ_ji = 0)
    (hj_i : inner ℂ (h j) (vBar i) ≠ 0) (hj_j : inner ℂ (h j) (vBar j) ≠ 0) :
    let v_i := vBar i; let v_j := Complex.exp ((φ_ji : ℂ) * Complex.I) • vBar j
    Complex.arg (inner ℂ (h i) v_j) = Complex.arg (inner ℂ (h i) v_i) ∧
      Complex.arg (inner ℂ (h j) v_i) = Complex.arg (inner ℂ (h j) v_j) := by
  obtain ⟨e11, e12, _, _⟩ := comp_two_user_phase_alignment h vBar h_ii h_jj h_ij h_ji hφ
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at e11 e12
  refine ⟨by rw [e12, e11, Complex.arg_ofReal_of_nonneg (norm_nonneg _),
      Complex.arg_ofReal_of_nonneg (norm_nonneg _)], ?_⟩
  conv_lhs => rw [h_ji]
  conv_rhs => rw [inner_smul_right, h_jj, mul_comm]
  rw [Complex.arg_real_mul _ (norm_pos_iff.mpr hj_i),
    Complex.arg_real_mul _ (norm_pos_iff.mpr hj_j)]

/-- Shared-shuffle cooperative inverse symbol recovery: receiver-compensated demapping recovers a
pure real superposition with zero `userRot90Matrix` crosstalk. -/
theorem cooperative_same_shuffle_aligned_recovery {N : ℕ}
    (h vBar : Fin K → EuclideanSpace ℂ (Fin Nt)) {i j : Fin K} {φ_ij φ_ji : ℝ}
    (σ : Equiv.Perm (Fin N ⊕ Fin N)) (f_i f_j : EuclideanSpace ℝ (Fin N ⊕ Fin N))
    (h_ii : inner ℂ (h i) (vBar i) = (‖inner ℂ (h i) (vBar i)‖ : ℂ))
    (h_jj : inner ℂ (h j) (vBar j) = (‖inner ℂ (h j) (vBar j)‖ : ℂ))
    (h_ij : inner ℂ (h i) (vBar j) =
      (‖inner ℂ (h i) (vBar j)‖ : ℂ) * Complex.exp ((φ_ij : ℂ) * Complex.I))
    (h_ji : inner ℂ (h j) (vBar i) =
      (‖inner ℂ (h j) (vBar i)‖ : ℂ) * Complex.exp ((φ_ji : ℂ) * Complex.I))
    (hφ : φ_ij + φ_ji = 0) :
    let v_i := vBar i; let v_j := Complex.exp ((φ_ji : ℂ) * Complex.I) • vBar j
    let ψ_i : ℝ := 0; let ψ_j : ℝ := φ_ij
    symbolUnmap σ (Complex.exp ((ψ_i : ℂ) * Complex.I) •
        (inner ℂ (h i) v_i • symbolMap σ f_i + inner ℂ (h i) v_j • symbolMap σ f_j)) =
      ‖inner ℂ (h i) (vBar i)‖ • f_i + ‖inner ℂ (h i) (vBar j)‖ • f_j ∧
    symbolUnmap σ (Complex.exp ((ψ_j : ℂ) * Complex.I) •
        (inner ℂ (h j) v_i • symbolMap σ f_i + inner ℂ (h j) v_j • symbolMap σ f_j)) =
      ‖inner ℂ (h j) (vBar i)‖ • f_i + ‖inner ℂ (h j) (vBar j)‖ • f_j ∧
    (∀ θ : ℝ, symbolUnmap σ (Complex.exp ((θ : ℂ) * Complex.I) • symbolMap σ f_j) =
      Real.cos θ • f_j + Real.sin θ • (userRot90Matrix σ).toEuclideanLin f_j) ∧
    (∀ θ : ℝ, Real.sin θ ≠ 0 → f_j ≠ 0 →
      Real.sin θ • (userRot90Matrix σ).toEuclideanLin f_j ≠ 0) := by
  obtain ⟨e11, e12, e21, e22⟩ := comp_two_user_phase_alignment h vBar h_ii h_jj h_ij h_ji hφ
  dsimp only at e11 e12 e21 e22 ⊢
  refine ⟨by rw [smul_add, smul_smul, smul_smul, e11, e12, symbolUnmap_add,
        symbolUnmap_ofReal_smul, symbolUnmap_ofReal_smul, symbolUnmap_symbolMap,
        symbolUnmap_symbolMap],
    by rw [smul_add, smul_smul, smul_smul, e21, e22, symbolUnmap_add, symbolUnmap_ofReal_smul,
        symbolUnmap_ofReal_smul, symbolUnmap_symbolMap, symbolUnmap_symbolMap],
    fun θ ↦ by rw [symbolUnmap_cexp_mul, symbolUnmap_symbolMap], fun θ hsin hfj hzero ↦ ?_⟩
  have hmul : (userRot90Matrix σ) *ᵥ f_j.ofLp = 0 :=
    congrArg WithLp.ofLp ((smul_eq_zero.mp hzero).resolve_left hsin)
  exact hfj (WithLp.ofLp_injective 2 (neg_eq_zero.mp (by
    rw [← Matrix.one_mulVec f_j.ofLp, ← Matrix.neg_mulVec, ← userRot90Matrix_mul_self σ,
      ← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_zero])))

private lemma mrt_arg_add_eq_zero (h : Fin K → EuclideanSpace ℂ (Fin Nt)) {i j : Fin K}
    (harg : Complex.arg (inner ℂ (h i) (h j)) ≠ Real.pi) :
    Complex.arg (inner ℂ (h i) (h j)) + Complex.arg (inner ℂ (h j) (h i)) = 0 := by
  rw [← inner_conj_symm (h j) (h i), Complex.arg_conj,
    ite_eq_right_iff.mpr fun hpi ↦ absurd hpi harg, add_neg_cancel]

/-- Non-vacuous complex two-user CoMP witness (`K = 2, Nt = 2`) with `⟪h 0, h 1⟫ = 1 + I`. -/
theorem mrt_two_user_phase_alignment_witness :
    let h : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![1, Complex.I]]
    (inner ℂ (h 0) (h 1)).im = 1 ∧ Complex.arg (inner ℂ (h 0) (h 1)) ≠ 0 ∧
      Complex.arg (inner ℂ (h 0) (h 1)) + Complex.arg (inner ℂ (h 1) (h 0)) = 0 ∧
      compPairGainMatrix (h 0) (h 1) (h 0)
          (Complex.exp ((Complex.arg (inner ℂ (h 1) (h 0)) : ℂ) * Complex.I) • h 1)
          0 (Complex.arg (inner ℂ (h 0) (h 1))) =
        Matrix.of ![![(‖inner ℂ (h 0) (h 0)‖ : ℂ), (‖inner ℂ (h 0) (h 1)‖ : ℂ)],
                    ![(‖inner ℂ (h 1) (h 0)‖ : ℂ), (‖inner ℂ (h 1) (h 1)‖ : ℂ)]] := by
  intro h
  have h01 : (inner ℂ (h 0) (h 1)).im = 1 := by simp [h, inner_lp2]
  have hsum := mrt_arg_add_eq_zero h fun hpi ↦ by linarith [(Complex.arg_eq_pi_iff.mp hpi).2, h01]
  have hdiag (r) : inner ℂ (h r) (h r) = (‖inner ℂ (h r) (h r)‖ : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; simp [norm_pow]
  have hpol (r s) := (Complex.norm_mul_exp_arg_mul_I (inner ℂ (h r) (h s))).symm
  exact ⟨h01, fun hz ↦ by linarith [(Complex.arg_eq_zero_iff.mp hz).2, h01], hsum,
    compPairGainMatrix_phase_aligned h h (hdiag 0) (hdiag 1) (hpol 0 1) (hpol 1 0) hsum⟩

/-- Three-user CoMP phase-alignment obstruction in `EuclideanSpace ℂ (Fin 2)`. -/
theorem not_exists_comp_three_user_phase_alignment :
    let h : Fin 3 → EuclideanSpace ℂ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![1, Complex.I]]
    let vBar := h
    (∀ r : Fin 3, inner ℂ (h r) (vBar r) = (‖inner ℂ (h r) (vBar r)‖ : ℂ) ∧
        0 < ‖inner ℂ (h r) (vBar r)‖) ∧
      (∀ r s : Fin 3,
        Complex.arg (inner ℂ (h r) (vBar s)) + Complex.arg (inner ℂ (h s) (vBar r)) = 0) ∧
      ¬ ∃ (θ ψ : Fin 3 → ℝ), ∀ r s : Fin 3, Complex.exp ((ψ r : ℂ) * Complex.I) *
        inner ℂ (h r) (Complex.exp ((θ s : ℂ) * Complex.I) • vBar s) =
          (‖inner ℂ (h r) (vBar s)‖ : ℂ) := by
  intro h vBar
  have h0 : h 0 = WithLp.toLp 2 ![1, 0] := rfl; have h1 : h 1 = WithLp.toLp 2 ![1, 1] := rfl
  have h2 : h 2 = WithLp.toLp 2 ![1, Complex.I] := rfl
  have hre_pos (r s : Fin 3) : 0 < (inner ℂ (h r) (h s)).re := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    fin_cases r <;> fin_cases s <;> simp [h, Fin.sum_univ_two, dotProduct]
  refine ⟨fun r ↦ ⟨by rw [inner_self_eq_norm_sq_to_K]; simp [norm_pow], norm_pos_iff.mpr fun hz ↦
      by have hr := hre_pos r r; rw [hz] at hr; simp at hr⟩, fun r s ↦ mrt_arg_add_eq_zero h
    fun hpi ↦ by linarith [(Complex.arg_eq_pi_iff.mp hpi).1, hre_pos r s], ?_⟩
  rintro ⟨θ, ψ, H⟩
  have hEq (r s : Fin 3) :
      Complex.exp ((ψ r : ℂ) * Complex.I) * Complex.exp ((θ s : ℂ) * Complex.I) *
        inner ℂ (h r) (h s) = (‖inner ℂ (h r) (h s)‖ : ℂ) := by
    have hrs := H r s; rw [inner_smul_right] at hrs; linear_combination hrs
  have hdiag := congrArg₂ (· * ·) (congrArg₂ (· * ·) (hEq 0 0) (hEq 1 1)) (hEq 2 2)
  have hcyc := congrArg₂ (· * ·) (congrArg₂ (· * ·) (hEq 0 1) (hEq 1 2)) (hEq 2 0)
  rw [show inner ℂ (h 0) (h 0) = 1 by rw [h0, inner_lp2]; norm_num,
    show inner ℂ (h 1) (h 1) = 2 by rw [h1, inner_lp2]; norm_num,
    show inner ℂ (h 2) (h 2) = 2 by rw [h2, inner_lp2]; simp [Complex.conj_I]; norm_num] at hdiag
  rw [show inner ℂ (h 0) (h 1) = 1 by rw [h0, h1, inner_lp2]; norm_num,
    show inner ℂ (h 1) (h 2) = 1 + Complex.I by rw [h1, h2, inner_lp2]; norm_num,
    show inner ℂ (h 2) (h 0) = 1 by rw [h2, h0, inner_lp2]; simp] at hcyc
  have hcomb : (1 + Complex.I : ℂ) = ‖(1 + Complex.I : ℂ)‖ := by
    norm_num at hdiag hcyc; linear_combination hcyc - ((1 + Complex.I) / 4) * hdiag
  have him := congrArg Complex.im hcomb; norm_num at him

end Papers.arxiv_2507_20477
