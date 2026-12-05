module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunmook Choi, Yahya Sattar, Yassir Jedra,
   Maryam Fazel, Sarah Dean, "Explore-then-Commit for Nonstationary Linear Bandits with Latent
   Dynamics", arXiv:2510.16208 (v1), https://arxiv.org/abs/2510.16208. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Martingale.SelfNormalized
public import Papers.arxiv_2510_16208.PersistenceExcitation
public import Papers.arxiv_2510_16208.ProblemFormulation

import PaperLib.Analysis.Matrix.Loewner.Basic

/-!
# Multiplier Process Gram Bounds and Deterministic Self-Normalized Reduction

This module formalizes Claim 3, the inverse-Gram norm comparison, and the deterministic
self-normalized reduction helper lemmas for Section 2.3 of Sunmook Choi, Yahya Sattar,
Yassir Jedra, Maryam Fazel, and Sarah Dean, *Explore-then-Commit for Nonstationary Linear
Bandits with Latent Dynamics* (`arXiv:2510.16208v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_16208.gramUtil_le_smul_one_of_mem_vertexActions`
* `Papers.arxiv_2510_16208.lambdaMax_gramUtil_le_of_mem_vertexActions`
* `Papers.arxiv_2510_16208.det_one_add_gramUtil_le_of_mem_vertexActions`
* `Papers.arxiv_2510_16208.norm_gramUtil_inv_mulVec_le`

## Source correspondence

* `supplement.tex` (`arXiv:2510.16208v1`): Section 2.3, Equation
  `\label{eqn:multiplier-process-bound1}`, and Claim 3.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators Kronecker Matrix Matrix.Norms.L2Operator MatrixOrder NNReal ENNReal

namespace Papers.arxiv_2510_16208

/-! ### 1. Claim 3: Gram Upper Bound, `λ_max`, and Determinant Bound -/

private lemma posSemidef_gramUtil {p : ℕ} (L H : ℕ) (u : ℕ → Fin p → ℝ) :
    (gramUtil L H u).PosSemidef := by
  rw [gramUtil_def]
  exact Finset.sum_induction _ (fun M : Matrix _ _ ℝ ↦ M.PosSemidef)
    (fun _ _ ha hb ↦ Matrix.PosSemidef.add ha hb) Matrix.PosSemidef.zero
    fun t _ ↦ by simpa using Matrix.posSemidef_vecMulVec_self_star (covariateVec L u t)

private lemma dotProduct_gramUtil_mulVec {p : ℕ} (L H : ℕ) (u : ℕ → Fin p → ℝ)
    (x : (Fin L × Fin p) × Fin p → ℝ) :
    dotProduct x ((gramUtil L H u).mulVec x) =
      ∑ t ∈ Finset.Icc (L + 1) H, (dotProduct x (covariateVec L u t)) ^ 2 := by
  rw [gramUtil_def, Matrix.sum_mulVec, dotProduct_sum]
  refine sum_congr rfl fun t _ ↦ ?_
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, mul_sum, sq, sum_mul]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-- Loewner upper bound `Ũ ≤ p^2 L (H - L) • I` when `u_t ∈ {-1, +1}^p` for `1 ≤ t ≤ H`. -/
theorem gramUtil_le_smul_one_of_mem_vertexActions {p L H : ℕ} (hLH : L ≤ H)
    {u : ℕ → Fin p → ℝ} (hu : ∀ t ∈ Finset.Icc 1 H, u t ∈ vertexActions p) :
    gramUtil L H u ≤
      ((p : ℝ) ^ 2 * (L : ℝ) * ((H : ℝ) - (L : ℝ))) •
        (1 : Matrix ((Fin L × Fin p) × Fin p) ((Fin L × Fin p) × Fin p) ℝ) := by
  rw [Matrix.le_iff]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
  · exact Matrix.isHermitian_iff_isSymm.mpr ((Matrix.isSymm_one.smul _).sub
      (Matrix.isHermitian_iff_isSymm.mp (posSemidef_gramUtil L H u).1))
  · simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg, dotProduct_gramUtil_mulVec]
    have hcs : ∀ t ∈ Finset.Icc (L + 1) H, (dotProduct x (covariateVec L u t)) ^ 2 ≤
        ((p : ℝ) ^ 2 * (L : ℝ)) * dotProduct x x := fun t ht ↦ by
      have ht_mem := Finset.mem_Icc.mp ht
      have h1 : ∀ kba : (Fin L × Fin p) × Fin p, (covariateVec L u t kba) ^ 2 = 1 := by
        rintro ⟨⟨k, b⟩, a⟩; rw [covariateVec_apply]
        have hs1 := mem_vertexSet_sq_eq_one
          (hu (t - 1 - k.1) (Finset.mem_Icc.mpr ⟨by have := k.2; omega, by omega⟩)) b
        have hs2 := mem_vertexSet_sq_eq_one
          (hu t (Finset.mem_Icc.mpr ⟨by omega, ht_mem.2⟩)) a
        nlinarith
      have hcov_sq : ∑ i : (Fin L × Fin p) × Fin p, (covariateVec L u t i) ^ 2 =
          (p : ℝ) ^ 2 * (L : ℝ) := by
        simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
        push_cast; ring
      have hsum := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ((Fin L × Fin p) × Fin p))
        x (covariateVec L u t)
      rw [hcov_sq] at hsum
      simpa only [dotProduct, sq, mul_comm] using hsum
    calc ∑ t ∈ Finset.Icc (L + 1) H, (dotProduct x (covariateVec L u t)) ^ 2
        ≤ ∑ _t ∈ Finset.Icc (L + 1) H, ((p : ℝ) ^ 2 * (L : ℝ)) * dotProduct x x :=
          Finset.sum_le_sum hcs
      _ = ((p : ℝ) ^ 2 * (L : ℝ) * ((H : ℝ) - (L : ℝ))) * dotProduct x x := by
          rw [Finset.sum_const, Nat.card_Icc, show H + 1 - (L + 1) = H - L by omega, nsmul_eq_mul,
            Nat.cast_sub hLH]
          ring

/-- Claim 3: `λ_max(Ũ) ≤ p^2 L (H - L)` for `u_t ∈ {-1, +1}^p`. -/
theorem lambdaMax_gramUtil_le_of_mem_vertexActions {p L H : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L)
    (hLH : L ≤ H) {u : ℕ → Fin p → ℝ} (hu : ∀ t ∈ Finset.Icc 1 H, u t ∈ vertexActions p) :
    (gramUtil L H u).lambdaMax ≤ (p : ℝ) ^ 2 * (L : ℝ) * ((H : ℝ) - (L : ℝ)) := by
  have : Nonempty ((Fin L × Fin p) × Fin p) := ⟨((⟨0, hL⟩, ⟨0, hp⟩), ⟨0, hp⟩)⟩
  exact ((posSemidef_gramUtil L H u).1.lambdaMax_le_iff_le_smul_one _).mpr
    (gramUtil_le_smul_one_of_mem_vertexActions hLH hu)

/-- Determinant bound `det (I + Ũ) ≤ (1 + p^2 L (H - L))^(p^2 L)` under vertex exploration. -/
theorem det_one_add_gramUtil_le_of_mem_vertexActions {p L H : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L)
    (hLH : L ≤ H) {u : ℕ → Fin p → ℝ} (hu : ∀ t ∈ Finset.Icc 1 H, u t ∈ vertexActions p) :
    ((1 : Matrix ((Fin L × Fin p) × Fin p) ((Fin L × Fin p) × Fin p) ℝ) + gramUtil L H u).det ≤
      (1 + (p : ℝ) ^ 2 * (L : ℝ) * ((H : ℝ) - (L : ℝ))) ^ (p ^ 2 * L) := by
  have : Nonempty ((Fin L × Fin p) × Fin p) := ⟨((⟨0, hL⟩, ⟨0, hp⟩), ⟨0, hp⟩)⟩
  have hHL0 : 0 ≤ (H : ℝ) - (L : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hLH)
  let V := (1 : Matrix ((Fin L × Fin p) × Fin p) ((Fin L × Fin p) × Fin p) ℝ) + gramUtil L H u
  have hV_pd : V.PosDef := Matrix.PosDef.one.add_posSemidef (posSemidef_gramUtil L H u)
  have hV_le : V ≤ (1 + (p : ℝ) ^ 2 * (L : ℝ) * ((H : ℝ) - (L : ℝ))) •
      (1 : Matrix ((Fin L × Fin p) × Fin p) ((Fin L × Fin p) × Fin p) ℝ) := by
    rw [Matrix.le_iff]
    have hsub := Matrix.le_iff.mp (gramUtil_le_smul_one_of_mem_vertexActions hLH hu)
    rwa [show (1 + (p : ℝ) ^ 2 * (L : ℝ) * ((H : ℝ) - (L : ℝ))) •
        (1 : Matrix ((Fin L × Fin p) × Fin p) ((Fin L × Fin p) × Fin p) ℝ) - V =
        ((p : ℝ) ^ 2 * (L : ℝ) * ((H : ℝ) - (L : ℝ))) •
          (1 : Matrix ((Fin L × Fin p) × Fin p) ((Fin L × Fin p) × Fin p) ℝ) - gramUtil L H u by
      dsimp [V]; rw [add_smul, one_smul]; abel]
  have hlam : V.lambdaMax ≤ 1 + (p : ℝ) ^ 2 * (L : ℝ) * ((H : ℝ) - (L : ℝ)) :=
    (hV_pd.1.lambdaMax_le_iff_le_smul_one _).mpr hV_le
  rw [hV_pd.1.det_eq_prod_eigenvalues]
  have hprod : ∀ s : Finset ((Fin L × Fin p) × Fin p), ∏ i ∈ s, hV_pd.1.eigenvalues i ≤
      ∏ _i ∈ s, (1 + (p : ℝ) ^ 2 * (L : ℝ) * ((H : ℝ) - (L : ℝ))) := fun s ↦ by
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul ((hV_pd.1.le_lambdaMax_eigenvalues a).trans hlam) ih
        (Finset.prod_nonneg fun i _ ↦ (Matrix.PosDef.eigenvalues_pos hV_pd i).le) (by positivity)
  refine (hprod Finset.univ).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]
  congr 1; ring

/-! ### 2. Inverse-Gram Spectral Norm Comparison -/

/-- Inverse-Gram comparison `‖Ũ⁻¹ v‖₂ ≤ (√λ_min(Ũ))⁻¹ ‖Ũ⁻¹/² v‖₂`. -/
theorem norm_gramUtil_inv_mulVec_le {p L H : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L)
    {u : ℕ → Fin p → ℝ} (hPos : (gramUtil L H u).PosDef)
    (x : (Fin L × Fin p) × Fin p → ℝ) :
    ‖WithLp.toLp 2 ((gramUtil L H u)⁻¹.mulVec x)‖ ≤
      (Real.sqrt (gramUtil L H u).lambdaMin)⁻¹ *
        ‖WithLp.toLp 2 ((CFC.sqrt (gramUtil L H u))⁻¹.mulVec x)‖ := by
  have : Nonempty ((Fin L × Fin p) × Fin p) := ⟨((⟨0, hL⟩, ⟨0, hp⟩), ⟨0, hp⟩)⟩
  set U := gramUtil L H u; set R := (CFC.sqrt U)⁻¹; set y := R.mulVec x
  have hlmin_pos : 0 < U.lambdaMin := Matrix.PosDef.lambdaMin_pos hPos
  have hRR : R * R = U⁻¹ := by
    dsimp [R]; rw [← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self U hPos.posSemidef.nonneg]
  have hR_symm : Rᵀ = R :=
    Matrix.isHermitian_iff_isSymm.mp (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg U)).1.inv
  have hnorm_sq : ‖WithLp.toLp 2 (U⁻¹.mulVec x)‖ ^ 2 = dotProduct y (U⁻¹.mulVec y) := by
    have hUinv_x : U⁻¹.mulVec x = R.mulVec y := by dsimp [y]; rw [Matrix.mulVec_mulVec, hRR]
    rw [hUinv_x, PiLp.norm_sq_eq_of_L2]
    have hdot : (∑ i, ‖(WithLp.toLp 2 (R.mulVec y)) i‖ ^ 2) =
        dotProduct (R.mulVec y) (R.mulVec y) := by
      simp [dotProduct, Real.norm_eq_abs, sq]
    rw [hdot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hR_symm, Matrix.mulVec_mulVec,
      hRR, dotProduct_comm]
  have hinv_le : U⁻¹ ≤ U.lambdaMin⁻¹ • (1 : Matrix _ _ ℝ) := by
    have hle := Matrix.PosDef.inv_le_inv (Matrix.PosDef.one.smul hlmin_pos)
      ((hPos.1.le_lambdaMin_iff_smul_one_le _).mp le_rfl)
    have hinv_smul : (U.lambdaMin • (1 : Matrix ((Fin L × Fin p) × Fin p)
        ((Fin L × Fin p) × Fin p) ℝ))⁻¹ = U.lambdaMin⁻¹ • (1 : Matrix _ _ ℝ) :=
      Matrix.inv_eq_right_inv (by
        rw [smul_mul_smul_comm, mul_inv_cancel₀ hlmin_pos.ne', Matrix.mul_one, one_smul])
    rwa [hinv_smul] at hle
  have hquad := (Matrix.le_iff.mp hinv_le).dotProduct_mulVec_nonneg y
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, sub_nonneg] at hquad
  have hy_dot : dotProduct y y = ‖WithLp.toLp 2 y‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, Real.norm_eq_abs, sq]
  have hsq : ‖WithLp.toLp 2 (U⁻¹.mulVec x)‖ ^ 2 ≤
      ((Real.sqrt U.lambdaMin)⁻¹ * ‖WithLp.toLp 2 (R.mulVec x)‖) ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hlmin_pos.le, hnorm_sq]
    exact hquad.trans_eq (by rw [hy_dot])
  exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (norm_nonneg _)) (by simpa only [sq] using hsq)

/-! ### 3. Shared PE Failure Measure & Deterministic Self-Normalized Reduction -/

private lemma measurable_gramUtil {Ω : Type*} [MeasurableSpace Ω] {p L H : ℕ}
    {u : ℕ → Ω → Fin p → ℝ} (hu_meas : ∀ t ≤ H, Measurable (u t)) :
    Measurable (fun ω ↦ gramUtil L H (fun s ↦ u s ω)) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  simp only [gramUtil_def, Matrix.sum_apply, Matrix.vecMulVec_apply]
  refine Finset.measurable_sum (Finset.Icc (L + 1) H) fun t ht ↦ ?_
  have ht_mem := Finset.mem_Icc.mp ht
  have hcov : Measurable (fun ω ↦ covariateVec L (fun s ↦ u s ω) t) := by
    refine measurable_pi_iff.mpr fun ⟨⟨k, b⟩, a⟩ ↦ ?_
    simp only [covariateVec_apply]
    exact ((measurable_pi_apply b).comp (hu_meas (t - 1 - k.1) (by omega))).mul
      ((measurable_pi_apply a).comp (hu_meas t ht_mem.2))
  exact ((measurable_pi_apply i).comp hcov).mul ((measurable_pi_apply j).comp hcov)

/-- Persistence-of-excitation failure probability bound for the utility Gram matrix `Ũ`. -/
lemma persistence_of_excitation_rademacher_bad_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p L H : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {u : ℕ → Ω → Fin p → ℝ}
    (hu_meas : ∀ t ≤ H, Measurable (u t))
    (hu_indep : iIndepFun (fun s : Fin (H + 1) ↦ u s.1) μ)
    (hu_law : ∀ s ≤ H, HasLaw (u s) (rademacherVecMeasure p) μ)
    (hH_sample : peSampleComplexity p L 9 δ ≤ (H : ℝ) - (L : ℝ)) :
    μ.real {ω | ((H : ℝ) - (L : ℝ)) / 4 ≤ (gramUtil L H (fun s ↦ u s ω)).lambdaMin ∧
      (gramUtil L H (fun s ↦ u s ω)).PosDef}ᶜ ≤ δ := by
  have : Nonempty ((Fin L × Fin p) × Fin p) := ⟨((⟨0, hL⟩, ⟨0, hp⟩), ⟨0, hp⟩)⟩
  have hpe := persistence_of_excitation_rademacher hp hL hδ hu_indep hu_law hH_sample
  have hHL_pos : 0 < (H : ℝ) - (L : ℝ) := by
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hlog1 : 0 < Real.log (2 * ((L : ℝ) + 1) / δ) :=
      Real.log_pos ((one_lt_div hδ.1).mpr (by linarith [hδ.2]))
    have hlog2 : 0 ≤ (p : ℝ) ^ 2 * (L : ℝ) * Real.log (1 + 16 * (p : ℝ) ^ 2 * (L : ℝ)) :=
      mul_nonneg (by positivity)
        (Real.log_nonneg (by linarith [show (0 : ℝ) ≤ 16 * (p : ℝ) ^ 2 * (L : ℝ) by positivity]))
    have hsc : 0 < peSampleComplexity p L 9 δ := by
      rw [peSampleComplexity_def]; exact mul_pos (by positivity) (by nlinarith)
    linarith
  have hGood_eq : {ω | ((H : ℝ) - (L : ℝ)) / 4 ≤ (gramUtil L H (fun s ↦ u s ω)).lambdaMin ∧
      (gramUtil L H (fun s ↦ u s ω)).PosDef} =
      {ω | ((H : ℝ) - (L : ℝ)) / 4 ≤ (gramUtil L H (fun s ↦ u s ω)).lambdaMin} := by
    ext ω; refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
    have hH := (posSemidef_gramUtil L H (fun s ↦ u s ω)).1
    exact hH.posDef_iff_eigenvalues_pos.mpr fun i ↦
      (by positivity : 0 < ((H : ℝ) - (L : ℝ)) / 4).trans_le
        (h.trans (hH.lambdaMin_le_eigenvalues i))
  have hGood_meas : MeasurableSet
      {ω | ((H : ℝ) - (L : ℝ)) / 4 ≤ (gramUtil L H (fun s ↦ u s ω)).lambdaMin ∧
        (gramUtil L H (fun s ↦ u s ω)).PosDef} := by
    rw [hGood_eq]
    have hchar : {ω | ((H : ℝ) - (L : ℝ)) / 4 ≤ (gramUtil L H (fun s ↦ u s ω)).lambdaMin} =
        (fun ω ↦ gramUtil L H (fun s ↦ u s ω) - (((H : ℝ) - (L : ℝ)) / 4) • (1 : Matrix _ _ ℝ)) ⁻¹'
          {M : Matrix ((Fin L × Fin p) × Fin p) ((Fin L × Fin p) × Fin p) ℝ | M.PosSemidef} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      rw [(Matrix.isHermitian_iff_isSymm.mp
        (posSemidef_gramUtil L H _).1).le_lambdaMin_iff_smul_one_le, Matrix.le_iff]
    rw [hchar]
    exact isClosed_setOfPred_posSemidef.measurableSet.preimage
      ((measurable_gramUtil hu_meas).sub measurable_const)
  rw [measureReal_compl hGood_meas, probReal_univ]; linarith

/-- Deterministic reduction from a regularized self-normalized bound on `(I + Ũ)⁻¹/² S` to a
bound on `Ũ⁻¹ S` under `λ_min(Ũ) ≥ (H - L) / 4` and binary vertex exploration. -/
lemma deterministic_multiplier_reduction {p L H : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L)
    (hHL_four : (4 : ℝ) ≤ (H : ℝ) - (L : ℝ)) {u : ℕ → Fin p → ℝ}
    (hu : ∀ t ∈ Finset.Icc 1 H, u t ∈ vertexActions p)
    (hmin : ((H : ℝ) - (L : ℝ)) / 4 ≤ (gramUtil L H u).lambdaMin)
    (hpos : (gramUtil L H u).PosDef) {R : ℝ≥0} {δ' : ℝ} (hδ' : δ' ∈ Set.Ioo (0 : ℝ) 1)
    (S : (Fin L × Fin p) × Fin p → ℝ)
    (hSN : ‖WithLp.toLp 2 ((CFC.sqrt (1 + gramUtil L H u))⁻¹.mulVec S)‖ ≤
      (R : ℝ) * Real.sqrt (2 * Real.log (Real.sqrt (1 + gramUtil L H u).det / δ'))) :
    ‖WithLp.toLp 2 ((gramUtil L H u)⁻¹.mulVec S)‖ ≤
      4 * (R : ℝ) * Real.sqrt (((p : ℝ) ^ 2 * (L : ℝ) *
        Real.log ((p : ℝ) ^ 2 * (L : ℝ) * ((H : ℝ) - (L : ℝ))) + Real.log (1 / δ')) /
        ((H : ℝ) - (L : ℝ))) := by
  have hLH : L ≤ H := le_of_lt (Nat.cast_lt.mp (by linarith : (L : ℝ) < (H : ℝ)))
  set d := (p : ℝ) ^ 2 * (L : ℝ)
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hd1 : 1 ≤ d := by dsimp [d]; nlinarith
  have hdHL_ge2 : 2 ≤ d * ((H : ℝ) - (L : ℝ)) := by nlinarith
  have hlmin_ge1 : 1 ≤ (gramUtil L H u).lambdaMin := by linarith
  have hlmin_pos : 0 < (gramUtil L H u).lambdaMin := by linarith
  have h1 := norm_gramUtil_inv_mulVec_le hp hL hpos S
  have h2 := norm_gramUtil_inv_sqrt_mulVec_le hp hL hpos zero_lt_one S
  rw [one_smul] at h2
  have hpref : (Real.sqrt (gramUtil L H u).lambdaMin)⁻¹ *
      Real.sqrt (1 + 1 / (gramUtil L H u).lambdaMin) ≤ Real.sqrt (8 / ((H : ℝ) - (L : ℝ))) := by
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.mpr hlmin_pos.le)]
    refine Real.sqrt_le_sqrt ?_
    have hinv_eq : (gramUtil L H u).lambdaMin⁻¹ * (1 + 1 / (gramUtil L H u).lambdaMin) =
        (1 + (gramUtil L H u).lambdaMin) / (gramUtil L H u).lambdaMin ^ 2 := by
      field_simp [hlmin_pos.ne']; ring
    rw [hinv_eq]
    have hdiv1 : (1 + (gramUtil L H u).lambdaMin) / (gramUtil L H u).lambdaMin ^ 2 ≤
        2 / (gramUtil L H u).lambdaMin := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hlmin_pos) hlmin_pos]; nlinarith
    have hdiv2 : 2 / (gramUtil L H u).lambdaMin ≤ 8 / ((H : ℝ) - (L : ℝ)) := by
      rw [div_le_div_iff₀ hlmin_pos (by linarith)]; linarith
    exact hdiv1.trans hdiv2
  have hdet_pos : 0 < ((1 : Matrix _ _ ℝ) + gramUtil L H u).det :=
    (Matrix.PosDef.one.add_posSemidef (posSemidef_gramUtil L H u)).det_pos
  have hlog_det : 2 * Real.log (Real.sqrt ((1 : Matrix _ _ ℝ) + gramUtil L H u).det / δ') ≤
      2 * (d * Real.log (d * ((H : ℝ) - (L : ℝ))) + Real.log (1 / δ')) := by
    have hsq_log : 2 * Real.log (Real.sqrt ((1 : Matrix _ _ ℝ) + gramUtil L H u).det / δ') =
        Real.log (((1 : Matrix _ _ ℝ) + gramUtil L H u).det / δ' ^ 2) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, div_pow,
        Real.sq_sqrt hdet_pos.le]
    rw [hsq_log, Real.log_div hdet_pos.ne' (pow_ne_zero 2 hδ'.1.ne'), Real.log_pow,
      Nat.cast_ofNat, Real.log_div one_ne_zero hδ'.1.ne', Real.log_one, zero_sub]
    have hlogD : Real.log ((1 : Matrix _ _ ℝ) + gramUtil L H u).det ≤
        d * Real.log (1 + d * ((H : ℝ) - (L : ℝ))) := by
      calc Real.log ((1 : Matrix _ _ ℝ) + gramUtil L H u).det
          ≤ Real.log ((1 + d * ((H : ℝ) - (L : ℝ))) ^ (p ^ 2 * L)) :=
            Real.log_le_log hdet_pos (det_one_add_gramUtil_le_of_mem_vertexActions hp hL hLH hu)
        _ = (p ^ 2 * L : ℕ) * Real.log (1 + d * ((H : ℝ) - (L : ℝ))) := Real.log_pow _ _
        _ = d * Real.log (1 + d * ((H : ℝ) - (L : ℝ))) := by congr 1; push_cast [d]; ring
    have hlog_dom : Real.log (1 + d * ((H : ℝ) - (L : ℝ))) ≤
        2 * Real.log (d * ((H : ℝ) - (L : ℝ))) := by
      have h1_pos : 0 < 1 + d * ((H : ℝ) - (L : ℝ)) := by linarith
      have hsq_dom : 1 + d * ((H : ℝ) - (L : ℝ)) ≤ (d * ((H : ℝ) - (L : ℝ))) ^ 2 := by nlinarith
      exact (Real.log_le_log h1_pos hsq_dom).trans_eq (by rw [Real.log_pow, Nat.cast_ofNat])
    linarith [mul_le_mul_of_nonneg_left hlog_dom (by dsimp [d]; positivity : 0 ≤ d)]
  have hstep12 : ‖WithLp.toLp 2 ((gramUtil L H u)⁻¹.mulVec S)‖ ≤
      Real.sqrt (8 / ((H : ℝ) - (L : ℝ))) *
        ‖WithLp.toLp 2 ((CFC.sqrt (1 + gramUtil L H u))⁻¹.mulVec S)‖ :=
    h1.trans ((mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hpref (norm_nonneg _)))
  have hstep3 : ‖WithLp.toLp 2 ((gramUtil L H u)⁻¹.mulVec S)‖ ≤
      Real.sqrt (8 / ((H : ℝ) - (L : ℝ))) * ((R : ℝ) *
        Real.sqrt (2 * (d * Real.log (d * ((H : ℝ) - (L : ℝ))) + Real.log (1 / δ')))) :=
    hstep12.trans (mul_le_mul_of_nonneg_left
      (hSN.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog_det) R.coe_nonneg))
      (Real.sqrt_nonneg _))
  refine hstep3.trans_eq ?_
  rw [mul_left_comm, ← Real.sqrt_mul (by positivity),
    show (8 / ((H : ℝ) - (L : ℝ))) *
        (2 * (d * Real.log (d * ((H : ℝ) - (L : ℝ))) + Real.log (1 / δ'))) =
      (4 : ℝ) ^ 2 * ((d * Real.log (d * ((H : ℝ) - (L : ℝ))) + Real.log (1 / δ')) /
        ((H : ℝ) - (L : ℝ))) by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  ring

/-- Reindexing a sum over `s ∈ Finset.range (H - L)` to `t ∈ Finset.Icc (L + 1) H`. -/
lemma sum_range_sub_eq_sum_Icc {α : Type*} [AddCommMonoid α] {L H : ℕ} (hLH : L ≤ H)
    (f : ℕ → α) : ∑ s ∈ Finset.range (H - L), f (L + 1 + s) = ∑ t ∈ Finset.Icc (L + 1) H, f t :=
  Finset.sum_bij (fun s _ ↦ L + 1 + s)
    (fun s hs ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hs; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun t ht ↦ ⟨t - (L + 1), Finset.mem_range.mpr (by have := Finset.mem_Icc.mp ht; omega),
      by have := Finset.mem_Icc.mp ht; omega⟩)
    (fun _ _ ↦ rfl)

/-- Identification of the self-normalized Gram matrix with regularization `1` and `1 + Ũ`. -/
lemma selfNormalizedGram_one_covariateVec {Ω : Type*} {p L H : ℕ} (hLH : L ≤ H)
    (u : ℕ → Ω → Fin p → ℝ) (ω : Ω) :
    selfNormalizedGram
        (1 : Matrix ((Fin L × Fin p) × Fin p) ((Fin L × Fin p) × Fin p) ℝ)
        (fun s ω' ↦ covariateVec L (fun r ↦ u r ω') (L + 1 + s)) (H - L) ω =
      1 + gramUtil L H (fun s ↦ u s ω) := by
  rw [selfNormalizedGram_def, gramUtil_def]; congr 1
  exact sum_range_sub_eq_sum_Icc hLH fun t ↦ Matrix.vecMulVec (covariateVec L (fun s ↦ u s ω) t)
    (covariateVec L (fun s ↦ u s ω) t)

/-- Almost-sure membership of Rademacher exploration controls in `vertexActions p`. -/
lemma ae_mem_vertexActions_bad_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p H : ℕ} {u : ℕ → Ω → Fin p → ℝ}
    (hu_law : ∀ t ≤ H, HasLaw (u t) (rademacherVecMeasure p) μ) :
    μ.real {ω | ∀ t : Fin (H + 1), u t.1 ω ∈ vertexActions p}ᶜ = 0 := by
  have hu_ae : ∀ᵐ ω ∂μ, ∀ t : Fin (H + 1), u t.1 ω ∈ vertexActions p := ae_all_iff.mpr fun t ↦
    (ae_mem_vertexActions_of_hasLaw_rademacherVecMeasure (hu_law t.1 (Nat.le_of_lt_succ t.2))).1
  have hnull : μ {ω | ∀ t : Fin (H + 1), u t.1 ω ∈ vertexActions p}ᶜ = 0 := ae_iff.mp hu_ae
  rw [Measure.real, hnull, ENNReal.toReal_zero]

/-- Union-bound probability lower bound `1 - δ / 2 ≤ μ.real Good` from two `δ / 4` bad sets
and one null bad set. -/
lemma measureReal_good_of_subset {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Good BadPE BadB BadU : Set Ω} {δ : ℝ}
    (hsub : Goodᶜ ⊆ BadPE ∪ BadB ∪ BadU) (hPE : μ.real BadPE ≤ δ / 4)
    (hB : μ.real BadB ≤ δ / 4) (hU : μ.real BadU = 0) :
    1 - δ / 2 ≤ μ.real Good := by
  have hbad : μ.real Goodᶜ ≤ δ / 2 := calc
    μ.real Goodᶜ ≤ μ.real (BadPE ∪ BadB ∪ BadU) := measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ μ.real (BadPE ∪ BadB) + μ.real BadU := measureReal_union_le _ _
    _ ≤ (μ.real BadPE + μ.real BadB) + μ.real BadU :=
        add_le_add (measureReal_union_le _ _) le_rfl
    _ ≤ δ / 4 + δ / 4 + 0 := add_le_add (add_le_add hPE hB) hU.le
    _ = δ / 2 := by ring
  have huniv : (1 : ℝ) ≤ μ.real Good + μ.real Goodᶜ := by
    have h := measureReal_union_le (μ := μ) Good Goodᶜ
    rwa [Set.union_compl_self, probReal_univ] at h
  linarith

end Papers.arxiv_2510_16208
