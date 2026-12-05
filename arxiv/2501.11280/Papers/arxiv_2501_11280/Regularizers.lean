module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsukasa Yoshida, Kazuho Watanabe,
   "Empirical Bayes Estimation for Lasso-Type Regularizers: Analysis of Automatic Relevance
   Determination", arXiv:2501.11280v2, https://arxiv.org/abs/2501.11280v2. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11280.Defs

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Homogeneous Regularizers: Ridge, Lasso, Group Lasso, Symmetries, and Moments

Verifies that the canonical ridge, lasso, and group-lasso regularizers satisfy `IsHomogeneousReg`,
computes their prior normalizing constants $C(1)$, proves elementwise sign-flip and coordinate
permutation invariance, and establishes finiteness of all polynomial moments (supporting Section 2.1
and Section 3.2 of Yoshida and Watanabe, `main.tex`).

## Main declarations

- `Papers.arxiv_2501_11280.groupLassoReg_eq_lassoReg_fin_one`,
  `Papers.arxiv_2501_11280.marginalLikelihoodGL_eq_lasso_fin_one`: identity between group-lasso
  and lasso at `m = 1`.
- `Papers.arxiv_2501_11280.isHomogeneousReg_ridgeReg`,
  `Papers.arxiv_2501_11280.priorNormConst_ridgeReg_one`: homogeneity (`κ = 2`) and normalizing
  constant $(2\pi)^{m/2}$ for ridge.
- `Papers.arxiv_2501_11280.isHomogeneousReg_lassoReg`,
  `Papers.arxiv_2501_11280.priorNormConst_lassoReg_one`: homogeneity (`κ = 1`) and normalizing
  constant $2^m$ for lasso.
- `Papers.arxiv_2501_11280.isHomogeneousReg_groupLassoReg`: homogeneity (`κ = 1`) for group
  lasso.
- `Papers.arxiv_2501_11280.signFlip`, `Papers.arxiv_2501_11280.permVec`: canonical
  signed-diagonal and permutation actions on `EuclideanSpace ℝ (Fin m)`.
- `Papers.arxiv_2501_11280.integrable_norm_pow_mul_exp_neg_ridgeReg`,
  `Papers.arxiv_2501_11280.integrable_norm_pow_mul_exp_neg_lassoReg`,
  `Papers.arxiv_2501_11280.integrable_norm_pow_mul_exp_neg_groupLassoReg`: finiteness of all
  polynomial moments under ridge, lasso, and group-lasso priors.

## Source correspondence (`main.tex`)

- Ridge, lasso, group lasso models (lines 176–201): `isHomogeneousReg_ridgeReg`,
  `isHomogeneousReg_lassoReg`, `isHomogeneousReg_groupLassoReg`,
  `groupLassoReg_eq_lassoReg_fin_one`, `marginalLikelihoodGL_eq_lasso_fin_one`.
- Moment & symmetry applicability for Lemma 1 and Proposition 5 (lines 421–433): `signFlip`,
  `permVec`, invariance lemmas, and finite polynomial moments for ridge, lasso, and group lasso.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2501_11280

/-! ### Dimension-1 identity and normalizing constants -/

/-- At `m = 1`, the group-lasso regularizer coincides identically with the lasso regularizer. -/
theorem groupLassoReg_eq_lassoReg_fin_one (w : EuclideanSpace ℝ (Fin 1)) :
    groupLassoReg w = lassoReg w := by
  rw [groupLassoReg_def, lassoReg_def, Fin.sum_univ_one, PiLp.norm_eq_of_L2, Fin.sum_univ_one]
  simp [Real.sqrt_sq_eq_abs]

/-- At `m = 1`, `marginalLikelihoodGL` coincides identically with `marginalLikelihoodLasso`. -/
theorem marginalLikelihoodGL_eq_lasso_fin_one {n : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (Phi : Matrix (Fin n) (Fin 1) ℝ) (lam : ℝ) :
    marginalLikelihoodGL y Phi lam = marginalLikelihoodLasso y Phi lam := by
  rw [marginalLikelihoodGL_def, marginalLikelihoodLasso_def,
    show (groupLassoReg : EuclideanSpace ℝ (Fin 1) → ℝ) = lassoReg from
      funext groupLassoReg_eq_lassoReg_fin_one]

/-- `ridgeReg` is a homogeneous regularization function of degree `κ = 2`. -/
theorem isHomogeneousReg_ridgeReg (m : ℕ) :
    IsHomogeneousReg 2 (ridgeReg (m := m)) := by
  rw [isHomogeneousReg_iff, isAbsHomogeneous_iff]
  refine ⟨⟨two_pos, fun a w ↦ ?_⟩, ?_, ?_⟩
  · simp only [ridgeReg_def, norm_smul, Real.norm_eq_abs, mul_pow, Real.rpow_two]
    ring
  · have hcont : Continuous (ridgeReg (m := m)) := by
      have heq : (ridgeReg (m := m)) = fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 := funext ridgeReg_def
      rw [heq]
      fun_prop
    exact hcont.measurable
  · have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)
    have hprod : Integrable
        (fun x : Fin m → ℝ ↦ ∏ i : Fin m, Real.exp (-(1 / 2 : ℝ) * (x i) ^ 2)) volume :=
      MeasureTheory.Integrable.fintype_prod fun _ ↦
        integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    have heq : (fun w : EuclideanSpace ℝ (Fin m) ↦ Real.exp (-ridgeReg w)) ∘
        (MeasurableEquiv.toLp 2 (Fin m → ℝ)) =
        fun x : Fin m → ℝ ↦ ∏ i : Fin m, Real.exp (-(1 / 2 : ℝ) * (x i) ^ 2) := by
      ext x
      simp only [Function.comp_apply, ridgeReg_def, ← Real.exp_sum, PiLp.norm_sq_eq_of_L2,
        MeasurableEquiv.coe_toLp, Real.norm_eq_abs, sq_abs, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    exact (hmp.symm.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurableEmbedding).mp
      (heq ▸ hprod)

/-- Normalizing constant `C(1) = (2π)^(m/2)` for the ridge regularizer. -/
theorem priorNormConst_ridgeReg_one (m : ℕ) :
    priorNormConst (ridgeReg (m := m)) 1 = (2 * Real.pi) ^ ((m : ℝ) / 2) := by
  rw [priorNormConst_one]
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)).symm
  rw [← hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurableEmbedding]
  have heq : (fun x : Fin m → ℝ ↦
      Real.exp (-ridgeReg ((MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm.symm x))) =
      fun x : Fin m → ℝ ↦ ∏ i : Fin m, Real.exp (-(1 / 2 : ℝ) * (x i) ^ 2) := by
    ext x
    simp only [MeasurableEquiv.symm_symm, ridgeReg_def, ← Real.exp_sum, PiLp.norm_sq_eq_of_L2,
      MeasurableEquiv.coe_toLp, Real.norm_eq_abs, sq_abs, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [heq, MeasureTheory.integral_fintype_prod_volume_eq_pow
      (fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * u ^ 2)), Fintype.card_fin,
    integral_gaussian (1 / 2 : ℝ)]
  have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hpi, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity)]
  congr 1
  ring

private lemma integrable_exp_neg_abs :
    Integrable (fun t : ℝ ↦ Real.exp (-|t|)) volume := by
  have hpos : IntegrableOn (fun t : ℝ ↦ Real.exp (-|t|)) (Ioi 0) volume :=
    (Real.GammaIntegral_convergent one_pos).congr_fun
      (fun t ht ↦ by
        dsimp only
        rw [sub_self, Real.rpow_zero, mul_one, abs_of_pos (mem_Ioi.mp ht)])
      measurableSet_Ioi
  have hind_pos : Integrable ((Ioi (0 : ℝ)).indicator fun t ↦ Real.exp (-|t|)) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hpos
  have hind_neg : Integrable ((Iio (0 : ℝ)).indicator fun t ↦ Real.exp (-|t|)) volume := by
    refine hind_pos.comp_neg.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [Set.indicator_apply, mem_Ioi, mem_Iio, neg_pos, abs_neg]
  refine (hind_pos.add hind_neg).congr ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with t ht
  simp only [Pi.add_apply, Set.indicator_apply, mem_Ioi, mem_Iio]
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · simp [hlt, not_lt.mpr hlt.le]
  · exact (ht rfl).elim
  · simp [hgt, not_lt.mpr hgt.le]

private lemma integral_exp_neg_abs :
    (∫ t : ℝ, Real.exp (-|t|)) = 2 := by
  have h1 : ∫ t in Ioi (0 : ℝ), Real.exp (-t) = 1 := by
    have hg := Real.Gamma_eq_integral one_pos
    rw [Real.Gamma_one] at hg
    refine (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_).trans hg.symm
    rw [sub_self, Real.rpow_zero, mul_one]
  have hpos : ∫ t in Ioi (0 : ℝ), Real.exp (-|t|) = 1 := by
    rw [← h1]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [abs_of_pos (mem_Ioi.mp ht)]
  have hneg : ∫ t in Iio (0 : ℝ), Real.exp (-|t|) = 1 := by
    rw [← integral_indicator measurableSet_Iio, ← integral_neg_eq_self]
    have heq : (fun t : ℝ ↦ (Iio (0 : ℝ)).indicator (fun u ↦ Real.exp (-|u|)) (-t)) =
        (Ioi (0 : ℝ)).indicator (fun u ↦ Real.exp (-|u|)) := by
      ext t
      simp only [Set.indicator_apply, mem_Iio, mem_Ioi, neg_lt_zero, abs_neg]
    rw [heq, integral_indicator measurableSet_Ioi, hpos]
  have hunion : (Iio (0 : ℝ) ∪ Ioi 0 : Set ℝ) =ᵐ[volume] univ := by
    have hcompl : (Iio (0 : ℝ) ∪ Ioi 0)ᶜ = {0} := by
      ext t
      simp only [mem_compl_iff, mem_union, mem_Iio, mem_Ioi, not_or, not_lt, mem_singleton_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩
    exact ae_eq_univ.mpr (by rw [hcompl]; exact measure_singleton 0)
  calc
    (∫ t : ℝ, Real.exp (-|t|)) = ∫ t in (univ : Set ℝ), Real.exp (-|t|) := setIntegral_univ.symm
    _ = ∫ t in Iio (0 : ℝ) ∪ Ioi 0, Real.exp (-|t|) := setIntegral_congr_set hunion.symm
    _ = (∫ t in Iio (0 : ℝ), Real.exp (-|t|)) + ∫ t in Ioi (0 : ℝ), Real.exp (-|t|) :=
        setIntegral_union (disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2) measurableSet_Ioi
          integrable_exp_neg_abs.integrableOn integrable_exp_neg_abs.integrableOn
    _ = 2 := by rw [hneg, hpos]; norm_num

/-- `lassoReg` is a homogeneous regularization function of degree `κ = 1`. -/
theorem isHomogeneousReg_lassoReg (m : ℕ) :
    IsHomogeneousReg 1 (lassoReg (m := m)) := by
  rw [isHomogeneousReg_iff, isAbsHomogeneous_iff]
  refine ⟨⟨one_pos, fun a w ↦ ?_⟩, ?_, ?_⟩
  · simp [lassoReg_def, abs_mul, Finset.mul_sum]
  · have heq : (lassoReg (m := m)) = fun w ↦ ∑ i : Fin m, |w.ofLp i| := funext lassoReg_def
    rw [heq]
    have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin m) ↦ ∑ i : Fin m, |w.ofLp i|) := by
      fun_prop
    exact hcont.measurable
  · have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)
    have hprod : Integrable (fun x : Fin m → ℝ ↦ ∏ i : Fin m, Real.exp (-|x i|)) volume :=
      MeasureTheory.Integrable.fintype_prod fun _ ↦ integrable_exp_neg_abs
    have heq : (fun w : EuclideanSpace ℝ (Fin m) ↦ Real.exp (-lassoReg w)) ∘
        (MeasurableEquiv.toLp 2 (Fin m → ℝ)) =
        fun x : Fin m → ℝ ↦ ∏ i : Fin m, Real.exp (-|x i|) := by
      ext x
      simp only [Function.comp_apply, lassoReg_def, ← Real.exp_sum, MeasurableEquiv.coe_toLp,
        Finset.sum_neg_distrib]
    exact (hmp.symm.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurableEmbedding).mp
      (heq ▸ hprod)

/-- Normalizing constant `C(1) = 2 ^ m` for the lasso regularizer. -/
theorem priorNormConst_lassoReg_one (m : ℕ) :
    priorNormConst (lassoReg (m := m)) 1 = (2 : ℝ) ^ m := by
  rw [priorNormConst_one]
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)).symm
  rw [← hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurableEmbedding]
  have heq : (fun x : Fin m → ℝ ↦
      Real.exp (-lassoReg ((MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm.symm x))) =
      fun x : Fin m → ℝ ↦ ∏ i : Fin m, Real.exp (-|x i|) := by
    ext x
    simp only [MeasurableEquiv.symm_symm, lassoReg_def, ← Real.exp_sum, MeasurableEquiv.coe_toLp,
      Finset.sum_neg_distrib]
  rw [heq, MeasureTheory.integral_fintype_prod_volume_eq_pow (fun u : ℝ ↦ Real.exp (-|u|)),
    Fintype.card_fin, integral_exp_neg_abs]

/-- `groupLassoReg` is a homogeneous regularization function of degree `κ = 1`. -/
theorem isHomogeneousReg_groupLassoReg (m : ℕ) :
    IsHomogeneousReg 1 (groupLassoReg (m := m)) := by
  rw [isHomogeneousReg_iff, isAbsHomogeneous_iff]
  refine ⟨⟨one_pos, fun a w ↦ ?_⟩, ?_, ?_⟩
  · simp [groupLassoReg_def, norm_smul]
  · have heq : (groupLassoReg (m := m)) = fun w ↦ ‖w‖ := funext groupLassoReg_def
    rw [heq]
    exact continuous_norm.measurable
  · rcases eq_or_ne m 0 with rfl | hm
    · exact Integrable.of_finite
    · have : NeZero m := ⟨hm⟩
      have : Nontrivial (EuclideanSpace ℝ (Fin m)) := inferInstance
      simp_rw [groupLassoReg_def]
      refine (integrable_fun_norm_addHaar (E := EuclideanSpace ℝ (Fin m))
        (f := fun r : ℝ ↦ Real.exp (-r)) volume).mpr ?_
      rw [finrank_euclideanSpace_fin]
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      refine (Real.GammaIntegral_convergent hm_pos).congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [smul_eq_mul, mul_comm, ← Real.rpow_natCast]
      congr 2
      have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      rw [Nat.cast_sub hm1, Nat.cast_one]

/-! ### Sign-flip and permutation symmetries -/

/-- Elementwise sign-reversal linear isometric equivalence `(S w)_i = s_i * w_i` for
`s : Fin m → Bool` (`true ↦ 1`, `false ↦ -1`). -/
def signFlip {m : ℕ} (s : Fin m → Bool) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
  { toFun := fun w ↦ WithLp.toLp 2 fun i ↦ (if s i then (1 : ℝ) else -1) * w.ofLp i
    invFun := fun w ↦ WithLp.toLp 2 fun i ↦ (if s i then (1 : ℝ) else -1) * w.ofLp i
    left_inv := fun w ↦ by
      ext i
      dsimp only [WithLp.ofLp_toLp]
      cases s i <;> simp
    right_inv := fun w ↦ by
      ext i
      dsimp only [WithLp.ofLp_toLp]
      cases s i <;> simp
    map_add' := fun u v ↦ by
      ext i
      simp [mul_add]
    map_smul' := fun c u ↦ by
      ext i
      simp [mul_left_comm]
    norm_map' := fun w ↦ by
      have hsq : ‖WithLp.toLp 2 (fun i ↦ (if s i then (1 : ℝ) else -1) * w.ofLp i)‖ ^ 2 =
          ‖w‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        cases h : s i <;> simp [h, Real.norm_eq_abs, sq_abs]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

/-- Coordinatewise evaluation of `signFlip`. -/
@[simp, grind =]
theorem signFlip_apply {m : ℕ} (s : Fin m → Bool) (w : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (signFlip s w).ofLp i = (if s i then (1 : ℝ) else -1) * w.ofLp i := by
  rw [signFlip]
  rfl

/-- Coordinate-permutation linear isometric equivalence `(P_π w)_i = w_{π⁻¹ i}` on
`EuclideanSpace ℝ (Fin m)`. -/
def permVec {m : ℕ} (π : Equiv.Perm (Fin m)) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π

/-- Coordinatewise evaluation of `permVec`. -/
@[simp, grind =]
theorem permVec_apply {m : ℕ} (π : Equiv.Perm (Fin m)) (w : EuclideanSpace ℝ (Fin m))
    (i : Fin m) :
    (permVec π w).ofLp i = w.ofLp (π.symm i) := by
  rw [permVec]
  rfl

/-- `ridgeReg` is invariant under all elementwise sign flips. -/
theorem ridgeReg_signFlip {m : ℕ} (s : Fin m → Bool) (w : EuclideanSpace ℝ (Fin m)) :
    ridgeReg (signFlip s w) = ridgeReg w := by
  rw [ridgeReg_def, ridgeReg_def, (signFlip s).norm_map]

/-- `ridgeReg` is invariant under all coordinate permutations. -/
theorem ridgeReg_permVec {m : ℕ} (π : Equiv.Perm (Fin m)) (w : EuclideanSpace ℝ (Fin m)) :
    ridgeReg (permVec π w) = ridgeReg w := by
  rw [ridgeReg_def, ridgeReg_def, (permVec π).norm_map]

/-- `lassoReg` is invariant under all elementwise sign flips. -/
theorem lassoReg_signFlip {m : ℕ} (s : Fin m → Bool) (w : EuclideanSpace ℝ (Fin m)) :
    lassoReg (signFlip s w) = lassoReg w := by
  rw [lassoReg_def, lassoReg_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [signFlip_apply, abs_mul]
  cases s i <;> simp

/-- `lassoReg` is invariant under all coordinate permutations. -/
theorem lassoReg_permVec {m : ℕ} (π : Equiv.Perm (Fin m)) (w : EuclideanSpace ℝ (Fin m)) :
    lassoReg (permVec π w) = lassoReg w := by
  rw [lassoReg_def, lassoReg_def]
  simp_rw [permVec_apply]
  exact Fintype.sum_equiv π.symm _ _ fun _ ↦ rfl

/-- `groupLassoReg` is invariant under all elementwise sign flips. -/
theorem groupLassoReg_signFlip {m : ℕ} (s : Fin m → Bool) (w : EuclideanSpace ℝ (Fin m)) :
    groupLassoReg (signFlip s w) = groupLassoReg w := by
  rw [groupLassoReg_def, groupLassoReg_def, (signFlip s).norm_map]

/-- `groupLassoReg` is invariant under all coordinate permutations. -/
theorem groupLassoReg_permVec {m : ℕ} (π : Equiv.Perm (Fin m)) (w : EuclideanSpace ℝ (Fin m)) :
    groupLassoReg (permVec π w) = groupLassoReg w := by
  rw [groupLassoReg_def, groupLassoReg_def, (permVec π).norm_map]

/-! ### Finite polynomial moments for Ridge, Lasso, and Group Lasso -/

/-- Euclidean norm is bounded by the `ℓ¹` lasso regularizer: `‖w‖ ≤ lassoReg w`. -/
theorem norm_le_lassoReg {m : ℕ} (w : EuclideanSpace ℝ (Fin m)) : ‖w‖ ≤ lassoReg w := by
  have hsq : ‖w‖ ^ 2 ≤ (lassoReg w) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, lassoReg_def]
    simp only [Real.norm_eq_abs]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i : Fin m ↦ |w.ofLp i|)
      fun i _ ↦ abs_nonneg _
  have hnn : 0 ≤ lassoReg w := by
    rw [lassoReg_def]
    exact Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  nlinarith [norm_nonneg w]

/-- All polynomial moments `‖w‖ ^ k * exp (-ridgeReg w)` are integrable. -/
theorem integrable_norm_pow_mul_exp_neg_ridgeReg (m k : ℕ) :
    Integrable (fun w : EuclideanSpace ℝ (Fin m) ↦ ‖w‖ ^ k * Real.exp (-ridgeReg w)) volume := by
  have hk_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hint :=
    (isHomogeneousReg_ridgeReg m).integrable_exp_neg_mul (by norm_num : (0 : ℝ) < 1 / 2)
  refine (hint.const_mul ((k.factorial : ℝ) * 2 ^ k * Real.exp (1 / 4 : ℝ))).mono' ?_
    (Filter.Eventually.of_forall fun w ↦ ?_)
  · have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin m) ↦
        ‖w‖ ^ k * Real.exp (-ridgeReg w)) := by
      have heq : (fun w : EuclideanSpace ℝ (Fin m) ↦ ‖w‖ ^ k * Real.exp (-ridgeReg w)) =
          fun w ↦ ‖w‖ ^ k * Real.exp (-((1 / 2 : ℝ) * ‖w‖ ^ 2)) := by
        ext w; rw [ridgeReg_def]
      rw [heq]; fun_prop
    exact hcont.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity)]
    have hpow : ‖w‖ ^ k ≤ (k.factorial : ℝ) * 2 ^ k * Real.exp (‖w‖ / 2) := by
      have h := Real.pow_div_factorial_le_exp (‖w‖ / 2) (by positivity) k
      calc
        ‖w‖ ^ k = (k.factorial : ℝ) * 2 ^ k * ((‖w‖ / 2) ^ k / (k.factorial : ℝ)) := by
          rw [div_pow]; field_simp [hk_pos.ne']
        _ ≤ (k.factorial : ℝ) * 2 ^ k * Real.exp (‖w‖ / 2) := by gcongr
    have hexp : Real.exp (‖w‖ / 2) * Real.exp (-ridgeReg w) ≤
        Real.exp (1 / 4 : ℝ) * Real.exp (-(1 / 2 : ℝ) * ridgeReg w) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, ridgeReg_def]
      nlinarith [sq_nonneg (‖w‖ - 1)]
    calc
      ‖w‖ ^ k * Real.exp (-ridgeReg w)
          ≤ ((k.factorial : ℝ) * 2 ^ k * Real.exp (‖w‖ / 2)) * Real.exp (-ridgeReg w) := by
        gcongr
      _ = (k.factorial : ℝ) * 2 ^ k * (Real.exp (‖w‖ / 2) * Real.exp (-ridgeReg w)) := by ring
      _ ≤ (k.factorial : ℝ) * 2 ^ k *
            (Real.exp (1 / 4 : ℝ) * Real.exp (-(1 / 2 : ℝ) * ridgeReg w)) := by gcongr
      _ = (k.factorial : ℝ) * 2 ^ k * Real.exp (1 / 4 : ℝ) *
            Real.exp (-(1 / 2 : ℝ) * ridgeReg w) := by ring

/-- All polynomial moments `‖w‖ ^ k * exp (-groupLassoReg w)` are integrable. -/
theorem integrable_norm_pow_mul_exp_neg_groupLassoReg (m k : ℕ) :
    Integrable (fun w : EuclideanSpace ℝ (Fin m) ↦ ‖w‖ ^ k * Real.exp (-groupLassoReg w))
      volume := by
  have hk_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  refine ((isHomogeneousReg_groupLassoReg m).integrable_exp_neg_mul
    (by norm_num : (0 : ℝ) < 1 / 2)).const_mul ((k.factorial : ℝ) * 2 ^ k) |>.mono' ?_
    (Filter.Eventually.of_forall fun w ↦ ?_)
  · have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin m) ↦
        ‖w‖ ^ k * Real.exp (-groupLassoReg w)) := by
      have heq : (fun w : EuclideanSpace ℝ (Fin m) ↦ ‖w‖ ^ k * Real.exp (-groupLassoReg w)) =
          fun w ↦ ‖w‖ ^ k * Real.exp (-‖w‖) := by
        ext w; rw [groupLassoReg_def]
      rw [heq]; fun_prop
    exact hcont.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity)]
    have hpow : ‖w‖ ^ k ≤ (k.factorial : ℝ) * 2 ^ k * Real.exp (‖w‖ / 2) := by
      have h := Real.pow_div_factorial_le_exp (‖w‖ / 2) (by positivity) k
      calc
        ‖w‖ ^ k = (k.factorial : ℝ) * 2 ^ k * ((‖w‖ / 2) ^ k / (k.factorial : ℝ)) := by
          rw [div_pow]; field_simp [hk_pos.ne']
        _ ≤ (k.factorial : ℝ) * 2 ^ k * Real.exp (‖w‖ / 2) := by gcongr
    calc
      ‖w‖ ^ k * Real.exp (-groupLassoReg w)
          ≤ ((k.factorial : ℝ) * 2 ^ k * Real.exp (‖w‖ / 2)) * Real.exp (-groupLassoReg w) := by
        gcongr
      _ = (k.factorial : ℝ) * 2 ^ k * Real.exp (-(1 / 2 : ℝ) * groupLassoReg w) := by
        rw [mul_assoc, ← Real.exp_add, groupLassoReg_def]
        congr 2
        ring

/-- All polynomial moments `‖w‖ ^ k * exp (-lassoReg w)` are integrable. -/
theorem integrable_norm_pow_mul_exp_neg_lassoReg (m k : ℕ) :
    Integrable (fun w : EuclideanSpace ℝ (Fin m) ↦ ‖w‖ ^ k * Real.exp (-lassoReg w)) volume := by
  refine (integrable_norm_pow_mul_exp_neg_groupLassoReg m k).mono' ?_
    (Filter.Eventually.of_forall fun w ↦ ?_)
  · have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin m) ↦
        ‖w‖ ^ k * Real.exp (-lassoReg w)) := by
      have heq : (fun w : EuclideanSpace ℝ (Fin m) ↦ ‖w‖ ^ k * Real.exp (-lassoReg w)) =
          fun w ↦ ‖w‖ ^ k * Real.exp (-∑ i : Fin m, |w.ofLp i|) := by
        ext w; rw [lassoReg_def]
      rw [heq]
      fun_prop
    exact hcont.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity), groupLassoReg_def]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (norm_le_lassoReg w)))
      (by positivity)

end Papers.arxiv_2501_11280

end
