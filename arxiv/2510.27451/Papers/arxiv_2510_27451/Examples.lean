module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karol Bołbotowski, "Bi-martingale optimal
   transport and its applications", arXiv:2510.27451, https://arxiv.org/abs/2510.27451v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27451.ConicFormulation
public import Papers.arxiv_2510_27451.NonUniquenessExample

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Planar Convex-Dominance Benchmark: Unit Square and Five-Point Atomic Measure

This module formalizes Example `\label{ex:conv_dom}` in Subsection `\label{ssec:conic}` (Section
`\label{sec:examples}`) of Karol Bołbotowski, *"Bi-martingale optimal transport and its
applications"* (`arXiv:2510.27451v1`), proved under standard Lean axioms:

1. **Planar data**: the uniform distribution
   `\mu = \mathcal{L}^2 \mres [-1/2, 1/2]^2` on the centered unit square `unitSquare`, the
   five-point atomic distribution `\nu` supported on `\{(\pm 2/5, 0), (0, \pm 2/5), (0, 0)\}`,
   and the regular `121 \times 121` mesh discretization `\mu_{121}` (`squareMeshMu121`, identified
   as a uniform `discreteMarginal` via `squareMeshMu121_eq_discreteMarginal`).
2. **Exact means and second moments**: `measureMean_squareUnifMu`, `probMoment_two_squareUnifMu`
   (`m_2(\mu) = 1/6`), `measureMean_fivePointNu`, `probMoment_two_fivePointNu`
   (`m_2(\nu) = 16/125`), `measureMean_squareMeshMu121`, and `probMoment_two_squareMeshMu121`
   (`m_2(\mu_{121}) = 61/360`).
3. **Mutual convex-order non-comparability and convex-order index**:
   `not_convexOrder_squareUnifMu_fivePointNu` (`\mu \not\preceq_c \nu`),
   `not_convexOrder_fivePointNu_squareUnifMu` (`\nu \not\preceq_c \mu`), and
   `convexOrderIndex_fivePointNu_squareUnifMu_mem_Ioo` (`-1 < \alpha_{\succeq_c}(\nu \mid \mu) <
   1`).

## Main declarations

* `Papers.arxiv_2510_27451.unitSquare`, `Papers.arxiv_2510_27451.squareUnifMu`,
  `Papers.arxiv_2510_27451.fivePointNu`, `Papers.arxiv_2510_27451.gridCoord`,
  `Papers.arxiv_2510_27451.squareMeshPoint`, `Papers.arxiv_2510_27451.squareMeshMu121`:
  centered unit square, uniform measure, five-point atomic measure, and `121 \times 121` mesh
  discretization.
* `Papers.arxiv_2510_27451.probMoment_two_squareUnifMu`,
  `Papers.arxiv_2510_27451.probMoment_two_fivePointNu`,
  `Papers.arxiv_2510_27451.probMoment_two_squareMeshMu121`: exact second-moment evaluations
  `1/6`, `16/125`, and `61/360`.
* `Papers.arxiv_2510_27451.not_convexOrder_squareUnifMu_fivePointNu`,
  `Papers.arxiv_2510_27451.not_convexOrder_fivePointNu_squareUnifMu`,
  `Papers.arxiv_2510_27451.convexOrderIndex_fivePointNu_squareUnifMu_mem_Ioo`: mutual
  non-comparability in convex order and strict interiority of `\alpha_{\succeq_c}(\nu \mid \mu)`.

## Source correspondence

* Section `\label{sec:examples}`, Subsection `\label{ssec:conic}`, Example `\label{ex:conv_dom}`.

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2510_27451

section ExConvDom

private abbrev E2' : Type := EuclideanSpace ℝ (Fin 2)

private lemma finset_sum_range_nat_cast (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma finset_sum_range_nat_cast_sq (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 = ((n : ℝ) - 1) * (n : ℝ) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Centered unit square `Q = [-1/2, 1/2]^2 \subset \mathbb{R}^2`. -/
def unitSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) |
    x 0 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ∧ x 1 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)}

/-- Uniform distribution `\mu = \mathcal{L}^2 \mres Q` on the centered unit square. -/
noncomputable def squareUnifMu : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict unitSquare

/-- Five-point atomic distribution
`\nu = \frac{1}{5}(\delta_{(2/5,0)} + \delta_{(-2/5,0)} + \delta_{(0,2/5)} +
\delta_{(0,-2/5)} + \delta_{(0,0)})`. -/
noncomputable def fivePointNu : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (5 : ℝ≥0∞)⁻¹ •
    (Measure.dirac ((2 / 5 : ℝ) • e1) + Measure.dirac ((-(2 / 5 : ℝ)) • e1) +
      Measure.dirac ((2 / 5 : ℝ) • e2) + Measure.dirac ((-(2 / 5 : ℝ)) • e2) +
      Measure.dirac 0)

/-- One-dimensional grid coordinate `-1/2 + i / 120` for `i \in \{0, \dots, 120\}` in the
`121 \times 121` mesh discretization of `unitSquare`. -/
noncomputable def gridCoord (i : Fin 121) : ℝ := -(1 / 2 : ℝ) + (i : ℝ) / 120

/-- Two-dimensional grid point `(gridCoord i, gridCoord j)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def squareMeshPoint (i j : Fin 121) : EuclideanSpace ℝ (Fin 2) :=
  gridCoord i • e1 + gridCoord j • e2

/-- Regular `121 \times 121` mesh discretization `\mu_{121}` of `squareUnifMu`. -/
noncomputable def squareMeshMu121 : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ∑ i : Fin 121, ∑ j : Fin 121, (14641 : ℝ≥0∞)⁻¹ • Measure.dirac (squareMeshPoint i j)

private noncomputable def e2ToProd : E2' ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.piFinTwo fun _ ↦ ℝ)

private lemma e2ToProd_symm_apply (p : ℝ × ℝ) : e2ToProd.symm p = p.1 • e1 + p.2 • e2 := by
  ext i; fin_cases i
  · change p.1 = p.1 * e1 0 + p.2 * e2 0; simp [e1_coord, e2_coord]
  · change p.2 = p.1 * e1 1 + p.2 * e2 1; simp [e1_coord, e2_coord]

private lemma e2ToProd_symm_continuous : Continuous e2ToProd.symm := by
  rw [show e2ToProd.symm = fun p : ℝ × ℝ ↦ p.1 • e1 + p.2 • e2 from funext e2ToProd_symm_apply]
  fun_prop

private lemma measurePreserving_e2ToProd :
    MeasurePreserving e2ToProd (volume : Measure E2') (volume : Measure (ℝ × ℝ)) :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (volume_preserving_piFinTwo fun _ ↦ ℝ)

private lemma e2ToProd_preimage_box (a b : ℝ) :
    e2ToProd ⁻¹' (Set.Icc a b ×ˢ Set.Icc a b) =
      {x : E2' | x 0 ∈ Set.Icc a b ∧ x 1 ∈ Set.Icc a b} := rfl

private lemma unitSquare_measurableSet : MeasurableSet unitSquare := by
  change MeasurableSet {x : E2' | x 0 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ∧
    x 1 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)}
  rw [← e2ToProd_preimage_box]
  exact e2ToProd.measurable (measurableSet_Icc.prod measurableSet_Icc)

private lemma volume_box {a b : ℝ} (hab : a ≤ b) :
    volume {x : E2' | x 0 ∈ Set.Icc a b ∧ x 1 ∈ Set.Icc a b} =
      ENNReal.ofReal ((b - a) * (b - a)) := by
  rw [← e2ToProd_preimage_box,
    measurePreserving_e2ToProd.measure_preimage
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
    ENNReal.ofReal_mul (sub_nonneg.mpr hab)]

private lemma squareUnifMu_eq_map :
    squareUnifMu =
      ((volume : Measure (ℝ × ℝ)).restrict
        (Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Set.Icc (-(1 / 2 : ℝ)) (1 / 2))).map
        e2ToProd.symm := by
  have hmp := measurePreserving_e2ToProd.symm
  ext s hs
  rw [squareUnifMu, Measure.restrict_apply hs, Measure.map_apply e2ToProd.symm.measurable hs,
    Measure.restrict_apply (e2ToProd.symm.measurable hs),
    ← hmp.measure_preimage (hs.inter unitSquare_measurableSet).nullMeasurableSet]
  congr 1

/-- `squareUnifMu` is a Borel probability measure on `EuclideanSpace ℝ (Fin 2)`. -/
lemma isProbabilityMeasure_squareUnifMu : IsProbabilityMeasure squareUnifMu :=
  ⟨by
    rw [squareUnifMu, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    change volume {x : E2' | x 0 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ∧
      x 1 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)} = 1
    rw [volume_box (by norm_num)]; norm_num⟩

/-- Square-integrability of the identity under `squareUnifMu`. -/
lemma memLp_two_id_squareUnifMu :
    MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2 squareUnifMu := by
  have _ := isProbabilityMeasure_squareUnifMu
  refine MemLp.of_bound continuous_id.aestronglyMeasurable 1 ?_
  rw [ae_iff, squareUnifMu, Measure.restrict_apply' unitSquare_measurableSet]
  have hsub : {x : E2' | ¬ ‖id x‖ ≤ 1} ∩ unitSquare = ∅ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, not_le, unitSquare,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hgt hx0 hx1; rw [Set.mem_Icc] at hx0 hx1
    have hsq : ‖x‖ ^ 2 ≤ 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      nlinarith [hx0.1, hx0.2, hx1.1, hx1.2]
    have hnorm : ‖x‖ ≤ 1 := by nlinarith [norm_nonneg x]
    exact hgt.not_ge hnorm
  rw [hsub, measure_empty]

private lemma integrable_squareUnifMu_of_continuous {g : E2' → ℝ} (hg : Continuous g) :
    Integrable g squareUnifMu := by
  rw [squareUnifMu_eq_map]
  exact (integrable_map_measure hg.aestronglyMeasurable e2ToProd.symm.measurable.aemeasurable).mpr
    ((hg.comp e2ToProd_symm_continuous).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc))

private lemma integral_squareUnifMu_eq_prod {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E2' → G} (hg : Continuous g) :
    ∫ z, g z ∂squareUnifMu =
      ∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
        ∫ y in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), g (x • e1 + y • e2) := by
  rw [squareUnifMu_eq_map,
    integral_map e2ToProd.symm.measurable.aemeasurable hg.aestronglyMeasurable]
  have hint : Integrable (fun p : ℝ × ℝ ↦ g (e2ToProd.symm p))
      ((volume : Measure (ℝ × ℝ)).restrict
        (Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Set.Icc (-(1 / 2 : ℝ)) (1 / 2))) :=
    (hg.comp e2ToProd_symm_continuous).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  rw [Measure.volume_eq_prod, setIntegral_prod _ hint]
  simp_rw [e2ToProd_symm_apply]

/-- `squareUnifMu` is centered (`measureMean squareUnifMu = 0`). -/
theorem measureMean_squareUnifMu : measureMean squareUnifMu = 0 := by
  rw [measureMean_def]
  change ∫ z, id z ∂squareUnifMu = 0
  rw [integral_squareUnifMu_eq_prod continuous_id]
  have h0 : ∀ x : ℝ, ∫ y in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), (x • e1 + y • e2) = x • e1 :=
    fun x ↦ by
      have hx_int : IntegrableOn (fun _ : ℝ ↦ x • e1) (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) volume :=
        integrableOn_const (by simp)
      have hy_int : IntegrableOn (fun y : ℝ ↦ y • e2) (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) volume :=
        Continuous.integrableOn_Icc (by fun_prop)
      rw [integral_add hx_int hy_int, setIntegral_const, Measure.real, Real.volume_Icc,
        Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
        ← intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_smul_const, integral_id]; norm_num
  dsimp only [id_eq]; simp_rw [h0]
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_smul_const, integral_id]; norm_num

/-- Exact second moment `m_2(\mu) = 1/6` of `squareUnifMu`. -/
theorem probMoment_two_squareUnifMu : probMoment squareUnifMu 2 = 1 / 6 := by
  rw [probMoment_two_eq,
    integral_squareUnifMu_eq_prod (g := fun x : E2' ↦ ‖x‖ ^ 2) (continuous_norm.pow 2)]
  have hpt : ∀ x y : ℝ, ‖x • e1 + y • e2‖ ^ 2 = x ^ 2 + y ^ 2 := fun x y ↦ by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, e1_coord, e2_coord]
  simp_rw [hpt]
  have h_inner : ∀ x : ℝ,
      ∫ y in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), (x ^ 2 + y ^ 2) = x ^ 2 + 1 / 12 := fun x ↦ by
    rw [integral_add (integrableOn_const (by simp)) ((continuous_pow 2).integrableOn_Icc),
      setIntegral_const, Measure.real, Real.volume_Icc,
      Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le (by norm_num), integral_pow]; norm_num
  simp_rw [h_inner]
  rw [integral_add ((continuous_pow 2).integrableOn_Icc) (integrableOn_const (by simp)),
    setIntegral_const, Measure.real, Real.volume_Icc,
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (by norm_num), integral_pow]; norm_num

private lemma integrable_fivePointNu {G : Type*} [NormedAddCommGroup G]
    (f : E2' → G) : Integrable f fivePointNu := by
  dsimp only [fivePointNu]
  have hd : ∀ a : E2', Integrable f (Measure.dirac a) := fun _ ↦ integrable_dirac eNorm_lt_top
  exact ((((hd _).add_measure (hd _)).add_measure (hd _)).add_measure (hd _)).add_measure (hd _)
    |>.smul_measure (by simp)

private lemma integral_fivePointNu {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (f : E2' → G) :
    ∫ z, f z ∂fivePointNu =
      (5 : ℝ)⁻¹ • (f ((2 / 5 : ℝ) • e1) + f ((-(2 / 5 : ℝ)) • e1) +
        f ((2 / 5 : ℝ) • e2) + f ((-(2 / 5 : ℝ)) • e2) + f 0) := by
  dsimp only [fivePointNu]
  have hd : ∀ a : E2', Integrable f (Measure.dirac a) := fun _ ↦ integrable_dirac eNorm_lt_top
  rw [integral_smul_measure,
    integral_add_measure ((((hd _).add_measure (hd _)).add_measure (hd _)).add_measure (hd _))
      (hd _),
    integral_add_measure (((hd _).add_measure (hd _)).add_measure (hd _)) (hd _),
    integral_add_measure ((hd _).add_measure (hd _)) (hd _),
    integral_add_measure (hd _) (hd _),
    integral_dirac, integral_dirac, integral_dirac, integral_dirac, integral_dirac]; simp

/-- `fivePointNu` is a Borel probability measure. -/
lemma isProbabilityMeasure_fivePointNu : IsProbabilityMeasure fivePointNu :=
  ⟨by
    simp only [fivePointNu, smul_apply, add_apply, smul_eq_mul, measure_univ]
    rw [show (1 : ℝ≥0∞) + 1 + 1 + 1 + 1 = 5 by norm_num,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩

/-- Square-integrability of the identity under `fivePointNu`. -/
lemma memLp_two_id_fivePointNu :
    MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2 fivePointNu :=
  (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).mpr
    (integrable_fivePointNu _)

/-- `fivePointNu` is centered (`measureMean fivePointNu = 0`). -/
theorem measureMean_fivePointNu : measureMean fivePointNu = 0 := by
  rw [measureMean_def, integral_fivePointNu]
  change (5 : ℝ)⁻¹ • ((2 / 5 : ℝ) • e1 + (-(2 / 5 : ℝ)) • e1 +
    (2 / 5 : ℝ) • e2 + (-(2 / 5 : ℝ)) • e2 + 0) = 0; module

/-- Exact second moment `m_2(\nu) = 16/125` of `fivePointNu`. -/
theorem probMoment_two_fivePointNu : probMoment fivePointNu 2 = 16 / 125 := by
  rw [probMoment_two_eq, integral_fivePointNu]; simp [norm_smul, norm_e1, norm_e2]; norm_num

/-- `squareUnifMu` is not dominated by `fivePointNu` in convex order (`\mu \not\preceq_c \nu`),
since `m_2(\nu) = 16/125 < 1/6 = m_2(\mu)`. -/
theorem not_convexOrder_squareUnifMu_fivePointNu : ¬ ConvexOrder squareUnifMu fivePointNu := by
  intro hcx
  have _ := isProbabilityMeasure_squareUnifMu
  have _ := isProbabilityMeasure_fivePointNu
  have hle := hcx.integral_le (f := fun x : E2' ↦ ‖x‖ ^ 2)
    (by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
        simpa [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] using
          norm_add_le (a • x) (b • y)
      have hsq2 : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
        simpa only [smul_eq_mul] using (convexOn_pow 2).2 (Set.mem_Ici.mpr (norm_nonneg x))
          (Set.mem_Ici.mpr (norm_nonneg y)) ha hb hab
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq2)
    (continuous_norm.pow 2)
    (integrable_squareUnifMu_of_continuous (continuous_norm.pow 2))
    (integrable_fivePointNu (fun x : E2' ↦ ‖x‖ ^ 2))
  rw [← probMoment_two_eq, ← probMoment_two_eq, probMoment_two_squareUnifMu,
    probMoment_two_fivePointNu] at hle; norm_num at hle

private lemma max_sub_eq_sup (a b c : ℝ) :
    max 0 (max a b - c) = max (max 0 (a - c)) (max 0 (b - c)) := by
  refine le_antisymm (max_le (le_trans (le_max_left 0 _) (le_max_left _ _)) ?_)
    (max_le (max_le (le_max_left 0 _)
        (le_trans (sub_le_sub_right (le_max_left a b) c) (le_max_right 0 _)))
      (max_le (le_max_left 0 _)
        (le_trans (sub_le_sub_right (le_max_right a b) c) (le_max_right 0 _))))
  rcases le_total a b with hab | hab
  · rw [max_eq_right hab]; exact le_max_of_le_right (le_max_right 0 _)
  · rw [max_eq_left hab]; exact le_max_of_le_left (le_max_right 0 _)

private lemma integral_h1d_Icc :
    ∫ t in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), max 0 (|t| - 3 / 10) = 1 / 25 := by
  let h1d : ℝ → ℝ := fun t ↦ max 0 (|t| - 3 / 10)
  have h1d_cont : Continuous h1d := by dsimp only [h1d]; fun_prop
  have hi1 : ∫ t in (-(1 / 2 : ℝ))..(-(3 / 10)), h1d t = 1 / 50 := by
    have hcongr : ∫ t in (-(1 / 2 : ℝ))..(-(3 / 10)), h1d t =
        ∫ t in (-(1 / 2 : ℝ))..(-(3 / 10)), (-t - 3 / 10) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ -(3 / 10)), Set.mem_Icc] at ht
      dsimp only [h1d]; rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
    have hderiv : ∀ t ∈ Set.uIcc (-(1 / 2 : ℝ)) (-(3 / 10)),
        HasDerivAt (fun u : ℝ ↦ -(u ^ 2 / 2) - 3 / 10 * u) (-t - 3 / 10) t := fun t _ ↦ by
      have h2 := (((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const (2 : ℝ)).neg.sub
        ((hasDerivAt_id t).const_mul (3 / 10 : ℝ))
      exact (h2.congr_deriv (by dsimp; ring)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ by dsimp; ring)
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_neg.sub continuous_const).intervalIntegrable _ _)]; norm_num
  have hi2 : ∫ t in (-(3 / 10 : ℝ))..(3 / 10), h1d t = 0 := by
    have hcongr : ∫ t in (-(3 / 10 : ℝ))..(3 / 10), h1d t =
        ∫ _ in (-(3 / 10 : ℝ))..(3 / 10), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : -(3 / 10 : ℝ) ≤ 3 / 10), Set.mem_Icc] at ht
      dsimp only [h1d]
      exact max_eq_left (by linarith [abs_le.mpr ⟨(by linarith : -(3 / 10) ≤ t), ht.2⟩])
    rw [hcongr, intervalIntegral.integral_zero]
  have hi3 : ∫ t in (3 / 10 : ℝ)..(1 / 2), h1d t = 1 / 50 := by
    have hcongr : ∫ t in (3 / 10 : ℝ)..(1 / 2), h1d t =
        ∫ t in (3 / 10 : ℝ)..(1 / 2), (t - 3 / 10) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (3 / 10 : ℝ) ≤ 1 / 2), Set.mem_Icc] at ht
      dsimp only [h1d]; rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
    have hderiv : ∀ t ∈ Set.uIcc (3 / 10 : ℝ) (1 / 2),
        HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2 - 3 / 10 * u) (t - 3 / 10) t := fun t _ ↦ by
      have h2 := (((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const (2 : ℝ)).sub
        ((hasDerivAt_id t).const_mul (3 / 10 : ℝ))
      exact (h2.congr_deriv (by dsimp; ring)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ by dsimp; ring)
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_id.sub continuous_const).intervalIntegrable _ _)]; norm_num
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2),
    ← intervalIntegral.integral_add_adjacent_intervals
      (h1d_cont.intervalIntegrable (-(1 / 2)) (-(3 / 10)))
      (h1d_cont.intervalIntegrable (-(3 / 10)) (1 / 2)),
    ← intervalIntegral.integral_add_adjacent_intervals
      (h1d_cont.intervalIntegrable (-(3 / 10)) (3 / 10))
      (h1d_cont.intervalIntegrable (3 / 10) (1 / 2))]
  change (∫ t in (-(1 / 2 : ℝ))..(-(3 / 10)), h1d t) +
    ((∫ t in (-(3 / 10 : ℝ))..(3 / 10), h1d t) + ∫ t in (3 / 10 : ℝ)..(1 / 2), h1d t) = 1 / 25
  rw [hi1, hi2, hi3]; norm_num

private lemma integral_phi_squareUnifMu :
    ∫ x : E2', (max 0 (|x 0| - 3 / 10) + max 0 (|x 1| - 3 / 10)) ∂squareUnifMu = 2 / 25 := by
  let h1d : ℝ → ℝ := fun t ↦ max 0 (|t| - 3 / 10)
  let φ : E2' → ℝ := fun x ↦ h1d (x 0) + h1d (x 1)
  have h1d_cont : Continuous h1d := by dsimp only [h1d]; fun_prop
  have hφ_cont : Continuous φ :=
    (h1d_cont.comp (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).add
      (h1d_cont.comp (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)
  change ∫ x : E2', φ x ∂squareUnifMu = 2 / 25
  rw [integral_squareUnifMu_eq_prod hφ_cont]
  have hpt : ∀ x y : ℝ, φ (x • e1 + y • e2) = h1d x + h1d y := fun x y ↦ by
    simp [φ, e1_coord, e2_coord]
  simp_rw [hpt]
  have h_inner : ∀ x : ℝ,
      ∫ y in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), (h1d x + h1d y) = h1d x + 1 / 25 := fun x ↦ by
    rw [integral_add (integrableOn_const (by simp)) (h1d_cont.integrableOn_Icc),
      setIntegral_const, Measure.real, Real.volume_Icc, integral_h1d_Icc]; norm_num
  simp_rw [h_inner]
  rw [integral_add (h1d_cont.integrableOn_Icc) (integrableOn_const (by simp)),
    setIntegral_const, Measure.real, Real.volume_Icc, integral_h1d_Icc]; norm_num

/-- `fivePointNu` is not dominated by `squareUnifMu` in convex order (`\nu \not\preceq_c \mu`),
witnessed by `\psi(x) = \max(0, \max(|x_1|, |x_2|) - 3/10)` with `\int \psi\,\mathrm{d}\nu =
2/25 > \int \psi\,\mathrm{d}\mu`. -/
theorem not_convexOrder_fivePointNu_squareUnifMu : ¬ ConvexOrder fivePointNu squareUnifMu := by
  let ψ : E2' → ℝ := fun x ↦ max 0 (max |x 0| |x 1| - 3 / 10)
  let h1d : ℝ → ℝ := fun t ↦ max 0 (|t| - 3 / 10)
  let φ : E2' → ℝ := fun x ↦ h1d (x 0) + h1d (x 1)
  have h1d_conv : ConvexOn ℝ Set.univ h1d := by
    have habs : ConvexOn ℝ Set.univ (fun t : ℝ ↦ |t| - 3 / 10) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
      calc |a * x + b * y| - 3 / 10
          ≤ |a * x| + |b * y| - (a + b) * (3 / 10) := by
            linarith [abs_add_le (a * x) (b * y), hab]
        _ = a * (|x| - 3 / 10) + b * (|y| - 3 / 10) := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]; ring
    exact (convexOn_const 0 convex_univ).sup habs
  have hψ_eq : ψ = (fun x : E2' ↦ h1d (x 0)) ⊔ (fun x : E2' ↦ h1d (x 1)) := by
    ext x; exact max_sub_eq_sup |x 0| |x 1| (3 / 10)
  have hψ_conv : ConvexOn ℝ Set.univ ψ := by
    rw [hψ_eq]; exact (h1d_conv.comp_linearMap (EuclideanSpace.projₗ 0)).sup
      (h1d_conv.comp_linearMap (EuclideanSpace.projₗ 1))
  have hψ_cont : Continuous ψ := by dsimp only [ψ]; fun_prop
  have hφ_cont : Continuous φ := by
    have hc : Continuous h1d := by dsimp only [h1d]; fun_prop
    exact (hc.comp (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).add
      (hc.comp (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)
  have h_nu : ∫ x, ψ x ∂fivePointNu = 2 / 25 := by
    rw [integral_fivePointNu]; simp [ψ, e1_coord, e2_coord]; norm_num
  have hdiff_nn : ∀ x : E2', 0 ≤ φ x - ψ x := fun x ↦ by
    rw [hψ_eq]; change 0 ≤ φ x - max (h1d (x 0)) (h1d (x 1))
    have hle : max (h1d (x 0)) (h1d (x 1)) ≤ φ x :=
      max_le (le_add_of_nonneg_right (le_max_left 0 _)) (le_add_of_nonneg_left (le_max_left 0 _))
    linarith
  let B : Set E2' :=
    {x : E2' | x 0 ∈ Set.Icc (7 / 20 : ℝ) (1 / 2) ∧ x 1 ∈ Set.Icc (7 / 20 : ℝ) (1 / 2)}
  have hB_meas : MeasurableSet B := by
    change MeasurableSet {x : E2' | x 0 ∈ Set.Icc (7 / 20 : ℝ) (1 / 2) ∧
      x 1 ∈ Set.Icc (7 / 20 : ℝ) (1 / 2)}
    rw [← e2ToProd_preimage_box]
    exact e2ToProd.measurable (measurableSet_Icc.prod measurableSet_Icc)
  have hB_sub : B ⊆ unitSquare := fun x hx ↦ by
    simp only [B, unitSquare, Set.mem_ofPred_eq, Set.mem_Icc] at hx ⊢
    exact ⟨⟨by linarith [hx.1.1], hx.1.2⟩, ⟨by linarith [hx.2.1], hx.2.2⟩⟩
  have hB_vol : squareUnifMu B = ENNReal.ofReal (9 / 400) := by
    rw [squareUnifMu, Measure.restrict_apply hB_meas, Set.inter_eq_left.mpr hB_sub,
      volume_box (by norm_num)]; norm_num
  have hB_low : ∀ x ∈ B, (1 / 20 : ℝ) ≤ φ x - ψ x := fun x hx ↦ by
    have hv0 : h1d (x 0) = x 0 - 3 / 10 := by
      dsimp only [h1d]
      rw [abs_of_nonneg (by linarith [hx.1.1]), max_eq_right (by linarith [hx.1.1])]
    have hv1 : h1d (x 1) = x 1 - 3 / 10 := by
      dsimp only [h1d]
      rw [abs_of_nonneg (by linarith [hx.2.1]), max_eq_right (by linarith [hx.2.1])]
    have hψ_le : ψ x ≤ φ x - 1 / 20 := by
      rw [hψ_eq]; change max (h1d (x 0)) (h1d (x 1)) ≤ φ x - 1 / 20; rw [hv0, hv1]
      exact max_le (by linarith [hx.2.1]) (by linarith [hx.1.1])
    linarith
  have h_pos_diff : 0 < ∫ x, (φ x - ψ x) ∂squareUnifMu := by
    have h1 : (9 / 8000 : ℝ) ≤ ∫ x in B, (φ x - ψ x) ∂squareUnifMu := by
      have hmono := setIntegral_mono_on
        (integrableOn_const (hs := by rw [hB_vol]; exact ENNReal.ofReal_ne_top))
        (integrable_squareUnifMu_of_continuous (hφ_cont.sub hψ_cont)).integrableOn
        hB_meas hB_low
      rw [setIntegral_const, Measure.real, hB_vol, ENNReal.toReal_ofReal (by norm_num),
        smul_eq_mul] at hmono
      change (9 / 400 : ℝ) * (1 / 20) ≤ ∫ x in B, (φ x - ψ x) ∂squareUnifMu at hmono; linarith
    have h2 : ∫ x in B, (φ x - ψ x) ∂squareUnifMu ≤ ∫ x, (φ x - ψ x) ∂squareUnifMu :=
      setIntegral_le_integral (s := B)
        (integrable_squareUnifMu_of_continuous (hφ_cont.sub hψ_cont)) (ae_of_all _ hdiff_nn)
    linarith
  rw [integral_sub (integrable_squareUnifMu_of_continuous hφ_cont)
    (integrable_squareUnifMu_of_continuous hψ_cont), integral_phi_squareUnifMu] at h_pos_diff
  intro hcx
  have _ := isProbabilityMeasure_fivePointNu
  have _ := isProbabilityMeasure_squareUnifMu
  have hle := hcx.integral_le hψ_conv hψ_cont (integrable_fivePointNu ψ)
    (integrable_squareUnifMu_of_continuous hψ_cont)
  linarith

/-- The convex-order index `\alpha_{\succeq_c}(\nu \mid \mu)` of `fivePointNu` relative to
`squareUnifMu` lies strictly inside `(-1, 1)`. -/
theorem convexOrderIndex_fivePointNu_squareUnifMu_mem_Ioo :
    -1 < convexOrderIndex fivePointNu squareUnifMu ∧
      convexOrderIndex fivePointNu squareUnifMu < 1 := by
  have _ := isProbabilityMeasure_squareUnifMu
  have _ := isProbabilityMeasure_fivePointNu
  have hmean : measureMean squareUnifMu = measureMean fivePointNu :=
    measureMean_squareUnifMu.trans measureMean_fivePointNu.symm
  have hne : squareUnifMu ≠ fivePointNu := fun heq ↦ by
    have hm := congrArg (fun η : Measure E2' ↦ probMoment η 2) heq
    rw [probMoment_two_squareUnifMu, probMoment_two_fivePointNu] at hm; norm_num at hm
  have hicc := convexOrderIndex_mem_Icc memLp_two_id_squareUnifMu memLp_two_id_fivePointNu hmean
  have hne1 := (convexOrderIndex_eq_one_iff memLp_two_id_squareUnifMu memLp_two_id_fivePointNu
    hmean hne).not.mpr not_convexOrder_squareUnifMu_fivePointNu
  have hnem1 := (convexOrderIndex_eq_neg_one_iff memLp_two_id_squareUnifMu
    memLp_two_id_fivePointNu hmean hne).not.mpr not_convexOrder_fivePointNu_squareUnifMu
  exact ⟨lt_of_le_of_ne hicc.1 (Ne.symm hnem1), lt_of_le_of_ne hicc.2 hne1⟩

/-- Identification of `squareMeshMu121` as a uniform `discreteMarginal` on `Fin 121 × Fin 121`
with weights `1 / 14641`. -/
theorem squareMeshMu121_eq_discreteMarginal :
    squareMeshMu121 =
      discreteMarginal (fun ij : Fin 121 × Fin 121 ↦ squareMeshPoint ij.1 ij.2)
        (fun _ ↦ (14641 : ℝ)⁻¹) := by
  rw [squareMeshMu121, discreteMarginal_def, Fintype.sum_prod_type]
  have hw : ENNReal.ofReal ((14641 : ℝ)⁻¹) = (14641 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  simp_rw [hw]

/-- The `121 \times 121` mesh discretization `squareMeshMu121` is a Borel probability measure. -/
lemma isProbabilityMeasure_squareMeshMu121 : IsProbabilityMeasure squareMeshMu121 := by
  rw [squareMeshMu121_eq_discreteMarginal]
  refine isProbabilityMeasure_discreteMarginal _ (fun _ ↦ by norm_num) ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- Square-integrability of the identity under `squareMeshMu121`. -/
lemma memLp_two_id_squareMeshMu121 :
    MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2 squareMeshMu121 := by
  rw [squareMeshMu121_eq_discreteMarginal]
  exact (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).mpr
    (integrable_discreteMarginal _ _ _)

/-- `squareMeshMu121` is centered (`measureMean squareMeshMu121 = 0`). -/
theorem measureMean_squareMeshMu121 : measureMean squareMeshMu121 = 0 := by
  have hsum_gc : ∑ i : Fin 121, gridCoord i = 0 := by
    dsimp only [gridCoord]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ -(1 / 2 : ℝ) + (k : ℝ) / 120) 121]
    simp only [Finset.sum_add_distrib, ← Finset.sum_div,
      finset_sum_range_nat_cast 121, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num
  rw [squareMeshMu121_eq_discreteMarginal,
    measureMean_discreteMarginal _ (fun _ ↦ by norm_num), Fintype.sum_prod_type]
  simp only [squareMeshPoint, smul_add, Finset.sum_add_distrib, ← Finset.smul_sum,
    ← Finset.sum_smul, hsum_gc]; simp

/-- Exact second moment `m_2(\mu_{121}) = 61/360` of the `121 \times 121` mesh discretization. -/
theorem probMoment_two_squareMeshMu121 : probMoment squareMeshMu121 2 = 61 / 360 := by
  have hsum_sq : ∑ i : Fin 121, gridCoord i ^ 2 = 121 * 61 / 720 := by
    dsimp only [gridCoord]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (-(1 / 2 : ℝ) + (k : ℝ) / 120) ^ 2) 121]
    have hcongr : ∑ k ∈ Finset.range 121, (-(1 / 2 : ℝ) + (k : ℝ) / 120) ^ 2 =
        ∑ k ∈ Finset.range 121, (1 / 4 - (k : ℝ) / 120 + (k : ℝ) ^ 2 / 14400) :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hcongr]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
      finset_sum_range_nat_cast 121, finset_sum_range_nat_cast_sq 121,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num
  have hpt : ∀ i j : Fin 121, ‖squareMeshPoint i j‖ ^ 2 = gridCoord i ^ 2 + gridCoord j ^ 2 :=
    fun i j ↦ by
      rw [norm_sq_eq_inner_e1_sq_add_inner_e2_sq]
      simp [squareMeshPoint, inner_add_right, real_inner_smul_right,
        inner_e1_e2, inner_e2_e1, norm_e1, norm_e2]
  rw [probMoment_two_eq, squareMeshMu121_eq_discreteMarginal,
    integral_discreteMarginal _ (fun _ ↦ by norm_num), Fintype.sum_prod_type]
  simp only [smul_eq_mul, hpt, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_sq]; norm_num

end ExConvDom

end Papers.arxiv_2510_27451
