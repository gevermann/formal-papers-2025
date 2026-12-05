module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnab Bhattacharyya, Weiming Feng, Piyush
   Srivastava, "Approximating the Total Variation Distance between Gaussians", arXiv:2503.11099
   (v1), https://arxiv.org/abs/2503.11099v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11099.Preliminaries

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# One-Dimensional and Diagonal Multivariate Gaussian Total Variation Bounds

Two-sided explicit total variation distance estimates between a univariate Gaussian
`gaussianReal μ v` and the standard Gaussian `gaussianReal 0 1`, product-measure subadditivity for
`probTVDist`, coordinate-product representation of diagonal multivariate Gaussians, and the
resulting polynomial sandwich bounds on
`probTVDist (multivariateGaussian μ (Matrix.diagonal d)) (multivariateGaussian 0 1)` under
standard Lean axioms.

## Main declarations

* `probTVDist_prod_right`, `probTVDist_prod_left`, `probTVDist_prod_le`, `probTVDist_pi_le_sum`:
  invariance under tensoring with a fixed probability measure and subadditivity of `probTVDist`
  across binary and finite product probability measures.
* `probTVDist_gaussianReal_std_lower`, `probTVDist_gaussianReal_std_upper`,
  `probTVDist_gaussianReal_std_bounds`: explicit two-sided bounds
  `(1 / 200) * min 1 (max |1 - v| (40 * |μ|)) ≤ probTVDist (gaussianReal μ v) (gaussianReal 0 1)`
  and `probTVDist (gaussianReal μ v) (gaussianReal 0 1) ≤ (3 * |v - 1|) / 2 + |μ| / 2` for `v ≠ 0`.
* `diagCoordScale`, `diagMaxScale`, `diagMaxScale_pos_iff`: coordinate scale `Δ_i` and maximum
  coordinate scale `Δ` for diagonal Gaussian reductions, together with positivity and order APIs.
* `multivariateGaussian_diagonal_eq_map_pi`, `probTVDist_multivariateGaussian_diagonal_eq_pi`:
  identification of `multivariateGaussian μ (Matrix.diagonal d)` with the pushforward of the
  independent coordinate product `Measure.pi` under `WithLp.toLp 2`.
* `probTVDist_multivariateGaussian_diagonal_bounds`: two-sided diagonal multivariate Gaussian
  sandwich `Δ ≤ probTVDist (multivariateGaussian μ (Matrix.diagonal d)) (multivariateGaussian 0 1)`
  and `probTVDist (multivariateGaussian μ (Matrix.diagonal d)) (multivariateGaussian 0 1) ≤
  10000 * n * Δ`.

## Source correspondence

* `arXiv:2503.11099v1` (`ms.tex`), Section 4.1 (`Discretizing Product Gaussian Distributions`,
  lines 851–860) and Appendix A (`Proofs omitted from Section 4`, lines 2182–2209):
  - `\label{lem:lower-one}` (citing Devroye–Mehrabian–Reddad): `probTVDist_gaussianReal_std_lower`,
    `probTVDist_gaussianReal_std_upper`, `probTVDist_gaussianReal_std_bounds`.
  - `\label{lem:lower}` and its coordinate/product steps: `diagCoordScale`, `diagMaxScale`,
    `diagMaxScale_pos_iff`, `probTVDist_pi_le_sum`, `multivariateGaussian_diagonal_eq_map_pi`,
    `probTVDist_multivariateGaussian_diagonal_eq_pi`,
    `probTVDist_gaussianReal_coord_sandwich`, `probTVDist_multivariateGaussian_diagonal_bounds`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal Real Matrix
open MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2503_11099

/-! ### 1. Event Lower Bounds, Pinsker Bridge, and Product-Measure Subadditivity -/

section ProductSubadditivity

private lemma abs_measureReal_sub_le_probTVDist {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {A : Set Ω} (hA : MeasurableSet A) :
    |P.real A - Q.real A| ≤ probTVDist P Q := by
  rw [probTVDist_eq_iSup_abs P Q]
  have hbdd : BddAbove (Set.range fun B : {B : Set Ω // MeasurableSet B} ↦
      |P.real B.1 - Q.real B.1|) := by
    refine ⟨2, fun _ ⟨B, hB⟩ ↦ hB ▸ ?_⟩
    have hp0 : 0 ≤ P.real B.1 := measureReal_nonneg
    have hp1 : P.real B.1 ≤ 1 := by
      simpa only [probReal_univ] using measureReal_mono (μ := P) (Set.subset_univ B.1)
    have hq0 : 0 ≤ Q.real B.1 := measureReal_nonneg
    have hq1 : Q.real B.1 ≤ 1 := by
      simpa only [probReal_univ] using measureReal_mono (μ := Q) (Set.subset_univ B.1)
    rw [abs_le]
    constructor <;> linarith
  exact le_ciSup hbdd ⟨A, hA⟩

private lemma probTVDist_le_sqrt_toReal_klDiv_div_two {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hfin : InformationTheory.klDiv P Q ≠ ∞) :
    probTVDist P Q ≤ √((InformationTheory.klDiv P Q).toReal / 2) := by
  have hetv : etvDist P Q ^ 2 ≤ 2 * InformationTheory.klDiv P Q :=
    TauCeti.etvDist_sq_le_two_mul_klDiv (μ := P) (ν := Q)
  have htop : 2 * InformationTheory.klDiv P Q ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin
  have hreal : (etvDist P Q ^ 2).toReal ≤ (2 * InformationTheory.klDiv P Q).toReal :=
    ENNReal.toReal_mono htop hetv
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hreal
  have htv_eq : tvDist P Q = (etvDist P Q).toReal := rfl
  rw [← htv_eq] at hreal
  have hsq : probTVDist P Q ^ 2 ≤ (InformationTheory.klDiv P Q).toReal / 2 := by
    rw [probTVDist_def]
    linarith
  calc
    probTVDist P Q = √(probTVDist P Q ^ 2) := (Real.sqrt_sq (probTVDist_nonneg P Q)).symm
    _ ≤ √((InformationTheory.klDiv P Q).toReal / 2) := Real.sqrt_le_sqrt hsq

/-- Tensoring on the right by a probability measure preserves `probTVDist`. -/
theorem probTVDist_prod_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P Q : Measure α) (R : Measure β)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R] :
    probTVDist (P.prod R) (Q.prod R) = probTVDist P Q := by
  apply le_antisymm
  · have hdir : ∀ (σ τ : Measure α) [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
        (A : Set (α × β)), MeasurableSet A →
        (σ.prod R).real A - (τ.prod R).real A ≤ probTVDist σ τ := by
      intro σ τ _ _ A hA
      obtain ⟨s, hH⟩ := exists_isHahnDecomposition σ τ
      have hs : MeasurableSet s := hH.measurableSet
      have hbal : τ.real s - σ.real s = σ.real sᶜ - τ.real sᶜ := by
        have hσ := measureReal_add_measureReal_compl (μ := σ) hs
        have hτ := measureReal_add_measureReal_compl (μ := τ) hs
        rw [probReal_univ] at hσ hτ
        linarith
      have htv_pos : probTVDist σ τ = σ.real sᶜ - τ.real sᶜ := by
        rw [probTVDist_def, hH.tvDist_eq, hbal]
        ring
      let f : α → ℝ≥0∞ := fun x ↦ R (Prod.mk x ⁻¹' A)
      let g : α → ℝ≥0∞ := fun x ↦ R (Prod.mk x ⁻¹' Aᶜ)
      have hf_meas : Measurable f := measurable_measure_prodMk_left hA
      have hg_meas : Measurable g := measurable_measure_prodMk_left hA.compl
      have hfg_one : ∀ x, f x + g x = 1 := fun x ↦ by
        have hm : MeasurableSet (Prod.mk x ⁻¹' A) := measurable_prodMk_left hA
        have hc : Prod.mk x ⁻¹' Aᶜ = (Prod.mk x ⁻¹' A)ᶜ := rfl
        simpa only [f, g, hc, measure_univ] using measure_add_measure_compl (μ := R) hm
      have hint_lt_top : ∀ (μ : Measure α) [IsProbabilityMeasure μ] (u : Set α)
          (h : α → ℝ≥0∞), (∀ x, h x ≤ 1) → ∫⁻ x in u, h x ∂μ < ∞ := by
        intro μ _ u h hh
        calc
          ∫⁻ x in u, h x ∂μ ≤ ∫⁻ _ in u, (1 : ℝ≥0∞) ∂μ := lintegral_mono hh
          _ = μ u := by simp
          _ ≤ μ Set.univ := measure_mono (Set.subset_univ u)
          _ < ∞ := measure_lt_top μ _
      have hf_le : ∀ x, f x ≤ 1 := fun x ↦
        (measure_mono (Set.subset_univ (Prod.mk x ⁻¹' A))).trans_eq (measure_univ (μ := R))
      have hg_le : ∀ x, g x ≤ 1 := fun x ↦
        (measure_mono (Set.subset_univ (Prod.mk x ⁻¹' Aᶜ))).trans_eq (measure_univ (μ := R))
      have hsplit : ∀ (μ : Measure α) [IsProbabilityMeasure μ],
          (μ.prod R).real A =
            (∫⁻ x in s, f x ∂μ).toReal + (∫⁻ x in sᶜ, f x ∂μ).toReal := by
        intro μ _
        rw [Measure.real, Measure.prod_apply hA,
          ← lintegral_add_compl f hs]
        exact ENNReal.toReal_add (hint_lt_top μ s f hf_le).ne (hint_lt_top μ sᶜ f hf_le).ne
      have hcompl_sum : ∀ (μ : Measure α) [IsProbabilityMeasure μ],
          (∫⁻ x in sᶜ, f x ∂μ).toReal + (∫⁻ x in sᶜ, g x ∂μ).toReal = μ.real sᶜ := by
        intro μ _
        rw [← ENNReal.toReal_add (hint_lt_top μ sᶜ f hf_le).ne (hint_lt_top μ sᶜ g hg_le).ne,
          ← lintegral_add_left hf_meas]
        simp_rw [hfg_one]
        simp [Measure.real]
      have h1 : (∫⁻ x in s, f x ∂σ).toReal ≤ (∫⁻ x in s, f x ∂τ).toReal :=
        ENNReal.toReal_mono (hint_lt_top τ s f hf_le).ne (lintegral_mono' hH.le_on le_rfl)
      have h2 : (∫⁻ x in sᶜ, g x ∂τ).toReal ≤ (∫⁻ x in sᶜ, g x ∂σ).toReal :=
        ENNReal.toReal_mono (hint_lt_top σ sᶜ g hg_le).ne (lintegral_mono' hH.ge_on_compl le_rfl)
      have hσA := hsplit σ
      have hτA := hsplit τ
      have hσc := hcompl_sum σ
      have hτc := hcompl_sum τ
      linarith
    rw [probTVDist_eq_iSup_abs (P.prod R) (Q.prod R)]
    refine ciSup_le fun ⟨A, hA⟩ ↦ abs_le.mpr ⟨?_, hdir P Q A hA⟩
    have hQP := hdir Q P A hA
    rw [probTVDist_comm Q P] at hQP
    linarith
  · calc
      probTVDist P Q = probTVDist ((P.prod R).map Prod.fst) ((Q.prod R).map Prod.fst) := by
        simp [Measure.map_fst_prod]
      _ ≤ probTVDist (P.prod R) (Q.prod R) := probTVDist_map_le _ _ measurable_fst

/-- Tensoring on the left by a probability measure preserves `probTVDist`. -/
theorem probTVDist_prod_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (R : Measure α) (P Q : Measure β)
    [IsProbabilityMeasure R] [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    probTVDist (R.prod P) (R.prod Q) = probTVDist P Q := by
  have hswap := probTVDist_map_measurableEquiv (R.prod P) (R.prod Q)
    (MeasurableEquiv.prodComm (α := α) (β := β))
  change probTVDist ((R.prod P).map Prod.swap) ((R.prod Q).map Prod.swap) = _ at hswap
  rw [Measure.prod_swap, Measure.prod_swap] at hswap
  exact hswap.symm.trans (probTVDist_prod_right P Q R)

/-- Subadditivity of `probTVDist` on binary product probability measures. -/
theorem probTVDist_prod_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P₁ Q₁ : Measure α) (P₂ Q₂ : Measure β)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁]
    [IsProbabilityMeasure P₂] [IsProbabilityMeasure Q₂] :
    probTVDist (P₁.prod P₂) (Q₁.prod Q₂) ≤ probTVDist P₁ Q₁ + probTVDist P₂ Q₂ := by
  calc
    probTVDist (P₁.prod P₂) (Q₁.prod Q₂)
        ≤ probTVDist (P₁.prod P₂) (Q₁.prod P₂) + probTVDist (Q₁.prod P₂) (Q₁.prod Q₂) :=
          probTVDist_triangle _ _ _
    _ = probTVDist P₁ Q₁ + probTVDist P₂ Q₂ := by
          rw [probTVDist_prod_right P₁ Q₁ P₂, probTVDist_prod_left Q₁ P₂ Q₂]

private lemma probTVDist_pi_fin_le :
    ∀ {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
      (P Q : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)]
      [∀ i, IsProbabilityMeasure (Q i)],
      probTVDist (Measure.pi P) (Measure.pi Q) ≤ ∑ i : Fin n, probTVDist (P i) (Q i)
  | 0, _, _, P, Q, _, _ => by
      have h : Measure.pi P = Measure.pi Q := by rw [Measure.pi_of_empty, Measure.pi_of_empty]
      simp [h]
  | n + 1, X, _, P, Q, _, _ => by
      let e := MeasurableEquiv.piFinSuccAbove X 0
      calc
        probTVDist (Measure.pi P) (Measure.pi Q)
            = probTVDist ((Measure.pi P).map e) ((Measure.pi Q).map e) :=
              (probTVDist_map_measurableEquiv _ _ e).symm
        _ = probTVDist ((P 0).prod (Measure.pi fun i : Fin n ↦ P (Fin.succAbove 0 i)))
              ((Q 0).prod (Measure.pi fun i : Fin n ↦ Q (Fin.succAbove 0 i))) := by
              rw [(measurePreserving_piFinSuccAbove P 0).map_eq,
                (measurePreserving_piFinSuccAbove Q 0).map_eq]
        _ ≤ probTVDist (P 0) (Q 0) +
              probTVDist (Measure.pi fun i : Fin n ↦ P (Fin.succAbove 0 i))
                (Measure.pi fun i : Fin n ↦ Q (Fin.succAbove 0 i)) := probTVDist_prod_le _ _ _ _
        _ ≤ probTVDist (P 0) (Q 0) +
              ∑ i : Fin n, probTVDist (P (Fin.succAbove 0 i)) (Q (Fin.succAbove 0 i)) :=
              add_le_add_right
                (probTVDist_pi_fin_le (fun i ↦ P (Fin.succAbove 0 i))
                  (fun i ↦ Q (Fin.succAbove 0 i))) _
        _ = ∑ i : Fin (n + 1), probTVDist (P i) (Q i) :=
              (Fin.sum_univ_succAbove (fun i : Fin (n + 1) ↦ probTVDist (P i) (Q i)) 0).symm

/-- Subadditivity of `probTVDist` across finite independent product probability measures. -/
theorem probTVDist_pi_le_sum {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (P Q : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)] :
    probTVDist (Measure.pi P) (Measure.pi Q) ≤ ∑ i : ι, probTVDist (P i) (Q i) := by
  let e := Fintype.equivFin ι
  rw [← (measurePreserving_piCongrLeft P e.symm).map_eq,
    ← (measurePreserving_piCongrLeft Q e.symm).map_eq,
    probTVDist_map_measurableEquiv _ _ (MeasurableEquiv.piCongrLeft X e.symm)]
  exact (probTVDist_pi_fin_le (fun k ↦ P (e.symm k)) (fun k ↦ Q (e.symm k))).trans_eq
    (Equiv.sum_comp e.symm fun i ↦ probTVDist (P i) (Q i))

end ProductSubadditivity

/-! ### 2. One-Dimensional Gaussian Total Variation Bounds -/

section OneDimBounds

private lemma one_le_two_div_sqrt_pi : (1 : ℝ) ≤ 2 / √π := by
  have hpi_pos : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  have hsqrt_le : √π ≤ 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  rw [le_div_iff₀ hpi_pos]
  linarith

private lemma one_div_sixteen_le_exp_neg {u : ℝ} (hu : u ≤ 2) :
    (1 / 16 : ℝ) ≤ Real.exp (-u) := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-u / 4) := by
    have hexp := Real.add_one_le_exp (-u / 4)
    linarith
  have h2 : (1 / 2 : ℝ) ^ 4 ≤ Real.exp (-u / 4) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) h1 4
  have h3 : Real.exp (-u / 4) ^ 4 = Real.exp (-u) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  linarith [show (1 / 2 : ℝ) ^ 4 = 1 / 16 by norm_num]

private lemma erf_sub_erf_eq_integral {a b : ℝ} :
    TauCeti.Real.erf b - TauCeti.Real.erf a =
      (2 / √π) * ∫ t in a..b, Real.exp (-t ^ 2) := by
  have hcont : Continuous (fun t : ℝ ↦ Real.exp (-t ^ 2)) := by fun_prop
  rw [TauCeti.Real.erf_def b, TauCeti.Real.erf_def a, ← mul_sub]
  congr 1
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (0 : ℝ) a)
    (hcont.intervalIntegrable (μ := volume) a b)
  linarith

private lemma mul_one_sub_sq_le_erf {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x * (1 - x ^ 2) ≤ TauCeti.Real.erf x := by
  have hcont : Continuous (fun t : ℝ ↦ Real.exp (-t ^ 2)) := by fun_prop
  have hc_cont : Continuous (fun _ : ℝ ↦ 1 - x ^ 2) := continuous_const
  have hint_le : ∫ _ in (0 : ℝ)..x, (1 - x ^ 2) ≤ ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2) := by
    refine intervalIntegral.integral_mono_on hx0 (hc_cont.intervalIntegrable 0 x)
      (hcont.intervalIntegrable 0 x) fun t ht ↦ ?_
    have htsq : t ^ 2 ≤ x ^ 2 := sq_le_sq' (by linarith [ht.1]) ht.2
    linarith [Real.add_one_le_exp (-t ^ 2)]
  have hc : ∫ _ in (0 : ℝ)..x, (1 - x ^ 2) = x * (1 - x ^ 2) := by
    simp
    ring
  rw [hc] at hint_le
  have hnonneg : 0 ≤ x * (1 - x ^ 2) := by
    have : x ^ 2 ≤ 1 := by nlinarith
    exact mul_nonneg hx0 (by linarith)
  rw [TauCeti.Real.erf_def]
  calc
    x * (1 - x ^ 2) = 1 * (x * (1 - x ^ 2)) := (one_mul _).symm
    _ ≤ (2 / √π) * ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2) :=
          mul_le_mul one_le_two_div_sqrt_pi hint_le hnonneg (by positivity)

private lemma sub_div_sixteen_le_erf_sub_erf {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb2 : b ^ 2 ≤ 2) :
    (b - a) / 16 ≤ TauCeti.Real.erf b - TauCeti.Real.erf a := by
  have hcont : Continuous (fun t : ℝ ↦ Real.exp (-t ^ 2)) := by fun_prop
  have hc_cont : Continuous (fun _ : ℝ ↦ (1 / 16 : ℝ)) := continuous_const
  have hint_le : ∫ _ in a..b, (1 / 16 : ℝ) ≤ ∫ t in a..b, Real.exp (-t ^ 2) := by
    refine intervalIntegral.integral_mono_on hab (hc_cont.intervalIntegrable a b)
      (hcont.intervalIntegrable a b) fun t ht ↦ ?_
    have htsq : t ^ 2 ≤ 2 := (sq_le_sq' (by linarith [ht.1]) ht.2).trans hb2
    exact one_div_sixteen_le_exp_neg htsq
  have hc : ∫ _ in a..b, (1 / 16 : ℝ) = (b - a) / 16 := by
    simp [div_eq_mul_inv]
  rw [hc] at hint_le
  have hnonneg : 0 ≤ (b - a) / 16 := div_nonneg (sub_nonneg.mpr hab) (by norm_num)
  rw [erf_sub_erf_eq_integral]
  calc
    (b - a) / 16 = 1 * ((b - a) / 16) := (one_mul _).symm
    _ ≤ (2 / √π) * ∫ t in a..b, Real.exp (-t ^ 2) :=
          mul_le_mul one_le_two_div_sqrt_pi hint_le hnonneg (by positivity)

private lemma gaussianReal_map_neg_eq (μ : ℝ) (v : ℝ≥0) :
    (gaussianReal μ v).map (fun x : ℝ ↦ -x) = gaussianReal (-μ) v := by
  have h := TauCeti.Probability.gaussianReal_map_const_add_const_mul μ v 0 (-1)
  have hfun : (fun x : ℝ ↦ (0 : ℝ) + (-1) * x) = (fun x : ℝ ↦ -x) := by
    funext x
    ring
  have hv1 : NNReal.mk ((-1 : ℝ) ^ 2) (sq_nonneg (-1 : ℝ)) * v = v := by
    ext
    simp
  simpa [hfun, hv1] using h

private lemma probTVDist_gaussianReal_neg_std (μ : ℝ) (v : ℝ≥0) :
    probTVDist (gaussianReal (-μ) v) (gaussianReal 0 1) =
      probTVDist (gaussianReal μ v) (gaussianReal 0 1) := by
  have heq := probTVDist_map_measurableEquiv (gaussianReal μ v) (gaussianReal 0 1)
    (MeasurableEquiv.neg ℝ)
  have hmap1 : (gaussianReal μ v).map (MeasurableEquiv.neg ℝ) = gaussianReal (-μ) v :=
    gaussianReal_map_neg_eq μ v
  have hmap0 : (gaussianReal 0 1).map (MeasurableEquiv.neg ℝ) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg_eq 0 1
  rw [hmap1, hmap0] at heq
  exact heq

private lemma probTVDist_gaussianReal_lower_mean {μ : ℝ} (hμ : 0 ≤ μ) {v : ℝ≥0} (hv : v ≠ 0)
    (hdom : |1 - (v : ℝ)| ≤ 40 * μ) :
    (1 / 200 : ℝ) * min 1 (40 * μ) ≤
      probTVDist (gaussianReal μ v) (gaussianReal 0 1) := by
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · simp
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hs_pos : 0 < √(2 * (v : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hP_Iic : (gaussianReal μ v).real (Set.Iic 0) =
      (1 - TauCeti.Real.erf (μ / √(2 * (v : ℝ)))) / 2 := by
    rw [← ProbabilityTheory.cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_eq μ hv 0]
    have hneg : (0 - μ) / √(2 * (v : ℝ)) = -(μ / √(2 * (v : ℝ))) := by ring
    rw [hneg, TauCeti.Real.erf_neg]
    ring
  have hQ_Iic : (gaussianReal 0 1).real (Set.Iic 0) = 1 / 2 := by
    rw [← ProbabilityTheory.cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_zero_one 0]
    simp [TauCeti.Real.erf_zero]
  have hevent : TauCeti.Real.erf (μ / √(2 * (v : ℝ))) / 2 ≤
      probTVDist (gaussianReal μ v) (gaussianReal 0 1) := by
    have habs := abs_measureReal_sub_le_probTVDist (gaussianReal μ v) (gaussianReal 0 1)
      measurableSet_Iic (A := Set.Iic (0 : ℝ))
    rw [hP_Iic, hQ_Iic] at habs
    have herf_nn : 0 ≤ TauCeti.Real.erf (μ / √(2 * (v : ℝ))) :=
      TauCeti.Real.erf_nonneg (by positivity)
    have hsub : |(1 - TauCeti.Real.erf (μ / √(2 * (v : ℝ)))) / 2 - 1 / 2| =
        TauCeti.Real.erf (μ / √(2 * (v : ℝ))) / 2 := by
      have : (1 - TauCeti.Real.erf (μ / √(2 * (v : ℝ)))) / 2 - 1 / 2 =
          -(TauCeti.Real.erf (μ / √(2 * (v : ℝ))) / 2) := by ring
      rw [this, abs_neg, abs_of_nonneg (by positivity)]
    linarith
  have hv_le : (v : ℝ) ≤ 1 + 40 * μ := by
    have := neg_abs_le (1 - (v : ℝ))
    linarith
  rcases le_or_gt (40 * μ) 1 with hsmall | hlarge
  · have hsqrt_le : √(2 * (v : ℝ)) ≤ 2 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num, by linarith⟩
    have hdiv_ge : μ / 2 ≤ μ / √(2 * (v : ℝ)) :=
      div_le_div_of_nonneg_left hμ_pos.le hs_pos hsqrt_le
    have herf_mono : TauCeti.Real.erf (μ / 2) ≤ TauCeti.Real.erf (μ / √(2 * (v : ℝ))) :=
      TauCeti.Real.strictMono_erf.monotone hdiv_ge
    have hx_le : μ / 2 ≤ 1 / 80 := by linarith
    have herf_lb : (μ / 2) * (1 - (μ / 2) ^ 2) ≤ TauCeti.Real.erf (μ / 2) :=
      mul_one_sub_sq_le_erf (by positivity) (by linarith)
    have hsq_le : (μ / 2) ^ 2 ≤ (1 / 80 : ℝ) ^ 2 :=
      sq_le_sq' (by linarith) hx_le
    rw [min_eq_right hsmall]
    nlinarith
  · have h2v_le : 2 * (v : ℝ) ≤ (80 * μ) ^ 2 := by nlinarith
    have hsqrt_le : √(2 * (v : ℝ)) ≤ 80 * μ := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity, h2v_le⟩
    have hdiv_ge : (1 / 80 : ℝ) ≤ μ / √(2 * (v : ℝ)) := by
      rw [le_div_iff₀ hs_pos]
      have : (1 / 80 : ℝ) * (80 * μ) = μ := by ring
      nlinarith
    have herf_mono : TauCeti.Real.erf (1 / 80) ≤ TauCeti.Real.erf (μ / √(2 * (v : ℝ))) :=
      TauCeti.Real.strictMono_erf.monotone hdiv_ge
    have herf_lb : (1 / 80 : ℝ) * (1 - (1 / 80 : ℝ) ^ 2) ≤ TauCeti.Real.erf (1 / 80) :=
      mul_one_sub_sq_le_erf (by norm_num) (by norm_num)
    rw [min_eq_left hlarge.le]
    linarith

private lemma gaussianReal_std_Icc_neg_one_one :
    (gaussianReal 0 1).real (Set.Icc (-1) 1) = TauCeti.Real.erf (1 / √2) := by
  rw [gaussianReal_Icc_eq_erf 0 one_ne_zero (by norm_num : (-1 : ℝ) ≤ 1)]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have hneg : (-1 : ℝ) / √2 = -(1 / √2) := by ring
  rw [hneg, TauCeti.Real.erf_neg]
  ring

private lemma gaussianReal_Icc_neg_one_one_eq (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal μ v).real (Set.Icc (-1) 1) =
      (TauCeti.Real.erf ((1 + μ) / √(2 * (v : ℝ))) +
        TauCeti.Real.erf ((1 - μ) / √(2 * (v : ℝ)))) / 2 := by
  rw [gaussianReal_Icc_eq_erf μ hv (by norm_num : (-1 : ℝ) ≤ 1)]
  have hneg : (-1 - μ) / √(2 * (v : ℝ)) = -((1 + μ) / √(2 * (v : ℝ))) := by ring
  rw [hneg, TauCeti.Real.erf_neg]
  ring

private lemma probTVDist_gaussianReal_lower_var_lt_one {μ : ℝ} (hμ : 0 ≤ μ)
    {v : ℝ≥0} (hv : v ≠ 0) (hv1 : (v : ℝ) < 1) (hdom : 40 * μ < 1 - (v : ℝ)) :
    (1 / 200 : ℝ) * min 1 |1 - (v : ℝ)| ≤
      probTVDist (gaussianReal μ v) (gaussianReal 0 1) := by
  set δ : ℝ := 1 - (v : ℝ)
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hδ_pos : 0 < δ := sub_pos.mpr hv1
  have hδ_lt : δ < 1 := by simp [δ, hv_pos]
  have hsqrt_v_pos : 0 < √(v : ℝ) := Real.sqrt_pos.mpr hv_pos
  have hsqrt_v_le : √(v : ℝ) ≤ 1 - δ / 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    have : (v : ℝ) = 1 - δ := by ring
    nlinarith
  have h1mμ : 1 - δ / 40 ≤ 1 - μ := by linarith
  have hratio : 1 + (19 / 40 : ℝ) * δ ≤ (1 - μ) / √(v : ℝ) := by
    rw [le_div_iff₀ hsqrt_v_pos]
    have hpos_lhs : 0 ≤ 1 + (19 / 40 : ℝ) * δ := by positivity
    have hmul : (1 + (19 / 40 : ℝ) * δ) * √(v : ℝ) ≤ (1 + (19 / 40 : ℝ) * δ) * (1 - δ / 2) :=
      mul_le_mul_of_nonneg_left hsqrt_v_le hpos_lhs
    nlinarith
  set a : ℝ := 1 / √2
  set b : ℝ := (1 + (19 / 40 : ℝ) * δ) / √2
  have hsqrt2_pos : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_le : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hb_le_minus : b ≤ (1 - μ) / √(2 * (v : ℝ)) := by
    rw [mul_comm (2 : ℝ) (v : ℝ), Real.sqrt_mul hv_pos.le, ← div_div]
    exact div_le_div_of_nonneg_right hratio hsqrt2_pos.le
  have hb_le_plus : b ≤ (1 + μ) / √(2 * (v : ℝ)) :=
    hb_le_minus.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have herf_minus : TauCeti.Real.erf b ≤ TauCeti.Real.erf ((1 - μ) / √(2 * (v : ℝ))) :=
    TauCeti.Real.strictMono_erf.monotone hb_le_minus
  have herf_plus : TauCeti.Real.erf b ≤ TauCeti.Real.erf ((1 + μ) / √(2 * (v : ℝ))) :=
    TauCeti.Real.strictMono_erf.monotone hb_le_plus
  have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) hsqrt2_pos.le
  have hb2 : b ^ 2 ≤ 2 := by
    have hnum : 1 + (19 / 40 : ℝ) * δ ≤ 59 / 40 := by linarith
    have hsq_num : (1 + (19 / 40 : ℝ) * δ) ^ 2 ≤ (59 / 40 : ℝ) ^ 2 :=
      sq_le_sq' (by linarith) hnum
    have hb_sq : b ^ 2 = (1 + (19 / 40 : ℝ) * δ) ^ 2 / 2 := by
      simp [b, div_pow]
    rw [hb_sq]
    linarith
  have herf_diff : (b - a) / 16 ≤ TauCeti.Real.erf b - TauCeti.Real.erf a :=
    sub_div_sixteen_le_erf_sub_erf (by positivity) hab hb2
  have hba : (19 / 60 : ℝ) * δ ≤ b - a := by
    have hdiff : b - a = ((19 / 40 : ℝ) * δ) / √2 := by
      simp only [a, b]
      ring
    rw [hdiff, le_div_iff₀ hsqrt2_pos]
    nlinarith
  have hevent := abs_measureReal_sub_le_probTVDist (gaussianReal μ v) (gaussianReal 0 1)
    measurableSet_Icc (A := Set.Icc (-1 : ℝ) 1)
  rw [gaussianReal_Icc_neg_one_one_eq μ hv, gaussianReal_std_Icc_neg_one_one] at hevent
  have hsub_le : TauCeti.Real.erf b - TauCeti.Real.erf a ≤
      |(TauCeti.Real.erf ((1 + μ) / √(2 * (v : ℝ))) +
        TauCeti.Real.erf ((1 - μ) / √(2 * (v : ℝ)))) / 2 - TauCeti.Real.erf a| := by
    refine le_trans ?_ (le_abs_self _)
    linarith
  rw [abs_of_pos hδ_pos, min_eq_right hδ_lt.le]
  linarith

private lemma probTVDist_gaussianReal_lower_var_le_two {μ : ℝ} (hμ : 0 ≤ μ)
    {v : ℝ≥0} (hv : v ≠ 0) (hv1 : 1 < (v : ℝ)) (hv2 : (v : ℝ) ≤ 2)
    (hdom : 40 * μ < (v : ℝ) - 1) :
    (1 / 200 : ℝ) * min 1 |1 - (v : ℝ)| ≤
      probTVDist (gaussianReal μ v) (gaussianReal 0 1) := by
  set δ : ℝ := (v : ℝ) - 1
  have hv_pos : 0 < (v : ℝ) := by linarith
  have hδ_pos : 0 < δ := sub_pos.mpr hv1
  have hδ_le : δ ≤ 1 := by linarith
  have hsqrt_v_ge : 1 + δ / 3 ≤ √(v : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have : (v : ℝ) = 1 + δ := by ring
    nlinarith
  have hsqrt_v_pos : 0 < √(v : ℝ) := by linarith
  have hratio : (1 + μ) / √(v : ℝ) ≤ 1 - (37 / 160 : ℝ) * δ := by
    rw [div_le_iff₀ hsqrt_v_pos]
    have hpos_rhs : 0 ≤ 1 - (37 / 160 : ℝ) * δ := by linarith
    have hmul : (1 - (37 / 160 : ℝ) * δ) * (1 + δ / 3) ≤ (1 - (37 / 160 : ℝ) * δ) * √(v : ℝ) :=
      mul_le_mul_of_nonneg_left hsqrt_v_ge hpos_rhs
    nlinarith
  set a : ℝ := (1 - (37 / 160 : ℝ) * δ) / √2
  set b : ℝ := 1 / √2
  have hsqrt2_pos : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_le : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hplus_le_a : (1 + μ) / √(2 * (v : ℝ)) ≤ a := by
    rw [mul_comm (2 : ℝ) (v : ℝ), Real.sqrt_mul hv_pos.le, ← div_div]
    exact div_le_div_of_nonneg_right hratio hsqrt2_pos.le
  have hminus_le_a : (1 - μ) / √(2 * (v : ℝ)) ≤ a :=
    (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans hplus_le_a
  have herf_plus : TauCeti.Real.erf ((1 + μ) / √(2 * (v : ℝ))) ≤ TauCeti.Real.erf a :=
    TauCeti.Real.strictMono_erf.monotone hplus_le_a
  have herf_minus : TauCeti.Real.erf ((1 - μ) / √(2 * (v : ℝ))) ≤ TauCeti.Real.erf a :=
    TauCeti.Real.strictMono_erf.monotone hminus_le_a
  have ha_nonneg : 0 ≤ a := div_nonneg (by linarith) hsqrt2_pos.le
  have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) hsqrt2_pos.le
  have hb2 : b ^ 2 ≤ 2 := by
    have : b ^ 2 = 1 / 2 := by simp [b]
    linarith
  have herf_diff : (b - a) / 16 ≤ TauCeti.Real.erf b - TauCeti.Real.erf a :=
    sub_div_sixteen_le_erf_sub_erf ha_nonneg hab hb2
  have hba : (37 / 240 : ℝ) * δ ≤ b - a := by
    have hdiff : b - a = ((37 / 160 : ℝ) * δ) / √2 := by
      simp only [a, b]
      ring
    rw [hdiff, le_div_iff₀ hsqrt2_pos]
    nlinarith
  have hevent := abs_measureReal_sub_le_probTVDist (gaussianReal μ v) (gaussianReal 0 1)
    measurableSet_Icc (A := Set.Icc (-1 : ℝ) 1)
  rw [gaussianReal_Icc_neg_one_one_eq μ hv, gaussianReal_std_Icc_neg_one_one] at hevent
  have hsub_le : TauCeti.Real.erf b - TauCeti.Real.erf a ≤
      |(TauCeti.Real.erf ((1 + μ) / √(2 * (v : ℝ))) +
        TauCeti.Real.erf ((1 - μ) / √(2 * (v : ℝ)))) / 2 - TauCeti.Real.erf b| := by
    rw [abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    linarith
  have habs_eq : |1 - (v : ℝ)| = δ := by
    rw [abs_sub_comm, abs_of_pos hδ_pos]
  rw [habs_eq, min_eq_right hδ_le]
  linarith

private lemma probTVDist_gaussianReal_lower_var_gt_two (μ : ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) (hv2 : 2 < (v : ℝ)) :
    (1 / 200 : ℝ) * min 1 |1 - (v : ℝ)| ≤
      probTVDist (gaussianReal μ v) (gaussianReal 0 1) := by
  have hpi_pos : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  have hpi_lt : √π ≤ 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  have hcont : Continuous (fun t : ℝ ↦ Real.exp (-t ^ 2)) := by fun_prop
  set a : ℝ := (-1 - μ) / √(2 * (v : ℝ))
  set b : ℝ := (1 - μ) / √(2 * (v : ℝ))
  have hs_ge_two : 2 ≤ √(2 * (v : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith
  have hs_pos : 0 < √(2 * (v : ℝ)) := by linarith
  have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) hs_pos.le
  have hba_le : b - a ≤ 1 := by
    have hdiff : b - a = 2 / √(2 * (v : ℝ)) := by
      simp only [a, b]
      ring
    rw [hdiff, div_le_one hs_pos]
    exact hs_ge_two
  have hP_le : (gaussianReal μ v).real (Set.Icc (-1) 1) ≤ 1 / √π := by
    rw [gaussianReal_Icc_eq_erf μ hv (by norm_num : (-1 : ℝ) ≤ 1), erf_sub_erf_eq_integral]
    have hc1 : Continuous (fun _ : ℝ ↦ (1 : ℝ)) := continuous_const
    have hint_le : ∫ t in a..b, Real.exp (-t ^ 2) ≤ ∫ _ in a..b, (1 : ℝ) := by
      refine intervalIntegral.integral_mono_on hab (hcont.intervalIntegrable a b)
        (hc1.intervalIntegrable a b) fun t _ ↦ ?_
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    have hc : ∫ _ in a..b, (1 : ℝ) = b - a := by simp
    rw [hc] at hint_le
    have hrew : ((2 / √π) * ∫ t in a..b, Real.exp (-t ^ 2)) / 2 =
        (∫ t in a..b, Real.exp (-t ^ 2)) / √π := by ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (hint_le.trans hba_le) hpi_pos.le
  have hQ_ge : (7 / 6 : ℝ) / √π ≤ (gaussianReal 0 1).real (Set.Icc (-1) 1) := by
    rw [gaussianReal_std_Icc_neg_one_one, TauCeti.Real.erf_def]
    set c : ℝ := 1 / √2
    have hsqrt2_pos : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
    have hc_nonneg : 0 ≤ c := by positivity
    have hpoly_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) c,
        HasDerivAt (fun u : ℝ ↦ u - u ^ 3 / 3) (1 - t ^ 2) t := by
      intro t _
      have hd1 : HasDerivAt (fun u : ℝ ↦ u) 1 t := hasDerivAt_id t
      have hd2 : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 3) (t ^ 2) t := by
        simpa using (hasDerivAt_pow 3 t).div_const 3
      exact hd1.sub hd2
    have hpoly_int : ∫ t in (0 : ℝ)..c, (1 - t ^ 2) = c - c ^ 3 / 3 := by
      have hcont_poly : Continuous (fun t : ℝ ↦ 1 - t ^ 2) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hpoly_deriv
        (hcont_poly.intervalIntegrable 0 c)]
      ring
    have hint_ge : c - c ^ 3 / 3 ≤ ∫ t in (0 : ℝ)..c, Real.exp (-t ^ 2) := by
      rw [← hpoly_int]
      refine intervalIntegral.integral_mono_on hc_nonneg
        ((by fun_prop : Continuous fun t : ℝ ↦ 1 - t ^ 2).intervalIntegrable 0 c)
        (hcont.intervalIntegrable 0 c) fun t _ ↦ ?_
      linarith [Real.add_one_le_exp (-t ^ 2)]
    have hc_val : 2 * (c - c ^ 3 / 3) = (5 / 6 : ℝ) * √2 := by
      have hc2 : c ^ 2 = 1 / 2 := by simp [c]
      have hc3 : c ^ 3 = c / 2 := by
        calc
          c ^ 3 = c ^ 2 * c := by ring
          _ = c / 2 := by rw [hc2]; ring
      have hc_sqrt : c = √2 / 2 := by
        rw [show c = 1 / √2 from rfl, div_eq_div_iff hsqrt2_pos.ne' (by norm_num)]
        simp
      rw [hc3, hc_sqrt]
      ring
    have hsqrt2_ge : (7 / 5 : ℝ) ≤ √2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    have htwo_int : (7 / 6 : ℝ) ≤ 2 * ∫ t in (0 : ℝ)..c, Real.exp (-t ^ 2) := by
      nlinarith
    have hrew : (2 / √π) * (∫ t in (0 : ℝ)..c, Real.exp (-t ^ 2)) =
        (2 * ∫ t in (0 : ℝ)..c, Real.exp (-t ^ 2)) / √π := by ring
    rw [hrew]
    exact div_le_div_of_nonneg_right htwo_int hpi_pos.le
  have hevent := abs_measureReal_sub_le_probTVDist (gaussianReal μ v) (gaussianReal 0 1)
    measurableSet_Icc (A := Set.Icc (-1 : ℝ) 1)
  have hgap : (1 / 12 : ℝ) ≤
      |(gaussianReal μ v).real (Set.Icc (-1) 1) -
        (gaussianReal 0 1).real (Set.Icc (-1) 1)| := by
    rw [abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    have h16 : (1 / 12 : ℝ) ≤ (1 / 6 : ℝ) / √π := by
      rw [le_div_iff₀ hpi_pos]
      linarith
    have hdiff_pi : (7 / 6 : ℝ) / √π - 1 / √π = (1 / 6 : ℝ) / √π := by ring
    linarith
  have hmin_le : min 1 |1 - (v : ℝ)| ≤ 1 := min_le_left _ _
  linarith

/-- Lower bound on the normalized total variation distance between `gaussianReal μ v` (`v ≠ 0`)
and the standard normal distribution `gaussianReal 0 1`. -/
theorem probTVDist_gaussianReal_std_lower (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (1 / 200 : ℝ) * min 1 (max |1 - (v : ℝ)| (40 * |μ|)) ≤
      probTVDist (gaussianReal μ v) (gaussianReal 0 1) := by
  suffices haux : ∀ m : ℝ, 0 ≤ m →
      (1 / 200 : ℝ) * min 1 (max |1 - (v : ℝ)| (40 * m)) ≤
        probTVDist (gaussianReal m v) (gaussianReal 0 1) by
    rcases le_or_gt 0 μ with hμ | hμ
    · simpa [abs_of_nonneg hμ] using haux μ hμ
    · have hneg := haux (-μ) (by linarith)
      rw [probTVDist_gaussianReal_neg_std] at hneg
      simpa [abs_of_neg hμ] using hneg
  intro m hm
  rcases le_or_gt |1 - (v : ℝ)| (40 * m) with hmean | hvar
  · rw [max_eq_right hmean]
    exact probTVDist_gaussianReal_lower_mean hm hv hmean
  · rw [max_eq_left hvar.le]
    rcases lt_trichotomy (v : ℝ) 1 with hv_lt | hv_eq | hv_gt
    · exact probTVDist_gaussianReal_lower_var_lt_one hm hv hv_lt
        (by simpa [abs_of_pos (sub_pos.mpr hv_lt)] using hvar)
    · exfalso
      simp [hv_eq] at hvar
      linarith
    · rcases le_or_gt (v : ℝ) 2 with hv_le2 | hv_gt2
      · exact probTVDist_gaussianReal_lower_var_le_two hm hv hv_gt hv_le2
          (by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hv_gt)] at hvar; exact hvar)
      · exact probTVDist_gaussianReal_lower_var_gt_two m hv hv_gt2

/-- Upper bound on the normalized total variation distance between `gaussianReal μ v` (`v ≠ 0`)
and the standard normal distribution `gaussianReal 0 1`. -/
theorem probTVDist_gaussianReal_std_upper (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    probTVDist (gaussianReal μ v) (gaussianReal 0 1) ≤
      (3 * |(v : ℝ) - 1|) / 2 + |μ| / 2 := by
  have htri : probTVDist (gaussianReal μ v) (gaussianReal 0 1) ≤
      probTVDist (gaussianReal μ v) (gaussianReal μ 1) +
        probTVDist (gaussianReal μ 1) (gaussianReal 0 1) :=
    probTVDist_triangle _ (gaussianReal μ 1) _
  have hmean : probTVDist (gaussianReal μ 1) (gaussianReal 0 1) ≤ |μ| / 2 := by
    have hfin := InformationTheory.klDiv_gaussianReal_ne_top (m₁ := μ) (m₂ := 0)
      one_ne_zero one_ne_zero
    have hpinsk := probTVDist_le_sqrt_toReal_klDiv_div_two (gaussianReal μ 1) (gaussianReal 0 1)
      hfin
    have hkl := InformationTheory.toReal_klDiv_gaussianReal μ 0 one_ne_zero one_ne_zero
    have hval : (InformationTheory.klDiv (gaussianReal μ 1) (gaussianReal 0 1)).toReal / 2 =
        (|μ| / 2) ^ 2 := by
      rw [hkl, div_pow, sq_abs]
      simp
      ring
    rw [hval, Real.sqrt_sq (by positivity)] at hpinsk
    exact hpinsk
  have hvar : probTVDist (gaussianReal μ v) (gaussianReal μ 1) ≤ (3 * |(v : ℝ) - 1|) / 2 := by
    rcases le_or_gt (v : ℝ) (1 / 9) with hv_small | hv_gt
    · have h1 : probTVDist (gaussianReal μ v) (gaussianReal μ 1) ≤ 1 :=
        probTVDist_le_one _ _
      have habs : 8 / 9 ≤ |(v : ℝ) - 1| := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      linarith
    · have hv_pos : 0 < (v : ℝ) := by linarith
      have hfin := InformationTheory.klDiv_gaussianReal_ne_top (m₁ := μ) (m₂ := μ)
        one_ne_zero hv
      have hpinsk : probTVDist (gaussianReal μ v) (gaussianReal μ 1) ≤
          √((InformationTheory.klDiv (gaussianReal μ 1) (gaussianReal μ v)).toReal / 2) := by
        rw [probTVDist_comm]
        exact probTVDist_le_sqrt_toReal_klDiv_div_two (gaussianReal μ 1) (gaussianReal μ v) hfin
      have hkl := InformationTheory.toReal_klDiv_gaussianReal μ μ one_ne_zero hv
      have hlog : Real.log (v : ℝ) ≤ (v : ℝ) - 1 := Real.log_le_sub_one_of_pos hv_pos
      have hkl_le :
          (InformationTheory.klDiv (gaussianReal μ 1) (gaussianReal μ v)).toReal / 2 ≤
            (|(v : ℝ) - 1| / (2 * √(v : ℝ))) ^ 2 := by
        rw [hkl]
        simp only [NNReal.coe_one, div_one, sub_self, zero_pow (by norm_num : 2 ≠ 0), add_zero]
        have hsq_rhs : (|(v : ℝ) - 1| / (2 * √(v : ℝ))) ^ 2 =
            ((v : ℝ) - 1) ^ 2 / (4 * (v : ℝ)) := by
          rw [div_pow, sq_abs, mul_pow, Real.sq_sqrt hv_pos.le]
          ring
        rw [hsq_rhs]
        have hbound : 2⁻¹ * (Real.log (v : ℝ) + 1 / (v : ℝ) - 1) / 2 ≤
            2⁻¹ * (((v : ℝ) - 1) + 1 / (v : ℝ) - 1) / 2 := by linarith
        refine hbound.trans_eq ?_
        field_simp [hv_pos.ne']
        ring
      have hsqrt_v_ge : (1 / 3 : ℝ) ≤ √(v : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hv_pos.le]
        linarith
      have hsqrt_pos : 0 < 2 * √(v : ℝ) := by positivity
      calc
        probTVDist (gaussianReal μ v) (gaussianReal μ 1)
            ≤ √((|(v : ℝ) - 1| / (2 * √(v : ℝ))) ^ 2) :=
              hpinsk.trans (Real.sqrt_le_sqrt hkl_le)
        _ = |(v : ℝ) - 1| / (2 * √(v : ℝ)) := Real.sqrt_sq (by positivity)
        _ ≤ (3 * |(v : ℝ) - 1|) / 2 := by
              rw [div_le_div_iff₀ hsqrt_pos (by norm_num : (0 : ℝ) < 2)]
              have hnonneg : 0 ≤ |(v : ℝ) - 1| := abs_nonneg _
              nlinarith
  linarith

/-- Two-sided normalized total variation distance bounds between a univariate Gaussian
`gaussianReal μ v` (`v ≠ 0`) and the standard Gaussian `gaussianReal 0 1`. -/
theorem probTVDist_gaussianReal_std_bounds (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (1 / 200 : ℝ) * min 1 (max |1 - (v : ℝ)| (40 * |μ|)) ≤
      probTVDist (gaussianReal μ v) (gaussianReal 0 1) ∧
    probTVDist (gaussianReal μ v) (gaussianReal 0 1) ≤
      (3 * |(v : ℝ) - 1|) / 2 + |μ| / 2 :=
  ⟨probTVDist_gaussianReal_std_lower μ hv, probTVDist_gaussianReal_std_upper μ hv⟩

end OneDimBounds

/-! ### 3. Diagonal Coordinate Scales and Multivariate Diagonal Gaussian TV Bounds -/

section DiagonalMultivariate

/-- Coordinate total variation scale `Δ_i = (1 / 200) * min 1 (max |σ2_i - 1| (40 * |μ_i|))`
comparing `gaussianReal μ_i σ2_i` against `gaussianReal 0 1`. -/
@[expose] def diagCoordScale (μ_i σ2_i : ℝ) : ℝ :=
  (1 / 200 : ℝ) * min 1 (max |σ2_i - 1| (40 * |μ_i|))

lemma diagCoordScale_def (μ_i σ2_i : ℝ) :
    diagCoordScale μ_i σ2_i = (1 / 200 : ℝ) * min 1 (max |σ2_i - 1| (40 * |μ_i|)) := rfl

@[simp]
lemma diagCoordScale_zero_one : diagCoordScale 0 1 = 0 := by
  simp [diagCoordScale]

@[simp]
lemma diagCoordScale_nonneg (μ_i σ2_i : ℝ) : 0 ≤ diagCoordScale μ_i σ2_i := by
  rw [diagCoordScale_def]
  exact mul_nonneg (by norm_num) (le_min (by norm_num) (le_max_of_le_left (abs_nonneg _)))

lemma diagCoordScale_le_one_div_200 (μ_i σ2_i : ℝ) :
    diagCoordScale μ_i σ2_i ≤ 1 / 200 := by
  rw [diagCoordScale_def]
  have h : min 1 (max |σ2_i - 1| (40 * |μ_i|)) ≤ 1 := min_le_left _ _
  linarith

lemma diagCoordScale_pos_iff (μ_i σ2_i : ℝ) :
    0 < diagCoordScale μ_i σ2_i ↔ μ_i ≠ 0 ∨ σ2_i ≠ 1 := by
  rw [diagCoordScale_def]
  constructor
  · intro h
    have hmin : 0 < min 1 (max |σ2_i - 1| (40 * |μ_i|)) := by linarith
    have hmax : 0 < max |σ2_i - 1| (40 * |μ_i|) := (lt_min_iff.mp hmin).2
    rcases lt_max_iff.mp hmax with hσ | hμ
    · exact Or.inr (sub_ne_zero.mp (abs_pos.mp hσ))
    · have habs : 0 < |μ_i| := by linarith
      exact Or.inl (abs_pos.mp habs)
  · rintro (hμ | hσ)
    · have habs : 0 < 40 * |μ_i| := mul_pos (by norm_num) (abs_pos.mpr hμ)
      have hmax : 0 < max |σ2_i - 1| (40 * |μ_i|) := lt_max_of_lt_right habs
      have hmin : 0 < min 1 (max |σ2_i - 1| (40 * |μ_i|)) := lt_min (by norm_num) hmax
      linarith
    · have habs : 0 < |σ2_i - 1| := abs_pos.mpr (sub_ne_zero.mpr hσ)
      have hmax : 0 < max |σ2_i - 1| (40 * |μ_i|) := lt_max_of_lt_left habs
      have hmin : 0 < min 1 (max |σ2_i - 1| (40 * |μ_i|)) := lt_min (by norm_num) hmax
      linarith

/-- Maximum coordinate total variation scale `Δ = max_i Δ_i` across `i : Fin n`
(equal to `0` when `n = 0`). -/
@[expose] def diagMaxScale {n : ℕ} (μ d : Fin n → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then
    Finset.univ.sup' h (fun i ↦ diagCoordScale (μ i) (d i))
  else
    0

lemma diagMaxScale_def {n : ℕ} (μ d : Fin n → ℝ) :
    diagMaxScale μ d =
      if h : (Finset.univ : Finset (Fin n)).Nonempty then
        Finset.univ.sup' h (fun i ↦ diagCoordScale (μ i) (d i))
      else
        0 := rfl

@[simp]
lemma diagMaxScale_zero_dim (μ d : Fin 0 → ℝ) : diagMaxScale μ d = 0 := by
  simp [diagMaxScale]

@[simp]
lemma diagMaxScale_nonneg {n : ℕ} (μ d : Fin n → ℝ) : 0 ≤ diagMaxScale μ d := by
  rw [diagMaxScale_def]
  split_ifs with h
  · rcases h with ⟨i, hi⟩
    exact (diagCoordScale_nonneg (μ i) (d i)).trans
      (Finset.le_sup' (fun j ↦ diagCoordScale (μ j) (d j)) hi)
  · exact le_rfl

lemma diagCoordScale_le_diagMaxScale {n : ℕ} (μ d : Fin n → ℝ) (i : Fin n) :
    diagCoordScale (μ i) (d i) ≤ diagMaxScale μ d := by
  rw [diagMaxScale_def]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
  split_ifs
  exact Finset.le_sup' (fun j ↦ diagCoordScale (μ j) (d j)) (Finset.mem_univ i)

lemma diagMaxScale_le_iff {n : ℕ} {μ d : Fin n → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    diagMaxScale μ d ≤ c ↔ ∀ i, diagCoordScale (μ i) (d i) ≤ c := by
  constructor
  · intro h i
    exact (diagCoordScale_le_diagMaxScale μ d i).trans h
  · intro h
    rw [diagMaxScale_def]
    split_ifs with hne
    · exact Finset.sup'_le hne _ fun i _ ↦ h i
    · exact hc

lemma diagMaxScale_le_one_div_200 {n : ℕ} (μ d : Fin n → ℝ) :
    diagMaxScale μ d ≤ 1 / 200 :=
  (diagMaxScale_le_iff (by norm_num)).mpr fun i ↦ diagCoordScale_le_one_div_200 (μ i) (d i)

/-- `diagMaxScale μ d` is strictly positive if and only if at least one coordinate has nonzero
mean or non-unit variance. -/
theorem diagMaxScale_pos_iff {n : ℕ} (μ d : Fin n → ℝ) :
    0 < diagMaxScale μ d ↔ ∃ i, μ i ≠ 0 ∨ d i ≠ 1 := by
  rw [diagMaxScale_def]
  split_ifs with hne
  · rw [Finset.lt_sup'_iff]
    simp only [Finset.mem_univ, true_and, diagCoordScale_pos_iff]
  · simp only [lt_irrefl, false_iff]
    rintro ⟨i, _⟩
    exact hne ⟨i, Finset.mem_univ i⟩

/-- Coordinatewise two-sided sandwich `Δ_i ≤ d_TV(N(μ_i, d_i), N(0, 1)) ≤ 10000 * Δ_i` for any
positive variance `0 < d_i`. -/
theorem probTVDist_gaussianReal_coord_sandwich (μ_i : ℝ) {d_i : ℝ} (hd_i : 0 < d_i) :
    diagCoordScale μ_i d_i ≤
      probTVDist (gaussianReal μ_i d_i.toNNReal) (gaussianReal 0 1) ∧
    probTVDist (gaussianReal μ_i d_i.toNNReal) (gaussianReal 0 1) ≤
      10000 * diagCoordScale μ_i d_i := by
  have hv_ne : d_i.toNNReal ≠ 0 := by
    simp [Real.toNNReal_eq_zero, not_le.mpr hd_i]
  have hcoe : (d_i.toNNReal : ℝ) = d_i := Real.coe_toNNReal d_i hd_i.le
  obtain ⟨hlow, hup⟩ := probTVDist_gaussianReal_std_bounds μ_i hv_ne
  rw [hcoe] at hlow hup
  have hlow' : diagCoordScale μ_i d_i ≤
      probTVDist (gaussianReal μ_i d_i.toNNReal) (gaussianReal 0 1) := by
    simpa only [diagCoordScale_def, abs_sub_comm] using hlow
  refine ⟨hlow', ?_⟩
  rw [diagCoordScale_def]
  rcases le_or_gt 1 (max |d_i - 1| (40 * |μ_i|)) with hbig | hsmall
  · rw [min_eq_left hbig]
    have hle1 : probTVDist (gaussianReal μ_i d_i.toNNReal) (gaussianReal 0 1) ≤ 1 :=
      probTVDist_le_one _ _
    linarith
  · rw [min_eq_right hsmall.le]
    have h0 : 0 ≤ |d_i - 1| := abs_nonneg _
    have h1 : |d_i - 1| ≤ max |d_i - 1| (40 * |μ_i|) := le_max_left _ _
    have h2 : 40 * |μ_i| ≤ max |d_i - 1| (40 * |μ_i|) := le_max_right _ _
    have h50 : 10000 * ((1 / 200 : ℝ) * max |d_i - 1| (40 * |μ_i|)) =
        50 * max |d_i - 1| (40 * |μ_i|) := by ring
    rw [h50]
    linarith

/-- A multivariate Gaussian with nonnegative diagonal covariance `Matrix.diagonal d` is the
pushforward of the independent coordinate product `Measure.pi` under `WithLp.toLp 2`. -/
theorem multivariateGaussian_diagonal_eq_map_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    multivariateGaussian μ (Matrix.diagonal d) =
      (Measure.pi fun i ↦ gaussianReal (μ.ofLp i) (Real.toNNReal (d i))).map (WithLp.toLp 2) := by
  let L : Matrix ι ι ℝ := Matrix.diagonal fun i ↦ √(d i)
  have haff := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one L μ
  have hcov : L * (1 : Matrix ι ι ℝ) * Lᵀ = Matrix.diagonal d := by
    simp only [L, Matrix.mul_one, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Real.mul_self_sqrt (hd i)]
    · simp [hij]
  have hmean_eq : L.toEuclideanLin 0 + μ = μ := by simp
  rw [hcov, hmean_eq, TauCeti.Probability.multivariateGaussian_one_eq_map_pi] at haff
  simp only [WithLp.ofLp_zero, Pi.zero_apply] at haff
  let f : ι → ℝ → ℝ := fun i t ↦ μ.ofLp i + √(d i) * t
  have hpi : (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map (fun x i ↦ f i (x i)) =
      Measure.pi fun i ↦ gaussianReal (μ.ofLp i) (Real.toNNReal (d i)) := by
    rw [Measure.pi_map_pi (f := f) (fun i ↦ by dsimp [f]; fun_prop)]
    congr 1
    funext i
    dsimp [f]
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
    congr 1
    · ring
    · ext
      simp [Real.sq_sqrt (hd i), Real.coe_toNNReal (d i) (hd i)]
  rw [← haff, ← hpi,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  apply congrArg (fun g ↦ (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map g)
  funext x
  ext i
  simp [L, f, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, add_comm]

/-- Normalized total variation distance between `multivariateGaussian μ (Matrix.diagonal d)` and
`multivariateGaussian 0 1` equals the product-measure `probTVDist` across independent univariate
coordinate Gaussians. -/
theorem probTVDist_multivariateGaussian_diagonal_eq_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    probTVDist (multivariateGaussian μ (Matrix.diagonal d)) (multivariateGaussian 0 1) =
      probTVDist (Measure.pi fun i ↦ gaussianReal (μ.ofLp i) (Real.toNNReal (d i)))
        (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have h1 := multivariateGaussian_diagonal_eq_map_pi μ hd
  have h0 := TauCeti.Probability.multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ ι)
  simp only [WithLp.ofLp_zero, Pi.zero_apply] at h0
  rw [h1, h0]
  exact probTVDist_map_measurableEquiv _ _ (MeasurableEquiv.toLp 2 (ι → ℝ))

/-- Two-sided polynomial sandwich bounds on the normalized total variation distance between a
multivariate Gaussian `multivariateGaussian μ (Matrix.diagonal d)` with positive diagonal
covariance and the standard Gaussian `multivariateGaussian 0 1` in dimension `n`. -/
theorem probTVDist_multivariateGaussian_diagonal_bounds {n : ℕ}
    (μ : EuclideanSpace ℝ (Fin n)) {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    diagMaxScale μ.ofLp d ≤
      probTVDist (multivariateGaussian μ (Matrix.diagonal d)) (multivariateGaussian 0 1) ∧
    probTVDist (multivariateGaussian μ (Matrix.diagonal d)) (multivariateGaussian 0 1) ≤
      10000 * (n : ℝ) * diagMaxScale μ.ofLp d := by
  have hd_nn : ∀ i, 0 ≤ d i := fun i ↦ (hd i).le
  rw [probTVDist_multivariateGaussian_diagonal_eq_pi μ hd_nn]
  let P : Fin n → Measure ℝ := fun i ↦ gaussianReal (μ.ofLp i) (Real.toNNReal (d i))
  let Q : Fin n → Measure ℝ := fun _ ↦ gaussianReal 0 1
  constructor
  · rw [diagMaxScale_le_iff (probTVDist_nonneg _ _)]
    intro i
    have hcoord := (probTVDist_gaussianReal_coord_sandwich (μ.ofLp i) (hd i)).1
    have hproj : probTVDist (P i) (Q i) ≤ probTVDist (Measure.pi P) (Measure.pi Q) := by
      have hmpP : (Measure.pi P).map (Function.eval i) = P i :=
        (MeasureTheory.measurePreserving_eval (μ := P) i).map_eq
      have hmpQ : (Measure.pi Q).map (Function.eval i) = Q i :=
        (MeasureTheory.measurePreserving_eval (μ := Q) i).map_eq
      rw [← hmpP, ← hmpQ]
      exact probTVDist_map_le _ _ (measurable_pi_apply i)
    exact hcoord.trans hproj
  · calc
      probTVDist (Measure.pi P) (Measure.pi Q)
          ≤ ∑ i : Fin n, probTVDist (P i) (Q i) := probTVDist_pi_le_sum P Q
      _ ≤ ∑ i : Fin n, 10000 * diagCoordScale (μ.ofLp i) (d i) :=
            Finset.sum_le_sum fun i _ ↦
              (probTVDist_gaussianReal_coord_sandwich (μ.ofLp i) (hd i)).2
      _ ≤ ∑ _ : Fin n, 10000 * diagMaxScale μ.ofLp d :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (diagCoordScale_le_diagMaxScale μ.ofLp d i) (by norm_num)
      _ = 10000 * (n : ℝ) * diagMaxScale μ.ofLp d := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring

end DiagonalMultivariate

end Papers.arxiv_2503_11099
