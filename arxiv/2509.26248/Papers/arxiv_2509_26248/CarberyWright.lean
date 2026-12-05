module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katzper Michno, "On Boolean PCSPs with
   Polynomial Threshold Polymorphisms", arXiv:2509.26248, https://arxiv.org/abs/2509.26248.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Probability.Multilinear.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
import Papers.arxiv_2509_26248.GaussianBonami
import CslibFrontier.Foundations.Probability.Gaussian.Correlated
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Real
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multilinear Carbery–Wright Anti-Concentration

This module proves the multilinear Carbery–Wright anti-concentration inequality over standard
Gaussian product measures by induction on degree, combining 2D Gaussian rotation invariance,
Weierstrass trigonometric root counting, the PSD quadratic form small-ball bound, and Gaussian
`L^{2m}` Bonami hypercontractivity (`GaussianBonami.lean`), under standard Lean axioms.

## Main results

* `carberyWright_multilinear_with_const`, `carberyWright_multilinear`: Inductive Gaussian
  anti-concentration for multilinear polynomials of degree at most `d ≥ 1` with exponent
  `1 / (d + α)` for every `α > 0`.
-/

public section

namespace Papers.arxiv_2509_26248

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal Matrix RealInnerProductSpace

/-! ### Part 1: 2D Gaussian Rotation Invariance & Univariate Trigonometric Bound -/

private theorem measurePreserving_rot_prod_one (θ : ℝ) :
    MeasurePreserving
      (fun p : ℝ × ℝ ↦ (Real.cos θ * p.1 + Real.sin θ * p.2,
        -Real.sin θ * p.1 + Real.cos θ * p.2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let e : (Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.finTwoArrow
  let γ₂ := Measure.pi (fun _ : Fin 2 ↦ gaussianReal 0 1)
  have he : MeasurePreserving e γ₂ ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    measurePreserving_finTwoArrow (gaussianReal 0 1)
  have htoLp : MeasurePreserving (WithLp.toLp 2) γ₂ (stdGaussian (EuclideanSpace ℝ (Fin 2))) :=
    measurePreserving_toLp_pi_gaussianReal (Fin 2)
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-Real.sin θ, Real.cos θ]
  have huv : ⟪u, v⟫ = 0 := by
    simp only [u, v, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hu : ‖u‖₊ ^ 2 = 1 := by
    ext
    simp only [NNReal.coe_pow, coe_nnNorm, NNReal.coe_one, ← real_inner_self_eq_norm_sq, u,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    simpa [sq] using Real.cos_sq_add_sin_sq θ
  have hv : ‖v‖₊ ^ 2 = 1 := by
    ext
    simp only [NNReal.coe_pow, coe_nnNorm, NNReal.coe_one, ← real_inner_self_eq_norm_sq, v,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    simpa [sq] using Real.sin_sq_add_cos_sq θ
  have hmap := stdGaussian_map_inner_prod huv
  rw [hu, hv] at hmap
  have hrot_meas : Measurable (fun p : ℝ × ℝ ↦
      (Real.cos θ * p.1 + Real.sin θ * p.2, -Real.sin θ * p.1 + Real.cos θ * p.2)) := by
    fun_prop
  refine ⟨hrot_meas, ?_⟩
  rw [← he.map_eq, Measure.map_map hrot_meas he.measurable]
  have hcomp : ((fun p : ℝ × ℝ ↦ (Real.cos θ * p.1 + Real.sin θ * p.2,
        -Real.sin θ * p.1 + Real.cos θ * p.2)) ∘ e) =
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (⟪u, x⟫, ⟪v, x⟫)) ∘ WithLp.toLp 2 := by
    funext x
    simp only [Function.comp_apply, e, MeasurableEquiv.finTwoArrow_apply, u, v,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact Prod.ext (by ring) (by ring)
  have hinner_meas : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (⟪u, x⟫, ⟪v, x⟫)) := by
    fun_prop
  rw [hcomp, ← Measure.map_map hinner_meas htoLp.measurable, htoLp.map_eq, hmap, he.map_eq]

private theorem measurePreserving_rot_pi {ι : Type*} [Fintype ι] (θ : ℝ) :
    MeasurePreserving
      (fun q : (ι → ℝ) × (ι → ℝ) ↦
        (fun i ↦ Real.cos θ * q.1 i + Real.sin θ * q.2 i,
         fun i ↦ -Real.sin θ * q.1 i + Real.cos θ * q.2 i))
      ((Measure.pi fun _ : ι ↦ gaussianReal 0 1).prod (Measure.pi fun _ : ι ↦ gaussianReal 0 1))
      ((Measure.pi fun _ : ι ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : ι ↦ gaussianReal 0 1)) := by
  let rot1 : ℝ × ℝ → ℝ × ℝ := fun p ↦
    (Real.cos θ * p.1 + Real.sin θ * p.2, -Real.sin θ * p.1 + Real.cos θ * p.2)
  have h1 := measurePreserving_rot_prod_one θ
  have hmp_arrow := measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι
    (fun _ : ι ↦ gaussianReal 0 1) (fun _ : ι ↦ gaussianReal 0 1)
  have hmeas_rot : Measurable (fun q : (ι → ℝ) × (ι → ℝ) ↦
      (fun i ↦ Real.cos θ * q.1 i + Real.sin θ * q.2 i,
       fun i ↦ -Real.sin θ * q.1 i + Real.cos θ * q.2 i)) := by
    fun_prop
  refine ⟨hmeas_rot, ?_⟩
  have hpi := Measure.pi_map_pi (μ := fun _ : ι ↦ (gaussianReal 0 1).prod (gaussianReal 0 1))
    (f := fun _ : ι ↦ rot1) (fun _ ↦ h1.measurable.aemeasurable)
  have hmeas_pi : Measurable (fun f : ι → ℝ × ℝ ↦ fun i ↦ rot1 (f i)) := by
    exact measurable_pi_iff.2 fun i ↦ h1.measurable.comp (measurable_pi_apply i)
  rw [← hmp_arrow.map_eq, Measure.map_map hmeas_rot hmp_arrow.measurable]
  have hcomp : ((fun q : (ι → ℝ) × (ι → ℝ) ↦
        (fun i ↦ Real.cos θ * q.1 i + Real.sin θ * q.2 i,
         fun i ↦ -Real.sin θ * q.1 i + Real.cos θ * q.2 i)) ∘
      MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι) =
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι) ∘ (fun f : ι → ℝ × ℝ ↦ fun i ↦ rot1 (f i)) :=
    rfl
  rw [hcomp, ← Measure.map_map hmp_arrow.measurable hmeas_pi, hpi]
  have h1_map : Measure.map rot1 ((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := h1.map_eq
  rw [show (fun _ : ι ↦ Measure.map rot1 ((gaussianReal 0 1).prod (gaussianReal 0 1))) =
      (fun _ : ι ↦ (gaussianReal 0 1).prod (gaussianReal 0 1)) from funext fun _ ↦ h1_map]

private theorem multilinearDerivCoeff_eval_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : Finset ι → ℝ) (j : ι) (u : ι → ℝ) :
    multilinearEval (multilinearDerivCoeff c j) u =
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ j ∈ S), c S * ∏ i ∈ S.erase j, u i := by
  have h1 := multilinearEval_update c j u 1
  have h0 := multilinearEval_update c j u 0
  have hdiff : multilinearEval (multilinearDerivCoeff c j) u =
      multilinearEval c (Function.update u j 1) - multilinearEval c (Function.update u j 0) := by
    linarith
  rw [hdiff, multilinearEval_def, multilinearEval_def, ← Finset.sum_sub_distrib]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset ι ↦ j ∈ S)]
  have hnot : ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ j ∉ S),
      (c S * ∏ i ∈ S, Function.update u j 1 i - c S * ∏ i ∈ S, Function.update u j 0 i) = 0 := by
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hjS : j ∉ S := (Finset.mem_filter.1 hS).2
    have hprod1 : ∏ i ∈ S, Function.update u j 1 i = ∏ i ∈ S, u i :=
      Finset.prod_congr rfl fun i hi ↦ Function.update_of_ne (fun h : i = j ↦ hjS (h ▸ hi)) _ _
    have hprod0 : ∏ i ∈ S, Function.update u j 0 i = ∏ i ∈ S, u i :=
      Finset.prod_congr rfl fun i hi ↦ Function.update_of_ne (fun h : i = j ↦ hjS (h ▸ hi)) _ _
    rw [hprod1, hprod0, sub_self]
  rw [hnot, add_zero]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hjS : j ∈ S := (Finset.mem_filter.1 hS).2
  rw [← Finset.mul_prod_erase S _ hjS, ← Finset.mul_prod_erase S _ hjS,
    Function.update_self, Function.update_self, one_mul, zero_mul, mul_zero, sub_zero]
  congr 1
  exact Finset.prod_congr rfl fun i hi ↦
    Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _

private theorem hasDerivAt_finset_prod_real {ι : Type*} [DecidableEq ι] (S : Finset ι)
    {f f' : ι → ℝ → ℝ} {θ : ℝ} (h : ∀ i ∈ S, HasDerivAt (f i) (f' i θ) θ) :
    HasDerivAt (fun t ↦ ∏ i ∈ S, f i t)
      (∑ j ∈ S, f' j θ * ∏ i ∈ S.erase j, f i θ) θ := by
  induction S using Finset.induction with
  | empty => simp [hasDerivAt_const]
  | insert a s ha ih =>
    have hfun : (fun t ↦ ∏ i ∈ insert a s, f i t) = fun t ↦ f a t * ∏ i ∈ s, f i t := by
      funext t; exact Finset.prod_insert ha
    rw [hfun]
    have hder := (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
    convert hder using 1
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : a ≠ j := fun heq ↦ ha (heq ▸ hj)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]
    ring

private theorem hasDerivAt_multilinearEval_rot {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : Finset ι → ℝ) (x y : ι → ℝ) (θ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ multilinearEval c (fun i ↦ Real.cos t * x i + Real.sin t * y i))
      (∑ j : ι, (-Real.sin θ * x j + Real.cos θ * y j) *
        multilinearEval (multilinearDerivCoeff c j)
          (fun i ↦ Real.cos θ * x i + Real.sin θ * y i))
      θ := by
  have hcoord : ∀ i : ι, HasDerivAt (fun t : ℝ ↦ Real.cos t * x i + Real.sin t * y i)
      (-Real.sin θ * x i + Real.cos θ * y i) θ := fun i ↦
    ((Real.hasDerivAt_cos θ).mul_const (x i)).add ((Real.hasDerivAt_sin θ).mul_const (y i))
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ S : Finset ι, c S * ∏ i ∈ S, (Real.cos t * x i + Real.sin t * y i))
      (∑ S : Finset ι, c S * ∑ j ∈ S, (-Real.sin θ * x j + Real.cos θ * y j) *
        ∏ i ∈ S.erase j, (Real.cos θ * x i + Real.sin θ * y i))
      θ := by
    refine HasDerivAt.fun_sum fun S _ ↦
      (hasDerivAt_finset_prod_real S
        (f := fun i t ↦ Real.cos t * x i + Real.sin t * y i)
        (f' := fun i t ↦ -Real.sin t * x i + Real.cos t * y i)
        fun i _ ↦ hcoord i).const_mul (c S)
  have hfun : (fun t : ℝ ↦ multilinearEval c (fun i ↦ Real.cos t * x i + Real.sin t * y i)) =
      fun t : ℝ ↦ ∑ S : Finset ι, c S * ∏ i ∈ S, (Real.cos t * x i + Real.sin t * y i) := by
    funext t; exact multilinearEval_def c _
  rw [hfun]
  convert hsum using 1
  simp_rw [multilinearDerivCoeff_eval_eq_sum, Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Finset.sum_filter]
  have hfil : Finset.univ.filter (fun j : ι ↦ j ∈ S) = S := by ext j; simp
  rw [hfil]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private theorem volume_sublevel_of_deriv_ne_zero {g g' : ℝ → ℝ} {a b ε δ : ℝ}
    (hab : a < b) (_hε : 0 < ε) (hδ : 0 < δ)
    (hderiv : ∀ θ : ℝ, HasDerivAt g (g' θ) θ) (hg'cont : Continuous g')
    (hne : ∀ θ ∈ Set.Ioo a b, g' θ ≠ 0) :
    volume {θ ∈ Set.Ioo a b | |g θ| ≤ ε ∧ δ ≤ |g' θ|} ≤ ENNReal.ofReal (2 * ε / δ) := by
  have hgcont : Continuous g := continuous_iff_continuousAt.2 fun θ ↦ (hderiv θ).continuousAt
  have hsign : (∀ θ ∈ Set.Ioo a b, 0 < g' θ) ∨ (∀ θ ∈ Set.Ioo a b, g' θ < 0) := by
    let m := (a + b) / 2
    have hm : m ∈ Set.Ioo a b := ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩
    rcases lt_or_gt_of_ne (hne m hm) with hneg | hpos
    · right
      intro θ hθ
      by_contra hge
      push Not at hge
      have hpos' : 0 < g' θ := lt_of_le_of_ne hge (hne θ hθ).symm
      have h0mem : (0 : ℝ) ∈ Set.Icc (g' m) (g' θ) := ⟨hneg.le, hpos'.le⟩
      rcases le_or_gt m θ with hmθ | hθm
      · obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc hmθ hg'cont.continuousOn h0mem
        exact hne c ⟨lt_of_lt_of_le hm.1 hc.1, lt_of_le_of_lt hc.2 hθ.2⟩ hgc
      · obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc' hθm.le hg'cont.continuousOn h0mem
        exact hne c ⟨lt_of_lt_of_le hθ.1 hc.1, lt_of_le_of_lt hc.2 hm.2⟩ hgc
    · left
      intro θ hθ
      by_contra hle
      push Not at hle
      have hneg' : g' θ < 0 := lt_of_le_of_ne hle (hne θ hθ)
      have h0mem : (0 : ℝ) ∈ Set.Icc (g' θ) (g' m) := ⟨hneg'.le, hpos.le⟩
      rcases le_or_gt θ m with hθm | hmθ
      · obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc hθm hg'cont.continuousOn h0mem
        exact hne c ⟨lt_of_lt_of_le hθ.1 hc.1, lt_of_le_of_lt hc.2 hm.2⟩ hgc
      · obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc' hmθ.le hg'cont.continuousOn h0mem
        exact hne c ⟨lt_of_lt_of_le hm.1 hc.1, lt_of_le_of_lt hc.2 hθ.2⟩ hgc
  have hpos_case : ∀ (f f' : ℝ → ℝ), (∀ θ, HasDerivAt f (f' θ) θ) → Continuous f → Continuous f' →
      (∀ θ ∈ Set.Ioo a b, 0 < f' θ) →
      volume {θ ∈ Set.Ioo a b | |f θ| ≤ ε ∧ δ ≤ |f' θ|} ≤ ENNReal.ofReal (2 * ε / δ) := by
    intro f f' hfd hfc hf'c hf'pos
    let A : Set ℝ := {θ ∈ Set.Ioo a b | |f θ| ≤ ε ∧ δ ≤ |f' θ|}
    change volume A ≤ ENNReal.ofReal (2 * ε / δ)
    by_cases hAne : A.Nonempty
    · have hAbddB : BddBelow A := ⟨a, fun θ hθ ↦ hθ.1.1.le⟩
      have hAbddA : BddAbove A := ⟨b, fun θ hθ ↦ hθ.1.2.le⟩
      let u := sInf A
      let v := sSup A
      have huv : u ≤ v := by
        obtain ⟨x₀, hx₀⟩ := hAne
        exact (csInf_le hAbddB hx₀).trans (le_csSup hAbddA hx₀)
      have hau : a ≤ u := le_csInf hAne fun θ hθ ↦ hθ.1.1.le
      have hvb : v ≤ b := csSup_le hAne fun θ hθ ↦ hθ.1.2.le
      have hfu : -ε ≤ f u := by
        by_contra hlt
        push Not at hlt
        have hev : ∀ᶠ θ in nhds u, f θ < -ε :=
          hfc.continuousAt.eventually (Iio_mem_nhds hlt)
        obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
        obtain ⟨θ, hθA, hθlt⟩ := exists_lt_of_csInf_lt hAne (show u < u + η by linarith)
        have huθ : u ≤ θ := csInf_le hAbddB hθA
        have hdist : dist θ u < η := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
        have hfθ := hball hdist
        have := (abs_le.1 hθA.2.1).1
        linarith
      have hfv : f v ≤ ε := by
        by_contra hgt
        push Not at hgt
        have hev : ∀ᶠ θ in nhds v, ε < f θ :=
          hfc.continuousAt.eventually (Ioi_mem_nhds hgt)
        obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
        obtain ⟨θ, hθA, hθgt⟩ := exists_lt_of_lt_csSup hAne (show v - η < v by linarith)
        have hθv : θ ≤ v := le_csSup hAbddA hθA
        have hdist : dist θ v < η := by
          rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
        have hfθ := hball hdist
        have := (abs_le.1 hθA.2.1).2
        linarith
      have hAmeas : MeasurableSet A :=
        measurableSet_Ioo.inter
          ((measurableSet_Iic.preimage hfc.abs.measurable).inter
            (measurableSet_Ici.preimage hf'c.abs.measurable))
      have hAsub : A ⊆ Set.Icc u v := fun θ hθ ↦ ⟨csInf_le hAbddB hθ, le_csSup hAbddA hθ⟩
      have hAvol_fin : volume A < ⊤ :=
        lt_of_le_of_lt (measure_mono hAsub) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
      have hftc : ∫ θ in u..v, f' θ = f v - f u :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hfd θ)
          (hf'c.intervalIntegrable u v)
      have hf'_nn_Icc : ∀ θ ∈ Set.Icc a b, 0 ≤ f' θ := by
        intro θ hθ
        by_cases hθlt : θ < b
        · by_cases haθ : a < θ
          · exact (hf'pos θ ⟨haθ, hθlt⟩).le
          · have hθeq : θ = a := le_antisymm (not_lt.1 haθ) hθ.1
            subst hθeq
            have : Filter.NeBot (nhdsWithin θ (Set.Ioo θ b)) := by
              rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hab.ne]; exact ⟨le_rfl, hab.le⟩
            exact ge_of_tendsto (hf'c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
              (eventually_nhdsWithin_of_forall fun t (ht : t ∈ Set.Ioo θ b) ↦ (hf'pos t ht).le)
        · have hθeq : θ = b := le_antisymm hθ.2 (not_lt.1 hθlt)
          subst hθeq
          have : Filter.NeBot (nhdsWithin θ (Set.Ioo a θ)) := by
            rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hab.ne]; exact ⟨hab.le, le_rfl⟩
          exact ge_of_tendsto (hf'c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
            (eventually_nhdsWithin_of_forall fun t ht ↦ (hf'pos t ht).le)
      have hint_ge : δ * (volume A).toReal ≤ ∫ θ in u..v, f' θ := by
        rw [intervalIntegral.integral_of_le huv]
        have hAeq : volume (A ∩ Set.Ioc u v) = volume A := by
          have hsub1 : A ∩ Set.Ioc u v ⊆ A := Set.inter_subset_left
          have hdiff : A \ (A ∩ Set.Ioc u v) ⊆ {u} := by
            intro θ ⟨hθA, hnot⟩
            have hcc := hAsub hθA
            have : θ ≤ u := by
              by_contra hgt; push Not at hgt
              exact hnot ⟨hθA, hgt, hcc.2⟩
            exact Set.mem_singleton_iff.2 (le_antisymm this hcc.1)
          have hzero : volume (A \ (A ∩ Set.Ioc u v)) = 0 :=
            measure_mono_null hdiff Real.volume_singleton
          have hunion : (A ∩ Set.Ioc u v) ∪ (A \ (A ∩ Set.Ioc u v)) = A :=
            Set.union_sdiff_cancel hsub1
          have := measure_union_le (μ := volume) (A ∩ Set.Ioc u v) (A \ (A ∩ Set.Ioc u v))
          rw [hunion, hzero, add_zero] at this
          exact le_antisymm (measure_mono hsub1) this
        have hle_int : ∫ θ in Set.Ioc u v, (A.indicator (fun _ ↦ δ) θ) ≤
            ∫ θ in Set.Ioc u v, f' θ := by
          refine setIntegral_mono_on ?_ (hf'c.integrableOn_Ioc) measurableSet_Ioc fun θ hθ ↦ ?_
          · exact (integrableOn_const
              (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).indicator hAmeas
          · by_cases hθA : θ ∈ A
            · rw [Set.indicator_of_mem hθA]
              have hpos : 0 < f' θ := hf'pos θ hθA.1
              have hge := hθA.2.2
              rwa [abs_of_pos hpos] at hge
            · rw [Set.indicator_of_notMem hθA]
              exact hf'_nn_Icc θ ⟨hau.trans hθ.1.le, hθ.2.trans hvb⟩
        have hind_val : ∫ θ in Set.Ioc u v, (A.indicator (fun _ ↦ δ) θ) =
            δ * (volume A).toReal := by
          rw [setIntegral_indicator hAmeas, setIntegral_const, smul_eq_mul, mul_comm,
            Set.inter_comm, Measure.real, hAeq]
        linarith
      have hreal : (volume A).toReal ≤ 2 * ε / δ := by
        rw [le_div_iff₀ hδ]
        linarith
      rw [← ENNReal.ofReal_toReal hAvol_fin.ne]
      exact ENNReal.ofReal_le_ofReal hreal
    · rw [Set.not_nonempty_iff_eq_empty.1 hAne, measure_empty]
      exact bot_le
  rcases hsign with hpos | hneg
  · exact hpos_case g g' hderiv hgcont hg'cont hpos
  · have h := hpos_case (fun θ ↦ -g θ) (fun θ ↦ -g' θ) (fun θ ↦ (hderiv θ).neg)
      hgcont.neg hg'cont.neg (fun θ hθ ↦ neg_pos.2 (hneg θ hθ))
    simpa only [abs_neg] using h

private theorem volume_sublevel_of_finset_zeros {g g' : ℝ → ℝ} {a b ε δ : ℝ}
    (hab : a < b) (hε : 0 < ε) (hδ : 0 < δ)
    (hderiv : ∀ θ : ℝ, HasDerivAt g (g' θ) θ) (hg'cont : Continuous g')
    (Z : Finset ℝ) (hZsub : ∀ z ∈ Z, z ∈ Set.Ioo a b)
    (hne : ∀ θ ∈ Set.Ioo a b, θ ∉ Z → g' θ ≠ 0) :
    volume {θ ∈ Set.Ioo a b | |g θ| ≤ ε ∧ δ ≤ |g' θ|} ≤
      ENNReal.ofReal (((Z.card + 1 : ℕ) : ℝ) * (2 * ε / δ)) := by
  induction hn : Z.card using Nat.strong_induction_on generalizing a b Z with
  | ind n ih =>
    subst hn
    rcases Z.eq_empty_or_nonempty with rfl | hZne
    · simp only [Finset.card_empty, zero_add, Nat.cast_one, one_mul]
      exact volume_sublevel_of_deriv_ne_zero hab hε hδ hderiv hg'cont
        fun θ hθ ↦ hne θ hθ (Finset.notMem_empty θ)
    · obtain ⟨z, hz⟩ := hZne
      have hzIoo := hZsub z hz
      let Z₁ := Z.filter (· < z)
      let Z₂ := Z.filter (z < ·)
      have hcard_sum : Z₁.card + Z₂.card + 1 = Z.card := by
        have hdisj : Disjoint Z₁ Z₂ := Finset.disjoint_left.2 fun x h1 h2 ↦ by
          have := (Finset.mem_filter.1 h1).2
          have := (Finset.mem_filter.1 h2).2
          linarith
        have hunion : Z₁ ∪ Z₂ = Z.erase z := by
          ext x
          simp only [Z₁, Z₂, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro (⟨hx, hlt⟩ | ⟨hx, hgt⟩)
            · exact ⟨hlt.ne, hx⟩
            · exact ⟨hgt.ne', hx⟩
          · rintro ⟨hne', hx⟩
            rcases lt_or_gt_of_ne hne' with hlt | hgt
            · exact Or.inl ⟨hx, hlt⟩
            · exact Or.inr ⟨hx, hgt⟩
        have h1 : (Z₁ ∪ Z₂).card = Z₁.card + Z₂.card := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_erase_of_mem hz] at h1
        have hpos : 0 < Z.card := Finset.card_pos.2 ⟨z, hz⟩
        omega
      have hsub : {θ ∈ Set.Ioo a b | |g θ| ≤ ε ∧ δ ≤ |g' θ|} ⊆
          {θ ∈ Set.Ioo a z | |g θ| ≤ ε ∧ δ ≤ |g' θ|} ∪
          ({θ ∈ Set.Ioo z b | |g θ| ≤ ε ∧ δ ≤ |g' θ|} ∪ {z}) := by
        intro θ ⟨hθ, hcond⟩
        rcases lt_trichotomy θ z with hlt | rfl | hgt
        · exact Or.inl ⟨⟨hθ.1, hlt⟩, hcond⟩
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl ⟨⟨hgt, hθ.2⟩, hcond⟩)
      have h1 := ih Z₁.card (by omega) hzIoo.1 Z₁
        (fun x hx ↦ ⟨(hZsub x (Finset.mem_filter.1 hx).1).1, (Finset.mem_filter.1 hx).2⟩)
        (fun θ hθ hnot ↦ hne θ ⟨hθ.1, hθ.2.trans hzIoo.2⟩
          fun hmem ↦ hnot (Finset.mem_filter.2 ⟨hmem, hθ.2⟩)) rfl
      have h2 := ih Z₂.card (by omega) hzIoo.2 Z₂
        (fun x hx ↦ ⟨(Finset.mem_filter.1 hx).2, (hZsub x (Finset.mem_filter.1 hx).1).2⟩)
        (fun θ hθ hnot ↦ hne θ ⟨hzIoo.1.trans hθ.1, hθ.2⟩
          fun hmem ↦ hnot (Finset.mem_filter.2 ⟨hmem, hθ.1⟩)) rfl
      calc volume {θ ∈ Set.Ioo a b | |g θ| ≤ ε ∧ δ ≤ |g' θ|}
          ≤ volume ({θ ∈ Set.Ioo a z | |g θ| ≤ ε ∧ δ ≤ |g' θ|} ∪
              ({θ ∈ Set.Ioo z b | |g θ| ≤ ε ∧ δ ≤ |g' θ|} ∪ {z})) := measure_mono hsub
        _ ≤ volume {θ ∈ Set.Ioo a z | |g θ| ≤ ε ∧ δ ≤ |g' θ|} +
              (volume {θ ∈ Set.Ioo z b | |g θ| ≤ ε ∧ δ ≤ |g' θ|} + volume ({z} : Set ℝ)) :=
            (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
        _ ≤ ENNReal.ofReal (((Z₁.card + 1 : ℕ) : ℝ) * (2 * ε / δ)) +
              (ENNReal.ofReal (((Z₂.card + 1 : ℕ) : ℝ) * (2 * ε / δ)) + 0) := by
            rw [Real.volume_singleton]; exact add_le_add h1 (add_le_add h2 le_rfl)
        _ = ENNReal.ofReal (((Z.card + 1 : ℕ) : ℝ) * (2 * ε / δ)) := by
            rw [add_zero, ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            have : ((Z₁.card + 1 : ℕ) : ℝ) + ((Z₂.card + 1 : ℕ) : ℝ) =
                ((Z.card + 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : (Z₁.card + 1) + (Z₂.card + 1) = Z.card + 1)
            rw [← add_mul, this]

private theorem volume_rot_sublevel_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} {c : Finset ι → ℝ} (hc : ∀ S : Finset ι, d < S.card → c S = 0)
    (x y : ι → ℝ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    volume {θ ∈ Set.Ioo (-Real.pi) Real.pi |
      |multilinearEval c (fun i ↦ Real.cos θ * x i + Real.sin θ * y i)| ≤ ε ∧
      δ ≤ |∑ j : ι, (-Real.sin θ * x j + Real.cos θ * y j) *
        multilinearEval (multilinearDerivCoeff c j)
          (fun i ↦ Real.cos θ * x i + Real.sin θ * y i)|} ≤
      ENNReal.ofReal (((2 * d + 1 : ℕ) : ℝ) * (2 * ε / δ)) := by
  classical
  let g (θ : ℝ) : ℝ :=
    multilinearEval c (fun i ↦ Real.cos θ * x i + Real.sin θ * y i)
  let g' (θ : ℝ) : ℝ :=
    ∑ j : ι, (-Real.sin θ * x j + Real.cos θ * y j) *
      multilinearEval (multilinearDerivCoeff c j)
        (fun i ↦ Real.cos θ * x i + Real.sin θ * y i)
  have hderiv : ∀ θ, HasDerivAt g (g' θ) θ := hasDerivAt_multilinearEval_rot c x y
  have hg'cont : Continuous g' := by
    have h1 : ∀ j : ι, Continuous fun θ : ℝ ↦ (-Real.sin θ * x j + Real.cos θ * y j) *
        multilinearEval (multilinearDerivCoeff c j)
          (fun i ↦ Real.cos θ * x i + Real.sin θ * y i) := fun j ↦
      ((Real.continuous_sin.neg.mul continuous_const).add
        (Real.continuous_cos.mul continuous_const)).mul
        ((continuous_multilinearEval _).comp (continuous_pi fun i ↦
          (Real.continuous_cos.mul continuous_const).add
            (Real.continuous_sin.mul continuous_const)))
    dsimp only [g']
    fun_prop
  let Q : Polynomial ℝ := 1 + Polynomial.X ^ 2
  let U (i : ι) : Polynomial ℝ :=
    Polynomial.C (x i) * (1 - Polynomial.X ^ 2) + Polynomial.C (2 * y i) * Polynomial.X
  let V (i : ι) : Polynomial ℝ :=
    Polynomial.C (-2 * x i) * Polynomial.X + Polynomial.C (y i) * (1 - Polynomial.X ^ 2)
  let P : Polynomial ℝ :=
    ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
      Polynomial.C (c S) * Q ^ (d - S.card) *
        ∑ j ∈ S, V j * ∏ i ∈ S.erase j, U i
  have hdegQ : Q.natDegree ≤ 2 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by simp))
  have hdeg1sub : ((1 : Polynomial ℝ) - Polynomial.X ^ 2).natDegree ≤ 2 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  have hdegU : ∀ i, (U i).natDegree ≤ 2 := fun i ↦
    (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le _ _).trans hdeg1sub)
        ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  have hdegV : ∀ i, (V i).natDegree ≤ 2 := fun i ↦
    (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
        ((Polynomial.natDegree_C_mul_le _ _).trans hdeg1sub))
  have hdegP : P.natDegree ≤ 2 * d := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun S hS ↦ ?_⟩
    have hSd : S.card ≤ d := (Finset.mem_filter.1 hS).2
    refine (Polynomial.natDegree_mul_le).trans ?_
    have h1 : (Polynomial.C (c S) * Q ^ (d - S.card)).natDegree ≤ 2 * (d - S.card) :=
      (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_pow_le).trans
          ((Nat.mul_le_mul_left (d - S.card) hdegQ).trans_eq (mul_comm _ _)))
    have h2 : (∑ j ∈ S, V j * ∏ i ∈ S.erase j, U i).natDegree ≤ 2 * S.card := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun j hj ↦ ?_⟩
      refine (Polynomial.natDegree_mul_le).trans ?_
      have hprod : (∏ i ∈ S.erase j, U i).natDegree ≤ 2 * (S.erase j).card := by
        refine (Polynomial.natDegree_prod_le _ _).trans ?_
        calc ∑ i ∈ S.erase j, (U i).natDegree
            ≤ ∑ _i ∈ S.erase j, 2 := Finset.sum_le_sum fun i _ ↦ hdegU i
          _ = 2 * (S.erase j).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hV := hdegV j
      have her := Finset.card_erase_of_mem hj
      have hpos : 1 ≤ S.card := Finset.card_pos.2 ⟨j, hj⟩
      omega
    omega
  have hWeier : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi,
      P.eval (Real.tan (θ / 2)) = (1 + Real.tan (θ / 2) ^ 2) ^ d * g' θ := by
    intro θ hθ
    have hcos_pos : 0 < Real.cos (θ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hcos_ne : Real.cos (θ / 2) ≠ 0 := hcos_pos.ne'
    let t := Real.tan (θ / 2)
    have h1t : 1 + t ^ 2 = 1 / Real.cos (θ / 2) ^ 2 := by
      dsimp only [t]
      rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcos_ne),
        Real.cos_sq_add_sin_sq]
    have hcosθ : (1 + t ^ 2) * Real.cos θ = 1 - t ^ 2 := by
      have h2 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
        have := Real.cos_two_mul (θ / 2)
        rwa [mul_div_cancel₀ _ two_ne_zero] at this
      rw [h1t, h2]
      have : t ^ 2 = Real.sin (θ / 2) ^ 2 / Real.cos (θ / 2) ^ 2 := by
        simp [t, Real.tan_eq_sin_div_cos, div_pow]
      rw [this]
      have hsc := Real.cos_sq_add_sin_sq (θ / 2)
      field_simp [hcos_ne]
      linarith
    have hsinθ : (1 + t ^ 2) * Real.sin θ = 2 * t := by
      have h2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
        have := Real.sin_two_mul (θ / 2)
        rwa [mul_div_cancel₀ _ two_ne_zero] at this
      rw [h1t, h2]
      dsimp only [t]
      rw [Real.tan_eq_sin_div_cos]
      field_simp [hcos_ne]
    have hUeval : ∀ i, (U i).eval t = (1 + t ^ 2) * (Real.cos θ * x i + Real.sin θ * y i) := by
      intro i
      simp only [U, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X]
      calc x i * (1 - t ^ 2) + 2 * y i * t
          = x i * (1 - t ^ 2) + y i * (2 * t) := by ring
        _ = x i * ((1 + t ^ 2) * Real.cos θ) + y i * ((1 + t ^ 2) * Real.sin θ) := by
            rw [hcosθ, hsinθ]
        _ = (1 + t ^ 2) * (Real.cos θ * x i + Real.sin θ * y i) := by ring
    have hVeval : ∀ i, (V i).eval t = (1 + t ^ 2) * (-Real.sin θ * x i + Real.cos θ * y i) := by
      intro i
      simp only [V, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X]
      calc -2 * x i * t + y i * (1 - t ^ 2)
          = -x i * (2 * t) + y i * (1 - t ^ 2) := by ring
        _ = -x i * ((1 + t ^ 2) * Real.sin θ) + y i * ((1 + t ^ 2) * Real.cos θ) := by
            rw [hcosθ, hsinθ]
        _ = (1 + t ^ 2) * (-Real.sin θ * x i + Real.cos θ * y i) := by ring
    have hQeval : Q.eval t = 1 + t ^ 2 := by simp [Q]
    have hg'_eq : g' θ = ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
        c S * ∑ j ∈ S, (-Real.sin θ * x j + Real.cos θ * y j) *
          ∏ i ∈ S.erase j, (Real.cos θ * x i + Real.sin θ * y i) := by
      calc g' θ
          = ∑ j : ι, ∑ S : Finset ι,
              if j ∈ S then (-Real.sin θ * x j + Real.cos θ * y j) *
                (c S * ∏ i ∈ S.erase j, (Real.cos θ * x i + Real.sin θ * y i)) else 0 := by
              dsimp only [g']
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [multilinearDerivCoeff_eval_eq_sum, Finset.mul_sum, Finset.sum_filter]
        _ = ∑ S : Finset ι, c S * ∑ j ∈ S, (-Real.sin θ * x j + Real.cos θ * y j) *
              ∏ i ∈ S.erase j, (Real.cos θ * x i + Real.sin θ * y i) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun S _ ↦ ?_
              rw [← Finset.sum_filter, Finset.mul_sum]
              have hfil : Finset.univ.filter (fun j : ι ↦ j ∈ S) = S := by ext j; simp
              rw [hfil]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
              c S * ∑ j ∈ S, (-Real.sin θ * x j + Real.cos θ * y j) *
                ∏ i ∈ S.erase j, (Real.cos θ * x i + Real.sin θ * y i) := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
                (fun S : Finset ι ↦ S.card ≤ d)]
              have h0 : ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ ¬S.card ≤ d),
                  c S * ∑ j ∈ S, (-Real.sin θ * x j + Real.cos θ * y j) *
                    ∏ i ∈ S.erase j, (Real.cos θ * x i + Real.sin θ * y i) = 0 :=
                Finset.sum_eq_zero fun S hS ↦ by simp [hc S (not_le.1 (Finset.mem_filter.1 hS).2)]
              rw [h0, add_zero]
    change Polynomial.evalRingHom t P = (1 + t ^ 2) ^ d * g' θ
    dsimp only [P]
    rw [map_sum, hg'_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hSd : S.card ≤ d := (Finset.mem_filter.1 hS).2
    rw [map_mul, map_mul, map_pow, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      hQeval, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Polynomial.eval_mul, hVeval, ← Polynomial.coe_evalRingHom, map_prod]
    simp_rw [Polynomial.coe_evalRingHom, hUeval, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_erase_of_mem hj]
    have hpos : 1 ≤ S.card := Finset.card_pos.2 ⟨j, hj⟩
    have hexp : (1 + t ^ 2) ^ (d - S.card) * (1 + t ^ 2) * (1 + t ^ 2) ^ (S.card - 1) =
        (1 + t ^ 2) ^ d := by
      rw [← pow_succ, ← pow_add]
      congr 1; omega
    calc c S * (1 + t ^ 2) ^ (d - S.card) *
          ((1 + t ^ 2) * (-Real.sin θ * x j + Real.cos θ * y j) *
            ((1 + t ^ 2) ^ (S.card - 1) *
              ∏ i ∈ S.erase j, (Real.cos θ * x i + Real.sin θ * y i)))
        = ((1 + t ^ 2) ^ (d - S.card) * (1 + t ^ 2) * (1 + t ^ 2) ^ (S.card - 1)) *
            (c S * ((-Real.sin θ * x j + Real.cos θ * y j) *
              ∏ i ∈ S.erase j, (Real.cos θ * x i + Real.sin θ * y i))) := by ring
      _ = (1 + t ^ 2) ^ d * (c S * ((-Real.sin θ * x j + Real.cos θ * y j) *
            ∏ i ∈ S.erase j, (Real.cos θ * x i + Real.sin θ * y i))) := by rw [hexp]
  by_cases hP0 : P = 0
  · have hemp : {θ ∈ Set.Ioo (-Real.pi) Real.pi | |g θ| ≤ ε ∧ δ ≤ |g' θ|} = ∅ := by
      ext θ
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨hθ, _, hge⟩
      have hw := hWeier θ hθ
      rw [hP0, Polynomial.eval_zero] at hw
      have hpos : (0 : ℝ) < (1 + Real.tan (θ / 2) ^ 2) ^ d := by positivity
      have hg'0 : g' θ = 0 := by
        rcases mul_eq_zero.1 hw.symm with h1 | h2
        · exact absurd h1 hpos.ne'
        · exact h2
      rw [hg'0, abs_zero] at hge
      linarith
    change volume {θ ∈ Set.Ioo (-Real.pi) Real.pi | |g θ| ≤ ε ∧ δ ≤ |g' θ|} ≤ _
    rw [hemp, measure_empty]
    exact bot_le
  · let Z : Finset ℝ := P.roots.toFinset.image (fun t ↦ 2 * Real.arctan t)
    have hZsub : ∀ z ∈ Z, z ∈ Set.Ioo (-Real.pi) Real.pi := by
      intro z hz
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hz
      have h1 := Real.neg_pi_div_two_lt_arctan t
      have h2 := Real.arctan_lt_pi_div_two t
      exact ⟨by linarith, by linarith⟩
    have hZcard : Z.card ≤ 2 * d := by
      calc Z.card ≤ P.roots.toFinset.card := Finset.card_image_le
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ ≤ 2 * d := hdegP
    have hne : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi, θ ∉ Z → g' θ ≠ 0 := by
      intro θ hθ hnot h0
      have hw := hWeier θ hθ
      rw [h0, mul_zero] at hw
      have hmem : Real.tan (θ / 2) ∈ P.roots.toFinset :=
        Multiset.mem_toFinset.2 ((Polynomial.mem_roots hP0).2 hw)
      have harc : 2 * Real.arctan (Real.tan (θ / 2)) = θ := by
        rw [Real.arctan_tan (by linarith [hθ.1]) (by linarith [hθ.2])]; ring
      exact hnot (Finset.mem_image.2 ⟨Real.tan (θ / 2), hmem, harc⟩)
    refine (volume_sublevel_of_finset_zeros (by linarith [Real.pi_pos]) hε hδ hderiv hg'cont
      Z hZsub hne).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (by omega : Z.card + 1 ≤ 2 * d + 1)

private theorem measureReal_rot_sublevel_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} {c : Finset ι → ℝ} (hc : ∀ S : Finset ι, d < S.card → c S = 0)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ((Measure.pi fun _ : ι ↦ gaussianReal 0 1).prod
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1)).real
      {q : (ι → ℝ) × (ι → ℝ) |
        |multilinearEval c q.1| ≤ ε ∧
        δ ≤ |∑ j : ι, q.2 j * multilinearEval (multilinearDerivCoeff c j) q.1|} ≤
      ((2 * d + 1 : ℕ) : ℝ) / Real.pi * (ε / δ) := by
  let γ := Measure.pi (fun _ : ι ↦ gaussianReal 0 1)
  let μ := γ.prod γ
  let S : Set ((ι → ℝ) × (ι → ℝ)) :=
    {q | |multilinearEval c q.1| ≤ ε ∧
      δ ≤ |∑ j : ι, q.2 j * multilinearEval (multilinearDerivCoeff c j) q.1|}
  have hSmeas : MeasurableSet S := by
    have h1 : Continuous fun q : (ι → ℝ) × (ι → ℝ) ↦ |multilinearEval c q.1| :=
      ((continuous_multilinearEval c).comp continuous_fst).abs
    have h2 : Continuous fun q : (ι → ℝ) × (ι → ℝ) ↦
        |∑ j : ι, q.2 j * multilinearEval (multilinearDerivCoeff c j) q.1| := by
      have hterm : ∀ j : ι, Continuous fun q : (ι → ℝ) × (ι → ℝ) ↦
          q.2 j * multilinearEval (multilinearDerivCoeff c j) q.1 := fun j ↦
        ((continuous_apply j).comp continuous_snd).mul
          ((continuous_multilinearEval _).comp continuous_fst)
      fun_prop
    exact (measurableSet_Iic.preimage h1.measurable).inter
      (measurableSet_Ici.preimage h2.measurable)
  let rot (θ : ℝ) (q : (ι → ℝ) × (ι → ℝ)) : (ι → ℝ) × (ι → ℝ) :=
    (fun i ↦ Real.cos θ * q.1 i + Real.sin θ * q.2 i,
     fun i ↦ -Real.sin θ * q.1 i + Real.cos θ * q.2 i)
  let E : Set (ℝ × ((ι → ℝ) × (ι → ℝ))) :=
    {p | p.1 ∈ Set.Ioo (-Real.pi) Real.pi ∧ rot p.1 p.2 ∈ S}
  have hrot_cont : Continuous fun p : ℝ × ((ι → ℝ) × (ι → ℝ)) ↦ rot p.1 p.2 := by
    refine Continuous.prodMk (continuous_pi fun i ↦ ?_) (continuous_pi fun i ↦ ?_)
    · exact ((Real.continuous_cos.comp continuous_fst).mul
          ((continuous_apply i).comp (continuous_fst.comp continuous_snd))).add
        ((Real.continuous_sin.comp continuous_fst).mul
          ((continuous_apply i).comp (continuous_snd.comp continuous_snd)))
    · exact ((Real.continuous_sin.neg.comp continuous_fst).mul
          ((continuous_apply i).comp (continuous_fst.comp continuous_snd))).add
        ((Real.continuous_cos.comp continuous_fst).mul
          ((continuous_apply i).comp (continuous_snd.comp continuous_snd)))
  have hEmeas : MeasurableSet E :=
    (measurableSet_Ioo.preimage measurable_fst).inter (hSmeas.preimage hrot_cont.measurable)
  have hleft : (volume.prod μ) E = ENNReal.ofReal (2 * Real.pi) * μ S := by
    rw [Measure.prod_apply hEmeas]
    have hslice : ∀ θ : ℝ, μ (Prod.mk θ ⁻¹' E) =
        (Set.Ioo (-Real.pi) Real.pi).indicator (fun _ ↦ μ S) θ := by
      intro θ
      by_cases hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi
      · rw [Set.indicator_of_mem hθ]
        have hpre : Prod.mk θ ⁻¹' E = rot θ ⁻¹' S := by
          ext q; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hθ, h⟩⟩
        rw [hpre, (measurePreserving_rot_pi θ).measure_preimage hSmeas.nullMeasurableSet]
      · rw [Set.indicator_of_notMem hθ]
        have hpre : Prod.mk θ ⁻¹' E = ∅ := by
          ext q; exact ⟨fun h ↦ hθ h.1, False.elim⟩
        rw [hpre, measure_empty]
    simp_rw [hslice, lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo]
    rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, mul_comm]
  have hright : (volume.prod μ) E ≤ ENNReal.ofReal (((2 * d + 1 : ℕ) : ℝ) * (2 * ε / δ)) := by
    rw [Measure.prod_apply_symm hEmeas]
    calc ∫⁻ q, volume ((fun θ ↦ (θ, q)) ⁻¹' E) ∂μ
        ≤ ∫⁻ _q, ENNReal.ofReal (((2 * d + 1 : ℕ) : ℝ) * (2 * ε / δ)) ∂μ := by
          refine lintegral_mono fun q ↦ ?_
          exact volume_rot_sublevel_le hc q.1 q.2 hε hδ
      _ = ENNReal.ofReal (((2 * d + 1 : ℕ) : ℝ) * (2 * ε / δ)) := by
          rw [lintegral_const, measure_univ, mul_one]
  rw [hleft] at hright
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hle_real : (2 * Real.pi) * μ.real S ≤ ((2 * d + 1 : ℕ) : ℝ) * (2 * ε / δ) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ENNReal.ofReal_mul h2pi_pos.le, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top μ S)]
    exact hright
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  calc μ.real S = ((2 * Real.pi) * μ.real S) / (2 * Real.pi) := by field_simp [hpi_pos.ne']
    _ ≤ (((2 * d + 1 : ℕ) : ℝ) * (2 * ε / δ)) / (2 * Real.pi) :=
        div_le_div_of_nonneg_right hle_real h2pi_pos.le
    _ = ((2 * d + 1 : ℕ) : ℝ) / Real.pi * (ε / δ) := by field_simp [hpi_pos.ne', hδ.ne']

/-! ### Part 2: Inductive Multilinear Carbery–Wright Anti-Concentration -/

private noncomputable def cwLiftConst (d : ℕ) (α A : ℝ) : ℝ :=
  let m := Nat.ceil (1 / α) + 1
  max 4 (max (2 * A) ((4 : ℝ) ^ (2 * m) * ((2 * m - 1 : ℕ) : ℝ) ^ (d * m)))

private noncomputable def cwConst : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, α => cwLiftConst 1 α 2
  | d + 2, α =>
    let C_prev := cwConst (d + 1) (α / 2)
    let β_prev := 1 / (((d + 1 : ℕ) : ℝ) + α / 2)
    let sliceC := √(Real.exp 1) + C_prev +
      √(Real.exp 1) * C_prev * 2 / (1 - (2 : ℝ) ^ (-(1 - β_prev)))
    let varC := ((2 * (d + 2) + 1 : ℕ) : ℝ) + sliceC
    cwLiftConst (d + 2) α varC

private theorem cwLiftConst_ge_one (d : ℕ) (α A : ℝ) : 1 ≤ cwLiftConst d α A :=
  le_trans (by norm_num : (1 : ℝ) ≤ 4) (le_max_left _ _)

private theorem cwConst_pos (d : ℕ) (α : ℝ) : 0 < cwConst d α := by
  cases d with
  | zero => simp [cwConst]
  | succ k =>
    cases k with
    | zero => exact lt_of_lt_of_le zero_lt_one (cwLiftConst_ge_one _ _ _)
    | succ m => exact lt_of_lt_of_le zero_lt_one (cwLiftConst_ge_one _ _ _)

private theorem cw_lift_L2_of_var {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (hd : 1 ≤ d) {α A : ℝ} (hα : 0 < α) (hA : 1 ≤ A)
    (hvar : ∀ (c' : Finset ι → ℝ), (∀ S, d < S.card → c' S = 0) →
      (0 < ∑ S ∈ Finset.univ.filter (· ≠ ∅), c' S ^ 2) →
      ∀ ε' > 0, (Measure.pi fun _ : ι ↦ gaussianReal 0 1).real
        {z | |multilinearEval c' z| ≤ ε' * √(∑ S ∈ Finset.univ.filter (· ≠ ∅), c' S ^ 2)} ≤
          A * ε' ^ (1 / ((d : ℝ) + α / 2)))
    {c : Finset ι → ℝ} (hc : ∀ S, d < S.card → c S = 0)
    (hL2 : 0 < ∑ S, c S ^ 2) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : ι ↦ gaussianReal 0 1).real
      {z | |multilinearEval c z| ≤ ε * √(∑ S, c S ^ 2)} ≤
      cwLiftConst d α A * ε ^ (1 / ((d : ℝ) + α)) := by
  let γ := Measure.pi (fun _ : ι ↦ gaussianReal 0 1)
  let L := √(∑ S, c S ^ 2)
  have hLpos : 0 < L := Real.sqrt_pos.2 hL2
  let c₁ : Finset ι → ℝ := fun S ↦ c S / L
  have hc₁_deg : ∀ S, d < S.card → c₁ S = 0 := fun S hS ↦ by simp [c₁, hc S hS]
  have hc₁_eval : ∀ z, multilinearEval c₁ z = multilinearEval c z / L := fun z ↦ by
    simp only [multilinearEval_def, c₁, div_mul_eq_mul_div, ← Finset.sum_div]
  have hset_eq : {z | |multilinearEval c z| ≤ ε * L} = {z | |multilinearEval c₁ z| ≤ ε} := by
    ext z
    simp only [Set.mem_ofPred_eq, hc₁_eval, abs_div, abs_of_pos hLpos, div_le_iff₀ hLpos]
  rw [hset_eq]
  have hL2_1 : ∑ S, c₁ S ^ 2 = 1 := by
    simp only [c₁, L, div_pow, ← Finset.sum_div, Real.sq_sqrt hL2.le, div_self hL2.ne']
  have hdα_ge1 : (1 : ℝ) ≤ (d : ℝ) + α := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hexp_pos : 0 < 1 / ((d : ℝ) + α) := by positivity
  have hexp_le1 : 1 / ((d : ℝ) + α) ≤ 1 := (div_le_one (by positivity)).2 hdα_ge1
  by_cases hε_big : 1 / 4 ≤ ε
  · calc γ.real {z | |multilinearEval c₁ z| ≤ ε}
        ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [Measure.real])
      _ = 4 ^ (1 / ((d : ℝ) + α)) * (1 / 4) ^ (1 / ((d : ℝ) + α)) := by
          rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
      _ ≤ 4 * ε ^ (1 / ((d : ℝ) + α)) := by
          refine mul_le_mul ?_ (Real.rpow_le_rpow (by norm_num) hε_big hexp_pos.le)
            (by positivity) (by norm_num)
          calc (4 : ℝ) ^ (1 / ((d : ℝ) + α)) ≤ (4 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le1
            _ = 4 := Real.rpow_one 4
      _ ≤ cwLiftConst d α A * ε ^ (1 / ((d : ℝ) + α)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · push Not at hε_big
    let V := ∑ S ∈ Finset.univ.filter (· ≠ ∅), c₁ S ^ 2
    have hV_add : c₁ ∅ ^ 2 + V = 1 := by
      have h1 := Finset.add_sum_erase Finset.univ (fun S : Finset ι ↦ c₁ S ^ 2) (Finset.mem_univ ∅)
      have her : Finset.univ.erase (∅ : Finset ι) = Finset.univ.filter (· ≠ ∅) := by
        ext S; simp
      rw [her] at h1
      linarith
    have hV_nn : 0 ≤ V := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    let σ := √V
    have hσ_nn : 0 ≤ σ := Real.sqrt_nonneg V
    let m : ℕ := Nat.ceil (1 / α) + 1
    have hm1 : 1 ≤ m := by omega
    have hm_bound : 1 / ((2 * m : ℕ) : ℝ) ≤ α / 2 := by
      have hceil : 1 / α ≤ (Nat.ceil (1 / α) : ℝ) := Nat.le_ceil (1 / α)
      have hm_ge : 1 / α ≤ (m : ℝ) := by
        have : (Nat.ceil (1 / α) : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil (1 / α) ≤ m)
        linarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
      have hmul : 1 ≤ (m : ℝ) * α := by
        have := mul_le_mul_of_nonneg_right hm_ge hα.le
        rwa [one_div_mul_cancel hα.ne'] at this
      push_cast; linarith
    let σ₀ : ℝ := ε ^ (1 / (((2 * m : ℕ) : ℝ) * ((d : ℝ) + α)))
    by_cases hσ_ge : σ₀ ≤ σ
    · have hσ_pos : 0 < σ := lt_of_lt_of_le (Real.rpow_pos_of_pos hε _) hσ_ge
      have hV_pos : 0 < V := by
        by_contra hle; push Not at hle
        have hV0 : V = 0 := le_antisymm hle hV_nn
        rw [show σ = √V from rfl, hV0, Real.sqrt_zero] at hσ_pos
        exact lt_irrefl 0 hσ_pos
      have hstep := hvar c₁ hc₁_deg hV_pos (ε / σ) (div_pos hε hσ_pos)
      rw [div_mul_cancel₀ _ hσ_pos.ne'] at hstep
      have hquot_le : ε / σ ≤ ε ^ (1 - 1 / (((2 * m : ℕ) : ℝ) * ((d : ℝ) + α))) := by
        calc ε / σ ≤ ε / σ₀ := div_le_div_of_nonneg_left hε.le (Real.rpow_pos_of_pos hε _) hσ_ge
          _ = ε ^ (1 : ℝ) / ε ^ (1 / (((2 * m : ℕ) : ℝ) * ((d : ℝ) + α))) := by
              rw [Real.rpow_one]
          _ = ε ^ (1 - 1 / (((2 * m : ℕ) : ℝ) * ((d : ℝ) + α))) :=
              (Real.rpow_sub hε _ _).symm
      have hexp_ge : 1 / ((d : ℝ) + α) ≤
          (1 - 1 / (((2 * m : ℕ) : ℝ) * ((d : ℝ) + α))) * (1 / ((d : ℝ) + α / 2)) := by
        have h1 : 0 < (d : ℝ) + α := by positivity
        have h2 : 0 < (d : ℝ) + α / 2 := by positivity
        rw [mul_one_div, div_le_div_iff₀ h1 h2]
        have hsub : (1 - 1 / (((2 * m : ℕ) : ℝ) * ((d : ℝ) + α))) * ((d : ℝ) + α) =
            (d : ℝ) + α - 1 / ((2 * m : ℕ) : ℝ) := by
          have hmpos : ((2 * m : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [h1.ne', hmpos]
        linarith
      have hε_lt1 : ε ≤ 1 := by linarith
      calc γ.real {z | |multilinearEval c₁ z| ≤ ε}
          ≤ A * (ε / σ) ^ (1 / ((d : ℝ) + α / 2)) := hstep
        _ ≤ A * (ε ^ (1 - 1 / (((2 * m : ℕ) : ℝ) * ((d : ℝ) + α)))) ^
              (1 / ((d : ℝ) + α / 2)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) hquot_le (by positivity)) (by linarith)
        _ = A * ε ^ ((1 - 1 / (((2 * m : ℕ) : ℝ) * ((d : ℝ) + α))) *
              (1 / ((d : ℝ) + α / 2))) := by
            rw [← Real.rpow_mul hε.le]
        _ ≤ A * ε ^ (1 / ((d : ℝ) + α)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_ge hε hε_lt1 hexp_ge) (by linarith)
        _ ≤ (2 * A) * ε ^ (1 / ((d : ℝ) + α)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ cwLiftConst d α A * ε ^ (1 / ((d : ℝ) + α)) :=
            mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
    · push Not at hσ_ge
      by_cases hσ_half : 1 / 2 ≤ σ
      · have hσ_pos : 0 < σ := by linarith
        have hV_pos : 0 < V := by
          by_contra hle; push Not at hle
          have hV0 : V = 0 := le_antisymm hle hV_nn
          rw [show σ = √V from rfl, hV0, Real.sqrt_zero] at hσ_pos
          exact lt_irrefl 0 hσ_pos
        have hstep := hvar c₁ hc₁_deg hV_pos (ε / σ) (div_pos hε hσ_pos)
        rw [div_mul_cancel₀ _ hσ_pos.ne'] at hstep
        have hquot : ε / σ ≤ 2 * ε := by rw [div_le_iff₀ hσ_pos]; nlinarith
        have hexp_half : 1 / ((d : ℝ) + α) ≤ 1 / ((d : ℝ) + α / 2) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have h2pow : (2 : ℝ) ^ (1 / ((d : ℝ) + α / 2)) ≤ 2 := by
          calc (2 : ℝ) ^ (1 / ((d : ℝ) + α / 2)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num)
                  ((div_le_one (by positivity)).2 (by linarith))
            _ = 2 := Real.rpow_one 2
        calc γ.real {z | |multilinearEval c₁ z| ≤ ε}
            ≤ A * (ε / σ) ^ (1 / ((d : ℝ) + α / 2)) := hstep
          _ ≤ A * (2 * ε) ^ (1 / ((d : ℝ) + α / 2)) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (by positivity) hquot (by positivity)) (by linarith)
          _ = A * (2 ^ (1 / ((d : ℝ) + α / 2)) * ε ^ (1 / ((d : ℝ) + α / 2))) := by
              rw [Real.mul_rpow (by norm_num) hε.le]
          _ ≤ A * (2 * ε ^ (1 / ((d : ℝ) + α))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by linarith)
              exact mul_le_mul h2pow
                (Real.rpow_le_rpow_of_exponent_ge hε (by linarith) hexp_half)
                (by positivity) (by norm_num)
          _ = (2 * A) * ε ^ (1 / ((d : ℝ) + α)) := by ring
          _ ≤ cwLiftConst d α A * ε ^ (1 / ((d : ℝ) + α)) :=
              mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
                (by positivity)
      · push Not at hσ_half
        let r : Finset ι → ℝ := fun S ↦ if S = ∅ then 0 else c₁ S
        have hr_deg : ∀ S, d < S.card → r S = 0 := fun S hS ↦ by
          dsimp only [r]; split_ifs with h <;> [rfl; exact hc₁_deg S hS]
        have hr_eval : ∀ z, multilinearEval c₁ z = c₁ ∅ + multilinearEval r z := fun z ↦ by
          simp only [multilinearEval_def, r]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset ι))]
          simp only [Finset.prod_empty, mul_one]
          congr 1
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset ι))]
          simp only [↓reduceIte, zero_mul, zero_add]
          refine Finset.sum_congr rfl fun S hS ↦ ?_
          simp [(Finset.mem_erase.1 hS).1]
        have hr_L2 : ∑ S, r S ^ 2 = V := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset ι))]
          simp only [r, ↓reduceIte, zero_pow two_ne_zero, zero_add]
          have her : Finset.univ.erase (∅ : Finset ι) = Finset.univ.filter (· ≠ ∅) := by
            ext S; simp
          rw [her]
          refine Finset.sum_congr rfl fun S hS ↦ ?_
          simp [(Finset.mem_filter.1 hS).2]
        have hc0_gt : 1 / 2 < |c₁ ∅| := by
          have hsq : (1 / 2 : ℝ) ^ 2 < c₁ ∅ ^ 2 := by
            have hVlt : V < 1 / 4 := by
              have := mul_lt_mul'' hσ_half hσ_half hσ_nn hσ_nn
              rw [← sq, Real.sq_sqrt hV_nn] at this
              linarith
            linarith
          have := Real.sqrt_lt_sqrt (by norm_num) hsq
          rwa [Real.sqrt_sq (by norm_num), Real.sqrt_sq_eq_abs] at this
        have hsub : {z | |multilinearEval c₁ z| ≤ ε} ⊆
            {z | (1 / 4 : ℝ) ^ (2 * m) ≤ multilinearEval r z ^ (2 * m)} := by
          intro z hz
          have h14 : (1 / 4 : ℝ) ≤ |multilinearEval r z| := by
            have htri : |c₁ ∅| ≤ |multilinearEval c₁ z| + |multilinearEval r z| := by
              have : c₁ ∅ = multilinearEval c₁ z - multilinearEval r z := by
                have := hr_eval z; linarith
              calc |c₁ ∅| = |multilinearEval c₁ z - multilinearEval r z| := by rw [this]
                _ ≤ |multilinearEval c₁ z| + |multilinearEval r z| := abs_sub _ _
            have hz' : |multilinearEval c₁ z| ≤ ε := hz
            linarith
          have hp := pow_le_pow_left₀ (by norm_num) h14 (2 * m)
          rwa [Even.pow_abs (even_two_mul m)] at hp
        have hr_int : Integrable (fun z ↦ multilinearEval r z ^ (2 * m)) γ := by
          have hmem : MemLp (multilinearEval r) (2 * m : ℕ) γ :=
            memLp_multilinearEval (fun _ ↦ gaussianReal 0 1) (by omega)
              (fun _ ↦ memLp_id_gaussianReal (2 * m : ℕ)) r
          have hnorm := hmem.integrable_norm_pow (by positivity)
          refine hnorm.mono' ((continuous_multilinearEval r).pow (2 * m)).aestronglyMeasurable
            (ae_of_all _ fun z ↦ ?_)
          simp [Real.norm_eq_abs]
        have hmarkov := mul_meas_ge_le_integral_of_nonneg
          (ae_of_all _ fun z ↦ Even.pow_nonneg (even_two_mul m) _) hr_int ((1 / 4 : ℝ) ^ (2 * m))
        have hbon := integral_multilinearEval_pow_two_mul_le hr_deg m hm1
        rw [hr_L2] at hbon
        have hV_eq : V ^ m = σ ^ (2 * m) := by rw [pow_mul, Real.sq_sqrt hV_nn]
        have hσ_pow : σ ^ (2 * m) ≤ ε ^ (1 / ((d : ℝ) + α)) := by
          calc σ ^ (2 * m) ≤ σ₀ ^ (2 * m) := pow_le_pow_left₀ hσ_nn hσ_ge.le (2 * m)
            _ = (ε ^ (1 / (((2 * m : ℕ) : ℝ) * ((d : ℝ) + α)))) ^ ((2 * m : ℕ) : ℝ) := by
                rw [Real.rpow_natCast]
            _ = ε ^ (1 / ((d : ℝ) + α)) := by
                rw [← Real.rpow_mul hε.le]
                congr 1
                have hmpos : ((2 * m : ℕ) : ℝ) ≠ 0 := by positivity
                field_simp [hmpos]
        have h14_pos : (0 : ℝ) < (1 / 4 : ℝ) ^ (2 * m) := by positivity
        have hinv4 : ((1 / 4 : ℝ) ^ (2 * m))⁻¹ = (4 : ℝ) ^ (2 * m) := by
          rw [one_div, inv_pow, inv_inv]
        calc γ.real {z | |multilinearEval c₁ z| ≤ ε}
            ≤ γ.real {z | (1 / 4 : ℝ) ^ (2 * m) ≤ multilinearEval r z ^ (2 * m)} :=
              measureReal_mono hsub
          _ ≤ ((1 / 4 : ℝ) ^ (2 * m))⁻¹ * ∫ z, multilinearEval r z ^ (2 * m) ∂γ := by
              rw [inv_mul_eq_div, le_div_iff₀' h14_pos]; exact hmarkov
          _ ≤ (4 : ℝ) ^ (2 * m) * (((2 * m - 1 : ℕ) : ℝ) ^ (d * m) * V ^ m) := by
              rw [hinv4]; exact mul_le_mul_of_nonneg_left hbon (by positivity)
          _ = ((4 : ℝ) ^ (2 * m) * ((2 * m - 1 : ℕ) : ℝ) ^ (d * m)) * σ ^ (2 * m) := by
              rw [hV_eq]; ring
          _ ≤ ((4 : ℝ) ^ (2 * m) * ((2 * m - 1 : ℕ) : ℝ) ^ (d * m)) *
                ε ^ (1 / ((d : ℝ) + α)) :=
              mul_le_mul_of_nonneg_left hσ_pow (by positivity)
          _ ≤ cwLiftConst d α A * ε ^ (1 / ((d : ℝ) + α)) :=
              mul_le_mul_of_nonneg_right
                ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)

private theorem measureReal_le_one_pi {ι : Type*} [Fintype ι] (s : Set (ι → ℝ)) :
    (Measure.pi fun _ : ι ↦ gaussianReal 0 1).real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [Measure.real])

private theorem carberyWright_multilinear_with_const :
    ∀ (d : ℕ), 1 ≤ d → ∀ {α : ℝ}, 0 < α →
      ∀ {ι : Type*} [Fintype ι] (c : Finset ι → ℝ),
        (∀ S : Finset ι, d < S.card → c S = 0) →
        (0 < ∑ S, c S ^ 2) →
        ∀ {ε : ℝ}, 0 < ε →
          (Measure.pi fun _ : ι ↦ gaussianReal 0 1).real
            {z | |multilinearEval c z| ≤ ε * √(∑ S, c S ^ 2)} ≤
            cwConst d α * ε ^ (1 / ((d : ℝ) + α))
  | 0, hd, _, _, _, _, _, _, _, _, _ => absurd hd (by omega)
  | 1, _, α, hα, ι, _, c, hc, hL2, ε, hε => by
    classical
    change _ ≤ cwLiftConst 1 α 2 * ε ^ (1 / ((1 : ℕ) + α))
    refine cw_lift_L2_of_var (le_refl 1) hα (by norm_num) ?_ hc hL2 hε
    intro c' hc' hV ε' hε'
    let γ := Measure.pi (fun _ : ι ↦ gaussianReal 0 1)
    let a : ι → ℝ := fun i ↦ c' {i}
    have heval : ∀ z : ι → ℝ, multilinearEval c' z = c' ∅ + a ⬝ᵥ z := by
      intro z
      rw [multilinearEval_def, dotProduct]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset ι))]
      simp only [Finset.prod_empty, mul_one]
      congr 1
      have hsub : (Finset.univ.image fun i : ι ↦ ({i} : Finset ι)) ⊆
          Finset.univ.erase (∅ : Finset ι) := by
        intro S hS; obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hS; simp
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun i _ j _ h ↦ Finset.singleton_injective h)]
        refine Finset.sum_congr rfl fun i _ ↦ by simp [a]
      · intro S hS hnot
        have hne : S ≠ ∅ := (Finset.mem_erase.1 hS).1
        have hpos : 1 ≤ S.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hne)
        have hgt : 1 < S.card := by
          by_contra hle
          have h1 : S.card = 1 := by omega
          obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h1
          exact hnot (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        simp [hc' S hgt]
    have hV_eq : ∑ S ∈ Finset.univ.filter (· ≠ ∅), c' S ^ 2 = a ⬝ᵥ a := by
      rw [dotProduct]
      have hsub : (Finset.univ.image fun i : ι ↦ ({i} : Finset ι)) ⊆
          Finset.univ.filter (· ≠ ∅) := by
        intro S hS; obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hS; simp
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun i _ j _ h ↦ Finset.singleton_injective h)]
        refine Finset.sum_congr rfl fun i _ ↦ by simp [a, sq]
      · intro S hS hnot
        have hne : S ≠ ∅ := (Finset.mem_filter.1 hS).2
        have hpos : 1 ≤ S.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hne)
        have hgt : 1 < S.card := by
          by_contra hle
          have h1 : S.card = 1 := by omega
          obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h1
          exact hnot (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        simp [hc' S hgt]
    rw [hV_eq] at hV ⊢
    by_cases hε1 : 1 ≤ ε'
    · calc γ.real {z | |multilinearEval c' z| ≤ ε' * √(a ⬝ᵥ a)}
          ≤ 1 := measureReal_le_one_pi _
        _ ≤ 2 * 1 := by norm_num
        _ ≤ 2 * ε' ^ (1 / (((1 : ℕ) : ℝ) + α / 2)) :=
            mul_le_mul_of_nonneg_left (Real.one_le_rpow hε1 (by positivity)) (by norm_num)
    · push Not at hε1
      have hmap := pi_gaussianReal_map_dotProduct a
      let v : ℝ≥0 := ‖WithLp.toLp 2 a‖₊ ^ 2
      have hv_coe : (v : ℝ) = a ⬝ᵥ a := by
        have hsq := congrArg (· ^ 2) (sqrt_dotProduct_self_eq_norm a)
        rw [Real.sq_sqrt hV.le] at hsq
        simpa [v, coe_nnNorm] using hsq.symm
      have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, NNReal.coe_zero] at hv_coe; linarith
      have hpre : {z : ι → ℝ | |multilinearEval c' z| ≤ ε' * √(a ⬝ᵥ a)} =
          (a ⬝ᵥ ·) ⁻¹' Set.Icc (-c' ∅ - ε' * √(a ⬝ᵥ a)) (-c' ∅ + ε' * √(a ⬝ᵥ a)) := by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, heval, abs_le]
        constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      have hmeas_dot : Measurable (a ⬝ᵥ · : (ι → ℝ) → ℝ) := by simp only [dotProduct]; fun_prop
      have hle_enn : γ {z | |multilinearEval c' z| ≤ ε' * √(a ⬝ᵥ a)} ≤
          ENNReal.ofReal (2 * ε') := by
        rw [hpre, ← Measure.map_apply hmeas_dot measurableSet_Icc, hmap]
        refine (gaussianReal_le_ofReal_mul_volume 0 hv_ne _).trans ?_
        rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [show -c' ∅ + ε' * √(a ⬝ᵥ a) - (-c' ∅ - ε' * √(a ⬝ᵥ a)) = 2 * ε' * √(a ⬝ᵥ a) by ring,
          hv_coe, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
        have hsqrt_pos : 0 < √(a ⬝ᵥ a) := Real.sqrt_pos.2 hV
        have h2pi_ge1 : (1 : ℝ) ≤ √(2 * Real.pi) :=
          Real.one_le_sqrt.2 (by linarith [Real.two_le_pi])
        rw [show (√(2 * Real.pi) * √(a ⬝ᵥ a))⁻¹ * (2 * ε' * √(a ⬝ᵥ a)) =
            (2 * ε') / √(2 * Real.pi) by
          field_simp [hsqrt_pos.ne', (Real.sqrt_pos.2 (by positivity : 0 < 2 * Real.pi)).ne']]
        exact div_le_self (by positivity) h2pi_ge1
      have hle_real : γ.real {z | |multilinearEval c' z| ≤ ε' * √(a ⬝ᵥ a)} ≤ 2 * ε' := by
        rw [Measure.real, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * ε')]
        exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
      have hexp_le1 : 1 / (((1 : ℕ) : ℝ) + α / 2) ≤ 1 :=
        (div_le_one (by positivity)).2 (by push_cast; linarith)
      calc γ.real {z | |multilinearEval c' z| ≤ ε' * √(a ⬝ᵥ a)} ≤ 2 * ε' := hle_real
        _ = 2 * ε' ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ ≤ 2 * ε' ^ (1 / (((1 : ℕ) : ℝ) + α / 2)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_ge hε' hε1.le hexp_le1) (by norm_num)
  | d + 2, _, α, hα, ι, _, c, hc, hL2, ε, hε => by
    classical
    let C_prev := cwConst (d + 1) (α / 2)
    let β_prev := 1 / (((d + 1 : ℕ) : ℝ) + α / 2)
    let sliceC := √(Real.exp 1) + C_prev +
      √(Real.exp 1) * C_prev * 2 / (1 - (2 : ℝ) ^ (-(1 - β_prev)))
    let varC := ((2 * (d + 2) + 1 : ℕ) : ℝ) + sliceC
    have hCprev_pos : 0 < C_prev := cwConst_pos (d + 1) (α / 2)
    have hβ_pos : 0 < β_prev := by positivity
    have hβ_lt1 : β_prev < 1 := (div_lt_one (by positivity)).2 <| by
      have : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d + 1)
      linarith
    have hpow_lt1 : (2 : ℝ) ^ (-(1 - β_prev)) < 1 := by
      rw [← Real.rpow_zero (2 : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    have hsliceC_pos : 0 < sliceC := by
      have : 0 < 1 - (2 : ℝ) ^ (-(1 - β_prev)) := by linarith
      dsimp only [sliceC]; positivity
    have hvarC_ge1 : 1 ≤ varC := by
      have : (1 : ℝ) ≤ ((2 * (d + 2) + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ 2 * (d + 2) + 1)
      dsimp only [varC]; linarith
    change _ ≤ cwLiftConst (d + 2) α varC * ε ^ (1 / (((d + 2 : ℕ) : ℝ) + α))
    refine cw_lift_L2_of_var (by omega) hα hvarC_ge1 ?_ hc hL2 hε
    intro c' hc' hV ε' hε'
    let γ := Measure.pi (fun _ : ι ↦ gaussianReal 0 1)
    let σ := √(∑ S ∈ Finset.univ.filter (· ≠ ∅), c' S ^ 2)
    have hσ_pos : 0 < σ := Real.sqrt_pos.2 hV
    let p : Finset ι → ℝ := fun S ↦ c' S / σ
    have hp_deg : ∀ S, d + 2 < S.card → p S = 0 := fun S hS ↦ by simp [p, hc' S hS]
    have hp_eval : ∀ z, multilinearEval p z = multilinearEval c' z / σ := fun z ↦ by
      simp only [multilinearEval_def, p, div_mul_eq_mul_div, ← Finset.sum_div]
    have hset_eq : {z | |multilinearEval c' z| ≤ ε' * σ} = {z | |multilinearEval p z| ≤ ε'} := by
      ext z
      simp only [Set.mem_ofPred_eq, hp_eval, abs_div, abs_of_pos hσ_pos, div_le_iff₀ hσ_pos]
    rw [hset_eq]
    have hp_var : ∑ S ∈ Finset.univ.filter (· ≠ ∅), p S ^ 2 = 1 := by
      simp only [p, σ, div_pow, ← Finset.sum_div, Real.sq_sqrt hV.le, div_self hV.ne']
    by_cases hε1 : 1 ≤ ε'
    · calc γ.real {z | |multilinearEval p z| ≤ ε'}
          ≤ 1 := measureReal_le_one_pi _
        _ ≤ varC * 1 := by linarith
        _ ≤ varC * ε' ^ (1 / (((d + 2 : ℕ) : ℝ) + α / 2)) :=
            mul_le_mul_of_nonneg_left (Real.one_le_rpow hε1 (by positivity)) (by linarith)
    · push Not at hε1
      let qCoeff (y : ι → ℝ) (S : Finset ι) : ℝ :=
        ∑ j : ι, multilinearDerivCoeff p j S * y j
      have hq_deg : ∀ y S, d + 1 < S.card → qCoeff y S = 0 := fun y S hS ↦ by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [multilinearDerivCoeff_eq_zero_of_card_lt hp_deg j S hS, zero_mul]
      have hq_eval : ∀ x y, multilinearEval (qCoeff y) x =
          ∑ j : ι, y j * multilinearEval (multilinearDerivCoeff p j) x := by
        intro x y
        simp only [multilinearEval_def, qCoeff, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun S _ ↦ by ring
      let M : Matrix ι ι ℝ := Matrix.of fun i j ↦
        ∑ S : Finset ι, multilinearDerivCoeff p i S * multilinearDerivCoeff p j S
      have hM_quad : ∀ y : ι → ℝ, y ⬝ᵥ (M *ᵥ y) = ∑ S : Finset ι, qCoeff y S ^ 2 := by
        intro y
        simp only [dotProduct, Matrix.mulVec, M, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul,
          qCoeff, sq]
        trans ∑ i : ι, ∑ S : Finset ι, ∑ j : ι,
            y i * (multilinearDerivCoeff p i S * multilinearDerivCoeff p j S * y j)
        · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S _ ↦
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hM_psd : M.PosSemidef := by
        refine Matrix.posSemidef_iff_dotProduct_mulVec.2 ⟨?_, fun y ↦ ?_⟩
        · ext i j
          simp only [Matrix.conjTranspose_apply, star_trivial, M, Matrix.of_apply]
          exact Finset.sum_congr rfl fun S _ ↦ mul_comm _ _
        · rw [show star y ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ y) from rfl, hM_quad y]
          exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hM_trace : 1 ≤ M.trace := by
        have htr : M.trace = ∑ S : Finset ι, (S.card : ℝ) * p S ^ 2 := by
          simp only [Matrix.trace, Matrix.diag, M, Matrix.of_apply, ← sq,
            ← multilinearInfluence_eq_sum_multilinearDerivCoeff_sq, sum_multilinearInfluence]
        rw [htr, ← hp_var]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset ι ↦ S ≠ ∅)]
        have h0 : ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ ¬S ≠ ∅),
            (S.card : ℝ) * p S ^ 2 = 0 :=
          Finset.sum_eq_zero fun S hS ↦ by
            have hS0 : S = ∅ := not_not.1 (Finset.mem_filter.1 hS).2
            simp [hS0]
        rw [h0, add_zero]
        refine Finset.sum_le_sum fun S hS ↦ ?_
        have hge1 : (1 : ℝ) ≤ (S.card : ℝ) := by
          exact_mod_cast Finset.card_pos.2
            (Finset.nonempty_iff_ne_empty.2 (Finset.mem_filter.1 hS).2)
        nlinarith [sq_nonneg (p S)]
      have hM_tr_pos : 0 < M.trace := by linarith
      let δ : ℝ := ε' ^ (1 / (1 + β_prev))
      have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hε' _
      have hδ_lt1 : δ < 1 := Real.rpow_lt_one hε'.le hε1 (by positivity)
      let μ := γ.prod γ
      have hprod_eq : γ.real {x | |multilinearEval p x| ≤ ε'} =
          μ.real {q : (ι → ℝ) × (ι → ℝ) | |multilinearEval p q.1| ≤ ε'} := by
        have h1 : {q : (ι → ℝ) × (ι → ℝ) | |multilinearEval p q.1| ≤ ε'} =
            {x | |multilinearEval p x| ≤ ε'} ×ˢ Set.univ := by ext ⟨x, y⟩; simp
        rw [h1, Measure.real, Measure.real, Measure.prod_prod, measure_univ, mul_one]
      have hsplit : μ.real {q : (ι → ℝ) × (ι → ℝ) | |multilinearEval p q.1| ≤ ε'} ≤
          μ.real {q | |multilinearEval p q.1| ≤ ε' ∧ δ ≤ |multilinearEval (qCoeff q.2) q.1|} +
          μ.real {q | |multilinearEval (qCoeff q.2) q.1| ≤ δ} := by
        refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
        intro q hq
        by_cases hq' : δ ≤ |multilinearEval (qCoeff q.2) q.1|
        · exact Or.inl ⟨hq, hq'⟩
        · exact Or.inr (le_of_lt (not_le.1 hq'))
      have hterm1 : μ.real {q | |multilinearEval p q.1| ≤ ε' ∧
            δ ≤ |multilinearEval (qCoeff q.2) q.1|} ≤
          ((2 * (d + 2) + 1 : ℕ) : ℝ) * (ε' / δ) := by
        have hrot := measureReal_rot_sublevel_le hp_deg hε' hδ_pos
        have hpi_ge1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
        have hset : {q : (ι → ℝ) × (ι → ℝ) | |multilinearEval p q.1| ≤ ε' ∧
            δ ≤ |multilinearEval (qCoeff q.2) q.1|} =
            {q : (ι → ℝ) × (ι → ℝ) | |multilinearEval p q.1| ≤ ε' ∧
              δ ≤ |∑ j : ι, q.2 j * multilinearEval (multilinearDerivCoeff p j) q.1|} := by
          ext ⟨x, y⟩; simp [hq_eval]
        rw [hset]
        refine hrot.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        exact div_le_self (by positivity) hpi_ge1
      have hterm2 : μ.real {q : (ι → ℝ) × (ι → ℝ) | |multilinearEval (qCoeff q.2) q.1| ≤ δ} ≤
          sliceC * δ ^ β_prev := by
        let N : ℕ := Nat.ceil (1 / δ) + 1
        have h2N : (1 / 2 : ℝ) ^ N ≤ δ := by
          have hceil : 1 / δ ≤ (N : ℝ) := by
            have h1 : 1 / δ ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil _
            have h2 : (Nat.ceil (1 / δ) : ℝ) ≤ (N : ℝ) := by
              exact_mod_cast (by omega : Nat.ceil (1 / δ) ≤ N)
            linarith
          have hpowN : (N : ℝ) ≤ (2 : ℝ) ^ N := by
            exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
          rw [one_div, inv_pow, inv_le_comm₀ (by positivity) hδ_pos, ← one_div]
          linarith
        let Qset : Set ((ι → ℝ) × (ι → ℝ)) := {q | |multilinearEval (qCoeff q.2) q.1| ≤ δ}
        let S_low : Set ((ι → ℝ) × (ι → ℝ)) :=
          {q | q.2 ⬝ᵥ (M *ᵥ q.2) ≤ ((1 / 2 : ℝ) ^ N) ^ 2 * M.trace}
        let S_high : Set ((ι → ℝ) × (ι → ℝ)) :=
          {q | |multilinearEval (qCoeff q.2) q.1| ≤ δ ∧ 1 < q.2 ⬝ᵥ (M *ᵥ q.2)}
        let S_band (j : ℕ) : Set ((ι → ℝ) × (ι → ℝ)) :=
          {q | |multilinearEval (qCoeff q.2) q.1| ≤ δ ∧
            ((1 / 2 : ℝ) ^ (j + 1)) ^ 2 < q.2 ⬝ᵥ (M *ᵥ q.2) ∧
            q.2 ⬝ᵥ (M *ᵥ q.2) ≤ ((1 / 2 : ℝ) ^ j) ^ 2 * M.trace}
        have hcov : Qset ⊆ S_low ∪ (S_high ∪ ⋃ j ∈ Finset.range N, S_band j) := by
          intro q hq
          by_cases hlow : q.2 ⬝ᵥ (M *ᵥ q.2) ≤ ((1 / 2 : ℝ) ^ N) ^ 2 * M.trace
          · exact Or.inl hlow
          · push Not at hlow
            by_cases hhi : 1 < q.2 ⬝ᵥ (M *ᵥ q.2)
            · exact Or.inr (Or.inl ⟨hq, hhi⟩)
            · push Not at hhi
              have hlow' : ((1 / 2 : ℝ) ^ N) ^ 2 < q.2 ⬝ᵥ (M *ᵥ q.2) := by
                have : ((1 / 2 : ℝ) ^ N) ^ 2 ≤ ((1 / 2 : ℝ) ^ N) ^ 2 * M.trace :=
                  le_mul_of_one_le_right (by positivity) hM_trace
                linarith
              classical
              have hex : ∃ j, ((1 / 2 : ℝ) ^ (j + 1)) ^ 2 < q.2 ⬝ᵥ (M *ᵥ q.2) :=
                ⟨N - 1, by rwa [Nat.sub_add_cancel (by omega : 1 ≤ N)]⟩
              let j := Nat.find hex
              have hj_spec : ((1 / 2 : ℝ) ^ (j + 1)) ^ 2 < q.2 ⬝ᵥ (M *ᵥ q.2) := Nat.find_spec hex
              have hj_lt : j < N := by
                have hle : j ≤ N - 1 := Nat.find_min' hex
                  (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ N)])
                omega
              have hj_upper : q.2 ⬝ᵥ (M *ᵥ q.2) ≤ ((1 / 2 : ℝ) ^ j) ^ 2 * M.trace := by
                rcases Nat.eq_zero_or_pos j with hj0 | hjpos
                · rw [hj0]; simp only [pow_zero, one_pow, one_mul]; linarith
                · have hmin := Nat.find_min hex (show j - 1 < j by omega)
                  push Not at hmin
                  rw [Nat.sub_add_cancel hjpos] at hmin
                  exact hmin.trans (le_mul_of_one_le_right (by positivity) hM_trace)
              exact Or.inr (Or.inr (Set.mem_iUnion₂.2 ⟨j, Finset.mem_range.2 hj_lt,
                hq, hj_spec, hj_upper⟩))
        have hSlow_le : μ.real S_low ≤ √(Real.exp 1) * δ ^ β_prev := by
          have h1 : S_low = Set.univ ×ˢ
              {y : ι → ℝ | y ⬝ᵥ (M *ᵥ y) ≤ ((1 / 2 : ℝ) ^ N) ^ 2 * M.trace} := by
            ext ⟨x, y⟩; simp [S_low]
          rw [h1, Measure.real, Measure.prod_prod, measure_univ, one_mul, ← Measure.real]
          refine (measureReal_pi_gaussianReal_quadForm_le hM_psd hM_tr_pos (by positivity)).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
          calc (1 / 2 : ℝ) ^ N ≤ δ := h2N
            _ = δ ^ (1 : ℝ) := (Real.rpow_one δ).symm
            _ ≤ δ ^ β_prev := Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_lt1.le hβ_lt1.le
        have hslice_bound : ∀ (B : Set (ι → ℝ)), MeasurableSet B →
            ∀ (t_lo : ℝ), 0 < t_lo → (∀ y ∈ B, t_lo ^ 2 < y ⬝ᵥ (M *ᵥ y)) →
            μ.real {q : (ι → ℝ) × (ι → ℝ) |
              |multilinearEval (qCoeff q.2) q.1| ≤ δ ∧ q.2 ∈ B} ≤
              C_prev * (δ / t_lo) ^ β_prev * γ.real B := by
          intro B hBmeas t_lo ht_lo hBlo
          let T : Set ((ι → ℝ) × (ι → ℝ)) :=
            {q | |multilinearEval (qCoeff q.2) q.1| ≤ δ ∧ q.2 ∈ B}
          have hTmeas : MeasurableSet T := by
            have hc_q : Continuous fun q : (ι → ℝ) × (ι → ℝ) ↦
                |multilinearEval (qCoeff q.2) q.1| := by
              have hinner : Continuous fun q : (ι → ℝ) × (ι → ℝ) ↦
                  multilinearEval (qCoeff q.2) q.1 := by
                have : (fun q : (ι → ℝ) × (ι → ℝ) ↦ multilinearEval (qCoeff q.2) q.1) =
                    fun q ↦ ∑ j : ι, q.2 j * multilinearEval (multilinearDerivCoeff p j) q.1 := by
                  funext ⟨x, y⟩; exact hq_eval x y
                rw [this]
                have hterm : ∀ j : ι, Continuous fun q : (ι → ℝ) × (ι → ℝ) ↦
                    q.2 j * multilinearEval (multilinearDerivCoeff p j) q.1 := fun j ↦
                  ((continuous_apply j).comp continuous_snd).mul
                    ((continuous_multilinearEval _).comp continuous_fst)
                fun_prop
              exact hinner.abs
            exact (measurableSet_Iic.preimage hc_q.measurable).inter
              (hBmeas.preimage measurable_snd)
          have hFub : μ T ≤ ENNReal.ofReal (C_prev * (δ / t_lo) ^ β_prev) * γ B := by
            rw [Measure.prod_apply_symm hTmeas]
            calc ∫⁻ y, γ ((fun x ↦ (x, y)) ⁻¹' T) ∂γ
                ≤ ∫⁻ y, B.indicator
                    (fun _ ↦ ENNReal.ofReal (C_prev * (δ / t_lo) ^ β_prev)) y ∂γ := by
                  refine lintegral_mono fun y ↦ ?_
                  by_cases hy : y ∈ B
                  · rw [Set.indicator_of_mem hy]
                    have hpre : (fun x ↦ (x, y)) ⁻¹' T =
                        {x | |multilinearEval (qCoeff y) x| ≤ δ} := by
                      ext x; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hy⟩⟩
                    rw [hpre]
                    have hL2y : 0 < ∑ S, qCoeff y S ^ 2 := by
                      rw [← hM_quad y]; exact lt_trans (by positivity) (hBlo y hy)
                    have hsq_gt : t_lo < √(∑ S, qCoeff y S ^ 2) := by
                      rw [← hM_quad y, ← Real.sqrt_sq ht_lo.le]
                      exact Real.sqrt_lt_sqrt (by positivity) (hBlo y hy)
                    have hIH := carberyWright_multilinear_with_const (d + 1) (by omega)
                      (half_pos hα) (qCoeff y) (hq_deg y) hL2y
                      (div_pos hδ_pos (Real.sqrt_pos.2 hL2y))
                    rw [div_mul_cancel₀ _ (Real.sqrt_pos.2 hL2y).ne'] at hIH
                    have hle : γ.real {x | |multilinearEval (qCoeff y) x| ≤ δ} ≤
                        C_prev * (δ / t_lo) ^ β_prev := by
                      refine hIH.trans (mul_le_mul_of_nonneg_left ?_ hCprev_pos.le)
                      exact Real.rpow_le_rpow (by positivity)
                        (div_le_div_of_nonneg_left hδ_pos.le ht_lo hsq_gt.le) hβ_pos.le
                    rw [← ENNReal.ofReal_toReal (measure_ne_top γ _)]
                    exact ENNReal.ofReal_le_ofReal hle
                  · rw [Set.indicator_of_notMem hy]
                    have hpre : (fun x ↦ (x, y)) ⁻¹' T = ∅ := by
                      ext x; exact ⟨fun h ↦ hy h.2, False.elim⟩
                    rw [hpre, measure_empty]
              _ = ENNReal.ofReal (C_prev * (δ / t_lo) ^ β_prev) * γ B := by
                  rw [lintegral_indicator hBmeas, setLIntegral_const]
          rw [Measure.real, Measure.real,
            ← ENNReal.toReal_ofReal (by positivity : 0 ≤ C_prev * (δ / t_lo) ^ β_prev),
            ← ENNReal.toReal_mul]
          exact ENNReal.toReal_mono
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top γ B)) hFub
        have hM_quad_cont : Continuous fun y : ι → ℝ ↦ y ⬝ᵥ (M *ᵥ y) := by
          simp only [dotProduct, Matrix.mulVec]; fun_prop
        have hShigh_le : μ.real S_high ≤ C_prev * δ ^ β_prev := by
          have h := hslice_bound {y | 1 < y ⬝ᵥ (M *ᵥ y)}
            (measurableSet_Ioi.preimage hM_quad_cont.measurable) 1 zero_lt_one
            (fun y hy ↦ by simpa using hy)
          simp only [div_one] at h
          exact h.trans (mul_le_of_le_one_right (by positivity) (measureReal_le_one_pi _))
        have hSband_le : ∀ j : ℕ, μ.real (S_band j) ≤
            √(Real.exp 1) * C_prev * 2 * δ ^ β_prev * ((2 : ℝ) ^ (-(1 - β_prev))) ^ j := by
          intro j
          let Bj : Set (ι → ℝ) := {y | ((1 / 2 : ℝ) ^ (j + 1)) ^ 2 < y ⬝ᵥ (M *ᵥ y) ∧
            y ⬝ᵥ (M *ᵥ y) ≤ ((1 / 2 : ℝ) ^ j) ^ 2 * M.trace}
          have hBj_meas : MeasurableSet Bj :=
            (measurableSet_Ioi.preimage hM_quad_cont.measurable).inter
              (measurableSet_Iic.preimage hM_quad_cont.measurable)
          have h1 := hslice_bound Bj hBj_meas ((1 / 2 : ℝ) ^ (j + 1)) (by positivity)
            (fun y hy ↦ hy.1)
          have h2 : γ.real Bj ≤ √(Real.exp 1) * (1 / 2 : ℝ) ^ j :=
            (measureReal_mono (show Bj ⊆ {y | y ⬝ᵥ (M *ᵥ y) ≤ ((1 / 2 : ℝ) ^ j) ^ 2 * M.trace}
              from fun y hy ↦ hy.2)).trans
              (measureReal_pi_gaussianReal_quadForm_le hM_psd hM_tr_pos (by positivity))
          have hset : S_band j = {q : (ι → ℝ) × (ι → ℝ) |
              |multilinearEval (qCoeff q.2) q.1| ≤ δ ∧ q.2 ∈ Bj} := by
            ext ⟨x, y⟩; simp [S_band, Bj]
          rw [hset]
          refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_)
          have hquot : (δ / (1 / 2 : ℝ) ^ (j + 1)) ^ β_prev =
              (2 : ℝ) ^ β_prev * δ ^ β_prev * ((2 : ℝ) ^ β_prev) ^ j := by
            have hdiv : δ / (1 / 2 : ℝ) ^ (j + 1) = (2 * δ) * (2 : ℝ) ^ j := by
              rw [one_div, inv_pow, div_inv_eq_mul, pow_succ']; ring
            have h2j : ((2 : ℝ) ^ j) ^ β_prev = ((2 : ℝ) ^ β_prev) ^ j := by
              rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num), mul_comm (j : ℝ),
                Real.rpow_mul (by norm_num), Real.rpow_natCast]
            rw [hdiv, Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by norm_num) hδ_pos.le, h2j]
          have h2β : (2 : ℝ) ^ β_prev ≤ 2 := by
            calc (2 : ℝ) ^ β_prev ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ_lt1.le
              _ = 2 := Real.rpow_one 2
          have hcomb : ((2 : ℝ) ^ β_prev) ^ j * (1 / 2 : ℝ) ^ j =
              ((2 : ℝ) ^ (-(1 - β_prev))) ^ j := by
            rw [← mul_pow]
            congr 1
            rw [one_div, show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one],
              ← Real.rpow_add (by norm_num)]
            congr 1; ring
          rw [hquot]
          calc C_prev * ((2 : ℝ) ^ β_prev * δ ^ β_prev * ((2 : ℝ) ^ β_prev) ^ j) *
                (√(Real.exp 1) * (1 / 2 : ℝ) ^ j)
              = √(Real.exp 1) * C_prev * (2 : ℝ) ^ β_prev * δ ^ β_prev *
                  (((2 : ℝ) ^ β_prev) ^ j * (1 / 2 : ℝ) ^ j) := by ring
            _ = √(Real.exp 1) * C_prev * (2 : ℝ) ^ β_prev * δ ^ β_prev *
                  ((2 : ℝ) ^ (-(1 - β_prev))) ^ j := by rw [hcomb]
            _ ≤ √(Real.exp 1) * C_prev * 2 * δ ^ β_prev *
                  ((2 : ℝ) ^ (-(1 - β_prev))) ^ j := by gcongr
        have hgeom : ∑ j ∈ Finset.range N, ((2 : ℝ) ^ (-(1 - β_prev))) ^ j ≤
            1 / (1 - (2 : ℝ) ^ (-(1 - β_prev))) := by
          rw [geom_sum_eq hpow_lt1.ne]
          have hpos : 0 < 1 - (2 : ℝ) ^ (-(1 - β_prev)) := by linarith
          have hneg : (2 : ℝ) ^ (-(1 - β_prev)) - 1 ≠ 0 := by linarith
          rw [show (((2 : ℝ) ^ (-(1 - β_prev))) ^ N - 1) / ((2 : ℝ) ^ (-(1 - β_prev)) - 1) =
              (1 - ((2 : ℝ) ^ (-(1 - β_prev))) ^ N) / (1 - (2 : ℝ) ^ (-(1 - β_prev))) by
            field_simp [hpos.ne', hneg]; ring]
          refine div_le_div_of_nonneg_right ?_ hpos.le
          have : 0 ≤ ((2 : ℝ) ^ (-(1 - β_prev))) ^ N := by positivity
          linarith
        have hbi_le : μ.real (⋃ j ∈ Finset.range N, S_band j) ≤
            ∑ j ∈ Finset.range N, μ.real (S_band j) :=
          measureReal_biUnion_finset_le (Finset.range N) S_band
        calc μ.real Qset
            ≤ μ.real (S_low ∪ (S_high ∪ ⋃ j ∈ Finset.range N, S_band j)) :=
              measureReal_mono hcov
          _ ≤ μ.real S_low + (μ.real S_high + μ.real (⋃ j ∈ Finset.range N, S_band j)) :=
              (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _))
          _ ≤ √(Real.exp 1) * δ ^ β_prev +
                (C_prev * δ ^ β_prev + ∑ j ∈ Finset.range N, μ.real (S_band j)) :=
              add_le_add hSlow_le (add_le_add hShigh_le hbi_le)
          _ ≤ √(Real.exp 1) * δ ^ β_prev +
                (C_prev * δ ^ β_prev +
                  ∑ j ∈ Finset.range N,
                    √(Real.exp 1) * C_prev * 2 * δ ^ β_prev *
                      ((2 : ℝ) ^ (-(1 - β_prev))) ^ j) :=
              add_le_add le_rfl (add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ hSband_le j))
          _ = √(Real.exp 1) * δ ^ β_prev + C_prev * δ ^ β_prev +
                √(Real.exp 1) * C_prev * 2 * δ ^ β_prev *
                  ∑ j ∈ Finset.range N, ((2 : ℝ) ^ (-(1 - β_prev))) ^ j := by
              rw [← Finset.mul_sum]; ring
          _ ≤ √(Real.exp 1) * δ ^ β_prev + C_prev * δ ^ β_prev +
                √(Real.exp 1) * C_prev * 2 * δ ^ β_prev *
                  (1 / (1 - (2 : ℝ) ^ (-(1 - β_prev)))) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hgeom (by positivity))
          _ = sliceC * δ ^ β_prev := by dsimp only [sliceC]; ring
      have hexp_eq1 : ε' / δ = ε' ^ (1 / (((d + 2 : ℕ) : ℝ) + α / 2)) := by
        dsimp only [δ]
        rw [show ε' / ε' ^ (1 / (1 + β_prev)) = ε' ^ (1 : ℝ) / ε' ^ (1 / (1 + β_prev)) by
          rw [Real.rpow_one], ← Real.rpow_sub hε']
        congr 1
        dsimp only [β_prev]
        have h1 : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) + α / 2 := by positivity
        have h2 : (0 : ℝ) < ((d + 2 : ℕ) : ℝ) + α / 2 := by positivity
        push_cast at h1 h2 ⊢
        field_simp [h1.ne', h2.ne']
        ring
      have hexp_eq2 : δ ^ β_prev = ε' ^ (1 / (((d + 2 : ℕ) : ℝ) + α / 2)) := by
        dsimp only [δ]
        rw [← Real.rpow_mul hε'.le]
        congr 1
        dsimp only [β_prev]
        have h1 : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) + α / 2 := by positivity
        have h2 : (0 : ℝ) < ((d + 2 : ℕ) : ℝ) + α / 2 := by positivity
        push_cast at h1 h2 ⊢
        field_simp [h1.ne', h2.ne']
        ring
      calc γ.real {z | |multilinearEval p z| ≤ ε'}
          = μ.real {q | |multilinearEval p q.1| ≤ ε'} := hprod_eq
        _ ≤ μ.real {q | |multilinearEval p q.1| ≤ ε' ∧ δ ≤ |multilinearEval (qCoeff q.2) q.1|} +
            μ.real {q | |multilinearEval (qCoeff q.2) q.1| ≤ δ} := hsplit
        _ ≤ ((2 * (d + 2) + 1 : ℕ) : ℝ) * (ε' / δ) + sliceC * δ ^ β_prev :=
            add_le_add hterm1 hterm2
        _ = varC * ε' ^ (1 / (((d + 2 : ℕ) : ℝ) + α / 2)) := by
            rw [hexp_eq1, hexp_eq2]; dsimp only [varC]; ring

/-- **Multilinear Carbery–Wright Anti-Concentration**: existential form with a universal positive
constant `C` depending only on the degree `d ≥ 1` and exponent slack `α > 0`. -/
theorem carberyWright_multilinear {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} [Fintype ι] (c : Finset ι → ℝ),
      (∀ S : Finset ι, d < S.card → c S = 0) →
      (0 < ∑ S, c S ^ 2) →
      ∀ {ε : ℝ}, 0 < ε →
        (Measure.pi fun _ : ι ↦ gaussianReal 0 1).real
          {z | |multilinearEval c z| ≤ ε * √(∑ S, c S ^ 2)} ≤
          C * ε ^ (1 / ((d : ℝ) + α)) :=
  ⟨cwConst d α, cwConst_pos d α, fun c hc hL2 _ hε ↦
    carberyWright_multilinear_with_const d hd hα c hc hL2 hε⟩

end Papers.arxiv_2509_26248
