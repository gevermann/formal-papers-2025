module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Adcock, "Function recovery and optimal
   sampling in the presence of nonuniform evaluation costs", arXiv:2502.10613,
   https://arxiv.org/abs/2502.10613. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10613.RemezExtrapolation

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Polynomial Recovery with Known Cost Growth (First Approach)

Formalizes Section 4.2 (`\label{ss:poly-approach1}`, Theorem 3 `\label{thm:first-approach}`,
`\eqref{c-alg-growth}`, `\eqref{mu-choice-1}`, and `\eqref{sigma-asymp}`) of Ben Adcock,
*Function recovery and optimal sampling in the presence of nonuniform evaluation costs*
(`arXiv:2502.10613`), under standard Lean axioms:

1. **Almost-sure uniqueness of polynomial weighted least-squares estimators**: when `m ≥ n` and
   `μ` is a continuous (`NoAtoms`) probability measure on `ℝ` with `v(x) > 0` `μ`-almost surely,
   `m` i.i.d. samples are pairwise distinct almost surely and no nonzero polynomial of degree
   `< n` vanishes at all sample points, implying `∃! pHat, IsWlsMinimizer ... pHat`.
2. **Subdomain Christoffel scaling and lower bound on `(-(1 - σ), 1 - σ)`**:
   `𝒦(𝒫, L²_ϱ(Ω))(y) ≤ (1 - σ)⁻¹ 𝒦(𝒫, L²_ϱ(D))(y / (1 - σ))` and `n ≤ κ_w(𝒫, L²_ϱ(Ω))`.
3. **Jacobi-type sampling measure (`\eqref{mu-choice-1}`)**:
   `dμ(x) = ((1 - x²)^β / ∫_{-1}^1 (1 - t²)^β dt) dx`, with `β = -1 / 2` for `0 ≤ α < 1 / 2` and
   `β = α - 1 + δ` (`δ > 0`) for `α ≥ 1 / 2`.
4. **First approach recovery and expected cost theorem (Theorem 3)**:
   achieves quasi-best `L²_ϱ(D)` and `L^∞_ϱ(D)` error bounds with error constant `16 n / √ε` and
   expected evaluation cost `O_α(n log(3n/ε))` for `0 ≤ α < 1 / 2` and
   `O_{α,δ}(n^(2(α + δ)) log(3n/ε))` for `α ≥ 1 / 2`.

## Main declarations

* `Papers.arxiv_2502_10613.wlsMinimizer_unique_of_injective_samples`,
  `Papers.arxiv_2502_10613.ae_injective_pi_of_noAtoms`,
  `Papers.arxiv_2502_10613.subdomainChristoffelFun_polyApproxSpace_Ioo_le`,
  `Papers.arxiv_2502_10613.dim_le_subdomainWeightedChristoffelConst_polyApproxSpace`.
* `Papers.arxiv_2502_10613.jacobiWeightFun`,
  `Papers.arxiv_2502_10613.integrable_jacobiWeightFun`,
  `Papers.arxiv_2502_10613.firstApproachExponent`,
  `Papers.arxiv_2502_10613.firstApproachDensity`.
* `Papers.arxiv_2502_10613.sigmaOpt`, `Papers.arxiv_2502_10613.sigmaOpt_lower_bound`.
* `Papers.arxiv_2502_10613.first_approach_recovery_and_cost`.

## Source correspondence

* `CostFunctionsMCQMC2024-rev-v4-clean.tex` (`arXiv:2502.10613`):
  - Section 4.2 (`\label{ss:poly-approach1}`, `\eqref{c-alg-growth}`, `\eqref{mu-choice-1}`,
    `\eqref{sigma-asymp}`): `jacobiWeightFun`,
    `firstApproachExponent`, `firstApproachDensity`, `sigmaOpt`, `sigmaOpt_lower_bound`,
    `first_approach_recovery_and_cost`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal ComplexConjugate InnerProductSpace Polynomial

namespace Papers.arxiv_2502_10613

/-! ### 1. Almost-Sure Uniqueness and Subdomain Christoffel Scaling -/

section UniquenessAndScaling

local instance instIsProbUniformNegOneOneU :
    IsProbabilityMeasure (uniformMeasure (-1) 1) :=
  isProbabilityMeasure_uniformMeasure (by norm_num : (-1 : ℝ) < 1)

/-- `uniformMeasure (-1) 1` has no atoms (`NullSingletonClass`). -/
theorem noAtoms_uniformMeasure_neg_one_one : NullSingletonClass (uniformMeasure (-1) 1) := by
  refine ⟨fun x ↦ ?_⟩
  rw [uniformMeasure_apply]
  have hsub : {x} ∩ Set.Ioc (-1 : ℝ) 1 ⊆ {x} := Set.inter_subset_left
  have hvol0 : volume ({x} ∩ Set.Ioc (-1 : ℝ) 1) = 0 :=
    nonpos_iff_eq_zero.mp ((measure_mono hsub).trans (by simp))
  rw [hvol0, mul_zero]

/-- `samplingMeasure ϱ v` has no atoms whenever `ϱ` has no atoms. -/
theorem noAtoms_samplingMeasure {D : Type*} [MeasurableSpace D] {ϱ : Measure D}
    [NullSingletonClass ϱ] (v : D → ℝ) :
    NullSingletonClass (samplingMeasure ϱ v) := by
  refine ⟨fun x ↦ ?_⟩
  rw [samplingMeasure_def]
  exact withDensity_absolutelyContinuous ϱ (fun a ↦ ENNReal.ofReal (v a)) (measure_singleton x)

/-- Under `samplingMeasure ϱ v` with `v ≥ 0` measurable, `0 < weightFn v y` almost surely. -/
theorem ae_pos_weightFn_samplingMeasure {D : Type*} [MeasurableSpace D] {ϱ : Measure D}
    {v : D → ℝ} (hv_meas : Measurable v) :
    ∀ᵐ y ∂(samplingMeasure ϱ v), 0 < weightFn v y := by
  have hmeas_set : MeasurableSet {y : D | ¬ 0 < weightFn v y} :=
    MeasurableSet.compl (measurableSet_lt measurable_const hv_meas.inv)
  rw [ae_iff, samplingMeasure_def, withDensity_apply _ hmeas_set]
  have heq0 : Set.EqOn (fun y : D ↦ ENNReal.ofReal (v y)) 0 {y : D | ¬ 0 < weightFn v y} := by
    intro y hy
    change ¬ 0 < (v y)⁻¹ at hy
    have hvy0 : v y ≤ 0 := by
      by_contra hpos
      push Not at hpos
      exact hy (inv_pos.mpr hpos)
    exact ENNReal.ofReal_of_nonpos hvy0
  rw [setLIntegral_congr_fun hmeas_set heq0]
  simp

/-- If `m ≥ n`, the sample points `x : Fin m → ℝ` are pairwise distinct, and `w (x i) > 0` for
all `i`, then the weighted least-squares estimator in `polyApproxSpace n hn` is unique. -/
theorem wlsMinimizer_unique_of_injective_samples (n : ℕ) (hn : 1 ≤ n) {w : ℝ → ℝ}
    {m : ℕ} (hmn : n ≤ m) {x : Fin m → ℝ} (hx_inj : Function.Injective x)
    (hw_pos : ∀ i : Fin m, 0 < w (x i)) (y : Fin m → ℂ) :
    ∃! pHat : (polyApproxSpace n hn).carrier, IsWlsMinimizer (polyApproxSpace n hn) w x y pHat := by
  have hw_nn : ∀ r : ℝ, 0 ≤ max (w r) 0 := fun _ ↦ le_max_right _ _
  have hw_eq : ∀ i : Fin m, max (w (x i)) 0 = w (x i) := fun i ↦ max_eq_left (hw_pos i).le
  have hobj_eq : ∀ p : (polyApproxSpace n hn).carrier,
      wlsObjective (polyApproxSpace n hn) (fun r ↦ max (w r) 0) x y p =
        wlsObjective (polyApproxSpace n hn) w x y p := by
    intro p
    simp only [wlsObjective_def, hw_eq]
  obtain ⟨p₀, hp₀⟩ := exists_wlsMinimizer (polyApproxSpace n hn) hw_nn x y
  have hp₀' : IsWlsMinimizer (polyApproxSpace n hn) w x y p₀ := by
    intro q
    simpa only [hobj_eq] using hp₀ q
  refine ⟨p₀, hp₀', fun p₁ hp₁ ↦ ?_⟩
  refine wlsMinimizer_unique_of_stability_pos hw_nn ?_
    (fun q ↦ by simpa only [hobj_eq] using hp₁ q) hp₀
  intro q hq_ne
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hn hmn)
  have hsum_pos : 0 < ∑ i : Fin m, max (w (x i)) 0 * Complex.normSq (q.1 (x i)) := by
    by_contra hle
    push Not at hle
    have hsum_nn : 0 ≤ ∑ i : Fin m, max (w (x i)) 0 * Complex.normSq (q.1 (x i)) :=
      sum_nonneg fun i _ ↦ mul_nonneg (hw_nn (x i)) (Complex.normSq_nonneg _)
    have hsum0 : ∑ i : Fin m, max (w (x i)) 0 * Complex.normSq (q.1 (x i)) = 0 :=
      le_antisymm hle hsum_nn
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
      mul_nonneg (hw_nn (x i)) (Complex.normSq_nonneg _))] at hsum0
    obtain ⟨P, hP_deg, hP_eval⟩ := (mem_polyApproxSpace_carrier_iff n hn q.1).mp q.2
    have hP_ne : P ≠ 0 := by
      intro hP0
      apply hq_ne
      ext t
      rw [hP_eval t, hP0, Polynomial.eval_zero]
      rfl
    have hroots : ∀ i : Fin m, P.eval ((x i : ℝ) : ℂ) = 0 := by
      intro i
      have hi := hsum0 i (Finset.mem_univ i)
      rw [hw_eq i] at hi
      have hnsq0 : Complex.normSq (q.1 (x i)) = 0 :=
        (mul_eq_zero.mp hi).resolve_left (hw_pos i).ne'
      rw [← hP_eval (x i)]
      exact Complex.normSq_eq_zero.mp hnsq0
    let S : Finset ℂ := Finset.univ.image (fun i : Fin m ↦ (x i : ℂ))
    have hScard : #S = m := by
      dsimp only [S]
      rw [Finset.card_image_of_injective _ (fun i j h ↦ hx_inj (Complex.ofReal_injective h)),
        Finset.card_fin]
    have hS_sub : S ⊆ P.roots.toFinset := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
      exact hroots i
    have hcard_le : m ≤ P.natDegree := by
      calc m = #S := hScard.symm
        _ ≤ #P.roots.toFinset := Finset.card_le_card hS_sub
        _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
    rw [Polynomial.mem_degreeLE] at hP_deg
    have hnat_le : P.natDegree ≤ n - 1 := Polynomial.natDegree_le_of_degree_le hP_deg
    omega
  exact mul_pos (one_div_pos.mpr hm_pos) hsum_pos

/-- For any probability measure `μ` on `ℝ` without atoms (`NullSingletonClass μ`), `m` i.i.d.
draws from `μ` are pairwise distinct `Measure.pi`-almost surely. -/
theorem ae_injective_pi_of_noAtoms {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (m : ℕ) :
    ∀ᵐ x ∂(Measure.pi (fun _ : Fin m ↦ μ)), Function.Injective x := by
  let μProd : Measure (Fin m → ℝ) := Measure.pi (fun _ : Fin m ↦ μ)
  have hpair : ∀ i j : Fin m, i ≠ j → ∀ᵐ x ∂μProd, x i ≠ x j := by
    intro i j hij
    have hm_ne : m ≠ 0 := by
      rintro rfl
      exact Fin.elim0 i
    rcases Nat.exists_eq_succ_of_ne_zero hm_ne with ⟨r, rfl⟩
    let proj : (Fin (r + 1) → ℝ) → ℝ × ℝ := fun x ↦ (x i, x j)
    have hmp : MeasurePreserving proj μProd (μ.prod μ) := by
      have hpair_mp := measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) ↦ μ) i
      have hex_k : ∃ k : Fin r, i.succAbove k = j := by
        revert hij
        refine Fin.lastCases ?_ (fun p ↦ ?_) i
        · intro hij
          exact ⟨j.castPred hij.symm,
            (congr_fun Fin.succAbove_last _).trans (Fin.castSucc_castPred j hij.symm)⟩
        · intro hij
          exact ⟨p.predAbove j, Fin.succAbove_predAbove hij.symm⟩
      rcases hex_k with ⟨k, hk_eq⟩
      have hproj_eq : proj = (fun q : ℝ × (Fin r → ℝ) ↦ (q.1, q.2 k)) ∘
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ ℝ) i) := by
        ext p
        · rfl
        · change p j = Fin.removeNth i p k
          rw [Fin.removeNth_apply, hk_eq]
      rw [hproj_eq]
      have hsecond : MeasurePreserving (fun q : ℝ × (Fin r → ℝ) ↦ (q.1, q.2 k))
          (μ.prod (Measure.pi (fun _ : Fin r ↦ μ))) (μ.prod μ) :=
        (MeasurePreserving.id μ).prod (measurePreserving_eval (fun _ : Fin r ↦ μ) k)
      exact hsecond.comp hpair_mp
    have hdiag : (μ.prod μ) {q : ℝ × ℝ | q.1 = q.2} = 0 := by
      rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd),
        lintegral_eq_zero_iff (measurable_measure_prodMk_left
          (measurableSet_eq_fun measurable_fst measurable_snd))]
      refine Filter.Eventually.of_forall fun a ↦ ?_
      simp only [Pi.zero_apply]
      have hsec : Prod.mk a ⁻¹' {q : ℝ × ℝ | q.1 = q.2} = {a} := by
        ext b; simp [eq_comm]
      rw [hsec, measure_singleton]
    have hpre : μProd (proj ⁻¹' {q : ℝ × ℝ | q.1 = q.2}) = 0 := by
      rw [hmp.measure_preimage
        (measurableSet_eq_fun measurable_fst measurable_snd).nullMeasurableSet, hdiag]
    rw [ae_iff]
    convert hpre using 2
    ext x
    simp [proj]
  have hall' : ∀ᵐ x ∂μProd, ∀ p : {p : Fin m × Fin m // p.1 ≠ p.2}, x p.1.1 ≠ x p.1.2 :=
    ae_all_iff.mpr fun p ↦ hpair p.1.1 p.1.2 p.2
  filter_upwards [hall'] with x hx i j hij
  by_contra hne
  exact hx ⟨(i, j), hne⟩ hij

/-- Subdomain Christoffel scaling on `Ω = (-(1 - σ), 1 - σ)` (`0 ≤ σ < 1`):
`𝒦(𝒫, L²_ϱ(Ω))(y) ≤ (1 - σ)⁻¹ 𝒦(𝒫, L²_ϱ(D))(y / (1 - σ))` (proofs of Theorems 3 and 4). -/
theorem subdomainChristoffelFun_polyApproxSpace_Ioo_le (n : ℕ) (hn : 1 ≤ n)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (y : ℝ) :
    subdomainChristoffelFun (polyApproxSpace n hn) (Set.Ioo (-(1 - σ)) (1 - σ)) y ≤
      (1 - σ)⁻¹ * christoffelFun (polyApproxSpace n hn) (y / (1 - σ)) := by
  let Ω : Set ℝ := Set.Ioo (-(1 - σ)) (1 - σ)
  let P := polyApproxSpace n hn
  have ha : 0 < 1 - σ := sub_pos.mpr hσ1
  have hΩ_sub : Ω ⊆ Set.Ioo (-1 : ℝ) 1 := fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hK_nn : 0 ≤ christoffelFun P (y / (1 - σ)) := christoffelFun_nonneg P _
  rw [subdomainChristoffelFun_def]
  by_cases hne : {r : ℝ | ∃ p : P.carrier, ‖P.toSubdomainLp Ω p‖ ^ 2 = 1 ∧
      r = Complex.normSq (p.1 y)}.Nonempty
  · refine csSup_le hne ?_
    rintro r ⟨p, hp1, rfl⟩
    obtain ⟨Q, hQ_deg, hQ_eval⟩ := (mem_polyApproxSpace_carrier_iff n hn p.1).mp p.2
    let Q_dil : ℂ[X] := Q.comp (Polynomial.C ((1 - σ : ℝ) : ℂ) * Polynomial.X)
    have hQ_dil_deg : Q_dil ∈ Polynomial.degreeLE ℂ ((n - 1 : ℕ)) := by
      rw [Polynomial.mem_degreeLE] at hQ_deg ⊢
      have hlin_nat : (Polynomial.C ((1 - σ : ℝ) : ℂ) * Polynomial.X).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_mul_le).trans ?_
        simp [Polynomial.natDegree_X]
      refine Polynomial.degree_le_of_natDegree_le (Polynomial.natDegree_comp_le.trans ?_)
      calc Q.natDegree * (Polynomial.C ((1 - σ : ℝ) : ℂ) * Polynomial.X).natDegree
          ≤ Q.natDegree * 1 := Nat.mul_le_mul_left _ hlin_nat
        _ = Q.natDegree := mul_one _
        _ ≤ n - 1 := Polynomial.natDegree_le_of_degree_le hQ_deg
    let q : P.carrier := ⟨fun t : ℝ ↦ p.1 ((1 - σ) * t),
      ⟨⟨Q_dil, hQ_dil_deg⟩, funext fun t ↦ by
        change Q_dil.eval (t : ℂ) = p.1 ((1 - σ) * t)
        simp only [Q_dil, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        have harg : (((1 - σ : ℝ) : ℂ) * (t : ℂ)) = (((1 - σ) * t : ℝ) : ℂ) :=
          (Complex.ofReal_mul (1 - σ) t).symm
        rw [harg, ← hQ_eval ((1 - σ) * t)]⟩⟩
    have hq_norm_sq : ‖P.toLp q‖ ^ 2 = (1 - σ)⁻¹ := by
      have hsq_q := subdomainL2Norm_sq_eq_integral (hf := (P.memLp_two q.1 q.2).restrict Set.univ)
      rw [Measure.restrict_univ, subdomainL2Norm_univ_eq_norm_toLp (P.memLp_two q.1 q.2),
        integral_uniformMeasure_real_eq_half_setIntegral_Ioo] at hsq_q
      have hsq_p := subdomainL2Norm_sq_eq_integral (hf := (P.memLp_two p.1 p.2).restrict Ω)
      rw [← P.norm_toSubdomainLp Ω p, hp1] at hsq_p
      have hrest : (uniformMeasure (-1) 1).restrict Ω = ((1 / 2 : ℝ≥0∞)) • volume.restrict Ω := by
        rw [uniformMeasure_eq_smul, Measure.restrict_smul,
          Measure.restrict_restrict measurableSet_Ioo,
          Set.inter_eq_left.mpr (hΩ_sub.trans Set.Ioo_subset_Ioc_self)]
        norm_num
      rw [hrest, integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one,
        ENNReal.toReal_ofNat, smul_eq_mul] at hsq_p
      have hsub : ∫ t in Set.Ioo (-1 : ℝ) 1, Complex.normSq (q.1 t) =
          (1 - σ)⁻¹ * ∫ x in Ω, Complex.normSq (p.1 x) := by
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith : -(1 - σ) ≤ 1 - σ)]
        have hc := intervalIntegral.integral_comp_mul_left
          (fun x : ℝ ↦ Complex.normSq (p.1 x)) (a := -1) (b := 1) ha.ne'
        have hlim1 : (1 - σ) * -1 = -(1 - σ) := by ring
        have hlim2 : (1 - σ) * 1 = 1 - σ := by ring
        rw [hlim1, hlim2] at hc
        simpa [q, smul_eq_mul] using hc
      change ‖(P.memLp_two q.1 q.2).toLp q.1‖ ^ 2 = (1 - σ)⁻¹
      rw [hsq_q, hsub, ← mul_assoc, mul_comm (1 / 2 : ℝ) (1 - σ)⁻¹, mul_assoc, ← hsq_p, mul_one]
    let q₀ : P.carrier := ((Real.sqrt (1 - σ) : ℝ) : ℂ) • q
    have hq₀_norm_sq : ‖P.toLp q₀‖ ^ 2 = 1 := by
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt ha.le, hq_norm_sq]
      exact mul_inv_cancel₀ ha.ne'
    have hle_K : Complex.normSq (q₀.1 (y / (1 - σ))) ≤ christoffelFun P (y / (1 - σ)) := by
      let b := orthonormalLegendreBasis n hn
      have hbdd : BddAbove {s : ℝ | ∃ u : P.carrier, ‖P.toLp u‖ ^ 2 = 1 ∧
          s = Complex.normSq (u.1 (y / (1 - σ)))} := by
        refine ⟨∑ i : Fin n,
          Complex.normSq ((orthonormalLegendreCarrier n hn i).1 (y / (1 - σ))), ?_⟩
        rintro s ⟨u, hu1, rfl⟩
        have hexpand : u = ∑ i : Fin n,
            ⟪(b i : Lp ℂ 2 (uniformMeasure (-1) 1)), P.toLp u⟫_ℂ •
              orthonormalLegendreCarrier n hn i := by
          apply P.toLp_injective
          rw [map_sum]
          simp_rw [map_smul]
          have hmem : P.toLp u ∈ P.lpSubmodule := ⟨u, rfl⟩
          have hb_coe : ∀ i : Fin n,
              (b i : Lp ℂ 2 (uniformMeasure (-1) 1)) = P.toLp (orthonormalLegendreCarrier n hn i) :=
            fun i ↦ by simp only [b, orthonormalLegendreBasis_apply]; rfl
          have hrep : P.toLp u = ↑(∑ i : Fin n, (b.repr ⟨P.toLp u, hmem⟩).ofLp i • b i) :=
            congr_arg Subtype.val (b.sum_repr ⟨P.toLp u, hmem⟩).symm
          simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_inner,
            b.repr_apply_apply, hb_coe] using hrep
        have hnorm_sq :
            ∑ i : Fin n, ‖⟪(b i : Lp ℂ 2 (uniformMeasure (-1) 1)), P.toLp u⟫_ℂ‖ ^ 2 = 1 := by
          have hmem : P.toLp u ∈ P.lpSubmodule := ⟨u, rfl⟩
          have hpar := congr_arg (fun t : ℝ ↦ t ^ 2) (b.repr.norm_map ⟨P.toLp u, hmem⟩)
          rw [EuclideanSpace.norm_sq_eq] at hpar
          simp_rw [b.repr_apply_apply] at hpar
          change ∑ i : Fin n, ‖⟪(b i : Lp ℂ 2 (uniformMeasure (-1) 1)), P.toLp u⟫_ℂ‖ ^ 2 =
            ‖P.toLp u‖ ^ 2 at hpar
          rw [hu1] at hpar
          exact hpar
        have hu_y : u.1 (y / (1 - σ)) = ∑ i : Fin n,
            ⟪(b i : Lp ℂ 2 (uniformMeasure (-1) 1)), P.toLp u⟫_ℂ *
              (orthonormalLegendreCarrier n hn i).1 (y / (1 - σ)) := by
          conv_lhs => rw [hexpand]
          simp [Finset.sum_apply]
        rw [hu_y, Complex.normSq_eq_norm_sq]
        calc ‖∑ i : Fin n, ⟪(b i : Lp ℂ 2 (uniformMeasure (-1) 1)), P.toLp u⟫_ℂ *
              (orthonormalLegendreCarrier n hn i).1 (y / (1 - σ))‖ ^ 2
            ≤ (∑ i : Fin n, ‖⟪(b i : Lp ℂ 2 (uniformMeasure (-1) 1)), P.toLp u⟫_ℂ *
                (orthonormalLegendreCarrier n hn i).1 (y / (1 - σ))‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
          _ = (∑ i : Fin n, ‖⟪(b i : Lp ℂ 2 (uniformMeasure (-1) 1)), P.toLp u⟫_ℂ‖ *
                ‖(orthonormalLegendreCarrier n hn i).1 (y / (1 - σ))‖) ^ 2 := by
              simp_rw [norm_mul]
          _ ≤ (∑ i : Fin n, ‖⟪(b i : Lp ℂ 2 (uniformMeasure (-1) 1)), P.toLp u⟫_ℂ‖ ^ 2) *
                (∑ i : Fin n, ‖(orthonormalLegendreCarrier n hn i).1 (y / (1 - σ))‖ ^ 2) :=
              Finset.sum_mul_sq_le_sq_mul_sq univ _ _
          _ = ∑ i : Fin n,
                Complex.normSq ((orthonormalLegendreCarrier n hn i).1 (y / (1 - σ))) := by
              rw [hnorm_sq, one_mul]
              simp_rw [Complex.normSq_eq_norm_sq]
      exact le_csSup hbdd ⟨q₀, hq₀_norm_sq, rfl⟩
    have hq₀_eval : Complex.normSq (q₀.1 (y / (1 - σ))) =
        (1 - σ) * Complex.normSq (p.1 y) := by
      have hy_eq : (1 - σ) * (y / (1 - σ)) = y := mul_div_cancel₀ y ha.ne'
      simp only [q₀, q, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul,
        Complex.normSq_ofReal, hy_eq]
      rw [Real.mul_self_sqrt ha.le]
    rw [hq₀_eval] at hle_K
    have hmul := mul_le_mul_of_nonneg_left hle_K (inv_nonneg.mpr ha.le)
    rwa [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul] at hmul
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Real.sSup_empty]
    exact mul_nonneg (inv_nonneg.mpr ha.le) hK_nn

private lemma integrable_and_integral_fin_sum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {n : ℕ} (g : Fin n → α → ℝ) (hg : ∀ i, Integrable (g i) μ) :
    Integrable (fun x ↦ ∑ i : Fin n, g i x) μ ∧
      ∫ x, ∑ i : Fin n, g i x ∂μ = ∑ i : Fin n, ∫ x, g i x ∂μ := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp
    · simp
  | succ k ih =>
    obtain ⟨hint_tail, heq_tail⟩ := ih (fun i ↦ g i.succ) (fun i ↦ hg i.succ)
    have hfun : (fun x ↦ ∑ i : Fin (k + 1), g i x) =
        fun x ↦ g 0 x + ∑ i : Fin k, g i.succ x := by
      ext x; exact Fin.sum_univ_succ (fun i ↦ g i x)
    rw [hfun]
    refine ⟨(hg 0).add hint_tail, ?_⟩
    rw [integral_add (hg 0) hint_tail, heq_tail, Fin.sum_univ_succ]

/-- Lower bound `n ≤ κ_w(𝒫, L²_ϱ(Ω))` on `Ω = (-(1 - σ), 1 - σ)` (`0 ≤ σ < 1`) whenever
`v = dμ/dϱ ≥ 0` is measurable with `∫ v dϱ = 1` and `v > 0` `ϱ.restrict Ω`-almost surely. -/
theorem dim_le_subdomainWeightedChristoffelConst_polyApproxSpace (n : ℕ) (hn : 1 ≤ n)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) {v : ℝ → ℝ} (_hv_meas : Measurable v)
    (hv_nonneg : ∀ y, 0 ≤ v y) (hv_int : ∫ y, v y ∂uniformMeasure (-1) 1 = 1)
    (hv_pos : ∀ᵐ y ∂((uniformMeasure (-1) 1).restrict (Set.Ioo (-(1 - σ)) (1 - σ))), 0 < v y)
    (hκw_fin : essSup (fun y ↦ ENNReal.ofReal
      (weightFn v y * subdomainChristoffelFun (polyApproxSpace n hn)
        (Set.Ioo (-(1 - σ)) (1 - σ)) y))
      ((uniformMeasure (-1) 1).restrict (Set.Ioo (-(1 - σ)) (1 - σ))) ≠ ⊤) :
    (n : ℝ) ≤ subdomainWeightedChristoffelConst (polyApproxSpace n hn)
      (Set.Ioo (-(1 - σ)) (1 - σ)) (weightFn v) := by
  let Ω : Set ℝ := Set.Ioo (-(1 - σ)) (1 - σ)
  let P := polyApproxSpace n hn
  let ϱ := uniformMeasure (-1) 1
  let b := rescaledLegendreBasis n hn hσ0 hσ1
  have hb_apply : ∀ i : Fin n, b i = rescaledLegendreSubdomainLp n hn σ i :=
    rescaledLegendreBasis_apply n hn hσ0 hσ1
  have hint_phi : ∀ i : Fin n,
      ∫ x in Ω, Complex.normSq ((rescaledLegendreCarrier n hn σ i).1 x) ∂ϱ = 1 := by
    intro i
    have hsq := subdomainL2Norm_sq_eq_integral
      (hf := (P.memLp_two _ (rescaledLegendreCarrier n hn σ i).2).restrict Ω)
    rw [← P.norm_toSubdomainLp Ω (rescaledLegendreCarrier n hn σ i)] at hsq
    have hnorm1 : ‖P.toSubdomainLp Ω (rescaledLegendreCarrier n hn σ i)‖ = 1 := by
      change ‖(rescaledLegendreSubdomainLp n hn σ i : Lp ℂ 2 (ϱ.restrict Ω))‖ = 1
      rw [← hb_apply i]
      exact b.orthonormal.1 i
    rw [hnorm1, one_pow] at hsq
    exact hsq.symm
  have hae_K := ae_subdomainChristoffelFun_onb_and_eval_bound P Ω b
    (rescaledLegendreCarrier n hn σ) (fun i ↦ by rw [hb_apply i]; rfl)
  have hint_term : ∀ i : Fin n,
      Integrable (fun x : ℝ ↦ Complex.normSq ((rescaledLegendreCarrier n hn σ i).1 x))
        (ϱ.restrict Ω) := by
    intro i
    have hmem := (P.memLp_two _ (rescaledLegendreCarrier n hn σ i).2).restrict Ω
    simpa [Complex.normSq_eq_norm_sq] using
      hmem.integrable_norm_rpow (by norm_num) (by norm_num)
  obtain ⟨hint_sum_int, hint_sum_eq⟩ := integrable_and_integral_fin_sum
    (fun i : Fin n ↦ fun x : ℝ ↦ Complex.normSq ((rescaledLegendreCarrier n hn σ i).1 x))
    hint_term
  have hint_K : ∫ x in Ω, subdomainChristoffelFun P Ω x ∂ϱ = (n : ℝ) := by
    have hae_eq : (fun x : ℝ ↦ subdomainChristoffelFun P Ω x) =ᵐ[ϱ.restrict Ω]
        fun x : ℝ ↦ ∑ i : Fin n, Complex.normSq ((rescaledLegendreCarrier n hn σ i).1 x) :=
      hae_K.mono fun _ h ↦ h.1
    rw [integral_congr_ae hae_eq, hint_sum_eq]
    simp_rw [hint_phi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  let κw := subdomainWeightedChristoffelConst P Ω (weightFn v)
  have hae_le : ∀ᵐ x ∂(ϱ.restrict Ω), subdomainChristoffelFun P Ω x ≤ κw * v x := by
    filter_upwards [hv_pos, hae_K,
      ae_mul_subdomainChristoffelFun_le P Ω (weightFn_nonneg hv_nonneg) hκw_fin]
      with x hvx ⟨hKx_eq, _⟩ hbound
    have hKx_nn : 0 ≤ subdomainChristoffelFun P Ω x := by
      rw [hKx_eq]; exact sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hbound hvx.le
    rw [← mul_assoc, weightFn_def, mul_inv_cancel₀ hvx.ne', one_mul, mul_comm] at hmul
    exact hmul
  have hint_K_int : IntegrableOn (subdomainChristoffelFun P Ω) Ω ϱ := by
    have hae_eq : (fun x : ℝ ↦ subdomainChristoffelFun P Ω x) =ᵐ[ϱ.restrict Ω]
        fun x : ℝ ↦ ∑ i : Fin n, Complex.normSq ((rescaledLegendreCarrier n hn σ i).1 x) :=
      hae_K.mono fun _ h ↦ h.1
    exact hint_sum_int.congr hae_eq.symm
  have hv_int_full : Integrable v ϱ := by
    by_contra hnot
    rw [integral_undef hnot] at hv_int
    norm_num at hv_int
  have hint_mono := setIntegral_mono_ae_restrict hint_K_int (hv_int_full.integrableOn.const_mul κw)
    hae_le
  rw [hint_K, integral_const_mul] at hint_mono
  have hv_set_le : ∫ x in Ω, v x ∂ϱ ≤ 1 := by
    rw [← hv_int]
    exact setIntegral_le_integral hv_int_full (Filter.Eventually.of_forall hv_nonneg)
  nlinarith [subdomainWeightedChristoffelConst_nonneg P Ω (weightFn v)]

end UniquenessAndScaling

/-! ### 2. Jacobi-Type Sampling Measure (`\eqref{mu-choice-1}`) and Optimal `σ`
(`\eqref{sigma-asymp}`) -/

section FirstApproachSetup

local instance instIsProbUniformNegOneOneF :
    IsProbabilityMeasure (uniformMeasure (-1) 1) :=
  isProbabilityMeasure_uniformMeasure (by norm_num : (-1 : ℝ) < 1)

/-- Unnormalized Jacobi weight `(1 - x²)^β` supported on `(-1, 1)`. -/
def jacobiWeightFun (β x : ℝ) : ℝ :=
  Set.indicator (Set.Ioo (-1 : ℝ) 1) (fun t ↦ (1 - t ^ 2) ^ β) x

/-- Nonnegativity of `jacobiWeightFun β`. -/
lemma jacobiWeightFun_nonneg (β x : ℝ) : 0 ≤ jacobiWeightFun β x :=
  Set.indicator_nonneg (fun t ht ↦ Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _) x

/-- Borel measurability of `jacobiWeightFun β`. -/
theorem measurable_jacobiWeightFun (β : ℝ) : Measurable (jacobiWeightFun β) := by
  unfold jacobiWeightFun
  refine Measurable.indicator ?_ measurableSet_Ioo
  exact (continuous_const.sub (continuous_pow 2)).measurable.pow_const β

private lemma integrableOn_one_sub_rpow_Ioo {γ : ℝ} (hγ : -1 < γ) :
    IntegrableOn (fun x : ℝ ↦ (1 - x) ^ γ) (Set.Ioo (0 : ℝ) 1) volume := by
  have hγ1 : 0 < γ + 1 := by linarith
  have hcont : ContinuousOn (fun t : ℝ ↦ -((1 - t) ^ (γ + 1) / (γ + 1))) (Set.Icc (0 : ℝ) 1) := by
    refine ContinuousOn.neg (ContinuousOn.div_const ?_ _)
    exact (continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hγ1.le
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ -((1 - t) ^ (γ + 1) / (γ + 1))) ((1 - x) ^ γ) x := by
    intro x hx
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have hd2 := HasDerivAt.rpow_const hd1 (p := γ + 1) (Or.inl h1x.ne')
    have hd3 := (hd2.div_const (γ + 1)).neg
    refine hd3.congr_deriv ?_
    have hsub : γ + 1 - 1 = γ := add_sub_cancel_right γ 1
    rw [hsub]
    field_simp [hγ1.ne']
  have hIoc := _root_.intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv
    (fun x hx ↦ Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)
  exact hIoc.mono_set Set.Ioo_subset_Ioc_self

private lemma integrableOn_one_add_rpow_Ioo {γ : ℝ} (hγ : -1 < γ) :
    IntegrableOn (fun x : ℝ ↦ (1 + x) ^ γ) (Set.Ioo (-1 : ℝ) 0) volume := by
  have hγ1 : 0 < γ + 1 := by linarith
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 + t) ^ (γ + 1) / (γ + 1)) (Set.Icc (-1 : ℝ) 0) := by
    refine ContinuousOn.div_const ?_ _
    exact (continuousOn_const.add continuousOn_id).rpow_const fun _ _ ↦ Or.inr hγ1.le
  have hderiv : ∀ x ∈ Set.Ioo (-1 : ℝ) 0,
      HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (γ + 1) / (γ + 1)) ((1 + x) ^ γ) x := by
    intro x hx
    have h1x : 0 < 1 + x := by linarith [hx.1]
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := by
      simpa using (hasDerivAt_id x).const_add (1 : ℝ)
    have hd2 := HasDerivAt.rpow_const hd1 (p := γ + 1) (Or.inl h1x.ne')
    have hd3 := hd2.div_const (γ + 1)
    refine hd3.congr_deriv ?_
    have hsub : γ + 1 - 1 = γ := add_sub_cancel_right γ 1
    rw [hsub]
    field_simp [hγ1.ne']
  have hIoc := _root_.intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv
    (fun x hx ↦ Real.rpow_nonneg (by linarith [hx.1]) _)
  exact hIoc.mono_set Set.Ioo_subset_Ioc_self

/-- Lebesgue integrability of `jacobiWeightFun β` on `ℝ` for every `β > -1`. -/
theorem integrable_jacobiWeightFun {β : ℝ} (hβ : -1 < β) :
    Integrable (jacobiWeightFun β) volume := by
  unfold jacobiWeightFun
  rw [integrable_indicator_iff measurableSet_Ioo]
  rcases le_or_gt 0 β with hβ0 | hβ_neg
  · have hcont : ContinuousOn (fun t : ℝ ↦ (1 - t ^ 2) ^ β) (Set.Icc (-1 : ℝ) 1) :=
      (continuousOn_const.sub (continuousOn_pow 2)).rpow_const fun _ _ ↦ Or.inr hβ0
    exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  · have hsplit : Set.Ioo (-1 : ℝ) 1 = Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo (0 : ℝ) 1 ∪ {0} := by
      ext x
      simp only [Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hx1, hx2⟩
        rcases lt_trichotomy x 0 with hlt | rfl | hgt
        · exact Or.inl (Or.inl ⟨hx1, hlt⟩)
        · exact Or.inr rfl
        · exact Or.inl (Or.inr ⟨hgt, hx2⟩)
      · rintro ((⟨hx1, hx0⟩ | ⟨hx0, hx2⟩) | rfl) <;> constructor <;> linarith
    rw [hsplit]
    have hzero_int : IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ β) ({0} : Set ℝ) volume := by
      rw [IntegrableOn, Measure.restrict_singleton, measure_singleton, zero_smul]
      exact integrable_zero_measure
    refine (IntegrableOn.union ?_ ?_).union hzero_int
    · refine (integrableOn_one_add_rpow_Ioo hβ).mono'
        ((continuous_const.sub (continuous_pow 2)).measurable.pow_const β).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by nlinarith [hx.1, hx.2]) _)]
      have hprod : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
      have h1m : 1 ≤ 1 - x := by linarith [hx.2]
      have h1p : 0 < 1 + x := by linarith [hx.1]
      rw [hprod, Real.mul_rpow (by linarith) h1p.le]
      have hle1 : (1 - x) ^ β ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1m hβ_neg.le
      exact mul_le_of_le_one_left (Real.rpow_nonneg h1p.le _) hle1
    · refine (integrableOn_one_sub_rpow_Ioo hβ).mono'
        ((continuous_const.sub (continuous_pow 2)).measurable.pow_const β).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by nlinarith [hx.1, hx.2]) _)]
      have hprod : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
      have h1m : 0 < 1 - x := by linarith [hx.2]
      have h1p : 1 ≤ 1 + x := by linarith [hx.1]
      rw [hprod, Real.mul_rpow h1m.le (by linarith)]
      have hle1 : (1 + x) ^ β ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1p hβ_neg.le
      exact mul_le_of_le_one_right (Real.rpow_nonneg h1m.le _) hle1

/-- Strict positivity of the normalizing integral `∫ x, jacobiWeightFun β x ∂volume` for
`β > -1`. -/
theorem integral_jacobiWeightFun_pos {β : ℝ} (hβ : -1 < β) :
    0 < ∫ x, jacobiWeightFun β x ∂volume := by
  rw [integral_pos_iff_support_of_nonneg (jacobiWeightFun_nonneg β) (integrable_jacobiWeightFun hβ)]
  have hsub : Set.Ioo (-1 : ℝ) 1 ⊆ Function.support (jacobiWeightFun β) := by
    intro x hx
    rw [Function.mem_support, jacobiWeightFun, Set.indicator_of_mem hx]
    exact (Real.rpow_pos_of_pos (by nlinarith [hx.1, hx.2]) _).ne'
  exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by norm_num))
    (measure_mono hsub)

/-- Exponent `β` in `\eqref{mu-choice-1}`: `β = -1 / 2` for `0 ≤ α < 1 / 2` and
`β = α - 1 + δ` for `α ≥ 1 / 2`. -/
def firstApproachExponent (α δ : ℝ) : ℝ :=
  if α < 1 / 2 then -(1 / 2 : ℝ) else α - 1 + δ

/-- Radon–Nikodym density `v = dμ/dϱ` with respect to `ϱ = uniformMeasure (-1) 1` for the first
approach `\eqref{mu-choice-1}`. -/
def firstApproachDensity (α δ x : ℝ) : ℝ :=
  2 * jacobiWeightFun (firstApproachExponent α δ) x /
    ∫ t, jacobiWeightFun (firstApproachExponent α δ) t ∂volume

/-- Optimal subdomain margin `σ(n) = (2^(1/n) - 1)² / 16` (`r = 2` in `\eqref{sigma-scale-n}`). -/
def sigmaOpt (n : ℕ) : ℝ :=
  (2 ^ ((n : ℝ)⁻¹) - 1) ^ 2 / 16

/-- Definitional unfolding of `sigmaOpt`. -/
lemma sigmaOpt_def (n : ℕ) : sigmaOpt n = (2 ^ ((n : ℝ)⁻¹) - 1) ^ 2 / 16 := rfl

/-- Asymptotic lower bound `\eqref{sigma-asymp}`: `sigmaOpt n ≥ (log 2)² / (16 n²)` for `n ≥ 1`. -/
theorem sigmaOpt_lower_bound {n : ℕ} (hn : 1 ≤ n) :
    (Real.log 2) ^ 2 / (16 * (n : ℝ) ^ 2) ≤ sigmaOpt n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp : Real.log 2 / (n : ℝ) ≤ 2 ^ ((n : ℝ)⁻¹) - 1 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), div_eq_mul_inv]
    linarith [Real.add_one_le_exp (Real.log 2 * (n : ℝ)⁻¹)]
  have hsq : (Real.log 2 / (n : ℝ)) ^ 2 ≤ (2 ^ ((n : ℝ)⁻¹) - 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hexp 2
  rw [div_pow] at hsq
  rw [sigmaOpt_def]
  linarith [show (Real.log 2) ^ 2 / (16 * (n : ℝ) ^ 2) = ((Real.log 2) ^ 2 / (n : ℝ) ^ 2) / 16 by
    ring]

end FirstApproachSetup

/-! ### 3. Theorem 3 -/

section TheoremThree

local instance instIsProbUniformNegOneOneT3 :
    IsProbabilityMeasure (uniformMeasure (-1) 1) :=
  isProbabilityMeasure_uniformMeasure (by norm_num : (-1 : ℝ) < 1)

private lemma exp_one_le_three : Real.exp 1 ≤ 3 := by
  have h1 := Real.add_one_le_exp (-(1 / 10 : ℝ))
  have hpos10 : (0 : ℝ) < 10 / 9 := by norm_num
  have hle10 : Real.exp (1 / 10 : ℝ) ≤ 10 / 9 := by
    rw [show (1 / 10 : ℝ) = -(-(1 / 10 : ℝ)) by norm_num, Real.exp_neg,
      inv_le_comm₀ (Real.exp_pos _) hpos10]
    linarith
  have hpow : Real.exp 1 = (Real.exp (1 / 10 : ℝ)) ^ 10 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hpow]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le hle10 10).trans (by norm_num)

/-- Shared probability bound upgrading quasi-best polynomial recovery on `Ω = (-(1 - σ), 1 - σ)`
to simultaneous uniqueness (`∃! pHat`) and quasi-best recovery with constant `16 n / √ε` across all
noise vectors `e ∈ ℂ^m` (used in Theorems 3 and 4). -/
theorem poly_recovery_and_uniqueness_prob (n : ℕ) (hn : 1 ≤ n)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    {v : ℝ → ℝ} (hv_meas : Measurable v) (hv_nn : ∀ y, 0 ≤ v y)
    (hv_int : ∫ y, v y ∂uniformMeasure (-1) 1 = 1)
    (hv_pos_Ω : ∀ᵐ y ∂((uniformMeasure (-1) 1).restrict (Set.Ioo (-(1 - σ)) (1 - σ))), 0 < v y)
    (hκw_fin : essSup (fun y ↦ ENNReal.ofReal (weightFn v y *
      subdomainChristoffelFun (polyApproxSpace n hn) (Set.Ioo (-(1 - σ)) (1 - σ)) y))
      ((uniformMeasure (-1) 1).restrict (Set.Ioo (-(1 - σ)) (1 - σ))) ≠ ⊤)
    {f : ℝ → ℂ} (hf : MemLp f 2 (uniformMeasure (-1) 1))
    {ε : ℝ}
    (hlog_ge : Real.log 3 ≤ Real.log (3 * ((polyApproxSpace n hn).dim : ℝ) / ε))
    (hrec :
      let P := polyApproxSpace n hn
      let Ω : Set ℝ := Set.Ioo (-(1 - σ)) (1 - σ)
      let m : ℕ := Nat.ceil (8 * subdomainWeightedChristoffelConst P Ω (weightFn v) *
        Real.log (3 * (P.dim : ℝ) / ε))
      1 - ε ≤
        (Measure.pi (fun _ : Fin m ↦ samplingMeasure (uniformMeasure (-1) 1) v)).real
          {x : Fin m → ℝ | ∀ (e : Fin m → ℂ) (pHat : P.carrier),
            IsWlsMinimizer P (weightFn v) x (fun i ↦ f (x i) + e i) pHat →
            subdomainL2Norm (f - pHat.1) Set.univ (uniformMeasure (-1) 1) ≤
              subdomainL2Norm (f - (P.bestApprox hf).1) Set.univ (uniformMeasure (-1) 1) +
                (8 * (2 : ℝ) * (n : ℝ) / Real.sqrt ε) *
                  (subdomainL2Norm (f - (P.bestApprox hf).1) Set.univ (uniformMeasure (-1) 1) +
                    Real.sqrt (∑ i : Fin m, Complex.normSq (e i))) ∧
            subdomainEssSupNorm (f - pHat.1) Set.univ (uniformMeasure (-1) 1) ≤
              subdomainEssSupNorm (f - (P.bestApprox hf).1) Set.univ (uniformMeasure (-1) 1) +
                (8 * (2 : ℝ) * (n : ℝ) / Real.sqrt ε) *
                  (subdomainL2Norm (f - (P.bestApprox hf).1) Set.univ (uniformMeasure (-1) 1) +
                    Real.sqrt (∑ i : Fin m, Complex.normSq (e i)))}) :
    let P := polyApproxSpace n hn
    let Ω : Set ℝ := Set.Ioo (-(1 - σ)) (1 - σ)
    let m : ℕ := Nat.ceil (8 * subdomainWeightedChristoffelConst P Ω (weightFn v) *
      Real.log (3 * (P.dim : ℝ) / ε))
    1 - ε ≤
      (Measure.pi (fun _ : Fin m ↦ samplingMeasure (uniformMeasure (-1) 1) v)).real
        {x : Fin m → ℝ | ∀ (e : Fin m → ℂ),
          (∃! pHat : P.carrier,
            IsWlsMinimizer P (weightFn v) x (fun i ↦ f (x i) + e i) pHat) ∧
          ∀ (pHat : P.carrier),
            IsWlsMinimizer P (weightFn v) x (fun i ↦ f (x i) + e i) pHat →
            subdomainL2Norm (f - pHat.1) Set.univ (uniformMeasure (-1) 1) ≤
              subdomainL2Norm (f - (P.bestApprox hf).1) Set.univ (uniformMeasure (-1) 1) +
                (16 * (n : ℝ) / Real.sqrt ε) *
                  (subdomainL2Norm (f - (P.bestApprox hf).1) Set.univ (uniformMeasure (-1) 1) +
                    Real.sqrt (∑ i : Fin m, Complex.normSq (e i))) ∧
            subdomainEssSupNorm (f - pHat.1) Set.univ (uniformMeasure (-1) 1) ≤
              subdomainEssSupNorm (f - (P.bestApprox hf).1) Set.univ (uniformMeasure (-1) 1) +
                (16 * (n : ℝ) / Real.sqrt ε) *
                  (subdomainL2Norm (f - (P.bestApprox hf).1) Set.univ (uniformMeasure (-1) 1) +
                    Real.sqrt (∑ i : Fin m, Complex.normSq (e i)))} := by
  dsimp only
  set P := polyApproxSpace n hn
  set Ω : Set ℝ := Set.Ioo (-(1 - σ)) (1 - σ)
  have : IsProbabilityMeasure (samplingMeasure (uniformMeasure (-1) 1) v) :=
    isProbabilityMeasure_samplingMeasure hv_nn hv_int
  have : NullSingletonClass (uniformMeasure (-1) 1) :=
    noAtoms_uniformMeasure_neg_one_one
  have : NullSingletonClass (samplingMeasure (uniformMeasure (-1) 1) v) :=
    noAtoms_samplingMeasure v
  dsimp only at hrec
  obtain ⟨m, hm_def⟩ : ∃ m : ℕ, m =
      Nat.ceil (8 * subdomainWeightedChristoffelConst P Ω (weightFn v) *
        Real.log (3 * (P.dim : ℝ) / ε)) := ⟨_, rfl⟩
  rw [← hm_def] at hrec ⊢
  let μProd := Measure.pi (fun _ : Fin m ↦ samplingMeasure (uniformMeasure (-1) 1) v)
  have hm_ge : n ≤ m := by
    have hn_le_κw := dim_le_subdomainWeightedChristoffelConst_polyApproxSpace
      n hn hσ0 hσ1 hv_meas hv_nn hv_int hv_pos_Ω hκw_fin
    have hlog_gt1 : 1 ≤ Real.log (3 * (P.dim : ℝ) / ε) := by
      have hlog3 : 1 ≤ Real.log 3 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        exact exp_one_le_three
      exact hlog3.trans hlog_ge
    have hceil : 8 * subdomainWeightedChristoffelConst P Ω (weightFn v) *
        Real.log (3 * (P.dim : ℝ) / ε) ≤ (m : ℝ) := by
      have h0 := Nat.le_ceil (8 * subdomainWeightedChristoffelConst P Ω (weightFn v) *
        Real.log (3 * (P.dim : ℝ) / ε))
      rwa [← hm_def] at h0
    have hreal_le : (n : ℝ) ≤ (m : ℝ) := by
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have h8_le : (n : ℝ) ≤ 8 * (n : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 8) hn_nn
        rwa [one_mul] at hmul
      have h8 : (n : ℝ) ≤ 8 * subdomainWeightedChristoffelConst P Ω (weightFn v) :=
        h8_le.trans (mul_le_mul_of_nonneg_left hn_le_κw (by norm_num))
      have hprod : 8 * subdomainWeightedChristoffelConst P Ω (weightFn v) ≤
          8 * subdomainWeightedChristoffelConst P Ω (weightFn v) *
            Real.log (3 * (P.dim : ℝ) / ε) := by
        have hmul := mul_le_mul_of_nonneg_left hlog_gt1
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (hn_nn.trans hn_le_κw))
        rwa [mul_one] at hmul
      exact (h8.trans hprod).trans hceil
    exact_mod_cast hreal_le
  let E_inj : Set (Fin m → ℝ) := {x : Fin m → ℝ | Function.Injective x}
  let E_pos : Set (Fin m → ℝ) := {x : Fin m → ℝ | ∀ i : Fin m, 0 < weightFn v (x i)}
  have hE_inj_null : μProd E_injᶜ = 0 := ae_iff.mp (ae_injective_pi_of_noAtoms m)
  have hE_pos_null : μProd E_posᶜ = 0 := ae_iff.mp (ae_all_iff.mpr fun i ↦
    (measurePreserving_eval
      (fun _ : Fin m ↦ samplingMeasure (uniformMeasure (-1) 1) v) i).quasiMeasurePreserving.ae
      (ae_pos_weightFn_samplingMeasure hv_meas))
  let S_rec : Set (Fin m → ℝ) := {x : Fin m → ℝ |
    ∀ (e : Fin m → ℂ) (pHat : P.carrier),
      IsWlsMinimizer P (weightFn v) x (fun i ↦ f (x i) + e i) pHat →
      subdomainL2Norm (f - pHat.1) Set.univ (uniformMeasure (-1) 1) ≤
        subdomainL2Norm (f - (P.bestApprox hf).1) Set.univ (uniformMeasure (-1) 1) +
          (8 * (2 : ℝ) * (n : ℝ) / Real.sqrt ε) *
            (subdomainL2Norm (f - (P.bestApprox hf).1) Set.univ (uniformMeasure (-1) 1) +
              Real.sqrt (∑ i : Fin m, Complex.normSq (e i))) ∧
      subdomainEssSupNorm (f - pHat.1) Set.univ (uniformMeasure (-1) 1) ≤
        subdomainEssSupNorm (f - (P.bestApprox hf).1) Set.univ (uniformMeasure (-1) 1) +
          (8 * (2 : ℝ) * (n : ℝ) / Real.sqrt ε) *
            (subdomainL2Norm (f - (P.bestApprox hf).1) Set.univ (uniformMeasure (-1) 1) +
              Real.sqrt (∑ i : Fin m, Complex.normSq (e i)))}
  let S_uniq : Set (Fin m → ℝ) := {x : Fin m → ℝ |
    ∀ (e : Fin m → ℂ),
      (∃! pHat : P.carrier,
        IsWlsMinimizer P (weightFn v) x (fun i ↦ f (x i) + e i) pHat) ∧
      ∀ (pHat : P.carrier),
        IsWlsMinimizer P (weightFn v) x (fun i ↦ f (x i) + e i) pHat →
        subdomainL2Norm (f - pHat.1) Set.univ (uniformMeasure (-1) 1) ≤
          subdomainL2Norm (f - (P.bestApprox hf).1) Set.univ (uniformMeasure (-1) 1) +
            (16 * (n : ℝ) / Real.sqrt ε) *
              (subdomainL2Norm (f - (P.bestApprox hf).1) Set.univ (uniformMeasure (-1) 1) +
                Real.sqrt (∑ i : Fin m, Complex.normSq (e i))) ∧
        subdomainEssSupNorm (f - pHat.1) Set.univ (uniformMeasure (-1) 1) ≤
          subdomainEssSupNorm (f - (P.bestApprox hf).1) Set.univ (uniformMeasure (-1) 1) +
            (16 * (n : ℝ) / Real.sqrt ε) *
              (subdomainL2Norm (f - (P.bestApprox hf).1) Set.univ (uniformMeasure (-1) 1) +
                Real.sqrt (∑ i : Fin m, Complex.normSq (e i)))}
  have hsub : S_rec \ S_uniq ⊆ E_injᶜ ∪ E_posᶜ := by
    intro x ⟨hx_err, hx_not⟩
    by_cases hx1 : x ∈ E_inj
    · by_cases hx2 : x ∈ E_pos
      · exfalso
        apply hx_not
        intro e
        refine ⟨wlsMinimizer_unique_of_injective_samples n hn hm_ge hx1 hx2 _, fun pHat hmin ↦ ?_⟩
        have h2r : 8 * (2 : ℝ) * (n : ℝ) / Real.sqrt ε = 16 * (n : ℝ) / Real.sqrt ε := by
          ring
        simpa only [h2r] using hx_err e pHat hmin
      · exact Or.inr hx2
    · exact Or.inl hx1
  have hsub_null : μProd (S_rec \ S_uniq) = 0 :=
    measure_mono_null hsub (measure_union_null hE_inj_null hE_pos_null)
  have hle_ennreal : μProd S_rec ≤ μProd S_uniq := by
    calc
      μProd S_rec ≤ μProd (S_uniq ∪ (S_rec \ S_uniq)) := measure_mono (fun x hx ↦ by
        by_cases hxu : x ∈ S_uniq
        · exact Or.inl hxu
        · exact Or.inr ⟨hx, hxu⟩)
      _ ≤ μProd S_uniq + μProd (S_rec \ S_uniq) := measure_union_le _ _
      _ = μProd S_uniq := by simp [hsub_null]
  exact hrec.trans (ENNReal.toReal_mono (measure_ne_top μProd S_uniq) hle_ennreal)

/-- **Theorem 3**: Under cost growth `c(x) ≤ C_c (1 - x²)^(-α)` on
`(-1, 1)` (`α ≥ 0`, `C_c ≥ 0`), using the hierarchical sampling measure `\eqref{mu-choice-1}` with
`β = -1 / 2` (`0 ≤ α < 1 / 2`) or `β = α - 1 + δ` (`α ≥ 1 / 2`, `δ > 0`) and
`m = ⌈8 κ_w log(3 n / ε)⌉` samples (`n ≥ log(2) / log(1 + √8)`), there exist constants
`C₁(α, C_c) > 0` and `C₂(α, δ, C_c) > 0` independent of `n, ε` such that:
1. `C_exp ≤ C₁ n log(3 n / ε)` when `0 ≤ α < 1 / 2`, and
   `C_exp ≤ C₂ n^(2(α + δ)) log(3 n / ε)` when `α ≥ 1 / 2`;
2. With probability at least `1 - ε`, for every `e ∈ ℂ^m`, the weighted least-squares estimator
   `pHat ∈ 𝒫` is **unique** (`∃! pHat`) and satisfies
   `‖f - pHat‖_{L²_ϱ(D)} ≤ ‖f - f_n‖_{L²_ϱ(D)} + (16 n / √ε) (‖f - f_n‖_{L²_ϱ(D)} + ‖e‖₂)` and
   `‖f - pHat‖_{L^∞_ϱ(D)} ≤ ‖f - f_n‖_{L^∞_ϱ(D)} + (16 n / √ε) (‖f - f_n‖_{L²_ϱ(D)} + ‖e‖₂)`. -/
theorem first_approach_recovery_and_cost {α δ C_c : ℝ} (hα : 0 ≤ α) (hδ : 0 < δ) (hCc : 0 ≤ C_c) :
    ∃ (C₁ C₂ : ℝ), 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (n : ℕ) (hn : 1 ≤ n),
        Real.log 2 / Real.log (1 + Real.sqrt 8) ≤ (n : ℝ) →
        ∀ {c : ℝ → ℝ}, (∀ y, 0 ≤ c y) →
          (∀ x ∈ Set.Ioo (-1 : ℝ) 1, c x ≤ C_c * (1 - x ^ 2) ^ (-α)) →
          ∀ {f : ℝ → ℂ}, Measurable f → ∀ (hf : MemLp f 2 (uniformMeasure (-1) 1)),
            eLpNorm (f - ((polyApproxSpace n hn).bestApprox hf).1) ⊤
              (uniformMeasure (-1) 1) ≠ ⊤ →
            ∀ {ε : ℝ}, 0 < ε → ε < 1 →
              let P := polyApproxSpace n hn
              let β := firstApproachExponent α δ
              let σ := if β ≤ 0 then 0 else sigmaOpt n
              let Ω : Set ℝ := Set.Ioo (-(1 - σ)) (1 - σ)
              let v : ℝ → ℝ := firstApproachDensity α δ
              let m : ℕ := Nat.ceil (8 * subdomainWeightedChristoffelConst P Ω (weightFn v) *
                Real.log (3 * (P.dim : ℝ) / ε))
              (α < 1 / 2 →
                expectedCost c (samplingMeasure (uniformMeasure (-1) 1) v) m ≤
                  C₁ * (n : ℝ) * Real.log (3 * (n : ℝ) / ε)) ∧
              (1 / 2 ≤ α →
                expectedCost c (samplingMeasure (uniformMeasure (-1) 1) v) m ≤
                  C₂ * (n : ℝ) ^ (2 * (α + δ)) * Real.log (3 * (n : ℝ) / ε)) ∧
              1 - ε ≤
                (Measure.pi (fun _ : Fin m ↦ samplingMeasure (uniformMeasure (-1) 1) v)).real
                  {x : Fin m → ℝ | ∀ (e : Fin m → ℂ),
                    (∃! pHat : P.carrier,
                      IsWlsMinimizer P (weightFn v) x (fun i ↦ f (x i) + e i) pHat) ∧
                    ∀ (pHat : P.carrier),
                      IsWlsMinimizer P (weightFn v) x (fun i ↦ f (x i) + e i) pHat →
                      subdomainL2Norm (f - pHat.1) Set.univ (uniformMeasure (-1) 1) ≤
                        subdomainL2Norm (f - (P.bestApprox hf).1) Set.univ (uniformMeasure (-1) 1) +
                          (16 * (n : ℝ) / Real.sqrt ε) *
                            (subdomainL2Norm (f - (P.bestApprox hf).1) Set.univ
                              (uniformMeasure (-1) 1) +
                              Real.sqrt (∑ i : Fin m, Complex.normSq (e i))) ∧
                      subdomainEssSupNorm (f - pHat.1) Set.univ (uniformMeasure (-1) 1) ≤
                        subdomainEssSupNorm (f - (P.bestApprox hf).1) Set.univ
                          (uniformMeasure (-1) 1) +
                          (16 * (n : ℝ) / Real.sqrt ε) *
                            (subdomainL2Norm (f - (P.bestApprox hf).1) Set.univ
                              (uniformMeasure (-1) 1) +
                              Real.sqrt (∑ i : Fin m, Complex.normSq (e i)))} := by
  let β := firstApproachExponent α δ
  have hβ_gt : -1 < β := by
    dsimp only [β, firstApproachExponent]
    split_ifs
    · norm_num
    · linarith
  let Z : ℝ := ∫ t, jacobiWeightFun β t ∂volume
  have hZ_pos : 0 < Z := integral_jacobiWeightFun_pos hβ_gt
  have hγα_gt : -1 < β - α := by
    dsimp only [β, firstApproachExponent]
    split_ifs <;> linarith
  let I_cost : ℝ := ∫ x, jacobiWeightFun (β - α) x ∂volume
  have hI_nn : 0 ≤ I_cost := integral_nonneg (jacobiWeightFun_nonneg (β - α))
  let M_int : ℝ := (C_c / Z) * I_cost
  have hM_nn : 0 ≤ M_int := mul_nonneg (div_nonneg hCc hZ_pos.le) hI_nn
  let C_κ : ℝ := if β ≤ 0 then 2 * Z / Real.pi
    else Z * (16 / (Real.log 2) ^ 2) ^ β
  have hCκ_pos : 0 < C_κ := by
    dsimp only [C_κ]
    split_ifs
    · exact div_pos (mul_pos zero_lt_two hZ_pos) Real.pi_pos
    · have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      exact mul_pos hZ_pos (Real.rpow_pos_of_pos (by positivity) _)
  let K_pref : ℝ := (8 * C_κ + 1 / Real.log 3) * M_int + 1
  refine ⟨K_pref, K_pref, by positivity, by positivity, ?_⟩
  intro n hn hn_log c hc_nn hc_bound f hf_meas hf hf_ess ε hε0 hε1
  dsimp only
  set σ : ℝ := if β ≤ 0 then 0 else sigmaOpt n
  set Ω : Set ℝ := Set.Ioo (-(1 - σ)) (1 - σ)
  set v : ℝ → ℝ := firstApproachDensity α δ
  set P := polyApproxSpace n hn
  have hv_meas : Measurable v := ((measurable_const.mul (measurable_jacobiWeightFun β)).div_const Z)
  have hv_nn : ∀ y, 0 ≤ v y := fun y ↦
    div_nonneg (mul_nonneg zero_le_two (jacobiWeightFun_nonneg β y)) hZ_pos.le
  have hv_int : ∫ y, v y ∂uniformMeasure (-1) 1 = 1 := by
    rw [integral_uniformMeasure_real_eq_half_setIntegral_Ioo]
    have hset : ∫ x in Set.Ioo (-1 : ℝ) 1, v x = 2 := by
      have heq : Set.EqOn v (fun x ↦ (2 / Z) * jacobiWeightFun β x) (Set.Ioo (-1 : ℝ) 1) := by
        intro x _; simp [v, firstApproachDensity, Z]; ring
      rw [setIntegral_congr_fun measurableSet_Ioo heq, integral_const_mul,
        ← MeasureTheory.integral_indicator measurableSet_Ioo]
      have hind : (Set.Ioo (-1 : ℝ) 1).indicator (jacobiWeightFun β) = jacobiWeightFun β := by
        ext x; by_cases hx : x ∈ Set.Ioo (-1 : ℝ) 1 <;> simp [jacobiWeightFun, hx]
      rw [hind]
      change (2 / Z) * Z = 2
      field_simp [hZ_pos.ne']
    rw [hset]
    norm_num
  have hv_pos_Ioo : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < v x := by
    intro x hx
    simp only [v, firstApproachDensity, jacobiWeightFun, Set.indicator_of_mem hx]
    exact div_pos (mul_pos zero_lt_two (Real.rpow_pos_of_pos (by nlinarith [hx.1, hx.2]) _)) hZ_pos
  have hσ0 : 0 ≤ σ := by
    dsimp only [σ]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (sq_nonneg _) (by norm_num)
  have hσ_ub : σ ≤ ((2 : ℝ) ^ ((n : ℝ)⁻¹) - 1) ^ 2 / 16 := by
    dsimp only [σ]
    split_ifs
    · exact div_nonneg (sq_nonneg _) (by norm_num)
    · exact le_rfl
  obtain ⟨hσ_half, _⟩ :=
    sigma_le_half_of_le_rpow_sub_sq hn (by norm_num : (1 : ℝ) < 2) hn_log hσ0 hσ_ub
  have hσ1 : σ < 1 := by linarith
  have hΩ_sub : Ω ⊆ Set.Ioo (-1 : ℝ) 1 := fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hv_pos_Ω : ∀ᵐ y ∂((uniformMeasure (-1) 1).restrict Ω), 0 < v y := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Filter.Eventually.of_forall fun y hy ↦ hv_pos_Ioo y (hΩ_sub hy)
  have hκw_bound : ∀ y ∈ Ω, weightFn v y * subdomainChristoffelFun P Ω y ≤
      C_κ * (n : ℝ) ^ (2 * (1 + β)) := by
    intro y hy
    have hy_Ioo : y ∈ Set.Ioo (-1 : ℝ) 1 := hΩ_sub hy
    have h1y : 0 < 1 - y ^ 2 := by nlinarith [hy_Ioo.1, hy_Ioo.2]
    have hw_eq : weightFn v y = (Z / 2) * (1 - y ^ 2) ^ (-β) := by
      rw [weightFn_def]
      simp only [v, firstApproachDensity, jacobiWeightFun, Set.indicator_of_mem hy_Ioo, Z]
      rw [Real.rpow_neg h1y.le]
      field_simp [hZ_pos.ne']
      ring
    by_cases hβ0 : β ≤ 0
    · have hσ_eq : σ = 0 := by simp [σ, hβ0]
      have hΩ_eq : Ω = Set.Ioo (-1 : ℝ) 1 := by simp [Ω, hσ_eq]
      have hK_eq : subdomainChristoffelFun P Ω y = christoffelFun P y := by
        have hrest_eq : (uniformMeasure (-1) 1).restrict Ω = uniformMeasure (-1) 1 := by
          rw [hΩ_eq, uniformMeasure_eq_smul, Measure.restrict_smul,
            Measure.restrict_restrict measurableSet_Ioo,
            Set.inter_eq_left.mpr Set.Ioo_subset_Ioc_self,
            MeasureTheory.Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        have hnorm_eq : ∀ p : P.carrier, ‖P.toSubdomainLp Ω p‖ = ‖P.toLp p‖ := by
          intro p
          rw [P.norm_toSubdomainLp Ω p, subdomainL2Norm_def, hrest_eq]
          have huniv := subdomainL2Norm_univ_eq_norm_toLp (P.memLp_two p.1 p.2)
          rwa [subdomainL2Norm_def, Measure.restrict_univ] at huniv
        rw [subdomainChristoffelFun_def, christoffelFun_def]
        simp_rw [hnorm_eq]
      have hCκ_eq : C_κ = 2 * Z / Real.pi := by simp [C_κ, hβ0]
      have hZ_half_le : Z / 2 ≤ 2 * Z / Real.pi := by
        have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
        rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
        nlinarith
      rw [hw_eq, hK_eq, hCκ_eq]
      rcases le_or_gt ((1 - y ^ 2) ^ (1 / 2 : ℝ)) ((n : ℝ)⁻¹) with hsmall | hlarge
      · have hK_sq := christoffelFun_polyApproxSpace_le_sq n hn (Set.Ioo_subset_Icc_self hy_Ioo)
        have h1y_rpow : (1 - y ^ 2) ^ (-β) ≤ (n : ℝ) ^ (2 * β) := by
          have hdecomp : (1 - y ^ 2) ^ (-β) = ((1 - y ^ 2) ^ (1 / 2 : ℝ)) ^ (-2 * β) := by
            rw [← Real.rpow_mul h1y.le]
            ring_nf
          rw [hdecomp]
          calc ((1 - y ^ 2) ^ (1 / 2 : ℝ)) ^ (-2 * β)
              ≤ ((n : ℝ)⁻¹) ^ (-2 * β) :=
                Real.rpow_le_rpow (Real.rpow_nonneg h1y.le _) hsmall (by linarith)
            _ = (n : ℝ) ^ (-(-2 * β)) := by
                rw [Real.inv_rpow (Nat.cast_nonneg n), ← Real.rpow_neg (Nat.cast_nonneg n)]
            _ = (n : ℝ) ^ (2 * β) := by ring_nf
        have hn_exp : (n : ℝ) ^ (2 * β) * (n : ℝ) ^ 2 = (n : ℝ) ^ (2 * (1 + β)) := by
          rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add (Nat.cast_pos.mpr hn)]
          push_cast; ring_nf
        have hpref : (Z / 2) * (1 - y ^ 2) ^ (-β) ≤ (2 * Z / Real.pi) * (n : ℝ) ^ (2 * β) :=
          mul_le_mul hZ_half_le h1y_rpow (Real.rpow_nonneg h1y.le _) (by positivity)
        calc (Z / 2) * (1 - y ^ 2) ^ (-β) * christoffelFun P y
            ≤ (2 * Z / Real.pi) * (n : ℝ) ^ (2 * β) * (n : ℝ) ^ 2 :=
              mul_le_mul hpref hK_sq (christoffelFun_nonneg P y) (by positivity)
          _ = (2 * Z / Real.pi) * (n : ℝ) ^ (2 * (1 + β)) := by
              rw [mul_assoc, hn_exp]
      · have hK_env := christoffelFun_polyApproxSpace_le_envelope n hn hy_Ioo
        have h1y_rpow : (1 - y ^ 2) ^ (-β - 1 / 2) ≤ (n : ℝ) ^ (1 + 2 * β) := by
          have hexp_nn : 0 ≤ 1 + 2 * β := by
            dsimp only [β, firstApproachExponent]
            split_ifs <;> linarith
          have hdecomp : (1 - y ^ 2) ^ (-β - 1 / 2) =
              ((1 - y ^ 2) ^ (1 / 2 : ℝ)) ^ (-(1 + 2 * β)) := by
            rw [← Real.rpow_mul h1y.le]
            ring_nf
          rw [hdecomp, Real.rpow_neg (Real.rpow_nonneg h1y.le _),
            ← Real.inv_rpow (Real.rpow_nonneg h1y.le _)]
          have hinv_le : ((1 - y ^ 2) ^ (1 / 2 : ℝ))⁻¹ ≤ (n : ℝ) := by
            have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
            rw [inv_le_comm₀ (Real.rpow_pos_of_pos h1y _) hn_pos]
            exact hlarge.le
          exact Real.rpow_le_rpow (inv_nonneg.mpr (Real.rpow_nonneg h1y.le _)) hinv_le hexp_nn
        have hn_exp : (n : ℝ) * (n : ℝ) ^ (1 + 2 * β) = (n : ℝ) ^ (2 * (1 + β)) := by
          have h1 : (n : ℝ) * (n : ℝ) ^ (1 + 2 * β) =
              (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 + 2 * β) := by
            rw [Real.rpow_one]
          rw [h1, ← Real.rpow_add (Nat.cast_pos.mpr hn), show 1 + (1 + 2 * β) = 2 * (1 + β) by ring]
        have hstep1 : (Z / 2) * (1 - y ^ 2) ^ (-β) * christoffelFun P y ≤
            (2 * Z / Real.pi) * (n : ℝ) * (1 - y ^ 2) ^ (-β - 1 / 2) := by
          have hmul := mul_le_mul_of_nonneg_left hK_env
            (by positivity : 0 ≤ (Z / 2) * (1 - y ^ 2) ^ (-β))
          have hprod : (1 - y ^ 2) ^ (-β) * (1 - y ^ 2) ^ (-(1 / 2 : ℝ)) =
              (1 - y ^ 2) ^ (-β - 1 / 2) := by
            rw [← Real.rpow_add h1y, ← sub_eq_add_neg]
          have hrew : (Z / 2) * (1 - y ^ 2) ^ (-β) *
              (4 * (n : ℝ) / (Real.pi * (1 - y ^ 2) ^ (1 / 2 : ℝ))) =
              (2 * Z / Real.pi) * (n : ℝ) * (1 - y ^ 2) ^ (-β - 1 / 2) := by
            have hcancel : (1 - y ^ 2) ^ (1 / 2 : ℝ) * (1 - y ^ 2) ^ (-(1 / 2 : ℝ)) = 1 := by
              rw [← Real.rpow_add h1y]
              norm_num
            rw [← hprod]
            field_simp [Real.pi_pos.ne', (Real.rpow_pos_of_pos h1y (1 / 2 : ℝ)).ne']
            rw [mul_assoc (2 ^ 2 : ℝ), hcancel]
            norm_num
          exact hmul.trans_eq hrew
        have hstep2 : (2 * Z / Real.pi) * (n : ℝ) * (1 - y ^ 2) ^ (-β - 1 / 2) ≤
            (2 * Z / Real.pi) * (n : ℝ) ^ (2 * (1 + β)) := by
          have hmul := mul_le_mul_of_nonneg_left h1y_rpow
            (by positivity : 0 ≤ (2 * Z / Real.pi) * (n : ℝ))
          rw [mul_assoc ((2 * Z / Real.pi) : ℝ) (n : ℝ) ((n : ℝ) ^ (1 + 2 * β)), hn_exp] at hmul
          exact hmul
        exact hstep1.trans hstep2
    · push Not at hβ0
      have hσ_eq : σ = sigmaOpt n := by simp [σ, not_le.mpr hβ0]
      have hCκ_eq : C_κ = Z * (16 / (Real.log 2) ^ 2) ^ β := by simp [C_κ, not_le.mpr hβ0]
      have ha : 0 < 1 - σ := by linarith
      have hσ_pos : 0 < σ := by
        rw [hσ_eq]
        exact lt_of_lt_of_le (by positivity) (sigmaOpt_lower_bound hn)
      have hy_dil : y / (1 - σ) ∈ Set.Icc (-1 : ℝ) 1 := by
        rw [Set.mem_Icc, le_div_iff₀ ha, div_le_iff₀ ha]
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hK_sub : subdomainChristoffelFun P Ω y ≤ (n : ℝ) ^ 2 / (1 - σ) := by
        calc subdomainChristoffelFun P Ω y
            ≤ (1 - σ)⁻¹ * christoffelFun P (y / (1 - σ)) :=
              subdomainChristoffelFun_polyApproxSpace_Ioo_le n hn hσ0 hσ1 y
          _ ≤ (1 - σ)⁻¹ * (n : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left (christoffelFun_polyApproxSpace_le_sq n hn hy_dil)
                (inv_nonneg.mpr ha.le)
          _ = (n : ℝ) ^ 2 / (1 - σ) := by ring
      have h1y_ge : σ ≤ 1 - y ^ 2 := by
        have hysq : y ^ 2 ≤ (1 - σ) ^ 2 := by nlinarith [hy.1, hy.2]
        nlinarith
      have hpow_y : (1 - y ^ 2) ^ (-β) ≤ σ ^ (-β) := by
        rw [Real.rpow_neg h1y.le, Real.rpow_neg hσ_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hσ_pos _)
          (Real.rpow_le_rpow hσ_pos.le h1y_ge hβ0.le)
      have hσ_lb : (Real.log 2) ^ 2 / (16 * (n : ℝ) ^ 2) ≤ σ := by
        rw [hσ_eq]; exact sigmaOpt_lower_bound hn
      have hpow_σ : σ ^ (-β) ≤ (16 / (Real.log 2) ^ 2) ^ β * (n : ℝ) ^ (2 * β) := by
        have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        rw [Real.rpow_neg hσ_pos.le, ← Real.inv_rpow hσ_pos.le]
        have hinv_le : σ⁻¹ ≤ (16 / (Real.log 2) ^ 2) * (n : ℝ) ^ 2 := by
          rw [inv_le_iff_one_le_mul₀ hσ_pos]
          have hmul := mul_le_mul_of_nonneg_left hσ_lb
            (by positivity : 0 ≤ (16 / (Real.log 2) ^ 2) * (n : ℝ) ^ 2)
          have hcancel : (16 / (Real.log 2) ^ 2) * (n : ℝ) ^ 2 *
              ((Real.log 2) ^ 2 / (16 * (n : ℝ) ^ 2)) = 1 := by
            field_simp [hlog_pos.ne', (Nat.cast_pos.mpr hn).ne']
          linarith
        calc (σ⁻¹) ^ β ≤ ((16 / (Real.log 2) ^ 2) * (n : ℝ) ^ 2) ^ β :=
              Real.rpow_le_rpow (inv_nonneg.mpr hσ_pos.le) hinv_le hβ0.le
          _ = (16 / (Real.log 2) ^ 2) ^ β * ((n : ℝ) ^ 2) ^ β :=
              Real.mul_rpow (by positivity) (sq_nonneg _)
          _ = (16 / (Real.log 2) ^ 2) ^ β * (n : ℝ) ^ (2 * β) := by
              rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg n)]
              push_cast; ring_nf
      rw [hw_eq, hCκ_eq]
      have hden_ge : 1 ≤ 2 * (1 - σ) := by linarith
      have hn_exp : (n : ℝ) ^ 2 * (n : ℝ) ^ (2 * β) = (n : ℝ) ^ (2 * (1 + β)) := by
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add (Nat.cast_pos.mpr hn)]
        push_cast; ring_nf
      have hK_sub_nn : 0 ≤ subdomainChristoffelFun P Ω y := by
        rw [subdomainChristoffelFun_def]
        exact Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact Complex.normSq_nonneg _)
      calc (Z / 2) * (1 - y ^ 2) ^ (-β) * subdomainChristoffelFun P Ω y
          ≤ (Z / 2) * σ ^ (-β) * ((n : ℝ) ^ 2 / (1 - σ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow_y (by positivity)) hK_sub
              hK_sub_nn (by positivity)
        _ = (Z / (2 * (1 - σ))) * ((n : ℝ) ^ 2 * σ ^ (-β)) := by
            field_simp [ha.ne']
        _ ≤ Z * ((n : ℝ) ^ 2 * ((16 / (Real.log 2) ^ 2) ^ β * (n : ℝ) ^ (2 * β))) := by
            refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left hpow_σ (sq_nonneg _))
              (by positivity) hZ_pos.le
            exact div_le_self hZ_pos.le hden_ge
        _ = Z * (16 / (Real.log 2) ^ 2) ^ β * (n : ℝ) ^ (2 * (1 + β)) := by
            rw [← hn_exp]; ring
  have hae_bound : ∀ᵐ y ∂((uniformMeasure (-1) 1).restrict Ω),
      ENNReal.ofReal (weightFn v y * subdomainChristoffelFun P Ω y) ≤
        ENNReal.ofReal (C_κ * (n : ℝ) ^ (2 * (1 + β))) := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Filter.Eventually.of_forall fun y hy ↦ ENNReal.ofReal_le_ofReal (hκw_bound y hy)
  have hκw_fin : essSup (fun y ↦ ENNReal.ofReal (weightFn v y * subdomainChristoffelFun P Ω y))
      ((uniformMeasure (-1) 1).restrict Ω) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C_κ * (n : ℝ) ^ (2 * (1 + β))))
      (essSup_le_of_ae_le _ hae_bound)
  have hκw_le : subdomainWeightedChristoffelConst P Ω (weightFn v) ≤
      C_κ * (n : ℝ) ^ (2 * (1 + β)) := by
    rw [subdomainWeightedChristoffelConst_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (essSup_le_of_ae_le _ hae_bound)).trans_eq (ENNReal.toReal_ofReal (by positivity))
  have hint_cost_le : ∫ x in {x | 0 < v x}, c x / weightFn v x ∂uniformMeasure (-1) 1 ≤ M_int := by
    rw [← MeasureTheory.integral_indicator (measurableSet_lt measurable_const hv_meas),
      integral_uniformMeasure_real_eq_half_setIntegral_Ioo]
    have hind_eq : ∫ x in Set.Ioo (-1 : ℝ) 1,
        {x | 0 < v x}.indicator (fun x ↦ c x / weightFn v x) x =
        ∫ x in Set.Ioo (-1 : ℝ) 1, c x / weightFn v x :=
      setIntegral_congr_fun measurableSet_Ioo fun x hx ↦
        Set.indicator_of_mem (hv_pos_Ioo x hx) _
    rw [hind_eq]
    have hdom_int : IntegrableOn (fun x : ℝ ↦ (2 * C_c / Z) * jacobiWeightFun (β - α) x)
        (Set.Ioo (-1 : ℝ) 1) volume :=
      (integrable_jacobiWeightFun hγα_gt).integrableOn.const_mul _
    have hpt : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
        c x / weightFn v x ≤ (2 * C_c / Z) * jacobiWeightFun (β - α) x := by
      intro x hx
      have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      rw [weightFn_def, div_inv_eq_mul]
      simp only [v, firstApproachDensity, jacobiWeightFun, Set.indicator_of_mem hx, Z]
      calc c x * (2 * (1 - x ^ 2) ^ β / Z)
          ≤ (C_c * (1 - x ^ 2) ^ (-α)) * (2 * (1 - x ^ 2) ^ β / Z) :=
            mul_le_mul_of_nonneg_right (hc_bound x hx) (by positivity)
        _ = (2 * C_c / Z) * ((1 - x ^ 2) ^ β * (1 - x ^ 2) ^ (-α)) := by ring
        _ = (2 * C_c / Z) * (1 - x ^ 2) ^ (β - α) := by
            rw [← Real.rpow_add h1x, ← sub_eq_add_neg]
    have hset_le : ∫ x in Set.Ioo (-1 : ℝ) 1, c x / weightFn v x ≤
        (2 * C_c / Z) * I_cost := by
      by_cases hint_c : IntegrableOn (fun x : ℝ ↦ c x / weightFn v x) (Set.Ioo (-1 : ℝ) 1) volume
      · calc ∫ x in Set.Ioo (-1 : ℝ) 1, c x / weightFn v x
            ≤ ∫ x in Set.Ioo (-1 : ℝ) 1, (2 * C_c / Z) * jacobiWeightFun (β - α) x :=
              setIntegral_mono_on hint_c hdom_int measurableSet_Ioo hpt
          _ ≤ (2 * C_c / Z) * I_cost := by
              rw [integral_const_mul]
              exact mul_le_mul_of_nonneg_left
                (setIntegral_le_integral (integrable_jacobiWeightFun hγα_gt)
                  (Filter.Eventually.of_forall (jacobiWeightFun_nonneg (β - α))))
                (by positivity)
      · rw [integral_undef hint_c]
        exact mul_nonneg (by positivity) hI_nn
    linarith [show (1 / 2 : ℝ) * ((2 * C_c / Z) * I_cost) = M_int by simp [M_int]; ring]
  obtain ⟨hrec, hcost⟩ := main_example_recovery_and_cost n hn (by norm_num : (1 : ℝ) < 2)
    hn_log hσ0 hσ_ub hv_meas hv_nn hv_int hv_pos_Ω hc_nn hκw_fin hf_meas hf hf_ess hε0 hε1
  have hlog_ge : Real.log 3 ≤ Real.log (3 * (P.dim : ℝ) / ε) := by
    have hn_ge1 : (1 : ℝ) ≤ (P.dim : ℝ) := Nat.one_le_cast.mpr P.one_le_dim
    refine Real.log_le_log (by norm_num) ?_
    rw [le_div_iff₀ hε0]
    nlinarith
  have hcost_master :
      expectedCost c (samplingMeasure (uniformMeasure (-1) 1) v)
        (Nat.ceil (8 * subdomainWeightedChristoffelConst P Ω (weightFn v) *
          Real.log (3 * (P.dim : ℝ) / ε))) ≤
      K_pref * (n : ℝ) ^ (2 * (1 + β)) * Real.log (3 * (n : ℝ) / ε) := by
    have hdim_eq : (P.dim : ℝ) = (n : ℝ) := by exact_mod_cast polyApproxSpace_dim n hn
    have hlog_pos : 0 < Real.log (3 * (n : ℝ) / ε) := by
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      refine Real.log_pos ?_; rw [one_lt_div hε0]; linarith
    have hone_le_n_pow : 1 ≤ (n : ℝ) ^ (2 * (1 + β)) := by
      have hexp_nn : 0 ≤ 2 * (1 + β) := by
        dsimp only [β, firstApproachExponent]
        split_ifs
        · norm_num
        · have hαδ : 0 ≤ α + δ := add_nonneg hα hδ.le
          linarith
      exact Real.one_le_rpow (Nat.one_le_cast.mpr hn) hexp_nn
    have hbracket : 8 * subdomainWeightedChristoffelConst P Ω (weightFn v) *
        Real.log (3 * (P.dim : ℝ) / ε) + 1 ≤
        (8 * C_κ + 1 / Real.log 3) * (n : ℝ) ^ (2 * (1 + β)) * Real.log (3 * (n : ℝ) / ε) := by
      rw [hdim_eq] at hlog_ge ⊢
      have h1 : 8 * subdomainWeightedChristoffelConst P Ω (weightFn v) *
          Real.log (3 * (n : ℝ) / ε) ≤
          8 * C_κ * (n : ℝ) ^ (2 * (1 + β)) * Real.log (3 * (n : ℝ) / ε) := by
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hκw_le (by norm_num : (0 : ℝ) ≤ 8)) hlog_pos.le
        linarith [show 8 * (C_κ * (n : ℝ) ^ (2 * (1 + β))) * Real.log (3 * (n : ℝ) / ε) =
          8 * C_κ * (n : ℝ) ^ (2 * (1 + β)) * Real.log (3 * (n : ℝ) / ε) by ring]
      have h2 : 1 ≤ (1 / Real.log 3) * (n : ℝ) ^ (2 * (1 + β)) * Real.log (3 * (n : ℝ) / ε) := by
        have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
        have hprod : 1 ≤ (1 / Real.log 3) * Real.log (3 * (n : ℝ) / ε) := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hlog3_pos]
          linarith
        nlinarith [mul_nonneg (inv_nonneg.mpr hlog3_pos.le) hlog_pos.le]
      linarith [show (8 * C_κ + 1 / Real.log 3) * (n : ℝ) ^ (2 * (1 + β)) *
        Real.log (3 * (n : ℝ) / ε) =
        8 * C_κ * (n : ℝ) ^ (2 * (1 + β)) * Real.log (3 * (n : ℝ) / ε) +
        (1 / Real.log 3) * (n : ℝ) ^ (2 * (1 + β)) * Real.log (3 * (n : ℝ) / ε) by ring]
    calc expectedCost c (samplingMeasure (uniformMeasure (-1) 1) v) _
        ≤ (8 * subdomainWeightedChristoffelConst P Ω (weightFn v) *
            Real.log (3 * (P.dim : ℝ) / ε) + 1) *
            ∫ x in {x | 0 < v x}, c x / weightFn v x ∂uniformMeasure (-1) 1 := hcost
      _ ≤ ((8 * C_κ + 1 / Real.log 3) * (n : ℝ) ^ (2 * (1 + β)) *
            Real.log (3 * (n : ℝ) / ε)) * M_int :=
          mul_le_mul hbracket hint_cost_le
            (setIntegral_nonneg (measurableSet_lt measurable_const hv_meas) fun x _ ↦
              div_nonneg (hc_nn x) (weightFn_nonneg hv_nn x))
            (by positivity)
      _ ≤ K_pref * (n : ℝ) ^ (2 * (1 + β)) * Real.log (3 * (n : ℝ) / ε) := by
          have hcoef : (8 * C_κ + 1 / Real.log 3) * M_int ≤ K_pref := by
            simp [K_pref]
          have hpos : 0 ≤ (n : ℝ) ^ (2 * (1 + β)) * Real.log (3 * (n : ℝ) / ε) :=
            mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) hlog_pos.le
          have hmul := mul_le_mul_of_nonneg_right hcoef hpos
          linarith [show ((8 * C_κ + 1 / Real.log 3) * M_int) *
            ((n : ℝ) ^ (2 * (1 + β)) * Real.log (3 * (n : ℝ) / ε)) =
            ((8 * C_κ + 1 / Real.log 3) * (n : ℝ) ^ (2 * (1 + β)) *
              Real.log (3 * (n : ℝ) / ε)) * M_int by ring,
            show K_pref * ((n : ℝ) ^ (2 * (1 + β)) * Real.log (3 * (n : ℝ) / ε)) =
              K_pref * (n : ℝ) ^ (2 * (1 + β)) * Real.log (3 * (n : ℝ) / ε) by ring]
  refine ⟨fun hα_lt ↦ ?_, fun hα_ge ↦ ?_, ?_⟩
  · have hβ_eq : β = -(1 / 2 : ℝ) :=
      ite_eq_left_iff.mpr fun h ↦ (h hα_lt).elim
    have hexp_eq : (n : ℝ) ^ (2 * (1 + β)) = (n : ℝ) := by
      rw [hβ_eq, show 2 * (1 + -(1 / 2 : ℝ)) = (1 : ℝ) by norm_num, Real.rpow_one]
    rwa [hexp_eq] at hcost_master
  · have hβ_eq : β = α - 1 + δ :=
      ite_eq_right_iff.mpr fun h ↦ ((not_lt.mpr hα_ge) h).elim
    have hexp_eq : 2 * (1 + β) = 2 * (α + δ) := by rw [hβ_eq]; ring
    rwa [hexp_eq] at hcost_master
  · exact poly_recovery_and_uniqueness_prob n hn hσ0 hσ1 hv_meas hv_nn hv_int hv_pos_Ω hκw_fin
      hf hlog_ge hrec

end TheoremThree

end Papers.arxiv_2502_10613
