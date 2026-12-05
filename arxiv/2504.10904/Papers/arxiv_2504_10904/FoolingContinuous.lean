module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Penghui Yao, Mingnan Zhao, "A Pseudorandom
   Generator for Functions of Low-Degree Polynomial Threshold Functions", arXiv:2504.10904,
   https://arxiv.org/abs/2504.10904. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_10904.FoolingMollifier
public import Papers.arxiv_2504_10904.DerivativeRatioBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Continuous Bounded-Independence Fooling Theorem (`lem:hybrid`, `thm:cont`)

Formalizes Section 3 of `arXiv:2504.10904` (`fool.tex:1-745`) and the informal continuous fooling
theorem (`intro.tex:157-160`):

* `normalizedSumMeasure`: the distribution of `Y = L⁻¹/² ∑_{j=1}^L Y_j` for independent vectors
  `Y_j ~ μs j`.
* `normalizedSumMeasure_stdGaussPi`: Gaussian stability under normalized independent sums.
* **Lemma 3.3** (`lem_hybrid`, `fool.tex:481-505`): single hybrid step for
  `F(x + √λ ·) G(x + √λ ·)`.
* **Theorem 3.1** (`thm_cont`, `fool.tex:2-21`): `L`-step normalized sum of `2dR`-wise independent
  standard Gaussian vectors fools every function of `k` degree-`≤ d` PTFs to within
  `43008 ε k d³ + 32 k d L · 2^{-R/4}`.
* **Informal Theorem 3.1** (`thm_cont_informal`, `intro.tex:157-160`).
-/

public section

open MeasureTheory ProbabilityTheory MvPolynomial Finset Real Set Filter Topology
open scoped BigOperators ENNReal NNReal Nat

namespace Papers.arxiv_2504_10904

/-! ### 1. Normalized Sum Measures and Standard Gaussian Stability -/

/-- Normalized coordinatewise sum map `ys ↦ L⁻¹/² ∑_{j : Fin L} ys j`. -/
@[expose] noncomputable def normSumMap (L n : ℕ) (ys : Fin L → Fin n → ℝ) : Fin n → ℝ :=
  fun r ↦ (Real.sqrt (L : ℝ))⁻¹ * ∑ j : Fin L, ys j r

/-- Coordinate evaluation of `normSumMap L n ys`. -/
theorem normSumMap_apply (L n : ℕ) (ys : Fin L → Fin n → ℝ) (r : Fin n) :
    normSumMap L n ys r = (Real.sqrt (L : ℝ))⁻¹ * ∑ j : Fin L, ys j r := rfl

theorem measurable_normSumMap (L n : ℕ) : Measurable (normSumMap L n) := by
  unfold normSumMap
  refine measurable_pi_iff.mpr fun r ↦ measurable_const.mul ?_
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  exact (measurable_pi_apply r).comp (measurable_pi_apply j)

/-- Distribution of the normalized independent sum `Y = L⁻¹/² ∑_{j=1}^L Y_j` with `Y_j ~ μs j`. -/
@[expose] noncomputable def normalizedSumMeasure {n : ℕ} (L : ℕ)
    (μs : Fin L → Measure (Fin n → ℝ)) : Measure (Fin n → ℝ) :=
  (Measure.pi μs).map (normSumMap L n)

/-- Expansion of `normalizedSumMeasure L μs` as a pushforward of `Measure.pi μs`. -/
theorem normalizedSumMeasure_eq_map {n : ℕ} (L : ℕ) (μs : Fin L → Measure (Fin n → ℝ)) :
    normalizedSumMeasure L μs = (Measure.pi μs).map (normSumMap L n) := rfl

instance instIsProbabilityMeasureNormalizedSum {n L : ℕ}
    (μs : Fin L → Measure (Fin n → ℝ)) [∀ j, IsProbabilityMeasure (μs j)] :
    IsProbabilityMeasure (normalizedSumMeasure L μs) := ⟨by
  rw [normalizedSumMeasure, Measure.map_apply (measurable_normSumMap L n) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Product of two `Measure.pi` measures on `Fin n → ℝ` pushes forward via coordinatewise pairing
to `Measure.pi` of pairwise product measures. -/
private theorem prod_pi_map_zip : ∀ (n : ℕ) (ν₁ ν₂ : Fin n → Measure ℝ)
    [∀ r, IsProbabilityMeasure (ν₁ r)] [∀ r, IsProbabilityMeasure (ν₂ r)],
    ((Measure.pi ν₁).prod (Measure.pi ν₂)).map
        (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ fun r : Fin n ↦ (p.1 r, p.2 r)) =
      Measure.pi fun r : Fin n ↦ (ν₁ r).prod (ν₂ r)
  | 0, ν₁, ν₂, _, _ => by
    have : IsProbabilityMeasure (((Measure.pi ν₁).prod (Measure.pi ν₂)).map
        (fun p : (Fin 0 → ℝ) × (Fin 0 → ℝ) ↦ fun r : Fin 0 ↦ (p.1 r, p.2 r))) := ⟨by
      rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    refine Measure.ext fun s _ ↦ ?_
    by_cases hs : (fun r : Fin 0 ↦ r.elim0) ∈ s
    · have huniv : s = Set.univ := by
        ext x; simp only [Set.mem_univ, iff_true]
        have hx : x = fun r : Fin 0 ↦ r.elim0 := funext fun r ↦ r.elim0
        rwa [hx]
      rw [huniv, measure_univ, measure_univ]
    · have hemp : s = ∅ := by
        ext x; simp only [Set.mem_empty_iff_false, iff_false]
        intro hx
        have hxeq : x = fun r : Fin 0 ↦ r.elim0 := funext fun r ↦ r.elim0
        exact hs (hxeq ▸ hx)
      rw [hemp, measure_empty, measure_empty]
  | n + 1, ν₁, ν₂, _, _ => by
    let eR := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    let eP := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ × ℝ) 0
    have hmp1 := measurePreserving_piFinSuccAbove ν₁ 0
    have hmp2 := measurePreserving_piFinSuccAbove ν₂ 0
    have hmpP := measurePreserving_piFinSuccAbove (fun r : Fin (n + 1) ↦ (ν₁ r).prod (ν₂ r)) 0
    let μ₁₀ := ν₁ 0; let μ₁' := Measure.pi fun j : Fin n ↦ ν₁ (Fin.succAbove 0 j)
    let μ₂₀ := ν₂ 0; let μ₂' := Measure.pi fun j : Fin n ↦ ν₂ (Fin.succAbove 0 j)
    -- Shuffle `((a, f), (b, g)) ↦ ((a, b), (f, g))` preserves product measures.
    let shuf : (ℝ × (Fin n → ℝ)) × (ℝ × (Fin n → ℝ)) →
        (ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) :=
      fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))
    have hshuf_meas : Measurable shuf := by fun_prop
    have hshuf_map : ((μ₁₀.prod μ₁').prod (μ₂₀.prod μ₂')).map shuf =
        (μ₁₀.prod μ₂₀).prod (μ₁'.prod μ₂') := by
      refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
      rw [Measure.map_apply hshuf_meas (hs.prod ht)]
      have hpre : shuf ⁻¹' (s ×ˢ t) =
          (fun q : (ℝ × (Fin n → ℝ)) × (ℝ × (Fin n → ℝ)) ↦ (q.1.1, q.2.1)) ⁻¹' s ∩
          (fun q : (ℝ × (Fin n → ℝ)) × (ℝ × (Fin n → ℝ)) ↦ (q.1.2, q.2.2)) ⁻¹' t := by
        ext q; simp [shuf]
      -- Compute directly via `Measure.prod_apply` (Tonelli)!
      rw [Measure.prod_apply (hshuf_meas (hs.prod ht))]
      have hslice : ∀ x : ℝ × (Fin n → ℝ),
          (μ₂₀.prod μ₂') (Prod.mk x ⁻¹' (shuf ⁻¹' (s ×ˢ t))) =
            μ₂₀ (Prod.mk x.1 ⁻¹' s) * μ₂' (Prod.mk x.2 ⁻¹' t) := fun x ↦ by
        have heq : Prod.mk x ⁻¹' (shuf ⁻¹' (s ×ˢ t)) =
            (Prod.mk x.1 ⁻¹' s) ×ˢ (Prod.mk x.2 ⁻¹' t) := by
          ext ⟨b, g⟩; simp [shuf]
        rw [heq, Measure.prod_prod]
      simp_rw [hslice]
      rw [lintegral_prod _ (by
        have hm1 : Measurable (fun a : ℝ ↦ μ₂₀ (Prod.mk a ⁻¹' s)) :=
          measurable_measure_prodMk_left hs
        have hm2 : Measurable (fun f : Fin n → ℝ ↦ μ₂' (Prod.mk f ⁻¹' t)) :=
          measurable_measure_prodMk_left ht
        exact ((hm1.comp measurable_fst).mul (hm2.comp measurable_snd)).aemeasurable)]
      simp_rw [lintegral_const_mul _ (measurable_measure_prodMk_left ht)]
      rw [lintegral_mul_const _ (measurable_measure_prodMk_left hs)]
      congr 1
      · rw [Measure.prod_apply hs]
      · rw [Measure.prod_apply ht]
    -- Now compose `eR.prodCongr eR`, `shuf`, `id × zip_n`, and `eP.symm`!
    have hzip_meas : Measurable (fun p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) ↦
        fun r : Fin (n + 1) ↦ (p.1 r, p.2 r)) :=
      measurable_pi_iff.mpr fun r ↦
        ((measurable_pi_apply r).comp measurable_fst).prodMk
          ((measurable_pi_apply r).comp measurable_snd)
    have hzip_n_meas : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        fun r : Fin n ↦ (p.1 r, p.2 r)) :=
      measurable_pi_iff.mpr fun r ↦
        ((measurable_pi_apply r).comp measurable_fst).prodMk
          ((measurable_pi_apply r).comp measurable_snd)
    have hcomp_eq : (fun p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) ↦
          fun r : Fin (n + 1) ↦ (p.1 r, p.2 r)) =
        eP.symm ∘ (Prod.map id (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
          fun r : Fin n ↦ (p.1 r, p.2 r))) ∘ shuf ∘ (Prod.map eR eR) := by
      funext ⟨f, g⟩; funext r
      refine Fin.cases ?_ ?_ r
      · simp [eP, eR, shuf]
      · intro j; simp [eP, eR, shuf, Fin.tail]
    rw [hcomp_eq,
      ← Measure.map_map eP.symm.measurable (measurable_id.prodMap hzip_n_meas |>.comp
        (hshuf_meas.comp (eR.measurable.prodMap eR.measurable))),
      ← Measure.map_map (measurable_id.prodMap hzip_n_meas)
        (hshuf_meas.comp (eR.measurable.prodMap eR.measurable)),
      ← Measure.map_map hshuf_meas (eR.measurable.prodMap eR.measurable),
      ← Measure.map_prod_map _ _ eR.measurable eR.measurable,
      hmp1.map_eq, hmp2.map_eq, hshuf_map,
      ← Measure.map_prod_map _ _ measurable_id hzip_n_meas, Measure.map_id,
      prod_pi_map_zip n (fun j ↦ ν₁ (Fin.succAbove 0 j)) (fun j ↦ ν₂ (Fin.succAbove 0 j))]
    exact (hmpP.symm).map_eq

/-- Sum of `m` independent `𝒩(0, 1)^n` vectors has law `𝒩(0, m)^n`. -/
private theorem sum_stdGaussPi_map : ∀ (m n : ℕ),
    (Measure.pi fun _ : Fin m ↦ stdGaussPi n).map
        (fun ys : Fin m → Fin n → ℝ ↦ fun r : Fin n ↦ ∑ j : Fin m, ys j r) =
      Measure.pi fun _ : Fin n ↦ gaussianReal 0 (m : ℝ≥0)
  | 0, n => by
    have : IsProbabilityMeasure ((Measure.pi fun _ : Fin 0 ↦ stdGaussPi n).map
        (fun ys : Fin 0 → Fin n → ℝ ↦ fun r : Fin n ↦ ∑ j : Fin 0, ys j r)) := ⟨by
      rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hdirac : (Measure.pi fun _ : Fin n ↦ gaussianReal 0 (0 : ℝ≥0)) = Measure.dirac 0 := by
      simp_rw [gaussianReal_zero_var]
      refine Measure.pi_eq fun s hs ↦ ?_
      rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
      by_cases h0 : (0 : Fin n → ℝ) ∈ Set.univ.pi s
      · rw [Set.indicator_of_mem h0]
        exact (Finset.prod_eq_one fun i _ ↦ by
          rw [Measure.dirac_apply' _ (hs i),
            Set.indicator_of_mem (show (0 : ℝ) ∈ s i from h0 i (Set.mem_univ i)),
            Pi.one_apply]).symm
      · rw [Set.indicator_of_notMem h0]
        simp only [Set.mem_univ_pi, not_forall] at h0
        obtain ⟨i, hi⟩ := h0
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (by
          rw [Measure.dirac_apply' _ (hs i),
            Set.indicator_of_notMem (show (0 : ℝ) ∉ s i from hi)])).symm
    rw [Nat.cast_zero, hdirac]
    have hconst : (fun ys : Fin 0 → Fin n → ℝ ↦ fun r : Fin n ↦ ∑ j : Fin 0, ys j r) =
        fun _ ↦ (0 : Fin n → ℝ) := by ext ys r; simp
    rw [hconst, Measure.map_const, measure_univ, one_smul]
  | m + 1, n => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Fin n → ℝ) 0
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ stdGaussPi n) 0
    let sumM : (Fin m → Fin n → ℝ) → (Fin n → ℝ) := fun ys r ↦ ∑ j : Fin m, ys j r
    have hsumM_meas : Measurable sumM :=
      measurable_pi_iff.mpr fun r ↦ Finset.measurable_sum _ fun j _ ↦
        (measurable_pi_apply r).comp (measurable_pi_apply j)
    let addVec : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) := fun p r ↦ p.1 r + p.2 r
    have haddVec_meas : Measurable addVec :=
      measurable_pi_iff.mpr fun r ↦
        ((measurable_pi_apply r).comp measurable_fst).add
          ((measurable_pi_apply r).comp measurable_snd)
    have hcomp : (fun ys : Fin (m + 1) → Fin n → ℝ ↦ fun r : Fin n ↦ ∑ j : Fin (m + 1), ys j r) =
        addVec ∘ (Prod.map id sumM) ∘ e := by
      ext ys r; simp [addVec, sumM, e, Fin.sum_univ_succ, Fin.tail]
    rw [hcomp,
      ← Measure.map_map haddVec_meas ((measurable_id.prodMap hsumM_meas).comp e.measurable),
      ← Measure.map_map (measurable_id.prodMap hsumM_meas) e.measurable,
      hmp.map_eq, ← Measure.map_prod_map _ _ measurable_id hsumM_meas, Measure.map_id,
      sum_stdGaussPi_map m n]
    -- Now push `(stdGaussPi n).prod (Measure.pi fun _ ↦ gaussianReal 0 m)` through `addVec`.
    let zip : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ × ℝ) := fun p r ↦ (p.1 r, p.2 r)
    have hzip_meas : Measurable zip :=
      measurable_pi_iff.mpr fun r ↦
        ((measurable_pi_apply r).comp measurable_fst).prodMk
          ((measurable_pi_apply r).comp measurable_snd)
    have hadd_comp : addVec = (fun w : Fin n → ℝ × ℝ ↦ fun r ↦ (w r).1 + (w r).2) ∘ zip := rfl
    have hcoord_meas : Measurable (fun w : Fin n → ℝ × ℝ ↦ fun r : Fin n ↦ (w r).1 + (w r).2) :=
      measurable_pi_iff.mpr fun r ↦
        (measurable_fst.comp (measurable_pi_apply r)).add
          (measurable_snd.comp (measurable_pi_apply r))
    rw [hadd_comp, ← Measure.map_map hcoord_meas hzip_meas, stdGaussPi_eq_pi,
      prod_pi_map_zip n (fun _ ↦ gaussianReal 0 1) (fun _ ↦ gaussianReal 0 (m : ℝ≥0))]
    have hm_add : Measurable (fun q : ℝ × ℝ ↦ q.1 + q.2) := measurable_fst.add measurable_snd
    have : ∀ _ : Fin n, IsProbabilityMeasure
        (((gaussianReal 0 1).prod (gaussianReal 0 (m : ℝ≥0))).map
          (fun q : ℝ × ℝ ↦ q.1 + q.2)) := fun _ ↦ ⟨by
      rw [Measure.map_apply hm_add MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hpi_map := Measure.pi_map_pi (μ := fun _ : Fin n ↦
        (gaussianReal 0 1).prod (gaussianReal 0 (m : ℝ≥0)))
      (f := fun _ : Fin n ↦ fun q : ℝ × ℝ ↦ q.1 + q.2)
      (fun _ ↦ hm_add.aemeasurable)
    rw [hpi_map]
    congr 1; funext _
    have h1d : ((gaussianReal 0 1).prod (gaussianReal 0 (m : ℝ≥0))).map
        (fun q : ℝ × ℝ ↦ q.1 + q.2) = gaussianReal 0 (((m + 1 : ℕ) : ℝ≥0)) := by
      have hind : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ)
          ((gaussianReal 0 1).prod (gaussianReal 0 (m : ℝ≥0))) := by
        rw [indepFun_iff_measure_inter_preimage_eq_mul]
        intro s t hs ht
        have h1 : (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' s = s ×ˢ (Set.univ : Set ℝ) := by ext ⟨a, b⟩; simp
        have h2 : (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' t = (Set.univ : Set ℝ) ×ˢ t := by ext ⟨a, b⟩; simp
        have h12 : (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' s ∩ (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' t = s ×ˢ t := by
          ext ⟨a, b⟩; simp
        rw [h12, h1, h2, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
          measure_univ, measure_univ, mul_one, one_mul]
      have hX : HasLaw Prod.fst (gaussianReal 0 1)
          ((gaussianReal 0 1).prod (gaussianReal 0 (m : ℝ≥0))) :=
        ⟨measurable_fst.aemeasurable, Measure.map_fst_prod.trans (by simp)⟩
      have hY : HasLaw Prod.snd (gaussianReal 0 (m : ℝ≥0))
          ((gaussianReal 0 1).prod (gaussianReal 0 (m : ℝ≥0))) :=
        ⟨measurable_snd.aemeasurable, Measure.map_snd_prod.trans (by simp)⟩
      have hsum := gaussianReal_add_gaussianReal_of_indepFun hind hX hY
      rw [zero_add, add_comm (1 : ℝ≥0) (m : ℝ≥0), ← Nat.cast_add_one] at hsum
      exact hsum
    exact h1d

/-- Normalized sum of `L ≥ 1` independent `𝒩(0, 1)^n` vectors is distributed as `𝒩(0, 1)^n`. -/
theorem normalizedSumMeasure_stdGaussPi {n L : ℕ} (hL : 1 ≤ L) :
    normalizedSumMeasure L (fun _ : Fin L ↦ stdGaussPi n) = stdGaussPi n := by
  unfold normalizedSumMeasure
  let sumL : (Fin L → Fin n → ℝ) → (Fin n → ℝ) := fun ys r ↦ ∑ j : Fin L, ys j r
  have hsumL_meas : Measurable sumL :=
    measurable_pi_iff.mpr fun r ↦ Finset.measurable_sum _ fun j _ ↦
      (measurable_pi_apply r).comp (measurable_pi_apply j)
  let scale : (Fin n → ℝ) → (Fin n → ℝ) := fun z r ↦ (Real.sqrt (L : ℝ))⁻¹ * z r
  have hscale_meas : Measurable scale :=
    measurable_pi_iff.mpr fun r ↦ measurable_const.mul (measurable_pi_apply r)
  have hcomp : normSumMap L n = scale ∘ sumL := rfl
  rw [hcomp, ← Measure.map_map hscale_meas hsumL_meas, sum_stdGaussPi_map L n]
  have hpi := Measure.pi_map_pi (μ := fun _ : Fin n ↦ gaussianReal 0 (L : ℝ≥0))
    (f := fun _ : Fin n ↦ fun x : ℝ ↦ (Real.sqrt (L : ℝ))⁻¹ * x)
    (fun _ ↦ (measurable_const.mul measurable_id).aemeasurable)
  rw [show scale = fun x r ↦ (Real.sqrt (L : ℝ))⁻¹ * x r from rfl, hpi]
  rw [stdGaussPi_eq_pi]
  congr 1; funext _
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1
  ext
  simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_natCast, NNReal.coe_one, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg L)]
  have hLne : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  exact inv_mul_cancel₀ hLne

/-! ### 2. Single Hybrid Step (`lem:hybrid`) -/

private theorem integrable_funcOfPTFsReal_mul_mollifierG_shift {n k : ℕ} (d : ℕ) (ε lam : ℝ)
    (f : (Fin k → Bool) → Bool) (p : Fin k → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ)
    (μ : Measure (Fin n → ℝ)) [IsFiniteMeasure μ] :
    Integrable (fun y ↦ funcOfPTFsReal f p (fun r ↦ x r + Real.sqrt lam * y r) *
      mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r)) μ := by
  have hshift : Measurable (fun y : Fin n → ℝ ↦ fun r : Fin n ↦ x r + Real.sqrt lam * y r) :=
    measurable_pi_iff.mpr fun r ↦
      measurable_const.add (measurable_const.mul (measurable_pi_apply r))
  refine Integrable.of_bound
    (((measurable_funcOfPTFsReal f p).comp hshift).mul
      ((measurable_mollifierG d ε p).comp hshift)).aestronglyMeasurable 1
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (funcOfPTFsReal_nonneg _ _ _)
    (mollifierG_nonneg _ _ _ _))]
  calc funcOfPTFsReal f p (fun r ↦ x r + Real.sqrt lam * y r) *
        mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r)
      ≤ 1 * 1 := mul_le_mul (funcOfPTFsReal_le_one _ _ _) (mollifierG_le_one _ _ _ _)
          (mollifierG_nonneg _ _ _ _) zero_le_one
    _ = 1 := one_mul 1

private theorem tail_gradSq_le {n d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (phi : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) {t₀ : ℕ}
    (htail : ∀ t : ℕ, t₀ ≤ t → t < d →
      polyGradNorm (t + 1) phi x ≤ ε⁻¹ * polyGradNorm t phi x)
    {j : ℕ} (htj : t₀ ≤ j) (hjd : j ≤ d) :
    polyGradSq j phi x ≤ (ε⁻¹ ^ 2) ^ (j - t₀) * polyGradSq t₀ phi x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le htj
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := htail (t₀ + m) (by omega) (by omega)
    have hsq : polyGradSq (t₀ + m + 1) phi x ≤ ε⁻¹ ^ 2 * polyGradSq (t₀ + m) phi x := by
      rw [← polyGradNorm_sq, ← polyGradNorm_sq, ← mul_pow]
      exact pow_le_pow_left₀ (polyGradNorm_nonneg _ _ _) hstep 2
    have hprev := ih (by omega) (by omega)
    rw [show t₀ + (m + 1) - t₀ = (t₀ + m - t₀) + 1 by omega, pow_succ']
    calc polyGradSq (t₀ + (m + 1)) phi x
        ≤ ε⁻¹ ^ 2 * polyGradSq (t₀ + m) phi x := hsq
      _ ≤ ε⁻¹ ^ 2 * ((ε⁻¹ ^ 2) ^ (t₀ + m - t₀) * polyGradSq t₀ phi x) :=
          mul_le_mul_of_nonneg_left hprev (by positivity)
      _ = ε⁻¹ ^ 2 * (ε⁻¹ ^ 2) ^ (t₀ + m - t₀) * polyGradSq t₀ phi x := by ring

/-- **Lemma 3.3** (`lem:hybrid`, `fool.tex:481-505`): single step in the hybrid argument.
For any fixed `x ∈ ℝ^n`, Boolean `f`, degree-`≤ d` polynomials `p_1, ..., p_k`, and
`2dR`-moment-matching Gaussian `μ`,
`|𝔼_Y[F(x + √λ Y) G(x + √λ Y)] - 𝔼_y[F(x + √λ y) G(x + √λ y)]| ≤ 32 k d · 2^{-R/4}`
whenever `λ ≤ (3 · 10^9)⁻¹ ε² / (k² d³ R^{15})`. -/
theorem lem_hybrid {n k d R : ℕ} (hd : 1 ≤ d) {ε lam : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ (1 / 3000000000 : ℝ) * ε ^ 2 /
      ((k : ℝ) ^ 2 * (d : ℝ) ^ 3 * (R : ℝ) ^ 15))
    (f : (Fin k → Bool) → Bool)
    (p : Fin k → MvPolynomial (Fin n) ℝ) (hp : ∀ i, (p i).totalDegree ≤ d)
    (x : Fin n → ℝ)
    {μ : Measure (Fin n → ℝ)} (hμ : IsMomentMatchingGaussian n (2 * d * R) μ) :
    |∫ y, funcOfPTFsReal f p (fun r ↦ x r + Real.sqrt lam * y r) *
          mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂μ -
      ∫ y, funcOfPTFsReal f p (fun r ↦ x r + Real.sqrt lam * y r) *
          mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂stdGaussPi n| ≤
      32 * (k : ℝ) * (d : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 4) := by
  classical
  have : IsProbabilityMeasure μ := hμ.isProb
  -- Degenerate `k = 0`: both `F` and `G` are constant!
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hconst : ∀ z : Fin n → ℝ, funcOfPTFsReal f p z * mollifierG d ε p z =
        boolToReal (f Fin.elim0) := fun z ↦ by
      have hG : mollifierG d ε p z = 1 := by rw [mollifierG_eq_prod]; simp
      have hF : funcOfPTFsReal f p z = boolToReal (f Fin.elim0) := by
        rw [funcOfPTFsReal_eq_boolToReal, funcOfPTFs_apply]
        congr 2; ext i; exact i.elim0
      rw [hF, hG, mul_one]
    simp_rw [hconst]
    rw [integral_const, integral_const, probReal_univ, probReal_univ, smul_eq_mul,
      sub_self, abs_zero]
    simp
  -- Small `R < 4`: trivial since `0 ≤ F * G ≤ 1`.
  by_cases hR4 : R < 4
  · have hle1 : |∫ y, funcOfPTFsReal f p (fun r ↦ x r + Real.sqrt lam * y r) *
          mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂μ -
        ∫ y, funcOfPTFsReal f p (fun r ↦ x r + Real.sqrt lam * y r) *
          mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂stdGaussPi n| ≤ 1 := by
      have hbd : ∀ (ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure ν],
          0 ≤ ∫ y, funcOfPTFsReal f p (fun r ↦ x r + Real.sqrt lam * y r) *
            mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂ν ∧
          ∫ y, funcOfPTFsReal f p (fun r ↦ x r + Real.sqrt lam * y r) *
            mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂ν ≤ 1 := fun ν _ ↦ by
        refine ⟨integral_nonneg fun _ ↦ mul_nonneg (funcOfPTFsReal_nonneg _ _ _)
            (mollifierG_nonneg _ _ _ _), ?_⟩
        calc ∫ y, funcOfPTFsReal f p (fun r ↦ x r + Real.sqrt lam * y r) *
              mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂ν
            ≤ ∫ _y, (1 : ℝ) ∂ν := integral_mono
              (integrable_funcOfPTFsReal_mul_mollifierG_shift _ _ _ _ _ _ _) (integrable_const _)
              fun y ↦ by
                have := mul_le_mul
                  (funcOfPTFsReal_le_one f p (fun r ↦ x r + Real.sqrt lam * y r))
                  (mollifierG_le_one d ε p (fun r ↦ x r + Real.sqrt lam * y r))
                  (mollifierG_nonneg _ _ _ _) zero_le_one
                simpa using this
          _ = 1 := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      have h1 := hbd μ; have h2 := hbd (stdGaussPi n)
      rw [abs_le]; constructor <;> linarith
    refine hle1.trans ?_
    have hpow_ge : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(R : ℝ) / 4) := by
      calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ (-(R : ℝ) / 4) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have : (R : ℝ) ≤ 4 := by exact_mod_cast hR4.le
            linarith
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hkd1 : (1 : ℝ) ≤ (k : ℝ) * (d : ℝ) := by nlinarith only [hk1, hd1]
    nlinarith only [hkd1, hpow_ge]
  -- Main case: `k ≥ 1`, `d ≥ 1`, `R ≥ 4`. Let `m := R / 2 ≥ 2`.
  have hR_ge4 : 4 ≤ R := not_lt.mp hR4
  set m : ℕ := R / 2
  have hm2 : 2 ≤ m := by omega
  have h2m_le : 2 * m ≤ R := by omega
  have hR_le : R ≤ 2 * m + 1 := by omega
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 1 ≤ R)
  have hkd1 : (1 : ℝ) ≤ (k : ℝ) * (d : ℝ) := by nlinarith only [hk1, hd1]
  have hlam_small : lam * (d : ℝ) * (R : ℝ) / ε ^ 2 ≤ 1 / 16 := by
    have hden : (1 : ℝ) ≤ (k : ℝ) ^ 2 * (d : ℝ) ^ 2 * (R : ℝ) ^ 14 := by
      have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1
      have h2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ hd1
      have h3 : (1 : ℝ) ≤ (R : ℝ) ^ 14 := one_le_pow₀ hR1
      have h12 : (1 : ℝ) ≤ (k : ℝ) ^ 2 * (d : ℝ) ^ 2 := by nlinarith only [h1, h2]
      nlinarith only [h12, h3]
    have h1 : lam * (d : ℝ) * (R : ℝ) / ε ^ 2 ≤
        (1 / 3000000000 : ℝ) / ((k : ℝ) ^ 2 * (d : ℝ) ^ 2 * (R : ℝ) ^ 14) := by
      calc lam * (d : ℝ) * (R : ℝ) / ε ^ 2
          ≤ ((1 / 3000000000 : ℝ) * ε ^ 2 / ((k : ℝ) ^ 2 * (d : ℝ) ^ 3 * (R : ℝ) ^ 15)) *
              (d : ℝ) * (R : ℝ) / ε ^ 2 := by gcongr
        _ = (1 / 3000000000 : ℝ) / ((k : ℝ) ^ 2 * (d : ℝ) ^ 2 * (R : ℝ) ^ 14) := by
            field_simp [hε0.ne', (show (k : ℝ) ≠ 0 by positivity),
              (show (d : ℝ) ≠ 0 by positivity), (show (R : ℝ) ≠ 0 by positivity)]
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hhalf_m : (1 / 2 : ℝ) ^ m ≤ 2 * (2 : ℝ) ^ (-(R : ℝ) / 4) := by
    have h1 : (1 / 2 : ℝ) ^ m = (2 : ℝ) ^ (-(m : ℝ)) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast, Real.rpow_neg (by norm_num)]
    rw [h1]
    have h2 : (2 : ℝ) ^ (-(m : ℝ)) ≤ (2 : ℝ) ^ (-(R : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : (R : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast hR_le
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        linarith)
    linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(R : ℝ) / 4)]
  have hstd_mm : IsMomentMatchingGaussian n (2 * d * R) (stdGaussPi n) :=
    { isProb := inferInstance
      marginal_std := fun j ↦ by
        simpa [stdGaussPi_eq_pi] using
          (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) j).map_eq
      integrable_poly := fun q _ ↦ integrable_eval_stdGaussPi q
      expect_eq := fun _ _ ↦ rfl }
  let phi : Fin k → MvPolynomial (Fin n) ℝ := fun i ↦ smoothedPoly lam (p i)
  by_cases hgood : IsGoodPoint d ε lam p x
  · -- **Case 1 (`x` is good)**: `F(x + √λ y)` equals constant `c_val` w.h.p.;
    -- reduce to `lem_molli`.
    let c_val : ℝ := boolToReal (f fun i ↦ sign01 (MvPolynomial.eval x (phi i)))
    have hc_nn : 0 ≤ c_val := boolToReal_nonneg _
    have hc_le1 : c_val ≤ 1 := boolToReal_le_one _
    have hF_const : ∀ (ν : Measure (Fin n → ℝ)), IsMomentMatchingGaussian n (2 * d * R) ν →
        |∫ y, funcOfPTFsReal f p (fun r ↦ x r + Real.sqrt lam * y r) *
              mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂ν -
          c_val * ∫ y, mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂ν| ≤
          (k : ℝ) * (1 / 2 : ℝ) ^ m := by
      intro ν hν
      have : IsProbabilityMeasure ν := hν.isProb
      let bad_i : Fin k → Set (Fin n → ℝ) := fun i ↦
        {y | sign01 (MvPolynomial.eval (fun r ↦ x r + Real.sqrt lam * y r) (p i)) ≠
          sign01 (MvPolynomial.eval x (phi i))}
      have hbad_meas : ∀ i, MeasurableSet (bad_i i) := fun i ↦ by
        have hshift : Measurable (fun y : Fin n → ℝ ↦ fun r : Fin n ↦ x r + Real.sqrt lam * y r) :=
          measurable_pi_iff.mpr fun r ↦
            measurable_const.add (measurable_const.mul (measurable_pi_apply r))
        have hm1 : Measurable (fun y : Fin n → ℝ ↦
            sign01 (MvPolynomial.eval (fun r ↦ x r + Real.sqrt lam * y r) (p i))) :=
          measurable_sign01.comp ((MvPolynomial.continuous_eval (p i)).measurable.comp hshift)
        exact (measurableSet_eq_fun hm1 measurable_const).compl
      have hbad_prob : ∀ i : Fin k, ν.real (bad_i i) ≤ (1 / 2 : ℝ) ^ m := by
        intro i
        by_cases h0 : MvPolynomial.eval x (phi i) = 0
        · have hsq0 : polyGradSq 0 (phi i) x = 0 := by
            rw [polyGradSq_zero, h0, zero_pow two_ne_zero]
          have hempty : bad_i i = ∅ := by
            ext y
            simp only [bad_i, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
            have hpy0 := (good_zero_propagates hlam0 hp hgood i (Nat.zero_le d) hsq0 y).1
            rw [polyGradSq_zero] at hpy0
            rw [sq_eq_zero_iff.mp hpy0, h0]
          rw [hempty, measureReal_empty]; positivity
        · have hv0_pos : 0 < polyGradNorm 0 (phi i) x := by
            rw [polyGradNorm_zero]; exact abs_pos.mpr h0
          set thr : ℝ := (1 / 2 : ℝ) * polyGradNorm 0 (phi i) x
          have hthr_pos : 0 < thr := by positivity
          have hsub : bad_i i ⊆ {y | thr < polyGradDiffNorm 0 (p i) x lam y} := by
            intro y hy
            by_contra hle
            have hdn : polyGradDiffNorm 0 (p i) x lam y ≤ thr := not_lt.mp hle
            have hdiff : |MvPolynomial.eval (fun r ↦ x r + Real.sqrt lam * y r) (p i) -
                MvPolynomial.eval x (phi i)| ≤ (1 / 2 : ℝ) * |MvPolynomial.eval x (phi i)| := by
              have hsq_eq : polyGradDiffNorm 0 (p i) x lam y =
                  |MvPolynomial.eval (fun r ↦ x r + Real.sqrt lam * y r) (p i) -
                    MvPolynomial.eval x (phi i)| := by
                rw [polyGradDiffNorm_eq_sqrt, polyGradDiffSq_eq_sum]
                have h0set : multiIndicesEq n 0 = {0} := by
                  ext α; simp only [mem_multiIndicesEq, Finset.mem_singleton, multiNorm_eq_sum]
                  constructor
                  · intro h; ext r; exact (Finset.sum_eq_zero_iff.mp h) r (Finset.mem_univ r)
                  · rintro rfl; simp
                rw [h0set, Finset.sum_singleton, mvPolyPDeriv_zero, mvPolyPDeriv_zero,
                  Real.sqrt_sq_eq_abs]
              rw [← hsq_eq, ← polyGradNorm_zero]; exact hdn
            apply hy
            have hsame : (0 ≤ MvPolynomial.eval (fun r ↦ x r + Real.sqrt lam * y r) (p i)) ↔
                (0 ≤ MvPolynomial.eval x (phi i)) := by
              rcases lt_or_gt_of_ne h0 with hlt | hgt
              · rw [abs_of_neg hlt] at hdiff
                have h2 : MvPolynomial.eval (fun r ↦ x r + Real.sqrt lam * y r) (p i) < 0 := by
                  linarith [(abs_le.mp hdiff).2]
                exact ⟨fun h ↦ absurd h (not_le.mpr h2), fun h ↦ absurd h (not_le.mpr hlt)⟩
              · rw [abs_of_pos hgt] at hdiff
                have h2 : 0 ≤ MvPolynomial.eval (fun r ↦ x r + Real.sqrt lam * y r) (p i) := by
                  linarith [(abs_le.mp hdiff).1]
                exact ⟨fun _ ↦ hgt.le, fun _ ↦ h2⟩
            simp [sign01_eq_decide, hsame]
          let Qpoly : MvPolynomial (Fin n) ℝ := (gradDiffSqPoly 0 (p i) x lam) ^ m
          have hQ_eval : ∀ y, MvPolynomial.eval y Qpoly =
              (polyGradDiffNorm 0 (p i) x lam y) ^ (2 * m) := fun y ↦ by
            simp only [Qpoly, map_pow, eval_gradDiffSqPoly, polyGradDiffNorm_eq_sqrt]
            rw [pow_mul, Real.sq_sqrt (polyGradDiffSq_nonneg _ _ _ _ _)]
          have hQ_deg : Qpoly.totalDegree ≤ 2 * d * R := by
            refine (MvPolynomial.totalDegree_pow _ m).trans ?_
            calc m * (gradDiffSqPoly 0 (p i) x lam).totalDegree
                ≤ m * (2 * d) :=
                  Nat.mul_le_mul_left m (totalDegree_gradDiffSqPoly_le _ _ (hp i) _ _)
              _ = 2 * d * m := by ring
              _ ≤ 2 * d * R := Nat.mul_le_mul_left (2 * d) (by omega)
          have hQ_int : Integrable (fun y ↦ (polyGradDiffNorm 0 (p i) x lam y) ^ (2 * m)) ν := by
            simpa only [← hQ_eval] using hν.integrable_poly Qpoly hQ_deg
          have hQ_eq : ∫ y, (polyGradDiffNorm 0 (p i) x lam y) ^ (2 * m) ∂ν =
              ∫ y, (polyGradDiffNorm 0 (p i) x lam y) ^ (2 * m) ∂stdGaussPi n := by
            simpa only [← hQ_eval] using hν.expect_eq Qpoly hQ_deg
          have hmarkov : thr ^ (2 * m) * ν.real (bad_i i) ≤
              ∫ y, (polyGradDiffNorm 0 (p i) x lam y) ^ (2 * m) ∂ν := by
            have hpt : ∀ y, (bad_i i).indicator (fun _ ↦ thr ^ (2 * m)) y ≤
                (polyGradDiffNorm 0 (p i) x lam y) ^ (2 * m) := fun y ↦ by
              by_cases hy : y ∈ bad_i i
              · rw [Set.indicator_of_mem hy]
                exact pow_le_pow_left₀ hthr_pos.le (le_of_lt (hsub hy)) (2 * m)
              · rw [Set.indicator_of_notMem hy]
                exact pow_nonneg (polyGradDiffNorm_nonneg _ _ _ _ _) _
            have h1 := integral_mono ((integrable_const _).indicator (hbad_meas i)) hQ_int hpt
            rwa [integral_indicator_const _ (hbad_meas i), smul_eq_mul, mul_comm] at h1
          have h2m_small : lam * (d : ℝ) * ((2 * m : ℕ) : ℝ) / ε ^ 2 ≤ 1 / 2 := by
            have h2mR : ((2 * m : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast h2m_le
            calc lam * (d : ℝ) * ((2 * m : ℕ) : ℝ) / ε ^ 2
                ≤ lam * (d : ℝ) * (R : ℝ) / ε ^ 2 := by gcongr
              _ ≤ 1 / 16 := hlam_small
              _ ≤ 1 / 2 := by norm_num
          have hmom := good_diffNorm_moment_le hε0 hlam0 hp hgood i (Nat.zero_le d)
            (by omega : 1 ≤ 2 * m) h2m_small
          rw [hQ_eq] at hmarkov
          have hcomb := hmarkov.trans hmom
          rw [show (((2 * m : ℕ) : ℝ) / 2) = (m : ℝ) by push_cast; ring, Real.rpow_natCast] at hcomb
          have hdiv : ν.real (bad_i i) ≤
              (8 * lam * (d : ℝ) * ((2 * m : ℕ) : ℝ) / ε ^ 2) ^ m := by
            rw [← mul_le_mul_iff_left₀ (pow_pos hthr_pos (2 * m))]
            calc ν.real (bad_i i) * thr ^ (2 * m) = thr ^ (2 * m) * ν.real (bad_i i) := mul_comm _ _
              _ ≤ (2 * lam * (d : ℝ) * ((2 * m : ℕ) : ℝ) / ε ^ 2) ^ m *
                    polyGradNorm 0 (phi i) x ^ (2 * m) := hcomb
              _ = (8 * lam * (d : ℝ) * ((2 * m : ℕ) : ℝ) / ε ^ 2) ^ m * thr ^ (2 * m) := by
                  dsimp only [thr]
                  rw [mul_pow, pow_mul (1 / 2 : ℝ) 2 m, ← mul_assoc, ← mul_pow]
                  congr 2; ring
          refine hdiv.trans (pow_le_pow_left₀ (by positivity) ?_ m)
          have h2mR : ((2 * m : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast h2m_le
          calc 8 * lam * (d : ℝ) * ((2 * m : ℕ) : ℝ) / ε ^ 2
              ≤ 8 * (lam * (d : ℝ) * (R : ℝ) / ε ^ 2) := by
                rw [show 8 * lam * (d : ℝ) * ((2 * m : ℕ) : ℝ) / ε ^ 2 =
                  8 * (lam * (d : ℝ) * ((2 * m : ℕ) : ℝ) / ε ^ 2) by ring]; gcongr
            _ ≤ 8 * (1 / 16) := by linarith
            _ = 1 / 2 := by norm_num
      let Bad : Set (Fin n → ℝ) := ⋃ i : Fin k, bad_i i
      have hBad_meas : MeasurableSet Bad := MeasurableSet.iUnion hbad_meas
      have hpt : ∀ y,
          |funcOfPTFsReal f p (fun r ↦ x r + Real.sqrt lam * y r) *
              mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) -
            c_val * mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r)| ≤
          Bad.indicator (fun _ ↦ (1 : ℝ)) y := fun y ↦ by
        by_cases hy : y ∈ Bad
        · rw [Set.indicator_of_mem hy, ← sub_mul, abs_mul,
            abs_of_nonneg (mollifierG_nonneg _ _ _ _)]
          have hdiff1 : |funcOfPTFsReal f p (fun r ↦ x r + Real.sqrt lam * y r) - c_val| ≤ 1 := by
            rw [abs_le]
            constructor <;> linarith [funcOfPTFsReal_nonneg f p (fun r ↦ x r + Real.sqrt lam * y r),
              funcOfPTFsReal_le_one f p (fun r ↦ x r + Real.sqrt lam * y r)]
          calc |funcOfPTFsReal f p (fun r ↦ x r + Real.sqrt lam * y r) - c_val| *
                mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r)
              ≤ 1 * 1 := mul_le_mul hdiff1 (mollifierG_le_one _ _ _ _)
                  (mollifierG_nonneg _ _ _ _) zero_le_one
            _ = 1 := one_mul 1
        · rw [Set.indicator_of_notMem hy]
          have hall : ∀ i : Fin k,
              sign01 (MvPolynomial.eval (fun r ↦ x r + Real.sqrt lam * y r) (p i)) =
              sign01 (MvPolynomial.eval x (phi i)) := fun i ↦ by
            by_contra hne; exact hy (Set.mem_iUnion.mpr ⟨i, hne⟩)
          have hFeq : funcOfPTFsReal f p (fun r ↦ x r + Real.sqrt lam * y r) = c_val := by
            rw [funcOfPTFsReal_eq_boolToReal, funcOfPTFs_apply]
            dsimp only [c_val]; congr 2; ext i; exact hall i
          rw [hFeq, sub_self, abs_zero]
      have hInt1 := integrable_funcOfPTFsReal_mul_mollifierG_shift d ε lam f p x ν
      have hInt2 := (integrable_mollifierG_shift d ε lam p x ν).const_mul c_val
      calc |∫ y, funcOfPTFsReal f p (fun r ↦ x r + Real.sqrt lam * y r) *
                mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂ν -
              c_val * ∫ y, mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂ν|
          = |∫ y, (funcOfPTFsReal f p (fun r ↦ x r + Real.sqrt lam * y r) *
                mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) -
              c_val * mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r)) ∂ν| := by
            rw [← integral_const_mul, ← integral_sub hInt1 hInt2]
        _ ≤ ∫ y, |funcOfPTFsReal f p (fun r ↦ x r + Real.sqrt lam * y r) *
                mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) -
              c_val * mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r)| ∂ν :=
            abs_integral_le_integral_abs
        _ ≤ ∫ y, Bad.indicator (fun _ ↦ (1 : ℝ)) y ∂ν :=
            integral_mono (hInt1.sub hInt2).norm ((integrable_const _).indicator hBad_meas) hpt
        _ = ν.real Bad := by rw [integral_indicator_const _ hBad_meas, smul_eq_mul, mul_one]
        _ ≤ ∑ i : Fin k, ν.real (bad_i i) := measureReal_iUnion_fintype_le _
        _ ≤ ∑ _i : Fin k, (1 / 2 : ℝ) ^ m := Finset.sum_le_sum fun i _ ↦ hbad_prob i
        _ = (k : ℝ) * (1 / 2 : ℝ) ^ m := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm1 := hF_const μ hμ
    have hm2 := hF_const (stdGaussPi n) hstd_mm
    have hmol := lem_molli hd hε0 hε1 hlam0 hlam p hp x hgood hμ
    have hc_mol : |c_val * (∫ y, mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂μ -
        ∫ y, mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂stdGaussPi n)| ≤
        28 * (k : ℝ) * (d : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 4) := by
      rw [abs_mul, abs_of_nonneg hc_nn]
      calc c_val * |∫ y, mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂μ -
              ∫ y, mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂stdGaussPi n|
          ≤ 1 * (28 * (k : ℝ) * (d : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 4)) :=
            mul_le_mul hc_le1 hmol (abs_nonneg _) zero_le_one
        _ = 28 * (k : ℝ) * (d : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 4) := one_mul _
    have htri : |∫ y, funcOfPTFsReal f p (fun r ↦ x r + Real.sqrt lam * y r) *
          mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂μ -
        ∫ y, funcOfPTFsReal f p (fun r ↦ x r + Real.sqrt lam * y r) *
          mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂stdGaussPi n| ≤
        |∫ y, funcOfPTFsReal f p (fun r ↦ x r + Real.sqrt lam * y r) *
          mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂μ -
          c_val * ∫ y, mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂μ| +
        |c_val * (∫ y, mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂μ -
          ∫ y, mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂stdGaussPi n)| +
        |∫ y, funcOfPTFsReal f p (fun r ↦ x r + Real.sqrt lam * y r) *
          mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂stdGaussPi n -
          c_val * ∫ y, mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂stdGaussPi n| := by
      set A1 := ∫ y, funcOfPTFsReal f p (fun r ↦ x r + Real.sqrt lam * y r) *
          mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂μ
      set A2 := ∫ y, funcOfPTFsReal f p (fun r ↦ x r + Real.sqrt lam * y r) *
          mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂stdGaussPi n
      set B1 := ∫ y, mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂μ
      set B2 := ∫ y, mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂stdGaussPi n
      have hdecomp : A1 - A2 = (A1 - c_val * B1) + c_val * (B1 - B2) - (A2 - c_val * B2) := by ring
      rw [hdecomp]
      exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hk_le : (k : ℝ) * (1 / 2 : ℝ) ^ m ≤ 2 * (k : ℝ) * (d : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 4) := by
      calc (k : ℝ) * (1 / 2 : ℝ) ^ m ≤ (k : ℝ) * (2 * (2 : ℝ) ^ (-(R : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left hhalf_m (by positivity)
        _ = 2 * (k : ℝ) * 1 * (2 : ℝ) ^ (-(R : ℝ) / 4) := by ring
        _ ≤ 2 * (k : ℝ) * (d : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 4) := by gcongr
    linarith
  · -- **Case 2 (`x` is not good)**: `G(x + √λ y) = 0` w.h.p. under both `μ` and `stdGaussPi n`.
    rw [isGoodPoint_iff] at hgood
    push Not at hgood
    rcases hgood with ⟨i₀, t_ex, ht_ex, hfail_ex⟩
    let Sbad : Finset ℕ := (Finset.range d).filter fun t ↦
      ε⁻¹ * polyGradNorm t (phi i₀) x < polyGradNorm (t + 1) (phi i₀) x
    have hSbad_ne : Sbad.Nonempty :=
      ⟨t_ex, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht_ex, hfail_ex⟩⟩
    set t₀ : ℕ := Sbad.max' hSbad_ne
    have ht₀_mem : t₀ ∈ Sbad := Finset.max'_mem Sbad hSbad_ne
    have ht₀_lt : t₀ < d := Finset.mem_range.mp (Finset.mem_filter.mp ht₀_mem).1
    have ht₀_fail : ε⁻¹ * polyGradNorm t₀ (phi i₀) x < polyGradNorm (t₀ + 1) (phi i₀) x :=
      (Finset.mem_filter.mp ht₀_mem).2
    have ht₀_tail : ∀ t : ℕ, t₀ + 1 ≤ t → t < d →
        polyGradNorm (t + 1) (phi i₀) x ≤ ε⁻¹ * polyGradNorm t (phi i₀) x := by
      intro t ht1 htd
      by_contra hgt
      have ht_mem : t ∈ Sbad := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htd, not_le.mp hgt⟩
      have hle := Finset.le_max' Sbad t ht_mem
      omega
    have hnorm_t01_pos : 0 < polyGradNorm (t₀ + 1) (phi i₀) x :=
      lt_of_le_of_lt (mul_nonneg (by positivity) (polyGradNorm_nonneg _ _ _)) ht₀_fail
    have hnorm_t0_lt : polyGradNorm t₀ (phi i₀) x < ε * polyGradNorm (t₀ + 1) (phi i₀) x := by
      have h1 := mul_lt_mul_of_pos_left ht₀_fail hε0
      rwa [← mul_assoc, mul_inv_cancel₀ hε0.ne', one_mul] at h1
    have hzero_whp : ∀ (ν : Measure (Fin n → ℝ)), IsMomentMatchingGaussian n (2 * d * R) ν →
        ∫ y, funcOfPTFsReal f p (fun r ↦ x r + Real.sqrt lam * y r) *
          mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂ν ≤ 2 * (1 / 2 : ℝ) ^ m := by
      intro ν hν
      have : IsProbabilityMeasure ν := hν.isProb
      set V1 := polyGradNorm (t₀ + 1) (phi i₀) x
      let Ea : Set (Fin n → ℝ) := {y | ε * V1 ≤ polyGradDiffNorm t₀ (p i₀) x lam y}
      let Eb : Set (Fin n → ℝ) := {y | (1 / 2 : ℝ) * V1 ≤ polyGradDiffNorm (t₀ + 1) (p i₀) x lam y}
      have hcont_dn : ∀ t, Continuous (fun y : Fin n → ℝ ↦ polyGradDiffNorm t (p i₀) x lam y) := by
        intro t
        simp_rw [polyGradDiffNorm_eq_sqrt, ← eval_gradDiffSqPoly]
        exact Real.continuous_sqrt.comp (MvPolynomial.continuous_eval _)
      have hmeas_dn : ∀ t, Measurable (fun y : Fin n → ℝ ↦ polyGradDiffNorm t (p i₀) x lam y) :=
        fun t ↦ (hcont_dn t).measurable
      have hEa_meas : MeasurableSet Ea := (isClosed_le continuous_const (hcont_dn t₀)).measurableSet
      have hEb_meas : MeasurableSet Eb :=
        (isClosed_le continuous_const (hcont_dn (t₀ + 1))).measurableSet
      -- Helper for Markov bound on `Ea` and `Eb` using `lem_concentrate` at order `2 * m`.
      have hgeom : ∀ (N : ℕ) (u : ℝ), 0 ≤ u → u ≤ 1 / 2 →
          ∑ r ∈ Finset.range N, u ^ r ≤ 2 := fun N u hu0 hu12 ↦ by
        calc ∑ r ∈ Finset.range N, u ^ r ≤ ∑ r ∈ Finset.range N, (1 / 2 : ℝ) ^ r :=
              Finset.sum_le_sum fun r _ ↦ pow_le_pow_left₀ hu0 hu12 r
          _ ≤ 2 := by
              have hg := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) N
              rw [hg, show ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ N by ring]
              linarith only [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N by positivity]
      set u2m : ℝ := lam * (d : ℝ) * ((2 * m : ℕ) : ℝ) / ε ^ 2
      have hu2m_nn : 0 ≤ u2m := by positivity
      have hu2m_le : u2m ≤ 1 / 16 := by
        have h2mR : ((2 * m : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast h2m_le
        calc u2m ≤ lam * (d : ℝ) * (R : ℝ) / ε ^ 2 := by dsimp only [u2m]; gcongr
          _ ≤ 1 / 16 := hlam_small
      -- Bound `ν.real Ea ≤ (1 / 2)^m`.
      have hPa : ν.real Ea ≤ (1 / 2 : ℝ) ^ m := by
        let Qpoly : MvPolynomial (Fin n) ℝ := (gradDiffSqPoly t₀ (p i₀) x lam) ^ m
        have hQ_eval : ∀ y, MvPolynomial.eval y Qpoly =
            (polyGradDiffNorm t₀ (p i₀) x lam y) ^ (2 * m) := fun y ↦ by
          simp only [Qpoly, map_pow, eval_gradDiffSqPoly, polyGradDiffNorm_eq_sqrt]
          rw [pow_mul, Real.sq_sqrt (polyGradDiffSq_nonneg _ _ _ _ _)]
        have hQ_deg : Qpoly.totalDegree ≤ 2 * d * R := by
          refine (MvPolynomial.totalDegree_pow _ m).trans ?_
          calc m * (gradDiffSqPoly t₀ (p i₀) x lam).totalDegree
              ≤ m * (2 * d) := Nat.mul_le_mul_left m (totalDegree_gradDiffSqPoly_le _ _ (hp i₀) _ _)
            _ = 2 * d * m := by ring
            _ ≤ 2 * d * R := Nat.mul_le_mul_left (2 * d) (by omega)
        have hQ_int : Integrable (fun y ↦ (polyGradDiffNorm t₀ (p i₀) x lam y) ^ (2 * m)) ν := by
          simpa only [← hQ_eval] using hν.integrable_poly Qpoly hQ_deg
        have hQ_eq : ∫ y, (polyGradDiffNorm t₀ (p i₀) x lam y) ^ (2 * m) ∂ν =
            ∫ y, (polyGradDiffNorm t₀ (p i₀) x lam y) ^ (2 * m) ∂stdGaussPi n := by
          simpa only [← hQ_eval] using hν.expect_eq Qpoly hQ_deg
        have hmarkov : (ε * V1) ^ (2 * m) * ν.real Ea ≤
            ∫ y, (polyGradDiffNorm t₀ (p i₀) x lam y) ^ (2 * m) ∂stdGaussPi n := by
          rw [← hQ_eq]
          have h1 := integral_mono ((integrable_const _).indicator hEa_meas) hQ_int fun y ↦ by
            by_cases hy : y ∈ Ea
            · rw [Set.indicator_of_mem hy]; exact pow_le_pow_left₀ (by positivity) hy (2 * m)
            · rw [Set.indicator_of_notMem hy]
              exact pow_nonneg (polyGradDiffNorm_nonneg _ _ _ _ _) _
          rwa [integral_indicator_const _ hEa_meas, smul_eq_mul, mul_comm] at h1
        have hconc := lem_concentrate hlam0 (p i₀) (hp i₀) x (by omega : t₀ ≤ d) (by omega : 1 ≤
          2 * m)
        have hsum_le : ∑ j ∈ Finset.Icc (t₀ + 1) d,
            (lam * (d : ℝ) * ((2 * m : ℕ) : ℝ)) ^ (j - t₀) * polyGradSq j (phi i₀) x ≤
            (2 * u2m) * (ε * V1) ^ 2 := by
          have h1 : ∑ j ∈ Finset.Icc (t₀ + 1) d,
              (lam * (d : ℝ) * ((2 * m : ℕ) : ℝ)) ^ (j - t₀) * polyGradSq j (phi i₀) x ≤
              (∑ j ∈ Finset.Icc (t₀ + 1) d, u2m ^ (j - t₀)) * (ε * V1) ^ 2 := by
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_mem := Finset.mem_Icc.mp hj
            have htl := tail_gradSq_le hε0 (phi i₀) x ht₀_tail hj_mem.1 hj_mem.2
            calc (lam * (d : ℝ) * ((2 * m : ℕ) : ℝ)) ^ (j - t₀) * polyGradSq j (phi i₀) x
                ≤ (lam * (d : ℝ) * ((2 * m : ℕ) : ℝ)) ^ (j - t₀) *
                    ((ε⁻¹ ^ 2) ^ (j - (t₀ + 1)) * polyGradSq (t₀ + 1) (phi i₀) x) :=
                  mul_le_mul_of_nonneg_left htl (by positivity)
              _ = u2m ^ (j - t₀) * (ε * V1) ^ 2 := by
                  rw [show j - t₀ = (j - (t₀ + 1)) + 1 by omega, pow_succ, pow_succ,
                    ← polyGradNorm_sq]
                  dsimp only [u2m, V1]
                  rw [inv_pow, mul_pow]
                  have hpow : (lam * (d : ℝ) * ((2 * m : ℕ) : ℝ)) ^ (j - (t₀ + 1)) *
                      ((ε ^ 2)⁻¹) ^ (j - (t₀ + 1)) =
                      (lam * (d : ℝ) * ((2 * m : ℕ) : ℝ) / ε ^ 2) ^ (j - (t₀ + 1)) := by
                    rw [← mul_pow, div_eq_mul_inv]
                  have hlin : (lam * (d : ℝ) * ((2 * m : ℕ) : ℝ)) *
                      polyGradNorm (t₀ + 1) (phi i₀) x ^ 2 =
                      (lam * (d : ℝ) * ((2 * m : ℕ) : ℝ) / ε ^ 2) *
                      (ε ^ 2 * polyGradNorm (t₀ + 1) (phi i₀) x ^ 2) := by
                    field_simp [hε0.ne']
                  calc _ = ((lam * (d : ℝ) * ((2 * m : ℕ) : ℝ)) ^ (j - (t₀ + 1)) *
                            ((ε ^ 2)⁻¹) ^ (j - (t₀ + 1))) *
                          ((lam * (d : ℝ) * ((2 * m : ℕ) : ℝ)) *
                            polyGradNorm (t₀ + 1) (phi i₀) x ^ 2) := by ring
                    _ = _ := by rw [hpow, hlin]; ring
          refine h1.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
          have hrew : ∑ j ∈ Finset.Icc (t₀ + 1) d, u2m ^ (j - t₀) =
              u2m * ∑ r ∈ Finset.range (d - t₀), u2m ^ r := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun j _ ↦ j - (t₀ + 1)) ?_ ?_ ?_ ?_
            · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
            · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_Icc] at hj₁ hj₂; omega
            · intro r hr; rw [Finset.mem_range] at hr
              exact ⟨t₀ + 1 + r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro j hj; rw [Finset.mem_Icc] at hj
              rw [show j - t₀ = (j - (t₀ + 1)) + 1 by omega, pow_succ']
          rw [hrew]; nlinarith [hgeom (d - t₀) u2m hu2m_nn (by linarith)]
        have hmom_le : ∫ y, (polyGradDiffNorm t₀ (p i₀) x lam y) ^ (2 * m) ∂stdGaussPi n ≤
            (2 * u2m) ^ m * (ε * V1) ^ (2 * m) := by
          have hpow := Real.rpow_le_rpow
            (Real.rpow_nonneg
              (integral_nonneg fun _ ↦ pow_nonneg (polyGradDiffNorm_nonneg _ _ _ _ _) _) _)
            (hconc.trans (Real.sqrt_le_sqrt hsum_le))
            (by positivity : (0 : ℝ) ≤ ((2 * m : ℕ) : ℝ))
          rw [← Real.rpow_mul
              (integral_nonneg fun _ ↦ pow_nonneg (polyGradDiffNorm_nonneg _ _ _ _ _) _),
            one_div_mul_cancel (by exact_mod_cast (by omega : 2 * m ≠ 0)), Real.rpow_one] at hpow
          refine hpow.trans_eq ?_
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
            show (1 / 2 : ℝ) * ((2 * m : ℕ) : ℝ) = (m : ℝ) by push_cast; ring,
            Real.rpow_natCast, mul_pow, ← pow_mul, mul_comm 2 m]
        have hcomb := hmarkov.trans hmom_le
        have hdiv : ν.real Ea ≤ (2 * u2m) ^ m := by
          rw [← mul_le_mul_iff_left₀ (pow_pos (mul_pos hε0 hnorm_t01_pos) (2 * m))]
          linarith
        exact hdiv.trans (pow_le_pow_left₀ (by positivity) (by linarith) m)
      -- Bound `ν.real Eb ≤ (1 / 2)^m`.
      have hPb : ν.real Eb ≤ (1 / 2 : ℝ) ^ m := by
        let Qpoly : MvPolynomial (Fin n) ℝ := (gradDiffSqPoly (t₀ + 1) (p i₀) x lam) ^ m
        have hQ_eval : ∀ y, MvPolynomial.eval y Qpoly =
            (polyGradDiffNorm (t₀ + 1) (p i₀) x lam y) ^ (2 * m) := fun y ↦ by
          simp only [Qpoly, map_pow, eval_gradDiffSqPoly, polyGradDiffNorm_eq_sqrt]
          rw [pow_mul, Real.sq_sqrt (polyGradDiffSq_nonneg _ _ _ _ _)]
        have hQ_deg : Qpoly.totalDegree ≤ 2 * d * R := by
          refine (MvPolynomial.totalDegree_pow _ m).trans ?_
          calc m * (gradDiffSqPoly (t₀ + 1) (p i₀) x lam).totalDegree
              ≤ m * (2 * d) := Nat.mul_le_mul_left m (totalDegree_gradDiffSqPoly_le _ _ (hp i₀) _ _)
            _ = 2 * d * m := by ring
            _ ≤ 2 * d * R := Nat.mul_le_mul_left (2 * d) (by omega)
        have hQ_int : Integrable (fun y ↦ (polyGradDiffNorm (t₀ +
          1) (p i₀) x lam y) ^ (2 * m)) ν := by
          simpa only [← hQ_eval] using hν.integrable_poly Qpoly hQ_deg
        have hQ_eq : ∫ y, (polyGradDiffNorm (t₀ + 1) (p i₀) x lam y) ^ (2 * m) ∂ν =
            ∫ y, (polyGradDiffNorm (t₀ + 1) (p i₀) x lam y) ^ (2 * m) ∂stdGaussPi n := by
          simpa only [← hQ_eval] using hν.expect_eq Qpoly hQ_deg
        have hmarkov : ((1 / 2 : ℝ) * V1) ^ (2 * m) * ν.real Eb ≤
            ∫ y, (polyGradDiffNorm (t₀ + 1) (p i₀) x lam y) ^ (2 * m) ∂stdGaussPi n := by
          rw [← hQ_eq]
          have h1 := integral_mono ((integrable_const _).indicator hEb_meas) hQ_int fun y ↦ by
            by_cases hy : y ∈ Eb
            · rw [Set.indicator_of_mem hy]; exact pow_le_pow_left₀ (by positivity) hy (2 * m)
            · rw [Set.indicator_of_notMem hy]
              exact pow_nonneg (polyGradDiffNorm_nonneg _ _ _ _ _) _
          rwa [integral_indicator_const _ hEb_meas, smul_eq_mul, mul_comm] at h1
        have hconc := lem_concentrate hlam0 (p i₀) (hp i₀) x (by omega : t₀ + 1 ≤ d)
          (by omega : 1 ≤ 2 * m)
        have hsum_le : ∑ j ∈ Finset.Icc (t₀ + 2) d,
            (lam * (d : ℝ) * ((2 * m : ℕ) : ℝ)) ^ (j - (t₀ + 1)) *
              polyGradSq j (phi i₀) x ≤ (2 * u2m) * V1 ^ 2 := by
          have h1 : ∑ j ∈ Finset.Icc (t₀ + 2) d,
            (lam * (d : ℝ) * ((2 * m : ℕ) : ℝ)) ^ (j - (t₀ + 1)) *
              polyGradSq j (phi i₀) x ≤
            (∑ j ∈ Finset.Icc (t₀ + 2) d, u2m ^ (j - (t₀ + 1))) * V1 ^ 2 := by
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_mem := Finset.mem_Icc.mp hj
            have htl := tail_gradSq_le hε0 (phi i₀) x ht₀_tail (by omega) hj_mem.2
            calc (lam * (d : ℝ) * ((2 * m : ℕ) : ℝ)) ^ (j - (t₀ + 1)) *
                  polyGradSq j (phi i₀) x
                ≤ (lam * (d : ℝ) * ((2 * m : ℕ) : ℝ)) ^ (j - (t₀ + 1)) *
                    ((ε⁻¹ ^ 2) ^ (j - (t₀ + 1)) * polyGradSq (t₀ + 1) (phi i₀) x) :=
                  mul_le_mul_of_nonneg_left htl (by positivity)
              _ = u2m ^ (j - (t₀ + 1)) * V1 ^ 2 := by
                  rw [← mul_assoc, ← mul_pow, ← polyGradNorm_sq]
                  congr 2; dsimp only [u2m]; rw [inv_pow, div_eq_mul_inv]
          refine h1.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
          have hrew : ∑ j ∈ Finset.Icc (t₀ + 2) d, u2m ^ (j - (t₀ + 1)) =
              u2m * ∑ r ∈ Finset.range (d - (t₀ + 1)), u2m ^ r := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun j _ ↦ j - (t₀ + 2)) ?_ ?_ ?_ ?_
            · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
            · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_Icc] at hj₁ hj₂; omega
            · intro r hr; rw [Finset.mem_range] at hr
              exact ⟨t₀ + 2 + r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro j hj; rw [Finset.mem_Icc] at hj
              rw [show j - (t₀ + 1) = (j - (t₀ + 2)) + 1 by omega, pow_succ']
          rw [hrew]; nlinarith [hgeom (d - (t₀ + 1)) u2m hu2m_nn (by linarith)]
        have hmom_le : ∫ y, (polyGradDiffNorm (t₀ + 1) (p i₀) x lam y) ^ (2 * m) ∂stdGaussPi n ≤
            (2 * u2m) ^ m * V1 ^ (2 * m) := by
          have hpow := Real.rpow_le_rpow
            (Real.rpow_nonneg
              (integral_nonneg fun _ ↦ pow_nonneg (polyGradDiffNorm_nonneg _ _ _ _ _) _) _)
            (hconc.trans (Real.sqrt_le_sqrt hsum_le))
            (by positivity : (0 : ℝ) ≤ ((2 * m : ℕ) : ℝ))
          rw [← Real.rpow_mul
              (integral_nonneg fun _ ↦ pow_nonneg (polyGradDiffNorm_nonneg _ _ _ _ _) _),
            one_div_mul_cancel (by exact_mod_cast (by omega : 2 * m ≠ 0)), Real.rpow_one] at hpow
          refine hpow.trans_eq ?_
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
            show (1 / 2 : ℝ) * ((2 * m : ℕ) : ℝ) = (m : ℝ) by push_cast; ring,
            Real.rpow_natCast, mul_pow, ← pow_mul, mul_comm 2 m]
        have hcomb := hmarkov.trans hmom_le
        have hdiv : ν.real Eb ≤ (8 * u2m) ^ m := by
          rw [← mul_le_mul_iff_right₀ (pow_pos (by positivity : 0 < (1 / 2 : ℝ) * V1) (2 * m))]
          calc ((1 / 2 : ℝ) * V1) ^ (2 * m) * ν.real Eb ≤ (2 * u2m) ^ m * V1 ^ (2 * m) := hcomb
            _ = ((1 / 2 : ℝ) * V1) ^ (2 * m) * (8 * u2m) ^ m := by
                rw [mul_pow (1 / 2 : ℝ) V1 (2 * m), pow_mul (1 / 2 : ℝ) 2 m]
                have h8 : (1 / 2 : ℝ) ^ 2 * 8 = 2 := by norm_num
                calc (2 * u2m) ^ m * V1 ^ (2 * m)
                    = ((1 / 2 : ℝ) ^ 2 * 8 * u2m) ^ m * V1 ^ (2 * m) := by rw [h8]
                  _ = ((1 / 2 : ℝ) ^ 2) ^ m * (8 * u2m) ^ m * V1 ^ (2 * m) := by
                      rw [mul_assoc, mul_pow]
                  _ = ((1 / 2 : ℝ) ^ 2) ^ m * V1 ^ (2 * m) * (8 * u2m) ^ m := by ring
        exact hdiv.trans (pow_le_pow_left₀ (by positivity) (by linarith) m)
      -- On `(Ea ∪ Eb)ᶜ`, `G(x + √λ y) = 0`!
      have hpt : ∀ y, funcOfPTFsReal f p (fun r ↦ x r + Real.sqrt lam * y r) *
            mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ≤
          (Ea ∪ Eb).indicator (fun _ ↦ (1 : ℝ)) y := fun y ↦ by
        by_cases hy : y ∈ Ea ∪ Eb
        · rw [Set.indicator_of_mem hy]
          have := mul_le_mul (funcOfPTFsReal_le_one f p (fun r ↦ x r + Real.sqrt lam * y r))
            (mollifierG_le_one d ε p (fun r ↦ x r + Real.sqrt lam * y r))
            (mollifierG_nonneg _ _ _ _) zero_le_one
          simpa using this
        · rw [Set.indicator_of_notMem hy]
          have hna : polyGradDiffNorm t₀ (p i₀) x lam y < ε * V1 :=
            not_le.mp (fun h ↦ hy (Or.inl h))
          have hnb : polyGradDiffNorm (t₀ + 1) (p i₀) x lam y < (1 / 2 : ℝ) * V1 :=
            not_le.mp (fun h ↦ hy (Or.inr h))
          have ha_lt : polyGradNorm t₀ (p i₀) (fun r ↦ x r + Real.sqrt lam * y r) < 2 * ε * V1 := by
            have := (abs_le.mp (abs_polyGradNorm_sub_le_polyGradDiffNorm t₀ (p i₀) x lam y)).2
            linarith
          have hb_gt : (1 / 2 : ℝ) * V1 <
              polyGradNorm (t₀ + 1) (p i₀) (fun r ↦ x r + Real.sqrt lam * y r) := by
            have := (abs_le.mp (abs_polyGradNorm_sub_le_polyGradDiffNorm (t₀ + 1) (p i₀) x lam y)).1
            linarith
          have hb_sq_pos : 0 < polyGradSq (t₀ + 1) (p i₀) (fun r ↦ x r + Real.sqrt lam * y r) := by
            rw [← polyGradNorm_sq]; exact sq_pos_of_pos (by linarith)
          have hsq_le : polyGradSq t₀ (p i₀) (fun r ↦ x r + Real.sqrt lam * y r) ≤
              16 * ε ^ 2 * polyGradSq (t₀ + 1) (p i₀) (fun r ↦ x r + Real.sqrt lam * y r) := by
            rw [← polyGradNorm_sq, ← polyGradNorm_sq]
            have h1 : polyGradNorm t₀ (p i₀) (fun r ↦ x r + Real.sqrt lam * y r) ≤
                (4 * ε) * polyGradNorm (t₀ + 1) (p i₀) (fun r ↦ x r + Real.sqrt lam * y r) := by
              nlinarith only [ha_lt, hb_gt, hε0]
            have h2 := pow_le_pow_left₀ (polyGradNorm_nonneg _ _ _) h1 2
            rw [mul_pow] at h2; linarith only [h2]
          have hG0 : mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) = 0 :=
            mollifierG_eq_zero_of_factor_zero ht₀_lt
              (mollifierFactor_eq_zero_of_le hε0 hb_sq_pos hsq_le)
          rw [hG0, mul_zero]
      calc ∫ y, funcOfPTFsReal f p (fun r ↦ x r + Real.sqrt lam * y r) *
              mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂ν
          ≤ ∫ y, (Ea ∪ Eb).indicator (fun _ ↦ (1 : ℝ)) y ∂ν :=
            integral_mono (integrable_funcOfPTFsReal_mul_mollifierG_shift _ _ _ _ _ _ _)
              ((integrable_const _).indicator (hEa_meas.union hEb_meas)) hpt
        _ = ν.real (Ea ∪ Eb) := by
            rw [integral_indicator_const _ (hEa_meas.union hEb_meas), smul_eq_mul, mul_one]
        _ ≤ ν.real Ea + ν.real Eb := measureReal_union_le _ _
        _ ≤ 2 * (1 / 2 : ℝ) ^ m := by linarith
    have h1 := hzero_whp μ hμ
    have h2 := hzero_whp (stdGaussPi n) hstd_mm
    have hnn1 : 0 ≤ ∫ y, funcOfPTFsReal f p (fun r ↦ x r + Real.sqrt lam * y r) *
        mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂μ :=
      integral_nonneg fun _ ↦ mul_nonneg (funcOfPTFsReal_nonneg _ _ _) (mollifierG_nonneg _ _ _ _)
    have hnn2 : 0 ≤ ∫ y, funcOfPTFsReal f p (fun r ↦ x r + Real.sqrt lam * y r) *
        mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂stdGaussPi n :=
      integral_nonneg fun _ ↦ mul_nonneg (funcOfPTFsReal_nonneg _ _ _) (mollifierG_nonneg _ _ _ _)
    have habs : |∫ y, funcOfPTFsReal f p (fun r ↦ x r + Real.sqrt lam * y r) *
          mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂μ -
        ∫ y, funcOfPTFsReal f p (fun r ↦ x r + Real.sqrt lam * y r) *
          mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂stdGaussPi n| ≤
        2 * (1 / 2 : ℝ) ^ m := by rw [abs_le]; constructor <;> linarith
    refine habs.trans ?_
    have h4 : 2 * (1 / 2 : ℝ) ^ m ≤ 4 * (2 : ℝ) ^ (-(R : ℝ) / 4) := by linarith only [hhalf_m]
    have h32 : 4 * (2 : ℝ) ^ (-(R : ℝ) / 4) ≤
        32 * (k : ℝ) * (d : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 4) := by
      have hpos2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(R : ℝ) / 4) := by positivity
      nlinarith only [hkd1, hpos2]
    exact h4.trans h32

/-! ### 3. Continuous Fooling Theorem (`thm:cont`) and Informal Version -/

/-- One-sided upper bound in **Theorem 3.1**: `𝔼_y[F(y)] ≤ 𝔼_Y[F(Y)] + 43008 ε k d³ + ...`. -/
private theorem thm_cont_one_sided {n k d R L : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hL : 3000000000 * (k : ℝ) ^ 2 * (d : ℝ) ^ 3 * (R : ℝ) ^ 15 / ε ^ 2 ≤ (L : ℝ))
    (hL1 : 1 ≤ L)
    (f : (Fin k → Bool) → Bool)
    (p : Fin k → MvPolynomial (Fin n) ℝ) (hp : ∀ i, (p i).totalDegree ≤ d)
    (μs : Fin L → Measure (Fin n → ℝ))
    (hμs : ∀ j, IsMomentMatchingGaussian n (2 * d * R) (μs j)) :
    ∫ x, funcOfPTFsReal f p x ∂stdGaussPi n ≤
      (∫ x, funcOfPTFsReal f p x ∂normalizedSumMeasure L μs) +
        43008 * ε * (k : ℝ) * (d : ℝ) ^ 3 +
        32 * (k : ℝ) * (d : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 4) := by
  have : ∀ j, IsProbabilityMeasure (μs j) := fun j ↦ (hμs j).isProb
  -- Degenerate `k = 0`: `F` is constant, so both expectations agree.
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hconst : ∀ z : Fin n → ℝ, funcOfPTFsReal f p z = boolToReal (f Fin.elim0) := fun z ↦ by
      rw [funcOfPTFsReal_eq_boolToReal, funcOfPTFs_apply]
      congr 2; ext i; exact i.elim0
    simp_rw [hconst]
    rw [integral_const, integral_const, probReal_univ, probReal_univ, smul_eq_mul]
    simp
  -- Degenerate `R < 4`: `32 k d L · 2^{-R/4} ≥ 16 ≥ 1 ≥ ∫ F ∂stdGaussPi n`.
  by_cases hR4 : R < 4
  · have hle1 : ∫ x, funcOfPTFsReal f p x ∂stdGaussPi n ≤ 1 := by
      calc ∫ x, funcOfPTFsReal f p x ∂stdGaussPi n
          ≤ ∫ _x, (1 : ℝ) ∂stdGaussPi n :=
            integral_mono (integrable_funcOfPTFsReal _ _ _) (integrable_const _)
              (fun _ ↦ funcOfPTFsReal_le_one _ _ _)
        _ = 1 := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hnn_Y : 0 ≤ ∫ x, funcOfPTFsReal f p x ∂normalizedSumMeasure L μs :=
      integral_nonneg fun _ ↦ funcOfPTFsReal_nonneg _ _ _
    have hpow_ge : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(R : ℝ) / 4) := by
      calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ (-(R : ℝ) / 4) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have : (R : ℝ) ≤ 4 := by exact_mod_cast hR4.le
            linarith
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hL1r : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    have hkdL1 : (1 : ℝ) ≤ (k : ℝ) * (d : ℝ) * (L : ℝ) := by
      have : (1 : ℝ) ≤ (k : ℝ) * (d : ℝ) := by nlinarith
      nlinarith
    have hterm2 : 1 ≤ 32 * (k : ℝ) * (d : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 4) := by
      have : 16 ≤ 32 * ((k : ℝ) * (d : ℝ) * (L : ℝ)) * (2 : ℝ) ^ (-(R : ℝ) / 4) := by nlinarith
      linarith
    have hterm1 : 0 ≤ 43008 * ε * (k : ℝ) * (d : ℝ) ^ 3 := by positivity
    linarith
  -- Main case: `k ≥ 1`, `d ≥ 1`, `R ≥ 4`, `L ≥ 1`.
  have hR_ge4 : 4 ≤ R := not_lt.mp hR4
  -- Step 1: `∫ (1 - G) ∂stdGaussPi n ≤ 43008 ε k d³` via `lem_good_event` + union bound.
  have h1mG : ∫ y, (1 - mollifierG d ε p y) ∂stdGaussPi n ≤ 43008 * ε * (k : ℝ) * (d : ℝ) ^ 3 := by
    let B : Fin k → Set (Fin n → ℝ) := fun i ↦
      {y | ∃ t ∈ Finset.Icc 1 d, (1 / (7 * ε)) * polyGradNorm (t - 1) (p i) y <
        polyGradNorm t (p i) y}
    let Ball : Set (Fin n → ℝ) := ⋃ i : Fin k, B i
    have hB_meas : ∀ i, MeasurableSet (B i) := fun i ↦ by
      have heq : B i = ⋃ t ∈ Finset.Icc 1 d,
          {y | (1 / (7 * ε)) * polyGradNorm (t - 1) (p i) y < polyGradNorm t (p i) y} := by
        ext y; simp [B]
      rw [heq]
      refine MeasurableSet.biUnion (Set.to_countable _) fun t _ ↦ ?_
      have hc1 : Continuous (polyGradNorm (t - 1) (p i)) := by
        rw [show polyGradNorm (t - 1) (p i) = fun x ↦
          Real.sqrt (∑ α ∈ multiIndicesEq n (t - 1),
            (MvPolynomial.eval x (mvPolyPDeriv α (p i))) ^ 2) from
          funext fun x ↦ by rw [polyGradNorm_eq_sqrt, polyGradSq_eq_sum]]
        refine Real.continuous_sqrt.comp ?_
        have hpol : (fun y ↦ ∑ α ∈ multiIndicesEq n (t - 1),
            (MvPolynomial.eval y (mvPolyPDeriv α (p i))) ^ 2) =
            fun y ↦ MvPolynomial.eval y
              (∑ α ∈ multiIndicesEq n (t - 1), (mvPolyPDeriv α (p i)) ^ 2) := by
          ext y; simp [map_sum]
        rw [hpol]; exact MvPolynomial.continuous_eval _
      have hc2 : Continuous (polyGradNorm t (p i)) := by
        rw [show polyGradNorm t (p i) = fun x ↦
          Real.sqrt (∑ α ∈ multiIndicesEq n t,
            (MvPolynomial.eval x (mvPolyPDeriv α (p i))) ^ 2) from
          funext fun x ↦ by rw [polyGradNorm_eq_sqrt, polyGradSq_eq_sum]]
        refine Real.continuous_sqrt.comp ?_
        have hpol : (fun y ↦ ∑ α ∈ multiIndicesEq n t,
            (MvPolynomial.eval y (mvPolyPDeriv α (p i))) ^ 2) =
            fun y ↦ MvPolynomial.eval y (∑ α ∈ multiIndicesEq n t, (mvPolyPDeriv α (p i)) ^ 2) := by
          ext y; simp [map_sum]
        rw [hpol]; exact MvPolynomial.continuous_eval _
      exact (isOpen_lt (continuous_const.mul hc1) hc2).measurableSet
    have hBall_meas : MeasurableSet Ball := MeasurableSet.iUnion hB_meas
    have hpt : ∀ y, 1 - mollifierG d ε p y ≤ Ball.indicator (fun _ ↦ (1 : ℝ)) y := fun y ↦ by
      by_cases hy : y ∈ Ball
      · rw [Set.indicator_of_mem hy]; linarith [mollifierG_nonneg d ε p y]
      · rw [Set.indicator_of_notMem hy]
        have hG1 : mollifierG d ε p y = 1 := by
          refine mollifierG_eq_one_of_ratios hε0 fun i t ht ↦ ?_
          by_contra hgt
          apply hy
          refine Set.mem_iUnion.mpr ⟨i, t + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
          simpa using not_le.mp hgt
        rw [hG1, sub_self]
    have hint1mG : Integrable (fun y ↦ 1 - mollifierG d ε p y) (stdGaussPi n) := by
      have hG_int : Integrable (mollifierG d ε p) (stdGaussPi n) := by
        refine Integrable.of_bound (measurable_mollifierG d ε p).aestronglyMeasurable 1
          (Eventually.of_forall fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mollifierG_nonneg _ _ _ _)]
        exact mollifierG_le_one _ _ _ _
      exact (integrable_const (1 : ℝ)).sub hG_int
    calc ∫ y, (1 - mollifierG d ε p y) ∂stdGaussPi n
        ≤ ∫ y, Ball.indicator (fun _ ↦ (1 : ℝ)) y ∂stdGaussPi n :=
          integral_mono hint1mG ((integrable_const _).indicator hBall_meas) hpt
      _ = (stdGaussPi n).real Ball := by
          rw [integral_indicator_const _ hBall_meas, smul_eq_mul, mul_one]
      _ ≤ ∑ i : Fin k, (stdGaussPi n).real (B i) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin k, (43008 * ε) * (d : ℝ) ^ 3 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hge := lem_good_event (p i) (hp i) (by positivity : 0 < 43008 * ε)
          have hconst_eq : 6144 / (43008 * ε) = 1 / (7 * ε) := by
            field_simp [hε0.ne']; norm_num
          simpa only [hconst_eq] using hge
      _ = 43008 * ε * (k : ℝ) * (d : ℝ) ^ 3 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- Step 2: Hybrid telescoping `|∫ FG ∂Y - ∫ FG ∂y| ≤ 32 k d L · 2^{-R/4}`.
  have hlam_bound : (L : ℝ)⁻¹ ≤ (1 / 3000000000 : ℝ) * ε ^ 2 /
      ((k : ℝ) ^ 2 * (d : ℝ) ^ 3 * (R : ℝ) ^ 15) := by
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
    have hden_pos : (0 : ℝ) < (k : ℝ) ^ 2 * (d : ℝ) ^ 3 * (R : ℝ) ^ 15 := by
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
      positivity
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < ε ^ 2)] at hL
    rw [le_div_iff₀ hden_pos, inv_mul_eq_div, div_le_iff₀ hLpos]
    linarith
  let FG : (Fin n → ℝ) → ℝ := fun z ↦ funcOfPTFsReal f p z * mollifierG d ε p z
  have hFG_meas : Measurable FG := (measurable_funcOfPTFsReal f p).mul (measurable_mollifierG d ε p)
  have hFG_nn : ∀ z, 0 ≤ FG z := fun z ↦
    mul_nonneg (funcOfPTFsReal_nonneg _ _ _) (mollifierG_nonneg _ _ _ _)
  have hFG_le1 : ∀ z, FG z ≤ 1 := fun z ↦ by
    have := mul_le_mul (funcOfPTFsReal_le_one f p z) (mollifierG_le_one d ε p z)
      (mollifierG_nonneg _ _ _ _) zero_le_one
    simpa [FG] using this
  have hFG_int : ∀ (ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure ν], Integrable FG ν :=
    fun ν _ ↦ Integrable.of_bound hFG_meas.aestronglyMeasurable 1 (Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hFG_nn z)]; exact hFG_le1 z)
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, (Nat.sub_add_cancel hL1).symm⟩
  let hyb : ℕ → Fin (L' + 1) → Measure (Fin n → ℝ) :=
    fun j r ↦ if r.1 < j then stdGaussPi n else μs r
  have : ∀ j r, IsProbabilityMeasure (hyb j r) := fun j r ↦ by
    dsimp only [hyb]; split_ifs <;> infer_instance
  let hVal : ℕ → ℝ := fun j ↦ ∫ z, FG z ∂normalizedSumMeasure (L' + 1) (hyb j)
  have hstep : ∀ j : ℕ, j < L' + 1 →
      |hVal j - hVal (j + 1)| ≤ 32 * (k : ℝ) * (d : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 4) := by
    intro j hj
    let j₀ : Fin (L' + 1) := ⟨j, hj⟩
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (L' + 1) ↦ Fin n → ℝ) j₀
    let rest : Measure (Fin L' → Fin n → ℝ) :=
      Measure.pi fun i : Fin L' ↦ hyb j (j₀.succAbove i)
    let xOf : (Fin L' → Fin n → ℝ) → (Fin n → ℝ) :=
      fun w r ↦ (Real.sqrt ((L' + 1 : ℕ) : ℝ))⁻¹ * ∑ i : Fin L', w i r
    have hxOf_meas : Measurable xOf :=
      measurable_pi_iff.mpr fun r ↦ measurable_const.mul
        (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply r).comp (measurable_pi_apply i))
    let lam : ℝ := ((L' + 1 : ℕ) : ℝ)⁻¹
    have hlam0 : 0 ≤ lam := by positivity
    have hsqrt_lam : Real.sqrt lam = (Real.sqrt ((L' + 1 : ℕ) : ℝ))⁻¹ := Real.sqrt_inv _
    let combine : (Fin n → ℝ) × (Fin L' → Fin n → ℝ) → (Fin n → ℝ) :=
      fun q r ↦ xOf q.2 r + Real.sqrt lam * q.1 r
    have hcomb_meas : Measurable combine :=
      measurable_pi_iff.mpr fun r ↦
        ((measurable_pi_apply r).comp (hxOf_meas.comp measurable_snd)).add
          (measurable_const.mul ((measurable_pi_apply r).comp measurable_fst))
    have he_val : ∀ ys : Fin (L' + 1) → Fin n → ℝ,
        e ys = (ys j₀, fun i ↦ ys (j₀.succAbove i)) := fun ys ↦ by
      change (Fin.insertNthEquiv (fun _ : Fin (L' + 1) ↦ Fin n → ℝ) j₀).symm ys = _
      rw [Equiv.symm_apply_eq]
      ext k
      refine Fin.succAboveCases j₀ ?_ ?_ k
      · simp
      · intro i; simp
    have hnorm_eq : ∀ ys : Fin (L' + 1) → Fin n → ℝ,
        normSumMap (L' + 1) n ys = combine (e ys) := fun ys ↦ by
      ext r
      rw [he_val ys]
      simp only [normSumMap, combine, xOf, hsqrt_lam]
      rw [Fin.sum_univ_succAbove _ j₀, mul_add, add_comm]
    have hfub : ∀ (ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure ν],
        ∫ z, FG z ∂normalizedSumMeasure (L' + 1) (Function.update (hyb j) j₀ ν) =
          ∫ w, (∫ y, FG (fun r ↦ xOf w r + Real.sqrt lam * y r) ∂ν) ∂rest := by
      intro ν _
      have : ∀ r, IsProbabilityMeasure (Function.update (hyb j) j₀ ν r) := fun r ↦ by
        by_cases hr : r = j₀
        · subst hr; simp only [Function.update_self]; infer_instance
        · simp only [Function.update_of_ne hr]; infer_instance
      rw [normalizedSumMeasure, integral_map (measurable_normSumMap _ _).aemeasurable
        hFG_meas.aestronglyMeasurable]
      simp_rw [hnorm_eq]
      have hmp_e := measurePreserving_piFinSuccAbove (Function.update (hyb j) j₀ ν) j₀
      have hmap_eq : (Measure.pi (Function.update (hyb j) j₀ ν)).map e = ν.prod rest := by
        rw [hmp_e.map_eq]
        congr 1
        · exact Function.update_self j₀ ν (hyb j)
        · congr 1; funext i
          exact Function.update_of_ne (Fin.succAbove_ne j₀ i) ν (hyb j)
      have hmap_int : ∫ ys, FG (combine (e ys)) ∂Measure.pi (Function.update (hyb j) j₀ ν) =
          ∫ q, FG (combine q) ∂(ν.prod rest) := by
        have hm_fc : Measurable (fun q ↦ FG (combine q)) := hFG_meas.comp hcomb_meas
        rw [← hmap_eq, integral_map e.measurable.aemeasurable hm_fc.aestronglyMeasurable]
      rw [hmap_int]
      have hint_prod : Integrable (fun q ↦ FG (combine q)) (ν.prod rest) :=
        Integrable.of_bound (hFG_meas.comp hcomb_meas).aestronglyMeasurable 1
          (Eventually.of_forall fun q ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hFG_nn _)]; exact hFG_le1 _)
      exact integral_prod_symm (fun q ↦ FG (combine q)) hint_prod
    have hupd_j : Function.update (hyb j) j₀ (μs j₀) = hyb j := by
      funext r
      by_cases hr : r = j₀
      · subst hr; simp [hyb, j₀]
      · exact Function.update_of_ne hr _ _
    have hupd_j1 : Function.update (hyb j) j₀ (stdGaussPi n) = hyb (j + 1) := by
      funext r
      by_cases hr : r = j₀
      · subst hr; simp [hyb, j₀]
      · rw [Function.update_of_ne hr]
        have hne : r.1 ≠ j := fun h ↦ hr (Fin.ext h)
        dsimp only [hyb]
        by_cases hlt : r.1 < j
        · simp [hlt, show r.1 < j + 1 by omega]
        · simp [hlt, show ¬ r.1 < j + 1 by omega]
    have hVal_j : hVal j =
        ∫ w, (∫ y, FG (fun r ↦ xOf w r + Real.sqrt lam * y r) ∂μs j₀) ∂rest := by
      dsimp only [hVal]; rw [← hupd_j]; exact hfub (μs j₀)
    have hVal_j1 : hVal (j + 1) =
        ∫ w, (∫ y, FG (fun r ↦ xOf w r + Real.sqrt lam * y r) ∂stdGaussPi n) ∂rest := by
      dsimp only [hVal]; rw [← hupd_j1]; exact hfub (stdGaussPi n)
    have hint_outer : ∀ (ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure ν],
        Integrable (fun w ↦ ∫ y, FG (fun r ↦ xOf w r + Real.sqrt lam * y r) ∂ν) rest := by
      intro ν _
      have hint_prod : Integrable (fun q ↦ FG (combine q)) (ν.prod rest) :=
        Integrable.of_bound (hFG_meas.comp hcomb_meas).aestronglyMeasurable 1
          (Eventually.of_forall fun q ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hFG_nn _)]; exact hFG_le1 _)
      exact hint_prod.integral_prod_right
    rw [hVal_j, hVal_j1, ← integral_sub (hint_outer (μs j₀)) (hint_outer (stdGaussPi n))]
    calc |∫ w, ((∫ y, FG (fun r ↦ xOf w r + Real.sqrt lam * y r) ∂μs j₀) -
            (∫ y, FG (fun r ↦ xOf w r + Real.sqrt lam * y r) ∂stdGaussPi n)) ∂rest|
        ≤ ∫ w, |(∫ y, FG (fun r ↦ xOf w r + Real.sqrt lam * y r) ∂μs j₀) -
            (∫ y, FG (fun r ↦ xOf w r + Real.sqrt lam * y r) ∂stdGaussPi n)| ∂rest :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _w, (32 * (k : ℝ) * (d : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 4)) ∂rest := by
          refine integral_mono ((hint_outer (μs j₀)).sub (hint_outer (stdGaussPi n))).norm
            (integrable_const _) fun w ↦ ?_
          exact lem_hybrid hd hε0 hε1 hlam0 hlam_bound f p hp (xOf w) (hμs j₀)
      _ = 32 * (k : ℝ) * (d : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 4) := by
          rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hteles : ∀ m : ℕ, m ≤ L' + 1 →
      |hVal 0 - hVal m| ≤ (m : ℝ) * (32 * (k : ℝ) * (d : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 4)) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hprev := ih (by omega)
      have hst := hstep m (by omega)
      have htri : |hVal 0 - hVal (m + 1)| ≤ |hVal 0 - hVal m| + |hVal m - hVal (m + 1)| := by
        simpa [sub_add_sub_cancel] using abs_add_le (hVal 0 - hVal m) (hVal m - hVal (m + 1))
      push_cast; linarith
  have htele_all := hteles (L' + 1) le_rfl
  have hhyb0 : hyb 0 = μs := by funext r; simp [hyb]
  have hhybL : hyb (L' + 1) = fun _ ↦ stdGaussPi n := by funext r; simp [hyb, r.isLt]
  have hVal0 : hVal 0 = ∫ z, FG z ∂normalizedSumMeasure (L' + 1) μs := by
    dsimp only [hVal]; rw [hhyb0]
  have hValL : hVal (L' + 1) = ∫ z, FG z ∂stdGaussPi n := by
    dsimp only [hVal]; rw [hhybL, normalizedSumMeasure_stdGaussPi (Nat.succ_pos L')]
  rw [hVal0, hValL] at htele_all
  -- Step 3: Combine `∫ F ∂y = ∫ FG ∂y + ∫ F(1 - G) ∂y ≤ ∫ FG ∂Y + err + ∫ (1 - G) ∂y ≤ ∫ F ∂Y +
  -- ...`
  have hFG_le_Y : ∫ z, FG z ∂normalizedSumMeasure (L' + 1) μs ≤
      ∫ z, funcOfPTFsReal f p z ∂normalizedSumMeasure (L' + 1) μs := by
    refine integral_mono (hFG_int _) (integrable_funcOfPTFsReal _ _ _) fun z ↦ ?_
    calc funcOfPTFsReal f p z * mollifierG d ε p z
        ≤ funcOfPTFsReal f p z * 1 :=
          mul_le_mul_of_nonneg_left (mollifierG_le_one _ _ _ _) (funcOfPTFsReal_nonneg _ _ _)
      _ = funcOfPTFsReal f p z := mul_one _
  have hF_split : ∫ z, funcOfPTFsReal f p z ∂stdGaussPi n ≤
      (∫ z, FG z ∂stdGaussPi n) + ∫ z, (1 - mollifierG d ε p z) ∂stdGaussPi n := by
    have h1mG_int : Integrable (fun z ↦ 1 - mollifierG d ε p z) (stdGaussPi n) := by
      have hG_int : Integrable (mollifierG d ε p) (stdGaussPi n) :=
        Integrable.of_bound (measurable_mollifierG d ε p).aestronglyMeasurable 1
          (Eventually.of_forall fun z ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (mollifierG_nonneg _ _ _ _)]
            exact mollifierG_le_one _ _ _ _)
      exact (integrable_const (1 : ℝ)).sub hG_int
    rw [← integral_add (hFG_int _) h1mG_int]
    refine integral_mono (integrable_funcOfPTFsReal _ _ _) ((hFG_int _).add h1mG_int) fun z ↦ ?_
    dsimp only [FG]
    have hF1 := funcOfPTFsReal_le_one f p z
    have hG1 := mollifierG_le_one d ε p z
    nlinarith
  have htele_ub : (∫ z, FG z ∂stdGaussPi n) - (∫ z, FG z ∂normalizedSumMeasure (L' + 1) μs) ≤
      32 * (k : ℝ) * (d : ℝ) * ((L' + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 4) := by
    have := (abs_le.mp htele_all).1
    linarith
  linarith

/-- **Theorem 3.1** (`thm:cont`, `fool.tex:2-21`): for `0 < ε < 1`, `d ≥ 1`, `R ∈ ℕ`,
`L ≥ 3 · 10^9 · k² d³ R^{15} / ε²` (`L ≥ 1`), and independent `2dR`-moment-matching standard
Gaussian vectors `Y_1, ..., Y_L`, their normalized sum `Y = L⁻¹/² ∑ Y_j` satisfies
`|𝔼[F(Y)] - 𝔼_{y ~ 𝒩(0,1)^n}[F(y)]| ≤ 43008 ε k d³ + 32 k d L · 2^{-R/4}` for every function `F`
of `k` degree-`≤ d` PTFs. -/
theorem thm_cont {n k d R L : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hL : 3000000000 * (k : ℝ) ^ 2 * (d : ℝ) ^ 3 * (R : ℝ) ^ 15 / ε ^ 2 ≤ (L : ℝ))
    (hL1 : 1 ≤ L)
    (f : (Fin k → Bool) → Bool)
    (p : Fin k → MvPolynomial (Fin n) ℝ) (hp : ∀ i, (p i).totalDegree ≤ d)
    (μs : Fin L → Measure (Fin n → ℝ))
    (hμs : ∀ j, IsMomentMatchingGaussian n (2 * d * R) (μs j)) :
    |∫ x, funcOfPTFsReal f p x ∂normalizedSumMeasure L μs -
      ∫ x, funcOfPTFsReal f p x ∂stdGaussPi n| ≤
      43008 * ε * (k : ℝ) * (d : ℝ) ^ 3 +
        32 * (k : ℝ) * (d : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 4) := by
  have : ∀ j, IsProbabilityMeasure (μs j) := fun j ↦ (hμs j).isProb
  have h1 := thm_cont_one_sided hd hε0 hε1 hL hL1 f p hp μs hμs
  have h2 := thm_cont_one_sided hd hε0 hε1 hL hL1 (fun b ↦ !f b) p hp μs hμs
  have hnot_eq : ∀ (ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure ν],
      ∫ x, funcOfPTFsReal (fun b ↦ !f b) p x ∂ν = 1 - ∫ x, funcOfPTFsReal f p x ∂ν := fun ν _ ↦ by
    have hfn : funcOfPTFsReal (fun b ↦ !f b) p = fun x ↦ 1 - funcOfPTFsReal f p x := by
      ext x; exact boolToReal_not _
    rw [hfn, integral_sub (integrable_const _) (integrable_funcOfPTFsReal ν f p),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [hnot_eq (stdGaussPi n), hnot_eq (normalizedSumMeasure L μs)] at h2
  rw [abs_le]; constructor <;> linarith

/-- **Informal Theorem 3.1** (`intro.tex:157-160`): with `R = O(log(kd/ε))` and
`L = poly(k, d, 1/ε)`, the normalized sum `Y = L⁻¹/² ∑_{j=1}^L Y_j` of independent
`2dR`-moment-matching standard Gaussian vectors `ε`-fools every function of `k` degree-`≤ d` PTFs
over Gaussian space. -/
theorem thm_cont_informal {n k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (R L : ℕ), 1 ≤ L ∧
      (R : ℝ) ≤ 200 * Real.log (4 * (k : ℝ) * (d : ℝ) / ε) + 1761 ∧
      (L : ℝ) ≤ (10 : ℝ) ^ 55 * (k : ℝ) ^ 4 * (d : ℝ) ^ 9 / ε ^ 2 *
        (Real.log (4 * (k : ℝ) * (d : ℝ) / ε) + 9) ^ 15 ∧
      ∀ (μs : Fin L → Measure (Fin n → ℝ)),
        (∀ j, IsMomentMatchingGaussian n (2 * d * R) (μs j)) →
        ∀ F ∈ funcOfPTFsFamily n k d,
          |∫ x, boolToReal (F x) ∂normalizedSumMeasure L μs -
            ∫ x, boolToReal (F x) ∂stdGaussPi n| ≤ ε := by
  set ε' : ℝ := ε / (86016 * (k : ℝ) * (d : ℝ) ^ 3)
  have hε'0 : 0 < ε' := by positivity
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hε'1 : ε' < 1 := by
    dsimp only [ε']
    rw [div_lt_one (by positivity)]
    have hkd3 : (1 : ℝ) ≤ (k : ℝ) * (d : ℝ) ^ 3 := by
      have : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd1
      nlinarith
    linarith
  set T : ℝ := 4 * (k : ℝ) * (d : ℝ) / ε
  have hT_ge4 : 4 ≤ T := by
    dsimp only [T]
    rw [le_div_iff₀ hε0]
    have hkd1 : (1 : ℝ) ≤ (k : ℝ) * (d : ℝ) := by nlinarith
    nlinarith
  have hT_pos : 0 < T := by linarith
  have hlogT_ge1 : 1 ≤ Real.log T := by
    have he4 : Real.exp 1 ≤ T := (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hT_ge4
    exact (Real.log_le_log (Real.exp_pos 1) he4).trans_eq' (Real.log_exp 1)
  -- Choose `R := ⌈200 * log T + 1760⌉₊` and `L := ⌈3 · 10^9 · k² d³ R^{15} / ε'²⌉₊`.
  set R : ℕ := Nat.ceil (200 * Real.log T + 1760)
  have hR_ge : 200 * Real.log T + 1760 ≤ (R : ℝ) := Nat.le_ceil _
  have hR_le : (R : ℝ) ≤ 200 * Real.log T + 1761 := by
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 200 * Real.log T + 1760)
    linarith
  have hR_le_scale : (R : ℝ) ≤ 201 * (Real.log T + 9) := by linarith
  set Lraw : ℝ := 3000000000 * (k : ℝ) ^ 2 * (d : ℝ) ^ 3 * (R : ℝ) ^ 15 / ε' ^ 2
  have hLraw_pos : 0 < Lraw := by
    have hRpos : (0 : ℝ) < (R : ℝ) := by linarith
    positivity
  set L : ℕ := Nat.ceil Lraw
  have hL_ge : Lraw ≤ (L : ℝ) := Nat.le_ceil _
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; rw [h0, Nat.cast_zero] at hL_ge; linarith)
  have hL_le_2 : (L : ℝ) ≤ 2 * Lraw := by
    have hLraw_ge1 : 1 ≤ Lraw := by
      have hR1 : (1 : ℝ) ≤ (R : ℝ) := by linarith
      have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 * (d : ℝ) ^ 3 * (R : ℝ) ^ 15 := by
        have ha : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1
        have hb : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd1
        have hc : (1 : ℝ) ≤ (R : ℝ) ^ 15 := one_le_pow₀ hR1
        nlinarith [mul_le_mul ha hb (by norm_num) (by positivity)]
      have hε'sq : ε' ^ 2 ≤ 1 := by nlinarith
      dsimp only [Lraw]
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have := Nat.ceil_lt_add_one hLraw_pos.le
    linarith
  have hLraw_eq : Lraw =
      (3000000000 * 86016 ^ 2 : ℝ) * (k : ℝ) ^ 4 * (d : ℝ) ^ 9 * (R : ℝ) ^ 15 / ε ^ 2 := by
    dsimp only [Lraw, ε']
    field_simp [hε0.ne', (show (k : ℝ) ≠ 0 by positivity), (show (d : ℝ) ≠ 0 by positivity)]
  have hL_bound : (L : ℝ) ≤ (10 : ℝ) ^ 55 * (k : ℝ) ^ 4 * (d : ℝ) ^ 9 / ε ^ 2 *
      (Real.log T + 9) ^ 15 := by
    have hR15 : (R : ℝ) ^ 15 ≤ (201 : ℝ) ^ 15 * (Real.log T + 9) ^ 15 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hR_le_scale 15
    have hconst : 2 * (3000000000 * 86016 ^ 2 : ℝ) * (201 : ℝ) ^ 15 ≤ (10 : ℝ) ^ 55 := by
      norm_num
    calc (L : ℝ) ≤ 2 * Lraw := hL_le_2
      _ = 2 * (3000000000 * 86016 ^ 2 : ℝ) * (k : ℝ) ^ 4 * (d : ℝ) ^ 9 * (R : ℝ) ^ 15 / ε ^ 2 := by
          rw [hLraw_eq]; ring
      _ ≤ 2 * (3000000000 * 86016 ^ 2 : ℝ) * (k : ℝ) ^ 4 * (d : ℝ) ^ 9 *
            ((201 : ℝ) ^ 15 * (Real.log T + 9) ^ 15) / ε ^ 2 := by gcongr
      _ = (2 * (3000000000 * 86016 ^ 2 : ℝ) * (201 : ℝ) ^ 15) *
            ((k : ℝ) ^ 4 * (d : ℝ) ^ 9 / ε ^ 2 * (Real.log T + 9) ^ 15) := by ring
      _ ≤ (10 : ℝ) ^ 55 * ((k : ℝ) ^ 4 * (d : ℝ) ^ 9 / ε ^ 2 * (Real.log T + 9) ^ 15) := by gcongr
      _ = (10 : ℝ) ^ 55 * (k : ℝ) ^ 4 * (d : ℝ) ^ 9 / ε ^ 2 * (Real.log T + 9) ^ 15 := by ring
  refine ⟨R, L, hL1, hR_le, hL_bound, fun μs hμs F hF ↦ ?_⟩
  rcases hF with ⟨p, f, hp, rfl⟩
  have hmain := thm_cont hd hε'0 hε'1 hL_ge hL1 f p hp μs hμs
  have hterm1 : 43008 * ε' * (k : ℝ) * (d : ℝ) ^ 3 = ε / 2 := by
    dsimp only [ε']
    field_simp [(show (k : ℝ) ≠ 0 by positivity), (show (d : ℝ) ≠ 0 by positivity)]
    norm_num
  have hterm2 : 32 * (k : ℝ) * (d : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 4) ≤ ε / 2 := by
    have hlogT_le_T : Real.log T ≤ T := (Real.log_le_sub_one_of_pos hT_pos).trans (by linarith)
    have hR_le_641T : (R : ℝ) ≤ 641 * T := by linarith
    have hR15_le : (R : ℝ) ^ 15 ≤ (641 : ℝ) ^ 15 * T ^ 15 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hR_le_641T 15
    have hkd_le_T10 : (k : ℝ) ^ 5 * (d : ℝ) ^ 10 / ε ^ 3 ≤ T ^ 10 := by
      have hk_le : (k : ℝ) ^ 5 ≤ (k : ℝ) ^ 10 := pow_le_pow_right₀ hk1 (by norm_num)
      have hεinv1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1.le
      have hε_le : (ε⁻¹) ^ 3 ≤ (ε⁻¹) ^ 10 := pow_le_pow_right₀ hεinv1 (by norm_num)
      have h4_ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ 10 := by norm_num
      have hT10 : T ^ 10 = (4 : ℝ) ^ 10 * (k : ℝ) ^ 10 * (d : ℝ) ^ 10 * (ε⁻¹) ^ 10 := by
        dsimp only [T]; rw [div_eq_mul_inv, mul_pow, mul_pow, mul_pow]
      rw [hT10, div_eq_mul_inv, ← inv_pow]
      calc (k : ℝ) ^ 5 * (d : ℝ) ^ 10 * (ε⁻¹) ^ 3
          ≤ (k : ℝ) ^ 10 * (d : ℝ) ^ 10 * (ε⁻¹) ^ 10 := by gcongr
        _ = 1 * ((k : ℝ) ^ 10 * (d : ℝ) ^ 10 * (ε⁻¹) ^ 10) := (one_mul _).symm
        _ ≤ (4 : ℝ) ^ 10 * ((k : ℝ) ^ 10 * (d : ℝ) ^ 10 * (ε⁻¹) ^ 10) := by gcongr
        _ = (4 : ℝ) ^ 10 * (k : ℝ) ^ 10 * (d : ℝ) ^ 10 * (ε⁻¹) ^ 10 := by ring
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2 := by
        rw [sq, ← Real.exp_add]
        have : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
        rw [this]; exact Real.exp_one_lt_d9.le.trans (by norm_num)
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have h2_ge_exp : Real.exp ((R : ℝ) / 8) ≤ (2 : ℝ) ^ ((R : ℝ) / 4) := by
      calc Real.exp ((R : ℝ) / 8)
          = Real.exp ((1 / 2 : ℝ) * ((R : ℝ) / 4)) := by ring_nf
        _ = (Real.exp (1 / 2 : ℝ)) ^ ((R : ℝ) / 4) := Real.exp_mul _ _
        _ ≤ (2 : ℝ) ^ ((R : ℝ) / 4) :=
          Real.rpow_le_rpow (Real.exp_pos _).le hexp_half (by positivity)
    have h2_ge_prod : (2 : ℝ) ^ 220 * T ^ 25 ≤ (2 : ℝ) ^ ((R : ℝ) / 4) := by
      have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2_220 : (2 : ℝ) ^ 220 ≤ Real.exp 220 := by
        calc (2 : ℝ) ^ 220 ≤ (Real.exp 1) ^ 220 := pow_le_pow_left₀ (by norm_num) h2_le_e 220
          _ = Real.exp (220 * 1) := (Real.exp_nat_mul 1 220).symm
          _ = Real.exp 220 := by ring_nf
      have hT25 : T ^ 25 = Real.exp (25 * Real.log T) := by
        rw [show (25 : ℝ) * Real.log T = ((25 : ℕ) : ℝ) * Real.log T by norm_num,
          Real.exp_nat_mul, Real.exp_log hT_pos]
      calc (2 : ℝ) ^ 220 * T ^ 25
          ≤ Real.exp 220 * Real.exp (25 * Real.log T) := by rw [← hT25]; gcongr
        _ = Real.exp (25 * Real.log T + 220) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp ((R : ℝ) / 8) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ (2 : ℝ) ^ ((R : ℝ) / 4) := h2_ge_exp
    have hnum_le : 64 * (k : ℝ) * (d : ℝ) * (L : ℝ) / ε ≤ (2 : ℝ) ^ ((R : ℝ) / 4) := by
      have hconst2 : 128 * (3000000000 * 86016 ^ 2 : ℝ) * (641 : ℝ) ^ 15 ≤ (2 : ℝ) ^ 220 := by
        norm_num
      calc 64 * (k : ℝ) * (d : ℝ) * (L : ℝ) / ε
          ≤ 64 * (k : ℝ) * (d : ℝ) * (2 * Lraw) / ε := by gcongr
        _ = 128 * (3000000000 * 86016 ^ 2 : ℝ) * ((k : ℝ) ^ 5 * (d : ℝ) ^ 10 / ε ^ 3) *
              (R : ℝ) ^ 15 := by rw [hLraw_eq]; ring
        _ ≤ 128 * (3000000000 * 86016 ^ 2 : ℝ) * T ^ 10 * ((641 : ℝ) ^ 15 * T ^ 15) := by gcongr
        _ = (128 * (3000000000 * 86016 ^ 2 : ℝ) * (641 : ℝ) ^ 15) * T ^ 25 := by ring
        _ ≤ (2 : ℝ) ^ 220 * T ^ 25 := by gcongr
        _ ≤ (2 : ℝ) ^ ((R : ℝ) / 4) := h2_ge_prod
    have hneg_rpow : (2 : ℝ) ^ (-(R : ℝ) / 4) = ((2 : ℝ) ^ ((R : ℝ) / 4))⁻¹ := by
      rw [show -(R : ℝ) / 4 = -((R : ℝ) / 4) by ring, Real.rpow_neg (by norm_num)]
    rw [hneg_rpow, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
    rw [div_le_iff₀ hε0] at hnum_le
    linarith
  change |∫ x, funcOfPTFsReal f p x ∂normalizedSumMeasure L μs -
    ∫ x, funcOfPTFsReal f p x ∂stdGaussPi n| ≤ ε
  linarith

end Papers.arxiv_2504_10904
