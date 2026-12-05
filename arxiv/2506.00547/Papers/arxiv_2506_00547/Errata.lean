module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan B. Hill, "Symmetrization for high
   dimensional dependent random variables", arXiv:2506.00547v1, https://arxiv.org/abs/2506.00547v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2506_00547.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Source Discrepancy Counterexamples

Compiling formal counterexamples witnessing mathematical discrepancies in `arXiv:2506.00547v1`
(standard Lean axioms only):

1. `erratum_prop21_unbounded_multiplier`: Proposition 2.1 (`\label{prop:symm_dep_convex_bound}`)
   omits $|\varepsilon_l| \le 1$ a.s. in its second (desymmetrization) inequality.
2. `erratum_prop22_desymmetrization_tail`: Proposition 2.2 (`\label{prop:symm_dep_convex_unbound}`)
   uses $\mathcal{R}_{n,2}'$ instead of the symmetrized tail remainder $\tilde{\mathcal{R}}_{n,2}'$
   in its second inequality (and omits the factor of $2$ on $\mathcal{R}_{n,1}'$).
3. `erratum_hoeffding_qth_moment_const`: Section 3 omits the $q$-dependent moment/Gamma constant
   in the conditional Hoeffding $q$-th moment bound for $q = 4$.
4. `erratum_remainder_scaling_factor`: Remark 2.2, Theorem 3.1, and Corollary 3.2 attach a
   spurious $n^{-q/2}$ factor to $\mathcal{R}_n$ and $\mathcal{R}_{n,1}'$ for $\psi(x) = x^q$.
5. `erratum_cor32_rates`, `erratum_cor32_truncation_lower_growth`: Corollary 3.2 blocking rate
   $o(\rho_n + \rho_n^*)$ under $\mathcal{U}_n = o(n^{1/2})$, Case (a) dimension exponent
   $g_n^{-1}$ vs $g_n^{-r/(r-1)}$, and necessity of lower truncation growth alongside
   $\mathcal{U}_n = o(n^{1/2})$.
6. `erratum_exp_rpow_nonconvex`: Section 2 claims $\exp(a x^b) - 1$ is convex on $[0, \infty)$ for
   all $a, b > 0$, which fails when $0 < b < 1$.

## Main declarations

- `erratum_prop21_unbounded_multiplier`: counterexample to Proposition 2.1 without
  $|\varepsilon_l| \le 1$.
- `erratum_prop22_desymmetrization_tail`: counterexample to Proposition 2.2 with
  $\mathcal{R}_{n,2}'$ in place of $\tilde{\mathcal{R}}_{n,2}'$.
- `erratum_hoeffding_qth_moment_const`: counterexample to the Section 3 conditional Hoeffding
  $q$-th moment inequality at $q = 4$.
- `erratum_remainder_scaling_factor`: exact evaluations of `boundedRemainder` and
  `truncationBlockingRemainder` for $\psi(x) = x^q$ showing absence of $n^{-q/2}$.
- `erratum_cor32_rates`: asymptotic counterexamples for Corollary 3.2 blocking scaling and the
  Case (a) $g_n^{-1}$ rate.
- `erratum_cor32_truncation_lower_growth`: counterexamples showing $\mathcal{U}_n \to \infty$ and
  $\mathcal{U}_n = o(n^{1/2})$ alone do not imply $o(1 / g_n)$ tail bounds in Corollary 3.2.
- `erratum_exp_rpow_nonconvex`: non-convexity of $x \mapsto \exp(x^{1/2}) - 1$ on $[0, \infty)$.

## Source correspondence

`symm_convex_dep_v12.tex`: Section 2 (`\label{sec:symm}`),
Proposition 2.1 (`\label{prop:symm_dep_convex_bound}`), Remark 2.2, Proposition 2.2
(`\label{prop:symm_dep_convex_unbound}`), Section 3 conditional Hoeffding bound, Theorem 3.1
(`\label{th:max_mom}`), Corollary 3.2 (`\label{cor:max_mom}`).

## Formalization notes

Documents all source discrepancies in `README.md#formalization-notes`.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Asymptotics
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2506_00547

/-! ### 1. Finite Uniform Probability Space Helpers -/

section FiniteUniform

private def uniformProb (Ω : Type*) [Fintype Ω] [MeasurableSpace Ω] : Measure Ω :=
  ((Fintype.card Ω : ℝ≥0∞)⁻¹) • Measure.count

private instance instIsProbabilityMeasureUniformProb (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] : IsProbabilityMeasure (uniformProb Ω) where
  measure_univ := by
    rw [uniformProb, smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      ENat.toENNReal_coe, smul_eq_mul]
    have hpos : 0 < Fintype.card Ω := Fintype.card_pos
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _)

private lemma integral_uniformProb {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (f : Ω → ℝ) :
    ∫ ω, f ω ∂(uniformProb Ω) = (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, f ω := by
  rw [uniformProb, integral_smul_measure, integral_count, smul_eq_mul]
  simp [ENNReal.toReal_inv]

private lemma uniformProb_bool_prod_pi :
    uniformProb (Bool × (Fin 2 → Bool)) =
      (uniformProb Bool).prod (Measure.pi fun _ : Fin 2 ↦ uniformProb Bool) := by
  refine Measure.ext_of_singleton fun ⟨a, f⟩ ↦ ?_
  have hsing : ({f} : Set (Fin 2 → Bool)) = Set.univ.pi fun l ↦ {f l} := by
    ext g; simp [funext_iff]
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, hsing, Measure.pi_pi, ← hsing,
    Set.singleton_prod_singleton]
  simp only [Fin.prod_univ_two, uniformProb, smul_apply, Measure.count_singleton, smul_eq_mul,
    mul_one, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    Nat.reducePow, Nat.cast_ofNat]
  rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

private lemma iIndepFun_prod_snd {Ω₁ Ω₂ ι E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace E] {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁] {μ₂ : Measure Ω₂}
    [SFinite μ₂] {Y : ι → Ω₂ → E} (hY : iIndepFun Y μ₂) :
    iIndepFun (fun i (ω : Ω₁ × Ω₂) ↦ Y i ω.2) (μ₁.prod μ₂) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hY ⊢
  intro S sets hsets
  have hinter : (⋂ i ∈ S, (fun ω : Ω₁ × Ω₂ ↦ Y i ω.2) ⁻¹' sets i) =
      Set.univ ×ˢ (⋂ i ∈ S, Y i ⁻¹' sets i) := by
    ext ⟨_, _⟩; simp
  have hpre : ∀ i ∈ S, (fun ω : Ω₁ × Ω₂ ↦ Y i ω.2) ⁻¹' sets i =
      Set.univ ×ˢ (Y i ⁻¹' sets i) := fun i _ ↦ by ext ⟨_, _⟩; simp
  rw [hinter, Measure.prod_prod, measure_univ, one_mul, hY S hsets]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [hpre i hi, Measure.prod_prod, measure_univ, one_mul]

private lemma uniformProb_real_pos {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {s : Set Ω} {ω₀ : Ω} (hω₀ : ω₀ ∈ s) :
    0 < (uniformProb Ω).real s := by
  have hne : Nonempty Ω := ⟨ω₀⟩
  rw [measureReal_def, uniformProb, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv]
  have hcard : 0 < ((Fintype.card Ω : ℝ≥0∞)).toReal := by
    rw [ENNReal.toReal_natCast, Nat.cast_pos]
    exact Fintype.card_pos
  have hcnt : 0 < (Measure.count s).toReal := by
    rw [Measure.count_apply_finite s (Set.toFinite s)]
    simp only [ENNReal.toReal_natCast, Nat.cast_pos, Finset.card_pos, Finite.toFinset_nonempty]
    exact ⟨ω₀, hω₀⟩
  positivity

private lemma kolmogorovMaxDist_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℕ} [NeZero p] (X Y : Fin p → Ω → ℝ) :
    kolmogorovMaxDist μ X Y ≤ 1 := by
  refine csSup_le ⟨|μ.real {ω | coordMaxAbs (fun i ↦ X i ω) ≤ 0} -
      μ.real {ω | coordMaxAbs (fun i ↦ Y i ω) ≤ 0}|, 0, le_rfl, rfl⟩ ?_
  rintro d ⟨z, _, rfl⟩
  have h1 : 0 ≤ μ.real {ω | coordMaxAbs (fun i ↦ X i ω) ≤ z} := measureReal_nonneg
  have h2 : μ.real {ω | coordMaxAbs (fun i ↦ X i ω) ≤ z} ≤ 1 := by
    have hle := measureReal_mono (μ := μ) (subset_univ {ω | coordMaxAbs (fun i ↦ X i ω) ≤ z})
      (measure_ne_top μ _)
    simpa [Measure.real] using hle
  have h3 : 0 ≤ μ.real {ω | coordMaxAbs (fun i ↦ Y i ω) ≤ z} := measureReal_nonneg
  have h4 : μ.real {ω | coordMaxAbs (fun i ↦ Y i ω) ≤ z} ≤ 1 := by
    have hle := measureReal_mono (μ := μ) (subset_univ {ω | coordMaxAbs (fun i ↦ Y i ω) ≤ z})
      (measure_ne_top μ _)
    simpa [Measure.real] using hle
  rw [abs_le]
  constructor <;> linarith

end FiniteUniform

/-! ### 2. Counterexample 1: Unbounded Multipliers in Proposition 2.1 -/

section Prop21Counterexample

private def obsProp21 : Fin 1 → Fin (2 * 1) → (Bool × (Fin 2 → Bool)) → ℝ :=
  fun _ _ ω ↦ if ω.1 then 1 else -1

private def multProp21 : Fin 2 → (Bool × (Fin 2 → Bool)) → ℝ :=
  fun l ω ↦ if ω.2 l then 10 else -10

/-- Counterexample to the second (desymmetrization) inequality of Proposition 2.1
(`\label{prop:symm_dep_convex_bound}`, lines 341–351 & 826–834) when $|\varepsilon_l| \le 1$ is
omitted: with $p = 1$, $N = 2$, $b = 1$ ($n = 2$, $b_n \in \{1, \dots, n - 1\}$), $U = 1$,
$\psi(x) = x^2$, zero-mean non-degenerate $x_{1,t} \in \{-1, +1\}$, and independent unbounded
multipliers $\varepsilon_0, \varepsilon_1 \in \{-10, +10\}$, the sample second moment is $1$, the
symmetrized second moment is $50$, and $2\mathcal{R}_2 \le 4 < 50$. -/
theorem erratum_prop21_unbounded_multiplier :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (x : Fin 1 → Fin (2 * 1) → Ω → ℝ) (ε : Fin 2 → Ω → ℝ),
      iIndepFun ε μ ∧
      IndepFun (fun ω t ↦ x 0 t ω) (fun ω l ↦ ε l ω) μ ∧
      (∀ t, ∫ ω, x 0 t ω ∂μ = 0) ∧
      (∀ t, 0 < μ.real {ω | x 0 t ω = 1} ∧ 0 < μ.real {ω | x 0 t ω = -1}) ∧
      (∀ i t ω, |x i t ω| ≤ 1) ∧
      (∫ ω, (coordMaxAbs (fun i ↦ sampleMean x i ω)) ^ 2 ∂μ = 1) ∧
      (∫ ω, (coordMaxAbs (fun i ↦ symmSampleMean x ε i ω)) ^ 2 ∂μ = 50) ∧
      (∀ XGauss : Fin 1 → Ω → ℝ,
        boundedRemainder (kolmogorovMaxDist μ (normPartialSum x) XGauss)
          (kolmogorovMaxDist μ (normBlockPartialSum x ε) XGauss)
          1 (2 * 1) (fun u : ℝ ↦ (2 : ℝ) * u ^ ((2 : ℝ) - 1)) ≤ 2) ∧
      (∀ XGauss : Fin 1 → Ω → ℝ,
        let R := boundedRemainder (kolmogorovMaxDist μ (normPartialSum x) XGauss)
          (kolmogorovMaxDist μ (normBlockPartialSum x ε) XGauss)
          1 (2 * 1) (fun u : ℝ ↦ (2 : ℝ) * u ^ ((2 : ℝ) - 1))
        (∫ ω, (coordMaxAbs (fun i ↦ sampleMean x i ω)) ^ 2 ∂μ) + 2 * R <
          (∫ ω, (coordMaxAbs (fun i ↦ symmSampleMean x ε i ω)) ^ 2 ∂μ) + R) := by
  refine ⟨Bool × (Fin 2 → Bool), inferInstance, inferInstance,
    uniformProb (Bool × (Fin 2 → Bool)), inferInstance, obsProp21, multProp21,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hcomp : iIndepFun (fun l (f : Fin 2 → Bool) ↦ if f l then (10 : ℝ) else -10)
        (Measure.pi fun _ : Fin 2 ↦ uniformProb Bool) :=
      iIndepFun_pi (X := fun (_ : Fin 2) (b : Bool) ↦ if b then (10 : ℝ) else -10)
        (fun _ ↦ Measurable.of_discrete.aemeasurable)
    rw [uniformProb_bool_prod_pi]
    exact iIndepFun_prod_snd hcomp
  · rw [uniformProb_bool_prod_pi]
    exact indepFun_prod (X := fun b : Bool ↦ fun (_ : Fin (2 * 1)) ↦ if b then (1 : ℝ) else -1)
      (Y := fun (f : Fin 2 → Bool) l ↦ if f l then (10 : ℝ) else -10)
      Measurable.of_discrete Measurable.of_discrete
  · intro t
    rw [integral_uniformProb, Fintype.sum_prod_type]
    simp_rw [← (piFinTwoEquiv fun _ : Fin 2 ↦ Bool).symm.sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool]
    simp only [obsProp21]
    norm_num
  · intro t
    exact ⟨uniformProb_real_pos (by simp [obsProp21] :
        (true, fun _ : Fin 2 ↦ true) ∈ {ω | obsProp21 0 t ω = 1}),
      uniformProb_real_pos (by simp [obsProp21] :
        (false, fun _ : Fin 2 ↦ true) ∈ {ω | obsProp21 0 t ω = -1})⟩
  · intro i t ω
    fin_cases i
    fin_cases t <;> rcases ω with ⟨_ | _, _⟩ <;> simp [obsProp21]
  · rw [integral_uniformProb, Fintype.sum_prod_type]
    simp_rw [← (piFinTwoEquiv fun _ : Fin 2 ↦ Bool).symm.sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool]
    simp [coordMaxAbs_def, sampleMean_apply, obsProp21]
    norm_num
  · rw [integral_uniformProb, Fintype.sum_prod_type]
    simp_rw [← (piFinTwoEquiv fun _ : Fin 2 ↦ Bool).symm.sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool]
    simp only [coordMaxAbs_def, symmSampleMean_apply, blockSum_apply, Finset.univ_unique,
      Fin.default_eq_zero, Fin.isValue, Finset.sup'_singleton, Fin.sum_univ_two, obsProp21,
      multProp21, piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one,
      Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.reduceMul,
      Nat.reducePow, Nat.cast_ofNat]
    norm_num
  · intro XGauss
    have hloss : HasLossDeriv (fun u : ℝ ↦ u ^ (2 : ℝ))
        (fun u : ℝ ↦ (2 : ℝ) * u ^ ((2 : ℝ) - 1)) :=
      hasLossDeriv_rpow (by norm_num)
    rw [boundedRemainder_eq (by norm_num : 1 ≤ 2 * 1) (by norm_num : (0 : ℝ) ≤ 1) hloss]
    have hρ1 := kolmogorovMaxDist_le_one (μ := uniformProb (Bool × (Fin 2 → Bool)))
      (normPartialSum obsProp21) XGauss
    have hρ2 := kolmogorovMaxDist_le_one (μ := uniformProb (Bool × (Fin 2 → Bool)))
      (normBlockPartialSum obsProp21 multProp21) XGauss
    norm_num
    linarith
  · intro XGauss
    dsimp only
    have hloss : HasLossDeriv (fun u : ℝ ↦ u ^ (2 : ℝ))
        (fun u : ℝ ↦ (2 : ℝ) * u ^ ((2 : ℝ) - 1)) :=
      hasLossDeriv_rpow (by norm_num)
    have hR_nonneg : 0 ≤ boundedRemainder
        (kolmogorovMaxDist (uniformProb (Bool × (Fin 2 → Bool))) (normPartialSum obsProp21) XGauss)
        (kolmogorovMaxDist (uniformProb (Bool × (Fin 2 → Bool)))
          (normBlockPartialSum obsProp21 multProp21) XGauss)
        1 (2 * 1) (fun u : ℝ ↦ (2 : ℝ) * u ^ ((2 : ℝ) - 1)) :=
      boundedRemainder_nonneg (kolmogorovMaxDist_nonneg _ _) (kolmogorovMaxDist_nonneg _ _)
        (by norm_num) (by norm_num) hloss
    have hR_le : boundedRemainder
        (kolmogorovMaxDist (uniformProb (Bool × (Fin 2 → Bool))) (normPartialSum obsProp21) XGauss)
        (kolmogorovMaxDist (uniformProb (Bool × (Fin 2 → Bool)))
          (normBlockPartialSum obsProp21 multProp21) XGauss)
        1 (2 * 1) (fun u : ℝ ↦ (2 : ℝ) * u ^ ((2 : ℝ) - 1)) ≤ 2 := by
      rw [boundedRemainder_eq (by norm_num : 1 ≤ 2 * 1) (by norm_num : (0 : ℝ) ≤ 1) hloss]
      have hρ1 := kolmogorovMaxDist_le_one (μ := uniformProb (Bool × (Fin 2 → Bool)))
        (normPartialSum obsProp21) XGauss
      have hρ2 := kolmogorovMaxDist_le_one (μ := uniformProb (Bool × (Fin 2 → Bool)))
        (normBlockPartialSum obsProp21 multProp21) XGauss
      norm_num
      linarith
    have h1 : ∫ ω, (coordMaxAbs (fun i ↦ sampleMean obsProp21 i ω)) ^ 2 ∂
        uniformProb (Bool × (Fin 2 → Bool)) = 1 := by
      rw [integral_uniformProb, Fintype.sum_prod_type]
      simp_rw [← (piFinTwoEquiv fun _ : Fin 2 ↦ Bool).symm.sum_comp, Fintype.sum_prod_type,
        Fintype.sum_bool]
      simp [coordMaxAbs_def, sampleMean_apply, obsProp21]
      norm_num
    have h2 : ∫ ω, (coordMaxAbs (fun i ↦ symmSampleMean obsProp21 multProp21 i ω)) ^ 2 ∂
        uniformProb (Bool × (Fin 2 → Bool)) = 50 := by
      rw [integral_uniformProb, Fintype.sum_prod_type]
      simp_rw [← (piFinTwoEquiv fun _ : Fin 2 ↦ Bool).symm.sum_comp, Fintype.sum_prod_type,
        Fintype.sum_bool]
      simp only [coordMaxAbs_def, symmSampleMean_apply, blockSum_apply, Finset.univ_unique,
        Fin.default_eq_zero, Fin.isValue, Finset.sup'_singleton, Fin.sum_univ_two, obsProp21,
        multProp21, piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one,
        Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.reduceMul,
        Nat.reducePow, Nat.cast_ofNat]
      norm_num
    linarith

end Prop21Counterexample

/-! ### 3. Counterexample 2: Tail Remainder in Proposition 2.2 -/

section Prop22Counterexample

private def obsProp22 : Fin 1 → Fin (2 * 1) → (Bool × (Fin 2 → Bool)) → ℝ :=
  fun _ t ω ↦ (if t.1 = 0 then 2 else -2) * (if ω.1 then 1 else -1)

private def radProd : Fin 2 → (Bool × (Fin 2 → Bool)) → ℝ :=
  fun l ω ↦ if ω.2 l then 1 else -1

private lemma iIndepFun_radProd :
    iIndepFun radProd (uniformProb (Bool × (Fin 2 → Bool))) := by
  have hcomp : iIndepFun (fun l (f : Fin 2 → Bool) ↦ if f l then (1 : ℝ) else -1)
      (Measure.pi fun _ : Fin 2 ↦ uniformProb Bool) :=
    iIndepFun_pi (X := fun (_ : Fin 2) (b : Bool) ↦ if b then (1 : ℝ) else -1)
      (fun _ ↦ Measurable.of_discrete.aemeasurable)
  rw [uniformProb_bool_prod_pi]
  exact iIndepFun_prod_snd hcomp

private def swapProdFin2 : Bool × (Fin 2 → Bool) ≃ Bool × (Fin 2 → Bool) where
  toFun ω := (ω.1, fun i ↦ if i = 0 then ω.2 1 else ω.2 0)
  invFun ω := (ω.1, fun i ↦ if i = 0 then ω.2 1 else ω.2 0)
  left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun i ↦ by fin_cases i <;> rfl)
  right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun i ↦ by fin_cases i <;> rfl)

private lemma map_swapProdFin2 :
    Measure.map swapProdFin2 (uniformProb (Bool × (Fin 2 → Bool))) =
      uniformProb (Bool × (Fin 2 → Bool)) := by
  refine Measure.ext_of_singleton fun ω ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton ω)]
  have hpre : swapProdFin2 ⁻¹' {ω} = {swapProdFin2.symm ω} := by
    ext z; simp [Equiv.eq_symm_apply]
  rw [hpre, uniformProb, smul_apply, smul_apply, Measure.count_singleton, Measure.count_singleton]

private lemma identDistrib_radProd :
    ∀ l : Fin 2, IdentDistrib (radProd l) (radProd 0)
      (uniformProb (Bool × (Fin 2 → Bool))) (uniformProb (Bool × (Fin 2 → Bool))) := by
  intro l
  fin_cases l
  · exact IdentDistrib.refl Measurable.of_discrete.aemeasurable
  · refine ⟨Measurable.of_discrete.aemeasurable, Measurable.of_discrete.aemeasurable, ?_⟩
    have hcomp : radProd 1 ∘ swapProdFin2 = radProd 0 := rfl
    calc Measure.map (radProd 1) (uniformProb (Bool × (Fin 2 → Bool)))
        = Measure.map (radProd 1)
            (Measure.map swapProdFin2 (uniformProb (Bool × (Fin 2 → Bool)))) := by
          rw [map_swapProdFin2]
      _ = Measure.map (radProd 1 ∘ swapProdFin2) (uniformProb (Bool × (Fin 2 → Bool))) :=
          Measure.map_map Measurable.of_discrete Measurable.of_discrete
      _ = Measure.map (radProd 0) (uniformProb (Bool × (Fin 2 → Bool))) := by
          rw [hcomp]

private lemma integral_radProd (l : Fin 2) :
    ∫ ω, radProd l ω ∂(uniformProb (Bool × (Fin 2 → Bool))) = 0 := by
  rw [integral_uniformProb, Fintype.sum_prod_type]
  simp_rw [← (piFinTwoEquiv fun _ : Fin 2 ↦ Bool).symm.sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool]
  fin_cases l <;> simp [radProd]

private lemma integral_sq_radProd (l : Fin 2) :
    ∫ ω, (radProd l ω) ^ 2 ∂(uniformProb (Bool × (Fin 2 → Bool))) = 1 := by
  have hsq : ∀ ω, (radProd l ω) ^ 2 = 1 := fun ω ↦ by
    rcases ω with ⟨_, f⟩; by_cases h : f l <;> simp [radProd, h]
  simp [hsq]

private lemma abs_radProd_le_one (l : Fin 2) (ω : Bool × (Fin 2 → Bool)) :
    |radProd l ω| ≤ 1 := by
  rcases ω with ⟨_, f⟩; by_cases h : f l <;> simp [radProd, h]

/-- Counterexample to the second inequality of Proposition 2.2
(`\label{prop:symm_dep_convex_unbound}`, lines 461–478) when $\mathcal{R}_{n,2}'$ is used in
place of the symmetrized tail remainder $\tilde{\mathcal{R}}_{n,2}'$: with $p = 1$, $N = 2$,
$b = 1$, $U = 1$, $r = 2$, $\psi(x) = x^2$, zero-mean non-degenerate $x_{1,0} = 2Z$,
$x_{1,1} = -2Z$ ($Z \in \{-1, +1\}$), iid Rademacher $\varepsilon_0, \varepsilon_1$, and any
process $\boldsymbol{X}_2$ (e.g. $\boldsymbol{X}_2 = 0 \sim N(0, \mathbb{E}\mathcal{X}_2^2)$),
we have $\bar{x}_{1,2} = 0$ so $\mathcal{R}_{2,2}' = 0$ and $\mathcal{R}_{2,1}' \le 2$, while
$\frac{1}{2}\mathbb{E}(2|\frac{1}{2}\sum_l \varepsilon_l \mathcal{S}_{2,l}(1)|)^2 = 4$, giving
$2\mathcal{R}_{2,1}' \le 2 + \mathcal{R}_{2,1}' < 4 + \mathcal{R}_{2,1}'$. -/
theorem erratum_prop22_desymmetrization_tail :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (x : Fin 1 → Fin (2 * 1) → Ω → ℝ)
      (ε : Fin 2 → Ω → ℝ),
      iIndepFun ε μ ∧
      (∀ l, IdentDistrib (ε l) (ε 0) μ μ) ∧
      IndepFun (fun ω t ↦ x 0 t ω) (fun ω l ↦ ε l ω) μ ∧
      (∀ l, ∫ ω, ε l ω ∂μ = 0) ∧
      (∀ l, ∫ ω, (ε l ω) ^ 2 ∂μ = 1) ∧
      (∀ l ω, |ε l ω| ≤ 1) ∧
      (∀ t, ∫ ω, x 0 t ω ∂μ = 0) ∧
      (∀ t, 0 < μ.real {ω | x 0 t ω = 2} ∧ 0 < μ.real {ω | x 0 t ω = -2}) ∧
      (sampleMean x 0 = 0) ∧
      (truncationTailRemainder μ x (fun u ↦ u ^ 2) 1 2 = 0) ∧
      (∀ XGauss : Fin 1 → Ω → ℝ,
        let R1 := truncationBlockingRemainder (kolmogorovMaxDist μ (normPartialSum x) XGauss)
          (kolmogorovMaxDist μ (normBlockPartialSum x ε) XGauss)
          1 (2 * 1) (fun u : ℝ ↦ (2 : ℝ) * u ^ ((2 : ℝ) - 1))
        let R2 := truncationTailRemainder μ x (fun u ↦ u ^ 2) 1 2
        (1 / 2 : ℝ) * (∫ ω, (2 * coordMaxAbs (fun i ↦ sampleMean x i ω)) ^ 2 ∂μ) +
            2 * (R1 + R2) <
          (1 / 2 : ℝ) * (∫ ω, (2 * coordMaxAbs (fun i ↦ symmSampleMean x ε i ω)) ^ 2 ∂μ) +
            R1 + R2) := by
  refine ⟨Bool × (Fin 2 → Bool), inferInstance, inferInstance,
    uniformProb (Bool × (Fin 2 → Bool)), inferInstance, obsProp22, radProd,
    iIndepFun_radProd, identDistrib_radProd, ?_, integral_radProd, integral_sq_radProd,
    abs_radProd_le_one, ?_, ?_, ?_, ?_, ?_⟩
  · rw [uniformProb_bool_prod_pi]
    exact indepFun_prod
      (X := fun b : Bool ↦ fun (t : Fin (2 * 1)) ↦ (if t.1 = 0 then (2 : ℝ) else -2) *
        (if b then 1 else -1))
      (Y := fun (f : Fin 2 → Bool) l ↦ if f l then (1 : ℝ) else -1)
      Measurable.of_discrete Measurable.of_discrete
  · intro t
    rw [integral_uniformProb, Fintype.sum_prod_type]
    simp_rw [← (piFinTwoEquiv fun _ : Fin 2 ↦ Bool).symm.sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool]
    fin_cases t <;> simp [obsProp22] <;> norm_num
  · intro t
    have hmem_pos : (if t.1 = 0 then true else false, fun _ : Fin 2 ↦ true) ∈
        {ω : Bool × (Fin 2 → Bool) | obsProp22 0 t ω = 2} := by
      fin_cases t <;> simp [obsProp22]
    have hmem_neg : (if t.1 = 0 then false else true, fun _ : Fin 2 ↦ true) ∈
        {ω : Bool × (Fin 2 → Bool) | obsProp22 0 t ω = -2} := by
      fin_cases t <;> simp [obsProp22]
    exact ⟨uniformProb_real_pos hmem_pos, uniformProb_real_pos hmem_neg⟩
  · ext ω
    simp [sampleMean_apply, Fin.sum_univ_two, obsProp22]
  · have hemp :
        {ω : Bool × (Fin 2 → Bool) | (1 : ℝ) ≤ coordMaxAbs (fun i ↦ sampleMean obsProp22 i ω)} =
          ∅ := by
      ext ω
      simp [coordMaxAbs_def, sampleMean_apply, Fin.sum_univ_two, obsProp22]
    rw [truncationTailRemainder_def, hemp, measureReal_empty, Real.zero_rpow (by norm_num)]
    ring
  · intro XGauss
    dsimp only
    have hemp :
        {ω : Bool × (Fin 2 → Bool) | (1 : ℝ) ≤ coordMaxAbs (fun i ↦ sampleMean obsProp22 i ω)} =
          ∅ := by
      ext ω
      simp [coordMaxAbs_def, sampleMean_apply, Fin.sum_univ_two, obsProp22]
    have hR2 : truncationTailRemainder (uniformProb (Bool × (Fin 2 → Bool))) obsProp22
        (fun u ↦ u ^ 2) 1 2 = 0 := by
      rw [truncationTailRemainder_def, hemp, measureReal_empty, Real.zero_rpow (by norm_num)]
      ring
    have hloss : HasLossDeriv (fun u : ℝ ↦ u ^ (2 : ℝ))
        (fun u : ℝ ↦ (2 : ℝ) * u ^ ((2 : ℝ) - 1)) :=
      hasLossDeriv_rpow (by norm_num)
    set ρ := kolmogorovMaxDist (uniformProb (Bool × (Fin 2 → Bool)))
      (normPartialSum obsProp22) XGauss
    set ρStar := kolmogorovMaxDist (uniformProb (Bool × (Fin 2 → Bool)))
      (normBlockPartialSum obsProp22 radProd) XGauss
    have hR1_eq : truncationBlockingRemainder ρ ρStar 1 (2 * 1)
        (fun u : ℝ ↦ (2 : ℝ) * u ^ ((2 : ℝ) - 1)) = ρ + ρStar := by
      rw [truncationBlockingRemainder_eq (by norm_num : 1 ≤ 2 * 1)
        (by norm_num : (0 : ℝ) ≤ 1) hloss]
      norm_num
      ring
    have hρ_le := kolmogorovMaxDist_le_one (μ := uniformProb (Bool × (Fin 2 → Bool)))
      (normPartialSum obsProp22) XGauss
    have hρStar_le := kolmogorovMaxDist_le_one (μ := uniformProb (Bool × (Fin 2 → Bool)))
      (normBlockPartialSum obsProp22 radProd) XGauss
    have hLHS_int : ∫ ω, (2 * coordMaxAbs (fun i ↦ sampleMean obsProp22 i ω)) ^ 2 ∂
        uniformProb (Bool × (Fin 2 → Bool)) = 0 := by
      simp [coordMaxAbs_def, sampleMean_apply, Fin.sum_univ_two, obsProp22]
    have hRHS_int : ∫ ω, (2 * coordMaxAbs (fun i ↦ symmSampleMean obsProp22 radProd i ω)) ^ 2 ∂
        uniformProb (Bool × (Fin 2 → Bool)) = 8 := by
      rw [integral_uniformProb, Fintype.sum_prod_type]
      simp_rw [← (piFinTwoEquiv fun _ : Fin 2 ↦ Bool).symm.sum_comp, Fintype.sum_prod_type,
        Fintype.sum_bool]
      simp only [coordMaxAbs_def, symmSampleMean_apply, blockSum_apply, Finset.univ_unique,
        Fin.default_eq_zero, Fin.isValue, Finset.sup'_singleton, Fin.sum_univ_two, obsProp22,
        radProd, piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one,
        Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.reduceMul,
        Nat.reducePow, Nat.cast_ofNat]
      norm_num
    rw [hR2, hR1_eq, hLHS_int, hRHS_int]
    norm_num
    linarith

end Prop22Counterexample

/-! ### 4. Counterexample 3: Conditional Hoeffding $q$-th Moment Constant -/

section HoeffdingCounterexample

/-- Counterexample to the Section 3 conditional Hoeffding $q$-th moment inequality (line 648)
missing the $q$-dependent Gamma/moment factor: on `Bool × (Fin 2 → Bool)` with $p = 1$,
$N = 2$, $b = 1$ ($n = 2$), $q = 4$, zero-mean non-degenerate $x_{1,t} \in \{-1, +1\}$ independent
of iid Rademacher $\varepsilon_0, \varepsilon_1 \in \{-1, +1\}$ (so $|\varepsilon_l| \le 1 < c$
for $c = 1001/1000$ and $\mathbb{E}\varepsilon_l^2 = 1$), $\mathcal{S}_{2,l}^2(1) = 1$, and the
claimed bound $(\ln 2)^2 c^4 < 0.492$ is strictly smaller than the true fourth moment $1/2$. -/
theorem erratum_hoeffding_qth_moment_const :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (x : Fin 1 → Fin (2 * 1) → Ω → ℝ)
      (ε : Fin 2 → Ω → ℝ),
      iIndepFun ε μ ∧
      (∀ l, IdentDistrib (ε l) (ε 0) μ μ) ∧
      IndepFun (fun ω t ↦ x 0 t ω) (fun ω l ↦ ε l ω) μ ∧
      (∀ l, ∫ ω, ε l ω ∂μ = 0) ∧
      (∀ l, ∫ ω, (ε l ω) ^ 2 ∂μ = 1) ∧
      (∀ l ω, |ε l ω| ≤ 1) ∧
      (∀ l ω, |ε l ω| < (1001 / 1000 : ℝ)) ∧
      (∀ t, ∫ ω, x 0 t ω ∂μ = 0) ∧
      (∀ t, 0 < μ.real {ω | x 0 t ω = 1} ∧ 0 < μ.real {ω | x 0 t ω = -1}) ∧
      (let c : ℝ := 1001 / 1000;
        2 ^ ((4 : ℝ) / 2) * c ^ (4 : ℝ) *
            (Real.log (2 * (1 : ℕ)) / ((2 * 1 : ℕ) : ℝ)) ^ ((4 : ℝ) / 2) *
            ∫ ω, (Finset.sup' Finset.univ Finset.univ_nonempty (fun i : Fin 1 ↦
              |((2 * 1 : ℕ) : ℝ)⁻¹ * ∑ l : Fin 2, (blockSum x l i ω) ^ 2|)) ^
              ((4 : ℝ) / 2) ∂μ <
          ∫ ω, (coordMaxAbs (fun i ↦ symmSampleMean x ε i ω)) ^ (4 : ℝ) ∂μ) := by
  refine ⟨Bool × (Fin 2 → Bool), inferInstance, inferInstance,
    uniformProb (Bool × (Fin 2 → Bool)), inferInstance, obsProp21, radProd,
    iIndepFun_radProd, identDistrib_radProd, ?_, integral_radProd, integral_sq_radProd,
    abs_radProd_le_one, fun l ω ↦ (abs_radProd_le_one l ω).trans_lt (by norm_num),
    ?_, ?_, ?_⟩
  · rw [uniformProb_bool_prod_pi]
    exact indepFun_prod (X := fun b : Bool ↦ fun (_ : Fin (2 * 1)) ↦ if b then (1 : ℝ) else -1)
      (Y := fun (f : Fin 2 → Bool) l ↦ if f l then (1 : ℝ) else -1)
      Measurable.of_discrete Measurable.of_discrete
  · intro t
    rw [integral_uniformProb, Fintype.sum_prod_type]
    simp_rw [← (piFinTwoEquiv fun _ : Fin 2 ↦ Bool).symm.sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool]
    simp only [obsProp21]
    norm_num
  · intro t
    exact ⟨uniformProb_real_pos (by simp [obsProp21] :
        (true, fun _ : Fin 2 ↦ true) ∈ {ω | obsProp21 0 t ω = 1}),
      uniformProb_real_pos (by simp [obsProp21] :
        (false, fun _ : Fin 2 ↦ true) ∈ {ω | obsProp21 0 t ω = -1})⟩
  · dsimp only
    have hblock_int :
        ∫ ω, (Finset.sup' Finset.univ Finset.univ_nonempty (fun i : Fin 1 ↦
          |((2 * 1 : ℕ) : ℝ)⁻¹ * ∑ l : Fin 2, (blockSum obsProp21 l i ω) ^ 2|)) ^
            ((4 : ℝ) / 2) ∂(uniformProb (Bool × (Fin 2 → Bool))) = 1 := by
      have hconst : ∀ ω : Bool × (Fin 2 → Bool),
          (Finset.sup' Finset.univ Finset.univ_nonempty (fun i : Fin 1 ↦
            |((2 * 1 : ℕ) : ℝ)⁻¹ * ∑ l : Fin 2, (blockSum obsProp21 l i ω) ^ 2|)) ^
              ((4 : ℝ) / 2) = 1 := fun ω ↦ by
        rcases ω with ⟨_ | _, _⟩ <;> simp [blockSum_apply, obsProp21]
      simp_rw [hconst]
      simp
    have hLHS : 2 ^ ((4 : ℝ) / 2) * (1001 / 1000 : ℝ) ^ (4 : ℝ) *
          (Real.log (2 * (1 : ℕ)) / ((2 * 1 : ℕ) : ℝ)) ^ ((4 : ℝ) / 2) * 1 =
        (Real.log 2) ^ 2 * (1001 / 1000 : ℝ) ^ 4 := by
      have h42 : (4 : ℝ) / 2 = (2 : ℝ) := by norm_num
      have h4nat : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
      rw [h42, h4nat, Real.rpow_natCast, mul_one, mul_one, Real.rpow_two, Real.rpow_two]
      norm_num
      ring
    have hlog0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlog_lt : Real.log 2 < (0.7 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hLHS_lt : (Real.log 2) ^ 2 * (1001 / 1000 : ℝ) ^ 4 < 1 / 2 := by
      have hc4 : (0 : ℝ) < (1001 / 1000 : ℝ) ^ 4 := by positivity
      calc (Real.log 2) ^ 2 * (1001 / 1000 : ℝ) ^ 4
          < (0.7 : ℝ) ^ 2 * (1001 / 1000 : ℝ) ^ 4 := by nlinarith
        _ < 1 / 2 := by norm_num
    have hRHS : ∫ ω, (coordMaxAbs (fun i ↦ symmSampleMean obsProp21 radProd i ω)) ^ (4 : ℝ) ∂
        uniformProb (Bool × (Fin 2 → Bool)) = 1 / 2 := by
      rw [integral_uniformProb, Fintype.sum_prod_type]
      simp_rw [← (piFinTwoEquiv fun _ : Fin 2 ↦ Bool).symm.sum_comp, Fintype.sum_prod_type,
        Fintype.sum_bool]
      have h4 : ∀ x : ℝ, |x| ^ (4 : ℝ) = x ^ 4 := fun x ↦ by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_abs,
          abs_of_nonneg (by positivity)]
      simp only [coordMaxAbs_def, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
        Finset.sup'_singleton, h4, symmSampleMean_apply, blockSum_apply, Fin.sum_univ_two,
        obsProp21, radProd, piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one,
        Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.reduceMul,
        Nat.reducePow, Nat.cast_ofNat]
      norm_num
    rw [hblock_int, hLHS, hRHS]
    exact hLHS_lt

end HoeffdingCounterexample

/-! ### 5. Counterexample 4: Missing $n^{-q/2}$ Scaling in Remainder Formulas -/

section RemainderScalingCounterexample

/-- Exact evaluation of `boundedRemainder` and `truncationBlockingRemainder` for
$\psi(x) = x^q$ ($q \ge 1$), refuting the spurious $n^{-q/2}$ scaling factor stated in
Remark 2.2 (line 358), Theorem 3.1 (line 679), and Corollary 3.2 (line 702). -/
theorem erratum_remainder_scaling_factor {q U ρ ρStar : ℝ} {n : ℕ}
    (hq : 1 ≤ q) (hn : 2 ≤ n) (hU : 0 < U) (hρ : 0 < ρ + ρStar) :
    boundedRemainder ρ ρStar U n (fun x ↦ q * x ^ (q - 1)) = (ρ + ρStar) * U ^ q ∧
    truncationBlockingRemainder ρ ρStar U n (fun x ↦ q * x ^ (q - 1)) =
      2 ^ (q - 2) * (ρ + ρStar) * U ^ q ∧
    U ^ q * (n : ℝ) ^ (-q / 2) * (ρ + ρStar) <
      boundedRemainder ρ ρStar U n (fun x ↦ q * x ^ (q - 1)) := by
  have hloss : HasLossDeriv (fun x : ℝ ↦ x ^ q) (fun x : ℝ ↦ q * x ^ (q - 1)) :=
    hasLossDeriv_rpow hq
  have hn1 : 1 ≤ n := by omega
  have h1 : boundedRemainder ρ ρStar U n (fun x ↦ q * x ^ (q - 1)) = (ρ + ρStar) * U ^ q :=
    boundedRemainder_eq hn1 hU.le hloss
  have h2 : truncationBlockingRemainder ρ ρStar U n (fun x ↦ q * x ^ (q - 1)) =
      2 ^ (q - 2) * (ρ + ρStar) * U ^ q := by
    rw [truncationBlockingRemainder_eq hn1 hU.le hloss, Real.mul_rpow zero_le_two hU.le,
      Real.rpow_sub zero_lt_two q 2]
    have h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    rw [h22]
    ring
  have h3 : U ^ q * (n : ℝ) ^ (-q / 2) * (ρ + ρStar) <
      boundedRemainder ρ ρStar U n (fun x ↦ q * x ^ (q - 1)) := by
    rw [h1]
    have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hpow_lt1 : (n : ℝ) ^ (-q / 2) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hn_gt1 (by linarith)
    have hUq_pos : 0 < U ^ q := Real.rpow_pos_of_pos hU q
    have hprod_pos : 0 < (ρ + ρStar) * U ^ q := mul_pos hρ hUq_pos
    calc U ^ q * (n : ℝ) ^ (-q / 2) * (ρ + ρStar)
        = ((ρ + ρStar) * U ^ q) * (n : ℝ) ^ (-q / 2) := by ring
      _ < ((ρ + ρStar) * U ^ q) * 1 := mul_lt_mul_of_pos_left hpow_lt1 hprod_pos
      _ = (ρ + ρStar) * U ^ q := mul_one _
  exact ⟨h1, h2, h3⟩

end RemainderScalingCounterexample

/-! ### 6. Counterexample 5: Corollary 3.2 Rates and Truncation Lower Growth -/

section Cor32RatesCounterexample

private lemma log_le_inv_mul_rpow {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ α⁻¹ * x ^ α := by
  have hxa : 0 < x ^ α := Real.rpow_pos_of_pos hx α
  have hlog : Real.log (x ^ α) ≤ x ^ α :=
    (Real.log_le_sub_one_of_pos hxa).trans (by linarith)
  rw [Real.log_rpow hx] at hlog
  exact (le_inv_mul_iff₀ hα).mpr hlog

/-- Counterexample showing two consequences of the remainder/exponent discrepancies in
Corollary 3.2 (`\label{cor:max_mom}`, lines 702–715):
1. Without the spurious $n^{-q/2}$ factor, $\mathcal{U}_n = n^{1/4} = o(n^{1/2})$ yields a
   divergent blocking prefactor $2^{q-1} \mathcal{U}_n^q$, so the blocking remainder is
   $o((\rho_n + \rho_n^*) n^{q/2})$ rather than $o(\rho_n + \rho_n^*)$.
2. Under $g_n = n$ and $r = 2$, substituting $g_n^{-1}$ in place of $g_n^{-r/(r-1)}$ yields
   $(g_n^{-1})^{(r-1)/r} = n^{-1/2}$, which is not $o(n^{-1})$. -/
theorem erratum_cor32_rates {q : ℝ} (hq : 1 ≤ q) :
    ((fun n : ℕ ↦ (n : ℝ) ^ (1 / 4 : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ))) ∧
    ¬ ((fun n : ℕ ↦ (2 : ℝ) ^ (q - 1) * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ q) =o[atTop]
      (fun _ : ℕ ↦ (1 : ℝ))) ∧
    ¬ ((fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ (((2 : ℝ) - 1) / 2)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isLittleO_iff]
    intro c hc
    obtain ⟨N, hN⟩ := exists_nat_gt (c⁻¹ ^ 4)
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (le_trans (le_max_right _ _) hn)
    have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hn1
    have hc4 : c⁻¹ ^ 4 < (n : ℝ) :=
      lt_of_lt_of_le hN (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn))
    have hc_inv_lt : c⁻¹ < (n : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : (c⁻¹ ^ 4) ^ (1 / 4 : ℝ) < (n : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_lt_rpow (by positivity) hc4 (by norm_num)
      rwa [← Real.rpow_natCast c⁻¹ 4, ← Real.rpow_mul (inv_nonneg.mpr hc.le),
        show (4 : ℕ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
    have hmul_le : (1 : ℝ) ≤ c * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hc_inv_lt.le hc.le
      rwa [mul_inv_cancel₀ hc.ne'] at h1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
    calc (n : ℝ) ^ (1 / 4 : ℝ)
        = 1 * (n : ℝ) ^ (1 / 4 : ℝ) := (one_mul _).symm
      _ ≤ (c * (n : ℝ) ^ (1 / 4 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hmul_le (Real.rpow_nonneg hn_pos.le _)
      _ = c * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ = c * (n : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
  · intro ho
    rw [isLittleO_iff] at ho
    obtain ⟨n, hbd, hn1⟩ :=
      ((ho (by norm_num : (0 : ℝ) < 1 / 2)).and (eventually_ge_atTop 1)).exists
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
    have h2_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (q - 1) := Real.one_le_rpow one_le_two (by linarith)
    have hr_ge1 : (1 : ℝ) ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) ^ q :=
      Real.one_le_rpow (Real.one_le_rpow hn_ge1 (by norm_num)) (by linarith)
    rw [Real.norm_of_nonneg (by positivity), norm_one, mul_one] at hbd
    nlinarith
  · intro ho
    rw [isLittleO_iff] at ho
    obtain ⟨n, hbd, hn2⟩ :=
      ((ho (by norm_num : (0 : ℝ) < 1 / 2)).and (eventually_ge_atTop 2)).exists
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn2
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)] at hbd
    have hsq : ((n : ℝ)⁻¹) ^ (((2 : ℝ) - 1) / 2) = Real.sqrt (n : ℝ)⁻¹ := by
      rw [show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    rw [hsq, Real.sqrt_inv] at hbd
    have h1 : (Real.sqrt (n : ℝ))⁻¹ ≤ (1 / 2 : ℝ) * (n : ℝ)⁻¹ := hbd
    have h2 : (n : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hn_pos.le)
        (Real.sqrt_nonneg n)
      have hnsq : Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.sqrt_pos.mpr hn_pos).ne'
      have hnn : (n : ℝ)⁻¹ * (n : ℝ) = 1 := inv_mul_cancel₀ hn_pos.ne'
      calc (n : ℝ) = (Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹) * (n : ℝ) := by rw [hnsq, one_mul]
        _ ≤ Real.sqrt (n : ℝ) * ((1 / 2 : ℝ) * (n : ℝ)⁻¹ * (n : ℝ)) := by
            simpa only [mul_assoc] using hmul
        _ = (1 / 2 : ℝ) * Real.sqrt (n : ℝ) := by
            rw [mul_assoc (1 / 2 : ℝ), hnn, mul_one]; ring
    have hle : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      calc Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
            le_mul_of_one_le_right (Real.sqrt_nonneg n) hsqrt_ge
        _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    linarith

/-- Counterexample showing that $\mathcal{U}_n \to \infty$ and $\mathcal{U}_n = o(n^{1/2})$ alone
do not ensure $o(1/g_n)$ tail bounds in Corollary 3.2(a) or (b) without a lower growth rate on
$\mathcal{U}_n$: taking $\mathcal{U}_n = \ln(n + 2)$ satisfies both $\mathcal{U}_n \to \infty$
and $\mathcal{U}_n = o(n^{1/2})$, yet fails both tail bounds at $r = 2$, $q = 2$ for valid
choices of $p_n$ and $g_n \to \infty$. -/
theorem erratum_cor32_truncation_lower_growth :
    let U : ℕ → ℝ := fun n ↦ Real.log ((n : ℝ) + 2);
    Tendsto U atTop atTop ∧
    U =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ)) ∧
    (let g : ℕ → ℝ := fun n ↦ (U n) ^ (1 / 4 : ℝ);
      Tendsto g atTop atTop ∧
      (fun _ : ℕ ↦ Real.log (3 : ℕ)) =o[atTop]
        (fun n : ℕ ↦ (g n) ^ (-((2 : ℝ) / (2 - 1))) * Real.log (n : ℝ)) ∧
      ¬ ((fun n : ℕ ↦ 2 ^ ((2 : ℝ) - 1 / 2) *
          (Real.log (3 : ℕ) / Real.log ((U n) ^ (2 : ℝ) * Real.log (3 : ℕ))) ^
            (((2 : ℝ) - 1) / 2)) =o[atTop] (fun n : ℕ ↦ (g n)⁻¹))) ∧
    (let g : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (3 / 8 : ℝ) / U n;
      Tendsto g atTop atTop ∧
      (fun _ : ℕ ↦ Real.log (16 : ℕ)) =o[atTop]
        (fun n : ℕ ↦ (g n) ^ (-((2 : ℝ) / (2 - 1))) * (n : ℝ) ^ (3 * (1 / 2 : ℝ) / 2)) ∧
      ¬ ((fun n : ℕ ↦ 2 ^ ((2 : ℝ) - 1) * (1 + 1 : ℝ) ^ (((2 : ℝ) - 1) / 2) *
          (Real.log (16 : ℕ) / ((n : ℝ) ^ (1 / 2 : ℝ) * (U n) ^ (1 / 2 : ℝ) *
            Real.log (Real.log (16 : ℕ)))) ^ (((2 : ℝ) - 1) / 2)) =o[atTop]
          (fun n : ℕ ↦ (g n)⁻¹))) := by
  intro U
  have hU_tend : Tendsto U atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  have hU_rpow_ub : ∀ {α : ℝ}, 0 < α → α ≤ 1 → ∀ {n : ℕ}, 2 ≤ n →
      U n ≤ 2 * α⁻¹ * (n : ℝ) ^ α := by
    intro α hα hα1 n hn
    have hn2 : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    have hn_pos : (0 : ℝ) < n := by linarith
    have h1 := log_le_inv_mul_rpow (by linarith : (0 : ℝ) < (n : ℝ) + 2) hα
    have hrp : ((n : ℝ) + 2) ^ α ≤ (2 * (n : ℝ)) ^ α :=
      Real.rpow_le_rpow (by linarith) (by linarith) hα.le
    rw [Real.mul_rpow zero_le_two hn_pos.le] at hrp
    have h2α : (2 : ℝ) ^ α ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two hα1).trans_eq (Real.rpow_one 2)
    have hmul : α⁻¹ * ((n : ℝ) + 2) ^ α ≤ α⁻¹ * (2 * (n : ℝ) ^ α) :=
      mul_le_mul_of_nonneg_left
        (hrp.trans (mul_le_mul_of_nonneg_right h2α (Real.rpow_nonneg hn_pos.le α)))
        (inv_nonneg.mpr hα.le)
    calc U n ≤ α⁻¹ * ((n : ℝ) + 2) ^ α := h1
      _ ≤ 2 * α⁻¹ * (n : ℝ) ^ α := by linarith
  have hU_o : U =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ)) := by
    rw [isLittleO_iff]
    intro c hc
    obtain ⟨N, hN⟩ := exists_nat_gt ((8 / c) ^ 4)
    filter_upwards [eventually_ge_atTop (max N 2)] with n hn
    have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_pos : 0 < U n := Real.log_pos (by exact_mod_cast (by omega : 1 < n + 2))
    have hU_le : U n ≤ 8 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 := hU_rpow_ub (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) hn2
      nlinarith
    have hN_le : (8 / c) ^ 4 < (n : ℝ) :=
      lt_of_lt_of_le hN (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn))
    have h8c : 8 / c < (n : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : ((8 / c) ^ 4) ^ (1 / 4 : ℝ) < (n : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_lt_rpow (by positivity) hN_le (by norm_num)
      rwa [← Real.rpow_natCast (8 / c) 4, ← Real.rpow_mul (by positivity),
        show (4 : ℕ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
    have hc_mul : 8 ≤ c * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have := mul_le_mul_of_nonneg_left h8c.le hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    rw [Real.norm_of_nonneg hlog_pos.le, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
    calc U n ≤ 8 * (n : ℝ) ^ (1 / 4 : ℝ) := hU_le
      _ ≤ (c * (n : ℝ) ^ (1 / 4 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hc_mul (Real.rpow_nonneg hn_pos.le _)
      _ = c * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ = c * (n : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
  refine ⟨hU_tend, hU_o, ?_, ?_⟩
  · let g : ℕ → ℝ := fun n ↦ (U n) ^ (1 / 4 : ℝ)
    have hg_tend : Tendsto g atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hU_tend
    have hlog3_gt1 : 1 < Real.log (3 : ℕ) := by
      simpa using Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num))
    have hlog3_pos : 0 < Real.log (3 : ℕ) := zero_lt_one.trans hlog3_gt1
    refine ⟨hg_tend, ?_, ?_⟩
    · refine isLittleO_const_left.mpr (Or.inr ?_)
      have hhalf : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (U n) ^ (1 / 2 : ℝ)) atTop atTop :=
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hU_tend).const_mul_atTop
          (by norm_num)
      refine tendsto_atTop_mono' atTop ?_ hhalf
      filter_upwards [eventually_ge_atTop 4] with n hn4
      have hn_r4 : (4 : ℝ) ≤ n := Nat.cast_le.mpr hn4
      have hn_pos : (0 : ℝ) < n := by linarith
      have hU_pos : 0 < U n := Real.log_pos (by linarith)
      have hU_le : U n ≤ 2 * Real.log (n : ℝ) := by
        have h1 : U n ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by linarith) (by nlinarith)
        rwa [Real.log_pow, Nat.cast_ofNat] at h1
      have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
      have hge : (1 / 2 : ℝ) * (U n) ^ (1 / 2 : ℝ) ≤
          (g n) ^ (-((2 : ℝ) / (2 - 1))) * Real.log (n : ℝ) := by
        have hg2 : (g n) ^ (-((2 : ℝ) / (2 - 1))) = (U n) ^ (-(1 / 2 : ℝ)) := by
          dsimp [g]
          rw [← Real.rpow_mul hU_pos.le]
          congr 1; norm_num
        rw [hg2]
        calc (1 / 2 : ℝ) * (U n) ^ (1 / 2 : ℝ)
            = (U n) ^ (-(1 / 2 : ℝ)) * (U n / 2) := by
              rw [show (U n) ^ (-(1 / 2 : ℝ)) * (U n / 2) =
                (1 / 2 : ℝ) * ((U n) ^ (-(1 / 2 : ℝ)) * (U n) ^ (1 : ℝ)) by
                rw [Real.rpow_one]; ring, ← Real.rpow_add hU_pos]
              congr 2; norm_num
          _ ≤ (U n) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ) :=
              mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hU_pos.le _)
      exact hge.trans (le_abs_self _)
    · intro ho
      rw [isLittleO_iff] at ho
      let c₀ : ℝ := 2 ^ ((2 : ℝ) - 1 / 2) * (Real.log (3 : ℕ) /
        (8 * (Real.log (3 : ℕ)) ^ (1 / 8 : ℝ))) ^ (1 / 2 : ℝ)
      have hc₀ : 0 < c₀ := by positivity
      have hU18 : Tendsto (fun n : ℕ ↦ (U n) ^ (1 / 8 : ℝ)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hU_tend
      obtain ⟨n, ⟨hbd, hU2⟩, hbig⟩ :=
        (((ho zero_lt_one).and (hU_tend.eventually_ge_atTop 2)).and
          (hU18.eventually_gt_atTop c₀⁻¹)).exists
      have hU_pos : 0 < U n := by linarith
      have hy_gt1 : 1 < (U n) ^ (2 : ℝ) * Real.log (3 : ℕ) := by
        have h1 : (1 : ℝ) ≤ (U n) ^ (2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
        nlinarith
      have hlogy_pos : 0 < Real.log ((U n) ^ (2 : ℝ) * Real.log (3 : ℕ)) :=
        Real.log_pos hy_gt1
      have hlogy_ub : Real.log ((U n) ^ (2 : ℝ) * Real.log (3 : ℕ)) ≤
          8 * (Real.log (3 : ℕ)) ^ (1 / 8 : ℝ) * (U n) ^ (1 / 4 : ℝ) := by
        have h1 := log_le_inv_mul_rpow (zero_lt_one.trans hy_gt1) (by norm_num : (0 : ℝ) < 1 / 8)
        rw [Real.mul_rpow (Real.rpow_nonneg hU_pos.le _) hlog3_pos.le, ← Real.rpow_mul hU_pos.le]
          at h1
        have hexp : (2 : ℝ) * (1 / 8 : ℝ) = 1 / 4 := by norm_num
        rw [hexp] at h1
        linarith
      have hdiv_lb : (Real.log (3 : ℕ) / (8 * (Real.log (3 : ℕ)) ^ (1 / 8 : ℝ))) *
          (U n) ^ (-(1 / 4 : ℝ)) ≤
          Real.log (3 : ℕ) / Real.log ((U n) ^ (2 : ℝ) * Real.log (3 : ℕ)) := by
        rw [Real.rpow_neg hU_pos.le]
        calc (Real.log (3 : ℕ) / (8 * (Real.log (3 : ℕ)) ^ (1 / 8 : ℝ))) * ((U n) ^ (1 / 4 : ℝ))⁻¹
            = Real.log (3 : ℕ) / (8 * (Real.log (3 : ℕ)) ^ (1 / 8 : ℝ) * (U n) ^ (1 / 4 : ℝ)) :=
              by ring
          _ ≤ Real.log (3 : ℕ) / Real.log ((U n) ^ (2 : ℝ) * Real.log (3 : ℕ)) :=
              div_le_div_of_nonneg_left hlog3_pos.le hlogy_pos hlogy_ub
      have hrpow_lb : (Real.log (3 : ℕ) / (8 * (Real.log (3 : ℕ)) ^ (1 / 8 : ℝ))) ^ (1 / 2 : ℝ) *
          (U n) ^ (-(1 / 8 : ℝ)) ≤
          (Real.log (3 : ℕ) / Real.log ((U n) ^ (2 : ℝ) * Real.log (3 : ℕ))) ^
            (((2 : ℝ) - 1) / 2) := by
        have h1 := Real.rpow_le_rpow (by positivity) hdiv_lb (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hU_pos.le _),
          ← Real.rpow_mul hU_pos.le] at h1
        rw [show -(1 / 4 : ℝ) * (1 / 2 : ℝ) = -(1 / 8 : ℝ) by norm_num] at h1
        rw [show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num]
        exact h1
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul] at hbd
      have hginv : (g n)⁻¹ = (U n) ^ (-(1 / 4 : ℝ)) := by
        dsimp [g]; rw [Real.rpow_neg hU_pos.le]
      have hchain : c₀ * (U n) ^ (-(1 / 8 : ℝ)) ≤ (U n) ^ (-(1 / 4 : ℝ)) := by
        calc c₀ * (U n) ^ (-(1 / 8 : ℝ))
            = 2 ^ ((2 : ℝ) - 1 / 2) * ((Real.log (3 : ℕ) /
                (8 * (Real.log (3 : ℕ)) ^ (1 / 8 : ℝ))) ^ (1 / 2 : ℝ) *
                (U n) ^ (-(1 / 8 : ℝ))) := by dsimp [c₀]; ring
          _ ≤ 2 ^ ((2 : ℝ) - 1 / 2) *
                (Real.log (3 : ℕ) / Real.log ((U n) ^ (2 : ℝ) * Real.log (3 : ℕ))) ^
                  (((2 : ℝ) - 1) / 2) :=
              mul_le_mul_of_nonneg_left hrpow_lb (by positivity)
          _ ≤ (g n)⁻¹ := hbd
          _ = (U n) ^ (-(1 / 4 : ℝ)) := hginv
      have hmul := mul_le_mul_of_nonneg_right hchain (Real.rpow_nonneg hU_pos.le (1 / 4 : ℝ))
      rw [mul_assoc, ← Real.rpow_add hU_pos, ← Real.rpow_add hU_pos,
        show -(1 / 8 : ℝ) + 1 / 4 = 1 / 8 by norm_num, neg_add_cancel, Real.rpow_zero] at hmul
      have : (U n) ^ (1 / 8 : ℝ) ≤ c₀⁻¹ := by
        have := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hc₀.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hc₀.ne', one_mul, mul_one] at this
      linarith
  · let g : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (3 / 8 : ℝ) / U n
    have hg_tend : Tendsto g atTop atTop := by
      have hbase : Tendsto (fun n : ℕ ↦ (1 / 8 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ)) atTop atTop :=
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
          tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
      refine tendsto_atTop_mono' atTop ?_ hbase
      filter_upwards [eventually_ge_atTop 2] with n hn2
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hU_pos : 0 < U n := Real.log_pos (by exact_mod_cast (by omega : 1 < n + 2))
      have hU_le : U n ≤ 8 * (n : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 := hU_rpow_ub (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) hn2
        nlinarith
      have hrew : (1 / 8 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) =
          (n : ℝ) ^ (3 / 8 : ℝ) / (8 * (n : ℝ) ^ (1 / 4 : ℝ)) := by
        rw [div_eq_mul_inv ((n : ℝ) ^ (3 / 8 : ℝ)), mul_inv, ← Real.rpow_neg hn_pos.le,
          mul_left_comm, ← Real.rpow_add hn_pos,
          show (3 / 8 : ℝ) + -(1 / 4 : ℝ) = 1 / 8 by norm_num]
        ring
      exact hrew.trans_le (div_le_div_of_nonneg_left (by positivity) hU_pos hU_le)
    have hlog16_gt2 : 2 < Real.log (16 : ℕ) := by
      have h16 : (16 : ℕ) = 2 ^ 4 := by norm_num
      rw [Nat.cast_ofNat, show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow, Nat.cast_ofNat]
      linarith [Real.log_two_gt_d9]
    have hlog16_pos : 0 < Real.log (16 : ℕ) := by linarith
    have hll16_pos : 0 < Real.log (Real.log (16 : ℕ)) := Real.log_pos (by linarith)
    refine ⟨hg_tend, ?_, ?_⟩
    · refine isLittleO_const_left.mpr (Or.inr ?_)
      have hU2 : Tendsto (fun n : ℕ ↦ (U n) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hU_tend
      refine tendsto_atTop_mono' atTop ?_ hU2
      filter_upwards [eventually_ge_atTop 2] with n hn2
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hU_pos : 0 < U n := Real.log_pos (by exact_mod_cast (by omega : 1 < n + 2))
      have heq : (g n) ^ (-((2 : ℝ) / (2 - 1))) * (n : ℝ) ^ (3 * (1 / 2 : ℝ) / 2) = (U n) ^ 2 := by
        dsimp [g]
        rw [show -((2 : ℝ) / (2 - 1)) = -(2 : ℕ) by norm_num, Real.rpow_neg (div_nonneg
          (Real.rpow_nonneg hn_pos.le _) hU_pos.le), Real.rpow_natCast, div_pow, inv_div,
          ← Real.rpow_natCast ((n : ℝ) ^ (3 / 8 : ℝ)) 2, ← Real.rpow_mul hn_pos.le,
          Nat.cast_ofNat, show (3 / 8 : ℝ) * 2 = 3 / 4 by norm_num,
          show 3 * (1 / 2 : ℝ) / 2 = 3 / 4 by norm_num]
        field_simp [(Real.rpow_pos_of_pos hn_pos (3 / 4 : ℝ)).ne']
      change (U n) ^ 2 ≤ ‖(g n) ^ (-((2 : ℝ) / (2 - 1))) * (n : ℝ) ^ (3 * (1 / 2 : ℝ) / 2)‖
      rw [heq]
      exact le_abs_self _
    · intro ho
      rw [isLittleO_iff] at ho
      let C_b : ℝ := 2 ^ ((2 : ℝ) - 1) * (1 + 1 : ℝ) ^ (((2 : ℝ) - 1) / 2) *
        (Real.log (16 : ℕ) / Real.log (Real.log (16 : ℕ))) ^ (((2 : ℝ) - 1) / 2)
      have hCb : 0 < C_b := by positivity
      have hn364 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / 64 : ℝ)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 64)).comp tendsto_natCast_atTop_atTop
      obtain ⟨n, ⟨hbd, hn2⟩, hbig⟩ :=
        (((ho zero_lt_one).and (eventually_ge_atTop 2)).and
          (hn364.eventually_gt_atTop (32 ^ (5 / 4 : ℝ) / C_b))).exists
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hU_pos : 0 < U n := Real.log_pos (by exact_mod_cast (by omega : 1 < n + 2))
      have hU_le : U n ≤ 32 * (n : ℝ) ^ (1 / 16 : ℝ) := by
        have h1 := hU_rpow_ub (by norm_num : (0 : ℝ) < 1 / 16) (by norm_num) hn2
        nlinarith
      have hU54 : (U n) ^ (5 / 4 : ℝ) ≤ 32 ^ (5 / 4 : ℝ) * (n : ℝ) ^ (5 / 64 : ℝ) := by
        have h1 := Real.rpow_le_rpow hU_pos.le hU_le (by norm_num : (0 : ℝ) ≤ 5 / 4)
        rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hn_pos.le _),
          ← Real.rpow_mul hn_pos.le, show (1 / 16 : ℝ) * (5 / 4 : ℝ) = 5 / 64 by norm_num] at h1
        exact h1
      have hLHS_eq : 2 ^ ((2 : ℝ) - 1) * (1 + 1 : ℝ) ^ (((2 : ℝ) - 1) / 2) *
          (Real.log (16 : ℕ) / ((n : ℝ) ^ (1 / 2 : ℝ) * (U n) ^ (1 / 2 : ℝ) *
            Real.log (Real.log (16 : ℕ)))) ^ (((2 : ℝ) - 1) / 2) =
          C_b * ((n : ℝ) ^ (-(1 / 4 : ℝ)) * (U n) ^ (-(1 / 4 : ℝ))) := by
        have h1 : Real.log (16 : ℕ) / ((n : ℝ) ^ (1 / 2 : ℝ) * (U n) ^ (1 / 2 : ℝ) *
            Real.log (Real.log (16 : ℕ))) =
            (Real.log (16 : ℕ) / Real.log (Real.log (16 : ℕ))) *
              (((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ * ((U n) ^ (1 / 2 : ℝ))⁻¹) := by ring
        rw [h1, Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          Real.inv_rpow (Real.rpow_nonneg hn_pos.le _),
          Real.inv_rpow (Real.rpow_nonneg hU_pos.le _),
          ← Real.rpow_neg (Real.rpow_nonneg hn_pos.le _),
          ← Real.rpow_neg (Real.rpow_nonneg hU_pos.le _),
          ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hU_pos.le,
          show (1 / 2 : ℝ) * -(((2 : ℝ) - 1) / 2) = -(1 / 4 : ℝ) by norm_num]
        dsimp [C_b]; ring
      have hginv : (g n)⁻¹ = U n * (n : ℝ) ^ (-(3 / 8 : ℝ)) := by
        dsimp [g]; rw [inv_div, div_eq_mul_inv, Real.rpow_neg hn_pos.le]
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul,
        hLHS_eq, hginv] at hbd
      have hstep : C_b * (n : ℝ) ^ (1 / 8 : ℝ) ≤ (U n) ^ (5 / 4 : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hbd (Real.rpow_nonneg hn_pos.le (3 / 8 : ℝ)))
          (Real.rpow_nonneg hU_pos.le (1 / 4 : ℝ))
        have hLHS_s : C_b * ((n : ℝ) ^ (-(1 / 4 : ℝ)) * (U n) ^ (-(1 / 4 : ℝ))) *
            (n : ℝ) ^ (3 / 8 : ℝ) * (U n) ^ (1 / 4 : ℝ) = C_b * (n : ℝ) ^ (1 / 8 : ℝ) := by
          calc C_b * ((n : ℝ) ^ (-(1 / 4 : ℝ)) * (U n) ^ (-(1 / 4 : ℝ))) *
                (n : ℝ) ^ (3 / 8 : ℝ) * (U n) ^ (1 / 4 : ℝ)
              = C_b * ((n : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (3 / 8 : ℝ)) *
                  ((U n) ^ (-(1 / 4 : ℝ)) * (U n) ^ (1 / 4 : ℝ)) := by ring
            _ = C_b * (n : ℝ) ^ (-(1 / 4 : ℝ) + 3 / 8 : ℝ) *
                  (U n) ^ (-(1 / 4 : ℝ) + 1 / 4 : ℝ) := by
                rw [← Real.rpow_add hn_pos, ← Real.rpow_add hU_pos]
            _ = C_b * (n : ℝ) ^ (1 / 8 : ℝ) := by norm_num
        have hRHS_s : U n * (n : ℝ) ^ (-(3 / 8 : ℝ)) * (n : ℝ) ^ (3 / 8 : ℝ) *
            (U n) ^ (1 / 4 : ℝ) = (U n) ^ (5 / 4 : ℝ) := by
          calc U n * (n : ℝ) ^ (-(3 / 8 : ℝ)) * (n : ℝ) ^ (3 / 8 : ℝ) * (U n) ^ (1 / 4 : ℝ)
              = ((U n) ^ (1 : ℝ) * (U n) ^ (1 / 4 : ℝ)) *
                  ((n : ℝ) ^ (-(3 / 8 : ℝ)) * (n : ℝ) ^ (3 / 8 : ℝ)) := by
                rw [Real.rpow_one]; ring
            _ = (U n) ^ (1 + 1 / 4 : ℝ) * (n : ℝ) ^ (-(3 / 8 : ℝ) + 3 / 8 : ℝ) := by
                rw [← Real.rpow_add hU_pos, ← Real.rpow_add hn_pos]
            _ = (U n) ^ (5 / 4 : ℝ) := by norm_num
        linarith [hmul, hLHS_s, hRHS_s]
      have hfinal : C_b * (n : ℝ) ^ (1 / 8 : ℝ) ≤ 32 ^ (5 / 4 : ℝ) * (n : ℝ) ^ (5 / 64 : ℝ) :=
        hstep.trans hU54
      have hdiv := mul_le_mul_of_nonneg_right hfinal (Real.rpow_nonneg hn_pos.le (-(5 / 64 : ℝ)))
      rw [mul_assoc C_b, ← Real.rpow_add hn_pos, mul_assoc ((32 : ℝ) ^ (5 / 4 : ℝ)),
        ← Real.rpow_add hn_pos,
        show (1 / 8 : ℝ) + -(5 / 64 : ℝ) = 3 / 64 by norm_num,
        show (5 / 64 : ℝ) + -(5 / 64 : ℝ) = 0 by norm_num, Real.rpow_zero, mul_one] at hdiv
      have : (n : ℝ) ^ (3 / 64 : ℝ) ≤ 32 ^ (5 / 4 : ℝ) / C_b := (le_div_iff₀' hCb).mpr hdiv
      linarith

end Cor32RatesCounterexample

/-! ### 7. Counterexample 6: Non-Convexity of $\exp(a x^b) - 1$ for $0 < b < 1$ -/

section ExpRpowCounterexample

/-- Counterexample to Section 2 (`\label{sec:symm}`, line 254) claiming
$\exp(a x^b) - 1$ belongs to $\Psi$ for all $a, b > 0$: taking $a = 1$ and $b = 1 / 2$,
$\psi(0.01) = \exp(0.1) - 1 > 0.1 > 0.02 > 0.01 (\exp(1) - 1)$, violating convexity on
$[0, \infty)$. Thus `isConvexLoss_exp_rpow_sub_one` requires $b \ge 1$. -/
theorem erratum_exp_rpow_nonconvex :
    ¬ IsConvexLoss (fun x : ℝ ↦ Real.exp (1 * x ^ (1 / 2 : ℝ)) - 1) := by
  intro hconv
  have hmid := hconv.convex_on.2 (mem_Ici.mpr (le_rfl : (0 : ℝ) ≤ 0))
    (mem_Ici.mpr (zero_le_one : (0 : ℝ) ≤ 1))
    (by norm_num : (0 : ℝ) ≤ 99 / 100) (by norm_num : (0 : ℝ) ≤ 1 / 100) (by norm_num)
  have hsqrt : ((1 / 10 : ℝ) ^ 2) ^ (1 / 2 : ℝ) = 1 / 10 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by norm_num)]
  have hexp_lb : 1 / 10 < Real.exp (1 / 10 : ℝ) - 1 := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 / 10 : ℝ) ≠ 0)]
  have hexp1_ub : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  simp only [smul_eq_mul, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_zero,
    Real.exp_zero, sub_self, Real.one_rpow, mul_one, zero_add] at hmid
  rw [show (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ 2 by norm_num, hsqrt] at hmid
  linarith

end ExpRpowCounterexample

end Papers.arxiv_2506_00547
