module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Mokliachuk, "Modeling of
   stochastic processes in $L_p(T)$ using orthogonal polynomials", arXiv:2503.17532,
   https://arxiv.org/abs/2503.17532, DOI: https://doi.org/10.13189/ujam.2014.020304. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17532.ProcessExpansion
public import Papers.arxiv_2503_17532.SubPhiLpError
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Envelope
public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevII

import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerGenerating
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.InnerProductSpace.PolynomialCompleteness
import TauCeti.MeasureTheory.Function.BoundedSupportExponential

/-!
# Chebyshev Type I and Type II Stochastic Process Models in $L_p(0, T)$

Formalizes the Chebyshev Type I and Type II orthogonal expansions, generating-function identities,
coefficient decay bounds, and repaired $L_p(0, T)$-norm modeling error probability inequalities for
stochastic processes expanded in unweighted $L^2((-1, 1])$ envelope bases, together with compiling
counterexamples for source discrepancies and joint infinite-dimensional non-vacuity witnesses.

## Main declarations

* Type I: `chebyshevTCoeff`, `chebyshevTCoeff_def`, `chebyshevTCoeff_eq_inner`,
  `chebyshevTCoeff_eq_basisCoeff`, `hasSum_chebyshevT_mul_pow`, `tsum_chebyshevT_mul_pow`,
  `chebyshevT_decay_norm_bound`, `chebyshevT_modelingError_lp_bound`.
* Type II: `chebyshevUEnvelope`, `chebyshevUEnvelope_def`, `continuous_chebyshevUEnvelope`,
  `memLp_chebyshevUEnvelope`, `integral_chebyshevUEnvelope_mul_chebyshevUEnvelope`,
  `chebyshevUEnvelopeLp`, `coeFn_chebyshevUEnvelopeLp`, `chebyshevUEnvelopeHilbertBasis`,
  `coeFn_chebyshevUEnvelopeHilbertBasis`, `coe_chebyshevUEnvelopeHilbertBasis`, `chebyshevUCoeff`,
  `chebyshevUCoeff_def`, `chebyshevUCoeff_eq_inner`, `chebyshevUCoeff_eq_basisCoeff`,
  `hasSum_chebyshevU_mul_pow`, `tsum_chebyshevU_mul_pow`, `integral_inv_sq_one_sub_two_mul_add_sq`,
  `sqrt_two_div_pi_mul_integral_inv_sq`, `chebyshevU_decay_norm_bound`,
  `chebyshevU_modelingError_lp_bound`, `chebyshevU_modelingError_lp_bound_gf`.
* Errata & non-vacuity: `inconsistent_unit_variance_subPhi_decay`,
  `paperChebyshevT_norm_sq_zero_ne_one`, `paperChebyshevT_zero_two_ne_zero`,
  `paperChebyshevU_norm_sq_zero_ne_one`, `paperChebyshevU_zero_two_ne_zero`,
  `line379_gfT_counterexample`, `paperDT`, `paperDT_def`, `theorem5_DT_counterexample`,
  `theorem5_sub_aHat_counterexample`, `theorem6_neg_denom_counterexample`,
  `theorem5_repaired_nonvacuous`, `theorem6_repaired_nonvacuous`.

## Source correspondence

* `arXiv:2503.17532v1`, Section 1.2: `TauCeti.chebyshevTEnvelopeHilbertBasis ℝ`,
  `chebyshevTCoeff`, `hasSum_chebyshevT_mul_pow`, `chebyshevT_decay_norm_bound`,
  `chebyshevT_modelingError_lp_bound`, `chebyshevUEnvelope`, `chebyshevUEnvelopeHilbertBasis`,
  `chebyshevUCoeff`, `hasSum_chebyshevU_mul_pow`, `integral_inv_sq_one_sub_two_mul_add_sq`,
  `chebyshevU_decay_norm_bound`, `chebyshevU_modelingError_lp_bound`,
  `chebyshevU_modelingError_lp_bound_gf`.

## Formalization Notes (`arXiv:2503.17532v1`, Section 1.2)

1. Unit-variance vs decaying `B(φ)` norm (`inconsistent_unit_variance_subPhi_decay`).
2. Omitted Lebesgue weights (`paperChebyshevT_norm_sq_zero_ne_one`,
   `paperChebyshevT_zero_two_ne_zero`, `paperChebyshevU_norm_sq_zero_ne_one`,
   `paperChebyshevU_zero_two_ne_zero`).
3. Chebyshev Type I generating-function typo (`line379_gfT_counterexample`).
4. Theorem 5 `D_T(ω)`, `- ∑ τ ω^k \hat{a}_k`, and `δ` vs `δ^p` (`theorem5_DT_counterexample`,
   `theorem5_sub_aHat_counterexample`).
5. Theorem 6 denominator sign (`ω^2 - 1`), `- ∑ τ ω^k \hat{a}_k`, and `δ` vs `δ^p`
   (`theorem6_neg_denom_counterexample`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Polynomial Polynomial.Chebyshev
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2503_17532

/-! ### Shared Orthogonal-Expansion and Cauchy–Schwarz Helpers -/

section Helpers

private lemma one_sub_two_mul_add_sq_pos {x ω : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hω : |ω| < 1) : 0 < 1 - 2 * ω * x + ω ^ 2 := by
  have hsq : (|ω| - 1) ^ 2 > 0 := sq_pos_of_ne_zero (by linarith)
  have hmul : ω * x ≤ |ω| := (le_abs_self _).trans <| by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr hx) (abs_nonneg ω)).trans_eq (mul_one _)
  nlinarith [sq_abs ω]

private lemma sqrt_add_le_add_sqrt_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]

private lemma intervalIntegral_sq_eq_inner_toLp {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1))) :
    ∫ x in (-1 : ℝ)..1, f x ^ 2 = inner ℝ (hf.toLp f) (hf.toLp f) := by
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), MeasureTheory.L2.inner_def]
  exact integral_congr_ae <| hf.coeFn_toLp.mono fun x hx ↦ by simp [hx, pow_two]

private lemma hilbertBasis_coeff_eq_inner {e : ℕ → ℝ → ℝ}
    {g : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1)))}
    (hg : ∀ k, ⇑(g k) =ᵐ[volume.restrict (Set.Ioc (-1 : ℝ) 1)] e k)
    {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1))) (k : ℕ) :
    ∫ x in (-1 : ℝ)..1, f x * e k x = inner ℝ (g k) (hf.toLp f) := by
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg k] with x hfx hgx; simp [hfx, hgx]

private lemma hilbertBasis_decay_norm_bound {e : ℕ → ℝ → ℝ}
    {g : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1)))}
    (hg : ∀ k, ⇑(g k) =ᵐ[volume.restrict (Set.Ioc (-1 : ℝ) 1)] e k)
    {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1)))
    {τ ω : ℝ} (hτ : 0 ≤ τ) (hω0 : 0 ≤ ω) (hω1 : ω < 1) :
    let c : ℕ → ℝ := fun k ↦ ∫ x in (-1 : ℝ)..1, f x * e k x
    Summable (fun k : ℕ ↦ (τ * ω ^ k) * |c k|) ∧
      ∑' k : ℕ, (τ * ω ^ k) * |c k| ≤
        τ / Real.sqrt (1 - ω ^ 2) * Real.sqrt (∫ x in (-1 : ℝ)..1, f x ^ 2) := by
  intro c; let u := hf.toLp f
  have hgeom : Summable (fun k : ℕ ↦ (ω ^ 2) ^ k) :=
    summable_geometric_of_lt_one (sq_nonneg ω) (by nlinarith)
  have heq_a : (fun k : ℕ ↦ (τ * ω ^ k) ^ 2) = fun k ↦ τ ^ 2 * (ω ^ 2) ^ k := by
    ext k; rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
  have hsum_a : Summable (fun k : ℕ ↦ (τ * ω ^ k) ^ 2) := heq_a ▸ hgeom.mul_left (τ ^ 2)
  have htsum_a : ∑' k : ℕ, (τ * ω ^ k) ^ 2 = τ ^ 2 / (1 - ω ^ 2) := by
    rw [heq_a, tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg ω) (by nlinarith), div_eq_mul_inv]
  have hparseval : HasSum (fun k : ℕ ↦ (c k) ^ 2) (inner ℝ u u) :=
    (g.hasSum_inner_mul_inner u u).congr_fun fun k ↦ by
      rw [show c k = inner ℝ (g k) u from hilbertBasis_coeff_eq_inner hg hf k,
        real_inner_comm u (g k), pow_two]
  have hsum_b : Summable (fun k : ℕ ↦ |c k| ^ 2) := by simpa only [sq_abs] using hparseval.summable
  have hsum_prod : Summable (fun k : ℕ ↦ (τ * ω ^ k) * |c k|) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ by nlinarith [sq_nonneg (τ * ω ^ k - |c k|)]) ((hsum_a.add hsum_b).div_const 2)
  refine ⟨hsum_prod,
    le_of_tendsto hsum_prod.hasSum.tendsto_sum_nat (Eventually.of_forall fun n ↦ ?_)⟩
  have hle_a : ∑ k ∈ Finset.range n, (τ * ω ^ k) ^ 2 ≤ τ ^ 2 / (1 - ω ^ 2) :=
    htsum_a ▸ hsum_a.sum_le_tsum (Finset.range n) fun _ _ ↦ sq_nonneg _
  have hle_b : ∑ k ∈ Finset.range n, |c k| ^ 2 ≤ ∫ x in (-1 : ℝ)..1, f x ^ 2 := by
    rw [intervalIntegral_sq_eq_inner_toLp hf, ← hparseval.tsum_eq]
    simpa only [sq_abs] using hsum_b.sum_le_tsum (Finset.range n) fun _ _ ↦ sq_nonneg _
  have hsqrt := Real.sqrt_le_sqrt <| (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul hle_a hle_b (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (div_nonneg (sq_nonneg τ) (by nlinarith)))
  rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ by positivity),
    Real.sqrt_mul (div_nonneg (sq_nonneg τ) (by nlinarith)),
    Real.sqrt_div (sq_nonneg τ), Real.sqrt_sq hτ] at hsqrt

private lemma sqrt_tsum_sq_le_tsum_of_nonneg {v : ℕ → ℝ} (hv0 : ∀ k, 0 ≤ v k)
    (hv_sum : Summable v) :
    Summable (fun k ↦ v k ^ 2) ∧ Real.sqrt (∑' k, v k ^ 2) ≤ ∑' k, v k := by
  have hsum_sq : Summable (fun k ↦ v k ^ 2) := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun k ↦ by
      have hle : v k ≤ ∑' m, v m := le_of_eq_of_le (Finset.sum_singleton v k).symm
        (hv_sum.sum_le_tsum {k} fun _ _ ↦ hv0 _)
      nlinarith [hv0 k]) (hv_sum.mul_left (∑' m, v m))
  refine ⟨hsum_sq, ?_⟩; rw [Real.sqrt_le_left (tsum_nonneg hv0)]
  exact le_of_tendsto hsum_sq.hasSum.tendsto_sum_nat (Eventually.of_forall fun n ↦
    (Finset.sum_sq_le_sq_sum_of_nonneg (fun k _ ↦ hv0 k) (s := Finset.range n)).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ hv0 _)
        (hv_sum.sum_le_tsum (Finset.range n) fun _ _ ↦ hv0 _) 2))

private lemma chebyshev_modelingError_lp_bound_of_hilbertBasis
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {e : ℕ → ℝ → ℝ} (he_meas : ∀ k, Measurable (e k))
    {g : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1)))}
    (hg : ∀ k, ⇑(g k) =ᵐ[volume.restrict (Set.Ioc (-1 : ℝ) 1)] e k)
    {T p γ β α δ ω : ℝ} {τ : ℝ≥0} (hp : 1 ≤ p) (hγ : 2 < γ)
    (hγβ : Real.HolderConjugate γ β) (hα0 : 0 < α) (hα1 : α < 1) (hδ : 0 < δ)
    (hω0 : 0 ≤ ω) (hω1 : ω < 1) (N : ℕ) {f : ℝ → ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict (Set.Icc 0 T)).prod (volume.restrict (Set.Ioc (-1 : ℝ) 1))))
    (hf_mem : ∀ t ∈ Set.Icc 0 T, MemLp (f t) 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1)))
    {X : ℝ → Ω → ℝ} {ξ : ℕ → Ω → ℝ}
    (hX : AEStronglyMeasurable (Function.uncurry X) ((volume.restrict (Set.Icc 0 T)).prod P))
    (hξ_indep : iIndepFun ξ P) (hξ_sub : ∀ k, subPhiENorm (mokliachukPhi γ) ⊤ (ξ k) P ≤
      ((τ * Real.toNNReal (ω ^ k) : ℝ≥0) : ℝ≥0∞))
    (a : (ℝ → ℝ → ℝ) → ℕ → ℝ → ℝ) (ha_eq : ∀ f k t, a f k t = ∫ x in (-1 : ℝ)..1, f t x * e k x)
    (hexp : HasBasisExpansion P X (a f) ξ) {aHat : ℕ → ℝ → ℝ}
    (haHat : ∀ k ∈ Finset.range (N + 1),
      AEStronglyMeasurable (aHat k) (volume.restrict (Set.Icc 0 T)))
    (h_int : IntegrableOn (fun t ↦
      ((τ : ℝ) / Real.sqrt (1 - ω ^ 2) * Real.sqrt (∫ x in (-1 : ℝ)..1, f t x ^ 2) +
        ∑ k ∈ Finset.range (N + 1), (τ : ℝ) * ω ^ k *
          (approxError (a f) aHat k t - |a f k t|)) ^ p) (Set.Icc 0 T) volume)
    (hc1 : (∫ t in Set.Icc 0 T,
      ((τ : ℝ) / Real.sqrt (1 - ω ^ 2) * Real.sqrt (∫ x in (-1 : ℝ)..1, f t x ^ 2) +
        ∑ k ∈ Finset.range (N + 1), (τ : ℝ) * ω ^ k *
          (approxError (a f) aHat k t - |a f k t|)) ^ p) ≤
      δ ^ p / (β * Real.log (2 / α)) ^ (p / β))
    (hc2 : (∫ t in Set.Icc 0 T,
      ((τ : ℝ) / Real.sqrt (1 - ω ^ 2) * Real.sqrt (∫ x in (-1 : ℝ)..1, f t x ^ 2) +
        ∑ k ∈ Finset.range (N + 1), (τ : ℝ) * ω ^ k *
          (approxError (a f) aHat k t - |a f k t|)) ^ p) <
      δ ^ p / p ^ (p * (1 - 1 / γ))) :
    P.real {ω' | δ < (∫ t in Set.Icc 0 T,
      |X t ω' - processModel₀ ξ aHat N t ω'| ^ p) ^ (1 / p)} ≤ α := by
  let τξ : ℕ → ℝ≥0 := fun k ↦ τ * Real.toNNReal (ω ^ k)
  have hτξ_coe (k : ℕ) : (τξ k : ℝ) = (τ : ℝ) * ω ^ k := by
    simp [τξ, Real.coe_toNNReal _ (pow_nonneg hω0 k)]
  let V : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range (N + 1), (τξ k : ℝ) ^ 2 * |a f k t - aHat k t| ^ 2 +
    ∑' k, (τξ (k + N + 1) : ℝ) ^ 2 * a f (k + N + 1) t ^ 2
  let G₁ : ℝ → ℝ := fun t ↦ (τ : ℝ) / Real.sqrt (1 - ω ^ 2) *
    Real.sqrt (∫ x in (-1 : ℝ)..1, f t x ^ 2) + ∑ k ∈ Finset.range (N + 1),
      (τ : ℝ) * ω ^ k * (approxError (a f) aHat k t - |a f k t|)
  have ha_meas (k : ℕ) : AEStronglyMeasurable (a f k) (volume.restrict (Set.Icc 0 T)) :=
    ((hf_meas.mul ((he_meas k).aestronglyMeasurable.comp_snd)).integral_prod_right').congr
      (Eventually.of_forall fun t ↦ by
        simp only [Pi.mul_apply, Function.uncurry_apply_pair]
        rw [ha_eq f k t, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)])
  have h_sum_t (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      Summable (fun k : ℕ ↦ (τξ (k + N + 1) : ℝ) ^ 2 * a f (k + N + 1) t ^ 2) ∧
        Real.sqrt (V t) ≤ G₁ t := by
    have hdec := hilbertBasis_decay_norm_bound hg (hf_mem t ht) τ.coe_nonneg hω0 hω1
    simp_rw [← ha_eq f] at hdec
    have h_tail_sq := sqrt_tsum_sq_le_tsum_of_nonneg
      (fun k ↦ mul_nonneg (mul_nonneg τ.coe_nonneg (pow_nonneg hω0 _)) (abs_nonneg _))
      (by simpa only [← add_assoc] using (summable_nat_add_iff (N + 1)).2 hdec.1)
    have h_head_le :
        Real.sqrt (∑ k ∈ Finset.range (N + 1), (τξ k : ℝ) ^ 2 * |a f k t - aHat k t| ^ 2) ≤
          ∑ k ∈ Finset.range (N + 1), (τ : ℝ) * ω ^ k * approxError (a f) aHat k t := by
      rw [Real.sqrt_le_left (Finset.sum_nonneg fun k _ ↦
        mul_nonneg (mul_nonneg τ.coe_nonneg (pow_nonneg hω0 k)) (approxError_nonneg _ _ _ _))]
      exact (Finset.sum_congr rfl fun k _ ↦ by rw [hτξ_coe, approxError_def]; ring).le.trans
        (Finset.sum_sq_le_sq_sum_of_nonneg (fun k _ ↦ mul_nonneg
          (mul_nonneg τ.coe_nonneg (pow_nonneg hω0 k)) (approxError_nonneg (a f) aHat k t))
          (s := Finset.range (N + 1)))
    have h_tail_le :
        Real.sqrt (∑' k : ℕ, (τξ (k + N + 1) : ℝ) ^ 2 * a f (k + N + 1) t ^ 2) ≤
          ∑' k : ℕ, (τ : ℝ) * ω ^ (k + N + 1) * |a f (k + N + 1) t| := by
      have heq : (fun k : ℕ ↦ (τξ (k + N + 1) : ℝ) ^ 2 * a f (k + N + 1) t ^ 2) =
          fun k ↦ ((τ : ℝ) * ω ^ (k + N + 1) * |a f (k + N + 1) t|) ^ 2 := by
        ext k; rw [hτξ_coe, mul_pow, mul_pow, sq_abs]; ring
      exact heq ▸ h_tail_sq.2
    have h_split := hdec.1.sum_add_tsum_nat_add (N + 1); simp only [← add_assoc] at h_split
    refine ⟨h_tail_sq.1.congr fun k ↦ by rw [hτξ_coe, mul_pow, mul_pow, sq_abs], ?_⟩
    calc Real.sqrt (V t)
        ≤ Real.sqrt (∑ k ∈ Finset.range (N + 1), (τξ k : ℝ) ^ 2 * |a f k t - aHat k t| ^ 2) +
            Real.sqrt (∑' k : ℕ, (τξ (k + N + 1) : ℝ) ^ 2 * a f (k + N + 1) t ^ 2) :=
          sqrt_add_le_add_sqrt_of_nonneg
            (Finset.sum_nonneg fun _ _ ↦ by positivity) (tsum_nonneg fun _ ↦ by positivity)
      _ ≤ (∑ k ∈ Finset.range (N + 1), (τ : ℝ) * ω ^ k * approxError (a f) aHat k t) +
            ∑' k : ℕ, (τ : ℝ) * ω ^ (k + N + 1) * |a f (k + N + 1) t| :=
          add_le_add h_head_le h_tail_le
      _ = (∑' k : ℕ, (τ : ℝ) * ω ^ k * |a f k t|) + ∑ k ∈ Finset.range (N + 1),
            (τ : ℝ) * ω ^ k * (approxError (a f) aHat k t - |a f k t|) := by
          rw [← h_split]; simp only [mul_sub, Finset.sum_sub_distrib]; ring
      _ ≤ G₁ t := add_le_add hdec.2 le_rfl
  have hV_meas : AEStronglyMeasurable (fun t ↦ V t ^ (p / 2)) (volume.restrict (Set.Icc 0 T)) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).comp_aestronglyMeasurable
      ((Finset.aestronglyMeasurable_fun_sum (Finset.range (N + 1)) fun k hk ↦
        (((ha_meas k).sub (haHat k hk)).norm.pow 2).const_mul ((τξ k : ℝ) ^ 2)).add
        (aestronglyMeasurable_of_tendsto_ae atTop (fun M ↦
          Finset.aestronglyMeasurable_fun_sum (Finset.range M) fun k _ ↦
            ((ha_meas (k + N + 1)).pow 2).const_mul _)
          (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦
            (h_sum_t t ht).1.hasSum.tendsto_sum_nat)))
  have hV_le (t : ℝ) (ht : t ∈ Set.Icc 0 T) : V t ^ (p / 2) ≤ G₁ t ^ p := by
    have hV_nn : 0 ≤ V t := add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (tsum_nonneg fun _ ↦ by positivity)
    rw [show V t ^ (p / 2) = Real.sqrt (V t) ^ p by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hV_nn, mul_comm, ← div_eq_mul_one_div]]
    exact Real.rpow_le_rpow (Real.sqrt_nonneg _) (h_sum_t t ht).2 (by linarith)
  have h_int_V : IntegrableOn (fun t ↦ V t ^ (p / 2)) (Set.Icc 0 T) volume :=
    h_int.mono' hV_meas <| ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (add_nonneg
        (Finset.sum_nonneg fun _ _ ↦ by positivity) (tsum_nonneg fun _ ↦ by positivity)) _)]
      exact hV_le t ht
  have h_int_mono := setIntegral_mono_on h_int_V h_int measurableSet_Icc hV_le
  have h_lim : ∀ t ∈ Set.Icc 0 T, Tendsto (fun M ↦
      eLpNorm (fun ω' ↦ (∑ k ∈ Finset.range M, a f k t * ξ k ω') - X t ω') 2 P) atTop (𝓝 0) :=
    fun t _ ↦ (hexp.tendsto_eLpNorm_sub_sum_range t).congr fun M ↦ by
      have heq : (fun ω' ↦ (∑ k ∈ Finset.range M, a f k t * ξ k ω') - X t ω') =
          -(fun ω' ↦ X t ω' - ∑ k ∈ Finset.range M, a f k t * ξ k ω') := by ext ω'; simp [neg_sub]
      rw [heq, eLpNorm_neg]
  simpa only [processModel₀_def] using modelingError_lp_bound₀ hp hγ hγβ hα0 hα1 hδ N hX
    hξ_indep hξ_sub haHat (fun t ht ↦ (h_sum_t t ht).1) h_lim h_int_V (h_int_mono.trans hc1)
    (h_int_mono.trans_lt hc2)

private lemma radPiMeasure_scaled_properties :
    let ξ : ℕ → (ℕ → ℝ) → ℝ := fun k u ↦ (1 / 2 : ℝ) ^ k * u k
    iIndepFun ξ radPiMeasure ∧ (∀ k, MemLp (ξ k) 2 radPiMeasure) ∧
      (∀ k, subPhiENorm (mokliachukPhi 4) ⊤ (ξ k) radPiMeasure ≤
        ((Real.toNNReal √2 * Real.toNNReal ((1 / 2 : ℝ) ^ k) : ℝ≥0) : ℝ≥0∞)) ∧
      (∀ᵐ u ∂radPiMeasure, |ξ 0 u| = 1) := by
  intro ξ
  have h_law (k : ℕ) : HasLaw (fun u : ℕ → ℝ ↦ u k) TauCeti.Probability.rademacherMeasure
      radPiMeasure :=
    (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) k).hasLaw
  refine ⟨iIndepFun_infinitePi (X := fun k (x : ℝ) ↦ (1 / 2 : ℝ) ^ k * x)
      (fun _ ↦ measurable_const.mul measurable_id),
    fun k ↦ (isCenteredOrthonormalRV_radCoord.memLp k).const_mul ((1 / 2 : ℝ) ^ k), fun k ↦ ?_, ?_⟩
  · have hsg : HasSubgaussianMGF (fun u : ℕ → ℝ ↦ u k) 1 radPiMeasure :=
      ⟨fun t ↦ (h_law k).integrable_fun_comp
          (TauCeti.Probability.integrable_exp_mul_id_rademacherMeasure t), fun t ↦ by
        rw [← mgf_id_map (h_law k).aemeasurable, (h_law k).map_eq,
          TauCeti.Probability.mgf_id_rademacherMeasure]; simpa using Real.cosh_le_exp_half_sq t⟩
    have h1 := subPhiENorm_le_of_hasSubPhiMGF
      (hasSubPhiMGF_mokliachukPhi_four_of_hasSubgaussianMGF hsg)
    have hcm := subPhiENorm_const_mul (μ := radPiMeasure) (X := fun u ↦ u k) (lam₀ := ⊤)
      (fun x _ ↦ even_mokliachukPhi 4 x) ((1 / 2 : ℝ) ^ k)
    change subPhiENorm (mokliachukPhi 4) ⊤ (ξ k) radPiMeasure = _ at hcm
    rw [hcm, abs_of_nonneg (pow_nonneg (by norm_num) k),
      ENNReal.ofReal_eq_coe_nnreal (pow_nonneg (by norm_num) k)]
    refine (mul_le_mul_right h1 _).trans_eq ?_
    rw [← ENNReal.coe_mul, mul_comm]; congr 2
    exact (Real.toNNReal_of_nonneg (pow_nonneg (by norm_num) k)).symm
  · filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (h_law 0).map_eq] with u hu
    rcases hu with h1 | h1 <;> simp [ξ, h1]

private lemma two_term_expansion_properties {e : ℕ → ℝ → ℝ} (he_meas : ∀ k, Measurable (e k))
    {g : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1)))}
    (hg : ∀ k, ⇑(g k) =ᵐ[volume.restrict (Set.Ioc (-1 : ℝ) 1)] e k)
    (a : (ℝ → ℝ → ℝ) → ℕ → ℝ → ℝ) (ha_eq : ∀ f k t, a f k t = ∫ x in (-1 : ℝ)..1, f t x * e k x)
    (c₀ c₂ T : ℝ) :
    let f : ℝ → ℝ → ℝ := fun _ x ↦ c₀ * e 0 x + c₂ * e 2 x
    let ξ : ℕ → (ℕ → ℝ) → ℝ := fun k u ↦ (1 / 2 : ℝ) ^ k * u k
    let X : ℝ → (ℕ → ℝ) → ℝ := fun _ u ↦ c₀ * ξ 0 u + c₂ * ξ 2 u
    AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict (Set.Icc 0 T)).prod (volume.restrict (Set.Ioc (-1 : ℝ) 1))) ∧
      (∀ t, MemLp (f t) 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1))) ∧
      AEStronglyMeasurable (Function.uncurry X)
        ((volume.restrict (Set.Icc 0 T)).prod radPiMeasure) ∧
      (∀ k t, a f k t = if k = 0 then c₀ else if k = 2 then c₂ else 0) ∧
      (∀ t, ∫ x in (-1 : ℝ)..1, f t x ^ 2 = c₀ ^ 2 + c₂ ^ 2) ∧
      HasBasisExpansion radPiMeasure X (a f) ξ := by
  intro f ξ X
  have hξ_mem := radPiMeasure_scaled_properties.2.1
  have he_mem (k : ℕ) : MemLp (e k) 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1)) :=
    (Lp.memLp (g k)).ae_eq (hg k)
  have hf_mem (t : ℝ) : MemLp (f t) 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1)) :=
    ((he_mem 0).const_mul c₀).add ((he_mem 2).const_mul c₂)
  have hXm : Measurable (Function.uncurry X) := by
    change Measurable (fun z : ℝ × (ℕ → ℝ) ↦
      c₀ * ((1 / 2 : ℝ) ^ 0 * z.2 0) + c₂ * ((1 / 2 : ℝ) ^ 2 * z.2 2)); fun_prop
  have hf_lp (t : ℝ) : (hf_mem t).toLp (f t) = c₀ • g 0 + c₂ • g 2 := by
    refine Lp.ext ?_
    filter_upwards [(hf_mem t).coeFn_toLp, Lp.coeFn_add (c₀ • g 0) (c₂ • g 2),
      Lp.coeFn_smul c₀ (g 0), Lp.coeFn_smul c₂ (g 2), hg 0, hg 2] with x h1 h2 h3 h4 h5 h6
    rw [h1, h2, Pi.add_apply, h3, h4, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      h5, h6]
  have horth := orthonormal_iff_ite.mp g.orthonormal
  have ha_val (k : ℕ) (t : ℝ) : a f k t = if k = 0 then c₀ else if k = 2 then c₂ else 0 := by
    rw [ha_eq f k t, hilbertBasis_coeff_eq_inner hg (hf_mem t) k, hf_lp t, inner_add_right,
      inner_smul_right, inner_smul_right, horth k 0, horth k 2]
    by_cases h0 : k = 0
    · subst h0; simp
    · by_cases h2 : k = 2
      · subst h2; simp [h0]
      · simp [h0, h2]
  have hnorm_sq (t : ℝ) : ∫ x in (-1 : ℝ)..1, f t x ^ 2 = c₀ ^ 2 + c₂ ^ 2 := by
    rw [intervalIntegral_sq_eq_inner_toLp (hf_mem t), hf_lp t]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
      horth 0 0, horth 0 2, horth 2 0, horth 2 2]; simp [pow_two]
  have hX_mem (t : ℝ) : MemLp (X t) 2 radPiMeasure :=
    ((hξ_mem 0).const_mul c₀).add ((hξ_mem 2).const_mul c₂)
  have hexp : HasBasisExpansion radPiMeasure X (a f) ξ := by
    rw [hasBasisExpansion_iff_of_memLp hX_mem hξ_mem]; intro t
    have hX_lp : (hX_mem t).toLp (X t) =
        c₀ • (hξ_mem 0).toLp (ξ 0) + c₂ • (hξ_mem 2).toLp (ξ 2) := by
      refine Lp.ext ?_
      filter_upwards [(hX_mem t).coeFn_toLp,
        Lp.coeFn_add (c₀ • (hξ_mem 0).toLp (ξ 0)) (c₂ • (hξ_mem 2).toLp (ξ 2)),
        Lp.coeFn_smul c₀ ((hξ_mem 0).toLp (ξ 0)), Lp.coeFn_smul c₂ ((hξ_mem 2).toLp (ξ 2)),
        (hξ_mem 0).coeFn_toLp, (hξ_mem 2).coeFn_toLp] with u h1 h2 h3 h4 h5 h6
      rw [h1, h2, Pi.add_apply, h3, h4, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        h5, h6]
    have hs0 : HasSum (fun k : ℕ ↦ if k = 0 then c₀ • (hξ_mem 0).toLp (ξ 0) else 0)
        (c₀ • (hξ_mem 0).toLp (ξ 0)) := by
      simpa only [eq_comm] using hasSum_ite_eq 0 (c₀ • (hξ_mem 0).toLp (ξ 0))
    have hs2 : HasSum (fun k : ℕ ↦ if k = 2 then c₂ • (hξ_mem 2).toLp (ξ 2) else 0)
        (c₂ • (hξ_mem 2).toLp (ξ 2)) := by
      simpa only [eq_comm] using hasSum_ite_eq 2 (c₂ • (hξ_mem 2).toLp (ξ 2))
    rw [hX_lp]; refine (hs0.add hs2).congr_fun fun k ↦ ?_; rw [ha_val k t]
    by_cases h0 : k = 0
    · subst h0
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (by decide : ¬(0 : ℕ) = 2), add_zero]
    · by_cases h2 : k = 2
      · subst h2; rw [ite_eq_right h0, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right h0, zero_add]
      · rw [ite_eq_right h0, ite_eq_right h2, ite_eq_right h0, ite_eq_right h2,
          zero_smul, add_zero]
  exact ⟨((((he_meas 0).const_mul c₀).add ((he_meas 2).const_mul c₂)).comp
    measurable_snd).aestronglyMeasurable, hf_mem, hXm.aestronglyMeasurable, ha_val, hnorm_sq, hexp⟩

private lemma probReal_single_mode_error_eq_one {c₀ a₀ δ p : ℝ} (hp : 0 < p) (hδ : δ < |c₀ - a₀|) :
    let ξ : ℕ → (ℕ → ℝ) → ℝ := fun k u ↦ (1 / 2 : ℝ) ^ k * u k
    let X : ℝ → (ℕ → ℝ) → ℝ := fun _ u ↦ c₀ * ξ 0 u + 0 * ξ 2 u
    let aHat : ℕ → ℝ → ℝ := fun _ _ ↦ a₀
    radPiMeasure.real {ω' | δ < (∫ t in Set.Icc (0 : ℝ) 1,
      |X t ω' - processModel₀ ξ aHat 0 t ω'| ^ p) ^ (1 / p)} = 1 := by
  intro ξ X aHat
  let S : Set (ℕ → ℝ) := {u | |ξ 0 u| = 1}
  have hSm : MeasurableSet S := (continuous_abs.measurable.comp
    (measurable_const.mul (measurable_pi_apply 0))) (measurableSet_singleton 1)
  have hSE : S ⊆ {ω' | δ < (∫ t in Set.Icc (0 : ℝ) 1,
      |X t ω' - processModel₀ ξ aHat 0 t ω'| ^ p) ^ (1 / p)} := fun u hu ↦ by
    simp only [Set.mem_ofPred_eq] at hu ⊢
    have heq_t : (fun t : ℝ ↦ |X t u - processModel₀ ξ aHat 0 t u| ^ p) =
        fun _ ↦ |c₀ - a₀| ^ p := by
      ext t; simp only [X, zero_mul, add_zero, processModel₀_zero, aHat]
      rw [show c₀ * ξ 0 u - a₀ * ξ 0 u = (c₀ - a₀) * ξ 0 u by ring, abs_mul, hu, mul_one]
    rw [heq_t, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by norm_num), sub_zero, one_mul,
      ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]; exact hδ
  have hSc : radPiMeasure.real Sᶜ = 0 := by
    have hae : radPiMeasure {a | ¬|ξ 0 a| = 1} = 0 := ae_iff.mp radPiMeasure_scaled_properties.2.2.2
    rw [Measure.real_def]; change (radPiMeasure {a | ¬|ξ 0 a| = 1}).toReal = 0
    rw [hae, ENNReal.toReal_zero]
  have hS1 : radPiMeasure.real S = 1 := by
    have h := measureReal_compl (μ := radPiMeasure) hSm; rw [hSc, probReal_univ] at h; linarith
  exact le_antisymm measureReal_le_one (le_trans hS1.symm.le (measureReal_mono hSE))

private lemma neg_const_cube_thresholds {G : ℝ → ℝ} {B : ℝ}
    (hG : ∀ t, G t ^ (3 : ℝ) = B ^ 3) (hB : B < 0) :
    IntegrableOn (fun t ↦ G t ^ (3 : ℝ)) (Set.Icc 0 1) volume ∧
      (∫ t in Set.Icc (0 : ℝ) 1, G t ^ (3 : ℝ)) ≤
        (1 : ℝ) ^ (3 : ℝ) / ((4 / 3 : ℝ) * Real.log (2 / (1 / 2 : ℝ))) ^ ((3 : ℝ) / (4 / 3)) ∧
      (∫ t in Set.Icc (0 : ℝ) 1, G t ^ (3 : ℝ)) <
        (1 : ℝ) ^ (3 : ℝ) / (3 : ℝ) ^ ((3 : ℝ) * (1 - 1 / 4)) := by
  have hB3 : B ^ 3 < 0 := (show B ^ 3 = B ^ 2 * B by ring) ▸
    mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hB.ne) hB
  have hc_eq : ∫ t in Set.Icc (0 : ℝ) 1, G t ^ (3 : ℝ) = B ^ 3 := by
    simp_rw [hG, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc]; norm_num
  have hlog_pos : 0 < Real.log (2 / (1 / 2 : ℝ)) := Real.log_pos (by norm_num)
  exact ⟨by simp_rw [hG]; exact integrableOn_const (hs := by simp [Real.volume_Icc]),
    hc_eq ▸ hB3.le.trans (by positivity), hc_eq ▸ hB3.trans (by positivity)⟩

private lemma nonneg_const_sq_thresholds {G : ℝ → ℝ} {G₁ : ℝ}
    (hG : ∀ t, G t ^ (2 : ℝ) = G₁ ^ 2) (hG1_le : G₁ ^ 2 ≤ 2 / 45) :
    IntegrableOn (fun t ↦ G t ^ (2 : ℝ)) (Set.Icc 0 1) volume ∧
      (∫ t in Set.Icc (0 : ℝ) 1, G t ^ (2 : ℝ)) ≤
        (1 : ℝ) ^ (2 : ℝ) / ((4 / 3 : ℝ) * Real.log (2 / (1 / 2 : ℝ))) ^ ((2 : ℝ) / (4 / 3)) ∧
      (∫ t in Set.Icc (0 : ℝ) 1, G t ^ (2 : ℝ)) <
        (1 : ℝ) ^ (2 : ℝ) / (2 : ℝ) ^ ((2 : ℝ) * (1 - 1 / 4)) := by
  have hlog4 : Real.log (2 / (1 / 2 : ℝ)) < 2 := by
    have h1 : (9 / 4 : ℝ) ≤ Real.exp 1 := by
      have hsq := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp (1 / 2 : ℝ)] : (3 / 2 : ℝ) ≤ Real.exp (1 / 2)) 2
      rw [← Real.exp_nat_mul] at hsq; norm_num at hsq; exact hsq
    rw [show (2 : ℝ) / (1 / 2) = 4 by norm_num, Real.log_lt_iff_lt_exp (by norm_num)]
    have hsq := pow_lt_pow_left₀ (by linarith : (2 : ℝ) < Real.exp 1) (by norm_num) two_ne_zero
    rw [← Real.exp_nat_mul] at hsq; norm_num at hsq; exact hsq
  have hlog_pos : 0 < Real.log (2 / (1 / 2 : ℝ)) := Real.log_pos (by norm_num)
  have ht1 : 1 / (5 : ℝ) < (1 : ℝ) ^ (2 : ℝ) /
      ((4 / 3 : ℝ) * Real.log (2 / (1 / 2 : ℝ))) ^ ((2 : ℝ) / (4 / 3)) := by
    have hpow : ((4 / 3 : ℝ) * Real.log (2 / (1 / 2 : ℝ))) ^ ((2 : ℝ) / (4 / 3)) < 5 := by
      rw [show (2 : ℝ) / (4 / 3) = 3 / 2 by norm_num]
      refine (Real.rpow_lt_rpow (by positivity)
        (show (4 / 3 : ℝ) * Real.log (2 / (1 / 2 : ℝ)) < 8 / 3 by linarith) (by norm_num)).trans ?_
      rw [← Real.rpow_lt_rpow_iff (by positivity) (by norm_num) two_pos,
        ← Real.rpow_mul (by norm_num)]; norm_num
    rw [Real.one_rpow]
    exact one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos (by positivity) _) hpow
  have ht2 : 1 / (3 : ℝ) < (1 : ℝ) ^ (2 : ℝ) / (2 : ℝ) ^ ((2 : ℝ) * (1 - 1 / 4)) := by
    have hpow : (2 : ℝ) ^ ((2 : ℝ) * (1 - 1 / 4)) < 3 := by
      rw [show (2 : ℝ) * (1 - 1 / 4) = 3 / 2 by norm_num,
        ← Real.rpow_lt_rpow_iff (by positivity) (by norm_num) two_pos,
        ← Real.rpow_mul (by norm_num)]; norm_num
    rw [Real.one_rpow]; exact one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos two_pos _) hpow
  have hc_le : ∫ t in Set.Icc (0 : ℝ) 1, G t ^ (2 : ℝ) ≤ 2 / 45 := by
    simp_rw [hG, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc]
    simpa using hG1_le
  exact ⟨by simp_rw [hG]; exact integrableOn_const (hs := by simp [Real.volume_Icc]),
    hc_le.trans (by linarith), lt_of_le_of_lt hc_le (by linarith)⟩

private lemma nonvacuous_finite_err_sum {a : ℕ → ℝ → ℝ} {τ : ℝ≥0} {t : ℝ}
    (h0 : a 0 t = 1 / 20) (h1 : a 1 t = 0) :
    ∑ k ∈ Finset.range 2, (τ : ℝ) * (1 / 2 : ℝ) ^ k *
      (approxError a (fun k _ ↦ if k = 0 then (1 / 40 : ℝ) else 0) k t - |a k t|) =
      -(τ : ℝ) / 40 := by
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, mul_one, pow_one, approxError_def, h0, h1,
    ite_eq_right (by decide : ¬(1 : ℕ) = 0), sub_zero, abs_zero]
  norm_num; ring

private lemma nonvacuous_coeff_err_ne {a : ℕ → ℝ → ℝ} (h0 : a 0 0 = 1 / 20) (h2 : a 2 0 = 1 / 40) :
    approxError a (fun k _ ↦ if k = 0 then (1 / 40 : ℝ) else 0) 0 0 ≠ 0 ∧ a 2 0 ≠ 0 :=
  ⟨by rw [approxError_def, h0]; norm_num, by rw [h2]; norm_num⟩

end Helpers

/-! ### Chebyshev Type I Basis, Generating Function, and Repaired Error Bound -/

section ChebyshevTypeI

/-- Chebyshev Type I envelope expansion coefficient
`a_k(t) = ∫ x in -1..1, f(t, x) * TauCeti.chebyshevTEnvelope k x`. -/
@[expose] def chebyshevTCoeff (f : ℝ → ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, f t x * TauCeti.chebyshevTEnvelope k x

/-- Definitional unfolding of `chebyshevTCoeff`. -/
theorem chebyshevTCoeff_def (f : ℝ → ℝ → ℝ) (k : ℕ) (t : ℝ) :
    chebyshevTCoeff f k t = ∫ x in (-1 : ℝ)..1, f t x * TauCeti.chebyshevTEnvelope k x := rfl

private lemma measurable_chebyshevTEnvelope (n : ℕ) :
    Measurable (TauCeti.chebyshevTEnvelope n) := by
  have heq : TauCeti.chebyshevTEnvelope n = fun x ↦ (T ℝ n).eval x /
      Real.sqrt (TauCeti.chebyshevTNormSq n) * Real.sqrt (Real.sqrt (1 - x ^ 2)⁻¹) := by
    ext x; rw [TauCeti.chebyshevTEnvelope_def, TauCeti.normalizedChebyshevT_def]
  rw [heq]; fun_prop

private lemma coeFn_chebyshevTEnvelopeHilbertBasis_real (k : ℕ) :
    ⇑(TauCeti.chebyshevTEnvelopeHilbertBasis ℝ k) =ᵐ[volume.restrict (Set.Ioc (-1 : ℝ) 1)]
      TauCeti.chebyshevTEnvelope k := by
  filter_upwards [TauCeti.coeFn_chebyshevTEnvelopeHilbertBasis ℝ k] with x hx
  simpa only [Algebra.algebraMap_self, RingHom.id_apply] using hx

/-- Inner-product representation of `chebyshevTCoeff` against `chebyshevTEnvelopeHilbertBasis`. -/
theorem chebyshevTCoeff_eq_inner {f : ℝ → ℝ → ℝ} {t : ℝ}
    (hf : MemLp (f t) 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1))) (k : ℕ) :
    chebyshevTCoeff f k t =
      inner ℝ (TauCeti.chebyshevTEnvelopeHilbertBasis ℝ k) (hf.toLp (f t)) :=
  hilbertBasis_coeff_eq_inner coeFn_chebyshevTEnvelopeHilbertBasis_real hf k

/-- Identification of `chebyshevTCoeff` with `basisCoeff` for
`TauCeti.chebyshevTEnvelopeHilbertBasis ℝ`. -/
theorem chebyshevTCoeff_eq_basisCoeff {f : ℝ → ℝ → ℝ}
    (hf : ∀ t, MemLp (f t) 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1))) (k : ℕ) (t : ℝ) :
    chebyshevTCoeff f k t =
      basisCoeff (TauCeti.chebyshevTEnvelopeHilbertBasis ℝ) (fun r ↦ (hf r).toLp (f r)) k t := by
  rw [basisCoeff_eq_inner, chebyshevTCoeff_eq_inner (hf t) k]

/-- Classical generating function of the Chebyshev polynomials of the first kind: for
`x ∈ [-1, 1]` and `|ω| < 1`,
`∑_{k=0}^∞ T_k(x) ω^k = (1 - ω x) / (1 - 2 ω x + ω^2)`. -/
theorem hasSum_chebyshevT_mul_pow {x ω : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hω : |ω| < 1) :
    HasSum (fun k : ℕ ↦ (T ℝ k).eval x * ω ^ k)
      ((1 - ω * x) / (1 - 2 * ω * x + ω ^ 2)) := by
  let θ := Real.arccos x; have hcos : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
  let z : ℂ := (ω : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hnorm : ‖z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hω
  have hre := (hasSum_geometric_of_norm_lt_one hnorm).mapL Complex.reCLM
  have hterm (k : ℕ) : Complex.reCLM (z ^ k) = (T ℝ k).eval x * ω ^ k := by
    change (z ^ k).re = (T ℝ k).eval x * ω ^ k
    have hz : z ^ k = ((ω ^ k : ℝ) : ℂ) * Complex.exp (((k * θ : ℝ) : ℂ) * Complex.I) := by
      dsimp only [z]; rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
      congr 2; push_cast; ring
    have hcos_k : (T ℝ k).eval x = Real.cos ((k : ℝ) * θ) := by
      rw [← hcos, T_real_cos θ (k : ℤ)]; norm_cast
    rw [hz, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.I_re, Complex.I_im, hcos_k]; ring
  have hlim : Complex.reCLM (1 - z)⁻¹ = (1 - ω * x) / (1 - 2 * ω * x + ω ^ 2) := by
    change ((1 - z)⁻¹).re = (1 - ω * x) / (1 - 2 * ω * x + ω ^ 2)
    have hw : 1 - z = ((1 - ω * x : ℝ) : ℂ) + ((-(ω * Real.sin θ) : ℝ) : ℂ) * Complex.I := by
      dsimp only [z]; rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos]
      push_cast; ring
    have hnsq : Complex.normSq (1 - z) = 1 - 2 * ω * x + ω ^ 2 := by
      rw [hw, Complex.normSq_add_mul_I]
      have hsc := Real.cos_sq_add_sin_sq θ; rw [hcos] at hsc; linear_combination ω ^ 2 * hsc
    rw [Complex.inv_re, hnsq, hw]; simp
  rw [hlim] at hre; exact hre.congr_fun fun k ↦ (hterm k).symm

/-- Series-sum form of the Chebyshev Type I generating function on `[-1, 1]` for `|ω| < 1`. -/
theorem tsum_chebyshevT_mul_pow {x ω : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hω : |ω| < 1) :
    ∑' k : ℕ, (T ℝ k).eval x * ω ^ k = (1 - ω * x) / (1 - 2 * ω * x + ω ^ 2) :=
  (hasSum_chebyshevT_mul_pow hx hω).tsum_eq

/-- Parseval and Cauchy–Schwarz bound on the $\ell^1$-weighted Chebyshev Type I expansion
coefficients for `0 ≤ ω < 1`. -/
theorem chebyshevT_decay_norm_bound {f : ℝ → ℝ → ℝ} {t : ℝ}
    (hf : MemLp (f t) 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1)))
    {τ ω : ℝ} (hτ : 0 ≤ τ) (hω0 : 0 ≤ ω) (hω1 : ω < 1) :
    Summable (fun k : ℕ ↦ (τ * ω ^ k) * |chebyshevTCoeff f k t|) ∧
      ∑' k : ℕ, (τ * ω ^ k) * |chebyshevTCoeff f k t| ≤
        τ / Real.sqrt (1 - ω ^ 2) * Real.sqrt (∫ x in (-1 : ℝ)..1, f t x ^ 2) :=
  hilbertBasis_decay_norm_bound coeFn_chebyshevTEnvelopeHilbertBasis_real hf hτ hω0 hω1

/-- Repaired Chebyshev Type I $L_p(0, T)$ modeling-error probability inequality. -/
theorem chebyshevT_modelingError_lp_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T p γ β α δ ω : ℝ} {τ : ℝ≥0} (hp : 1 ≤ p) (hγ : 2 < γ)
    (hγβ : Real.HolderConjugate γ β) (hα0 : 0 < α) (hα1 : α < 1) (hδ : 0 < δ)
    (hω0 : 0 ≤ ω) (hω1 : ω < 1) (N : ℕ) {f : ℝ → ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict (Set.Icc 0 T)).prod (volume.restrict (Set.Ioc (-1 : ℝ) 1))))
    (hf_mem : ∀ t ∈ Set.Icc 0 T, MemLp (f t) 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1)))
    {X : ℝ → Ω → ℝ} {ξ : ℕ → Ω → ℝ}
    (hX : AEStronglyMeasurable (Function.uncurry X) ((volume.restrict (Set.Icc 0 T)).prod P))
    (hξ_indep : iIndepFun ξ P) (hξ_sub : ∀ k, subPhiENorm (mokliachukPhi γ) ⊤ (ξ k) P ≤
      ((τ * Real.toNNReal (ω ^ k) : ℝ≥0) : ℝ≥0∞))
    (hexp : HasBasisExpansion P X (chebyshevTCoeff f) ξ)
    {aHat : ℕ → ℝ → ℝ} (haHat : ∀ k ∈ Finset.range (N + 1),
      AEStronglyMeasurable (aHat k) (volume.restrict (Set.Icc 0 T)))
    (h_int : IntegrableOn (fun t ↦ ((τ : ℝ) / Real.sqrt (1 - ω ^ 2) *
      Real.sqrt (∫ x in (-1 : ℝ)..1, f t x ^ 2) + ∑ k ∈ Finset.range (N + 1), (τ : ℝ) * ω ^ k *
        (approxError (chebyshevTCoeff f) aHat k t - |chebyshevTCoeff f k t|)) ^ p)
      (Set.Icc 0 T) volume)
    (hc1 : (∫ t in Set.Icc 0 T, ((τ : ℝ) / Real.sqrt (1 - ω ^ 2) *
      Real.sqrt (∫ x in (-1 : ℝ)..1, f t x ^ 2) + ∑ k ∈ Finset.range (N + 1), (τ : ℝ) * ω ^ k *
        (approxError (chebyshevTCoeff f) aHat k t - |chebyshevTCoeff f k t|)) ^ p) ≤
      δ ^ p / (β * Real.log (2 / α)) ^ (p / β))
    (hc2 : (∫ t in Set.Icc 0 T, ((τ : ℝ) / Real.sqrt (1 - ω ^ 2) *
      Real.sqrt (∫ x in (-1 : ℝ)..1, f t x ^ 2) + ∑ k ∈ Finset.range (N + 1), (τ : ℝ) * ω ^ k *
        (approxError (chebyshevTCoeff f) aHat k t - |chebyshevTCoeff f k t|)) ^ p) <
      δ ^ p / p ^ (p * (1 - 1 / γ))) :
    P.real {ω' | δ < (∫ t in Set.Icc 0 T,
      |X t ω' - processModel₀ ξ aHat N t ω'| ^ p) ^ (1 / p)} ≤ α :=
  chebyshev_modelingError_lp_bound_of_hilbertBasis measurable_chebyshevTEnvelope
    coeFn_chebyshevTEnvelopeHilbertBasis_real hp hγ hγβ hα0 hα1 hδ hω0 hω1 N hf_meas hf_mem
    hX hξ_indep hξ_sub chebyshevTCoeff chebyshevTCoeff_def hexp haHat h_int hc1 hc2

end ChebyshevTypeI

/-! ### Chebyshev Type II Hilbert Basis, Generating Function, and Error Bounds -/

section ChebyshevTypeII

/-- The `n`-th Chebyshev Type II envelope function on `(-1, 1]`, orthonormal in
`L^2((-1, 1]; dx)`:
`chebyshevUEnvelope n x = √(2 / π) * √(√(1 - x^2)) * U_n(x)`. -/
@[expose] def chebyshevUEnvelope (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 / Real.pi) * Real.sqrt (Real.sqrt (1 - x ^ 2)) * (U ℝ (n : ℤ)).eval x

/-- Definitional unfolding of `chebyshevUEnvelope`. -/
theorem chebyshevUEnvelope_def (n : ℕ) (x : ℝ) :
    chebyshevUEnvelope n x =
      Real.sqrt (2 / Real.pi) * Real.sqrt (Real.sqrt (1 - x ^ 2)) * (U ℝ (n : ℤ)).eval x := rfl

/-- Continuity of `chebyshevUEnvelope n` on `ℝ`. -/
theorem continuous_chebyshevUEnvelope (n : ℕ) : Continuous (chebyshevUEnvelope n) := by
  have heq : chebyshevUEnvelope n = fun x ↦
      Real.sqrt (2 / Real.pi) * Real.sqrt (Real.sqrt (1 - x ^ 2)) * (U ℝ (n : ℤ)).eval x := rfl
  rw [heq]; fun_prop

/-- Square-integrability of `chebyshevUEnvelope n` on `(-1, 1]` with respect to Lebesgue measure. -/
theorem memLp_chebyshevUEnvelope (n : ℕ) :
    MemLp (chebyshevUEnvelope n) 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1)) := by
  rw [memLp_two_iff_integrable_sq (continuous_chebyshevUEnvelope n).aestronglyMeasurable]
  exact ((continuous_chebyshevUEnvelope n).pow 2).continuousOn.integrableOn_Icc.mono_set
    Set.Ioc_subset_Icc_self

/-- Orthonormality of `chebyshevUEnvelope` in `L^2((-1, 1]; dx)`. -/
theorem integral_chebyshevUEnvelope_mul_chebyshevUEnvelope (m n : ℕ) :
    ∫ x in (-1 : ℝ)..1, chebyshevUEnvelope m x * chebyshevUEnvelope n x =
      if m = n then 1 else 0 := by
  have heq : (fun x : ℝ ↦ chebyshevUEnvelope m x * chebyshevUEnvelope n x) = fun x ↦ (2 / Real.pi) *
      (Real.sqrt (1 - x ^ 2) * (U ℝ (m : ℤ)).eval x * (U ℝ (n : ℤ)).eval x) := by
    ext x; simp only [chebyshevUEnvelope_def]
    calc _ = (Real.sqrt (2 / Real.pi) * Real.sqrt (2 / Real.pi)) *
          ((Real.sqrt (Real.sqrt (1 - x ^ 2)) * Real.sqrt (Real.sqrt (1 - x ^ 2))) *
            (U ℝ (m : ℤ)).eval x * (U ℝ (n : ℤ)).eval x) := by ring
      _ = _ := by rw [Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt (Real.sqrt_nonneg _)]
  rw [intervalIntegral.integral_congr (fun x _ ↦ congrFun heq x),
    intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq_mul_U_mul_U m n]
  by_cases hmn : m = n
  · subst hmn; simp only [↓reduceIte]; field_simp [Real.pi_pos.ne']
  · simp [hmn]

private lemma ae_zero_lt_chebyshevUWeight :
    ∀ᵐ x ∂(volume.restrict (Set.Ioc (-1 : ℝ) 1)), 0 < Real.sqrt (1 - x ^ 2) := by
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := (-1 : ℝ)) (b := 1))]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])

private lemma integrable_exp_mul_abs_chebyshevUWeight (a : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (a * |x|))
      ((volume.restrict (Set.Ioc (-1 : ℝ) 1)).withDensity
        fun x ↦ ENNReal.ofReal (Real.sqrt (1 - x ^ 2))) := by
  rw [integrable_withDensity_iff_integrable_smul'
    (by fun_prop : Measurable fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hw : Integrable (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2))
      (volume.restrict (Set.Ioc (-1 : ℝ) 1)) :=
    (by fun_prop : Continuous fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)).continuousOn.integrableOn_Icc
      |>.mono_set Set.Ioc_subset_Icc_self
  simpa [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), smul_eq_mul, mul_comm] using
    Integrable.exp_abs_smul_of_ae_abs_le (𝕜 := ℝ) hw a 1 (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact abs_le.mpr ⟨hx.1.le, hx.2⟩)

private lemma integral_eval_U_real_mul_chebyshevUWeight (m n : ℕ) :
    (∫ x, (U ℝ (m : ℤ)).eval x * (U ℝ (n : ℤ)).eval x * Real.sqrt (1 - x ^ 2)
        ∂(volume.restrict (Set.Ioc (-1 : ℝ) 1))) = if m = n then Real.pi / 2 else 0 := by
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using integral_sqrt_one_sub_sq_mul_U_mul_U m n

private lemma memLp_normalizedChebyshevU_weighted (n : ℕ) :
    MemLp (fun x : ℝ ↦ (algebraMap ℝ ℝ) ((U ℝ (n : ℤ)).eval x / Real.sqrt (Real.pi / 2))) 2
      ((volume.restrict (Set.Ioc (-1 : ℝ) 1)).withDensity
        fun x ↦ ENNReal.ofReal (Real.sqrt (1 - x ^ 2))) :=
  TauCeti.memLp_two_bareNormalized (𝕜 := ℝ) ⟨1, one_pos, integrable_exp_mul_abs_chebyshevUWeight 1⟩
    (fun k ↦ U ℝ (k : ℤ)) (fun _ ↦ Real.pi / 2) n

/-- The `n`-th Chebyshev Type II envelope function as an element of `L^2((-1, 1]; dx)`. -/
def chebyshevUEnvelopeLp (n : ℕ) : Lp ℝ 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1)) :=
  (memLp_chebyshevUEnvelope n).toLp (chebyshevUEnvelope n)

/-- Almost-everywhere representative of `chebyshevUEnvelopeLp`. -/
theorem coeFn_chebyshevUEnvelopeLp (n : ℕ) :
    ⇑(chebyshevUEnvelopeLp n) =ᵐ[volume.restrict (Set.Ioc (-1 : ℝ) 1)] chebyshevUEnvelope n :=
  MemLp.coeFn_toLp _

/-- The Chebyshev Type II envelope functions form a Hilbert basis of `L^2((-1, 1]; dx)`. -/
def chebyshevUEnvelopeHilbertBasis :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1))) :=
  TauCeti.hilbertBasisOfOrthogonalSystem (𝕜 := ℝ) (fun n x ↦ (U ℝ (n : ℤ)).eval x)
    (fun x ↦ Real.sqrt (1 - x ^ 2)) (fun _ ↦ Real.pi / 2) ae_zero_lt_chebyshevUWeight
    (by fun_prop : Measurable fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)).aemeasurable
    (fun _ ↦ by positivity) integral_eval_U_real_mul_chebyshevUWeight
    memLp_normalizedChebyshevU_weighted
    (TauCeti.orthogonal_span_range_bareNormalizedLp_eq_bot (𝕜 := ℝ)
      (fun k ↦ U ℝ (k : ℤ)) (fun x ↦ Real.sqrt (1 - x ^ 2)) (fun _ ↦ Real.pi / 2)
      (fun k ↦ degree_U_natCast ℝ k) (fun _ ↦ by positivity)
      ⟨1, one_pos, integrable_exp_mul_abs_chebyshevUWeight 1⟩
      memLp_normalizedChebyshevU_weighted)

/-- Almost-everywhere identification of `chebyshevUEnvelopeHilbertBasis` with
`chebyshevUEnvelope`. -/
theorem coeFn_chebyshevUEnvelopeHilbertBasis (n : ℕ) :
    ⇑(chebyshevUEnvelopeHilbertBasis n) =ᵐ[volume.restrict (Set.Ioc (-1 : ℝ) 1)]
      chebyshevUEnvelope n := by
  rw [chebyshevUEnvelopeHilbertBasis]
  filter_upwards [TauCeti.coeFn_hilbertBasisOfOrthogonalSystem (𝕜 := ℝ)
      _ _ _ _ _ _ _ _ _ n] with x hx
  rw [hx, chebyshevUEnvelope_def]; simp only [Algebra.algebraMap_self, RingHom.id_apply]
  rw [show Real.sqrt (2 / Real.pi) = (Real.sqrt (Real.pi / 2))⁻¹ by rw [← Real.sqrt_inv, inv_div]]
  ring

/-- Equality of `chebyshevUEnvelopeHilbertBasis` and `chebyshevUEnvelopeLp` in `L^2`. -/
@[simp]
theorem coe_chebyshevUEnvelopeHilbertBasis :
    ⇑chebyshevUEnvelopeHilbertBasis = chebyshevUEnvelopeLp := by
  funext n
  exact Lp.ext ((coeFn_chebyshevUEnvelopeHilbertBasis n).trans (coeFn_chebyshevUEnvelopeLp n).symm)

/-- Chebyshev Type II envelope expansion coefficient
`a_k(t) = ∫ x in -1..1, f(t, x) * chebyshevUEnvelope k x`. -/
@[expose] def chebyshevUCoeff (f : ℝ → ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, f t x * chebyshevUEnvelope k x

/-- Definitional unfolding of `chebyshevUCoeff`. -/
theorem chebyshevUCoeff_def (f : ℝ → ℝ → ℝ) (k : ℕ) (t : ℝ) :
    chebyshevUCoeff f k t = ∫ x in (-1 : ℝ)..1, f t x * chebyshevUEnvelope k x := rfl

/-- Inner-product representation of `chebyshevUCoeff` against `chebyshevUEnvelopeHilbertBasis`. -/
theorem chebyshevUCoeff_eq_inner {f : ℝ → ℝ → ℝ} {t : ℝ}
    (hf : MemLp (f t) 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1))) (k : ℕ) :
    chebyshevUCoeff f k t = inner ℝ (chebyshevUEnvelopeHilbertBasis k) (hf.toLp (f t)) :=
  hilbertBasis_coeff_eq_inner coeFn_chebyshevUEnvelopeHilbertBasis hf k

/-- Identification of `chebyshevUCoeff` with `basisCoeff` for `chebyshevUEnvelopeHilbertBasis`. -/
theorem chebyshevUCoeff_eq_basisCoeff {f : ℝ → ℝ → ℝ}
    (hf : ∀ t, MemLp (f t) 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1))) (k : ℕ) (t : ℝ) :
    chebyshevUCoeff f k t =
      basisCoeff chebyshevUEnvelopeHilbertBasis (fun r ↦ (hf r).toLp (f r)) k t := by
  rw [basisCoeff_eq_inner, chebyshevUCoeff_eq_inner (hf t) k]

/-- Classical generating function of the Chebyshev polynomials of the second kind: for
`x ∈ [-1, 1]` and `|ω| < 1`, `∑_{k=0}^∞ U_k(x) ω^k = (1 - 2 ω x + ω^2)⁻¹`. -/
theorem hasSum_chebyshevU_mul_pow {x ω : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hω : |ω| < 1) :
    HasSum (fun k : ℕ ↦ (U ℝ (k : ℤ)).eval x * ω ^ k) (1 - 2 * ω * x + ω ^ 2)⁻¹ := by
  have hg := hasSum_gegenbauerPoly_mul_pow zero_lt_one hx hω
  rw [Real.rpow_neg_one, show 1 - 2 * x * ω + ω ^ 2 = 1 - 2 * ω * x + ω ^ 2 by ring] at hg
  exact hg.congr_fun fun k ↦ by rw [gegenbauerPoly_one_eq_chebyshevU ℝ k]

/-- Series-sum form of the Chebyshev Type II generating function on `[-1, 1]` for `|ω| < 1`. -/
theorem tsum_chebyshevU_mul_pow {x ω : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hω : |ω| < 1) :
    ∑' k : ℕ, (U ℝ (k : ℤ)).eval x * ω ^ k = (1 - 2 * ω * x + ω ^ 2)⁻¹ :=
  (hasSum_chebyshevU_mul_pow hx hω).tsum_eq

/-- Exact evaluation of the generating-function squared integral for `|ω| < 1`:
`∫ x in -1..1, ((1 - 2 ω x + ω^2)^2)⁻¹ = 2 / (1 - ω^2)^2`. -/
theorem integral_inv_sq_one_sub_two_mul_add_sq {ω : ℝ} (hω : |ω| < 1) :
    ∫ x in (-1 : ℝ)..1, ((1 - 2 * ω * x + ω ^ 2) ^ 2)⁻¹ = 2 / (1 - ω ^ 2) ^ 2 := by
  by_cases hω0 : ω = 0
  · subst hω0; simp; norm_num
  · let F : ℝ → ℝ := fun x ↦ (2 * ω * (1 - 2 * ω * x + ω ^ 2))⁻¹
    have hpos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < 1 - 2 * ω * x + ω ^ 2 := fun x hx ↦
      one_sub_two_mul_add_sq_pos hx hω
    have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt F ((1 - 2 * ω * x + ω ^ 2) ^ 2)⁻¹ x := fun x hx ↦ by
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      have hlin : HasDerivAt (fun t : ℝ ↦ 2 * ω * (1 - 2 * ω * t + ω ^ 2)) (-4 * ω ^ 2) x :=
        ((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul (2 * ω))).add
          (hasDerivAt_const x (ω ^ 2))).const_mul (2 * ω)).congr_deriv (by ring)
      refine (hlin.inv (mul_ne_zero (mul_ne_zero two_ne_zero hω0) (hpos x hx).ne')).congr_deriv ?_
      have hq : 1 - 2 * ω * x + ω ^ 2 ≠ 0 := (hpos x hx).ne'; field_simp [hω0, hq]; ring
    have hint : IntervalIntegrable (fun x : ℝ ↦ ((1 - 2 * ω * x + ω ^ 2) ^ 2)⁻¹) volume (-1) 1 :=
      (ContinuousOn.inv₀ (by fun_prop) fun x hx ↦ pow_ne_zero 2
        (hpos x (Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1) ▸ hx)).ne').intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h1m : 1 - ω ≠ 0 := by linarith [abs_lt.mp hω]
    have h1p : 1 + ω ≠ 0 := by linarith [abs_lt.mp hω]
    have hsq : 1 - ω ^ 2 ≠ 0 := by nlinarith [abs_lt.mp hω]
    dsimp only [F]; rw [show 1 - 2 * ω * 1 + ω ^ 2 = (1 - ω) ^ 2 by ring,
      show 1 - 2 * ω * (-1) + ω ^ 2 = (1 + ω) ^ 2 by ring]
    field_simp [hω0, h1m, h1p, hsq]; ring

/-- Closed form of the generating-function constant appearing in the Chebyshev Type II bound:
`√((2 / π) * ∫_{-1}^1 ((1 - 2 ω x + ω^2)^2)⁻¹ dx) = 2 / (√π * (1 - ω^2))`. -/
theorem sqrt_two_div_pi_mul_integral_inv_sq {ω : ℝ} (hω : |ω| < 1) :
    Real.sqrt (2 / Real.pi * ∫ x in (-1 : ℝ)..1, ((1 - 2 * ω * x + ω ^ 2) ^ 2)⁻¹) =
      2 / (Real.sqrt Real.pi * (1 - ω ^ 2)) := by
  rw [integral_inv_sq_one_sub_two_mul_add_sq hω]
  have h1ω : 0 < 1 - ω ^ 2 := by nlinarith [abs_lt.mp hω]
  have hsq : 2 / Real.pi * (2 / (1 - ω ^ 2) ^ 2) = (2 / (Real.sqrt Real.pi * (1 - ω ^ 2))) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]; field_simp [Real.pi_pos.ne', h1ω.ne']
  rw [hsq, Real.sqrt_sq (div_nonneg zero_le_two (mul_nonneg (Real.sqrt_nonneg _) h1ω.le))]

/-- Parseval and Cauchy–Schwarz bound on the $\ell^1$-weighted Chebyshev Type II expansion
coefficients for `0 ≤ ω < 1`. -/
theorem chebyshevU_decay_norm_bound {f : ℝ → ℝ → ℝ} {t : ℝ}
    (hf : MemLp (f t) 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1)))
    {τ ω : ℝ} (hτ : 0 ≤ τ) (hω0 : 0 ≤ ω) (hω1 : ω < 1) :
    Summable (fun k : ℕ ↦ (τ * ω ^ k) * |chebyshevUCoeff f k t|) ∧
      ∑' k : ℕ, (τ * ω ^ k) * |chebyshevUCoeff f k t| ≤
        τ / Real.sqrt (1 - ω ^ 2) * Real.sqrt (∫ x in (-1 : ℝ)..1, f t x ^ 2) :=
  hilbertBasis_decay_norm_bound coeFn_chebyshevUEnvelopeHilbertBasis hf hτ hω0 hω1

/-- Sharp repaired Chebyshev Type II $L_p(0, T)$ modeling-error probability inequality using the
Parseval–Cauchy–Schwarz constant `τ / √(1 - ω^2)`. -/
theorem chebyshevU_modelingError_lp_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T p γ β α δ ω : ℝ} {τ : ℝ≥0} (hp : 1 ≤ p) (hγ : 2 < γ)
    (hγβ : Real.HolderConjugate γ β) (hα0 : 0 < α) (hα1 : α < 1) (hδ : 0 < δ)
    (hω0 : 0 ≤ ω) (hω1 : ω < 1) (N : ℕ) {f : ℝ → ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict (Set.Icc 0 T)).prod (volume.restrict (Set.Ioc (-1 : ℝ) 1))))
    (hf_mem : ∀ t ∈ Set.Icc 0 T, MemLp (f t) 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1)))
    {X : ℝ → Ω → ℝ} {ξ : ℕ → Ω → ℝ}
    (hX : AEStronglyMeasurable (Function.uncurry X) ((volume.restrict (Set.Icc 0 T)).prod P))
    (hξ_indep : iIndepFun ξ P) (hξ_sub : ∀ k, subPhiENorm (mokliachukPhi γ) ⊤ (ξ k) P ≤
      ((τ * Real.toNNReal (ω ^ k) : ℝ≥0) : ℝ≥0∞))
    (hexp : HasBasisExpansion P X (chebyshevUCoeff f) ξ)
    {aHat : ℕ → ℝ → ℝ} (haHat : ∀ k ∈ Finset.range (N + 1),
      AEStronglyMeasurable (aHat k) (volume.restrict (Set.Icc 0 T)))
    (h_int : IntegrableOn (fun t ↦ ((τ : ℝ) / Real.sqrt (1 - ω ^ 2) *
      Real.sqrt (∫ x in (-1 : ℝ)..1, f t x ^ 2) + ∑ k ∈ Finset.range (N + 1), (τ : ℝ) * ω ^ k *
        (approxError (chebyshevUCoeff f) aHat k t - |chebyshevUCoeff f k t|)) ^ p)
      (Set.Icc 0 T) volume)
    (hc1 : (∫ t in Set.Icc 0 T, ((τ : ℝ) / Real.sqrt (1 - ω ^ 2) *
      Real.sqrt (∫ x in (-1 : ℝ)..1, f t x ^ 2) + ∑ k ∈ Finset.range (N + 1), (τ : ℝ) * ω ^ k *
        (approxError (chebyshevUCoeff f) aHat k t - |chebyshevUCoeff f k t|)) ^ p) ≤
      δ ^ p / (β * Real.log (2 / α)) ^ (p / β))
    (hc2 : (∫ t in Set.Icc 0 T, ((τ : ℝ) / Real.sqrt (1 - ω ^ 2) *
      Real.sqrt (∫ x in (-1 : ℝ)..1, f t x ^ 2) + ∑ k ∈ Finset.range (N + 1), (τ : ℝ) * ω ^ k *
        (approxError (chebyshevUCoeff f) aHat k t - |chebyshevUCoeff f k t|)) ^ p) <
      δ ^ p / p ^ (p * (1 - 1 / γ))) :
    P.real {ω' | δ < (∫ t in Set.Icc 0 T,
      |X t ω' - processModel₀ ξ aHat N t ω'| ^ p) ^ (1 / p)} ≤ α :=
  chebyshev_modelingError_lp_bound_of_hilbertBasis
    (fun k ↦ (continuous_chebyshevUEnvelope k).measurable)
    coeFn_chebyshevUEnvelopeHilbertBasis hp hγ hγβ hα0 hα1 hδ hω0 hω1 N hf_meas hf_mem
    hX hξ_indep hξ_sub chebyshevUCoeff chebyshevUCoeff_def hexp haHat h_int hc1 hc2

/-- Repaired generating-function form of the Chebyshev Type II $L_p(0, T)$ modeling-error
probability inequality, using the positive constant `2 τ / (√π * (1 - ω^2))`. -/
theorem chebyshevU_modelingError_lp_bound_gf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T p γ β α δ ω : ℝ} {τ : ℝ≥0} (hp : 1 ≤ p) (hγ : 2 < γ)
    (hγβ : Real.HolderConjugate γ β) (hα0 : 0 < α) (hα1 : α < 1) (hδ : 0 < δ)
    (hω0 : 0 ≤ ω) (hω1 : ω < 1) (N : ℕ) {f : ℝ → ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict (Set.Icc 0 T)).prod (volume.restrict (Set.Ioc (-1 : ℝ) 1))))
    (hf_mem : ∀ t ∈ Set.Icc 0 T, MemLp (f t) 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1)))
    {X : ℝ → Ω → ℝ} {ξ : ℕ → Ω → ℝ}
    (hX : AEStronglyMeasurable (Function.uncurry X) ((volume.restrict (Set.Icc 0 T)).prod P))
    (hξ_indep : iIndepFun ξ P) (hξ_sub : ∀ k, subPhiENorm (mokliachukPhi γ) ⊤ (ξ k) P ≤
      ((τ * Real.toNNReal (ω ^ k) : ℝ≥0) : ℝ≥0∞))
    (hexp : HasBasisExpansion P X (chebyshevUCoeff f) ξ)
    {aHat : ℕ → ℝ → ℝ} (haHat : ∀ k ∈ Finset.range (N + 1),
      AEStronglyMeasurable (aHat k) (volume.restrict (Set.Icc 0 T)))
    (h_int : IntegrableOn (fun t ↦ (2 * (τ : ℝ) / (Real.sqrt Real.pi * (1 - ω ^ 2)) *
      Real.sqrt (∫ x in (-1 : ℝ)..1, f t x ^ 2) + ∑ k ∈ Finset.range (N + 1), (τ : ℝ) * ω ^ k *
        (approxError (chebyshevUCoeff f) aHat k t - |chebyshevUCoeff f k t|)) ^ p)
      (Set.Icc 0 T) volume)
    (hc1 : (∫ t in Set.Icc 0 T, (2 * (τ : ℝ) / (Real.sqrt Real.pi * (1 - ω ^ 2)) *
      Real.sqrt (∫ x in (-1 : ℝ)..1, f t x ^ 2) + ∑ k ∈ Finset.range (N + 1), (τ : ℝ) * ω ^ k *
        (approxError (chebyshevUCoeff f) aHat k t - |chebyshevUCoeff f k t|)) ^ p) ≤
      δ ^ p / (β * Real.log (2 / α)) ^ (p / β))
    (hc2 : (∫ t in Set.Icc 0 T, (2 * (τ : ℝ) / (Real.sqrt Real.pi * (1 - ω ^ 2)) *
      Real.sqrt (∫ x in (-1 : ℝ)..1, f t x ^ 2) + ∑ k ∈ Finset.range (N + 1), (τ : ℝ) * ω ^ k *
        (approxError (chebyshevUCoeff f) aHat k t - |chebyshevUCoeff f k t|)) ^ p) <
      δ ^ p / p ^ (p * (1 - 1 / γ))) :
    P.real {ω' | δ < (∫ t in Set.Icc 0 T,
      |X t ω' - processModel₀ ξ aHat N t ω'| ^ p) ^ (1 / p)} ≤ α := by
  let G_s : ℝ → ℝ := fun t ↦ (τ : ℝ) / Real.sqrt (1 - ω ^ 2) *
    Real.sqrt (∫ x in (-1 : ℝ)..1, f t x ^ 2) + ∑ k ∈ Finset.range (N + 1), (τ : ℝ) * ω ^ k *
      (approxError (chebyshevUCoeff f) aHat k t - |chebyshevUCoeff f k t|)
  let G_gf : ℝ → ℝ := fun t ↦ 2 * (τ : ℝ) / (Real.sqrt Real.pi * (1 - ω ^ 2)) *
    Real.sqrt (∫ x in (-1 : ℝ)..1, f t x ^ 2) + ∑ k ∈ Finset.range (N + 1), (τ : ℝ) * ω ^ k *
      (approxError (chebyshevUCoeff f) aHat k t - |chebyshevUCoeff f k t|)
  have h1ω : 0 < 1 - ω ^ 2 := by nlinarith
  have hconst_le : (τ : ℝ) / Real.sqrt (1 - ω ^ 2) ≤
      2 * (τ : ℝ) / (Real.sqrt Real.pi * (1 - ω ^ 2)) := by
    have hsqrt_pi : Real.sqrt Real.pi < 2 :=
      (Real.sqrt_lt_sqrt Real.pi_pos.le (by linarith [Real.pi_lt_four])).trans_eq
        (Real.sqrt_sq zero_le_two)
    have hnum : Real.sqrt Real.pi * (1 - ω ^ 2) ≤ 2 * Real.sqrt (1 - ω ^ 2) := by
      have hle1 : Real.sqrt (1 - ω ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
      calc Real.sqrt Real.pi * (1 - ω ^ 2)
          = Real.sqrt Real.pi * (Real.sqrt (1 - ω ^ 2) * Real.sqrt (1 - ω ^ 2)) := by
            rw [Real.mul_self_sqrt h1ω.le]
        _ ≤ 2 * (1 * Real.sqrt (1 - ω ^ 2)) := by gcongr
        _ = 2 * Real.sqrt (1 - ω ^ 2) := by ring
    have hinv : (Real.sqrt (1 - ω ^ 2))⁻¹ ≤ 2 / (Real.sqrt Real.pi * (1 - ω ^ 2)) := by
      rw [inv_eq_one_div,
        div_le_div_iff₀ (Real.sqrt_pos.mpr h1ω) (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) h1ω)]
      linarith
    calc (τ : ℝ) / Real.sqrt (1 - ω ^ 2) = (τ : ℝ) * (Real.sqrt (1 - ω ^ 2))⁻¹ := div_eq_mul_inv _ _
      _ ≤ (τ : ℝ) * (2 / (Real.sqrt Real.pi * (1 - ω ^ 2))) :=
          mul_le_mul_of_nonneg_left hinv τ.coe_nonneg
      _ = 2 * (τ : ℝ) / (Real.sqrt Real.pi * (1 - ω ^ 2)) := by ring
  have hGs_nn (t : ℝ) (ht : t ∈ Set.Icc 0 T) : 0 ≤ G_s t := by
    have hdec := chebyshevU_decay_norm_bound (hf_mem t ht) τ.coe_nonneg hω0 hω1
    have htail := (hdec.1.sum_le_tsum (Finset.range (N + 1)) fun _ _ ↦ by positivity).trans hdec.2
    have hhead : 0 ≤ ∑ k ∈ Finset.range (N + 1),
        (τ : ℝ) * ω ^ k * approxError (chebyshevUCoeff f) aHat k t :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (approxError_nonneg _ _ _ _)
    dsimp only [G_s]; simp only [mul_sub, Finset.sum_sub_distrib]; linarith
  have hGs_le (t : ℝ) (ht : t ∈ Set.Icc 0 T) : G_s t ^ p ≤ G_gf t ^ p :=
    Real.rpow_le_rpow (hGs_nn t ht) (by dsimp only [G_s, G_gf]; gcongr) (by linarith)
  have hGs_meas : AEStronglyMeasurable (fun t ↦ G_s t ^ p) (volume.restrict (Set.Icc 0 T)) := by
    have ha_meas (k : ℕ) : AEStronglyMeasurable (chebyshevUCoeff f k)
        (volume.restrict (Set.Icc 0 T)) :=
      ((hf_meas.mul ((continuous_chebyshevUEnvelope
        k).measurable.aestronglyMeasurable.comp_snd)).integral_prod_right').congr
        (Eventually.of_forall fun t ↦ by
          simp only [Pi.mul_apply, Function.uncurry_apply_pair]
          rw [chebyshevUCoeff_def, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)])
    have hnorm_meas : AEStronglyMeasurable (fun t ↦ ∫ x in (-1 : ℝ)..1, f t x ^ 2)
        (volume.restrict (Set.Icc 0 T)) :=
      ((hf_meas.pow 2).integral_prod_right').congr (Eventually.of_forall fun t ↦ by
        simp only [Pi.pow_apply, Function.uncurry_apply_pair]
        rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)])
    exact (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).comp_aestronglyMeasurable
      (((Real.continuous_sqrt.comp_aestronglyMeasurable hnorm_meas).const_mul _).add
        (Finset.aestronglyMeasurable_fun_sum _ fun k hk ↦ ((((ha_meas k).sub (haHat k hk)).norm.sub
          (ha_meas k).norm).const_mul ((τ : ℝ) * ω ^ k)).congr
            (Eventually.of_forall fun t ↦ by simp [approxError_def])))
  have h_int_s : IntegrableOn (fun t ↦ G_s t ^ p) (Set.Icc 0 T) volume :=
    h_int.mono' hGs_meas <| ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hGs_nn t ht) p)]; exact hGs_le t ht
  have h_mono := setIntegral_mono_on h_int_s h_int measurableSet_Icc hGs_le
  exact chebyshevU_modelingError_lp_bound hp hγ hγβ hα0 hα1 hδ hω0 hω1 N hf_meas hf_mem
    hX hξ_indep hξ_sub hexp haHat h_int_s (h_mono.trans hc1) (h_mono.trans_lt hc2)

end ChebyshevTypeII

/-! ### Source Discrepancy Counterexamples and Non-Vacuity Witnesses -/

section ErrataAndWitnesses

/-- Incompatibility of unit variance `E[ξ_k^2] = 1` with geometrically decaying `B(φ)` norms
`τ_φ(ξ_k) ≤ τ ω^k` (`0 ≤ ω < 1`). -/
theorem inconsistent_unit_variance_subPhi_decay {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {γ β ω : ℝ} {τ : ℝ≥0} (hγ : 2 < γ)
    (hγβ : Real.HolderConjugate γ β) (hω0 : 0 ≤ ω) (hω1 : ω < 1) {ξ : ℕ → Ω → ℝ}
    (hξ_sub : ∀ k, subPhiENorm (mokliachukPhi γ) ⊤ (ξ k) P ≤
      ((τ * Real.toNNReal (ω ^ k) : ℝ≥0) : ℝ≥0∞)) :
    ¬ (∀ k, ∫ ω', ξ k ω' ^ 2 ∂P = 1) := by
  intro hvar
  have hbound (k : ℕ) : 1 ≤ 2 * (2 / Real.exp 1) ^ (2 / β) * ((τ : ℝ) * ω ^ k) ^ 2 := by
    have h2 := (integral_abs_rpow_le_of_subPhiENorm_mokliachukPhi (P := P) hγ hγβ
      (by norm_num : (1 : ℝ) ≤ 2) (τ := τ * Real.toNNReal (ω ^ k)) (hξ_sub k)).2
    simp only [NNReal.coe_mul, Real.coe_toNNReal _ (pow_nonneg hω0 k), Real.rpow_two, sq_abs] at h2
    rwa [hvar k] at h2
  have htend : Tendsto (fun k : ℕ ↦ 2 * (2 / Real.exp 1) ^ (2 / β) * ((τ : ℝ) * ω ^ k) ^ 2)
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul ((tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hω0 hω1)).pow 2))
  linarith [ge_of_tendsto htend (Eventually.of_forall hbound)]

private lemma integral_sq_unweighted_const_ne_one :
    ∫ _x in (-1 : ℝ)..1, (Real.sqrt (2 / Real.pi) * (1 : ℝ)) ^ 2 = 4 / Real.pi ∧
      (4 / Real.pi : ℝ) ≠ 1 := by
  refine ⟨?_, fun h1 ↦ by
    have h4 : Real.pi = 4 := ((div_eq_one_iff_eq Real.pi_pos.ne').mp h1).symm
    linarith [Real.pi_lt_four]⟩
  simp only [mul_one, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / Real.pi),
    intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma integral_quad_sub_one_unweighted (a : ℝ) :
    ∫ x in (-1 : ℝ)..1, (Real.sqrt (2 / Real.pi) * 1) *
      (Real.sqrt (2 / Real.pi) * (a * x ^ 2 - 1)) = 2 * (2 / 3 * a - 2) / Real.pi := by
  have heq : (fun x : ℝ ↦ (Real.sqrt (2 / Real.pi) * 1) *
      (Real.sqrt (2 / Real.pi) * (a * x ^ 2 - 1))) = fun x ↦ (2 / Real.pi) * (a * x ^ 2 - 1) := by
    ext x
    linear_combination (a * x ^ 2 - 1) * (Real.mul_self_sqrt (by positivity : 0 ≤ 2 / Real.pi))
  rw [intervalIntegral.integral_congr (fun x _ ↦ congrFun heq x),
    intervalIntegral.integral_const_mul]
  have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (a / 3) * t ^ 3 - t) (a * x ^ 2 - 1) x := fun x _ ↦
    (((hasDerivAt_pow 3 x).const_mul (a / 3)).sub (hasDerivAt_id x)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun x : ℝ ↦ a * x ^ 2 - 1).intervalIntegrable (-1) 1)]; ring

/-- Counterexample showing that the unweighted Chebyshev Type I function `√(2/π) T_0` is not
normalized in `L^2((-1, 1); dx)`: its squared norm is `4 / π ≠ 1`. -/
theorem paperChebyshevT_norm_sq_zero_ne_one :
    ∫ x in (-1 : ℝ)..1, (Real.sqrt (2 / Real.pi) * (T ℝ 0).eval x) ^ 2 = 4 / Real.pi ∧
      (4 / Real.pi : ℝ) ≠ 1 := by
  simpa only [T_zero, eval_one] using integral_sq_unweighted_const_ne_one

/-- Counterexample showing that the unweighted Chebyshev Type I functions `√(2/π) T_0` and
`√(2/π) T_2` are not orthogonal in `L^2((-1, 1); dx)`. -/
theorem paperChebyshevT_zero_two_ne_zero :
    ∫ x in (-1 : ℝ)..1, (Real.sqrt (2 / Real.pi) * (T ℝ 0).eval x) *
        (Real.sqrt (2 / Real.pi) * (T ℝ 2).eval x) = -(4 / (3 * Real.pi)) ∧
      -(4 / (3 * Real.pi)) ≠ 0 := by
  have heq : ∫ x in (-1 : ℝ)..1, (Real.sqrt (2 / Real.pi) * (T ℝ 0).eval x) *
      (Real.sqrt (2 / Real.pi) * (T ℝ 2).eval x) = -(4 / (3 * Real.pi)) := by
    simp only [T_zero, T_two, eval_one, eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X]
    rw [integral_quad_sub_one_unweighted 2]; ring
  exact ⟨heq, neg_ne_zero.mpr (div_ne_zero (by norm_num)
    (mul_ne_zero (by norm_num) Real.pi_pos.ne'))⟩

/-- Counterexample showing that the unweighted Chebyshev Type II function `√(2/π) U_0` is not
normalized in `L^2((-1, 1); dx)`: its squared norm is `4 / π ≠ 1`. -/
theorem paperChebyshevU_norm_sq_zero_ne_one :
    ∫ x in (-1 : ℝ)..1, (Real.sqrt (2 / Real.pi) * (U ℝ 0).eval x) ^ 2 = 4 / Real.pi ∧
      (4 / Real.pi : ℝ) ≠ 1 := by
  simpa only [U_zero, eval_one] using integral_sq_unweighted_const_ne_one

/-- Counterexample showing that the unweighted Chebyshev Type II functions `√(2/π) U_0` and
`√(2/π) U_2` are not orthogonal in `L^2((-1, 1); dx)`. -/
theorem paperChebyshevU_zero_two_ne_zero :
    ∫ x in (-1 : ℝ)..1, (Real.sqrt (2 / Real.pi) * (U ℝ 0).eval x) *
        (Real.sqrt (2 / Real.pi) * (U ℝ 2).eval x) = 4 / (3 * Real.pi) ∧
      (4 / (3 * Real.pi) : ℝ) ≠ 0 := by
  have heq : ∫ x in (-1 : ℝ)..1, (Real.sqrt (2 / Real.pi) * (U ℝ 0).eval x) *
      (Real.sqrt (2 / Real.pi) * (U ℝ 2).eval x) = 4 / (3 * Real.pi) := by
    simp only [U_zero, U_two, eval_one, eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X]
    rw [integral_quad_sub_one_unweighted 4]; ring
  exact ⟨heq, div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) Real.pi_pos.ne')⟩

/-- Counterexample showing that `(1 - ω x) / (2 - ω x + ω^2)` differs from the Chebyshev Type I
generating function `∑_{k=0}^∞ T_k(x) ω^k` at `x = 0, ω = 1/2`. -/
theorem line379_gfT_counterexample :
    ∑' k : ℕ, (T ℝ k).eval 0 * (1 / 2 : ℝ) ^ k = 4 / 5 ∧
      (1 - (1 / 2 : ℝ) * 0) / (2 - (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) ^ 2) = 4 / 9 ∧
      ∑' k : ℕ, (T ℝ k).eval 0 * (1 / 2 : ℝ) ^ k ≠
        (1 - (1 / 2 : ℝ) * 0) / (2 - (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) ^ 2) := by
  have hsum : ∑' k : ℕ, (T ℝ k).eval 0 * (1 / 2 : ℝ) ^ k = 4 / 5 := by
    rw [tsum_chebyshevT_mul_pow (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1) (by norm_num)]; norm_num
  have hpaper : (1 - (1 / 2 : ℝ) * 0) / (2 - (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) ^ 2) = 4 / 9 := by
    norm_num
  exact ⟨hsum, hpaper, by rw [hsum, hpaper]; norm_num⟩

/-- Literal `D_T(ω)` expression appearing in the source Chebyshev Type I bound. -/
@[expose] def paperDT (ω : ℝ) : ℝ :=
  2 * (1 / (ω * (4 + 3 * ω ^ 2 + ω ^ 4))) *
    (ω * (5 + 5 * ω ^ 2 + 2 * ω ^ 2) +
      (4 + 7 * ω ^ 2 + 4 * ω ^ 4 + ω ^ 6) *
        Real.log ((ω ^ 2 - ω + 2) / (ω ^ 2 + ω + 2)))

/-- Definitional unfolding of `paperDT`. -/
theorem paperDT_def (ω : ℝ) :
    paperDT ω =
      2 * (1 / (ω * (4 + 3 * ω ^ 2 + ω ^ 4))) *
        (ω * (5 + 5 * ω ^ 2 + 2 * ω ^ 2) +
          (4 + 7 * ω ^ 2 + 4 * ω ^ 4 + ω ^ 6) *
            Real.log ((ω ^ 2 - ω + 2) / (ω ^ 2 + ω + 2))) := rfl

private lemma paperDT_half_bounds : 0 < paperDT (1 / 2) ∧ paperDT (1 / 2) < 404 / 693 := by
  have heq : paperDT (1 / 2) = 216 / 77 - 5 * Real.log (11 / 7) := by
    rw [paperDT_def, show (((1 / 2 : ℝ) ^ 2 - 1 / 2 + 2) / ((1 / 2 : ℝ) ^ 2 + 1 / 2 + 2)) =
      (11 / 7)⁻¹ by norm_num, Real.log_inv]; ring
  have hlog_lb : (4 / 9 : ℝ) < Real.log (11 / 7) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hle := (abs_sub_le_iff.mp (Real.exp_bound (x := (4 / 9 : ℝ)) (by norm_num) (n := 3)
      (by norm_num))).1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.succ_eq_add_one] at hle; norm_num at hle; linarith
  have hlog_ub : Real.log (11 / 7) < 1 / 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hbd := Real.sum_le_exp_of_nonneg (x := (1 / 2 : ℝ)) (by norm_num) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hbd
    norm_num at hbd; linarith
  rw [heq]; exact ⟨by linarith, by linarith⟩

/-- Counterexample showing that replacing `(1 - ω^2)^{-1/2}` by `√(2/π) √(paperDT ω)` in the
Chebyshev Type I bound fails, even on a genuine `TauCeti.chebyshevTEnvelope`-expanded process. -/
theorem theorem5_DT_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (T p γ β α δ ω : ℝ) (τ : ℝ≥0) (N : ℕ) (f : ℝ → ℝ → ℝ) (ξ : ℕ → Ω → ℝ)
      (aHat : ℕ → ℝ → ℝ) (X : ℝ → Ω → ℝ), 0 < T ∧ 1 ≤ p ∧ 2 < γ ∧ Real.HolderConjugate γ β ∧
      0 < α ∧ α < 1 ∧ 0 < δ ∧ 0 ≤ ω ∧ ω < 1 ∧ 0 ≤ paperDT ω ∧ iIndepFun ξ P ∧
      (∀ k, subPhiENorm (mokliachukPhi γ) ⊤ (ξ k) P ≤
        ((τ * Real.toNNReal (ω ^ k) : ℝ≥0) : ℝ≥0∞)) ∧
      AEStronglyMeasurable (Function.uncurry f)
        ((volume.restrict (Set.Icc 0 T)).prod (volume.restrict (Set.Ioc (-1 : ℝ) 1))) ∧
      (∀ t ∈ Set.Icc 0 T, MemLp (f t) 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1))) ∧
      AEStronglyMeasurable (Function.uncurry X) ((volume.restrict (Set.Icc 0 T)).prod P) ∧
      HasBasisExpansion P X (chebyshevTCoeff f) ξ ∧
      (∀ k ∈ Finset.range (N + 1),
        AEStronglyMeasurable (aHat k) (volume.restrict (Set.Icc 0 T))) ∧
      IntegrableOn (fun t ↦
        (Real.sqrt (2 / Real.pi) * (τ : ℝ) * Real.sqrt (∫ x in (-1 : ℝ)..1, f t x ^ 2) *
            Real.sqrt (paperDT ω) -
          ∑ k ∈ Finset.range (N + 1), (τ : ℝ) * ω ^ k * aHat k t) ^ p)
        (Set.Icc 0 T) volume ∧
      (∫ t in Set.Icc 0 T,
        (Real.sqrt (2 / Real.pi) * (τ : ℝ) * Real.sqrt (∫ x in (-1 : ℝ)..1, f t x ^ 2) *
            Real.sqrt (paperDT ω) -
          ∑ k ∈ Finset.range (N + 1), (τ : ℝ) * ω ^ k * aHat k t) ^ p) ≤
        δ ^ p / (β * Real.log (2 / α)) ^ (p / β) ∧
      (∫ t in Set.Icc 0 T,
        (Real.sqrt (2 / Real.pi) * (τ : ℝ) * Real.sqrt (∫ x in (-1 : ℝ)..1, f t x ^ 2) *
            Real.sqrt (paperDT ω) -
          ∑ k ∈ Finset.range (N + 1), (τ : ℝ) * ω ^ k * aHat k t) ^ p) <
        δ ^ p / p ^ (p * (1 - 1 / γ)) ∧
      α < P.real {ω' | δ < (∫ t in Set.Icc 0 T,
        |X t ω' - processModel₀ ξ aHat N t ω'| ^ p) ^ (1 / p)} := by
  let Ω := ℕ → ℝ; let P : Measure Ω := radPiMeasure; let τ : ℝ≥0 := Real.toNNReal √2
  let ξ : ℕ → Ω → ℝ := fun k u ↦ (1 / 2 : ℝ) ^ k * u k
  let f : ℝ → ℝ → ℝ := fun _ x ↦
    (101 / 100 : ℝ) * TauCeti.chebyshevTEnvelope 0 x + 0 * TauCeti.chebyshevTEnvelope 2 x
  let X : ℝ → Ω → ℝ := fun _ u ↦ (101 / 100 : ℝ) * ξ 0 u + 0 * ξ 2 u
  let aHat : ℕ → ℝ → ℝ := fun _ _ ↦ 0; have hξ_props := radPiMeasure_scaled_properties
  obtain ⟨hf_meas, hf_mem, hX_meas, _, hnorm_sq, hexp⟩ := two_term_expansion_properties
    measurable_chebyshevTEnvelope coeFn_chebyshevTEnvelopeHilbertBasis_real
    chebyshevTCoeff chebyshevTCoeff_def (101 / 100) 0 1
  have hγβ : Real.HolderConjugate 4 (4 / 3) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hDT := paperDT_half_bounds
  let C : ℝ := (2 / Real.sqrt Real.pi) * (101 / 100) * Real.sqrt (paperDT (1 / 2))
  have h_val (t : ℝ) : (Real.sqrt (2 / Real.pi) * (τ : ℝ) *
      Real.sqrt (∫ x in (-1 : ℝ)..1, f t x ^ 2) * Real.sqrt (paperDT (1 / 2)) -
      ∑ k ∈ Finset.range 1, (τ : ℝ) * (1 / 2 : ℝ) ^ k * aHat k t) ^ (1 : ℝ) = C := by
    have hnorm : ∫ x in (-1 : ℝ)..1, f t x ^ 2 = (101 / 100 : ℝ) ^ 2 := by rw [hnorm_sq t]; ring
    simp only [Finset.range_one, Finset.sum_singleton, aHat, mul_zero, sub_zero, Real.rpow_one, τ,
      Real.coe_toNNReal _ (Real.sqrt_nonneg 2), hnorm,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 101 / 100), C, Real.sqrt_div zero_le_two]
    linear_combination (101 / 100 / Real.sqrt Real.pi * Real.sqrt (paperDT (1 / 2))) *
      (Real.mul_self_sqrt zero_le_two)
  have hC_lt : C < 9 / 10 := by
    have hCsq : C ^ 2 = (4 / Real.pi) * (101 / 100) ^ 2 * paperDT (1 / 2) := by
      dsimp only [C]; rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt Real.pi_pos.le,
        Real.sq_sqrt hDT.1.le]; norm_num
    have hdiv : (4 : ℝ) / Real.pi < 4 / 3 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) Real.pi_gt_three
    have hsq : C ^ 2 < (9 / 10 : ℝ) ^ 2 := hCsq ▸ (mul_lt_mul'
      (mul_le_mul_of_nonneg_right hdiv.le (by positivity)) hDT.2 hDT.1.le (by positivity)).trans
        (by norm_num)
    nlinarith
  have hc_eq : (∫ t in Set.Icc (0 : ℝ) 1, (Real.sqrt (2 / Real.pi) * (τ : ℝ) *
      Real.sqrt (∫ x in (-1 : ℝ)..1, f t x ^ 2) * Real.sqrt (paperDT (1 / 2)) -
      ∑ k ∈ Finset.range 1, (τ : ℝ) * (1 / 2 : ℝ) ^ k * aHat k t) ^ (1 : ℝ)) = C := by
    simp_rw [h_val, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc]; norm_num
  have hc1 : (∫ t in Set.Icc (0 : ℝ) 1, (Real.sqrt (2 / Real.pi) * (τ : ℝ) *
      Real.sqrt (∫ x in (-1 : ℝ)..1, f t x ^ 2) * Real.sqrt (paperDT (1 / 2)) -
      ∑ k ∈ Finset.range 1, (τ : ℝ) * (1 / 2 : ℝ) ^ k * aHat k t) ^ (1 : ℝ)) ≤
      (1 : ℝ) ^ (1 : ℝ) / ((4 / 3 : ℝ) * Real.log (2 / (19 / 20 : ℝ))) ^ ((1 : ℝ) / (4 / 3)) := by
    rw [hc_eq, Real.one_rpow]
    have hlog_ub : Real.log (2 / (19 / 20 : ℝ)) < 4 / 5 := by
      rw [show (2 : ℝ) / (19 / 20) = 40 / 19 by norm_num, Real.log_lt_iff_lt_exp (by norm_num)]
      have hbd := Real.sum_le_exp_of_nonneg (x := (4 / 5 : ℝ)) (by norm_num) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hbd
      norm_num at hbd; linarith
    have hlog_pos : 0 < Real.log (2 / (19 / 20 : ℝ)) := Real.log_pos (by norm_num)
    have hpow_le :
        ((4 / 3 : ℝ) * Real.log (2 / (19 / 20 : ℝ))) ^ ((1 : ℝ) / (4 / 3)) ≤ 16 / 15 := by
      rw [show (1 : ℝ) / (4 / 3) = 3 / 4 by norm_num]
      simpa using (Real.rpow_le_rpow (by positivity)
        (show (4 / 3 : ℝ) * Real.log (2 / (19 / 20 : ℝ)) ≤ 16 / 15 by linarith)
        (by norm_num : (0 : ℝ) ≤ 3 / 4)).trans (Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1 : ℝ) ≤ 16 / 15) (by norm_num : (3 : ℝ) / 4 ≤ 1))
    exact hC_lt.le.trans ((by norm_num : (9 / 10 : ℝ) ≤ 1 / (16 / 15)).trans
      (one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) _) hpow_le))
  have h_fail : (19 / 20 : ℝ) < P.real {ω' | (1 : ℝ) < (∫ t in Set.Icc (0 : ℝ) 1,
      |X t ω' - processModel₀ ξ aHat 0 t ω'| ^ (1 : ℝ)) ^ (1 / (1 : ℝ))} := by
    have hp1 := probReal_single_mode_error_eq_one (c₀ := 101 / 100) (a₀ := 0) (δ := 1) (p := 1)
      one_pos (by norm_num); dsimp only at hp1; rw [hp1]; norm_num
  exact ⟨Ω, inferInstance, P, inferInstance, 1, 1, 4, 4 / 3, 19 / 20, 1, 1 / 2, τ, 0, f, ξ,
    aHat, X, one_pos, le_rfl, by norm_num, hγβ, by norm_num, by norm_num, one_pos, by norm_num,
    by norm_num, hDT.1.le, hξ_props.1, hξ_props.2.2.1, hf_meas, fun t _ ↦ hf_mem t, hX_meas,
    hexp, fun _ _ ↦ aestronglyMeasurable_const,
    by simp_rw [h_val]; exact integrableOn_const (hs := by simp [Real.volume_Icc]),
    hc1, by rw [hc_eq]; simpa using hC_lt.trans (by norm_num), h_fail⟩

/-- Counterexample showing that replacing `+ ∑ τ ω^k (δ_k - |a_k|)` by `- ∑ τ ω^k \hat{a}_k`
invalidates the Chebyshev Type I error bound for odd `p = 3`. -/
theorem theorem5_sub_aHat_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (T p γ β α δ ω : ℝ) (τ : ℝ≥0) (N : ℕ) (f : ℝ → ℝ → ℝ) (ξ : ℕ → Ω → ℝ)
      (aHat : ℕ → ℝ → ℝ) (X : ℝ → Ω → ℝ), 0 < T ∧ 1 ≤ p ∧ 2 < γ ∧ Real.HolderConjugate γ β ∧
      0 < α ∧ α < 1 ∧ 0 < δ ∧ 0 ≤ ω ∧ ω < 1 ∧ iIndepFun ξ P ∧
      (∀ k, subPhiENorm (mokliachukPhi γ) ⊤ (ξ k) P ≤
        ((τ * Real.toNNReal (ω ^ k) : ℝ≥0) : ℝ≥0∞)) ∧
      AEStronglyMeasurable (Function.uncurry f)
        ((volume.restrict (Set.Icc 0 T)).prod (volume.restrict (Set.Ioc (-1 : ℝ) 1))) ∧
      (∀ t ∈ Set.Icc 0 T, MemLp (f t) 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1))) ∧
      AEStronglyMeasurable (Function.uncurry X) ((volume.restrict (Set.Icc 0 T)).prod P) ∧
      HasBasisExpansion P X (chebyshevTCoeff f) ξ ∧
      (∀ k ∈ Finset.range (N + 1),
        AEStronglyMeasurable (aHat k) (volume.restrict (Set.Icc 0 T))) ∧
      IntegrableOn (fun t ↦ ((τ : ℝ) / Real.sqrt (1 - ω ^ 2) *
        Real.sqrt (∫ x in (-1 : ℝ)..1, f t x ^ 2) - ∑ k ∈ Finset.range (N + 1),
          (τ : ℝ) * ω ^ k * aHat k t) ^ p) (Set.Icc 0 T) volume ∧
      (∫ t in Set.Icc 0 T, ((τ : ℝ) / Real.sqrt (1 - ω ^ 2) *
        Real.sqrt (∫ x in (-1 : ℝ)..1, f t x ^ 2) - ∑ k ∈ Finset.range (N + 1),
          (τ : ℝ) * ω ^ k * aHat k t) ^ p) ≤ δ ^ p / (β * Real.log (2 / α)) ^ (p / β) ∧
      (∫ t in Set.Icc 0 T, ((τ : ℝ) / Real.sqrt (1 - ω ^ 2) *
        Real.sqrt (∫ x in (-1 : ℝ)..1, f t x ^ 2) - ∑ k ∈ Finset.range (N + 1),
          (τ : ℝ) * ω ^ k * aHat k t) ^ p) < δ ^ p / p ^ (p * (1 - 1 / γ)) ∧
      α < P.real {ω' | δ < (∫ t in Set.Icc 0 T,
        |X t ω' - processModel₀ ξ aHat N t ω'| ^ p) ^ (1 / p)} := by
  let Ω := ℕ → ℝ; let P : Measure Ω := radPiMeasure; let τ : ℝ≥0 := Real.toNNReal √2
  let ξ : ℕ → Ω → ℝ := fun k u ↦ (1 / 2 : ℝ) ^ k * u k
  let f : ℝ → ℝ → ℝ := fun _ x ↦
    (1 / 10 : ℝ) * TauCeti.chebyshevTEnvelope 0 x + 0 * TauCeti.chebyshevTEnvelope 2 x
  let X : ℝ → Ω → ℝ := fun _ u ↦ (1 / 10 : ℝ) * ξ 0 u + 0 * ξ 2 u
  let aHat : ℕ → ℝ → ℝ := fun _ _ ↦ 2; have hξ_props := radPiMeasure_scaled_properties
  obtain ⟨hf_meas, hf_mem, hX_meas, _, hnorm_sq, hexp⟩ := two_term_expansion_properties
    measurable_chebyshevTEnvelope coeFn_chebyshevTEnvelopeHilbertBasis_real
    chebyshevTCoeff chebyshevTCoeff_def (1 / 10) 0 1
  have hγβ : Real.HolderConjugate 4 (4 / 3) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  let B : ℝ := Real.sqrt 2 * (1 / (5 * Real.sqrt 3) - 2)
  have hB_neg : B < 0 := by
    have hsqrt3 : 1 < Real.sqrt 3 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have hfrac : 1 / (5 * Real.sqrt 3) < 1 / 5 :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    exact mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr two_pos) (by linarith)
  have h_val (t : ℝ) : ((τ : ℝ) / Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) *
      Real.sqrt (∫ x in (-1 : ℝ)..1, f t x ^ 2) -
      ∑ k ∈ Finset.range 1, (τ : ℝ) * (1 / 2 : ℝ) ^ k * aHat k t) ^ (3 : ℝ) = B ^ 3 := by
    have hnorm : ∫ x in (-1 : ℝ)..1, f t x ^ 2 = (1 / 10 : ℝ) ^ 2 := by rw [hnorm_sq t]; ring
    have h34 : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) = Real.sqrt 3 / 2 := by
      rw [show (1 : ℝ) - (1 / 2 : ℝ) ^ 2 = 3 / 4 by norm_num, Real.sqrt_div (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, aHat, τ,
      Real.coe_toNNReal _ (Real.sqrt_nonneg 2), hnorm,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10), h34]
    rw [show ∀ x : ℝ, x ^ (3 : ℝ) = x ^ 3 from fun x ↦ by norm_cast]
    congr 1; dsimp only [B]; field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]; ring
  obtain ⟨h_int, hc1, hc2⟩ := neg_const_cube_thresholds h_val hB_neg
  have h_fail : (1 / 2 : ℝ) < P.real {ω' | (1 : ℝ) < (∫ t in Set.Icc (0 : ℝ) 1,
      |X t ω' - processModel₀ ξ aHat 0 t ω'| ^ (3 : ℝ)) ^ (1 / (3 : ℝ))} := by
    have hp1 := probReal_single_mode_error_eq_one (c₀ := 1 / 10) (a₀ := 2) (δ := 1) (p := 3)
      (by norm_num) (by norm_num); dsimp only at hp1; rw [hp1]; norm_num
  exact ⟨Ω, inferInstance, P, inferInstance, 1, 3, 4, 4 / 3, 1 / 2, 1, 1 / 2, τ, 0, f, ξ,
    aHat, X, one_pos, by norm_num, by norm_num, hγβ, by norm_num, by norm_num, one_pos,
    by norm_num, by norm_num, hξ_props.1, hξ_props.2.2.1, hf_meas, fun t _ ↦ hf_mem t,
    hX_meas, hexp, fun _ _ ↦ aestronglyMeasurable_const, h_int, hc1, hc2, h_fail⟩

/-- Counterexample showing that using `ω^2 - 1` instead of `1 - ω^2` in the denominator of the
Chebyshev Type II bound makes the integrand negative for `0 ≤ ω < 1` and odd `p = 3`. -/
theorem theorem6_neg_denom_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (T p γ β α δ ω : ℝ) (τ : ℝ≥0) (N : ℕ) (f : ℝ → ℝ → ℝ) (ξ : ℕ → Ω → ℝ)
      (aHat : ℕ → ℝ → ℝ) (X : ℝ → Ω → ℝ), 0 < T ∧ 1 ≤ p ∧ 2 < γ ∧ Real.HolderConjugate γ β ∧
      0 < α ∧ α < 1 ∧ 0 < δ ∧ 0 ≤ ω ∧ ω < 1 ∧ iIndepFun ξ P ∧
      (∀ k, subPhiENorm (mokliachukPhi γ) ⊤ (ξ k) P ≤
        ((τ * Real.toNNReal (ω ^ k) : ℝ≥0) : ℝ≥0∞)) ∧
      AEStronglyMeasurable (Function.uncurry f)
        ((volume.restrict (Set.Icc 0 T)).prod (volume.restrict (Set.Ioc (-1 : ℝ) 1))) ∧
      (∀ t ∈ Set.Icc 0 T, MemLp (f t) 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1))) ∧
      AEStronglyMeasurable (Function.uncurry X) ((volume.restrict (Set.Icc 0 T)).prod P) ∧
      HasBasisExpansion P X (chebyshevUCoeff f) ξ ∧
      (∀ k ∈ Finset.range (N + 1),
        AEStronglyMeasurable (aHat k) (volume.restrict (Set.Icc 0 T))) ∧
      IntegrableOn (fun t ↦ (2 * (τ : ℝ) / (Real.sqrt Real.pi * (ω ^ 2 - 1)) *
        Real.sqrt (∫ x in (-1 : ℝ)..1, f t x ^ 2) - ∑ k ∈ Finset.range (N + 1),
          (τ : ℝ) * ω ^ k * aHat k t) ^ p) (Set.Icc 0 T) volume ∧
      (∫ t in Set.Icc 0 T, (2 * (τ : ℝ) / (Real.sqrt Real.pi * (ω ^ 2 - 1)) *
        Real.sqrt (∫ x in (-1 : ℝ)..1, f t x ^ 2) - ∑ k ∈ Finset.range (N + 1),
          (τ : ℝ) * ω ^ k * aHat k t) ^ p) ≤ δ ^ p / (β * Real.log (2 / α)) ^ (p / β) ∧
      (∫ t in Set.Icc 0 T, (2 * (τ : ℝ) / (Real.sqrt Real.pi * (ω ^ 2 - 1)) *
        Real.sqrt (∫ x in (-1 : ℝ)..1, f t x ^ 2) - ∑ k ∈ Finset.range (N + 1),
          (τ : ℝ) * ω ^ k * aHat k t) ^ p) < δ ^ p / p ^ (p * (1 - 1 / γ)) ∧
      α < P.real {ω' | δ < (∫ t in Set.Icc 0 T,
        |X t ω' - processModel₀ ξ aHat N t ω'| ^ p) ^ (1 / p)} := by
  let Ω := ℕ → ℝ; let P : Measure Ω := radPiMeasure; let τ : ℝ≥0 := Real.toNNReal √2
  let ξ : ℕ → Ω → ℝ := fun k u ↦ (1 / 2 : ℝ) ^ k * u k
  let f : ℝ → ℝ → ℝ := fun _ x ↦ 2 * chebyshevUEnvelope 0 x + 0 * chebyshevUEnvelope 2 x
  let X : ℝ → Ω → ℝ := fun _ u ↦ 2 * ξ 0 u + 0 * ξ 2 u
  let aHat : ℕ → ℝ → ℝ := fun _ _ ↦ 0; have hξ_props := radPiMeasure_scaled_properties
  obtain ⟨hf_meas, hf_mem, hX_meas, _, hnorm_sq, hexp⟩ := two_term_expansion_properties
    (fun k ↦ (continuous_chebyshevUEnvelope k).measurable) coeFn_chebyshevUEnvelopeHilbertBasis
    chebyshevUCoeff chebyshevUCoeff_def 2 0 1
  have hγβ : Real.HolderConjugate 4 (4 / 3) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  let B : ℝ := -(16 * Real.sqrt 2 / (3 * Real.sqrt Real.pi))
  have hB_neg : B < 0 := neg_neg_iff_pos.mpr (div_pos
    (mul_pos (by norm_num) (Real.sqrt_pos.mpr two_pos))
    (mul_pos (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos)))
  have h_val (t : ℝ) : (2 * (τ : ℝ) / (Real.sqrt Real.pi * ((1 / 2 : ℝ) ^ 2 - 1)) *
      Real.sqrt (∫ x in (-1 : ℝ)..1, f t x ^ 2) -
      ∑ k ∈ Finset.range 1, (τ : ℝ) * (1 / 2 : ℝ) ^ k * aHat k t) ^ (3 : ℝ) = B ^ 3 := by
    have hnorm : ∫ x in (-1 : ℝ)..1, f t x ^ 2 = (2 : ℝ) ^ 2 := by rw [hnorm_sq t]; ring
    simp only [Finset.range_one, Finset.sum_singleton, aHat, mul_zero, sub_zero,
      τ, Real.coe_toNNReal _ (Real.sqrt_nonneg 2), hnorm, Real.sqrt_sq zero_le_two]
    rw [show ∀ x : ℝ, x ^ (3 : ℝ) = x ^ 3 from fun x ↦ by norm_cast]; congr 1; dsimp only [B]; ring
  obtain ⟨h_int, hc1, hc2⟩ := neg_const_cube_thresholds h_val hB_neg
  have h_fail : (1 / 2 : ℝ) < P.real {ω' | (1 : ℝ) < (∫ t in Set.Icc (0 : ℝ) 1,
      |X t ω' - processModel₀ ξ aHat 0 t ω'| ^ (3 : ℝ)) ^ (1 / (3 : ℝ))} := by
    have hp1 := probReal_single_mode_error_eq_one (c₀ := 2) (a₀ := 0) (δ := 1) (p := 3)
      (by norm_num) (by norm_num); dsimp only at hp1; rw [hp1]; norm_num
  exact ⟨Ω, inferInstance, P, inferInstance, 1, 3, 4, 4 / 3, 1 / 2, 1, 1 / 2, τ, 0, f, ξ,
    aHat, X, one_pos, by norm_num, by norm_num, hγβ, by norm_num, by norm_num, one_pos,
    by norm_num, by norm_num, hξ_props.1, hξ_props.2.2.1, hf_meas, fun t _ ↦ hf_mem t,
    hX_meas, hexp, fun _ _ ↦ aestronglyMeasurable_const, h_int, hc1, hc2, h_fail⟩

/-- Joint non-vacuity witness for `chebyshevT_modelingError_lp_bound` on an infinite-dimensional
scaled Rademacher series with strictly nonzero finite error and strictly nonzero tail. -/
theorem theorem5_repaired_nonvacuous :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (T p γ β α δ ω : ℝ) (τ : ℝ≥0) (N : ℕ) (f : ℝ → ℝ → ℝ) (ξ : ℕ → Ω → ℝ)
      (aHat : ℕ → ℝ → ℝ) (X : ℝ → Ω → ℝ), 0 < T ∧ 1 ≤ p ∧ 2 < γ ∧ Real.HolderConjugate γ β ∧
      0 < α ∧ α < 1 ∧ 0 < δ ∧ 0 ≤ ω ∧ ω < 1 ∧ iIndepFun ξ P ∧
      (∀ k, subPhiENorm (mokliachukPhi γ) ⊤ (ξ k) P ≤
        ((τ * Real.toNNReal (ω ^ k) : ℝ≥0) : ℝ≥0∞)) ∧
      AEStronglyMeasurable (Function.uncurry f)
        ((volume.restrict (Set.Icc 0 T)).prod (volume.restrict (Set.Ioc (-1 : ℝ) 1))) ∧
      (∀ t ∈ Set.Icc 0 T, MemLp (f t) 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1))) ∧
      AEStronglyMeasurable (Function.uncurry X) ((volume.restrict (Set.Icc 0 T)).prod P) ∧
      HasBasisExpansion P X (chebyshevTCoeff f) ξ ∧
      (∀ k ∈ Finset.range (N + 1),
        AEStronglyMeasurable (aHat k) (volume.restrict (Set.Icc 0 T))) ∧
      approxError (chebyshevTCoeff f) aHat 0 0 ≠ 0 ∧ chebyshevTCoeff f 2 0 ≠ 0 ∧
      IntegrableOn (fun t ↦ ((τ : ℝ) / Real.sqrt (1 - ω ^ 2) *
        Real.sqrt (∫ x in (-1 : ℝ)..1, f t x ^ 2) + ∑ k ∈ Finset.range (N + 1), (τ : ℝ) * ω ^ k *
          (approxError (chebyshevTCoeff f) aHat k t - |chebyshevTCoeff f k t|)) ^ p)
        (Set.Icc 0 T) volume ∧
      (∫ t in Set.Icc 0 T, ((τ : ℝ) / Real.sqrt (1 - ω ^ 2) *
        Real.sqrt (∫ x in (-1 : ℝ)..1, f t x ^ 2) + ∑ k ∈ Finset.range (N + 1), (τ : ℝ) * ω ^ k *
          (approxError (chebyshevTCoeff f) aHat k t - |chebyshevTCoeff f k t|)) ^ p) ≤
        δ ^ p / (β * Real.log (2 / α)) ^ (p / β) ∧
      (∫ t in Set.Icc 0 T, ((τ : ℝ) / Real.sqrt (1 - ω ^ 2) *
        Real.sqrt (∫ x in (-1 : ℝ)..1, f t x ^ 2) + ∑ k ∈ Finset.range (N + 1), (τ : ℝ) * ω ^ k *
          (approxError (chebyshevTCoeff f) aHat k t - |chebyshevTCoeff f k t|)) ^ p) <
        δ ^ p / p ^ (p * (1 - 1 / γ)) ∧
      P.real {ω' | δ < (∫ t in Set.Icc 0 T,
        |X t ω' - processModel₀ ξ aHat N t ω'| ^ p) ^ (1 / p)} ≤ α := by
  let Ω := ℕ → ℝ; let P : Measure Ω := radPiMeasure; let τ : ℝ≥0 := Real.toNNReal √2
  let ξ : ℕ → Ω → ℝ := fun k u ↦ (1 / 2 : ℝ) ^ k * u k
  let f : ℝ → ℝ → ℝ := fun _ x ↦
    (1 / 20 : ℝ) * TauCeti.chebyshevTEnvelope 0 x + (1 / 40 : ℝ) * TauCeti.chebyshevTEnvelope 2 x
  let X : ℝ → Ω → ℝ := fun _ u ↦ (1 / 20 : ℝ) * ξ 0 u + (1 / 40 : ℝ) * ξ 2 u
  let aHat : ℕ → ℝ → ℝ := fun k _ ↦ if k = 0 then (1 / 40 : ℝ) else 0
  have hξ_props := radPiMeasure_scaled_properties
  obtain ⟨hf_meas, hf_mem, hX_meas, ha_val, hnorm_sq, hexp⟩ := two_term_expansion_properties
    measurable_chebyshevTEnvelope coeFn_chebyshevTEnvelopeHilbertBasis_real
    chebyshevTCoeff chebyshevTCoeff_def (1 / 20) (1 / 40) 1
  have hγβ : Real.HolderConjugate 4 (4 / 3) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  let G₁ : ℝ := (τ : ℝ) / Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) * Real.sqrt (1 / 320) - (τ : ℝ) / 40
  have h_val (t : ℝ) : ((τ : ℝ) / Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) *
      Real.sqrt (∫ x in (-1 : ℝ)..1, f t x ^ 2) + ∑ k ∈ Finset.range 2, (τ : ℝ) * (1 / 2 : ℝ) ^ k *
        (approxError (chebyshevTCoeff f) aHat k t - |chebyshevTCoeff f k t|)) ^ (2 : ℝ) =
      G₁ ^ 2 := by
    rw [show ∫ x in (-1 : ℝ)..1, f t x ^ 2 = 1 / 320 by rw [hnorm_sq t]; norm_num,
      nonvacuous_finite_err_sum ((ha_val 0 t).trans (by norm_num))
        ((ha_val 1 t).trans (by norm_num)), Real.rpow_two]; dsimp only [G₁]; ring
  have hG1_le : G₁ ^ 2 ≤ 2 / 45 := by
    have hsub : 0 ≤ (Real.sqrt (1 - (1 / 2 : ℝ) ^ 2))⁻¹ * Real.sqrt (1 / 320) - 1 / 40 := by
      rw [sub_nonneg, ← Real.sqrt_inv, ← Real.sqrt_mul (by norm_num),
        show (1 / 40 : ℝ) = Real.sqrt ((1 / 40) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hnn : 0 ≤ G₁ := (show G₁ = (τ : ℝ) * ((Real.sqrt (1 - (1 / 2 : ℝ) ^ 2))⁻¹ *
      Real.sqrt (1 / 320) - 1 / 40) by dsimp only [G₁]; ring) ▸ mul_nonneg τ.coe_nonneg hsub
    have hub : G₁ ≤ Real.sqrt 2 / Real.sqrt (3 / 4) * Real.sqrt (1 / 320) := by
      dsimp only [G₁, τ]; rw [Real.coe_toNNReal _ (Real.sqrt_nonneg 2)]
      linarith [Real.sqrt_nonneg 2]
    refine (pow_le_pow_left₀ hnn hub 2).trans ?_
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num)]; norm_num
  obtain ⟨h_int, hc1, hc2⟩ := nonneg_const_sq_thresholds h_val hG1_le
  have hne := nonvacuous_coeff_err_ne ((ha_val 0 0).trans (by norm_num))
    ((ha_val 2 0).trans (by norm_num))
  have hbound := chebyshevT_modelingError_lp_bound (P := P) (T := 1) (by norm_num : (1 : ℝ) ≤ 2)
    (by norm_num : (2 : ℝ) < 4) hγβ (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) one_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) 1 hf_meas (fun t _ ↦ hf_mem t) hX_meas hξ_props.1
    hξ_props.2.2.1 hexp (fun _ _ ↦ aestronglyMeasurable_const) h_int hc1 hc2
  exact ⟨Ω, inferInstance, P, inferInstance, 1, 2, 4, 4 / 3, 1 / 2, 1, 1 / 2, τ, 1, f, ξ,
    aHat, X, one_pos, by norm_num, by norm_num, hγβ, by norm_num, by norm_num, one_pos,
    by norm_num, by norm_num, hξ_props.1, hξ_props.2.2.1, hf_meas, fun t _ ↦ hf_mem t,
    hX_meas, hexp, fun _ _ ↦ aestronglyMeasurable_const, hne.1, hne.2, h_int, hc1, hc2, hbound⟩

/-- Joint non-vacuity witness for `chebyshevU_modelingError_lp_bound_gf` on an
infinite-dimensional scaled Rademacher series with strictly nonzero finite error and tail. -/
theorem theorem6_repaired_nonvacuous :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (T p γ β α δ ω : ℝ) (τ : ℝ≥0) (N : ℕ) (f : ℝ → ℝ → ℝ) (ξ : ℕ → Ω → ℝ)
      (aHat : ℕ → ℝ → ℝ) (X : ℝ → Ω → ℝ), 0 < T ∧ 1 ≤ p ∧ 2 < γ ∧ Real.HolderConjugate γ β ∧
      0 < α ∧ α < 1 ∧ 0 < δ ∧ 0 ≤ ω ∧ ω < 1 ∧ iIndepFun ξ P ∧
      (∀ k, subPhiENorm (mokliachukPhi γ) ⊤ (ξ k) P ≤
        ((τ * Real.toNNReal (ω ^ k) : ℝ≥0) : ℝ≥0∞)) ∧
      AEStronglyMeasurable (Function.uncurry f)
        ((volume.restrict (Set.Icc 0 T)).prod (volume.restrict (Set.Ioc (-1 : ℝ) 1))) ∧
      (∀ t ∈ Set.Icc 0 T, MemLp (f t) 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1))) ∧
      AEStronglyMeasurable (Function.uncurry X) ((volume.restrict (Set.Icc 0 T)).prod P) ∧
      HasBasisExpansion P X (chebyshevUCoeff f) ξ ∧
      (∀ k ∈ Finset.range (N + 1),
        AEStronglyMeasurable (aHat k) (volume.restrict (Set.Icc 0 T))) ∧
      approxError (chebyshevUCoeff f) aHat 0 0 ≠ 0 ∧ chebyshevUCoeff f 2 0 ≠ 0 ∧
      IntegrableOn (fun t ↦ (2 * (τ : ℝ) / (Real.sqrt Real.pi * (1 - ω ^ 2)) *
        Real.sqrt (∫ x in (-1 : ℝ)..1, f t x ^ 2) + ∑ k ∈ Finset.range (N + 1), (τ : ℝ) * ω ^ k *
          (approxError (chebyshevUCoeff f) aHat k t - |chebyshevUCoeff f k t|)) ^ p)
        (Set.Icc 0 T) volume ∧
      (∫ t in Set.Icc 0 T, (2 * (τ : ℝ) / (Real.sqrt Real.pi * (1 - ω ^ 2)) *
        Real.sqrt (∫ x in (-1 : ℝ)..1, f t x ^ 2) + ∑ k ∈ Finset.range (N + 1), (τ : ℝ) * ω ^ k *
          (approxError (chebyshevUCoeff f) aHat k t - |chebyshevUCoeff f k t|)) ^ p) ≤
        δ ^ p / (β * Real.log (2 / α)) ^ (p / β) ∧
      (∫ t in Set.Icc 0 T, (2 * (τ : ℝ) / (Real.sqrt Real.pi * (1 - ω ^ 2)) *
        Real.sqrt (∫ x in (-1 : ℝ)..1, f t x ^ 2) + ∑ k ∈ Finset.range (N + 1), (τ : ℝ) * ω ^ k *
          (approxError (chebyshevUCoeff f) aHat k t - |chebyshevUCoeff f k t|)) ^ p) <
        δ ^ p / p ^ (p * (1 - 1 / γ)) ∧
      P.real {ω' | δ < (∫ t in Set.Icc 0 T,
        |X t ω' - processModel₀ ξ aHat N t ω'| ^ p) ^ (1 / p)} ≤ α := by
  let Ω := ℕ → ℝ; let P : Measure Ω := radPiMeasure; let τ : ℝ≥0 := Real.toNNReal √2
  let ξ : ℕ → Ω → ℝ := fun k u ↦ (1 / 2 : ℝ) ^ k * u k
  let f : ℝ → ℝ → ℝ := fun _ x ↦
    (1 / 20 : ℝ) * chebyshevUEnvelope 0 x + (1 / 40 : ℝ) * chebyshevUEnvelope 2 x
  let X : ℝ → Ω → ℝ := fun _ u ↦ (1 / 20 : ℝ) * ξ 0 u + (1 / 40 : ℝ) * ξ 2 u
  let aHat : ℕ → ℝ → ℝ := fun k _ ↦ if k = 0 then (1 / 40 : ℝ) else 0
  have hξ_props := radPiMeasure_scaled_properties
  obtain ⟨hf_meas, hf_mem, hX_meas, ha_val, hnorm_sq, hexp⟩ := two_term_expansion_properties
    (fun k ↦ (continuous_chebyshevUEnvelope k).measurable) coeFn_chebyshevUEnvelopeHilbertBasis
    chebyshevUCoeff chebyshevUCoeff_def (1 / 20) (1 / 40) 1
  have hγβ : Real.HolderConjugate 4 (4 / 3) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  let G₁ : ℝ := 2 * (τ : ℝ) / (Real.sqrt Real.pi * (1 - (1 / 2 : ℝ) ^ 2)) * Real.sqrt (1 / 320) -
    (τ : ℝ) / 40
  have h_val (t : ℝ) : (2 * (τ : ℝ) / (Real.sqrt Real.pi * (1 - (1 / 2 : ℝ) ^ 2)) *
      Real.sqrt (∫ x in (-1 : ℝ)..1, f t x ^ 2) + ∑ k ∈ Finset.range 2, (τ : ℝ) * (1 / 2 : ℝ) ^ k *
        (approxError (chebyshevUCoeff f) aHat k t - |chebyshevUCoeff f k t|)) ^ (2 : ℝ) =
      G₁ ^ 2 := by
    rw [show ∫ x in (-1 : ℝ)..1, f t x ^ 2 = 1 / 320 by rw [hnorm_sq t]; norm_num,
      nonvacuous_finite_err_sum ((ha_val 0 t).trans (by norm_num))
        ((ha_val 1 t).trans (by norm_num)), Real.rpow_two]; dsimp only [G₁]; ring
  have hG1_le : G₁ ^ 2 ≤ 2 / 45 := by
    have hsqrt_pi_lt : Real.sqrt Real.pi < 2 :=
      (Real.sqrt_lt_sqrt Real.pi_pos.le (by linarith [Real.pi_lt_four])).trans_eq
        (Real.sqrt_sq zero_le_two)
    have hsqrt_pi_gt : Real.sqrt 3 < Real.sqrt Real.pi :=
      Real.sqrt_lt_sqrt (by norm_num) Real.pi_gt_three
    have hnn : 0 ≤ G₁ := by
      have h1 : (1 / 40 : ℝ) ≤ (4 / 3) * Real.sqrt (1 / 320) := by
        rw [show (1 / 40 : ℝ) = Real.sqrt ((1 / 40) ^ 2) from (Real.sqrt_sq (by norm_num)).symm,
          show (4 / 3 : ℝ) * Real.sqrt (1 / 320) = Real.sqrt ((4 / 3) ^ 2 * (1 / 320)) by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]]
        exact Real.sqrt_le_sqrt (by norm_num)
      have h2' : 4 / 3 ≤ 2 / (Real.sqrt Real.pi * (1 - (1 / 2 : ℝ) ^ 2)) := by
        rw [le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (by norm_num))]; nlinarith
      exact (show G₁ = (τ : ℝ) * (2 / (Real.sqrt Real.pi * (1 - (1 / 2 : ℝ) ^ 2)) *
        Real.sqrt (1 / 320) - 1 / 40) by dsimp only [G₁]; ring) ▸ mul_nonneg τ.coe_nonneg
          (sub_nonneg.mpr (h1.trans (mul_le_mul_of_nonneg_right h2' (Real.sqrt_nonneg _))))
    have hub : G₁ ≤ 2 * Real.sqrt 2 / (Real.sqrt 3 * (3 / 4)) * Real.sqrt (1 / 320) := by
      have hinv : (Real.sqrt Real.pi * (1 - (1 / 2 : ℝ) ^ 2))⁻¹ ≤ (Real.sqrt 3 * (3 / 4))⁻¹ := by
        rw [inv_le_inv₀ (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (by norm_num))
          (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num))]; linarith
      have h1 : 2 * (τ : ℝ) / (Real.sqrt Real.pi * (1 - (1 / 2 : ℝ) ^ 2)) *
          Real.sqrt (1 / 320) ≤
          2 * Real.sqrt 2 / (Real.sqrt 3 * (3 / 4)) * Real.sqrt (1 / 320) := by
        rw [show (τ : ℝ) = Real.sqrt 2 from Real.coe_toNNReal _ (Real.sqrt_nonneg 2),
          div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv (by positivity))
          (Real.sqrt_nonneg _)
      dsimp only [G₁]; linarith [τ.coe_nonneg]
    refine (pow_le_pow_left₀ hnn hub 2).trans ?_
    rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt (by norm_num)]; norm_num
  obtain ⟨h_int, hc1, hc2⟩ := nonneg_const_sq_thresholds h_val hG1_le
  have hne := nonvacuous_coeff_err_ne ((ha_val 0 0).trans (by norm_num))
    ((ha_val 2 0).trans (by norm_num))
  have hbound := chebyshevU_modelingError_lp_bound_gf (P := P) (T := 1) (by norm_num : (1 : ℝ) ≤ 2)
    (by norm_num : (2 : ℝ) < 4) hγβ (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) one_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) 1 hf_meas (fun t _ ↦ hf_mem t) hX_meas hξ_props.1
    hξ_props.2.2.1 hexp (fun _ _ ↦ aestronglyMeasurable_const) h_int hc1 hc2
  exact ⟨Ω, inferInstance, P, inferInstance, 1, 2, 4, 4 / 3, 1 / 2, 1, 1 / 2, τ, 1, f, ξ,
    aHat, X, one_pos, by norm_num, by norm_num, hγβ, by norm_num, by norm_num, one_pos,
    by norm_num, by norm_num, hξ_props.1, hξ_props.2.2.1, hf_meas, fun t _ ↦ hf_mem t,
    hX_meas, hexp, fun _ _ ↦ aestronglyMeasurable_const, hne.1, hne.2, h_int, hc1, hc2, hbound⟩

end ErrataAndWitnesses

end Papers.arxiv_2503_17532

end
