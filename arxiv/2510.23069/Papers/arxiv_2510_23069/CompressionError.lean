module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Rinaldi, Alvise Sommariva, Marco
   Vianello, "Effective numerical integration on complex shaped elements by discrete signed
   measures", arXiv:2510.23069v1, https://arxiv.org/abs/2510.23069. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_23069.Compression

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ChebyshevGauss
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Measure

/-!
# Cumulative Error Estimates, Counterexample, and Compression Remarks

Formalization of the cumulative error estimate, special cases, explicit Chebyshev counterexample to
coefficient `1`, and structural remarks (Section 2) of *Effective numerical integration on complex
shaped elements by discrete signed measures* (arXiv:2510.23069) under standard Lean axioms.

As in `Papers.arxiv_2510_23069.Compression`, `isPolyDetermining_support_of_orthonormal` and
`card_nodes_ge_of_ortho` derive polynomial determination of `lam.support` (`hdet`) and the
node-count lower bound (`hMN`) from `hp`, `hortho`, and `hexact2n`, so those redundant hypotheses
are omitted on `prop_errest_repaired`, `prop_errest_repaired_of_compactSpace`,
`prop_errest_coeff_one_of_mtilde_eq`, `prop_errest_coeff_one_of_mem_poly`, and
`remark3_dom_dominating_terms` (while node containment `x i ∈ lam.support` is retained since
`hf : ContinuousOn f lam.support` is used at `x i`). The full original hypothesis list is retained
inside `exists_counterexample_prop_errest_coeff_one` and `not_prop_errest_coeff_one` so the
counterexample refutes the literal paper statement in full generality.

## Main declarations

* `prop_errest_repaired`, `prop_errest_repaired_of_compactSpace`: repaired cumulative error
  estimate (with factor `2` on `E_n(f; B)` in the moment-perturbation term).
* `prop_errest_coeff_one_of_mtilde_eq`, `prop_errest_coeff_one_of_mem_poly`: special cases
  (unperturbed moments and exact degree-`n` polynomial integrands) where coefficient `1` holds.
* `exists_counterexample_prop_errest_coeff_one`, `not_prop_errest_coeff_one`: explicit Chebyshev
  counterexample refuting coefficient `1` in the general moment-perturbation bound.
* `remark2_disjoint_supports`: non-degenerate witness of exact linear quadrature from a disjoint
  Chebyshev support (`[2, 3]` compressed onto `[-1, 1]`).
* `remark3_dom_dominating_terms`, `remark3_dom_quadratic_residual`: dominating-error decomposition
  with quadratic higher-order cross-product residual.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2510.23069v1`, Section 2, lines 201–260):
  - Proposition 2.1, Eq. (7) (L216–245): `prop_errest_repaired`,
    `prop_errest_repaired_of_compactSpace`, `prop_errest_coeff_one_of_mtilde_eq`,
    `prop_errest_coeff_one_of_mem_poly`, `exists_counterexample_prop_errest_coeff_one`,
    `not_prop_errest_coeff_one`.
  - Remark 2.2 (L201–210): `remark2_disjoint_supports`.
  - Remark 2.3, Eq. (8) (L247–260): `remark3_dom_dominating_terms`,
    `remark3_dom_quadratic_residual`.

## Formalization Notes

* In Proposition 2.1, the coefficient of `E_n(f; B)` inside the
  `\Vert \mathbf{m} - \tilde{\mathbf{m}} \Vert_2` factor is stated as `1`, whereas passing from
  `\Vert p \Vert_{L^2_\lambda(B)}` to `\Vert f \Vert_{L^2_\lambda(B)}` contributes one factor of
  `\sqrt{\lambda(B)} E_n(f; B)` and splitting `\langle \mathbf{w} - \tilde{\mathbf{w}},
  \mathbf{f} - \mathbf{p} \rangle` contributes a second factor. `not_prop_errest_coeff_one` gives
  an explicit counterexample to coefficient `1`, and `prop_errest_repaired` proves the repaired
  bound with `2 * E_n(f; B)`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators Finset Matrix Polynomial Real

namespace Papers.arxiv_2510_23069

private lemma restrict_support_eq_self {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    μ.restrict μ.support = μ :=
  Measure.restrict_eq_self_of_ae_mem (Filter.eventually_mem_set.mpr μ.support_mem_ae)

private lemma integrableOn_support_iff {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IntegrableOn f μ.support μ ↔ Integrable f μ := by
  rw [IntegrableOn, restrict_support_eq_self]

private lemma measureReal_support_eq_univ {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    μ.real μ.support = μ.real Set.univ := by
  rw [Measure.real, Measure.real]
  congr 1
  rw [← Set.univ_inter μ.support, ← Measure.restrict_apply MeasurableSet.univ,
    restrict_support_eq_self]

/-! ### 5. Repaired Error Estimate, Special Cases, and Counterexample to Coefficient 1 -/

section ErrorEstimate

/-- **Repaired cumulative error estimate**: when `Ω ⊆ B` and `B` is bounded, for any
`f` continuous on `B`, perturbed function samples `ftilde`, and perturbed moments `mtilde`
yielding `wtilde = D(u) V mtilde`, the quadrature error satisfies
`|∫_Ω f dμ - ⟨wtilde, ftilde⟩| ≤ (μ(Ω) + ‖w‖₁) E_n(f; B) + ‖w‖₁ ‖f - ftilde‖_∞ +
(‖f‖_{L^2_λ(B)} + √(λ(B)) (2 E_n(f; B) + ‖f - ftilde‖_∞)) ‖m - mtilde‖₂`. -/
theorem prop_errest_repaired {d n : ℕ}
    {μ lam : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] [IsFiniteMeasure lam]
    {p : Fin ((n + d).choose d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : ∀ j, p j ∈ TauCeti.polynomialsDegLE (Fin d) n)
    (hortho : ∀ j k, ∫ z, p j z * p k z ∂lam = if j = k then 1 else 0)
    {ι : Type*} [Fintype ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} {u : ι → ℝ}
    (hu : ∀ i, 0 < u i) (hx : ∀ i, x i ∈ lam.support)
    (hexact2n : ∀ q ∈ TauCeti.polynomialsDegLE (Fin d) (2 * n),
      ∫ z, q z ∂lam = ∑ i, u i * q (x i))
    (hsub : μ.support ⊆ lam.support) (hbdd : Bornology.IsBounded lam.support)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f lam.support)
    (ftilde : ι → ℝ) (mtilde : Fin ((n + d).choose d) → ℝ) :
    |∫ z in μ.support, f z ∂μ - ∑ i, cheapWeights u p x mtilde i * ftilde i| ≤
      (μ.real μ.support + ∑ i, |cheapWeights u p x (momentVec μ p) i|) *
          bestUniformPolyError lam.support lam.isClosed_support hbdd n f hf +
        (∑ i, |cheapWeights u p x (momentVec μ p) i|) * ‖fun i ↦ f (x i) - ftilde i‖ +
        (Real.sqrt (∫ z in lam.support, f z ^ 2 ∂lam) +
          Real.sqrt (lam.real lam.support) *
            (2 * bestUniformPolyError lam.support lam.isClosed_support hbdd n f hf +
              ‖fun i ↦ f (x i) - ftilde i‖)) *
          Real.sqrt (∑ j, (momentVec μ p j - mtilde j) ^ 2) := by
  classical
  let m := momentVec μ p
  let w := cheapWeights u p x m
  let wtilde := cheapWeights u p x mtilde
  let E_n := bestUniformPolyError lam.support lam.isClosed_support hbdd n f hf
  let ε_f := ‖fun i ↦ f (x i) - ftilde i‖
  let ε_m := Real.sqrt (∑ j, (m j - mtilde j) ^ 2)
  have hcompB : IsCompact lam.support :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨lam.isClosed_support, hbdd⟩
  have hbddΩ : Bornology.IsBounded μ.support := hbdd.subset hsub
  have hcompΩ : IsCompact μ.support :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨μ.isClosed_support, hbddΩ⟩
  have hμ_int : ∀ r ∈ TauCeti.polynomialsDegLE (Fin d) n, Integrable r μ :=
    fun r hr ↦ integrable_of_isBounded_support hbddΩ hr
  have hexact_n := (thm2_1 hp hortho hu hexact2n hμ_int).1
  obtain ⟨hmat, _⟩ := thm2_1_moment_system hp hortho hexact2n m
  have hsum_u := thm2_1_sum_weights hexact2n
  have hw_sub : ∑ i, |w i - wtilde i| ≤ Real.sqrt (lam.real lam.support) * ε_m :=
    l1Norm_cheapWeights_sub_le (fun i ↦ (hu i).le) hmat hsum_u m mtilde
  obtain ⟨q, hq_mem, hq_err⟩ :=
    exists_bestUniformPolyApprox lam.support lam.isClosed_support hbdd n f hf
  have hq_exact : ∫ z in μ.support, q z ∂μ = ∑ i, w i * q (x i) := hexact_n q hq_mem
  have hf_int_μ : Integrable f μ := by
    have hind := (integrableOn_support_iff μ (μ.support.indicator f)).mp
      (((hf.mono hsub).integrableOn_compact hcompΩ).indicator μ.isClosed_support.measurableSet)
    refine hind.congr ?_
    filter_upwards [μ.support_mem_ae] with z hz
    exact Set.indicator_of_mem hz f
  have hq_int_μ : Integrable q μ := hμ_int q hq_mem
  have hsplit : ∫ z in μ.support, f z ∂μ - ∑ i, wtilde i * ftilde i =
      (∫ z in μ.support, (f z - q z) ∂μ - ∑ i, w i * (f (x i) - q (x i))) +
        ∑ i, (w i - wtilde i) * q (x i) + ∑ i, (w i - wtilde i) * (f (x i) - q (x i)) +
        ∑ i, w i * (f (x i) - ftilde i) + ∑ i, (wtilde i - w i) * (f (x i) - ftilde i) := by
    have hint_sub : ∫ z in μ.support, (f z - q z) ∂μ =
        ∫ z in μ.support, f z ∂μ - ∫ z in μ.support, q z ∂μ := by
      simp_rw [setIntegral_support_eq_integral]
      exact integral_sub hf_int_μ hq_int_μ
    rw [hint_sub, hq_exact]
    simp only [mul_sub, Finset.sum_sub_distrib, sub_mul]
    ring
  have hterm1 : |∫ z in μ.support, (f z - q z) ∂μ| ≤ μ.real μ.support * E_n := by
    calc |∫ z in μ.support, (f z - q z) ∂μ|
        ≤ ∫ z in μ.support, |f z - q z| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ in μ.support, E_n ∂μ := by
          refine setIntegral_mono_on ?_ (integrableOn_const (hs := measure_ne_top μ _))
            μ.isClosed_support.measurableSet fun z hz ↦ hq_err z (hsub hz)
          exact (hf_int_μ.sub hq_int_μ).abs.integrableOn
      _ = μ.real μ.support * E_n := by rw [setIntegral_const, smul_eq_mul]
  have hterm2 : |∑ i, w i * (f (x i) - q (x i))| ≤ (∑ i, |w i|) * E_n := by
    calc |∑ i, w i * (f (x i) - q (x i))|
        ≤ ∑ i, |w i * (f (x i) - q (x i))| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, |w i| * |f (x i) - q (x i)| := by simp_rw [abs_mul]
      _ ≤ ∑ i, |w i| * E_n := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hq_err (x i) (hx i)) (abs_nonneg _)
      _ = (∑ i, |w i|) * E_n := (Finset.sum_mul _ _ _).symm
  obtain ⟨c, hc⟩ := exists_coords_of_orthonormal hp hortho hq_mem
  have hterm3 : |∑ i, (w i - wtilde i) * q (x i)| ≤
      (Real.sqrt (∫ z in lam.support, f z ^ 2 ∂lam) +
        Real.sqrt (lam.real lam.support) * E_n) * ε_m := by
    have hsum_w : ∑ i, (w i - wtilde i) * q (x i) = ∑ j, c j * (m j - mtilde j) := by
      have hsub_w : ∀ i, w i - wtilde i = u i * ∑ k, p k (x i) * (m k - mtilde k) := fun i ↦ by
        simp [w, wtilde, cheapWeights_apply, mul_sub, Finset.sum_sub_distrib]
      calc ∑ i, (w i - wtilde i) * q (x i)
          = ∑ i, (u i * ∑ k, p k (x i) * (m k - mtilde k)) * ∑ j, c j * p j (x i) := by
            refine Finset.sum_congr rfl fun i _ ↦ by rw [hsub_w i, hc (x i)]
        _ = ∑ i, ∑ j, ∑ k, c j * ((m k - mtilde k) * (u i * (p j (x i) * p k (x i)))) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ j, c j * ∑ k, (m k - mtilde k) * ∑ i, u i * (p j (x i) * p k (x i)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_comm]
            simp_rw [← Finset.mul_sum]
        _ = ∑ j, c j * (m j - mtilde j) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            congr 1
            have hprod_mem : ∀ k, (fun z ↦ p j z * p k z) ∈
                TauCeti.polynomialsDegLE (Fin d) (2 * n) := fun k ↦ by
              rw [two_mul]; exact mul_mem_polynomialsDegLE (hp j) (hp k)
            have hid : ∀ k, ∑ i, u i * (p j (x i) * p k (x i)) = if j = k then 1 else 0 :=
              fun k ↦ by rw [← hexact2n _ (hprod_mem k), hortho j k]
            simp_rw [hid]
            simp
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin ((n + d).choose d)))
      c (fun j ↦ m j - mtilde j)
    have hcs_abs : |∑ j, c j * (m j - mtilde j)| ≤
        Real.sqrt (∑ j, c j ^ 2) * ε_m := by
      have hnn1 : 0 ≤ ∑ j, c j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hnn1]
      exact Real.sqrt_le_sqrt hcs
    have hq_l2 : ∑ j, c j ^ 2 = ∫ z in lam.support, q z ^ 2 ∂lam := by
      rw [setIntegral_support_eq_integral]
      have hfun_sq : (fun z ↦ q z ^ 2) = fun z ↦ ∑ j, c j * ∑ k, c k * (p j z * p k z) := by
        ext z
        rw [hc z, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hfun_sq, integral_finsetSum _ fun j _ ↦ ?_]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_const_mul, integral_finsetSum _ fun k _ ↦
          (integrable_mul_of_orthonormal hp hortho j k).const_mul _]
        simp_rw [integral_const_mul, hortho]
        simp [sq]
      · exact (integrable_finsetSum _ fun k _ ↦
          (integrable_mul_of_orthonormal hp hortho j k).const_mul _).const_mul _
    have hf_aem : AEStronglyMeasurable f lam := by
      have hind := (integrableOn_support_iff lam (lam.support.indicator f)).mp
        ((hf.integrableOn_compact hcompB).indicator lam.isClosed_support.measurableSet)
      refine hind.aestronglyMeasurable.congr ?_
      filter_upwards [lam.support_mem_ae] with z hz
      exact Set.indicator_of_mem hz f
    have hf_sq_int : Integrable (fun z ↦ f z ^ 2) lam := by
      have hind := (integrableOn_support_iff lam (lam.support.indicator fun z ↦ f z ^ 2)).mp
        (((hf.pow 2).integrableOn_compact hcompB).indicator lam.isClosed_support.measurableSet)
      refine hind.congr ?_
      filter_upwards [lam.support_mem_ae] with z hz
      exact Set.indicator_of_mem hz _
    have hf_memLp : MemLp f 2 lam := (memLp_two_iff_integrable_sq hf_aem).2 hf_sq_int
    have hq_sq_int : Integrable (fun z ↦ q z ^ 2) lam :=
      (integrableOn_support_iff lam _).mp
        (((continuous_of_mem_polynomialsDegLE hq_mem).pow 2).continuousOn.integrableOn_compact
          hcompB)
    have hq_memLp : MemLp q 2 lam := (memLp_two_iff_integrable_sq
      (continuous_of_mem_polynomialsDegLE hq_mem).measurable.aestronglyMeasurable).2 hq_sq_int
    have hfq_memLp : MemLp (fun z ↦ q z - f z) 2 lam := hq_memLp.sub hf_memLp
    have htri : ‖hq_memLp.toLp q‖ ≤
        ‖hf_memLp.toLp f‖ + ‖hfq_memLp.toLp (fun z ↦ q z - f z)‖ := by
      have hadd : hq_memLp.toLp q = hf_memLp.toLp f + hfq_memLp.toLp (fun z ↦ q z - f z) := by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun z ↦ ?_)
        simp only [Pi.add_apply]
        ring
      rw [hadd]
      exact norm_add_le _ _
    have hnorm_q : ‖hq_memLp.toLp q‖ = Real.sqrt (∫ z in lam.support, q z ^ 2 ∂lam) := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def,
        setIntegral_support_eq_integral]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hq_memLp.coeFn_toLp] with z hz
      rw [hz, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, sq]
    have hnorm_f : ‖hf_memLp.toLp f‖ = Real.sqrt (∫ z in lam.support, f z ^ 2 ∂lam) := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def,
        setIntegral_support_eq_integral]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hf_memLp.coeFn_toLp] with z hz
      rw [hz, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, sq]
    have hnorm_fq : ‖hfq_memLp.toLp (fun z ↦ q z - f z)‖ ≤
        Real.sqrt (lam.real lam.support) * E_n := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      have hae : (fun z ↦ inner ℝ (hfq_memLp.toLp (fun y ↦ q y - f y) z)
          (hfq_memLp.toLp (fun y ↦ q y - f y) z)) =ᵐ[lam] fun z ↦ (q z - f z) ^ 2 := by
        filter_upwards [hfq_memLp.coeFn_toLp] with z hz
        rw [hz, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, sq]
      rw [integral_congr_ae hae, ← setIntegral_support_eq_integral]
      have hfq_sq_int : Integrable (fun z ↦ (q z - f z) ^ 2) lam := by
        have hsub_cont : ContinuousOn (fun z ↦ (q z - f z) ^ 2) lam.support :=
          ((continuous_of_mem_polynomialsDegLE hq_mem).continuousOn.sub hf).pow 2
        have hind :=
          (integrableOn_support_iff lam (lam.support.indicator fun z ↦ (q z - f z) ^ 2)).mp
            ((hsub_cont.integrableOn_compact hcompB).indicator lam.isClosed_support.measurableSet)
        refine hind.congr ?_
        filter_upwards [lam.support_mem_ae] with z hz
        exact Set.indicator_of_mem hz _
      have hint_le : ∫ z in lam.support, (q z - f z) ^ 2 ∂lam ≤
          ∫ _ in lam.support, E_n ^ 2 ∂lam := by
        refine setIntegral_mono_on hfq_sq_int.integrableOn
          (integrableOn_const (hs := measure_ne_top lam _))
          lam.isClosed_support.measurableSet fun z hz ↦ ?_
        have h1 := hq_err z hz
        rw [abs_sub_comm] at h1
        rw [← sq_abs (q z - f z)]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hconst : ∫ _ in lam.support, E_n ^ 2 ∂lam = lam.real lam.support * E_n ^ 2 := by
        rw [setIntegral_const, smul_eq_mul]
      rw [hconst] at hint_le
      have hsq_le := Real.sqrt_le_sqrt hint_le
      rw [Real.sqrt_mul MeasureTheory.measureReal_nonneg,
        Real.sqrt_sq (bestUniformPolyError_nonneg lam.support lam.isClosed_support hbdd n f hf)]
        at hsq_le
      exact hsq_le
    rw [hnorm_q, hnorm_f] at htri
    have hsqrt_c : Real.sqrt (∑ j, c j ^ 2) ≤
        Real.sqrt (∫ z in lam.support, f z ^ 2 ∂lam) + Real.sqrt (lam.real lam.support) * E_n := by
      rw [hq_l2]
      exact htri.trans (add_le_add le_rfl hnorm_fq)
    rw [hsum_w]
    exact hcs_abs.trans (mul_le_mul_of_nonneg_right hsqrt_c (Real.sqrt_nonneg _))
  have hterm4 : |∑ i, (w i - wtilde i) * (f (x i) - q (x i))| ≤
      Real.sqrt (lam.real lam.support) * E_n * ε_m := by
    calc |∑ i, (w i - wtilde i) * (f (x i) - q (x i))|
        ≤ ∑ i, |(w i - wtilde i) * (f (x i) - q (x i))| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, |w i - wtilde i| * |f (x i) - q (x i)| := by simp_rw [abs_mul]
      _ ≤ ∑ i, |w i - wtilde i| * E_n := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hq_err (x i) (hx i)) (abs_nonneg _)
      _ = (∑ i, |w i - wtilde i|) * E_n := (Finset.sum_mul _ _ _).symm
      _ ≤ (Real.sqrt (lam.real lam.support) * ε_m) * E_n :=
          mul_le_mul_of_nonneg_right hw_sub
            (bestUniformPolyError_nonneg lam.support lam.isClosed_support hbdd n f hf)
      _ = Real.sqrt (lam.real lam.support) * E_n * ε_m := by ring
  have hterm5 : |∑ i, w i * (f (x i) - ftilde i)| ≤ (∑ i, |w i|) * ε_f := by
    calc |∑ i, w i * (f (x i) - ftilde i)|
        ≤ ∑ i, |w i * (f (x i) - ftilde i)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, |w i| * |f (x i) - ftilde i| := by simp_rw [abs_mul]
      _ ≤ ∑ i, |w i| * ε_f := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun k ↦ f (x k) - ftilde k) i) (abs_nonneg _)
      _ = (∑ i, |w i|) * ε_f := (Finset.sum_mul _ _ _).symm
  have hterm6 : |∑ i, (wtilde i - w i) * (f (x i) - ftilde i)| ≤
      Real.sqrt (lam.real lam.support) * ε_f * ε_m := by
    calc |∑ i, (wtilde i - w i) * (f (x i) - ftilde i)|
        ≤ ∑ i, |(wtilde i - w i) * (f (x i) - ftilde i)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, |w i - wtilde i| * |f (x i) - ftilde i| := by
          refine Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_sub_comm]
      _ ≤ ∑ i, |w i - wtilde i| * ε_f := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun k ↦ f (x k) - ftilde k) i) (abs_nonneg _)
      _ = (∑ i, |w i - wtilde i|) * ε_f := (Finset.sum_mul _ _ _).symm
      _ ≤ (Real.sqrt (lam.real lam.support) * ε_m) * ε_f :=
          mul_le_mul_of_nonneg_right hw_sub (norm_nonneg _)
      _ = Real.sqrt (lam.real lam.support) * ε_f * ε_m := by ring
  calc |∫ z in μ.support, f z ∂μ - ∑ i, wtilde i * ftilde i|
      = |(∫ z in μ.support, (f z - q z) ∂μ - ∑ i, w i * (f (x i) - q (x i))) +
          ∑ i, (w i - wtilde i) * q (x i) + ∑ i, (w i - wtilde i) * (f (x i) - q (x i)) +
          ∑ i, w i * (f (x i) - ftilde i) + ∑ i, (wtilde i - w i) * (f (x i) - ftilde i)| := by
          rw [hsplit]
    _ ≤ |∫ z in μ.support, (f z - q z) ∂μ| + |∑ i, w i * (f (x i) - q (x i))| +
          |∑ i, (w i - wtilde i) * q (x i)| + |∑ i, (w i - wtilde i) * (f (x i) - q (x i))| +
          |∑ i, w i * (f (x i) - ftilde i)| + |∑ i, (wtilde i - w i) * (f (x i) - ftilde i)| := by
          have h1 := abs_add_le
            ((∫ z in μ.support, (f z - q z) ∂μ - ∑ i, w i * (f (x i) - q (x i))) +
              ∑ i, (w i - wtilde i) * q (x i) + ∑ i, (w i - wtilde i) * (f (x i) - q (x i)) +
              ∑ i, w i * (f (x i) - ftilde i))
            (∑ i, (wtilde i - w i) * (f (x i) - ftilde i))
          have h2 := abs_add_le
            ((∫ z in μ.support, (f z - q z) ∂μ - ∑ i, w i * (f (x i) - q (x i))) +
              ∑ i, (w i - wtilde i) * q (x i) + ∑ i, (w i - wtilde i) * (f (x i) - q (x i)))
            (∑ i, w i * (f (x i) - ftilde i))
          have h3 := abs_add_le
            ((∫ z in μ.support, (f z - q z) ∂μ - ∑ i, w i * (f (x i) - q (x i))) +
              ∑ i, (w i - wtilde i) * q (x i))
            (∑ i, (w i - wtilde i) * (f (x i) - q (x i)))
          have h4 := abs_add_le
            (∫ z in μ.support, (f z - q z) ∂μ - ∑ i, w i * (f (x i) - q (x i)))
            (∑ i, (w i - wtilde i) * q (x i))
          have h5 := abs_sub
            (∫ z in μ.support, (f z - q z) ∂μ) (∑ i, w i * (f (x i) - q (x i)))
          linarith
    _ ≤ μ.real μ.support * E_n + (∑ i, |w i|) * E_n +
          (Real.sqrt (∫ z in lam.support, f z ^ 2 ∂lam) +
            Real.sqrt (lam.real lam.support) * E_n) * ε_m +
          Real.sqrt (lam.real lam.support) * E_n * ε_m + (∑ i, |w i|) * ε_f +
          Real.sqrt (lam.real lam.support) * ε_f * ε_m := by
          linarith
    _ = (μ.real μ.support + ∑ i, |w i|) * E_n + (∑ i, |w i|) * ε_f +
          (Real.sqrt (∫ z in lam.support, f z ^ 2 ∂lam) +
            Real.sqrt (lam.real lam.support) * (2 * E_n + ε_f)) * ε_m := by
          ring

/-- Direct `MvPolynomial.bestPolyError` form of the repaired cumulative error estimate on a
compact bounded support. -/
theorem prop_errest_repaired_of_compactSpace {d n : ℕ}
    {μ lam : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] [IsFiniteMeasure lam]
    [CompactSpace lam.support]
    {p : Fin ((n + d).choose d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : ∀ j, p j ∈ TauCeti.polynomialsDegLE (Fin d) n)
    (hortho : ∀ j k, ∫ z, p j z * p k z ∂lam = if j = k then 1 else 0)
    {ι : Type*} [Fintype ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} {u : ι → ℝ}
    (hu : ∀ i, 0 < u i) (hx : ∀ i, x i ∈ lam.support)
    (hexact2n : ∀ q ∈ TauCeti.polynomialsDegLE (Fin d) (2 * n),
      ∫ z, q z ∂lam = ∑ i, u i * q (x i))
    (hsub : μ.support ⊆ lam.support)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f lam.support)
    (ftilde : ι → ℝ) (mtilde : Fin ((n + d).choose d) → ℝ) :
    |∫ z in μ.support, f z ∂μ - ∑ i, cheapWeights u p x mtilde i * ftilde i| ≤
      (μ.real μ.support + ∑ i, |cheapWeights u p x (momentVec μ p) i|) *
          MvPolynomial.bestPolyError lam.support n ⟨fun y ↦ f y.1, hf.domRestrict⟩ +
        (∑ i, |cheapWeights u p x (momentVec μ p) i|) * ‖fun i ↦ f (x i) - ftilde i‖ +
        (Real.sqrt (∫ z in lam.support, f z ^ 2 ∂lam) +
          Real.sqrt (lam.real lam.support) *
            (2 * MvPolynomial.bestPolyError lam.support n ⟨fun y ↦ f y.1, hf.domRestrict⟩ +
              ‖fun i ↦ f (x i) - ftilde i‖)) *
          Real.sqrt (∑ j, (momentVec μ p j - mtilde j) ^ 2) := by
  have hbdd : Bornology.IsBounded lam.support :=
    (isCompact_iff_compactSpace.mpr inferInstance).isBounded
  have hrep := prop_errest_repaired hp hortho hu hx hexact2n hsub hbdd hf ftilde mtilde
  rwa [bestUniformPolyError_eq_bestPolyError lam.support lam.isClosed_support hbdd n f hf] at hrep

/-- Special case: when moments are unperturbed (`mtilde = momentVec μ p`), the error bound holds
with coefficient `1` on `E_n(f; B)` because the moment-perturbation term vanishes. -/
theorem prop_errest_coeff_one_of_mtilde_eq {d n : ℕ}
    {μ lam : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] [IsFiniteMeasure lam]
    {p : Fin ((n + d).choose d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : ∀ j, p j ∈ TauCeti.polynomialsDegLE (Fin d) n)
    (hortho : ∀ j k, ∫ z, p j z * p k z ∂lam = if j = k then 1 else 0)
    {ι : Type*} [Fintype ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} {u : ι → ℝ}
    (hu : ∀ i, 0 < u i) (hx : ∀ i, x i ∈ lam.support)
    (hexact2n : ∀ q ∈ TauCeti.polynomialsDegLE (Fin d) (2 * n),
      ∫ z, q z ∂lam = ∑ i, u i * q (x i))
    (hsub : μ.support ⊆ lam.support) (hbdd : Bornology.IsBounded lam.support)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f lam.support)
    (ftilde : ι → ℝ) :
    |∫ z in μ.support, f z ∂μ - ∑ i, cheapWeights u p x (momentVec μ p) i * ftilde i| ≤
      (μ.real μ.support + ∑ i, |cheapWeights u p x (momentVec μ p) i|) *
          bestUniformPolyError lam.support lam.isClosed_support hbdd n f hf +
        (∑ i, |cheapWeights u p x (momentVec μ p) i|) * ‖fun i ↦ f (x i) - ftilde i‖ +
        (Real.sqrt (∫ z in lam.support, f z ^ 2 ∂lam) +
          Real.sqrt (lam.real lam.support) *
            (bestUniformPolyError lam.support lam.isClosed_support hbdd n f hf +
              ‖fun i ↦ f (x i) - ftilde i‖)) *
          Real.sqrt (∑ j, (momentVec μ p j - momentVec μ p j) ^ 2) := by
  simpa using prop_errest_repaired hp hortho hu hx hexact2n hsub hbdd hf ftilde (momentVec μ p)

/-- Special case: when `f` agrees on `B` with a polynomial of total degree at most `n`,
`E_n(f; B) = 0`, so the error bound holds with coefficient `1` on `E_n(f; B)`. -/
theorem prop_errest_coeff_one_of_mem_poly {d n : ℕ}
    {μ lam : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] [IsFiniteMeasure lam]
    {p : Fin ((n + d).choose d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : ∀ j, p j ∈ TauCeti.polynomialsDegLE (Fin d) n)
    (hortho : ∀ j k, ∫ z, p j z * p k z ∂lam = if j = k then 1 else 0)
    {ι : Type*} [Fintype ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} {u : ι → ℝ}
    (hu : ∀ i, 0 < u i) (hx : ∀ i, x i ∈ lam.support)
    (hexact2n : ∀ q ∈ TauCeti.polynomialsDegLE (Fin d) (2 * n),
      ∫ z, q z ∂lam = ∑ i, u i * q (x i))
    (hsub : μ.support ⊆ lam.support) (hbdd : Bornology.IsBounded lam.support)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f lam.support)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : q ∈ TauCeti.polynomialsDegLE (Fin d) n)
    (hfq : ∀ z ∈ lam.support, f z = q z)
    (ftilde : ι → ℝ) (mtilde : Fin ((n + d).choose d) → ℝ) :
    |∫ z in μ.support, f z ∂μ - ∑ i, cheapWeights u p x mtilde i * ftilde i| ≤
      (μ.real μ.support + ∑ i, |cheapWeights u p x (momentVec μ p) i|) *
          bestUniformPolyError lam.support lam.isClosed_support hbdd n f hf +
        (∑ i, |cheapWeights u p x (momentVec μ p) i|) * ‖fun i ↦ f (x i) - ftilde i‖ +
        (Real.sqrt (∫ z in lam.support, f z ^ 2 ∂lam) +
          Real.sqrt (lam.real lam.support) *
            (bestUniformPolyError lam.support lam.isClosed_support hbdd n f hf +
              ‖fun i ↦ f (x i) - ftilde i‖)) *
          Real.sqrt (∑ j, (momentVec μ p j - mtilde j) ^ 2) := by
  let _ : CompactSpace lam.support :=
    isCompact_iff_compactSpace.mp
      (Metric.isCompact_iff_isClosed_bounded.mpr ⟨lam.isClosed_support, hbdd⟩)
  have hmem : (⟨fun y : lam.support ↦ f y.1, hf.domRestrict⟩ : C(lam.support, ℝ)) ∈
      MvPolynomial.polyRestrictionSubmodule lam.support n := by
    rw [MvPolynomial.mem_polyRestrictionSubmodule_iff_exists_polynomialsDegLE]
    exact ⟨q, hq, fun y ↦ (hfq y.1 y.2).symm⟩
  have herr0 : bestUniformPolyError lam.support lam.isClosed_support hbdd n f hf = 0 := by
    rw [bestUniformPolyError_eq_bestPolyError]
    exact MvPolynomial.bestPolyError_eq_zero_of_mem hmem
  have hrep := prop_errest_repaired hp hortho hu hx hexact2n hsub hbdd hf ftilde mtilde
  simpa [herr0] using hrep

private def liftOne (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ t)

private lemma liftOne_apply (t : ℝ) (i : Fin 1) : liftOne t i = t := rfl

private lemma continuous_liftOne : Continuous liftOne :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun _ ↦ continuous_id)

private lemma measurable_liftOne : Measurable liftOne :=
  continuous_liftOne.measurable

private lemma support_map_liftOne_measureT :
    (Polynomial.Chebyshev.measureT.map liftOne).support = liftOne '' Set.Icc (-1 : ℝ) 1 := by
  have hcomp : IsCompact (liftOne '' Set.Icc (-1 : ℝ) 1) :=
    isCompact_Icc.image continuous_liftOne
  refine Set.Subset.antisymm ?_ ?_
  · refine Measure.support_subset_of_isClosed hcomp.isClosed ?_
    rw [MeasureTheory.mem_ae_map_iff measurable_liftOne.aemeasurable hcomp.isClosed.measurableSet]
    filter_upwards [TauCeti.ae_mem_Icc_measureT] with t ht
    exact ⟨t, ht, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨U₀, hU₀_sub, hU₀_open, htU₀⟩ := _root_.mem_nhds_iff.mp hU
    let V : Set ℝ := liftOne ⁻¹' U₀
    have hV_open : IsOpen V := hU₀_open.preimage continuous_liftOne
    have htV : t ∈ V := htU₀
    have ht_cl : t ∈ closure (Set.Ioo (-1 : ℝ) 1) := by
      rwa [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    obtain ⟨y, hyV, hyIoo⟩ := mem_closure_iff.mp ht_cl V hV_open htV
    have hvol_pos : 0 < (volume.restrict (Set.Ioc (-1 : ℝ) 1)) V := by
      rw [Measure.restrict_apply hV_open.measurableSet]
      refine lt_of_lt_of_le ((hV_open.inter isOpen_Ioo).measure_pos volume ⟨y, hyV, hyIoo⟩) ?_
      exact measure_mono fun z hz ↦ ⟨hz.1, Set.Ioo_subset_Ioc_self hz.2⟩
    have hmeasT_pos : 0 < Polynomial.Chebyshev.measureT V :=
      TauCeti.volume_restrict_absolutelyContinuous_measureT.pos_mono hvol_pos
    refine lt_of_lt_of_le ?_ (measure_mono hU₀_sub)
    rwa [Measure.map_apply measurable_liftOne hU₀_open.measurableSet]

private lemma support_map_liftOne_Icc (a b : ℝ) (hab : a < b) :
    ((volume.restrict (Set.Icc a b)).map liftOne).support = liftOne '' Set.Icc a b := by
  have hcomp : IsCompact (liftOne '' Set.Icc a b) := isCompact_Icc.image continuous_liftOne
  refine Set.Subset.antisymm ?_ ?_
  · refine Measure.support_subset_of_isClosed hcomp.isClosed ?_
    rw [MeasureTheory.mem_ae_map_iff measurable_liftOne.aemeasurable hcomp.isClosed.measurableSet]
    exact ae_restrict_mem measurableSet_Icc |>.mono fun t ht ↦ ⟨t, ht, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨U₀, hU₀_sub, hU₀_open, htU₀⟩ := _root_.mem_nhds_iff.mp hU
    let V : Set ℝ := liftOne ⁻¹' U₀
    have hV_open : IsOpen V := hU₀_open.preimage continuous_liftOne
    have ht_cl : t ∈ closure (Set.Ioo a b) := by
      rwa [closure_Ioo hab.ne]
    obtain ⟨y, hyV, hyIoo⟩ := mem_closure_iff.mp ht_cl V hV_open htU₀
    have hvol_pos : 0 < (volume.restrict (Set.Icc a b)) V := by
      rw [Measure.restrict_apply hV_open.measurableSet]
      refine lt_of_lt_of_le ((hV_open.inter isOpen_Ioo).measure_pos volume ⟨y, hyV, hyIoo⟩) ?_
      exact measure_mono fun z hz ↦ ⟨hz.1, Set.Ioo_subset_Icc_self hz.2⟩
    refine lt_of_lt_of_le ?_ (measure_mono hU₀_sub)
    rwa [Measure.map_apply measurable_liftOne hU₀_open.measurableSet]

/-- **Counterexample to coefficient 1 in the cumulative error estimate**: there exists a genuine
Chebyshev measure compression instance (`d = 1`, `n = 0`, `μ = λ = measureT` on `[-1, 1]`,
`M = 1`, `x₀ = 0`, `u₀ = π`) and a continuous tent function `f` such that the actual error
strictly exceeds the bound with coefficient `1` in front of `E_n(f; B)`. -/
theorem exists_counterexample_prop_errest_coeff_one :
    ∃ (d n : ℕ) (μ lam : Measure (EuclideanSpace ℝ (Fin d)))
      (_hfinμ : IsFiniteMeasure μ) (_hfinlam : IsFiniteMeasure lam)
      (p : Fin ((n + d).choose d) → EuclideanSpace ℝ (Fin d) → ℝ)
      (_hp : ∀ j, p j ∈ TauCeti.polynomialsDegLE (Fin d) n)
      (_hortho : ∀ j k, ∫ z, p j z * p k z ∂lam = if j = k then 1 else 0)
      (_hdet : IsPolyDetermining d n lam.support)
      (ι : Type) (_hfintype : Fintype ι) (_hMN : (n + d).choose d ≤ Fintype.card ι)
      (x : ι → EuclideanSpace ℝ (Fin d)) (u : ι → ℝ)
      (_hu : ∀ i, 0 < u i) (_hx : ∀ i, x i ∈ lam.support)
      (_hexact2n : ∀ q ∈ TauCeti.polynomialsDegLE (Fin d) (2 * n),
        ∫ z, q z ∂lam = ∑ i, u i * q (x i))
      (_hsub : μ.support ⊆ lam.support) (hbdd : Bornology.IsBounded lam.support)
      (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContinuousOn f lam.support)
      (ftilde : ι → ℝ) (mtilde : Fin ((n + d).choose d) → ℝ),
      (μ.real μ.support + ∑ i, |cheapWeights u p x (momentVec μ p) i|) *
          bestUniformPolyError lam.support lam.isClosed_support hbdd n f hf +
        (∑ i, |cheapWeights u p x (momentVec μ p) i|) * ‖fun i ↦ f (x i) - ftilde i‖ +
        (Real.sqrt (∫ z in lam.support, f z ^ 2 ∂lam) +
          Real.sqrt (lam.real lam.support) *
            (bestUniformPolyError lam.support lam.isClosed_support hbdd n f hf +
              ‖fun i ↦ f (x i) - ftilde i‖)) *
          Real.sqrt (∑ j, (momentVec μ p j - mtilde j) ^ 2) <
        |∫ z in μ.support, f z ∂μ - ∑ i, cheapWeights u p x mtilde i * ftilde i| := by
  let lam : Measure (EuclideanSpace ℝ (Fin 1)) := Polynomial.Chebyshev.measureT.map liftOne
  have hfin : IsFiniteMeasure lam :=
    Measure.isFiniteMeasure_map Polynomial.Chebyshev.measureT liftOne
  have hlam_univ : lam.real Set.univ = Real.pi := by
    rw [Measure.real, Measure.map_apply measurable_liftOne MeasurableSet.univ, Set.preimage_univ,
      TauCeti.chebyshevMeasureT_univ, ENNReal.toReal_ofReal Real.pi_pos.le]
  have hlam_supp_real : lam.real lam.support = Real.pi :=
    (measureReal_support_eq_univ lam).trans hlam_univ
  let p : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 1 / Real.sqrt Real.pi
  have hp : ∀ j, p j ∈ TauCeti.polynomialsDegLE (Fin 1) 0 := fun _ ↦
    TauCeti.const_mem_polynomialsDegLE (Fin 1) 0 _
  have hortho : ∀ j k, ∫ z, p j z * p k z ∂lam = if j = k then 1 else 0 := fun j k ↦ by
    have hjk : j = k := Subsingleton.elim j k
    subst hjk
    simp only [↓reduceIte, p, integral_const, smul_eq_mul, hlam_univ]
    have hpi : 0 < Real.pi := Real.pi_pos
    field_simp [Real.sqrt_ne_zero'.mpr hpi]
    exact (Real.sq_sqrt hpi.le).symm
  have hdet : IsPolyDetermining 1 0 lam.support :=
    isPolyDetermining_support_of_orthonormal (d := 1) (n := 0) hp hortho
  let x : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ liftOne 0
  let u : Fin 1 → ℝ := fun _ ↦ Real.pi
  have hu : ∀ i, 0 < u i := fun _ ↦ Real.pi_pos
  have hx : ∀ i, x i ∈ lam.support := fun _ ↦ by
    rw [support_map_liftOne_measureT]
    exact ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hexact2n : ∀ q ∈ TauCeti.polynomialsDegLE (Fin 1) (2 * 0),
      ∫ z, q z ∂lam = ∑ i : Fin 1, u i * q (x i) := fun q hq ↦ by
    obtain ⟨c, rfl⟩ := (TauCeti.mem_polynomialsDegLE_zero_iff (Fin 1)).1 (by simpa using hq)
    simp [u, integral_const, smul_eq_mul, hlam_univ, mul_comm]
  have hbdd : Bornology.IsBounded lam.support := by
    rw [support_map_liftOne_measureT]
    exact (isCompact_Icc.image continuous_liftOne).isBounded
  let δ : ℝ := 1 / 100
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ max 0 (1 - |z 0| / δ)
  have hf : ContinuousOn f lam.support := by
    have hcont0 : Continuous fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0 :=
      PiLp.continuous_apply 2 _ 0
    exact (continuous_const.max (continuous_const.sub (hcont0.abs.div_const δ))).continuousOn
  let ftilde : Fin 1 → ℝ := fun i ↦ f (x i)
  let mtilde : Fin 1 → ℝ := fun _ ↦ 2 * Real.sqrt Real.pi
  refine ⟨1, 0, lam, lam, hfin, hfin, p, hp, hortho, hdet, Fin 1, inferInstance, by norm_num,
    x, u, hu, hx, hexact2n, Subset.rfl, hbdd, f, hf, ftilde, mtilde, ?_⟩
  have hm0 : momentVec lam p 0 = Real.sqrt Real.pi := by
    rw [momentVec_apply_eq_integral]
    simp only [p, integral_const, smul_eq_mul, hlam_univ]
    have hpi := Real.pi_pos
    field_simp [Real.sqrt_ne_zero'.mpr hpi]
    exact (Real.sq_sqrt hpi.le).symm
  have hw_norm1 : ∑ i : Fin 1, |cheapWeights u p x (momentVec lam p) i| = Real.pi := by
    rw [Fin.sum_univ_one, cheapWeights_apply, Finset.univ_unique, Finset.sum_singleton,
      Fin.default_eq_zero, hm0]
    simp only [u, p, one_div]
    rw [inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr Real.pi_pos), mul_one, abs_of_pos Real.pi_pos]
  have hwtilde_sum : ∑ i : Fin 1, cheapWeights u p x mtilde i * ftilde i = 2 * Real.pi := by
    have hfx0 : f (x 0) = 1 := by simp [f, x, liftOne_apply]
    rw [Fin.sum_univ_one, cheapWeights_apply, Finset.univ_unique, Finset.sum_singleton,
      Fin.default_eq_zero]
    simp only [u, p, mtilde, ftilde, hfx0]
    field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]
  have hε_f : ‖fun i ↦ f (x i) - ftilde i‖ = 0 := by
    simp [ftilde]
  have hε_m : Real.sqrt (∑ j : Fin 1, (momentVec lam p j - mtilde j) ^ 2) = Real.sqrt Real.pi := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hm0, mtilde]
    have heq : (Real.sqrt Real.pi - 2 * Real.sqrt Real.pi) ^ 2 = (Real.sqrt Real.pi) ^ 2 := by ring
    rw [heq, Real.sqrt_sq (Real.sqrt_nonneg _)]
  have hE_le : bestUniformPolyError lam.support lam.isClosed_support hbdd 0 f hf ≤ 1 / 2 := by
    refine bestUniformPolyError_le_of_mem lam.support lam.isClosed_support hbdd 0 f hf
      (TauCeti.const_mem_polynomialsDegLE (Fin 1) 0 (1 / 2)) (by norm_num) fun y _ ↦ ?_
    have hf0 : 0 ≤ f y := le_max_left _ _
    have hf1 : f y ≤ 1 := max_le (by norm_num) (by
      have : 0 ≤ |y 0| / δ := div_nonneg (abs_nonneg _) (by positivity)
      linarith)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hf_cont : Continuous f := by
    have hcont0 : Continuous fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0 :=
      PiLp.continuous_apply 2 _ 0
    exact continuous_const.max (continuous_const.sub (hcont0.abs.div_const δ))
  have hf_int_nn : 0 ≤ ∫ z in lam.support, f z ∂lam := by
    rw [setIntegral_support_eq_integral]
    exact integral_nonneg fun z ↦ le_max_left _ _
  have hf_int_le : ∫ z in lam.support, f z ∂lam ≤ 1 / 25 := by
    rw [setIntegral_support_eq_integral]
    have hmap_int : ∫ z, f z ∂lam =
        ∫ t, max (0 : ℝ) (1 - |t| / δ) ∂Polynomial.Chebyshev.measureT := by
      rw [integral_map measurable_liftOne.aemeasurable hf_cont.aestronglyMeasurable]
      simp only [f, liftOne_apply]
    rw [hmap_int, Polynomial.Chebyshev.integral_measureT]
    have hle_ind : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
        max (0 : ℝ) (1 - |t| / δ) * Real.sqrt (1 - t ^ 2)⁻¹ ≤
          (Set.Icc (-δ) δ).indicator (fun _ ↦ (2 : ℝ)) t := fun t _ ↦ by
      by_cases ht : t ∈ Set.Icc (-δ) δ
      · rw [Set.indicator_of_mem ht]
        have hf_le1 : max (0 : ℝ) (1 - |t| / δ) ≤ 1 := max_le (by norm_num) (by
          have : 0 ≤ |t| / δ := div_nonneg (abs_nonneg _) (by positivity)
          linarith)
        have htsq : t ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
          have habs : |t| ≤ 1 / 100 := abs_le.mpr ht
          rw [← sq_abs t]
          exact pow_le_pow_left₀ (abs_nonneg t) habs 2
        have h1t : (1 / 2 : ℝ) ≤ 1 - t ^ 2 := by linarith
        have hinv : (1 - t ^ 2)⁻¹ ≤ 2 := by
          rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
          linarith
        have hsqrt : Real.sqrt (1 - t ^ 2)⁻¹ ≤ 2 := by
          calc Real.sqrt (1 - t ^ 2)⁻¹ ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by linarith)
            _ = 2 := Real.sqrt_sq (by norm_num)
        nlinarith [le_max_left (0 : ℝ) (1 - |t| / δ), Real.sqrt_nonneg (1 - t ^ 2)⁻¹]
      · have hnot : δ < |t| := by
          by_contra hle
          push Not at hle
          exact ht (abs_le.mp hle)
        have h1_neg : 1 - |t| / δ ≤ 0 := by
          have hdiv : 1 ≤ |t| / δ := (one_le_div (by positivity : 0 < δ)).mpr hnot.le
          linarith
        rw [Set.indicator_of_notMem ht, max_eq_left h1_neg, zero_mul]
    have hi1 : IntervalIntegrable
        (fun t ↦ max (0 : ℝ) (1 - |t| / δ) * Real.sqrt (1 - t ^ 2)⁻¹) volume (-1) 1 := by
      have hcont_tent : ContinuousOn (fun t : ℝ ↦ max 0 (1 - |t| / δ)) (Set.uIcc (-1) 1) :=
        (continuous_const.max (continuous_const.sub (continuous_abs.div_const δ))).continuousOn
      simpa only [mul_comm] using
        Polynomial.Chebyshev.intervalIntegrable_sqrt_one_sub_sq_inv.continuousOn_mul hcont_tent
    have hi2 : IntervalIntegrable
        (fun t ↦ (Set.Icc (-δ) δ).indicator (fun _ ↦ (2 : ℝ)) t) volume (-1) 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      exact ((integrable_indicator_iff measurableSet_Icc).mpr
        (integrableOn_const (C := (2 : ℝ)) (hs := by simp))).integrableOn
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1) hi1 hi2 hle_ind
    have hsub_δ : Set.Icc (-δ) δ ⊆ Set.Ioc (-1 : ℝ) 1 := fun t ht ↦ by
      dsimp [δ] at ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hind_eval :
        ∫ t in (-1 : ℝ)..1, (Set.Icc (-δ) δ).indicator (fun _ ↦ (2 : ℝ)) t = 1 / 25 := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        MeasureTheory.setIntegral_indicator measurableSet_Icc,
        Set.inter_eq_self_of_subset_right hsub_δ,
        setIntegral_const, Real.volume_real_Icc_of_le (by norm_num : -δ ≤ δ), smul_eq_mul]
      norm_num [δ]
    linarith
  have hf_l2_le : Real.sqrt (∫ z in lam.support, f z ^ 2 ∂lam) ≤ 1 / 5 := by
    have hsq_le : ∫ z in lam.support, f z ^ 2 ∂lam ≤ 1 / 25 := by
      have hint_f : Integrable f lam := by
        rw [integrable_map_measure hf_cont.aestronglyMeasurable measurable_liftOne.aemeasurable]
        exact Polynomial.Chebyshev.integrable_measureT
          ((hf_cont.comp continuous_liftOne).continuousOn)
      have hint_f2 : Integrable (fun z ↦ f z ^ 2) lam := by
        change Integrable (f ^ 2) lam
        rw [integrable_map_measure (hf_cont.pow 2).aestronglyMeasurable
          measurable_liftOne.aemeasurable]
        exact Polynomial.Chebyshev.integrable_measureT
          (((hf_cont.pow 2).comp continuous_liftOne).continuousOn)
      have hf2_le_f : ∀ z, f z ^ 2 ≤ f z := fun z ↦ by
        have h0 : 0 ≤ f z := le_max_left _ _
        have h1 : f z ≤ 1 := max_le (by norm_num) (by
          have : 0 ≤ |z 0| / δ := div_nonneg (abs_nonneg _) (by positivity)
          linarith)
        nlinarith
      calc ∫ z in lam.support, f z ^ 2 ∂lam
          = ∫ z, f z ^ 2 ∂lam := setIntegral_support_eq_integral lam _
        _ ≤ ∫ z, f z ∂lam := integral_mono hint_f2 hint_f hf2_le_f
        _ = ∫ z in lam.support, f z ∂lam := (setIntegral_support_eq_integral lam _).symm
        _ ≤ 1 / 25 := hf_int_le
    calc Real.sqrt (∫ z in lam.support, f z ^ 2 ∂lam)
        ≤ Real.sqrt ((1 / 5 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 1 / 5 := Real.sqrt_sq (by norm_num)
  have hsqrt_pi_le : Real.sqrt Real.pi ≤ 2 := by
    calc Real.sqrt Real.pi ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four])
      _ = 2 := Real.sqrt_sq (by norm_num)
  have hE_nn : 0 ≤ bestUniformPolyError lam.support lam.isClosed_support hbdd 0 f hf :=
    bestUniformPolyError_nonneg _ _ _ _ _ _
  have hlhs_ge : 2 * Real.pi - 1 / 25 ≤
      |∫ z in lam.support, f z ∂lam - ∑ i : Fin 1, cheapWeights u p x mtilde i * ftilde i| := by
    rw [hwtilde_sum]
    have hneg : ∫ z in lam.support, f z ∂lam - 2 * Real.pi ≤ 0 := by linarith [Real.pi_gt_three]
    rw [abs_of_nonpos hneg]
    linarith
  have hrhs_le :
      (lam.real lam.support + ∑ i : Fin 1, |cheapWeights u p x (momentVec lam p) i|) *
          bestUniformPolyError lam.support lam.isClosed_support hbdd 0 f hf +
        (∑ i : Fin 1, |cheapWeights u p x (momentVec lam p) i|) * ‖fun i ↦ f (x i) - ftilde i‖ +
        (Real.sqrt (∫ z in lam.support, f z ^ 2 ∂lam) +
          Real.sqrt (lam.real lam.support) *
            (bestUniformPolyError lam.support lam.isClosed_support hbdd 0 f hf +
              ‖fun i ↦ f (x i) - ftilde i‖)) *
          Real.sqrt (∑ j : Fin 1, (momentVec lam p j - mtilde j) ^ 2) ≤
      (3 / 2 : ℝ) * Real.pi + (1 / 5 : ℝ) * Real.sqrt Real.pi := by
    rw [hlam_supp_real, hw_norm1, hε_f, hε_m, add_zero, mul_zero, add_zero]
    have h1 : (Real.pi + Real.pi) *
        bestUniformPolyError lam.support lam.isClosed_support hbdd 0 f hf ≤
        (Real.pi + Real.pi) * (1 / 2) :=
      mul_le_mul_of_nonneg_left hE_le (by linarith [Real.pi_pos])
    have h2 : (Real.sqrt (∫ z in lam.support, f z ^ 2 ∂lam) +
        Real.sqrt Real.pi * bestUniformPolyError lam.support lam.isClosed_support hbdd 0 f hf) *
        Real.sqrt Real.pi ≤ (1 / 5 + Real.sqrt Real.pi * (1 / 2)) * Real.sqrt Real.pi := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      exact add_le_add hf_l2_le (mul_le_mul_of_nonneg_left hE_le (Real.sqrt_nonneg _))
    have h3 : (1 / 5 + Real.sqrt Real.pi * (1 / 2)) * Real.sqrt Real.pi =
        (1 / 5 : ℝ) * Real.sqrt Real.pi + (1 / 2 : ℝ) * Real.pi := by
      calc (1 / 5 + Real.sqrt Real.pi * (1 / 2)) * Real.sqrt Real.pi
          = (1 / 5 : ℝ) * Real.sqrt Real.pi +
              (1 / 2 : ℝ) * (Real.sqrt Real.pi * Real.sqrt Real.pi) := by ring
        _ = (1 / 5 : ℝ) * Real.sqrt Real.pi + (1 / 2 : ℝ) * Real.pi := by
            rw [Real.mul_self_sqrt Real.pi_pos.le]
    linarith
  have hstrict : (3 / 2 : ℝ) * Real.pi + (1 / 5 : ℝ) * Real.sqrt Real.pi <
      2 * Real.pi - 1 / 25 := by
    linarith [Real.pi_gt_three, hsqrt_pi_le]
  exact hrhs_le.trans_lt (hstrict.trans_le hlhs_ge)

/-- Negation of the universal statement with coefficient `1` in front of `E_n(f; B)` in the
moment-perturbation term. -/
theorem not_prop_errest_coeff_one :
    ¬ ∀ (d n : ℕ) (μ lam : Measure (EuclideanSpace ℝ (Fin d)))
      [IsFiniteMeasure μ] [IsFiniteMeasure lam]
      (p : Fin ((n + d).choose d) → EuclideanSpace ℝ (Fin d) → ℝ)
      (_ : ∀ j, p j ∈ TauCeti.polynomialsDegLE (Fin d) n)
      (_ : ∀ j k, ∫ z, p j z * p k z ∂lam = if j = k then 1 else 0)
      (_ : IsPolyDetermining d n lam.support)
      (ι : Type) [Fintype ι] (_ : (n + d).choose d ≤ Fintype.card ι)
      (x : ι → EuclideanSpace ℝ (Fin d)) (u : ι → ℝ)
      (_ : ∀ i, 0 < u i) (_ : ∀ i, x i ∈ lam.support)
      (_ : ∀ q ∈ TauCeti.polynomialsDegLE (Fin d) (2 * n),
        ∫ z, q z ∂lam = ∑ i, u i * q (x i))
      (_ : μ.support ⊆ lam.support) (hbdd : Bornology.IsBounded lam.support)
      (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContinuousOn f lam.support)
      (ftilde : ι → ℝ) (mtilde : Fin ((n + d).choose d) → ℝ),
      |∫ z in μ.support, f z ∂μ - ∑ i, cheapWeights u p x mtilde i * ftilde i| ≤
        (μ.real μ.support + ∑ i, |cheapWeights u p x (momentVec μ p) i|) *
            bestUniformPolyError lam.support lam.isClosed_support hbdd n f hf +
          (∑ i, |cheapWeights u p x (momentVec μ p) i|) * ‖fun i ↦ f (x i) - ftilde i‖ +
          (Real.sqrt (∫ z in lam.support, f z ^ 2 ∂lam) +
            Real.sqrt (lam.real lam.support) *
              (bestUniformPolyError lam.support lam.isClosed_support hbdd n f hf +
                ‖fun i ↦ f (x i) - ftilde i‖)) *
            Real.sqrt (∑ j, (momentVec μ p j - mtilde j) ^ 2) := by
  intro hall
  obtain ⟨d, n, μ, lam, hfinμ, hfinlam, p, hp, hortho, hdet, ι, hfintype, hMN, x, u, hu, hx,
    hexact2n, hsub, hbdd, f, hf, ftilde, mtilde, hlt⟩ :=
    exists_counterexample_prop_errest_coeff_one
  let _ := hfinμ
  let _ := hfinlam
  let _ := hfintype
  have hle := hall d n μ lam p hp hortho hdet ι hMN x u hu hx hexact2n hsub hbdd f hf ftilde mtilde
  linarith

end ErrorEstimate

/-! ### 6. Remarks: Disjoint Supports Witness and Dominating Error Terms -/

section Remarks

private lemma natDegree_aeval_liftOne_le {m : ℕ} {Q : MvPolynomial (Fin 1) ℝ}
    (hQ : Q.totalDegree ≤ m) :
    (MvPolynomial.aeval (fun _ : Fin 1 ↦ (Polynomial.X : ℝ[X])) Q).natDegree ≤ m := by
  classical
  rw [Q.as_sum, map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  dsimp only [Function.comp_apply]
  have hs_deg : s.sum (fun _ e ↦ e) ≤ m := (MvPolynomial.le_totalDegree hs).trans hQ
  rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i ∈ s.support, ((Polynomial.X : ℝ[X]) ^ s i).natDegree
      = ∑ i ∈ s.support, s i := Finset.sum_congr rfl fun i _ ↦ by simp
    _ = s.sum (fun _ e ↦ e) := rfl
    _ ≤ m := hs_deg

/-- **Disjoint-supports compression witness**: for `d = 1` and `n = 1` (`N = 2`), the
2-point Gauss-Chebyshev rule on `B = [-1, 1]` compresses Lebesgue measure on the disjoint
interval `Ω = [2, 3]` into a 2-point signed rule supported in `B` that integrates every linear
polynomial on `Ω` exactly. -/
theorem remark2_disjoint_supports :
    ∃ (μ lam : Measure (EuclideanSpace ℝ (Fin 1)))
      (_hfinμ : IsFiniteMeasure μ) (_hfinlam : IsFiniteMeasure lam)
      (p : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (x : Fin 2 → EuclideanSpace ℝ (Fin 1)) (u : Fin 2 → ℝ),
      Disjoint μ.support lam.support ∧
        0 < μ.real μ.support ∧
        (∀ i, x i ∈ lam.support) ∧
        (∀ i, 0 < u i) ∧
        (∀ j, p j ∈ TauCeti.polynomialsDegLE (Fin 1) 1) ∧
        (∀ j k, ∫ z, p j z * p k z ∂lam = if j = k then 1 else 0) ∧
        (∀ q ∈ TauCeti.polynomialsDegLE (Fin 1) 1,
          ∫ z in μ.support, q z ∂μ =
            ∑ i, cheapWeights u p x (momentVec μ p) i * q (x i)) := by
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) := (volume.restrict (Set.Icc (2 : ℝ) 3)).map liftOne
  let lam : Measure (EuclideanSpace ℝ (Fin 1)) := Polynomial.Chebyshev.measureT.map liftOne
  have hfinμ : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.map_apply measurable_liftOne MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hfinlam : IsFiniteMeasure lam :=
    Measure.isFiniteMeasure_map Polynomial.Chebyshev.measureT liftOne
  let p : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun j z ↦ TauCeti.normalizedChebyshevT j.1 (z 0)
  let x : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun i ↦ liftOne (Real.cos (((2 * (i : ℝ) + 1) / (2 * (2 : ℕ))) * Real.pi))
  let u : Fin 2 → ℝ := fun _ ↦ Real.pi / 2
  have hsupp_μ : μ.support = liftOne '' Set.Icc (2 : ℝ) 3 :=
    support_map_liftOne_Icc 2 3 (by norm_num)
  have hsupp_lam : lam.support = liftOne '' Set.Icc (-1 : ℝ) 1 :=
    support_map_liftOne_measureT
  have hdisj : Disjoint μ.support lam.support := by
    rw [Set.disjoint_iff]
    rintro z ⟨hzμ, hzlam⟩
    rw [hsupp_μ] at hzμ
    rw [hsupp_lam] at hzlam
    obtain ⟨t₁, ht₁, rfl⟩ := hzμ
    obtain ⟨t₂, ht₂, hEq⟩ := hzlam
    have ht_eq : t₂ = t₁ := by
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hEq
      simpa [liftOne_apply] using h0
    subst ht_eq
    linarith [ht₁.1, ht₂.2]
  have hμ_pos : 0 < μ.real μ.support := by
    have h1 : μ.real μ.support = μ.real Set.univ := measureReal_support_eq_univ μ
    rw [h1, Measure.real, Measure.map_apply measurable_liftOne MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hx_mem : ∀ i, x i ∈ lam.support := fun i ↦ by
    rw [hsupp_lam]
    exact ⟨Real.cos _, ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩, rfl⟩
  have hu_pos : ∀ i, 0 < u i := fun _ ↦ half_pos Real.pi_pos
  have hp_mem : ∀ j, p j ∈ TauCeti.polynomialsDegLE (Fin 1) 1 := fun j ↦ by
    rw [TauCeti.mem_polynomialsDegLE_iff]
    fin_cases j
    · refine ⟨MvPolynomial.C (1 / Real.sqrt Real.pi), by simp, funext fun z ↦ ?_⟩
      simp [p, TauCeti.normalizedChebyshevT_def, TauCeti.chebyshevTNormSq_zero]
    · refine ⟨MvPolynomial.C (1 / Real.sqrt (Real.pi / 2)) * MvPolynomial.X 0,
        (MvPolynomial.totalDegree_mul _ _).trans (by simp), funext fun z ↦ ?_⟩
      dsimp only [p]
      rw [TauCeti.normalizedChebyshevT_def]
      simp only [Nat.cast_one, Polynomial.Chebyshev.T_one, Polynomial.eval_X,
        TauCeti.chebyshevTNormSq_of_ne_zero (n := 1) (by decide),
        Real.sqrt_div Real.pi_pos.le, one_div, TauCeti.polynomialEvalₗ_apply,
        MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      rw [div_eq_mul_inv]
      ring
  have hortho : ∀ j k, ∫ z, p j z * p k z ∂lam = if j = k then 1 else 0 := fun j k ↦ by
    have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin 1) ↦ p j z * p k z) := by
      have h0 : Continuous fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0 :=
        PiLp.continuous_apply 2 _ 0
      exact ((TauCeti.continuous_normalizedChebyshevT j.1).comp h0).mul
        ((TauCeti.continuous_normalizedChebyshevT k.1).comp h0)
    rw [integral_map measurable_liftOne.aemeasurable hcont.aestronglyMeasurable]
    have hfun : (fun t ↦ p j (liftOne t) * p k (liftOne t)) =
        fun t ↦ TauCeti.normalizedChebyshevT j.1 t * TauCeti.normalizedChebyshevT k.1 t := by
      ext t
      simp [p, liftOne_apply]
    rw [hfun, TauCeti.integral_normalizedChebyshevT_mul_normalizedChebyshevT_measureT_eq_ite]
    simp [Fin.ext_iff]
  have hexact2n : ∀ q ∈ TauCeti.polynomialsDegLE (Fin 1) (2 * 1),
      ∫ z, q z ∂lam = ∑ i : Fin 2, u i * q (x i) := fun q hq ↦ by
    obtain ⟨Q, hQ_deg, rfl⟩ := (TauCeti.mem_polynomialsDegLE_iff (Fin 1)).1 hq
    let P : ℝ[X] := MvPolynomial.aeval (fun _ : Fin 1 ↦ (Polynomial.X : ℝ[X])) Q
    have hP_eval_gen : ∀ (R : MvPolynomial (Fin 1) ℝ) (t : ℝ),
        TauCeti.polynomialEvalₗ (Fin 1) R (liftOne t) =
          (MvPolynomial.aeval (fun _ : Fin 1 ↦ (Polynomial.X : ℝ[X])) R).eval t := by
      intro R t
      rw [TauCeti.polynomialEvalₗ_apply]
      induction R using MvPolynomial.induction_on with
      | C a => simp
      | add R₁ R₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
      | mul_X R₀ i ih =>
          simp only [liftOne_apply] at ih
          simp only [map_mul, MvPolynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_X,
            liftOne_apply, ih, MvPolynomial.aeval_X]
    have hP_eval : ∀ t : ℝ, TauCeti.polynomialEvalₗ (Fin 1) Q (liftOne t) = P.eval t :=
      fun t ↦ hP_eval_gen Q t
    have hnat : P.natDegree ≤ 2 := natDegree_aeval_liftOne_le hQ_deg
    have hP_poly : ∀ t : ℝ,
        P.eval t = P.coeff 0 + P.coeff 1 * t + P.coeff 2 * t ^ 2 := fun t ↦ by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hnat), Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
      ring
    have hq_cont : Continuous (TauCeti.polynomialEvalₗ (Fin 1) Q) :=
      continuous_of_mem_polynomialsDegLE
        ((TauCeti.polynomialEvalₗ_mem_polynomialsDegLE_iff (Fin 1) (2 * 1) Q).mpr hQ_deg)
    rw [integral_map measurable_liftOne.aemeasurable hq_cont.aestronglyMeasurable]
    have hi0 : Integrable (fun _ : ℝ ↦ P.coeff 0) Polynomial.Chebyshev.measureT :=
      integrable_const _
    have hi1 : Integrable (fun t : ℝ ↦ P.coeff 1 * t) Polynomial.Chebyshev.measureT :=
      (Polynomial.Chebyshev.integrable_measureT continuousOn_id).const_mul _
    have hi2_base : Integrable (fun t : ℝ ↦ t ^ 2) Polynomial.Chebyshev.measureT :=
      Polynomial.Chebyshev.integrable_measureT (continuous_pow 2).continuousOn
    have hi2 : Integrable (fun t : ℝ ↦ P.coeff 2 * t ^ 2) Polynomial.Chebyshev.measureT :=
      hi2_base.const_mul _
    have hint_id : ∫ t : ℝ, t ∂Polynomial.Chebyshev.measureT = 0 := by
      have h := Polynomial.Chebyshev.integral_eval_T_real_measureT_of_ne_zero
        (n := (1 : ℤ)) (by decide)
      simpa [Polynomial.Chebyshev.T_one] using h
    have hint_sq : ∫ t : ℝ, t ^ 2 ∂Polynomial.Chebyshev.measureT = Real.pi / 2 := by
      have h2 := Polynomial.Chebyshev.integral_eval_T_real_measureT_of_ne_zero
        (n := (2 : ℤ)) (by decide)
      have hT2 : (fun t : ℝ ↦ (Polynomial.Chebyshev.T ℝ 2).eval t) =
          fun t ↦ 2 * t ^ 2 - 1 := funext fun t ↦ by simp [Polynomial.Chebyshev.T_two]
      rw [hT2, integral_sub (hi2_base.const_mul 2) (integrable_const 1), integral_const_mul,
        integral_const, smul_eq_mul, Measure.real, TauCeti.chebyshevMeasureT_univ,
        ENNReal.toReal_ofReal Real.pi_pos.le] at h2
      linarith
    have hlhs : ∫ t, P.eval t ∂Polynomial.Chebyshev.measureT =
        P.coeff 0 * Real.pi + P.coeff 2 * (Real.pi / 2) := by
      have hfun' : (fun t ↦ P.eval t) =
          fun t ↦ P.coeff 0 + P.coeff 1 * t + P.coeff 2 * t ^ 2 := funext hP_poly
      rw [hfun', integral_add (hi0.fun_add hi1) hi2, integral_add hi0 hi1, integral_const,
        smul_eq_mul, Measure.real, TauCeti.chebyshevMeasureT_univ,
        ENNReal.toReal_ofReal Real.pi_pos.le, integral_const_mul, hint_id, integral_const_mul,
        hint_sq]
      ring
    have hfun_eval : (fun t ↦ TauCeti.polynomialEvalₗ (Fin 1) Q (liftOne t)) = P.eval :=
      funext hP_eval
    rw [hfun_eval, hlhs]
    have hx0 : (x 0) 0 = Real.sqrt 2 / 2 := by
      change Real.cos (((2 * (((0 : Fin 2) : ℕ) : ℝ) + 1) / (2 * 2)) * Real.pi) = Real.sqrt 2 / 2
      simp only [Fin.val_zero, Nat.cast_zero]
      rw [show ((2 * (0 : ℝ) + 1) / (2 * 2)) * Real.pi = Real.pi / 4 by ring,
        Real.cos_pi_div_four]
    have hx1 : (x 1) 0 = -(Real.sqrt 2 / 2) := by
      change Real.cos (((2 * (((1 : Fin 2) : ℕ) : ℝ) + 1) / (2 * 2)) * Real.pi) =
        -(Real.sqrt 2 / 2)
      simp only [Fin.val_one, Nat.cast_one]
      rw [show ((2 * (1 : ℝ) + 1) / (2 * 2)) * Real.pi = Real.pi - Real.pi / 4 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_four]
    have hrhs_eval : ∀ i : Fin 2, TauCeti.polynomialEvalₗ (Fin 1) Q (x i) = P.eval ((x i) 0) :=
      fun i ↦ by
        have hxi : x i = liftOne ((x i) 0) := by
          ext k
          fin_cases k
          rfl
        conv_lhs => rw [hxi]
        exact hP_eval ((x i) 0)
    rw [Fin.sum_univ_two]
    simp only [hrhs_eval, hP_poly, u, hx0, hx1]
    have hsq2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [neg_sq, hsq2]
    ring
  have hμ_int : ∀ q ∈ TauCeti.polynomialsDegLE (Fin 1) 1, Integrable q μ := fun q hq ↦ by
    refine integrable_of_isBounded_support ?_ hq
    rw [hsupp_μ]
    exact (isCompact_Icc.image continuous_liftOne).isBounded
  refine ⟨μ, lam, hfinμ, hfinlam, p, x, u, hdisj, hμ_pos, hx_mem, hu_pos, hp_mem, hortho, ?_⟩
  exact (thm2_1 (d := 1) (n := 1) hp_mem hortho hu_pos hexact2n hμ_int).1

/-- **Dominating error decomposition**: the repaired error estimate separates into the three
leading linear error terms (approximability, sampled-value perturbation, and moment perturbation)
plus the higher-order cross-product residual
`√(λ(B)) (2 E_n(f; B) + ‖f - ftilde‖_∞) ‖m - mtilde‖₂`. -/
theorem remark3_dom_dominating_terms {d n : ℕ}
    {μ lam : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] [IsFiniteMeasure lam]
    {p : Fin ((n + d).choose d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : ∀ j, p j ∈ TauCeti.polynomialsDegLE (Fin d) n)
    (hortho : ∀ j k, ∫ z, p j z * p k z ∂lam = if j = k then 1 else 0)
    {ι : Type*} [Fintype ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} {u : ι → ℝ}
    (hu : ∀ i, 0 < u i) (hx : ∀ i, x i ∈ lam.support)
    (hexact2n : ∀ q ∈ TauCeti.polynomialsDegLE (Fin d) (2 * n),
      ∫ z, q z ∂lam = ∑ i, u i * q (x i))
    (hsub : μ.support ⊆ lam.support) (hbdd : Bornology.IsBounded lam.support)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f lam.support)
    (ftilde : ι → ℝ) (mtilde : Fin ((n + d).choose d) → ℝ) :
    let E_n := bestUniformPolyError lam.support lam.isClosed_support hbdd n f hf
    let ε_f := ‖fun i ↦ f (x i) - ftilde i‖
    let ε_m := Real.sqrt (∑ j, (momentVec μ p j - mtilde j) ^ 2)
    let w := cheapWeights u p x (momentVec μ p)
    let dom := (μ.real μ.support + ∑ i, |w i|) * E_n + (∑ i, |w i|) * ε_f +
      Real.sqrt (∫ z in lam.support, f z ^ 2 ∂lam) * ε_m
    |∫ z in μ.support, f z ∂μ - ∑ i, cheapWeights u p x mtilde i * ftilde i| ≤
      dom + Real.sqrt (lam.real lam.support) * (2 * E_n + ε_f) * ε_m := by
  have hrep := prop_errest_repaired hp hortho hu hx hexact2n hsub hbdd hf ftilde mtilde
  linarith

/-- **Quadratic cross-product residual bound**: whenever `E_n(f; B) ≤ δ`, `‖f - ftilde‖_∞ ≤ δ`,
and `‖m - mtilde‖₂ ≤ δ`, the cross-product residual neglected in the dominating error estimate is
at most `3 √(λ(B)) δ^2`. -/
theorem remark3_dom_quadratic_residual {d n : ℕ}
    {μ lam : Measure (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded lam.support)
    {p : Fin ((n + d).choose d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ι : Type*} [Fintype ι] {x : ι → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f lam.support)
    (ftilde : ι → ℝ) (mtilde : Fin ((n + d).choose d) → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hE : bestUniformPolyError lam.support lam.isClosed_support hbdd n f hf ≤ δ)
    (hεf : ‖fun i ↦ f (x i) - ftilde i‖ ≤ δ)
    (hεm : Real.sqrt (∑ j, (momentVec μ p j - mtilde j) ^ 2) ≤ δ) :
    Real.sqrt (lam.real lam.support) *
        (2 * bestUniformPolyError lam.support lam.isClosed_support hbdd n f hf +
          ‖fun i ↦ f (x i) - ftilde i‖) *
        Real.sqrt (∑ j, (momentVec μ p j - mtilde j) ^ 2) ≤
      3 * Real.sqrt (lam.real lam.support) * δ ^ 2 := by
  have hE_nn : 0 ≤ bestUniformPolyError lam.support lam.isClosed_support hbdd n f hf :=
    bestUniformPolyError_nonneg _ _ _ _ _ _
  have hεf_nn : 0 ≤ ‖fun i ↦ f (x i) - ftilde i‖ := norm_nonneg _
  have hεm_nn : 0 ≤ Real.sqrt (∑ j, (momentVec μ p j - mtilde j) ^ 2) := Real.sqrt_nonneg _
  have hlam_nn : 0 ≤ Real.sqrt (lam.real lam.support) := Real.sqrt_nonneg _
  have hsum : 2 * bestUniformPolyError lam.support lam.isClosed_support hbdd n f hf +
      ‖fun i ↦ f (x i) - ftilde i‖ ≤ 3 * δ := by linarith
  have hmul : (2 * bestUniformPolyError lam.support lam.isClosed_support hbdd n f hf +
      ‖fun i ↦ f (x i) - ftilde i‖) *
      Real.sqrt (∑ j, (momentVec μ p j - mtilde j) ^ 2) ≤ (3 * δ) * δ :=
    mul_le_mul hsum hεm hεm_nn (by positivity)
  calc Real.sqrt (lam.real lam.support) *
        (2 * bestUniformPolyError lam.support lam.isClosed_support hbdd n f hf +
          ‖fun i ↦ f (x i) - ftilde i‖) *
        Real.sqrt (∑ j, (momentVec μ p j - mtilde j) ^ 2)
      = Real.sqrt (lam.real lam.support) *
        ((2 * bestUniformPolyError lam.support lam.isClosed_support hbdd n f hf +
          ‖fun i ↦ f (x i) - ftilde i‖) *
          Real.sqrt (∑ j, (momentVec μ p j - mtilde j) ^ 2)) := by ring
    _ ≤ Real.sqrt (lam.real lam.support) * ((3 * δ) * δ) :=
        mul_le_mul_of_nonneg_left hmul hlam_nn
    _ = 3 * Real.sqrt (lam.real lam.support) * δ ^ 2 := by ring

end Remarks

end Papers.arxiv_2510_23069

end
