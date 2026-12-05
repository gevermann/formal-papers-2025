module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Namu Kroupa, Gábor Csányi, Will Handley,
   "Resonances in reflective Hamiltonian Monte Carlo", arXiv:2504.12374 (v1),
   https://arxiv.org/abs/2504.12374v1, DOI: https://doi.org/10.1103/PhysRevE.111.045308. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12374.Defs
import PaperLib.Analysis.PositiveDefinite.Universal
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Distributions.Cauchy
import TauCeti.Analysis.PositiveDefinite.AddGroup
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Sinkhorn Divergence Properties under the Coordinate-Wise $\ell_1$ Cost

This module establishes the debiasing, symmetry, non-negativity, and definiteness properties of
`TauCeti.sinkhornDivergence` under the coordinate-wise $\ell_1$ ground cost
$c(\mathbf{x}, \mathbf{y}) = \sum_{i=1}^n |x_i - y_i|$ on compact domains $K \subset \mathbb{R}^n$
(including the unit ball and unit hypercube) for positive entropic regularisation
$\varepsilon > 0$.

## Main declarations

* `sinkhornDivergence_l1_self`: Self-vanishing $\mathrm{SD}_\varepsilon(\alpha, \alpha) = 0$.
* `sinkhornDivergence_l1_comm`: Symmetry
  $\mathrm{SD}_\varepsilon(\alpha, \beta) = \mathrm{SD}_\varepsilon(\beta, \alpha)$.
* `l1GibbsKernel_posSemidef`: Positive semidefiniteness of the $\ell_1$ Gibbs kernel
  $\exp(-c(\mathbf{x}, \mathbf{y})/\varepsilon)$ via the Cauchy characteristic function.
* `l1GibbsKernel_isUniversalKernel_of_isCompact`: Universality of the $\ell_1$ Gibbs kernel on
  every compact subset $K \subset \mathbb{R}^n$ via the one-dimensional Laplace Green's function
  identity and Stone–Weierstrass approximation.
* `sinkhornDivergence_l1_nonneg`: Non-negativity $\mathrm{SD}_\varepsilon(\mu, \nu) \ge 0$ for
  probability measures on a compact domain $K \subset \mathbb{R}^n$.
* `sinkhornDivergence_l1_eq_zero_iff`: Definiteness
  $\mathrm{SD}_\varepsilon(\mu, \nu) = 0 \iff \mu = \nu$ for probability measures on a compact
  domain $K \subset \mathbb{R}^n$.

## Source correspondence

* `arXiv:2504.12374v1` (`gmc_problems.tex`): Section
  `sec:sinkhorn-divergences` (Eqs. (1)–(2) and properties $\mathrm{SD}(\alpha, \beta) \ge 0$,
  $\mathrm{SD}(\alpha, \beta) = 0 \iff \alpha = \beta$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_12374

open MeasureTheory
open scoped ENNReal NNReal Matrix

noncomputable section

/-- Self-vanishing (debiasing) of the Sinkhorn divergence under the coordinate-wise $\ell_1$ cost:
$\mathrm{SD}_\varepsilon(\alpha, \alpha) = 0$. -/
theorem sinkhornDivergence_l1_self (n : ℕ) (ε : ℝ≥0)
    (α : Measure (EuclideanSpace ℝ (Fin n))) :
    TauCeti.sinkhornDivergence (l1Cost n) ε α α = 0 :=
  TauCeti.sinkhornDivergence_self (l1Cost n) ε α

private lemma measurable_l1Cost (n : ℕ) : Measurable (l1Cost n) := by
  refine ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun i _ ↦ ?_)
  exact (((PiLp.continuous_apply 2 _ i).comp continuous_fst).sub
    ((PiLp.continuous_apply 2 _ i).comp continuous_snd)).abs.measurable

private lemma l1Cost_swap (n : ℕ) (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    l1Cost n z.swap = l1Cost n z := by
  rcases z with ⟨a, b⟩
  change l1Cost n (b, a) = l1Cost n (a, b)
  rw [l1Cost_def, l1Cost_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ abs_sub_comm _ _

private theorem entropicTransportCost_l1_comm (n : ℕ) (ε : ℝ≥0)
    (α β : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] :
    TauCeti.entropicTransportCost (l1Cost n) ε α β =
      TauCeti.entropicTransportCost (l1Cost n) ε β α := by
  have hle : ∀ (μ ν : Measure (EuclideanSpace ℝ (Fin n))),
      [IsProbabilityMeasure μ] → [IsProbabilityMeasure ν] →
      TauCeti.entropicTransportCost (l1Cost n) ε ν μ ≤
        TauCeti.entropicTransportCost (l1Cost n) ε μ ν := by
    intro μ ν _ _
    refine TauCeti.le_entropicTransportCost fun π hπ ↦ ?_
    have hπ_prob : IsProbabilityMeasure π := by
      refine ⟨?_⟩
      have hfst : π.fst Set.univ = μ Set.univ := congrFun (congrArg DFunLike.coe hπ.1) Set.univ
      rw [Measure.fst_apply MeasurableSet.univ, Set.preimage_univ] at hfst
      exact hfst.trans measure_univ
    have hπ' : TauCeti.IsCoupling (Measure.map Prod.swap π) ν μ := by
      refine ⟨?_, ?_⟩
      · rw [Measure.fst_map_swap]
        exact hπ.2
      · rw [Measure.snd_map_swap]
        exact hπ.1
    have hint : ∫⁻ z, l1Cost n z ∂Measure.map Prod.swap π = ∫⁻ z, l1Cost n z ∂π := by
      rw [lintegral_map (measurable_l1Cost n) measurable_swap]
      congr 1 with z
      exact l1Cost_swap n z
    have hkl : InformationTheory.klDiv (Measure.map Prod.swap π) (ν.prod μ) ≤
        InformationTheory.klDiv π (μ.prod ν) := by
      rw [← Measure.prod_swap]
      exact InformationTheory.klDiv_map_le π (μ.prod ν) measurable_swap
    calc TauCeti.entropicTransportCost (l1Cost n) ε ν μ
        ≤ ∫⁻ z, l1Cost n z ∂Measure.map Prod.swap π +
            (ε : ℝ≥0∞) * InformationTheory.klDiv (Measure.map Prod.swap π) (ν.prod μ) :=
          TauCeti.entropicTransportCost_le hπ' (l1Cost n) ε
      _ ≤ ∫⁻ z, l1Cost n z ∂π + (ε : ℝ≥0∞) * InformationTheory.klDiv π (μ.prod ν) := by
          rw [hint]
          gcongr
  exact le_antisymm (hle β α) (hle α β)

/-- Symmetry of the Sinkhorn divergence under the coordinate-wise $\ell_1$ cost:
$\mathrm{SD}_\varepsilon(\alpha, \beta) = \mathrm{SD}_\varepsilon(\beta, \alpha)$. -/
theorem sinkhornDivergence_l1_comm (n : ℕ) (ε : ℝ≥0)
    (α β : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] :
    TauCeti.sinkhornDivergence (l1Cost n) ε α β =
      TauCeti.sinkhornDivergence (l1Cost n) ε β α := by
  simp only [TauCeti.sinkhornDivergence_def, entropicTransportCost_l1_comm n ε α β]
  ring

private lemma isPositiveDefiniteSub_charFun {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    TauCeti.IsPositiveDefiniteSub (fun t : ℝ ↦ MeasureTheory.charFun μ t) := by
  rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]
  intro m c v
  have hint_term : ∀ j k : Fin m,
      Integrable (fun ξ : ℝ ↦ c j * starRingEnd ℂ (c k) *
        Complex.exp (((v j - v k) * ξ : ℝ) * Complex.I)) μ := by
    intro j k
    refine Integrable.of_bound
      (Continuous.aestronglyMeasurable (by fun_prop))
      ‖c j * starRingEnd ℂ (c k)‖ (ae_of_all _ fun ξ ↦ ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hint_finset : ∀ (s : Finset (Fin m)) (f : Fin m → ℝ → ℂ),
      (∀ j ∈ s, Integrable (f j) μ) → Integrable (fun ξ : ℝ ↦ ∑ j ∈ s, f j ξ) μ := by
    intro s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
  have hint_sum : ∀ (s : Finset (Fin m)) (f : Fin m → ℝ → ℂ),
      (∀ j ∈ s, Integrable (f j) μ) →
      (∫ ξ : ℝ, ∑ j ∈ s, f j ξ ∂μ) = ∑ j ∈ s, ∫ ξ : ℝ, f j ξ ∂μ := by
    intro s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
        (hint_finset s f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
        ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]
  have hsum_int :
      (∑ j : Fin m, ∑ k : Fin m, c j * starRingEnd ℂ (c k) *
        MeasureTheory.charFun μ (v j - v k)) =
      ∫ ξ : ℝ, (∑ j : Fin m, ∑ k : Fin m, c j * starRingEnd ℂ (c k) *
        Complex.exp (((v j - v k) * ξ : ℝ) * Complex.I)) ∂μ := by
    simp_rw [MeasureTheory.charFun_apply, ← integral_const_mul]
    rw [hint_sum Finset.univ _ fun j _ ↦
      hint_finset Finset.univ _ fun k _ ↦ hint_term j k]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (hint_sum Finset.univ _ fun k _ ↦ hint_term j k).symm
  rw [hsum_int]
  have hpt : ∀ ξ : ℝ,
      (∑ j : Fin m, ∑ k : Fin m, c j * starRingEnd ℂ (c k) *
        Complex.exp (((v j - v k) * ξ : ℝ) * Complex.I)) =
      ((Complex.normSq (∑ j : Fin m, c j * Complex.exp ((v j * ξ : ℝ) * Complex.I)) : ℝ) : ℂ) := by
    intro ξ
    rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp : Complex.exp (((v k - v j) * ξ : ℝ) * Complex.I) =
        Complex.exp ((v k * ξ : ℝ) * Complex.I) *
          Complex.exp ((v j * ξ : ℝ) * -Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp]
    ring
  simp_rw [hpt]
  have heq_int :
      (∫ ξ : ℝ,
        ((Complex.normSq (∑ j : Fin m, c j * Complex.exp ((v j * ξ : ℝ) * Complex.I)) : ℝ) : ℂ)
        ∂μ) =
      ((∫ ξ : ℝ, Complex.normSq (∑ j : Fin m, c j * Complex.exp ((v j * ξ : ℝ) * Complex.I)) ∂μ :
        ℝ) : ℂ) := by
    exact integral_ofReal
  rw [heq_int]
  exact (RCLike.ofReal_nonneg (K := ℂ)).mpr (integral_nonneg fun _ ↦ Complex.normSq_nonneg _)

private lemma isPositiveDefiniteSub_exp_neg_mul_abs {a : ℝ} (ha : 0 ≤ a) :
    TauCeti.IsPositiveDefiniteSub (fun t : ℝ ↦ (Real.exp (-a * |t|) : ℂ)) := by
  let γ : ℝ≥0 := ⟨a, ha⟩
  have heq : (fun t : ℝ ↦ (Real.exp (-a * |t|) : ℂ)) =
      fun t : ℝ ↦ MeasureTheory.charFun (ProbabilityTheory.cauchyMeasure 0 γ) t := by
    ext t
    rw [TauCeti.Probability.charFun_cauchyMeasure 0 γ t, Complex.ofReal_exp]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
    congr 1
    rw [← Complex.ofReal_mul, ← Complex.ofReal_neg]
    have haγ : -a * |t| = -(γ : ℝ) * |t| := rfl
    rw [haγ, neg_mul]
  rw [heq]
  exact isPositiveDefiniteSub_charFun

/-- Positive semidefiniteness of the Gibbs kernel $\exp(-c(\mathbf{x}, \mathbf{y})/\varepsilon)$
for the coordinate-wise $\ell_1$ cost (`gmc_problems.tex` Section II.B). -/
theorem l1GibbsKernel_posSemidef (n : ℕ) {ε : ℝ≥0} (hε : ε ≠ 0) :
    Matrix.PosSemidef (TauCeti.entropicGibbsKernel (l1Cost n) ε) := by
  have hεpos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hε)
  have hc_nonneg : (0 : ℝ) ≤ (ε : ℝ)⁻¹ := inv_nonneg.mpr hεpos.le
  have hcoord : ∀ i : Fin n,
      TauCeti.IsPositiveDefiniteSub
        (fun x : EuclideanSpace ℝ (Fin n) ↦ (Real.exp (-(ε : ℝ)⁻¹ * |x i|) : ℂ)) := by
    intro i
    let φ : EuclideanSpace ℝ (Fin n) →+ ℝ :=
      { toFun := fun x ↦ x i
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    exact (isPositiveDefiniteSub_exp_neg_mul_abs hc_nonneg).comp_addMonoidHom φ
  have hprod : TauCeti.IsPositiveDefiniteSub
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        ∏ i : Fin n, (Real.exp (-(ε : ℝ)⁻¹ * |x i|) : ℂ)) :=
    TauCeti.IsPositiveDefiniteSub.prod fun i _ ↦ hcoord i
  have hker_eq : ∀ x y : EuclideanSpace ℝ (Fin n),
      (TauCeti.entropicGibbsKernel (l1Cost n) ε x y : ℂ) =
        ∏ i : Fin n, (Real.exp (-(ε : ℝ)⁻¹ * |(x - y) i|) : ℂ) := by
    intro x y
    have hne : l1Cost n (x, y) ≠ ∞ := ENNReal.ofReal_ne_top
    rw [TauCeti.entropicGibbsKernel_of_ne_top hne, l1Cost_def,
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _), Complex.ofReal_exp]
    have hexp :
        Complex.exp (((-∑ i : Fin n, |x i - y i|) / (ε : ℝ) : ℝ) : ℂ) =
        Complex.exp (∑ i : Fin n, ((-(ε : ℝ)⁻¹ * |(x - y) i| : ℝ) : ℂ)) := by
      congr 1
      push_cast
      rw [← Finset.mul_sum]
      simp only [PiLp.sub_apply]
      ring
    rw [hexp, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Complex.ofReal_exp]
  have hsymm : ∀ a b : EuclideanSpace ℝ (Fin n),
      TauCeti.entropicGibbsKernel (l1Cost n) ε b a =
        TauCeti.entropicGibbsKernel (l1Cost n) ε a b := by
    intro a b
    have hne1 : l1Cost n (b, a) ≠ ∞ := ENNReal.ofReal_ne_top
    have hne2 : l1Cost n (a, b) ≠ ∞ := ENNReal.ofReal_ne_top
    rw [TauCeti.entropicGibbsKernel_of_ne_top hne1, TauCeti.entropicGibbsKernel_of_ne_top hne2,
      ← l1Cost_swap n (a, b), Prod.swap]
  refine TauCeti.posSemidef_of_support_posSemidef _ ?_ fun supp ↦ ?_
  · ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    exact hsymm a b
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
      exact hsymm i.1 j.1
    · have hReal :
          (∑ i : supp.support, ∑ j : supp.support,
            ((x i : ℂ) * starRingEnd ℂ ((x j : ℂ)) *
              ∏ k : Fin n, (Real.exp (-(ε : ℝ)⁻¹ * |(i.1 - j.1) k|) : ℂ))) =
          ((star x ⬝ᵥ
            (Matrix.of fun i j : supp.support ↦
              TauCeti.entropicGibbsKernel (l1Cost n) ε i.1 j.1) *ᵥ x : ℝ) : ℂ) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum]
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Complex.conj_ofReal, ← hker_eq i.1 j.1, Complex.ofReal_mul, Complex.ofReal_mul]
        ring
      have h0 := hprod.sum_nonneg (fun i : supp.support ↦ (x i : ℂ)) Subtype.val
      rw [hReal] at h0
      exact (RCLike.ofReal_nonneg (K := ℂ)).mp h0

private lemma laplace_green_identity {c R : ℝ} (_hc : 0 < c) (_hR : 0 ≤ R)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hsupp : tsupport φ ⊆ Set.Ioo (-R - 1) (R + 1))
    {x : ℝ} (hx : x ∈ Set.Icc (-R - 1) (R + 1)) :
    (∫ y in (-R - 1)..(R + 1),
      Real.exp (-c * |x - y|) * (-deriv (deriv φ) y + c ^ 2 * φ y)) = 2 * c * φ x := by
  have hφ_zero_left : φ (-R - 1) = 0 := by
    by_contra hne
    have hmem := hsupp (subset_tsupport φ (Function.mem_support.mpr hne))
    linarith [hmem.1]
  have hφ_zero_right : φ (R + 1) = 0 := by
    by_contra hne
    have hmem := hsupp (subset_tsupport φ (Function.mem_support.mpr hne))
    linarith [hmem.2]
  have hdφ_supp : tsupport (deriv φ) ⊆ Set.Ioo (-R - 1) (R + 1) :=
    (tsupport_deriv_subset (𝕜 := ℝ) (f := φ)).trans hsupp
  have hdφ_zero_left : deriv φ (-R - 1) = 0 := by
    by_contra hne
    have hmem := hdφ_supp (subset_tsupport (deriv φ) (Function.mem_support.mpr hne))
    linarith [hmem.1]
  have hdφ_zero_right : deriv φ (R + 1) = 0 := by
    by_contra hne
    have hmem := hdφ_supp (subset_tsupport (deriv φ) (Function.mem_support.mpr hne))
    linarith [hmem.2]
  have hφ_diff : ∀ y, DifferentiableAt ℝ φ y := fun y ↦
    (hφ.differentiable (by decide)).differentiableAt
  have hdφ_cont : Continuous (deriv φ) := hφ.continuous_deriv (by decide)
  have hd2φ_cont : Continuous (deriv (deriv φ)) := by
    have h1 : ContDiff ℝ 1 (deriv φ) := (contDiff_succ_iff_deriv.mp hφ).2.2
    exact h1.continuous_deriv le_rfl
  have hdφ_diff : ∀ y, DifferentiableAt ℝ (deriv φ) y := by
    have h1 : ContDiff ℝ 1 (deriv φ) := (contDiff_succ_iff_deriv.mp hφ).2.2
    exact fun y ↦ (h1.differentiable (by decide)).differentiableAt
  have hleft :
      (∫ y in (-R - 1)..x, Real.exp (-c * |x - y|) * (-deriv (deriv φ) y + c ^ 2 * φ y)) =
      -deriv φ x + c * φ x := by
    have hcongr : Set.EqOn
        (fun y ↦ Real.exp (-c * |x - y|) * (-deriv (deriv φ) y + c ^ 2 * φ y))
        (fun y ↦ Real.exp (-c * (x - y)) * (-deriv (deriv φ) y + c ^ 2 * φ y))
        (Set.uIcc (-R - 1) x) := by
      intro y hy
      rw [Set.uIcc_of_le hx.1] at hy
      dsimp only
      rw [abs_of_nonneg (sub_nonneg.mpr hy.2)]
    rw [intervalIntegral.integral_congr hcongr]
    let u : ℝ → ℝ := fun y ↦ Real.exp (-c * (x - y))
    have hu_deriv : ∀ y, HasDerivAt u (c * u y) y := by
      intro y
      have h1 : HasDerivAt (fun t ↦ -c * (x - t)) c y := by
        simpa using ((hasDerivAt_id y).const_sub x).const_mul (-c)
      simpa [u, mul_comm] using h1.exp
    have hibp1 :
        (∫ y in (-R - 1)..x, (c * u y) * deriv φ y + u y * deriv (deriv φ) y) =
        u x * deriv φ x - u (-R - 1) * deriv φ (-R - 1) :=
      intervalIntegral.integral_deriv_mul_eq_sub
        (fun y _ ↦ hu_deriv y) (fun y _ ↦ (hdφ_diff y).hasDerivAt)
        ((by fun_prop : Continuous fun y ↦ c * u y).intervalIntegrable (-R - 1) x)
        (hd2φ_cont.intervalIntegrable (-R - 1) x)
    have hibp2 :
        (∫ y in (-R - 1)..x, (c * u y) * φ y + u y * deriv φ y) =
        u x * φ x - u (-R - 1) * φ (-R - 1) :=
      intervalIntegral.integral_deriv_mul_eq_sub
        (fun y _ ↦ hu_deriv y) (fun y _ ↦ (hφ_diff y).hasDerivAt)
        ((by fun_prop : Continuous fun y ↦ c * u y).intervalIntegrable (-R - 1) x)
        (hdφ_cont.intervalIntegrable (-R - 1) x)
    have hibp1_add :
        c * (∫ y in (-R - 1)..x, u y * deriv φ y) +
          (∫ y in (-R - 1)..x, u y * deriv (deriv φ) y) =
        u x * deriv φ x - u (-R - 1) * deriv φ (-R - 1) := by
      have ha : IntervalIntegrable (fun y ↦ (c * u y) * deriv φ y) volume (-R - 1) x :=
        (by fun_prop : Continuous fun y ↦ (c * u y) * deriv φ y).intervalIntegrable (-R - 1) x
      have hb : IntervalIntegrable (fun y ↦ u y * deriv (deriv φ) y) volume (-R - 1) x :=
        (by fun_prop : Continuous fun y ↦ u y * deriv (deriv φ) y).intervalIntegrable
          (-R - 1) x
      rw [intervalIntegral.integral_add ha hb] at hibp1
      simp_rw [mul_assoc, intervalIntegral.integral_const_mul] at hibp1
      exact hibp1
    have hibp2_add :
        c * (∫ y in (-R - 1)..x, u y * φ y) +
          (∫ y in (-R - 1)..x, u y * deriv φ y) =
        u x * φ x - u (-R - 1) * φ (-R - 1) := by
      have ha : IntervalIntegrable (fun y ↦ (c * u y) * φ y) volume (-R - 1) x :=
        (by fun_prop : Continuous fun y ↦ (c * u y) * φ y).intervalIntegrable (-R - 1) x
      have hb : IntervalIntegrable (fun y ↦ u y * deriv φ y) volume (-R - 1) x :=
        (by fun_prop : Continuous fun y ↦ u y * deriv φ y).intervalIntegrable (-R - 1) x
      rw [intervalIntegral.integral_add ha hb] at hibp2
      simp_rw [mul_assoc, intervalIntegral.integral_const_mul] at hibp2
      exact hibp2
    have hsplit :
        (∫ y in (-R - 1)..x, u y * (-deriv (deriv φ) y + c ^ 2 * φ y)) =
        -(∫ y in (-R - 1)..x, u y * deriv (deriv φ) y) +
          c ^ 2 * (∫ y in (-R - 1)..x, u y * φ y) := by
      have hi1 : IntervalIntegrable (fun y ↦ u y * (-deriv (deriv φ) y)) volume (-R - 1) x :=
        (by fun_prop : Continuous fun y ↦ u y * (-deriv (deriv φ) y)).intervalIntegrable
          (-R - 1) x
      have hi2 : IntervalIntegrable (fun y ↦ u y * (c ^ 2 * φ y)) volume (-R - 1) x :=
        (by fun_prop : Continuous fun y ↦ u y * (c ^ 2 * φ y)).intervalIntegrable (-R - 1) x
      have hrew : (fun y ↦ u y * (-deriv (deriv φ) y + c ^ 2 * φ y)) =
          (fun y ↦ u y * (-deriv (deriv φ) y) + u y * (c ^ 2 * φ y)) := by
        ext y; ring
      rw [hrew, intervalIntegral.integral_add hi1 hi2]
      simp_rw [mul_neg, ← mul_assoc, mul_comm _ (c ^ 2), mul_assoc]
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
    have hux : u x = 1 := by simp [u]
    rw [hux, hdφ_zero_left] at hibp1_add
    rw [hux, hφ_zero_left] at hibp2_add
    have hI2 : (∫ y in (-R - 1)..x, u y * deriv (deriv φ) y) =
        deriv φ x - c * (∫ y in (-R - 1)..x, u y * deriv φ y) := by linarith
    have hI1 : (∫ y in (-R - 1)..x, u y * deriv φ y) =
        φ x - c * (∫ y in (-R - 1)..x, u y * φ y) := by linarith
    change (∫ y in (-R - 1)..x, u y * (-deriv (deriv φ) y + c ^ 2 * φ y)) = -deriv φ x + c * φ x
    rw [hsplit, hI2, hI1]
    ring
  have hright :
      (∫ y in x..(R + 1), Real.exp (-c * |x - y|) * (-deriv (deriv φ) y + c ^ 2 * φ y)) =
      deriv φ x + c * φ x := by
    have hcongr : Set.EqOn
        (fun y ↦ Real.exp (-c * |x - y|) * (-deriv (deriv φ) y + c ^ 2 * φ y))
        (fun y ↦ Real.exp (-c * (y - x)) * (-deriv (deriv φ) y + c ^ 2 * φ y))
        (Set.uIcc x (R + 1)) := by
      intro y hy
      rw [Set.uIcc_of_le hx.2] at hy
      dsimp only
      rw [abs_of_nonpos (sub_nonpos.mpr hy.1), neg_sub]
    rw [intervalIntegral.integral_congr hcongr]
    let v : ℝ → ℝ := fun y ↦ Real.exp (-c * (y - x))
    have hv_deriv : ∀ y, HasDerivAt v (-c * v y) y := by
      intro y
      have h1 : HasDerivAt (fun t ↦ -c * (t - x)) (-c) y := by
        simpa using ((hasDerivAt_id y).sub_const x).const_mul (-c)
      simpa [v, mul_comm] using h1.exp
    have hibp1 :
        (∫ y in x..(R + 1), (-c * v y) * deriv φ y + v y * deriv (deriv φ) y) =
        v (R + 1) * deriv φ (R + 1) - v x * deriv φ x :=
      intervalIntegral.integral_deriv_mul_eq_sub
        (fun y _ ↦ hv_deriv y) (fun y _ ↦ (hdφ_diff y).hasDerivAt)
        ((by fun_prop : Continuous fun y ↦ -c * v y).intervalIntegrable x (R + 1))
        (hd2φ_cont.intervalIntegrable x (R + 1))
    have hibp2 :
        (∫ y in x..(R + 1), (-c * v y) * φ y + v y * deriv φ y) =
        v (R + 1) * φ (R + 1) - v x * φ x :=
      intervalIntegral.integral_deriv_mul_eq_sub
        (fun y _ ↦ hv_deriv y) (fun y _ ↦ (hφ_diff y).hasDerivAt)
        ((by fun_prop : Continuous fun y ↦ -c * v y).intervalIntegrable x (R + 1))
        (hdφ_cont.intervalIntegrable x (R + 1))
    have hibp1_add :
        -c * (∫ y in x..(R + 1), v y * deriv φ y) +
          (∫ y in x..(R + 1), v y * deriv (deriv φ) y) =
        v (R + 1) * deriv φ (R + 1) - v x * deriv φ x := by
      have ha : IntervalIntegrable (fun y ↦ (-c * v y) * deriv φ y) volume x (R + 1) :=
        (by fun_prop : Continuous fun y ↦ (-c * v y) * deriv φ y).intervalIntegrable x (R + 1)
      have hb : IntervalIntegrable (fun y ↦ v y * deriv (deriv φ) y) volume x (R + 1) :=
        (by fun_prop : Continuous fun y ↦ v y * deriv (deriv φ) y).intervalIntegrable
          x (R + 1)
      rw [intervalIntegral.integral_add ha hb] at hibp1
      simp_rw [mul_assoc, intervalIntegral.integral_const_mul] at hibp1
      exact hibp1
    have hibp2_add :
        -c * (∫ y in x..(R + 1), v y * φ y) +
          (∫ y in x..(R + 1), v y * deriv φ y) =
        v (R + 1) * φ (R + 1) - v x * φ x := by
      have ha : IntervalIntegrable (fun y ↦ (-c * v y) * φ y) volume x (R + 1) :=
        (by fun_prop : Continuous fun y ↦ (-c * v y) * φ y).intervalIntegrable x (R + 1)
      have hb : IntervalIntegrable (fun y ↦ v y * deriv φ y) volume x (R + 1) :=
        (by fun_prop : Continuous fun y ↦ v y * deriv φ y).intervalIntegrable x (R + 1)
      rw [intervalIntegral.integral_add ha hb] at hibp2
      simp_rw [mul_assoc, intervalIntegral.integral_const_mul] at hibp2
      exact hibp2
    have hsplit :
        (∫ y in x..(R + 1), v y * (-deriv (deriv φ) y + c ^ 2 * φ y)) =
        -(∫ y in x..(R + 1), v y * deriv (deriv φ) y) +
          c ^ 2 * (∫ y in x..(R + 1), v y * φ y) := by
      have hi1 : IntervalIntegrable (fun y ↦ v y * (-deriv (deriv φ) y)) volume x (R + 1) :=
        (by fun_prop : Continuous fun y ↦ v y * (-deriv (deriv φ) y)).intervalIntegrable
          x (R + 1)
      have hi2 : IntervalIntegrable (fun y ↦ v y * (c ^ 2 * φ y)) volume x (R + 1) :=
        (by fun_prop : Continuous fun y ↦ v y * (c ^ 2 * φ y)).intervalIntegrable x (R + 1)
      have hrew : (fun y ↦ v y * (-deriv (deriv φ) y + c ^ 2 * φ y)) =
          (fun y ↦ v y * (-deriv (deriv φ) y) + v y * (c ^ 2 * φ y)) := by
        ext y; ring
      rw [hrew, intervalIntegral.integral_add hi1 hi2]
      simp_rw [mul_neg, ← mul_assoc, mul_comm _ (c ^ 2), mul_assoc]
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
    have hvx : v x = 1 := by simp [v]
    rw [hvx, hdφ_zero_right] at hibp1_add
    rw [hvx, hφ_zero_right] at hibp2_add
    have hI2 : (∫ y in x..(R + 1), v y * deriv (deriv φ) y) =
        -deriv φ x + c * (∫ y in x..(R + 1), v y * deriv φ y) := by linarith
    have hI1 : (∫ y in x..(R + 1), v y * deriv φ y) =
        -φ x + c * (∫ y in x..(R + 1), v y * φ y) := by linarith
    change (∫ y in x..(R + 1), v y * (-deriv (deriv φ) y + c ^ 2 * φ y)) = deriv φ x + c * φ x
    rw [hsplit, hI2, hI1]
    ring
  have hint_all : IntervalIntegrable
      (fun y ↦ Real.exp (-c * |x - y|) * (-deriv (deriv φ) y + c ^ 2 * φ y))
      volume (-R - 1) (R + 1) :=
    (by fun_prop : Continuous fun y ↦
      Real.exp (-c * |x - y|) * (-deriv (deriv φ) y + c ^ 2 * φ y)).intervalIntegrable
      (-R - 1) (R + 1)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint_all.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le hx.1 hx.2)))
    (hint_all.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hx.1 hx.2) Set.right_mem_uIcc)),
    hleft, hright]
  ring

private lemma isUniversalKernel_laplace_Icc {c R : ℝ} (hc : 0 < c) (hR : 0 ≤ R) :
    TauCeti.IsUniversalKernel
      (fun x y : Set.Icc (-R) R ↦ Real.exp (-c * |(x : ℝ) - (y : ℝ)|)) := by
  let I := Set.Icc (-R) R
  let I' := Set.Icc (-R - 1) (R + 1)
  let k₁ : I → I → ℝ := fun x y ↦ Real.exp (-c * |(x : ℝ) - (y : ℝ)|)
  let k₁' : I' → I' → ℝ := fun x y ↦ Real.exp (-c * |(x : ℝ) - (y : ℝ)|)
  let S : Set C(I, ℝ) := {f : C(I, ℝ) | ∃ y : I, ⇑f = k₁ y}
  let M : Submodule ℝ C(I, ℝ) := (Submodule.span ℝ S).topologicalClosure
  let S' : Set C(I', ℝ) := {f : C(I', ℝ) | ∃ y : I', ⇑f = k₁' y}
  let M' : Submodule ℝ C(I', ℝ) := (Submodule.span ℝ S').topologicalClosure
  let incl : C(I, I') :=
    ⟨fun x : I ↦ ⟨x.1, by
      have hx1 : -R ≤ (x : ℝ) := x.2.1
      have hx2 : (x : ℝ) ≤ R := x.2.2
      exact ⟨by linarith, by linarith⟩⟩,
      Continuous.subtype_mk continuous_subtype_val fun x ↦
        ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩
  let resCLM : C(I', ℝ) →L[ℝ] C(I, ℝ) :=
    { toLinearMap :=
        { toFun := fun f ↦ f.comp incl
          map_add' := fun f g ↦ by ext x; rfl
          map_smul' := fun r f ↦ by ext x; rfl }
      cont := ContinuousMap.continuous_precomp incl }
  have hres_mem : ∀ y : I',
      resCLM ⟨k₁' y, Real.continuous_exp.comp (by fun_prop)⟩ ∈ Submodule.span ℝ S := by
    intro y
    have hy1 : -R - 1 ≤ (y : ℝ) := y.2.1
    have hy2 : (y : ℝ) ≤ R + 1 := y.2.2
    by_cases hyR : R < (y : ℝ)
    · have heq : resCLM ⟨k₁' y, Real.continuous_exp.comp (by fun_prop)⟩ =
          Real.exp (-c * ((y : ℝ) - R)) • ⟨k₁ ⟨R, ⟨by linarith, le_rfl⟩⟩,
            Real.continuous_exp.comp (by fun_prop)⟩ := by
        ext x
        have hx2 : (x : ℝ) ≤ R := x.2.2
        simp only [resCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
          ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
          smul_eq_mul, incl, k₁', k₁]
        rw [abs_of_nonneg (sub_nonneg.mpr (by linarith : (x : ℝ) ≤ (y : ℝ))),
          abs_of_nonneg (sub_nonneg.mpr hx2), ← Real.exp_add]
        congr 1
        ring
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨R, ⟨by linarith, le_rfl⟩⟩, rfl⟩)
    · by_cases hymR : (y : ℝ) < -R
      · have heq : resCLM ⟨k₁' y, Real.continuous_exp.comp (by fun_prop)⟩ =
            Real.exp (-c * (-R - (y : ℝ))) • ⟨k₁ ⟨-R, ⟨le_rfl, by linarith⟩⟩,
              Real.continuous_exp.comp (by fun_prop)⟩ := by
          ext x
          have hx1 : -R ≤ (x : ℝ) := x.2.1
          simp only [resCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
            ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
            smul_eq_mul, incl, k₁', k₁]
          rw [abs_of_nonpos (sub_nonpos.mpr (by linarith : (y : ℝ) ≤ (x : ℝ))), neg_sub,
            abs_of_nonpos (sub_nonpos.mpr hx1), neg_sub, ← Real.exp_add]
          congr 1
          ring
        rw [heq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨-R, ⟨le_rfl, by linarith⟩⟩, rfl⟩)
      · push Not at hyR hymR
        refine Submodule.subset_span ⟨⟨y.1, ⟨hymR, hyR⟩⟩, ?_⟩
        ext x
        rfl
  have hres_M' : ∀ f ∈ M', resCLM f ∈ M := by
    intro f hf
    have hsub : Submodule.span ℝ S' ≤ M.comap resCLM.toLinearMap := by
      rw [Submodule.span_le]
      rintro g ⟨y, hgy⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      have hg_eq : g = ⟨k₁' y, Real.continuous_exp.comp (by fun_prop)⟩ := by
        ext x
        exact congrFun hgy x
      rw [hg_eq]
      exact Submodule.le_topologicalClosure _ (hres_mem y)
    have hclosed : IsClosed
        ((M.comap resCLM.toLinearMap : Submodule ℝ C(I', ℝ)) : Set C(I', ℝ)) :=
      (Submodule.isClosed_topologicalClosure _).preimage resCLM.continuous
    exact Submodule.topologicalClosure_minimal (Submodule.span ℝ S') hsub hclosed hf
  have hsmooth_mem : ∀ (φ : ℝ → ℝ) (hφ : ContDiff ℝ 2 φ),
      tsupport φ ⊆ Set.Ioo (-R - 1) (R + 1) →
      (⟨fun x : I' ↦ φ x.1, hφ.continuous.comp continuous_subtype_val⟩ : C(I', ℝ)) ∈ M' := by
    intro φ hφ hsupp
    have h2c : (2 * c) ≠ 0 := by positivity
    let ψ : ℝ → ℝ := fun y ↦ -deriv (deriv φ) y + c ^ 2 * φ y
    have hψ_cont : Continuous ψ := by
      have h1 : ContDiff ℝ 1 (deriv φ) := (contDiff_succ_iff_deriv.mp hφ).2.2
      exact (h1.continuous_deriv le_rfl).neg.add (continuous_const.mul hφ.continuous)
    let K_int : I' × I' → ℝ := fun p ↦ Real.exp (-c * |(p.1 : ℝ) - (p.2 : ℝ)|) * ψ (p.2 : ℝ)
    have hK_cont : Continuous K_int :=
      (Real.continuous_exp.comp (by fun_prop)).mul
        (hψ_cont.comp (continuous_subtype_val.comp continuous_snd))
    have hK_uc : UniformContinuous K_int := CompactSpace.uniformContinuous_of_continuous hK_cont
    rw [← SetLike.mem_coe, show (M' : Set C(I', ℝ)) = closure (Submodule.span ℝ S' : Set C(I', ℝ))
        from Submodule.topologicalClosure_coe _,
      Metric.mem_closure_iff]
    intro η hη
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hK_uc
      (η * (2 * c) / (2 * (2 * R + 2))) (by positivity)
    let L : ℝ := 2 * R + 2
    have hL_pos : 0 < L := by dsimp [L]; linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (L / δ)
    let M_steps : ℕ := N + 1
    have hM_pos : (0 : ℝ) < (M_steps : ℝ) := by positivity
    let step : ℝ := L / (M_steps : ℝ)
    have hstep_pos : 0 < step := div_pos hL_pos hM_pos
    have hstep_lt_δ : step < δ := by
      rw [div_lt_iff₀ hM_pos]
      have h1 : L < (N : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN
      have h2 : (N : ℝ) < (M_steps : ℝ) := by dsimp [M_steps]; push_cast; linarith
      nlinarith
    let yPt : Fin M_steps → I' := fun j ↦
      ⟨(-R - 1) + ((j : ℕ) : ℝ) * step, by
        constructor
        · have : 0 ≤ ((j : ℕ) : ℝ) * step := by positivity
          linarith
        · have hj : ((j : ℕ) : ℝ) ≤ (M_steps : ℝ) := by exact_mod_cast j.isLt.le
          have hmul : ((j : ℕ) : ℝ) * step ≤ L := by
            calc ((j : ℕ) : ℝ) * step ≤ (M_steps : ℝ) * step :=
                  mul_le_mul_of_nonneg_right hj hstep_pos.le
              _ = L := mul_div_cancel₀ L hM_pos.ne'
          dsimp [L] at hmul
          linarith⟩
    let approx : C(I', ℝ) :=
      ∑ j : Fin M_steps, ((step * ψ (yPt j : ℝ)) / (2 * c)) •
        (⟨k₁' (yPt j), Real.continuous_exp.comp (by fun_prop)⟩ : C(I', ℝ))
    refine ⟨approx, Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨yPt j, rfl⟩), ?_⟩
    rw [ContinuousMap.dist_lt_iff hη]
    intro x
    have hgreen : φ (x : ℝ) = (1 / (2 * c)) *
        (∫ y in (-R - 1)..(R + 1), Real.exp (-c * |(x : ℝ) - y|) * ψ y) := by
      rw [laplace_green_identity hc hR hφ hsupp x.2]
      field_simp [h2c]
    have hriem_sum : (∫ y in (-R - 1)..(R + 1), Real.exp (-c * |(x : ℝ) - y|) * ψ y) =
        ∑ j : Fin M_steps,
          ∫ y in ((-R - 1) + ((j : ℕ) : ℝ) * step)..
            ((-R - 1) + (((j : ℕ) + 1 : ℕ) : ℝ) * step),
            Real.exp (-c * |(x : ℝ) - y|) * ψ y := by
      have hpart : ∀ k : ℕ,
          (∫ y in (-R - 1)..((-R - 1) + (k : ℝ) * step),
            Real.exp (-c * |(x : ℝ) - y|) * ψ y) =
          ∑ j ∈ Finset.range k,
            ∫ y in ((-R - 1) + (j : ℝ) * step)..((-R - 1) + ((j + 1 : ℕ) : ℝ) * step),
              Real.exp (-c * |(x : ℝ) - y|) * ψ y := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have hint_sub : ∀ a b : ℝ, IntervalIntegrable
              (fun y ↦ Real.exp (-c * |(x : ℝ) - y|) * ψ y) volume a b := fun a b ↦
            ((Real.continuous_exp.comp (by fun_prop)).mul hψ_cont).intervalIntegrable a b
          rw [Finset.sum_range_succ, ← ih,
            intervalIntegral.integral_add_adjacent_intervals (hint_sub _ _) (hint_sub _ _)]
      have hend : (-R - 1) + (M_steps : ℝ) * step = R + 1 := by
        have : (M_steps : ℝ) * step = L := mul_div_cancel₀ L hM_pos.ne'
        rw [this]
        dsimp [L]
        ring
      rw [← hend, hpart M_steps, Fin.sum_univ_eq_sum_range (n := M_steps)
        (f := fun j : ℕ ↦
          ∫ y in ((-R - 1) + (j : ℝ) * step)..((-R - 1) + ((j + 1 : ℕ) : ℝ) * step),
            Real.exp (-c * |(x : ℝ) - y|) * ψ y)]
    have happ_val : approx x = (1 / (2 * c)) *
        ∑ j : Fin M_steps,
          ∫ y in ((-R - 1) + ((j : ℕ) : ℝ) * step)..
            ((-R - 1) + (((j : ℕ) + 1 : ℕ) : ℝ) * step),
            K_int (x, yPt j) := by
      simp only [approx, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply,
        smul_eq_mul, ContinuousMap.coe_mk, intervalIntegral.integral_const, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hlen : (((-R - 1) + (((j : ℕ) + 1 : ℕ) : ℝ) * step) -
          ((-R - 1) + ((j : ℕ) : ℝ) * step)) = step := by
        push_cast
        ring
      rw [hlen]
      dsimp [K_int, k₁']
      rw [abs_sub_comm]
      ring
    rw [Real.dist_eq, show (⟨fun x : I' ↦ φ x.1, _⟩ : C(I', ℝ)) x = φ (x : ℝ) from rfl,
      hgreen, hriem_sum, happ_val, ← mul_sub, abs_mul,
      abs_of_pos (one_div_pos.mpr (by positivity)), ← Finset.sum_sub_distrib]
    have hbound_sum :
        |∑ j : Fin M_steps,
          ((∫ y in ((-R - 1) + ((j : ℕ) : ℝ) * step)..
              ((-R - 1) + (((j : ℕ) + 1 : ℕ) : ℝ) * step),
              Real.exp (-c * |(x : ℝ) - y|) * ψ y) -
           (∫ y in ((-R - 1) + ((j : ℕ) : ℝ) * step)..
              ((-R - 1) + (((j : ℕ) + 1 : ℕ) : ℝ) * step),
              K_int (x, yPt j)))| < η * (2 * c) := by
      have hle_sum :
          |∑ j : Fin M_steps,
            ((∫ y in ((-R - 1) + ((j : ℕ) : ℝ) * step)..
                ((-R - 1) + (((j : ℕ) + 1 : ℕ) : ℝ) * step),
                Real.exp (-c * |(x : ℝ) - y|) * ψ y) -
             (∫ y in ((-R - 1) + ((j : ℕ) : ℝ) * step)..
                ((-R - 1) + (((j : ℕ) + 1 : ℕ) : ℝ) * step),
                K_int (x, yPt j)))| ≤
          ∑ j : Fin M_steps, step * (η * (2 * c) / (2 * L)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        let aⱼ := (-R - 1) + ((j : ℕ) : ℝ) * step
        let bⱼ := (-R - 1) + (((j : ℕ) + 1 : ℕ) : ℝ) * step
        have habⱼ : aⱼ ≤ bⱼ := by
          dsimp [aⱼ, bⱼ]; push_cast; linarith
        have hint1 : IntervalIntegrable
            (fun y ↦ Real.exp (-c * |(x : ℝ) - y|) * ψ y) volume aⱼ bⱼ :=
          ((Real.continuous_exp.comp (by fun_prop)).mul hψ_cont).intervalIntegrable aⱼ bⱼ
        have hint2 : IntervalIntegrable (fun _ : ℝ ↦ K_int (x, yPt j)) volume aⱼ bⱼ :=
          intervalIntegrable_const
        rw [← intervalIntegral.integral_sub hint1 hint2]
        refine (intervalIntegral.abs_integral_le_integral_abs habⱼ).trans ?_
        have hpt_bd : ∀ y ∈ Set.Icc aⱼ bⱼ,
            |Real.exp (-c * |(x : ℝ) - y|) * ψ y - K_int (x, yPt j)| ≤ η * (2 * c) / (2 * L) := by
          intro y hy
          have hy_mem : y ∈ I' := by
            have hyPt1 : -R - 1 ≤ (yPt j : ℝ) := (yPt j).2.1
            refine ⟨by linarith [hy.1], ?_⟩
            have hj1 : (((j : ℕ) + 1 : ℕ) : ℝ) ≤ (M_steps : ℝ) := by exact_mod_cast j.isLt
            have hmul : (((j : ℕ) + 1 : ℕ) : ℝ) * step ≤ L := by
              calc (((j : ℕ) + 1 : ℕ) : ℝ) * step ≤ (M_steps : ℝ) * step :=
                    mul_le_mul_of_nonneg_right hj1 hstep_pos.le
                _ = L := mul_div_cancel₀ L hM_pos.ne'
            dsimp [bⱼ, L] at hy hmul
            linarith [hy.2]
          have hdist_pt : dist (x, (⟨y, hy_mem⟩ : I')) (x, yPt j) < δ := by
            rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Subtype.dist_eq, Real.dist_eq]
            have hdiff_nn : 0 ≤ y - (yPt j : ℝ) := by
              change 0 ≤ y - aⱼ
              linarith [hy.1]
            rw [abs_of_nonneg hdiff_nn]
            have hsub_lt : y - aⱼ ≤ step := by
              have : bⱼ - aⱼ = step := by dsimp [aⱼ, bⱼ]; push_cast; ring
              linarith [hy.2]
            exact hsub_lt.trans_lt hstep_lt_δ
          have hlt := hδ hdist_pt
          rw [Real.dist_eq] at hlt
          exact hlt.le
        calc ∫ y in aⱼ..bⱼ, |Real.exp (-c * |(x : ℝ) - y|) * ψ y - K_int (x, yPt j)|
            ≤ ∫ _ in aⱼ..bⱼ, (η * (2 * c) / (2 * L)) :=
              intervalIntegral.integral_mono_on habⱼ (hint1.sub hint2).abs
                intervalIntegrable_const (fun y hy ↦ hpt_bd y hy)
          _ = step * (η * (2 * c) / (2 * L)) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
              have : bⱼ - aⱼ = step := by dsimp [aⱼ, bⱼ]; push_cast; ring
              rw [this]
      calc |∑ j : Fin M_steps, _| ≤ ∑ j : Fin M_steps, step * (η * (2 * c) / (2 * L)) := hle_sum
        _ = (M_steps : ℝ) * (step * (η * (2 * c) / (2 * L))) := by simp
        _ = η * (2 * c) / 2 := by
            have : (M_steps : ℝ) * step = L := mul_div_cancel₀ L hM_pos.ne'
            rw [← mul_assoc, this]
            field_simp [hL_pos.ne']
        _ < η * (2 * c) := half_lt_self (by positivity)
    calc (1 / (2 * c)) * |∑ j : Fin M_steps, _|
        < (1 / (2 * c)) * (η * (2 * c)) :=
          mul_lt_mul_of_pos_left hbound_sum (one_div_pos.mpr (by positivity))
      _ = η := by field_simp [h2c]
  let bump : ContDiffBump (0 : ℝ) :=
    { rIn := R + 1 / 4
      rOut := R + 3 / 4
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  have hpoly_mem : ∀ m : ℕ, (⟨fun x : I ↦ (x : ℝ) ^ m, by fun_prop⟩ : C(I, ℝ)) ∈ M := by
    intro m
    let φm : ℝ → ℝ := fun y ↦ bump y * y ^ m
    have hφm_cd : ContDiff ℝ 2 φm := bump.contDiff.mul (contDiff_id.pow m)
    have hφm_supp : tsupport φm ⊆ Set.Ioo (-R - 1) (R + 1) := by
      have hsub_ts : tsupport φm ⊆ tsupport bump :=
        tsupport_mul_subset_left (f := bump) (g := fun y : ℝ ↦ y ^ m)
      intro y hy
      have hy' := hsub_ts hy
      rw [bump.tsupport_eq] at hy'
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hy'
      have hrOut : bump.rOut = R + 3 / 4 := rfl
      exact ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
    have hres_eq : resCLM ⟨fun x : I' ↦ φm x.1,
        hφm_cd.continuous.comp continuous_subtype_val⟩ =
        ⟨fun x : I ↦ (x : ℝ) ^ m, by fun_prop⟩ := by
      ext x
      have hx1 : -R ≤ (x : ℝ) := x.2.1
      have hx2 : (x : ℝ) ≤ R := x.2.2
      have hrIn : bump.rIn = R + 1 / 4 := rfl
      have hx_in : (x : ℝ) ∈ Metric.closedBall (0 : ℝ) bump.rIn := by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
        exact ⟨by linarith, by linarith⟩
      change bump (x : ℝ) * (x : ℝ) ^ m = (x : ℝ) ^ m
      rw [bump.one_of_mem_closedBall hx_in, one_mul]
    rw [← hres_eq]
    exact hres_M' _ (hsmooth_mem φm hφm_cd hφm_supp)
  let xId : C(I, ℝ) := ⟨fun x : I ↦ (x : ℝ), continuous_subtype_val⟩
  let A : Subalgebra ℝ C(I, ℝ) := Algebra.adjoin ℝ ({xId} : Set C(I, ℝ))
  have hA_sep : A.SeparatesPoints := by
    intro x y hxy
    refine ⟨xId, ⟨xId, Algebra.subset_adjoin (Set.mem_singleton xId), rfl⟩, fun heq ↦ hxy ?_⟩
    exact Subtype.ext heq
  have hA_top : A.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hA_sep
  have hA_le_M : A.toSubmodule ≤ M := by
    intro P hP
    rw [Subalgebra.mem_toSubmodule] at hP
    dsimp only [A] at hP
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hP
    obtain ⟨Q, rfl⟩ := hP
    induction Q using Polynomial.induction_on' with
    | add p q ihp ihq =>
      rw [map_add]
      exact M.add_mem ihp ihq
    | monomial m a =>
      have hae : (Polynomial.aeval xId).toRingHom (Polynomial.monomial m a) =
          algebraMap ℝ C(I, ℝ) a * xId ^ m := by
        change Polynomial.aeval xId (Polynomial.monomial m a) = _
        exact Polynomial.aeval_monomial xId
      rw [hae]
      have heq : (algebraMap ℝ C(I, ℝ) a) * xId ^ m =
          a • (⟨fun x : I ↦ (x : ℝ) ^ m, by fun_prop⟩ : C(I, ℝ)) := by
        ext x
        simp [xId]
      rw [heq]
      exact M.smul_mem a (hpoly_mem m)
  rw [TauCeti.isUniversalKernel_def, dense_iff_closure_eq, ← Submodule.topologicalClosure_coe]
  refine Set.eq_univ_iff_forall.mpr fun g ↦ ?_
  have hg_mem : g ∈ (A.topologicalClosure : Set C(I, ℝ)) := by
    rw [congrArg SetLike.coe hA_top]
    trivial
  exact Submodule.topologicalClosure_minimal A.toSubmodule hA_le_M
    (Submodule.isClosed_topologicalClosure (Submodule.span ℝ S)) hg_mem

private lemma exists_radius_subset_closedBall {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) :
    ∃ R : ℝ, 0 ≤ R ∧ K ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
  obtain ⟨R₀, hKR₀⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  refine ⟨max R₀ 0, le_max_right _ _, fun x hx ↦ ?_⟩
  exact Metric.closedBall_subset_closedBall (le_max_left _ _) (hKR₀ hx)

private lemma continuous_l1GibbsKernel (n : ℕ) (ε : ℝ≥0) :
    Continuous (Function.uncurry (TauCeti.entropicGibbsKernel (l1Cost n) ε)) := by
  refine TauCeti.continuous_entropicGibbsKernel ?_ fun _ ↦ ENNReal.ofReal_ne_top
  refine ENNReal.continuous_ofReal.comp ?_
  have hsum : ∀ s : Finset (Fin n),
      Continuous (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ∑ i ∈ s, |z.1 i - z.2 i|) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (((PiLp.continuous_apply 2 _ a).comp continuous_fst).sub
        ((PiLp.continuous_apply 2 _ a).comp continuous_snd)).abs.add ih
  exact hsum Finset.univ

private lemma entropicGibbsKernel_subtype_apply (n : ℕ)
    (K : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ≥0) (x y : K) :
    TauCeti.entropicGibbsKernel (fun z : K × K ↦ l1Cost n (z.1.1, z.2.1)) ε x y =
      TauCeti.entropicGibbsKernel (l1Cost n) ε x.1 y.1 := by
  rw [TauCeti.entropicGibbsKernel_of_ne_top ENNReal.ofReal_ne_top,
    TauCeti.entropicGibbsKernel_of_ne_top ENNReal.ofReal_ne_top]

/-- Universality of the Gibbs kernel $\exp(-c(\mathbf{x}, \mathbf{y})/\varepsilon)$ on every
compact subset $K \subset \mathbb{R}^n$ for the coordinate-wise $\ell_1$ cost (`gmc_problems.tex`
Section II.B). -/
theorem l1GibbsKernel_isUniversalKernel_of_isCompact (n : ℕ)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) {ε : ℝ≥0} (hε : ε ≠ 0) :
    TauCeti.IsUniversalKernel
      (fun x y : K ↦ TauCeti.entropicGibbsKernel (l1Cost n) ε x y) := by
  have hεpos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hε)
  obtain ⟨R, hR_nonneg, hKR⟩ := exists_radius_subset_closedBall hK
  let I := Set.Icc (-R) R
  let box : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i : Fin n, x i ∈ I}
  have hK_sub_box : K ⊆ box := by
    intro x hx i
    have hnorm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hKR hx
    have habs : |x i| ≤ R := (PiLp.norm_apply_le x i).trans hnorm
    exact abs_le.mp habs
  have hbox_closed : IsClosed box := by
    have heq : box = ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | x i ∈ I} := by
      ext x
      simp [box]
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)
  have hbox_compact : IsCompact box :=
    (ProperSpace.isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n))
      (Real.sqrt n * R)).of_isClosed_subset
      hbox_closed fun x hx ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg x),
          ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt n * R)]
        refine Real.sqrt_le_sqrt ?_
        rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        calc ∑ i : Fin n, ‖x i‖ ^ 2 ≤ ∑ _ : Fin n, R ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [Real.norm_eq_abs, sq_abs]
              exact sq_le_sq.mpr (by rw [abs_of_nonneg hR_nonneg]; exact abs_le.mpr (hx i))
          _ = (n : ℝ) * R ^ 2 := by simp
  let _ : CompactSpace box := isCompact_iff_compactSpace.mp hbox_compact
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let e : (Fin n → I) ≃ₜ box :=
    { toFun := fun f ↦ ⟨(WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦ (f i : ℝ),
        fun i ↦ (f i).2⟩
      invFun := fun x i ↦ ⟨x.1 i, x.2 i⟩
      left_inv := fun f ↦ by ext i; rfl
      right_inv := fun x ↦ by ext i; rfl
      continuous_toFun := Continuous.subtype_mk
        ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
          (continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i))) _
      continuous_invFun := continuous_pi fun i ↦
        Continuous.subtype_mk ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val) _ }
  have huniv_pi : TauCeti.IsUniversalKernel
      (fun f g : Fin n → I ↦
        ∏ i : Fin n, Real.exp (-(ε : ℝ)⁻¹ * |(f i : ℝ) - (g i : ℝ)|)) :=
    TauCeti.IsUniversalKernel.finPi fun _ ↦
      isUniversalKernel_laplace_Icc (inv_pos.mpr hεpos) hR_nonneg
  have huniv_box : TauCeti.IsUniversalKernel
      (fun x y : box ↦ TauCeti.entropicGibbsKernel (l1Cost n) ε x y) := by
    have hfun :
        (fun f g : Fin n → I ↦ TauCeti.entropicGibbsKernel (l1Cost n) ε (e f) (e g)) =
        (fun f g : Fin n → I ↦
          ∏ i : Fin n, Real.exp (-(ε : ℝ)⁻¹ * |(f i : ℝ) - (g i : ℝ)|)) := by
      ext f g
      have hne :
          l1Cost n ((e f : EuclideanSpace ℝ (Fin n)), (e g : EuclideanSpace ℝ (Fin n))) ≠ ∞ :=
        ENNReal.ofReal_ne_top
      rw [TauCeti.entropicGibbsKernel_of_ne_top hne, l1Cost_def,
        ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _), ← Real.exp_sum]
      congr 1
      calc -(∑ i : Fin n, |(f i : ℝ) - (g i : ℝ)|) / (ε : ℝ)
          = ∑ i : Fin n, -(|(f i : ℝ) - (g i : ℝ)| / (ε : ℝ)) := by
              rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
        _ = ∑ i : Fin n, -(ε : ℝ)⁻¹ * |(f i : ℝ) - (g i : ℝ)| :=
              Finset.sum_congr rfl fun i _ ↦ by ring
    have hcomp : TauCeti.IsUniversalKernel
        (fun f g : Fin n → I ↦ TauCeti.entropicGibbsKernel (l1Cost n) ε (e f) (e g)) := by
      rw [hfun]
      exact huniv_pi
    exact (TauCeti.isUniversalKernel_comp_homeomorph_iff
      (fun x y : box ↦ TauCeti.entropicGibbsKernel (l1Cost n) ε x y) e).mp hcomp
  let s : Set box := {x : box | (x : EuclideanSpace ℝ (Fin n)) ∈ K}
  have hs_closed : IsClosed s := hK.isClosed.preimage continuous_subtype_val
  have hbox_psd : Matrix.PosSemidef
      (fun x y : box ↦ TauCeti.entropicGibbsKernel (l1Cost n) ε x y) :=
    (l1GibbsKernel_posSemidef n hε).submatrix Subtype.val
  have hbox_cont : Continuous
      (Function.uncurry fun x y : box ↦ TauCeti.entropicGibbsKernel (l1Cost n) ε x y) :=
    (continuous_l1GibbsKernel n ε).comp (continuous_subtype_val.prodMap continuous_subtype_val)
  have huniv_s := huniv_box.restrict_isClosed hs_closed hbox_psd hbox_cont
  let eKs : K ≃ₜ s :=
    { toFun := fun x ↦ ⟨⟨x.1, hK_sub_box x.2⟩, x.2⟩
      invFun := fun y ↦ ⟨y.1.1, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := Continuous.subtype_mk
        (Continuous.subtype_mk continuous_subtype_val _) _
      continuous_invFun := Continuous.subtype_mk
        (continuous_subtype_val.comp continuous_subtype_val) _ }
  exact (TauCeti.isUniversalKernel_comp_homeomorph_iff
    (fun x y : s ↦ TauCeti.entropicGibbsKernel (l1Cost n) ε x y) eKs).mpr huniv_s

private lemma l1Cost_subtype_setup (n : ℕ)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) {ε : ℝ≥0} (hε : ε ≠ 0) :
    ∃ B : ℝ≥0,
      Measurable (fun z : K × K ↦ l1Cost n (z.1.1, z.2.1)) ∧
      (∀ z : K × K, l1Cost n (z.1.1, z.2.1) ≤ B) ∧
      Matrix.PosSemidef
        (TauCeti.entropicGibbsKernel (fun z : K × K ↦ l1Cost n (z.1.1, z.2.1)) ε) ∧
      Continuous (Function.uncurry
        (TauCeti.entropicGibbsKernel (fun z : K × K ↦ l1Cost n (z.1.1, z.2.1)) ε)) := by
  obtain ⟨R, hR_nonneg, hKR⟩ := exists_radius_subset_closedBall hK
  let B : ℝ≥0 := ⟨(n : ℝ) * (2 * R), by positivity⟩
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · exact (measurable_l1Cost n).comp
      (continuous_subtype_val.prodMap continuous_subtype_val).measurable
  · intro z
    have hB : (B : ℝ≥0∞) = ENNReal.ofReal ((n : ℝ) * (2 * R)) :=
      (ENNReal.ofReal_eq_coe_nnreal (by positivity)).symm
    rw [l1Cost_def, hB]
    refine ENNReal.ofReal_le_ofReal ?_
    have hx : ‖z.1.1‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hKR z.1.2
    have hy : ‖z.2.1‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hKR z.2.2
    calc ∑ i : Fin n, |z.1.1 i - z.2.1 i|
        ≤ ∑ _ : Fin n, (2 * R) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h1 : |z.1.1 i| ≤ R := (PiLp.norm_apply_le z.1.1 i).trans hx
          have h2 : |z.2.1 i| ≤ R := (PiLp.norm_apply_le z.2.1 i).trans hy
          have htri : |z.1.1 i - z.2.1 i| ≤ |z.1.1 i| + |z.2.1 i| := by
            simpa using abs_sub_le (z.1.1 i) 0 (z.2.1 i)
          linarith
      _ = (n : ℝ) * (2 * R) := by simp
  · have hker_eq :
        TauCeti.entropicGibbsKernel (fun z : K × K ↦ l1Cost n (z.1.1, z.2.1)) ε =
        Matrix.submatrix (TauCeti.entropicGibbsKernel (l1Cost n) ε)
          (Subtype.val : K → EuclideanSpace ℝ (Fin n))
          (Subtype.val : K → EuclideanSpace ℝ (Fin n)) :=
      Matrix.ext fun x y ↦ entropicGibbsKernel_subtype_apply n K ε x y
    rw [hker_eq]
    exact (l1GibbsKernel_posSemidef n hε).submatrix Subtype.val
  · have hfun :
        Function.uncurry
          (TauCeti.entropicGibbsKernel (fun z : K × K ↦ l1Cost n (z.1.1, z.2.1)) ε) =
        Function.uncurry (TauCeti.entropicGibbsKernel (l1Cost n) ε) ∘
          Prod.map Subtype.val Subtype.val :=
      funext fun z ↦ entropicGibbsKernel_subtype_apply n K ε z.1 z.2
    rw [hfun]
    exact (continuous_l1GibbsKernel n ε).comp
      (continuous_subtype_val.prodMap continuous_subtype_val)

/-- **Non-negativity of the Sinkhorn divergence** (`gmc_problems.tex` Section II.B): for any
compact domain $K \subset \mathbb{R}^n$, positive regularisation $\varepsilon > 0$, and
probability measures $\mu, \nu$ on $K$, $\mathrm{SD}_\varepsilon(\mu, \nu) \ge 0$ under the
coordinate-wise $\ell_1$ cost. -/
theorem sinkhornDivergence_l1_nonneg (n : ℕ)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    {ε : ℝ≥0} (hε : ε ≠ 0) (μ ν : Measure K)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    0 ≤ TauCeti.sinkhornDivergence (fun z : K × K ↦ l1Cost n (z.1.1, z.2.1)) ε μ ν := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨B, hc, hcB, hk, hkc⟩ := l1Cost_subtype_setup n hK hε
  exact TauCeti.sinkhornDivergence_nonneg (B := B) hc hcB hε hk hkc

/-- **Definiteness of the Sinkhorn divergence** (`gmc_problems.tex` Section II.B): for any compact
domain $K \subset \mathbb{R}^n$, positive regularisation $\varepsilon > 0$, and probability
measures $\mu, \nu$ on $K$, $\mathrm{SD}_\varepsilon(\mu, \nu) = 0 \iff \mu = \nu$ under the
coordinate-wise $\ell_1$ cost. -/
theorem sinkhornDivergence_l1_eq_zero_iff (n : ℕ)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    {ε : ℝ≥0} (hε : ε ≠ 0) (μ ν : Measure K)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.sinkhornDivergence (fun z : K × K ↦ l1Cost n (z.1.1, z.2.1)) ε μ ν = 0 ↔ μ = ν := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨B, hc, hcB, hk, hkc⟩ := l1Cost_subtype_setup n hK hε
  have hku : TauCeti.IsUniversalKernel
      (TauCeti.entropicGibbsKernel (fun z : K × K ↦ l1Cost n (z.1.1, z.2.1)) ε) := by
    have hfun :
        TauCeti.entropicGibbsKernel (fun z : K × K ↦ l1Cost n (z.1.1, z.2.1)) ε =
        fun x y : K ↦ TauCeti.entropicGibbsKernel (l1Cost n) ε x y :=
      funext fun x ↦ funext fun y ↦ entropicGibbsKernel_subtype_apply n K ε x y
    rw [hfun]
    exact l1GibbsKernel_isUniversalKernel_of_isCompact n hK hε
  exact TauCeti.sinkhornDivergence_eq_zero_iff (B := B) hc hcB hε hk hkc hku

end

end Papers.arxiv_2504_12374
