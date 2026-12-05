module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rolando Rubilar-Torrealba, Lisandro Fermin, and Soledad Torres, "Modeling Maximum drawdown Records
with Piecewise Deterministic Markov Processe in Capital Markets", arXiv:2503.23221 (v1),
https://arxiv.org/abs/2503.23221. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Papers.arxiv_2503_23221.RecordProcess

import Mathlib.Analysis.Calculus.MeanValue

/-!
# PDMP Infinitesimal Generator and Banach-Space Semigroup (`arXiv:2503.23221`, §2.2)

Formalizes the PDMP infinitesimal generator `\mathcal{U}`, the Banach space
`PDMPObs K` of continuous observables on `[0, 1] × K`, the operator-exponential Markov semigroup
`\mathcal{P}_t = \exp(t \mathcal{U})`, and uniqueness for the Kolmogorov Cauchy problem
`\partial_t z = \mathcal{U} z` from Section 2.2 of
Rolando Rubilar-Torrealba, Lisandro Fermin, and Soledad Torres, *Modeling Maximum drawdown Records
with Piecewise Deterministic Markov Processe in Capital Markets* (`arXiv:2503.23221v1`).

## Main declarations

- **PDMP generator and continuous observable space**: `pdmpGenerator`, `PDMPObs`,
  `extendPDMPObs`, `continuous_extendPDMPObs`, `continuous_pdmpGenerator_apply`.
- **Bounded generator operator and Markov semigroup**: `pdmpGeneratorCLM`, `pdmpSemigroupCLM`,
  `pdmpSemigroupCLM_zero`, `pdmpSemigroupCLM_add`, `hasDerivAt_pdmpSemigroupCLM`,
  `hasDerivAt_pdmpSemigroupCLM_apply`, `pdmpSemigroupCLM_unique`,
  `pdmpSemigroupCLM_unique_nonneg`.

## Source correspondence

- Equation `\label{eq.1.3}`: PDMP infinitesimal generator
  `\mathcal{U} f(r, \nu) = \lambda_\nu \sum_{j \in K} q_{\nu j} \int_{[0,1]}
  (f(r + \rho(1 - r), j) - f(r, \nu)) G_j(d\rho)`.
- Equation `\label{eq.1.4}`: Markov semigroup `\mathcal{P}_t = \exp(t \mathcal{U})` and transport
  differential equation `\partial_t z(t, r, \nu) = \mathcal{U} z(t, r, \nu)`,
  `z(0, r, \nu) = f(r, \nu)`.
-/

@[expose] public section

open Filter Finset Function MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2503_23221

section GeneratorAndSemigroup

/-- **PDMP infinitesimal generator** `\mathcal{U}` acting on `f : ℝ → K → ℝ`
(Equation `\label{eq.1.3}`):
`\mathcal{U} f(r, \nu) = \lambda_\nu \sum_{j \in K} q_{\nu j}
\int_{[0, 1]} (f(r + \rho(1 - r), j) - f(r, \nu)) G_j(d\rho)`. -/
noncomputable def pdmpGenerator {K : Type*} [Fintype K]
    (lam : K → ℝ) (Q : Matrix K K ℝ) (G : K → Measure ℝ)
    (f : ℝ → K → ℝ) (r : ℝ) (ν : K) : ℝ :=
  lam ν * ∑ j : K, Q ν j *
    ∫ ρ in Set.Icc (0 : ℝ) 1, (f (recordUpdate r ρ) j - f r ν) ∂(G j)

/-- Definitional unfolding of `pdmpGenerator`. -/
theorem pdmpGenerator_def {K : Type*} [Fintype K]
    (lam : K → ℝ) (Q : Matrix K K ℝ) (G : K → Measure ℝ)
    (f : ℝ → K → ℝ) (r : ℝ) (ν : K) :
    pdmpGenerator lam Q G f r ν =
      lam ν * ∑ j : K, Q ν j *
        ∫ ρ in Set.Icc (0 : ℝ) 1, (f (recordUpdate r ρ) j - f r ν) ∂(G j) := rfl

/-- Pointwise evaluation of `pdmpGenerator`. -/
@[simp, grind =]
theorem pdmpGenerator_apply {K : Type*} [Fintype K]
    (lam : K → ℝ) (Q : Matrix K K ℝ) (G : K → Measure ℝ)
    (f : ℝ → K → ℝ) (r : ℝ) (ν : K) :
    pdmpGenerator lam Q G f r ν =
      lam ν * ∑ j : K, Q ν j *
        ∫ ρ in Set.Icc (0 : ℝ) 1, (f (recordUpdate r ρ) j - f r ν) ∂(G j) := rfl

/-- Space of regime-indexed continuous real-valued observables on `[0, 1]`, equipped with the
supremum norm. -/
abbrev PDMPObs (K : Type*) :=
  K → ContinuousMap (Set.Icc (0 : ℝ) 1) ℝ

/-- Clamped extension of `f : PDMPObs K` to `ℝ → K → ℝ` via `Set.projIcc 0 1 zero_le_one`. -/
noncomputable def extendPDMPObs {K : Type*} (f : PDMPObs K) (r : ℝ) (ν : K) : ℝ :=
  f ν (Set.projIcc (0 : ℝ) 1 zero_le_one r)

/-- Definitional unfolding of `extendPDMPObs`. -/
theorem extendPDMPObs_def {K : Type*} (f : PDMPObs K) (r : ℝ) (ν : K) :
    extendPDMPObs f r ν = f ν (Set.projIcc (0 : ℝ) 1 zero_le_one r) := rfl

/-- On `r ∈ [0, 1]`, `extendPDMPObs f r ν` equals `f ν ⟨r, hr⟩`. -/
@[simp]
theorem extendPDMPObs_of_mem {K : Type*} (f : PDMPObs K) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (ν : K) :
    extendPDMPObs f r ν = f ν ⟨r, hr⟩ := by
  simp [extendPDMPObs_def, Set.projIcc_of_mem zero_le_one hr]

/-- Additivity of `extendPDMPObs` in the observable `f`. -/
@[simp]
theorem extendPDMPObs_add {K : Type*} (f g : PDMPObs K) (r : ℝ) (ν : K) :
    extendPDMPObs (f + g) r ν = extendPDMPObs f r ν + extendPDMPObs g r ν := rfl

/-- Scalar homogeneity of `extendPDMPObs` in the observable `f`. -/
@[simp]
theorem extendPDMPObs_smul {K : Type*} (c : ℝ) (f : PDMPObs K) (r : ℝ) (ν : K) :
    extendPDMPObs (c • f) r ν = c * extendPDMPObs f r ν := rfl

/-- Continuity of `r ↦ extendPDMPObs f r ν` on `ℝ`. -/
lemma continuous_extendPDMPObs {K : Type*} (f : PDMPObs K) (ν : K) :
    Continuous (fun r ↦ extendPDMPObs f r ν) :=
  (f ν).continuous.comp continuous_projIcc

private lemma integrableOn_pdmpGenerator_diff {K : Type*}
    (G : Measure ℝ) [IsFiniteMeasure G] (f : PDMPObs K) (r : ℝ) (j ν : K) :
    IntegrableOn
      (fun ρ ↦ extendPDMPObs f (recordUpdate r ρ) j - extendPDMPObs f r ν)
      (Set.Icc (0 : ℝ) 1) G := by
  refine Continuous.integrableOn_Icc ?_
  exact ((continuous_extendPDMPObs f j).comp
    (continuous_const.add (continuous_id.mul continuous_const))).sub continuous_const

/-- Continuity of `r ↦ \mathcal{U} f(r, \nu)` on `[0, 1]` for `f : PDMPObs K`. -/
lemma continuous_pdmpGenerator_apply {K : Type*} [Fintype K]
    (lam : K → ℝ) (Q : Matrix K K ℝ) (G : K → Measure ℝ) [∀ j, IsFiniteMeasure (G j)]
    (f : PDMPObs K) (ν : K) :
    Continuous (fun r : Set.Icc (0 : ℝ) 1 ↦
      pdmpGenerator lam Q G (extendPDMPObs f) r.1 ν) := by
  classical
  simp only [pdmpGenerator_apply]
  have hterm (j : K) : Continuous (fun r : Set.Icc (0 : ℝ) 1 ↦
      Q ν j * ∫ ρ in Set.Icc (0 : ℝ) 1,
        (extendPDMPObs f (recordUpdate r.1 ρ) j - extendPDMPObs f r.1 ν) ∂(G j)) := by
    refine continuous_const.mul (continuous_parametric_integral_of_continuous
      (μ := G j) (s := Set.Icc (0 : ℝ) 1) ?_ isCompact_Icc)
    have hupd : Continuous (fun p : Set.Icc (0 : ℝ) 1 × ℝ ↦ recordUpdate p.1.1 p.2) := by
      simp only [recordUpdate_def]
      fun_prop
    exact ((continuous_extendPDMPObs f j).comp hupd).sub
      ((continuous_extendPDMPObs f ν).comp continuous_subtype_val.fst')
  refine continuous_const.mul (Finset.induction_on Finset.univ
    continuous_const fun j s hjs ih ↦ ?_)
  simp only [Finset.sum_insert hjs]
  exact (hterm j).add ih

/-- Bounded linear generator operator `\mathcal{U} : PDMPObs K →L[ℝ] PDMPObs K` on continuous
observables over `[0, 1] × K` (Equation `\label{eq.1.3}`). -/
noncomputable def pdmpGeneratorCLM {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i)) :
    PDMPObs K →L[ℝ] PDMPObs K :=
  LinearMap.mkContinuous
    { toFun := fun f ν ↦
        ⟨fun r ↦ pdmpGenerator lam Q G (extendPDMPObs f) r.1 ν,
          continuous_pdmpGenerator_apply lam Q G f ν⟩
      map_add' := fun f g ↦ by
        ext ν r
        simp only [Pi.add_apply, ContinuousMap.coe_mk, ContinuousMap.add_apply,
          pdmpGenerator_apply]
        have hint (j : K) :
            (∫ ρ in Set.Icc (0 : ℝ) 1,
              (extendPDMPObs (f + g) (recordUpdate r.1 ρ) j -
                extendPDMPObs (f + g) r.1 ν) ∂(G j)) =
            (∫ ρ in Set.Icc (0 : ℝ) 1,
              (extendPDMPObs f (recordUpdate r.1 ρ) j - extendPDMPObs f r.1 ν) ∂(G j)) +
            (∫ ρ in Set.Icc (0 : ℝ) 1,
              (extendPDMPObs g (recordUpdate r.1 ρ) j - extendPDMPObs g r.1 ν) ∂(G j)) := by
          rw [← integral_add (integrableOn_pdmpGenerator_diff (G j) f r.1 j ν)
            (integrableOn_pdmpGenerator_diff (G j) g r.1 j ν)]
          refine setIntegral_congr_fun measurableSet_Icc fun ρ _ ↦ ?_
          simp only [extendPDMPObs_add]
          ring
        simp_rw [hint, mul_add, Finset.sum_add_distrib, mul_add]
      map_smul' := fun c f ↦ by
        ext ν r
        simp only [Pi.smul_apply, ContinuousMap.coe_mk, RingHom.id_apply,
          ContinuousMap.smul_apply, smul_eq_mul, pdmpGenerator_apply]
        have hint (j : K) :
            (∫ ρ in Set.Icc (0 : ℝ) 1,
              (extendPDMPObs (c • f) (recordUpdate r.1 ρ) j -
                extendPDMPObs (c • f) r.1 ν) ∂(G j)) =
            c * ∫ ρ in Set.Icc (0 : ℝ) 1,
              (extendPDMPObs f (recordUpdate r.1 ρ) j - extendPDMPObs f r.1 ν) ∂(G j) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Icc fun ρ _ ↦ ?_
          simp only [extendPDMPObs_smul]
          ring
        simp_rw [hint, mul_left_comm, ← Finset.mul_sum, mul_left_comm] }
    (2 * Finset.univ.sup' Finset.univ_nonempty lam)
    fun f ↦ by
      have hbound_nonneg : 0 ≤ (2 * Finset.univ.sup' Finset.univ_nonempty lam) * ‖f‖ :=
        mul_nonneg (mul_nonneg (by norm_num)
          (Finset.le_sup'_of_le lam (Finset.mem_univ (Classical.arbitrary K))
            (hlam (Classical.arbitrary K)))) (norm_nonneg f)
      rw [pi_norm_le_iff_of_nonneg hbound_nonneg]
      intro ν
      rw [ContinuousMap.norm_le _ hbound_nonneg]
      intro r
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk, Real.norm_eq_abs]
      have hint_le (j : K) :
          |∫ ρ in Set.Icc (0 : ℝ) 1,
            (extendPDMPObs f (recordUpdate r.1 ρ) j - extendPDMPObs f r.1 ν) ∂(G j)| ≤
          2 * ‖f‖ := by
        refine (norm_integral_le_integral_norm
          (fun ρ ↦ extendPDMPObs f (recordUpdate r.1 ρ) j - extendPDMPObs f r.1 ν)).trans ?_
        have hconst : (∫ _ in Set.Icc (0 : ℝ) 1, (2 * ‖f‖ : ℝ) ∂(G j)) ≤ 2 * ‖f‖ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
          have hm : (G j).real (Set.Icc (0 : ℝ) 1) ≤ 1 := by
            rw [Measure.real_def]
            have hle : G j (Set.Icc (0 : ℝ) 1) ≤ 1 :=
              (measure_mono (Set.subset_univ _)).trans_eq measure_univ
            exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
          exact mul_le_of_le_one_right (mul_nonneg (by norm_num) (norm_nonneg f)) hm
        refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          integrableOn_const ?_).trans hconst
        refine (ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun ρ hρ ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs, extendPDMPObs_of_mem f (recordUpdate_mem_Icc r.2 hρ),
          extendPDMPObs_of_mem f r.2]
        calc |f j ⟨recordUpdate r.1 ρ, recordUpdate_mem_Icc r.2 hρ⟩ - f ν r|
            ≤ |f j ⟨recordUpdate r.1 ρ, recordUpdate_mem_Icc r.2 hρ⟩| + |f ν r| :=
              abs_sub _ _
          _ ≤ ‖f j‖ + ‖f ν‖ :=
              add_le_add (ContinuousMap.norm_coe_le_norm (f j) _)
                (ContinuousMap.norm_coe_le_norm (f ν) _)
          _ ≤ ‖f‖ + ‖f‖ := add_le_add (norm_le_pi_norm f j) (norm_le_pi_norm f ν)
          _ = 2 * ‖f‖ := by ring
      calc |pdmpGenerator lam Q G (extendPDMPObs f) r.1 ν|
          = lam ν * |∑ j : K, Q ν j *
              ∫ ρ in Set.Icc (0 : ℝ) 1,
                (extendPDMPObs f (recordUpdate r.1 ρ) j - extendPDMPObs f r.1 ν) ∂(G j)| := by
              rw [pdmpGenerator_apply, abs_mul, abs_of_nonneg (hlam ν)]
        _ ≤ lam ν * ∑ j : K, Q ν j * (2 * ‖f‖) := by
              refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun j _ ↦ ?_)) (hlam ν)
              rw [abs_mul, abs_of_nonneg (Matrix.nonneg_of_mem_rowStochastic hQ)]
              exact mul_le_mul_of_nonneg_left (hint_le j)
                (Matrix.nonneg_of_mem_rowStochastic hQ)
        _ = lam ν * (2 * ‖f‖) := by
              rw [← Finset.sum_mul, Matrix.sum_row_of_mem_rowStochastic hQ ν, one_mul]
        _ ≤ (2 * Finset.univ.sup' Finset.univ_nonempty lam) * ‖f‖ := by
              have hle : lam ν ≤ Finset.univ.sup' Finset.univ_nonempty lam :=
                Finset.le_sup' lam (Finset.mem_univ ν)
              nlinarith [norm_nonneg f]

/-- Pointwise evaluation of `pdmpGeneratorCLM`. -/
@[simp, grind =]
theorem pdmpGeneratorCLM_apply {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (f : PDMPObs K) (ν : K) (r : Set.Icc (0 : ℝ) 1) :
    pdmpGeneratorCLM lam hlam Q hQ G hG f ν r =
      pdmpGenerator lam Q G (extendPDMPObs f) r.1 ν := rfl

/-- Operator-exponential **Markov semigroup** `\mathcal{P}_t = \exp(t \mathcal{U})` on
`PDMPObs K` (Equation `\label{eq.1.4}`). -/
noncomputable def pdmpSemigroupCLM {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (t : ℝ) : PDMPObs K →L[ℝ] PDMPObs K :=
  NormedSpace.exp (t • pdmpGeneratorCLM lam hlam Q hQ G hG)

/-- Definitional unfolding of `pdmpSemigroupCLM`. -/
theorem pdmpSemigroupCLM_def {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (t : ℝ) :
    pdmpSemigroupCLM lam hlam Q hQ G hG t =
      NormedSpace.exp (t • pdmpGeneratorCLM lam hlam Q hQ G hG) := rfl

/-- At `t = 0`, `\mathcal{P}_0 = \mathrm{id}` (`z(0, r, \nu) = f(r, \nu)` in `\label{eq.1.4}`). -/
@[simp]
theorem pdmpSemigroupCLM_zero {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i)) :
    pdmpSemigroupCLM lam hlam Q hQ G hG 0 = ContinuousLinearMap.id ℝ (PDMPObs K) := by
  rw [pdmpSemigroupCLM_def, zero_smul, NormedSpace.exp_zero]
  rfl

/-- Semigroup property `\mathcal{P}_{s + t} = \mathcal{P}_s \circ \mathcal{P}_t`. -/
theorem pdmpSemigroupCLM_add {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i)) (s t : ℝ) :
    pdmpSemigroupCLM lam hlam Q hQ G hG (s + t) =
      (pdmpSemigroupCLM lam hlam Q hQ G hG s).comp
        (pdmpSemigroupCLM lam hlam Q hQ G hG t) := by
  let U := pdmpGeneratorCLM lam hlam Q hQ G hG
  have hball (c : ℝ) : c • U ∈ Metric.eball (0 : PDMPObs K →L[ℝ] PDMPObs K)
      (NormedSpace.expSeries ℝ (PDMPObs K →L[ℝ] PDMPObs K)).radius :=
    (NormedSpace.expSeries_radius_eq_top ℝ (PDMPObs K →L[ℝ] PDMPObs K)).symm ▸ edist_lt_top _ _
  rw [pdmpSemigroupCLM_def, pdmpSemigroupCLM_def, pdmpSemigroupCLM_def, add_smul,
    NormedSpace.exp_add_of_commute_of_mem_ball (((Commute.refl U).smul_left s).smul_right t)
      (hball s) (hball t)]
  rfl

/-- **Kolmogorov transport PDE**: for `f : PDMPObs K`, the curve
`z(t) = \mathcal{P}_t f` is differentiable in `t` and satisfies `\partial_t z(t) = \mathcal{U} z(t)`
with `z(0) = f`. -/
theorem hasDerivAt_pdmpSemigroupCLM {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (f : PDMPObs K) (t : ℝ) :
    HasDerivAt (fun u ↦ pdmpSemigroupCLM lam hlam Q hQ G hG u f)
      (pdmpGeneratorCLM lam hlam Q hQ G hG (pdmpSemigroupCLM lam hlam Q hQ G hG t f)) t := by
  have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ)
    (pdmpGeneratorCLM lam hlam Q hQ G hG) t).clm_apply (hasDerivAt_const t f)
  simpa [pdmpSemigroupCLM_def] using h

/-- Pointwise form of the Kolmogorov transport PDE: for
`(r, \nu) ∈ [0, 1] × K`, `z(t, r, \nu) = (\mathcal{P}_t f)(r, \nu)` satisfies
`\partial_t z(t, r, \nu) = \mathcal{U} z(t, \cdot, \cdot)(r, \nu)` and
`z(0, r, \nu) = f(r, \nu)`. -/
theorem hasDerivAt_pdmpSemigroupCLM_apply {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (f : PDMPObs K) (ν : K) (r : Set.Icc (0 : ℝ) 1) (t : ℝ) :
    HasDerivAt (fun u ↦ pdmpSemigroupCLM lam hlam Q hQ G hG u f ν r)
      (pdmpGenerator lam Q G (extendPDMPObs (pdmpSemigroupCLM lam hlam Q hQ G hG t f)) r.1 ν)
      t := by
  let eval : PDMPObs K →L[ℝ] ℝ :=
    (ContinuousMap.evalCLM ℝ r).comp (ContinuousLinearMap.proj ν)
  have h := eval.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pdmpSemigroupCLM lam hlam Q hQ G hG f t)
  convert h using 1 <;> rfl

/-- Uniqueness of solutions to the Cauchy problem `\partial_t z = \mathcal{U} z`, `z(0) = f`
in `PDMPObs K` (Equation `\label{eq.1.4}`). -/
theorem pdmpSemigroupCLM_unique {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (f : PDMPObs K) (z : ℝ → PDMPObs K) (hz0 : z 0 = f)
    (hzderiv : ∀ t, HasDerivAt z (pdmpGeneratorCLM lam hlam Q hQ G hG (z t)) t)
    (t : ℝ) :
    z t = pdmpSemigroupCLM lam hlam Q hQ G hG t f := by
  let U := pdmpGeneratorCLM lam hlam Q hQ G hG
  let P := pdmpSemigroupCLM lam hlam Q hQ G hG
  let w : ℝ → PDMPObs K := fun s ↦ P (t - s) (z s)
  have hw_deriv : ∀ s : ℝ, HasDerivAt w 0 s := by
    intro s
    have hP : HasDerivAt (fun u ↦ P (t - u)) (-(P (t - s) * U)) s := by
      have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) U (t - s)).scomp s
        ((hasDerivAt_const s t).sub (hasDerivAt_id s))
      convert h1 using 1
      · rfl
      · simp [P, U, pdmpSemigroupCLM_def]
    have hcomp := hP.clm_apply (hzderiv s)
    convert hcomp using 1
    ext ν r
    change 0 = -(P (t - s) (U (z s)) ν r) + P (t - s) (U (z s)) ν r
    ring
  have hw_const : w t = w 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hw_deriv s).differentiableAt)
      (fun s ↦ (hw_deriv s).deriv) t 0
  simpa [w, P, hz0, sub_self, sub_zero] using hw_const

/-- Uniqueness of solutions to the Kolmogorov Cauchy problem `z(0) = f`,
`\partial_t z = \mathcal{U} z` on `[0, ∞)` (Equation `\label{eq.1.4}`). -/
theorem pdmpSemigroupCLM_unique_nonneg {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (f : PDMPObs K) (z : ℝ → PDMPObs K)
    (hz0 : z 0 = f)
    (hcont : ContinuousOn z (Set.Ici 0))
    (hderiv : ∀ t > 0, HasDerivAt z (pdmpGeneratorCLM lam hlam Q hQ G hG (z t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    z t = pdmpSemigroupCLM lam hlam Q hQ G hG t f := by
  let U := pdmpGeneratorCLM lam hlam Q hQ G hG
  let P := pdmpSemigroupCLM lam hlam Q hQ G hG
  let w : ℝ → PDMPObs K := fun s ↦ P (t - s) (z s)
  have hP_cont : Continuous P := continuous_iff_continuousAt.mpr fun u ↦
    (hasDerivAt_exp_smul_const' (𝕂 := ℝ) U u).continuousAt
  have hw_cont : ContinuousOn w (Set.Icc 0 t) :=
    (hP_cont.comp (continuous_const.sub continuous_id)).continuousOn.clm_apply
      (hcont.mono Set.Icc_subset_Ici_self)
  have hw_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt w 0 s := by
    intro s hs
    have hball : (t - s) • U ∈ Metric.eball (0 : PDMPObs K →L[ℝ] PDMPObs K)
        (NormedSpace.expSeries ℝ (PDMPObs K →L[ℝ] PDMPObs K)).radius :=
      (NormedSpace.expSeries_radius_eq_top ℝ (PDMPObs K →L[ℝ] PDMPObs K)).symm ▸
        edist_lt_top _ _
    have hP : HasDerivAt (fun u ↦ P (t - u)) (-(P (t - s) * U)) s := by
      have h1 := (hasDerivAt_exp_smul_const_of_mem_ball (𝕂 := ℝ) U (t - s) hball).scomp s
        ((hasDerivAt_const s t).sub (hasDerivAt_id s))
      convert h1 using 1
      · rfl
      · simp [P, U, pdmpSemigroupCLM_def]
    have hcomp := hP.clm_apply (hderiv s hs.1)
    convert hcomp using 1
    ext ν r
    change 0 = -(P (t - s) (U (z s)) ν r) + P (t - s) (U (z s)) ν r
    ring
  ext ν r
  let eval : PDMPObs K →L[ℝ] ℝ :=
    (ContinuousMap.evalCLM ℝ r).comp (ContinuousLinearMap.proj ν)
  have hw_real_cont : ContinuousOn (fun s ↦ w s ν r) (Set.Icc 0 t) :=
    eval.continuous.comp_continuousOn hw_cont
  have hw_real_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt (fun u ↦ w u ν r) 0 s := fun s hs ↦ by
    have h1 : HasDerivAt (fun u ↦ eval (w u)) (eval 0) s :=
      eval.hasFDerivAt.comp_hasDerivAt s (hw_deriv s hs)
    simpa [eval] using h1
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [hz0]
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun s ↦ w s ν r) (fun _ ↦ 0) ht_pos
      hw_real_cont hw_real_deriv
    have hdiff : w t ν r - w 0 ν r = 0 := by
      rw [eq_div_iff (sub_ne_zero.mpr ht_pos.ne')] at hc
      linarith
    have hwt : w t ν r = z t ν r := by simp [w, P, pdmpSemigroupCLM_zero]
    have hw0 : w 0 ν r = P t f ν r := by simp [w, hz0]
    linarith

end GeneratorAndSemigroup

end Papers.arxiv_2503_23221
