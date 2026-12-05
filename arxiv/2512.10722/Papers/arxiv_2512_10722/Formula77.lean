module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Kalai, Tomer Shoham, Carsten Voelkmann,
   "Further Statistical Study of NISQ Experiments", arXiv:2512.10722,
   https://arxiv.org/abs/2512.10722. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2512_10722.Defs

import Mathlib.Analysis.MeanInequalities
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analysis of Formula (77), Estimation Deviations, Patch Circuits, and Colorbar Retrieval

Formalizes Section 2, Section 3.3, Appendix A.2, Appendix B, and Appendix E of Gil Kalai, Tomer
Shoham, and Carsten Voelkmann, *"Further Statistical Study of NISQ Experiments"*
(`arXiv:2512.10722`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Digital Error Model Probability (`main.tex:125, 171, 719`)**: exact equality
   between Formula (77) and the joint no-error probability under `Cslib.Probability.PMF.pi`, plus
   gate-partition identities on `Cslib.Quantum.Circuit n`.
2. **AM-GM Heterogeneity Effect (`main.tex:144, 224–229`, Table 4)**: replacing
   individual component error rates by their arithmetic mean strictly overestimates the survival
   product whenever individual error rates vary across qubits or gates.
3. **Relative Deviation `DEV` under Unbiased Independent Perturbations vs. Systematic Bias
   (`main.tex:162–186, 318`)**: unbiased plug-in expectation of Formula (77),
   exact $\delta \sqrt{n}\, e_{\mathrm{ro}}$ single-class standard deviation on `Measure.pi`,
   three-class `DEV` upper bound, linear drift under systematic bias, and exact tight verification
   of the $n = 53, |\mathcal{G}_1| = 795, |\mathcal{G}_2| = 301$ Sycamore `8.6%` benchmark
   (`0.0858 < DEV < 0.0859`, `main.tex:179`).
4. **Patch Circuits and Refined Discrete-Error Model (`main.tex:235–240, 291–302, 840–845,
   1049–1058`, Tables 6--7)**: multiplicativity of Formula (77) across disjoint patches, exact
   boundary two-gate removal factor `(1 - e₂)^{-a}`, and monotonicity / strict domination of
   Formula (77) over the USTC refined discrete-error model with idle and `P0` preparation errors.
5. **1201-Point RGB Colorbar Interpolation and $L^1$ Nearest-Neighbor Retrieval
   (`main.tex:554–563`, Figure 1 and Tables 3--4)**: strict monotonicity and cardinality `1201` of
   the interpolated error legend and existence of $L^1$-minimal RGB matches.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_10722

open Finset MeasureTheory PaperLib
open Cslib.Quantum
open scoped ENNReal

/-! ### 1. Exact Digital Error Model Probability (`main.tex:125, 171, 719`) -/

private lemma ennreal_toReal_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    (∏ i ∈ s, f i).toReal = ∏ i ∈ s, (f i).toReal := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons, ENNReal.toReal_mul, ih]

/-- **Digital Error Model Theorem (`main.tex:125, 171, 719`)**: under mutually
independent Bernoulli error indicators across `G₁`, `G₂`, and `Q` (`DigitalErrorModel`), the exact
probability that zero component errors occur equals `formula77 M.e₁ M.e₂ M.eQ`. -/
theorem DigitalErrorModel.noError_prob_eq_formula77 {G₁ G₂ Q : Type*}
    [Fintype G₁] [Fintype G₂] [Fintype Q] (M : DigitalErrorModel G₁ G₂ Q) :
    (M.errorDistribution (fun _ ↦ false)).toReal = formula77 M.e₁ M.e₂ M.eQ := by
  rw [M.errorDistribution_apply, formula77_eq, ennreal_toReal_prod]
  simp_rw [toReal_bernoulliBool_false]
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [DigitalErrorModel.componentError_inl_inl, DigitalErrorModel.componentError_inl_inr,
    DigitalErrorModel.componentError_inr]

/-- Single-qubit (`arity = 1`) and two-qubit (`arity = 2`) gate index sets of any quantum circuit
`C : Cslib.Quantum.Circuit n` are disjoint, and cover all gates when `C` consists of 1- and
2-qubit gates (`main.tex:128`). -/
theorem disjoint_oneGateIndices_twoGateIndices_and_card {n : ℕ} (C : Circuit n)
    (h12 : ∀ g ∈ C, g.arity = 1 ∨ g.arity = 2) :
    Disjoint (oneGateIndices C) (twoGateIndices C) ∧
      (oneGateIndices C).card + (twoGateIndices C).card = C.length := by
  have hdisj : Disjoint (oneGateIndices C) (twoGateIndices C) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [mem_oneGateIndices] at hi1
    rw [mem_twoGateIndices] at hi2
    omega
  refine ⟨hdisj, ?_⟩
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion : oneGateIndices C ∪ twoGateIndices C = Finset.univ := by
    ext i
    simp only [Finset.mem_union, mem_oneGateIndices, mem_twoGateIndices, Finset.mem_univ,
      iff_true]
    exact h12 (C.get i) (List.get_mem C i)
  rw [hunion, Finset.card_univ, Fintype.card_fin]

/-- When component error rates on `C : Circuit n` equal class constants `e₁Avg`, `e₂Avg`, and
`eRoAvg`, `circuitFormula77` reduces identically to `formula77Avg`
(`main.tex:144`). -/
theorem circuitFormula77_const_eq_formula77Avg {n : ℕ} (C : Circuit n)
    (e₁Avg e₂Avg eRoAvg : ℝ) :
    circuitFormula77 C
      (fun i ↦ if (C.get i).arity = 1 then e₁Avg else e₂Avg)
      (fun _ ↦ eRoAvg) =
      formula77Avg (oneGateIndices C).card (twoGateIndices C).card n e₁Avg e₂Avg eRoAvg := by
  rw [circuitFormula77_eq, formula77Avg_eq]
  have h1 : (∏ i ∈ oneGateIndices C,
      (1 - (if (C.get i).arity = 1 then e₁Avg else e₂Avg))) =
      (1 - e₁Avg) ^ (oneGateIndices C).card := by
    have hcongr : ∀ i ∈ oneGateIndices C,
        1 - (if (C.get i).arity = 1 then e₁Avg else e₂Avg) = 1 - e₁Avg := by
      intro i hi
      rw [mem_oneGateIndices] at hi
      rw [ite_eq_left_of_eq_true _ _ (eq_true hi)]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
  have h2 : (∏ i ∈ twoGateIndices C,
      (1 - (if (C.get i).arity = 1 then e₁Avg else e₂Avg))) =
      (1 - e₂Avg) ^ (twoGateIndices C).card := by
    have hcongr : ∀ i ∈ twoGateIndices C,
        1 - (if (C.get i).arity = 1 then e₁Avg else e₂Avg) = 1 - e₂Avg := by
      intro i hi
      rw [mem_twoGateIndices] at hi
      have hne : (C.get i).arity ≠ 1 := by omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
  rw [h1, h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### 2. AM-GM Heterogeneity Effect on Survival Products (`main.tex:224–229`, Table 4) -/

/-- **AM-GM Survival Bound (`main.tex:224–229`, Table 4)**: for any nonempty finite family of error
rates `e : ι → ℝ` bounded above by `1` with arithmetic mean `ē = (∑ i, e i) / card ι`, the exact
survival product `∏ i, (1 - e i)` never exceeds the homogeneous approximation `(1 - ē) ^ card ι`. -/
theorem prod_one_sub_le_pow_one_sub_mean {ι : Type*} [Fintype ι] [Nonempty ι]
    (e : ι → ℝ) (he1 : ∀ i, e i ≤ 1) :
    (∏ i : ι, (1 - e i)) ≤
      (1 - (∑ i : ι, e i) / (Fintype.card ι : ℝ)) ^ Fintype.card ι := by
  let N : ℕ := Fintype.card ι
  have hN_pos : 0 < N := Fintype.card_pos
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let w : ι → ℝ := fun _ ↦ 1 / (N : ℝ)
  let z : ι → ℝ := fun i ↦ 1 - e i
  have hw0 : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ w i := fun _ _ ↦ by positivity
  have hw1 : ∑ i : ι, w i = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
    field_simp [hN_real.ne']
  have hz0 : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ z i := fun i _ ↦ sub_nonneg.mpr (he1 i)
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w z hw0 hw1 hz0
  have harith : (∑ i : ι, w i * z i) = 1 - (∑ i : ι, e i) / (N : ℝ) := by
    simp only [w, z, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, N]
    field_simp [hN_real.ne']
  have hgeom_nonneg : 0 ≤ ∏ i : ι, z i ^ w i :=
    Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hz0 i (Finset.mem_univ i)) _
  have hgeom_pow : (∏ i : ι, z i ^ w i) ^ N = ∏ i : ι, z i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_natCast (z i ^ w i) N, ← Real.rpow_mul (hz0 i (Finset.mem_univ i))]
    have hexp : w i * (N : ℝ) = 1 := by
      simp only [w]
      field_simp [hN_real.ne']
    rw [hexp, Real.rpow_one]
  rw [harith] at hamgm
  calc
    (∏ i : ι, (1 - e i)) = (∏ i : ι, z i ^ w i) ^ N := hgeom_pow.symm
    _ ≤ (1 - (∑ i : ι, e i) / (N : ℝ)) ^ N := pow_le_pow_left₀ hgeom_nonneg hamgm N

/-- **Strict AM-GM Heterogeneity Gap (`main.tex:224–229`, Table 4)**: whenever individual error
rates `e : ι → ℝ` bounded above by `1` are not all equal (`∃ j k, e j ≠ e k`), the exact survival
product is strictly smaller than the homogeneous average-error approximation `(1 - ē) ^ card ι`. -/
theorem prod_one_sub_lt_pow_one_sub_mean_of_ne {ι : Type*} [Fintype ι] [Nonempty ι]
    (e : ι → ℝ) (he1 : ∀ i, e i ≤ 1)
    (hne : ∃ j k : ι, e j ≠ e k) :
    (∏ i : ι, (1 - e i)) <
      (1 - (∑ i : ι, e i) / (Fintype.card ι : ℝ)) ^ Fintype.card ι := by
  let N : ℕ := Fintype.card ι
  have hN_pos : 0 < N := Fintype.card_pos
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let w : ι → ℝ := fun _ ↦ 1 / (N : ℝ)
  let z : ι → ℝ := fun i ↦ 1 - e i
  have hw_pos : ∀ i ∈ (Finset.univ : Finset ι), 0 < w i := fun _ _ ↦ by positivity
  have hw0 : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ w i := fun i hi ↦ (hw_pos i hi).le
  have hw1 : ∑ i : ι, w i = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
    field_simp [hN_real.ne']
  have hz0 : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ z i := fun i _ ↦ sub_nonneg.mpr (he1 i)
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w z hw0 hw1 hz0
  have hneq_geom : (∏ i : ι, z i ^ w i) ≠ ∑ i : ι, w i * z i := by
    intro heq
    rw [Real.geom_mean_eq_arith_mean_weighted_iff_of_pos Finset.univ w z hw_pos hw1 hz0] at heq
    rcases hne with ⟨j, k, hjk⟩
    have hzjk := heq j (Finset.mem_univ j) k (Finset.mem_univ k)
    apply hjk
    dsimp only [z] at hzjk
    linarith
  have hlt_geom : (∏ i : ι, z i ^ w i) < ∑ i : ι, w i * z i :=
    lt_of_le_of_ne hamgm hneq_geom
  have harith : (∑ i : ι, w i * z i) = 1 - (∑ i : ι, e i) / (N : ℝ) := by
    simp only [w, z, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, N]
    field_simp [hN_real.ne']
  have hgeom_nonneg : 0 ≤ ∏ i : ι, z i ^ w i :=
    Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hz0 i (Finset.mem_univ i)) _
  have hgeom_pow : (∏ i : ι, z i ^ w i) ^ N = ∏ i : ι, z i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_natCast (z i ^ w i) N, ← Real.rpow_mul (hz0 i (Finset.mem_univ i))]
    have hexp : w i * (N : ℝ) = 1 := by
      simp only [w]
      field_simp [hN_real.ne']
    rw [hexp, Real.rpow_one]
  rw [harith] at hlt_geom
  calc
    (∏ i : ι, (1 - e i)) = (∏ i : ι, z i ^ w i) ^ N := hgeom_pow.symm
    _ < (1 - (∑ i : ι, e i) / (N : ℝ)) ^ N :=
      pow_lt_pow_left₀ hlt_geom hgeom_nonneg hN_pos.ne'

/-- **Formula (77) vs. Arithmetic-Mean Approximation (`main.tex:144, 224–229`)**:
for any digital error model `M : DigitalErrorModel G₁ G₂ Q` on nonempty component sets,
`formula77 M.e₁ M.e₂ M.eQ` is bounded above by `formula77Avg` evaluated at the componentwise
arithmetic means. -/
theorem DigitalErrorModel.formula77_le_formula77Avg_means {G₁ G₂ Q : Type*}
    [Fintype G₁] [Fintype G₂] [Fintype Q] [Nonempty G₁] [Nonempty G₂] [Nonempty Q]
    (M : DigitalErrorModel G₁ G₂ Q) :
    formula77 M.e₁ M.e₂ M.eQ ≤
      formula77Avg (Fintype.card G₁) (Fintype.card G₂) (Fintype.card Q)
        ((∑ g : G₁, M.e₁ g) / (Fintype.card G₁ : ℝ))
        ((∑ g : G₂, M.e₂ g) / (Fintype.card G₂ : ℝ))
        ((∑ q : Q, M.eQ q) / (Fintype.card Q : ℝ)) := by
  rw [formula77_eq, formula77Avg_eq]
  have h1 := prod_one_sub_le_pow_one_sub_mean M.e₁ M.e₁_le_one
  have h2 := prod_one_sub_le_pow_one_sub_mean M.e₂ M.e₂_le_one
  have hQ := prod_one_sub_le_pow_one_sub_mean M.eQ M.eQ_le_one
  have hp1 : 0 ≤ ∏ g : G₁, (1 - M.e₁ g) :=
    Finset.prod_nonneg fun g _ ↦ sub_nonneg.mpr (M.e₁_le_one g)
  have hp2 : 0 ≤ ∏ g : G₂, (1 - M.e₂ g) :=
    Finset.prod_nonneg fun g _ ↦ sub_nonneg.mpr (M.e₂_le_one g)
  have hpQ : 0 ≤ ∏ q : Q, (1 - M.eQ q) :=
    Finset.prod_nonneg fun q _ ↦ sub_nonneg.mpr (M.eQ_le_one q)
  have hpow2 : 0 ≤ (1 - (∑ g : G₂, M.e₂ g) / (Fintype.card G₂ : ℝ)) ^ Fintype.card G₂ :=
    le_trans hp2 h2
  have hpow12 : 0 ≤
      (1 - (∑ g : G₁, M.e₁ g) / (Fintype.card G₁ : ℝ)) ^ Fintype.card G₁ *
        (1 - (∑ g : G₂, M.e₂ g) / (Fintype.card G₂ : ℝ)) ^ Fintype.card G₂ :=
    mul_nonneg (le_trans hp1 h1) hpow2
  exact mul_le_mul (mul_le_mul h1 h2 hp2 (le_trans hp1 h1)) hQ hpQ hpow12

/-! ### 3. Relative Deviation `DEV`, Unbiased Plug-In, and Systematic Bias (`main.tex:162–186`) -/

/-- **Unbiasedness of Plug-In Formula (77) under Independent Unbiased Error Estimators
(`main.tex:168–171`)**: if component error estimators `ẽ` on `(Ω, P)` are mutually independent,
integrable, and unbiased (`𝔼[ẽ_c] = e_c`), then the expectation of the plug-in Formula (77)
product equals the true Formula (77) value. -/
theorem unbiased_independent_formula77_expectation {G₁ G₂ Q Ω : Type*}
    [Fintype G₁] [Fintype G₂] [Fintype Q] [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (M : DigitalErrorModel G₁ G₂ Q)
    (eEst : ((G₁ ⊕ G₂) ⊕ Q) → Ω → ℝ)
    (hIndep : ProbabilityTheory.iIndepFun eEst P)
    (hInt : ∀ c, Integrable (eEst c) P)
    (hUnbiased : ∀ c, (∫ ω, eEst c ω ∂P) = M.componentError c) :
    (∫ ω, formula77
        (fun g₁ ↦ eEst (Sum.inl (Sum.inl g₁)) ω)
        (fun g₂ ↦ eEst (Sum.inl (Sum.inr g₂)) ω)
        (fun q ↦ eEst (Sum.inr q) ω) ∂P) =
      formula77 M.e₁ M.e₂ M.eQ := by
  let surv : ((G₁ ⊕ G₂) ⊕ Q) → Ω → ℝ := fun c ω ↦ 1 - eEst c ω
  have hIndepSurv : ProbabilityTheory.iIndepFun surv P :=
    hIndep.comp (fun _ ↦ fun x : ℝ ↦ 1 - x) (fun _ ↦ measurable_const.sub measurable_id)
  have hMeasSurv : ∀ c, AEStronglyMeasurable (surv c) P :=
    fun c ↦ ((integrable_const (1 : ℝ)).sub (hInt c)).aestronglyMeasurable
  have hfun : (fun ω ↦ formula77
      (fun g₁ ↦ eEst (Sum.inl (Sum.inl g₁)) ω)
      (fun g₂ ↦ eEst (Sum.inl (Sum.inr g₂)) ω)
      (fun q ↦ eEst (Sum.inr q) ω)) = fun ω ↦ ∏ c : (G₁ ⊕ G₂) ⊕ Q, surv c ω := by
    funext ω
    rw [formula77_eq, Fintype.prod_sum_type, Fintype.prod_sum_type]
  rw [hfun]
  have hprod := hIndepSurv.integral_prod_eq_prod_integral hMeasSurv
  change (∫ ω, (∏ c : (G₁ ⊕ G₂) ⊕ Q, surv c) ω ∂P) = _ at hprod
  have happly : (fun ω ↦ ∏ c : (G₁ ⊕ G₂) ⊕ Q, surv c ω) =
      ∏ c : (G₁ ⊕ G₂) ⊕ Q, surv c := by
    funext ω
    simp [Finset.prod_apply]
  rw [happly, hprod]
  have heach : ∀ c : (G₁ ⊕ G₂) ⊕ Q, (∫ ω, surv c ω ∂P) = 1 - M.componentError c := by
    intro c
    dsimp only [surv]
    rw [integral_sub (integrable_const (1 : ℝ)) (hInt c), integral_const, probReal_univ,
      one_smul, hUnbiased c]
  simp_rw [heach]
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, formula77_eq]
  simp only [DigitalErrorModel.componentError_inl_inl, DigitalErrorModel.componentError_inl_inr,
    DigitalErrorModel.componentError_inr]

/-- **Single-Class $\sqrt{n}$ Standard Deviation Law (`main.tex:181–183`)**: for `n` independent
qubit error-estimation perturbations `η_q` on product space `Measure.pi μ`, each having standard
deviation `δ * eRo` (`Var[η_q] = (δ * eRo)^2` with `0 ≤ δ`, `0 ≤ eRo`), the standard deviation of
the cumulative error `∑ q, η_q` equals `δ * √n * eRo` (`0.2 * √n * 0.038`). -/
theorem qubit_estimation_error_std_eq {n : ℕ} {Ω : Fin n → Type*}
    [∀ q, MeasurableSpace (Ω q)] (μ : ∀ q, Measure (Ω q)) [∀ q, IsProbabilityMeasure (μ q)]
    (η : ∀ q, Ω q → ℝ) (hL2 : ∀ q, MemLp (η q) 2 (μ q))
    {δ eRo : ℝ} (hδ : 0 ≤ δ) (heRo : 0 ≤ eRo)
    (hVar : ∀ q, ProbabilityTheory.variance (η q) (μ q) = (δ * eRo) ^ 2) :
    Real.sqrt (ProbabilityTheory.variance (∑ q : Fin n, fun ω ↦ η q (ω q)) (Measure.pi μ)) =
      δ * Real.sqrt n * eRo := by
  rw [ProbabilityTheory.variance_sum_pi hL2]
  simp_rw [hVar]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hrew : (n : ℝ) * (δ * eRo) ^ 2 = (δ * Real.sqrt n * eRo) ^ 2 := by
    calc
      (n : ℝ) * (δ * eRo) ^ 2 = (Real.sqrt n) ^ 2 * (δ * eRo) ^ 2 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg n)]
      _ = (δ * Real.sqrt n * eRo) ^ 2 := by ring
  rw [hrew, Real.sqrt_sq (by positivity)]

/-- **Three-Class `DEV` Standard-Deviation Bound (`main.tex:176–178`)**: across `n`
qubits, `cardG₁` single-qubit gates, and `cardG₂` two-qubit gates with mutually independent
estimation perturbations `η` satisfying classwise variance bounds `(δ * eRo)^2`, `(δ * e₁)^2`, and
`(δ * e₂)^2`, the total additive estimation standard deviation is bounded above by
`relativeDeviationBound δ eRo e₁ e₂ n cardG₁ cardG₂` (`DEV`). -/
theorem total_estimation_error_std_le_dev {n cardG₁ cardG₂ : ℕ}
    {Ω : ((Fin n ⊕ Fin cardG₁) ⊕ Fin cardG₂) → Type*}
    [∀ c, MeasurableSpace (Ω c)] (μ : ∀ c, Measure (Ω c)) [∀ c, IsProbabilityMeasure (μ c)]
    (η : ∀ c, Ω c → ℝ) (hL2 : ∀ c, MemLp (η c) 2 (μ c))
    {δ eRo e₁ e₂ : ℝ} (hδ : 0 ≤ δ) (heRo : 0 ≤ eRo) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂)
    (hVarQ : ∀ q : Fin n,
      ProbabilityTheory.variance (η (Sum.inl (Sum.inl q))) (μ _) ≤ (δ * eRo) ^ 2)
    (hVarG₁ : ∀ g : Fin cardG₁,
      ProbabilityTheory.variance (η (Sum.inl (Sum.inr g))) (μ _) ≤ (δ * e₁) ^ 2)
    (hVarG₂ : ∀ g : Fin cardG₂,
      ProbabilityTheory.variance (η (Sum.inr g)) (μ _) ≤ (δ * e₂) ^ 2) :
    Real.sqrt (ProbabilityTheory.variance
        (∑ c : (Fin n ⊕ Fin cardG₁) ⊕ Fin cardG₂, fun ω ↦ η c (ω c)) (Measure.pi μ)) ≤
      relativeDeviationBound δ eRo e₁ e₂ n cardG₁ cardG₂ := by
  rw [ProbabilityTheory.variance_sum_pi hL2, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hQ : (∑ q : Fin n, ProbabilityTheory.variance (η (Sum.inl (Sum.inl q))) (μ _)) ≤
      (n : ℝ) * (δ * eRo) ^ 2 := by
    calc
      _ ≤ ∑ _ : Fin n, (δ * eRo) ^ 2 := Finset.sum_le_sum fun q _ ↦ hVarQ q
      _ = (n : ℝ) * (δ * eRo) ^ 2 := by simp [nsmul_eq_mul]
  have hG₁ : (∑ g : Fin cardG₁, ProbabilityTheory.variance (η (Sum.inl (Sum.inr g))) (μ _)) ≤
      (cardG₁ : ℝ) * (δ * e₁) ^ 2 := by
    calc
      _ ≤ ∑ _ : Fin cardG₁, (δ * e₁) ^ 2 := Finset.sum_le_sum fun g _ ↦ hVarG₁ g
      _ = (cardG₁ : ℝ) * (δ * e₁) ^ 2 := by simp [nsmul_eq_mul]
  have hG₂ : (∑ g : Fin cardG₂, ProbabilityTheory.variance (η (Sum.inr g)) (μ _)) ≤
      (cardG₂ : ℝ) * (δ * e₂) ^ 2 := by
    calc
      _ ≤ ∑ _ : Fin cardG₂, (δ * e₂) ^ 2 := Finset.sum_le_sum fun g _ ↦ hVarG₂ g
      _ = (cardG₂ : ℝ) * (δ * e₂) ^ 2 := by simp [nsmul_eq_mul]
  have hdev_nn : 0 ≤ relativeDeviationBound δ eRo e₁ e₂ n cardG₁ cardG₂ := by
    rw [relativeDeviationBound_eq]
    positivity
  rw [Real.sqrt_le_iff]
  refine ⟨hdev_nn, ?_⟩
  have hsq_ge :
      (n : ℝ) * (δ * eRo) ^ 2 + (cardG₁ : ℝ) * (δ * e₁) ^ 2 + (cardG₂ : ℝ) * (δ * e₂) ^ 2 ≤
        relativeDeviationBound δ eRo e₁ e₂ n cardG₁ cardG₂ ^ 2 := by
    rw [relativeDeviationBound_eq]
    have hn : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    have hg1 : (Real.sqrt cardG₁) ^ 2 = (cardG₁ : ℝ) := Real.sq_sqrt (Nat.cast_nonneg cardG₁)
    have hg2 : (Real.sqrt cardG₂) ^ 2 = (cardG₂ : ℝ) := Real.sq_sqrt (Nat.cast_nonneg cardG₂)
    have hc1 : 0 ≤ Real.sqrt n * eRo * (Real.sqrt cardG₁ * e₁) := by positivity
    have hc2 : 0 ≤ Real.sqrt n * eRo * (Real.sqrt cardG₂ * e₂) := by positivity
    have hc3 : 0 ≤ Real.sqrt cardG₁ * e₁ * (Real.sqrt cardG₂ * e₂) := by positivity
    have hδ2 : 0 ≤ δ ^ 2 := sq_nonneg δ
    have hexpand :
        (δ * (Real.sqrt n * eRo + Real.sqrt cardG₁ * e₁ + Real.sqrt cardG₂ * e₂)) ^ 2 -
          ((Real.sqrt n) ^ 2 * (δ * eRo) ^ 2 + (Real.sqrt cardG₁) ^ 2 * (δ * e₁) ^ 2 +
            (Real.sqrt cardG₂) ^ 2 * (δ * e₂) ^ 2) =
        2 * δ ^ 2 * (Real.sqrt n * eRo * (Real.sqrt cardG₁ * e₁) +
          Real.sqrt n * eRo * (Real.sqrt cardG₂ * e₂) +
          Real.sqrt cardG₁ * e₁ * (Real.sqrt cardG₂ * e₂)) := by ring
    rw [hn, hg1, hg2] at hexpand
    nlinarith
  linarith

/-- **Systematic Bias Linear Drift (`main.tex:169, 181, 318`)**: if component error estimations
exhibit a systematic bias `β > 0` (`eEst q - eTrue q ≥ β`), the cumulative error grows at least
linearly as `n * β` and strictly exceeds `C * √n` for every `n` with `(C / β)^2 < n`. -/
theorem systematic_bias_linear_growth {n : ℕ} (eTrue eEst : Fin n → ℝ)
    {β C : ℝ} (hβ : 0 < β) (hC : 0 ≤ C) (hbias : ∀ q : Fin n, β ≤ eEst q - eTrue q)
    (hn : (C / β) ^ 2 < (n : ℝ)) :
    C * Real.sqrt n < ∑ q : Fin n, (eEst q - eTrue q) := by
  have hsum : (n : ℝ) * β ≤ ∑ q : Fin n, (eEst q - eTrue q) := by
    calc
      (n : ℝ) * β = ∑ _ : Fin n, β := by simp [nsmul_eq_mul]
      _ ≤ ∑ q : Fin n, (eEst q - eTrue q) := Finset.sum_le_sum fun q _ ↦ hbias q
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt (sq_nonneg _) hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hlt_sqrt : C / β < Real.sqrt n := by
    rw [Real.lt_sqrt (div_nonneg hC hβ.le)]
    exact hn
  have hmul : C < Real.sqrt n * β := (div_lt_iff₀ hβ).mp hlt_sqrt
  have hprod : C * Real.sqrt n < (Real.sqrt n * β) * Real.sqrt n :=
    mul_lt_mul_of_pos_right hmul hsqrt_pos
  have hsq : (Real.sqrt n * β) * Real.sqrt n = (n : ℝ) * β := by
    calc
      (Real.sqrt n * β) * Real.sqrt n = (Real.sqrt n) ^ 2 * β := by ring
      _ = (n : ℝ) * β := by rw [Real.sq_sqrt hn_pos.le]
  linarith

/-- **Sycamore `n = 53, m = 14` Benchmark Verification (`main.tex:179`)**: for `n = 53`,
`|G₁| = 795`, and `|G₂| = 301`, `sycamoreRelativeDeviation 53 795 301` lies strictly in
`(0.0858, 0.0859)`, confirming `"Formula (4) yields roughly 8.6%"`. -/
theorem sycamoreRelativeDeviation_53_795_301_bounds :
    0.0858 < sycamoreRelativeDeviation 53 795 301 ∧
      sycamoreRelativeDeviation 53 795 301 < 0.0859 := by
  have h53_lo : (7.280 : ℝ) < Real.sqrt (53 : ℕ) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h53_hi : Real.sqrt (53 : ℕ) < 7.2802 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h795_lo : (28.195 : ℝ) < Real.sqrt (795 : ℕ) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h795_hi : Real.sqrt (795 : ℕ) < 28.196 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h301_lo : (17.349 : ℝ) < Real.sqrt (301 : ℕ) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h301_hi : Real.sqrt (301 : ℕ) < 17.350 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  change 0.0858 < relativeDeviationBound 0.2 0.038 0.0016 0.0062 53 795 301 ∧
    relativeDeviationBound 0.2 0.038 0.0016 0.0062 53 795 301 < 0.0859
  rw [relativeDeviationBound_eq]
  constructor <;> linarith

/-! ### 4. Patch Circuits and Refined Discrete-Error Model (`main.tex:235–240, 291–302, 840–845`) -/

/-- **Multiplicativity of Formula (77) on Disjoint Patch Circuits (`main.tex:236, 842`, Table 6)**:
when qubits and gates decompose into two disjoint patches `(G₁L, G₂L, QL)` and `(G₁R, G₂R, QR)`
with no cross-patch gates, Formula (77) for the combined circuit equals the product of Formula (77)
for the two individual patches. -/
theorem formula77_disjoint_patches_mul {G₁L G₁R G₂L G₂R QL QR : Type*}
    [Fintype G₁L] [Fintype G₁R] [Fintype G₂L] [Fintype G₂R] [Fintype QL] [Fintype QR]
    (e₁L : G₁L → ℝ) (e₁R : G₁R → ℝ) (e₂L : G₂L → ℝ) (e₂R : G₂R → ℝ)
    (eQL : QL → ℝ) (eQR : QR → ℝ) :
    formula77 (Sum.elim e₁L e₁R) (Sum.elim e₂L e₂R) (Sum.elim eQL eQR) =
      formula77 e₁L e₂L eQL * formula77 e₁R e₂R eQR := by
  simp only [formula77_eq]
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring

/-- **Patch-Circuit Boundary Two-Gate Removal Adjustment (`main.tex:842–844`, Table 6 caption)**:
removing a subset `R : Finset G₂` of `a = R.card` boundary two-qubit gates whose error rates equal
`e₂Avg < 1` multiplies the full-circuit Formula (77) prediction by `(1 - e₂Avg)^{-a}`. -/
theorem patchAdjustedPrediction_eq_remove_twoGates {G₁ G₂ Q : Type*}
    [Fintype G₁] [Fintype G₂] [Fintype Q] [DecidableEq G₂]
    (e₁ : G₁ → ℝ) (e₂ : G₂ → ℝ) (eQ : Q → ℝ)
    (R : Finset G₂) {e₂Avg : ℝ} (he₂ : e₂Avg < 1) (hR : ∀ g ∈ R, e₂ g = e₂Avg) :
    (∏ g : G₁, (1 - e₁ g)) * (∏ g ∈ Finset.univ \ R, (1 - e₂ g)) * (∏ q : Q, (1 - eQ q)) =
      patchAdjustedPrediction e₂Avg R.card (formula77 e₁ e₂ eQ) := by
  rw [patchAdjustedPrediction_eq, formula77_eq]
  have h1 : 1 - e₂Avg ≠ 0 := by linarith
  have hsplit : (∏ g : G₂, (1 - e₂ g)) =
      (∏ g ∈ Finset.univ \ R, (1 - e₂ g)) * (∏ g ∈ R, (1 - e₂ g)) := by
    rw [Finset.prod_sdiff (Finset.subset_univ R)]
  have hRprod : (∏ g ∈ R, (1 - e₂ g)) = (1 - e₂Avg) ^ R.card := by
    have hcongr : ∀ g ∈ R, 1 - e₂ g = 1 - e₂Avg := fun g hg ↦ by rw [hR g hg]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
  rw [hsplit, hRprod, zpow_neg, zpow_natCast]
  have hpow_ne : (1 - e₂Avg) ^ R.card ≠ 0 := pow_ne_zero R.card h1
  field_simp [hpow_ne]

private lemma finset_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    (∏ i ∈ s, f i) ≤ 1 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    rw [Finset.prod_cons]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_cons_self a t)
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_cons_self a t)
    have ht1 : (∏ i ∈ t, f i) ≤ 1 :=
      ih (fun i hi ↦ h0 i (Finset.mem_cons.mpr (Or.inr hi)))
        (fun i hi ↦ h1 i (Finset.mem_cons.mpr (Or.inr hi)))
    calc
      f a * (∏ i ∈ t, f i) ≤ f a * 1 := mul_le_mul_of_nonneg_left ht1 ha0
      _ = f a := mul_one _
      _ ≤ 1 := ha1

/-- **Refined Discrete-Error Model Overestimation by Formula (77) (`main.tex:291–302, 1049–1058`,
Table 7)**: whenever idle-gate and `P0` state-preparation error rates lie in `[0, 1]` and
`0 ≤ formula77`, `refinedDiscreteFidelity ≤ formula77`, with strict inequality `<` whenever
`0 < formula77`, all idle and preparation error rates are `≤ 1`, and at least one idle or
preparation error rate is strictly positive. -/
theorem refinedDiscreteFidelity_le_and_lt_formula77 {G₁ G₂ GIdle Q : Type*}
    [Fintype G₁] [Fintype G₂] [Fintype GIdle] [Fintype Q]
    (e₁ : G₁ → ℝ) (e₂ : G₂ → ℝ) (eQ : Q → ℝ)
    (eIdle : GIdle → ℝ) (ePrep : Q → ℝ)
    (h77_nn : 0 ≤ formula77 e₁ e₂ eQ)
    (hIdle0 : ∀ g, 0 ≤ eIdle g) (hIdle1 : ∀ g, eIdle g ≤ 1)
    (hPrep0 : ∀ q, 0 ≤ ePrep q) (hPrep1 : ∀ q, ePrep q ≤ 1) :
    refinedDiscreteFidelity e₁ e₂ eQ eIdle ePrep ≤ formula77 e₁ e₂ eQ ∧
      (0 < formula77 e₁ e₂ eQ →
        ((∃ g, 0 < eIdle g) ∨ (∃ q, 0 < ePrep q)) →
        refinedDiscreteFidelity e₁ e₂ eQ eIdle ePrep < formula77 e₁ e₂ eQ) := by
  classical
  have hpIdle_nn : 0 ≤ ∏ g : GIdle, (1 - eIdle g) :=
    Finset.prod_nonneg fun g _ ↦ sub_nonneg.mpr (hIdle1 g)
  have hpPrep_nn : 0 ≤ ∏ q : Q, (1 - ePrep q) :=
    Finset.prod_nonneg fun q _ ↦ sub_nonneg.mpr (hPrep1 q)
  have hpIdle_le : (∏ g : GIdle, (1 - eIdle g)) ≤ 1 :=
    finset_prod_le_one Finset.univ _ (fun g _ ↦ sub_nonneg.mpr (hIdle1 g))
      (fun g _ ↦ sub_le_self 1 (hIdle0 g))
  have hpPrep_le : (∏ q : Q, (1 - ePrep q)) ≤ 1 :=
    finset_prod_le_one Finset.univ _ (fun q _ ↦ sub_nonneg.mpr (hPrep1 q))
      (fun q _ ↦ sub_le_self 1 (hPrep0 q))
  have hprod_le : (∏ g : GIdle, (1 - eIdle g)) * (∏ q : Q, (1 - ePrep q)) ≤ 1 := by
    calc
      (∏ g : GIdle, (1 - eIdle g)) * (∏ q : Q, (1 - ePrep q)) ≤
          (∏ g : GIdle, (1 - eIdle g)) * 1 := mul_le_mul_of_nonneg_left hpPrep_le hpIdle_nn
      _ = ∏ g : GIdle, (1 - eIdle g) := mul_one _
      _ ≤ 1 := hpIdle_le
  refine ⟨?_, ?_⟩
  · rw [refinedDiscreteFidelity_eq]
    calc
      formula77 e₁ e₂ eQ * (∏ g : GIdle, (1 - eIdle g)) * (∏ q : Q, (1 - ePrep q)) =
          formula77 e₁ e₂ eQ * ((∏ g : GIdle, (1 - eIdle g)) * (∏ q : Q, (1 - ePrep q))) := by
        ring
      _ ≤ formula77 e₁ e₂ eQ * 1 := mul_le_mul_of_nonneg_left hprod_le h77_nn
      _ = formula77 e₁ e₂ eQ := mul_one _
  · intro h77_pos hpos_err
    have hprod_lt : (∏ g : GIdle, (1 - eIdle g)) * (∏ q : Q, (1 - ePrep q)) < 1 := by
      rcases hpos_err with ⟨g₀, hg₀⟩ | ⟨q₀, hq₀⟩
      · have hg_lt : (∏ g : GIdle, (1 - eIdle g)) < 1 := by
          rw [← Finset.mul_prod_erase Finset.univ (fun g ↦ 1 - eIdle g) (Finset.mem_univ g₀)]
          have herase_le : (∏ g ∈ Finset.univ.erase g₀, (1 - eIdle g)) ≤ 1 :=
            finset_prod_le_one _ _ (fun g _ ↦ sub_nonneg.mpr (hIdle1 g))
              (fun g _ ↦ sub_le_self 1 (hIdle0 g))
          have h0_nn : 0 ≤ 1 - eIdle g₀ := sub_nonneg.mpr (hIdle1 g₀)
          have h0_lt : 1 - eIdle g₀ < 1 := sub_lt_self 1 hg₀
          calc
            (1 - eIdle g₀) * (∏ g ∈ Finset.univ.erase g₀, (1 - eIdle g)) ≤
                (1 - eIdle g₀) * 1 := mul_le_mul_of_nonneg_left herase_le h0_nn
            _ < 1 := by linarith
        calc
          (∏ g : GIdle, (1 - eIdle g)) * (∏ q : Q, (1 - ePrep q)) ≤
              (∏ g : GIdle, (1 - eIdle g)) * 1 := mul_le_mul_of_nonneg_left hpPrep_le hpIdle_nn
          _ < 1 := by linarith
      · have hq_lt : (∏ q : Q, (1 - ePrep q)) < 1 := by
          rw [← Finset.mul_prod_erase Finset.univ (fun q ↦ 1 - ePrep q) (Finset.mem_univ q₀)]
          have herase_le : (∏ q ∈ Finset.univ.erase q₀, (1 - ePrep q)) ≤ 1 :=
            finset_prod_le_one _ _ (fun q _ ↦ sub_nonneg.mpr (hPrep1 q))
              (fun q _ ↦ sub_le_self 1 (hPrep0 q))
          have h0_nn : 0 ≤ 1 - ePrep q₀ := sub_nonneg.mpr (hPrep1 q₀)
          have h0_lt : 1 - ePrep q₀ < 1 := sub_lt_self 1 hq₀
          calc
            (1 - ePrep q₀) * (∏ q ∈ Finset.univ.erase q₀, (1 - ePrep q)) ≤
                (1 - ePrep q₀) * 1 := mul_le_mul_of_nonneg_left herase_le h0_nn
            _ < 1 := by linarith
        calc
          (∏ g : GIdle, (1 - eIdle g)) * (∏ q : Q, (1 - ePrep q)) ≤
              1 * (∏ q : Q, (1 - ePrep q)) := mul_le_mul_of_nonneg_right hpIdle_le hpPrep_nn
          _ < 1 := by linarith
    rw [refinedDiscreteFidelity_eq]
    calc
      formula77 e₁ e₂ eQ * (∏ g : GIdle, (1 - eIdle g)) * (∏ q : Q, (1 - ePrep q)) =
          formula77 e₁ e₂ eQ * ((∏ g : GIdle, (1 - eIdle g)) * (∏ q : Q, (1 - ePrep q))) := by
        ring
      _ < formula77 e₁ e₂ eQ * 1 := mul_lt_mul_of_pos_left hprod_lt h77_pos
      _ = formula77 e₁ e₂ eQ := mul_one _

/-! ### 5. RGB Colorbar Interpolation and $L^1$ Retrieval (`main.tex:554–563`) -/

/-- **Strict Monotonicity of the 1201-Point Colorbar Error Grid (`main.tex:555–560`)**: whenever
the 13 legend tick values `ticks : Fin 13 → ℝ` are strictly increasing, `colorbarErrorValue ticks`
is strictly increasing across all `1201` indices (`12` intervals of `100` points plus top endpoint),
spanning `[ticks 0, ticks 12]`. -/
theorem colorbarErrorValue_strictMono (ticks : Fin 13 → ℝ) (hticks : StrictMono ticks) :
    StrictMono (colorbarErrorValue ticks) ∧
      colorbarErrorValue ticks ⟨0, by decide⟩ = ticks 0 ∧
      colorbarErrorValue ticks ⟨1200, by decide⟩ = ticks ⟨12, by decide⟩ := by
  refine ⟨?_, colorbarErrorValue_zero ticks, colorbarErrorValue_top ticks⟩
  intro i j hij
  change i.val < j.val at hij
  by_cases hj : j.val < 1200
  · have hi : i.val < 1200 := lt_trans hij hj
    rw [colorbarErrorValue_of_lt ticks hi, colorbarErrorValue_of_lt ticks hj]
    let ki : Fin 12 := ⟨i.val / 100, by omega⟩
    let kj : Fin 12 := ⟨j.val / 100, by omega⟩
    rcases lt_or_eq_of_le (Nat.div_le_div_right hij.le) with hk_lt | hk_eq
    · have hki_succ_le : ki.succ ≤ kj.castSucc := by
        change i.val / 100 + 1 ≤ j.val / 100
        exact hk_lt
      have hri_lt : ((i.val % 100 : ℕ) : ℝ) / 100 < 1 := by
        have hm : i.val % 100 < 100 := Nat.mod_lt _ (by decide)
        have hmr : ((i.val % 100 : ℕ) : ℝ) < 100 := by exact_mod_cast hm
        linarith
      have hrj_nn : 0 ≤ ((j.val % 100 : ℕ) : ℝ) / 100 := by positivity
      have hstep_i : 0 < ticks ki.succ - ticks ki.castSucc :=
        sub_pos.mpr (hticks Fin.castSucc_lt_succ)
      have hstep_j : 0 < ticks kj.succ - ticks kj.castSucc :=
        sub_pos.mpr (hticks Fin.castSucc_lt_succ)
      have h1 : ticks ki.castSucc +
          (((i.val % 100 : ℕ) : ℝ) / 100) * (ticks ki.succ - ticks ki.castSucc) <
          ticks ki.succ := by nlinarith
      have h2 : ticks ki.succ ≤ ticks kj.castSucc := hticks.monotone hki_succ_le
      have h3 : ticks kj.castSucc ≤ ticks kj.castSucc +
          (((j.val % 100 : ℕ) : ℝ) / 100) * (ticks kj.succ - ticks kj.castSucc) := by nlinarith
      linarith
    · have hkj : kj = ki := Fin.ext hk_eq.symm
      change ticks ki.castSucc +
          (((i.val % 100 : ℕ) : ℝ) / 100) * (ticks ki.succ - ticks ki.castSucc) <
        ticks kj.castSucc +
          (((j.val % 100 : ℕ) : ℝ) / 100) * (ticks kj.succ - ticks kj.castSucc)
      rw [hkj]
      have hrem_lt : i.val % 100 < j.val % 100 := by omega
      have hrem_r : ((i.val % 100 : ℕ) : ℝ) < ((j.val % 100 : ℕ) : ℝ) := by
        exact_mod_cast hrem_lt
      have hstep : 0 < ticks ki.succ - ticks ki.castSucc :=
        sub_pos.mpr (hticks Fin.castSucc_lt_succ)
      nlinarith
  · have hj_lt : j.val < 1201 := j.isLt
    have hj_eq : j = ⟨1200, by decide⟩ := Fin.ext (by change j.val = 1200; omega)
    have hi : i.val < 1200 := by omega
    rw [hj_eq, colorbarErrorValue_of_lt ticks hi, colorbarErrorValue_top ticks]
    let ki : Fin 12 := ⟨i.val / 100, by omega⟩
    have hri_lt : ((i.val % 100 : ℕ) : ℝ) / 100 < 1 := by
      have hm : i.val % 100 < 100 := Nat.mod_lt _ (by decide)
      have hmr : ((i.val % 100 : ℕ) : ℝ) < 100 := by exact_mod_cast hm
      linarith
    have hstep_i : 0 < ticks ki.succ - ticks ki.castSucc :=
      sub_pos.mpr (hticks Fin.castSucc_lt_succ)
    have h1 : ticks ki.castSucc +
        (((i.val % 100 : ℕ) : ℝ) / 100) * (ticks ki.succ - ticks ki.castSucc) <
        ticks ki.succ := by nlinarith
    have hki_le : ki.succ ≤ ⟨12, by decide⟩ := by
      change i.val / 100 + 1 ≤ 12
      omega
    have h2 : ticks ki.succ ≤ ticks ⟨12, by decide⟩ := hticks.monotone hki_le
    linarith

/-- **Existence of $L^1$-Minimal Colorbar Error Assignment (`main.tex:560–562`)**: for every
queried gate color `gateColor : RGBColor` and 13-tick legend `tickColors`, there exists a legend
index `idx₀ : Fin 1201` minimizing `l1ColorDist gateColor (colorbarInterpolatedRGB tickColors idx)`
over all `1201` error values. -/
theorem exists_l1_minimal_colorbar_index (tickColors : Fin 13 → RGBColor)
    (gateColor : RGBColor) :
    ∃ idx₀ : Fin 1201, ∀ idx : Fin 1201,
      l1ColorDist gateColor (colorbarInterpolatedRGB tickColors idx₀) ≤
        l1ColorDist gateColor (colorbarInterpolatedRGB tickColors idx) := by
  obtain ⟨idx₀, _, hmin⟩ :=
    Finset.exists_min_image Finset.univ
      (fun idx : Fin 1201 ↦ l1ColorDist gateColor (colorbarInterpolatedRGB tickColors idx))
      Finset.univ_nonempty
  exact ⟨idx₀, fun idx ↦ hmin idx (Finset.mem_univ idx)⟩

/-! ### 6. Joint Non-Vacuity Theorem for Digital Error Models (`main.tex:125, 177, 224, 293`) -/

/-- **Joint Non-Vacuity Theorem for Formula (77), AM-GM Heterogeneity, and Refined Discrete Error
Models**: on a non-degenerate $2$-qubit circuit error model (`2` single-qubit gates, `2` two-qubit
gates, `2` qubits, heterogeneous readout and gate error rates in `(0, 1)`, and positive idle and
state-preparation error rates), Formula (77) simultaneously equals the exact joint no-error
probability, lies strictly below the arithmetic-mean approximation `formula77Avg`, and strictly
exceeds `refinedDiscreteFidelity`. -/
theorem nonvacuity_formula77_models :
    ∃ (M : DigitalErrorModel (Fin 2) (Fin 2) (Fin 2)) (eIdle ePrep : Fin 2 → ℝ),
      (∀ i, 0 < eIdle i ∧ eIdle i < 1) ∧
      (∀ i, 0 < ePrep i ∧ ePrep i < 1) ∧
      0 < formula77 M.e₁ M.e₂ M.eQ ∧
      (M.errorDistribution (fun _ ↦ false)).toReal = formula77 M.e₁ M.e₂ M.eQ ∧
      refinedDiscreteFidelity M.e₁ M.e₂ M.eQ eIdle ePrep < formula77 M.e₁ M.e₂ M.eQ ∧
      formula77 M.e₁ M.e₂ M.eQ <
        formula77Avg 2 2 2
          ((∑ g : Fin 2, M.e₁ g) / 2)
          ((∑ g : Fin 2, M.e₂ g) / 2)
          ((∑ q : Fin 2, M.eQ q) / 2) := by
  let M : DigitalErrorModel (Fin 2) (Fin 2) (Fin 2) :=
    { e₁ := ![0.001, 0.002]
      e₂ := ![0.004, 0.008]
      eQ := ![0.02, 0.06]
      e₁_nonneg := fun g ↦ by fin_cases g <;> simp [Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> norm_num
      e₁_le_one := fun g ↦ by fin_cases g <;> simp [Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> norm_num
      e₂_nonneg := fun g ↦ by fin_cases g <;> simp [Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> norm_num
      e₂_le_one := fun g ↦ by fin_cases g <;> simp [Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> norm_num
      eQ_nonneg := fun q ↦ by fin_cases q <;> simp [Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> norm_num
      eQ_le_one := fun q ↦ by fin_cases q <;> simp [Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> norm_num }
  let eIdle : Fin 2 → ℝ := ![0.005, 0.007]
  let ePrep : Fin 2 → ℝ := ![0.01, 0.015]
  have h77 : formula77 M.e₁ M.e₂ M.eQ =
      (1 - 0.001) * (1 - 0.002) * ((1 - 0.004) * (1 - 0.008)) * ((1 - 0.02) * (1 - 0.06)) := by
    rw [formula77_eq, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
    simp [M]
  have heIdle : ∀ i : Fin 2, 0 < eIdle i ∧ eIdle i < 1 := by
    intro i
    fin_cases i
    · simp only [eIdle]; norm_num
    · simp only [eIdle]; norm_num
  have hePrep : ∀ i : Fin 2, 0 < ePrep i ∧ ePrep i < 1 := by
    intro i
    fin_cases i
    · simp only [ePrep]; norm_num
    · simp only [ePrep]; norm_num
  refine ⟨M, eIdle, ePrep, heIdle, hePrep, ?_, M.noError_prob_eq_formula77, ?_, ?_⟩
  · rw [h77]; norm_num
  · refine (refinedDiscreteFidelity_le_and_lt_formula77 M.e₁ M.e₂ M.eQ eIdle ePrep
      (by rw [h77]; norm_num)
      (fun i ↦ (heIdle i).1.le)
      (fun i ↦ (heIdle i).2.le)
      (fun i ↦ (hePrep i).1.le)
      (fun i ↦ (hePrep i).2.le)).2
        (by rw [h77]; norm_num) ?_
    exact Or.inl ⟨0, (heIdle 0).1⟩
  · rw [formula77Avg_eq, h77, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

end Papers.arxiv_2512_10722
