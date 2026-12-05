module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seonggeun Park, "Explicit Quantum Circuits
   for Simulating Linear Differential Equations via Dilation", arXiv:2509.16777,
   https://arxiv.org/abs/2509.16777. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2509_16777.ContinuousDilation
public import Papers.arxiv_2509_16777.Discretization
public import Papers.arxiv_2509_16777.ErrorAnalysis
public import TauCeti.Analysis.ODE.DysonSeries
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.Asymptotics.TVS
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar Boundary-Forced and Mismatch Error Bounds (Section 3)

Formalization of Lemma 8 and Lemma 10 of Seonggeun Park, *Explicit Quantum Circuits for Simulating
Linear Differential Equations via Dilation* (`arXiv:2509.16777`, `main.tex:569-752`), together with
shared propagator and L2-operator helper lemmas for Theorem 4.

## Main definitions

* `Papers.arxiv_2509_16777.discreteProfileSol`: implemented discrete ancillary evolution
  `u^d(t) = exp(-(θ ∫₀ᵗ κ) F_h) g` (`eq:ud-ode`).
* `Papers.arxiv_2509_16777.globalErrorBound`: explicit error envelope
  `4^β (C(θ) h^{3/2} + (2 + M (1 + C(θ) h^{3/2}) / (8e)) 2^{-M/4})` (`eq:main-bound`).

## Main results

* `Papers.arxiv_2509_16777.lem_ex_error_l2`, `lem_ex_error`, `exists_boundaryForcedSol`:
  Lemma 8 (`lem:ex-error`, `main.tex:569-623`).
* `Papers.arxiv_2509_16777.lem_bdry_mismatch`: Lemma 10 (`lem:bdry-mismatch`, `eq:delta-final`,
  `main.tex:657-741`).
* `Papers.arxiv_2509_16777.scalar_ancilla_error_bound`: combined scalar ancilla error
  (`main.tex:745`).
-/

public section

open Matrix
open scoped BigOperators ComplexOrder Kronecker Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2509_16777

section LinearAlgebraHelpers

theorem norm_toLp_mulVec_of_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (v : ι → ℂ) :
    ‖WithLp.toLp 2 (U *ᵥ v)‖ = ‖WithLp.toLp 2 v‖ := by
  have h := (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mp hU (WithLp.toLp 2 v)
  simpa [Matrix.toEuclideanCLM_toLp] using h

theorem norm_entry_le_norm_toLp {ι : Type*} [Fintype ι] (v : ι → ℂ) (i : ι) :
    ‖v i‖ ≤ ‖WithLp.toLp 2 v‖ := by
  have hsq : ‖v i‖ ^ 2 ≤ ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖v j‖) (Finset.mem_univ i)
  nlinarith [norm_nonneg (v i), norm_nonneg (WithLp.toLp 2 v)]

theorem exp_neg_mul_exp_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    NormedSpace.exp (-A) * NormedSpace.exp A = 1 := by
  have hrad : (NormedSpace.expSeries ℝ (Matrix ι ι ℂ)).radius = ⊤ :=
    NormedSpace.expSeries_radius_eq_top ℝ (Matrix ι ι ℂ)
  rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) (Commute.neg_left rfl)
    (by simp [hrad]) (by simp [hrad]), neg_add_cancel, NormedSpace.exp_zero]

theorem exp_mul_exp_neg_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    NormedSpace.exp A * NormedSpace.exp (-A) = 1 := by
  have hrad : (NormedSpace.expSeries ℝ (Matrix ι ι ℂ)).radius = ⊤ :=
    NormedSpace.expSeries_radius_eq_top ℝ (Matrix ι ι ℂ)
  rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) (Commute.neg_right rfl)
    (by simp [hrad]) (by simp [hrad]), add_neg_cancel, NormedSpace.exp_zero]

theorem exp_add_real_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ℝ) (A : Matrix ι ι ℂ) :
    NormedSpace.exp ((a + b) • A) = NormedSpace.exp (a • A) * NormedSpace.exp (b • A) := by
  have hrad : (NormedSpace.expSeries ℝ (Matrix ι ι ℂ)).radius = ⊤ :=
    NormedSpace.expSeries_radius_eq_top ℝ (Matrix ι ι ℂ)
  have hcomm : Commute (a • A) (b • A) := (Commute.smul_left rfl a).smul_right b
  rw [add_smul, NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm
    (by simp [hrad]) (by simp [hrad])]

theorem continuous_finset_sum_aux {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] {ι : Type*} (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert k s hk ih =>
    have h1 : (fun a ↦ ∑ i ∈ insert k s, f i a) = fun a ↦ f k a + ∑ i ∈ s, f i a := by
      funext a; rw [Finset.sum_insert hk]
    rw [h1]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem continuousOn_finset_sum_aux {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] {ι : Type*} {t : Set α} (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun a ↦ ∑ i ∈ s, f i a) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert k s hk ih =>
    have h1 : (fun a ↦ ∑ i ∈ insert k s, f i a) = fun a ↦ f k a + ∑ i ∈ s, f i a := by
      funext a; rw [Finset.sum_insert hk]
    rw [h1]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem intervalIntegral_finset_sum_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    have h1 : (fun x ↦ ∑ i ∈ insert k s, f i x) = fun x ↦ f k x + ∑ i ∈ s, f i x := by
      funext x; rw [Finset.sum_insert hk]
    have hsum_int : IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) MeasureTheory.volume a b := by
      clear ih h1
      induction s using Finset.induction_on with
      | empty => simp
      | @insert r t hr iht =>
        have h2 : (fun x ↦ ∑ i ∈ insert r t, f i x) = fun x ↦ f r x + ∑ i ∈ t, f i x := by
          funext x; rw [Finset.sum_insert hr]
        rw [h2]
        exact (hf r (Finset.mem_insert_of_mem (Finset.mem_insert_self r t))).add
          (iht (fun h ↦ hk (Finset.mem_insert_of_mem h))
            fun i hi ↦ hf i (by
              rcases Finset.mem_insert.mp hi with rfl | hmem
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmem)))
    rw [h1, intervalIntegral.integral_add (hf k (Finset.mem_insert_self k s)) hsum_int,
      Finset.sum_insert hk, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

theorem hasDerivAt_matrix_iff {m n : Type*}
    {A : ℝ → Matrix m n ℂ} {A' : Matrix m n ℂ} {t : ℝ} :
    HasDerivAt A A' t ↔ ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' i j) t := by
  simp only [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleOTVS,
    ContinuousLinearMap.toSpanSingleton_apply]
  have hbridge :
      ((fun x' ↦ A x' - A t - (x' - t) • A') =o[ℝ; nhds t] (fun x' ↦ x' - t)) ↔
      ((fun x' (i : m) (j : n) ↦ A x' i j - A t i j - (x' - t) • A' i j) =o[ℝ; nhds t]
        (fun x' ↦ x' - t)) :=
    ⟨fun h ↦ ⟨h.exists_eventuallyLE_mul⟩, fun h ↦ ⟨h.exists_eventuallyLE_mul⟩⟩
  rw [hbridge, Asymptotics.isLittleOTVS_pi]
  simp_rw [Asymptotics.isLittleOTVS_pi]

theorem hasDerivAt_mulVec_apply {ι : Type*} [Fintype ι]
    {A : ℝ → Matrix ι ι ℂ} {A' : Matrix ι ι ℂ} {v : ℝ → ι → ℂ} {v' : ι → ℂ} {t : ℝ}
    (hA : HasDerivAt A A' t)
    (hv : ∀ j, HasDerivAt (fun s ↦ v s j) (v' j) t) (i : ι) :
    HasDerivAt (fun s ↦ (A s *ᵥ v s) i) ((A' *ᵥ v t) i + (A t *ᵥ v') i) t := by
  have hAij : ∀ j, HasDerivAt (fun s ↦ A s i j) (A' i j) t := fun j ↦
    hasDerivAt_matrix_iff.mp hA i j
  have hsum : HasDerivAt (fun s ↦ ∑ j : ι, A s i j * v s j)
      (∑ j : ι, (A' i j * v t j + A t i j * v' j)) t :=
    HasDerivAt.fun_sum fun j _ ↦ (hAij j).fun_mul (hv j)
  simpa [Matrix.mulVec, dotProduct, Finset.sum_add_distrib] using hsum

theorem continuous_toLp_fun {ι : Type*} {f : ℝ → ι → ℂ}
    (hf : ∀ i, Continuous (fun s ↦ f s i)) :
    Continuous (fun s ↦ WithLp.toLp 2 (f s)) :=
  (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℂ)).comp (continuous_pi hf)

theorem continuousOn_toLp_fun {ι : Type*} {s : Set ℝ} {f : ℝ → ι → ℂ}
    (hf : ∀ i, ContinuousOn (fun t ↦ f t i) s) :
    ContinuousOn (fun t ↦ WithLp.toLp 2 (f t)) s :=
  (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℂ)).comp_continuousOn (continuousOn_pi.mpr hf)

theorem hasDerivAt_integral_right {κ : ℝ → ℝ} (hκ : Continuous κ) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..s, κ τ) (κ t) t :=
  intervalIntegral.integral_hasDerivAt_right (hκ.intervalIntegrable 0 t)
    (hκ.stronglyMeasurableAtFilter _ _) hκ.continuousAt

theorem norm_l2Op_le_one_of_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    ‖U‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  exact ((Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mp hU x).le

theorem norm_l2Op_one_le {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 :=
  norm_l2Op_le_one_of_mem_unitaryGroup (one_mem (Matrix.unitaryGroup ι ℂ))

theorem dysonSeriesLeft_mem_unitary_of_skew {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ → Matrix ι ι ℂ} (hp : Continuous p)
    (hskew : ∀ t, p t ∈ skewAdjoint (Matrix ι ι ℂ)) (t : ℝ) :
    TauCeti.dysonSeriesLeft p t ∈ Matrix.unitaryGroup ι ℂ := by
  have hop : Continuous (fun s ↦ MulOpposite.op (p s)) := MulOpposite.continuous_op.comp hp
  have hskewOp : ∀ s, star (MulOpposite.op (p s)) = -MulOpposite.op (p s) := fun s ↦ by
    have hps : (p s)ᴴ = -p s := skewAdjoint.mem_iff.mp (hskew s)
    change MulOpposite.op (p s)ᴴ = MulOpposite.op (-p s)
    rw [hps]
  have hu := TauCeti.dysonSeries_mem_unitary hop hskewOp t
  rw [← TauCeti.op_dysonSeriesLeft] at hu
  rcases Unitary.mem_iff.mp hu with ⟨h1, _⟩
  refine Matrix.mem_unitaryGroup_iff.mpr ?_
  have := congrArg MulOpposite.unop h1
  simpa [MulOpposite.unop_mul, MulOpposite.unop_star] using this

theorem dysonSeriesLeft_shift {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ → Matrix ι ι ℂ} (hp : Continuous p) (s u : ℝ) :
    TauCeti.dysonSeriesLeft p (s + u) * TauCeti.dysonSeries (-p) s =
      TauCeti.dysonSeriesLeft (fun r ↦ p (s + r)) u := by
  have hps : Continuous (fun r ↦ p (s + r)) := hp.comp (continuous_const.add continuous_id)
  have hderiv : ∀ r : ℝ,
      HasDerivAt (fun τ ↦ TauCeti.dysonSeriesLeft p (s + τ) * TauCeti.dysonSeries (-p) s)
        (p (s + r) * (TauCeti.dysonSeriesLeft p (s + r) * TauCeti.dysonSeries (-p) s)) r := by
    intro r
    have h1 : HasDerivAt (fun τ ↦ TauCeti.dysonSeriesLeft p (s + τ))
        (p (s + r) * TauCeti.dysonSeriesLeft p (s + r)) r := by
      have hadd : HasDerivAt (fun τ : ℝ ↦ s + τ) 1 r := by
        simpa using (hasDerivAt_const r s).fun_add (hasDerivAt_id r)
      have hc := (TauCeti.hasDerivAt_dysonSeriesLeft hp (s + r)).scomp r hadd
      rw [one_smul] at hc
      exact hc
    simpa [Matrix.mul_assoc] using h1.mul_const (TauCeti.dysonSeries (-p) s)
  have heq := TauCeti.eq_dysonSeriesLeft_mul hps hderiv u
  simpa [add_zero, TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hp s] using heq

theorem norm_dysonSeriesLeft_le_unitary_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ → Matrix ι ι ℂ} (hp : Continuous p)
    (hskew : ∀ t, p t ∈ skewAdjoint (Matrix ι ι ℂ)) (t : ℝ) :
    TauCeti.dysonSeries (-p) t = (TauCeti.dysonSeriesLeft p t)ᴴ := by
  have hu := dysonSeriesLeft_mem_unitary_of_skew hp hskew t
  have hmul : (TauCeti.dysonSeriesLeft p t)ᴴ * TauCeti.dysonSeriesLeft p t = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hu
  calc TauCeti.dysonSeries (-p) t
      = 1 * TauCeti.dysonSeries (-p) t := (Matrix.one_mul _).symm
    _ = ((TauCeti.dysonSeriesLeft p t)ᴴ * TauCeti.dysonSeriesLeft p t) *
          TauCeti.dysonSeries (-p) t := by rw [hmul]
    _ = (TauCeti.dysonSeriesLeft p t)ᴴ *
          (TauCeti.dysonSeriesLeft p t * TauCeti.dysonSeries (-p) t) := Matrix.mul_assoc _ _ _
    _ = (TauCeti.dysonSeriesLeft p t)ᴴ := by
        rw [TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hp t, Matrix.mul_one]

theorem ofLp_integral_eq {ι : Type*} [Fintype ι] {f : ℝ → EuclideanSpace ℂ ι} {a b : ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume a b) (i : ι) :
    (∫ s in a..b, f s).ofLp i = ∫ s in a..b, (f s).ofLp i := by
  let ev : EuclideanSpace ℂ ι →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ v.ofLp i
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  exact (ev.intervalIntegral_comp_comm hf).symm

theorem norm_integral_le_of_nonneg_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f MeasureTheory.volume a b)
    (hg : IntervalIntegrable g MeasureTheory.volume a b)
    (hfg : ∀ s ∈ Set.Icc a b, ‖f s‖ ≤ g s) :
    ‖∫ s in a..b, f s‖ ≤ ∫ s in a..b, g s := by
  calc ‖∫ s in a..b, f s‖
      ≤ ∫ s in a..b, ‖f s‖ := intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ s in a..b, g s :=
        intervalIntegral.integral_mono_on hab hf.norm hg hfg

theorem intervalIntegral_sq_cauchy_schwarz {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : Continuous f) :
    (∫ s in (0 : ℝ)..T, f s) ^ 2 ≤ T * ∫ s in (0 : ℝ)..T, (f s) ^ 2 := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · simp
  · set a : ℝ := (∫ s in (0 : ℝ)..T, f s) / T
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..T, (f s - a) ^ 2 :=
      intervalIntegral.integral_nonneg hT fun s _ ↦ sq_nonneg _
    have h_expand : (∫ s in (0 : ℝ)..T, (f s - a) ^ 2) =
        (∫ s in (0 : ℝ)..T, (f s) ^ 2) - 2 * a * (∫ s in (0 : ℝ)..T, f s) + a ^ 2 * T := by
      have h1 : IntervalIntegrable (fun s ↦ (f s) ^ 2) MeasureTheory.volume 0 T :=
        (hf.pow 2).intervalIntegrable 0 T
      have h2 : IntervalIntegrable (fun s ↦ 2 * a * f s) MeasureTheory.volume 0 T :=
        (continuous_const.mul hf).intervalIntegrable 0 T
      have h3 : IntervalIntegrable (fun _ : ℝ ↦ a ^ 2) MeasureTheory.volume 0 T :=
        intervalIntegrable_const
      have heq : (fun s ↦ (f s - a) ^ 2) = fun s ↦ (f s) ^ 2 - 2 * a * f s + a ^ 2 := by
        funext s; ring
      rw [heq, intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      ring
    rw [h_expand] at hnn
    have hmul := mul_nonneg hT hnn
    have haT : a * T = ∫ s in (0 : ℝ)..T, f s := div_mul_cancel₀ _ hT_pos.ne'
    have hsimp : T * ((∫ s in (0 : ℝ)..T, (f s) ^ 2) - 2 * a * (∫ s in (0 : ℝ)..T, f s) +
        a ^ 2 * T) = T * (∫ s in (0 : ℝ)..T, (f s) ^ 2) - (∫ s in (0 : ℝ)..T, f s) ^ 2 := by
      calc T * ((∫ s in (0 : ℝ)..T, (f s) ^ 2) - 2 * a * (∫ s in (0 : ℝ)..T, f s) + a ^ 2 * T)
          = T * (∫ s in (0 : ℝ)..T, (f s) ^ 2) - 2 * (a * T) * (∫ s in (0 : ℝ)..T, f s) +
              (a * T) ^ 2 := by ring
        _ = T * (∫ s in (0 : ℝ)..T, (f s) ^ 2) - (∫ s in (0 : ℝ)..T, f s) ^ 2 := by
            rw [haT]; ring
    linarith

theorem norm_mulVec_sq_le_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) (v : n → ℂ) :
    ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 ≤ ‖A‖ * Complex.re (star v ⬝ᵥ (A *ᵥ v)) := by
  have hA0 : 0 ≤ A := Matrix.nonneg_iff_posSemidef.mpr hA
  set S : Matrix n n ℂ := CFC.sqrt A
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hS_herm : Sᴴ = S := hS_psd.isHermitian.eq
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA0
  have hnormS_sq : ‖S‖ ^ 2 = ‖A‖ := by
    rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hS_herm, hSS]
  have hinner : Complex.re (star v ⬝ᵥ (A *ᵥ v)) = ‖WithLp.toLp 2 (S *ᵥ v)‖ ^ 2 := by
    have hdot : star v ⬝ᵥ (A *ᵥ v) = star (S *ᵥ v) ⬝ᵥ (S *ᵥ v) := by
      have hsym : ∀ w : n → ℂ, star v ⬝ᵥ (S *ᵥ w) = star (S *ᵥ v) ⬝ᵥ w := fun w ↦ by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul',
          Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        have hSij : star (S j i) = S i j := by
          have := congrFun (congrFun hS_herm i) j
          simpa [Matrix.conjTranspose_apply] using this
        rw [hSij]
        ring
      rw [← hSS, ← Matrix.mulVec_mulVec, hsym (S *ᵥ v)]
    rw [hdot, EuclideanSpace.norm_sq_eq, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.star_apply]
    have hmul : star ((S *ᵥ v) j) * (S *ᵥ v) j = ((‖(S *ᵥ v) j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']
      norm_cast
    rw [hmul, Complex.ofReal_re]
  have hmul_bd : ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤ ‖S‖ * ‖WithLp.toLp 2 (S *ᵥ v)‖ := by
    have h1 := Matrix.l2_opNorm_mulVec S (WithLp.toLp 2 (S *ᵥ v))
    have h2 : S *ᵥ (S *ᵥ v) = A *ᵥ v := by rw [Matrix.mulVec_mulVec, hSS]
    simpa [h2] using h1
  calc ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2
      ≤ (‖S‖ * ‖WithLp.toLp 2 (S *ᵥ v)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hmul_bd 2
    _ = ‖S‖ ^ 2 * ‖WithLp.toLp 2 (S *ᵥ v)‖ ^ 2 := mul_pow _ _ 2
    _ = ‖A‖ * Complex.re (star v ⬝ᵥ (A *ᵥ v)) := by rw [hnormS_sq, hinner]

end LinearAlgebraHelpers

theorem norm_dysonTerm_le_Icc {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    {p : ℝ → B} (hp : Continuous p) {T C : ℝ} (hC_nn : 0 ≤ C)
    (hC : ∀ r ∈ Set.Icc 0 T, ‖p r‖ ≤ C) :
    ∀ (k : ℕ) {t : ℝ}, t ∈ Set.Icc 0 T →
      ‖TauCeti.dysonTerm p k t‖ ≤ ‖(1 : B)‖ * (C * t) ^ k / (k.factorial : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro t _
    simp [TauCeti.dysonTerm_zero]
  | succ k ih =>
    intro t ht
    rw [TauCeti.dysonTerm_succ]
    have hcont : Continuous (fun r ↦ TauCeti.dysonTerm p k r * p r) :=
      (TauCeti.continuous_dysonTerm hp k).mul hp
    have hint_pow : ∫ r in (0 : ℝ)..t, r ^ k = t ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
      rw [integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
      push_cast; rfl
    have hbd : ∀ r ∈ Set.Icc 0 t,
        ‖TauCeti.dysonTerm p k r * p r‖ ≤
          (‖(1 : B)‖ * C ^ (k + 1) / (k.factorial : ℝ)) * r ^ k := by
      intro r hr
      have hrT : r ∈ Set.Icc 0 T := ⟨hr.1, le_trans hr.2 ht.2⟩
      have h1nn : 0 ≤ ‖(1 : B)‖ := norm_nonneg _
      have hrnn : 0 ≤ r := hr.1
      calc ‖TauCeti.dysonTerm p k r * p r‖
          ≤ ‖TauCeti.dysonTerm p k r‖ * ‖p r‖ := norm_mul_le _ _
        _ ≤ (‖(1 : B)‖ * (C * r) ^ k / (k.factorial : ℝ)) * C :=
            mul_le_mul (ih hrT) (hC r hrT) (norm_nonneg _) (by positivity)
        _ = (‖(1 : B)‖ * C ^ (k + 1) / (k.factorial : ℝ)) * r ^ k := by
            rw [mul_pow, pow_succ]; ring
    calc ‖∫ r in (0 : ℝ)..t, TauCeti.dysonTerm p k r * p r‖
        ≤ ∫ r in (0 : ℝ)..t, (‖(1 : B)‖ * C ^ (k + 1) / (k.factorial : ℝ)) * r ^ k :=
          norm_integral_le_of_nonneg_bound ht.1 (hcont.intervalIntegrable 0 t)
            ((continuous_const.mul (continuous_id.pow k)).intervalIntegrable 0 t) hbd
      _ = (‖(1 : B)‖ * C ^ (k + 1) / (k.factorial : ℝ)) * ∫ r in (0 : ℝ)..t, r ^ k :=
          intervalIntegral.integral_const_mul _ _
      _ = (‖(1 : B)‖ * C ^ (k + 1) / (k.factorial : ℝ)) * (t ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
          rw [hint_pow]
      _ = ‖(1 : B)‖ * (C * t) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
          rw [mul_pow, Nat.factorial_succ, Nat.cast_mul]
          have hne1 : ((k.factorial : ℝ)) ≠ 0 := by positivity
          have hne2 : (((k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
          field_simp [hne1, hne2]


section ScalarErrorBounds

/-- **Lemma 8 (`ℓ²` form)** (`lem:ex-error`, `main.tex:569-623`):
For any boundary-forced reference `uEx` with `uEx 0 = g`, `uEx t M = u(t, 1)` on `[0, T]`, and
`(uEx t)'_i = -θ κ(t) (F_h uEx t)_i` for `i ≠ M` on `(0, T)`, the error vector
`e(t) = uEx(t) - u(t, ·)` satisfies `‖e(t)‖₂ ≤ C(θ) h^{3/2}` for all `t ∈ [0, T]`. -/
theorem lem_ex_error_l2 {M : ℕ} (hM : 0 < M) {θ T : ℝ}
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ 2 / 7)
    {κ : ℝ → ℝ} (hκ : Continuous κ) (hκ_nn : ∀ s ∈ Set.Icc 0 T, 0 ≤ κ s)
    {uEx : ℝ → Fin (M + 1) → ℂ}
    (hu_cont : ∀ i, ContinuousOn (fun s ↦ uEx s i) (Set.Icc 0 T))
    (hu0 : uEx 0 = discreteProfileVec M (betaOfTheta θ))
    (huM : ∀ s ∈ Set.Icc 0 T, uEx s (Fin.last M) = idealProfile θ κ s 1)
    (hu_ode : ∀ s ∈ Set.Ioo 0 T, ∀ i : Fin (M + 1), i ≠ Fin.last M →
      HasDerivAt (fun τ ↦ uEx τ i) (-((θ * κ s : ℝ) : ℂ) * (opFh M *ᵥ uEx s) i) s)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖WithLp.toLp 2 (fun i : Fin (M + 1) ↦ uEx t i - idealProfile θ κ t (gridNode M i))‖ ≤
      constC θ * gridStep M ^ (3 / 2 : ℝ) := by
  set β : ℝ := betaOfTheta θ
  have hβ : 3 ≤ β := three_le_betaOfTheta hθ_pos hθ_le
  set e : ℝ → Fin (M + 1) → ℂ := fun s i ↦ uEx s i - idealProfile θ κ s (gridNode M i)
  set r : ℝ → Fin (M + 1) → ℂ := fun s i ↦
    if i = Fin.last M then 0
    else -((θ * κ s : ℝ) : ℂ) *
      ((opFh M *ᵥ discreteProfileVec M β) i - continuousF (continuousR θ) (gridNode M i)) *
      ((idealDecay κ s : ℝ) : ℂ)
  set φ : ℝ → ℝ := fun s ↦ θ * ∫ τ in (0 : ℝ)..s, κ τ
  set Uinv : ℝ → Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ := fun s ↦ NormedSpace.exp (φ s • opFhHat M)
  set U : ℝ → Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ := fun s ↦ NormedSpace.exp ((-φ s) • opFhHat M)
  have hφ_deriv : ∀ s, HasDerivAt φ (θ * κ s) s := fun s ↦
    (hasDerivAt_integral_right hκ s).const_mul θ
  have hUinv_deriv : ∀ s, HasDerivAt Uinv (((θ * κ s) • opFhHat M) * Uinv s) s := fun s ↦
    hasDerivAt_exp_real_smul (opFhHat M) (hφ_deriv s)
  have he0 : e 0 = 0 := by
    ext i
    simp only [e, hu0, Pi.zero_apply, idealProfile_eq, idealDecay_zero, Complex.ofReal_one,
      one_mul, discreteProfileVec_apply, continuousR_apply, sub_self, β]
  have heM : ∀ s ∈ Set.Icc 0 T, e s (Fin.last M) = 0 := fun s hs ↦ by
    simp [e, huM s hs, gridNode_last hM]
  have he_ode : ∀ s ∈ Set.Ioo 0 T, ∀ i : Fin (M + 1),
      HasDerivAt (fun τ ↦ e τ i)
        (-((θ * κ s : ℝ) : ℂ) * (opFhHat M *ᵥ e s) i + r s i) s := by
    intro s hs i
    by_cases hi : i = Fin.last M
    · subst hi
      have hev : (fun τ ↦ e τ (Fin.last M)) =ᶠ[nhds s] fun _ ↦ (0 : ℂ) := by
        filter_upwards [IsOpen.mem_nhds isOpen_Ioo hs] with τ hτ
        exact heM τ (Set.Ioo_subset_Icc_self hτ)
      have h0 : HasDerivAt (fun τ ↦ e τ (Fin.last M)) 0 s :=
        (hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq hev
      have hhat : (opFhHat M *ᵥ e s) (Fin.last M) = 0 := by
        rw [opFhHat_mulVec_of_last_zero (heM s (Set.Ioo_subset_Icc_self hs))]
        simp
      simpa [r, hhat] using h0
    · have h1 := hu_ode s hs i hi
      have h2 : HasDerivAt (fun τ ↦ idealProfile θ κ τ (gridNode M i))
          (-((θ * κ s : ℝ) : ℂ) * continuousF (idealProfile θ κ s) (gridNode M i)) s := by
        rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
        · have hi_eq : i = 0 := Fin.ext hi0
          subst hi_eq
          have h0 : (0 : ℝ) ^ β = 0 := Real.zero_rpow (by linarith)
          have hfn : (fun τ ↦ idealProfile θ κ τ (gridNode M 0)) = fun _ ↦ (0 : ℂ) := by
            funext τ; simp [idealProfile_eq, continuousR_apply, gridNode_zero, h0, β]
          have hF0 : continuousF (idealProfile θ κ s) (gridNode M 0) = 0 := by
            rw [continuousF_apply, gridNode_zero, idealProfile_eq, continuousR_apply]
            simp [h0, β]
          rw [hfn, hF0, mul_zero]
          exact hasDerivAt_const s 0
        · have hp_pos : 0 < gridNode M i := by
            rw [gridNode_eq]
            have : (0 : ℝ) < i.val := by exact_mod_cast hipos
            have : (0 : ℝ) < M := by positivity
            positivity
          exact (idealProfile_solves_pde hθ_pos.ne' hκ hp_pos s).2
      have hsub := h1.fun_sub h2
      have hFu : continuousF (idealProfile θ κ s) (gridNode M i) =
          ((idealDecay κ s : ℝ) : ℂ) * continuousF (continuousR θ) (gridNode M i) := by
        rw [continuousF_apply, continuousF_apply]
        have hfn : idealProfile θ κ s =
            fun x ↦ ((idealDecay κ s : ℝ) : ℂ) * continuousR θ x := by
          funext x; exact idealProfile_eq θ κ s x
        rw [hfn, deriv_const_mul_field]
        ring
      have hvec_u : (fun j ↦ idealProfile θ κ s (gridNode M j)) =
          ((idealDecay κ s : ℝ) : ℂ) • discreteProfileVec M β := by
        ext j
        rw [idealProfile_eq, continuousR_apply, Pi.smul_apply, discreteProfileVec_apply,
          smul_eq_mul]
      have hsplit : (opFh M *ᵥ uEx s) i =
          (opFh M *ᵥ e s) i +
            ((idealDecay κ s : ℝ) : ℂ) * (opFh M *ᵥ discreteProfileVec M β) i := by
        have hdecomp : uEx s = e s + ((idealDecay κ s : ℝ) : ℂ) • discreteProfileVec M β := by
          ext j
          have hj := congrFun hvec_u j
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e] at hj ⊢
          rw [← hj]
          ring
        rw [hdecomp, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]
      have hhat : (opFhHat M *ᵥ e s) i = (opFh M *ᵥ e s) i := by
        rw [opFhHat_mulVec_of_last_zero (heM s (Set.Ioo_subset_Icc_self hs))]
        simp [hi]
      convert hsub using 1
      rw [hsplit, hFu, hhat]
      simp only [r, hi, ↓reduceIte]
      ring
  have hprod_deriv : ∀ s ∈ Set.Ioo 0 t, ∀ i : Fin (M + 1),
      HasDerivAt (fun τ ↦ (Uinv τ *ᵥ e τ) i) ((Uinv s *ᵥ r s) i) s := by
    intro s hs i
    have hsT : s ∈ Set.Ioo 0 T := ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
    have hd := hasDerivAt_mulVec_apply (hUinv_deriv s) (he_ode s hsT) i
    have hcomm : opFhHat M * Uinv s = Uinv s * opFhHat M :=
      (Commute.smul_right rfl (φ s)).exp_right.eq
    have hcancel : ((((θ * κ s) • opFhHat M) * Uinv s) *ᵥ e s) i +
        (Uinv s *ᵥ fun j ↦ -((θ * κ s : ℝ) : ℂ) * (opFhHat M *ᵥ e s) j + r s j) i =
        (Uinv s *ᵥ r s) i := by
      have hv_split : (fun j ↦ -((θ * κ s : ℝ) : ℂ) * (opFhHat M *ᵥ e s) j + r s j) =
          -((θ * κ s : ℝ) : ℂ) • (opFhHat M *ᵥ e s) + r s := by
        ext j; simp
      rw [hv_split, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, smul_mul_assoc, hcomm]
      have hsm : (((θ * κ s) • (Uinv s * opFhHat M)) *ᵥ e s) i =
          ((θ * κ s : ℝ) : ℂ) * (Uinv s *ᵥ (opFhHat M *ᵥ e s)) i := by
        rw [Matrix.smul_mulVec, Pi.smul_apply, Matrix.mulVec_mulVec, Complex.real_smul]
      rw [hsm]
      ring
    rw [hcancel] at hd
    exact hd
  have he_cont : ∀ i, ContinuousOn (fun s ↦ e s i) (Set.Icc 0 T) := fun i ↦ by
    have h1 : (fun s ↦ idealProfile θ κ s (gridNode M i)) =
        fun s ↦ ((idealDecay κ s : ℝ) : ℂ) * continuousR θ (gridNode M i) :=
      funext fun s ↦ idealProfile_eq θ κ s (gridNode M i)
    have h2 : Continuous (fun s ↦ idealProfile θ κ s (gridNode M i)) := by
      rw [h1]
      exact (Complex.continuous_ofReal.comp (continuous_idealDecay hκ)).mul continuous_const
    exact (hu_cont i).sub h2.continuousOn
  have hUinv_cont : Continuous Uinv :=
    continuous_iff_continuousAt.mpr fun s ↦ (hUinv_deriv s).continuousAt
  have hr_cont : ∀ i, Continuous (fun s ↦ r s i) := fun i ↦ by
    by_cases hi : i = Fin.last M
    · simp only [r, hi, ↓reduceIte]; exact continuous_const
    · simp only [r, hi, ↓reduceIte]
      exact ((Complex.continuous_ofReal.comp (continuous_const.mul hκ)).neg.mul
        continuous_const).mul (Complex.continuous_ofReal.comp (continuous_idealDecay hκ))
  have hUr_cont : Continuous (fun s ↦ WithLp.toLp 2 (Uinv s *ᵥ r s)) := by
    refine continuous_toLp_fun fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    refine continuous_finset_sum_aux _ fun j _ ↦ ?_
    have hUij : Continuous (fun s ↦ Uinv s i j) := by
      let ev : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ →L[ℝ] ℂ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun B ↦ B i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      exact ev.continuous.comp hUinv_cont
    exact hUij.mul (hr_cont j)
  have hftc : ∀ i, (Uinv t *ᵥ e t) i = ∫ s in (0 : ℝ)..t, (Uinv s *ᵥ r s) i := by
    intro i
    have hcont_i : ContinuousOn (fun s ↦ (Uinv s *ᵥ e s) i) (Set.Icc 0 t) := by
      simp only [Matrix.mulVec, dotProduct]
      refine continuousOn_finset_sum_aux _ fun j _ ↦ ?_
      have hUij : Continuous (fun s ↦ Uinv s i j) := by
        let ev : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ →L[ℝ] ℂ :=
          LinearMap.toContinuousLinearMap
            { toFun := fun B ↦ B i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        exact ev.continuous.comp hUinv_cont
      exact hUij.continuousOn.mul ((he_cont j).mono (Set.Icc_subset_Icc_right ht.2))
    have hint_i : IntervalIntegrable (fun s ↦ (Uinv s *ᵥ r s) i) MeasureTheory.volume 0 t := by
      have hcont_r : Continuous (fun s ↦ (Uinv s *ᵥ r s) i) := by
        let ev : EuclideanSpace ℂ (Fin (M + 1)) →L[ℝ] ℂ :=
          LinearMap.toContinuousLinearMap
            { toFun := fun v ↦ v.ofLp i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        exact ev.continuous.comp hUr_cont
      exact hcont_r.intervalIntegrable 0 t
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcont_i
      (fun s hs ↦ hprod_deriv s hs i) hint_i
    rw [he0, Matrix.mulVec_zero, Pi.zero_apply, sub_zero] at heq
    exact heq.symm
  have hvec_eq : WithLp.toLp 2 (Uinv t *ᵥ e t) =
      ∫ s in (0 : ℝ)..t, WithLp.toLp 2 (Uinv s *ᵥ r s) := by
    ext i
    rw [WithLp.ofLp_toLp, hftc i, ofLp_integral_eq (hUr_cont.intervalIntegrable 0 t) i]
  have hUinv_unitary : ∀ s, Uinv s ∈ Matrix.unitaryGroup (Fin (M + 1)) ℂ := fun s ↦ by
    refine exp_mem_unitary_of_mem_skewAdjoint ?_
    rw [skewAdjoint.mem_iff]
    change (φ s • opFhHat M)ᴴ = -(φ s • opFhHat M)
    have hF : (opFhHat M)ᴴ = -opFhHat M := skewAdjoint.mem_iff.mp (opFhHat_mem_skewAdjoint M)
    rw [Matrix.conjTranspose_smul, star_trivial, hF, smul_neg]
  have hr_l2_bd : ∀ s ∈ Set.Icc 0 t,
      ‖WithLp.toLp 2 (Uinv s *ᵥ r s)‖ ≤
        constC θ * gridStep M ^ (3 / 2 : ℝ) * (κ s * idealDecay κ s) := by
    intro s hs
    rw [norm_toLp_mulVec_of_mem_unitaryGroup (hUinv_unitary s)]
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, le_trans hs.2 ht.2⟩
    have hκs : 0 ≤ κ s := hκ_nn s hsT
    have hys : 0 ≤ idealDecay κ s := (idealDecay_pos κ s).le
    have hC_nn : 0 ≤ constC θ := (constC_pos hθ_pos hθ_le).le
    have hh_pos : 0 < gridStep M := gridStep_pos hM
    have hentry : ∀ i : Fin (M + 1),
        ‖r s i‖ ^ 2 ≤
          if i = Fin.last M then 0
          else (constC θ * gridStep M ^ 2 * (κ s * idealDecay κ s)) ^ 2 := by
      intro i
      by_cases hi : i = Fin.last M
      · simp [r, hi]
      · simp only [r, hi, ↓reduceIte]
        have hcor := cor_g_all_nonlast hθ_pos hθ_le hM i hi
        have hnorm_r : ‖-((θ * κ s : ℝ) : ℂ) *
            ((opFh M *ᵥ discreteProfileVec M β) i - continuousF (continuousR θ) (gridNode M i)) *
            ((idealDecay κ s : ℝ) : ℂ)‖ =
            (θ * ‖(opFh M *ᵥ discreteProfileVec M β) i -
              continuousF (continuousR θ) (gridNode M i)‖) * (κ s * idealDecay κ s) := by
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (by positivity : 0 ≤ θ * κ s), Real.norm_of_nonneg hys]
          ring
        rw [hnorm_r]
        have hle : (θ * ‖(opFh M *ᵥ discreteProfileVec M β) i -
              continuousF (continuousR θ) (gridNode M i)‖) * (κ s * idealDecay κ s) ≤
            constC θ * gridStep M ^ 2 * (κ s * idealDecay κ s) :=
          mul_le_mul_of_nonneg_right hcor (by positivity)
        exact pow_le_pow_left₀ (by positivity) hle 2
    have hsq : ‖WithLp.toLp 2 (r s)‖ ^ 2 ≤
        (constC θ * gridStep M ^ (3 / 2 : ℝ) * (κ s * idealDecay κ s)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsum_le : ∑ i : Fin (M + 1), ‖r s i‖ ^ 2 ≤
          (M : ℝ) * (constC θ * gridStep M ^ 2 * (κ s * idealDecay κ s)) ^ 2 := by
        calc ∑ i : Fin (M + 1), ‖r s i‖ ^ 2
            ≤ ∑ i : Fin (M + 1),
                if i = Fin.last M then (0 : ℝ)
                else (constC θ * gridStep M ^ 2 * (κ s * idealDecay κ s)) ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ hentry i
          _ = ((Finset.univ.erase (Fin.last M)).card : ℝ) *
                (constC θ * gridStep M ^ 2 * (κ s * idealDecay κ s)) ^ 2 := by
              rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
              have hfilt : (Finset.univ.filter fun i : Fin (M + 1) ↦ ¬i = Fin.last M) =
                  Finset.univ.erase (Fin.last M) := by
                ext i; simp [Finset.mem_erase]
              rw [hfilt]
          _ = (M : ℝ) * (constC θ * gridStep M ^ 2 * (κ s * idealDecay κ s)) ^ 2 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
              simp
      have hM_h : (M : ℝ) * (gridStep M ^ 2) ^ 2 = (gridStep M ^ (3 / 2 : ℝ)) ^ 2 := by
        have hr1 : (gridStep M ^ (3 / 2 : ℝ)) ^ 2 = gridStep M ^ (3 : ℝ) := by
          rw [← Real.rpow_natCast (gridStep M ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hh_pos.le]
          norm_num
        rw [hr1, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, gridStep_eq]
        have hM_ne : (M : ℝ) ≠ 0 := by positivity
        field_simp [hM_ne]
      calc ∑ i : Fin (M + 1), ‖r s i‖ ^ 2
          ≤ (M : ℝ) * (constC θ * gridStep M ^ 2 * (κ s * idealDecay κ s)) ^ 2 := hsum_le
        _ = ((M : ℝ) * (gridStep M ^ 2) ^ 2) * (constC θ * (κ s * idealDecay κ s)) ^ 2 := by ring
        _ = (gridStep M ^ (3 / 2 : ℝ)) ^ 2 * (constC θ * (κ s * idealDecay κ s)) ^ 2 := by
            rw [hM_h]
        _ = (constC θ * gridStep M ^ (3 / 2 : ℝ) * (κ s * idealDecay κ s)) ^ 2 := by ring
    have hrhs_nn : 0 ≤ constC θ * gridStep M ^ (3 / 2 : ℝ) * (κ s * idealDecay κ s) := by
      have : 0 ≤ gridStep M ^ (3 / 2 : ℝ) := Real.rpow_nonneg hh_pos.le _
      positivity
    nlinarith [norm_nonneg (WithLp.toLp 2 (r s))]
  have hint_ky : ∫ s in (0 : ℝ)..t, κ s * idealDecay κ s = 1 - idealDecay κ t := by
    have hftc_y := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ -idealDecay κ s)
      (f' := fun s ↦ κ s * idealDecay κ s)
      (fun s _ ↦ by
        have hd := (hasDerivAt_idealDecay hκ s).fun_neg
        simpa [neg_mul] using hd)
      ((Continuous.mul hκ (continuous_idealDecay hκ)).intervalIntegrable 0 t)
    rw [idealDecay_zero] at hftc_y
    linarith
  have hnorm_e : ‖WithLp.toLp 2 (e t)‖ ≤
      constC θ * gridStep M ^ (3 / 2 : ℝ) * (1 - idealDecay κ t) := by
    rw [← norm_toLp_mulVec_of_mem_unitaryGroup (hUinv_unitary t), hvec_eq]
    calc ‖∫ s in (0 : ℝ)..t, WithLp.toLp 2 (Uinv s *ᵥ r s)‖
        ≤ ∫ s in (0 : ℝ)..t, constC θ * gridStep M ^ (3 / 2 : ℝ) * (κ s * idealDecay κ s) :=
          norm_integral_le_of_nonneg_bound ht.1 (hUr_cont.intervalIntegrable 0 t)
            ((continuous_const.mul (hκ.mul (continuous_idealDecay hκ))).intervalIntegrable 0 t)
            hr_l2_bd
      _ = constC θ * gridStep M ^ (3 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, κ s * idealDecay κ s :=
          intervalIntegral.integral_const_mul _ _
      _ = constC θ * gridStep M ^ (3 / 2 : ℝ) * (1 - idealDecay κ t) := by rw [hint_ky]
  have h1my : 1 - idealDecay κ t ≤ 1 := by linarith [idealDecay_pos κ t]
  have hC_nn : 0 ≤ constC θ * gridStep M ^ (3 / 2 : ℝ) :=
    mul_nonneg (constC_pos hθ_pos hθ_le).le (Real.rpow_nonneg (gridStep_pos hM).le _)
  calc ‖WithLp.toLp 2 (e t)‖
      ≤ constC θ * gridStep M ^ (3 / 2 : ℝ) * (1 - idealDecay κ t) := hnorm_e
    _ ≤ constC θ * gridStep M ^ (3 / 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left h1my hC_nn
    _ = constC θ * gridStep M ^ (3 / 2 : ℝ) := mul_one _

/-- **Lemma 8 (Entrywise form)** (`lem:ex-error`, `main.tex:569-623`):
Under the hypotheses of `lem_ex_error_l2`, `‖uEx t i - u(t, p_i)‖ ≤ C(θ) h^{3/2}` for all `i`. -/
theorem lem_ex_error {M : ℕ} (hM : 0 < M) {θ T : ℝ}
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ 2 / 7)
    {κ : ℝ → ℝ} (hκ : Continuous κ) (hκ_nn : ∀ s ∈ Set.Icc 0 T, 0 ≤ κ s)
    {uEx : ℝ → Fin (M + 1) → ℂ}
    (hu_cont : ∀ i, ContinuousOn (fun s ↦ uEx s i) (Set.Icc 0 T))
    (hu0 : uEx 0 = discreteProfileVec M (betaOfTheta θ))
    (huM : ∀ s ∈ Set.Icc 0 T, uEx s (Fin.last M) = idealProfile θ κ s 1)
    (hu_ode : ∀ s ∈ Set.Ioo 0 T, ∀ i : Fin (M + 1), i ≠ Fin.last M →
      HasDerivAt (fun τ ↦ uEx τ i) (-((θ * κ s : ℝ) : ℂ) * (opFh M *ᵥ uEx s) i) s)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (i : Fin (M + 1)) :
    ‖uEx t i - idealProfile θ κ t (gridNode M i)‖ ≤ constC θ * gridStep M ^ (3 / 2 : ℝ) :=
  le_trans
    (norm_entry_le_norm_toLp (fun j ↦ uEx t j - idealProfile θ κ t (gridNode M j)) i)
    (lem_ex_error_l2 hM hθ_pos hθ_le hκ hκ_nn hu_cont hu0 huM hu_ode ht)

/-- Existence of the smooth boundary-forced reference solution `uEx` of Lemma 8 & Lemma 10. -/
theorem exists_boundaryForcedSol {M : ℕ} (hM : 0 < M) {θ : ℝ}
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ 2 / 7) {κ : ℝ → ℝ} (hκ : Continuous κ) :
    ∃ uEx : ℝ → Fin (M + 1) → ℂ,
      (∀ i, Continuous (fun s ↦ uEx s i)) ∧
      uEx 0 = discreteProfileVec M (betaOfTheta θ) ∧
      (∀ s, uEx s (Fin.last M) = idealProfile θ κ s 1) ∧
      (∀ s, ∀ i : Fin (M + 1), i ≠ Fin.last M →
        HasDerivAt (fun τ ↦ uEx τ i) (-((θ * κ s : ℝ) : ℂ) * (opFh M *ᵥ uEx s) i) s) := by
  set β : ℝ := betaOfTheta θ
  have hβ : 3 ≤ β := three_le_betaOfTheta hθ_pos hθ_le
  set r : ℝ → Fin (M + 1) → ℂ := fun s i ↦
    if i = Fin.last M then 0
    else -((θ * κ s : ℝ) : ℂ) *
      ((opFh M *ᵥ discreteProfileVec M β) i - continuousF (continuousR θ) (gridNode M i)) *
      ((idealDecay κ s : ℝ) : ℂ)
  set φ : ℝ → ℝ := fun s ↦ θ * ∫ τ in (0 : ℝ)..s, κ τ
  set Uinv : ℝ → Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ := fun s ↦ NormedSpace.exp (φ s • opFhHat M)
  set U : ℝ → Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ := fun s ↦ NormedSpace.exp ((-φ s) • opFhHat M)
  have hφ_deriv : ∀ s, HasDerivAt φ (θ * κ s) s := fun s ↦
    (hasDerivAt_integral_right hκ s).const_mul θ
  have hUinv_deriv : ∀ s, HasDerivAt Uinv (((θ * κ s) • opFhHat M) * Uinv s) s := fun s ↦
    hasDerivAt_exp_real_smul (opFhHat M) (hφ_deriv s)
  have hU_deriv : ∀ s, HasDerivAt U (((-(θ * κ s)) • opFhHat M) * U s) s := fun s ↦
    hasDerivAt_exp_real_smul (opFhHat M) (hφ_deriv s).neg
  have hU_cont : Continuous U := continuous_iff_continuousAt.mpr fun s ↦ (hU_deriv s).continuousAt
  have hUinv_cont : Continuous Uinv :=
    continuous_iff_continuousAt.mpr fun s ↦ (hUinv_deriv s).continuousAt
  have hr_cont : ∀ i, Continuous (fun s ↦ r s i) := fun i ↦ by
    by_cases hi : i = Fin.last M
    · simp only [r, hi, ↓reduceIte]; exact continuous_const
    · simp only [r, hi, ↓reduceIte]
      exact ((Complex.continuous_ofReal.comp (continuous_const.mul hκ)).neg.mul
        continuous_const).mul (Complex.continuous_ofReal.comp (continuous_idealDecay hκ))
  have hUr_cont : ∀ j, Continuous (fun s ↦ (Uinv s *ᵥ r s) j) := fun j ↦ by
    simp only [Matrix.mulVec, dotProduct]
    refine continuous_finset_sum_aux _ fun k _ ↦ ?_
    let ev : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ →L[ℝ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun B ↦ B j k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact (ev.continuous.comp hUinv_cont).mul (hr_cont k)
  set I : ℝ → Fin (M + 1) → ℂ := fun t j ↦ ∫ s in (0 : ℝ)..t, (Uinv s *ᵥ r s) j
  set e : ℝ → Fin (M + 1) → ℂ := fun t ↦ U t *ᵥ I t
  set uEx : ℝ → Fin (M + 1) → ℂ := fun t i ↦ idealProfile θ κ t (gridNode M i) + e t i
  have hI_deriv : ∀ t j, HasDerivAt (fun s ↦ I s j) ((Uinv t *ᵥ r t) j) t := fun t j ↦
    intervalIntegral.integral_hasDerivAt_right ((hUr_cont j).intervalIntegrable 0 t)
      ((hUr_cont j).stronglyMeasurableAtFilter _ _) (hUr_cont j).continuousAt
  have hUUinv : ∀ t, U t * Uinv t = 1 := fun t ↦ by
    simpa [U, Uinv, neg_smul] using exp_neg_mul_exp_eq_one (φ t • opFhHat M)
  have he_deriv : ∀ t i,
      HasDerivAt (fun s ↦ e s i)
        (-((θ * κ t : ℝ) : ℂ) * (opFhHat M *ᵥ e t) i + r t i) t := by
    intro t i
    have hd := hasDerivAt_mulVec_apply (hU_deriv t) (hI_deriv t) i
    convert hd using 1
    have h1 : (((-(θ * κ t)) • opFhHat M * U t) *ᵥ I t) i =
        -((θ * κ t : ℝ) : ℂ) * (opFhHat M *ᵥ e t) i := by
      rw [Matrix.smul_mul, Matrix.smul_mulVec, Pi.smul_apply, Matrix.mulVec_mulVec,
        Complex.real_smul]
      simp
    have h2 : (U t *ᵥ (Uinv t *ᵥ r t)) i = r t i := by
      rw [Matrix.mulVec_mulVec, hUUinv t, Matrix.one_mulVec]
    rw [h1, h2]
  have hU_last : ∀ j, (opFhHat M) (Fin.last M) j = 0 := fun j ↦ by
    rw [opFhHat_eq, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Matrix.mul_apply]
    have hzero : ∀ l, projP M (Fin.last M) l = 0 := fun l ↦ by
      rw [projP_apply]
      by_cases hl : Fin.last M = l
      · subst hl; simp
      · simp [hl]
    simp [hzero]
  have heM : ∀ t, e t (Fin.last M) = 0 := by
    intro t
    have hrow : ∀ s, HasDerivAt (fun τ ↦ e τ (Fin.last M)) 0 s := fun s ↦ by
      have hd := he_deriv s (Fin.last M)
      have hhat0 : (opFhHat M *ᵥ e s) (Fin.last M) = 0 := by
        simp [Matrix.mulVec, dotProduct, hU_last]
      have hr0 : r s (Fin.last M) = 0 := by simp [r]
      simpa [hhat0, hr0] using hd
    have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hrow s).differentiableAt)
      (fun s ↦ (hrow s).deriv) t 0
    have he0 : e 0 (Fin.last M) = 0 := by
      have hI0 : I 0 = 0 := by ext j; simp [I]
      simp [e, hI0]
    rw [hconst, he0]
  refine ⟨uEx, ?_, ?_, ?_, ?_⟩
  · intro i
    have h1 : Continuous (fun s ↦ idealProfile θ κ s (gridNode M i)) := by
      simp_rw [idealProfile_eq]
      exact (Complex.continuous_ofReal.comp (continuous_idealDecay hκ)).mul continuous_const
    have h2 : Continuous (fun s ↦ e s i) :=
      continuous_iff_continuousAt.mpr fun s ↦ (he_deriv s i).continuousAt
    exact h1.add h2
  · ext i
    have hI0 : I 0 = 0 := by ext j; simp [I]
    simp [uEx, e, hI0, idealProfile_eq, idealDecay_zero, discreteProfileVec_apply,
      continuousR_apply, β]
  · intro s
    simp [uEx, gridNode_last hM, heM s]
  · intro s i hi
    have h1 : HasDerivAt (fun τ ↦ idealProfile θ κ τ (gridNode M i))
        (-((θ * κ s : ℝ) : ℂ) * continuousF (idealProfile θ κ s) (gridNode M i)) s := by
      rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
      · have hi_eq : i = 0 := Fin.ext hi0
        subst hi_eq
        have h0 : (0 : ℝ) ^ β = 0 := Real.zero_rpow (by linarith)
        have hfn : (fun τ ↦ idealProfile θ κ τ (gridNode M 0)) = fun _ ↦ (0 : ℂ) := by
          funext τ; simp [idealProfile_eq, continuousR_apply, gridNode_zero, h0, β]
        have hF0 : continuousF (idealProfile θ κ s) (gridNode M 0) = 0 := by
          rw [continuousF_apply, gridNode_zero, idealProfile_eq, continuousR_apply]
          simp [h0, β]
        rw [hfn, hF0, mul_zero]
        exact hasDerivAt_const s 0
      · have hp_pos : 0 < gridNode M i := by
          rw [gridNode_eq]
          have : (0 : ℝ) < i.val := by exact_mod_cast hipos
          have : (0 : ℝ) < M := by positivity
          positivity
        exact (idealProfile_solves_pde hθ_pos.ne' hκ hp_pos s).2
    have hsum := h1.fun_add (he_deriv s i)
    have hFu : continuousF (idealProfile θ κ s) (gridNode M i) =
        ((idealDecay κ s : ℝ) : ℂ) * continuousF (continuousR θ) (gridNode M i) := by
      rw [continuousF_apply, continuousF_apply]
      have hfn : idealProfile θ κ s =
          fun x ↦ ((idealDecay κ s : ℝ) : ℂ) * continuousR θ x := by
        funext x; exact idealProfile_eq θ κ s x
      rw [hfn, deriv_const_mul_field]
      ring
    have hvec_u : (fun j ↦ idealProfile θ κ s (gridNode M j)) =
        ((idealDecay κ s : ℝ) : ℂ) • discreteProfileVec M β := by
      ext j
      rw [idealProfile_eq, continuousR_apply, Pi.smul_apply, discreteProfileVec_apply,
        smul_eq_mul]
    have hsplit : (opFh M *ᵥ uEx s) i =
        ((idealDecay κ s : ℝ) : ℂ) * (opFh M *ᵥ discreteProfileVec M β) i +
          (opFh M *ᵥ e s) i := by
      have hdecomp : uEx s = ((idealDecay κ s : ℝ) : ℂ) • discreteProfileVec M β + e s := by
        ext j
        have hj := congrFun hvec_u j
        simpa [uEx] using hj
      rw [hdecomp, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
    have hhat : (opFhHat M *ᵥ e s) i = (opFh M *ᵥ e s) i := by
      rw [opFhHat_mulVec_of_last_zero (heM s)]
      simp [hi]
    convert hsum using 1
    rw [hsplit, hFu, hhat]
    simp only [r, hi, ↓reduceIte]
    ring

/-- Implemented discrete ancillary profile `u^d(t) = exp(-(θ ∫₀ᵗ κ) F_h) g` (`eq:ud-ode`). -/
noncomputable def discreteProfileSol (M : ℕ) (θ : ℝ) (κ : ℝ → ℝ) (t : ℝ) : Fin (M + 1) → ℂ :=
  NormedSpace.exp ((-(θ * ∫ τ in (0 : ℝ)..t, κ τ)) • opFh M) *ᵥ
    discreteProfileVec M (betaOfTheta θ)

theorem discreteProfileSol_eq (M : ℕ) (θ : ℝ) (κ : ℝ → ℝ) (t : ℝ) :
    discreteProfileSol M θ κ t =
      NormedSpace.exp ((-(θ * ∫ τ in (0 : ℝ)..t, κ τ)) • opFh M) *ᵥ
        discreteProfileVec M (betaOfTheta θ) := by
  unfold discreteProfileSol; rfl

theorem discreteProfileSol_zero (M : ℕ) (θ : ℝ) (κ : ℝ → ℝ) :
    discreteProfileSol M θ κ 0 = discreteProfileVec M (betaOfTheta θ) := by
  rw [discreteProfileSol_eq]
  simp [NormedSpace.exp_zero]

theorem hasDerivAt_discreteProfileSol (M : ℕ) (θ : ℝ) {κ : ℝ → ℝ} (hκ : Continuous κ) (t : ℝ)
    (i : Fin (M + 1)) :
    HasDerivAt (fun s ↦ discreteProfileSol M θ κ s i)
      (-((θ * κ t : ℝ) : ℂ) * (opFh M *ᵥ discreteProfileSol M θ κ t) i) t := by
  have hf : HasDerivAt (fun s ↦ -(θ * ∫ τ in (0 : ℝ)..s, κ τ)) (-(θ * κ t)) t :=
    ((hasDerivAt_integral_right hκ t).const_mul θ).neg
  have hexp := hasDerivAt_exp_real_smul (opFh M) hf
  have hd := hasDerivAt_mulVec_apply hexp
    (fun j ↦ hasDerivAt_const t (discreteProfileVec M (betaOfTheta θ) j)) i
  have hfn : (fun s ↦ discreteProfileSol M θ κ s i) =
      fun s ↦ (NormedSpace.exp ((-(θ * ∫ τ in (0 : ℝ)..s, κ τ)) • opFh M) *ᵥ
        discreteProfileVec M (betaOfTheta θ)) i := by
    funext s; rw [discreteProfileSol_eq]
  rw [hfn]
  convert hd using 1
  have hz : (fun _ : Fin (M + 1) ↦ (0 : ℂ)) = 0 := rfl
  rw [hz, Matrix.mulVec_zero, Pi.zero_apply, add_zero, Matrix.smul_mul, Matrix.smul_mulVec,
    Pi.smul_apply, ← Matrix.mulVec_mulVec, Complex.real_smul, ← discreteProfileSol_eq]
  push_cast
  ring

/-- **Lemma 10** (`lem:bdry-mismatch`, `eq:delta-final`, `main.tex:657-741`):
For any boundary-forced reference `uEx` solving the interior ODE with `uEx 0 = g` and
`uEx t M = u(t, 1)` on `[0, T]`, if `0 < θ ≤ 2/7`, `M ≥ 1`, `0 ≤ T`, `0 ≤ κ(s) ≤ K_max` on
`[0, T]`, and `θ K_max T ≤ 1 / (8 e)`, then for every `i ≤ 3M / 4`,
`‖uEx T i - u^d_i(T)‖ ≤ (2 + M (1 + C(θ) h^{3/2}) / (8 e)) 2^{-M/4}`. -/
theorem lem_bdry_mismatch {M : ℕ} (hM : 0 < M) {θ T Kmax : ℝ}
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ 2 / 7) (hT : 0 ≤ T) (hKmax_nn : 0 ≤ Kmax)
    (hstep : θ * Kmax * T ≤ 1 / (8 * Real.exp 1))
    {κ : ℝ → ℝ} (hκ : Continuous κ)
    (hκ_nn : ∀ s ∈ Set.Icc 0 T, 0 ≤ κ s)
    (hκ_le : ∀ s ∈ Set.Icc 0 T, κ s ≤ Kmax)
    {uEx : ℝ → Fin (M + 1) → ℂ}
    (hu_cont : ∀ i, ContinuousOn (fun s ↦ uEx s i) (Set.Icc 0 T))
    (hu0 : uEx 0 = discreteProfileVec M (betaOfTheta θ))
    (huM : ∀ s ∈ Set.Icc 0 T, uEx s (Fin.last M) = idealProfile θ κ s 1)
    (hu_ode : ∀ s ∈ Set.Ioo 0 T, ∀ i : Fin (M + 1), i ≠ Fin.last M →
      HasDerivAt (fun τ ↦ uEx τ i) (-((θ * κ s : ℝ) : ℂ) * (opFh M *ᵥ uEx s) i) s)
    {i : Fin (M + 1)} (hi : (i.val : ℝ) ≤ 3 * (M : ℝ) / 4) :
    ‖uEx T i - discreteProfileSol M θ κ T i‖ ≤
      (2 + (M : ℝ) * (1 + constC θ * gridStep M ^ (3 / 2 : ℝ)) / (8 * Real.exp 1)) *
        (2 : ℝ) ^ (-(M : ℝ) / 4) := by
  set β : ℝ := betaOfTheta θ
  have hβ : 3 ≤ β := three_le_betaOfTheta hθ_pos hθ_le
  set δ : ℝ → Fin (M + 1) → ℂ := fun s j ↦ uEx s j - discreteProfileSol M θ κ s j
  set b : ℝ → ℂ := fun s ↦
    -((κ s : ℝ) : ℂ) * ((idealDecay κ s : ℝ) : ℂ) -
      ((θ * κ s : ℝ) : ℂ) * (((2 * (M : ℝ) - 1) / 4 : ℝ) : ℂ) * uEx s ⟨M - 1, by omega⟩
  set bVec : ℝ → Fin (M + 1) → ℂ := fun s j ↦ if j = Fin.last M then b s else 0
  set φ : ℝ → ℝ := fun s ↦ θ * ∫ τ in (0 : ℝ)..s, κ τ
  set Vinv : ℝ → Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ := fun s ↦ NormedSpace.exp (φ s • opFh M)
  set V : ℝ → Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ := fun s ↦ NormedSpace.exp ((-φ s) • opFh M)
  have hφ_deriv : ∀ s, HasDerivAt φ (θ * κ s) s := fun s ↦
    (hasDerivAt_integral_right hκ s).const_mul θ
  have hVinv_deriv : ∀ s, HasDerivAt Vinv (((θ * κ s) • opFh M) * Vinv s) s := fun s ↦
    hasDerivAt_exp_real_smul (opFh M) (hφ_deriv s)
  have hVinv_cont : Continuous Vinv :=
    continuous_iff_continuousAt.mpr fun s ↦ (hVinv_deriv s).continuousAt
  have hδ0 : δ 0 = 0 := by ext j; simp [δ, hu0, discreteProfileSol_zero, β]
  have hδ_ode : ∀ s ∈ Set.Ioo 0 T, ∀ j : Fin (M + 1),
      HasDerivAt (fun τ ↦ δ τ j)
        (-((θ * κ s : ℝ) : ℂ) * (opFh M *ᵥ δ s) j + bVec s j) s := by
    intro s hs j
    have hud := hasDerivAt_discreteProfileSol M θ hκ s j
    by_cases hj : j = Fin.last M
    · subst hj
      have huM_ev : (fun τ ↦ uEx τ (Fin.last M)) =ᶠ[nhds s] fun τ ↦ ((idealDecay κ τ : ℝ) : ℂ) := by
        filter_upwards [IsOpen.mem_nhds isOpen_Ioo hs] with τ hτ
        rw [huM τ (Set.Ioo_subset_Icc_self hτ), idealProfile_eq, continuousR_apply, Real.one_rpow,
          Complex.ofReal_one, mul_one]
      have huM_d : HasDerivAt (fun τ ↦ uEx τ (Fin.last M))
          (-((κ s : ℝ) : ℂ) * ((idealDecay κ s : ℝ) : ℂ)) s := by
        have hy := (hasDerivAt_idealDecay hκ s).ofReal_comp
        have hy' : HasDerivAt (fun τ ↦ ((idealDecay κ τ : ℝ) : ℂ))
            (-((κ s : ℝ) : ℂ) * ((idealDecay κ s : ℝ) : ℂ)) s := by
          convert hy using 1; push_cast; ring
        exact hy'.congr_of_eventuallyEq huM_ev
      have hsub := huM_d.fun_sub hud
      convert hsub using 1
      rw [opFh_mulVec_last hM (δ s), opFh_mulVec_last hM (discreteProfileSol M θ κ s)]
      simp only [bVec, b, δ, ↓reduceIte]
      push_cast
      ring
    · have hsub := (hu_ode s hs j hj).fun_sub hud
      convert hsub using 1
      have hlin : (opFh M *ᵥ δ s) j =
          (opFh M *ᵥ uEx s) j - (opFh M *ᵥ discreteProfileSol M θ κ s) j := by
        have hδ_eq : δ s = uEx s - discreteProfileSol M θ κ s := rfl
        rw [hδ_eq, Matrix.mulVec_sub, Pi.sub_apply]
      simp only [bVec, hj, ↓reduceIte, add_zero, hlin]
      ring
  have hprod_deriv : ∀ s ∈ Set.Ioo 0 T, ∀ j : Fin (M + 1),
      HasDerivAt (fun τ ↦ (Vinv τ *ᵥ δ τ) j) ((Vinv s *ᵥ bVec s) j) s := by
    intro s hs j
    have hd := hasDerivAt_mulVec_apply (hVinv_deriv s) (hδ_ode s hs) j
    have hcomm : opFh M * Vinv s = Vinv s * opFh M :=
      (Commute.smul_right rfl (φ s)).exp_right.eq
    have hcancel : ((((θ * κ s) • opFh M) * Vinv s) *ᵥ δ s) j +
        (Vinv s *ᵥ fun k ↦ -((θ * κ s : ℝ) : ℂ) * (opFh M *ᵥ δ s) k + bVec s k) j =
        (Vinv s *ᵥ bVec s) j := by
      have hv_split : (fun k ↦ -((θ * κ s : ℝ) : ℂ) * (opFh M *ᵥ δ s) k + bVec s k) =
          -((θ * κ s : ℝ) : ℂ) • (opFh M *ᵥ δ s) + bVec s := by ext k; simp
      rw [hv_split, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, smul_mul_assoc, hcomm]
      have hsm : (((θ * κ s) • (Vinv s * opFh M)) *ᵥ δ s) j =
          ((θ * κ s : ℝ) : ℂ) * (Vinv s *ᵥ (opFh M *ᵥ δ s)) j := by
        rw [Matrix.smul_mulVec, Pi.smul_apply, Matrix.mulVec_mulVec, Complex.real_smul]
      rw [hsm]
      ring
    rw [hcancel] at hd
    exact hd
  have hδ_cont : ∀ j, ContinuousOn (fun s ↦ δ s j) (Set.Icc 0 T) := fun j ↦
    (hu_cont j).sub (continuous_iff_continuousAt.mpr
      fun s ↦ (hasDerivAt_discreteProfileSol M θ hκ s j).continuousAt).continuousOn
  have hb_cont : ContinuousOn b (Set.Icc 0 T) := by
    refine (((Complex.continuous_ofReal.comp hκ).neg.mul
      (Complex.continuous_ofReal.comp (continuous_idealDecay hκ))).continuousOn).sub ?_
    exact (((Complex.continuous_ofReal.comp (continuous_const.mul hκ)).mul
      continuous_const).continuousOn).mul (hu_cont ⟨M - 1, by omega⟩)
  have hVb_cont : ∀ j, ContinuousOn (fun s ↦ (Vinv s *ᵥ bVec s) j) (Set.Icc 0 T) := fun j ↦ by
    have heq : (fun s ↦ (Vinv s *ᵥ bVec s) j) = fun s ↦ Vinv s j (Fin.last M) * b s := by
      funext s
      simp [Matrix.mulVec, dotProduct, bVec]
    rw [heq]
    let ev : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ →L[ℝ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun B ↦ B j (Fin.last M), map_add' := fun _ _ ↦ rfl,
          map_smul' := fun _ _ ↦ rfl }
    exact (ev.continuous.comp hVinv_cont).continuousOn.mul hb_cont
  have hftc : ∀ j, (Vinv T *ᵥ δ T) j = ∫ s in (0 : ℝ)..T, (Vinv s *ᵥ bVec s) j := by
    intro j
    have hcont_j : ContinuousOn (fun s ↦ (Vinv s *ᵥ δ s) j) (Set.Icc 0 T) := by
      simp only [Matrix.mulVec, dotProduct]
      refine continuousOn_finset_sum_aux _ fun k _ ↦ ?_
      let ev : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ →L[ℝ] ℂ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun B ↦ B j k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      exact (ev.continuous.comp hVinv_cont).continuousOn.mul (hδ_cont k)
    have hint_j : IntervalIntegrable (fun s ↦ (Vinv s *ᵥ bVec s) j) MeasureTheory.volume 0 T :=
      ((hVb_cont j).mono (by rw [Set.uIcc_of_le hT])).intervalIntegrable
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hcont_j
      (fun s hs ↦ hprod_deriv s hs j) hint_j
    rw [hδ0, Matrix.mulVec_zero, Pi.zero_apply, sub_zero] at heq
    exact heq.symm
  have hδT_i : δ T i =
      ∫ s in (0 : ℝ)..T, NormedSpace.exp ((-(φ T - φ s)) • opFh M) i (Fin.last M) * b s := by
    have hV_cancel : δ T i = (V T *ᵥ (Vinv T *ᵥ δ T)) i := by
      rw [Matrix.mulVec_mulVec]
      have : V T * Vinv T = 1 := by
        simpa [V, Vinv, neg_smul] using exp_neg_mul_exp_eq_one (φ T • opFh M)
      rw [this, Matrix.one_mulVec]
    rw [hV_cancel, Matrix.mulVec, dotProduct]
    simp_rw [hftc, ← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral_finset_sum_aux Finset.univ (fun j _ ↦
      (((hVb_cont j).mono (by rw [Set.uIcc_of_le hT])).intervalIntegrable).const_mul (V T i j))]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hmul_row : ∑ j : Fin (M + 1), V T i j * (Vinv s *ᵥ bVec s) j =
        (V T * Vinv s) i (Fin.last M) * b s := by
      have h1 : ∀ j, (Vinv s *ᵥ bVec s) j = Vinv s j (Fin.last M) * b s := fun j ↦ by
        simp [Matrix.mulVec, dotProduct, bVec]
      simp_rw [h1, ← mul_assoc, ← Finset.sum_mul]
      rfl
    rw [hmul_row]
    have hexp_comb : V T * Vinv s = NormedSpace.exp ((-(φ T - φ s)) • opFh M) := by
      rw [← exp_add_real_smul (-φ T) (φ s) (opFh M)]
      congr 2; ring
    rw [hexp_comb]
  have hker_bd : ∀ s ∈ Set.Icc 0 T,
      ‖NormedSpace.exp ((-(φ T - φ s)) • opFh M) i (Fin.last M)‖ ≤
        2 * (2 : ℝ) ^ (-(M : ℝ) / 4) := by
    intro s hs
    refine exp_opFh_entry_last_bound hM ?_ hi
    have hdiff : φ T - φ s = θ * ∫ τ in s..T, κ τ := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hκ.intervalIntegrable (μ := MeasureTheory.volume) 0 s)
        (hκ.intervalIntegrable (μ := MeasureTheory.volume) s T)
      unfold φ
      rw [← hadd]
      ring
    have hint_nn : 0 ≤ ∫ τ in s..T, κ τ :=
      intervalIntegral.integral_nonneg hs.2 fun τ hτ ↦ hκ_nn τ ⟨le_trans hs.1 hτ.1, hτ.2⟩
    have hint_le : ∫ τ in s..T, κ τ ≤ Kmax * (T - s) := by
      calc ∫ τ in s..T, κ τ
          ≤ ∫ _ in s..T, Kmax :=
            intervalIntegral.integral_mono_on hs.2 (hκ.intervalIntegrable s T)
              intervalIntegrable_const fun τ hτ ↦ hκ_le τ ⟨le_trans hs.1 hτ.1, hτ.2⟩
        _ = Kmax * (T - s) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [abs_neg, hdiff, abs_of_nonneg (mul_nonneg hθ_pos.le hint_nn)]
    have hKTs : Kmax * (T - s) ≤ Kmax * T := by nlinarith [hs.1]
    calc θ * ∫ τ in s..T, κ τ
        ≤ θ * (Kmax * (T - s)) := mul_le_mul_of_nonneg_left hint_le hθ_pos.le
      _ ≤ θ * (Kmax * T) := mul_le_mul_of_nonneg_left hKTs hθ_pos.le
      _ = θ * Kmax * T := by ring
      _ ≤ 1 / (8 * Real.exp 1) := hstep
  have hb_bd : ∀ s ∈ Set.Icc 0 T,
      ‖b s‖ ≤ κ s * idealDecay κ s +
        (θ * ((M : ℝ) / 2) * Kmax * (1 + constC θ * gridStep M ^ (3 / 2 : ℝ))) := by
    intro s hs
    have hκs : 0 ≤ κ s := hκ_nn s hs
    have hκs_le : κ s ≤ Kmax := hκ_le s hs
    have hys_pos : 0 < idealDecay κ s := idealDecay_pos κ s
    have hys_le1 : idealDecay κ s ≤ 1 := idealDecay_le_one hs.1 fun τ hτ ↦
      hκ_nn τ ⟨hτ.1, le_trans hτ.2 hs.2⟩
    have hu_err := lem_ex_error hM hθ_pos hθ_le hκ hκ_nn hu_cont hu0 huM hu_ode hs
      ⟨M - 1, by omega⟩
    have hu_ideal_le : ‖idealProfile θ κ s (gridNode M ⟨M - 1, by omega⟩)‖ ≤ 1 := by
      rw [idealProfile_eq, continuousR_apply, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hys_pos.le,
        Real.norm_of_nonneg (Real.rpow_nonneg (gridNode_nonneg M _) _)]
      have hp_le : gridNode M ⟨M - 1, by omega⟩ ^ β ≤ 1 :=
        Real.rpow_le_one (gridNode_nonneg M _) (gridNode_le_one hM _) (by linarith)
      nlinarith
    have hu_norm : ‖uEx s ⟨M - 1, by omega⟩‖ ≤ 1 + constC θ * gridStep M ^ (3 / 2 : ℝ) := by
      have htri := norm_sub_norm_le (uEx s ⟨M - 1, by omega⟩)
        (idealProfile θ κ s (gridNode M ⟨M - 1, by omega⟩))
      linarith
    have hM_coeff : (2 * (M : ℝ) - 1) / 4 ≤ (M : ℝ) / 2 := by linarith
    have hM_coeff_nn : 0 ≤ (2 * (M : ℝ) - 1) / 4 := by
      have : (1 : ℝ) ≤ M := by exact_mod_cast hM
      linarith
    have hC_nn : 0 ≤ constC θ * gridStep M ^ (3 / 2 : ℝ) :=
      mul_nonneg (constC_pos hθ_pos hθ_le).le (Real.rpow_nonneg (gridStep_pos hM).le _)
    calc ‖b s‖
        ≤ ‖-((κ s : ℝ) : ℂ) * ((idealDecay κ s : ℝ) : ℂ)‖ +
            ‖((θ * κ s : ℝ) : ℂ) * (((2 * (M : ℝ) - 1) / 4 : ℝ) : ℂ) *
              uEx s ⟨M - 1, by omega⟩‖ := norm_sub_le _ _
      _ = κ s * idealDecay κ s +
            θ * κ s * ((2 * (M : ℝ) - 1) / 4) * ‖uEx s ⟨M - 1, by omega⟩‖ := by
          rw [norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg hκs, Real.norm_of_nonneg hys_pos.le,
            norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (by positivity : 0 ≤ θ * κ s), Real.norm_of_nonneg hM_coeff_nn]
      _ ≤ κ s * idealDecay κ s +
            θ * Kmax * ((M : ℝ) / 2) * (1 + constC θ * gridStep M ^ (3 / 2 : ℝ)) := by
          gcongr
      _ = κ s * idealDecay κ s +
            θ * ((M : ℝ) / 2) * Kmax * (1 + constC θ * gridStep M ^ (3 / 2 : ℝ)) := by ring
  have hint_ky : ∫ s in (0 : ℝ)..T, κ s * idealDecay κ s = 1 - idealDecay κ T := by
    have hftc_y := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ -idealDecay κ s)
      (f' := fun s ↦ κ s * idealDecay κ s)
      (fun s _ ↦ by simpa [neg_mul] using (hasDerivAt_idealDecay hκ s).fun_neg)
      ((Continuous.mul hκ (continuous_idealDecay hκ)).intervalIntegrable 0 T)
    rw [idealDecay_zero] at hftc_y
    linarith
  have hint_lhs_cont : ContinuousOn
      (fun s ↦ NormedSpace.exp ((-(φ T - φ s)) • opFh M) i (Fin.last M) * b s) (Set.Icc 0 T) := by
    have hexp_cont :
        Continuous (fun s ↦ NormedSpace.exp ((-(φ T - φ s)) • opFh M) i (Fin.last M)) := by
      have hd : ∀ s, HasDerivAt (fun τ ↦ NormedSpace.exp ((-(φ T - φ τ)) • opFh M))
          (((θ * κ s) • opFh M) * NormedSpace.exp ((-(φ T - φ s)) • opFh M)) s := fun s ↦ by
        have hfs : HasDerivAt (fun τ ↦ -(φ T - φ τ)) (θ * κ s) s := by
          simpa using ((hasDerivAt_const s (φ T)).fun_sub (hφ_deriv s)).fun_neg
        exact hasDerivAt_exp_real_smul (opFh M) hfs
      let ev : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ →L[ℝ] ℂ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun B ↦ B i (Fin.last M), map_add' := fun _ _ ↦ rfl,
            map_smul' := fun _ _ ↦ rfl }
      exact ev.continuous.comp (continuous_iff_continuousAt.mpr fun s ↦ (hd s).continuousAt)
    exact hexp_cont.continuousOn.mul hb_cont
  have hC_nn : 0 ≤ constC θ * gridStep M ^ (3 / 2 : ℝ) :=
    mul_nonneg (constC_pos hθ_pos hθ_le).le (Real.rpow_nonneg (gridStep_pos hM).le _)
  have h2pow_nn : 0 ≤ (2 : ℝ) ^ (-(M : ℝ) / 4) := Real.rpow_nonneg (by norm_num) _
  have hint_b_le : ∫ s in (0 : ℝ)..T,
      (κ s * idealDecay κ s +
        θ * ((M : ℝ) / 2) * Kmax * (1 + constC θ * gridStep M ^ (3 / 2 : ℝ))) ≤
      1 + (1 / 2 : ℝ) * (1 / (8 * Real.exp 1)) * (M : ℝ) *
        (1 + constC θ * gridStep M ^ (3 / 2 : ℝ)) := by
    have hky_int : IntervalIntegrable (fun s ↦ κ s * idealDecay κ s) MeasureTheory.volume 0 T :=
      (hκ.mul (continuous_idealDecay hκ)).intervalIntegrable 0 T
    rw [intervalIntegral.integral_add hky_int intervalIntegrable_const, hint_ky,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have h1my : 1 - idealDecay κ T ≤ 1 := by linarith [idealDecay_pos κ T]
    have hterm2 : T * (θ * ((M : ℝ) / 2) * Kmax * (1 + constC θ * gridStep M ^ (3 / 2 : ℝ))) ≤
        (1 / 2 : ℝ) * (1 / (8 * Real.exp 1)) * (M : ℝ) *
          (1 + constC θ * gridStep M ^ (3 / 2 : ℝ)) := by
      have hre : T * (θ * ((M : ℝ) / 2) * Kmax * (1 + constC θ * gridStep M ^ (3 / 2 : ℝ))) =
          (1 / 2 : ℝ) * (θ * Kmax * T) * (M : ℝ) *
            (1 + constC θ * gridStep M ^ (3 / 2 : ℝ)) := by ring
      rw [hre]
      gcongr
    linarith
  change ‖δ T i‖ ≤ _
  rw [hδT_i]
  calc ‖∫ s in (0 : ℝ)..T, NormedSpace.exp ((-(φ T - φ s)) • opFh M) i (Fin.last M) * b s‖
      ≤ ∫ s in (0 : ℝ)..T,
          (2 * (2 : ℝ) ^ (-(M : ℝ) / 4)) *
            (κ s * idealDecay κ s +
              θ * ((M : ℝ) / 2) * Kmax * (1 + constC θ * gridStep M ^ (3 / 2 : ℝ))) := by
        refine norm_integral_le_of_nonneg_bound hT
          ((hint_lhs_cont.mono (by rw [Set.uIcc_of_le hT])).intervalIntegrable)
          ((continuous_const.mul
            ((hκ.mul (continuous_idealDecay hκ)).add continuous_const)).intervalIntegrable 0 T)
          fun s hs ↦ ?_
        rw [norm_mul]
        exact mul_le_mul (hker_bd s hs) (hb_bd s hs) (norm_nonneg _) (by positivity)
    _ = (2 * (2 : ℝ) ^ (-(M : ℝ) / 4)) *
          ∫ s in (0 : ℝ)..T,
            (κ s * idealDecay κ s +
              θ * ((M : ℝ) / 2) * Kmax * (1 + constC θ * gridStep M ^ (3 / 2 : ℝ))) :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ (2 * (2 : ℝ) ^ (-(M : ℝ) / 4)) *
          (1 + (1 / 2 : ℝ) * (1 / (8 * Real.exp 1)) * (M : ℝ) *
            (1 + constC θ * gridStep M ^ (3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hint_b_le (by positivity)
    _ = (2 + (M : ℝ) * (1 + constC θ * gridStep M ^ (3 / 2 : ℝ)) / (8 * Real.exp 1)) *
          (2 : ℝ) ^ (-(M : ℝ) / 4) := by ring

/-- Combined scalar ancilla profile error bound (`main.tex:745`). -/
theorem scalar_ancilla_error_bound {M : ℕ} (hM : 0 < M) {θ T Kmax : ℝ}
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ 2 / 7) (hT : 0 ≤ T) (hKmax_nn : 0 ≤ Kmax)
    (hstep : θ * Kmax * T ≤ 1 / (8 * Real.exp 1))
    {κ : ℝ → ℝ} (hκ : Continuous κ)
    (hκ_nn : ∀ s ∈ Set.Icc 0 T, 0 ≤ κ s)
    (hκ_le : ∀ s ∈ Set.Icc 0 T, κ s ≤ Kmax)
    {i : Fin (M + 1)} (hi : (i.val : ℝ) ≤ 3 * (M : ℝ) / 4) :
    ‖idealProfile θ κ T (gridNode M i) - discreteProfileSol M θ κ T i‖ ≤
      constC θ * gridStep M ^ (3 / 2 : ℝ) +
        (2 + (M : ℝ) * (1 + constC θ * gridStep M ^ (3 / 2 : ℝ)) / (8 * Real.exp 1)) *
          (2 : ℝ) ^ (-(M : ℝ) / 4) := by
  obtain ⟨uEx, hu_cont, hu0, huM, hu_ode⟩ := exists_boundaryForcedSol hM hθ_pos hθ_le hκ
  have h1 := lem_ex_error hM hθ_pos hθ_le hκ hκ_nn (fun j ↦ (hu_cont j).continuousOn) hu0
    (fun s _ ↦ huM s) (fun s _ j hj ↦ hu_ode s j hj) ⟨hT, le_rfl⟩ i
  have h2 := lem_bdry_mismatch hM hθ_pos hθ_le hT hKmax_nn hstep hκ hκ_nn hκ_le
    (fun j ↦ (hu_cont j).continuousOn) hu0 (fun s _ ↦ huM s)
    (fun s _ j hj ↦ hu_ode s j hj) hi
  have h1' : ‖idealProfile θ κ T (gridNode M i) - uEx T i‖ ≤
      constC θ * gridStep M ^ (3 / 2 : ℝ) := by
    rwa [norm_sub_rev]
  calc ‖idealProfile θ κ T (gridNode M i) - discreteProfileSol M θ κ T i‖
      = ‖(idealProfile θ κ T (gridNode M i) - uEx T i) +
          (uEx T i - discreteProfileSol M θ κ T i)‖ := by ring_nf
    _ ≤ ‖idealProfile θ κ T (gridNode M i) - uEx T i‖ +
          ‖uEx T i - discreteProfileSol M θ κ T i‖ := norm_add_le _ _
    _ ≤ constC θ * gridStep M ^ (3 / 2 : ℝ) +
          (2 + (M : ℝ) * (1 + constC θ * gridStep M ^ (3 / 2 : ℝ)) / (8 * Real.exp 1)) *
            (2 : ℝ) ^ (-(M : ℝ) / 4) := add_le_add h1' h2

end ScalarErrorBounds

/-- The explicit global error envelope of Theorem 4 (`eq:main-bound`, `main.tex:435-439`). -/
noncomputable def globalErrorBound (M : ℕ) (θ : ℝ) : ℝ :=
  (4 : ℝ) ^ betaOfTheta θ *
    (constC θ * gridStep M ^ (3 / 2 : ℝ) +
      (2 + (M : ℝ) * (1 + constC θ * gridStep M ^ (3 / 2 : ℝ)) / (8 * Real.exp 1)) *
        (2 : ℝ) ^ (-(M : ℝ) / 4))

theorem globalErrorBound_eq (M : ℕ) (θ : ℝ) :
    globalErrorBound M θ =
      (4 : ℝ) ^ betaOfTheta θ *
        (constC θ * gridStep M ^ (3 / 2 : ℝ) +
          (2 + (M : ℝ) * (1 + constC θ * gridStep M ^ (3 / 2 : ℝ)) / (8 * Real.exp 1)) *
            (2 : ℝ) ^ (-(M : ℝ) / 4)) := by
  unfold globalErrorBound; rfl

theorem continuous_dilatedGen_local {m n : Type*} [DecidableEq m]
    (F : Matrix m m ℂ) {H K : ℝ → Matrix n n ℂ} (hH : Continuous H) (hK : Continuous K) :
    Continuous (fun s ↦ dilatedEvolutionGen F (H s) (K s)) := by
  refine continuous_pi fun ⟨a, i⟩ ↦ continuous_pi fun ⟨b, j⟩ ↦ ?_
  have hHij : Continuous (fun s ↦ H s i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hH)
  have hKij : Continuous (fun s ↦ K s i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hK)
  have hfn : (fun s ↦ dilatedEvolutionGen F (H s) (K s) (a, i) (b, j)) =
      fun s ↦ (1 : Matrix m m ℂ) a b * (-Complex.I * H s i j) + F a b * K s i j := by
    funext s; rw [dilatedEvolutionGen_eq]; simp
  rw [hfn]
  exact (continuous_const.mul (continuous_const.mul hHij)).add (continuous_const.mul hKij)

theorem ancillaSandwich_kronecker_apply {m n : Type*} [Fintype m]
    (l r : m → ℂ) (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    ancillaSandwich l r (A ⊗ₖ B) = (l ⬝ᵥ (A *ᵥ r)) • B := by
  ext i j
  rw [ancillaSandwich_apply, Matrix.smul_apply, smul_eq_mul, dotProduct]
  simp only [Matrix.kronecker_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

theorem kronecker_hasDerivAt_mul {m n : Type*}
    {A : ℝ → Matrix m m ℂ} {B : ℝ → Matrix n n ℂ} {A' : Matrix m m ℂ} {B' : Matrix n n ℂ}
    {t : ℝ} (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s ↦ A s ⊗ₖ B s) (A' ⊗ₖ B t + A t ⊗ₖ B') t := by
  refine hasDerivAt_matrix_iff.mpr fun ⟨a, i⟩ ⟨b, j⟩ ↦ ?_
  have hAab : HasDerivAt (fun s ↦ A s a b) (A' a b) t := hasDerivAt_matrix_iff.mp hA a b
  have hBij : HasDerivAt (fun s ↦ B s i j) (B' i j) t := hasDerivAt_matrix_iff.mp hB i j
  simpa [Matrix.kronecker_apply] using hAab.fun_mul hBij


end Papers.arxiv_2509_16777
