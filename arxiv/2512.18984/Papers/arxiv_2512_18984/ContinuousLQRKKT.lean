module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amlan Sinha, Ryne Beeson, "Bi-Level Optimal
   Control Framework For Missed-Thrust-Design With First-Order Bounds On Maximum
   Missed-Thrust-Duration", arXiv:2512.18984, https://arxiv.org/abs/2512.18984v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18984.ProblemFormulation
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous-Time Lower-Level LQR KKT Sufficiency and Uniqueness

Formalizes the continuous-time lower-level linear quadratic regulator (LQR) definitions,
Pontryagin KKT sufficiency, almost-everywhere and continuity-point uniqueness, and the
stationarity feedback law on `[0, 1]` from `arXiv:2512.18984v1` (Section 3.2):

## Main declarations

* `llLQRRunCost`, `llLQRTermCost`, `llLQRDyn`, `llLQRFeedback`: lower-level LQR running and
  terminal costs, linearized error dynamics, and piecewise-affine recovery feedback law.
* `llLQR_hamiltonian_unique_minimizer`: pointwise uniqueness of the Pontryagin Hamiltonian
  minimizer on `availSet outage` when `R.PosDef`.
* `llLQR_bolza_le_of_kkt_on`: KKT sufficiency for global Bolza optimality on `[a, b]`.
* `llLQR_optimal_and_unique_of_kkt` and `llLQR_optimal_control_eq_of_continuousAt`: global Bolza
  optimality, affine feedback law, and a.e. / continuity-point control uniqueness on `[0, 1]`.
* `mte_feedback_without_uRef_not_optimal`: concrete `1 × 1` counterexample showing that omitting
  `uRef` in the stationary feedback formula strictly increases the Bolza cost.

## Source correspondence

* `sections/methodology.tex`: Eq. `eq:mte LL cost`–`eq:mte mpcc` (lines 167–279) in
  `arXiv:2512.18984v1`.

## Formalization Notes

* Stationary feedback equations `eq:mte feedback_law` and `eq:mte mpcc` in `arXiv:2512.18984v1`
  omit the nominal reference control `uRef` when inverting `R (uω - uRef) + Bᵀ μ = 0`
  (`mte_feedback_without_uRef_not_optimal`).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology intervalIntegral

namespace Papers.arxiv_2512_18984

section ContinuousLLLQR

section LQRDefs

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Lower-level LQR running cost `ξᵀ Q ξ + (u - uRef t)ᵀ R (u - uRef t)`. -/
def llLQRRunCost (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (uRef : ℝ → m → ℝ)
    (t : ℝ) (ξ : EuclideanSpace ℝ n) (u : m → ℝ) : ℝ :=
  ξ.ofLp ⬝ᵥ (Q *ᵥ ξ.ofLp) + (u - uRef t) ⬝ᵥ (R *ᵥ (u - uRef t))

/-- Definitional characterization of `llLQRRunCost`. -/
theorem llLQRRunCost_def (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (uRef : ℝ → m → ℝ) :
    llLQRRunCost Q R uRef = fun t ξ u ↦
      ξ.ofLp ⬝ᵥ (Q *ᵥ ξ.ofLp) + (u - uRef t) ⬝ᵥ (R *ᵥ (u - uRef t)) := by rfl

@[simp, grind =] theorem llLQRRunCost_apply (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (uRef : ℝ → m → ℝ) (t : ℝ) (ξ : EuclideanSpace ℝ n) (u : m → ℝ) :
    llLQRRunCost Q R uRef t ξ u =
      ξ.ofLp ⬝ᵥ (Q *ᵥ ξ.ofLp) + (u - uRef t) ⬝ᵥ (R *ᵥ (u - uRef t)) := by rfl

/-- Lower-level LQR terminal cost `ξᵀ Qf ξ`. -/
def llLQRTermCost (Qf : Matrix n n ℝ) (ξ : EuclideanSpace ℝ n) : ℝ := ξ.ofLp ⬝ᵥ (Qf *ᵥ ξ.ofLp)

/-- Definitional characterization of `llLQRTermCost`. -/
theorem llLQRTermCost_def (Qf : Matrix n n ℝ) :
    llLQRTermCost Qf = fun ξ ↦ ξ.ofLp ⬝ᵥ (Qf *ᵥ ξ.ofLp) := by rfl

@[simp, grind =] theorem llLQRTermCost_apply (Qf : Matrix n n ℝ) (ξ : EuclideanSpace ℝ n) :
    llLQRTermCost Qf ξ = ξ.ofLp ⬝ᵥ (Qf *ᵥ ξ.ofLp) := by rfl

/-- Linearized lower-level error dynamics `A t ξ + B t (u - uRef t)` in `EuclideanSpace ℝ n`. -/
def llLQRDyn (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ) (uRef : ℝ → m → ℝ)
    (t : ℝ) (ξ : EuclideanSpace ℝ n) (u : m → ℝ) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 (A t *ᵥ ξ.ofLp + B t *ᵥ (u - uRef t))

/-- Definitional characterization of `llLQRDyn`. -/
theorem llLQRDyn_def (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ) (uRef : ℝ → m → ℝ) :
    llLQRDyn A B uRef = fun t ξ u ↦ WithLp.toLp 2 (A t *ᵥ ξ.ofLp + B t *ᵥ (u - uRef t)) := by rfl

@[simp, grind =] theorem llLQRDyn_apply (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (uRef : ℝ → m → ℝ) (t : ℝ) (ξ : EuclideanSpace ℝ n) (u : m → ℝ) :
    llLQRDyn A B uRef t ξ u = WithLp.toLp 2 (A t *ᵥ ξ.ofLp + B t *ᵥ (u - uRef t)) := by rfl

/-- Piecewise-affine recovery feedback law: `uω t = 0` on `outage` and
`uω t = uRef t - R⁻¹ *ᵥ (B t)ᵀ *ᵥ μ t` on `availSet outage`. -/
noncomputable def llLQRFeedback [DecidableEq m] (R : Matrix m m ℝ) (B : ℝ → Matrix n m ℝ)
    (uRef : ℝ → m → ℝ) (μ : ℝ → n → ℝ) (outage : Set ℝ) (t : ℝ) : m → ℝ :=
  outageᶜ.indicator (fun s ↦ uRef s - R⁻¹ *ᵥ (B s)ᵀ *ᵥ μ s) t

/-- Definitional characterization of `llLQRFeedback`. -/
theorem llLQRFeedback_def [DecidableEq m] (R : Matrix m m ℝ) (B : ℝ → Matrix n m ℝ)
    (uRef : ℝ → m → ℝ) (μ : ℝ → n → ℝ) (outage : Set ℝ) :
    llLQRFeedback R B uRef μ outage =
      outageᶜ.indicator (fun s ↦ uRef s - R⁻¹ *ᵥ (B s)ᵀ *ᵥ μ s) := by rfl

@[simp, grind =] theorem llLQRFeedback_apply [DecidableEq m] (R : Matrix m m ℝ)
    (B : ℝ → Matrix n m ℝ) (uRef : ℝ → m → ℝ) (μ : ℝ → n → ℝ) (outage : Set ℝ) (t : ℝ) :
    llLQRFeedback R B uRef μ outage t =
      outageᶜ.indicator (fun s ↦ uRef s - R⁻¹ *ᵥ (B s)ᵀ *ᵥ μ s) t := by rfl

/-- On `outage`, `llLQRFeedback` evaluates to `0`. -/
theorem llLQRFeedback_of_mem_outage [DecidableEq m] (R : Matrix m m ℝ) (B : ℝ → Matrix n m ℝ)
    (uRef : ℝ → m → ℝ) (μ : ℝ → n → ℝ) {outage : Set ℝ} {t : ℝ} (ht : t ∈ outage) :
    llLQRFeedback R B uRef μ outage t = 0 := by simp [llLQRFeedback_apply, ht]

/-- On `availSet outage`, `llLQRFeedback` equals `uRef t - R⁻¹ *ᵥ (B t)ᵀ *ᵥ μ t`. -/
theorem llLQRFeedback_of_mem_availSet [DecidableEq m] (R : Matrix m m ℝ) (B : ℝ → Matrix n m ℝ)
    (uRef : ℝ → m → ℝ) (μ : ℝ → n → ℝ) {outage : Set ℝ} {t : ℝ} (ht : t ∈ availSet outage) :
    llLQRFeedback R B uRef μ outage t = uRef t - R⁻¹ *ᵥ (B t)ᵀ *ᵥ μ t := by
  rw [mem_availSet_iff] at ht; simp [llLQRFeedback_apply, ht.2]

end LQRDefs

section LQRSufficiencyAndUniqueness

variable {n m : Type*} [Fintype n] [Fintype m]

private lemma quadForm_nonneg {k : Type*} [Fintype k] {S : Matrix k k ℝ}
    (hS : S.PosSemidef) (v : k → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma inner_euclideanSpace_eq_dotProduct {k : Type*} [Fintype k]
    (x y : EuclideanSpace ℝ k) : inner ℝ x y = x.ofLp ⬝ᵥ y.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]

private lemma inner_two_smul_left (v : n → ℝ) (y : EuclideanSpace ℝ n) :
    inner ℝ ((2 : ℝ) • WithLp.toLp 2 v) y = 2 * (v ⬝ᵥ y.ofLp) := by
  rw [inner_smul_left, RCLike.conj_to_real, inner_euclideanSpace_eq_dotProduct]

private lemma dotProduct_mulVec_transpose (M : Matrix n m ℝ) (u : n → ℝ) (v : m → ℝ) :
    u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (Mᵀ *ᵥ u) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma quad_sub_quad_symm {k : Type*} [Fintype k] {S : Matrix k k ℝ} (hS : S.IsSymm)
    (y x : k → ℝ) :
    y ⬝ᵥ (S *ᵥ y) - x ⬝ᵥ (S *ᵥ x) - 2 * (x ⬝ᵥ (S *ᵥ (y - x))) = (y - x) ⬝ᵥ (S *ᵥ (y - x)) := by
  simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]
  rw [hS.dotProduct_mulVec_comm (x := x) (y := y)]; ring

private lemma lqr_hamiltonian_diff_eq {R : Matrix m m ℝ} (hR : R.PosDef)
    {B : Matrix n m ℝ} {uRef uStar u : m → ℝ} {μ : n → ℝ}
    (hstat : R *ᵥ (uStar - uRef) + Bᵀ *ᵥ μ = 0) :
    ((u - uRef) ⬝ᵥ (R *ᵥ (u - uRef)) + 2 * (μ ⬝ᵥ (B *ᵥ (u - uRef)))) -
      ((uStar - uRef) ⬝ᵥ (R *ᵥ (uStar - uRef)) + 2 * (μ ⬝ᵥ (B *ᵥ (uStar - uRef)))) =
        (u - uStar) ⬝ᵥ (R *ᵥ (u - uStar)) := by
  have hRs := hR.isHermitian.isSymm
  have hquad := quad_sub_quad_symm hRs (u - uRef) (uStar - uRef)
  have hsub : (u - uRef) - (uStar - uRef) = u - uStar := by abel
  have hstat_u : (u - uStar) ⬝ᵥ (R *ᵥ (uStar - uRef)) + (u - uStar) ⬝ᵥ (Bᵀ *ᵥ μ) = 0 := by
    rw [← dotProduct_add, hstat, dotProduct_zero]
  have hlin1 : μ ⬝ᵥ (B *ᵥ (u - uRef)) - μ ⬝ᵥ (B *ᵥ (uStar - uRef)) =
      (u - uStar) ⬝ᵥ (Bᵀ *ᵥ μ) := by
    rw [← dotProduct_sub, ← Matrix.mulVec_sub, hsub, dotProduct_mulVec_transpose]
  rw [hsub] at hquad
  linarith [hRs.dotProduct_mulVec_comm (x := uStar - uRef) (y := u - uStar)]

private lemma posDef_quad_eq_zero_iff_lqr {S : Matrix m m ℝ} (hS : S.PosDef) (v : m → ℝ) :
    v ⬝ᵥ (S *ᵥ v) = 0 ↔ v = 0 :=
  ⟨fun h ↦ hS.mulVec_injective (by
      simpa using hS.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using h)),
    fun h ↦ by simp [h]⟩

private lemma eq_feedback_expr_of_stat [DecidableEq m] {R : Matrix m m ℝ} (hR : R.PosDef)
    {B : Matrix n m ℝ} {uRef u : m → ℝ} {μ : n → ℝ} (h : R *ᵥ (u - uRef) + Bᵀ *ᵥ μ = 0) :
    u = uRef - R⁻¹ *ᵥ Bᵀ *ᵥ μ := by
  have hmul := congrArg (R⁻¹ *ᵥ ·) (eq_neg_of_add_eq_zero_left h)
  have hRu : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul R hRu, Matrix.one_mulVec,
    Matrix.mulVec_neg] at hmul
  calc u = uRef + (u - uRef) := (add_sub_cancel _ _).symm
    _ = uRef - R⁻¹ *ᵥ Bᵀ *ᵥ μ := by rw [hmul, sub_eq_add_neg]

private noncomputable def llLQREffDyn (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (uRef : ℝ → m → ℝ) (outage : Set ℝ) (t : ℝ) (ξ : EuclideanSpace ℝ n) (u : m → ℝ) :
    EuclideanSpace ℝ n := by classical exact llLQRDyn A B uRef t ξ (if t ∈ outage then 0 else u)

private noncomputable def llLQREffRunCost (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (uRef : ℝ → m → ℝ) (outage : Set ℝ) (t : ℝ) (ξ : EuclideanSpace ℝ n) (u : m → ℝ) : ℝ :=
  by classical exact llLQRRunCost Q R uRef t ξ (if t ∈ outage then 0 else u)

private lemma isPiecewiseAdmissibleProcess_eff_of_outage {a b : ℝ}
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {uRef : ℝ → m → ℝ} {outage : Set ℝ} {ξ₀ : EuclideanSpace ℝ n}
    {ξ : ℝ → EuclideanSpace ℝ n} {u : ℝ → m → ℝ}
    (hadm : Dynamics.IsPiecewiseAdmissibleProcess (llLQRDyn A B uRef)
      (llLQRRunCost Q R uRef) Set.univ a b ξ₀ ξ u) (hout : ∀ t ∈ outage, u t = 0) :
    Dynamics.IsPiecewiseAdmissibleProcess (llLQREffDyn A B uRef outage)
      (llLQREffRunCost Q R uRef outage) Set.univ a b ξ₀ ξ u := by
  classical
  have hc : ∀ t, (if t ∈ outage then (0 : m → ℝ) else u t) = u t :=
    fun t ↦ if ht : t ∈ outage then by simp [ht, hout t ht] else by simp [ht]
  obtain ⟨h0, hcont, hu, hfint, hLint, F, hderiv⟩ := hadm
  exact ⟨h0, hcont, hu, by simpa [llLQREffDyn, hc] using hfint,
    by simpa [llLQREffRunCost, hc] using hLint, F,
    fun t ht ↦ by simpa [llLQREffDyn, hc t] using hderiv t ht⟩

private lemma bolzaCost_eff_eq {a b : ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Qf : Matrix n n ℝ} {uRef : ℝ → m → ℝ} {outage : Set ℝ}
    {ξ : ℝ → EuclideanSpace ℝ n} {u : ℝ → m → ℝ} (hout : ∀ t ∈ outage, u t = 0) :
    Dynamics.bolzaCost (llLQREffRunCost Q R uRef outage) (llLQRTermCost Qf) a b ξ u =
      Dynamics.bolzaCost (llLQRRunCost Q R uRef) (llLQRTermCost Qf) a b ξ u := by
  classical
  have hc : ∀ t, (if t ∈ outage then (0 : m → ℝ) else u t) = u t :=
    fun t ↦ if ht : t ∈ outage then by simp [ht, hout t ht] else by simp [ht]
  simp only [Dynamics.bolzaCost_apply, llLQREffRunCost, hc]

private lemma lqr_integrand_pointwise_eq
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {uRef : ℝ → m → ℝ} {t : ℝ} {u uω : m → ℝ}
    {ξ ξω : EuclideanSpace ℝ n} {μ : n → ℝ}
    (hstat : R *ᵥ (uω - uRef t) + (B t)ᵀ *ᵥ μ = 0 ∨ u = uω) :
    let δξ := (ξ - ξω).ofLp; let δu := u - uω
    (llLQRRunCost Q R uRef t ξ u - llLQRRunCost Q R uRef t ξω uω) +
      (inner ℝ ((2 : ℝ) • WithLp.toLp 2 μ)
        (WithLp.toLp 2 (A t *ᵥ ξ.ofLp + B t *ᵥ (u - uRef t)) -
          WithLp.toLp 2 (A t *ᵥ ξω.ofLp + B t *ᵥ (uω - uRef t))) +
       inner ℝ ((2 : ℝ) • WithLp.toLp 2 (-((A t)ᵀ *ᵥ μ + Q *ᵥ ξω.ofLp))) (ξ - ξω)) =
      δξ ⬝ᵥ (Q *ᵥ δξ) + δu ⬝ᵥ (R *ᵥ δu) := by
  intro δξ δu; rw [inner_two_smul_left, inner_two_smul_left]
  simp only [llLQRRunCost_apply, neg_dotProduct, add_dotProduct]
  have hvec : (WithLp.toLp 2 (A t *ᵥ ξ.ofLp + B t *ᵥ (u - uRef t)) -
      WithLp.toLp 2 (A t *ᵥ ξω.ofLp + B t *ᵥ (uω - uRef t))).ofLp = A t *ᵥ δξ + B t *ᵥ δu := by
    ext i; simp only [δξ, δu, PiLp.sub_apply, Matrix.mulVec, dotProduct, Pi.add_apply,
      Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
  rw [hvec, show (ξ - ξω).ofLp = δξ from rfl, dotProduct_add,
    dotProduct_mulVec_transpose (A t), dotProduct_mulVec_transpose (B t)]
  have hQ_quad := quad_sub_quad_symm hQ.isHermitian.isSymm ξ.ofLp ξω.ofLp
  rw [show ξ.ofLp - ξω.ofLp = δξ from rfl] at hQ_quad
  have hQ_comm : ξω.ofLp ⬝ᵥ (Q *ᵥ δξ) = (Q *ᵥ ξω.ofLp) ⬝ᵥ δξ := by
    rw [hQ.isHermitian.isSymm.dotProduct_mulVec_comm (x := ξω.ofLp) (y := δξ), dotProduct_comm]
  have hR_quad := quad_sub_quad_symm hR.isHermitian.isSymm (u - uRef t) (uω - uRef t)
  rw [show (u - uRef t) - (uω - uRef t) = δu by simp only [δu]; abel] at hR_quad
  have hcross : δu ⬝ᵥ (R *ᵥ (uω - uRef t)) + δu ⬝ᵥ ((B t)ᵀ *ᵥ μ) = 0 := by
    rcases hstat with hs | heq
    · rw [← dotProduct_add, hs, dotProduct_zero]
    · simp [δu, heq]
  linarith [hQ_quad, hQ_comm, dotProduct_comm δξ ((A t)ᵀ *ᵥ μ), hR_quad,
    hR.isHermitian.isSymm.dotProduct_mulVec_comm (x := uω - uRef t) (y := δu), hcross]

/-- Pointwise uniqueness of the Pontryagin Hamiltonian minimizer on `availSet outage` when
`R.PosDef`: `H(t, ξ, 2 • μ t, u') = H(t, ξ, 2 • μ t, uω t)` iff `u' = uω t`. -/
theorem llLQR_hamiltonian_unique_minimizer
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hR : R.PosDef)
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {uRef : ℝ → m → ℝ}
    {μ : ℝ → n → ℝ} {uω : ℝ → m → ℝ} {outage : Set ℝ}
    (hstat : ∀ t ∈ availSet outage, R *ᵥ (uω t - uRef t) + (B t)ᵀ *ᵥ μ t = 0)
    {t : ℝ} (ht : t ∈ availSet outage) (ξ : EuclideanSpace ℝ n) (u' : m → ℝ) :
    (Dynamics.pontryaginHamiltonian (llLQRDyn A B uRef) (llLQRRunCost Q R uRef)
        t ξ ((2 : ℝ) • WithLp.toLp 2 (μ t)) u' =
      Dynamics.pontryaginHamiltonian (llLQRDyn A B uRef) (llLQRRunCost Q R uRef)
        t ξ ((2 : ℝ) • WithLp.toLp 2 (μ t)) (uω t)) ↔ u' = uω t := by
  have hdiff :
      Dynamics.pontryaginHamiltonian (llLQRDyn A B uRef) (llLQRRunCost Q R uRef)
          t ξ ((2 : ℝ) • WithLp.toLp 2 (μ t)) u' -
        Dynamics.pontryaginHamiltonian (llLQRDyn A B uRef) (llLQRRunCost Q R uRef)
          t ξ ((2 : ℝ) • WithLp.toLp 2 (μ t)) (uω t) =
        (u' - uω t) ⬝ᵥ (R *ᵥ (u' - uω t)) := by
    simp only [Dynamics.pontryaginHamiltonian_apply, llLQRRunCost_apply, llLQRDyn_apply,
      inner_two_smul_left]
    change (_ + _ + 2 * (μ t ⬝ᵥ (A t *ᵥ ξ.ofLp + B t *ᵥ (u' - uRef t)))) -
      (_ + _ + 2 * (μ t ⬝ᵥ (A t *ᵥ ξ.ofLp + B t *ᵥ (uω t - uRef t)))) = _
    rw [dotProduct_add, dotProduct_add]
    linarith [lqr_hamiltonian_diff_eq hR (hstat t ht) (u := u')]
  rw [← sub_eq_zero, hdiff, posDef_quad_eq_zero_iff_lqr hR, sub_eq_zero]

private lemma llLQR_pontryagin_setup_on {a b : ℝ} {Q Qf : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef)
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {uRef : ℝ → m → ℝ} {outage : Set ℝ}
    {ξω : ℝ → EuclideanSpace ℝ n} {uω : ℝ → m → ℝ} {μ : ℝ → n → ℝ}
    (hstat : ∀ t ∈ Ioo a b \ outage, R *ᵥ (uω t - uRef t) + (B t)ᵀ *ᵥ μ t = 0)
    (hterm : μ b = Qf *ᵥ (ξω b).ofLp) :
    let p : ℝ → EuclideanSpace ℝ n := fun t ↦ (2 : ℝ) • WithLp.toLp 2 (μ t)
    let p' : ℝ → EuclideanSpace ℝ n :=
      fun t ↦ (2 : ℝ) • WithLp.toLp 2 (-((A t)ᵀ *ᵥ μ t + Q *ᵥ (ξω t).ofLp))
    (∀ t ∈ Ioo a b, ∀ u ∈ Set.univ,
      Dynamics.pontryaginHamiltonian (llLQREffDyn A B uRef outage)
          (llLQREffRunCost Q R uRef outage) t (ξω t) (p t) (uω t) ≤
        Dynamics.pontryaginHamiltonian (llLQREffDyn A B uRef outage)
          (llLQREffRunCost Q R uRef outage) t (ξω t) (p t) u) ∧
    (∀ t ∈ Ioo a b, ∀ (y : EuclideanSpace ℝ n), ∀ u ∈ Set.univ,
      -inner ℝ (p' t) (y - ξω t) ≤
        Dynamics.pontryaginHamiltonian (llLQREffDyn A B uRef outage)
            (llLQREffRunCost Q R uRef outage) t y (p t) u -
          Dynamics.pontryaginHamiltonian (llLQREffDyn A B uRef outage)
            (llLQREffRunCost Q R uRef outage) t (ξω t) (p t) u) ∧
    (∀ y : EuclideanSpace ℝ n,
      inner ℝ (p b) (y - ξω b) ≤ llLQRTermCost Qf y - llLQRTermCost Qf (ξω b)) := by
  classical
  intro p p'; refine ⟨fun t ht u _ ↦ ?_, fun t _ y u _ ↦ ?_, fun y ↦ ?_⟩
  · by_cases htout : t ∈ outage
    · simp [llLQREffDyn, llLQREffRunCost, htout]
    · simp only [llLQREffDyn, llLQREffRunCost, htout, ↓reduceIte,
        Dynamics.pontryaginHamiltonian_apply, llLQRRunCost_apply, llLQRDyn_apply, p,
        inner_two_smul_left]
      have hdiff := lqr_hamiltonian_diff_eq hR (hstat t ⟨ht, htout⟩) (u := u)
      have hnn := quadForm_nonneg hR.posSemidef (u - uω t)
      change _ ≤ _; rw [dotProduct_add, dotProduct_add]; linarith
  · have hμ'_eq : -inner ℝ (p' t) (y - ξω t) =
        2 * (((A t)ᵀ *ᵥ μ t) ⬝ᵥ (y.ofLp - (ξω t).ofLp) +
          (Q *ᵥ (ξω t).ofLp) ⬝ᵥ (y.ofLp - (ξω t).ofLp)) := by
      simp only [p', inner_two_smul_left, neg_dotProduct, add_dotProduct]
      rw [show (y - ξω t).ofLp = y.ofLp - (ξω t).ofLp from rfl]; ring
    rw [hμ'_eq]; simp only [Dynamics.pontryaginHamiltonian_apply, llLQREffRunCost, llLQREffDyn,
      llLQRRunCost_apply, llLQRDyn_apply, p, inner_two_smul_left]
    change _ ≤ (_ + _ + 2 * (μ t ⬝ᵥ (A t *ᵥ y.ofLp + _))) -
      (_ + _ + 2 * (μ t ⬝ᵥ (A t *ᵥ (ξω t).ofLp + _)))
    rw [dotProduct_add, dotProduct_add]
    have hquad := quad_sub_quad_symm hQ.isHermitian.isSymm y.ofLp (ξω t).ofLp
    have hnn := quadForm_nonneg hQ (y.ofLp - (ξω t).ofLp)
    have hA_adj : μ t ⬝ᵥ (A t *ᵥ y.ofLp) - μ t ⬝ᵥ (A t *ᵥ (ξω t).ofLp) =
        ((A t)ᵀ *ᵥ μ t) ⬝ᵥ (y.ofLp - (ξω t).ofLp) := by
      rw [← dotProduct_sub, ← Matrix.mulVec_sub, dotProduct_mulVec_transpose, dotProduct_comm]
    have hQ_adj : (ξω t).ofLp ⬝ᵥ (Q *ᵥ (y.ofLp - (ξω t).ofLp)) =
        (Q *ᵥ (ξω t).ofLp) ⬝ᵥ (y.ofLp - (ξω t).ofLp) := by
      rw [hQ.isHermitian.isSymm.dotProduct_mulVec_comm (x := (ξω t).ofLp), dotProduct_comm]
    linarith
  · simp only [llLQRTermCost_apply, p, inner_two_smul_left, hterm]
    have hQf_comm : (Qf *ᵥ (ξω b).ofLp) ⬝ᵥ (y - ξω b).ofLp =
        (ξω b).ofLp ⬝ᵥ (Qf *ᵥ (y.ofLp - (ξω b).ofLp)) := by
      rw [dotProduct_comm, hQf.isHermitian.isSymm.dotProduct_mulVec_comm (x := (ξω b).ofLp)]; rfl
    have hquad := quad_sub_quad_symm hQf.isHermitian.isSymm y.ofLp (ξω b).ofLp
    have hnn := quadForm_nonneg hQf (y.ofLp - (ξω b).ofLp); linarith

private lemma continuous_quadForm {k : Type*} [Fintype k] (Q : Matrix k k ℝ) :
    Continuous (fun x : EuclideanSpace ℝ k ↦ x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)) := by
  have hof := (EuclideanSpace.equiv k ℝ).continuous
  exact continuous_finsetSum Finset.univ
    (f := fun i (x : EuclideanSpace ℝ k) ↦ x.ofLp i * (Q *ᵥ x.ofLp) i) fun i _ ↦
    ((continuous_apply i).comp hof).mul (continuous_finsetSum Finset.univ
      (f := fun j (x : EuclideanSpace ℝ k) ↦ Q i j * x.ofLp j) fun j _ ↦
      continuous_const.mul ((continuous_apply j).comp hof))

private lemma continuousOn_quadForm (Q : Matrix n n ℝ)
    {S : Set ℝ} {x : ℝ → EuclideanSpace ℝ n} (hx : ContinuousOn x S) :
    ContinuousOn (fun t ↦ (x t).ofLp ⬝ᵥ (Q *ᵥ (x t).ofLp)) S :=
  (continuous_quadForm Q).comp_continuousOn hx

private lemma toLp_two_smul_adjoint_props {a b : ℝ}
    {A : ℝ → Matrix n n ℝ} {ξω : ℝ → EuclideanSpace ℝ n} {Q : Matrix n n ℝ}
    {μ : ℝ → n → ℝ} {F_p : Finset ℝ} (hμ_cont : ContinuousOn μ (Icc a b))
    (hμ'_int : IntervalIntegrable (fun t ↦ -((A t)ᵀ *ᵥ μ t + Q *ᵥ (ξω t).ofLp)) volume a b)
    (hμ_deriv : ∀ t ∈ Ioo a b \ (F_p : Set ℝ),
      HasDerivAt μ (-((A t)ᵀ *ᵥ μ t + Q *ᵥ (ξω t).ofLp)) t) :
    ContinuousOn (fun t ↦ (2 : ℝ) • WithLp.toLp 2 (μ t)) (Icc a b) ∧
    IntervalIntegrable
      (fun t ↦ (2 : ℝ) • WithLp.toLp 2 (-((A t)ᵀ *ᵥ μ t + Q *ᵥ (ξω t).ofLp))) volume a b ∧
    ∀ t ∈ Ioo a b \ (F_p : Set ℝ),
      HasDerivAt (fun t ↦ (2 : ℝ) • WithLp.toLp 2 (μ t))
        ((2 : ℝ) • WithLp.toLp 2 (-((A t)ᵀ *ᵥ μ t + Q *ᵥ (ξω t).ofLp))) t := by
  let e : (n → ℝ) →L[ℝ] EuclideanSpace ℝ n := (2 : ℝ) •
    ((EuclideanSpace.equiv n ℝ).symm : (n → ℝ) ≃L[ℝ] EuclideanSpace ℝ n).toContinuousLinearMap
  exact ⟨e.continuous.comp_continuousOn hμ_cont,
    ⟨e.integrable_comp hμ'_int.1, e.integrable_comp hμ'_int.2⟩,
    fun t ht ↦ e.hasFDerivAt.comp_hasDerivAt t (hμ_deriv t ht)⟩

/-- KKT sufficiency for the lower-level LQR Bolza objective on an arbitrary horizon `[a, b]`
(`a ≤ b`) under `Q, Qf ⪰ 0`, `R ≻ 0`, and outage constraint `u = 0` on `outage`. -/
theorem llLQR_bolza_le_of_kkt_on {a b : ℝ} (hab : a ≤ b)
    {Q Qf : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef)
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {uRef : ℝ → m → ℝ} {outage : Set ℝ}
    {ξ₀ : EuclideanSpace ℝ n} {ξω ξ : ℝ → EuclideanSpace ℝ n} {uω u : ℝ → m → ℝ}
    (hadm_star : Dynamics.IsPiecewiseAdmissibleProcess (llLQRDyn A B uRef)
      (llLQRRunCost Q R uRef) Set.univ a b ξ₀ ξω uω)
    (hadm : Dynamics.IsPiecewiseAdmissibleProcess (llLQRDyn A B uRef)
      (llLQRRunCost Q R uRef) Set.univ a b ξ₀ ξ u)
    (hout_star : ∀ t ∈ outage, uω t = 0) (hout : ∀ t ∈ outage, u t = 0)
    {μ : ℝ → n → ℝ} {F_p : Finset ℝ} (hμ_cont : ContinuousOn μ (Icc a b))
    (hμ'_int : IntervalIntegrable (fun t ↦ -((A t)ᵀ *ᵥ μ t + Q *ᵥ (ξω t).ofLp)) volume a b)
    (hμ_deriv : ∀ t ∈ Ioo a b \ (F_p : Set ℝ),
      HasDerivAt μ (-((A t)ᵀ *ᵥ μ t + Q *ᵥ (ξω t).ofLp)) t)
    (hstat : ∀ t ∈ Ioo a b \ outage, R *ᵥ (uω t - uRef t) + (B t)ᵀ *ᵥ μ t = 0)
    (hterm : μ b = Qf *ᵥ (ξω b).ofLp) :
    Dynamics.bolzaCost (llLQRRunCost Q R uRef) (llLQRTermCost Qf) a b ξω uω ≤
      Dynamics.bolzaCost (llLQRRunCost Q R uRef) (llLQRTermCost Qf) a b ξ u := by
  obtain ⟨hp_cont, hp'_int, hp_deriv⟩ := toLp_two_smul_adjoint_props hμ_cont hμ'_int hμ_deriv
  obtain ⟨hmin, hadj, hΦ_sub⟩ := llLQR_pontryagin_setup_on (A := A) hQ hQf hR hstat hterm
  rw [← bolzaCost_eff_eq (Q := Q) (R := R) (Qf := Qf) (uRef := uRef) hout_star,
    ← bolzaCost_eff_eq (Q := Q) (R := R) (Qf := Qf) (uRef := uRef) hout]
  exact Dynamics.bolzaCost_le_of_pontryagin_free_endpoint hab
    (isPiecewiseAdmissibleProcess_eff_of_outage hadm_star hout_star)
    hp_cont hp'_int hp_deriv hmin hadj hΦ_sub (isPiecewiseAdmissibleProcess_eff_of_outage hadm hout)

private lemma llLQR_ae_unique_of_bolza_eq
    {Q Qf : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {uRef : ℝ → m → ℝ} {outage : Set ℝ}
    {ξ₀ : EuclideanSpace ℝ n} {ξω ξ : ℝ → EuclideanSpace ℝ n} {uω u : ℝ → m → ℝ}
    (hadm_star : Dynamics.IsPiecewiseAdmissibleProcess (llLQRDyn A B uRef)
      (llLQRRunCost Q R uRef) Set.univ 0 1 ξ₀ ξω uω)
    (hadm : Dynamics.IsPiecewiseAdmissibleProcess (llLQRDyn A B uRef)
      (llLQRRunCost Q R uRef) Set.univ 0 1 ξ₀ ξ u)
    (hout_star : ∀ t ∈ outage, uω t = 0) (hout : ∀ t ∈ outage, u t = 0)
    {μ : ℝ → n → ℝ} {F_p : Finset ℝ}
    (hp_cont : ContinuousOn (fun t ↦ (2 : ℝ) • WithLp.toLp 2 (μ t)) (Icc 0 1))
    (hp'_int : IntervalIntegrable
      (fun t ↦ (2 : ℝ) • WithLp.toLp 2 (-((A t)ᵀ *ᵥ μ t + Q *ᵥ (ξω t).ofLp))) volume 0 1)
    (hp_deriv : ∀ t ∈ Ioo 0 1 \ (F_p : Set ℝ),
      HasDerivAt (fun t ↦ (2 : ℝ) • WithLp.toLp 2 (μ t))
        ((2 : ℝ) • WithLp.toLp 2 (-((A t)ᵀ *ᵥ μ t + Q *ᵥ (ξω t).ofLp))) t)
    (hstat : ∀ t ∈ availSet outage, R *ᵥ (uω t - uRef t) + (B t)ᵀ *ᵥ μ t = 0)
    (hΦ_sub : ∀ y : EuclideanSpace ℝ n,
      inner ℝ ((2 : ℝ) • WithLp.toLp 2 (μ 1)) (y - ξω 1) ≤
        llLQRTermCost Qf y - llLQRTermCost Qf (ξω 1))
    (heq : Dynamics.bolzaCost (llLQRRunCost Q R uRef) (llLQRTermCost Qf) 0 1 ξ u =
      Dynamics.bolzaCost (llLQRRunCost Q R uRef) (llLQRTermCost Qf) 0 1 ξω uω) :
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), u t = uω t := by
  classical
  let p : ℝ → EuclideanSpace ℝ n := fun t ↦ (2 : ℝ) • WithLp.toLp 2 (μ t)
  let p' : ℝ → EuclideanSpace ℝ n :=
    fun t ↦ (2 : ℝ) • WithLp.toLp 2 (-((A t)ᵀ *ᵥ μ t + Q *ᵥ (ξω t).ofLp))
  obtain ⟨hx_star_a, hx_star_cont, -, hf_star_int, hL_star_int, F_star, hdx_star⟩ := hadm_star
  obtain ⟨hx_a, hx_cont, -, hf_int, hL_int, F_x, hdx⟩ := hadm
  have hibp := intervalIntegral.integral_inner_add_eq_sub_of_hasDerivAt_off_finset
    (F := F_x ∪ F_star ∪ F_p) zero_le_one (hx_cont.sub hx_star_cont) hp_cont
    (hf_int.sub hf_star_int) hp'_int
    (fun t ht ↦ (hdx t ⟨ht.1, by simp_all⟩).sub (hdx_star t ⟨ht.1, by simp_all⟩))
    fun t ht ↦ hp_deriv t ⟨ht.1, by simp_all⟩
  simp only [Pi.sub_apply, hx_a, hx_star_a, sub_self, inner_zero_right, sub_zero] at hibp
  have hint_ibp := intervalIntegral.intervalIntegrable_inner_add_of_continuousOn
    zero_le_one (hx_cont.sub hx_star_cont) hp_cont (hf_int.sub hf_star_int) hp'_int
  have hQ_int : IntervalIntegrable
      (fun t ↦ (ξ t - ξω t).ofLp ⬝ᵥ (Q *ᵥ (ξ t - ξω t).ofLp)) volume 0 1 :=
    (continuousOn_quadForm Q (hx_cont.sub hx_star_cont)).intervalIntegrable_of_Icc zero_le_one
  have hcongr : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 →
      (llLQRRunCost Q R uRef t (ξ t) (u t) - llLQRRunCost Q R uRef t (ξω t) (uω t)) +
        (inner ℝ (p t) (llLQRDyn A B uRef t (ξ t) (u t) - llLQRDyn A B uRef t (ξω t) (uω t)) +
         inner ℝ (p' t) (ξ t - ξω t)) =
      (ξ t - ξω t).ofLp ⬝ᵥ (Q *ᵥ (ξ t - ξω t).ofLp) + (u t - uω t) ⬝ᵥ (R *ᵥ (u t - uω t)) := by
    rw [uIoc_of_le zero_le_one]
    filter_upwards [show ∀ᵐ t ∂volume, t ≠ (1 : ℝ) by rw [ae_iff]; simp] with t ht1 htIoc
    exact lqr_integrand_pointwise_eq hQ hR (by
      by_cases htout : t ∈ outage
      · exact Or.inr (by rw [hout t htout, hout_star t htout])
      · exact Or.inl (hstat t ⟨Ioo_subset_Icc_self ⟨htIoc.1, lt_of_le_of_ne htIoc.2 ht1⟩, htout⟩))
  have hR_int : IntervalIntegrable (fun t ↦ (u t - uω t) ⬝ᵥ (R *ᵥ (u t - uω t))) volume 0 1 := by
    simpa using (((hL_int.sub hL_star_int).add hint_ibp).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr hcongr)).sub hQ_int
  have hsum_val : ∫ t in (0 : ℝ)..1,
      ((ξ t - ξω t).ofLp ⬝ᵥ (Q *ᵥ (ξ t - ξω t).ofLp) + (u t - uω t) ⬝ᵥ (R *ᵥ (u t - uω t))) =
      (∫ t in (0 : ℝ)..1, llLQRRunCost Q R uRef t (ξ t) (u t)) -
        (∫ t in (0 : ℝ)..1, llLQRRunCost Q R uRef t (ξω t) (uω t)) +
        inner ℝ (p 1) (ξ 1 - ξω 1) := by
    simp only [Pi.sub_apply] at hint_ibp
    rw [← intervalIntegral.integral_congr_ae hcongr,
      intervalIntegral.integral_add (hL_int.sub hL_star_int) hint_ibp,
      intervalIntegral.integral_sub hL_int hL_star_int, hibp]
  have hR_zero : ∫ t in (0 : ℝ)..1, (u t - uω t) ⬝ᵥ (R *ᵥ (u t - uω t)) = 0 := by
    refine le_antisymm ?_ (intervalIntegral.integral_nonneg zero_le_one fun t _ ↦
      quadForm_nonneg hR.posSemidef (u t - uω t))
    have hQ_nn : 0 ≤ ∫ t in (0 : ℝ)..1, (ξ t - ξω t).ofLp ⬝ᵥ (Q *ᵥ (ξ t - ξω t).ofLp) :=
      intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ quadForm_nonneg hQ (ξ t - ξω t).ofLp
    have hterm_le := hΦ_sub (ξ 1)
    rw [intervalIntegral.integral_add hQ_int hR_int] at hsum_val
    simp only [Dynamics.bolzaCost_apply] at heq; linarith
  have hR_nn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      fun t ↦ (u t - uω t) ⬝ᵥ (R *ᵥ (u t - uω t)) :=
    Filter.Eventually.of_forall fun t ↦ quadForm_nonneg hR.posSemidef (u t - uω t)
  exact Filter.Eventually.mono (ae_mono (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl)
    ((intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one hR_nn hR_int).1
      hR_zero)) fun t ht ↦ sub_eq_zero.1 ((posDef_quad_eq_zero_iff_lqr hR (u t - uω t)).1 ht)

/-- Continuous-time lower-level LQR KKT sufficiency, affine feedback law, and uniqueness on
`[0, 1]`: under `Q, Qf ⪰ 0`, `R ≻ 0`, and KKT conditions with costate `p = 2 μ`, `(ξω, uω)`
satisfies the affine feedback law on `availSet outage`, attains the global Bolza minimum, and
is unique almost everywhere on `(0, 1)`. -/
theorem llLQR_optimal_and_unique_of_kkt [DecidableEq m]
    {Q Qf : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef)
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {uRef : ℝ → m → ℝ} {outage : Set ℝ}
    {ξ₀ : EuclideanSpace ℝ n} {ξω : ℝ → EuclideanSpace ℝ n} {uω : ℝ → m → ℝ}
    (hadm_star : Dynamics.IsPiecewiseAdmissibleProcess (llLQRDyn A B uRef)
      (llLQRRunCost Q R uRef) Set.univ 0 1 ξ₀ ξω uω)
    (hout_star : ∀ t ∈ outage, uω t = 0) {μ : ℝ → n → ℝ} {F_p : Finset ℝ}
    (hμ_cont : ContinuousOn μ (Icc 0 1))
    (hμ'_int : IntervalIntegrable (fun t ↦ -((A t)ᵀ *ᵥ μ t + Q *ᵥ (ξω t).ofLp)) volume 0 1)
    (hμ_deriv : ∀ t ∈ Ioo 0 1 \ (F_p : Set ℝ),
      HasDerivAt μ (-((A t)ᵀ *ᵥ μ t + Q *ᵥ (ξω t).ofLp)) t)
    (hstat : ∀ t ∈ availSet outage, R *ᵥ (uω t - uRef t) + (B t)ᵀ *ᵥ μ t = 0)
    (hterm : μ 1 = Qf *ᵥ (ξω 1).ofLp) :
    (∀ t ∈ availSet outage, uω t = uRef t - R⁻¹ *ᵥ (B t)ᵀ *ᵥ μ t) ∧
    (∀ (ξ : ℝ → EuclideanSpace ℝ n) (u : ℝ → m → ℝ),
      Dynamics.IsPiecewiseAdmissibleProcess (llLQRDyn A B uRef)
        (llLQRRunCost Q R uRef) Set.univ 0 1 ξ₀ ξ u → (∀ t ∈ outage, u t = 0) →
      Dynamics.bolzaCost (llLQRRunCost Q R uRef) (llLQRTermCost Qf) 0 1 ξω uω ≤
        Dynamics.bolzaCost (llLQRRunCost Q R uRef) (llLQRTermCost Qf) 0 1 ξ u) ∧
    (∀ (ξ : ℝ → EuclideanSpace ℝ n) (u : ℝ → m → ℝ),
      Dynamics.IsPiecewiseAdmissibleProcess (llLQRDyn A B uRef)
        (llLQRRunCost Q R uRef) Set.univ 0 1 ξ₀ ξ u → (∀ t ∈ outage, u t = 0) →
      Dynamics.bolzaCost (llLQRRunCost Q R uRef) (llLQRTermCost Qf) 0 1 ξ u =
        Dynamics.bolzaCost (llLQRRunCost Q R uRef) (llLQRTermCost Qf) 0 1 ξω uω →
      ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), u t = uω t) := by
  obtain ⟨hp_cont, hp'_int, hp_deriv⟩ := toLp_two_smul_adjoint_props hμ_cont hμ'_int hμ_deriv
  have hstat_Ioo : ∀ t ∈ Ioo (0 : ℝ) 1 \ outage, R *ᵥ (uω t - uRef t) + (B t)ᵀ *ᵥ μ t = 0 :=
    fun t ht ↦ hstat t ((mem_availSet_iff _ _).mpr ⟨Ioo_subset_Icc_self ht.1, ht.2⟩)
  obtain ⟨-, -, hΦ_sub⟩ := llLQR_pontryagin_setup_on (A := A) hQ hQf hR hstat_Ioo hterm
  refine ⟨fun t ht ↦ eq_feedback_expr_of_stat hR (hstat t ht),
    fun ξ u hadm hout ↦ llLQR_bolza_le_of_kkt_on zero_le_one hQ hQf hR
      hadm_star hadm hout_star hout hμ_cont hμ'_int hμ_deriv hstat_Ioo hterm,
    fun ξ u hadm hout heq ↦ llLQR_ae_unique_of_bolza_eq hQ hR hadm_star hadm hout_star hout
      hp_cont hp'_int hp_deriv hstat hΦ_sub heq⟩

/-- Pointwise uniqueness at any continuity point `t ∈ (0, 1)` of an almost-everywhere optimal
control `u` and `uω`. -/
theorem llLQR_optimal_control_eq_of_continuousAt {U : Type*} [TopologicalSpace U] [T2Space U]
    {u uω : ℝ → U} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hu : ContinuousAt u t) (huω : ContinuousAt uω t)
    (hae : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)), u s = uω s) : u t = uω t := by
  by_contra hne
  obtain ⟨U₁, U₂, hU₁, hU₂, hu1, huω2, hdisj⟩ := t2_separation hne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.1
    (Filter.inter_mem (isOpen_Ioo.mem_nhds ht)
      (Filter.inter_mem (hu.preimage_mem_nhds (hU₁.mem_nhds hu1))
        (huω.preimage_mem_nhds (hU₂.mem_nhds huω2))))
  have hvol_pos : 0 < (volume.restrict (Ioo (0 : ℝ) 1)) (Metric.ball t r) := by
    rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr fun s hs ↦ (hr_sub hs).1]
    exact Metric.measure_ball_pos volume t hr_pos
  have hsub : Metric.ball t r ⊆ {s | u s ≠ uω s} := fun s hs heq ↦
    hdisj.le_bot ⟨(hr_sub hs).2.1, heq ▸ (hr_sub hs).2.2⟩
  exact hvol_pos.ne' (measure_mono_null hsub (ae_iff.1 hae))

/-- Concrete `1 × 1` (`Fin 1`) LQR counterexample with `Q = 0`, `Qf = 1`, `R = 1`, `A = 0`,
`B = 1`, `uRef = 1`, zero initial error `ξ₀ = 0`, and `outage = ∅`: the affine feedback law
`uOpt = uRef - R⁻¹ Bᵀ μ = 1` (with `μ = 0`, `ξOpt = 0`) is admissible and attains zero Bolza
cost `0`, whereas omitting `uRef` via `uPaper = -R⁻¹ Bᵀ μ = 0` yields `ξPaper t = -t` and
incurs Bolza cost `2 > 0`. -/
theorem mte_feedback_without_uRef_not_optimal :
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 0; let Qf : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1; let A : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let B : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let uRef : ℝ → Fin 1 → ℝ := fun _ _ ↦ 1; let uOpt : ℝ → Fin 1 → ℝ := fun _ _ ↦ 1
    let uPaper : ℝ → Fin 1 → ℝ := fun _ _ ↦ 0; let μ : ℝ → Fin 1 → ℝ := fun _ _ ↦ 0
    let ξOpt : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let ξPaper : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ ↦ -t)
    Dynamics.IsPiecewiseAdmissibleProcess (llLQRDyn A B uRef)
        (llLQRRunCost Q R uRef) Set.univ 0 1 0 ξOpt uOpt ∧
      Dynamics.IsPiecewiseAdmissibleProcess (llLQRDyn A B uRef)
        (llLQRRunCost Q R uRef) Set.univ 0 1 0 ξPaper uPaper ∧
      (∀ t ∈ availSet (∅ : Set ℝ), uOpt t = llLQRFeedback R B uRef μ ∅ t) ∧
      (∀ t ∈ availSet (∅ : Set ℝ), uPaper t = -(R⁻¹ *ᵥ (B t)ᵀ *ᵥ μ t)) ∧
      Dynamics.bolzaCost (llLQRRunCost Q R uRef) (llLQRTermCost Qf) 0 1 ξOpt uOpt = 0 ∧
      Dynamics.bolzaCost (llLQRRunCost Q R uRef) (llLQRTermCost Qf) 0 1 ξPaper uPaper = 2 := by
  intro Q Qf R A B uRef uOpt uPaper μ ξOpt ξPaper
  have hz : ∀ t, llLQRDyn A B uRef t (ξOpt t) (uOpt t) = 0 := fun t ↦ by
    ext i; simp [llLQRDyn_apply, A, B, uRef, uOpt, ξOpt]
  let vNeg : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ))
  have hp : ∀ t, llLQRDyn A B uRef t (ξPaper t) (uPaper t) = vNeg := fun t ↦ by
    ext i; simp [llLQRDyn_apply, A, B, uRef, uPaper, ξPaper, vNeg]
  refine ⟨⟨rfl, continuousOn_const, fun _ _ ↦ trivial, (funext hz).symm ▸ intervalIntegrable_const,
      by simp [llLQRRunCost_apply, Q, R, uRef, uOpt, ξOpt], ∅,
      fun t _ ↦ (hz t).symm ▸ hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 1))⟩,
    ⟨by ext i; simp [ξPaper], ((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
        (continuous_pi fun _ ↦ continuous_neg)).continuousOn,
      fun _ _ ↦ trivial, (funext hp).symm ▸ intervalIntegrable_const,
      by simp [llLQRRunCost_apply, Q, R, uRef, uPaper, ξPaper], ∅, fun t _ ↦ by
        rw [hp]
        simpa [smul_eq_mul] using ((hasDerivAt_id t).smul_const vNeg).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s ↦ by ext i; simp [ξPaper, vNeg, smul_eq_mul])⟩,
    fun t ht ↦ by
      rw [llLQRFeedback_of_mem_availSet R B uRef μ ht]
      ext i; simp [R, B, uOpt, uRef, μ],
    fun t _ ↦ by ext i; simp [R, B, uPaper, μ],
    by simp [Dynamics.bolzaCost_apply, llLQRRunCost_apply, llLQRTermCost_apply, Q, R, Qf, uRef,
      uOpt, ξOpt],
    by simp [Dynamics.bolzaCost_apply, llLQRRunCost_apply, llLQRTermCost_apply, Q, R, Qf, uRef,
      uPaper, ξPaper, dotProduct]; norm_num⟩

end LQRSufficiencyAndUniqueness

end ContinuousLLLQR

end Papers.arxiv_2512_18984
