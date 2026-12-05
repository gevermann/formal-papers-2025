module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosper Rosaire Mama Assandje, Joseph
   Dongho, Thomas Bouetou Bouetou, "Completely Integrable Gradient System on the bivariate beta
   statistical manifold", arXiv:2508.04523, https://arxiv.org/abs/2508.04523v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2508_04523/README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2508_04523.AsymptoticMetric
public import Papers.arxiv_2508_04523.ExactIntegrability
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Asymptotic Gradient-Flow Linearization, Complete Integrability, and Lax Pair

This module formalizes the dynamical and integrable-systems structure of the Stirling asymptotic
gradient flow on the regular domain `(1, ∞)³ \ (V ∪ D)`:

1. Exact linearization of the asymptotic gradient flow in dual coordinates (`dη/dt = -η`) and
   exponential decay along convex time intervals (`η(t) = e^{-(t - t₀)} η(t₀)`).
2. Identification of the asymptotic Hamiltonian with the pullback of `canonicalHamiltonian`,
   vanishing of its self-Poisson bracket, and conservation (`dH/dt = 0`) along the gradient flow.
3. Explicit partial derivatives of the 4D canonical coordinates `(P₁, Q₁, P'₁, Q'₁)` with respect
   to `(a, b, c)` and the 4D canonical Hamiltonian embedding with Poisson-tensor form, invariant
   hypersurface `Q₁ P'₁ = 1`, commuting first integrals in involution, and linearly independent
   differentials.
4. The 3×3 symmetric Lax pair representation `(asympLaxL, asympLaxN)` via `Matrix.IsLaxPairAt`
   and conservation of all matrix-power traces.
5. A joint intended-domain non-vacuity witness at `(2, 3, 4)` with a non-stationary tangent curve.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2508_04523

open Real
open scoped Matrix

/-! ### Dual-Coordinate Linearization and Exponential Decay -/

private lemma vec3_eta (θ : Fin 3 → ℝ) : ![θ 0, θ 1, θ 2] = θ := by
  ext i
  fin_cases i <;> rfl

private lemma hasDerivAt_neg_log_sub_half_div_aux {x : ℝ} (hx : x - 1 ≠ 0) :
    HasDerivAt (fun u ↦ -Real.log (u - 1) - (1 / 2) / (u - 1))
      (-((x - 3 / 2) / (x - 1) ^ 2)) x := by
  have hlog : HasDerivAt (fun u ↦ Real.log (u - 1)) (1 / (x - 1)) x := by
    have h := (Real.hasDerivAt_log hx).comp x ((hasDerivAt_id x).sub_const 1)
    exact h.congr_deriv (by simp [one_div])
  have hinv : HasDerivAt (fun u : ℝ ↦ (u - 1)⁻¹) (-(1 / (x - 1) ^ 2)) x :=
    (((hasDerivAt_id x).sub_const 1).inv hx).congr_deriv (by simp only [id]; ring)
  have hdiv : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) / (u - 1))
      ((1 / 2) * -(1 / (x - 1) ^ 2)) x :=
    (hinv.const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by ring)
  exact (hlog.neg.sub hdiv).congr_deriv (by field_simp; ring)

/-- Along any trajectory of `asympGradField` passing through `asympRegDomain` at time `t`, the
asymptotic dual coordinates satisfy the linear ODE `dη/dt = -η`. -/
theorem asympDualCoord_hasDerivAt_of_gradFlow {θ : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hθ : θ t ∈ asympRegDomain)
    (hflow : ∀ i, HasDerivAt (fun s ↦ θ s i) (asympGradField (θ t 0) (θ t 1) (θ t 2) i) t) :
    ∀ i, HasDerivAt (fun s ↦ asympDualCoord (θ s 0) (θ s 1) (θ s 2) i)
      (-(asympDualCoord (θ t 0) (θ t 1) (θ t 2) i)) t := by
  set a := θ t 0
  set b := θ t 1
  set c := θ t 2
  set v := asympGradField a b c
  have hreg : ![a, b, c] ∈ asympRegDomain := by
    rwa [vec3_eta (θ t)]
  have hdom := (mem_asympRegDomain_iff.mp hreg).1
  rcases mem_asympDomain_iff.mp hdom with ⟨ha, hb, hc⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at ha hb hc
  have hs' : a + b + c - 1 ≠ 0 := by linarith
  have hGv : asympMetric a b c *ᵥ v = -(asympDualCoord a b c) :=
    asympMetric_mulVec_asympGradField hreg
  have hsum : HasDerivAt (fun s ↦ Real.log (θ s 0 + θ s 1 + θ s 2 - 1))
      ((a + b + c - 1)⁻¹ * (v 0 + v 1 + v 2)) t :=
    ((Real.hasDerivAt_log hs').comp t
      ((((hflow 0).add (hflow 1)).add (hflow 2)).sub_const 1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp)
  intro i
  have hi' : θ t i - 1 ≠ 0 := by
    match i with
    | 0 => change a - 1 ≠ 0; linarith
    | 1 => change b - 1 ≠ 0; linarith
    | 2 => change c - 1 ≠ 0; linarith
  have hpart := (hasDerivAt_neg_log_sub_half_div_aux hi').comp t (hflow i)
  have hcomb := hsum.add hpart
  have heq : (fun s ↦ asympDualCoord (θ s 0) (θ s 1) (θ s 2) i) =
      ((fun s ↦ Real.log (θ s 0 + θ s 1 + θ s 2 - 1)) +
        (fun u ↦ -Real.log (u - 1) - (1 / 2) / (u - 1)) ∘ fun s ↦ θ s i) := by
    ext s
    match i with
    | 0 => simp only [Pi.add_apply, Function.comp_apply, asympDualCoord_zero]; ring
    | 1 => simp only [Pi.add_apply, Function.comp_apply, asympDualCoord_one]; ring
    | 2 => simp only [Pi.add_apply, Function.comp_apply, asympDualCoord_two]; ring
  rw [heq]
  refine hcomb.congr_deriv ?_
  have hrow := congr_fun hGv i
  rw [Pi.neg_apply] at hrow
  rw [← hrow]
  fin_cases i <;>
    · simp [asympMetric_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, a, b, c]
      ring

/-- Along any solution of `asympGradField` in `asympRegDomain`, the exponentially rescaled dual
coordinates `s ↦ exp s * η_i(θ(s))` have zero derivative. -/
theorem hasDerivAt_exp_mul_asympDualCoord_of_gradFlow {θ : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hθ : θ t ∈ asympRegDomain)
    (hflow : ∀ i, HasDerivAt (fun s ↦ θ s i) (asympGradField (θ t 0) (θ t 1) (θ t 2) i) t)
    (i : Fin 3) :
    HasDerivAt (fun s ↦ Real.exp s * asympDualCoord (θ s 0) (θ s 1) (θ s 2) i) 0 t := by
  have hη := asympDualCoord_hasDerivAt_of_gradFlow hθ hflow i
  exact ((Real.hasDerivAt_exp t).mul hη).congr_deriv (by ring)

/-- Exact exponential decay `η(t) = exp (-(t - t₀)) * η(t₀)` along any trajectory of
`asympGradField` on a convex time interval `I`. -/
theorem asympDualCoord_eq_exp_neg_mul_of_gradFlowOn {θ : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I)
    (hsol : ∀ u ∈ I, θ u ∈ asympRegDomain ∧
      ∀ i, HasDerivAt (fun s ↦ θ s i) (asympGradField (θ u 0) (θ u 1) (θ u 2) i) u)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) (i : Fin 3) :
    asympDualCoord (θ t 0) (θ t 1) (θ t 2) i =
      Real.exp (-(t - t₀)) * asympDualCoord (θ t₀ 0) (θ t₀ 1) (θ t₀ 2) i := by
  let f : ℝ → ℝ := fun s ↦ Real.exp s * asympDualCoord (θ s 0) (θ s 1) (θ s 2) i
  have hfd : ∀ u ∈ I, HasFDerivWithinAt f (0 : ℝ →L[ℝ] ℝ) I u := fun u hu ↦ by
    have h0 : ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ) = 0 := by
      ext
      simp
    rw [← h0]
    exact (hasDerivAt_exp_mul_asympDualCoord_of_gradFlow (hsol u hu).1 (hsol u hu).2 i).hasFDerivAt
      |>.hasFDerivWithinAt
  have hle : ‖f t - f t₀‖ ≤ 0 * ‖t - t₀‖ :=
    hI.norm_image_sub_le_of_norm_hasFDerivWithin_le hfd (fun _ _ ↦ by simp) ht₀ ht
  rw [zero_mul] at hle
  have hconst : f t = f t₀ := sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  have hmul := congrArg (fun x ↦ Real.exp (-t) * x) hconst
  dsimp only [f] at hmul
  calc
    asympDualCoord (θ t 0) (θ t 1) (θ t 2) i
      = (Real.exp (-t) * Real.exp t) * asympDualCoord (θ t 0) (θ t 1) (θ t 2) i := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ = Real.exp (-t) * (Real.exp t * asympDualCoord (θ t 0) (θ t 1) (θ t 2) i) := by ring
    _ = Real.exp (-t) * (Real.exp t₀ * asympDualCoord (θ t₀ 0) (θ t₀ 1) (θ t₀ 2) i) := hmul
    _ = (Real.exp (-t) * Real.exp t₀) * asympDualCoord (θ t₀ 0) (θ t₀ 1) (θ t₀ 2) i := by ring
    _ = Real.exp (-(t - t₀)) * asympDualCoord (θ t₀ 0) (θ t₀ 1) (θ t₀ 2) i := by
        rw [← Real.exp_add]
        ring_nf

/-- Specialization of exponential decay from initial time `0`: `η(t) = exp (-t) * η(0)`. -/
theorem asympDualCoord_eq_exp_neg_mul_zero_of_gradFlowOn {θ : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I)
    (hsol : ∀ u ∈ I, θ u ∈ asympRegDomain ∧
      ∀ i, HasDerivAt (fun s ↦ θ s i) (asympGradField (θ u 0) (θ u 1) (θ u 2) i) u)
    {t : ℝ} (h0 : (0 : ℝ) ∈ I) (ht : t ∈ I) (i : Fin 3) :
    asympDualCoord (θ t 0) (θ t 1) (θ t 2) i =
      Real.exp (-t) * asympDualCoord (θ 0 0) (θ 0 1) (θ 0 2) i := by
  simpa using asympDualCoord_eq_exp_neg_mul_of_gradFlowOn hI hsol h0 ht i

/-! ### Asymptotic Hamiltonian and Conservation Along the Gradient Flow -/

/-- The canonical 4D Hamiltonian pulled back along `canonicalLift ∘ asympDualCoord` equals
`asympHamiltonian`. -/
theorem canonicalHamiltonian_canonicalLift_asympDualCoord {a b c : ℝ} :
    canonicalHamiltonian (canonicalLift (asympDualCoord a b c)) = asympHamiltonian a b c := by
  rw [canonicalHamiltonian_def, firstIntegral₁_def, firstIntegral₂_def, asympHamiltonian_def]
  simp [div_eq_inv_mul]

/-- The self-Poisson bracket of `canonicalHamiltonian` vanishes at every lifted asymptotic dual
coordinate point. -/
theorem poissonBracket_canonicalHamiltonian_self_at_asymp (a b c : ℝ) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
      canonicalHamiltonian canonicalHamiltonian (canonicalLift (asympDualCoord a b c)) = 0 :=
  poissonBracket_canonicalHamiltonian_self _

/-- Conservation of `asympHamiltonian` (`dH/dt = 0`) along any trajectory of `asympGradField`
where `η₁ ≠ 0` and `η₂ ≠ 0`. -/
theorem hasDerivAt_asympHamiltonian_of_gradFlow {θ : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hθ : θ t ∈ asympRegDomain)
    (hflow : ∀ i, HasDerivAt (fun s ↦ θ s i) (asympGradField (θ t 0) (θ t 1) (θ t 2) i) t)
    (hη0 : asympDualCoord (θ t 0) (θ t 1) (θ t 2) 0 ≠ 0)
    (hη1 : asympDualCoord (θ t 0) (θ t 1) (θ t 2) 1 ≠ 0) :
    HasDerivAt (fun s ↦ asympHamiltonian (θ s 0) (θ s 1) (θ s 2)) 0 t := by
  have hη := asympDualCoord_hasDerivAt_of_gradFlow hθ hflow
  have hq1 : HasDerivAt
      (fun s ↦ asympDualCoord (θ s 0) (θ s 1) (θ s 2) 1 /
        asympDualCoord (θ s 0) (θ s 1) (θ s 2) 0) 0 t :=
    ((hη 1).div (hη 0) hη0).congr_deriv (by field_simp [hη0]; ring)
  have hq2 : HasDerivAt
      (fun s ↦ asympDualCoord (θ s 0) (θ s 1) (θ s 2) 2 /
        asympDualCoord (θ s 0) (θ s 1) (θ s 2) 1) 0 t :=
    ((hη 2).div (hη 1) hη1).congr_deriv (by field_simp [hη1]; ring)
  have hsum : HasDerivAt
      (fun s ↦ asympDualCoord (θ s 0) (θ s 1) (θ s 2) 1 /
          asympDualCoord (θ s 0) (θ s 1) (θ s 2) 0 +
        asympDualCoord (θ s 0) (θ s 1) (θ s 2) 2 /
          asympDualCoord (θ s 0) (θ s 1) (θ s 2) 1) 0 t :=
    (hq1.add hq2).congr_deriv (by ring)
  exact hsum.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ asympHamiltonian_def (θ s 0) (θ s 1) (θ s 2))

/-! ### Explicit Partial Derivatives of Canonical Coordinates and Complete Integrability -/

/-- Partial derivative of `P₁ = 1 / η₁` with respect to `a` on `(1, ∞)³`. -/
theorem hasDerivAt_canonicalP1_a {a b c : ℝ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c)
    (hη0 : asympDualCoord a b c 0 ≠ 0) :
    HasDerivAt (fun x ↦ (canonicalLift (asympDualCoord x b c)).1 0)
      (-(asympMetric a b c 0 0) / (asympDualCoord a b c 0) ^ 2) a := by
  have h := (hasDerivAt_asympDualCoord_a ha hb hc 0).inv hη0
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by simp [Pi.inv_apply])

/-- Partial derivative of `P₁ = 1 / η₁` with respect to `b` on `(1, ∞)³`. -/
theorem hasDerivAt_canonicalP1_b {a b c : ℝ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c)
    (hη0 : asympDualCoord a b c 0 ≠ 0) :
    HasDerivAt (fun y ↦ (canonicalLift (asympDualCoord a y c)).1 0)
      (-1 / ((asympDualCoord a b c 0) ^ 2 * (a + b + c - 1))) b := by
  have h := (hasDerivAt_asympDualCoord_b ha hb hc 0).inv hη0
  refine (h.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by simp [Pi.inv_apply])).congr_deriv ?_
  have hs' : a + b + c - 1 ≠ 0 := by linarith
  simp only [asympMetric_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hη0, hs']

/-- Partial derivative of `P₁ = 1 / η₁` with respect to `c` on `(1, ∞)³`. -/
theorem hasDerivAt_canonicalP1_c {a b c : ℝ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c)
    (hη0 : asympDualCoord a b c 0 ≠ 0) :
    HasDerivAt (fun z ↦ (canonicalLift (asympDualCoord a b z)).1 0)
      (-1 / ((asympDualCoord a b c 0) ^ 2 * (a + b + c - 1))) c := by
  have h := (hasDerivAt_asympDualCoord_c ha hb hc 0).inv hη0
  refine (h.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ by simp [Pi.inv_apply])).congr_deriv ?_
  have hs' : a + b + c - 1 ≠ 0 := by linarith
  have hm : asympMetric a b c 0 2 = 1 / (a + b + c - 1) := by
    simp only [asympMetric_def]
    rfl
  rw [hm]
  field_simp [hη0, hs']

/-- Partial derivative of `Q₁ = η₂` with respect to `a` on `(1, ∞)³`. -/
theorem hasDerivAt_canonicalQ1_a {a b c : ℝ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) :
    HasDerivAt (fun x ↦ (canonicalLift (asympDualCoord x b c)).2 0) (1 / (a + b + c - 1)) a := by
  have h := hasDerivAt_asympDualCoord_a ha hb hc 1
  have hm : asympMetric a b c 1 0 = 1 / (a + b + c - 1) := by
    simp only [asympMetric_def]
    rfl
  simpa only [canonicalLift_snd_zero, hm] using h

/-- Partial derivative of `Q₁ = η₂` with respect to `b` on `(1, ∞)³`. -/
theorem hasDerivAt_canonicalQ1_b {a b c : ℝ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) :
    HasDerivAt (fun y ↦ (canonicalLift (asympDualCoord a y c)).2 0)
      (asympMetric a b c 1 1) b := by
  simpa only [canonicalLift_snd_zero] using hasDerivAt_asympDualCoord_b ha hb hc 1

/-- Partial derivative of `Q₁ = η₂` with respect to `c` on `(1, ∞)³`. -/
theorem hasDerivAt_canonicalQ1_c {a b c : ℝ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) :
    HasDerivAt (fun z ↦ (canonicalLift (asympDualCoord a b z)).2 0) (1 / (a + b + c - 1)) c := by
  have h := hasDerivAt_asympDualCoord_c ha hb hc 1
  have hm : asympMetric a b c 1 2 = 1 / (a + b + c - 1) := by
    simp only [asympMetric_def]
    rfl
  simpa only [canonicalLift_snd_zero, hm] using h

/-- Partial derivative of `P'₁ = 1 / η₂` with respect to `a` on `(1, ∞)³`. -/
theorem hasDerivAt_canonicalP1'_a {a b c : ℝ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c)
    (hη1 : asympDualCoord a b c 1 ≠ 0) :
    HasDerivAt (fun x ↦ (canonicalLift (asympDualCoord x b c)).1 1)
      (-1 / ((asympDualCoord a b c 1) ^ 2 * (a + b + c - 1))) a := by
  have h := (hasDerivAt_asympDualCoord_a ha hb hc 1).inv hη1
  refine (h.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ by simp [Pi.inv_apply])).congr_deriv ?_
  have hs' : a + b + c - 1 ≠ 0 := by linarith
  have hm : asympMetric a b c 1 0 = 1 / (a + b + c - 1) := by
    simp only [asympMetric_def]
    rfl
  rw [hm]
  field_simp [hη1, hs']

/-- Partial derivative of `P'₁ = 1 / η₂` with respect to `b` on `(1, ∞)³`. -/
theorem hasDerivAt_canonicalP1'_b {a b c : ℝ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c)
    (hη1 : asympDualCoord a b c 1 ≠ 0) :
    HasDerivAt (fun y ↦ (canonicalLift (asympDualCoord a y c)).1 1)
      (-(asympMetric a b c 1 1) / (asympDualCoord a b c 1) ^ 2) b := by
  have h := (hasDerivAt_asympDualCoord_b ha hb hc 1).inv hη1
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by simp [Pi.inv_apply])

/-- Partial derivative of `P'₁ = 1 / η₂` with respect to `c` on `(1, ∞)³`. -/
theorem hasDerivAt_canonicalP1'_c {a b c : ℝ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c)
    (hη1 : asympDualCoord a b c 1 ≠ 0) :
    HasDerivAt (fun z ↦ (canonicalLift (asympDualCoord a b z)).1 1)
      (-1 / ((asympDualCoord a b c 1) ^ 2 * (a + b + c - 1))) c := by
  have h := (hasDerivAt_asympDualCoord_c ha hb hc 1).inv hη1
  refine (h.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ by simp [Pi.inv_apply])).congr_deriv ?_
  have hs' : a + b + c - 1 ≠ 0 := by linarith
  have hm : asympMetric a b c 1 2 = 1 / (a + b + c - 1) := by
    simp only [asympMetric_def]
    rfl
  rw [hm]
  field_simp [hη1, hs']

/-- Partial derivative of `Q'₁ = η₃` with respect to `a` on `(1, ∞)³`. -/
theorem hasDerivAt_canonicalQ1'_a {a b c : ℝ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) :
    HasDerivAt (fun x ↦ (canonicalLift (asympDualCoord x b c)).2 1) (1 / (a + b + c - 1)) a := by
  have h := hasDerivAt_asympDualCoord_a ha hb hc 2
  have hm : asympMetric a b c 2 0 = 1 / (a + b + c - 1) := by
    simp only [asympMetric_def]
    rfl
  simpa only [canonicalLift_snd_one, hm] using h

/-- Partial derivative of `Q'₁ = η₃` with respect to `b` on `(1, ∞)³`. -/
theorem hasDerivAt_canonicalQ1'_b {a b c : ℝ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) :
    HasDerivAt (fun y ↦ (canonicalLift (asympDualCoord a y c)).2 1) (1 / (a + b + c - 1)) b := by
  have h := hasDerivAt_asympDualCoord_b ha hb hc 2
  have hm : asympMetric a b c 2 1 = 1 / (a + b + c - 1) := by
    simp only [asympMetric_def]
    rfl
  simpa only [canonicalLift_snd_one, hm] using h

/-- Partial derivative of `Q'₁ = η₃` with respect to `c` on `(1, ∞)³`. -/
theorem hasDerivAt_canonicalQ1'_c {a b c : ℝ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) :
    HasDerivAt (fun z ↦ (canonicalLift (asympDualCoord a b z)).2 1)
      (asympMetric a b c 2 2) c := by
  simpa only [canonicalLift_snd_one] using hasDerivAt_asympDualCoord_c ha hb hc 2

/-- Complete Liouville integrability of the 4D canonical Hamiltonian embedding of the asymptotic
gradient flow: Hamilton's equations under `TauCeti.stdSymplecticForm`, Poisson-tensor matrix
representation, invariance of the 3D hypersurface `Q₁ P'₁ = 1`, conservation of the two commuting
first integrals `firstIntegral₁` and `firstIntegral₂`, vanishing of their Poisson bracket, and
linear independence of their differentials. -/
theorem asymp_gradFlow_canonical_hamiltonian {θ : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hθ : θ t ∈ asympRegDomain)
    (hflow : ∀ i, HasDerivAt (fun s ↦ θ s i) (asympGradField (θ t 0) (θ t 1) (θ t 2) i) t)
    (hη0 : asympDualCoord (θ t 0) (θ t 1) (θ t 2) 0 ≠ 0)
    (hη1 : asympDualCoord (θ t 0) (θ t 1) (θ t 2) 1 ≠ 0) :
    let z : ℝ → PhaseSpace4 := fun s ↦ canonicalLift (asympDualCoord (θ s 0) (θ s 1) (θ s 2))
    let XH : PhaseSpace4 :=
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
        canonicalHamiltonian (z t)
    HasDerivAt z XH t ∧
    toPQVec XH = poissonTensor4 *ᵥ ![(z t).2 0, (z t).1 0, (z t).2 1, (z t).1 1] ∧
    ((z t).2 0 * (z t).1 1 = 1 ∧ HasDerivAt (fun s ↦ (z s).2 0 * (z s).1 1) 0 t) ∧
    (HasDerivAt (fun s ↦ firstIntegral₁ (z s)) 0 t ∧
      HasDerivAt (fun s ↦ firstIntegral₂ (z s)) 0 t) ∧
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
      firstIntegral₁ firstIntegral₂ (z t) = 0 ∧
    LinearIndependent ℝ ![fderiv ℝ firstIntegral₁ (z t), fderiv ℝ firstIntegral₂ (z t)] := by
  intro z XH
  have hη := asympDualCoord_hasDerivAt_of_gradFlow hθ hflow
  have hinv0 : HasDerivAt (fun s ↦ (asympDualCoord (θ s 0) (θ s 1) (θ s 2) 0)⁻¹)
      (asympDualCoord (θ t 0) (θ t 1) (θ t 2) 0)⁻¹ t := by
    convert (hη 0).inv hη0 using 1
    field_simp [hη0]
  have hinv1 : HasDerivAt (fun s ↦ (asympDualCoord (θ s 0) (θ s 1) (θ s 2) 1)⁻¹)
      (asympDualCoord (θ t 0) (θ t 1) (θ t 2) 1)⁻¹ t := by
    convert (hη 1).inv hη1 using 1
    field_simp [hη1]
  have hfst : HasDerivAt (fun s ↦ (z s).1) (z t).1 t := by
    have hpi : HasDerivAt
        (fun s ↦ ![(asympDualCoord (θ s 0) (θ s 1) (θ s 2) 0)⁻¹,
          (asympDualCoord (θ s 0) (θ s 1) (θ s 2) 1)⁻¹])
        ![(asympDualCoord (θ t 0) (θ t 1) (θ t 2) 0)⁻¹,
          (asympDualCoord (θ t 0) (θ t 1) (θ t 2) 1)⁻¹] t := by
      rw [hasDerivAt_pi]
      intro j
      fin_cases j <;> [exact hinv0; exact hinv1]
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap
    have hcl := e.hasFDerivAt.comp_hasDerivAt t hpi
    simpa [z, e, canonicalLift_def, Function.comp_def] using hcl
  have hsnd : HasDerivAt (fun s ↦ (z s).2) (-(z t).2) t := by
    have hpi : HasDerivAt
        (fun s ↦ ![asympDualCoord (θ s 0) (θ s 1) (θ s 2) 1,
          asympDualCoord (θ s 0) (θ s 1) (θ s 2) 2])
        ![-(asympDualCoord (θ t 0) (θ t 1) (θ t 2) 1),
          -(asympDualCoord (θ t 0) (θ t 1) (θ t 2) 2)] t := by
      rw [hasDerivAt_pi]
      intro j
      fin_cases j <;> [exact hη 1; exact hη 2]
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap
    have hcl := e.hasFDerivAt.comp_hasDerivAt t hpi
    convert hcl using 1
    · ext s
      simp [z, e, canonicalLift_def]
    · ext j
      fin_cases j <;> simp [z, e, canonicalLift_def]
  have hlift : HasDerivAt z XH t := by
    dsimp only [XH]
    rw [hamiltonianVectorField_canonicalHamiltonian]
    exact hfst.prodMk hsnd
  have hconstr_deriv : HasDerivAt (fun s ↦ (z s).2 0 * (z s).1 1) 0 t := by
    have hmul := (hη 1).mul hinv1
    refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv
      (by ring)
    simp [z]
  have hH1 : HasDerivAt (fun s ↦ firstIntegral₁ (z s)) 0 t := by
    have hmul := hinv0.mul (hη 1)
    refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv
      (by ring)
    simp [z, firstIntegral₁_def]
  have hH2 : HasDerivAt (fun s ↦ firstIntegral₂ (z s)) 0 t := by
    have hmul := hinv1.mul (hη 2)
    refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv
      (by ring)
    simp [z, firstIntegral₂_def]
  refine ⟨hlift, toPQVec_hamiltonianVectorField_eq_poissonTensor4 (z t),
    ⟨canonicalLift_invariant_constraint hη1, hconstr_deriv⟩, ⟨hH1, hH2⟩,
    poissonBracket_firstIntegral₁_firstIntegral₂ (z t), ?_⟩
  exact linearIndependent_fderiv_firstIntegrals
    (Or.inl (by simpa [z] using inv_ne_zero hη0))
    (Or.inl (by simpa [z] using inv_ne_zero hη1))

/-! ### Lax Pair Representation and Trace Conservation -/

/-- The 3×3 Lax matrix `asympLaxL a b c` is symmetric. -/
theorem isSymm_asympLaxL (a b c : ℝ) : (asympLaxL a b c).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [asympLaxL_def]

/-- The trace of `asympLaxL a b c` equals `asympHamiltonian a b c`. -/
theorem trace_asympLaxL (a b c : ℝ) : (asympLaxL a b c).trace = asympHamiltonian a b c := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, asympLaxL_def, asympHamiltonian_def]

/-- The determinant of `asympLaxL a b c` vanishes identically. -/
theorem det_asympLaxL (a b c : ℝ) : (asympLaxL a b c).det = 0 := by
  rw [Matrix.det_fin_three, asympLaxL_def]
  simp

/-- Characteristic polynomial of the 3×3 Lax matrix `asympLaxL a b c` (`Manuscript.tex:1259-1262`):
`det(X I - L) = X² (X - H(a, b, c))`, showing the eigenvalues of `L` are `0, 0, H`. -/
theorem charpoly_asympLaxL {a b c : ℝ}
    (hη1 : asympDualCoord a b c 1 ≠ 0)
    (hpos : 0 ≤ asympDualCoord a b c 2 / asympDualCoord a b c 0) :
    (asympLaxL a b c).charpoly =
      Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C (asympHamiltonian a b c)) := by
  have hCsq :
      Polynomial.C (Real.sqrt (asympDualCoord a b c 2 / asympDualCoord a b c 0)) *
        Polynomial.C (Real.sqrt (asympDualCoord a b c 2 / asympDualCoord a b c 0)) =
      Polynomial.C (asympDualCoord a b c 2 / asympDualCoord a b c 0) := by
    rw [← Polynomial.C_mul, Real.mul_self_sqrt hpos]
  have hCprod :
      Polynomial.C (asympDualCoord a b c 1 / asympDualCoord a b c 0) *
        Polynomial.C (asympDualCoord a b c 2 / asympDualCoord a b c 1) =
      Polynomial.C (asympDualCoord a b c 2 / asympDualCoord a b c 0) := by
    rw [← Polynomial.C_mul, mul_comm, div_mul_div_cancel₀ hη1]
  rw [Matrix.charpoly, Matrix.det_fin_three, asympLaxL_def, asympHamiltonian_def]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne,
    ne_eq, Fin.reduceEq, not_false_eq_true, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_zero,
    map_add, sub_zero, zero_sub, mul_zero, zero_mul, sub_self, add_zero]
  linear_combination Polynomial.X * hCprod - Polynomial.X * hCsq

/-- The commutator `[asympLaxL a b c, asympLaxN ℓ]` vanishes identically for every `ℓ : ℝ`. -/
theorem adCommutator_asympLaxL_asympLaxN (a b c ℓ : ℝ) :
    Matrix.adCommutator (asympLaxL a b c) (asympLaxN ℓ) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.adCommutator_apply, asympLaxL_def, asympLaxN_def, mul_comm]

/-- Along any trajectory of `asympGradField` in `asympRegDomain` with `η₁ ≠ 0`, `η₂ ≠ 0`, and
`0 < η₃ / η₁`, the Lax matrix `asympLaxL` has entrywise zero time derivative. -/
theorem hasEntryDerivAt_asympLaxL_of_gradFlow {θ : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hθ : θ t ∈ asympRegDomain)
    (hflow : ∀ i, HasDerivAt (fun s ↦ θ s i) (asympGradField (θ t 0) (θ t 1) (θ t 2) i) t)
    (hη0 : asympDualCoord (θ t 0) (θ t 1) (θ t 2) 0 ≠ 0)
    (hη1 : asympDualCoord (θ t 0) (θ t 1) (θ t 2) 1 ≠ 0)
    (hpos : 0 < asympDualCoord (θ t 0) (θ t 1) (θ t 2) 2 /
      asympDualCoord (θ t 0) (θ t 1) (θ t 2) 0) :
    Matrix.HasEntryDerivAt (fun s ↦ asympLaxL (θ s 0) (θ s 1) (θ s 2)) 0 t := by
  have hη := asympDualCoord_hasDerivAt_of_gradFlow hθ hflow
  have hq10 : HasDerivAt
      (fun s ↦ asympDualCoord (θ s 0) (θ s 1) (θ s 2) 1 /
        asympDualCoord (θ s 0) (θ s 1) (θ s 2) 0) 0 t :=
    ((hη 1).div (hη 0) hη0).congr_deriv (by field_simp [hη0]; ring)
  have hq21 : HasDerivAt
      (fun s ↦ asympDualCoord (θ s 0) (θ s 1) (θ s 2) 2 /
        asympDualCoord (θ s 0) (θ s 1) (θ s 2) 1) 0 t :=
    ((hη 2).div (hη 1) hη1).congr_deriv (by field_simp [hη1]; ring)
  have hq20 : HasDerivAt
      (fun s ↦ asympDualCoord (θ s 0) (θ s 1) (θ s 2) 2 /
        asympDualCoord (θ s 0) (θ s 1) (θ s 2) 0) 0 t :=
    ((hη 2).div (hη 0) hη0).congr_deriv (by field_simp [hη0]; ring)
  have hsqrt : HasDerivAt
      (fun s ↦ Real.sqrt (asympDualCoord (θ s 0) (θ s 1) (θ s 2) 2 /
        asympDualCoord (θ s 0) (θ s 1) (θ s 2) 0)) 0 t :=
    ((Real.hasDerivAt_sqrt hpos.ne').comp t hq20).congr_deriv (by ring)
  rw [Matrix.hasEntryDerivAt_iff]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [asympLaxL_def, Matrix.zero_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
  · exact hq10
  · exact hasDerivAt_const t (0 : ℝ)
  · exact hsqrt
  · exact hasDerivAt_const t (0 : ℝ)
  · exact hasDerivAt_const t (0 : ℝ)
  · exact hasDerivAt_const t (0 : ℝ)
  · exact hsqrt
  · exact hasDerivAt_const t (0 : ℝ)
  · exact hq21

/-- Lax pair representation along any trajectory of `asympGradField` in `asympRegDomain` with
`η₁ ≠ 0`, `η₂ ≠ 0`, and `0 < η₃ / η₁`: `(asympLaxL, asympLaxN ℓ)` satisfies `Matrix.IsLaxPairAt`
for every `ℓ : ℝ`. -/
theorem isLaxPairAt_asympLax_of_gradFlow {θ : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hθ : θ t ∈ asympRegDomain)
    (hflow : ∀ i, HasDerivAt (fun s ↦ θ s i) (asympGradField (θ t 0) (θ t 1) (θ t 2) i) t)
    (hη0 : asympDualCoord (θ t 0) (θ t 1) (θ t 2) 0 ≠ 0)
    (hη1 : asympDualCoord (θ t 0) (θ t 1) (θ t 2) 1 ≠ 0)
    (hpos : 0 < asympDualCoord (θ t 0) (θ t 1) (θ t 2) 2 /
      asympDualCoord (θ t 0) (θ t 1) (θ t 2) 0)
    (ℓ : ℝ) :
    Matrix.IsLaxPairAt (fun s ↦ asympLaxL (θ s 0) (θ s 1) (θ s 2)) (fun _ ↦ asympLaxN ℓ) t := by
  rw [Matrix.isLaxPairAt_iff, adCommutator_asympLaxL_asympLaxN]
  exact hasEntryDerivAt_asympLaxL_of_gradFlow hθ hflow hη0 hη1 hpos

/-- All spectral power traces `tr(L(t)^k)` have zero time derivative along the asymptotic gradient
flow. -/
theorem hasDerivAt_trace_asympLaxL_pow {θ : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hθ : θ t ∈ asympRegDomain)
    (hflow : ∀ i, HasDerivAt (fun s ↦ θ s i) (asympGradField (θ t 0) (θ t 1) (θ t 2) i) t)
    (hη0 : asympDualCoord (θ t 0) (θ t 1) (θ t 2) 0 ≠ 0)
    (hη1 : asympDualCoord (θ t 0) (θ t 1) (θ t 2) 1 ≠ 0)
    (hpos : 0 < asympDualCoord (θ t 0) (θ t 1) (θ t 2) 2 /
      asympDualCoord (θ t 0) (θ t 1) (θ t 2) 0)
    (k : ℕ) :
    HasDerivAt (fun s ↦ (asympLaxL (θ s 0) (θ s 1) (θ s 2) ^ k).trace) 0 t :=
  (isLaxPairAt_asympLax_of_gradFlow hθ hflow hη0 hη1 hpos 0).hasDerivAt_trace_pow k

/-- In particular, the Lax matrix trace `tr(L(t)) = H(t)` has zero time derivative along the
asymptotic gradient flow. -/
theorem hasDerivAt_trace_asympLaxL {θ : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hθ : θ t ∈ asympRegDomain)
    (hflow : ∀ i, HasDerivAt (fun s ↦ θ s i) (asympGradField (θ t 0) (θ t 1) (θ t 2) i) t)
    (hη0 : asympDualCoord (θ t 0) (θ t 1) (θ t 2) 0 ≠ 0)
    (hη1 : asympDualCoord (θ t 0) (θ t 1) (θ t 2) 1 ≠ 0)
    (hpos : 0 < asympDualCoord (θ t 0) (θ t 1) (θ t 2) 2 /
      asympDualCoord (θ t 0) (θ t 1) (θ t 2) 0) :
    HasDerivAt (fun s ↦ (asympLaxL (θ s 0) (θ s 1) (θ s 2)).trace) 0 t := by
  simpa only [pow_one] using hasDerivAt_trace_asympLaxL_pow hθ hflow hη0 hη1 hpos 1

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

/-- Joint intended-domain non-vacuity witness at `(a, b, c) = (2, 3, 4)`:
membership in `asympRegDomain`, strict positivity of all three asymptotic dual coordinates,
nonvanishing of `asympGradField 2 3 4`, linear independence of the first-integral differentials at
the canonical lift, and an explicit tangent curve realizing the gradient flow, canonical
Hamiltonian flow, and Lax pair representation at `t = 0`. -/
theorem joint_nonvacuity_asymp_point :
    ![(2 : ℝ), 3, 4] ∈ asympRegDomain ∧
    (0 < asympDualCoord 2 3 4 0 ∧ 0 < asympDualCoord 2 3 4 1 ∧ 0 < asympDualCoord 2 3 4 2) ∧
    asympGradField 2 3 4 ≠ 0 ∧
    LinearIndependent ℝ
      ![fderiv ℝ firstIntegral₁ (canonicalLift (asympDualCoord 2 3 4)),
        fderiv ℝ firstIntegral₂ (canonicalLift (asympDualCoord 2 3 4))] ∧
    ∃ θ : ℝ → Fin 3 → ℝ,
      θ 0 = ![(2 : ℝ), 3, 4] ∧
      (∀ i, HasDerivAt (fun s ↦ θ s i) (asympGradField (θ 0 0) (θ 0 1) (θ 0 2) i) 0) ∧
      Matrix.IsLaxPairAt (fun s ↦ asympLaxL (θ s 0) (θ s 1) (θ s 2)) (fun _ ↦ asympLaxN 1) 0 := by
  have hreg : ![(2 : ℝ), 3, 4] ∈ asympRegDomain := by
    rw [mem_asympRegDomain_iff, mem_asympDomain_iff]
    refine ⟨by norm_num, ?_, ?_⟩
    · intro hV
      have h0 : asympDetPoly 2 3 4 = 0 :=
        asympDetPoly_eq_zero_iff.mpr (Set.mem_union_left _ hV)
      rw [asympDetPoly_def] at h0
      norm_num at h0
    · intro hD
      have h0 : asympDetPoly 2 3 4 = 0 :=
        asympDetPoly_eq_zero_iff.mpr (Set.mem_union_right _ hD)
      rw [asympDetPoly_def] at h0
      norm_num at h0
  have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hη0_pos : 0 < asympDualCoord 2 3 4 0 := by
    rw [asympDualCoord_zero]
    have hlog : (1 / 2 : ℝ) < Real.log (8 : ℝ) := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have hle : Real.exp (1 / 2 : ℝ) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
      linarith
    have h1 : (2 : ℝ) + 3 + 4 - 1 = 8 := by norm_num
    have h2 : (2 : ℝ) - 1 = 1 := by norm_num
    rw [h1, h2, Real.log_one]
    linarith
  have hη1_pos : 0 < asympDualCoord 2 3 4 1 := by
    rw [asympDualCoord_one]
    have hlog : (1 / 4 : ℝ) < Real.log (4 : ℝ) := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have hle : Real.exp (1 / 4 : ℝ) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
      linarith
    have h1 : (2 : ℝ) + 3 + 4 - 1 = 8 := by norm_num
    have h2 : (3 : ℝ) - 1 = 2 := by norm_num
    have h8 : Real.log (8 : ℝ) - Real.log (2 : ℝ) = Real.log (4 : ℝ) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    rw [h1, h2]
    linarith
  have hη2_pos : 0 < asympDualCoord 2 3 4 2 := by
    rw [asympDualCoord_two]
    have hlog : (1 / 2 : ℝ) < Real.log (8 / 3 : ℝ) := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < (8 / 3 : ℝ) ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
        linarith
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have h1 : (2 : ℝ) + 3 + 4 - 1 = 8 := by norm_num
    have h2 : (4 : ℝ) - 1 = 3 := by norm_num
    have h83 : Real.log (8 : ℝ) - Real.log (3 : ℝ) = Real.log (8 / 3 : ℝ) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
    rw [h1, h2]
    linarith
  have hgrad_ne : asympGradField 2 3 4 ≠ 0 := by
    intro hzero
    have hGv := asympMetric_mulVec_asympGradField hreg
    rw [hzero, Matrix.mulVec_zero] at hGv
    have h0 := congr_fun hGv 0
    simp only [Pi.zero_apply, Pi.neg_apply] at h0
    linarith
  have hlin : LinearIndependent ℝ
      ![fderiv ℝ firstIntegral₁ (canonicalLift (asympDualCoord 2 3 4)),
        fderiv ℝ firstIntegral₂ (canonicalLift (asympDualCoord 2 3 4))] :=
    linearIndependent_fderiv_firstIntegrals
      (Or.inl (by simpa using inv_ne_zero hη0_pos.ne'))
      (Or.inl (by simpa using inv_ne_zero hη1_pos.ne'))
  refine ⟨hreg, ⟨hη0_pos, hη1_pos, hη2_pos⟩, hgrad_ne, hlin, ?_⟩
  let θ : ℝ → Fin 3 → ℝ := fun s ↦ ![(2 : ℝ), 3, 4] + s • asympGradField 2 3 4
  have hθ0 : θ 0 = ![(2 : ℝ), 3, 4] := by
    simp [θ]
  have hflow0 : ∀ i, HasDerivAt (fun s ↦ θ s i)
      (asympGradField (θ 0 0) (θ 0 1) (θ 0 2) i) 0 := by
    intro i
    have hmul : HasDerivAt (fun s : ℝ ↦ s * asympGradField 2 3 4 i)
        (asympGradField 2 3 4 i) 0 :=
      ((hasDerivAt_id (0 : ℝ)).mul_const (asympGradField 2 3 4 i)).congr_deriv (by ring)
    have hc : HasDerivAt (fun s ↦ θ s i) (asympGradField 2 3 4 i) 0 := by
      refine (hmul.const_add (![(2 : ℝ), 3, 4] i)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ ?_)
      simp only [θ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hθ0_vals : θ 0 0 = 2 ∧ θ 0 1 = 3 ∧ θ 0 2 = 4 := by
      simp [hθ0]
    rw [hθ0_vals.1, hθ0_vals.2.1, hθ0_vals.2.2]
    exact hc
  refine ⟨θ, hθ0, hflow0, ?_⟩
  have hθ_reg : θ 0 ∈ asympRegDomain := by
    rwa [hθ0]
  have hθ0_vals : θ 0 0 = 2 ∧ θ 0 1 = 3 ∧ θ 0 2 = 4 := by
    simp [hθ0]
  exact isLaxPairAt_asympLax_of_gradFlow hθ_reg hflow0
    (by rw [hθ0_vals.1, hθ0_vals.2.1, hθ0_vals.2.2]; exact hη0_pos.ne')
    (by rw [hθ0_vals.1, hθ0_vals.2.1, hθ0_vals.2.2]; exact hη1_pos.ne')
    (by rw [hθ0_vals.1, hθ0_vals.2.1, hθ0_vals.2.2]; exact div_pos hη2_pos hη0_pos) 1

end Papers.arxiv_2508_04523
