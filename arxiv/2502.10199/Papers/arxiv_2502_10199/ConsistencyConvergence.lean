module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Andrieu, J. M. Sanz-Serna, "On
   the unconventional Hug integrator", arXiv:2502.10199v2, https://arxiv.org/abs/2502.10199v2, DOI:
   https://doi.org/10.1093/imanum/drag027. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2502_10199.DiscreteHug
public import Papers.arxiv_2502_10199.HugODE
public import Papers.arxiv_2502_10199.ProjectorDeriv
public import Papers.arxiv_2502_10199.Projectors

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Consistency and Second-Order Supraconvergence of the Hug Integrator

Formalization of Section 3.3 (`\eqref{eq:definition}`, `\eqref{eq:sigma}`–`\eqref{eq:tau}`,
Theorem 5 `\label{th:consistency}`, Theorem 6 `\label{th:convergence}`) and Sections 5.5–5.6
(two-step symmetric method `\widehat{\Psi}_{2\delta} = \Psi_\delta \circ \Psi_\delta`,
`\mathcal{O}(\delta^3)` two-step consistency and constraint increment, and discrete Gronwall
supraconvergence) of Andrieu and Sanz-Serna ("On the unconventional Hug integrator",
`arXiv:2502.10199`).
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2502_10199

section ReferenceGridAndTruncationErrors

variable {m n : ℕ}

/-- Alternating reference velocity `V_k = T(x) v + (-1)^k N(x) v` (`\eqref{eq:definition}`,
line 424). -/
def hugRefVel (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  tangentProj f x v + ((-1 : ℝ) ^ k) • normalProj f x v

theorem hugRefVel_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    hugRefVel f x v k = tangentProj f x v + ((-1 : ℝ) ^ k) • normalProj f x v := rfl

/-- At even step indices `k`, `hugRefVel f x v k = v`. -/
theorem hugRefVel_even (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : Even k) :
    hugRefVel f x v k = v := by
  rw [hugRefVel_def, hk.neg_one_pow (α := ℝ), one_smul, tangentProj_apply_add_normalProj_apply]

/-- At odd step indices `k`, `hugRefVel f x v k = R(x) v`. -/
theorem hugRefVel_odd (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : Odd k) :
    hugRefVel f x v k = hugReflect f x v := by
  rw [hugRefVel_def, hk.neg_one_pow (α := ℝ), neg_one_smul, ← sub_eq_add_neg,
    hugReflect_eq_tangentProj_sub_normalProj, sub_apply]

theorem hugRefVel_succ_eq_hugReflect (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    hugRefVel f x v (k + 1) = hugReflect f x (hugRefVel f x v k) := by
  rw [hugRefVel_def, hugRefVel_def, hugReflect_def, sub_apply, ContinuousLinearMap.id_apply,
    smul_apply, map_add, map_smul, normalProj_apply_tangentProj, normalProj_apply_normalProj,
    pow_succ]
  module

theorem norm_hugRefVel (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖hugRefVel f x v k‖ = ‖v‖ := by
  induction k with
  | zero =>
    rw [hugRefVel_even f x v Even.zero]
  | succ k ih =>
    rw [hugRefVel_succ_eq_hugReflect, norm_hugReflect, ih]

/-- Continuous-time reference grid point `(X_k, V_k) = (x(kδ), v_∥(kδ) + (-1)^k v_⊥(kδ))`
(`\eqref{eq:definition}`). -/
def hugRefGrid (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : ℝ → EuclideanSpace ℝ (Fin n)) (δ : ℝ) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  (x ((k : ℝ) * δ), hugRefVel f (x ((k : ℝ) * δ)) (v ((k : ℝ) * δ)) k)

@[simp]
theorem hugRefGrid_zero (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : ℝ → EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    hugRefGrid f x v δ 0 = (x 0, v 0) := by
  simp [hugRefGrid, hugRefVel_even f (x 0) (v 0) Even.zero]

theorem hugRefGrid_even (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : ℝ → EuclideanSpace ℝ (Fin n)) (δ : ℝ) {k : ℕ} (hk : Even k) :
    hugRefGrid f x v δ k = (x ((k : ℝ) * δ), v ((k : ℝ) * δ)) := by
  simp [hugRefGrid, hugRefVel_even f _ _ hk]

/-- Position local truncation error `σ_{k+1} = X_{k+1} - X_k - δ T(X_k + (δ/2) V_k) V_k`
(`\eqref{eq:sigma}`, line 434). -/
def hugPosTruncationError (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : ℝ → EuclideanSpace ℝ (Fin n)) (δ : ℝ) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  let Xk := x ((k : ℝ) * δ)
  let Vk := hugRefVel f Xk (v ((k : ℝ) * δ)) k
  x (((k + 1 : ℕ) : ℝ) * δ) - Xk - δ • tangentProj f (hugMidpoint δ Xk Vk) Vk

/-- Velocity local truncation error `τ_{k+1} = V_{k+1} - (I - 2 N(X_k + (δ/2) V_k)) V_k`
(`\eqref{eq:tau}`, line 436). -/
def hugVelTruncationError (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : ℝ → EuclideanSpace ℝ (Fin n)) (δ : ℝ) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  let Xk := x ((k : ℝ) * δ)
  let Vk := hugRefVel f Xk (v ((k : ℝ) * δ)) k
  let Vk1 := hugRefVel f (x (((k + 1 : ℕ) : ℝ) * δ)) (v (((k + 1 : ℕ) : ℝ) * δ)) (k + 1)
  Vk1 - (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
    (2 : ℝ) • normalProj f (hugMidpoint δ Xk Vk)) Vk

/-- One-step error identity (`§3.3`, line 440):
`(X_{k+1}, V_{k+1}) - Ψ_δ(X_k, V_k) = (σ_{k+1}, τ_{k+1})`. -/
theorem hugRefGrid_succ_sub_hugStep
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : ℝ → EuclideanSpace ℝ (Fin n)) (δ : ℝ) (k : ℕ) :
    hugRefGrid f x v δ (k + 1) - hugStep f δ (hugRefGrid f x v δ k) =
      (hugPosTruncationError f x v δ k, hugVelTruncationError f x v δ k) := by
  ext i
  · dsimp only [hugRefGrid, hugPosTruncationError]
    simp only [Prod.fst_sub]
    rw [hugStep_fst_eq_tangentProj]
    simp [sub_sub]
  · rfl

/-- Two-step symmetric Hug map `\widehat{\Psi}_{2\delta} = \Psi_\delta \circ \Psi_\delta`
(`§5.6`, line 913). -/
def hugTwoStep (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (δ : ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  hugStep f δ (hugStep f δ p)

theorem hugTwoStep_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (δ : ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    hugTwoStep f δ p = hugStep f δ (hugStep f δ p) := rfl

@[simp]
theorem hugTwoStep_zero (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    hugTwoStep f 0 p = p := by
  rcases p with ⟨x, v⟩
  simp [hugTwoStep_def, hugStep_def, hugMidpoint_def]

/-- Time-reversibility of the two-step method `\widehat{\Psi}_{2\delta}` (`§5.6`, line 914):
`\widehat{\Psi}_{2\delta}(x, v) = (x', v') ↔ \widehat{\Psi}_{2\delta}(x', -v') = (x, -v)`. -/
theorem hugTwoStep_timeReversible (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (δ : ℝ) (x v x' v' : EuclideanSpace ℝ (Fin n)) :
    hugTwoStep f δ (x, v) = (x', v') ↔ hugTwoStep f δ (x', -v') = (x, -v) := by
  rw [hugTwoStep_def, hugTwoStep_def]
  exact hugIter_timeReversible f δ 2 x v x' v'

/-- Negating the stepsize conjugates `hugStep` by velocity reflection `(x, v) ↦ (x, -v)`. -/
theorem hugStep_neg_stepsize (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (δ : ℝ) (x v : EuclideanSpace ℝ (Fin n)) :
    hugStep f (-δ) (x, v) =
      ((hugStep f δ (x, -v)).1, -(hugStep f δ (x, -v)).2) := by
  rw [hugStep_def, hugStep_def, hugMidpoint_def, hugMidpoint_def, hugMidpoint_def,
    hugMidpoint_def]
  have hmid : x + (-δ / 2) • v = x + (δ / 2) • (-v) := by module
  rw [hmid, map_neg, neg_neg]
  ext i <;> simp; ring

/-- Negating the stepsize conjugates `hugTwoStep` by velocity reflection `(x, v) ↦ (x, -v)`. -/
theorem hugTwoStep_neg_stepsize (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (δ : ℝ) (x v : EuclideanSpace ℝ (Fin n)) :
    hugTwoStep f (-δ) (x, v) =
      ((hugTwoStep f δ (x, -v)).1, -(hugTwoStep f δ (x, -v)).2) := by
  simp only [hugTwoStep_def, hugStep_neg_stepsize, neg_neg]

/-- Symmetric-flow inversion identity `\widehat{\Psi}_{-2\delta}(\widehat{\Psi}_{2\delta}(z)) = z`
(`§5.6`, line 914). -/
theorem hugTwoStep_symmetric_inv (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (δ : ℝ) (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    hugTwoStep f (-δ) (hugTwoStep f δ z) = z := by
  rcases z with ⟨x, v⟩
  rcases h1 : hugTwoStep f δ (x, v) with ⟨x', v'⟩
  have hrev : hugTwoStep f δ (x', -v') = (x, -v) :=
    (hugTwoStep_timeReversible f δ x v x' v').mp h1
  rw [hugTwoStep_neg_stepsize, hrev, neg_neg]

/-- Two-step local truncation error
`(x((2j + 2)δ), v((2j + 2)δ)) - \widehat{\Psi}_{2\delta}(x(2jδ), v(2jδ))`
(`§5.6`, lines 918–922). -/
def hugTwoStepRefError (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : ℝ → EuclideanSpace ℝ (Fin n)) (δ : ℝ) (j : ℕ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  hugRefGrid f x v δ (2 * j + 2) - hugTwoStep f δ (hugRefGrid f x v δ (2 * j))

theorem hugTwoStepRefError_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : ℝ → EuclideanSpace ℝ (Fin n)) (δ : ℝ) (j : ℕ) :
    hugTwoStepRefError f x v δ j =
      hugRefGrid f x v δ (2 * j + 2) - hugTwoStep f δ (hugRefGrid f x v δ (2 * j)) := rfl

end ReferenceGridAndTruncationErrors

section AuxiliaryAnalysisLemmas

variable {m n : ℕ}

/-- Second-order Taylor bound from Lipschitz derivative on `[a, b]` (`a ≤ b`):
`‖g(b) - g(a) - (b - a) • g'(a)‖ ≤ (L / 2) * (b - a) ^ 2`. -/
theorem norm_sub_sub_deriv_le_of_deriv_lipschitz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g g' : ℝ → E} {a b L : ℝ} (hab : a ≤ b) (_hL : 0 ≤ L)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hg'_cont : ContinuousOn g' (Set.Icc a b))
    (hlip : ∀ t ∈ Set.Icc a b, ‖g' t - g' a‖ ≤ L * (t - a)) :
    ‖g b - g a - (b - a) • g' a‖ ≤ (L / 2) * (b - a) ^ 2 := by
  have hint1 : IntervalIntegrable g' volume a b :=
    (hg'_cont.mono (Set.uIcc_of_le hab ▸ Set.Subset.rfl)).intervalIntegrable
  have hint2 : IntervalIntegrable (fun _ : ℝ ↦ g' a) volume a b := intervalIntegrable_const
  have hftc : g b - g a - (b - a) • g' a = ∫ t in a..b, (g' t - g' a) := by
    rw [intervalIntegral.integral_sub hint1 hint2,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hderiv t (Set.uIcc_of_le hab ▸ ht)) hint1,
      intervalIntegral.integral_const]
  rw [hftc]
  have hint_bound : IntervalIntegrable (fun t : ℝ ↦ L * (t - a)) volume a b :=
    (continuous_const.mul (continuous_sub_right a)).intervalIntegrable a b
  have hle := intervalIntegral.norm_integral_le_of_norm_le hab
    (Filter.Eventually.of_forall fun t ht ↦ by
      have ht' : t ∈ Set.Ioc a b := Set.uIoc_of_le hab ▸ ht
      exact hlip t ⟨ht'.1.le, ht'.2⟩) hint_bound
  refine hle.trans ?_
  have hd : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ ↦ (L / 2) * (s - a) ^ 2) (L * (t - a)) t := by
    intro t _
    refine (((hasDerivAt_id t).sub (hasDerivAt_const t a)).pow 2 |>.const_mul (L / 2)).congr_deriv
      ?_
    dsimp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_bound]
  ring_nf
  exact le_rfl

/-- Discrete Gronwall inequality (`§5.6`, line 919): if `e 0 = 0` and
`e (j + 1) ≤ (1 + α) * e j + β` (`α, β ≥ 0`), then `e j ≤ β * j * exp(α * j)`. -/
theorem discrete_gronwall_le {e : ℕ → ℝ} {α β : ℝ} (h0 : e 0 = 0) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hstep : ∀ j, e (j + 1) ≤ (1 + α) * e j + β) (j : ℕ) :
    e j ≤ β * (j : ℝ) * Real.exp (α * (j : ℝ)) := by
  induction j with
  | zero =>
    simp [h0]
  | succ j ih =>
    have hexp1 : 1 + α ≤ Real.exp α := by
      linarith [Real.add_one_le_exp α]
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp (α * (j : ℝ)) :=
      Real.one_le_exp (mul_nonneg hα (Nat.cast_nonneg j))
    have hnonneg_rhs : 0 ≤ β * (j : ℝ) * Real.exp (α * (j : ℝ)) :=
      mul_nonneg (mul_nonneg hβ (Nat.cast_nonneg j)) (Real.exp_pos _).le
    calc e (j + 1)
        ≤ (1 + α) * e j + β := hstep j
      _ ≤ (1 + α) * (β * (j : ℝ) * Real.exp (α * (j : ℝ))) + β :=
          add_le_add_left (mul_le_mul_of_nonneg_left ih (by linarith)) β
      _ ≤ Real.exp α * (β * (j : ℝ) * Real.exp (α * (j : ℝ))) + β :=
          add_le_add_left (mul_le_mul_of_nonneg_right hexp1 hnonneg_rhs) β
      _ = β * (j : ℝ) * (Real.exp α * Real.exp (α * (j : ℝ))) + β * 1 := by ring
      _ ≤ β * (j : ℝ) * Real.exp (α * ((j + 1 : ℕ) : ℝ)) +
            β * Real.exp (α * ((j + 1 : ℕ) : ℝ)) := by
          have hexp_succ : Real.exp α * Real.exp (α * (j : ℝ)) =
              Real.exp (α * ((j + 1 : ℕ) : ℝ)) := by
            rw [← Real.exp_add]
            congr 1
            push_cast
            ring
          rw [hexp_succ]
          gcongr
          exact Real.one_le_exp (mul_nonneg hα (Nat.cast_nonneg (j + 1)))
      _ = β * ((j + 1 : ℕ) : ℝ) * Real.exp (α * ((j + 1 : ℕ) : ℝ)) := by
          push_cast
          ring

/-- **Two-step constraint increment (`§5.6`, lines 931–942)**: over two consecutive steps, the
constraint residual `f(x_{k+2}) - f(x_k)` is `O(|δ|³)` whenever `H` and `R` are bounded and
Lipschitz along the iterates. -/
theorem norm_sub_hugPos_twoStep_le
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : ContDiff ℝ 2 f) {β γ L_R : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hLR : 0 ≤ L_R)
    (hbound : ∀ x, ‖hessianBilin f x‖ ≤ β)
    (hlipH : ∀ x y, ‖hessianBilin f x - hessianBilin f y‖ ≤ γ * ‖x - y‖)
    (hlipR : ∀ x y, ‖hugReflect f x - hugReflect f y‖ ≤ L_R * ‖x - y‖)
    (δ : ℝ) (x₀ v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖f (hugPos f δ x₀ v₀ (k + 2)) - f (hugPos f δ x₀ v₀ k)‖ ≤
      (|δ| ^ 3 / 4) * ‖v₀‖ ^ 3 * (2 * β * L_R + (5 / 3) * γ) := by
  let vk := hugVel f δ x₀ v₀ k
  let vk1 := hugVel f δ x₀ v₀ (k + 1)
  let vk2 := hugVel f δ x₀ v₀ (k + 2)
  let xmid_k := hugMid f δ x₀ v₀ k
  let xmid_k1 := hugMid f δ x₀ v₀ (k + 1)
  let Hk_p := hugHalfStepHessianPlus f δ x₀ v₀ k
  let Hk1_m := hugHalfStepHessianMinus f δ x₀ v₀ k
  let Hk1_p := hugHalfStepHessianPlus f δ x₀ v₀ (k + 1)
  let Hk2_m := hugHalfStepHessianMinus f δ x₀ v₀ (k + 1)
  have hstep1 := hugPos_constraint_step_identity hf δ x₀ v₀ k
  have hstep2 := hugPos_constraint_step_identity hf δ x₀ v₀ (k + 1)
  have hsplit : f (hugPos f δ x₀ v₀ (k + 2)) - f (hugPos f δ x₀ v₀ k) =
      (δ ^ 2 / 4) • ((Hk2_m vk2 vk2 - Hk_p vk vk) + (Hk1_m vk1 vk1 - Hk1_p vk1 vk1)) := by
    calc f (hugPos f δ x₀ v₀ (k + 2)) - f (hugPos f δ x₀ v₀ k)
        = (f (hugPos f δ x₀ v₀ (k + 2)) - f (hugPos f δ x₀ v₀ (k + 1))) +
            (f (hugPos f δ x₀ v₀ (k + 1)) - f (hugPos f δ x₀ v₀ k)) := by abel
      _ = (δ ^ 2 / 4) • (Hk2_m vk2 vk2 - Hk1_p vk1 vk1) +
            (δ ^ 2 / 4) • (Hk1_m vk1 vk1 - Hk_p vk vk) := by rw [hstep2, hstep1]
      _ = _ := by
          rw [← smul_add]
          congr 1
          abel
  -- Bound `‖vk2 - vk‖ ≤ L_R * |δ| * ‖v₀‖^2`.
  have hvk2_sub_vk : ‖vk2 - vk‖ ≤ L_R * |δ| * ‖v₀‖ ^ 2 := by
    have hvk2_eq : vk2 = hugReflect f xmid_k1 vk1 := hugVel_succ f δ x₀ v₀ (k + 1)
    have hvk_eq : vk = hugReflect f xmid_k1 (hugReflect f xmid_k1 vk) :=
      (hugReflect_apply_hugReflect f xmid_k1 vk).symm
    have hvk1_eq : vk1 = hugReflect f xmid_k vk := hugVel_succ f δ x₀ v₀ k
    calc ‖vk2 - vk‖
        = ‖hugReflect f xmid_k1 vk1 - hugReflect f xmid_k1 (hugReflect f xmid_k1 vk)‖ := by
          rw [hvk2_eq, ← hvk_eq]
      _ = ‖hugReflect f xmid_k1 (vk1 - hugReflect f xmid_k1 vk)‖ := by rw [← map_sub]
      _ = ‖vk1 - hugReflect f xmid_k1 vk‖ := norm_hugReflect f xmid_k1 _
      _ = ‖(hugReflect f xmid_k - hugReflect f xmid_k1) vk‖ := by rw [hvk1_eq]; rfl
      _ ≤ ‖hugReflect f xmid_k - hugReflect f xmid_k1‖ * ‖vk‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (L_R * ‖xmid_k - xmid_k1‖) * ‖v₀‖ := by
          rw [norm_hugVel]
          gcongr
          exact hlipR xmid_k xmid_k1
      _ = L_R * |δ| * ‖v₀‖ ^ 2 := by
          rw [norm_sub_rev, norm_hugMid_succ_sub_hugMid]
          ring
  -- Bound `‖(Hk2_m - Hk_p)[vk2, vk2]‖ ≤ (4/3) γ |δ| ‖v₀‖^3`.
  have hcont_H : Continuous (hessianBilin f) :=
    (hf.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
  have hHdiff : ‖Hk2_m vk2 vk2 - Hk_p vk2 vk2‖ ≤ (4 / 3 : ℝ) * γ * |δ| * ‖v₀‖ ^ 3 := by
    let p₂ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
      xmid_k1 + s • (hugPos f δ x₀ v₀ (k + 2) - xmid_k1)
    let p₀ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
      xmid_k + s • (hugPos f δ x₀ v₀ k - xmid_k)
    have hint2 : IntervalIntegrable
        (fun s : ℝ ↦ (1 - s) • hessianBilin f (p₂ s) vk2 vk2) volume 0 1 :=
      ((continuous_const.sub continuous_id).smul
        (((hcont_H.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
          continuous_const).clm_apply continuous_const)).intervalIntegrable 0 1
    have hint0 : IntervalIntegrable
        (fun s : ℝ ↦ (1 - s) • hessianBilin f (p₀ s) vk2 vk2) volume 0 1 :=
      ((continuous_const.sub continuous_id).smul
        (((hcont_H.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
          continuous_const).clm_apply continuous_const)).intervalIntegrable 0 1
    have hsub : Hk2_m vk2 vk2 - Hk_p vk2 vk2 =
        ∫ s in (0 : ℝ)..1, (1 - s) • (hessianBilin f (p₂ s) - hessianBilin f (p₀ s)) vk2 vk2 := by
      dsimp only [Hk2_m, Hk_p]
      rw [hugHalfStepHessianMinus_def, hugHalfStepHessianPlus_def,
        ← intervalIntegral.integral_sub hint2 hint0]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp [smul_sub]
    rw [hsub]
    have hint_b : IntervalIntegrable
        (fun s : ℝ ↦ (1 - s) * (1 + s) * (γ * |δ| * ‖v₀‖ ^ 3)) volume 0 1 :=
      (((continuous_const.sub continuous_id).mul (continuous_const.add continuous_id)).mul
        continuous_const).intervalIntegrable 0 1
    refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun s hs ↦ ?_) hint_b).trans ?_
    · have hs' : s ∈ Set.Ioc (0 : ℝ) 1 := Set.uIoc_of_le (zero_le_one (α := ℝ)) ▸ hs
      have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs'.2
      have hs0 : 0 ≤ s := hs'.1.le
      have hpts : p₂ s - p₀ s =
          (xmid_k1 - xmid_k) +
            s • ((hugPos f δ x₀ v₀ (k + 2) - xmid_k1) - (hugPos f δ x₀ v₀ k - xmid_k)) := by
        dsimp only [p₂, p₀]
        module
      have hdist : ‖p₂ s - p₀ s‖ ≤ (1 + s) * |δ| * ‖v₀‖ := by
        calc ‖p₂ s - p₀ s‖
            ≤ ‖xmid_k1 - xmid_k‖ +
                ‖s • ((hugPos f δ x₀ v₀ (k + 2) - xmid_k1) -
                  (hugPos f δ x₀ v₀ k - xmid_k))‖ := by
              rw [hpts]
              exact norm_add_le _ _
          _ ≤ |δ| * ‖v₀‖ +
                s * (‖hugPos f δ x₀ v₀ (k + 2) - xmid_k1‖ + ‖hugPos f δ x₀ v₀ k - xmid_k‖) := by
              rw [norm_hugMid_succ_sub_hugMid, norm_smul, Real.norm_of_nonneg hs0]
              gcongr
              exact norm_sub_le _ _
          _ = (1 + s) * |δ| * ‖v₀‖ := by
              rw [norm_hugPos_succ_sub_hugMid, norm_sub_rev (hugPos f δ x₀ v₀ k),
                norm_hugMid_sub_hugPos]
              ring
      rw [norm_smul, Real.norm_of_nonneg h1s]
      calc (1 - s) * ‖(hessianBilin f (p₂ s) - hessianBilin f (p₀ s)) vk2 vk2‖
          ≤ (1 - s) * (‖hessianBilin f (p₂ s) - hessianBilin f (p₀ s)‖ * ‖vk2‖ * ‖vk2‖) := by
            gcongr
            exact ContinuousLinearMap.le_opNorm₂ _ _ _
        _ ≤ (1 - s) * ((γ * ((1 + s) * |δ| * ‖v₀‖)) * ‖v₀‖ * ‖v₀‖) := by
            have hvk2n : ‖vk2‖ = ‖v₀‖ := norm_hugVel f δ x₀ v₀ (k + 2)
            rw [hvk2n]
            gcongr
            exact (hlipH (p₂ s) (p₀ s)).trans (mul_le_mul_of_nonneg_left hdist hγ)
        _ = (1 - s) * (1 + s) * (γ * |δ| * ‖v₀‖ ^ 3) := by ring
    · have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ ↦ (t - t ^ 3 / 3) * (γ * |δ| * ‖v₀‖ ^ 3))
            ((1 - s) * (1 + s) * (γ * |δ| * ‖v₀‖ ^ 3)) s := by
        intro s _
        refine (((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 3)).mul_const
          _).congr_deriv ?_
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_b]
      have hnonneg_c : 0 ≤ γ * |δ| * ‖v₀‖ ^ 3 := by positivity
      ring_nf
      nlinarith
  -- Bound `‖Hk_p vk2 vk2 - Hk_p vk vk‖ ≤ β * L_R * |δ| * ‖v₀‖^3`.
  have hHbilin_v : ‖Hk_p vk2 vk2 - Hk_p vk vk‖ ≤ β * L_R * |δ| * ‖v₀‖ ^ 3 := by
    let p₀ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
      xmid_k + s • (hugPos f δ x₀ v₀ k - xmid_k)
    have hintA : IntervalIntegrable
        (fun s : ℝ ↦ (1 - s) • hessianBilin f (p₀ s) vk2 vk2) volume 0 1 :=
      ((continuous_const.sub continuous_id).smul
        (((hcont_H.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
          continuous_const).clm_apply continuous_const)).intervalIntegrable 0 1
    have hintB : IntervalIntegrable
        (fun s : ℝ ↦ (1 - s) • hessianBilin f (p₀ s) vk vk) volume 0 1 :=
      ((continuous_const.sub continuous_id).smul
        (((hcont_H.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
          continuous_const).clm_apply continuous_const)).intervalIntegrable 0 1
    have hsub : Hk_p vk2 vk2 - Hk_p vk vk =
        ∫ s in (0 : ℝ)..1,
          (1 - s) • (hessianBilin f (p₀ s) (vk2 - vk) vk2 +
            hessianBilin f (p₀ s) vk (vk2 - vk)) := by
      dsimp only [Hk_p]
      rw [hugHalfStepHessianPlus_def, hugHalfStepHessianPlus_def,
        ← intervalIntegral.integral_sub hintA hintB]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have hbil : hessianBilin f (p₀ s) vk2 vk2 - hessianBilin f (p₀ s) vk vk =
          hessianBilin f (p₀ s) (vk2 - vk) vk2 + hessianBilin f (p₀ s) vk (vk2 - vk) := by
        simp only [map_sub, sub_apply]
        abel
      rw [← smul_sub, hbil]
    rw [hsub]
    have hint_b : IntervalIntegrable
        (fun s : ℝ ↦ (1 - s) * (2 * β * L_R * |δ| * ‖v₀‖ ^ 3)) volume 0 1 :=
      ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1
    refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun s hs ↦ ?_) hint_b).trans ?_
    · have hs' : s ∈ Set.Ioc (0 : ℝ) 1 := Set.uIoc_of_le (zero_le_one (α := ℝ)) ▸ hs
      have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs'.2
      rw [norm_smul, Real.norm_of_nonneg h1s]
      refine mul_le_mul_of_nonneg_left ?_ h1s
      calc ‖hessianBilin f (p₀ s) (vk2 - vk) vk2 + hessianBilin f (p₀ s) vk (vk2 - vk)‖
          ≤ ‖hessianBilin f (p₀ s) (vk2 - vk) vk2‖ + ‖hessianBilin f (p₀ s) vk (vk2 - vk)‖ :=
            norm_add_le _ _
        _ ≤ ‖hessianBilin f (p₀ s)‖ * ‖vk2 - vk‖ * ‖vk2‖ +
              ‖hessianBilin f (p₀ s)‖ * ‖vk‖ * ‖vk2 - vk‖ := by
            gcongr <;> exact norm_hessianBilin_apply_le _ _ _ _
        _ ≤ β * (L_R * |δ| * ‖v₀‖ ^ 2) * ‖v₀‖ + β * ‖v₀‖ * (L_R * |δ| * ‖v₀‖ ^ 2) := by
            have hvk2n : ‖vk2‖ = ‖v₀‖ := norm_hugVel f δ x₀ v₀ (k + 2)
            have hvkn : ‖vk‖ = ‖v₀‖ := norm_hugVel f δ x₀ v₀ k
            rw [hvk2n, hvkn]
            gcongr
            · exact hbound (p₀ s)
            · exact hbound (p₀ s)
        _ = 2 * β * L_R * |δ| * ‖v₀‖ ^ 3 := by ring
    · have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ ↦ (t - t ^ 2 / 2) * (2 * β * L_R * |δ| * ‖v₀‖ ^ 3))
            ((1 - s) * (2 * β * L_R * |δ| * ‖v₀‖ ^ 3)) s := by
        intro s _
        refine (((hasDerivAt_id s).sub ((hasDerivAt_pow 2 s).div_const 2)).mul_const
          _).congr_deriv ?_
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_b]
      ring_nf
      exact le_rfl
  -- Combine with `‖Hk1_m vk1 vk1 - Hk1_p vk1 vk1‖ ≤ (γ / 3) * |δ| * ‖v₀‖^3`.
  have hmid_diff : ‖Hk1_m vk1 vk1 - Hk1_p vk1 vk1‖ ≤ (γ / 3) * |δ| * ‖v₀‖ ^ 3 :=
    norm_hugHalfStepHessian_diff_le hf hγ (fun x _ y _ ↦ hlipH x y) δ x₀ v₀ k
      (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _)
  rw [hsplit, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hsq_abs : δ ^ 2 / 4 * |δ| = |δ| ^ 3 / 4 := by
    rw [← sq_abs]
    ring
  calc δ ^ 2 / 4 * ‖(Hk2_m vk2 vk2 - Hk_p vk vk) + (Hk1_m vk1 vk1 - Hk1_p vk1 vk1)‖
      ≤ δ ^ 2 / 4 *
          ((‖Hk2_m vk2 vk2 - Hk_p vk2 vk2‖ + ‖Hk_p vk2 vk2 - Hk_p vk vk‖) +
            ‖Hk1_m vk1 vk1 - Hk1_p vk1 vk1‖) := by
        gcongr
        calc ‖(Hk2_m vk2 vk2 - Hk_p vk vk) + (Hk1_m vk1 vk1 - Hk1_p vk1 vk1)‖
            ≤ ‖Hk2_m vk2 vk2 - Hk_p vk vk‖ + ‖Hk1_m vk1 vk1 - Hk1_p vk1 vk1‖ := norm_add_le _ _
          _ ≤ (‖Hk2_m vk2 vk2 - Hk_p vk2 vk2‖ + ‖Hk_p vk2 vk2 - Hk_p vk vk‖) +
                ‖Hk1_m vk1 vk1 - Hk1_p vk1 vk1‖ := by
              gcongr
              calc ‖Hk2_m vk2 vk2 - Hk_p vk vk‖
                  = ‖(Hk2_m vk2 vk2 - Hk_p vk2 vk2) + (Hk_p vk2 vk2 - Hk_p vk vk)‖ := by
                    abel_nf
                _ ≤ ‖Hk2_m vk2 vk2 - Hk_p vk2 vk2‖ + ‖Hk_p vk2 vk2 - Hk_p vk vk‖ :=
                    norm_add_le _ _
    _ ≤ δ ^ 2 / 4 *
          (((4 / 3 : ℝ) * γ * |δ| * ‖v₀‖ ^ 3 + β * L_R * |δ| * ‖v₀‖ ^ 3) +
            (γ / 3) * |δ| * ‖v₀‖ ^ 3) := by
        gcongr
    _ ≤ (|δ| ^ 3 / 4) * ‖v₀‖ ^ 3 * (2 * β * L_R + (5 / 3) * γ) := by
        have hnonneg : 0 ≤ β * L_R * (δ ^ 2 * |δ| * ‖v₀‖ ^ 3) := by positivity
        rw [← hsq_abs]
        linarith

end AuxiliaryAnalysisLemmas

section ConsistencyAndConvergence

variable {m n : ℕ}

private theorem hugVel_cancel
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf2 : ContDiff ℝ 2 f) {x0 : EuclideanSpace ℝ (Fin n)} (hrank0 : HasFullRowRankAt f x0)
    (v0 : EuclideanSpace ℝ (Fin n)) (s : ℝ) (hs : s ^ 2 = 1) :
    let vpar0 := tangentProj f x0 v0
    let vperp0 := normalProj f x0 v0
    (-normalProjDerivPar f x0 vperp0 vperp0 - normalProjDerivPerp f x0 vpar0 vpar0) -
      s • (normalProjDerivPar f x0 vpar0 vperp0 + normalProjDerivPerp f x0 vperp0 vpar0) +
      fderiv ℝ (normalProj f) x0 (vpar0 + s • vperp0) (vpar0 + s • vperp0) = 0 := by
  intro vpar0 vperp0
  rw [(hasFDerivAt_normalProj hf2 hrank0).fderiv, normalProjDeriv_apply, add_apply]
  have hperp_add : ∀ u₁ u₂ w,
      normalProjDerivPerp f x0 (u₁ + u₂) w =
        normalProjDerivPerp f x0 u₁ w + normalProjDerivPerp f x0 u₂ w := by
    intro u₁ u₂ w
    simp only [normalProjDerivPerp_apply, map_add, add_apply]
  have hperp_smul : ∀ (c : ℝ) u w,
      normalProjDerivPerp f x0 (c • u) w = c • normalProjDerivPerp f x0 u w := by
    intro c u w
    simp only [normalProjDerivPerp_apply, map_smul, smul_apply]
  have hperp_k : normalProjDerivPerp f x0 (vpar0 + s • vperp0) (vpar0 + s • vperp0) =
      normalProjDerivPerp f x0 vpar0 vpar0 + s • normalProjDerivPerp f x0 vperp0 vpar0 := by
    rw [map_add, map_smul, hperp_add, hperp_smul, hperp_add, hperp_smul]
    have hker1 : normalProjDerivPerp f x0 vpar0 vperp0 = 0 :=
      normalProjDerivPerp_apply_normalProj f x0 _ _
    have hker2 : normalProjDerivPerp f x0 vperp0 vperp0 = 0 :=
      normalProjDerivPerp_apply_normalProj f x0 _ _
    rw [hker1, hker2, smul_zero, add_zero, smul_zero, add_zero]
  have hpar_eq : ∀ u w,
      normalProjDerivPar f x0 u w = tangentProj f x0 (fderiv ℝ (normalProj f) x0 u w) := by
    intro u w
    rw [(hasFDerivAt_normalProj hf2 hrank0).fderiv, normalProjDeriv_apply, add_apply, map_add,
      tangentProj_apply_normalProjDerivPerp hrank0, tangentProj_apply_normalProjDerivPar, zero_add]
  have hpar_add : ∀ u₁ u₂ w,
      normalProjDerivPar f x0 (u₁ + u₂) w =
        normalProjDerivPar f x0 u₁ w + normalProjDerivPar f x0 u₂ w := by
    intro u₁ u₂ w
    rw [hpar_eq, hpar_eq, hpar_eq, map_add, add_apply, map_add]
  have hpar_smul : ∀ (c : ℝ) u w,
      normalProjDerivPar f x0 (c • u) w = c • normalProjDerivPar f x0 u w := by
    intro c u w
    rw [hpar_eq, hpar_eq, map_smul, smul_apply, map_smul]
  have hpar_k : normalProjDerivPar f x0 (vpar0 + s • vperp0) (vpar0 + s • vperp0) =
      s • normalProjDerivPar f x0 vpar0 vperp0 + normalProjDerivPar f x0 vperp0 vperp0 := by
    rw [map_add, map_smul, hpar_add, hpar_smul, hpar_add, hpar_smul]
    have hker1 : normalProjDerivPar f x0 vpar0 vpar0 = 0 :=
      (tangentSubspace_le_ker_normalProjDerivPar hrank0 _)
        (tangentProj_apply_mem_tangentSubspace f x0 v0)
    have hker2 : normalProjDerivPar f x0 vperp0 vpar0 = 0 :=
      (tangentSubspace_le_ker_normalProjDerivPar hrank0 _)
        (tangentProj_apply_mem_tangentSubspace f x0 v0)
    rw [hker1, hker2, smul_zero, zero_add, zero_add, smul_add, smul_smul, ← sq, hs, one_smul]
  rw [hperp_k, hpar_k, smul_add]
  abel

private theorem hugODE_higher_deriv_bounds
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : ContDiff ℝ 3 f) {T : ℝ}
    {x v : ℝ → EuclideanSpace ℝ (Fin n)}
    (hsol : IsHugODESolutionOn f (Set.Icc 0 T) x v)
    (hrank : ∀ t ∈ Set.Icc 0 T, HasFullRowRankAt f (x t)) :
    ∃ L₀ L₁ L₂ : ℝ, 0 ≤ L₀ ∧ 0 ≤ L₁ ∧ 0 ≤ L₂ ∧
      ContinuousOn (fun t ↦ tangentProj f (x t) (v t)) (Set.Icc 0 T) ∧
      ContinuousOn (fun t ↦
        -normalProjDerivPar f (x t) (normalProj f (x t) (v t)) (normalProj f (x t) (v t)) -
          normalProjDerivPerp f (x t) (tangentProj f (x t) (v t)) (tangentProj f (x t) (v t)))
        (Set.Icc 0 T) ∧
      ContinuousOn (fun t ↦
        normalProjDerivPar f (x t) (tangentProj f (x t) (v t)) (normalProj f (x t) (v t)) +
          normalProjDerivPerp f (x t) (normalProj f (x t) (v t)) (tangentProj f (x t) (v t)))
        (Set.Icc 0 T) ∧
      (∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ Set.Icc 0 T →
        ‖tangentProj f (x b) (v b) - tangentProj f (x a) (v a)‖ ≤ L₀ * (b - a)) ∧
      (∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ Set.Icc 0 T →
        ‖(-normalProjDerivPar f (x b) (normalProj f (x b) (v b)) (normalProj f (x b) (v b)) -
            normalProjDerivPerp f (x b) (tangentProj f (x b) (v b)) (tangentProj f (x b) (v b))) -
          (-normalProjDerivPar f (x a) (normalProj f (x a) (v a)) (normalProj f (x a) (v a)) -
            normalProjDerivPerp f (x a) (tangentProj f (x a) (v a)) (tangentProj f (x a) (v a)))‖ ≤
          L₁ * (b - a)) ∧
      (∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ Set.Icc 0 T →
        ‖(normalProjDerivPar f (x b) (tangentProj f (x b) (v b)) (normalProj f (x b) (v b)) +
            normalProjDerivPerp f (x b) (normalProj f (x b) (v b)) (tangentProj f (x b) (v b))) -
          (normalProjDerivPar f (x a) (tangentProj f (x a) (v a)) (normalProj f (x a) (v a)) +
            normalProjDerivPerp f (x a) (normalProj f (x a) (v a)) (tangentProj f (x a) (v a)))‖ ≤
          L₂ * (b - a)) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hopen : IsOpen {y | HasFullRowRankAt f y} :=
    isOpen_hasFullRowRankAt (hf.of_le (by norm_num))
  have hx_cont : ContinuousOn x (Set.Icc 0 T) :=
    fun t ht ↦ (hsol t ht).1.continuousAt.continuousWithinAt
  have hv_cont : ContinuousOn v (Set.Icc 0 T) :=
    fun t ht ↦ (hsol t ht).2.continuousAt.continuousWithinAt
  have hN_c2 : ContDiffOn ℝ 2 (normalProj f) {y | HasFullRowRankAt f y} :=
    contDiffOn_normalProj (k := 2) hf
  have hT_c2 : ContDiffOn ℝ 2 (tangentProj f) {y | HasFullRowRankAt f y} :=
    contDiffOn_tangentProj (k := 2) hf
  have hdN_c1 : ContDiffOn ℝ 1 (fderiv ℝ (normalProj f)) {y | HasFullRowRankAt f y} :=
    hN_c2.fderiv_of_isOpen hopen le_rfl
  let E := EuclideanSpace ℝ (Fin n)
  let vpar : ℝ → E := fun t ↦ tangentProj f (x t) (v t)
  let vperp : ℝ → E := fun t ↦ normalProj f (x t) (v t)
  let dvpar : ℝ → E := fun t ↦
    -normalProjDerivPar f (x t) (vperp t) (vperp t) -
      normalProjDerivPerp f (x t) (vpar t) (vpar t)
  let dvperp : ℝ → E := fun t ↦
    normalProjDerivPar f (x t) (vpar t) (vperp t) +
      normalProjDerivPerp f (x t) (vperp t) (vpar t)
  have hT_c1 : ContDiffOn ℝ 1 (tangentProj f) {y | HasFullRowRankAt f y} :=
    hT_c2.of_le (by norm_num)
  have hN_c1 : ContDiffOn ℝ 1 (normalProj f) {y | HasFullRowRankAt f y} :=
    hN_c2.of_le (by norm_num)
  have hddN_c0 : ContinuousOn (fderiv ℝ (fderiv ℝ (normalProj f))) {y | HasFullRowRankAt f y} :=
    (hdN_c1.fderiv_of_isOpen hopen (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn
  have hdx_cont : ContinuousOn (fun t ↦ tangentProj f (x t) (v t)) (Set.Icc 0 T) :=
    (hT_c1.continuousOn.comp hx_cont hrank).clm_apply hv_cont
  have hdv_cont : ContinuousOn (fun t ↦ hugODEVelRHS f (x t) (v t)) (Set.Icc 0 T) :=
    continuous_snd.comp_continuousOn
      ((contDiffOn_hugODERHS (k := 0) hf2).continuousOn.comp (hx_cont.prodMk hv_cont)
        (fun t ht ↦ ⟨hrank t ht, Set.mem_univ _⟩))
  let dT_x : ℝ → (E →L[ℝ] E) := fun t ↦
    fderiv ℝ (tangentProj f) (x t) (tangentProj f (x t) (v t))
  let dN_x : ℝ → (E →L[ℝ] E) := fun t ↦
    fderiv ℝ (normalProj f) (x t) (tangentProj f (x t) (v t))
  let ddN_x : ℝ → (E →L[ℝ] E →L[ℝ] E) := fun t ↦
    fderiv ℝ (fderiv ℝ (normalProj f)) (x t) (tangentProj f (x t) (v t))
  have hdT_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun s ↦ tangentProj f (x s)) (dT_x t) t := by
    intro t ht
    have hd : DifferentiableAt ℝ (tangentProj f) (x t) :=
      (hT_c1.differentiableOn one_ne_zero (x t) (hrank t ht)).differentiableAt
        (hopen.mem_nhds (hrank t ht))
    exact hd.hasFDerivAt.comp_hasDerivAt t (hsol t ht).1
  have hdN_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun s ↦ normalProj f (x s)) (dN_x t) t := by
    intro t ht
    have hd : DifferentiableAt ℝ (normalProj f) (x t) :=
      (hN_c1.differentiableOn one_ne_zero (x t) (hrank t ht)).differentiableAt
        (hopen.mem_nhds (hrank t ht))
    exact hd.hasFDerivAt.comp_hasDerivAt t (hsol t ht).1
  have hddN_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt (fun s ↦ fderiv ℝ (normalProj f) (x s)) (ddN_x t) t := by
    intro t ht
    have hd : DifferentiableAt ℝ (fderiv ℝ (normalProj f)) (x t) :=
      (hdN_c1.differentiableOn one_ne_zero (x t) (hrank t ht)).differentiableAt
        (hopen.mem_nhds (hrank t ht))
    exact hd.hasFDerivAt.comp_hasDerivAt t (hsol t ht).1
  have hdT_cont : ContinuousOn dT_x (Set.Icc 0 T) :=
    ((hT_c1.fderiv_of_isOpen hopen (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn.comp
      hx_cont hrank).clm_apply hdx_cont
  have hdN_cont : ContinuousOn dN_x (Set.Icc 0 T) :=
    (hdN_c1.continuousOn.comp hx_cont hrank).clm_apply hdx_cont
  have hddN_cont : ContinuousOn ddN_x (Set.Icc 0 T) :=
    (hddN_c0.comp hx_cont hrank).clm_apply hdx_cont
  let vpar' : ℝ → E := fun t ↦ dT_x t (v t) + tangentProj f (x t) (hugODEVelRHS f (x t) (v t))
  let vperp' : ℝ → E := fun t ↦ dN_x t (v t) + normalProj f (x t) (hugODEVelRHS f (x t) (v t))
  have hvpar_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt vpar (vpar' t) t := fun t ht ↦
    (hdT_deriv t ht).clm_apply (hsol t ht).2
  have hvperp_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt vperp (vperp' t) t := fun t ht ↦
    (hdN_deriv t ht).clm_apply (hsol t ht).2
  have hvpar_cont : ContinuousOn vpar (Set.Icc 0 T) :=
    (hT_c1.continuousOn.comp hx_cont hrank).clm_apply hv_cont
  have hvperp_cont : ContinuousOn vperp (Set.Icc 0 T) :=
    (hN_c1.continuousOn.comp hx_cont hrank).clm_apply hv_cont
  have hvpar'_cont : ContinuousOn vpar' (Set.Icc 0 T) :=
    (hdT_cont.clm_apply hv_cont).add ((hT_c1.continuousOn.comp hx_cont hrank).clm_apply hdv_cont)
  have hvperp'_cont : ContinuousOn vperp' (Set.Icc 0 T) :=
    (hdN_cont.clm_apply hv_cont).add ((hN_c1.continuousOn.comp hx_cont hrank).clm_apply hdv_cont)
  have hterm : ∀ {P : E → (E →L[ℝ] E)} {dP : ℝ → (E →L[ℝ] E)},
      (∀ t ∈ Set.Icc 0 T, HasDerivAt (fun s ↦ P (x s)) (dP t) t) →
      ContinuousOn (fun t ↦ P (x t)) (Set.Icc 0 T) →
      ContinuousOn dP (Set.Icc 0 T) →
      ∀ {u u' w w' : ℝ → E},
        (∀ t ∈ Set.Icc 0 T, HasDerivAt u (u' t) t) →
        (∀ t ∈ Set.Icc 0 T, HasDerivAt w (w' t) t) →
        ContinuousOn u (Set.Icc 0 T) → ContinuousOn u' (Set.Icc 0 T) →
        ContinuousOn w (Set.Icc 0 T) → ContinuousOn w' (Set.Icc 0 T) →
        ∃ g' : ℝ → E,
          (∀ t ∈ Set.Icc 0 T,
            HasDerivAt (fun s ↦ P (x s) (fderiv ℝ (normalProj f) (x s) (u s) (w s)))
              (g' t) t) ∧ ContinuousOn g' (Set.Icc 0 T) := by
    intro P dP hP_d hP_c hdP_c u u' w w' hu hw hu_c hu'_c hw_c hw'_c
    let A : ℝ → (E →L[ℝ] E) := fun t ↦ fderiv ℝ (normalProj f) (x t) (u t)
    let A' : ℝ → (E →L[ℝ] E) := fun t ↦ ddN_x t (u t) + fderiv ℝ (normalProj f) (x t) (u' t)
    have hA_d : ∀ t ∈ Set.Icc 0 T, HasDerivAt A (A' t) t := fun t ht ↦
      (hddN_deriv t ht).clm_apply (hu t ht)
    have hdN_c : ContinuousOn (fun t ↦ fderiv ℝ (normalProj f) (x t)) (Set.Icc 0 T) :=
      hdN_c1.continuousOn.comp hx_cont hrank
    have hA_c : ContinuousOn A (Set.Icc 0 T) := hdN_c.clm_apply hu_c
    have hA'_c : ContinuousOn A' (Set.Icc 0 T) :=
      (hddN_cont.clm_apply hu_c).add (hdN_c.clm_apply hu'_c)
    let B_w : ℝ → E := fun t ↦ A t (w t)
    let B_w' : ℝ → E := fun t ↦ A' t (w t) + A t (w' t)
    have hB_d : ∀ t ∈ Set.Icc 0 T, HasDerivAt B_w (B_w' t) t := fun t ht ↦
      (hA_d t ht).clm_apply (hw t ht)
    have hB_c : ContinuousOn B_w (Set.Icc 0 T) := hA_c.clm_apply hw_c
    have hB'_c : ContinuousOn B_w' (Set.Icc 0 T) :=
      (hA'_c.clm_apply hw_c).add (hA_c.clm_apply hw'_c)
    refine ⟨fun t ↦ dP t (B_w t) + P (x t) (B_w' t), ?_, ?_⟩
    · intro t ht
      exact (hP_d t ht).clm_apply (hB_d t ht)
    · exact (hdP_c.clm_apply hB_c).add (hP_c.clm_apply hB'_c)
  obtain ⟨g₁', hg₁_d, hg₁_c⟩ := hterm hdT_deriv
    (hT_c1.continuousOn.comp hx_cont hrank) hdT_cont hvperp_deriv hvperp_deriv
    hvperp_cont hvperp'_cont hvperp_cont hvperp'_cont
  obtain ⟨g₂', hg₂_d, hg₂_c⟩ := hterm hdN_deriv
    (hN_c1.continuousOn.comp hx_cont hrank) hdN_cont hvpar_deriv hvpar_deriv
    hvpar_cont hvpar'_cont hvpar_cont hvpar'_cont
  obtain ⟨g₃', hg₃_d, hg₃_c⟩ := hterm hdT_deriv
    (hT_c1.continuousOn.comp hx_cont hrank) hdT_cont hvpar_deriv hvperp_deriv
    hvpar_cont hvpar'_cont hvperp_cont hvperp'_cont
  obtain ⟨g₄', hg₄_d, hg₄_c⟩ := hterm hdN_deriv
    (hN_c1.continuousOn.comp hx_cont hrank) hdN_cont hvperp_deriv hvpar_deriv
    hvperp_cont hvperp'_cont hvpar_cont hvpar'_cont
  have hpar_eq_open : ∀ y, HasFullRowRankAt f y → ∀ u w,
      normalProjDerivPar f y u w = tangentProj f y (fderiv ℝ (normalProj f) y u w) := by
    intro y hy u w
    rw [(hasFDerivAt_normalProj hf2 hy).fderiv, normalProjDeriv_apply, add_apply, map_add,
      tangentProj_apply_normalProjDerivPerp hy, tangentProj_apply_normalProjDerivPar, zero_add]
  have hperp_eq_open : ∀ y, HasFullRowRankAt f y → ∀ u w,
      normalProjDerivPerp f y u w = normalProj f y (fderiv ℝ (normalProj f) y u w) := by
    intro y hy u w
    rw [(hasFDerivAt_normalProj hf2 hy).fderiv, normalProjDeriv_apply, add_apply, map_add,
      normalProj_apply_normalProjDerivPerp hy, normalProj_apply_normalProjDerivPar, add_zero]
  let dvpar' : ℝ → E := fun t ↦ -g₁' t - g₂' t
  let dvperp' : ℝ → E := fun t ↦ g₃' t + g₄' t
  have hdvpar_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt dvpar (dvpar' t) t := by
    intro t ht
    have hcongr : dvpar =ᶠ[𝓝 t] fun s ↦
        -tangentProj f (x s) (fderiv ℝ (normalProj f) (x s) (vperp s) (vperp s)) -
          normalProj f (x s) (fderiv ℝ (normalProj f) (x s) (vpar s) (vpar s)) := by
      refine Filter.Eventually.mono ((hsol t ht).1.continuousAt.preimage_mem_nhds
        (hopen.mem_nhds (hrank t ht))) fun s hs ↦ ?_
      dsimp only [dvpar]
      rw [hpar_eq_open (x s) hs, hperp_eq_open (x s) hs]
    exact ((hg₁_d t ht).neg.sub (hg₂_d t ht)).congr_of_eventuallyEq hcongr
  have hdvperp_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt dvperp (dvperp' t) t := by
    intro t ht
    have hcongr : dvperp =ᶠ[𝓝 t] fun s ↦
        tangentProj f (x s) (fderiv ℝ (normalProj f) (x s) (vpar s) (vperp s)) +
          normalProj f (x s) (fderiv ℝ (normalProj f) (x s) (vperp s) (vpar s)) := by
      refine Filter.Eventually.mono ((hsol t ht).1.continuousAt.preimage_mem_nhds
        (hopen.mem_nhds (hrank t ht))) fun s hs ↦ ?_
      dsimp only [dvperp]
      rw [hpar_eq_open (x s) hs, hperp_eq_open (x s) hs]
    exact ((hg₃_d t ht).add (hg₄_d t ht)).congr_of_eventuallyEq hcongr
  have hdvpar'_cont : ContinuousOn dvpar' (Set.Icc 0 T) := hg₁_c.neg.sub hg₂_c
  have hdvperp'_cont : ContinuousOn dvperp' (Set.Icc 0 T) := hg₃_c.add hg₄_c
  obtain ⟨M1, hM1⟩ := (isCompact_Icc.image_of_continuousOn
    (continuous_norm.comp_continuousOn hdvpar'_cont)).bddAbove
  obtain ⟨M2, hM2⟩ := (isCompact_Icc.image_of_continuousOn
    (continuous_norm.comp_continuousOn hdvperp'_cont)).bddAbove
  let L₁ : ℝ := max M1 0
  let L₂ : ℝ := max M2 0
  have hL₁_nonneg : 0 ≤ L₁ := le_max_right _ _
  have hL₂_nonneg : 0 ≤ L₂ := le_max_right _ _
  have hdvpar_cont : ContinuousOn dvpar (Set.Icc 0 T) :=
    fun t ht ↦ (hdvpar_deriv t ht).continuousAt.continuousWithinAt
  have hdvperp_cont : ContinuousOn dvperp (Set.Icc 0 T) :=
    fun t ht ↦ (hdvperp_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨M0, hM0⟩ := (isCompact_Icc.image_of_continuousOn
    (continuous_norm.comp_continuousOn hdvpar_cont)).bddAbove
  let L₀ : ℝ := max M0 0
  have hL₀_nonneg : 0 ≤ L₀ := le_max_right _ _
  refine ⟨L₀, L₁, L₂, hL₀_nonneg, hL₁_nonneg, hL₂_nonneg, hvpar_cont, hdvpar_cont, hdvperp_cont,
    ?_, ?_, ?_⟩
  · intro a b hab hsub
    have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Set.Icc a b) (f := vpar) (f' := dvpar)
      (fun u hu ↦ (hasDerivAt_tangentProj_hugODESolution hf2 hsol hrank (hsub hu)).hasDerivWithinAt)
      (fun u hu ↦ le_trans (hM0 ⟨u, hsub hu, rfl⟩) (le_max_left M0 0))
      ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
    rwa [Real.norm_of_nonneg (sub_nonneg.mpr hab)] at h
  · intro a b hab hsub
    have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Set.Icc a b) (f := dvpar) (f' := dvpar')
      (fun u hu ↦ (hdvpar_deriv u (hsub hu)).hasDerivWithinAt)
      (fun u hu ↦ le_trans (hM1 ⟨u, hsub hu, rfl⟩) (le_max_left M1 0))
      ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
    rwa [Real.norm_of_nonneg (sub_nonneg.mpr hab)] at h
  · intro a b hab hsub
    have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Set.Icc a b) (f := dvperp) (f' := dvperp')
      (fun u hu ↦ (hdvperp_deriv u (hsub hu)).hasDerivWithinAt)
      (fun u hu ↦ le_trans (hM2 ⟨u, hsub hu, rfl⟩) (le_max_left M2 0))
      ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
    rwa [Real.norm_of_nonneg (sub_nonneg.mpr hab)] at h

/-- **Theorem 5 (`\label{th:consistency}`, quantitative uniform form, §3.3 & §5.5)**:
for any `C³` constraint map `f` and any Hug ODE solution `(x(t), v(t))` on `[0, T]` with
`HasFullRowRankAt f (x(t))`, the single-step truncation errors `σ_{k+1}` and `τ_{k+1}`
(`\eqref{eq:sigma}`–`\eqref{eq:tau}`) are uniformly `O(δ²)` on `[0, T]`. -/
theorem hugTruncationError_bound
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : ContDiff ℝ 3 f) {T : ℝ} (hT : 0 ≤ T)
    {x v : ℝ → EuclideanSpace ℝ (Fin n)}
    (hsol : IsHugODESolutionOn f (Set.Icc 0 T) x v)
    (hrank : ∀ t ∈ Set.Icc 0 T, HasFullRowRankAt f (x t)) :
    ∃ δ₀ > 0, ∃ C ≥ 0, ∀ δ ∈ Set.Ioo (0 : ℝ) δ₀, ∀ k : ℕ,
      ((k + 1 : ℕ) : ℝ) * δ ≤ T →
        ‖hugPosTruncationError f x v δ k‖ ≤ C * δ ^ 2 ∧
        ‖hugVelTruncationError f x v δ k‖ ≤ C * δ ^ 2 := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hopen : IsOpen {y | HasFullRowRankAt f y} :=
    isOpen_hasFullRowRankAt (hf.of_le (by norm_num))
  have hx_cont : ContinuousOn x (Set.Icc 0 T) :=
    fun t ht ↦ (hsol t ht).1.continuousAt.continuousWithinAt
  -- Thicken the compact trajectory `x([0, T])` inside the open full-rank domain.
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    (isCompact_Icc.image_of_continuousOn hx_cont).exists_thickening_subset_open hopen
      (by rintro _ ⟨t, ht, rfl⟩; exact hrank t ht)
  let B := Metric.cthickening (r / 2) (x '' Set.Icc 0 T)
  have hB_compact : IsCompact B :=
    (isCompact_Icc.image_of_continuousOn hx_cont).cthickening
  have hB_sub : B ⊆ {y | HasFullRowRankAt f y} :=
    (Metric.cthickening_subset_thickening (δ₁ := ⟨r / 2, (half_pos hr_pos).le⟩)
      (half_lt_self hr_pos) _).trans hr_sub
  -- Speed along the solution is constant `‖v 0‖`.
  have hv_norm : ∀ t ∈ Set.Icc 0 T, ‖v t‖ = ‖v 0‖ := fun t ht ↦
    norm_hugODESolution_eq_initial (convex_Icc 0 T) Set.Subset.rfl hsol hrank
      ⟨le_rfl, hT⟩ ht
  -- `N` is `C²` on the open full-rank set, so `N` and `N'` are Lipschitz on convex balls of
  -- radius `r / 2`.
  have hN_c2 : ContDiffOn ℝ 2 (normalProj f) {y | HasFullRowRankAt f y} :=
    contDiffOn_normalProj (k := 2) hf
  have hdN_c1 : ContDiffOn ℝ 1 (fderiv ℝ (normalProj f)) {y | HasFullRowRankAt f y} :=
    hN_c2.fderiv_of_isOpen hopen le_rfl
  obtain ⟨M_dN, hM_dN⟩ :=
    (hB_compact.image_of_continuousOn
      (continuous_norm.comp_continuousOn (hdN_c1.continuousOn.mono hB_sub))).bddAbove
  obtain ⟨M_ddN, hM_ddN⟩ :=
    (hB_compact.image_of_continuousOn
      (continuous_norm.comp_continuousOn
        ((hdN_c1.fderiv_of_isOpen hopen (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn.mono
          hB_sub))).bddAbove
  let L_N : ℝ := max M_dN 0
  let L_dN : ℝ := max M_ddN 0
  let E := EuclideanSpace ℝ (Fin n)
  let vpar : ℝ → E := fun t ↦ tangentProj f (x t) (v t)
  let vperp : ℝ → E := fun t ↦ normalProj f (x t) (v t)
  let dvpar : ℝ → E := fun t ↦
    -normalProjDerivPar f (x t) (vperp t) (vperp t) -
      normalProjDerivPerp f (x t) (vpar t) (vpar t)
  let dvperp : ℝ → E := fun t ↦
    normalProjDerivPar f (x t) (vpar t) (vperp t) +
      normalProjDerivPerp f (x t) (vperp t) (vpar t)
  obtain ⟨L₀, L₁, L₂, hL₀_nonneg, hL₁_nonneg, hL₂_nonneg,
    hvpar_cont, hdvpar_cont, hdvperp_cont,
    hvpar_lip_all, hdvpar_lip_all, hdvperp_lip_all⟩ :=
    hugODE_higher_deriv_bounds hf hsol hrank
  -- Choose `δ₀ > 0` so `(δ / 2) * ‖v 0‖ ≤ r / 2`.
  let δ₀ : ℝ := r / (‖v 0‖ + 1)
  have hδ₀ : 0 < δ₀ := by positivity
  let C : ℝ :=
    max ((L₀ / 2) + (L_N * ‖v 0‖ ^ 2 / 2))
      ((L₁ / 2) + (L₂ / 2) + (L_dN * ‖v 0‖ ^ 3 / 4))
  refine ⟨δ₀, hδ₀, max C 0, le_max_right _ _, ?_⟩
  intro δ hδ k hkT
  have hk_nonneg : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) hδ.1.le
  have hk1_eq : (((k + 1 : ℕ) : ℝ) * δ) = (k : ℝ) * δ + δ := by push_cast; ring
  have htk_mem : (k : ℝ) * δ ∈ Set.Icc 0 T := ⟨hk_nonneg, by linarith [hδ.1]⟩
  have htk1_mem : (((k + 1 : ℕ) : ℝ) * δ) ∈ Set.Icc 0 T :=
    ⟨by linarith [hδ.1], hkT⟩
  have hsub_Icc : Set.Icc ((k : ℝ) * δ) (((k + 1 : ℕ) : ℝ) * δ) ⊆ Set.Icc 0 T :=
    fun t ht ↦ ⟨hk_nonneg.trans ht.1, ht.2.trans hkT⟩
  -- Segment `[X_k, X_k + (δ/2) V_k]` lies in `Metric.closedBall (x t_k) (r / 2) ⊆ B`.
  let Xk := x ((k : ℝ) * δ)
  let Vk := hugRefVel f Xk (v ((k : ℝ) * δ)) k
  have hVk_norm : ‖Vk‖ = ‖v 0‖ := by
    rw [norm_hugRefVel, hv_norm _ htk_mem]
  have hseg_B : ∀ s ∈ Set.Icc (0 : ℝ) 1, Xk + s • ((δ / 2) • Vk) ∈ B := by
    intro s hs
    refine Metric.mem_cthickening_of_dist_le (Xk + s • ((δ / 2) • Vk)) Xk (r / 2)
      (x '' Set.Icc 0 T) ⟨(k : ℝ) * δ, htk_mem, rfl⟩ ?_
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul, Real.norm_of_nonneg hs.1,
      Real.norm_of_nonneg (half_pos hδ.1).le, hVk_norm]
    have hδ_le : δ < r / (‖v 0‖ + 1) := hδ.2
    have h1 : (δ / 2) * ‖v 0‖ ≤ r / 2 := by
      have hmul : δ * (‖v 0‖ + 1) ≤ r := (le_div_iff₀ (by positivity)).mp hδ_le.le
      nlinarith [norm_nonneg (v 0)]
    nlinarith [hs.1, hs.2, mul_nonneg (half_pos hδ.1).le (norm_nonneg (v 0))]
  -- Lipschitz bounds on `vpar`, `dvpar`, and `dvperp` over `[t_k, t_{k+1}]`.
  have hvpar_lip : ∀ t ∈ Set.Icc ((k : ℝ) * δ) (((k + 1 : ℕ) : ℝ) * δ),
      ‖vpar t - vpar ((k : ℝ) * δ)‖ ≤ L₀ * (t - (k : ℝ) * δ) := fun t ht ↦
    hvpar_lip_all _ _ ht.1 (fun u hu ↦ hsub_Icc ⟨hu.1, hu.2.trans ht.2⟩)
  have hdvpar_lip : ∀ t ∈ Set.Icc ((k : ℝ) * δ) (((k + 1 : ℕ) : ℝ) * δ),
      ‖dvpar t - dvpar ((k : ℝ) * δ)‖ ≤ L₁ * (t - (k : ℝ) * δ) := fun t ht ↦
    hdvpar_lip_all _ _ ht.1 (fun u hu ↦ hsub_Icc ⟨hu.1, hu.2.trans ht.2⟩)
  have hdvperp_lip : ∀ t ∈ Set.Icc ((k : ℝ) * δ) (((k + 1 : ℕ) : ℝ) * δ),
      ‖dvperp t - dvperp ((k : ℝ) * δ)‖ ≤ L₂ * (t - (k : ℝ) * δ) := fun t ht ↦
    hdvperp_lip_all _ _ ht.1 (fun u hu ↦ hsub_Icc ⟨hu.1, hu.2.trans ht.2⟩)
  have hdiff_t : (((k + 1 : ℕ) : ℝ) * δ) - (k : ℝ) * δ = δ := by
    rw [hk1_eq]
    ring
  -- Taylor remainders of `x`, `vpar`, and `vperp` on `[t_k, t_{k+1}]`.
  have hx_taylor :
      ‖x (((k + 1 : ℕ) : ℝ) * δ) - Xk - δ • vpar ((k : ℝ) * δ)‖ ≤ (L₀ / 2) * δ ^ 2 := by
    have h := norm_sub_sub_deriv_le_of_deriv_lipschitz (g := x) (g' := vpar)
      (by linarith [hδ.1]) hL₀_nonneg
      (fun t ht ↦ show HasDerivAt x (vpar t) t from (hsol t (hsub_Icc ht)).1)
      (hvpar_cont.mono hsub_Icc)
      hvpar_lip
    rwa [hdiff_t] at h
  have hvpar_taylor :
      ‖vpar (((k + 1 : ℕ) : ℝ) * δ) - vpar ((k : ℝ) * δ) - δ • dvpar ((k : ℝ) * δ)‖ ≤
        (L₁ / 2) * δ ^ 2 := by
    have h := norm_sub_sub_deriv_le_of_deriv_lipschitz (g := vpar) (g' := dvpar)
      (by linarith [hδ.1]) hL₁_nonneg
      (fun t ht ↦ show HasDerivAt vpar (dvpar t) t from
        hasDerivAt_tangentProj_hugODESolution hf2 hsol hrank (hsub_Icc ht))
      (hdvpar_cont.mono hsub_Icc)
      hdvpar_lip
    rwa [hdiff_t] at h
  have hvperp_taylor :
      ‖vperp (((k + 1 : ℕ) : ℝ) * δ) - vperp ((k : ℝ) * δ) - δ • dvperp ((k : ℝ) * δ)‖ ≤
        (L₂ / 2) * δ ^ 2 := by
    have h := norm_sub_sub_deriv_le_of_deriv_lipschitz (g := vperp) (g' := dvperp)
      (by linarith [hδ.1]) hL₂_nonneg
      (fun t ht ↦ show HasDerivAt vperp (dvperp t) t from
        hasDerivAt_normalProj_hugODESolution hf2 hsol hrank (hsub_Icc ht))
      (hdvperp_cont.mono hsub_Icc)
      hdvperp_lip
    rwa [hdiff_t] at h
  -- First- and second-order bounds for `normalProj f` along `[Xk, Xk + (δ/2) Vk]`.
  let d := (δ / 2) • Vk
  have hd_norm : ‖d‖ = (δ / 2) * ‖v 0‖ := by
    rw [norm_smul, Real.norm_of_nonneg (half_pos hδ.1).le, hVk_norm]
  let γN := fun s : ℝ ↦ normalProj f (Xk + s • d)
  let γN' := fun s : ℝ ↦ fderiv ℝ (normalProj f) (Xk + s • d) d
  have hγN_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γN (γN' s) s := by
    intro s hs
    have hB_s : HasFullRowRankAt f (Xk + s • d) := hB_sub (hseg_B s hs)
    have hline : HasDerivAt (fun τ : ℝ ↦ Xk + τ • d) d s := by
      simpa using ((hasDerivAt_id s).smul_const d).const_add Xk
    have hdiff_N : DifferentiableAt ℝ (normalProj f) (Xk + s • d) :=
      ((hN_c2.differentiableOn (by norm_num)) (Xk + s • d) hB_s).differentiableAt
        (hopen.mem_nhds hB_s)
    exact hdiff_N.hasFDerivAt.comp_hasDerivAt s hline
  have hγN'_cont : ContinuousOn γN' (Set.Icc (0 : ℝ) 1) := by
    have hseg_cont : Continuous (fun s : ℝ ↦ Xk + s • d) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hdN_seg : ContinuousOn (fun s : ℝ ↦ fderiv ℝ (normalProj f) (Xk + s • d)) (Set.Icc 0 1) :=
      hdN_c1.continuousOn.comp hseg_cont.continuousOn (fun s hs ↦ hB_sub (hseg_B s hs))
    exact hdN_seg.clm_apply continuousOn_const
  have hγN'_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖γN' s‖ ≤ L_N * ‖d‖ := by
    intro s hs
    dsimp only [γN']
    calc ‖fderiv ℝ (normalProj f) (Xk + s • d) d‖
        ≤ ‖fderiv ℝ (normalProj f) (Xk + s • d)‖ * ‖d‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ L_N * ‖d‖ := by
          gcongr
          exact le_trans (hM_dN ⟨Xk + s • d, hseg_B s hs, rfl⟩) (le_max_left M_dN 0)
  have hγN'_lip : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖γN' s - γN' 0‖ ≤ (L_dN * ‖d‖ ^ 2) * (s - 0) := by
    intro s hs
    have hsub_01 : Set.Icc (0 : ℝ) s ⊆ Set.Icc (0 : ℝ) 1 := fun τ hτ ↦ ⟨hτ.1, hτ.2.trans hs.2⟩
    have hdiff_dN : ‖fderiv ℝ (normalProj f) (Xk + s • d) - fderiv ℝ (normalProj f) Xk‖ ≤
        (L_dN * ‖d‖) * (s - 0) := by
      have h := (convex_Icc (0 : ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fderiv ℝ (normalProj f) ∘ fun r : ℝ ↦ Xk + r • d)
        (f' := fun τ : ℝ ↦ fderiv ℝ (fderiv ℝ (normalProj f)) (Xk + τ • d) d)
        (fun τ hτ ↦ by
          have hτ_open : HasFullRowRankAt f (Xk + τ • d) :=
            hB_sub (hseg_B τ (hsub_01 hτ))
          have hline : HasDerivAt (fun r : ℝ ↦ Xk + r • d) d τ := by
            simpa using ((hasDerivAt_id τ).smul_const d).const_add Xk
          have hdiff_fN : DifferentiableAt ℝ (fderiv ℝ (normalProj f)) (Xk + τ • d) :=
            (hdN_c1.differentiableOn one_ne_zero (Xk + τ • d) hτ_open).differentiableAt
              (hopen.mem_nhds hτ_open)
          exact (hdiff_fN.hasFDerivAt.comp_hasDerivAt τ hline).hasDerivWithinAt)
        (fun τ hτ ↦ by
          have hτ_B : Xk + τ • d ∈ B := hseg_B τ (hsub_01 hτ)
          calc ‖fderiv ℝ (fderiv ℝ (normalProj f)) (Xk + τ • d) d‖
              ≤ ‖fderiv ℝ (fderiv ℝ (normalProj f)) (Xk + τ • d)‖ * ‖d‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ L_dN * ‖d‖ := by
                gcongr
                exact le_trans (hM_ddN ⟨Xk + τ • d, hτ_B, rfl⟩) (le_max_left M_ddN 0))
        ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩
      simp only [Function.comp_apply, zero_smul, add_zero, sub_zero] at h
      rw [Real.norm_of_nonneg hs.1] at h
      linarith
    have hsub_apply : γN' s - γN' 0 =
        (fderiv ℝ (normalProj f) (Xk + s • d) - fderiv ℝ (normalProj f) Xk) d := by
      dsimp only [γN']
      rw [zero_smul, add_zero]
      exact (sub_apply _ _ d).symm
    rw [hsub_apply]
    calc ‖(fderiv ℝ (normalProj f) (Xk + s • d) - fderiv ℝ (normalProj f) Xk) d‖
        ≤ ‖fderiv ℝ (normalProj f) (Xk + s • d) - fderiv ℝ (normalProj f) Xk‖ * ‖d‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((L_dN * ‖d‖) * (s - 0)) * ‖d‖ := by gcongr
      _ = (L_dN * ‖d‖ ^ 2) * (s - 0) := by ring
  have hN_diff : ‖normalProj f (hugMidpoint δ Xk Vk) - normalProj f Xk‖ ≤
      L_N * ((δ / 2) * ‖v 0‖) := by
    have hmid : γN 1 = normalProj f (hugMidpoint δ Xk Vk) := by
      dsimp only [γN, d]
      rw [one_smul, hugMidpoint_def]
    have h0 : γN 0 = normalProj f Xk := by
      dsimp only [γN]
      rw [zero_smul, add_zero]
    have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := γN')
      (fun s hs ↦ (hγN_deriv s hs).hasDerivWithinAt)
      (fun s hs ↦ hγN'_bound s hs)
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    rw [hmid, h0, Real.norm_of_nonneg (by norm_num), sub_zero, mul_one, hd_norm] at h
    exact h
  have hN_taylor :
      ‖normalProj f (hugMidpoint δ Xk Vk) - normalProj f Xk -
        fderiv ℝ (normalProj f) Xk ((δ / 2) • Vk)‖ ≤
        (L_dN / 2) * ((δ / 2) * ‖v 0‖) ^ 2 := by
    have hmid : γN 1 = normalProj f (hugMidpoint δ Xk Vk) := by
      dsimp only [γN, d]
      rw [one_smul, hugMidpoint_def]
    have h0 : γN 0 = normalProj f Xk := by
      dsimp only [γN]
      rw [zero_smul, add_zero]
    have h0' : γN' 0 = fderiv ℝ (normalProj f) Xk ((δ / 2) • Vk) := by
      dsimp only [γN', d]
      rw [zero_smul, add_zero]
    have h := norm_sub_sub_deriv_le_of_deriv_lipschitz (g := γN) (g' := γN')
      zero_le_one (by positivity) hγN_deriv hγN'_cont hγN'_lip
    rw [hmid, h0, h0', sub_zero, one_smul, one_pow, mul_one, hd_norm] at h
    linarith
  refine ⟨?_, ?_⟩
  · -- Position truncation error `σ_{k+1}`.
    have hT_Vk : tangentProj f Xk Vk = vpar ((k : ℝ) * δ) := by
      dsimp only [Vk, hugRefVel, vpar]
      rw [map_add, map_smul, tangentProj_apply_tangentProj, tangentProj_apply_normalProj,
        smul_zero, add_zero]
    have hσ_split : hugPosTruncationError f x v δ k =
        (x (((k + 1 : ℕ) : ℝ) * δ) - Xk - δ • vpar ((k : ℝ) * δ)) +
          δ • ((normalProj f (hugMidpoint δ Xk Vk) - normalProj f Xk) Vk) := by
      dsimp only [hugPosTruncationError]
      rw [← hT_Vk]
      simp only [tangentProj_def, sub_apply, ContinuousLinearMap.id_apply, smul_sub]
      abel
    rw [hσ_split]
    calc ‖(x (((k + 1 : ℕ) : ℝ) * δ) - Xk - δ • vpar ((k : ℝ) * δ)) +
            δ • ((normalProj f (hugMidpoint δ Xk Vk) - normalProj f Xk) Vk)‖
        ≤ ‖x (((k + 1 : ℕ) : ℝ) * δ) - Xk - δ • vpar ((k : ℝ) * δ)‖ +
            ‖δ • ((normalProj f (hugMidpoint δ Xk Vk) - normalProj f Xk) Vk)‖ :=
          norm_add_le _ _
      _ ≤ (L₀ / 2) * δ ^ 2 +
            δ * (‖normalProj f (hugMidpoint δ Xk Vk) - normalProj f Xk‖ * ‖Vk‖) := by
          rw [norm_smul, Real.norm_of_nonneg hδ.1.le]
          gcongr
          · exact hδ.1.le
          · exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ (L₀ / 2) * δ ^ 2 + δ * ((L_N * ((δ / 2) * ‖v 0‖)) * ‖v 0‖) := by
          rw [hVk_norm]
          gcongr
          exact hδ.1.le
      _ = ((L₀ / 2) + (L_N * ‖v 0‖ ^ 2 / 2)) * δ ^ 2 := by ring
      _ ≤ max C 0 * δ ^ 2 := by
          gcongr
          exact le_trans (le_max_left _ _) (le_max_left C 0)
  · -- Velocity truncation error `τ_{k+1}`.
    let sk : ℝ := (-1 : ℝ) ^ k
    have hsk_sq : sk ^ 2 = 1 := by
      dsimp only [sk]
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have hN_Vk : normalProj f Xk Vk = sk • vperp ((k : ℝ) * δ) := by
      dsimp only [Vk, hugRefVel, vperp, sk]
      rw [map_add, map_smul, normalProj_apply_tangentProj, normalProj_apply_normalProj, zero_add]
    have hVk1_eq : hugRefVel f (x (((k + 1 : ℕ) : ℝ) * δ)) (v (((k + 1 : ℕ) : ℝ) * δ)) (k + 1) =
        vpar (((k + 1 : ℕ) : ℝ) * δ) - sk • vperp (((k + 1 : ℕ) : ℝ) * δ) := by
      dsimp only [hugRefVel, vpar, vperp, sk]
      rw [pow_succ, mul_neg_one, neg_smul, sub_eq_add_neg]
    have hcancel : dvpar ((k : ℝ) * δ) - sk • dvperp ((k : ℝ) * δ) +
        fderiv ℝ (normalProj f) Xk Vk Vk = 0 :=
      hugVel_cancel hf2 (hrank _ htk_mem) (v ((k : ℝ) * δ)) sk hsk_sq
    have hτ_split : hugVelTruncationError f x v δ k =
        (vpar (((k + 1 : ℕ) : ℝ) * δ) - vpar ((k : ℝ) * δ) - δ • dvpar ((k : ℝ) * δ)) -
          sk • (vperp (((k + 1 : ℕ) : ℝ) * δ) - vperp ((k : ℝ) * δ) - δ • dvperp ((k : ℝ) * δ)) +
          (2 : ℝ) • ((normalProj f (hugMidpoint δ Xk Vk) - normalProj f Xk -
            fderiv ℝ (normalProj f) Xk ((δ / 2) • Vk)) Vk) := by
      have hVk_expr : Vk = vpar ((k : ℝ) * δ) + sk • vperp ((k : ℝ) * δ) := rfl
      have hN_Vk2 : (2 : ℝ) • (normalProj f Xk Vk) =
          sk • vperp ((k : ℝ) * δ) + sk • vperp ((k : ℝ) * δ) := by
        rw [hN_Vk, two_smul]
      have hfderiv_half : (2 : ℝ) • (fderiv ℝ (normalProj f) Xk ((δ / 2) • Vk) Vk) =
          δ • (fderiv ℝ (normalProj f) Xk Vk Vk) := by
        rw [map_smul, smul_apply, smul_smul]
        congr 1
        ring
      have hzero : δ • dvpar ((k : ℝ) * δ) - sk • (δ • dvperp ((k : ℝ) * δ)) +
          δ • (fderiv ℝ (normalProj f) Xk Vk Vk) = 0 := by
        rw [smul_comm sk δ, ← smul_sub, ← smul_add, hcancel, smul_zero]
      dsimp only [hugVelTruncationError]
      dsimp only [Xk, Vk] at hVk_expr hN_Vk2 hfderiv_half hzero ⊢
      rw [hVk1_eq]
      rw [sub_apply, sub_apply, sub_apply, ContinuousLinearMap.id_apply, smul_apply,
        smul_sub (r := sk), smul_sub (r := sk), smul_sub (r := (2 : ℝ)), smul_sub (r := (2 : ℝ))]
      rw [hN_Vk2, hfderiv_half, hVk_expr]
      rw [hVk_expr] at hzero
      apply sub_eq_zero.mp
      calc _ = _ - 0 := (sub_zero _).symm
        _ = _ - (δ • dvpar ((k : ℝ) * δ) - sk • (δ • dvperp ((k : ℝ) * δ)) +
              δ • (fderiv ℝ (normalProj f) (x ((k : ℝ) * δ))
                (vpar ((k : ℝ) * δ) + sk • vperp ((k : ℝ) * δ))
                (vpar ((k : ℝ) * δ) + sk • vperp ((k : ℝ) * δ)))) := by rw [hzero]
        _ = 0 := by abel
    rw [hτ_split]
    have hsk_norm : ‖sk‖ = 1 := by
      dsimp only [sk]
      rw [norm_pow, norm_neg, norm_one, one_pow]
    calc ‖(vpar (((k + 1 : ℕ) : ℝ) * δ) - vpar ((k : ℝ) * δ) - δ • dvpar ((k : ℝ) * δ)) -
            sk • (vperp (((k + 1 : ℕ) : ℝ) * δ) - vperp ((k : ℝ) * δ) - δ • dvperp ((k : ℝ) * δ)) +
            (2 : ℝ) • ((normalProj f (hugMidpoint δ Xk Vk) - normalProj f Xk -
              fderiv ℝ (normalProj f) Xk ((δ / 2) • Vk)) Vk)‖
        ≤ ‖(vpar (((k + 1 : ℕ) : ℝ) * δ) - vpar ((k : ℝ) * δ) - δ • dvpar ((k : ℝ) * δ)) -
            sk • (vperp (((k + 1 : ℕ) : ℝ) * δ) - vperp ((k : ℝ) * δ) - δ • dvperp ((k : ℝ) * δ))‖ +
            ‖(2 : ℝ) • ((normalProj f (hugMidpoint δ Xk Vk) - normalProj f Xk -
              fderiv ℝ (normalProj f) Xk ((δ / 2) • Vk)) Vk)‖ :=
          norm_add_le _ _
      _ ≤ (‖vpar (((k + 1 : ℕ) : ℝ) * δ) - vpar ((k : ℝ) * δ) - δ • dvpar ((k : ℝ) * δ)‖ +
            ‖sk • (vperp (((k + 1 : ℕ) : ℝ) * δ) - vperp ((k : ℝ) * δ) -
              δ • dvperp ((k : ℝ) * δ))‖) +
            (2 : ℝ) * (‖normalProj f (hugMidpoint δ Xk Vk) - normalProj f Xk -
              fderiv ℝ (normalProj f) Xk ((δ / 2) • Vk)‖ * ‖Vk‖) := by
          gcongr
          · exact norm_sub_le _ _
          · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
            gcongr
            exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((L₁ / 2) * δ ^ 2 + 1 * ((L₂ / 2) * δ ^ 2)) +
            2 * (((L_dN / 2) * ((δ / 2) * ‖v 0‖) ^ 2) * ‖v 0‖) := by
          rw [norm_smul, hsk_norm, hVk_norm]
          gcongr
      _ = ((L₁ / 2) + (L₂ / 2) + (L_dN * ‖v 0‖ ^ 3 / 4)) * δ ^ 2 := by ring
      _ ≤ max C 0 * δ ^ 2 := by
          gcongr
          exact le_trans (le_max_right _ _) (le_max_left C 0)

/-- **Theorem 5 (`\label{th:consistency}`, asymptotic `IsBigO` form, §3.3)**:
along the filter of pairs `(δ, k)` with `δ → 0⁺` and `(k + 1) δ ≤ T`, the combined local
truncation error `(σ_{k+1}, τ_{k+1})` is `O(δ²)`. -/
theorem hugTruncationError_isBigO
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : ContDiff ℝ 3 f) {T : ℝ} (hT : 0 ≤ T)
    {x v : ℝ → EuclideanSpace ℝ (Fin n)}
    (hsol : IsHugODESolutionOn f (Set.Icc 0 T) x v)
    (hrank : ∀ t ∈ Set.Icc 0 T, HasFullRowRankAt f (x t)) :
    IsBigO
      (comap Prod.fst (𝓝[>] (0 : ℝ)) ⊓ 𝓟 {p : ℝ × ℕ | ((p.2 + 1 : ℕ) : ℝ) * p.1 ≤ T})
      (fun p : ℝ × ℕ ↦ (hugPosTruncationError f x v p.1 p.2, hugVelTruncationError f x v p.1 p.2))
      (fun p : ℝ × ℕ ↦ p.1 ^ 2) := by
  obtain ⟨δ₀, hδ₀, C, hC, hbound⟩ := hugTruncationError_bound hf hT hsol hrank
  refine IsBigO.of_bound C ?_
  rw [eventually_inf_principal]
  have hev : ∀ᶠ p : ℝ × ℕ in comap Prod.fst (𝓝[>] (0 : ℝ)), p.1 ∈ Set.Ioo (0 : ℝ) δ₀ :=
    eventually_comap.mpr
      (Filter.Eventually.mono (Ioo_mem_nhdsGT hδ₀) fun δ hδ p hp ↦ hp ▸ hδ)
  refine hev.mono fun p hp hkT ↦ ?_
  obtain ⟨hσ, hτ⟩ := hbound p.1 hp p.2 hkT
  rw [Prod.norm_def, Real.norm_of_nonneg (sq_nonneg p.1)]
  exact max_le hσ hτ

end ConsistencyAndConvergence

end Papers.arxiv_2502_10199
