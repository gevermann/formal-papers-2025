module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Thomas Le Corre, Adrien Séguret, Ana Bušić, "Mean Field Control of Thermostatically Controlled
Loads as Piecewise Deterministic Markov Processes", arXiv:2511.01500 (2025-11-03),
https://arxiv.org/abs/2511.01500. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2511_01500.CostConjugate
public import Papers.arxiv_2511_01500.StateSpace

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# PDMP Infinitesimal Generator, Survival Kernel, and Weak Kolmogorov Equation

Formalization of the Piecewise Deterministic Markov Process (PDMP) generator, jump survival and
post-jump transition kernels, and weak Kolmogorov forward equation from
`main.tex` (with standard Lean axioms; individual, aggregate,
mean-field, and $N$-agent empirical cost functionals are formalized in
`Papers.arxiv_2511_01500.CostFunctionals`):

1. **Smooth space-time test functions & PDMP generator**: `MeanFieldPDMP.IsSmoothSpaceTimeTest`,
   `MeanFieldPDMP.pdmpGenerator`, control-sum decomposition, off-diagonal reduction, and linearity
   in the test function.
2. **Exit rate, survival probability & post-jump kernel**: `MeanFieldPDMP.exitRate`,
   `MeanFieldPDMP.cumExitRate`, `MeanFieldPDMP.survivalProb`, `MeanFieldPDMP.postJumpKernel`,
   monotonicity, exponential survival ODE, and stochasticity of the jump kernel.
3. **Controlled PDMP weak Kolmogorov forward equation**: `MeanFieldPDMP.IsControlledPDMPLaw` and a
   concrete non-vacuous pushforward witness `MeanFieldPDMP.deterministicFlowLawPath` for `β = 0`.

## Source correspondence

- `main.tex`, Section II (`\label{s:Pre}`, L156–176): PDMP generator,
  inter-jump survival probability, and post-jump transition kernel.
- `main.tex`, Section III (`\label{s:Prob}`, L227, L249): weak
  Kolmogorov forward equation and state confinement `(A1)`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_01500.MeanFieldPDMP

/-! ### 1. Smooth Space-Time Test Functions and PDMP Infinitesimal Generator -/

section Generator

/-- Space-time `C¹` regularity on `[0, T]` (`0 ≤ T`) for a test function
`ψ : ℝ → I → ℝ → ℝ`: for each discrete mode `i`, `(t, θ) ↦ ψ t i θ` is `ContDiff ℝ 1` on
`ℝ × ℝ`. -/
@[expose] def IsSmoothSpaceTimeTest {I : Type*} (T : ℝ) (ψ : ℝ → I → ℝ → ℝ) : Prop :=
  0 ≤ T ∧ ∀ i : I, ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ ψ p.1 i p.2)

/-- Defining equality for `IsSmoothSpaceTimeTest`. -/
theorem isSmoothSpaceTimeTest_def {I : Type*} (T : ℝ) (ψ : ℝ → I → ℝ → ℝ) :
    IsSmoothSpaceTimeTest T ψ =
      (0 ≤ T ∧ ∀ i : I, ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ ψ p.1 i p.2)) := rfl

@[simp, grind =]
theorem isSmoothSpaceTimeTest_iff {I : Type*} (T : ℝ) (ψ : ℝ → I → ℝ → ℝ) :
    IsSmoothSpaceTimeTest T ψ ↔
      0 ≤ T ∧ ∀ i : I, ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ ψ p.1 i p.2) := Iff.rfl

namespace IsSmoothSpaceTimeTest

variable {I : Type*} {T : ℝ} {ψ : ℝ → I → ℝ → ℝ}

/-- Nonnegativity of the time horizon `T`. -/
theorem nonneg_T (hψ : IsSmoothSpaceTimeTest T ψ) : 0 ≤ T := hψ.1

/-- Joint `C¹` smoothness of `(t, θ) ↦ ψ t i θ` for each mode `i`. -/
theorem contDiff (hψ : IsSmoothSpaceTimeTest T ψ) (i : I) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ ψ p.1 i p.2) := hψ.2 i

/-- Joint continuity of `(t, θ) ↦ ψ t i θ` for each mode `i`. -/
theorem continuous (hψ : IsSmoothSpaceTimeTest T ψ) (i : I) :
    Continuous (fun p : ℝ × ℝ ↦ ψ p.1 i p.2) := (hψ.contDiff i).continuous

/-- Partial time differentiability of `s ↦ ψ s i θ` at every `(t, θ)`. -/
theorem hasDerivAt_fst (hψ : IsSmoothSpaceTimeTest T ψ) (i : I) (t θ : ℝ) :
    HasDerivAt (fun s ↦ ψ s i θ) (deriv (fun s ↦ ψ s i θ) t) t := by
  have hd : Differentiable ℝ (fun p : ℝ × ℝ ↦ ψ p.1 i p.2) :=
    (hψ.contDiff i).differentiable one_ne_zero
  have hc : HasDerivAt (fun s : ℝ ↦ (s, θ)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t θ)
  exact ((hd (t, θ)).hasFDerivAt.comp_hasDerivAt t hc).differentiableAt.hasDerivAt

/-- Partial spatial differentiability of `x ↦ ψ t i x` at every `(t, θ)`. -/
theorem hasDerivAt_snd (hψ : IsSmoothSpaceTimeTest T ψ) (i : I) (t θ : ℝ) :
    HasDerivAt (fun x ↦ ψ t i x) (deriv (fun x ↦ ψ t i x) θ) θ := by
  have hd : Differentiable ℝ (fun p : ℝ × ℝ ↦ ψ p.1 i p.2) :=
    (hψ.contDiff i).differentiable one_ne_zero
  have hc : HasDerivAt (fun x : ℝ ↦ (t, x)) (0, 1) θ :=
    (hasDerivAt_const θ t).prodMk (hasDerivAt_id θ)
  exact ((hd (t, θ)).hasFDerivAt.comp_hasDerivAt θ hc).differentiableAt.hasDerivAt

/-- Joint continuity of the partial time derivative `(t, θ) ↦ ∂_t ψ(t, i, θ)`. -/
theorem continuous_deriv_fst (hψ : IsSmoothSpaceTimeTest T ψ) (i : I) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ ψ s i p.2) p.1) := by
  let F : ℝ × ℝ → ℝ := fun p ↦ ψ p.1 i p.2
  have hF : ContDiff ℝ 1 F := hψ.contDiff i
  have hd : Differentiable ℝ F := hF.differentiable one_ne_zero
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ ψ s i p.2) p.1) =
      fun p : ℝ × ℝ ↦ fderiv ℝ F p (1, 0) := by
    ext p
    have hc : HasDerivAt (fun s : ℝ ↦ (s, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact ((hd p).hasFDerivAt.comp_hasDerivAt p.1 hc).deriv
  rw [heq]
  exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous).comp
    (hF.continuous_fderiv one_ne_zero)

/-- Joint continuity of the partial spatial derivative `(t, θ) ↦ ∂_θ ψ(t, i, θ)`. -/
theorem continuous_deriv_snd (hψ : IsSmoothSpaceTimeTest T ψ) (i : I) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun x ↦ ψ p.1 i x) p.2) := by
  let F : ℝ × ℝ → ℝ := fun p ↦ ψ p.1 i p.2
  have hF : ContDiff ℝ 1 F := hψ.contDiff i
  have hd : Differentiable ℝ F := hF.differentiable one_ne_zero
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun x ↦ ψ p.1 i x) p.2) =
      fun p : ℝ × ℝ ↦ fderiv ℝ F p (0, 1) := by
    ext p
    have hc : HasDerivAt (fun x : ℝ ↦ (p.1, x)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact ((hd p).hasFDerivAt.comp_hasDerivAt p.2 hc).deriv
  rw [heq]
  exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous).comp
    (hF.continuous_fderiv one_ne_zero)

/-- Chain rule along a differentiable trajectory `γ : ℝ → ℝ`:
`d/dt ψ(t, i, γ(t)) = ∂_t ψ(t, i, γ(t)) + γ'(t) * ∂_θ ψ(t, i, γ(t))`. -/
theorem hasDerivAt_comp (hψ : IsSmoothSpaceTimeTest T ψ) (i : I) {γ : ℝ → ℝ} {t γ' : ℝ}
    (hγ : HasDerivAt γ γ' t) :
    HasDerivAt (fun s ↦ ψ s i (γ s))
      (deriv (fun s ↦ ψ s i (γ t)) t + γ' * deriv (fun x ↦ ψ t i x) (γ t)) t := by
  let F : ℝ × ℝ → ℝ := fun p ↦ ψ p.1 i p.2
  have hd : Differentiable ℝ F := (hψ.contDiff i).differentiable one_ne_zero
  let p₀ : ℝ × ℝ := (t, γ t)
  have h1 : fderiv ℝ F p₀ (1, 0) = deriv (fun s ↦ ψ s i (γ t)) t := by
    have hc : HasDerivAt (fun s : ℝ ↦ (s, γ t)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t (γ t))
    exact ((hd p₀).hasFDerivAt.comp_hasDerivAt t hc).deriv.symm
  have h2 : fderiv ℝ F p₀ (0, 1) = deriv (fun x ↦ ψ t i x) (γ t) := by
    have hc : HasDerivAt (fun x : ℝ ↦ (t, x)) (0, 1) (γ t) :=
      (hasDerivAt_const (γ t) t).prodMk (hasDerivAt_id (γ t))
    exact ((hd p₀).hasFDerivAt.comp_hasDerivAt (γ t) hc).deriv.symm
  have hvec : ((1 : ℝ), γ') = ((1 : ℝ), (0 : ℝ)) + γ' • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hchain := ((hd p₀).hasFDerivAt.comp t
    ((hasDerivAt_id t).hasFDerivAt.prodMk hγ.hasFDerivAt)).hasDerivAt
  have happ : ((fderiv ℝ F p₀ ∘SL
      (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)).prod
        (ContinuousLinearMap.toSpanSingleton ℝ γ')) 1) = fderiv ℝ F p₀ (1, γ') := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  have hval : ((fderiv ℝ F p₀ ∘SL
      (ContinuousLinearMap.toSpanSingleton ℝ 1).prod
        (ContinuousLinearMap.toSpanSingleton ℝ γ')) 1) =
      deriv (fun s ↦ ψ s i (γ t)) t + γ' * deriv (fun x ↦ ψ t i x) (γ t) := by
    rw [happ, hvec, map_add, map_smul, smul_eq_mul, h1, h2]
  exact hval ▸ hchain

/-- Sum of two smooth space-time test functions is smooth. -/
theorem add {ψ₁ ψ₂ : ℝ → I → ℝ → ℝ} (h₁ : IsSmoothSpaceTimeTest T ψ₁)
    (h₂ : IsSmoothSpaceTimeTest T ψ₂) :
    IsSmoothSpaceTimeTest T (fun t i θ ↦ ψ₁ t i θ + ψ₂ t i θ) :=
  ⟨h₁.1, fun i ↦ (h₁.2 i).add (h₂.2 i)⟩

/-- Scalar multiple of a smooth space-time test function is smooth. -/
theorem smul (c : ℝ) (hψ : IsSmoothSpaceTimeTest T ψ) :
    IsSmoothSpaceTimeTest T (fun t i θ ↦ c * ψ t i θ) :=
  ⟨hψ.1, fun i ↦ contDiff_const.mul (hψ.2 i)⟩

end IsSmoothSpaceTimeTest

/-- Constant functions are smooth space-time test functions whenever `0 ≤ T`. -/
theorem isSmoothSpaceTimeTest_const {I : Type*} {T : ℝ} (hT : 0 ≤ T) (c : ℝ) :
    IsSmoothSpaceTimeTest T (fun _ (_ : I) _ ↦ c) :=
  ⟨hT, fun _ ↦ contDiff_const⟩

/-- Space-time infinitesimal generator of the controlled PDMP with drift `b` and total jump
intensity `β : ControlMap I T`:
`ℒ^β ψ(t, i, θ) = ∂_t ψ + b ∂_θ ψ + ∑_j β_{i,j}(t, θ)(ψ(t, j, θ) - ψ(t, i, θ))`. -/
@[expose] noncomputable def pdmpGenerator {I : Type*} [Fintype I] {T : ℝ}
    (b : ℝ → I → ℝ → ℝ) (β : ControlMap I T) (t : ℝ) (i : I) (θ : ℝ)
    (ψ : ℝ → I → ℝ → ℝ) : ℝ :=
  deriv (fun s ↦ ψ s i θ) t + b t i θ * deriv (fun x ↦ ψ t i x) θ +
    if ht : t ∈ Set.Icc (0 : ℝ) T then
      ∑ j : I, β (⟨t, ht⟩, θ) i j * (ψ t j θ - ψ t i θ)
    else 0

/-- Defining formula for `pdmpGenerator`. -/
theorem pdmpGenerator_def {I : Type*} [Fintype I] {T : ℝ}
    (b : ℝ → I → ℝ → ℝ) (β : ControlMap I T) (t : ℝ) (i : I) (θ : ℝ)
    (ψ : ℝ → I → ℝ → ℝ) :
    pdmpGenerator b β t i θ ψ =
      deriv (fun s ↦ ψ s i θ) t + b t i θ * deriv (fun x ↦ ψ t i x) θ +
        if ht : t ∈ Set.Icc (0 : ℝ) T then
          ∑ j : I, β (⟨t, ht⟩, θ) i j * (ψ t j θ - ψ t i θ)
        else 0 := rfl

/-- Evaluation of `pdmpGenerator` for `t ∈ [0, T]`. -/
theorem pdmpGenerator_apply_of_mem {I : Type*} [Fintype I] {T : ℝ}
    (b : ℝ → I → ℝ → ℝ) (β : ControlMap I T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (i : I) (θ : ℝ) (ψ : ℝ → I → ℝ → ℝ) :
    pdmpGenerator b β t i θ ψ =
      deriv (fun s ↦ ψ s i θ) t + b t i θ * deriv (fun x ↦ ψ t i x) θ +
        ∑ j : I, β (⟨t, ht⟩, θ) i j * (ψ t j θ - ψ t i θ) := by
  rw [pdmpGenerator_def, dite_eq_left ht]

/-- For zero jump intensity `β = 0`, `pdmpGenerator` reduces to the pure transport operator. -/
@[simp]
theorem pdmpGenerator_zero {I : Type*} [Fintype I] {T : ℝ}
    (b : ℝ → I → ℝ → ℝ) (t : ℝ) (i : I) (θ : ℝ) (ψ : ℝ → I → ℝ → ℝ) :
    pdmpGenerator b (0 : ControlMap I T) t i θ ψ =
      deriv (fun s ↦ ψ s i θ) t + b t i θ * deriv (fun x ↦ ψ t i x) θ := by
  rw [pdmpGenerator_def]
  split_ifs <;> simp

/-- Off-diagonal equivalence: the jump sum in `pdmpGenerator` equals the sum over `j ≠ i`. -/
theorem pdmpGenerator_eq_sum_erase {I : Type*} [Fintype I] [DecidableEq I] {T : ℝ}
    (b : ℝ → I → ℝ → ℝ) (β : ControlMap I T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (i : I) (θ : ℝ) (ψ : ℝ → I → ℝ → ℝ) :
    pdmpGenerator b β t i θ ψ =
      deriv (fun s ↦ ψ s i θ) t + b t i θ * deriv (fun x ↦ ψ t i x) θ +
        ∑ j ∈ Finset.univ.erase i, β (⟨t, ht⟩, θ) i j * (ψ t j θ - ψ t i θ) := by
  rw [pdmpGenerator_apply_of_mem b β ht, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp

/-- Additive decomposition of `pdmpGenerator` under `β = α + αHat`. -/
theorem pdmpGenerator_add_control {I : Type*} [Fintype I] {T : ℝ}
    (b : ℝ → I → ℝ → ℝ) (α αHat : ControlMap I T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (i : I) (θ : ℝ) (ψ : ℝ → I → ℝ → ℝ) :
    pdmpGenerator b (α + αHat) t i θ ψ =
      pdmpGenerator b α t i θ ψ +
        ∑ j : I, αHat (⟨t, ht⟩, θ) i j * (ψ t j θ - ψ t i θ) := by
  simp only [pdmpGenerator_apply_of_mem _ _ ht, FunLike.coe_add,
    Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

/-- Additivity of `pdmpGenerator` in smooth space-time test functions. -/
theorem pdmpGenerator_add_test {I : Type*} [Fintype I] {T : ℝ}
    (b : ℝ → I → ℝ → ℝ) (β : ControlMap I T) (t : ℝ) (i : I) (θ : ℝ)
    {ψ₁ ψ₂ : ℝ → I → ℝ → ℝ} (h₁ : IsSmoothSpaceTimeTest T ψ₁)
    (h₂ : IsSmoothSpaceTimeTest T ψ₂) :
    pdmpGenerator b β t i θ (fun s j x ↦ ψ₁ s j x + ψ₂ s j x) =
      pdmpGenerator b β t i θ ψ₁ + pdmpGenerator b β t i θ ψ₂ := by
  have ht1 : DifferentiableAt ℝ (fun s ↦ ψ₁ s i θ) t := (h₁.hasDerivAt_fst i t θ).differentiableAt
  have ht2 : DifferentiableAt ℝ (fun s ↦ ψ₂ s i θ) t := (h₂.hasDerivAt_fst i t θ).differentiableAt
  have hx1 : DifferentiableAt ℝ (fun x ↦ ψ₁ t i x) θ := (h₁.hasDerivAt_snd i t θ).differentiableAt
  have hx2 : DifferentiableAt ℝ (fun x ↦ ψ₂ t i x) θ := (h₂.hasDerivAt_snd i t θ).differentiableAt
  have hdt : deriv (fun s ↦ ψ₁ s i θ + ψ₂ s i θ) t =
      deriv (fun s ↦ ψ₁ s i θ) t + deriv (fun s ↦ ψ₂ s i θ) t := deriv_add ht1 ht2
  have hdx : deriv (fun x ↦ ψ₁ t i x + ψ₂ t i x) θ =
      deriv (fun x ↦ ψ₁ t i x) θ + deriv (fun x ↦ ψ₂ t i x) θ := deriv_add hx1 hx2
  rw [pdmpGenerator_def, pdmpGenerator_def, pdmpGenerator_def, hdt, hdx]
  split_ifs with ht
  · have hsum : ∑ j : I, β (⟨t, ht⟩, θ) i j * ((ψ₁ t j θ + ψ₂ t j θ) - (ψ₁ t i θ + ψ₂ t i θ)) =
        (∑ j : I, β (⟨t, ht⟩, θ) i j * (ψ₁ t j θ - ψ₁ t i θ)) +
        (∑ j : I, β (⟨t, ht⟩, θ) i j * (ψ₂ t j θ - ψ₂ t i θ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]; ring
  · ring

/-- Homogeneity of `pdmpGenerator` in smooth space-time test functions. -/
theorem pdmpGenerator_smul_test {I : Type*} [Fintype I] {T : ℝ}
    (b : ℝ → I → ℝ → ℝ) (β : ControlMap I T) (t : ℝ) (i : I) (θ : ℝ) (c : ℝ)
    {ψ : ℝ → I → ℝ → ℝ} (hψ : IsSmoothSpaceTimeTest T ψ) :
    pdmpGenerator b β t i θ (fun s j x ↦ c * ψ s j x) = c * pdmpGenerator b β t i θ ψ := by
  have ht : DifferentiableAt ℝ (fun s ↦ ψ s i θ) t := (hψ.hasDerivAt_fst i t θ).differentiableAt
  have hx : DifferentiableAt ℝ (fun x ↦ ψ t i x) θ := (hψ.hasDerivAt_snd i t θ).differentiableAt
  have hdt : deriv (fun s ↦ c * ψ s i θ) t = c * deriv (fun s ↦ ψ s i θ) t :=
    deriv_const_mul c ht
  have hdx : deriv (fun x ↦ c * ψ t i x) θ = c * deriv (fun x ↦ ψ t i x) θ :=
    deriv_const_mul c hx
  rw [pdmpGenerator_def, pdmpGenerator_def, hdt, hdx]
  split_ifs with hmem
  · have hsum : ∑ j : I, β (⟨t, hmem⟩, θ) i j * (c * ψ t j θ - c * ψ t i θ) =
        c * ∑ j : I, β (⟨t, hmem⟩, θ) i j * (ψ t j θ - ψ t i θ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]; ring
  · ring

/-- `pdmpGenerator` annihilates constant test functions. -/
@[simp]
theorem pdmpGenerator_const_test {I : Type*} [Fintype I] {T : ℝ}
    (b : ℝ → I → ℝ → ℝ) (β : ControlMap I T) (t : ℝ) (i : I) (θ c : ℝ) :
    pdmpGenerator b β t i θ (fun _ _ _ ↦ c) = 0 := by
  simp [pdmpGenerator_def]

end Generator

/-! ### 2. Exit Rate, Survival Probability, and Post-Jump Transition Kernel -/

section JumpKernels

/-- Total jump exit rate `∑_{j ≠ i} β_{i, j}(t, θ)` out of discrete mode `i` at `(t, θ)`. -/
@[expose] def exitRate {I : Type*} [Fintype I] [DecidableEq I] {T : ℝ}
    (β : ControlMap I T) (p : Set.Icc (0 : ℝ) T × ℝ) (i : I) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, β p i j

/-- Defining formula for `exitRate`. -/
theorem exitRate_def {I : Type*} [Fintype I] [DecidableEq I] {T : ℝ}
    (β : ControlMap I T) (p : Set.Icc (0 : ℝ) T × ℝ) (i : I) :
    exitRate β p i = ∑ j ∈ Finset.univ.erase i, β p i j := rfl

/-- Nonnegativity of `exitRate` for admissible controls. -/
theorem exitRate_nonneg {I : Type*} [Fintype I] [DecidableEq I] {T : ℝ}
    {β : ControlMap I T} (hβ : β ∈ admissibleControlSet I T)
    (p : Set.Icc (0 : ℝ) T × ℝ) (i : I) : 0 ≤ exitRate β p i :=
  Finset.sum_nonneg fun j _ ↦ controlMap_nonneg hβ p i j

/-- For admissible controls (`β p i i = 0`), `exitRate β p i` equals the full row sum
`∑ j, β p i j`. -/
theorem exitRate_eq_sum {I : Type*} [Fintype I] [DecidableEq I] {T : ℝ}
    {β : ControlMap I T} (hβ : β ∈ admissibleControlSet I T)
    (p : Set.Icc (0 : ℝ) T × ℝ) (i : I) :
    exitRate β p i = ∑ j : I, β p i j := by
  rw [exitRate_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), controlMap_diag hβ p i,
    zero_add]

/-- Upper bound `exitRate β p i ≤ Fintype.card I * ‖β‖`. -/
theorem exitRate_le {I : Type*} [Fintype I] [DecidableEq I] {T : ℝ}
    (β : ControlMap I T) (p : Set.Icc (0 : ℝ) T × ℝ) (i : I) :
    exitRate β p i ≤ (Fintype.card I : ℝ) * ‖β‖ := by
  calc exitRate β p i
      ≤ ∑ _j ∈ Finset.univ.erase i, ‖β‖ :=
        Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans (abs_controlMap_le_norm β p i j)
    _ ≤ ∑ _j : I, ‖β‖ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ ↦ norm_nonneg β
    _ = (Fintype.card I : ℝ) * ‖β‖ := by simp

/-- Continuity of `p ↦ exitRate β p i` on `[0, T] × ℝ`. -/
theorem continuous_exitRate {I : Type*} [Fintype I] [DecidableEq I] {T : ℝ}
    (β : ControlMap I T) (i : I) :
    Continuous (fun p : Set.Icc (0 : ℝ) T × ℝ ↦ exitRate β p i) := by
  have hterm : ∀ j : I, Continuous (fun p : Set.Icc (0 : ℝ) T × ℝ ↦ β p i j) := fun j ↦
    (continuous_apply j).comp ((continuous_apply i).comp β.continuous)
  change Continuous (fun p : Set.Icc (0 : ℝ) T × ℝ ↦ ∑ j ∈ Finset.univ.erase i, β p i j)
  induction Finset.univ.erase i using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hterm a).add ih

/-- Cumulative jump exit hazard
`Λ^β(t₀, i, θ, s) = ∫₀ˢ ∑_{j ≠ i} β_{i,j}(t₀ + u, ϕ_{t₀,θ}(i, t₀ + u)) du`
along the characteristic trajectory (`\label{s:Pre}`, L166). -/
@[expose] noncomputable def cumExitRate {I : Type*} [Fintype I] [DecidableEq I] {T : ℝ}
    (b : ℝ → I → ℝ → ℝ) (β : ControlMap I T) (t₀ : ℝ) (i : I) (θ s : ℝ) : ℝ :=
  if hT : 0 ≤ T then
    ∫ u in (0 : ℝ)..s,
      exitRate β (Set.projIcc 0 T hT (t₀ + u),
        charFlow b T i (Set.projIcc 0 T hT t₀) θ (Set.projIcc 0 T hT (t₀ + u))) i
  else 0

/-- Defining formula for `cumExitRate`. -/
theorem cumExitRate_def {I : Type*} [Fintype I] [DecidableEq I] {T : ℝ}
    (b : ℝ → I → ℝ → ℝ) (β : ControlMap I T) (t₀ : ℝ) (i : I) (θ s : ℝ) :
    cumExitRate b β t₀ i θ s =
      if hT : 0 ≤ T then
        ∫ u in (0 : ℝ)..s,
          exitRate β (Set.projIcc 0 T hT (t₀ + u),
            charFlow b T i (Set.projIcc 0 T hT t₀) θ (Set.projIcc 0 T hT (t₀ + u))) i
      else 0 := rfl

/-- Inter-jump survival probability `S^β(t₀, i, θ, s) = exp(-Λ^β(t₀, i, θ, s))`
(`\label{s:Pre}`, L166). -/
@[expose] noncomputable def survivalProb {I : Type*} [Fintype I] [DecidableEq I] {T : ℝ}
    (b : ℝ → I → ℝ → ℝ) (β : ControlMap I T) (t₀ : ℝ) (i : I) (θ s : ℝ) : ℝ :=
  Real.exp (-cumExitRate b β t₀ i θ s)

/-- Defining formula for `survivalProb`. -/
theorem survivalProb_def {I : Type*} [Fintype I] [DecidableEq I] {T : ℝ}
    (b : ℝ → I → ℝ → ℝ) (β : ControlMap I T) (t₀ : ℝ) (i : I) (θ s : ℝ) :
    survivalProb b β t₀ i θ s = Real.exp (-cumExitRate b β t₀ i θ s) := rfl

private lemma continuous_exitRate_along_charFlow {I : Type*} [Fintype I] [DecidableEq I]
    {T K_b : ℝ} {b : ℝ → I → ℝ → ℝ} (hb : IsDriftField b T K_b) (hT : 0 ≤ T)
    (β : ControlMap I T) (t₀ : ℝ) (i : I) (θ : ℝ) :
    Continuous (fun u : ℝ ↦
      exitRate β (Set.projIcc 0 T hT (t₀ + u),
        charFlow b T i (Set.projIcc 0 T hT t₀) θ (Set.projIcc 0 T hT (t₀ + u))) i) := by
  have hproj : Continuous (fun u : ℝ ↦ Set.projIcc 0 T hT (t₀ + u)) :=
    continuous_projIcc.comp (continuous_const.add continuous_id)
  have hflow : Continuous (fun u : ℝ ↦
      charFlow b T i (Set.projIcc 0 T hT t₀) θ (Set.projIcc 0 T hT (t₀ + u))) :=
    (continuousOn_charFlow hb i (Set.projIcc 0 T hT t₀).2 θ).comp_continuous
      (continuous_subtype_val.comp hproj) fun u ↦ (Set.projIcc 0 T hT (t₀ + u)).2
  exact (continuous_exitRate β i).comp (hproj.prodMk hflow)

/-- At `s = 0`, the cumulative exit rate vanishes. -/
@[simp, grind =]
theorem cumExitRate_zero {I : Type*} [Fintype I] [DecidableEq I] {T : ℝ}
    (b : ℝ → I → ℝ → ℝ) (β : ControlMap I T) (t₀ : ℝ) (i : I) (θ : ℝ) :
    cumExitRate b β t₀ i θ 0 = 0 := by
  rw [cumExitRate_def]; split_ifs <;> simp

/-- At `s = 0`, the survival probability equals `1`. -/
@[simp, grind =]
theorem survivalProb_zero {I : Type*} [Fintype I] [DecidableEq I] {T : ℝ}
    (b : ℝ → I → ℝ → ℝ) (β : ControlMap I T) (t₀ : ℝ) (i : I) (θ : ℝ) :
    survivalProb b β t₀ i θ 0 = 1 := by
  simp [survivalProb_def]

/-- Strict positivity of the survival probability `S^β(t₀, i, θ, s) > 0`. -/
theorem survivalProb_pos {I : Type*} [Fintype I] [DecidableEq I] {T : ℝ}
    (b : ℝ → I → ℝ → ℝ) (β : ControlMap I T) (t₀ : ℝ) (i : I) (θ s : ℝ) :
    0 < survivalProb b β t₀ i θ s :=
  Real.exp_pos _

/-- Nonnegativity of `cumExitRate` for admissible controls and `0 ≤ s`. -/
theorem cumExitRate_nonneg {I : Type*} [Fintype I] [DecidableEq I] {T : ℝ}
    (b : ℝ → I → ℝ → ℝ) {β : ControlMap I T} (hβ : β ∈ admissibleControlSet I T)
    (t₀ : ℝ) (i : I) (θ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ cumExitRate b β t₀ i θ s := by
  rw [cumExitRate_def]
  split_ifs with hT
  · exact intervalIntegral.integral_nonneg hs fun u _ ↦ exitRate_nonneg hβ _ i
  · exact le_rfl

/-- Upper bound `survivalProb b β t₀ i θ s ≤ 1` for admissible controls and `0 ≤ s`. -/
theorem survivalProb_le_one {I : Type*} [Fintype I] [DecidableEq I] {T : ℝ}
    (b : ℝ → I → ℝ → ℝ) {β : ControlMap I T} (hβ : β ∈ admissibleControlSet I T)
    (t₀ : ℝ) (i : I) (θ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    survivalProb b β t₀ i θ s ≤ 1 := by
  rw [survivalProb_def, Real.exp_le_one_iff]
  exact neg_nonpos.2 (cumExitRate_nonneg b hβ t₀ i θ hs)

/-- Monotonicity of `cumExitRate` in `s` for admissible controls. -/
theorem cumExitRate_mono {I : Type*} [Fintype I] [DecidableEq I] {T K_b : ℝ}
    {b : ℝ → I → ℝ → ℝ} (hb : IsDriftField b T K_b) {β : ControlMap I T}
    (hβ : β ∈ admissibleControlSet I T) (t₀ : ℝ) (i : I) (θ : ℝ) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    cumExitRate b β t₀ i θ s₁ ≤ cumExitRate b β t₀ i θ s₂ := by
  rw [cumExitRate_def, cumExitRate_def]
  split_ifs with hT
  · have hcont := continuous_exitRate_along_charFlow hb hT β t₀ i θ
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 s₁) (hcont.intervalIntegrable s₁ s₂)]
    have hnonneg : 0 ≤ ∫ u in s₁..s₂,
        exitRate β (Set.projIcc 0 T hT (t₀ + u),
          charFlow b T i (Set.projIcc 0 T hT t₀) θ (Set.projIcc 0 T hT (t₀ + u))) i :=
      intervalIntegral.integral_nonneg hs fun u _ ↦ exitRate_nonneg hβ _ i
    linarith
  · exact le_rfl

/-- Antitonicity of `survivalProb` in `s` for admissible controls: `s₁ ≤ s₂ → S(s₂) ≤ S(s₁)`. -/
theorem survivalProb_antitone {I : Type*} [Fintype I] [DecidableEq I] {T K_b : ℝ}
    {b : ℝ → I → ℝ → ℝ} (hb : IsDriftField b T K_b) {β : ControlMap I T}
    (hβ : β ∈ admissibleControlSet I T) (t₀ : ℝ) (i : I) (θ : ℝ) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    survivalProb b β t₀ i θ s₂ ≤ survivalProb b β t₀ i θ s₁ :=
  Real.exp_le_exp.2 (neg_le_neg (cumExitRate_mono hb hβ t₀ i θ hs))

/-- Derivative of `s ↦ cumExitRate b β t₀ i θ s` for `t₀, t₀ + s ∈ [0, T]`. -/
theorem hasDerivAt_cumExitRate {I : Type*} [Fintype I] [DecidableEq I] {T K_b : ℝ}
    {b : ℝ → I → ℝ → ℝ} (hb : IsDriftField b T K_b) (β : ControlMap I T)
    {t₀ s : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) T) (hts : t₀ + s ∈ Set.Icc (0 : ℝ) T)
    (i : I) (θ : ℝ) :
    HasDerivAt (cumExitRate b β t₀ i θ)
      (exitRate β (⟨t₀ + s, hts⟩, charFlow b T i t₀ θ (t₀ + s)) i) s := by
  have hT : 0 ≤ T := ht₀.1.trans ht₀.2
  have hcont := continuous_exitRate_along_charFlow hb hT β t₀ i θ
  have hd := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 s)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hp0 : Set.projIcc 0 T hT t₀ = ⟨t₀, ht₀⟩ := Set.projIcc_of_mem hT ht₀
  have hps : Set.projIcc 0 T hT (t₀ + s) = ⟨t₀ + s, hts⟩ := Set.projIcc_of_mem hT hts
  have heq : (cumExitRate b β t₀ i θ) = fun r ↦
      ∫ u in (0 : ℝ)..r, exitRate β (Set.projIcc 0 T hT (t₀ + u),
        charFlow b T i (Set.projIcc 0 T hT t₀) θ (Set.projIcc 0 T hT (t₀ + u))) i := by
    ext r; rw [cumExitRate_def, dite_eq_left hT]
  rw [heq]
  simpa only [hp0, hps] using hd

/-- Survival probability ODE
`∂_s S^β(t₀, i, θ, s) = -λ_i^β(t₀ + s, ϕ_{t₀,θ}(i, t₀ + s)) S^β(t₀, i, θ, s)`. -/
theorem hasDerivAt_survivalProb {I : Type*} [Fintype I] [DecidableEq I] {T K_b : ℝ}
    {b : ℝ → I → ℝ → ℝ} (hb : IsDriftField b T K_b) (β : ControlMap I T)
    {t₀ s : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) T) (hts : t₀ + s ∈ Set.Icc (0 : ℝ) T)
    (i : I) (θ : ℝ) :
    HasDerivAt (survivalProb b β t₀ i θ)
      (-(exitRate β (⟨t₀ + s, hts⟩, charFlow b T i t₀ θ (t₀ + s)) i) *
        survivalProb b β t₀ i θ s) s := by
  have h1 : HasDerivAt (survivalProb b β t₀ i θ)
      (Real.exp (-cumExitRate b β t₀ i θ s) *
        -(exitRate β (⟨t₀ + s, hts⟩, charFlow b T i t₀ θ (t₀ + s)) i)) s :=
    (hasDerivAt_cumExitRate hb β ht₀ hts i θ).neg.exp
  convert h1 using 1
  rw [survivalProb_def]; ring

/-- Post-jump discrete transition kernel (`\label{s:Pre}`, L170):
`K^β(t, i, θ, j) = β_{i,j}(t, θ) / ∑_{i' ≠ i} β_{i,i'}(t, θ)` for `j ≠ i`, and `0` for `j = i`. -/
@[expose] def postJumpKernel {I : Type*} [Fintype I] [DecidableEq I] {T : ℝ}
    (β : ControlMap I T) (p : Set.Icc (0 : ℝ) T × ℝ) (i j : I) : ℝ :=
  if j ≠ i then β p i j / exitRate β p i else 0

/-- Defining formula for `postJumpKernel`. -/
theorem postJumpKernel_def {I : Type*} [Fintype I] [DecidableEq I] {T : ℝ}
    (β : ControlMap I T) (p : Set.Icc (0 : ℝ) T × ℝ) (i j : I) :
    postJumpKernel β p i j = if j ≠ i then β p i j / exitRate β p i else 0 := rfl

/-- Zero self-transition probability at a jump (`j = i`). -/
@[simp, grind =]
theorem postJumpKernel_diag {I : Type*} [Fintype I] [DecidableEq I] {T : ℝ}
    (β : ControlMap I T) (p : Set.Icc (0 : ℝ) T × ℝ) (i : I) :
    postJumpKernel β p i i = 0 := by
  simp [postJumpKernel_def]

/-- Off-diagonal formula for `postJumpKernel` when `j ≠ i`. -/
theorem postJumpKernel_of_ne {I : Type*} [Fintype I] [DecidableEq I] {T : ℝ}
    (β : ControlMap I T) (p : Set.Icc (0 : ℝ) T × ℝ) {i j : I} (hji : j ≠ i) :
    postJumpKernel β p i j = β p i j / exitRate β p i :=
  ite_eq_left_iff.mpr fun h ↦ absurd hji h

/-- Nonnegativity of `postJumpKernel` for admissible controls. -/
theorem postJumpKernel_nonneg {I : Type*} [Fintype I] [DecidableEq I] {T : ℝ}
    {β : ControlMap I T} (hβ : β ∈ admissibleControlSet I T)
    (p : Set.Icc (0 : ℝ) T × ℝ) (i j : I) :
    0 ≤ postJumpKernel β p i j := by
  rw [postJumpKernel_def]
  split_ifs
  · exact div_nonneg (controlMap_nonneg hβ p i j) (exitRate_nonneg hβ p i)
  · exact le_rfl

/-- Upper bound `postJumpKernel β p i j ≤ 1` for admissible controls. -/
theorem postJumpKernel_le_one {I : Type*} [Fintype I] [DecidableEq I] {T : ℝ}
    {β : ControlMap I T} (hβ : β ∈ admissibleControlSet I T)
    (p : Set.Icc (0 : ℝ) T × ℝ) (i j : I) :
    postJumpKernel β p i j ≤ 1 := by
  rw [postJumpKernel_def]
  split_ifs with hji
  · have hpos_or_zero := eq_or_lt_of_le (exitRate_nonneg hβ p i)
    rcases hpos_or_zero with h0 | hpos
    · simp [← h0]
    · rw [div_le_one hpos, exitRate_def]
      exact Finset.single_le_sum (fun k _ ↦ controlMap_nonneg hβ p i k)
        (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩)
  · exact zero_le_one

/-- Row-sum normalization `∑ j, K^β(t, i, θ, j) = 1` whenever the exit rate is strictly positive. -/
theorem sum_postJumpKernel_eq_one {I : Type*} [Fintype I] [DecidableEq I] {T : ℝ}
    (β : ControlMap I T) (p : Set.Icc (0 : ℝ) T × ℝ) (i : I)
    (hpos : 0 < exitRate β p i) :
    ∑ j : I, postJumpKernel β p i j = 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), postJumpKernel_diag, zero_add]
  have hsum : ∑ j ∈ Finset.univ.erase i, postJumpKernel β p i j =
      (∑ j ∈ Finset.univ.erase i, β p i j) / exitRate β p i := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact postJumpKernel_of_ne β p (Finset.mem_erase.1 hj).1
  rw [hsum, ← exitRate_def, div_self hpos.ne']

end JumpKernels

/-! ### 3. Controlled PDMP Weak Kolmogorov Forward Equation & Flow Witness -/

section WeakKolmogorov

/-- Weak Kolmogorov forward (continuity) characterization of a controlled PDMP law path
`m : FlowLawPath I T` with initial distribution `m₀ : WassersteinState I`, drift `b`, total jump
intensity `β`, and state confinement interval `[θ₀, θ₁]` (`(A1)`, L156–176, L227, L249). -/
@[expose] def IsControlledPDMPLaw {I : Type*} [Fintype I] [DecidableEq I]
    (b : ℝ → I → ℝ → ℝ) (T θ₀ θ₁ : ℝ) (m₀ : WassersteinState I)
    (β : ControlMap I T) (m : FlowLawPath I T) : Prop :=
  ∃ hT : 0 < T,
    m ⟨0, left_mem_Icc.mpr hT.le⟩ = m₀ ∧
    (∀ t : Set.Icc (0 : ℝ) T,
      ∀ᵐ x ∂((m t : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
        MeasureTheory.Measure (DiscreteIdx I × ℝ)), x.2 ∈ Set.Icc θ₀ θ₁) ∧
    ∀ (ψ : ℝ → I → ℝ → ℝ), IsSmoothSpaceTimeTest T ψ →
      ∀ t : Set.Icc (0 : ℝ) T,
        (∫ x, ψ t.1 ((equivDiscreteIdx I).symm x.1) x.2
            ∂((m t : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
              MeasureTheory.Measure (DiscreteIdx I × ℝ))) -
          (∫ x, ψ 0 ((equivDiscreteIdx I).symm x.1) x.2
            ∂((m₀ : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
              MeasureTheory.Measure (DiscreteIdx I × ℝ))) =
          ∫ s in Set.Icc (0 : ℝ) t.1,
            ∫ x, pdmpGenerator b β s ((equivDiscreteIdx I).symm x.1) x.2 ψ
              ∂((m (Set.projIcc 0 T hT.le s) :
                MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
                MeasureTheory.Measure (DiscreteIdx I × ℝ))

/-- Defining formula for `IsControlledPDMPLaw`. -/
theorem isControlledPDMPLaw_def {I : Type*} [Fintype I] [DecidableEq I]
    (b : ℝ → I → ℝ → ℝ) (T θ₀ θ₁ : ℝ) (m₀ : WassersteinState I)
    (β : ControlMap I T) (m : FlowLawPath I T) :
    IsControlledPDMPLaw b T θ₀ θ₁ m₀ β m =
      ∃ hT : 0 < T,
        m ⟨0, left_mem_Icc.mpr hT.le⟩ = m₀ ∧
        (∀ t : Set.Icc (0 : ℝ) T,
          ∀ᵐ x ∂((m t : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
            MeasureTheory.Measure (DiscreteIdx I × ℝ)), x.2 ∈ Set.Icc θ₀ θ₁) ∧
        ∀ (ψ : ℝ → I → ℝ → ℝ), IsSmoothSpaceTimeTest T ψ →
          ∀ t : Set.Icc (0 : ℝ) T,
            (∫ x, ψ t.1 ((equivDiscreteIdx I).symm x.1) x.2
                ∂((m t : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
                  MeasureTheory.Measure (DiscreteIdx I × ℝ))) -
              (∫ x, ψ 0 ((equivDiscreteIdx I).symm x.1) x.2
                ∂((m₀ : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
                  MeasureTheory.Measure (DiscreteIdx I × ℝ))) =
              ∫ s in Set.Icc (0 : ℝ) t.1,
                ∫ x, pdmpGenerator b β s ((equivDiscreteIdx I).symm x.1) x.2 ψ
                  ∂((m (Set.projIcc 0 T hT.le s) :
                    MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
                    MeasureTheory.Measure (DiscreteIdx I × ℝ)) := rfl

namespace IsControlledPDMPLaw

variable {I : Type*} [Fintype I] [DecidableEq I]
  {b : ℝ → I → ℝ → ℝ} {T θ₀ θ₁ : ℝ} {m₀ : WassersteinState I}
  {β : ControlMap I T} {m : FlowLawPath I T}

/-- Positivity of the time horizon `T`. -/
theorem pos_T (hm : IsControlledPDMPLaw b T θ₀ θ₁ m₀ β m) : 0 < T := hm.choose

/-- Initial law condition `m(0) = m₀`. -/
theorem init_eq (hm : IsControlledPDMPLaw b T θ₀ θ₁ m₀ β m) :
    m ⟨0, left_mem_Icc.mpr hm.pos_T.le⟩ = m₀ := hm.choose_spec.1

/-- Almost-sure state confinement `(A1)` inside `[θ₀, θ₁]` at every `t ∈ [0, T]`. -/
theorem ae_mem_Icc (hm : IsControlledPDMPLaw b T θ₀ θ₁ m₀ β m) (t : Set.Icc (0 : ℝ) T) :
    ∀ᵐ x ∂((m t : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
      MeasureTheory.Measure (DiscreteIdx I × ℝ)), x.2 ∈ Set.Icc θ₀ θ₁ :=
  hm.choose_spec.2.1 t

/-- Weak Kolmogorov forward identity against any `C¹` space-time test function `ψ`. -/
theorem weak_kolmogorov (hm : IsControlledPDMPLaw b T θ₀ θ₁ m₀ β m)
    {ψ : ℝ → I → ℝ → ℝ} (hψ : IsSmoothSpaceTimeTest T ψ) (t : Set.Icc (0 : ℝ) T) :
    (∫ x, ψ t.1 ((equivDiscreteIdx I).symm x.1) x.2
        ∂((m t : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
          MeasureTheory.Measure (DiscreteIdx I × ℝ))) -
      (∫ x, ψ 0 ((equivDiscreteIdx I).symm x.1) x.2
        ∂((m₀ : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
          MeasureTheory.Measure (DiscreteIdx I × ℝ))) =
      ∫ s in Set.Icc (0 : ℝ) t.1,
        ∫ x, pdmpGenerator b β s ((equivDiscreteIdx I).symm x.1) x.2 ψ
          ∂((m (Set.projIcc 0 T hm.pos_T.le s) :
            MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
            MeasureTheory.Measure (DiscreteIdx I × ℝ)) :=
  hm.choose_spec.2.2 ψ hψ t

end IsControlledPDMPLaw

private lemma continuousOn_prod_discrete {I : Type*} {S : Set ℝ}
    {F : DiscreteIdx I → ℝ × ℝ → ℝ}
    (hF : ∀ d : DiscreteIdx I, ContinuousOn (F d) (S ×ˢ Set.univ)) :
    ContinuousOn (fun p : ℝ × (DiscreteIdx I × ℝ) ↦ F p.2.1 (p.1, p.2.2))
      (S ×ˢ Set.univ) := by
  rintro ⟨t, d, θ⟩ ⟨ht, _⟩
  have hnhds : S ×ˢ ({d} ×ˢ (Set.univ : Set ℝ)) ∈ 𝓝[S ×ˢ Set.univ] (t, d, θ) := by
    rw [nhdsWithin_prod_eq]
    refine Filter.prod_mem_prod self_mem_nhdsWithin ?_
    rw [nhdsWithin_univ, nhds_prod_eq]
    exact Filter.prod_mem_prod ((isOpen_discrete _).mem_nhds rfl) Filter.univ_mem
  have hmap : ContinuousOn (fun q : ℝ × (DiscreteIdx I × ℝ) ↦ (q.1, q.2.2))
      (S ×ˢ ({d} ×ˢ (Set.univ : Set ℝ))) :=
    continuous_fst.continuousOn.prodMk (continuous_snd.comp continuous_snd).continuousOn
  have hres : ContinuousOn (fun q : ℝ × (DiscreteIdx I × ℝ) ↦ F q.2.1 (q.1, q.2.2))
      (S ×ˢ ({d} ×ˢ (Set.univ : Set ℝ))) := by
    refine ((hF d).comp hmap fun q hq ↦ ⟨hq.1, Set.mem_univ _⟩).congr fun q hq ↦ ?_
    have hd : q.2.1 = d := hq.2.1
    simp [hd]
  exact (hres.continuousWithinAt ⟨ht, rfl, Set.mem_univ _⟩).mono_of_mem_nhdsWithin hnhds

private lemma continuous_discrete_prod {I : Type*} {F : DiscreteIdx I → ℝ → ℝ}
    (hF : ∀ d : DiscreteIdx I, Continuous (F d)) :
    Continuous (fun x : DiscreteIdx I × ℝ ↦ F x.1 x.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨d, θ⟩
  have hnhds : ({d} ×ˢ (Set.univ : Set ℝ)) ∈ 𝓝 (d, θ) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod ((isOpen_discrete _).mem_nhds rfl) Filter.univ_mem
  have hres : ContinuousOn (fun z : DiscreteIdx I × ℝ ↦ F z.1 z.2)
      ({d} ×ˢ (Set.univ : Set ℝ)) := by
    refine ((hF d).comp continuous_snd).continuousOn.congr fun z hz ↦ ?_
    have hd : z.1 = d := hz.1
    simp [hd]
  exact hres.continuousAt hnhds

private def charFlowStateMap {I : Type*} (b : ℝ → I → ℝ → ℝ) (T : ℝ)
    (t : Set.Icc (0 : ℝ) T) (x : DiscreteIdx I × ℝ) : DiscreteIdx I × ℝ :=
  (x.1, charFlow b T ((equivDiscreteIdx I).symm x.1) 0 x.2 t.1)

private lemma continuous_charFlowStateMap {I : Type*} {b : ℝ → I → ℝ → ℝ} {T K_b : ℝ}
    (hb : IsDriftField b T K_b) (t : Set.Icc (0 : ℝ) T) :
    Continuous (charFlowStateMap b T t) := by
  have hT : 0 ≤ T := t.2.1.trans t.2.2
  refine continuous_fst.prodMk
    (continuous_discrete_prod
      (F := fun d θ ↦ charFlow b T ((equivDiscreteIdx I).symm d) 0 θ t.1) fun d ↦ ?_)
  let i : I := (equivDiscreteIdx I).symm d
  exact (continuousOn_charFlow_triple hb i).comp_continuous
    (f := fun θ : ℝ ↦ (((0 : ℝ), t.1), θ))
    ((continuous_const.prodMk continuous_const).prodMk continuous_id)
    fun θ ↦ ⟨⟨left_mem_Icc.mpr hT, t.2⟩, Set.mem_univ θ⟩

private lemma measurable_charFlowStateMap {I : Type*} {b : ℝ → I → ℝ → ℝ} {T K_b : ℝ}
    (hb : IsDriftField b T K_b) (t : Set.Icc (0 : ℝ) T) :
    Measurable (charFlowStateMap b T t) :=
  (continuous_charFlowStateMap hb t).measurable

private lemma measurable_edist_state (I : Type*) [Countable I] [DecidableEq I] :
    Measurable (fun z : (DiscreteIdx I × ℝ) × (DiscreteIdx I × ℝ) ↦ edist z.1 z.2) :=
  continuous_edist.measurable

private lemma deterministicFlow_exists {I : Type*} [Finite I] [DecidableEq I]
    {b : ℝ → I → ℝ → ℝ} {T K_b θ₀ θ₁ : ℝ} (hb : IsDriftField b T K_b) (hT : 0 < T)
    (hbdry : ∀ i : I, ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ b t i θ₀ ∧ b t i θ₁ ≤ 0)
    (m₀ : WassersteinState I)
    (hm₀ : ∀ᵐ x ∂((m₀ : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
      MeasureTheory.Measure (DiscreteIdx I × ℝ)), x.2 ∈ Set.Icc θ₀ θ₁) :
    ∃ m : FlowLawPath I T, ∀ t : Set.Icc (0 : ℝ) T,
      ((m t : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
        MeasureTheory.Measure (DiscreteIdx I × ℝ)) =
        ((m₀ : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
          MeasureTheory.Measure (DiscreteIdx I × ℝ)).map (charFlowStateMap b T t) := by
  have := Fintype.ofFinite I
  let μ₀ : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ) := m₀
  let m₀Meas : MeasureTheory.Measure (DiscreteIdx I × ℝ) := μ₀
  have hae : ∀ t : Set.Icc (0 : ℝ) T,
      ∀ᵐ y ∂((μ₀.map (charFlowStateMap b T t) :
        MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
        MeasureTheory.Measure (DiscreteIdx I × ℝ)), y.2 ∈ Set.Icc θ₀ θ₁ := by
    intro t
    rw [μ₀.toMeasure_map,
      ae_map_iff (measurable_charFlowStateMap hb t).aemeasurable
        (measurable_snd (measurableSet_Icc (a := θ₀) (b := θ₁)))]
    filter_upwards [hm₀] with x hx
    exact charFlow_mem_Icc hb ((equivDiscreteIdx I).symm x.1)
      (hbdry ((equivDiscreteIdx I).symm x.1)) (left_mem_Icc.mpr hT.le) t.2 t.2.1 hx
  let pathFn : Set.Icc (0 : ℝ) T → WassersteinState I := fun t ↦
    wassersteinStateOfAeMemIcc (μ₀.map (charFlowStateMap b T t)) (hae t)
  have hM_exists : ∃ M : ℝ, 0 ≤ M ∧ ∀ (i : I), ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ θ ∈ Set.Icc θ₀ θ₁, |b s i θ| ≤ M := by
    have hcomp : IsCompact (Set.Icc (0 : ℝ) T ×ˢ Set.Icc θ₀ θ₁) :=
      isCompact_Icc.prod isCompact_Icc
    have hbound_i : ∀ i : I, ∃ M_i : ℝ, 0 ≤ M_i ∧
        ∀ p ∈ Set.Icc (0 : ℝ) T ×ˢ Set.Icc θ₀ θ₁, |b p.1 i p.2| ≤ M_i := by
      intro i
      obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn
        ((hb.continuousOn i).mono (Set.prod_mono_right (Set.subset_univ _)))
      refine ⟨max M₀ 0, le_max_right _ _, fun p hp ↦ ?_⟩
      simpa only [Real.norm_eq_abs] using (hM₀ p hp).trans (le_max_left _ _)
    choose M_i hM_nn hM_le using hbound_i
    refine ⟨∑ i : I, M_i i, Finset.sum_nonneg fun i _ ↦ hM_nn i, fun i s hs θ hθ ↦ ?_⟩
    exact (hM_le i (s, θ) ⟨hs, hθ⟩).trans
      (Finset.single_le_sum (fun j _ ↦ hM_nn j) (Finset.mem_univ i))
  obtain ⟨M, hM_nn, hM_le⟩ := hM_exists
  have hpath_lip : LipschitzWith ⟨M, hM_nn⟩ pathFn := by
    refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
    change dist (pathFn t₁) (pathFn t₂) ≤ M * dist t₁ t₂
    let f₁ := charFlowStateMap b T t₁
    let f₂ := charFlowStateMap b T t₂
    have hf₁ : Measurable f₁ := measurable_charFlowStateMap hb t₁
    have hf₂ : Measurable f₂ := measurable_charFlowStateMap hb t₂
    let π : MeasureTheory.Measure ((DiscreteIdx I × ℝ) × (DiscreteIdx I × ℝ)) :=
      m₀Meas.map (fun x ↦ (f₁ x, f₂ x))
    have hcoup : TauCeti.IsCoupling π (m₀Meas.map f₁) (m₀Meas.map f₂) :=
      ⟨MeasureTheory.Measure.map_map measurable_fst (hf₁.prodMk hf₂),
       MeasureTheory.Measure.map_map measurable_snd (hf₁.prodMk hf₂)⟩
    have hcoe₁ : ((pathFn t₁ : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
        MeasureTheory.Measure (DiscreteIdx I × ℝ)) = m₀Meas.map f₁ := by
      dsimp only [pathFn]
      rw [coe_wassersteinStateOfAeMemIcc]
      exact μ₀.toMeasure_map
    have hcoe₂ : ((pathFn t₂ : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
        MeasureTheory.Measure (DiscreteIdx I × ℝ)) = m₀Meas.map f₂ := by
      dsimp only [pathFn]
      rw [coe_wassersteinStateOfAeMemIcc]
      exact μ₀.toMeasure_map
    have hwed : TauCeti.wassersteinEDist 1 (m₀Meas.map f₁) (m₀Meas.map f₂) ≤
        ENNReal.ofReal (M * dist t₁ t₂) := by
      have h1 := TauCeti.wassersteinEDist_rpow_le_lintegral (measurable_edist_state I)
        one_ne_zero ENNReal.one_ne_top hcoup
      simp only [ENNReal.toReal_one, ENNReal.rpow_one] at h1
      refine h1.trans ?_
      rw [lintegral_map (measurable_edist_state I) (hf₁.prodMk hf₂)]
      calc ∫⁻ x, edist (f₁ x) (f₂ x) ∂m₀Meas
          ≤ ∫⁻ _x, ENNReal.ofReal (M * dist t₁ t₂) ∂m₀Meas := by
            refine lintegral_mono_ae ?_
            filter_upwards [hm₀] with x hx
            let i : I := (equivDiscreteIdx I).symm x.1
            have heq_edist : edist (f₁ x) (f₂ x) =
                ENNReal.ofReal |charFlow b T i 0 x.2 t₁.1 - charFlow b T i 0 x.2 t₂.1| := by
              rw [Prod.edist_eq, max_eq_right]
              · simp [f₁, f₂, charFlowStateMap, i, edist_dist, Real.dist_eq]
              · simp [f₁, f₂, charFlowStateMap]
            rw [heq_edist]
            refine ENNReal.ofReal_le_ofReal ?_
            have hint_b : IntervalIntegrable (fun s ↦ b s i (charFlow b T i 0 x.2 s))
                MeasureTheory.volume 0 T :=
              ((hb.continuousOn i).comp
                (continuousOn_id.prodMk (continuousOn_charFlow hb i
                  (left_mem_Icc.mpr hT.le) x.2))
                (fun s hs ↦ ⟨hs, Set.mem_univ _⟩)).intervalIntegrable_of_Icc hT.le
            have hu1 : Set.uIcc 0 t₁.1 ⊆ Set.uIcc 0 T := by
              rw [Set.uIcc_of_le hT.le]
              exact Set.uIcc_subset_Icc (left_mem_Icc.mpr hT.le) t₁.2
            have hu2 : Set.uIcc 0 t₂.1 ⊆ Set.uIcc 0 T := by
              rw [Set.uIcc_of_le hT.le]
              exact Set.uIcc_subset_Icc (left_mem_Icc.mpr hT.le) t₂.2
            rw [charFlow_eq_integral hb i (left_mem_Icc.mpr hT.le) t₁.2 x.2,
              charFlow_eq_integral hb i (left_mem_Icc.mpr hT.le) t₂.2 x.2,
              add_sub_add_left_eq_sub,
              intervalIntegral.integral_interval_sub_left
                (hint_b.mono_set hu1) (hint_b.mono_set hu2)]
            have hint := intervalIntegral.norm_integral_le_of_norm_le_const
              (f := fun s ↦ b s i (charFlow b T i 0 x.2 s)) (a := t₂.1) (b := t₁.1) (C := M)
              fun s hs ↦ by
                have hsIcc : s ∈ Set.Icc (0 : ℝ) T :=
                  Set.uIcc_subset_Icc t₂.2 t₁.2 (Set.uIoc_subset_uIcc hs)
                have hfl : charFlow b T i 0 x.2 s ∈ Set.Icc θ₀ θ₁ :=
                  charFlow_mem_Icc hb i (hbdry i) (left_mem_Icc.mpr hT.le) hsIcc hsIcc.1 hx
                simpa only [Real.norm_eq_abs] using hM_le i s hsIcc _ hfl
            simpa only [Real.norm_eq_abs, Subtype.dist_eq, Real.dist_eq] using hint
        _ = ENNReal.ofReal (M * dist t₁ t₂) := by simp [m₀Meas]
    calc dist (pathFn t₁) (pathFn t₂)
        = (TauCeti.wassersteinEDist 1 (m₀Meas.map f₁) (m₀Meas.map f₂)).toReal := by
          rw [TauCeti.WassersteinSpace.dist_def (pathFn t₁) (pathFn t₂), hcoe₁, hcoe₂]
      _ ≤ (ENNReal.ofReal (M * dist t₁ t₂)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hwed
      _ = M * dist t₁ t₂ := ENNReal.toReal_ofReal (mul_nonneg hM_nn dist_nonneg)
  refine ⟨⟨pathFn, hpath_lip.continuous⟩, fun t ↦ ?_⟩
  change ((wassersteinStateOfAeMemIcc (μ₀.map (charFlowStateMap b T t)) (hae t) :
      MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
    MeasureTheory.Measure (DiscreteIdx I × ℝ)) = _
  rw [coe_wassersteinStateOfAeMemIcc]
  exact μ₀.toMeasure_map

/-- Concrete deterministic flow path in `FlowLawPath I T` pushing `m₀` forward along
`charFlow b T` when `b` is a drift field pointing inward at `[θ₀, θ₁]` and `m₀` is supported
inside `[θ₀, θ₁]` (`β = 0`). -/
noncomputable def deterministicFlowLawPath {I : Type*} [Fintype I] [DecidableEq I]
    (b : ℝ → I → ℝ → ℝ) (T θ₀ θ₁ : ℝ) (m₀ : WassersteinState I) : FlowLawPath I T := by
  classical
  exact dite (∃ K_b, IsDriftField b T K_b ∧ 0 < T ∧
      (∀ i : I, ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ b t i θ₀ ∧ b t i θ₁ ≤ 0) ∧
      ∀ᵐ x ∂((m₀ : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
        MeasureTheory.Measure (DiscreteIdx I × ℝ)), x.2 ∈ Set.Icc θ₀ θ₁)
    (fun h ↦ (deterministicFlow_exists h.choose_spec.1 h.choose_spec.2.1
      h.choose_spec.2.2.1 m₀ h.choose_spec.2.2.2).choose)
    (fun _ ↦ ContinuousMap.const _ m₀)

/-- Pushforward characterization of `deterministicFlowLawPath` under inward-pointing drift. -/
theorem deterministicFlowLawPath_coe_eq {I : Type*} [Fintype I] [DecidableEq I]
    {b : ℝ → I → ℝ → ℝ} {T K_b θ₀ θ₁ : ℝ} (hb : IsDriftField b T K_b) (hT : 0 < T)
    (hbdry : ∀ i : I, ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ b t i θ₀ ∧ b t i θ₁ ≤ 0)
    (m₀ : WassersteinState I)
    (hm₀ : ∀ᵐ x ∂((m₀ : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
      MeasureTheory.Measure (DiscreteIdx I × ℝ)), x.2 ∈ Set.Icc θ₀ θ₁)
    (t : Set.Icc (0 : ℝ) T) :
    ((deterministicFlowLawPath b T θ₀ θ₁ m₀ t :
        MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
      MeasureTheory.Measure (DiscreteIdx I × ℝ)) =
      ((m₀ : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
        MeasureTheory.Measure (DiscreteIdx I × ℝ)).map
        (fun x ↦ (x.1, charFlow b T ((equivDiscreteIdx I).symm x.1) 0 x.2 t.1)) := by
  classical
  have hex : ∃ K, IsDriftField b T K ∧ 0 < T ∧
      (∀ i : I, ∀ s ∈ Set.Icc (0 : ℝ) T, 0 ≤ b s i θ₀ ∧ b s i θ₁ ≤ 0) ∧
      ∀ᵐ x ∂((m₀ : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
        MeasureTheory.Measure (DiscreteIdx I × ℝ)), x.2 ∈ Set.Icc θ₀ θ₁ :=
    ⟨K_b, hb, hT, hbdry, hm₀⟩
  rw [deterministicFlowLawPath, dite_eq_left hex]
  exact (deterministicFlow_exists hex.choose_spec.1 hex.choose_spec.2.1
    hex.choose_spec.2.2.1 m₀ hex.choose_spec.2.2.2).choose_spec t

/-- **Non-vacuity witness for `IsControlledPDMPLaw`**: under zero jump control `β = 0` and an
inward-pointing drift field `b`, the pushforward flow path `deterministicFlowLawPath` satisfies
the weak Kolmogorov forward equation and `(A1)` confinement. -/
theorem isControlledPDMPLaw_zero_deterministicFlowLawPath {I : Type*} [Fintype I] [DecidableEq I]
    {b : ℝ → I → ℝ → ℝ} {T K_b θ₀ θ₁ : ℝ} (hb : IsDriftField b T K_b) (hT : 0 < T)
    (hbdry : ∀ i : I, ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ b t i θ₀ ∧ b t i θ₁ ≤ 0)
    (m₀ : WassersteinState I)
    (hm₀ : ∀ᵐ x ∂((m₀ : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
      MeasureTheory.Measure (DiscreteIdx I × ℝ)), x.2 ∈ Set.Icc θ₀ θ₁) :
    IsControlledPDMPLaw b T θ₀ θ₁ m₀ (0 : ControlMap I T)
      (deterministicFlowLawPath b T θ₀ θ₁ m₀) := by
  let m := deterministicFlowLawPath b T θ₀ θ₁ m₀
  let μ₀ : MeasureTheory.Measure (DiscreteIdx I × ℝ) :=
    (m₀ : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ))
  refine ⟨hT, ?_, ?_, ?_⟩
  · apply TauCeti.WassersteinSpace.ext
    apply MeasureTheory.ProbabilityMeasure.toMeasure_injective
    change ((m ⟨0, left_mem_Icc.mpr hT.le⟩ :
        MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
      MeasureTheory.Measure (DiscreteIdx I × ℝ)) = μ₀
    rw [deterministicFlowLawPath_coe_eq hb hT hbdry m₀ hm₀ ⟨0, left_mem_Icc.mpr hT.le⟩]
    have hid : (fun x : DiscreteIdx I × ℝ ↦
        (x.1, charFlow b T ((equivDiscreteIdx I).symm x.1) 0 x.2 0)) = id := by
      ext x <;> simp [charFlow_init b (left_mem_Icc.mpr hT.le)]
    rw [hid, MeasureTheory.Measure.map_id]
  · intro t
    have hmeas_t : Measurable (fun x : DiscreteIdx I × ℝ ↦
        (x.1, charFlow b T ((equivDiscreteIdx I).symm x.1) 0 x.2 t.1)) :=
      measurable_charFlowStateMap hb t
    rw [deterministicFlowLawPath_coe_eq hb hT hbdry m₀ hm₀ t,
      ae_map_iff hmeas_t.aemeasurable
        (measurable_snd (measurableSet_Icc (a := θ₀) (b := θ₁)))]
    filter_upwards [hm₀] with x hx
    exact charFlow_mem_Icc hb ((equivDiscreteIdx I).symm x.1)
      (hbdry ((equivDiscreteIdx I).symm x.1)) (left_mem_Icc.mpr hT.le) t.2 t.2.1 hx
  · intro ψ hψ t
    let gen : ℝ → DiscreteIdx I × ℝ → ℝ := fun s x ↦
      pdmpGenerator b (0 : ControlMap I T) s ((equivDiscreteIdx I).symm x.1)
        (charFlow b T ((equivDiscreteIdx I).symm x.1) 0 x.2 s) ψ
    have hgen_cont : ContinuousOn (fun p : ℝ × (DiscreteIdx I × ℝ) ↦ gen p.1 p.2)
        (Set.Icc (0 : ℝ) T ×ˢ Set.univ) := by
      refine continuousOn_prod_discrete
        (F := fun d q ↦ gen q.1 (d, q.2)) fun d ↦ ?_
      let i : I := (equivDiscreteIdx I).symm d
      have hflow_i : ContinuousOn (fun p : ℝ × ℝ ↦ charFlow b T i 0 p.2 p.1)
          (Set.Icc (0 : ℝ) T ×ˢ Set.univ) :=
        (continuousOn_charFlow_triple hb i).comp
          ((continuousOn_const.prodMk continuousOn_fst).prodMk continuousOn_snd)
          fun q hq ↦ ⟨⟨left_mem_Icc.mpr hT.le, hq.1⟩, hq.2⟩
      have hmap_i : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, charFlow b T i 0 p.2 p.1))
          (Set.Icc (0 : ℝ) T ×ˢ Set.univ) :=
        continuousOn_fst.prodMk hflow_i
      have hdt_i : ContinuousOn (fun p : ℝ × ℝ ↦
          deriv (fun s ↦ ψ s i (charFlow b T i 0 p.2 p.1)) p.1)
          (Set.Icc (0 : ℝ) T ×ˢ Set.univ) :=
        (hψ.continuous_deriv_fst i).comp_continuousOn hmap_i
      have hdx_i : ContinuousOn (fun p : ℝ × ℝ ↦
          deriv (fun y ↦ ψ p.1 i y) (charFlow b T i 0 p.2 p.1))
          (Set.Icc (0 : ℝ) T ×ˢ Set.univ) :=
        (hψ.continuous_deriv_snd i).comp_continuousOn hmap_i
      have hb_i : ContinuousOn (fun p : ℝ × ℝ ↦
          b p.1 i (charFlow b T i 0 p.2 p.1))
          (Set.Icc (0 : ℝ) T ×ˢ Set.univ) :=
        (hb.continuousOn i).comp hmap_i fun q hq ↦ ⟨hq.1, Set.mem_univ _⟩
      have heq_d : (fun p : ℝ × ℝ ↦ gen p.1 (d, p.2)) = fun p : ℝ × ℝ ↦
          deriv (fun s ↦ ψ s i (charFlow b T i 0 p.2 p.1)) p.1 +
            b p.1 i (charFlow b T i 0 p.2 p.1) *
              deriv (fun y ↦ ψ p.1 i y) (charFlow b T i 0 p.2 p.1) := by
        ext p; simp [gen, pdmpGenerator_zero, i]
      rw [heq_d]
      exact hdt_i.add (hb_i.mul hdx_i)
    -- Boundedness of `gen` on the compact support `[0, T] × (DiscreteIdx I × [θ₀, θ₁])`
    have hcompK : IsCompact (Set.Icc (0 : ℝ) T ×ˢ ((Set.univ : Set (DiscreteIdx I)) ×ˢ
        Set.Icc θ₀ θ₁)) :=
      isCompact_Icc.prod (isCompact_univ.prod isCompact_Icc)
    obtain ⟨C, hC⟩ := hcompK.exists_bound_of_continuousOn
      (hgen_cont.mono (Set.prod_mono_right (Set.subset_univ _)))
    have hgen_meas : AEStronglyMeasurable (fun p : ℝ × (DiscreteIdx I × ℝ) ↦ gen p.1 p.2)
        ((MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) t.1)).prod μ₀) := by
      have hsub : Set.Icc (0 : ℝ) t.1 ⊆ Set.Icc (0 : ℝ) T := Set.Icc_subset_Icc le_rfl t.2.2
      have hcont_sub : ContinuousOn (fun p : ℝ × (DiscreteIdx I × ℝ) ↦ gen p.1 p.2)
          (Set.Icc (0 : ℝ) t.1 ×ˢ Set.univ) :=
        hgen_cont.mono (Set.prod_mono_left hsub)
      have hae : AEStronglyMeasurable (fun p : ℝ × (DiscreteIdx I × ℝ) ↦ gen p.1 p.2)
          (((MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) t.1)).prod μ₀).restrict
            (Set.Icc (0 : ℝ) t.1 ×ˢ Set.univ)) :=
        hcont_sub.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
      have hrest : (((MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) t.1)).prod μ₀).restrict
          (Set.Icc (0 : ℝ) t.1 ×ˢ Set.univ)) =
          (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) t.1)).prod μ₀ := by
        rw [← MeasureTheory.Measure.restrict_univ (μ := μ₀),
          ← MeasureTheory.Measure.prod_restrict,
          MeasureTheory.Measure.restrict_restrict measurableSet_Icc, Set.inter_self,
          MeasureTheory.Measure.restrict_univ]
      rwa [hrest] at hae
    have hprod_int : Integrable (fun p : ℝ × (DiscreteIdx I × ℝ) ↦ gen p.1 p.2)
        ((MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) t.1)).prod μ₀) := by
      refine Integrable.of_bound hgen_meas (max C 0) ?_
      have hae_s : ∀ᵐ s ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) t.1)),
          s ∈ Set.Icc (0 : ℝ) T :=
        (ae_restrict_mem measurableSet_Icc).mono fun _ hs ↦ ⟨hs.1, hs.2.trans t.2.2⟩
      have hprod_s : ∀ᵐ p ∂((MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) t.1)).prod μ₀),
          p ∈ Set.Icc (0 : ℝ) T ×ˢ (Set.univ : Set (DiscreteIdx I × ℝ)) :=
        (MeasureTheory.Measure.ae_prod_mem_iff_ae_ae_mem
          (measurableSet_Icc.prod MeasurableSet.univ)).2
          (hae_s.mono fun _ hs ↦ Eventually.of_forall fun _ ↦ ⟨hs, Set.mem_univ _⟩)
      have hprod_x : ∀ᵐ p ∂((MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) t.1)).prod μ₀),
          p ∈ (Set.univ : Set ℝ) ×ˢ ((Set.univ : Set (DiscreteIdx I)) ×ˢ Set.Icc θ₀ θ₁) :=
        (MeasureTheory.Measure.ae_prod_mem_iff_ae_ae_mem
          (MeasurableSet.univ.prod (MeasurableSet.univ.prod measurableSet_Icc))).2
          (Eventually.of_forall fun _ ↦ hm₀.mono fun _ hx ↦ ⟨Set.mem_univ _, Set.mem_univ _, hx⟩)
      filter_upwards [hprod_s, hprod_x] with p hs hx
      exact (hC p ⟨hs.1, hx.2⟩).trans (le_max_left _ _)
    -- FTC along each characteristic curve
    have hftc : ∀ x : DiscreteIdx I × ℝ,
        ψ t.1 ((equivDiscreteIdx I).symm x.1)
          (charFlow b T ((equivDiscreteIdx I).symm x.1) 0 x.2 t.1) -
          ψ 0 ((equivDiscreteIdx I).symm x.1) x.2 =
          ∫ s in Set.Icc (0 : ℝ) t.1, gen s x := by
      intro x
      let i : I := (equivDiscreteIdx I).symm x.1
      let γ : ℝ → ℝ := charFlow b T i 0 x.2
      have hγ_init : γ 0 = x.2 := charFlow_init b (left_mem_Icc.mpr hT.le) i x.2
      have hsub : Set.Icc (0 : ℝ) t.1 ⊆ Set.Icc (0 : ℝ) T := Set.Icc_subset_Icc le_rfl t.2.2
      have hcont_curve : ContinuousOn (fun s ↦ ψ s i (γ s)) (Set.Icc (0 : ℝ) t.1) :=
        (hψ.continuous i).comp_continuousOn
          (continuousOn_id.prodMk ((continuousOn_charFlow hb i
            (left_mem_Icc.mpr hT.le) x.2).mono hsub))
      have hcont_gen_x : ContinuousOn (fun s ↦ gen s x) (Set.Icc (0 : ℝ) t.1) :=
        (hgen_cont.mono (Set.prod_mono_left hsub)).comp
          (continuousOn_id.prodMk continuousOn_const)
          fun s hs ↦ ⟨hs, Set.mem_univ _⟩
      have hderiv_curve : ∀ s ∈ Set.Ioo (0 : ℝ) t.1,
          HasDerivAt (fun r ↦ ψ r i (γ r)) (gen s x) s := by
        intro s hs
        have hsT : s ∈ Set.Ioo (0 : ℝ) T := ⟨hs.1, hs.2.trans_le t.2.2⟩
        have hγs := hasDerivAt_charFlow hb i (left_mem_Icc.mpr hT.le) hsT x.2
        simpa only [gen, pdmpGenerator_zero, i, γ] using hψ.hasDerivAt_comp i hγs
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le t.2.1]
      have hftc_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.2.1 hcont_curve
        hderiv_curve (hcont_gen_x.intervalIntegrable_of_Icc t.2.1)
      dsimp only [γ, i] at hftc_eq hγ_init
      rw [hftc_eq, hγ_init]
    -- Rewrite LHS via `integral_map`, apply FTC, swap integrals by Fubini, and push forward
    have hψ_cont_x : Continuous (fun x : DiscreteIdx I × ℝ ↦
        ψ t.1 ((equivDiscreteIdx I).symm x.1) x.2) :=
      continuous_discrete_prod fun d ↦
        (hψ.continuous ((equivDiscreteIdx I).symm d)).comp (continuous_const.prodMk continuous_id)
    have hLHS : (∫ y, ψ t.1 ((equivDiscreteIdx I).symm y.1) y.2
        ∂((m t : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
          MeasureTheory.Measure (DiscreteIdx I × ℝ))) -
        (∫ x, ψ 0 ((equivDiscreteIdx I).symm x.1) x.2 ∂μ₀) =
        ∫ x, (∫ s in Set.Icc (0 : ℝ) t.1, gen s x) ∂μ₀ := by
      have hmeas_t : Measurable (fun x : DiscreteIdx I × ℝ ↦
          (x.1, charFlow b T ((equivDiscreteIdx I).symm x.1) 0 x.2 t.1)) :=
        measurable_charFlowStateMap hb t
      rw [deterministicFlowLawPath_coe_eq hb hT hbdry m₀ hm₀ t,
        integral_map hmeas_t.aemeasurable hψ_cont_x.aestronglyMeasurable]
      have hint1 : Integrable (fun x : DiscreteIdx I × ℝ ↦
          ψ t.1 ((equivDiscreteIdx I).symm x.1)
            (charFlow b T ((equivDiscreteIdx I).symm x.1) 0 x.2 t.1)) μ₀ := by
        have hcont1 : Continuous (fun x : DiscreteIdx I × ℝ ↦
            ψ t.1 ((equivDiscreteIdx I).symm x.1)
              (charFlow b T ((equivDiscreteIdx I).symm x.1) 0 x.2 t.1)) :=
          hψ_cont_x.comp (continuous_charFlowStateMap hb t)
        obtain ⟨M₁, hM₁⟩ :=
          (isCompact_univ.prod (isCompact_Icc (a := θ₀) (b := θ₁))).exists_bound_of_continuousOn
            hcont1.continuousOn
        refine Integrable.of_bound hcont1.aestronglyMeasurable (max M₁ 0) ?_
        filter_upwards [hm₀] with x hx
        exact (hM₁ x ⟨Set.mem_univ _, hx⟩).trans (le_max_left _ _)
      have hint0 : Integrable (fun x : DiscreteIdx I × ℝ ↦
          ψ 0 ((equivDiscreteIdx I).symm x.1) x.2) μ₀ := by
        have hcont0 : Continuous (fun x : DiscreteIdx I × ℝ ↦
            ψ 0 ((equivDiscreteIdx I).symm x.1) x.2) :=
          continuous_discrete_prod fun d ↦
            (hψ.continuous ((equivDiscreteIdx I).symm d)).comp
              (continuous_const.prodMk continuous_id)
        obtain ⟨M₀, hM₀⟩ :=
          (isCompact_univ.prod (isCompact_Icc (a := θ₀) (b := θ₁))).exists_bound_of_continuousOn
            hcont0.continuousOn
        refine Integrable.of_bound hcont0.aestronglyMeasurable (max M₀ 0) ?_
        filter_upwards [hm₀] with x hx
        exact (hM₀ x ⟨Set.mem_univ _, hx⟩).trans (le_max_left _ _)
      rw [← integral_sub hint1 hint0]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ hftc x)
    rw [hLHS, ← integral_integral_swap hprod_int]
    refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans t.2.2⟩
    have hproj : Set.projIcc 0 T hT.le s = ⟨s, hsT⟩ := Set.projIcc_of_mem hT.le hsT
    rw [hproj, deterministicFlowLawPath_coe_eq hb hT hbdry m₀ hm₀ ⟨s, hsT⟩]
    have hgen_s_cont : Continuous (fun y : DiscreteIdx I × ℝ ↦
        pdmpGenerator b (0 : ControlMap I T) s ((equivDiscreteIdx I).symm y.1) y.2 ψ) := by
      refine continuous_discrete_prod (F := fun d θ ↦
        pdmpGenerator b (0 : ControlMap I T) s ((equivDiscreteIdx I).symm d) θ ψ) fun d ↦ ?_
      let i := (equivDiscreteIdx I).symm d
      have h1 : Continuous (fun θ : ℝ ↦ deriv (fun r ↦ ψ r i θ) s) :=
        (hψ.continuous_deriv_fst i).comp (continuous_const.prodMk continuous_id)
      have h2 : Continuous (fun θ : ℝ ↦ b s i θ) :=
        (hb.continuousOn i).comp_continuous (continuous_const.prodMk continuous_id)
          fun θ ↦ ⟨hsT, Set.mem_univ θ⟩
      have h3 : Continuous (fun θ : ℝ ↦ deriv (fun x ↦ ψ s i x) θ) :=
        (hψ.continuous_deriv_snd i).comp (continuous_const.prodMk continuous_id)
      have heq_s : (fun θ : ℝ ↦
          pdmpGenerator b (0 : ControlMap I T) s i θ ψ) = fun θ : ℝ ↦
          deriv (fun r ↦ ψ r i θ) s + b s i θ * deriv (fun x ↦ ψ s i x) θ := by
        ext θ; simp [pdmpGenerator_zero]
      rw [heq_s]
      exact h1.add (h2.mul h3)
    have hmeas_s : Measurable (fun x : DiscreteIdx I × ℝ ↦
        (x.1, charFlow b T ((equivDiscreteIdx I).symm x.1) 0 x.2 s)) :=
      measurable_charFlowStateMap hb ⟨s, hsT⟩
    symm
    rw [integral_map hmeas_s.aemeasurable hgen_s_cont.aestronglyMeasurable]

end WeakKolmogorov

end Papers.arxiv_2511_01500.MeanFieldPDMP
