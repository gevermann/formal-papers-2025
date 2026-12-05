module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyao Lyu, Huan Lei, "A stochastic
   branching particle method for solving non-conservative reaction-diffusion equations",
   arXiv:2510.27615 (v3), https://arxiv.org/abs/2510.27615. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Field.Instances
public import Papers.arxiv_2510_27615.ChemotaxisSystems
public import Papers.arxiv_2510_27615.FractionalSobolev

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 3 Error Estimates: Calculus Gronwall Lemma and Projected PDE (`prop:u_u_K`)

Formalizes the Gronwall framework and Section 3 (`equ:projected`, `prop:u_u_K`) of Lyu and Lei
(`arXiv:2510.27615v3`, `main.tex`), proved under standard Lean axioms:

1. **Differential & Integral Gronwall Lemmas (`gronwall_hasDerivAt_Icc`, `gronwall_nonneg_bound`)**:
   Comparison lemmas on `[0, T]` for continuous functions with one-sided upper Dini/derivative
   bounds `η'(t) ≤ A η(t) + g(t)`.
2. **Projected PDE (`projectedADRRhs`, `IsProjectedADRSolution`, Eq. (20))**: Spatial operator
   `∇ · (a(𝒫_K u_K) u_K) + D Δu_K + r(𝒫_K u_K) u_K` and classical periodic solution predicate.
3. **Proposition 3 (`prop:u_u_K`)**: Spatial energy bound (`prop32_spatial_energy_bound`),
   time-derivative identity (`hasDerivAt_half_l2_err_sq`), explicit `(m, K, u, u_K)`-independent
   Gronwall prefactor (`prop32GronwallConst`), and $L^2(\mathbb{T}^d)$ error estimates
   (`prop_u_u_K`, `prop_u_u_K_uniform`) between the continuum scalar ADR solution $u$ and the
   Fourier-projected PDE solution $u_K$, together with an explicit counterexample
   (`prop_u_u_K_requires_linfty_bound`) showing that $C_T$ must depend on $\|u\|_{L^\infty}$.

## Main declarations

* `Papers.«arxiv-2510.27615».gronwall_hasDerivAt_Icc`,
  `Papers.«arxiv-2510.27615».gronwall_nonneg_bound`: Gronwall inequalities on `[0, T]`.
* `Papers.«arxiv-2510.27615».projectedADRRhs`,
  `Papers.«arxiv-2510.27615».IsProjectedADRSolution`: Fourier-projected PDE (Eq. (20)).
* `Papers.«arxiv-2510.27615».prop32GronwallConst`,
  `Papers.«arxiv-2510.27615».prop32GronwallConst_pos`: explicit uniform Gronwall prefactor.
* `Papers.«arxiv-2510.27615».prop32_spatial_energy_bound`,
  `Papers.«arxiv-2510.27615».prop_u_u_K`, `Papers.«arxiv-2510.27615».prop_u_u_K_uniform`:
  Proposition 3 (`prop:u_u_K`) and its `(m, K, u, u_K)`-uniform form.
* `Papers.«arxiv-2510.27615».prop_u_u_K_requires_linfty_bound`: sharpness counterexample showing
  necessity of the $\|u\|_{L^\infty}$ bound in Proposition 3.

## Source correspondence & formalization notes

* Section 3 (`equ:projected` Eq. (20) and `prop:u_u_K` Proposition 3 in `arXiv:2510.27615v3`,
  `main.tex`).
* See `Papers/arxiv-2510.27615/README.md` (`## Formalization Notes` Item 3) for the dependence
  of the Proposition 3 Gronwall constant $C_T$ on $\|u\|_{L^\infty}$
  (`prop_u_u_K_requires_linfty_bound`).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Metric ProbabilityTheory Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2510_27615

/-! ### 1. Calculus Gronwall Lemmas and Periodic $L^2$ Helpers -/

section GronwallAndL2Helpers

private theorem int_cont_torus {d : ℕ} {g : Torus2Pi d → ℝ} (hg : Continuous g) :
    Integrable g (torusMeasure d) :=
  hg.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Continuous functions on the compact torus belong to `L^2(torusMeasure d)`. -/
theorem memLp_two_cont_torus {d : ℕ} {g : Torus2Pi d → ℝ} (hg : Continuous g) :
    MemLp g 2 (torusMeasure d) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable C
    (Eventually.of_forall fun x ↦ hC x (Set.mem_univ x))

/-- `H^σ` norm bound (`σ ≤ 0`) for continuous periodic functions in terms of their `L^2` norm. -/
theorem norm_l2ToFracSobolev_of_nonpos_cont_le {d : ℕ} {σ : ℝ} (hσ : σ ≤ 0)
    {g : Torus2Pi d → ℝ} (hg : Continuous g) :
    ‖l2ToFracSobolev_of_nonpos hσ (memLp_two_cont_torus hg)‖ ≤
      Real.sqrt (∫ x : Torus2Pi d, (g x) ^ 2 ∂torusMeasure d) := by
  have h1 := norm_l2ToFracSobolev_of_nonpos_le hσ (memLp_two_cont_torus hg)
  have hsq : ‖l2ToFracSobolev (memLp_two_cont_torus hg)‖ ^ 2 =
      (Real.sqrt (∫ x : Torus2Pi d, (g x) ^ 2 ∂torusMeasure d)) ^ 2 := by
    rw [norm_l2ToFracSobolev_sq, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  have h2 : ‖l2ToFracSobolev (memLp_two_cont_torus hg)‖ =
      Real.sqrt (∫ x : Torus2Pi d, (g x) ^ 2 ∂torusMeasure d) :=
    (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1 hsq
  rwa [h2] at h1

private theorem young_ab_le {a b ε : ℝ} (hε : 0 < ε) :
    a * b ≤ (ε / 2) * a ^ 2 + (1 / (2 * ε)) * b ^ 2 := by
  have hsq : 0 ≤ (ε * a - b) ^ 2 := sq_nonneg _
  have h1 : 2 * ε * (a * b) ≤ ε ^ 2 * a ^ 2 + b ^ 2 := by nlinarith
  have h2 : (2 * ε) * (a * b) ≤ (2 * ε) * ((ε / 2) * a ^ 2 + (1 / (2 * ε)) * b ^ 2) := by
    have hrhs : (2 * ε) * ((ε / 2) * a ^ 2 + (1 / (2 * ε)) * b ^ 2) = ε ^ 2 * a ^ 2 + b ^ 2 := by
      field_simp [hε.ne']
    linarith
  exact le_of_mul_le_mul_left h2 (by positivity)

private theorem integral_mul_le_sqrt_mul_sqrt {d : ℕ} {f g : Torus2Pi d → ℝ}
    (hf : MemLp f 2 (torusMeasure d)) (hg : MemLp g 2 (torusMeasure d)) :
    |∫ x : Torus2Pi d, f x * g x ∂torusMeasure d| ≤
      Real.sqrt (∫ x : Torus2Pi d, f x ^ 2 ∂torusMeasure d) *
        Real.sqrt (∫ x : Torus2Pi d, g x ^ 2 ∂torusMeasure d) := by
  have hfg : Integrable (fun x ↦ f x * g x) (torusMeasure d) := hf.integrable_mul hg
  have hf2 : Integrable (fun x ↦ f x ^ 2) (torusMeasure d) := hf.integrable_sq
  have hg2 : Integrable (fun x ↦ g x ^ 2) (torusMeasure d) := hg.integrable_sq
  have hA : 0 ≤ ∫ x : Torus2Pi d, f x ^ 2 ∂torusMeasure d :=
    integral_nonneg fun x ↦ sq_nonneg (f x)
  have hB : 0 ≤ ∫ x : Torus2Pi d, g x ^ 2 ∂torusMeasure d :=
    integral_nonneg fun x ↦ sq_nonneg (g x)
  have hquad (t : ℝ) : 0 ≤ ∫ x : Torus2Pi d, (t * f x + g x) ^ 2 ∂torusMeasure d :=
    integral_nonneg fun x ↦ sq_nonneg _
  have hexp (t : ℝ) :
      ∫ x : Torus2Pi d, (t * f x + g x) ^ 2 ∂torusMeasure d =
        t ^ 2 * (∫ x : Torus2Pi d, f x ^ 2 ∂torusMeasure d) +
          2 * t * (∫ x : Torus2Pi d, f x * g x ∂torusMeasure d) +
          (∫ x : Torus2Pi d, g x ^ 2 ∂torusMeasure d) := by
    have hpt : (fun x : Torus2Pi d ↦ (t * f x + g x) ^ 2) =
        fun x ↦ (t ^ 2 * f x ^ 2 + 2 * t * (f x * g x)) + g x ^ 2 := by ext x; ring
    have h1 := integral_add (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t))
    have h2 := integral_add ((hf2.const_mul (t ^ 2)).add (hfg.const_mul (2 * t))) hg2
    change ∫ x : Torus2Pi d, (t ^ 2 * f x ^ 2 + 2 * t * (f x * g x)) ∂torusMeasure d =
      (∫ x : Torus2Pi d, t ^ 2 * f x ^ 2 ∂torusMeasure d) +
        ∫ x : Torus2Pi d, 2 * t * (f x * g x) ∂torusMeasure d at h1
    change ∫ x : Torus2Pi d, ((t ^ 2 * f x ^ 2 + 2 * t * (f x * g x)) + g x ^ 2) ∂torusMeasure d =
      (∫ x : Torus2Pi d, (t ^ 2 * f x ^ 2 + 2 * t * (f x * g x)) ∂torusMeasure d) +
        ∫ x : Torus2Pi d, g x ^ 2 ∂torusMeasure d at h2
    rw [hpt, h2, h1, integral_const_mul, integral_const_mul]
  let A := ∫ x : Torus2Pi d, f x ^ 2 ∂torusMeasure d
  let B := ∫ x : Torus2Pi d, g x ^ 2 ∂torusMeasure d
  let C := ∫ x : Torus2Pi d, f x * g x ∂torusMeasure d
  have hdisc : C ^ 2 ≤ A * B := by
    by_cases hA0 : A = 0
    · have h0 : ∀ t : ℝ, 0 ≤ 2 * t * C + B := fun t ↦ by
        have ht := hquad t; rw [hexp] at ht
        change 0 ≤ t ^ 2 * A + 2 * t * C + B at ht
        rw [hA0] at ht; linarith
      have hC0 : C = 0 := by
        by_contra hne
        have ht := h0 (-(B + 1) / (2 * C))
        have hc : 2 * (-(B + 1) / (2 * C)) * C + B = -1 := by
          field_simp [hne]; ring
        linarith
      rw [hC0, hA0]; ring_nf; exact le_rfl
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have ht := hquad (-C / A)
      rw [hexp] at ht
      change 0 ≤ (-C / A) ^ 2 * A + 2 * (-C / A) * C + B at ht
      have hcalc : (-C / A) ^ 2 * A + 2 * (-C / A) * C + B = (A * B - C ^ 2) / A := by
        field_simp [hA0]; ring
      rw [hcalc, le_div_iff₀ hApos] at ht
      linarith
  have hsq : |C| ^ 2 ≤ (Real.sqrt A * Real.sqrt B) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]
    exact hdisc
  have hsq' : |C| * |C| ≤ (Real.sqrt A * Real.sqrt B) * (Real.sqrt A * Real.sqrt B) := by
    simpa only [sq] using hsq
  change |C| ≤ Real.sqrt A * Real.sqrt B
  by_contra! hlt
  have hlt2 : (Real.sqrt A * Real.sqrt B) * (Real.sqrt A * Real.sqrt B) < |C| * |C| :=
    mul_self_lt_mul_self (by positivity) hlt
  linarith

/-- Differential Gronwall lemma on `[0, T]`: if `η` is continuous on `[0, T]` and differentiable
on `(0, T)` with `η'(t) ≤ A * η(t) + g(t)`, then `η(t) ≤ exp(A * t) * η(0) + ∫ s in 0..t,
exp(A * (t - s)) * g(s)`. -/
theorem gronwall_hasDerivAt_Icc {η g : ℝ → ℝ} {A T : ℝ} (hT : 0 < T)
    (hη_c : ContinuousOn η (Set.Icc 0 T)) (hg_c : ContinuousOn g (Set.Icc 0 T))
    (hη_d : ∀ t ∈ Set.Ioo 0 T, ∃ dη : ℝ, HasDerivAt η dη t ∧ dη ≤ A * η t + g t) :
    ∀ t ∈ Set.Icc 0 T,
      η t ≤ Real.exp (A * t) * η 0 + ∫ s in (0 : ℝ)..t, Real.exp (A * (t - s)) * g s := by
  let h : ℝ → ℝ := fun s ↦ Real.exp (-A * s) * η s -
    ∫ τ in (0 : ℝ)..s, Real.exp (-A * τ) * g τ
  have hg_int : IntervalIntegrable (fun τ ↦ Real.exp (-A * τ) * g τ) volume 0 T :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      hg_c).intervalIntegrable_of_Icc hT.le
  have hh_c : ContinuousOn h (Set.Icc 0 T) := by
    refine ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      hη_c).sub ?_
    exact (intervalIntegral.continuousOn_primitive_interval' hg_int
      (by rw [Set.uIcc_of_le hT.le]; exact ⟨le_rfl, hT.le⟩)).mono
      (by rw [Set.uIcc_of_le hT.le])
  have hh_noninc : ∀ s ∈ Set.Ioo 0 T, ∃ dh : ℝ, HasDerivAt h dh s ∧ dh ≤ 0 := by
    intro s hs
    obtain ⟨dη, hdη, hle⟩ := hη_d s hs
    have hexp0 : HasDerivAt (fun τ ↦ Real.exp (-A * τ)) (Real.exp (-A * s) * (-A * 1)) s :=
      ((hasDerivAt_id s).const_mul (-A)).exp
    have hexp : HasDerivAt (fun τ ↦ Real.exp (-A * τ)) (-A * Real.exp (-A * s)) s := by
      convert hexp0 using 1; ring
    have hprod : HasDerivAt (fun τ ↦ Real.exp (-A * τ) * η τ)
        ((-A * Real.exp (-A * s)) * η s + Real.exp (-A * s) * dη) s :=
      hexp.mul hdη
    have hprim : HasDerivAt (fun τ ↦ ∫ u in (0 : ℝ)..τ, Real.exp (-A * u) * g u)
        (Real.exp (-A * s) * g s) s :=
      intervalIntegral.integral_hasDerivAt_right
        (hg_int.mono_set (by
          rw [Set.uIcc_of_le hs.1.le, Set.uIcc_of_le hT.le]
          exact Set.Icc_subset_Icc_right hs.2.le))
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
            (hg_c.mono Set.Ioo_subset_Icc_self)) s hs)
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.mul
          (hg_c.continuousAt (Icc_mem_nhds hs.1 hs.2))))
    refine ⟨(-A * Real.exp (-A * s)) * η s + Real.exp (-A * s) * dη -
      Real.exp (-A * s) * g s, hprod.sub hprim, ?_⟩
    have hfactor : (-A * Real.exp (-A * s)) * η s + Real.exp (-A * s) * dη -
        Real.exp (-A * s) * g s = Real.exp (-A * s) * (dη - (A * η s + g s)) := by ring
    rw [hfactor]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.2 hle)
  have hh_le_zero : ∀ t ∈ Set.Icc 0 T, h t ≤ h 0 := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact le_rfl
    · have hmono := antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
        (hh_c.mono (Set.Icc_subset_Icc_right ht.2))
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          obtain ⟨dh, hdh, _⟩ := hh_noninc s ⟨hs.1, hs.2.trans_le ht.2⟩
          exact hdh.differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          obtain ⟨dh, hdh, hle⟩ := hh_noninc s ⟨hs.1, hs.2.trans_le ht.2⟩
          rwa [hdh.deriv])
      exact hmono ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩ ht0.le
  intro t ht
  have hht := hh_le_zero t ht
  dsimp [h] at hht
  rw [mul_zero, Real.exp_zero, one_mul, intervalIntegral.integral_same, sub_zero] at hht
  have hmul := mul_le_mul_of_nonneg_left hht (Real.exp_pos (A * t)).le
  have hexp_cancel : Real.exp (A * t) * (Real.exp (-A * t) * η t) = η t := by
    rw [← mul_assoc, ← Real.exp_add, show A * t + -A * t = 0 by ring, Real.exp_zero, one_mul]
  have hint_mul : Real.exp (A * t) * (∫ τ in (0 : ℝ)..t, Real.exp (-A * τ) * g τ) =
      ∫ τ in (0 : ℝ)..t, Real.exp (A * (t - τ)) * g τ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]
    congr 2; ring
  linarith [hexp_cancel, hint_mul]

/-- Simplified exponential Gronwall bound when `0 ≤ A`, `0 ≤ η 0`, and `0 ≤ g s` on `[0, T]`. -/
theorem gronwall_nonneg_bound {η g : ℝ → ℝ} {A T : ℝ} (hT : 0 < T) (hA : 0 ≤ A)
    (hη0 : 0 ≤ η 0) (hη_c : ContinuousOn η (Set.Icc 0 T)) (hg_c : ContinuousOn g (Set.Icc 0 T))
    (hg_nonneg : ∀ s ∈ Set.Icc 0 T, 0 ≤ g s)
    (hη_d : ∀ t ∈ Set.Ioo 0 T, ∃ dη : ℝ, HasDerivAt η dη t ∧ dη ≤ A * η t + g t) :
    ∀ t ∈ Set.Icc 0 T,
      η t ≤ Real.exp (A * T) * (η 0 + ∫ s in (0 : ℝ)..t, g s) := by
  intro t ht
  have h1 := gronwall_hasDerivAt_Icc hT hη_c hg_c hη_d t ht
  have hexp0 : Real.exp (A * t) * η 0 ≤ Real.exp (A * T) * η 0 :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hA)) hη0
  have hg_int : IntervalIntegrable g volume 0 t :=
    (hg_c.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hexp_g_int : IntervalIntegrable (fun s ↦ Real.exp (A * (t - s)) * g s) volume 0 t :=
    (((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub
      continuous_id))).continuousOn).mul
      (hg_c.mono (Set.Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
  have hint_le : (∫ s in (0 : ℝ)..t, Real.exp (A * (t - s)) * g s) ≤
      Real.exp (A * T) * ∫ s in (0 : ℝ)..t, g s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht.1 hexp_g_int (hg_int.const_mul _) fun s hs ↦ ?_
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hts : A * (t - s) ≤ A * T := mul_le_mul_of_nonneg_left (by linarith [hs.1, ht.2]) hA
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hts) (hg_nonneg s hsT)
  linarith

end GronwallAndL2Helpers

/-! ### 2. Section 3 (`prop:u_u_K`): Projected PDE vs. Continuum PDE $L^2$ Error Estimate -/

section Proposition32

/-- Spatial right-hand side `∇ · (a(𝒫_K u_K) u_K) + D Δu_K + r(𝒫_K u_K) u_K` of the
Fourier-projected PDE (Eq. (20) `equ:projected`). -/
def projectedADRRhs {d : ℕ} (a : ℝ → Fin d → ℝ) (D : ℝ) (r : ℝ → ℝ) (K : ℕ)
    (uK : Torus2Pi d → ℝ) (x : Torus2Pi d) : ℝ :=
  torusDiv (fun y j ↦ a (cubeProjFun K uK y) j * uK y) x +
    D * torusLaplacian uK x + r (cubeProjFun K uK x) * uK x

/-- Definitional unfolding of `projectedADRRhs`. -/
theorem projectedADRRhs_def {d : ℕ} (a : ℝ → Fin d → ℝ) (D : ℝ) (r : ℝ → ℝ) (K : ℕ)
    (uK : Torus2Pi d → ℝ) (x : Torus2Pi d) :
    projectedADRRhs a D r K uK x =
      torusDiv (fun y j ↦ a (cubeProjFun K uK y) j * uK y) x +
        D * torusLaplacian uK x + r (cubeProjFun K uK x) * uK x := by rfl

/-- Classical periodic solution predicate on `Torus2Pi d` over `[0, T]` for the projected PDE
(Eq. (20) `equ:projected`). -/
def IsProjectedADRSolution {d : ℕ} (a : ℝ → Fin d → ℝ) (D : ℝ) (r : ℝ → ℝ) (K : ℕ) (T : ℝ)
    (uK : ℝ → Torus2Pi d → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 T, TorusContDiff 2 (uK t)) ∧
  (∀ t ∈ Set.Icc 0 T, ∀ j, TorusContDiff 1 fun x ↦ a (cubeProjFun K (uK t) x) j * uK t x) ∧
  (∀ t ∈ Set.Ioc 0 T, ∀ x, HasDerivAt (fun s ↦ uK s x) (projectedADRRhs a D r K (uK t) x) t)

/-- Definitional unfolding of `IsProjectedADRSolution`. -/
theorem isProjectedADRSolution_def {d : ℕ} (a : ℝ → Fin d → ℝ) (D : ℝ) (r : ℝ → ℝ) (K : ℕ)
    (T : ℝ) (uK : ℝ → Torus2Pi d → ℝ) :
    IsProjectedADRSolution a D r K T uK ↔
      (∀ t ∈ Set.Icc 0 T, TorusContDiff 2 (uK t)) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ j, TorusContDiff 1 fun x ↦ a (cubeProjFun K (uK t) x) j * uK t x) ∧
      (∀ t ∈ Set.Ioc 0 T, ∀ x,
        HasDerivAt (fun s ↦ uK s x) (projectedADRRhs a D r K (uK t) x) t) := by rfl

/-- Non-trivial traveling-wave witness inhabiting `IsScalarADRSolution` on `Torus2Pi 2` with
strictly nonzero advection `a ≡ 1`, diffusivity `D = 1`, and reaction `r ≡ 1`. -/
theorem witness_isScalarADRSolution_nonzero :
    IsScalarADRSolution (d := 2) (fun _ _ ↦ 1) 1 (fun _ ↦ 1) 1
      (fun t x ↦ Real.exp t + Real.cos t * realTrigProd ![1, 0] x +
        Real.sin t * realTrigProd ![-1, 0] x) := by
  let k₁ : Fin 2 → ℤ := ![1, 0]
  let k₂ : Fin 2 → ℤ := ![-1, 0]
  have hm1 := torusContDiff_realTrigProd 2 k₁
  have hm2 := torusContDiff_realTrigProd 2 k₂
  have hu_cd : ∀ t : ℝ, TorusContDiff 2
      (fun x ↦ Real.exp t + Real.cos t * realTrigProd k₁ x +
        Real.sin t * realTrigProd k₂ x) := fun t ↦
    ((torusContDiff_const 2 (Real.exp t)).add (hm1.const_mul (Real.cos t))).add
      (hm2.const_mul (Real.sin t))
  rw [isScalarADRSolution_def]
  refine ⟨fun t _ ↦ hu_cd t,
    fun t _ _ ↦ by simpa only [one_mul] using (hu_cd t).of_le (by norm_num), fun t _ x ↦ ?_⟩
  have hpa {u v : Torus2Pi 2 → ℝ} (hu : TorusContDiff 1 u) (hv : TorusContDiff 1 v) j z :
      torusPartialDeriv j (fun w ↦ u w + v w) z =
        torusPartialDeriv j u z + torusPartialDeriv j v z := by
    rw [torusContDiff_def] at hu hv
    rw [torusPartialDeriv_def, torusPartialDeriv_def, torusPartialDeriv_def,
      show torusLift (fun w ↦ u w + v w) = torusLift u + torusLift v from
        funext fun _ ↦ by simp only [torusLift_def, Pi.add_apply],
      fderiv_add (hu.differentiable (by norm_num) _) (hv.differentiable (by norm_num) _), add_apply]
  have hpc (j : Fin 2) (c : ℝ) (z : Torus2Pi 2) :
      torusPartialDeriv j (fun _ : Torus2Pi 2 ↦ c) z = 0 := by
    rw [torusPartialDeriv_def,
      show torusLift (fun _ : Torus2Pi 2 ↦ c) = fun _ ↦ c from
        funext fun _ ↦ by rw [torusLift_def]]
    simp
  have hu1 : Function.update k₁ 0 (-k₁ 0) = k₂ := by
    ext i; fin_cases i <;> simp [k₁, k₂]
  have hu2 : Function.update k₂ 0 (-k₂ 0) = k₁ := by
    ext i; fin_cases i <;> simp [k₁, k₂]
  have hpd (j : Fin 2) :
      torusPartialDeriv j (fun w ↦ Real.exp t + Real.cos t * realTrigProd k₁ w +
        Real.sin t * realTrigProd k₂ w) x =
      Real.cos t * torusPartialDeriv j (realTrigProd k₁) x +
        Real.sin t * torusPartialDeriv j (realTrigProd k₂) x := by
    rw [hpa ((torusContDiff_const 1 (Real.exp t)).add
        ((hm1.of_le (by norm_num)).const_mul (Real.cos t)))
        ((hm2.of_le (by norm_num)).const_mul (Real.sin t)) j x,
      hpa (torusContDiff_const 1 (Real.exp t))
        ((hm1.of_le (by norm_num)).const_mul (Real.cos t)) j x,
      hpc j, zero_add,
      torusPartialDeriv_const_mul j _ (hm1.of_le (by norm_num)) x,
      torusPartialDeriv_const_mul j _ (hm2.of_le (by norm_num)) x]
  have hdiv : torusDiv (fun w _ ↦ (1 : ℝ) * (Real.exp t + Real.cos t * realTrigProd k₁ w +
        Real.sin t * realTrigProd k₂ w)) x =
      Real.cos t * realTrigProd k₂ x - Real.sin t * realTrigProd k₁ x := by
    rw [torusDiv_def, Fin.sum_univ_two]
    simp only [one_mul]
    rw [hpd 0, hpd 1, torusPartialDeriv_realTrigProd, torusPartialDeriv_realTrigProd,
      torusPartialDeriv_realTrigProd, torusPartialDeriv_realTrigProd, hu1, hu2]
    simp only [k₁, k₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Int.cast_one, Int.cast_neg, Int.cast_zero, zero_mul, mul_zero, add_zero, one_mul, neg_one_mul]
    ring
  have hlap : torusLaplacian (fun w ↦ Real.exp t + Real.cos t * realTrigProd k₁ w +
        Real.sin t * realTrigProd k₂ w) x =
      -(Real.cos t * realTrigProd k₁ x + Real.sin t * realTrigProd k₂ x) := by
    rw [torusLaplacian_add ((torusContDiff_const 2 (Real.exp t)).add (hm1.const_mul _))
        (hm2.const_mul _) x,
      torusLaplacian_add (torusContDiff_const 2 (Real.exp t)) (hm1.const_mul _) x,
      torusLaplacian_const, zero_add, torusLaplacian_const_mul _ hm1 x,
      torusLaplacian_const_mul _ hm2 x, torusLaplacian_realTrigProd, torusLaplacian_realTrigProd]
    simp only [k₁, k₂, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Int.cast_one, Int.cast_neg, Int.cast_zero]
    ring
  have hrhs : scalarADRRhs (d := 2) (fun _ _ ↦ 1) 1 (fun _ ↦ 1)
      (fun w ↦ Real.exp t + Real.cos t * realTrigProd k₁ w + Real.sin t * realTrigProd k₂ w) x =
      Real.exp t + (-Real.sin t) * realTrigProd k₁ x + Real.cos t * realTrigProd k₂ x := by
    rw [scalarADRRhs_def, hdiv, hlap]
    ring
  rw [hrhs]
  have hd :=
    ((Real.hasDerivAt_exp t).add ((Real.hasDerivAt_cos t).mul_const (realTrigProd k₁ x))).add
      ((Real.hasDerivAt_sin t).mul_const (realTrigProd k₂ x))
  exact hd.congr_deriv rfl

/-- Non-trivial traveling-wave witness inhabiting `IsProjectedADRSolution` on `Torus2Pi 2` with
strictly nonzero advection `a ≡ 1`, diffusivity `D = 1`, reaction `r ≡ 1`, and cutoff `K = 1`. -/
theorem witness_isProjectedADRSolution_nonzero :
    IsProjectedADRSolution (d := 2) (fun _ _ ↦ 1) 1 (fun _ ↦ 1) 1 1
      (fun t x ↦ Real.exp t + Real.cos t * realTrigProd ![1, 0] x +
        Real.sin t * realTrigProd ![-1, 0] x) := by
  have h := witness_isScalarADRSolution_nonzero
  rw [isScalarADRSolution_def] at h
  rw [isProjectedADRSolution_def]
  refine ⟨h.1, h.2.1, fun t ht x ↦ ?_⟩
  simpa only [projectedADRRhs_def, scalarADRRhs_def] using h.2.2 t ht x

/-- Advection energy term `E₁ = -∫ ∇(u - u_K) · (a(u) u - a(𝒫_K u_K) u_K)` (Eq. (26)). -/
def prop32AdvectionTerm {d : ℕ} (a : ℝ → Fin d → ℝ) (K : ℕ) (u uK : Torus2Pi d → ℝ) : ℝ :=
  -∫ x : Torus2Pi d, ∑ j : Fin d,
    torusGrad (fun y ↦ u y - uK y) x j * (a (u x) j * u x - a (cubeProjFun K uK x) j * uK x)
    ∂torusMeasure d

/-- Diffusion energy term `E₂ = D ∫ (u - u_K) Δ(u - u_K)` (Eq. (26)). -/
def prop32DiffusionTerm {d : ℕ} (D : ℝ) (u uK : Torus2Pi d → ℝ) : ℝ :=
  D * ∫ x : Torus2Pi d, (u x - uK x) * torusLaplacian (fun y ↦ u y - uK y) x ∂torusMeasure d

/-- Reaction energy term `E₃ = ∫ (u - u_K) (r(u) u - r(𝒫_K u_K) u_K)` (Eq. (26)). -/
def prop32ReactionTerm {d : ℕ} (r : ℝ → ℝ) (K : ℕ) (u uK : Torus2Pi d → ℝ) : ℝ :=
  ∫ x : Torus2Pi d, (u x - uK x) * (r (u x) * u x - r (cubeProjFun K uK x) * uK x)
    ∂torusMeasure d

/-- Total spatial energy derivative `E₁ + E₂ + E₃` for `η(t) = (1/2) ‖u(t) - u_K(t)‖_{L²}²`. -/
def prop32EnergyRhs {d : ℕ} (a : ℝ → Fin d → ℝ) (D : ℝ) (r : ℝ → ℝ) (K : ℕ)
    (u uK : Torus2Pi d → ℝ) : ℝ :=
  prop32AdvectionTerm a K u uK + prop32DiffusionTerm D u uK + prop32ReactionTerm r K u uK

private theorem torusGrad_sub_eq {d : ℕ} {u uK : Torus2Pi d → ℝ}
    (hu : TorusContDiff 1 u) (huK : TorusContDiff 1 uK) (x : Torus2Pi d) (j : Fin d) :
    torusGrad (fun y ↦ u y - uK y) x j = torusGrad u x j - torusGrad uK x j := by
  rw [torusGrad_def, torusGrad_def, torusGrad_def, torusPartialDeriv_def,
    torusPartialDeriv_def, torusPartialDeriv_def]
  rw [torusContDiff_def] at hu huK
  rw [show torusLift (fun y ↦ u y - uK y) = torusLift u - torusLift uK from
      funext fun _ ↦ by simp only [torusLift_def, Pi.sub_apply],
    fderiv_sub (hu.differentiable (by norm_num) _) (huK.differentiable (by norm_num) _), sub_apply]

private theorem torusLaplacian_sub_eq {d : ℕ} {u uK : Torus2Pi d → ℝ}
    (hu : TorusContDiff 2 u) (huK : TorusContDiff 2 uK) (x : Torus2Pi d) :
    torusLaplacian (fun y ↦ u y - uK y) x = torusLaplacian u x - torusLaplacian uK x := by
  have huK_neg : TorusContDiff 2 (fun y ↦ -uK y) := by
    simpa only [neg_one_mul] using huK.const_mul (-1 : ℝ)
  rw [show (fun y ↦ u y - uK y) = fun y ↦ u y + (-uK y) from funext fun _ ↦ sub_eq_add_neg _ _,
    torusLaplacian_add hu huK_neg x,
    show (fun y ↦ -uK y) = fun y ↦ (-1 : ℝ) * uK y from funext fun _ ↦ by ring,
    torusLaplacian_const_mul (-1 : ℝ) huK x]
  ring

/-- Green's / integration-by-parts identity for Term `E₂`:
`D ∫ (u - u_K) Δ(u - u_K) = -D ∫ |∇(u - u_K)|²` (`main.tex:998-1001`). -/
theorem prop32DiffusionTerm_eq_neg_grad_sq {d : ℕ} (D : ℝ) {u uK : Torus2Pi d → ℝ}
    (hu : TorusContDiff 2 u) (huK : TorusContDiff 2 uK) :
    prop32DiffusionTerm D u uK =
      -D * ∫ x : Torus2Pi d, ∑ j : Fin d, (torusGrad (fun y ↦ u y - uK y) x j) ^ 2
        ∂torusMeasure d := by
  have hsub_cd : TorusContDiff 2 (fun y ↦ u y - uK y) := by
    have huK_neg : TorusContDiff 2 (fun y ↦ -uK y) := by
      simpa only [neg_one_mul] using huK.const_mul (-1 : ℝ)
    simpa only [sub_eq_add_neg] using hu.add huK_neg
  have h1 : (fun x : Torus2Pi d ↦ (u x - uK x) * torusLaplacian (fun y ↦ u y - uK y) x) =
      fun x ↦ torusLaplacian (fun y ↦ u y - uK y) x * (u x - uK x) :=
    funext fun _ ↦ mul_comm _ _
  rw [prop32DiffusionTerm, h1,
    integral_torusLaplacian_mul _ _ hsub_cd (hsub_cd.of_le (by norm_num))]
  simp_rw [sq]
  ring

private theorem integral_sub_cubeProjFun_uK_sq_le {d m K : ℕ} (hK : 1 ≤ K)
    {u uK : Torus2Pi d → ℝ} (hu : TorusContDiff m u) (huK : Continuous uK) :
    ∫ x : Torus2Pi d, (u x - cubeProjFun K uK x) ^ 2 ∂torusMeasure d ≤
      2 * ((K : ℝ) ^ (-2 * (m : ℝ)) * ‖smoothToFracSobolev hu‖ ^ 2) +
        2 * ∫ x : Torus2Pi d, (u x - uK x) ^ 2 ∂torusMeasure d := by
  have hlin : ∀ x : Torus2Pi d,
      cubeProjFun K u x - cubeProjFun K uK x = cubeProjFun K (fun y ↦ u y - uK y) x := by
    intro x
    rw [cubeProjFun_def, cubeProjFun_def, cubeProjFun_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [cubeTrigCoeff_def, cubeTrigCoeff_def, cubeTrigCoeff_def]
    have h1 := integrable_mul_realTrigProd (int_cont_torus hu.continuous) k
    have h2 := integrable_mul_realTrigProd (int_cont_torus huK) k
    rw [show (fun y : Torus2Pi d ↦ (u y - uK y) * realTrigProd k y) =
        fun y ↦ u y * realTrigProd k y - uK y * realTrigProd k y from funext fun _ ↦ sub_mul _ _ _,
      integral_sub h1 h2]
    ring
  have hp : ∫ x : Torus2Pi d, (u x - cubeProjFun K uK x) ^ 2 ∂torusMeasure d =
      (∫ x : Torus2Pi d, (u x - cubeProjFun K u x) ^ 2 ∂torusMeasure d) +
        ∫ x : Torus2Pi d, (cubeProjFun K (fun y ↦ u y - uK y) x) ^ 2 ∂torusMeasure d := by
    rw [integral_sub_cubeProjFun_sq_add K (memLp_two_cont_torus hu.continuous) uK]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [hlin x]
  have h1 := norm_sq_sub_cubeProjFun_smooth_le hK hu
  have h2 := integral_cubeProjFun_sq_le K (memLp_two_cont_torus (hu.continuous.sub huK))
  change ∫ x : Torus2Pi d, (cubeProjFun K (fun y ↦ u y - uK y) x) ^ 2 ∂torusMeasure d ≤
    ∫ x : Torus2Pi d, (u x - uK x) ^ 2 ∂torusMeasure d at h2
  have h1_nonneg : 0 ≤ (K : ℝ) ^ (-2 * (m : ℝ)) * ‖smoothToFracSobolev hu‖ ^ 2 := by positivity
  have h2_nonneg : 0 ≤ ∫ x : Torus2Pi d, (u x - uK x) ^ 2 ∂torusMeasure d :=
    integral_nonneg fun _ ↦ sq_nonneg _
  linarith

/-- Spatial Gronwall energy inequality for Proposition 3 (`prop:u_u_K`): for bounded Lipschitz
coefficients `a, r`, diffusion `D > 0`, `‖u‖_{L^∞} ≤ M_u`, and `K ≥ 1`,
`E₁ + E₂ + E₃ ≤ α * ‖u - u_K‖_{L²}² + β * K^{-2m} * ‖u‖_{H^m}²` with explicit constants `α, β`. -/
theorem prop32_spatial_energy_bound {d m K : ℕ} (hK : 1 ≤ K)
    {a : ℝ → Fin d → ℝ} {D : ℝ} (hD : 0 < D) {r : ℝ → ℝ}
    {C_blip M_u : ℝ} (hC : 0 ≤ C_blip) (hM : 0 ≤ M_u)
    (ha_bd : ∀ z j, |a z j| ≤ C_blip) (ha_lip : ∀ y z j, |a y j - a z j| ≤ C_blip * |y - z|)
    (hr_bd : ∀ z, |r z| ≤ C_blip) (hr_lip : ∀ y z, |r y - r z| ≤ C_blip * |y - z|)
    {u uK : Torus2Pi d → ℝ} (hu_m : TorusContDiff m u) (hu2 : TorusContDiff 2 u)
    (huK2 : TorusContDiff 2 uK) (hu_inf : ∀ x, |u x| ≤ M_u) :
    let A_adv : ℝ := (d : ℝ) * C_blip * (M_u + 1)
    let ε : ℝ := D / (A_adv + 1)
    let α : ℝ := 2 * (A_adv / ε) + C_blip * (2 + 2 * M_u)
    let β : ℝ := A_adv / ε + C_blip * M_u
    prop32EnergyRhs a D r K u uK ≤
      α * (∫ x : Torus2Pi d, (u x - uK x) ^ 2 ∂torusMeasure d) +
        β * ((K : ℝ) ^ (-2 * (m : ℝ)) * ‖smoothToFracSobolev hu_m‖ ^ 2) := by
  intro A_adv ε α β
  have hε : 0 < ε := by dsimp [ε, A_adv]; positivity
  have hA_nonneg : 0 ≤ A_adv := by dsimp [A_adv]; positivity
  let e : Torus2Pi d → ℝ := fun x ↦ u x - uK x
  let g : Fin d → Torus2Pi d → ℝ := fun j x ↦ torusGrad e x j
  have he_cont : Continuous e := hu2.continuous.sub huK2.continuous
  have hg_cont (j : Fin d) : Continuous (g j) := by
    have hsub1 : TorusContDiff 1 e := by
      have huK_neg : TorusContDiff 1 (fun y ↦ -uK y) := by
        simpa only [neg_one_mul] using (huK2.of_le (by norm_num)).const_mul (-1 : ℝ)
      simpa only [e, sub_eq_add_neg] using (hu2.of_le (by norm_num)).add huK_neg
    simpa only [g, torusGrad_def] using continuous_torusPartialDeriv j hsub1
  let G2 : ℝ := ∫ x : Torus2Pi d, ∑ j : Fin d, (g j x) ^ 2 ∂torusMeasure d
  let E2 : ℝ := ∫ x : Torus2Pi d, (e x) ^ 2 ∂torusMeasure d
  let P2 : ℝ := ∫ x : Torus2Pi d, (u x - cubeProjFun K uK x) ^ 2 ∂torusMeasure d
  have hG2_eq : G2 = ∑ j : Fin d, ∫ x : Torus2Pi d, (g j x) ^ 2 ∂torusMeasure d :=
    integral_finsetSum Finset.univ fun j _ ↦ int_cont_torus ((hg_cont j).pow 2)
  have hG2_nonneg : 0 ≤ G2 := integral_nonneg fun x ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hE2_nonneg : 0 ≤ E2 := integral_nonneg fun x ↦ sq_nonneg _
  have hP2_nonneg : 0 ≤ P2 := integral_nonneg fun x ↦ sq_nonneg _
  have hG2_term (j : Fin d) :
      (∫ x : Torus2Pi d, (g j x) ^ 2 ∂torusMeasure d) ≤ G2 := by
    rw [hG2_eq]
    exact Finset.single_le_sum
      (f := fun i : Fin d ↦ ∫ x : Torus2Pi d, (g i x) ^ 2 ∂torusMeasure d)
      (fun i _ ↦ integral_nonneg fun x ↦ sq_nonneg _) (Finset.mem_univ j)
  -- Bound E₁ (Advection term)
  have hE1_le : prop32AdvectionTerm a K u uK ≤
      (ε / 2) * A_adv * G2 + (1 / (2 * ε)) * A_adv * (P2 + E2) := by
    have hpt (x : Torus2Pi d) (j : Fin d) :
        |g j x * (a (u x) j * u x - a (cubeProjFun K uK x) j * uK x)| ≤
          C_blip * M_u * (|g j x| * |u x - cubeProjFun K uK x|) +
            C_blip * (|g j x| * |e x|) := by
      have hdecomp : a (u x) j * u x - a (cubeProjFun K uK x) j * uK x =
          (a (u x) j - a (cubeProjFun K uK x) j) * u x + a (cubeProjFun K uK x) j * e x := by
        dsimp [e]; ring
      have h1 : |(a (u x) j - a (cubeProjFun K uK x) j) * u x| ≤
          C_blip * M_u * |u x - cubeProjFun K uK x| := by
        rw [abs_mul]
        calc |a (u x) j - a (cubeProjFun K uK x) j| * |u x|
            ≤ (C_blip * |u x - cubeProjFun K uK x|) * M_u :=
              mul_le_mul (ha_lip _ _ j) (hu_inf x) (abs_nonneg _) (by positivity)
          _ = C_blip * M_u * |u x - cubeProjFun K uK x| := by ring
      have h2 : |a (cubeProjFun K uK x) j * e x| ≤ C_blip * |e x| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (ha_bd _ j) (abs_nonneg _)
      have htri : |a (u x) j * u x - a (cubeProjFun K uK x) j * uK x| ≤
          C_blip * M_u * |u x - cubeProjFun K uK x| + C_blip * |e x| := by
        rw [hdecomp]
        exact (abs_add_le _ _).trans (add_le_add h1 h2)
      rw [abs_mul]
      calc |g j x| * |a (u x) j * u x - a (cubeProjFun K uK x) j * uK x|
          ≤ |g j x| * (C_blip * M_u * |u x - cubeProjFun K uK x| + C_blip * |e x|) :=
            mul_le_mul_of_nonneg_left htri (abs_nonneg _)
        _ = C_blip * M_u * (|g j x| * |u x - cubeProjFun K uK x|) +
              C_blip * (|g j x| * |e x|) := by ring
    have hcont_flux (j : Fin d) :
        Continuous fun x : Torus2Pi d ↦ a (u x) j * u x - a (cubeProjFun K uK x) j * uK x := by
      have ha_c : Continuous fun z ↦ a z j :=
        (LipschitzWith.of_dist_le' fun y z ↦ by
          simpa only [Real.dist_eq] using ha_lip y z j).continuous
      exact ((ha_c.comp hu2.continuous).mul hu2.continuous).sub
        ((ha_c.comp (continuous_cubeProjFun K uK)).mul huK2.continuous)
    have hcs1 (j : Fin d) :
        (∫ x : Torus2Pi d, |g j x| * |u x - cubeProjFun K uK x| ∂torusMeasure d) ≤
          (ε / 2) * G2 + (1 / (2 * ε)) * P2 := by
      have hm1 := memLp_two_cont_torus (hg_cont j).abs
      have hm2 := memLp_two_cont_torus (hu2.continuous.sub (continuous_cubeProjFun K uK)).abs
      have hcs := integral_mul_le_sqrt_mul_sqrt hm1 hm2
      rw [abs_of_nonneg (integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))] at hcs
      have hs1 : Real.sqrt (∫ x : Torus2Pi d, |g j x| ^ 2 ∂torusMeasure d) ≤ Real.sqrt G2 := by
        simp_rw [sq_abs]
        exact Real.sqrt_le_sqrt (hG2_term j)
      have hs2 : Real.sqrt (∫ x : Torus2Pi d, |(u - cubeProjFun K uK) x| ^ 2 ∂torusMeasure d) =
          Real.sqrt P2 := by
        simp_rw [sq_abs]; rfl
      rw [hs2] at hcs
      calc (∫ x : Torus2Pi d, |g j x| * |u x - cubeProjFun K uK x| ∂torusMeasure d)
          ≤ Real.sqrt (∫ x : Torus2Pi d, |g j x| ^ 2 ∂torusMeasure d) * Real.sqrt P2 := hcs
        _ ≤ Real.sqrt G2 * Real.sqrt P2 :=
            mul_le_mul_of_nonneg_right hs1 (Real.sqrt_nonneg _)
        _ ≤ (ε / 2) * (Real.sqrt G2) ^ 2 + (1 / (2 * ε)) * (Real.sqrt P2) ^ 2 := young_ab_le hε
        _ = (ε / 2) * G2 + (1 / (2 * ε)) * P2 := by
            rw [Real.sq_sqrt hG2_nonneg, Real.sq_sqrt hP2_nonneg]
    have hcs2 (j : Fin d) :
        (∫ x : Torus2Pi d, |g j x| * |e x| ∂torusMeasure d) ≤
          (ε / 2) * G2 + (1 / (2 * ε)) * E2 := by
      have hm1 := memLp_two_cont_torus (hg_cont j).abs
      have hm2 := memLp_two_cont_torus he_cont.abs
      have hcs := integral_mul_le_sqrt_mul_sqrt hm1 hm2
      rw [abs_of_nonneg (integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))] at hcs
      have hs1 : Real.sqrt (∫ x : Torus2Pi d, |g j x| ^ 2 ∂torusMeasure d) ≤ Real.sqrt G2 := by
        simp_rw [sq_abs]
        exact Real.sqrt_le_sqrt (hG2_term j)
      have hs2 : Real.sqrt (∫ x : Torus2Pi d, |e x| ^ 2 ∂torusMeasure d) = Real.sqrt E2 := by
        simp_rw [sq_abs]; rfl
      rw [hs2] at hcs
      calc (∫ x : Torus2Pi d, |g j x| * |e x| ∂torusMeasure d)
          ≤ Real.sqrt (∫ x : Torus2Pi d, |g j x| ^ 2 ∂torusMeasure d) * Real.sqrt E2 := hcs
        _ ≤ Real.sqrt G2 * Real.sqrt E2 :=
            mul_le_mul_of_nonneg_right hs1 (Real.sqrt_nonneg _)
        _ ≤ (ε / 2) * (Real.sqrt G2) ^ 2 + (1 / (2 * ε)) * (Real.sqrt E2) ^ 2 := young_ab_le hε
        _ = (ε / 2) * G2 + (1 / (2 * ε)) * E2 := by
            rw [Real.sq_sqrt hG2_nonneg, Real.sq_sqrt hE2_nonneg]
    rw [prop32AdvectionTerm]
    have hsum_int :
        (∫ x : Torus2Pi d, ∑ j : Fin d,
          g j x * (a (u x) j * u x - a (cubeProjFun K uK x) j * uK x) ∂torusMeasure d) =
        ∑ j : Fin d, ∫ x : Torus2Pi d,
          g j x * (a (u x) j * u x - a (cubeProjFun K uK x) j * uK x) ∂torusMeasure d :=
      integral_finsetSum Finset.univ fun j _ ↦ int_cont_torus ((hg_cont j).mul (hcont_flux j))
    have hneg_le : -(∫ x : Torus2Pi d, ∑ j : Fin d,
          g j x * (a (u x) j * u x - a (cubeProjFun K uK x) j * uK x) ∂torusMeasure d) ≤
        ∑ j : Fin d, ∫ x : Torus2Pi d,
          (-g j x) * (a (u x) j * u x - a (cubeProjFun K uK x) j * uK x) ∂torusMeasure d := by
      rw [hsum_int, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← integral_neg]
      exact le_of_eq (integral_congr_ae (Eventually.of_forall fun x ↦ by ring))
    have hneg_j (j : Fin d) :
        (∫ x : Torus2Pi d,
          (-g j x) * (a (u x) j * u x - a (cubeProjFun K uK x) j * uK x) ∂torusMeasure d) ≤
        (ε / 2) * (C_blip * (M_u + 1)) * G2 +
          (1 / (2 * ε)) * (C_blip * (M_u + 1)) * (P2 + E2) := by
      have hint_j := int_cont_torus (((hg_cont j).neg).mul (hcont_flux j))
      have hint_1 := (int_cont_torus ((hg_cont j).abs.mul
        (hu2.continuous.sub (continuous_cubeProjFun K uK)).abs)).const_mul (C_blip * M_u)
      have hint_2 := (int_cont_torus ((hg_cont j).abs.mul he_cont.abs)).const_mul C_blip
      have hint_rhs := hint_1.add hint_2
      have hadd_int := integral_add hint_1 hint_2
      change ∫ x : Torus2Pi d,
          (C_blip * M_u * (|g j x| * |u x - cubeProjFun K uK x|) +
            C_blip * (|g j x| * |e x|)) ∂torusMeasure d =
        (∫ x : Torus2Pi d, C_blip * M_u * (|g j x| * |u x - cubeProjFun K uK x|) ∂torusMeasure d) +
          ∫ x : Torus2Pi d, C_blip * (|g j x| * |e x|) ∂torusMeasure d at hadd_int
      calc (∫ x : Torus2Pi d,
              (-g j x) * (a (u x) j * u x - a (cubeProjFun K uK x) j * uK x) ∂torusMeasure d)
          ≤ ∫ x : Torus2Pi d,
              |(-g j x) * (a (u x) j * u x - a (cubeProjFun K uK x) j * uK x)| ∂torusMeasure d :=
            integral_mono hint_j hint_j.abs fun x ↦ le_abs_self _
        _ = ∫ x : Torus2Pi d,
              |g j x * (a (u x) j * u x - a (cubeProjFun K uK x) j * uK x)| ∂torusMeasure d :=
            integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [neg_mul, abs_neg])
        _ ≤ ∫ x : Torus2Pi d,
              (C_blip * M_u * (|g j x| * |u x - cubeProjFun K uK x|) +
                C_blip * (|g j x| * |e x|)) ∂torusMeasure d :=
            integral_mono (int_cont_torus ((hg_cont j).mul (hcont_flux j))).abs hint_rhs
              fun x ↦ hpt x j
        _ ≤ (ε / 2) * (C_blip * (M_u + 1)) * G2 +
              (1 / (2 * ε)) * (C_blip * (M_u + 1)) * (P2 + E2) := by
            rw [hadd_int, integral_const_mul, integral_const_mul]
            have h1 := add_le_add
              (mul_le_mul_of_nonneg_left (hcs1 j) (show 0 ≤ C_blip * M_u by positivity))
              (mul_le_mul_of_nonneg_left (hcs2 j) hC)
            have hP : 0 ≤ C_blip * ((1 / (2 * ε)) * P2) := by positivity
            have hE : 0 ≤ C_blip * M_u * ((1 / (2 * ε)) * E2) := by positivity
            have heq : C_blip * M_u * ((ε / 2) * G2 + (1 / (2 * ε)) * P2) +
                C_blip * ((ε / 2) * G2 + (1 / (2 * ε)) * E2) +
                C_blip * ((1 / (2 * ε)) * P2) + C_blip * M_u * ((1 / (2 * ε)) * E2) =
                C_blip * (M_u + 1) * ((ε / 2) * G2 + (1 / (2 * ε)) * (P2 + E2)) := by ring
            linarith
    calc -(∫ x : Torus2Pi d, ∑ j : Fin d,
            g j x * (a (u x) j * u x - a (cubeProjFun K uK x) j * uK x) ∂torusMeasure d)
        ≤ ∑ j : Fin d, ∫ x : Torus2Pi d,
            (-g j x) * (a (u x) j * u x - a (cubeProjFun K uK x) j * uK x) ∂torusMeasure d :=
          hneg_le
      _ ≤ ∑ _j : Fin d, ((ε / 2) * (C_blip * (M_u + 1)) * G2 +
            (1 / (2 * ε)) * (C_blip * (M_u + 1)) * (P2 + E2)) :=
          Finset.sum_le_sum fun j _ ↦ hneg_j j
      _ = (ε / 2) * A_adv * G2 + (1 / (2 * ε)) * A_adv * (P2 + E2) := by
          simp [A_adv]; ring
  -- Bound E₃ (Reaction term)
  have hE3_le : prop32ReactionTerm r K u uK ≤
      C_blip * (1 + M_u / 2) * E2 + (C_blip * M_u / 2) * P2 := by
    have hr_c : Continuous r :=
      (LipschitzWith.of_dist_le' fun y z ↦ by
        simpa only [Real.dist_eq] using hr_lip y z).continuous
    have hcont_r : Continuous fun x : Torus2Pi d ↦
        e x * (r (u x) * u x - r (cubeProjFun K uK x) * uK x) :=
      he_cont.mul (((hr_c.comp hu2.continuous).mul hu2.continuous).sub
        ((hr_c.comp (continuous_cubeProjFun K uK)).mul huK2.continuous))
    have hpt (x : Torus2Pi d) :
        e x * (r (u x) * u x - r (cubeProjFun K uK x) * uK x) ≤
          C_blip * (1 + M_u / 2) * (e x) ^ 2 +
            (C_blip * M_u / 2) * (u x - cubeProjFun K uK x) ^ 2 := by
      have hdecomp : r (u x) * u x - r (cubeProjFun K uK x) * uK x =
          (r (u x) - r (cubeProjFun K uK x)) * u x + r (cubeProjFun K uK x) * e x := by
        dsimp [e]; ring
      have h1 : |e x * ((r (u x) - r (cubeProjFun K uK x)) * u x)| ≤
          C_blip * M_u * (|e x| * |u x - cubeProjFun K uK x|) := by
        rw [abs_mul, abs_mul]
        calc |e x| * (|r (u x) - r (cubeProjFun K uK x)| * |u x|)
            ≤ |e x| * ((C_blip * |u x - cubeProjFun K uK x|) * M_u) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (hr_lip _ _) (hu_inf x) (abs_nonneg _)
                (by positivity)) (abs_nonneg _)
          _ = C_blip * M_u * (|e x| * |u x - cubeProjFun K uK x|) := by ring
      have h2 : |e x * (r (cubeProjFun K uK x) * e x)| ≤ C_blip * (e x) ^ 2 := by
        rw [abs_mul, abs_mul, ← sq_abs]
        calc |e x| * (|r (cubeProjFun K uK x)| * |e x|)
            ≤ |e x| * (C_blip * |e x|) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hr_bd _) (abs_nonneg _))
                (abs_nonneg _)
          _ = C_blip * |e x| ^ 2 := by ring
      have hy := young_ab_le (a := |e x|) (b := |u x - cubeProjFun K uK x|) zero_lt_one
      rw [sq_abs, sq_abs] at hy
      have hCM_nonneg : 0 ≤ C_blip * M_u := by positivity
      calc e x * (r (u x) * u x - r (cubeProjFun K uK x) * uK x)
          ≤ |e x * (r (u x) * u x - r (cubeProjFun K uK x) * uK x)| := le_abs_self _
        _ ≤ |e x * ((r (u x) - r (cubeProjFun K uK x)) * u x)| +
              |e x * (r (cubeProjFun K uK x) * e x)| := by
            rw [hdecomp, mul_add]; exact abs_add_le _ _
        _ ≤ C_blip * M_u * (|e x| * |u x - cubeProjFun K uK x|) + C_blip * (e x) ^ 2 :=
            add_le_add h1 h2
        _ ≤ C_blip * M_u * ((1 / 2) * (e x) ^ 2 + (1 / (2 * 1)) *
              (u x - cubeProjFun K uK x) ^ 2) + C_blip * (e x) ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hy hCM_nonneg) le_rfl
        _ = C_blip * (1 + M_u / 2) * (e x) ^ 2 +
              (C_blip * M_u / 2) * (u x - cubeProjFun K uK x) ^ 2 := by ring
    rw [prop32ReactionTerm]
    have hi_e : Integrable (fun x : Torus2Pi d ↦ C_blip * (1 + M_u / 2) * (e x) ^ 2)
        (torusMeasure d) :=
      (int_cont_torus (he_cont.pow 2)).const_mul _
    have hi_p : Integrable
        (fun x : Torus2Pi d ↦ (C_blip * M_u / 2) * (u x - cubeProjFun K uK x) ^ 2)
        (torusMeasure d) :=
      (int_cont_torus ((hu2.continuous.sub (continuous_cubeProjFun K uK)).pow 2)).const_mul _
    calc (∫ x : Torus2Pi d, e x * (r (u x) * u x - r (cubeProjFun K uK x) * uK x) ∂torusMeasure d)
        ≤ ∫ x : Torus2Pi d, (C_blip * (1 + M_u / 2) * (e x) ^ 2 +
            (C_blip * M_u / 2) * (u x - cubeProjFun K uK x) ^ 2) ∂torusMeasure d :=
          integral_mono (int_cont_torus hcont_r) (hi_e.add hi_p) hpt
      _ = C_blip * (1 + M_u / 2) * E2 + (C_blip * M_u / 2) * P2 := by
          rw [integral_add hi_e hi_p, integral_const_mul, integral_const_mul]
  -- Combine E₁ + E₂ + E₃ and absorb G2 using -D * G2
  have hE2_eq : prop32DiffusionTerm D u uK = -D * G2 :=
    prop32DiffusionTerm_eq_neg_grad_sq D hu2 huK2
  have habsorb : (ε / 2) * A_adv - D ≤ 0 := by
    have h1 : ε * A_adv ≤ D := by
      dsimp [ε]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < A_adv + 1)]
      nlinarith
    linarith
  have hP2_le : P2 ≤ 2 * ((K : ℝ) ^ (-2 * (m : ℝ)) * ‖smoothToFracSobolev hu_m‖ ^ 2) + 2 * E2 :=
    integral_sub_cubeProjFun_uK_sq_le hK hu_m huK2.continuous
  have h1_over_2eps : 1 / (2 * ε) ≤ 1 / ε := by
    rw [div_le_div_iff₀ (by positivity) hε]
    linarith
  have hcomb : prop32EnergyRhs a D r K u uK ≤
      ((1 / (2 * ε)) * A_adv + C_blip * (1 + M_u / 2)) * E2 +
        ((1 / (2 * ε)) * A_adv + C_blip * M_u / 2) * P2 := by
    rw [prop32EnergyRhs, hE2_eq]
    have hG2_drop : ((ε / 2) * A_adv - D) * G2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg habsorb hG2_nonneg
    linarith [hE1_le, hE3_le]
  have hmul_adv : (1 / (2 * ε)) * A_adv ≤ A_adv / ε := by
    have hmul := mul_le_mul_of_nonneg_right h1_over_2eps hA_nonneg
    linarith [show (1 / (2 * ε)) * A_adv = (1 / (2 * ε)) * A_adv by rfl,
      show (1 / ε) * A_adv = A_adv / ε by ring]
  have hdiv_nonneg : 0 ≤ A_adv / ε := div_nonneg hA_nonneg hε.le
  have hcoeff_P : (1 / (2 * ε)) * A_adv + C_blip * M_u / 2 ≤ β / 2 := by
    have hhalf : (1 / (2 * ε)) * A_adv = (A_adv / ε) / 2 := by ring
    dsimp [β]
    linarith
  have hcoeff_E : (1 / (2 * ε)) * A_adv + C_blip * (1 + M_u / 2) + β ≤ α := by
    have hlin_C : C_blip * (1 + M_u / 2) + C_blip * M_u ≤ C_blip * (2 + 2 * M_u) := by
      have : C_blip * (2 + 2 * M_u) - (C_blip * (1 + M_u / 2) + C_blip * M_u) =
          C_blip * (1 + M_u / 2) := by ring
      have : 0 ≤ C_blip * (1 + M_u / 2) := by positivity
      linarith
    dsimp [α, β]
    linarith
  have hP_term : ((1 / (2 * ε)) * A_adv + C_blip * M_u / 2) * P2 ≤
      β * ((K : ℝ) ^ (-2 * (m : ℝ)) * ‖smoothToFracSobolev hu_m‖ ^ 2) + β * E2 := by
    calc ((1 / (2 * ε)) * A_adv + C_blip * M_u / 2) * P2
        ≤ (β / 2) * P2 := mul_le_mul_of_nonneg_right hcoeff_P hP2_nonneg
      _ ≤ (β / 2) * (2 * ((K : ℝ) ^ (-2 * (m : ℝ)) * ‖smoothToFracSobolev hu_m‖ ^ 2) + 2 * E2) :=
          mul_le_mul_of_nonneg_left hP2_le (by dsimp [β]; positivity)
      _ = β * ((K : ℝ) ^ (-2 * (m : ℝ)) * ‖smoothToFracSobolev hu_m‖ ^ 2) + β * E2 := by ring
  have hE_term : ((1 / (2 * ε)) * A_adv + C_blip * (1 + M_u / 2) + β) * E2 ≤ α * E2 :=
    mul_le_mul_of_nonneg_right hcoeff_E hE2_nonneg
  linarith

/-- Time derivative of `(1 / 2) ‖u(t) - u_K(t)‖_{L²}²` equals `prop32EnergyRhs` on `(0, T)`. -/
theorem hasDerivAt_half_l2_err_sq {d K : ℕ} {a : ℝ → Fin d → ℝ} {D : ℝ} {r : ℝ → ℝ} {T : ℝ}
    {u uK : ℝ → Torus2Pi d → ℝ} (hu : IsScalarADRSolution a D r T u)
    (huK : IsProjectedADRSolution a D r K T uK)
    (hu_c : ContinuousOn (fun p : ℝ × Torus2Pi d ↦ u p.1 p.2) (Set.Ioo 0 T ×ˢ Set.univ))
    (huK_c : ContinuousOn (fun p : ℝ × Torus2Pi d ↦ uK p.1 p.2) (Set.Ioo 0 T ×ˢ Set.univ))
    (hurhs_c : ContinuousOn (fun p : ℝ × Torus2Pi d ↦ scalarADRRhs a D r (u p.1) p.2)
      (Set.Ioo 0 T ×ˢ Set.univ))
    (huKrhs_c : ContinuousOn (fun p : ℝ × Torus2Pi d ↦ projectedADRRhs a D r K (uK p.1) p.2)
      (Set.Ioo 0 T ×ˢ Set.univ))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 T) :
    HasDerivAt (fun t ↦ (1 / 2 : ℝ) * ∫ x : Torus2Pi d, (u t x - uK t x) ^ 2 ∂torusMeasure d)
      (prop32EnergyRhs a D r K (u t₀) (uK t₀)) t₀ := by
  rw [isScalarADRSolution_def] at hu
  rw [isProjectedADRSolution_def] at huK
  obtain ⟨hu_cd, hu_flux, hu_dt⟩ := hu
  obtain ⟨huK_cd, huK_flux, huK_dt⟩ := huK
  let F : ℝ → Torus2Pi d → ℝ := fun t x ↦ (1 / 2 : ℝ) * (u t x - uK t x) ^ 2
  let F' : ℝ → Torus2Pi d → ℝ := fun t x ↦
    (u t x - uK t x) * (scalarADRRhs a D r (u t) x - projectedADRRhs a D r K (uK t) x)
  have hF'_c : ContinuousOn (fun p : ℝ × Torus2Pi d ↦ F' p.1 p.2) (Set.Ioo 0 T ×ˢ Set.univ) :=
    (hu_c.sub huK_c).mul (hurhs_c.sub huKrhs_c)
  have hF_c : ∀ t ∈ Set.Ioo 0 T, Continuous (F t) := fun t ht ↦
    continuous_const.mul (((hu_cd t (Set.Ioo_subset_Icc_self ht)).continuous.sub
      (huK_cd t (Set.Ioo_subset_Icc_self ht)).continuous).pow 2)
  have hd : ∀ t ∈ Set.Ioo 0 T, ∀ x, HasDerivAt (fun s ↦ F s x) (F' t x) t := by
    intro t ht x
    have hdiff := (hu_dt t (Set.Ioo_subset_Ioc_self ht) x).sub
      (huK_dt t (Set.Ioo_subset_Ioc_self ht) x)
    convert (hdiff.pow 2).const_mul (1 / 2 : ℝ) using 1
    dsimp [F']; ring
  have hl := hasDerivAt_torusMass (isOpen_Ioo.mem_nhds ht₀) hF_c hF'_c hd
  have hleft : (fun t ↦ torusMass (F t)) =
      fun t ↦ (1 / 2 : ℝ) * ∫ x : Torus2Pi d, (u t x - uK t x) ^ 2 ∂torusMeasure d := by
    ext t; rw [torusMass_def]; dsimp [F]; rw [integral_const_mul]
  rw [hleft] at hl
  convert hl using 1
  rw [torusMass_def]
  have hi₀ := Set.Ioo_subset_Icc_self ht₀
  have hu2 := hu_cd t₀ hi₀
  have huK2 := huK_cd t₀ hi₀
  have hflux1 : ∀ j, TorusContDiff 1 fun x ↦ a (u t₀ x) j * u t₀ x -
      a (cubeProjFun K (uK t₀) x) j * uK t₀ x := fun j ↦ by
    have h1 := hu_flux t₀ hi₀ j
    have h2 : TorusContDiff 1 fun x ↦ (-1 : ℝ) * (a (cubeProjFun K (uK t₀) x) j * uK t₀ x) :=
      (huK_flux t₀ hi₀ j).const_mul (-1 : ℝ)
    simpa only [sub_eq_add_neg, neg_one_mul] using h1.add h2
  have he_cd : TorusContDiff 1 (fun x ↦ u t₀ x - uK t₀ x) := by
    have h2 : TorusContDiff 1 fun x ↦ (-1 : ℝ) * uK t₀ x :=
      (huK2.of_le (by norm_num)).const_mul (-1 : ℝ)
    simpa only [sub_eq_add_neg, neg_one_mul] using (hu2.of_le (by norm_num)).add h2
  have hpt : (fun x : Torus2Pi d ↦ F' t₀ x) = fun x ↦
      (torusDiv (fun y j ↦ a (u t₀ y) j * u t₀ y - a (cubeProjFun K (uK t₀) y) j * uK t₀ y) x *
        (u t₀ x - uK t₀ x)) +
      (D * ((u t₀ x - uK t₀ x) * torusLaplacian (fun y ↦ u t₀ y - uK t₀ y) x) +
        (u t₀ x - uK t₀ x) * (r (u t₀ x) * u t₀ x - r (cubeProjFun K (uK t₀) x) * uK t₀ x)) := by
    ext x
    dsimp [F']
    rw [scalarADRRhs_def, projectedADRRhs_def,
      torusDiv_sub (hu_flux t₀ hi₀) (huK_flux t₀ hi₀) x, torusLaplacian_sub_eq hu2 huK2 x]
    ring
  have he2 : TorusContDiff 2 fun y : Torus2Pi d ↦ u t₀ y - uK t₀ y := by
    have h2 : TorusContDiff 2 fun x ↦ (-1 : ℝ) * uK t₀ x := huK2.const_mul (-1 : ℝ)
    simpa only [sub_eq_add_neg, neg_one_mul] using hu2.add h2
  have hc1 : Integrable (fun x : Torus2Pi d ↦
      torusDiv (fun y j ↦ a (u t₀ y) j * u t₀ y - a (cubeProjFun K (uK t₀) y) j * uK t₀ y) x *
        (u t₀ x - uK t₀ x)) (torusMeasure d) :=
    int_cont_torus ((continuous_torusDiv hflux1).mul he_cd.continuous)
  have hc2 : Integrable (fun x : Torus2Pi d ↦
      D * ((u t₀ x - uK t₀ x) * torusLaplacian (fun y ↦ u t₀ y - uK t₀ y) x))
      (torusMeasure d) :=
    int_cont_torus ((continuous_const (y := D)).mul (he_cd.continuous.mul
      (continuous_torusLaplacian he2)))
  have hc3 := int_cont_torus (he_cd.continuous.mul
    ((((hurhs_c.comp_continuous (continuous_const.prodMk continuous_id)
      fun y ↦ ⟨ht₀, Set.mem_univ y⟩).sub
      (huKrhs_c.comp_continuous (continuous_const.prodMk continuous_id)
        fun y ↦ ⟨ht₀, Set.mem_univ y⟩)).sub
      (continuous_torusDiv hflux1)).sub ((continuous_const (y := D)).mul
        (continuous_torusLaplacian he2))))
  have hc3' : Integrable (fun x : Torus2Pi d ↦
      (u t₀ x - uK t₀ x) * (r (u t₀ x) * u t₀ x - r (cubeProjFun K (uK t₀) x) * uK t₀ x))
      (torusMeasure d) := by
    refine hc3.congr (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply, id_eq]
    rw [scalarADRRhs_def, projectedADRRhs_def,
      torusDiv_sub (hu_flux t₀ hi₀) (huK_flux t₀ hi₀) x, torusLaplacian_sub_eq hu2 huK2 x]
    ring
  have hc23 : Integrable (fun x : Torus2Pi d ↦
      D * ((u t₀ x - uK t₀ x) * torusLaplacian (fun y ↦ u t₀ y - uK t₀ y) x) +
        (u t₀ x - uK t₀ x) * (r (u t₀ x) * u t₀ x - r (cubeProjFun K (uK t₀) x) * uK t₀ x))
      (torusMeasure d) := hc2.add hc3'
  rw [hpt, integral_add hc1 hc23, integral_add hc2 hc3',
    integral_torusDiv_mul _ _ hflux1 he_cd, integral_const_mul,
    prop32EnergyRhs, prop32AdvectionTerm, prop32DiffusionTerm, prop32ReactionTerm]
  simp only [mul_comm]
  ring

/-- Explicit `(m, K, u, u_K)`-independent Gronwall prefactor `C_T > 0` for Proposition 3
(`prop:u_u_K`, `main.tex:933-945`), depending only on dimension `d`, diffusivity `D`,
horizon `T`, coefficient bound `C_blip`, and `L^∞` bound `M_u`. -/
def prop32GronwallConst (d : ℕ) (D T C_blip M_u : ℝ) : ℝ :=
  let A_adv : ℝ := (d : ℝ) * C_blip * (M_u + 1)
  let ε : ℝ := D / (A_adv + 1)
  let α : ℝ := 2 * (A_adv / ε) + C_blip * (2 + 2 * M_u)
  let β : ℝ := A_adv / ε + C_blip * M_u
  max 1 (2 * β) * Real.exp (2 * α * T)

/-- Strict positivity of `prop32GronwallConst`. -/
theorem prop32GronwallConst_pos (d : ℕ) (D T C_blip M_u : ℝ) :
    0 < prop32GronwallConst d D T C_blip M_u := by
  dsimp only [prop32GronwallConst]
  exact mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) (Real.exp_pos _)

/-- **Proposition 3 (`prop:u_u_K`, `main.tex:933-945`)**: For classical periodic solutions `u`
(of Eq. (2)) and `u_K` (of Eq. (20)) on `[0, T]` (`T > 0`, `K ≥ 1`) with bounded Lipschitz
coefficients `a, r`, diffusion `D > 0`, `‖u(t, ·)‖_{L^∞} ≤ M_u`, and `u(t, ·) ∈ H^m(𝕋^d)`,
`‖u(t) - u_K(t)‖_{L²}² ≤ C_T (‖u(0) - u_K(0)‖_{L²}² + K^{-2m} ∫_0^t ‖u(s)‖_{H^m}² ds)` with
explicit `(m, K, u, u_K)`-independent constant `C_T = prop32GronwallConst d D T C_blip M_u`. -/
theorem prop_u_u_K {d m K : ℕ} (hK : 1 ≤ K) {a : ℝ → Fin d → ℝ} {D : ℝ} (hD : 0 < D)
    {r : ℝ → ℝ} {T C_blip M_u : ℝ} (hT : 0 < T) (hC : 0 ≤ C_blip) (hM : 0 ≤ M_u)
    (ha_bd : ∀ z j, |a z j| ≤ C_blip) (ha_lip : ∀ y z j, |a y j - a z j| ≤ C_blip * |y - z|)
    (hr_bd : ∀ z, |r z| ≤ C_blip) (hr_lip : ∀ y z, |r y - r z| ≤ C_blip * |y - z|)
    {u uK : ℝ → Torus2Pi d → ℝ} (hu : IsScalarADRSolution a D r T u)
    (huK : IsProjectedADRSolution a D r K T uK)
    (hu_m : ∀ t, TorusContDiff m (u t))
    (hu_m_c : ContinuousOn (fun t ↦ ‖smoothToFracSobolev (hu_m t)‖ ^ 2) (Set.Icc 0 T))
    (hu_inf : ∀ t ∈ Set.Icc 0 T, ∀ x, |u t x| ≤ M_u)
    (hu_c : ContinuousOn (fun p : ℝ × Torus2Pi d ↦ u p.1 p.2) (Set.Icc 0 T ×ˢ Set.univ))
    (huK_c : ContinuousOn (fun p : ℝ × Torus2Pi d ↦ uK p.1 p.2) (Set.Icc 0 T ×ˢ Set.univ))
    (hurhs_c : ContinuousOn (fun p : ℝ × Torus2Pi d ↦ scalarADRRhs a D r (u p.1) p.2)
      (Set.Ioo 0 T ×ˢ Set.univ))
    (huKrhs_c : ContinuousOn (fun p : ℝ × Torus2Pi d ↦ projectedADRRhs a D r K (uK p.1) p.2)
      (Set.Ioo 0 T ×ˢ Set.univ)) :
    let C_T := prop32GronwallConst d D T C_blip M_u
    ∀ t ∈ Set.Icc 0 T,
      (∫ x : Torus2Pi d, (u t x - uK t x) ^ 2 ∂torusMeasure d) ≤
        C_T * ((∫ x : Torus2Pi d, (u 0 x - uK 0 x) ^ 2 ∂torusMeasure d) +
          (K : ℝ) ^ (-2 * (m : ℝ)) *
            ∫ s in (0 : ℝ)..t, ‖smoothToFracSobolev (hu_m s)‖ ^ 2) := by
  intro C_T t ht
  let A_adv : ℝ := (d : ℝ) * C_blip * (M_u + 1)
  let ε : ℝ := D / (A_adv + 1)
  let α : ℝ := 2 * (A_adv / ε) + C_blip * (2 + 2 * M_u)
  let β : ℝ := A_adv / ε + C_blip * M_u
  have hε : 0 < ε := by dsimp [ε, A_adv]; positivity
  have hα : 0 ≤ α := by dsimp [α, A_adv]; positivity
  have hβ : 0 ≤ β := by dsimp [β, A_adv]; positivity
  let η : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ∫ x : Torus2Pi d, (u s x - uK s x) ^ 2 ∂torusMeasure d
  let g : ℝ → ℝ := fun s ↦
    β * ((K : ℝ) ^ (-2 * (m : ℝ)) * ‖smoothToFracSobolev (hu_m s)‖ ^ 2)
  have hη_c : ContinuousOn η (Set.Icc 0 T) := by
    have hmass := continuousOn_torusMass (u := fun s x ↦ (u s x - uK s x) ^ 2)
      ((hu_c.sub huK_c).pow 2)
    have hmul : ContinuousOn (fun s ↦ (1 / 2 : ℝ) * torusMass (fun x ↦ (u s x - uK s x) ^ 2))
        (Set.Icc 0 T) := continuousOn_const.mul hmass
    simpa only [η, torusMass_def] using hmul
  have hg_c : ContinuousOn g (Set.Icc 0 T) :=
    continuousOn_const.mul (continuousOn_const.mul hu_m_c)
  have hg_nonneg : ∀ s ∈ Set.Icc 0 T, 0 ≤ g s := fun s _ ↦ by
    dsimp [g]; positivity
  have hη0 : 0 ≤ η 0 :=
    mul_nonneg (by positivity) (integral_nonneg fun x ↦ sq_nonneg _)
  have hu_copy := hu
  have huK_copy := huK
  rw [isScalarADRSolution_def] at hu_copy
  rw [isProjectedADRSolution_def] at huK_copy
  obtain ⟨hu_cd, _, _⟩ := hu_copy
  obtain ⟨huK_cd, _, _⟩ := huK_copy
  have hη_d : ∀ s ∈ Set.Ioo 0 T, ∃ dη : ℝ, HasDerivAt η dη s ∧ dη ≤ (2 * α) * η s + g s := by
    intro s hs
    have hi := Set.Ioo_subset_Icc_self hs
    refine ⟨prop32EnergyRhs a D r K (u s) (uK s),
      hasDerivAt_half_l2_err_sq hu huK (hu_c.mono (Set.prod_mono Set.Ioo_subset_Icc_self
        Set.Subset.rfl)) (huK_c.mono (Set.prod_mono Set.Ioo_subset_Icc_self Set.Subset.rfl))
        hurhs_c huKrhs_c hs, ?_⟩
    have hsp := prop32_spatial_energy_bound hK hD hC hM ha_bd ha_lip hr_bd hr_lip
      (hu_m s) (hu_cd s hi) (huK_cd s hi) (hu_inf s hi)
    have h2α : (2 * α) * η s = α * ∫ x : Torus2Pi d, (u s x - uK s x) ^ 2 ∂torusMeasure d := by
      dsimp [η]; ring
    dsimp only [α, β, ε, A_adv, g] at *
    linarith
  have hgron := gronwall_nonneg_bound hT (by positivity) hη0 hη_c hg_c hg_nonneg hη_d t ht
  have hint_g : (∫ s in (0 : ℝ)..t, g s) =
      β * ((K : ℝ) ^ (-2 * (m : ℝ)) * ∫ s in (0 : ℝ)..t, ‖smoothToFracSobolev (hu_m s)‖ ^ 2) := by
    dsimp [g]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hint_g] at hgron
  dsimp [η] at *
  have hpos_int : 0 ≤ (K : ℝ) ^ (-2 * (m : ℝ)) *
      ∫ s in (0 : ℝ)..t, ‖smoothToFracSobolev (hu_m s)‖ ^ 2 :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg ht.1 fun s _ ↦ sq_nonneg _)
  have h2β : 2 * β ≤ max 1 (2 * β) := le_max_right 1 (2 * β)
  have h1 : 1 ≤ max 1 (2 * β) := le_max_left 1 (2 * β)
  calc (∫ x : Torus2Pi d, (u t x - uK t x) ^ 2 ∂torusMeasure d)
      ≤ Real.exp (2 * α * T) * ((∫ x : Torus2Pi d, (u 0 x - uK 0 x) ^ 2 ∂torusMeasure d) +
          (2 * β) * ((K : ℝ) ^ (-2 * (m : ℝ)) *
            ∫ s in (0 : ℝ)..t, ‖smoothToFracSobolev (hu_m s)‖ ^ 2)) := by linarith
    _ ≤ Real.exp (2 * α * T) *
          (max 1 (2 * β) * (∫ x : Torus2Pi d, (u 0 x - uK 0 x) ^ 2 ∂torusMeasure d) +
            max 1 (2 * β) * ((K : ℝ) ^ (-2 * (m : ℝ)) *
              ∫ s in (0 : ℝ)..t, ‖smoothToFracSobolev (hu_m s)‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Real.exp_pos _).le
        · exact le_mul_of_one_le_left (integral_nonneg fun x ↦ sq_nonneg _) h1
        · exact mul_le_mul_of_nonneg_right h2β hpos_int
    _ = C_T * ((∫ x : Torus2Pi d, (u 0 x - uK 0 x) ^ 2 ∂torusMeasure d) +
          (K : ℝ) ^ (-2 * (m : ℝ)) *
            ∫ s in (0 : ℝ)..t, ‖smoothToFracSobolev (hu_m s)‖ ^ 2) := by
        dsimp only [C_T, prop32GronwallConst, A_adv, ε, α, β]
        ring

/-- **Uniform-constant Proposition 3 (`prop:u_u_K`, `main.tex:933-945`)**: quantifies `(m, K)`
and `(u, u_K)` (together with all solution and regularity hypotheses) strictly inside `∃ C_T > 0`,
making explicit that `C_T` is independent of `(m, K, u, u_K)`. -/
theorem prop_u_u_K_uniform {d : ℕ} {a : ℝ → Fin d → ℝ} {D : ℝ} (hD : 0 < D)
    {r : ℝ → ℝ} {T C_blip M_u : ℝ} (hT : 0 < T) (hC : 0 ≤ C_blip) (hM : 0 ≤ M_u)
    (ha_bd : ∀ z j, |a z j| ≤ C_blip) (ha_lip : ∀ y z j, |a y j - a z j| ≤ C_blip * |y - z|)
    (hr_bd : ∀ z, |r z| ≤ C_blip) (hr_lip : ∀ y z, |r y - r z| ≤ C_blip * |y - z|) :
    ∃ C_T > 0, ∀ {m K : ℕ}, 1 ≤ K → ∀ {u uK : ℝ → Torus2Pi d → ℝ},
      IsScalarADRSolution a D r T u →
      IsProjectedADRSolution a D r K T uK →
      ∀ (hu_m : ∀ t, TorusContDiff m (u t)),
        ContinuousOn (fun t ↦ ‖smoothToFracSobolev (hu_m t)‖ ^ 2) (Set.Icc 0 T) →
        (∀ t ∈ Set.Icc 0 T, ∀ x, |u t x| ≤ M_u) →
        ContinuousOn (fun p : ℝ × Torus2Pi d ↦ u p.1 p.2) (Set.Icc 0 T ×ˢ Set.univ) →
        ContinuousOn (fun p : ℝ × Torus2Pi d ↦ uK p.1 p.2) (Set.Icc 0 T ×ˢ Set.univ) →
        ContinuousOn (fun p : ℝ × Torus2Pi d ↦ scalarADRRhs a D r (u p.1) p.2)
          (Set.Ioo 0 T ×ˢ Set.univ) →
        ContinuousOn (fun p : ℝ × Torus2Pi d ↦ projectedADRRhs a D r K (uK p.1) p.2)
          (Set.Ioo 0 T ×ˢ Set.univ) →
        ∀ t ∈ Set.Icc 0 T,
          (∫ x : Torus2Pi d, (u t x - uK t x) ^ 2 ∂torusMeasure d) ≤
            C_T * ((∫ x : Torus2Pi d, (u 0 x - uK 0 x) ^ 2 ∂torusMeasure d) +
              (K : ℝ) ^ (-2 * (m : ℝ)) *
                ∫ s in (0 : ℝ)..t, ‖smoothToFracSobolev (hu_m s)‖ ^ 2) := by
  refine ⟨prop32GronwallConst d D T C_blip M_u, prop32GronwallConst_pos d D T C_blip M_u, ?_⟩
  exact fun {m K} hK {u uK} hu huK hu_m hu_m_c hu_inf hu_c huK_c hurhs_c huKrhs_c t ht ↦
    prop_u_u_K hK hD hT hC hM ha_bd ha_lip hr_bd hr_lip
      hu huK hu_m hu_m_c hu_inf hu_c huK_c hurhs_c huKrhs_c t ht

/-- **Counterexample to $L^\infty$-uniformity in Proposition 3**: on `Torus2Pi 1` with `D = 1`,
`a ≡ 0`, and smooth `1`-Lipschitz reaction `r(z) = sin z` (`|r(z)| ≤ 1`), for every prescribed
rate `C > 0` there exist `n : ℕ` and spatially constant classical solutions `u(t, x) ≡ 2π n`
(of Eq. (2)) and `u_K(t, x) ≡ y(t)` (of Eq. (20), so `(I - 𝒫_K)u = 0`) whose instantaneous
relative `L²` error growth rate at `t = 0` exceeds `C`. -/
theorem prop_u_u_K_requires_linfty_bound (C : ℝ) :
    ∃ (n : ℕ) (δ : ℝ), 0 < δ ∧
      let u₀ : Torus2Pi 1 → ℝ := fun _ ↦ 2 * Real.pi * (n : ℝ)
      let uK₀ : Torus2Pi 1 → ℝ := fun _ ↦ 2 * Real.pi * (n : ℝ) + δ
      (∀ z : ℝ, |Real.sin z| ≤ 1) ∧ LipschitzWith 1 Real.sin ∧
      cubeProjFun 0 u₀ = u₀ ∧ cubeProjFun 0 uK₀ = uK₀ ∧
      C * (∫ x : Torus2Pi 1, (u₀ x - uK₀ x) ^ 2 ∂torusMeasure 1) <
        2 * prop32EnergyRhs (d := 1) (fun _ _ ↦ 0) 1 Real.sin 0 u₀ uK₀ := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((|C| + 4) / (2 * Real.pi))
  refine ⟨n, Real.pi / 2, by positivity, ?_⟩
  intro u₀ uK₀
  have hconst_proj : ∀ c : ℝ, cubeProjFun 0 (fun _ : Torus2Pi 1 ↦ c) = fun _ ↦ c := by
    intro c
    ext x
    rw [cubeProjFun_def]
    have h0 : cubeModes 1 0 = {fun _ : Fin 1 ↦ (0 : ℤ)} := by
      ext k; simp only [mem_cubeModes_iff, Finset.mem_singleton, Nat.cast_zero, abs_nonpos_iff]
      constructor
      · intro h; ext i; fin_cases i; exact h 0
      · intro h i; rw [h]
    rw [h0, Finset.sum_singleton, cubeTrigCoeff_def]
    have htrig0 : (realTrigProd (fun _ : Fin 1 ↦ (0 : ℤ))) =
        fun _ : Torus2Pi 1 ↦ (Real.sqrt (2 * Real.pi))⁻¹ := by
      ext z; simp [realTrigProd_def, realTrig1D_def]
    simp_rw [htrig0]
    rw [integral_const, measureReal_def, torusMeasure_univ,
      ENNReal.toReal_ofReal (by positivity), pow_one, smul_eq_mul]
    have hsq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
    have hne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    field_simp [hne]; rw [hsq]; ring
  refine ⟨Real.abs_sin_le_one, Real.lipschitzWith_sin, hconst_proj _, hconst_proj _, ?_⟩
  have herr_l2 : (∫ x : Torus2Pi 1, (u₀ x - uK₀ x) ^ 2 ∂torusMeasure 1) =
      (Real.pi / 2) ^ 2 * (2 * Real.pi) := by
    have hpt : (fun x : Torus2Pi 1 ↦ (u₀ x - uK₀ x) ^ 2) = fun _ ↦ (Real.pi / 2) ^ 2 := by
      ext x; dsimp [u₀, uK₀]; ring
    rw [hpt, integral_const, measureReal_def, torusMeasure_univ,
      ENNReal.toReal_ofReal (by positivity), pow_one, smul_eq_mul, mul_comm]
  have hsin_val : Real.sin (2 * Real.pi * (n : ℝ) + Real.pi / 2) = 1 := by
    rw [add_comm, show 2 * Real.pi * (n : ℝ) = (n : ℝ) * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hrhs_val : prop32EnergyRhs (d := 1) (fun _ _ ↦ 0) 1 Real.sin 0 u₀ uK₀ =
      (Real.pi / 2) * (2 * Real.pi * (n : ℝ) + Real.pi / 2) * (2 * Real.pi) := by
    rw [prop32EnergyRhs, prop32AdvectionTerm, prop32DiffusionTerm, prop32ReactionTerm, hconst_proj]
    have h1 : (∫ x : Torus2Pi 1, ∑ j : Fin 1,
          torusGrad (fun y ↦ u₀ y - uK₀ y) x j * ((0 : ℝ) * u₀ x - (0 : ℝ) * uK₀ x)
          ∂torusMeasure 1) = 0 := by simp
    have h2 : (∫ x : Torus2Pi 1, (u₀ x - uK₀ x) *
          torusLaplacian (fun y ↦ u₀ y - uK₀ y) x ∂torusMeasure 1) = 0 := by
      have hlap : ∀ x : Torus2Pi 1, torusLaplacian (fun y ↦ u₀ y - uK₀ y) x = 0 := fun x ↦ by
        have hconst : (fun y : Torus2Pi 1 ↦ u₀ y - uK₀ y) = fun _ ↦ -(Real.pi / 2) := by
          ext y; dsimp [u₀, uK₀]; ring
        rw [hconst, torusLaplacian_const]
      simp [hlap]
    have h3 : (∫ x : Torus2Pi 1, (u₀ x - uK₀ x) *
          (Real.sin (u₀ x) * u₀ x - Real.sin (uK₀ x) * uK₀ x) ∂torusMeasure 1) =
        (Real.pi / 2) * (2 * Real.pi * (n : ℝ) + Real.pi / 2) * (2 * Real.pi) := by
      have hpt : (fun x : Torus2Pi 1 ↦ (u₀ x - uK₀ x) *
            (Real.sin (u₀ x) * u₀ x - Real.sin (uK₀ x) * uK₀ x)) =
          fun _ ↦ (Real.pi / 2) * (2 * Real.pi * (n : ℝ) + Real.pi / 2) := by
        ext x; dsimp [u₀, uK₀]
        have hsin0 : Real.sin (2 * Real.pi * (n : ℝ)) = 0 := by
          have h0 := Real.sin_add_nat_mul_two_pi 0 n
          simpa [mul_comm] using h0
        rw [hsin0, hsin_val]; ring
      rw [hpt, integral_const, measureReal_def, torusMeasure_univ,
        ENNReal.toReal_ofReal (by positivity), pow_one, smul_eq_mul, mul_comm]
    rw [h1, h2, h3]; ring
  rw [herr_l2, hrhs_val]
  have hn_ineq : |C| + 4 < 2 * Real.pi * (n : ℝ) := by
    rw [div_lt_iff₀ (by positivity)] at hn
    linarith
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  have hvol_pos : 0 < (Real.pi / 2) ^ 2 * (2 * Real.pi) := by positivity
  have hC_mul : C * ((Real.pi / 2) ^ 2 * (2 * Real.pi)) ≤
      |C| * ((Real.pi / 2) ^ 2 * (2 * Real.pi)) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) hvol_pos.le
  have hstep : |C| * ((Real.pi / 2) ^ 2 * (2 * Real.pi)) <
      2 * ((Real.pi / 2) * (2 * Real.pi * (n : ℝ) + Real.pi / 2) * (2 * Real.pi)) := by
    have hfactor : 2 * ((Real.pi / 2) * (2 * Real.pi * (n : ℝ) + Real.pi / 2) * (2 * Real.pi)) -
        |C| * ((Real.pi / 2) ^ 2 * (2 * Real.pi)) =
        (Real.pi / 2) * (2 * Real.pi) * (2 * (2 * Real.pi * (n : ℝ) + Real.pi / 2) -
          |C| * (Real.pi / 2)) := by ring
    have hpos_pref : 0 < (Real.pi / 2) * (2 * Real.pi) := by positivity
    have hinner : 0 < 2 * (2 * Real.pi * (n : ℝ) + Real.pi / 2) - |C| * (Real.pi / 2) := by
      have h1 : |C| * (Real.pi / 2) ≤ |C| * 2 := by
        nlinarith [abs_nonneg C, show Real.pi / 2 ≤ 2 by linarith [Real.pi_le_four]]
      linarith [Real.pi_pos]
    linarith [mul_pos hpos_pref hinner]
  linarith

end Proposition32

end Papers.arxiv_2510_27615
