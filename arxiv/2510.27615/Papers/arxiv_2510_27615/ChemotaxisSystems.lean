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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Papers.arxiv_2510_27615.FourierTorus
public import Papers.arxiv_2510_27615.StochasticBranching

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Scalar ADR Systems, Operator Splitting, Keller–Segel Extensions, and Analytical Benchmarks

Formalizes continuum PDEs, mass normalization, Lie–Trotter splitting, Kolmogorov forward matching,
torus-coupled particle steps, two-species Keller–Segel systems, and Section 5 benchmarks from
Lyu and Lei (`arXiv:2510.27615v3`), proved under standard Lean axioms.

## Main declarations

* Scalar ADR & mass: `scalarADRRhs`, `IsScalarADRSolution`, `torusMass`, `rescaledAdvection`,
  `rescaledReaction`, `isScalarADRSolution_normalized_iff`, `hasDerivAt_torusMass`,
  `hasDerivAt_torusMass_isScalarADRSolution`, `torusMass_conserved_of_reaction_zero`.
* Splitting & particles: `adrAdvDiffOp`, `adrReactionOp`, `integral_adrAdvDiffOp_eq_zero`,
  `frozenReactionFlow`, `lieTrotter_local_error_le`, `lieTrotter_isBigO`, `lieTrotter_clm_isBigO`,
  `euclideanToTorus2Pi`, `kolmogorovForwardTorus`, `kolmogorovForwardTorus_eq_advDiff`,
  `integral_kolmogorovForwardTorus_mul`, `sbmTorusPropagate`, `sbmTorusNextParticles`,
  `sbmTorusStep`, `integral_sbmTorusStep`.
* Keller–Segel & benchmarks: `IsKellerSegelSolution`, `ksAdvDiffU`, `ksAdvDiffV`, `ksReactionU`,
  `ksReactionV`, `IsNormalizedKellerSegelSolution`, `isKellerSegelSolution_normalized_iff`,
  `kolmogorovForwardTorus_ks_match_u`, `kolmogorovForwardTorus_ks_match_v`,
  `ks_unscaled_reaction_discrepancy`, `ks_sigma_one_diffusion_discrepancy`,
  `ks_drift_sign_discrepancy`, `allenCahnReaction`, `allenCahnIC`, `torusMass_allenCahnIC`,
  `case2U0`, `case2V0`, `case2_cell_mass_conserved`, `case2_chemical_mass_ode`,
  `case2_chemical_mass_exact`, `case4Chi`, `case4ChiPerDensity`, `lipschitzWith_case4Chi`,
  `lipschitzWith_case4ChiPerDensity`.

## Source correspondence & formalization notes

* Sections 2.1–2.3 & Algorithm 4 (`equ:reaction-diffusion`, `equ:normalized_diffusion_reaction`,
  `alg:linear`), Section 4 & Algorithm 5 (`sec:extension`, `alg:ks`), Section 5 (`eq:ac_pde`,
  `eq:ac_ic`, `equ:case1`, `equ:nonliear`).
* Formalization notes (Section 4, `arXiv:2510.27615v3`): omitted `Z_u, Z_v` division on
  reaction terms (`ks_unscaled_reaction_discrepancy`), `\sigma_u = \sigma_v = 1` vs `\sqrt{2}`
  (`ks_sigma_one_diffusion_discrepancy`), and inverted chemotactic drift sign
  (`ks_drift_sign_discrepancy`).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Metric ProbabilityTheory Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2510_27615

/-! ### 1. Torus Smoothness, Calculus Helpers, and Periodic Trigonometric Profiles -/

section TorusCalculusHelpers

/-- Constant functions are `TorusContDiff n` for every `n : ℕ∞`. -/
theorem torusContDiff_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    (n : ℕ∞) (c : E) : TorusContDiff n (fun _ : Torus2Pi d ↦ c) := by
  rw [torusContDiff_def, show torusLift (fun _ : Torus2Pi d ↦ c) = fun _ ↦ c from
    funext fun _ ↦ by rw [torusLift_def]]; exact contDiff_const

/-- `TorusContDiff` is monotone downward in the smoothness order. -/
theorem TorusContDiff.of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    {m n : ℕ∞} {f : Torus2Pi d → E} (hf : TorusContDiff n f) (hmn : m ≤ n) :
    TorusContDiff m f := by
  rw [torusContDiff_def] at hf ⊢; exact hf.of_le (WithTop.coe_le_coe.2 hmn)

/-- Pointwise sums preserve `TorusContDiff n`. -/
theorem TorusContDiff.add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    {n : ℕ∞} {f g : Torus2Pi d → E} (hf : TorusContDiff n f) (hg : TorusContDiff n g) :
    TorusContDiff n (fun x ↦ f x + g x) := by
  rw [torusContDiff_def] at hf hg ⊢
  rw [show torusLift (fun x ↦ f x + g x) = fun x ↦ torusLift f x + torusLift g x from
    funext fun _ ↦ by simp only [torusLift_def]]; exact hf.add hg

private theorem torusContDiff_const_mul_iff {d : ℕ} {n : ℕ∞} {c : ℝ} (hc : c ≠ 0)
    (f : Torus2Pi d → ℝ) : TorusContDiff n (fun x ↦ c * f x) ↔ TorusContDiff n f :=
  ⟨fun h ↦ by simpa only [← mul_assoc, inv_mul_cancel₀ hc, one_mul] using h.const_mul c⁻¹,
   fun h ↦ h.const_mul c⟩

private theorem hasDerivAt_const_mul_iff {c : ℝ} (hc : c ≠ 0) {f : ℝ → ℝ} {d t : ℝ} :
    HasDerivAt (fun s ↦ c * f s) (c * d) t ↔ HasDerivAt f d t :=
  ⟨fun h ↦ by simpa only [← mul_assoc, inv_mul_cancel₀ hc, one_mul] using h.const_mul c⁻¹,
   fun h ↦ h.const_mul c⟩

private theorem int_cont {d : ℕ} {g : Torus2Pi d → ℝ} (hg : Continuous g) :
    Integrable g (torusMeasure d) := hg.integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem torusPartialDeriv_const {d : ℕ} (j : Fin d) (c : ℝ) (z : Torus2Pi d) :
    torusPartialDeriv j (fun _ : Torus2Pi d ↦ c) z = 0 := by
  rw [torusPartialDeriv_def, show torusLift (fun _ : Torus2Pi d ↦ c) = fun _ ↦ c from
    funext fun _ ↦ by rw [torusLift_def]]; simp

/-- First partial derivatives of a `TorusContDiff 2` function are `TorusContDiff 1`. -/
private theorem torusContDiff_torusPartialDeriv {d : ℕ} (j : Fin d) {f : Torus2Pi d → ℝ}
    (hf : TorusContDiff 2 f) : TorusContDiff 1 (torusPartialDeriv j f) := by
  rw [torusContDiff_def] at hf ⊢
  rw [show torusLift (torusPartialDeriv j f) =
      fun x ↦ fderiv ℝ (torusLift f) x (Pi.single j 1) from
    funext fun x ↦ by rw [torusLift_def, torusPartialDeriv_coe]]
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).contDiff.comp
    (ContDiff.fderiv_right (m := 1) hf (by norm_num))

/-- `torusGrad` commutes with constant scalar multiplication on `C¹` functions. -/
theorem torusGrad_const_mul {d : ℕ} (c : ℝ) {f : Torus2Pi d → ℝ} (hf : TorusContDiff 1 f)
    (x : Torus2Pi d) (j : Fin d) : torusGrad (fun w ↦ c * f w) x j = c * torusGrad f x j := by
  rw [torusGrad_def, torusGrad_def, torusPartialDeriv_const_mul j c hf x]

/-- `torusGrad` vanishes on constant functions. -/
theorem torusGrad_const {d : ℕ} (c : ℝ) (x : Torus2Pi d) (j : Fin d) :
    torusGrad (fun _ : Torus2Pi d ↦ c) x j = 0 := by rw [torusGrad_def, torusPartialDeriv_const]

/-- `torusDiv` vanishes on the zero vector field. -/
@[simp, grind =] theorem torusDiv_zero {d : ℕ} (x : Torus2Pi d) :
    torusDiv (fun _ : Torus2Pi d ↦ fun _ : Fin d ↦ (0 : ℝ)) x = 0 := by
  rw [torusDiv_def]; simp [torusPartialDeriv_const]

/-- `torusDiv` commutes with negation. -/
theorem torusDiv_neg {d : ℕ} (F : Torus2Pi d → Fin d → ℝ) (x : Torus2Pi d) :
    torusDiv (fun w j ↦ -F w j) x = -torusDiv F x := by
  rw [torusDiv_def, torusDiv_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [torusPartialDeriv_def, torusPartialDeriv_def,
    show torusLift (fun w ↦ -F w j) = -torusLift (fun w ↦ F w j) from
      funext fun _ ↦ by simp only [torusLift_def, Pi.neg_apply], fderiv_neg, neg_apply]

/-- `torusDiv` commutes with constant scalar multiplication on `C¹` vector fields. -/
theorem torusDiv_const_mul {d : ℕ} (c : ℝ) {F : Torus2Pi d → Fin d → ℝ}
    (hF : ∀ j, TorusContDiff 1 fun w ↦ F w j) (x : Torus2Pi d) :
    torusDiv (fun w j ↦ c * F w j) x = c * torusDiv F x := by
  rw [torusDiv_def, torusDiv_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ torusPartialDeriv_const_mul j c (hF j) x

/-- `torusDiv` preserves differences on `C¹` vector fields. -/
theorem torusDiv_sub {d : ℕ} {F G : Torus2Pi d → Fin d → ℝ}
    (hF : ∀ j, TorusContDiff 1 fun w ↦ F w j) (hG : ∀ j, TorusContDiff 1 fun w ↦ G w j)
    (x : Torus2Pi d) : torusDiv (fun w j ↦ F w j - G w j) x = torusDiv F x - torusDiv G x := by
  rw [torusDiv_def, torusDiv_def, torusDiv_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hF' := hF j; have hG' := hG j; rw [torusContDiff_def] at hF' hG'
  rw [torusPartialDeriv_def, torusPartialDeriv_def, torusPartialDeriv_def,
    show torusLift (fun w ↦ F w j - G w j) = torusLift (fun w ↦ F w j) - torusLift (fun w ↦ G w j)
      from funext fun _ ↦ by simp only [torusLift_def, Pi.sub_apply],
    fderiv_sub (hF'.differentiable (by norm_num) _) (hG'.differentiable (by norm_num) _), sub_apply]

/-- `torusLaplacian` vanishes on constant functions. -/
theorem torusLaplacian_const {d : ℕ} (c : ℝ) (x : Torus2Pi d) :
    torusLaplacian (fun _ : Torus2Pi d ↦ c) x = 0 := by
  rw [torusLaplacian_def]; exact Finset.sum_eq_zero fun j _ ↦ by
    rw [show torusPartialDeriv j (fun _ : Torus2Pi d ↦ c) = fun _ ↦ 0 from
      funext fun w ↦ torusPartialDeriv_const j c w, torusPartialDeriv_const]

/-- `torusLaplacian` commutes with constant scalar multiplication on `C²` functions. -/
theorem torusLaplacian_const_mul {d : ℕ} (c : ℝ) {f : Torus2Pi d → ℝ} (hf : TorusContDiff 2 f)
    (x : Torus2Pi d) : torusLaplacian (fun w ↦ c * f w) x = c * torusLaplacian f x := by
  rw [torusLaplacian_def, torusLaplacian_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [show torusPartialDeriv j (fun w ↦ c * f w) =
      fun w ↦ c * torusPartialDeriv j f w from funext fun w ↦ torusPartialDeriv_const_mul j c
      (hf.of_le (by norm_num)) w, torusPartialDeriv_const_mul j c
      (torusContDiff_torusPartialDeriv j hf) x]

/-- `torusLaplacian` is additive on `C²` functions. -/
theorem torusLaplacian_add {d : ℕ} {f g : Torus2Pi d → ℝ}
    (hf : TorusContDiff 2 f) (hg : TorusContDiff 2 g) (x : Torus2Pi d) :
    torusLaplacian (fun w ↦ f w + g w) x = torusLaplacian f x + torusLaplacian g x := by
  have ha {u v : Torus2Pi d → ℝ} (hu : TorusContDiff 1 u) (hv : TorusContDiff 1 v) j z :
      torusPartialDeriv j (fun w ↦ u w + v w) z =
        torusPartialDeriv j u z + torusPartialDeriv j v z := by
    rw [torusContDiff_def] at hu hv; rw [torusPartialDeriv_def, torusPartialDeriv_def,
      torusPartialDeriv_def, show torusLift (fun w ↦ u w + v w) = torusLift u + torusLift v from
        funext fun _ ↦ by simp only [torusLift_def, Pi.add_apply],
      fderiv_add (hu.differentiable (by norm_num) _) (hv.differentiable (by norm_num) _), add_apply]
  rw [torusLaplacian_def, torusLaplacian_def, torusLaplacian_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [show torusPartialDeriv j (fun w ↦ f w + g w) =
      fun w ↦ torusPartialDeriv j f w + torusPartialDeriv j g w from funext fun w ↦ ha
      (hf.of_le (by norm_num)) (hg.of_le (by norm_num)) j w,
    ha (torusContDiff_torusPartialDeriv j hf) (torusContDiff_torusPartialDeriv j hg) j x]

/-- `torusDiv F` is continuous whenever every component `F · j` is `C¹` on `Torus2Pi d`. -/
theorem continuous_torusDiv {d : ℕ} {F : Torus2Pi d → Fin d → ℝ}
    (hF : ∀ j, TorusContDiff 1 fun w ↦ F w j) : Continuous (torusDiv F) := by
  rw [show torusDiv F = fun x ↦ ∑ j : Fin d, torusPartialDeriv j (fun w ↦ F w j) x from
    funext fun x ↦ torusDiv_def F x]
  exact continuous_finsetSum Finset.univ fun j _ ↦ continuous_torusPartialDeriv j (hF j)

/-- `torusLaplacian f` is continuous whenever `f` is `C²` on `Torus2Pi d`. -/
theorem continuous_torusLaplacian {d : ℕ} {f : Torus2Pi d → ℝ} (hf : TorusContDiff 2 f) :
    Continuous (torusLaplacian f) := by
  rw [show torusLaplacian f = fun x ↦ ∑ j : Fin d, torusPartialDeriv j (torusPartialDeriv j f) x
      from funext fun x ↦ torusLaplacian_def f x]
  exact continuous_finsetSum Finset.univ fun j _ ↦
    continuous_torusPartialDeriv j (torusContDiff_torusPartialDeriv j hf)

/-- The integral of `torusDiv F` over `Torus2Pi d` vanishes for every `C¹` vector field `F`. -/
theorem integral_torusDiv_eq_zero {d : ℕ} (F : Torus2Pi d → Fin d → ℝ)
    (hF : ∀ j, TorusContDiff 1 fun w ↦ F w j) :
    ∫ x : Torus2Pi d, torusDiv F x ∂torusMeasure d = 0 := by
  simpa [torusGrad_const] using integral_torusDiv_mul F (fun _ ↦ 1) hF (torusContDiff_const 1 1)

/-- The integral of `torusLaplacian f` over `Torus2Pi d` vanishes for every `C²` function `f`. -/
theorem integral_torusLaplacian_eq_zero {d : ℕ} (f : Torus2Pi d → ℝ) (hf : TorusContDiff 2 f) :
    ∫ x : Torus2Pi d, torusLaplacian f x ∂torusMeasure d = 0 := by
  simpa [torusGrad_const] using integral_torusLaplacian_mul f _ hf (torusContDiff_const 1 1)

/-- Total integral mass `∫ x, f x ∂torusMeasure d` of a field `f : Torus2Pi d → ℝ`. -/
def torusMass {d : ℕ} (f : Torus2Pi d → ℝ) : ℝ := ∫ x : Torus2Pi d, f x ∂torusMeasure d

/-- Definitional unfolding of `torusMass`. -/
theorem torusMass_def {d : ℕ} (f : Torus2Pi d → ℝ) :
    torusMass f = ∫ x : Torus2Pi d, f x ∂torusMeasure d := by rfl

/-- Total mass of a constant function `c` on `Torus2Pi d` equals `c * (2 * π) ^ d`. -/
theorem torusMass_const {d : ℕ} (c : ℝ) :
    torusMass (fun _ : Torus2Pi d ↦ c) = c * (2 * Real.pi) ^ d := by
  rw [torusMass_def, integral_const, smul_eq_mul, measureReal_def, torusMeasure_univ,
    ENNReal.toReal_ofReal (by positivity), mul_comm]

/-- Scalar linearity of `torusMass`. -/
theorem torusMass_const_mul {d : ℕ} (c : ℝ) (f : Torus2Pi d → ℝ) :
    torusMass (fun x ↦ c * f x) = c * torusMass f := by
  rw [torusMass_def, torusMass_def, integral_const_mul]

/-- Joint continuity on `[a, b] × Torus2Pi d` implies continuity of `t ↦ torusMass (u t)`. -/
theorem continuousOn_torusMass {d : ℕ} {u : ℝ → Torus2Pi d → ℝ} {a b : ℝ}
    (hu_c : ContinuousOn (fun p : ℝ × Torus2Pi d ↦ u p.1 p.2) (Set.Icc a b ×ˢ Set.univ)) :
    ContinuousOn (fun t ↦ torusMass (u t)) (Set.Icc a b) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hu_c
  simp_rw [torusMass]
  exact continuousOn_of_dominated (bound := fun _ ↦ C)
    (fun t ht ↦ (hu_c.comp_continuous (continuous_const.prodMk continuous_id)
      fun y ↦ ⟨ht, Set.mem_univ y⟩).aestronglyMeasurable)
    (fun t ht ↦ Eventually.of_forall fun x ↦ hC (t, x) ⟨ht, Set.mem_univ x⟩) (integrable_const C)
    (Eventually.of_forall fun x ↦ hu_c.comp (continuousOn_id.prodMk continuousOn_const)
      fun t ht ↦ ⟨ht, Set.mem_univ x⟩)

/-- Leibniz differentiation under the torus volume integral for `t ↦ torusMass (u t)`. -/
theorem hasDerivAt_torusMass {d : ℕ} {u u_t : ℝ → Torus2Pi d → ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hs : s ∈ 𝓝 t₀) (hu_c : ∀ t ∈ s, Continuous (u t))
    (hut_c : ContinuousOn (fun p : ℝ × Torus2Pi d ↦ u_t p.1 p.2) (s ×ˢ Set.univ))
    (hd : ∀ t ∈ s, ∀ x, HasDerivAt (fun τ ↦ u τ x) (u_t t x) t) :
    HasDerivAt (fun t ↦ torusMass (u t)) (torusMass (u_t t₀)) t₀ := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hs
  have hcb := (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t₀ (ε / 2)).prod isCompact_univ)
    |>.exists_bound_of_continuousOn (hut_c.mono (Set.prod_mono hcb Set.Subset.rfl))
  simpa only [torusMass_def] using (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := torusMeasure d) (F := u) (F' := u_t) (bound := fun _ ↦ C)
    (Metric.ball_mem_nhds t₀ (half_pos hε))
    (eventually_of_mem hs fun t ht ↦ (hu_c t ht).aestronglyMeasurable)
    (int_cont (hu_c t₀ (mem_of_mem_nhds hs))) (hut_c.comp_continuous
      (continuous_const.prodMk continuous_id)
      fun y ↦ ⟨mem_of_mem_nhds hs, Set.mem_univ y⟩).aestronglyMeasurable
    (Eventually.of_forall fun x t ht ↦ hC (t, x) ⟨Metric.ball_subset_closedBall ht, Set.mem_univ x⟩)
    (integrable_const C)
    (Eventually.of_forall fun x t ht ↦ hd t ((Metric.ball_subset_closedBall.trans hcb) ht) x)).2

private theorem eq_const_of_continuousOn_of_hasDerivAt_zero {g : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hg_c : ContinuousOn g (Set.Icc 0 T)) (hg_d : ∀ t ∈ Set.Ioo 0 T, HasDerivAt g 0 t) :
    ∀ t ∈ Set.Icc 0 T, g t = g 0 := by
  have hc : ∀ x ∈ Set.Ioo 0 T, ∀ y ∈ Set.Ioo 0 T, g x = g y := fun x hx y hy ↦
    (convex_Ioo 0 T).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun z hz ↦ (hg_d z hz).differentiableAt.differentiableWithinAt) (fun z hz ↦ by
        rw [fderivWithin_of_isOpen isOpen_Ioo hz, (hg_d z hz).hasFDerivAt.fderiv]; ext; simp) hx hy
  have hend a (ha : a ∈ Set.Icc 0 T) : g a = g (T / 2) := by
    have _ : (𝓝[Set.Ioo 0 T] a).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hT.ne]; exact ha
    exact tendsto_nhds_unique ((hg_c a ha).mono_left (nhdsWithin_mono a Set.Ioo_subset_Icc_self))
      (tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun x hx ↦
        (hc x hx (T / 2) ⟨half_pos hT, half_lt_self hT⟩).symm))
  exact fun t ht ↦ (hend t ht).trans (hend 0 ⟨le_rfl, hT.le⟩).symm

private theorem hasDerivWithinAt_Icc_of_hasDerivAt_Ioo {g g' : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hg_c : ContinuousOn g (Set.Icc 0 T)) (hg'_c : ContinuousOn g' (Set.Icc 0 T))
    (hg_d : ∀ t ∈ Set.Ioo 0 T, HasDerivAt g (g' t) t) :
    ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt g (g' t) (Set.Icc 0 T) t := fun t ht ↦ by
  have hdiff : DifferentiableOn ℝ g (Set.Ioo 0 T) :=
    fun s hs ↦ (hg_d s hs).differentiableAt.differentiableWithinAt
  have hlim a (ha : a ∈ Set.Icc 0 T) F (hm : Set.Ioo 0 T ∈ F) (hle : F ≤ 𝓝 a) :
      Tendsto (fun s ↦ deriv g s) F (𝓝 (g' a)) :=
    (((hg'_c _ ha).mono Set.Ioo_subset_Icc_self).mono_left (le_inf hle
      (le_principal_iff.2 hm))).congr' (eventually_of_mem hm fun s hs ↦ (hg_d s hs).deriv.symm)
  rcases eq_or_lt_of_le ht.1 with ht0 | ht0
  · rw [← ht0]; exact (hasDerivWithinAt_Ici_of_tendsto_deriv hdiff ((hg_c 0 ⟨le_rfl, hT.le⟩).mono
      Set.Ioo_subset_Icc_self) (Ioo_mem_nhdsGT hT) (hlim 0 ⟨le_rfl, hT.le⟩ _ (Ioo_mem_nhdsGT hT)
      nhdsWithin_le_nhds)).mono Set.Icc_subset_Ici_self
  · rcases eq_or_lt_of_le ht.2 with htT | htT
    · rw [htT]; exact (hasDerivWithinAt_Iic_of_tendsto_deriv hdiff ((hg_c T ⟨hT.le, le_rfl⟩).mono
        Set.Ioo_subset_Icc_self) (Ioo_mem_nhdsLT hT) (hlim T ⟨hT.le, le_rfl⟩ _ (Ioo_mem_nhdsLT hT)
        nhdsWithin_le_nhds)).mono Set.Icc_subset_Iic_self
    · exact (hg_d t ⟨ht0, htT⟩).hasDerivWithinAt

/-- Representative-independent periodic cosine on `AddCircle (2 * π)`. -/
def torusCos (θ : AddCircle (2 * Real.pi)) : ℝ := (fourier (T := 2 * Real.pi) 1 θ).re

/-- Definitional unfolding of `torusCos`. -/
theorem torusCos_def (θ : AddCircle (2 * Real.pi)) :
    torusCos θ = (fourier (T := 2 * Real.pi) 1 θ).re := by rfl

/-- Representative-independent periodic sine on `AddCircle (2 * π)`. -/
def torusSin (θ : AddCircle (2 * Real.pi)) : ℝ := (fourier (T := 2 * Real.pi) 1 θ).im

/-- Definitional unfolding of `torusSin`. -/
theorem torusSin_def (θ : AddCircle (2 * Real.pi)) :
    torusSin θ = (fourier (T := 2 * Real.pi) 1 θ).im := by rfl

/-- Pointwise evaluation of `torusCos` on real representatives. -/
@[simp, grind =] theorem torusCos_coe (t : ℝ) :
    torusCos (t : AddCircle (2 * Real.pi)) = Real.cos t := by
  rw [torusCos_def, fourier_coe_apply]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by norm_cast; positivity
  rw [show (2 * ↑Real.pi * Complex.I * ↑(1 : ℤ) * ↑t / ↑(2 * Real.pi) : ℂ) = ↑t * Complex.I by
      push_cast; field_simp [hpi], Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]

/-- Pointwise evaluation of `torusSin` on real representatives. -/
@[simp, grind =] theorem torusSin_coe (t : ℝ) :
    torusSin (t : AddCircle (2 * Real.pi)) = Real.sin t := by
  rw [torusSin_def, fourier_coe_apply]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by norm_cast; positivity
  rw [show (2 * ↑Real.pi * Complex.I * ↑(1 : ℤ) * ↑t / ↑(2 * Real.pi) : ℂ) = ↑t * Complex.I by
      push_cast; field_simp [hpi], Complex.exp_mul_I]
  simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]

/-- Continuity of `torusCos`. -/
theorem continuous_torusCos : Continuous torusCos :=
  Complex.continuous_re.comp (fourier (T := 2 * Real.pi) 1).continuous

/-- Continuity of `torusSin`. -/
theorem continuous_torusSin : Continuous torusSin :=
  Complex.continuous_im.comp (fourier (T := 2 * Real.pi) 1).continuous

/-- Uniform unit bound `|torusCos θ| ≤ 1`. -/
theorem abs_torusCos_le_one (θ : AddCircle (2 * Real.pi)) : |torusCos θ| ≤ 1 := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [torusCos_coe]; exact Real.abs_cos_le_one t

/-- Uniform unit bound `|torusSin θ| ≤ 1`. -/
theorem abs_torusSin_le_one (θ : AddCircle (2 * Real.pi)) : |torusSin θ| ≤ 1 := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [torusSin_coe]; exact Real.abs_sin_le_one t

/-- Connection between `torusCos` and `realTrig1D 1`. -/
theorem torusCos_eq_realTrig1D (θ : AddCircle (2 * Real.pi)) :
    torusCos θ = Real.sqrt Real.pi * realTrig1D 1 θ := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [torusCos_coe, realTrig1D_coe]; simp; field_simp [(Real.sqrt_pos.2 Real.pi_pos).ne']

/-- Connection between `torusSin` and `realTrig1D (-1)`. -/
theorem torusSin_eq_realTrig1D (θ : AddCircle (2 * Real.pi)) :
    torusSin θ = -Real.sqrt Real.pi * realTrig1D (-1) θ := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [torusSin_coe, realTrig1D_coe]; simp [Real.sin_neg]
  field_simp [(Real.sqrt_pos.2 Real.pi_pos).ne']

/-- Exact integral of `torusCos` over one period `AddCircle (2 * π)` vanishes. -/
theorem integral_torusCos : ∫ θ : AddCircle (2 * Real.pi), torusCos θ = 0 := by
  rw [show torusCos = fun θ ↦ (Real.sqrt Real.pi * Real.sqrt (2 * Real.pi)) *
      (realTrig1D 0 θ * realTrig1D 1 θ) from funext fun θ ↦ by
      rw [torusCos_eq_realTrig1D, show realTrig1D 0 θ = (Real.sqrt (2 * Real.pi))⁻¹ by
        rw [realTrig1D_def]; simp]
      field_simp [(Real.sqrt_pos.2 (by positivity : 0 < 2 * Real.pi)).ne'],
    integral_const_mul, integral_realTrig1D_mul]; simp

/-- Exact integral of `torusCos θ ^ 2` over one period `AddCircle (2 * π)` equals `π`. -/
theorem integral_torusCos_sq : ∫ θ : AddCircle (2 * Real.pi), torusCos θ ^ 2 = Real.pi := by
  rw [show (fun θ ↦ torusCos θ ^ 2) = fun θ ↦ Real.pi * (realTrig1D 1 θ * realTrig1D 1 θ) from
      funext fun θ ↦ by rw [torusCos_eq_realTrig1D, sq, mul_mul_mul_comm,
        Real.mul_self_sqrt Real.pi_pos.le], integral_const_mul, integral_realTrig1D_mul]; simp

/-- Exact integral of `torusSin θ ^ 2` over one period `AddCircle (2 * π)` equals `π`. -/
theorem integral_torusSin_sq : ∫ θ : AddCircle (2 * Real.pi), torusSin θ ^ 2 = Real.pi := by
  rw [show (fun θ ↦ torusSin θ ^ 2) = fun θ ↦ Real.pi * (realTrig1D (-1) θ * realTrig1D (-1) θ)
      from funext fun θ ↦ by rw [torusSin_eq_realTrig1D, sq, mul_mul_mul_comm, neg_mul_neg,
        Real.mul_self_sqrt Real.pi_pos.le], integral_const_mul, integral_realTrig1D_mul]; simp

end TorusCalculusHelpers

/-! ### 2. Section 2.1: Scalar ADR PDE and Mass Normalization -/

section ScalarADR

/-- Spatial right-hand side `∇ · (a(u) u) + D Δu + r(u) u` of the scalar ADR PDE on `Torus2Pi d`. -/
def scalarADRRhs {d : ℕ} (a : ℝ → Fin d → ℝ) (D : ℝ) (r : ℝ → ℝ)
    (u : Torus2Pi d → ℝ) (x : Torus2Pi d) : ℝ :=
  torusDiv (fun y j ↦ a (u y) j * u y) x + D * torusLaplacian u x + r (u x) * u x

/-- Definitional unfolding of `scalarADRRhs`. -/
theorem scalarADRRhs_def {d : ℕ} (a : ℝ → Fin d → ℝ) (D : ℝ) (r : ℝ → ℝ)
    (u : Torus2Pi d → ℝ) (x : Torus2Pi d) : scalarADRRhs a D r u x =
      torusDiv (fun y j ↦ a (u y) j * u y) x + D * torusLaplacian u x + r (u x) * u x := by rfl

/-- Classical periodic solution predicate on `Torus2Pi d` over `[0, T]` for the scalar ADR PDE. -/
def IsScalarADRSolution {d : ℕ} (a : ℝ → Fin d → ℝ) (D : ℝ) (r : ℝ → ℝ) (T : ℝ)
    (u : ℝ → Torus2Pi d → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 T, TorusContDiff 2 (u t)) ∧
  (∀ t ∈ Set.Icc 0 T, ∀ j, TorusContDiff 1 fun x ↦ a (u t x) j * u t x) ∧
  (∀ t ∈ Set.Ioc 0 T, ∀ x, HasDerivAt (fun s ↦ u s x) (scalarADRRhs a D r (u t) x) t)

/-- Definitional unfolding of `IsScalarADRSolution`. -/
theorem isScalarADRSolution_def {d : ℕ} (a : ℝ → Fin d → ℝ) (D : ℝ) (r : ℝ → ℝ) (T : ℝ)
    (u : ℝ → Torus2Pi d → ℝ) : IsScalarADRSolution a D r T u ↔
      (∀ t ∈ Set.Icc 0 T, TorusContDiff 2 (u t)) ∧ (∀ t ∈ Set.Icc 0 T, ∀ j,
        TorusContDiff 1 fun x ↦ a (u t x) j * u t x) ∧
      (∀ t ∈ Set.Ioc 0 T, ∀ x, HasDerivAt (fun s ↦ u s x) (scalarADRRhs a D r (u t) x) t) := by rfl

/-- Spatial `C²` regularity of a classical scalar ADR solution. -/
theorem IsScalarADRSolution.contDiff_space {d : ℕ} {a : ℝ → Fin d → ℝ} {D : ℝ} {r : ℝ → ℝ}
    {T : ℝ} {u : ℝ → Torus2Pi d → ℝ} (h : IsScalarADRSolution a D r T u) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) : TorusContDiff 2 (u t) := h.1 t ht

/-- Spatial `C¹` flux regularity of a classical scalar ADR solution. -/
theorem IsScalarADRSolution.contDiff_flux {d : ℕ} {a : ℝ → Fin d → ℝ} {D : ℝ} {r : ℝ → ℝ}
    {T : ℝ} {u : ℝ → Torus2Pi d → ℝ} (h : IsScalarADRSolution a D r T u) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) (j : Fin d) : TorusContDiff 1 fun x ↦ a (u t x) j * u t x := h.2.1 t ht j

/-- Pointwise temporal PDE identity of a classical scalar ADR solution on `(0, T]`. -/
theorem IsScalarADRSolution.hasDerivAt_time {d : ℕ} {a : ℝ → Fin d → ℝ} {D : ℝ} {r : ℝ → ℝ}
    {T : ℝ} {u : ℝ → Torus2Pi d → ℝ} (h : IsScalarADRSolution a D r T u) {t : ℝ}
    (ht : t ∈ Set.Ioc 0 T) (x : Torus2Pi d) :
    HasDerivAt (fun s ↦ u s x) (scalarADRRhs a D r (u t) x) t := h.2.2 t ht x

/-- Mass-rescaled advection coefficient `ã(ρ) = a(Z ρ)`. -/
def rescaledAdvection {d : ℕ} (Z : ℝ) (a : ℝ → Fin d → ℝ) (ρ : ℝ) : Fin d → ℝ := a (Z * ρ)

/-- Definitional unfolding of `rescaledAdvection`. -/
theorem rescaledAdvection_def {d : ℕ} (Z : ℝ) (a : ℝ → Fin d → ℝ) (ρ : ℝ) :
    rescaledAdvection Z a ρ = a (Z * ρ) := by rfl

/-- Mass-rescaled reaction rate `r̃(ρ) = r(Z ρ)`. -/
def rescaledReaction (Z : ℝ) (r : ℝ → ℝ) (ρ : ℝ) : ℝ := r (Z * ρ)

/-- Definitional unfolding of `rescaledReaction`. -/
theorem rescaledReaction_def (Z : ℝ) (r : ℝ → ℝ) (ρ : ℝ) :
    rescaledReaction Z r ρ = r (Z * ρ) := by rfl

/-- Normalizing a non-zero-mass profile `u₀` by `Z = torusMass u₀` yields unit total mass `1`. -/
theorem torusMass_div_eq_one {d : ℕ} (u₀ : Torus2Pi d → ℝ) {Z : ℝ}
    (hZ_eq : Z = torusMass u₀) (hZ_ne : Z ≠ 0) : torusMass (fun x ↦ u₀ x / Z) = 1 := by
  rw [torusMass_def, integral_div, ← torusMass_def, ← hZ_eq, div_self hZ_ne]

/-- Nonnegativity of `u₀(x) / Z` when `0 < Z` and `0 ≤ u₀(x)`. -/
theorem normalizedDensity_nonneg {d : ℕ} {u₀ : Torus2Pi d → ℝ} {Z : ℝ} (hZ_pos : 0 < Z)
    (hu₀ : ∀ x, 0 ≤ u₀ x) (x : Torus2Pi d) : 0 ≤ u₀ x / Z := div_nonneg (hu₀ x) hZ_pos.le

/-- Exact scaling identity of `scalarADRRhs` under `u = Z * ρ`. -/
theorem scalarADRRhs_const_mul {d : ℕ} (Z : ℝ) (a : ℝ → Fin d → ℝ) (D : ℝ) (r : ℝ → ℝ)
    {ρ : Torus2Pi d → ℝ} (hρ : TorusContDiff 2 ρ)
    (hflux : ∀ j, TorusContDiff 1 fun x ↦ rescaledAdvection Z a (ρ x) j * ρ x) (x : Torus2Pi d) :
    scalarADRRhs a D r (fun y ↦ Z * ρ y) x =
      Z * scalarADRRhs (rescaledAdvection Z a) D (rescaledReaction Z r) ρ x := by
  rw [scalarADRRhs_def, scalarADRRhs_def, show (fun y j ↦ a (Z * ρ y) j * (Z * ρ y)) = fun y j ↦
      Z * (rescaledAdvection Z a (ρ y) j * ρ y) by ext y j; simp [rescaledAdvection_def]; ring,
    torusDiv_const_mul Z hflux x, torusLaplacian_const_mul Z hρ x]; simp only [rescaledReaction_def]
  ring

/-- Exact PDE equivalence under mass normalization `u(t, x) = Z * ρ(t, x)` with `Z ≠ 0`. -/
theorem isScalarADRSolution_normalized_iff {d : ℕ} {Z : ℝ} (hZ : Z ≠ 0)
    (a : ℝ → Fin d → ℝ) (D : ℝ) (r : ℝ → ℝ) (T : ℝ) (u ρ : ℝ → Torus2Pi d → ℝ)
    (hrel : ∀ t x, u t x = Z * ρ t x) :
    IsScalarADRSolution a D r T u ↔
      IsScalarADRSolution (rescaledAdvection Z a) D (rescaledReaction Z r) T ρ := by
  obtain rfl : u = fun t x ↦ Z * ρ t x := funext fun t ↦ funext (hrel t)
  have h1 : (∀ t ∈ Set.Icc 0 T, TorusContDiff 2 fun x ↦ Z * ρ t x) ↔
      (∀ t ∈ Set.Icc 0 T, TorusContDiff 2 (ρ t)) :=
    forall₂_congr fun _ _ ↦ torusContDiff_const_mul_iff hZ _
  have h2 : (∀ t ∈ Set.Icc 0 T, ∀ j, TorusContDiff 1 fun x ↦ a (Z * ρ t x) j * (Z * ρ t x)) ↔
      (∀ t ∈ Set.Icc 0 T, ∀ j, TorusContDiff 1 fun x ↦ rescaledAdvection Z a (ρ t x) j * ρ t x) :=
    forall₂_congr fun t _ ↦ forall_congr' fun j ↦ by
      rw [show (fun x ↦ a (Z * ρ t x) j * (Z * ρ t x)) = fun x ↦ Z *
          (rescaledAdvection Z a (ρ t x) j * ρ t x) by ext x; simp [rescaledAdvection_def]; ring,
        torusContDiff_const_mul_iff hZ]
  refine ⟨fun h ↦ ⟨h1.1 h.1, h2.1 h.2.1, fun t ht x ↦ ?_⟩,
    fun h ↦ ⟨h1.2 h.1, h2.2 h.2.1, fun t ht x ↦ ?_⟩⟩
  · have hi := Set.Ioc_subset_Icc_self ht
    rw [← hasDerivAt_const_mul_iff hZ, ← scalarADRRhs_const_mul Z a D r (h1.1 h.1 t hi)
      (h2.1 h.2.1 t hi) x]; exact h.2.2 t ht x
  · have hi := Set.Ioc_subset_Icc_self ht
    rw [scalarADRRhs_const_mul Z a D r (h.1 t hi) (h.2.1 t hi) x, hasDerivAt_const_mul_iff hZ]
    exact h.2.2 t ht x

/-- Mass tracking identity `torusMass (u t) = Z * torusMass (ρ t)` under `u = Z * ρ`. -/
theorem torusMass_eq_mul_normalized {d : ℕ} (Z : ℝ) (u ρ : ℝ → Torus2Pi d → ℝ)
    (hrel : ∀ t x, u t x = Z * ρ t x) (t : ℝ) : torusMass (u t) = Z * torusMass (ρ t) := by
  rw [show u t = fun x ↦ Z * ρ t x from funext (hrel t), torusMass_const_mul]

/-- Exact mass evolution law `d/dt (torusMass (u t)) = ∫ x, r (u t x) * u t x ∂torusMeasure d`. -/
theorem hasDerivAt_torusMass_isScalarADRSolution {d : ℕ} {a : ℝ → Fin d → ℝ} {D : ℝ}
    {r : ℝ → ℝ} {T : ℝ} {u : ℝ → Torus2Pi d → ℝ} (hsol : IsScalarADRSolution a D r T u)
    (hrhs_cont : ContinuousOn (fun p : ℝ × Torus2Pi d ↦ scalarADRRhs a D r (u p.1) p.2)
      (Set.Ioo 0 T ×ˢ Set.univ)) {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (fun s ↦ torusMass (u s))
      (∫ x : Torus2Pi d, r (u t x) * u t x ∂torusMeasure d) t := by
  have hl := hasDerivAt_torusMass (isOpen_Ioo.mem_nhds ht)
    (fun s hs ↦ (hsol.contDiff_space (Set.Ioo_subset_Icc_self hs)).continuous) hrhs_cont
    (fun s hs x ↦ hsol.hasDerivAt_time (Set.Ioo_subset_Ioc_self hs) x)
  have hi := Set.Ioo_subset_Icc_self ht
  have hf := hsol.contDiff_flux hi; have hs := hsol.contDiff_space hi
  have hdc := continuous_torusDiv hf
  have hlc : Continuous (fun y ↦ D * torusLaplacian (u t) y) :=
    continuous_const.mul (continuous_torusLaplacian hs)
  have hi_r : Integrable (fun y ↦ r (u t y) * u t y) (torusMeasure d) := by
    rw [show (fun y ↦ r (u t y) * u t y) = fun y ↦ scalarADRRhs a D r (u t) y -
        (torusDiv (fun w j ↦ a (u t w) j * u t w) y + D * torusLaplacian (u t) y) by
      ext y; rw [scalarADRRhs_def]; ring]
    exact int_cont ((hrhs_cont.comp_continuous (continuous_const.prodMk continuous_id)
      fun y ↦ ⟨ht, Set.mem_univ y⟩).sub (Continuous.add hdc hlc))
  rwa [show torusMass (scalarADRRhs a D r (u t)) =
      ∫ x : Torus2Pi d, r (u t x) * u t x ∂torusMeasure d by
    rw [torusMass_def]; simp_rw [scalarADRRhs_def]
    rw [integral_add (int_cont (g := fun y ↦ torusDiv (fun w j ↦ a (u t w) j * u t w) y +
          D * torusLaplacian (u t) y) (Continuous.add hdc hlc)) hi_r,
      integral_add (int_cont hdc) (int_cont hlc), integral_torusDiv_eq_zero _ hf,
      integral_const_mul, integral_torusLaplacian_eq_zero _ hs, mul_zero, zero_add, zero_add]] at hl

/-- Conservation of total mass for classical scalar ADR solutions when `r = 0`. -/
theorem torusMass_conserved_of_reaction_zero {d : ℕ} {a : ℝ → Fin d → ℝ} {D T : ℝ}
    (hT : 0 < T) {u : ℝ → Torus2Pi d → ℝ} (hsol : IsScalarADRSolution a D (fun _ ↦ 0) T u)
    (hu_c : ContinuousOn (fun p : ℝ × Torus2Pi d ↦ u p.1 p.2) (Set.Icc 0 T ×ˢ Set.univ))
    (hr_c : ContinuousOn (fun p : ℝ × Torus2Pi d ↦ scalarADRRhs a D (fun _ ↦ 0) (u p.1) p.2)
      (Set.Ioo 0 T ×ˢ Set.univ)) : ∀ t ∈ Set.Icc 0 T, torusMass (u t) = torusMass (u 0) :=
  eq_const_of_continuousOn_of_hasDerivAt_zero hT (continuousOn_torusMass hu_c) fun t ht ↦ by
    simpa only [zero_mul, integral_zero] using hasDerivAt_torusMass_isScalarADRSolution hsol hr_c ht

private theorem torusLaplacian_realTrigProd10 (x : Torus2Pi 2) :
    torusLaplacian (realTrigProd ![1, 0]) x = -realTrigProd ![1, 0] x := by
  rw [torusLaplacian_realTrigProd]; simp

/-- Concrete witness inhabiting `IsScalarADRSolution` on `Torus2Pi 2`:
`exp(-t) * φ_{(1,0)}(x) + 2`. -/
theorem witness_isScalarADRSolution :
    IsScalarADRSolution (d := 2) (fun _ _ ↦ 0) 1 (fun _ ↦ 0) 1
      (fun t x ↦ Real.exp (-t) * realTrigProd ![1, 0] x + 2) := by
  let k₁ : Fin 2 → ℤ := ![1, 0]; have hm := torusContDiff_realTrigProd 2 k₁
  refine ⟨fun t _ ↦ (hm.const_mul (Real.exp (-t))).add (torusContDiff_const 2 2),
    fun _ _ _ ↦ by simpa only [zero_mul] using torusContDiff_const 1 (0 : ℝ), fun t _ x ↦ ?_⟩
  have hlap : torusLaplacian (fun y ↦ Real.exp (-t) * realTrigProd k₁ y + 2) x =
      -(Real.exp (-t) * realTrigProd k₁ x) := by
    rw [torusLaplacian_add (hm.const_mul (Real.exp (-t))) (torusContDiff_const 2 2) x,
      torusLaplacian_const, add_zero, torusLaplacian_const_mul (Real.exp (-t)) hm x,
      torusLaplacian_realTrigProd10]; ring
  rw [show scalarADRRhs (d := 2) (fun _ _ ↦ 0) 1 (fun _ ↦ 0)
      (fun y ↦ Real.exp (-t) * realTrigProd k₁ y + 2) x = -(Real.exp (-t) * realTrigProd k₁ x) by
    rw [scalarADRRhs_def, show (fun y j ↦ (0 : ℝ) * (Real.exp (-t) * realTrigProd k₁ y + 2)) =
      fun _ _ ↦ 0 by ext y j; ring, torusDiv_zero, zero_add, one_mul, hlap]; ring]
  simpa [neg_mul] using (((hasDerivAt_neg t).exp).mul_const (realTrigProd k₁ x)).add_const 2

end ScalarADR

/-! ### 3. Section 2.2: Operator Splitting and Lie–Trotter Consistency -/

section OperatorSplitting

/-- Conservative advection–diffusion splitting operator `𝒜 ρ = ∇ · (ã(ρ) ρ) + D Δρ`. -/
def adrAdvDiffOp {d : ℕ} (aTilde : ℝ → Fin d → ℝ) (D : ℝ) (ρ : Torus2Pi d → ℝ)
    (x : Torus2Pi d) : ℝ :=
  torusDiv (fun y j ↦ aTilde (ρ y) j * ρ y) x + D * torusLaplacian ρ x

/-- Definitional unfolding of `adrAdvDiffOp`. -/
theorem adrAdvDiffOp_def {d : ℕ} (aTilde : ℝ → Fin d → ℝ) (D : ℝ) (ρ : Torus2Pi d → ℝ)
    (x : Torus2Pi d) : adrAdvDiffOp aTilde D ρ x =
      torusDiv (fun y j ↦ aTilde (ρ y) j * ρ y) x + D * torusLaplacian ρ x := by rfl

/-- Non-conservative reaction splitting operator `ℬ ρ = r̃(ρ) ρ` on `Torus2Pi d`. -/
def adrReactionOp {d : ℕ} (rTilde : ℝ → ℝ) (ρ : Torus2Pi d → ℝ) (x : Torus2Pi d) : ℝ :=
  rTilde (ρ x) * ρ x

/-- Definitional unfolding of `adrReactionOp`. -/
theorem adrReactionOp_def {d : ℕ} (rTilde : ℝ → ℝ) (ρ : Torus2Pi d → ℝ) (x : Torus2Pi d) :
    adrReactionOp rTilde ρ x = rTilde (ρ x) * ρ x := by rfl

/-- Exact splitting decomposition `scalarADRRhs = adrAdvDiffOp + adrReactionOp`. -/
theorem scalarADRRhs_eq_add {d : ℕ} (a : ℝ → Fin d → ℝ) (D : ℝ) (r : ℝ → ℝ)
    (ρ : Torus2Pi d → ℝ) (x : Torus2Pi d) :
    scalarADRRhs a D r ρ x = adrAdvDiffOp a D ρ x + adrReactionOp r ρ x := by rfl

/-- Conservation of `adrAdvDiffOp`: its integral over `Torus2Pi d` vanishes on `C²` densities. -/
theorem integral_adrAdvDiffOp_eq_zero {d : ℕ} (aTilde : ℝ → Fin d → ℝ) (D : ℝ)
    (ρ : Torus2Pi d → ℝ) (hρ : TorusContDiff 2 ρ)
    (hflux : ∀ j, TorusContDiff 1 fun x ↦ aTilde (ρ x) j * ρ x) :
    ∫ x : Torus2Pi d, adrAdvDiffOp aTilde D ρ x ∂torusMeasure d = 0 := by
  simp_rw [adrAdvDiffOp_def]
  rw [integral_add (int_cont (g := fun y ↦ torusDiv (fun w j ↦ aTilde (ρ w) j * ρ w) y)
      (continuous_torusDiv hflux)) (int_cont (g := fun y ↦ D * torusLaplacian ρ y)
      (continuous_const.mul (continuous_torusLaplacian hρ))),
    integral_torusDiv_eq_zero _ hflux, integral_const_mul,
    integral_torusLaplacian_eq_zero _ hρ, mul_zero, add_zero]

/-- Exact frozen-rate reaction flow `exp(c(x) τ) ρ(x)` solving `∂_τ ρ = c(x) ρ`. -/
def frozenReactionFlow {d : ℕ} (c : Torus2Pi d → ℝ) (τ : ℝ) (ρ : Torus2Pi d → ℝ)
    (x : Torus2Pi d) : ℝ := Real.exp (c x * τ) * ρ x

/-- Definitional unfolding of `frozenReactionFlow`. -/
theorem frozenReactionFlow_def {d : ℕ} (c : Torus2Pi d → ℝ) (τ : ℝ) (ρ : Torus2Pi d → ℝ)
    (x : Torus2Pi d) : frozenReactionFlow c τ ρ x = Real.exp (c x * τ) * ρ x := by rfl

/-- Identity law for the frozen-rate reaction flow at `τ = 0`. -/
@[simp, grind =] theorem frozenReactionFlow_zero {d : ℕ} (c : Torus2Pi d → ℝ)
    (ρ : Torus2Pi d → ℝ) : frozenReactionFlow c 0 ρ = ρ := by ext x; simp [frozenReactionFlow]

/-- Semigroup composition law for the frozen-rate reaction flow. -/
theorem frozenReactionFlow_add {d : ℕ} (c : Torus2Pi d → ℝ) (τ₁ τ₂ : ℝ) (ρ : Torus2Pi d → ℝ) :
    frozenReactionFlow c (τ₁ + τ₂) ρ =
      frozenReactionFlow c τ₁ (frozenReactionFlow c τ₂ ρ) := by
  ext x; simp only [frozenReactionFlow_def, mul_add, Real.exp_add, mul_assoc]

/-- Pointwise time-derivative law for `frozenReactionFlow`. -/
theorem hasDerivAt_frozenReactionFlow {d : ℕ} (c : Torus2Pi d → ℝ) (τ : ℝ) (ρ : Torus2Pi d → ℝ)
    (x : Torus2Pi d) :
    HasDerivAt (fun s ↦ frozenReactionFlow c s ρ x) (c x * frozenReactionFlow c τ ρ x) τ := by
  have h : HasDerivAt (fun s ↦ c x * s) (c x) τ := by simpa using (hasDerivAt_id τ).const_mul (c x)
  simp_rw [frozenReactionFlow_def]; convert (h.exp).mul_const (ρ x) using 1; ring

/-- Quadratic remainder bound `‖NormedSpace.exp x - 1 - x‖ ≤ Real.exp ‖x‖ * ‖x‖ ^ 2`. -/
theorem norm_exp_sub_one_sub_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (x : 𝔸) : ‖NormedSpace.exp x - 1 - x‖ ≤ Real.exp ‖x‖ * ‖x‖ ^ 2 := by
  have ht : HasSum (fun n : ℕ ↦ ((Nat.factorial (n + 2) : ℝ)⁻¹) • x ^ (n + 2))
      (NormedSpace.exp x - (1 + x)) := by
    simpa [Finset.sum_range_succ] using
      (hasSum_nat_add_iff' 2).2 (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x)
  have hr : HasSum (fun n : ℕ ↦ ‖x‖ ^ 2 * (((Nat.factorial n : ℝ)⁻¹) * ‖x‖ ^ n))
      (‖x‖ ^ 2 * Real.exp ‖x‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖x‖).mul_left (‖x‖ ^ 2)).congr_fun
      fun n ↦ by simp [smul_eq_mul]
  have hm n : ‖((Nat.factorial (n + 2) : ℝ)⁻¹) • x ^ (n + 2)‖ ≤
      ‖x‖ ^ 2 * (((Nat.factorial n : ℝ)⁻¹) * ‖x‖ ^ n) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc ((Nat.factorial (n + 2) : ℝ)⁻¹) * ‖x ^ (n + 2)‖ ≤
          ((Nat.factorial n : ℝ)⁻¹) * ‖x‖ ^ (n + 2) := mul_le_mul (inv_anti₀ (by positivity)
            (by exact_mod_cast Nat.factorial_le (by omega))) (norm_pow_le' x (by omega))
            (norm_nonneg _) (by positivity)
      _ = ‖x‖ ^ 2 * (((Nat.factorial n : ℝ)⁻¹) * ‖x‖ ^ n) := by rw [pow_add]; ring
  have hns := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hm hr.summable
  calc ‖NormedSpace.exp x - 1 - x‖ ≤ ∑' n, ‖((Nat.factorial (n + 2) : ℝ)⁻¹) • x ^ (n + 2)‖ := by
        rw [sub_sub, ← ht.tsum_eq]; exact norm_tsum_le_tsum_norm hns
    _ ≤ ∑' n, ‖x‖ ^ 2 * (((Nat.factorial n : ℝ)⁻¹) * ‖x‖ ^ n) := hns.tsum_le_tsum hm hr.summable
    _ = Real.exp ‖x‖ * ‖x‖ ^ 2 := by rw [hr.tsum_eq, mul_comm]

private theorem norm_exp_smul_sub_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (v : 𝔸) {τ : ℝ} (hτ : |τ| ≤ 1) :
    ‖NormedSpace.exp (τ • v) - 1 - τ • v‖ ≤ Real.exp ‖v‖ * ‖v‖ ^ 2 * τ ^ 2 := by
  refine (norm_exp_sub_one_sub_le (τ • v)).trans ?_
  have hn : |τ| * ‖v‖ ≤ ‖v‖ := mul_le_of_le_one_left (norm_nonneg _) hτ
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  linarith [mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hn) (by positivity : 0 ≤ τ ^ 2 * ‖v‖ ^ 2)]

/-- Explicit local $O(\tau^2)$ Lie–Trotter splitting error bound on `|τ| ≤ 1` in any real Banach
algebra `𝔸`. -/
theorem lieTrotter_local_error_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (A B : 𝔸) : ∃ C ≥ 0, ∀ τ : ℝ, |τ| ≤ 1 →
      ‖NormedSpace.exp (τ • B) * NormedSpace.exp (τ • A) - NormedSpace.exp (τ • (A + B))‖ ≤
        C * τ ^ 2 := by
  let C : ℝ := ‖B * A‖ + (‖(1 : 𝔸)‖ + ‖B‖) * Real.exp ‖A‖ * ‖A‖ ^ 2 + Real.exp ‖B‖ * ‖B‖ ^ 2 *
    (‖(1 : 𝔸)‖ + ‖A‖ + Real.exp ‖A‖ * ‖A‖ ^ 2) + Real.exp ‖A + B‖ * ‖A + B‖ ^ 2
  refine ⟨C, by positivity, fun τ hτ ↦ ?_⟩
  let EA := NormedSpace.exp (τ • A); let EB := NormedSpace.exp (τ • B)
  let EAB := NormedSpace.exp (τ • (A + B))
  let RA := EA - 1 - τ • A; let RB := EB - 1 - τ • B; let RAB := EAB - 1 - τ • (A + B)
  have hid : EB * EA - EAB = (τ ^ 2) • (B * A) + (1 + τ • B) * RA + RB * EA - RAB := by
    calc EB * EA - EAB = (1 + τ • B + RB) * EA - (1 + τ • (A + B) + RAB) := by simp [RB, RAB]
      _ = (1 + τ • B) * (1 + τ • A + RA) + RB * EA - (1 + τ • (A + B) + RAB) := by
          rw [add_mul, show 1 + τ • A + RA = EA by simp [RA]]
      _ = (τ ^ 2) • (B * A) + (1 + τ • B) * RA + RB * EA - RAB := by
          simp only [mul_add, add_mul, one_mul, mul_one, smul_add, smul_mul_smul_comm, ← sq]; abel
  have hn (v : 𝔸) : ‖τ • v‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) hτ
  have h1B : ‖1 + τ • B‖ ≤ ‖(1 : 𝔸)‖ + ‖B‖ := (norm_add_le _ _).trans (add_le_add le_rfl (hn B))
  have hEA : ‖EA‖ ≤ ‖(1 : 𝔸)‖ + ‖A‖ + Real.exp ‖A‖ * ‖A‖ ^ 2 := by
    rw [show EA = (1 + τ • A) + RA by simp [RA]]; have := hn A
    have h2 : Real.exp ‖τ • A‖ * ‖τ • A‖ ^ 2 ≤ Real.exp ‖A‖ * ‖A‖ ^ 2 := by gcongr
    linarith [norm_add_le (1 + τ • A) RA, norm_add_le (1 : 𝔸) (τ • A),
      norm_exp_sub_one_sub_le (τ • A)]
  have ht1 : ‖(τ ^ 2) • (B * A)‖ ≤ ‖B * A‖ * τ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg τ), mul_comm]
  have ht2 := (norm_mul_le (1 + τ • B) RA).trans
    (mul_le_mul h1B (norm_exp_smul_sub_le A hτ) (norm_nonneg _) (by positivity))
  have ht3 := (norm_mul_le RB EA).trans
    (mul_le_mul (norm_exp_smul_sub_le B hτ) hEA (norm_nonneg _) (by positivity))
  have ht4 := norm_exp_smul_sub_le (A + B) hτ
  have htri : ‖(τ ^ 2) • (B * A) + (1 + τ • B) * RA + RB * EA - RAB‖ ≤ ‖(τ ^ 2) • (B * A)‖ +
      ‖(1 + τ • B) * RA‖ + ‖RB * EA‖ + ‖RAB‖ := (norm_sub_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  rw [hid]; dsimp [C] at *; nlinarith

/-- Local first-order Lie–Trotter splitting consistency `=O[𝓝 0] (fun τ ↦ τ ^ 2)`. -/
theorem lieTrotter_isBigO {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (A B : 𝔸) : (fun τ : ℝ ↦ NormedSpace.exp (τ • B) * NormedSpace.exp (τ • A) -
      NormedSpace.exp (τ • (A + B))) =O[𝓝 0] (fun τ : ℝ ↦ τ ^ 2) := by
  obtain ⟨C, _, hC⟩ := lieTrotter_local_error_le A B
  refine IsBigO.of_bound C ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one] with τ hτ
  simpa [Real.norm_of_nonneg (sq_nonneg τ)] using hC τ (by simpa [Real.dist_eq, sub_zero] using hτ)

/-- Specialization of `lieTrotter_isBigO` to bounded linear operators `E →L[ℝ] E`. -/
theorem lieTrotter_clm_isBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A B : E →L[ℝ] E) :
    (fun τ : ℝ ↦ NormedSpace.exp (τ • B) * NormedSpace.exp (τ • A) -
      NormedSpace.exp (τ • (A + B))) =O[𝓝 0] (fun τ : ℝ ↦ τ ^ 2) := lieTrotter_isBigO A B

end OperatorSplitting

/-! ### 4. Section 2.3 and Algorithm 4: Kolmogorov Forward Matching and Torus Particle Step -/

section KolmogorovAndParticleStep

/-- Canonical periodic quotient projection `EuclideanSpace ℝ (Fin d) → Torus2Pi d` modulo `2πℤ`. -/
def euclideanToTorus2Pi {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : Torus2Pi d :=
  fun i ↦ (x i : AddCircle (2 * Real.pi))

/-- Definitional unfolding of `euclideanToTorus2Pi`. -/
theorem euclideanToTorus2Pi_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    euclideanToTorus2Pi x = fun i ↦ (x i : AddCircle (2 * Real.pi)) := by rfl

/-- Continuity of `euclideanToTorus2Pi`. -/
theorem continuous_euclideanToTorus2Pi {d : ℕ} : Continuous (euclideanToTorus2Pi (d := d)) :=
  continuous_pi fun i ↦ QuotientAddGroup.continuous_mk.comp (EuclideanSpace.proj i).continuous

/-- Measurability of `euclideanToTorus2Pi`. -/
theorem measurable_euclideanToTorus2Pi {d : ℕ} : Measurable (euclideanToTorus2Pi (d := d)) :=
  continuous_euclideanToTorus2Pi.measurable

/-- Kolmogorov forward operator `-∇ · (b p) + (1 / 2) σ² Δp` on `Torus2Pi d`. -/
def kolmogorovForwardTorus {d : ℕ} (b : Torus2Pi d → Fin d → ℝ) (σ : ℝ)
    (p : Torus2Pi d → ℝ) (x : Torus2Pi d) : ℝ :=
  -torusDiv (fun y j ↦ b y j * p y) x + (1 / 2 : ℝ) * σ ^ 2 * torusLaplacian p x

/-- Definitional unfolding of `kolmogorovForwardTorus`. -/
theorem kolmogorovForwardTorus_def {d : ℕ} (b : Torus2Pi d → Fin d → ℝ) (σ : ℝ)
    (p : Torus2Pi d → ℝ) (x : Torus2Pi d) : kolmogorovForwardTorus b σ p x =
      -torusDiv (fun y j ↦ b y j * p y) x + (1 / 2 : ℝ) * σ ^ 2 * torusLaplacian p x := by rfl

/-- Kolmogorov forward matching: `b = -aVec` and `σ = √(2D)` recover `∇ · (aVec p) + D Δp`. -/
theorem kolmogorovForwardTorus_eq_advDiff {d : ℕ} (aVec : Torus2Pi d → Fin d → ℝ)
    {D : ℝ} (hD : 0 ≤ D) (p : Torus2Pi d → ℝ) (x : Torus2Pi d) :
    kolmogorovForwardTorus (fun y j ↦ -aVec y j) (kolmogorovDiffusionSigma D) p x =
      torusDiv (fun y j ↦ aVec y j * p y) x + D * torusLaplacian p x := by
  rw [kolmogorovForwardTorus_def, kolmogorovDiffusionSigma_sq hD,
    show (fun y j ↦ -aVec y j * p y) = fun y j ↦ -(aVec y j * p y) by ext y j; ring,
    torusDiv_neg, neg_neg, show (1 / 2 : ℝ) * (2 * D) = D by ring]

/-- Kolmogorov forward matching for `adrAdvDiffOp aTilde D ρ`. -/
theorem kolmogorovForwardTorus_eq_adrAdvDiffOp {d : ℕ} (aTilde : ℝ → Fin d → ℝ) {D : ℝ}
    (hD : 0 ≤ D) (ρ : Torus2Pi d → ℝ) (x : Torus2Pi d) :
    kolmogorovForwardTorus (fun y j ↦ -aTilde (ρ y) j) (kolmogorovDiffusionSigma D) ρ x =
      adrAdvDiffOp aTilde D ρ x := by
  rw [kolmogorovForwardTorus_eq_advDiff (fun y j ↦ aTilde (ρ y) j) hD ρ x, adrAdvDiffOp_def]

/-- Periodic weak generator adjoint identity `∫ (L* p) f = ∫ (b · ∇f + (1/2) σ² Δf) p`. -/
theorem integral_kolmogorovForwardTorus_mul {d : ℕ} (b : Torus2Pi d → Fin d → ℝ)
    (σ : ℝ) (p f : Torus2Pi d → ℝ) (hb : ∀ j, TorusContDiff 1 fun y ↦ b y j * p y)
    (hp : TorusContDiff 2 p) (hf : TorusContDiff 2 f) :
    ∫ x : Torus2Pi d, kolmogorovForwardTorus b σ p x * f x ∂torusMeasure d =
      ∫ x : Torus2Pi d, ((∑ j : Fin d, b x j * torusGrad f x j) +
        (1 / 2 : ℝ) * σ ^ 2 * torusLaplacian f x) * p x ∂torusMeasure d := by
  have hf1 : TorusContDiff 1 f := hf.of_le (by norm_num)
  have hp1 : TorusContDiff 1 p := hp.of_le (by norm_num)
  have hs1 : Integrable (fun x : Torus2Pi d ↦ (∑ j : Fin d, b x j * torusGrad f x j) * p x)
      (torusMeasure d) := by
    rw [show (fun x : Torus2Pi d ↦ (∑ j : Fin d, b x j * torusGrad f x j) * p x) =
        fun x ↦ ∑ j : Fin d, (b x j * p x) * torusPartialDeriv j f x by
      ext x; rw [Finset.sum_mul]; simp_rw [torusGrad_def]
      exact Finset.sum_congr rfl fun j _ ↦ by ring]
    exact integrable_finsetSum Finset.univ fun j _ ↦
      int_cont (((hb j).continuous).mul (continuous_torusPartialDeriv j hf1))
  rw [show (fun x : Torus2Pi d ↦ kolmogorovForwardTorus b σ p x * f x) = fun x ↦
      -torusDiv (fun y j ↦ b y j * p y) x * f x + (1 / 2 : ℝ) * σ ^ 2 * torusLaplacian p x * f x
      by ext x; rw [kolmogorovForwardTorus_def, add_mul],
    show (fun x : Torus2Pi d ↦ ((∑ j : Fin d, b x j * torusGrad f x j) +
        (1 / 2 : ℝ) * σ ^ 2 * torusLaplacian f x) * p x) = fun x ↦ (∑ j : Fin d,
        b x j * torusGrad f x j) * p x + (1 / 2 : ℝ) * σ ^ 2 * torusLaplacian f x * p x by
      ext x; ring,
    integral_add (int_cont (g := fun x ↦ -torusDiv (fun y j ↦ b y j * p y) x * f x)
      ((continuous_torusDiv hb).neg.mul hf.continuous)) (int_cont (g := fun x ↦ (1 / 2 : ℝ) *
      σ ^ 2 * torusLaplacian p x * f x) ((continuous_const.mul (continuous_torusLaplacian
      hp)).mul hf.continuous)),
    integral_add hs1 (int_cont (g := fun x ↦ (1 / 2 : ℝ) * σ ^ 2 * torusLaplacian f x * p x)
      ((continuous_const.mul (continuous_torusLaplacian hf)).mul hp.continuous))]
  congr 1
  · simp_rw [neg_mul]
    rw [integral_neg, integral_torusDiv_mul (fun y j ↦ b y j * p y) f hb hf1, neg_neg]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp_rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring)
  · simp_rw [mul_assoc, integral_const_mul]; congr 1
    rw [integral_torusLaplacian_mul p f hp hf1,
      show (fun x : Torus2Pi d ↦ ∑ j : Fin d, torusGrad p x j * torusGrad f x j) =
        fun x ↦ ∑ j : Fin d, torusGrad f x j * torusGrad p x j by
        ext x; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _,
      ← integral_torusLaplacian_mul f p hf hp1]

/-- Propagated torus positions `S_n^*` obtained by Euler–Maruyama transport and torus projection. -/
def sbmTorusPropagate {d : ℕ} (S : List (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (ξ : Fin S.length → EuclideanSpace ℝ (Fin d)) : List (Torus2Pi d) :=
  (sdePropagateList S τ b σ ξ).map euclideanToTorus2Pi

/-- Definitional unfolding of `sbmTorusPropagate`. -/
theorem sbmTorusPropagate_def {d : ℕ} (S : List (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (ξ : Fin S.length → EuclideanSpace ℝ (Fin d)) :
    sbmTorusPropagate S τ b σ ξ = (sdePropagateList S τ b σ ξ).map euclideanToTorus2Pi := by rfl

/-- Post-branching torus particle list `S_{n+1}` after `birthDeathList`. -/
def sbmTorusNextParticles {d : ℕ} (S : List (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (ξ : Fin S.length → EuclideanSpace ℝ (Fin d))
    (mult : Fin (sbmTorusPropagate S τ b σ ξ).length → ℕ) : List (Torus2Pi d) :=
  birthDeathList (sbmTorusPropagate S τ b σ ξ) mult

/-- Definitional unfolding of `sbmTorusNextParticles`. -/
theorem sbmTorusNextParticles_def {d : ℕ} (S : List (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (ξ : Fin S.length → EuclideanSpace ℝ (Fin d))
    (mult : Fin (sbmTorusPropagate S τ b σ ξ).length → ℕ) :
    sbmTorusNextParticles S τ b σ ξ mult =
      birthDeathList (sbmTorusPropagate S τ b σ ξ) mult := by rfl

/-- Complete one-step torus stochastic branching update `Z * 𝒫_K(μ_{n+1})` (Algorithm 4). -/
def sbmTorusStep {d : ℕ} (Z : ℝ) (K N : ℕ) (S : List (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (ξ : Fin S.length → EuclideanSpace ℝ (Fin d))
    (mult : Fin (sbmTorusPropagate S τ b σ ξ).length → ℕ) (x : Torus2Pi d) : ℝ :=
  Z * cubeProjMeasure K (listEmpiricalMeasure N (sbmTorusNextParticles S τ b σ ξ mult)) x

/-- Definitional unfolding of `sbmTorusStep`. -/
theorem sbmTorusStep_def {d : ℕ} (Z : ℝ) (K N : ℕ) (S : List (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (ξ : Fin S.length → EuclideanSpace ℝ (Fin d))
    (mult : Fin (sbmTorusPropagate S τ b σ ξ).length → ℕ) (x : Torus2Pi d) :
    sbmTorusStep Z K N S τ b σ ξ mult x = Z * cubeProjMeasure K
      (listEmpiricalMeasure N (sbmTorusNextParticles S τ b σ ξ mult)) x := by rfl

/-- Conditional post-branching measure-pairing expectation for `sbmTorusNextParticles`. -/
theorem integral_measurePairing_sbmTorusNextParticles {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} (N : ℕ) (S : List (EuclideanSpace ℝ (Fin d))) (τ : ℝ) (hτ : 0 ≤ τ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (ξ : Fin S.length → EuclideanSpace ℝ (Fin d)) {r : Torus2Pi d → ℝ} (hr : Measurable r)
    {mult : Fin (sbmTorusPropagate S τ b σ ξ).length → Ω → ℕ}
    (hmult : ∀ i, HasLaw (mult i)
      (branchOffspringLaw (r ((sbmTorusPropagate S τ b σ ξ).get i)) τ hτ) P)
    {f : Torus2Pi d → ℝ} (hf : Measurable f) :
    ∫ ω, measurePairing f
        (listEmpiricalMeasure N (sbmTorusNextParticles S τ b σ ξ (fun i ↦ mult i ω))) ∂P =
      measurePairing (fun y ↦ Real.exp (r y * τ) * f y)
        (listEmpiricalMeasure N (sbmTorusPropagate S τ b σ ξ)) := by
  simp_rw [sbmTorusNextParticles_def, listEmpiricalMeasure_birthDeathList,
    ← empiricalMeasure_fin_get]
  exact prop_stochastic_branch_hasLaw_of_measurable N
    (sbmTorusPropagate S τ b σ ξ).get hr hτ hmult hf

/-- Exact conditional post-branching expectation identity for `sbmTorusStep` (Algorithm 4). -/
theorem integral_sbmTorusStep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    (Z : ℝ) (K N : ℕ) (S : List (EuclideanSpace ℝ (Fin d))) {τ : ℝ} (hτ : 0 ≤ τ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (ξ : Fin S.length → EuclideanSpace ℝ (Fin d)) {r : Torus2Pi d → ℝ} (hr : Measurable r)
    {mult : Fin (sbmTorusPropagate S τ b σ ξ).length → Ω → ℕ}
    (hmult : ∀ i, HasLaw (mult i)
      (branchOffspringLaw (r ((sbmTorusPropagate S τ b σ ξ).get i)) τ hτ) P)
    (x : Torus2Pi d) :
    ∫ ω, sbmTorusStep Z K N S τ b σ ξ (fun i ↦ mult i ω) x ∂P =
      Z * cubeProjMeasure K (expReweightMeasure r τ
        (listEmpiricalMeasure N (sbmTorusPropagate S τ b σ ξ))) x := by
  let next ω := listEmpiricalMeasure N (sbmTorusNextParticles S τ b σ ξ (fun i ↦ mult i ω))
  have hm k (_ : k ∈ cubeModes d K) :
      Integrable (fun ω ↦ cubeMeasureCoeff (next ω) k * realTrigProd k x) P := by
    simp_rw [show ∀ ω, cubeMeasureCoeff (next ω) k = (N : ℝ)⁻¹ * ∑ i : Fin
        (sbmTorusPropagate S τ b σ ξ).length, (mult i ω : ℝ) * realTrigProd k
        ((sbmTorusPropagate S τ b σ ξ).get i) from fun ω ↦ by
      dsimp [next]; rw [cubeMeasureCoeff_def, ← measurePairing_def, sbmTorusNextParticles_def,
        listEmpiricalMeasure_birthDeathList, measurePairing_postBranchEmpiricalMeasure_of_measurable
          N _ _ (continuous_realTrigProd k).measurable]; rfl]
    exact ((integrable_finsetSum Finset.univ fun i _ ↦ ((hmult i).integrable_comp
      (integrable_branchOffspringLaw _ τ hτ)).mul_const _).const_mul (N : ℝ)⁻¹).mul_const _
  rw [show (fun ω ↦ sbmTorusStep Z K N S τ b σ ξ (fun i ↦ mult i ω) x) =
      fun ω ↦ Z * ∑ k ∈ cubeModes d K, cubeMeasureCoeff (next ω) k * realTrigProd k x from
      funext fun ω ↦ by simp only [sbmTorusStep_def, cubeProjMeasure_def, next],
    integral_const_mul, integral_finsetSum _ hm, cubeProjMeasure_def]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [integral_mul_const]; congr 1
  rw [show (fun ω ↦ cubeMeasureCoeff (next ω) k) = fun ω ↦ measurePairing (realTrigProd k)
      (next ω) from funext fun ω ↦ by rw [cubeMeasureCoeff_def, measurePairing_def],
    integral_measurePairing_sbmTorusNextParticles N S τ hτ b σ ξ hr hmult
      (continuous_realTrigProd k).measurable,
    ← measurePairing_expReweightMeasure hr τ (realTrigProd k), measurePairing_def,
    ← cubeMeasureCoeff_def]

/-- Specialization of `integral_sbmTorusStep` to the canonical product branching space. -/
theorem integral_sbmTorusStep_product {d : ℕ} (Z : ℝ) (K N : ℕ)
    (S : List (EuclideanSpace ℝ (Fin d))) {τ : ℝ} (hτ : 0 ≤ τ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (ξ : Fin S.length → EuclideanSpace ℝ (Fin d)) {r : Torus2Pi d → ℝ} (hr : Measurable r)
    (x : Torus2Pi d) :
    ∫ ω : BranchProductSpace (Fin (sbmTorusPropagate S τ b σ ξ).length),
        sbmTorusStep Z K N S τ b σ ξ ω x ∂branchProductMeasure
          (sbmTorusPropagate S τ b σ ξ).get r τ hτ = Z * cubeProjMeasure K
      (expReweightMeasure r τ (listEmpiricalMeasure N (sbmTorusPropagate S τ b σ ξ))) x :=
  integral_sbmTorusStep Z K N S hτ b σ ξ hr
    (hasLaw_eval_branchProductMeasure (sbmTorusPropagate S τ b σ ξ).get r τ hτ) x

end KolmogorovAndParticleStep

/-! ### 5. Section 4: Two-Species Keller–Segel Normalization and Parameter Discrepancies -/

section KellerSegel

/-- Spatial right-hand side `∇ · (∇u - χ(u) ∇v) + f_u(u, v)` for the cell species. -/
def ksRhsU (χ : ℝ → ℝ) (f_u : ℝ → ℝ → ℝ) (u v : Torus2Pi 2 → ℝ) (x : Torus2Pi 2) : ℝ :=
  torusDiv (fun y j ↦ torusGrad u y j - χ (u y) * torusGrad v y j) x + f_u (u x) (v x)

/-- Definitional unfolding of `ksRhsU`. -/
theorem ksRhsU_def (χ : ℝ → ℝ) (f_u : ℝ → ℝ → ℝ) (u v : Torus2Pi 2 → ℝ) (x : Torus2Pi 2) :
    ksRhsU χ f_u u v x =
      torusDiv (fun y j ↦ torusGrad u y j - χ (u y) * torusGrad v y j) x + f_u (u x) (v x) := by
  rfl

/-- Spatial right-hand side `Δv + f_v(u, v)` for the chemical species. -/
def ksRhsV (f_v : ℝ → ℝ → ℝ) (u v : Torus2Pi 2 → ℝ) (x : Torus2Pi 2) : ℝ :=
  torusLaplacian v x + f_v (u x) (v x)

/-- Definitional unfolding of `ksRhsV`. -/
theorem ksRhsV_def (f_v : ℝ → ℝ → ℝ) (u v : Torus2Pi 2 → ℝ) (x : Torus2Pi 2) :
    ksRhsV f_v u v x = torusLaplacian v x + f_v (u x) (v x) := by rfl

/-- Classical periodic solution predicate for the two-species 2D Keller–Segel system `equ:KS`. -/
def IsKellerSegelSolution (χ : ℝ → ℝ) (f_u f_v : ℝ → ℝ → ℝ) (T : ℝ)
    (u v : ℝ → Torus2Pi 2 → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 T, TorusContDiff 2 (u t)) ∧ (∀ t ∈ Set.Icc 0 T, TorusContDiff 2 (v t)) ∧
  (∀ t ∈ Set.Icc 0 T, ∀ j,
    TorusContDiff 1 fun x ↦ torusGrad (u t) x j - χ (u t x) * torusGrad (v t) x j) ∧
  (∀ t ∈ Set.Ioo 0 T, ∀ x, HasDerivAt (fun s ↦ u s x) (ksRhsU χ f_u (u t) (v t) x) t) ∧
  (∀ t ∈ Set.Ioo 0 T, ∀ x, HasDerivAt (fun s ↦ v s x) (ksRhsV f_v (u t) (v t) x) t)

/-- Definitional unfolding of `IsKellerSegelSolution`. -/
theorem isKellerSegelSolution_def (χ : ℝ → ℝ) (f_u f_v : ℝ → ℝ → ℝ) (T : ℝ)
    (u v : ℝ → Torus2Pi 2 → ℝ) : IsKellerSegelSolution χ f_u f_v T u v ↔
      (∀ t ∈ Set.Icc 0 T, TorusContDiff 2 (u t)) ∧ (∀ t ∈ Set.Icc 0 T, TorusContDiff 2 (v t)) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ j,
        TorusContDiff 1 fun x ↦ torusGrad (u t) x j - χ (u t x) * torusGrad (v t) x j) ∧
      (∀ t ∈ Set.Ioo 0 T, ∀ x, HasDerivAt (fun s ↦ u s x) (ksRhsU χ f_u (u t) (v t) x) t) ∧
      (∀ t ∈ Set.Ioo 0 T, ∀ x, HasDerivAt (fun s ↦ v s x) (ksRhsV f_v (u t) (v t) x) t) := by rfl

/-- Mass-normalized advection–diffusion operator `𝒜_u ρ_u` for the cell species. -/
def ksAdvDiffU {d : ℕ} (Z_u Z_v : ℝ) (χ : ℝ → ℝ) (ρ_u ρ_v : Torus2Pi d → ℝ)
    (x : Torus2Pi d) : ℝ :=
  torusDiv (fun y j ↦ torusGrad ρ_u y j - (Z_v / Z_u) * χ (Z_u * ρ_u y) * torusGrad ρ_v y j) x

/-- Definitional unfolding of `ksAdvDiffU`. -/
theorem ksAdvDiffU_def {d : ℕ} (Z_u Z_v : ℝ) (χ : ℝ → ℝ) (ρ_u ρ_v : Torus2Pi d → ℝ)
    (x : Torus2Pi d) : ksAdvDiffU Z_u Z_v χ ρ_u ρ_v x = torusDiv (fun y j ↦
      torusGrad ρ_u y j - (Z_v / Z_u) * χ (Z_u * ρ_u y) * torusGrad ρ_v y j) x := by rfl

/-- Mass-normalized diffusion operator `𝒜_v ρ_v = Δρ_v` for the chemical species. -/
def ksAdvDiffV {d : ℕ} (ρ_v : Torus2Pi d → ℝ) (x : Torus2Pi d) : ℝ := torusLaplacian ρ_v x

/-- Definitional unfolding of `ksAdvDiffV`. -/
theorem ksAdvDiffV_def {d : ℕ} (ρ_v : Torus2Pi d → ℝ) (x : Torus2Pi d) :
    ksAdvDiffV ρ_v x = torusLaplacian ρ_v x := by rfl

/-- Mass-normalized reaction operator `ℬ_u(ρ_u, ρ_v) = f_u(Z_u ρ_u, Z_v ρ_v) / Z_u`. -/
def ksReactionU {d : ℕ} (Z_u Z_v : ℝ) (f_u : ℝ → ℝ → ℝ) (ρ_u ρ_v : Torus2Pi d → ℝ)
    (x : Torus2Pi d) : ℝ := f_u (Z_u * ρ_u x) (Z_v * ρ_v x) / Z_u

/-- Definitional unfolding of `ksReactionU`. -/
theorem ksReactionU_def {d : ℕ} (Z_u Z_v : ℝ) (f_u : ℝ → ℝ → ℝ) (ρ_u ρ_v : Torus2Pi d → ℝ)
    (x : Torus2Pi d) : ksReactionU Z_u Z_v f_u ρ_u ρ_v x =
      f_u (Z_u * ρ_u x) (Z_v * ρ_v x) / Z_u := by rfl

/-- Mass-normalized reaction operator `ℬ_v(ρ_u, ρ_v) = f_v(Z_u ρ_u, Z_v ρ_v) / Z_v`. -/
def ksReactionV {d : ℕ} (Z_u Z_v : ℝ) (f_v : ℝ → ℝ → ℝ) (ρ_u ρ_v : Torus2Pi d → ℝ)
    (x : Torus2Pi d) : ℝ := f_v (Z_u * ρ_u x) (Z_v * ρ_v x) / Z_v

/-- Definitional unfolding of `ksReactionV`. -/
theorem ksReactionV_def {d : ℕ} (Z_u Z_v : ℝ) (f_v : ℝ → ℝ → ℝ) (ρ_u ρ_v : Torus2Pi d → ℝ)
    (x : Torus2Pi d) : ksReactionV Z_u Z_v f_v ρ_u ρ_v x =
      f_v (Z_u * ρ_u x) (Z_v * ρ_v x) / Z_v := by rfl

/-- Classical periodic solution predicate for the mass-normalized 2D Keller–Segel system. -/
def IsNormalizedKellerSegelSolution (Z_u Z_v : ℝ) (χ : ℝ → ℝ) (f_u f_v : ℝ → ℝ → ℝ) (T : ℝ)
    (ρ_u ρ_v : ℝ → Torus2Pi 2 → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 T, TorusContDiff 2 (ρ_u t)) ∧ (∀ t ∈ Set.Icc 0 T, TorusContDiff 2 (ρ_v t)) ∧
  (∀ t ∈ Set.Icc 0 T, ∀ j, TorusContDiff 1 fun x ↦
    torusGrad (ρ_u t) x j - (Z_v / Z_u) * χ (Z_u * ρ_u t x) * torusGrad (ρ_v t) x j) ∧
  (∀ t ∈ Set.Ioo 0 T, ∀ x, HasDerivAt (fun s ↦ ρ_u s x) (ksAdvDiffU Z_u Z_v χ (ρ_u t) (ρ_v t) x +
    ksReactionU Z_u Z_v f_u (ρ_u t) (ρ_v t) x) t) ∧
  (∀ t ∈ Set.Ioo 0 T, ∀ x, HasDerivAt (fun s ↦ ρ_v s x) (ksAdvDiffV (ρ_v t) x +
    ksReactionV Z_u Z_v f_v (ρ_u t) (ρ_v t) x) t)

/-- Definitional unfolding of `IsNormalizedKellerSegelSolution`. -/
theorem isNormalizedKellerSegelSolution_def (Z_u Z_v : ℝ) (χ : ℝ → ℝ) (f_u f_v : ℝ → ℝ → ℝ)
    (T : ℝ) (ρ_u ρ_v : ℝ → Torus2Pi 2 → ℝ) :
    IsNormalizedKellerSegelSolution Z_u Z_v χ f_u f_v T ρ_u ρ_v ↔
      (∀ t ∈ Set.Icc 0 T, TorusContDiff 2 (ρ_u t)) ∧ (∀ t ∈ Set.Icc 0 T, TorusContDiff 2 (ρ_v t)) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ j, TorusContDiff 1 fun x ↦
        torusGrad (ρ_u t) x j - (Z_v / Z_u) * χ (Z_u * ρ_u t x) * torusGrad (ρ_v t) x j) ∧
      (∀ t ∈ Set.Ioo 0 T, ∀ x, HasDerivAt (fun s ↦ ρ_u s x) (ksAdvDiffU Z_u Z_v χ (ρ_u t)
        (ρ_v t) x + ksReactionU Z_u Z_v f_u (ρ_u t) (ρ_v t) x) t) ∧
      (∀ t ∈ Set.Ioo 0 T, ∀ x, HasDerivAt (fun s ↦ ρ_v s x)
        (ksAdvDiffV (ρ_v t) x + ksReactionV Z_u Z_v f_v (ρ_u t) (ρ_v t) x) t) := by rfl

private theorem ksRhsU_const_mul {Z_u Z_v : ℝ} (hZu : Z_u ≠ 0) (χ : ℝ → ℝ) (f_u : ℝ → ℝ → ℝ)
    {ρ_u ρ_v : Torus2Pi 2 → ℝ} (hρu : TorusContDiff 2 ρ_u) (hρv : TorusContDiff 2 ρ_v)
    (hflux : ∀ j, TorusContDiff 1 fun x ↦
      torusGrad ρ_u x j - (Z_v / Z_u) * χ (Z_u * ρ_u x) * torusGrad ρ_v x j) (x : Torus2Pi 2) :
    ksRhsU χ f_u (fun y ↦ Z_u * ρ_u y) (fun y ↦ Z_v * ρ_v y) x =
      Z_u * (ksAdvDiffU Z_u Z_v χ ρ_u ρ_v x + ksReactionU Z_u Z_v f_u ρ_u ρ_v x) := by
  rw [ksRhsU_def, show (fun y j ↦ torusGrad (fun w ↦ Z_u * ρ_u w) y j -
        χ (Z_u * ρ_u y) * torusGrad (fun w ↦ Z_v * ρ_v w) y j) =
      fun y j ↦ Z_u * (torusGrad ρ_u y j - (Z_v / Z_u) * χ (Z_u * ρ_u y) * torusGrad ρ_v y j) by
      ext y j; rw [torusGrad_const_mul Z_u (hρu.of_le (by norm_num)) y j,
        torusGrad_const_mul Z_v (hρv.of_le (by norm_num)) y j]; field_simp [hZu],
    torusDiv_const_mul Z_u hflux x, ksAdvDiffU_def, ksReactionU_def]
  field_simp [hZu]

/-- Exact equivalence between `equ:KS` and its mass-normalized counterpart under `u = Z_u ρ_u`,
`v = Z_v ρ_v` (`Z_u ≠ 0`, `Z_v ≠ 0`). -/
theorem isKellerSegelSolution_normalized_iff {Z_u Z_v : ℝ} (hZu : Z_u ≠ 0) (hZv : Z_v ≠ 0)
    (χ : ℝ → ℝ) (f_u f_v : ℝ → ℝ → ℝ) (T : ℝ) (u v ρ_u ρ_v : ℝ → Torus2Pi 2 → ℝ)
    (hu : ∀ t x, u t x = Z_u * ρ_u t x) (hv : ∀ t x, v t x = Z_v * ρ_v t x) :
    IsKellerSegelSolution χ f_u f_v T u v ↔
      IsNormalizedKellerSegelSolution Z_u Z_v χ f_u f_v T ρ_u ρ_v := by
  obtain rfl : u = fun t x ↦ Z_u * ρ_u t x := funext fun t ↦ funext (hu t)
  obtain rfl : v = fun t x ↦ Z_v * ρ_v t x := funext fun t ↦ funext (hv t)
  have hsu : (∀ t ∈ Set.Icc 0 T, TorusContDiff 2 fun x ↦ Z_u * ρ_u t x) ↔
      ∀ t ∈ Set.Icc 0 T, TorusContDiff 2 (ρ_u t) :=
    forall₂_congr fun _ _ ↦ torusContDiff_const_mul_iff hZu _
  have hsv : (∀ t ∈ Set.Icc 0 T, TorusContDiff 2 fun x ↦ Z_v * ρ_v t x) ↔
      ∀ t ∈ Set.Icc 0 T, TorusContDiff 2 (ρ_v t) :=
    forall₂_congr fun _ _ ↦ torusContDiff_const_mul_iff hZv _
  have hflux t (hρu : TorusContDiff 2 (ρ_u t)) (hρv : TorusContDiff 2 (ρ_v t)) :
      (∀ j, TorusContDiff 1 fun x ↦ torusGrad (fun y ↦ Z_u * ρ_u t y) x j - χ (Z_u * ρ_u t x) *
        torusGrad (fun y ↦ Z_v * ρ_v t y) x j) ↔ ∀ j, TorusContDiff 1 fun x ↦
        torusGrad (ρ_u t) x j - (Z_v / Z_u) * χ (Z_u * ρ_u t x) * torusGrad (ρ_v t) x j :=
    forall_congr' fun j ↦ by
      rw [show (fun x ↦ torusGrad (fun y ↦ Z_u * ρ_u t y) x j - χ (Z_u * ρ_u t x) *
          torusGrad (fun y ↦ Z_v * ρ_v t y) x j) = fun x ↦ Z_u * (torusGrad (ρ_u t) x j -
          (Z_v / Z_u) * χ (Z_u * ρ_u t x) * torusGrad (ρ_v t) x j) from funext fun x ↦ by
          rw [torusGrad_const_mul Z_u (hρu.of_le (by norm_num)) x j,
            torusGrad_const_mul Z_v (hρv.of_le (by norm_num)) x j]; field_simp [hZu],
        torusContDiff_const_mul_iff hZu]
  have hrv t (hρv : TorusContDiff 2 (ρ_v t)) x : ksRhsV f_v (fun y ↦ Z_u * ρ_u t y)
      (fun y ↦ Z_v * ρ_v t y) x = Z_v * (ksAdvDiffV (ρ_v t) x + ksReactionV Z_u Z_v f_v
        (ρ_u t) (ρ_v t) x) := by
    rw [ksRhsV_def, torusLaplacian_const_mul Z_v hρv x, ksAdvDiffV_def, ksReactionV_def]
    field_simp [hZv]
  refine ⟨fun h ↦ ⟨hsu.1 h.1, hsv.1 h.2.1, fun t ht ↦ (hflux t (hsu.1 h.1 t ht)
      (hsv.1 h.2.1 t ht)).1 (h.2.2.1 t ht), fun t ht x ↦ ?_, fun t ht x ↦ ?_⟩,
    fun h ↦ ⟨hsu.2 h.1, hsv.2 h.2.1, fun t ht ↦ (hflux t (h.1 t ht) (h.2.1 t ht)).2
      (h.2.2.1 t ht), fun t ht x ↦ ?_, fun t ht x ↦ ?_⟩⟩
  · have hi := Set.Ioo_subset_Icc_self ht
    rw [← hasDerivAt_const_mul_iff hZu, ← ksRhsU_const_mul hZu χ f_u (hsu.1 h.1 t hi)
      (hsv.1 h.2.1 t hi) ((hflux t (hsu.1 h.1 t hi) (hsv.1 h.2.1 t hi)).1 (h.2.2.1 t hi)) x]
    exact h.2.2.2.1 t ht x
  · rw [← hasDerivAt_const_mul_iff hZv, ← hrv t (hsv.1 h.2.1 t (Set.Ioo_subset_Icc_self ht)) x]
    exact h.2.2.2.2 t ht x
  · have hi := Set.Ioo_subset_Icc_self ht
    rw [ksRhsU_const_mul hZu χ f_u (h.1 t hi) (h.2.1 t hi) (h.2.2.1 t hi) x,
      hasDerivAt_const_mul_iff hZu]; exact h.2.2.2.1 t ht x
  · rw [hrv t (h.2.1 t (Set.Ioo_subset_Icc_self ht)) x, hasDerivAt_const_mul_iff hZv]
    exact h.2.2.2.2 t ht x

/-- Corrected Kolmogorov drift field `b_u(x) = +(Z_v / (Z_u ρ_u(x))) χ(Z_u ρ_u(x)) ∇ρ_v(x)`. -/
def ksKolmogorovDriftU {d : ℕ} (Z_u Z_v : ℝ) (χ : ℝ → ℝ) (ρ_u ρ_v : Torus2Pi d → ℝ)
    (x : Torus2Pi d) (j : Fin d) : ℝ :=
  (Z_v / (Z_u * ρ_u x)) * χ (Z_u * ρ_u x) * torusGrad ρ_v x j

/-- Definitional unfolding of `ksKolmogorovDriftU`. -/
theorem ksKolmogorovDriftU_def {d : ℕ} (Z_u Z_v : ℝ) (χ : ℝ → ℝ) (ρ_u ρ_v : Torus2Pi d → ℝ)
    (x : Torus2Pi d) (j : Fin d) : ksKolmogorovDriftU Z_u Z_v χ ρ_u ρ_v x j =
      (Z_v / (Z_u * ρ_u x)) * χ (Z_u * ρ_u x) * torusGrad ρ_v x j := by rfl

/-- Corrected cell birth–death reaction rate `f_u(Z_u ρ_u, Z_v ρ_v) / (Z_u ρ_u)`. -/
def ksReactionRateU {d : ℕ} (Z_u Z_v : ℝ) (f_u : ℝ → ℝ → ℝ) (ρ_u ρ_v : Torus2Pi d → ℝ)
    (x : Torus2Pi d) : ℝ := f_u (Z_u * ρ_u x) (Z_v * ρ_v x) / (Z_u * ρ_u x)

/-- Corrected chemical birth–death reaction rate `f_v(Z_u ρ_u, Z_v ρ_v) / (Z_v ρ_v)`. -/
def ksReactionRateV {d : ℕ} (Z_u Z_v : ℝ) (f_v : ℝ → ℝ → ℝ) (ρ_u ρ_v : Torus2Pi d → ℝ)
    (x : Torus2Pi d) : ℝ := f_v (Z_u * ρ_u x) (Z_v * ρ_v x) / (Z_v * ρ_v x)

/-- Exact diffusion strength `kolmogorovDiffusionSigma 1 = √2` matching unit diffusion `Δ`. -/
theorem kolmogorovDiffusionSigma_one : kolmogorovDiffusionSigma 1 = Real.sqrt 2 := by
  rw [kolmogorovDiffusionSigma_def, mul_one]

/-- Exact Kolmogorov forward matching for `ksAdvDiffU` with drift `ksKolmogorovDriftU` and
`σ_u = √2`. -/
theorem kolmogorovForwardTorus_ks_match_u {d : ℕ} {Z_u : ℝ} (Z_v : ℝ) (χ : ℝ → ℝ)
    (ρ_u ρ_v : Torus2Pi d → ℝ) (hZu : Z_u ≠ 0) (hρu_ne : ∀ y, ρ_u y ≠ 0)
    (hρu : TorusContDiff 2 ρ_u)
    (hchemo : ∀ j, TorusContDiff 1 fun y ↦ (Z_v / Z_u) * χ (Z_u * ρ_u y) * torusGrad ρ_v y j)
    (x : Torus2Pi d) :
    kolmogorovForwardTorus (ksKolmogorovDriftU Z_u Z_v χ ρ_u ρ_v)
        (kolmogorovDiffusionSigma 1) ρ_u x = ksAdvDiffU Z_u Z_v χ ρ_u ρ_v x := by
  have hg : ∀ j, TorusContDiff 1 fun y ↦ torusGrad ρ_u y j := fun j ↦ by
    simpa only [torusGrad_def] using torusContDiff_torusPartialDeriv j hρu
  rw [kolmogorovForwardTorus_def, show (fun y j ↦ ksKolmogorovDriftU Z_u Z_v χ ρ_u ρ_v y j * ρ_u y)
      = fun y j ↦ (Z_v / Z_u) * χ (Z_u * ρ_u y) * torusGrad ρ_v y j by
      ext y j; rw [ksKolmogorovDriftU_def]; field_simp [hZu, hρu_ne y],
    kolmogorovDiffusionSigma_sq zero_le_one, show (1 / 2 : ℝ) * (2 * 1) = 1 by ring, one_mul,
    ksAdvDiffU_def, torusDiv_sub hg hchemo x,
    show torusLaplacian ρ_u x = torusDiv (torusGrad ρ_u) x by
      rw [torusLaplacian_def, torusDiv_def]; simp_rw [torusGrad_def]]; ring

/-- Exact Kolmogorov forward matching for `ksAdvDiffV` with zero drift and `σ_v = √2`. -/
theorem kolmogorovForwardTorus_ks_match_v {d : ℕ} (ρ_v : Torus2Pi d → ℝ) (x : Torus2Pi d) :
    kolmogorovForwardTorus (fun _ _ ↦ 0) (kolmogorovDiffusionSigma 1) ρ_v x = ksAdvDiffV ρ_v x := by
  rw [kolmogorovForwardTorus_def]; simp only [zero_mul, torusDiv_zero, neg_zero, zero_add]
  rw [kolmogorovDiffusionSigma_sq zero_le_one, show (1 / 2 : ℝ) * (2 * 1) = 1 by ring, one_mul,
    ksAdvDiffV_def]

/-- Multiplicative consistency `ksReactionRateU * ρ_u = ksReactionU` whenever `ρ_u x ≠ 0`. -/
theorem ksReactionRateU_mul {d : ℕ} {Z_u : ℝ} (Z_v : ℝ) (f_u : ℝ → ℝ → ℝ)
    (ρ_u ρ_v : Torus2Pi d → ℝ) {x : Torus2Pi d} (hρ : ρ_u x ≠ 0) :
    ksReactionRateU Z_u Z_v f_u ρ_u ρ_v x * ρ_u x = ksReactionU Z_u Z_v f_u ρ_u ρ_v x := by
  rw [ksReactionRateU, ksReactionU_def]; field_simp [hρ]

/-- Multiplicative consistency `ksReactionRateV * ρ_v = ksReactionV` whenever `ρ_v x ≠ 0`. -/
theorem ksReactionRateV_mul {d : ℕ} (Z_u : ℝ) {Z_v : ℝ} (f_v : ℝ → ℝ → ℝ)
    (ρ_u ρ_v : Torus2Pi d → ℝ) {x : Torus2Pi d} (hρ : ρ_v x ≠ 0) :
    ksReactionRateV Z_u Z_v f_v ρ_u ρ_v x * ρ_v x = ksReactionV Z_u Z_v f_v ρ_u ρ_v x := by
  rw [ksReactionRateV, ksReactionV_def]; field_simp [hρ]

private theorem integral_allenCahn_profile :
    ∫ x : Torus2Pi 2, torusSin (x 0) ^ 2 * torusCos (x 1) ^ 2 ∂torusMeasure 2 = Real.pi ^ 2 := by
  rw [show (fun x : Torus2Pi 2 ↦ torusSin (x 0) ^ 2 * torusCos (x 1) ^ 2) =
      fun x ↦ ∏ i : Fin 2, (![fun θ ↦ torusSin θ ^ 2, fun θ ↦ torusCos θ ^ 2] i) (x i) by
    ext x; rw [Fin.prod_univ_two]; rfl,
    torusMeasure_def, integral_fintype_prod_eq_prod, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    integral_torusSin_sq, integral_torusCos_sq]; ring

private theorem integral_case2V0_profile :
    ∫ x : Torus2Pi 2, (torusCos (x 0) + torusCos (x 1) + 2) ∂torusMeasure 2 = 8 * Real.pi ^ 2 := by
  have hc i : ∫ x : Torus2Pi 2, torusCos (x i) ∂torusMeasure 2 = 0 := by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [show (fun x : Torus2Pi 2 ↦ torusCos (x 0)) = fun x ↦
          ∏ j : Fin 2, (![torusCos, fun _ ↦ (1 : ℝ)] j) (x j) by
        ext x; rw [Fin.prod_univ_two]; simp,
        torusMeasure_def, integral_fintype_prod_eq_prod, Fin.prod_univ_two]
      simp [integral_torusCos]
    · rw [show (fun x : Torus2Pi 2 ↦ torusCos (x 1)) = fun x ↦
          ∏ j : Fin 2, (![fun _ ↦ (1 : ℝ), torusCos] j) (x j) by
        ext x; rw [Fin.prod_univ_two]; simp,
        torusMeasure_def, integral_fintype_prod_eq_prod, Fin.prod_univ_two]
      simp [integral_torusCos]
  have hi i := int_cont (g := fun x : Torus2Pi 2 ↦ torusCos (x i))
    (continuous_torusCos.comp (continuous_apply i))
  have hi01 := int_cont (g := fun x : Torus2Pi 2 ↦ torusCos (x 0) + torusCos (x 1))
    ((continuous_torusCos.comp (continuous_apply 0)).add
      (continuous_torusCos.comp (continuous_apply 1)))
  rw [integral_add hi01 (integrable_const 2), integral_add (hi 0) (hi 1), hc 0, hc 1,
    show ∫ _ : Torus2Pi 2, (2 : ℝ) ∂torusMeasure 2 = 8 * Real.pi ^ 2 by
      rw [← torusMass_def, torusMass_const]; ring]; ring

/-- Section 4 unscaled reaction discrepancy (`arXiv:2510.27615v3`, Section 4): omitting division by
`Z_v` yields `-56 π^4` instead of `-7 π^2` on the Case 2 initial profiles. -/
theorem ks_unscaled_reaction_discrepancy :
    let u₀ : Torus2Pi 2 → ℝ := fun x ↦ torusSin (x 0) ^ 2 * torusCos (x 1) ^ 2
    let v₀ : Torus2Pi 2 → ℝ := fun x ↦ torusCos (x 0) + torusCos (x 1) + 2
    let Z_v : ℝ := 8 * Real.pi ^ 2
    (∫ x : Torus2Pi 2, Z_v * (u₀ x - v₀ x) ∂torusMeasure 2) = -56 * Real.pi ^ 4 ∧
      (∫ x : Torus2Pi 2, (u₀ x - v₀ x) ∂torusMeasure 2) = -7 * Real.pi ^ 2 ∧
      (∫ x : Torus2Pi 2, Z_v * (u₀ x - v₀ x) ∂torusMeasure 2) ≠
        ∫ x : Torus2Pi 2, (u₀ x - v₀ x) ∂torusMeasure 2 := by
  intro u₀ v₀ Z_v
  have hu := int_cont (g := u₀) (((continuous_torusSin.comp (continuous_apply 0)).pow 2).mul
    ((continuous_torusCos.comp (continuous_apply 1)).pow 2))
  have hv := int_cont (g := v₀) (((continuous_torusCos.comp (continuous_apply 0)).add
    (continuous_torusCos.comp (continuous_apply 1))).add continuous_const)
  have hd : ∫ x : Torus2Pi 2, (u₀ x - v₀ x) ∂torusMeasure 2 = -7 * Real.pi ^ 2 := by
    rw [integral_sub hu hv, integral_allenCahn_profile, integral_case2V0_profile]; ring
  have hs : ∫ x : Torus2Pi 2, Z_v * (u₀ x - v₀ x) ∂torusMeasure 2 = -56 * Real.pi ^ 4 := by
    rw [integral_const_mul, hd]; dsimp [Z_v]; ring
  refine ⟨hs, hd, ?_⟩; rw [hs, hd]; intro heq
  have hpi : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
  have hpi2 : (1 : ℝ) < Real.pi ^ 2 := by nlinarith
  nlinarith

private theorem realTrigProd10_eq (x : Torus2Pi 2) :
    Real.sqrt (2 * Real.pi) * realTrigProd ![1, 0] x = realTrig1D 1 (x 0) := by
  rw [realTrigProd_def, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [show realTrig1D 0 (x 1) = (Real.sqrt (2 * Real.pi))⁻¹ by rw [realTrig1D_def]; simp]
  field_simp [(Real.sqrt_pos.2 (by positivity : 0 < 2 * Real.pi)).ne']

/-- Section 4 diffusion strength discrepancy (`arXiv:2510.27615v3`, Section 4): setting `σ = 1`
in `kolmogorovForwardTorus` gives `(1 / 2) Δ` instead of `Δ` on `realTrig1D 1 (x 0)`. -/
theorem ks_sigma_one_diffusion_discrepancy :
    kolmogorovForwardTorus (fun _ _ ↦ 0) 1 (fun x : Torus2Pi 2 ↦ realTrig1D 1 (x 0)) ≠
      torusLaplacian (fun x : Torus2Pi 2 ↦ realTrig1D 1 (x 0)) := by
  let f : Torus2Pi 2 → ℝ := fun x ↦ realTrig1D 1 (x 0)
  intro heq; have h0 := congrFun heq 0; rw [kolmogorovForwardTorus_def] at h0
  simp only [zero_mul, torusDiv_zero, neg_zero, zero_add, one_pow, mul_one] at h0
  rw [show torusLaplacian f 0 = -f 0 by
      rw [show f = fun x ↦ Real.sqrt (2 * Real.pi) * realTrigProd ![1, 0] x from
          funext fun x ↦ (realTrigProd10_eq x).symm,
        torusLaplacian_const_mul _ (torusContDiff_realTrigProd 2 ![1, 0]) 0,
        torusLaplacian_realTrigProd10]; ring,
    show f 0 = (Real.sqrt Real.pi)⁻¹ by
      change realTrig1D 1 ((0 : ℝ) : AddCircle (2 * Real.pi)) = _; rw [realTrig1D_coe]; simp] at h0
  linarith [inv_pos.2 (Real.sqrt_pos.2 Real.pi_pos)]

/-- Section 4 chemotactic drift sign discrepancy (`arXiv:2510.27615v3`, Section 4 and Algorithm 5):
`b_u = -∇ρ_v` differs from `ksAdvDiffU` at `x = 0` on `ρ_u ≡ 1`, `ρ_v(x) = 2 + cos(x_0)`. -/
theorem ks_drift_sign_discrepancy :
    let ρ_u : Torus2Pi 2 → ℝ := fun _ ↦ 1
    let ρ_v : Torus2Pi 2 → ℝ := fun x ↦ 2 + torusCos (x 0)
    kolmogorovForwardTorus (fun y j ↦ -torusGrad ρ_v y j) (kolmogorovDiffusionSigma 1) ρ_u ≠
      ksAdvDiffU 1 1 id ρ_u ρ_v := by
  intro ρ_u ρ_v
  have hρv : ρ_v = fun x ↦ 2 + (Real.sqrt Real.pi * Real.sqrt (2 * Real.pi)) *
      realTrigProd ![1, 0] x := by
    ext x; change 2 + torusCos (x 0) = _
    rw [torusCos_eq_realTrig1D, ← realTrigProd10_eq x]; ring
  have hlap : torusLaplacian ρ_v 0 = -1 := by
    rw [hρv, torusLaplacian_add (torusContDiff_const 2 2)
      ((torusContDiff_realTrigProd 2 ![1, 0]).const_mul _) 0, torusLaplacian_const, zero_add,
      torusLaplacian_const_mul _ (torusContDiff_realTrigProd 2 ![1, 0]) 0,
      torusLaplacian_realTrigProd10, show realTrigProd ![1, 0] 0 =
        (Real.sqrt Real.pi)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ by
        have h := realTrigProd10_eq 0
        rw [show realTrig1D 1 ((0 : Torus2Pi 2) 0) = (Real.sqrt Real.pi)⁻¹ by
          change realTrig1D 1 ((0 : ℝ) : AddCircle (2 * Real.pi)) = _; rw [realTrig1D_coe]; simp]
          at h
        have hs : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
        field_simp [hs] at h ⊢; exact h]
    field_simp [(Real.sqrt_pos.2 Real.pi_pos).ne',
      (Real.sqrt_pos.2 (by positivity : 0 < 2 * Real.pi)).ne']
  have hdg : torusDiv (torusGrad ρ_v) 0 = torusLaplacian ρ_v 0 := by
    rw [torusDiv_def, torusLaplacian_def]; simp_rw [torusGrad_def]
  have hkol : kolmogorovForwardTorus (fun y j ↦ -torusGrad ρ_v y j)
      (kolmogorovDiffusionSigma 1) ρ_u 0 = -1 := by
    rw [kolmogorovForwardTorus_def, kolmogorovDiffusionSigma_sq zero_le_one,
      show (1 / 2 : ℝ) * (2 * 1) = 1 by ring, one_mul, torusLaplacian_const, add_zero,
      show (fun y j ↦ -torusGrad ρ_v y j * ρ_u y) = fun y j ↦ -torusGrad ρ_v y j by
        ext y j; simp [ρ_u], torusDiv_neg, neg_neg, hdg, hlap]
  have hks : ksAdvDiffU 1 1 id ρ_u ρ_v 0 = 1 := by
    rw [ksAdvDiffU_def, show (fun y j ↦ torusGrad ρ_u y j - (1 / 1) * id (1 * ρ_u y) *
        torusGrad ρ_v y j) = fun y j ↦ -torusGrad ρ_v y j by ext y j; simp [ρ_u, torusGrad_const],
      torusDiv_neg, hdg, hlap]; ring
  intro heq; have h0 := congrFun heq 0; linarith [h0, hkol, hks]

end KellerSegel

/-! ### 6. Section 5: Analytical Benchmarks (Cases 1, 2, and 4) -/

section NumericalBenchmarks

/-- Allen–Cahn per-density reaction rate `r(u) = 1 - u ^ 2` (Case 1, `eq:ac_pde`). -/
def allenCahnReaction (u : ℝ) : ℝ := 1 - u ^ 2

/-- Multiplicative form `allenCahnReaction u * u = u - u ^ 3` matching `eq:ac_pde`. -/
theorem allenCahnReaction_mul_self (u : ℝ) : allenCahnReaction u * u = u - u ^ 3 := by
  rw [allenCahnReaction]; ring

/-- Allen–Cahn 2D periodic initial condition `u₀(x) = sin²(x₀) cos²(x₁)` (`eq:ac_ic`). -/
def allenCahnIC (x : Torus2Pi 2) : ℝ := torusSin (x 0) ^ 2 * torusCos (x 1) ^ 2

/-- Nonnegativity of `allenCahnIC`. -/
theorem allenCahnIC_nonneg (x : Torus2Pi 2) : 0 ≤ allenCahnIC x := by rw [allenCahnIC]; positivity

/-- Unit upper bound `allenCahnIC x ≤ 1`. -/
theorem allenCahnIC_le_one (x : Torus2Pi 2) : allenCahnIC x ≤ 1 := by
  rw [allenCahnIC]
  have hs : torusSin (x 0) ^ 2 ≤ 1 := by
    nlinarith [abs_nonneg (torusSin (x 0)), abs_torusSin_le_one (x 0), sq_abs (torusSin (x 0))]
  have hc : torusCos (x 1) ^ 2 ≤ 1 := by
    nlinarith [abs_nonneg (torusCos (x 1)), abs_torusCos_le_one (x 1), sq_abs (torusCos (x 1))]
  nlinarith [sq_nonneg (torusSin (x 0)), sq_nonneg (torusCos (x 1))]

/-- Smoothness `TorusContDiff ⊤ allenCahnIC`. -/
theorem torusContDiff_allenCahnIC : TorusContDiff ⊤ allenCahnIC := by
  rw [torusContDiff_def, show torusLift allenCahnIC =
      fun x : Fin 2 → ℝ ↦ Real.sin (x 0) ^ 2 * Real.cos (x 1) ^ 2 from
    funext fun x ↦ by simp [torusLift_def, allenCahnIC]]; fun_prop

/-- Exact initial total mass `torusMass allenCahnIC = π^2`. -/
theorem torusMass_allenCahnIC : torusMass allenCahnIC = Real.pi ^ 2 := by
  rw [torusMass_def]; exact integral_allenCahn_profile

/-- Case 2 cell initial condition `u₀(x) = sin²(x₀) cos²(x₁)` (`equ:case1`). -/
def case2U0 (x : Torus2Pi 2) : ℝ := allenCahnIC x

/-- Case 2 chemical initial condition `v₀(x) = cos(x₀) + cos(x₁) + 2` (`equ:case1`). -/
def case2V0 (x : Torus2Pi 2) : ℝ := torusCos (x 0) + torusCos (x 1) + 2

/-- Nonnegativity of `case2U0`. -/
theorem case2U0_nonneg (x : Torus2Pi 2) : 0 ≤ case2U0 x := allenCahnIC_nonneg x

/-- Nonnegativity of `case2V0`. -/
theorem case2V0_nonneg (x : Torus2Pi 2) : 0 ≤ case2V0 x := by
  rw [case2V0]
  linarith [(abs_le.1 (abs_torusCos_le_one (x 0))).1, (abs_le.1 (abs_torusCos_le_one (x 1))).1]

/-- Smoothness `TorusContDiff ⊤ case2U0`. -/
theorem torusContDiff_case2U0 : TorusContDiff ⊤ case2U0 := torusContDiff_allenCahnIC

/-- Smoothness `TorusContDiff ⊤ case2V0`. -/
theorem torusContDiff_case2V0 : TorusContDiff ⊤ case2V0 := by
  rw [torusContDiff_def, show torusLift case2V0 =
      fun x : Fin 2 → ℝ ↦ Real.cos (x 0) + Real.cos (x 1) + 2 from
    funext fun x ↦ by simp [torusLift_def, case2V0]]; fun_prop

/-- Exact Case 2 cell initial mass `torusMass case2U0 = π^2`. -/
theorem torusMass_case2U0 : torusMass case2U0 = Real.pi ^ 2 := torusMass_allenCahnIC

/-- Exact Case 2 chemical initial mass `torusMass case2V0 = 8 π^2`. -/
theorem torusMass_case2V0 : torusMass case2V0 = 8 * Real.pi ^ 2 := by
  rw [torusMass_def]; exact integral_case2V0_profile

/-- Case 2 cell mass conservation `torusMass (u t) = π^2` for all `t ∈ [0, T]`. -/
theorem case2_cell_mass_conserved {T : ℝ} (hT : 0 < T) {u v : ℝ → Torus2Pi 2 → ℝ}
    (hsol : IsKellerSegelSolution id (fun _ _ ↦ 0) (fun u' v' ↦ u' - v') T u v)
    (hu0 : u 0 = case2U0)
    (hu_c : ContinuousOn (fun p : ℝ × Torus2Pi 2 ↦ u p.1 p.2) (Set.Icc 0 T ×ˢ Set.univ))
    (hut_c : ContinuousOn (fun p : ℝ × Torus2Pi 2 ↦
        ksRhsU id (fun _ _ ↦ 0) (u p.1) (v p.1) p.2) (Set.Ioo 0 T ×ˢ Set.univ)) :
    ∀ t ∈ Set.Icc 0 T, torusMass (u t) = Real.pi ^ 2 := by
  have hc := eq_const_of_continuousOn_of_hasDerivAt_zero hT (continuousOn_torusMass hu_c)
    fun t ht ↦ by
      have hl := hasDerivAt_torusMass (isOpen_Ioo.mem_nhds ht)
        (fun s hs ↦ (hsol.1 s (Set.Ioo_subset_Icc_self hs)).continuous) hut_c
        (fun s hs x ↦ hsol.2.2.2.1 s hs x)
      rwa [show torusMass (ksRhsU id (fun _ _ ↦ 0) (u t) (v t)) = 0 by
        rw [torusMass_def]; simp_rw [ksRhsU_def, add_zero]
        exact integral_torusDiv_eq_zero _ (hsol.2.2.1 t (Set.Ioo_subset_Icc_self ht))] at hl
  intro t ht; rw [hc t ht, hu0, torusMass_case2U0]

/-- Case 2 chemical mass differential equation on `(0, T)`. -/
theorem case2_chemical_mass_ode_hasDerivAt {T : ℝ} {u v : ℝ → Torus2Pi 2 → ℝ}
    (hsol : IsKellerSegelSolution id (fun _ _ ↦ 0) (fun u' v' ↦ u' - v') T u v)
    (hu0 : u 0 = case2U0)
    (hu_c : ContinuousOn (fun p : ℝ × Torus2Pi 2 ↦ u p.1 p.2) (Set.Icc 0 T ×ˢ Set.univ))
    (hut_c : ContinuousOn (fun p : ℝ × Torus2Pi 2 ↦
        ksRhsU id (fun _ _ ↦ 0) (u p.1) (v p.1) p.2) (Set.Ioo 0 T ×ˢ Set.univ))
    (hvt_c : ContinuousOn (fun p : ℝ × Torus2Pi 2 ↦
        ksRhsV (fun u' v' ↦ u' - v') (u p.1) (v p.1) p.2) (Set.Ioo 0 T ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (fun s ↦ torusMass (v s)) (-(torusMass (v t)) + Real.pi ^ 2) t := by
  have hT : 0 < T := ht.1.trans ht.2
  have hl := hasDerivAt_torusMass (isOpen_Ioo.mem_nhds ht)
    (fun s hs ↦ (hsol.2.1 s (Set.Ioo_subset_Icc_self hs)).continuous) hvt_c
    (fun s hs x ↦ hsol.2.2.2.2 s hs x)
  have hi := Set.Ioo_subset_Icc_self ht
  have huc := (hsol.1 t hi).continuous; have hvc := (hsol.2.1 t hi).continuous
  rwa [show torusMass (ksRhsV (fun u' v' ↦ u' - v') (u t) (v t)) = -(torusMass (v t)) + Real.pi ^ 2
      by rw [torusMass_def]; simp_rw [ksRhsV_def]
         rw [integral_add (int_cont (g := torusLaplacian (v t))
             (continuous_torusLaplacian (hsol.2.1 t hi)))
           (int_cont (g := fun x ↦ u t x - v t x) (huc.sub hvc)),
           integral_torusLaplacian_eq_zero _ (hsol.2.1 t hi), zero_add,
           integral_sub (int_cont huc) (int_cont hvc), ← torusMass_def, ← torusMass_def,
           case2_cell_mass_conserved hT hsol hu0 hu_c hut_c t hi]; ring] at hl

/-- Case 2 chemical mass differential equation on `[0, T]` (`HasDerivWithinAt`). -/
theorem case2_chemical_mass_ode {T : ℝ} (hT : 0 < T) {u v : ℝ → Torus2Pi 2 → ℝ}
    (hsol : IsKellerSegelSolution id (fun _ _ ↦ 0) (fun u' v' ↦ u' - v') T u v)
    (hu0 : u 0 = case2U0)
    (hu_c : ContinuousOn (fun p : ℝ × Torus2Pi 2 ↦ u p.1 p.2) (Set.Icc 0 T ×ˢ Set.univ))
    (hv_c : ContinuousOn (fun p : ℝ × Torus2Pi 2 ↦ v p.1 p.2) (Set.Icc 0 T ×ˢ Set.univ))
    (hut_c : ContinuousOn (fun p : ℝ × Torus2Pi 2 ↦
        ksRhsU id (fun _ _ ↦ 0) (u p.1) (v p.1) p.2) (Set.Ioo 0 T ×ˢ Set.univ))
    (hvt_c : ContinuousOn (fun p : ℝ × Torus2Pi 2 ↦
        ksRhsV (fun u' v' ↦ u' - v') (u p.1) (v p.1) p.2) (Set.Ioo 0 T ×ˢ Set.univ)) :
    ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (fun s ↦ torusMass (v s))
      (-(torusMass (v t)) + Real.pi ^ 2) (Set.Icc 0 T) t :=
  hasDerivWithinAt_Icc_of_hasDerivAt_Ioo hT (continuousOn_torusMass hv_c)
    ((continuousOn_torusMass hv_c).neg.add continuousOn_const) fun t ht ↦
    case2_chemical_mass_ode_hasDerivAt hsol hu0 hu_c hut_c hvt_c (t := t) ht

/-- Exact closed-form solution `torusMass (v t) = π^2 + 7 π^2 exp(-t)` on `[0, T]`. -/
theorem case2_chemical_mass_exact {T : ℝ} (hT : 0 < T) {u v : ℝ → Torus2Pi 2 → ℝ}
    (hsol : IsKellerSegelSolution id (fun _ _ ↦ 0) (fun u' v' ↦ u' - v') T u v)
    (hu0 : u 0 = case2U0) (hv0 : v 0 = case2V0)
    (hu_c : ContinuousOn (fun p : ℝ × Torus2Pi 2 ↦ u p.1 p.2) (Set.Icc 0 T ×ˢ Set.univ))
    (hv_c : ContinuousOn (fun p : ℝ × Torus2Pi 2 ↦ v p.1 p.2) (Set.Icc 0 T ×ˢ Set.univ))
    (hut_c : ContinuousOn (fun p : ℝ × Torus2Pi 2 ↦
        ksRhsU id (fun _ _ ↦ 0) (u p.1) (v p.1) p.2) (Set.Ioo 0 T ×ˢ Set.univ))
    (hvt_c : ContinuousOn (fun p : ℝ × Torus2Pi 2 ↦
        ksRhsV (fun u' v' ↦ u' - v') (u p.1) (v p.1) p.2) (Set.Ioo 0 T ×ˢ Set.univ)) :
    ∀ t ∈ Set.Icc 0 T, torusMass (v t) = Real.pi ^ 2 + 7 * Real.pi ^ 2 * Real.exp (-t) := by
  let g s : ℝ := Real.exp s * (torusMass (v s) - Real.pi ^ 2)
  have hc := eq_const_of_continuousOn_of_hasDerivAt_zero hT (Real.continuous_exp.continuousOn.mul
      ((continuousOn_torusMass hv_c).sub continuousOn_const)) fun t ht ↦ by
    convert (Real.hasDerivAt_exp t).mul ((case2_chemical_mass_ode_hasDerivAt hsol hu0 hu_c
      hut_c hvt_c ht).sub_const (Real.pi ^ 2)) using 1; ring
  intro t ht
  have hm := congrArg (· * Real.exp (-t)) ((hc t ht).trans (show g 0 = 7 * Real.pi ^ 2 by
    dsimp [g]; rw [Real.exp_zero, one_mul, hv0, torusMass_case2V0]; ring))
  dsimp [g] at hm; rw [mul_comm (Real.exp t), mul_assoc, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, mul_one] at hm; linarith

/-- Concrete witness inhabiting `IsKellerSegelSolution` on Case 2 (`u ≡ 2`, `v = 2 + exp(-t)`). -/
theorem witness_case2_isKellerSegelSolution :
    IsKellerSegelSolution id (fun _ _ ↦ 0) (fun u' v' ↦ u' - v') 1
      (fun _ _ ↦ 2) (fun t _ ↦ 2 + Real.exp (-t)) := by
  refine ⟨fun _ _ ↦ torusContDiff_const 2 2, fun _ _ ↦ torusContDiff_const 2 _,
    fun t _ j ↦ ?_, fun t _ x ↦ ?_, fun t _ x ↦ ?_⟩
  · rw [show (fun x : Torus2Pi 2 ↦ torusGrad (fun _ : Torus2Pi 2 ↦ (2 : ℝ)) x j - id 2 *
        torusGrad (fun _ ↦ 2 + Real.exp (-t)) x j) = fun _ ↦ 0 by ext x; simp [torusGrad_const]]
    exact torusContDiff_const 1 0
  · rw [show ksRhsU id (fun _ _ ↦ 0) (fun _ ↦ 2) (fun _ ↦ 2 + Real.exp (-t)) x = 0 by
      rw [ksRhsU_def, add_zero, show (fun (y : Torus2Pi 2) (j : Fin 2) ↦ torusGrad (fun _ ↦
        (2 : ℝ)) y j - id 2 * torusGrad (fun _ ↦ 2 + Real.exp (-t)) y j) = fun _ _ ↦ 0 by
        ext y j; simp [torusGrad_const], torusDiv_zero]]; exact hasDerivAt_const t 2
  · rw [show ksRhsV (fun u' v' ↦ u' - v') (fun _ ↦ 2) (fun _ ↦ 2 + Real.exp (-t)) x =
        -Real.exp (-t) by rw [ksRhsV_def, torusLaplacian_const, zero_add]; ring]
    convert (hasDerivAt_const t (2 : ℝ)).add (hasDerivAt_neg t).exp using 1; ring

/-- Case 4 volume-filling chemotactic sensitivity `χ(u) = 4u / (1 + u²)` (`equ:nonliear`). -/
def case4Chi (u : ℝ) : ℝ := 4 * u / (1 + u ^ 2)

/-- Case 4 per-density sensitivity factor `4 / (1 + u²)` (`equ:nonliear`). -/
def case4ChiPerDensity (u : ℝ) : ℝ := 4 / (1 + u ^ 2)

/-- Case 4 logistic cell reaction `f_u(u, v) = u (1 - u)` (`equ:nonliear`). -/
def case4Fu (u _v : ℝ) : ℝ := u * (1 - u)

/-- Case 4 chemical production/decay reaction `f_v(u, v) = u - v` (`equ:nonliear`). -/
def case4Fv (u v : ℝ) : ℝ := u - v

/-- Uniform bound `|case4Chi u| ≤ 2` across all `u : ℝ`. -/
theorem abs_case4Chi_le_two (u : ℝ) : |case4Chi u| ≤ 2 := by
  rw [case4Chi, abs_div, abs_of_pos (by positivity : 0 < 1 + u ^ 2), div_le_iff₀ (by positivity),
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; nlinarith [sq_abs u, sq_nonneg (|u| - 1)]

/-- Strict positivity `0 < case4ChiPerDensity u` across all `u : ℝ`. -/
theorem case4ChiPerDensity_pos (u : ℝ) : 0 < case4ChiPerDensity u := by
  rw [case4ChiPerDensity]; positivity

/-- Uniform upper bound `case4ChiPerDensity u ≤ 4` across all `u : ℝ`. -/
theorem case4ChiPerDensity_le_four (u : ℝ) : case4ChiPerDensity u ≤ 4 := by
  rw [case4ChiPerDensity, div_le_iff₀ (by positivity : 0 < 1 + u ^ 2)]; nlinarith [sq_nonneg u]

/-- Factorization `case4Chi u = case4ChiPerDensity u * u`. -/
theorem case4Chi_eq_mul (u : ℝ) : case4Chi u = case4ChiPerDensity u * u := by
  rw [case4Chi, case4ChiPerDensity]; ring

private theorem lipschitzWith_four_of_factor {f : ℝ → ℝ} (g : ℝ → ℝ → ℝ)
    (heq : ∀ x y, f x - f y = 4 * (x - y) * g x y / ((1 + x ^ 2) * (1 + y ^ 2)))
    (hb : ∀ x y, |g x y| ≤ (1 + x ^ 2) * (1 + y ^ 2)) : LipschitzWith 4 f := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  rw [Real.dist_eq, Real.dist_eq, show ((4 : ℝ≥0) : ℝ) = 4 from rfl]
  have hp : 0 < (1 + x ^ 2) * (1 + y ^ 2) := by positivity
  refine le_of_mul_le_mul_right ?_ hp
  rw [heq, abs_div, abs_of_pos hp, div_mul_cancel₀ _ hp.ne', abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  exact mul_le_mul_of_nonneg_left (hb x y) (by positivity)

/-- Global Lipschitz continuity `LipschitzWith 4 case4Chi`. -/
theorem lipschitzWith_case4Chi : LipschitzWith 4 case4Chi :=
  lipschitzWith_four_of_factor (fun x y ↦ 1 - x * y) (fun x y ↦ by
    have hxy : (1 + x ^ 2) * (1 + y ^ 2) ≠ 0 := by positivity
    rw [case4Chi, case4Chi]; field_simp [(by positivity : 1 + x ^ 2 ≠ 0),
      (by positivity : 1 + y ^ 2 ≠ 0)]; ring) fun x y ↦ by
    have h2 : 2 * |x * y| ≤ x ^ 2 + y ^ 2 := by
      rw [abs_mul]; nlinarith [sq_abs x, sq_abs y, sq_nonneg (|x| - |y|)]
    have htri := (abs_sub (1 : ℝ) (x * y)).trans (by rw [abs_one])
    nlinarith [sq_nonneg x, sq_nonneg y, abs_nonneg (x * y)]

/-- Global Lipschitz continuity `LipschitzWith 4 case4ChiPerDensity`. -/
theorem lipschitzWith_case4ChiPerDensity : LipschitzWith 4 case4ChiPerDensity :=
  lipschitzWith_four_of_factor (fun x y ↦ -(x + y)) (fun x y ↦ by
    rw [case4ChiPerDensity, case4ChiPerDensity]; field_simp [(by positivity : 1 + x ^ 2 ≠ 0),
      (by positivity : 1 + y ^ 2 ≠ 0)]; ring) fun x y ↦ by
    have h1 : 2 * |x| ≤ 1 + x ^ 2 := by nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
    have h2 : 2 * |y| ≤ 1 + y ^ 2 := by nlinarith [sq_abs y, sq_nonneg (|y| - 1)]
    rw [abs_neg]; nlinarith [abs_add_le x y, sq_nonneg x, sq_nonneg y,
      mul_nonneg (sq_nonneg x) (sq_nonneg y)]

end NumericalBenchmarks

end Papers.arxiv_2510_27615
