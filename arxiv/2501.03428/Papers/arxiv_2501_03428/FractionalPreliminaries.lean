module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moein Khalighi, Leo Lahti, Faïçal Ndaïrou,
   Peter Rashkov, Delfim F. M. Torres, "Fractional modelling of COVID-19 transmission
   incorporating asymptomatic and super-spreader individuals", arXiv:2501.03428 (v1),
   https://arxiv.org/abs/2501.03428, DOI: https://doi.org/10.1016/j.mbs.2024.109373. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Compartmental
public import Papers.arxiv_2501_03428.FractionalCalculus

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
/-!
# Global Existence and Uniqueness for Incommensurate Caputo Volterra Systems

Formalizes Theorem 2.3 (`\label{exist:result}`, lines 209–319) of Section 2 of Khalighi, Lahti,
Ndaïrou, Rashkov, and Torres (2025), *Fractional
modelling of COVID-19 transmission incorporating asymptomatic and super-spreader individuals*
(`arXiv:2501.03428v1`), under standard Lean axioms, and re-exports Definition 2.1 and Lemma 2.2
from `Papers.arxiv_2501_03428.FractionalCalculus`.

## Main declarations

- `incommensurateVolterraOp`, `IsIncommensurateVolterraSolutionOn`,
  `IsIncommensurateVolterraSolution`, `IsIncommensurateCaputoIVPSolutionOn`,
  `isIncommensurateVolterraSolutionOn_of_caputoIVP`,
  `isIncommensurateCaputoIVPSolutionOn_of_volterra_of_contDiffOn`,
  `incommensurateVolterraOp_apply_one`,
  `alphaMin`, `alphaMax`, `aprioriVolterraBound`,
  `norm_le_aprioriVolterraBound_of_linear_growth`, `apriori_gronwall_bound_unit_interval`,
  `existsUnique_incommensurateVolterraSolutionOn_of_lipschitz`,
  `existsUnique_global_incommensurateVolterraSolution_of_locallyLipschitz`,
  `existsUnique_global_incommensurateVolterraSolution_of_continuous_fderiv`,
  `existsUnique_global_incommensurateVolterraSolution_of_contDiff`,
  `theorem2_3_nondegenerate_witness`,
  `errata_theorem2_3_nonautonomous_nonuniqueness`.

## Source correspondence

- Section 2 (`\label{sec:propersties}`, lines 156–320): Definition 2.1 (lines 161–187), Lemma 2.2
  (`\label{thm:gronwall}`, lines 191–207), Theorem 2.3 (`\label{exist:result}`, lines 209–319).

## Formalization notes

- See `Papers/arxiv_2501_03428/README.md` (`## Formalization Notes`) for discussion of the
  non-autonomous spatial-derivative regularity hypothesis in Theorem 2.3.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Real Set
open scoped ContDiff Nat NNReal Topology

namespace Papers.arxiv_2501_03428

/-! ### 3. Volterra Operator, Extrema of Fractional Orders, and Global Existence (Theorem 2.3) -/

section VolterraAndExistence
variable {n : ℕ}
/-- The diagonal Riemann–Liouville Volterra integral operator $(\mathcal{V}_{\alpha, f, x_0}
x)_i(t) = x_{0, i} + \frac{1}{\Gamma(\alpha_i)} \int_{(0, t)} (t - s)^{\alpha_i - 1} f_i(s,
x(s))\,\mathrm{d}s$ associated to the incommensurate fractional initial value problem
\eqref{syst:exis}. -/
noncomputable def incommensurateVolterraOp (α : Fin n → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦
    x₀ i + MeasureTheory.riemannLiouvilleIntegral (α i) 0 (fun s ↦ f s (x s) i) t)
/-- Definitional unfolding of `incommensurateVolterraOp`. -/
theorem incommensurateVolterraOp_def (α : Fin n → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    incommensurateVolterraOp α f x₀ x t =
      WithLp.toLp 2 (fun i ↦
        x₀ i + MeasureTheory.riemannLiouvilleIntegral (α i) 0 (fun s ↦ f s (x s) i) t) := rfl
/-- Componentwise evaluation of `incommensurateVolterraOp`. -/
@[simp, grind =]
theorem incommensurateVolterraOp_apply (α : Fin n → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) (i : Fin n) :
    incommensurateVolterraOp α f x₀ x t i =
      x₀ i + MeasureTheory.riemannLiouvilleIntegral (α i) 0 (fun s ↦ f s (x s) i) t := rfl
/-- Integral representation of the $i$-th component of `incommensurateVolterraOp`. -/
theorem incommensurateVolterraOp_apply_eq_integral (α : Fin n → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) (i : Fin n) :
    incommensurateVolterraOp α f x₀ x t i =
      x₀ i + (Real.Gamma (α i))⁻¹ *
        ∫ s in Ioo 0 t, (t - s) ^ (α i - 1) * f s (x s) i := by
  rw [incommensurateVolterraOp_apply, MeasureTheory.riemannLiouvilleIntegral_def,
    ← MeasureTheory.integral_const_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [smul_eq_mul, div_eq_inv_mul, mul_assoc]
/-- Interval-integral representation of the $i$-th component of `incommensurateVolterraOp` for $t
\ge 0$ (equation \eqref{integr}, line 242). -/
theorem incommensurateVolterraOp_apply_eq_intervalIntegral (α : Fin n → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (x : ℝ → EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : 0 ≤ t) (i : Fin n) :
    incommensurateVolterraOp α f x₀ x t i =
      x₀ i + (Real.Gamma (α i))⁻¹ *
        ∫ s in (0 : ℝ)..t, (t - s) ^ (α i - 1) * f s (x s) i := by
  rw [incommensurateVolterraOp_apply_eq_integral, intervalIntegral.integral_of_le ht,
    integral_Ioc_eq_integral_Ioo]
/-- For $t \le 0$, `incommensurateVolterraOp α f x₀ x t = x₀`. -/
@[grind =]
theorem incommensurateVolterraOp_of_nonpos (α : Fin n → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (x : ℝ → EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : t ≤ 0) :
    incommensurateVolterraOp α f x₀ x t = x₀ := by
  ext i
  rw [incommensurateVolterraOp_apply, MeasureTheory.riemannLiouvilleIntegral_of_le ht, add_zero]
/-- At the initial time $t = 0$, `incommensurateVolterraOp α f x₀ x 0 = x₀`. -/
@[simp, grind =]
theorem incommensurateVolterraOp_zero_time (α : Fin n → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    incommensurateVolterraOp α f x₀ x 0 = x₀ := incommensurateVolterraOp_of_nonpos α f x₀ x le_rfl
/-- `incommensurateVolterraOp α f x₀ x t` depends only on the values of `x` on `(0, t)`. -/
theorem incommensurateVolterraOp_congr (α : Fin n → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) {x y : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hxy : EqOn x y (Ioo 0 t)) :
    incommensurateVolterraOp α f x₀ x t = incommensurateVolterraOp α f x₀ y t := by
  ext i
  rw [incommensurateVolterraOp_apply, incommensurateVolterraOp_apply]
  congr 1
  exact MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦ by rw [hxy hs]
/-- Continuity of `incommensurateVolterraOp α f x₀ x` on $[0, T]$ when $\alpha_i > 0$ for all $i$
and $s \mapsto f(s, x(s))$ is continuous on $[0, T]$. -/
theorem continuousOn_incommensurateVolterraOp {α : Fin n → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (x₀ : EuclideanSpace ℝ (Fin n)) {x : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ}
    (hα : ∀ i, 0 < α i) (hT : 0 ≤ T) (hfx : ContinuousOn (fun s ↦ f s (x s)) (Icc 0 T)) :
    ContinuousOn (incommensurateVolterraOp α f x₀ x) (Icc 0 T) := by
  change ContinuousOn
    ((EuclideanSpace.equiv (Fin n) ℝ).symm ∘ fun t i ↦
      x₀ i + MeasureTheory.riemannLiouvilleIntegral (α i) 0 (fun s ↦ f s (x s) i) t) (Icc 0 T)
  refine (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp_continuousOn ?_
  rw [continuousOn_pi]
  exact fun i ↦ continuousOn_const.add
    (MeasureTheory.continuousOn_riemannLiouvilleIntegral (hα i) hT
      ((EuclideanSpace.proj i).continuous.comp_continuousOn hfx))
/-- Predicate asserting that $x$ is a continuous solution on $[0, T]$ to the Volterra integral
equation \eqref{integr}. -/
def IsIncommensurateVolterraSolutionOn (α : Fin n → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContinuousOn x (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, x t = incommensurateVolterraOp α f x₀ x t
/-- Unfolding equivalence for `IsIncommensurateVolterraSolutionOn`. -/
@[simp, grind =]
theorem isIncommensurateVolterraSolutionOn_iff {α : Fin n → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsIncommensurateVolterraSolutionOn α f x₀ T x ↔
      ContinuousOn x (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, x t = incommensurateVolterraOp α f x₀ x t := Iff.rfl
/-- Predicate asserting that $x$ is a global continuous solution on $[0, +\infty)$ (normalized by
$x(t) = x_0$ for $t \le 0$) to the Volterra integral equation \eqref{integr}. -/
def IsIncommensurateVolterraSolution (α : Fin n → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x₀ : EuclideanSpace ℝ (Fin n))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) : Prop := ContinuousOn x (Ici 0) ∧
    (∀ t ≤ 0, x t = x₀) ∧
    ∀ t ≥ 0, x t = incommensurateVolterraOp α f x₀ x t
/-- Unfolding equivalence for `IsIncommensurateVolterraSolution`. -/
@[simp, grind =]
theorem isIncommensurateVolterraSolution_iff {α : Fin n → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsIncommensurateVolterraSolution α f x₀ x ↔
      ContinuousOn x (Ici 0) ∧ (∀ t ≤ 0, x t = x₀) ∧
        ∀ t ≥ 0, x t = incommensurateVolterraOp α f x₀ x t := Iff.rfl
/-- Predicate asserting that $x$ solves the pointwise Caputo initial value problem
\eqref{syst:exis} on $[0, T]$. -/
def IsIncommensurateCaputoIVPSolutionOn (α : Fin n → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  x 0 = x₀ ∧ ∀ t ∈ Icc 0 T, incommensurateCaputoDeriv α x t = f t (x t)
/-- Unfolding equivalence for `IsIncommensurateCaputoIVPSolutionOn`. -/
@[simp, grind =]
theorem isIncommensurateCaputoIVPSolutionOn_iff {α : Fin n → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsIncommensurateCaputoIVPSolutionOn α f x₀ T x ↔
      x 0 = x₀ ∧ ∀ t ∈ Icc 0 T, incommensurateCaputoDeriv α x t = f t (x t) := Iff.rfl
/-- Every Volterra solution on $[0, T]$ ($T \ge 0$) satisfies $x(0) = x_0$. -/
theorem IsIncommensurateVolterraSolutionOn.initial_eq {α : Fin n → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsIncommensurateVolterraSolutionOn α f x₀ T x) (hT : 0 ≤ T) :
    x 0 = x₀ := by simpa using hx.2 0 ⟨le_rfl, hT⟩
/-- Restriction of a Volterra solution from $[0, T_2]$ to $[0, T_1]$ for $T_1 \le T_2$. -/
theorem IsIncommensurateVolterraSolutionOn.mono {α : Fin n → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {T₁ T₂ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsIncommensurateVolterraSolutionOn α f x₀ T₂ x) (h12 : T₁ ≤ T₂) :
    IsIncommensurateVolterraSolutionOn α f x₀ T₁ x :=
  ⟨hx.1.mono (Icc_subset_Icc_right h12), fun t ht ↦ hx.2 t ⟨ht.1, ht.2.trans h12⟩⟩
/-- Restriction of a global Volterra solution on $[0, +\infty)$ to any compact interval $[0, T]$.
-/
theorem IsIncommensurateVolterraSolution.restrict {α : Fin n → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsIncommensurateVolterraSolution α f x₀ x) (T : ℝ) :
    IsIncommensurateVolterraSolutionOn α f x₀ T x :=
  ⟨hx.1.mono Icc_subset_Ici_self, fun t ht ↦ hx.2.2 t ht.1⟩
/-- **Cauchy–Volterra equivalence bridge**: if $\alpha_i \in (0, 1)$ for all $i$, each coordinate
$t \mapsto x(t)_i$ is $C^1$ on $[0, T]$, and $x$ solves the Caputo initial value problem
\eqref{syst:exis} on $[0, T]$, then $x$ solves the Volterra integral equation \eqref{integr} on
$[0, T]$. -/
theorem isIncommensurateVolterraSolutionOn_of_caputoIVP {α : Fin n → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1)
    (hx_c1 : ∀ i, ContDiffOn ℝ 1 (fun t ↦ x t i) (Icc 0 T))
    (hsol : IsIncommensurateCaputoIVPSolutionOn α f x₀ T x) :
    IsIncommensurateVolterraSolutionOn α f x₀ T x := by
  refine ⟨?_, fun t ht ↦ ?_⟩
  · change ContinuousOn ((EuclideanSpace.equiv (Fin n) ℝ).symm ∘ fun t i ↦ x t i) (Icc 0 T)
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp_continuousOn
      (continuousOn_pi.mpr fun i ↦ (hx_c1 i).continuousOn)
  · ext i
    rw [incommensurateVolterraOp_apply]
    have hcongr : MeasureTheory.riemannLiouvilleIntegral (α i) 0 (fun s ↦ f s (x s) i) t =
        MeasureTheory.riemannLiouvilleIntegral (α i) 0
          (MeasureTheory.caputoDeriv (α i) 0 (fun s ↦ x s i)) t :=
      MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦ by
        rw [← hsol.2 s ⟨hs.1.le, hs.2.le.trans ht.2⟩, incommensurateCaputoDeriv_apply]
    rw [hcongr, MeasureTheory.riemannLiouvilleIntegral_caputoDeriv (hα0 i) (hα1 i) (hx_c1 i) ht,
      hsol.1, add_sub_cancel]
/-- **Volterra-to-Caputo equivalence bridge**: if $\alpha_i \in (0, 1)$ for all $i$, $T \ge 0$,
$s \mapsto f(s, x(s))$ is continuous on $[0, T]$, each coordinate $t \mapsto x(t)_i$ is $C^1$ on
$[0, T]$, and $x$ solves the Volterra integral equation \eqref{integr} on $[0, T]$, then
$x(0) = x_0$ and $x$ solves the Caputo differential equation
${}^{\mathrm{C}} D^{(\alpha)} x(t) = f(t, x(t))$ for all $t \in (0, T)$. -/
theorem isIncommensurateCaputoIVPSolutionOn_of_volterra_of_contDiffOn {α : Fin n → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1) (hT : 0 ≤ T)
    (hfx : ContinuousOn (fun s ↦ f s (x s)) (Icc 0 T))
    (hx_c1 : ∀ i, ContDiffOn ℝ 1 (fun t ↦ x t i) (Icc 0 T))
    (hsol : IsIncommensurateVolterraSolutionOn α f x₀ T x) :
    x 0 = x₀ ∧ ∀ t ∈ Ioo 0 T, incommensurateCaputoDeriv α x t = f t (x t) := by
  have hx0 : x 0 = x₀ := hsol.initial_eq hT
  refine ⟨hx0, fun t ht ↦ ?_⟩
  have hT_pos : 0 < T := ht.1.trans ht.2
  ext i
  rw [incommensurateCaputoDeriv_apply]
  have hf_i : ContinuousOn (fun s ↦ f s (x s) i) (Icc 0 T) :=
    (EuclideanSpace.proj i).continuous.comp_continuousOn hfx
  have hcap_cont : ContinuousOn (MeasureTheory.caputoDeriv (α i) 0 (fun u ↦ x u i)) (Icc 0 T) := by
    have hdw_cont : ContinuousOn (derivWithin (fun u ↦ x u i) (Icc 0 T)) (Icc 0 T) :=
      (hx_c1 i).continuousOn_derivWithin (uniqueDiffOn_Icc hT_pos) le_rfl
    refine (MeasureTheory.continuousOn_riemannLiouvilleIntegral (sub_pos.mpr (hα1 i)) hT
      hdw_cont).congr fun s hs ↦ ?_
    rw [MeasureTheory.caputoDeriv_def]
    refine MeasureTheory.riemannLiouvilleIntegral_congr fun u hu ↦ ?_
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 (hu.2.trans_le hs.2))]
  have hint_eq : ∀ s ∈ Icc 0 T,
      MeasureTheory.riemannLiouvilleIntegral (α i) 0
        (MeasureTheory.caputoDeriv (α i) 0 (fun u ↦ x u i)) s =
      MeasureTheory.riemannLiouvilleIntegral (α i) 0 (fun u ↦ f u (x u) i) s := by
    intro s hs
    have hsi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) (hsol.2 s hs)
    simp only [incommensurateVolterraOp_apply] at hsi
    rw [MeasureTheory.riemannLiouvilleIntegral_caputoDeriv (hα0 i) (hα1 i) (hx_c1 i) hs,
      hx0, hsi, add_sub_cancel_left]
  have hrl_deriv_eq :
      MeasureTheory.riemannLiouvilleDeriv (α i) 0
        (MeasureTheory.riemannLiouvilleIntegral (α i) 0
          (MeasureTheory.caputoDeriv (α i) 0 (fun u ↦ x u i))) t =
      MeasureTheory.riemannLiouvilleDeriv (α i) 0
        (MeasureTheory.riemannLiouvilleIntegral (α i) 0 (fun u ↦ f u (x u) i)) t := by
    rw [MeasureTheory.riemannLiouvilleDeriv_def, MeasureTheory.riemannLiouvilleDeriv_def]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    refine MeasureTheory.riemannLiouvilleIntegral_congr fun u hu ↦ ?_
    exact hint_eq u ⟨hu.1.le, hu.2.le.trans hy.2.le⟩
  rw [MeasureTheory.riemannLiouvilleDeriv_riemannLiouvilleIntegral (hα0 i) (hα1 i) hcap_cont ht,
    MeasureTheory.riemannLiouvilleDeriv_riemannLiouvilleIntegral (hα0 i) (hα1 i) hf_i ht]
    at hrl_deriv_eq
  exact hrl_deriv_eq
/-- Minimum fractional order $\alpha_{\min} = \min_{1 \le i \le n} \alpha_i$ (line 273). -/
def alphaMin [NeZero n] (α : Fin n → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty α
/-- Maximum fractional order $\alpha_{\max} = \max_{1 \le i \le n} \alpha_i$ (line 273). -/
def alphaMax [NeZero n] (α : Fin n → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty α
/-- Definitional unfolding of `alphaMin`. -/
theorem alphaMin_def [NeZero n] (α : Fin n → ℝ) :
    alphaMin α = Finset.univ.inf' Finset.univ_nonempty α := rfl
/-- Definitional unfolding of `alphaMax`. -/
theorem alphaMax_def [NeZero n] (α : Fin n → ℝ) :
    alphaMax α = Finset.univ.sup' Finset.univ_nonempty α := rfl
/-- For every index $i$, `alphaMin α ≤ α i`. -/
theorem alphaMin_le [NeZero n] (α : Fin n → ℝ) (i : Fin n) : alphaMin α ≤ α i :=
  Finset.inf'_le α (Finset.mem_univ i)
/-- For every index $i$, `α i ≤ alphaMax α`. -/
theorem le_alphaMax [NeZero n] (α : Fin n → ℝ) (i : Fin n) : α i ≤ alphaMax α :=
  Finset.le_sup' α (Finset.mem_univ i)
/-- `alphaMin α ≤ alphaMax α`. -/
theorem alphaMin_le_alphaMax [NeZero n] (α : Fin n → ℝ) : alphaMin α ≤ alphaMax α :=
  (alphaMin_le α 0).trans (le_alphaMax α 0)
/-- If $\alpha_i > 0$ for all $i$, then `0 < alphaMin α`. -/
theorem alphaMin_pos [NeZero n] {α : Fin n → ℝ} (hα : ∀ i, 0 < α i) : 0 < alphaMin α :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hα i
/-- If $\alpha_i \le 1$ for all $i$, then `alphaMax α ≤ 1`. -/
theorem alphaMax_le_one [NeZero n] {α : Fin n → ℝ} (hα : ∀ i, α i ≤ 1) : alphaMax α ≤ 1 :=
  Finset.sup'_le Finset.univ_nonempty α fun i _ ↦ hα i
/-- If $\alpha_i < 1$ for all $i$, then `alphaMax α < 1`. -/
theorem alphaMax_lt_one [NeZero n] {α : Fin n → ℝ} (hα : ∀ i, α i < 1) : alphaMax α < 1 :=
  (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hα i
/-- Uniform multi-order singular kernel weight $W_\alpha(T) = (\max(T, 1))^{\alpha_{\max} -
\alpha_{\min}} \sum_{i=1}^n \frac{1}{\Gamma(\alpha_i)}$ dominating the diagonal kernel
$\mathrm{diag}((t - s)^{\alpha_i - 1} / \Gamma(\alpha_i))$ on $[0, T]$. -/
noncomputable def volterraKernelWeight [NeZero n] (α : Fin n → ℝ) (T : ℝ) : ℝ :=
  (max T 1) ^ (alphaMax α - alphaMin α) * ∑ i : Fin n, (Real.Gamma (α i))⁻¹
/-- Definitional unfolding of `volterraKernelWeight`. -/
theorem volterraKernelWeight_def [NeZero n] (α : Fin n → ℝ) (T : ℝ) :
    volterraKernelWeight α T =
      (max T 1) ^ (alphaMax α - alphaMin α) * ∑ i : Fin n, (Real.Gamma (α i))⁻¹ := rfl
/-- Positivity of `volterraKernelWeight α T` when $\alpha_i > 0$ for all $i$. -/
theorem volterraKernelWeight_pos [NeZero n] {α : Fin n → ℝ} (hα : ∀ i, 0 < α i) (T : ℝ) :
    0 < volterraKernelWeight α T := by
  rw [volterraKernelWeight_def]
  have hM : 0 < max T 1 := lt_of_lt_of_le zero_lt_one (le_max_right T 1)
  have hsum : 0 < ∑ i : Fin n, (Real.Gamma (α i))⁻¹ :=
    Finset.sum_pos (fun i _ ↦ inv_pos.mpr (Real.Gamma_pos_of_pos (hα i))) Finset.univ_nonempty
  exact mul_pos (Real.rpow_pos_of_pos hM _) hsum
/-- On any interval $[0, T]$ with $0 < t - s \le T$, each fractional kernel power satisfies $(t -
s)^{\alpha_i - 1} \le (\max(T, 1))^{\alpha_{\max} - \alpha_{\min}} (t - s)^{\alpha_{\min} - 1}$.
-/
private theorem sub_rpow_alpha_sub_one_le [NeZero n] (α : Fin n → ℝ)
    {s t T : ℝ} (hst : s < t) (htsT : t - s ≤ T) (i : Fin n) : (t - s) ^ (α i - 1) ≤
      (max T 1) ^ (alphaMax α - alphaMin α) * (t - s) ^ (alphaMin α - 1) := by
  let M : ℝ := max T 1
  have hM1 : 1 ≤ M := le_max_right T 1
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  have hts : 0 < t - s := sub_pos.mpr hst
  have htsM : t - s ≤ M := htsT.trans (le_max_left T 1)
  have h1 : ((t - s) / M) ^ (α i - 1) ≤ ((t - s) / M) ^ (alphaMin α - 1) :=
    Real.rpow_le_rpow_of_exponent_ge (div_pos hts hM0) ((div_le_one hM0).mpr htsM)
      (sub_le_sub_right (alphaMin_le α i) 1)
  rw [Real.div_rpow hts.le hM0.le, Real.div_rpow hts.le hM0.le] at h1
  have hMpow : 0 < M ^ (α i - 1) := Real.rpow_pos_of_pos hM0 _
  have h2 : (t - s) ^ (α i - 1) ≤
      M ^ (α i - 1) / M ^ (alphaMin α - 1) * (t - s) ^ (alphaMin α - 1) := by
    calc (t - s) ^ (α i - 1)
        = M ^ (α i - 1) * ((t - s) ^ (α i - 1) / M ^ (α i - 1)) := by
          rw [mul_div_cancel₀ _ hMpow.ne']
      _ ≤ M ^ (α i - 1) * ((t - s) ^ (alphaMin α - 1) / M ^ (alphaMin α - 1)) :=
          mul_le_mul_of_nonneg_left h1 hMpow.le
      _ = M ^ (α i - 1) / M ^ (alphaMin α - 1) * (t - s) ^ (alphaMin α - 1) := by ring
  have h3 : M ^ (α i - 1) / M ^ (alphaMin α - 1) ≤ M ^ (alphaMax α - alphaMin α) := by
    rw [← Real.rpow_sub hM0, show α i - 1 - (alphaMin α - 1) = α i - alphaMin α by ring]
    exact Real.rpow_le_rpow_of_exponent_le hM1 (sub_le_sub_right (le_alphaMax α i) _)
  exact h2.trans (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hts.le _))
/-- On $(0, 1]$, $(t - s)^{\alpha_i - 1} \le (t - s)^{\alpha_{\min} - 1}$ (line 266). -/
private theorem sub_rpow_alpha_sub_one_le_of_le_one [NeZero n] (α : Fin n → ℝ)
    {s t : ℝ} (hst : s < t) (hts1 : t - s ≤ 1) (i : Fin n) :
    (t - s) ^ (α i - 1) ≤ (t - s) ^ (alphaMin α - 1) :=
  Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr hst) hts1
    (sub_le_sub_right (alphaMin_le α i) 1)
private lemma norm_euclidean_le_sum_abs (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ≤ ∑ i : Fin n, |v i| := by
  rw [← sq_le_sq₀ (norm_nonneg v) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
    EuclideanSpace.real_norm_sq_eq]
  have hle : ∑ i : Fin n, v i ^ 2 ≤ ∑ i : Fin n, |v i| * ∑ j : Fin n, |v j| :=
    Finset.sum_le_sum fun i _ ↦ by
      rw [← sq_abs, sq]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j)) (Finset.mem_univ i)) (abs_nonneg (v i))
  simpa only [← Finset.sum_mul, sq] using hle
private lemma abs_coord_le_norm_euclidean (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
/-- **Multi-order Riemann–Liouville kernel domination bound** (generalizing \eqref{estim}, lines
268–272, to arbitrary intervals $[0, T]$): for $\alpha_i > 0$, $g$ continuous on $[0, T]$, and $t
\in [0, T]$, $\|(I_{0^+}^{\alpha_i} g_i(t))_{i=1}^n\| \le W_\alpha(T) \int_0^t (t -
s)^{\alpha_{\min} - 1} \|g(s)\|\,\mathrm{d}s$. -/
theorem norm_toLp_riemannLiouvilleIntegral_le [NeZero n] {α : Fin n → ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin n)} {t T : ℝ}
    (hα : ∀ i, 0 < α i) (hg : ContinuousOn g (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    ‖(WithLp.toLp 2 fun i ↦
        MeasureTheory.riemannLiouvilleIntegral (α i) 0 (fun s ↦ g s i) t :
        EuclideanSpace ℝ (Fin n))‖ ≤
      volterraKernelWeight α T *
        ∫ s in (0 : ℝ)..t, (t - s) ^ (alphaMin α - 1) * ‖g s‖ := by
  have hαmin : 0 < alphaMin α := alphaMin_pos hα
  have hgnorm_cont : ContinuousOn (fun s ↦ ‖g s‖) (Icc 0 t) :=
    (hg.mono (Icc_subset_Icc_right ht.2)).norm
  have hdom_min : IntegrableOn (fun s ↦ (t - s) ^ (alphaMin α - 1) * ‖g s‖) (Ioo 0 t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mp
      (intervalIntegrable_sub_rpow_mul_of_continuousOn (by linarith) ht.1 hgnorm_cont)
  have hcoord : ∀ i : Fin n,
      |MeasureTheory.riemannLiouvilleIntegral (α i) 0 (fun s ↦ g s i) t| ≤
        (max T 1) ^ (alphaMax α - alphaMin α) * (Real.Gamma (α i))⁻¹ *
          ∫ s in (0 : ℝ)..t, (t - s) ^ (alphaMin α - 1) * ‖g s‖ := by
    intro i
    have hGi : 0 < Real.Gamma (α i) := Real.Gamma_pos_of_pos (hα i)
    rw [MeasureTheory.riemannLiouvilleIntegral_def, ← Real.norm_eq_abs,
      intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_const_mul]
    refine norm_integral_le_of_norm_le (hdom_min.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have htsT : t - s ≤ T := by linarith [hs.1, ht.2]
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
      abs_of_pos (Real.rpow_pos_of_pos hts _), abs_of_pos hGi]
    have hpow := sub_rpow_alpha_sub_one_le α hs.2 htsT i
    have hgi : |g s i| ≤ ‖g s‖ := abs_coord_le_norm_euclidean (g s) i
    calc (t - s) ^ (α i - 1) / Real.Gamma (α i) * |g s i|
        = (Real.Gamma (α i))⁻¹ * ((t - s) ^ (α i - 1) * |g s i|) := by ring
      _ ≤ (Real.Gamma (α i))⁻¹ *
            (((max T 1) ^ (alphaMax α - alphaMin α) * (t - s) ^ (alphaMin α - 1)) * ‖g s‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hpow hgi (abs_nonneg _) (by positivity)) (inv_nonneg.mpr hGi.le)
      _ = (max T 1) ^ (alphaMax α - alphaMin α) * (Real.Gamma (α i))⁻¹ *
            ((t - s) ^ (alphaMin α - 1) * ‖g s‖) := by ring
  calc ‖(WithLp.toLp 2 fun i ↦
          MeasureTheory.riemannLiouvilleIntegral (α i) 0 (fun s ↦ g s i) t :
          EuclideanSpace ℝ (Fin n))‖
      ≤ ∑ i : Fin n, |MeasureTheory.riemannLiouvilleIntegral (α i) 0 (fun s ↦ g s i) t| :=
        norm_euclidean_le_sum_abs _
    _ ≤ ∑ i : Fin n, (max T 1) ^ (alphaMax α - alphaMin α) * (Real.Gamma (α i))⁻¹ *
            ∫ s in (0 : ℝ)..t, (t - s) ^ (alphaMin α - 1) * ‖g s‖ :=
        Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = volterraKernelWeight α T *
          ∫ s in (0 : ℝ)..t, (t - s) ^ (alphaMin α - 1) * ‖g s‖ := by
        rw [volterraKernelWeight_def, ← Finset.sum_mul, Finset.mul_sum]
private lemma norm_incommensurateVolterraOp_sub_le [NeZero n] {α : Fin n → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (x₀ : EuclideanSpace ℝ (Fin n)) {x y : ℝ → EuclideanSpace ℝ (Fin n)} {t T : ℝ}
    (hα : ∀ i, 0 < α i) (hfx : ContinuousOn (fun s ↦ f s (x s)) (Icc 0 T))
    (hfy : ContinuousOn (fun s ↦ f s (y s)) (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    ‖incommensurateVolterraOp α f x₀ x t - incommensurateVolterraOp α f x₀ y t‖ ≤
      volterraKernelWeight α T *
        ∫ s in (0 : ℝ)..t, (t - s) ^ (alphaMin α - 1) * ‖f s (x s) - f s (y s)‖ := by
  have hdiff : incommensurateVolterraOp α f x₀ x t - incommensurateVolterraOp α f x₀ y t =
      WithLp.toLp 2 (fun i ↦ MeasureTheory.riemannLiouvilleIntegral (α i) 0
        (fun s ↦ (f s (x s) - f s (y s)) i) t) := by
    ext i
    have hfx_i : ContinuousOn (fun s ↦ f s (x s) i) (Icc 0 t) :=
      ((EuclideanSpace.proj i).continuous.comp_continuousOn hfx).mono (Icc_subset_Icc_right ht.2)
    have hfy_i : ContinuousOn (fun s ↦ f s (y s) i) (Icc 0 t) :=
      ((EuclideanSpace.proj i).continuous.comp_continuousOn hfy).mono (Icc_subset_Icc_right ht.2)
    have hsub := MeasureTheory.riemannLiouvilleIntegral_sub
      (MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable (hα i) hfx_i)
      (MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable (hα i) hfy_i)
    rw [PiLp.sub_apply, incommensurateVolterraOp_apply, incommensurateVolterraOp_apply,
      add_sub_add_left_eq_sub]
    exact hsub.symm
  rw [hdiff]
  exact norm_toLp_riemannLiouvilleIntegral_le hα (hfx.sub hfy) ht
/-- Explicit a priori upper bound on the Euclidean norm of any Volterra solution on $[0, T]$ under
the linear growth condition $\|f(t, x)\| \le w_0 + l_0 \|x\|$ (lines 300–316). -/
noncomputable def aprioriVolterraBound [NeZero n] (α : Fin n → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (w₀ l₀ T : ℝ) : ℝ :=
  gronwallAmplification (alphaMin α) (volterraKernelWeight α T * l₀) T *
    (‖x₀‖ + volterraKernelWeight α T * w₀ * T ^ alphaMin α / alphaMin α)
/-- Definitional unfolding of `aprioriVolterraBound`. -/
theorem aprioriVolterraBound_def [NeZero n] (α : Fin n → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (w₀ l₀ T : ℝ) :
    aprioriVolterraBound α x₀ w₀ l₀ T =
      gronwallAmplification (alphaMin α) (volterraKernelWeight α T * l₀) T *
        (‖x₀‖ + volterraKernelWeight α T * w₀ * T ^ alphaMin α / alphaMin α) := rfl
/-- Non-negativity of `aprioriVolterraBound α x₀ w₀ l₀ T` for $\alpha_i > 0$, $w_0 \ge 0$, $l_0
\ge 0$, and $T \ge 0$. -/
theorem aprioriVolterraBound_nonneg [NeZero n] {α : Fin n → ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n)) {w₀ l₀ T : ℝ}
    (hα : ∀ i, 0 < α i) (hw : 0 ≤ w₀) (hl : 0 ≤ l₀) (hT : 0 ≤ T) :
    0 ≤ aprioriVolterraBound α x₀ w₀ l₀ T := by
  rw [aprioriVolterraBound_def]
  have hαmin : 0 < alphaMin α := alphaMin_pos hα
  have hW : 0 < volterraKernelWeight α T := volterraKernelWeight_pos hα T
  have hK : 1 ≤ gronwallAmplification (alphaMin α) (volterraKernelWeight α T * l₀) T :=
    one_le_gronwallAmplification hαmin (by positivity) hT
  positivity
/-- **A priori fractional Gronwall bound for Volterra solutions under linear growth** (lines
297–317): if $\alpha_i > 0$ for all $i$, $f$ satisfies the linear growth condition \eqref{bound}
$\|f(t, x(t))\| \le w_0 + l_0 \|x(t)\|$ on $[0, T]$ with $w_0, l_0 \ge 0$, and $x$ is a continuous
Volterra solution on $[0, T]$ with $s \mapsto f(s, x(s))$ continuous on $[0, T]$, then $\|x(t)\|
\le \mathrm{aprioriVolterraBound}\,\alpha\,x_0\,w_0\,l_0\,T$ for all $t \in [0, T]$. -/
theorem norm_le_aprioriVolterraBound_of_linear_growth [NeZero n] {α : Fin n → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {w₀ l₀ T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hα : ∀ i, 0 < α i) (hw : 0 ≤ w₀) (hl : 0 ≤ l₀)
    (hsol : IsIncommensurateVolterraSolutionOn α f x₀ T x)
    (hfx_cont : ContinuousOn (fun s ↦ f s (x s)) (Icc 0 T))
    (hbound : ∀ s ∈ Icc 0 T, ‖f s (x s)‖ ≤ w₀ + l₀ * ‖x s‖) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖x t‖ ≤ aprioriVolterraBound α x₀ w₀ l₀ T := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hαmin : 0 < alphaMin α := alphaMin_pos hα
  have hW : 0 < volterraKernelWeight α T := volterraKernelWeight_pos hα T
  let C₀ : ℝ := ‖x₀‖ + volterraKernelWeight α T * w₀ * T ^ alphaMin α / alphaMin α
  let q₀ : ℝ := volterraKernelWeight α T * l₀
  have hC₀ : 0 ≤ C₀ := by positivity
  have hq₀ : 0 ≤ q₀ := by positivity
  have hstep : ∀ r ∈ Icc 0 T,
      ‖x r‖ ≤ C₀ + q₀ * ∫ s in (0 : ℝ)..r, (r - s) ^ (alphaMin α - 1) * ‖x s‖ := by
    intro r hr
    have hxr : x r = x₀ + WithLp.toLp 2
        (fun i ↦ MeasureTheory.riemannLiouvilleIntegral (α i) 0 (fun s ↦ f s (x s) i) r) := by
      ext i; rw [hsol.2 r hr, incommensurateVolterraOp_apply, PiLp.add_apply]
    have hnorm_rl := norm_toLp_riemannLiouvilleIntegral_le hα hfx_cont hr
    have hint_fx : IntervalIntegrable
        (fun s ↦ (r - s) ^ (alphaMin α - 1) * ‖f s (x s)‖) volume 0 r :=
      intervalIntegrable_sub_rpow_mul_of_continuousOn (by linarith) hr.1
        (hfx_cont.mono (Icc_subset_Icc_right hr.2)).norm
    have hint_const : IntervalIntegrable (fun s ↦ (r - s) ^ (alphaMin α - 1) * w₀) volume 0 r :=
      intervalIntegrable_sub_rpow_mul_of_continuousOn (by linarith) hr.1 continuousOn_const
    have hint_x : IntervalIntegrable
        (fun s ↦ (r - s) ^ (alphaMin α - 1) * (l₀ * ‖x s‖)) volume 0 r :=
      intervalIntegrable_sub_rpow_mul_of_continuousOn (by linarith) hr.1
        (continuousOn_const.mul (hsol.1.mono (Icc_subset_Icc_right hr.2)).norm)
    have hint_mono : ∫ s in (0 : ℝ)..r, (r - s) ^ (alphaMin α - 1) * ‖f s (x s)‖ ≤
        (∫ s in (0 : ℝ)..r, (r - s) ^ (alphaMin α - 1) * w₀) +
          ∫ s in (0 : ℝ)..r, (r - s) ^ (alphaMin α - 1) * (l₀ * ‖x s‖) := by
      rw [← intervalIntegral.integral_add hint_const hint_x]
      refine intervalIntegral.integral_mono_on hr.1 hint_fx (hint_const.add hint_x) fun s hs ↦ ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hbound s ⟨hs.1, hs.2.trans hr.2⟩)
        (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
    have hint_w : ∫ s in (0 : ℝ)..r, (r - s) ^ (alphaMin α - 1) * w₀ =
        w₀ * r ^ alphaMin α / alphaMin α := by
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (alphaMin α - 1)) r, sub_self,
        integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hαmin.ne', sub_zero]
      ring_nf
    have hint_l : ∫ s in (0 : ℝ)..r, (r - s) ^ (alphaMin α - 1) * (l₀ * ‖x s‖) =
        l₀ * ∫ s in (0 : ℝ)..r, (r - s) ^ (alphaMin α - 1) * ‖x s‖ := by
      have hrew : (fun s ↦ (r - s) ^ (alphaMin α - 1) * (l₀ * ‖x s‖)) =
          fun s ↦ l₀ * ((r - s) ^ (alphaMin α - 1) * ‖x s‖) := by ext s; ring
      rw [hrew, intervalIntegral.integral_const_mul]
    have hrT : w₀ * r ^ alphaMin α / alphaMin α ≤ w₀ * T ^ alphaMin α / alphaMin α :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.1 hr.2 hαmin.le) hw) hαmin.le
    calc ‖x r‖
        ≤ ‖x₀‖ + ‖(WithLp.toLp 2 fun i ↦
            MeasureTheory.riemannLiouvilleIntegral (α i) 0 (fun s ↦ f s (x s) i) r :
            EuclideanSpace ℝ (Fin n))‖ := by
          conv_lhs => rw [hxr]
          exact norm_add_le _ _
      _ ≤ ‖x₀‖ + volterraKernelWeight α T *
            ∫ s in (0 : ℝ)..r, (r - s) ^ (alphaMin α - 1) * ‖f s (x s)‖ :=
          add_le_add_right hnorm_rl _
      _ ≤ ‖x₀‖ + volterraKernelWeight α T * (w₀ * r ^ alphaMin α / alphaMin α +
              l₀ * ∫ s in (0 : ℝ)..r, (r - s) ^ (alphaMin α - 1) * ‖x s‖) := by
          rw [← hint_w, ← hint_l]
          exact add_le_add_right (mul_le_mul_of_nonneg_left hint_mono hW.le) _
      _ ≤ ‖x₀‖ + volterraKernelWeight α T * (w₀ * T ^ alphaMin α / alphaMin α +
              l₀ * ∫ s in (0 : ℝ)..r, (r - s) ^ (alphaMin α - 1) * ‖x s‖) := by gcongr
      _ = C₀ + q₀ * ∫ s in (0 : ℝ)..r, (r - s) ^ (alphaMin α - 1) * ‖x s‖ := by
          dsimp only [C₀, q₀]; ring
  have hgr := fractional_gronwall_const_forcing hαmin hC₀ hq₀ hsol.1.norm
    (fun _ _ ↦ norm_nonneg _) hstep ht
  refine hgr.trans ?_
  rw [aprioriVolterraBound_def]
  exact mul_le_mul_of_nonneg_right
    (gronwallAmplification_mono hαmin hq₀ ht.1 ht.2) hC₀
/-- **Paper-form unit-interval Gronwall estimate** (lines 300–316): if $u : \mathbb{R} \to
\mathbb{R}$ is non-negative and continuous on $[0, T_{\max}]$ and satisfies $u(t) \le \|x_0\| +
\frac{w_0}{\alpha_{\min} \Gamma(\alpha_{\max})} |T_{\max}|^{\alpha_{\min}} +
\frac{l_0}{\Gamma(\alpha_{\max})} \int_0^t (t - s)^{\alpha_{\min} - 1} u(s)\,\mathrm{d}s$ for all
$t \in [0, T_{\max}]$, then for all $t \in [0, T_{\max}]$, $u(t) \le
\mathrm{gronwallAmplification}\,\alpha_{\min}\, (l_0 / \Gamma(\alpha_{\max}))\,t \cdot
\left(\|x_0\| + \frac{w_0}{\alpha_{\min} \Gamma(\alpha_{\max})}
|T_{\max}|^{\alpha_{\min}}\right)$. -/
theorem apriori_gronwall_bound_unit_interval [NeZero n] {α : Fin n → ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n)) {w₀ l₀ T_max : ℝ} {u : ℝ → ℝ}
    (hα : ∀ i, 0 < α i) (hw : 0 ≤ w₀) (hl : 0 ≤ l₀)
    (hu_cont : ContinuousOn u (Icc 0 T_max)) (hu_nn : ∀ t ∈ Icc 0 T_max, 0 ≤ u t)
    (hstep : ∀ t ∈ Icc 0 T_max,
      u t ≤ ‖x₀‖ + w₀ / (alphaMin α * Real.Gamma (alphaMax α)) * |T_max| ^ alphaMin α +
        (l₀ / Real.Gamma (alphaMax α)) *
          ∫ s in (0 : ℝ)..t, (t - s) ^ (alphaMin α - 1) * u s) {t : ℝ} (ht : t ∈ Icc 0 T_max) :
    u t ≤ gronwallAmplification (alphaMin α) (l₀ / Real.Gamma (alphaMax α)) t *
      (‖x₀‖ + w₀ / (alphaMin α * Real.Gamma (alphaMax α)) * |T_max| ^ alphaMin α) := by
  have hαmin : 0 < alphaMin α := alphaMin_pos hα
  have hαmax : 0 < alphaMax α := hαmin.trans_le (alphaMin_le_alphaMax α)
  have hGmax : 0 < Real.Gamma (alphaMax α) := Real.Gamma_pos_of_pos hαmax
  exact fractional_gronwall_const_forcing hαmin (by positivity) (by positivity)
    hu_cont hu_nn hstep ht
/-! ### 4. Global Existence and Uniqueness on $[0, T]$ and $[0, +\infty)$ -/
private lemma continuousOn_uncurry_apply {E : Type*} [MetricSpace E]
    {f : ℝ → E → EuclideanSpace ℝ (Fin n)} {T : ℝ} {S : Set E}
    (hf_uc : ContinuousOn (uncurry f) (Icc 0 T ×ˢ S))
    {x : ℝ → E} (hx : ContinuousOn x (Icc 0 T)) (hxS : ∀ t ∈ Icc 0 T, x t ∈ S) :
    ContinuousOn (fun s ↦ f s (x s)) (Icc 0 T) :=
  hf_uc.comp (continuousOn_id.prodMk hx) fun s hs ↦ ⟨hs, hxS s hs⟩
/-- The Volterra Picard operator on `C(Icc 0 T, EuclideanSpace ℝ (Fin n))`. -/
private noncomputable def volterraIccOp {α : Fin n → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {T : ℝ}
    (hα : ∀ i, 0 < α i) (hT : 0 ≤ T) {L : ℝ≥0}
    (hf_cont : ∀ x, ContinuousOn (fun t ↦ f t x) (Icc 0 T))
    (hf_lip : ∀ t ∈ Icc 0 T, LipschitzWith L (f t)) (x₀ : EuclideanSpace ℝ (Fin n))
    (y : C(Icc 0 T, EuclideanSpace ℝ (Fin n))) :
    C(Icc 0 T, EuclideanSpace ℝ (Fin n)) where
  toFun t := incommensurateVolterraOp α f x₀ (IccExtend hT y) t
  continuous_toFun := by
    have hf_uc : ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ) :=
      continuousOn_prod_of_continuousOn_lipschitzOnWith' _ L
        (fun t ht ↦ (hf_lip t ht).lipschitzOnWith) (fun x _ ↦ hf_cont x)
    have hfx : ContinuousOn (fun s ↦ f s (IccExtend hT y s)) (Icc 0 T) :=
      continuousOn_uncurry_apply hf_uc y.continuous.Icc_extend'.continuousOn fun _ _ ↦ mem_univ _
    exact (continuousOn_incommensurateVolterraOp x₀ hα hT hfx).comp_continuous
      continuous_subtype_val Subtype.prop
private theorem dist_iterate_volterraIccOp_le [NeZero n] {α : Fin n → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {T : ℝ}
    (hα : ∀ i, 0 < α i) (hT : 0 ≤ T) {L : ℝ≥0}
    (hf_cont : ∀ x, ContinuousOn (fun t ↦ f t x) (Icc 0 T))
    (hf_lip : ∀ t ∈ Icc 0 T, LipschitzWith L (f t)) (x₀ : EuclideanSpace ℝ (Fin n))
    (k : ℕ) (y z : C(Icc 0 T, EuclideanSpace ℝ (Fin n))) (t : Icc 0 T) :
    dist ((volterraIccOp hα hT hf_cont hf_lip x₀)^[k] y t)
      ((volterraIccOp hα hT hf_cont hf_lip x₀)^[k] z t) ≤
      (volterraKernelWeight α T * (L : ℝ) * Real.Gamma (alphaMin α)) ^ k /
        Real.Gamma ((k : ℝ) * alphaMin α + 1) * (t : ℝ) ^ ((k : ℝ) * alphaMin α) * dist y z := by
  let β : ℝ := alphaMin α
  have hβ : 0 < β := alphaMin_pos hα
  let M : ℝ := volterraKernelWeight α T * (L : ℝ) * Real.Gamma β
  have hW : 0 < volterraKernelWeight α T := volterraKernelWeight_pos hα T
  have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  have hf_uc : ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ) :=
    continuousOn_prod_of_continuousOn_lipschitzOnWith' _ L
      (fun s hs ↦ (hf_lip s hs).lipschitzOnWith) (fun x _ ↦ hf_cont x)
  induction k generalizing t with
  | zero =>
    simpa [Real.Gamma_one] using ContinuousMap.dist_apply_le_dist (f := y) (g := z) t
  | succ k ih =>
    set Y := (volterraIccOp hα hT hf_cont hf_lip x₀)^[k] y
    set Z := (volterraIccOp hα hT hf_cont hf_lip x₀)^[k] z
    rw [iterate_succ_apply', iterate_succ_apply', dist_eq_norm]
    have hY_full : ContinuousOn (fun s ↦ f s (IccExtend hT Y s)) (Icc 0 T) :=
      continuousOn_uncurry_apply hf_uc Y.continuous.Icc_extend'.continuousOn fun _ _ ↦ mem_univ _
    have hZ_full : ContinuousOn (fun s ↦ f s (IccExtend hT Z s)) (Icc 0 T) :=
      continuousOn_uncurry_apply hf_uc Z.continuous.Icc_extend'.continuousOn fun _ _ ↦ mem_univ _
    have hbound1 := norm_incommensurateVolterraOp_sub_le x₀ hα hY_full hZ_full t.2
    let C_k : ℝ := M ^ k / Real.Gamma ((k : ℝ) * β + 1) * dist y z
    have hpow_int : ∫ s in (0 : ℝ)..(t : ℝ), ((t : ℝ) - s) ^ (β - 1) * (C_k * s ^ ((k : ℝ) * β)) =
        C_k * (Real.Gamma β * Real.Gamma ((k : ℝ) * β + 1) /
          Real.Gamma (((k + 1 : ℕ) : ℝ) * β + 1) * (t : ℝ) ^ (((k + 1 : ℕ) : ℝ) * β)) := by
      rcases t.2.1.eq_or_lt with ht0 | ht_pos
      · rw [← ht0, intervalIntegral.integral_same,
          Real.zero_rpow (by positivity : ((k + 1 : ℕ) : ℝ) * β ≠ 0), mul_zero, mul_zero]
      · have hkβ_nn : 0 ≤ (k : ℝ) * β := by positivity
        have hrl := MeasureTheory.riemannLiouvilleIntegral_sub_rpow (α := β)
          (β := (k : ℝ) * β) (a := 0) (x := (t : ℝ)) hβ (by linarith) ht_pos
        rw [MeasureTheory.riemannLiouvilleIntegral_def] at hrl
        have hpull : ∫ s in (0 : ℝ)..(t : ℝ),
            ((t : ℝ) - s) ^ (β - 1) * (C_k * s ^ ((k : ℝ) * β)) =
            C_k * Real.Gamma β *
              ∫ s in Ioo 0 (t : ℝ),
                (((t : ℝ) - s) ^ (β - 1) / Real.Gamma β) • (s - 0) ^ ((k : ℝ) * β) := by
          rw [intervalIntegral.integral_of_le t.2.1, integral_Ioc_eq_integral_Ioo,
            ← MeasureTheory.integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
          rw [smul_eq_mul, sub_zero]; field_simp [hGβ.ne']
        have hexp : β + (k : ℝ) * β = ((k + 1 : ℕ) : ℝ) * β := by push_cast; ring
        rw [hpull, hrl, sub_zero, hexp]
        ring
    have hint_lhs : IntervalIntegrable (fun s ↦ ((t : ℝ) - s) ^ (β - 1) *
          ‖f s (IccExtend hT Y s) - f s (IccExtend hT Z s)‖) volume 0 (t : ℝ) :=
      intervalIntegrable_sub_rpow_mul_of_continuousOn (by linarith) t.2.1
        ((hY_full.sub hZ_full).mono (Icc_subset_Icc_right t.2.2)).norm
    have hint_rhs : IntervalIntegrable
        (fun s ↦ ((t : ℝ) - s) ^ (β - 1) * ((L : ℝ) * (C_k * s ^ ((k : ℝ) * β))))
        volume 0 (t : ℝ) := intervalIntegrable_sub_rpow_mul_of_continuousOn (by linarith) t.2.1
        (continuousOn_const.mul (continuousOn_const.mul
          (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by positivity))))
    have hint_le : ∫ s in (0 : ℝ)..(t : ℝ),
        ((t : ℝ) - s) ^ (β - 1) * ‖f s (IccExtend hT Y s) - f s (IccExtend hT Z s)‖ ≤
        (L : ℝ) * ∫ s in (0 : ℝ)..(t : ℝ),
          ((t : ℝ) - s) ^ (β - 1) * (C_k * s ^ ((k : ℝ) * β)) := by
      have hrew : (L : ℝ) * ∫ s in (0 : ℝ)..(t : ℝ),
          ((t : ℝ) - s) ^ (β - 1) * (C_k * s ^ ((k : ℝ) * β)) =
          ∫ s in (0 : ℝ)..(t : ℝ),
            ((t : ℝ) - s) ^ (β - 1) * ((L : ℝ) * (C_k * s ^ ((k : ℝ) * β))) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s _ ↦ by ring
      rw [hrew]
      refine intervalIntegral.integral_mono_on t.2.1 hint_lhs hint_rhs fun s hs ↦ ?_
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans t.2.2⟩
      rw [IccExtend_of_mem hT Y hsT, IccExtend_of_mem hT Z hsT]
      have hlip : ‖f s (Y ⟨s, hsT⟩) - f s (Z ⟨s, hsT⟩)‖ ≤
          (L : ℝ) * (C_k * s ^ ((k : ℝ) * β)) := by
        refine ((hf_lip s hsT).norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left ?_ L.2)
        simpa [C_k, M, β, dist_eq_norm, mul_assoc, mul_left_comm, mul_comm] using ih ⟨s, hsT⟩
      exact mul_le_mul_of_nonneg_left hlip (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
    change _ ≤ M ^ (k + 1) / Real.Gamma (((k + 1 : ℕ) : ℝ) * β + 1) *
      (t : ℝ) ^ (((k + 1 : ℕ) : ℝ) * β) * dist y z
    refine hbound1.trans ((mul_le_mul_of_nonneg_left hint_le hW.le).trans_eq ?_)
    rw [hpow_int]; dsimp only [C_k, M]
    have hGk : Real.Gamma ((k : ℝ) * β + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hGk1 : Real.Gamma (((k + 1 : ℕ) : ℝ) * β + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    rw [pow_succ]; field_simp [hGk, hGk1]
private lemma exists_volterra_contraction_iterate {β W T : ℝ}
    (hβ : 0 < β) (hW : 0 ≤ W) (hT : 0 ≤ T) :
    ∃ k : ℕ, (W * Real.Gamma β) ^ (k + 1) /
      Real.Gamma (((k + 1 : ℕ) : ℝ) * β + 1) * T ^ (((k + 1 : ℕ) : ℝ) * β) < 1 := by
  have hT1 : 0 < T + 1 := by linarith
  have hsum := MeasureTheory.summable_fractionalGronwallTerm (β := β) (w := W)
    (t := T + 1) (s := 0) hβ hT1.le
  have htend : Tendsto
      (fun k : ℕ ↦ (T + 1) / β * MeasureTheory.fractionalGronwallTerm β W k (T + 1) 0)
      atTop (𝓝 0) := by
    simpa using hsum.tendsto_atTop_zero.const_mul ((T + 1) / β)
  obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds zero_lt_one)).exists
  refine ⟨k, lt_of_le_of_lt ?_ hk⟩
  rw [MeasureTheory.fractionalGronwallTerm_def, sub_zero]
  have hkβ : 0 < ((k + 1 : ℕ) : ℝ) * β := by positivity
  have hGkβ : 0 < Real.Gamma (((k + 1 : ℕ) : ℝ) * β) := Real.Gamma_pos_of_pos hkβ
  have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  have h1 : β * Real.Gamma (((k + 1 : ℕ) : ℝ) * β) ≤
      Real.Gamma (((k + 1 : ℕ) : ℝ) * β + 1) := by
    rw [Real.Gamma_add_one hkβ.ne']
    have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
    calc β * Real.Gamma (((k + 1 : ℕ) : ℝ) * β)
        = 1 * β * Real.Gamma (((k + 1 : ℕ) : ℝ) * β) := by ring
      _ ≤ ((k + 1 : ℕ) : ℝ) * β * Real.Gamma (((k + 1 : ℕ) : ℝ) * β) := by gcongr
  have h2 : T ^ (((k + 1 : ℕ) : ℝ) * β) ≤
      (T + 1) * (T + 1) ^ (((k + 1 : ℕ) : ℝ) * β - 1) := by
    calc T ^ (((k + 1 : ℕ) : ℝ) * β)
        ≤ (T + 1) ^ (((k + 1 : ℕ) : ℝ) * β) := Real.rpow_le_rpow hT (by linarith) hkβ.le
      _ = (T + 1) ^ (1 + (((k + 1 : ℕ) : ℝ) * β - 1)) := by ring_nf
      _ = (T + 1) * (T + 1) ^ (((k + 1 : ℕ) : ℝ) * β - 1) := by
          rw [Real.rpow_add hT1, Real.rpow_one]
  calc (W * Real.Gamma β) ^ (k + 1) / Real.Gamma (((k + 1 : ℕ) : ℝ) * β + 1) *
        T ^ (((k + 1 : ℕ) : ℝ) * β)
      ≤ (W * Real.Gamma β) ^ (k + 1) / (β * Real.Gamma (((k + 1 : ℕ) : ℝ) * β)) *
          ((T + 1) * (T + 1) ^ (((k + 1 : ℕ) : ℝ) * β - 1)) :=
        mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity) h1) h2
          (Real.rpow_nonneg hT _) (by positivity)
    _ = (T + 1) / β * ((W * Real.Gamma β) ^ (k + 1) /
          Real.Gamma (((k + 1 : ℕ) : ℝ) * β) * (T + 1) ^ (((k + 1 : ℕ) : ℝ) * β - 1)) := by
        ring
/-- **Uniqueness of continuous Volterra solutions on $[0, T]$** when $f(t, \cdot)$ is
$L$-Lipschitz on a set $S$ containing both trajectories. -/
theorem eqOn_incommensurateVolterraSolutionOn_of_lipschitzOnWith [NeZero n]
    {α : Fin n → ℝ} {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ} {L : ℝ≥0}
    {S : Set (EuclideanSpace ℝ (Fin n))} {x y : ℝ → EuclideanSpace ℝ (Fin n)} (hα : ∀ i, 0 < α i)
    (hf_cont : ∀ z ∈ S, ContinuousOn (fun t ↦ f t z) (Icc 0 T))
    (hf_lip : ∀ t ∈ Icc 0 T, LipschitzOnWith L (f t) S)
    (hx : IsIncommensurateVolterraSolutionOn α f x₀ T x)
    (hy : IsIncommensurateVolterraSolutionOn α f x₀ T y)
    (hxS : ∀ t ∈ Icc 0 T, x t ∈ S) (hyS : ∀ t ∈ Icc 0 T, y t ∈ S) :
    EqOn x y (Icc 0 T) := by
  intro t ht
  have hf_uc : ContinuousOn (uncurry f) (Icc 0 T ×ˢ S) :=
    continuousOn_prod_of_continuousOn_lipschitzOnWith' _ L hf_lip hf_cont
  have hfx_cont := continuousOn_uncurry_apply hf_uc hx.1 hxS
  have hfy_cont := continuousOn_uncurry_apply hf_uc hy.1 hyS
  have hαmin : 0 < alphaMin α := alphaMin_pos hα
  have hW : 0 < volterraKernelWeight α T := volterraKernelWeight_pos hα T
  have hstep : ∀ r ∈ Icc 0 T,
      ‖x r - y r‖ ≤ (volterraKernelWeight α T * (L : ℝ)) *
        ∫ s in (0 : ℝ)..r, (r - s) ^ (alphaMin α - 1) * ‖x s - y s‖ := by
    intro r hr
    rw [hx.2 r hr, hy.2 r hr]
    refine (norm_incommensurateVolterraOp_sub_le x₀ hα hfx_cont hfy_cont hr).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hW.le
    have hint1 : IntervalIntegrable
        (fun s ↦ (r - s) ^ (alphaMin α - 1) * ‖f s (x s) - f s (y s)‖) volume 0 r :=
      intervalIntegrable_sub_rpow_mul_of_continuousOn (by linarith) hr.1
        ((hfx_cont.sub hfy_cont).mono (Icc_subset_Icc_right hr.2)).norm
    have hint2 : IntervalIntegrable
        (fun s ↦ (r - s) ^ (alphaMin α - 1) * ((L : ℝ) * ‖x s - y s‖)) volume 0 r :=
      intervalIntegrable_sub_rpow_mul_of_continuousOn (by linarith) hr.1
        (continuousOn_const.mul ((hx.1.sub hy.1).mono (Icc_subset_Icc_right hr.2)).norm)
    have hrew : (L : ℝ) * ∫ s in (0 : ℝ)..r, (r - s) ^ (alphaMin α - 1) * ‖x s - y s‖ =
        ∫ s in (0 : ℝ)..r, (r - s) ^ (alphaMin α - 1) * ((L : ℝ) * ‖x s - y s‖) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [hrew]
    refine intervalIntegral.integral_mono_on hr.1 hint1 hint2 fun s hs ↦ ?_
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans hr.2⟩
    exact mul_le_mul_of_nonneg_left ((hf_lip s hsT).norm_sub_le (hxS s hsT) (hyS s hsT))
      (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
  have hzero := eq_zero_of_fractional_gronwall_zero hαmin (by positivity)
    (hx.1.sub hy.1).norm (fun _ _ ↦ norm_nonneg _) hstep ht
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
/-- **Global existence and uniqueness on $[0, T]$ for globally spatially Lipschitz incommensurate
fractional Volterra equations**. -/
theorem existsUnique_incommensurateVolterraSolutionOn_of_lipschitz [NeZero n]
    {α : Fin n → ℝ} {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {T : ℝ}
    (hα : ∀ i, 0 < α i) (hT : 0 ≤ T) {L : ℝ≥0}
    (hf_cont : ∀ x, ContinuousOn (fun t ↦ f t x) (Icc 0 T))
    (hf_lip : ∀ t ∈ Icc 0 T, LipschitzWith L (f t)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
      IsIncommensurateVolterraSolutionOn α f x₀ T x ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin n),
        IsIncommensurateVolterraSolutionOn α f x₀ T y → EqOn y x (Icc 0 T) := by
  have hβ : 0 < alphaMin α := alphaMin_pos hα
  have hW : 0 < volterraKernelWeight α T := volterraKernelWeight_pos hα T
  obtain ⟨k, hk⟩ := exists_volterra_contraction_iterate (β := alphaMin α)
    (W := volterraKernelWeight α T * (L : ℝ)) (T := T) hβ (by positivity) hT
  let c : ℝ := (volterraKernelWeight α T * (L : ℝ) * Real.Gamma (alphaMin α)) ^ (k + 1) /
    Real.Gamma (((k + 1 : ℕ) : ℝ) * alphaMin α + 1) * T ^ (((k + 1 : ℕ) : ℝ) * alphaMin α)
  have hGβ : 0 < Real.Gamma (alphaMin α) := Real.Gamma_pos_of_pos hβ
  have hGk : 0 < Real.Gamma (((k + 1 : ℕ) : ℝ) * alphaMin α + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
  have hC : ContractingWith c.toNNReal
      (volterraIccOp hα hT hf_cont hf_lip x₀)^[k + 1] := by
    refine ⟨Real.toNNReal_lt_one.mpr hk, LipschitzWith.of_dist_le_mul fun y z ↦ ?_⟩
    rw [Real.coe_toNNReal _ hc_nn, ContinuousMap.dist_le (by positivity)]
    intro t
    refine (dist_iterate_volterraIccOp_le hα hT hf_cont hf_lip x₀ (k + 1) y z t).trans ?_
    dsimp only [c]
    have hrp : (t : ℝ) ^ (((k + 1 : ℕ) : ℝ) * alphaMin α) ≤
        T ^ (((k + 1 : ℕ) : ℝ) * alphaMin α) := Real.rpow_le_rpow t.2.1 t.2.2 (by positivity)
    gcongr
  obtain ⟨y, hy⟩ : ∃ y, IsFixedPt (volterraIccOp hα hT hf_cont hf_lip x₀) y :=
    ⟨_, hC.isFixedPt_fixedPoint_iterate⟩
  let x : ℝ → EuclideanSpace ℝ (Fin n) := IccExtend hT y
  have hx_sol : IsIncommensurateVolterraSolutionOn α f x₀ T x := by
    refine ⟨y.continuous.Icc_extend'.continuousOn, fun t ht ↦ ?_⟩
    change IccExtend hT y t = incommensurateVolterraOp α f x₀ (IccExtend hT y) t
    rw [IccExtend_of_mem hT _ ht]; conv_lhs => rw [← hy]
    rfl
  refine ⟨x, hx_sol, fun z hz ↦ ?_⟩
  exact eqOn_incommensurateVolterraSolutionOn_of_lipschitzOnWith (S := univ) hα
    (fun w _ ↦ hf_cont w) (fun t ht ↦ (hf_lip t ht).lipschitzOnWith)
    hz hx_sol (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _)
private lemma abs_projIcc_symm_le {R r : ℝ} (hR : 0 ≤ R) :
    |(Set.projIcc (-R) R (by linarith) r : ℝ)| ≤ |r| := by
  rw [Set.coe_projIcc]
  rcases le_total r 0 with hr | hr
  · rw [abs_of_nonpos hr, min_eq_right (hr.trans hR)]
    rcases le_total (-R) r with hRr | hRr
    · rw [max_eq_right hRr, abs_of_nonpos hr]
    · rw [max_eq_left hRr, abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg hr]
    rcases le_total R r with hRr | hRr
    · rw [min_eq_left hRr, max_eq_right (by linarith), abs_of_nonneg hR]; exact hRr
    · rw [min_eq_right hRr, max_eq_right (by linarith), abs_of_nonneg hr]
private lemma norm_clampCube_symm_le {R : ℝ} (hR : 0 ≤ R) (y : EuclideanSpace ℝ (Fin n)) :
    ‖ODE.clampCube (by linarith : -R ≤ R) y‖ ≤ ‖y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [ODE.clampCube_apply, ← sq_abs, ← sq_abs (y i)]
  exact sq_le_sq.mpr (by simpa using abs_projIcc_symm_le hR (r := y i))
private lemma mem_boxCube_symm_of_norm_le {R : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hy : ‖y‖ ≤ R) : y ∈ ODE.boxCube (Fin n) (-R) R :=
  fun i ↦ abs_le.mp ((abs_coord_le_norm_euclidean y i).trans hy)
/-- **Global existence and uniqueness on $[0, T]$ for locally Lipschitz incommensurate fractional
Volterra equations with linear growth**. -/
theorem existsUnique_incommensurateVolterraSolutionOn_of_locallyLipschitz [NeZero n]
    {α : Fin n → ℝ} {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {w₀ l₀ T : ℝ}
    (hα : ∀ i, 0 < α i) (hw : 0 ≤ w₀) (hl : 0 ≤ l₀) (hT : 0 ≤ T)
    (hf_cont : ∀ x, ContinuousOn (fun t ↦ f t x) (Icc 0 T)) (hf_loc_lip : ∀ R > 0, ∃ L : ℝ≥0,
      ∀ t ∈ Icc 0 T, LipschitzOnWith L (f t) (ODE.boxCube (Fin n) (-R) R))
    (hf_growth : ∀ t ∈ Icc 0 T, ∀ x, ‖f t x‖ ≤ w₀ + l₀ * ‖x‖) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
      IsIncommensurateVolterraSolutionOn α f x₀ T x ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin n),
        IsIncommensurateVolterraSolutionOn α f x₀ T y → EqOn y x (Icc 0 T) := by
  let R : ℝ := aprioriVolterraBound α x₀ w₀ l₀ T + 1
  have hR_nn : 0 ≤ aprioriVolterraBound α x₀ w₀ l₀ T := aprioriVolterraBound_nonneg x₀ hα hw hl hT
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  have hR_le : -R ≤ R := by linarith
  obtain ⟨L, hL⟩ := hf_loc_lip R hR_pos
  let fClamp : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun t y ↦ f t (ODE.clampCube hR_le y)
  have hfClamp_cont : ∀ y, ContinuousOn (fun t ↦ fClamp t y) (Icc 0 T) :=
    fun y ↦ hf_cont (ODE.clampCube hR_le y)
  have hfClamp_lip : ∀ t ∈ Icc 0 T, LipschitzWith L (fClamp t) := fun t ht ↦
    LipschitzWith.of_dist_le_mul fun y z ↦
      ((hL t ht).dist_le_mul _ (ODE.clampCube_mem_boxCube hR_le y) _
        (ODE.clampCube_mem_boxCube hR_le z)).trans <|
        mul_le_mul_of_nonneg_left (by simpa only [NNReal.coe_one, one_mul] using
            (ODE.lipschitzWith_one_clampCube hR_le).dist_le_mul y z) L.2
  have hfClamp_growth : ∀ t ∈ Icc 0 T, ∀ y, ‖fClamp t y‖ ≤ w₀ + l₀ * ‖y‖ := by
    intro t ht y
    refine (hf_growth t ht (ODE.clampCube hR_le y)).trans ?_
    have hclamp := norm_clampCube_symm_le hR_pos.le y
    gcongr
  obtain ⟨x, hx_clamp, -⟩ := existsUnique_incommensurateVolterraSolutionOn_of_lipschitz
    hα hT hfClamp_cont hfClamp_lip x₀
  have hfClamp_uc : ContinuousOn (uncurry fClamp) (Icc 0 T ×ˢ univ) :=
    continuousOn_prod_of_continuousOn_lipschitzOnWith' _ L
      (fun t ht ↦ (hfClamp_lip t ht).lipschitzOnWith) (fun y _ ↦ hfClamp_cont y)
  have hfx_cont : ContinuousOn (fun s ↦ fClamp s (x s)) (Icc 0 T) :=
    continuousOn_uncurry_apply hfClamp_uc hx_clamp.1 fun _ _ ↦ mem_univ _
  have hx_bound : ∀ t ∈ Icc 0 T, ‖x t‖ ≤ aprioriVolterraBound α x₀ w₀ l₀ T := fun t ht ↦
    norm_le_aprioriVolterraBound_of_linear_growth hα hw hl hx_clamp hfx_cont
      (fun s hs ↦ hfClamp_growth s hs (x s)) ht
  have hx_box : ∀ t ∈ Icc 0 T, x t ∈ ODE.boxCube (Fin n) (-R) R := fun t ht ↦
    mem_boxCube_symm_of_norm_le ((hx_bound t ht).trans (by dsimp only [R]; linarith))
  have hx_sol : IsIncommensurateVolterraSolutionOn α f x₀ T x := by
    refine ⟨hx_clamp.1, fun t ht ↦ ?_⟩
    rw [hx_clamp.2 t ht]; ext i
    rw [incommensurateVolterraOp_apply, incommensurateVolterraOp_apply]; congr 1
    refine MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦ ?_
    dsimp only [fClamp]
    rw [ODE.clampCube_eq_self hR_le (hx_box s ⟨hs.1.le, hs.2.le.trans ht.2⟩)]
  refine ⟨x, hx_sol, fun y hy ↦ ?_⟩
  obtain ⟨My, hMy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy.1
  let R' : ℝ := max R (|My| + 1)
  have hR'_pos : 0 < R' := lt_of_lt_of_le hR_pos (le_max_left _ _)
  obtain ⟨L', hL'⟩ := hf_loc_lip R' hR'_pos
  have hx_box' : ∀ t ∈ Icc 0 T, x t ∈ ODE.boxCube (Fin n) (-R') R' := fun t ht ↦
    mem_boxCube_symm_of_norm_le
      (((hx_bound t ht).trans (by dsimp only [R]; linarith)).trans (le_max_left _ _))
  have hy_box' : ∀ t ∈ Icc 0 T, y t ∈ ODE.boxCube (Fin n) (-R') R' := fun t ht ↦
    mem_boxCube_symm_of_norm_le ((hMy t ht).trans ((le_abs_self My).trans
      ((by linarith : |My| ≤ |My| + 1).trans (le_max_right _ _))))
  exact eqOn_incommensurateVolterraSolutionOn_of_lipschitzOnWith
    (S := ODE.boxCube (Fin n) (-R') R') hα (fun z _ ↦ hf_cont z) hL' hy hx_sol hy_box' hx_box'
/-- **Theorem 2.3 — Global existence and uniqueness on $[0, +\infty)$ for
locally Lipschitz incommensurate fractional initial value problems with linear growth**: if
$\alpha_i > 0$ for all $i$, $f : \mathbb{R} \to \mathbb{R}^n \to \mathbb{R}^n$ is continuous in
$t$ on $[0, +\infty)$, locally Lipschitz in $x$ on every compact hypercube uniformly on compact
time intervals $[0, T]$, and satisfies the linear growth bound \eqref{bound} $\|f(t, x)\| \le w_0
+ l_0 \|x\|$ ($w_0, l_0 \ge 0$), then for every $x_0 \in
\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n)$ there exists a unique global continuous
Volterra solution $x$ on $[0, +\infty)$ (normalized by $x(t) = x_0$ for $t \le 0$). -/
theorem existsUnique_global_incommensurateVolterraSolution_of_locallyLipschitz [NeZero n]
    {α : Fin n → ℝ} {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {w₀ l₀ : ℝ}
    (hα : ∀ i, 0 < α i) (hw : 0 ≤ w₀) (hl : 0 ≤ l₀)
    (hf_cont : ∀ x, ContinuousOn (fun t ↦ f t x) (Ici 0))
    (hf_loc_lip : ∀ T > 0, ∀ R > 0, ∃ L : ℝ≥0,
      ∀ t ∈ Icc 0 T, LipschitzOnWith L (f t) (ODE.boxCube (Fin n) (-R) R))
    (hf_growth : ∀ t ≥ 0, ∀ x, ‖f t x‖ ≤ w₀ + l₀ * ‖x‖) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃! x : ℝ → EuclideanSpace ℝ (Fin n),
      IsIncommensurateVolterraSolution α f x₀ x := by
  have hloc : ∀ k : ℕ, ∃ x_k : ℝ → EuclideanSpace ℝ (Fin n),
      IsIncommensurateVolterraSolutionOn α f x₀ ((k : ℝ) + 1) x_k ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin n),
        IsIncommensurateVolterraSolutionOn α f x₀ ((k : ℝ) + 1) y →
        EqOn y x_k (Icc 0 ((k : ℝ) + 1)) := fun k ↦ by
    have hk_pos : 0 < (k : ℝ) + 1 := by positivity
    exact existsUnique_incommensurateVolterraSolutionOn_of_locallyLipschitz hα hw hl hk_pos.le
      (fun x ↦ (hf_cont x).mono Icc_subset_Ici_self) (hf_loc_lip _ hk_pos)
      (fun t ht ↦ hf_growth t ht.1) x₀
  choose xSeq hxSeq_sol hxSeq_uniq using hloc
  have hcompat : ∀ k m : ℕ, k ≤ m →
      EqOn (xSeq m) (xSeq k) (Icc 0 ((k : ℝ) + 1)) := fun k m hkm ↦
    hxSeq_uniq k (xSeq m) ((hxSeq_sol m).mono (by exact_mod_cast Nat.add_le_add_right hkm 1))
  let x : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun t ↦ if t ≤ 0 then x₀ else xSeq (Nat.floor t) t
  have hx_eq_seq : ∀ k : ℕ, ∀ t ∈ Icc 0 ((k : ℝ) + 1), x t = xSeq k t := by
    intro k t ht
    dsimp only [x]
    split_ifs with hle
    · have ht0 : t = 0 := le_antisymm hle ht.1
      subst ht0; exact ((hxSeq_sol k).initial_eq (by positivity)).symm
    · push Not at hle
      rcases le_total (Nat.floor t) k with hle_k | hge_k
      · exact (hcompat (Nat.floor t) k hle_k ⟨hle.le, (Nat.lt_floor_add_one t).le⟩).symm
      · exact hcompat k (Nat.floor t) hge_k ht
  have hx_cont : ContinuousOn x (Ici 0) := fun t (ht : 0 ≤ t) ↦ by
    let k : ℕ := Nat.floor t + 1
    have htk : t < (k : ℝ) + 1 := by
      dsimp only [k]; push_cast; linarith [Nat.lt_floor_add_one t]
    have hcont_k : ContinuousOn x (Icc 0 ((k : ℝ) + 1)) := (hxSeq_sol k).1.congr (hx_eq_seq k)
    have hnhds : Icc (0 : ℝ) ((k : ℝ) + 1) ∈ 𝓝[Ici 0] t :=
      mem_nhdsWithin.mpr ⟨Iio ((k : ℝ) + 1), isOpen_Iio, htk, fun s hs ↦ ⟨hs.2, hs.1.le⟩⟩
    exact (hcont_k t ⟨ht, htk.le⟩).mono_of_mem_nhdsWithin hnhds
  have hx_nonpos : ∀ t ≤ 0, x t = x₀ := fun t ht ↦ by simp [x, ht]
  have hx_volterra : ∀ t ≥ 0, x t = incommensurateVolterraOp α f x₀ x t := fun t ht ↦ by
    let k : ℕ := Nat.floor t
    have htk : t ∈ Icc 0 ((k : ℝ) + 1) := ⟨ht, (Nat.lt_floor_add_one t).le⟩
    rw [hx_eq_seq k t htk, (hxSeq_sol k).2 t htk]
    exact incommensurateVolterraOp_congr α f x₀ fun s hs ↦
      (hx_eq_seq k s ⟨hs.1.le, hs.2.le.trans htk.2⟩).symm
  refine ⟨x, ⟨hx_cont, hx_nonpos, hx_volterra⟩, fun y hy ↦ ?_⟩
  ext t i
  rcases le_or_gt t 0 with ht | ht
  · rw [hy.2.1 t ht, hx_nonpos t ht]
  · let k : ℕ := Nat.floor t
    have htk : t ∈ Icc 0 ((k : ℝ) + 1) := ⟨ht.le, (Nat.lt_floor_add_one t).le⟩
    rw [hx_eq_seq k t htk, hxSeq_uniq k y (hy.restrict _) htk]
private lemma isCompact_boxCube_symm (R : ℝ) :
    IsCompact (ODE.boxCube (Fin n) (-R) R) := by
  refine isCompact_of_isClosed_isBounded (ODE.isClosed_boxCube (Fin n) (-R) R) ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨(n : ℝ) * |R|, fun x hx ↦ ?_⟩
  calc ‖x‖ ≤ ∑ i : Fin n, |x i| := norm_euclidean_le_sum_abs x
    _ ≤ ∑ _i : Fin n, |R| := Finset.sum_le_sum fun i _ ↦
        (abs_le.mpr ⟨by linarith [(hx i).1], (hx i).2⟩).trans (le_abs_self R)
    _ = (n : ℝ) * |R| := by simp
private lemma exists_norm_sub_le_of_compact_convex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {T : ℝ} {s : Set E} (hs_compact : IsCompact s) (hs_conv : Convex ℝ s)
    (hf_diff : ∀ t ∈ Icc 0 T, Differentiable ℝ (f t))
    (hfderiv_cont : ContinuousOn (fun p : ℝ × E ↦ ‖fderiv ℝ (f p.1) p.2‖) (Icc 0 T ×ˢ s)) :
    ∃ L : ℝ≥0, ∀ t ∈ Icc 0 T, ∀ x ∈ s, ∀ y ∈ s,
      ‖f t x - f t y‖ ≤ (L : ℝ) * ‖x - y‖ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hs_compact).exists_bound_of_continuousOn hfderiv_cont
  refine ⟨M.toNNReal, fun t ht x hx y hy ↦ ?_⟩
  rw [Real.coe_toNNReal']
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hf_diff t ht z)
    (fun z hz ↦ by
      have h1 := hM (t, z) ⟨ht, hz⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_left M 0))
    hs_conv hy hx
/-- **Theorem 2.3 for nonautonomous vector fields with continuous spatial
Fréchet derivative $\partial f(t, x) / \partial x$**. -/
theorem existsUnique_global_incommensurateVolterraSolution_of_continuous_fderiv [NeZero n]
    {α : Fin n → ℝ} {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {w₀ l₀ : ℝ}
    (hα : ∀ i, 0 < α i) (hw : 0 ≤ w₀) (hl : 0 ≤ l₀)
    (hf_cont : ∀ x, ContinuousOn (fun t ↦ f t x) (Ici 0))
    (hf_diff : ∀ t ≥ 0, Differentiable ℝ (f t))
    (hfderiv_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ ‖fderiv ℝ (f p.1) p.2‖)
      (Ici 0 ×ˢ univ)) (hf_growth : ∀ t ≥ 0, ∀ x, ‖f t x‖ ≤ w₀ + l₀ * ‖x‖)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃! x : ℝ → EuclideanSpace ℝ (Fin n),
      IsIncommensurateVolterraSolution α f x₀ x := by
  refine existsUnique_global_incommensurateVolterraSolution_of_locallyLipschitz hα hw hl
    hf_cont (fun T _ R _ ↦ ?_) hf_growth x₀
  obtain ⟨L, hL⟩ := exists_norm_sub_le_of_compact_convex (isCompact_boxCube_symm R)
    (fun x hx y hy u v hu hv huv i ↦ convex_Icc (-R) R (hx i) (hy i) hu hv huv)
    (fun t ht ↦ hf_diff t ht.1)
    (hfderiv_cont.mono (prod_mono Icc_subset_Ici_self (subset_univ _)))
  exact ⟨L, fun t ht ↦ LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    simpa only [dist_eq_norm] using hL t ht x hx y hy⟩
private lemma continuousOn_norm_fderiv_snd_of_contDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E} (hf : ContDiff ℝ 1 f) :
    ContinuousOn (fun p : ℝ × E ↦ ‖fderiv ℝ f p.2‖) (Ici (0 : ℝ) ×ˢ (univ : Set E)) :=
  (((hf.continuous_fderiv one_ne_zero).norm).comp continuous_snd).continuousOn
/-- **Theorem 2.3 for autonomous $C^1$ vector fields $f : \mathbb{R}^n
\to \mathbb{R}^n$** (matching line 209): if $\alpha_i > 0$ for all $i$, $f :
\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n) \to
\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n)$ is $C^1$ (`ContDiff ℝ 1 f`) and satisfies
$\|f(x)\| \le w_0 + l_0 \|x\|$ ($w_0, l_0 \ge 0$), then for every initial condition $x_0 \in
\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n)$ there exists a unique global continuous
Volterra solution on $[0, +\infty)$. -/
theorem existsUnique_global_incommensurateVolterraSolution_of_contDiff [NeZero n]
    {α : Fin n → ℝ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {w₀ l₀ : ℝ}
    (hα : ∀ i, 0 < α i) (hw : 0 ≤ w₀) (hl : 0 ≤ l₀) (hf : ContDiff ℝ 1 f)
    (hf_growth : ∀ x, ‖f x‖ ≤ w₀ + l₀ * ‖x‖) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃! x : ℝ → EuclideanSpace ℝ (Fin n),
      IsIncommensurateVolterraSolution α (fun _ ↦ f) x₀ x :=
  existsUnique_global_incommensurateVolterraSolution_of_continuous_fderiv (f := fun _ ↦ f) hα hw hl
    (fun _ ↦ continuousOn_const) (fun _ _ ↦ hf.differentiable_one)
    (continuousOn_norm_fderiv_snd_of_contDiff hf) (fun _ _ x ↦ hf_growth x) x₀

/-- **Non-degenerate joint-hypothesis witness for Theorem 2.3**
(`existsUnique_global_incommensurateVolterraSolution_of_contDiff`): for $n = 2$, incommensurate
orders $\alpha = (1/2, 3/4) \in (0, 1)^2$, smooth linear autonomous vector field
$f(x_0, x_1) = (-x_0, x_0 - x_1)$ satisfying $\|f(x)\| \le 0 + 3\|x\|$, and nonzero initial
condition $x_0 = (1, 0)$, all hypotheses of Theorem 2.3 hold and there exists a unique global
continuous Volterra solution on $[0, +\infty)$. -/
theorem theorem2_3_nondegenerate_witness :
    let α : Fin 2 → ℝ := ![1 / 2, 3 / 4]
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![-x 0, x 0 - x 1]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    (∀ i : Fin 2, 0 < α i ∧ α i < 1) ∧
    (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 3 ∧
    ContDiff ℝ 1 f ∧
    (∀ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ≤ 0 + 3 * ‖x‖) ∧
    x₀ ≠ 0 ∧
    ∃! x : ℝ → EuclideanSpace ℝ (Fin 2),
      IsIncommensurateVolterraSolution α (fun _ ↦ f) x₀ x := by
  intro α f x₀
  have hα : ∀ i : Fin 2, 0 < α i ∧ α i < 1 := fun i ↦ by fin_cases i <;> norm_num [α]
  have hf : ContDiff ℝ 1 f := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
    have p0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    have p1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    fin_cases i
    · simpa [f] using p0.neg
    · simpa [f] using p0.sub p1
  have hgrowth : ∀ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ≤ 0 + 3 * ‖x‖ := fun x ↦ by
    rw [zero_add]
    have hsq : ‖f x‖ ^ 2 ≤ (3 * ‖x‖) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, mul_pow,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [f, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hx₀ : x₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [x₀] at h0
  exact ⟨hα, le_rfl, by norm_num, hf, hgrowth, hx₀,
    existsUnique_global_incommensurateVolterraSolution_of_contDiff
      (fun i ↦ (hα i).1) le_rfl (by norm_num) hf hgrowth x₀⟩

/-- At fractional order $\alpha_i = 1$, the $i$-th component of `incommensurateVolterraOp` reduces
to the ordinary antiderivative $x_{0, i} + \int_0^t f_i(s, x(s))\,\mathrm{d}s$ for $t \ge 0$. -/
theorem incommensurateVolterraOp_apply_one {α : Fin n → ℝ}
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (x : ℝ → EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : 0 ≤ t) {i : Fin n} (hαi : α i = 1) :
    incommensurateVolterraOp α f x₀ x t i = x₀ i + ∫ s in (0 : ℝ)..t, f s (x s) i := by
  rw [incommensurateVolterraOp_apply_eq_intervalIntegral α f x₀ x ht i, hαi,
    Real.Gamma_one, inv_one, one_mul, sub_self]
  simp only [Real.rpow_zero, one_mul]

/-- **Erratum 1 (Theorem 2.3, lines 219–235)**: without joint regularity
(or local-in-$t$ integrability) of $\partial_x f(t, x)$ on $[0, +\infty) \times \mathbb{R}^n$,
the literal non-autonomous hypotheses of Theorem 2.3 (continuity/measurability in $t$, smoothness
in $x$ for every fixed $t$, and global linear growth $\|f(t, x)\| \le 1 + \|x\|$) do not ensure
uniqueness, even at $n = 2$ and $\alpha = (1, 1)$. -/
theorem errata_theorem2_3_nonautonomous_nonuniqueness :
    ∃ (f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x y : ℝ → EuclideanSpace ℝ (Fin 2)),
      (∀ z, Continuous (fun t ↦ f t z)) ∧
      (∀ t, ContDiff ℝ ⊤ (f t)) ∧
      (∀ t ≥ 0, ∀ z, ‖f t z‖ ≤ 1 + 1 * ‖z‖) ∧
      IsIncommensurateVolterraSolution (fun _ ↦ 1) f 0 x ∧
      IsIncommensurateVolterraSolution (fun _ ↦ 1) f 0 y ∧
      y 1 ≠ x 1 := by
  let a : ℝ → ℝ := fun t ↦ t ^ 2 / (1 + t ^ 2)
  let a' : ℝ → ℝ := fun t ↦ 2 * t / (1 + t ^ 2) ^ 2
  let g : ℝ → ℝ → ℝ :=
    fun t u ↦ if t ≤ 0 then 0 else a' t * (2 * a t * u / (a t ^ 2 + u ^ 2))
  let f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun t z ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then g t (z 0) else 0
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let y : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ if t ≤ 0 then 0 else WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then a t else 0
  have ha_pos : ∀ {t : ℝ}, 0 < t → 0 < a t :=
    fun ht ↦ div_pos (sq_pos_of_pos ht) (by positivity)
  have hfrac_le : ∀ {r u : ℝ}, 0 < r → |2 * r * u / (r ^ 2 + u ^ 2)| ≤ 1 := fun {r u} hr ↦ by
    have hden : 0 < r ^ 2 + u ^ 2 := by positivity
    rw [abs_div, abs_of_pos hden, div_le_one hden]
    have hsq : 0 ≤ (r - |u|) ^ 2 := sq_nonneg _
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hr]
    nlinarith [sq_abs u]
  have ha'_le : ∀ {t : ℝ}, 0 ≤ t → 0 ≤ a' t ∧ a' t ≤ 1 := fun {t} ht ↦
    ⟨div_nonneg (by positivity) (by positivity),
      (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg (t - 1), sq_nonneg t])⟩
  have hg_abs_le : ∀ t u, |g t u| ≤ if t ≤ 0 then 0 else a' t := fun t u ↦ by
    dsimp only [g]; split_ifs with ht
    · simp
    · push Not at ht
      rw [abs_mul, abs_of_nonneg (ha'_le ht.le).1]
      exact mul_le_of_le_one_right (ha'_le ht.le).1 (hfrac_le (ha_pos ht))
  have hf_cont_t : ∀ z, Continuous (fun t ↦ f t z) := fun z ↦ by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · change Continuous (fun t ↦ g t (z 0))
      rw [continuous_iff_continuousAt]; intro t
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · exact (continuousAt_const (y := (0 : ℝ))).congr
          ((eventually_le_nhds ht).mono fun s hs ↦ by simp [g, hs])
      · rw [Metric.continuousAt_iff]; intro ε hε
        refine ⟨ε / 2, half_pos hε, fun s hs ↦ ?_⟩
        rw [Real.dist_eq, sub_zero] at hs
        rw [Real.dist_eq]
        have hg0 : g 0 (z 0) = 0 := by simp [g]
        rw [hg0, sub_zero]
        by_cases hs0 : s ≤ 0
        · simp [g, hs0, hε]
        · push Not at hs0
          have h1 : |g s (z 0)| ≤ a' s := by simpa [hs0.not_ge] using hg_abs_le s (z 0)
          have hden1 : (1 : ℝ) ≤ (1 + s ^ 2) ^ 2 := by nlinarith [sq_nonneg s]
          have h2 : a' s ≤ 2 * s :=
            div_le_of_le_mul₀ (by positivity) (by positivity) (by nlinarith)
          rw [abs_of_pos hs0] at hs; linarith
      · have hcont_pos :
            ContinuousAt (fun s ↦ a' s * (2 * a s * z 0 / (a s ^ 2 + (z 0) ^ 2))) t := by
          have ha_c : ContinuousAt a t := by
            dsimp only [a]; fun_prop (disch := positivity)
          have ha'_c : ContinuousAt a' t := by
            dsimp only [a']; fun_prop (disch := positivity)
          exact ha'_c.mul (((continuousAt_const.mul ha_c).mul continuousAt_const).div
            ((ha_c.pow 2).add continuousAt_const) (by have := ha_pos ht; positivity))
        exact hcont_pos.congr ((eventually_gt_nhds ht).mono fun s hs ↦ by simp [g, hs.not_ge])
    · simpa [f] using continuous_const
  have hf_smooth_x : ∀ t, ContDiff ℝ ⊤ (f t) := fun t ↦ by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
    fin_cases i
    · change ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin 2) ↦ g t (z 0))
      have h0 : ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) :=
        ContinuousLinearMap.contDiff
          (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      dsimp only [g]; split_ifs with ht
      · exact contDiff_const
      · push Not at ht
        have hpos : ∀ z : EuclideanSpace ℝ (Fin 2), a t ^ 2 + (z 0) ^ 2 ≠ 0 :=
          fun z ↦ (by have := ha_pos ht; positivity : 0 < a t ^ 2 + (z 0) ^ 2).ne'
        exact contDiff_const.mul ((contDiff_const.mul h0).div (contDiff_const.add (h0.pow 2)) hpos)
    · simpa [f] using contDiff_const
  have hf_growth : ∀ t ≥ 0, ∀ z, ‖f t z‖ ≤ 1 + 1 * ‖z‖ := fun t ht z ↦ by
    have hnorm : ‖f t z‖ = |g t (z 0)| := by
      have hsq : ‖f t z‖ ^ 2 = |g t (z 0)| ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, sq_abs]; simp [f]
      exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq
    rw [hnorm]; have h1 := hg_abs_le t (z 0)
    have h2 : (if t ≤ 0 then 0 else a' t) ≤ 1 := by split_ifs <;> linarith [(ha'_le ht).2]
    linarith [norm_nonneg z]
  have hx_sol : IsIncommensurateVolterraSolution (fun _ ↦ 1) f 0 x := by
    refine ⟨continuousOn_const, fun _ _ ↦ rfl, fun t ht ↦ ?_⟩
    ext i; rw [incommensurateVolterraOp_apply_one f 0 x ht rfl]
    fin_cases i <;> simp [x, f, g]
  have hy_cont : ContinuousOn y (Ici 0) := by
    have ha_cont : Continuous a :=
      (continuous_pow 2).div (continuous_const.add (continuous_pow 2)) (fun s ↦ by positivity)
    have hcont_all :
        Continuous (fun t ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then a t else 0) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ by
        fin_cases i
        · simpa using ha_cont
        · simpa using (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ)))
    refine hcont_all.continuousOn.congr fun t (ht : 0 ≤ t) ↦ ?_
    dsimp only [y]; split_ifs with ht0
    · have : t = 0 := le_antisymm ht0 ht; subst this; ext i; fin_cases i <;> simp [a]
    · rfl
  have ha_deriv : ∀ t : ℝ, HasDerivAt a (a' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by simpa using h1.const_add 1
    convert h1.div h2 (by positivity) using 1; dsimp only [a']; ring
  have hy_sol : IsIncommensurateVolterraSolution (fun _ ↦ 1) f 0 y := by
    refine ⟨hy_cont, fun t ht ↦ by simp [y, ht], fun t ht ↦ ?_⟩
    ext i; rw [incommensurateVolterraOp_apply_one f 0 y ht rfl]
    fin_cases i
    · change y t 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 + ∫ s in (0 : ℝ)..t, f s (y s) 0
      have hcongr : ∀ s ∈ uIcc (0 : ℝ) t, f s (y s) 0 = a' s := fun s hs ↦ by
        rw [uIcc_of_le ht] at hs
        rcases hs.1.eq_or_lt with rfl | hs_pos
        · simp [f, g, a']
        · have hat : 0 < a s := ha_pos hs_pos
          simp only [f, g, y, hs_pos.not_ge, ↓reduceIte]
          have : 2 * a s * a s / (a s ^ 2 + a s ^ 2) = 1 := by field_simp [hat.ne']; ring
          rw [this, mul_one]
      have ha'_cont : Continuous a' :=
        (continuous_const.mul continuous_id).div
          ((continuous_const.add (continuous_pow 2)).pow 2) (fun s ↦ by positivity)
      have ha'_int : IntervalIntegrable a' volume 0 t := ha'_cont.intervalIntegrable 0 t
      rw [intervalIntegral.integral_congr hcongr,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ ha_deriv s) ha'_int]
      dsimp only [y]; split_ifs with ht0
      · have : t = 0 := le_antisymm ht0 ht; subst this; simp [a]
      · simp [a]
    · change y t 1 = (0 : EuclideanSpace ℝ (Fin 2)) 1 + ∫ s in (0 : ℝ)..t, f s (y s) 1
      have hf1 : ∀ s, f s (y s) 1 = 0 := fun s ↦ by simp [f]
      have hy1 : y t 1 = 0 := by dsimp only [y]; split_ifs <;> simp
      simp [hf1, hy1]
  have hy_ne : y 1 ≠ x 1 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [y, x, a] at h0
  exact ⟨f, x, y, hf_cont_t, hf_smooth_x, hf_growth, hx_sol, hy_sol, hy_ne⟩

end VolterraAndExistence

end Papers.arxiv_2501_03428
