module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Franco, J. J. L. Velázquez, "The
   adaptation property in non-equilibrium chemical systems", arXiv:2502.17375 (v1),
   https://arxiv.org/abs/2502.17375. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.OmegaLimitCompact
public import Papers.arxiv_2502_17375.Defs
public import Papers.arxiv_2502_17375.DetailedBalance

import PaperLib.Analysis.ODE.BarbalatSplit
import PaperLib.Analysis.ODE.GlobalRay
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Signalling System Well-Posedness, Relative Entropy Bounds, and Convergence

Formalizes Section 2.3 and Proposition 2.6 of Franco and
Velázquez (`arXiv:2502.17375v1`): signal bounds and explicit smooth witnesses under Assumption 2.5,
conservation laws with external flux, uniqueness and positivity of signalling trajectories, the
relative-entropy Lyapunov functional, $L^2$ flux integrability, global well-posedness on
$[0, \infty)$, convergence to $e^{-E}$, and counterexamples to literal Proposition 2.6.

## Main declarations

- `IsSignal.bounds`, `exampleSignal`, `exampleAdmissibleSignal`: signal bounds and witnesses.
- `KineticSystem.signalling_conservation_integral`, `KineticSystem.signalling_solution_unique`,
  `KineticSystem.signalling_solution_pos_of_pos_init`, `KineticSystem.signalling_bounded`,
  `KineticSystem.signalling_flux_sq_integrable`, `KineticSystem.exists_unique_signallingSolution`:
  conservation, uniqueness, positivity, uniform bounds, $L^2$ flux decay, and well-posedness.
- `KineticSystem.prop_signalling_convergence`,
  `KineticSystem.prop_signalling_convergence_of_noBoundaryEquilibria`: Proposition 2.6 & corollary.
- `erratum_prop_property1_no_signal_conservation`, `erratum_prop_property1_boundary_init`:
  counterexamples to literal Proposition 2.6 (`main.tex` lines 461--523).

## Source correspondence

- `main.tex` (`arXiv:2502.17375v1`):
  - Section 2.3 & Prop. `\label{prop:property 1 adaptation}` (lines 436--523).
-/

public section
open Filter Finset MeasureTheory Set
open scoped Topology Matrix NNReal

namespace Papers.arxiv_2502_17375

private lemma hasDerivAt_exp_const_mul (c t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t := by
  have h1 : HasDerivAt (fun s ↦ c * s) c t := by simpa using (hasDerivAt_id t).const_mul c
  convert! h1.exp using 1; ring
private lemma tendsto_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ Real.exp (-c * t)) atTop (𝓝 0) :=
  (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hc))).congr
    fun _ ↦ by simp only [Function.comp_apply, id_eq]; ring_nf
private lemma continuous_dotProduct {N : ℕ} (w : Fin N → ℝ) :
    Continuous (fun z : Fin N → ℝ ↦ w ⬝ᵥ z) := by
  change Continuous fun z : Fin N → ℝ ↦ ∑ i : Fin N, w i * z i; fun_prop

/-! ## Signal Regularity, Uniform Bounds, and Explicit Constructions -/

/-- A signal `IsSignal f` is continuously differentiable on $[0, \infty)$. -/
theorem IsSignal.contDiffOn {f : ℝ → ℝ} (hf : IsSignal f) : ContDiffOn ℝ 1 f (Set.Ici 0) :=
  ((isSignal_def f).mp hf).1
/-- A signal `IsSignal f` is strictly positive on $[0, \infty)$. -/
theorem IsSignal.pos {f : ℝ → ℝ} (hf : IsSignal f) {t : ℝ} (ht : 0 ≤ t) : 0 < f t :=
  ((isSignal_def f).mp hf).2.1 t ht
/-- A signal `IsSignal f` is continuous on $[0, \infty)$. -/
theorem IsSignal.continuousOn {f : ℝ → ℝ} (hf : IsSignal f) : ContinuousOn f (Set.Ici 0) :=
  hf.contDiffOn.continuousOn
/-- A signal `IsSignal f` has continuous derivative within $[0, \infty)$. -/
theorem IsSignal.continuousOn_derivWithin {f : ℝ → ℝ} (hf : IsSignal f) :
    ContinuousOn (derivWithin f (Set.Ici 0)) (Set.Ici 0) :=
  hf.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
/-- A signal `IsSignal f` is differentiable within $[0, \infty)$ at every $t \ge 0$. -/
theorem IsSignal.hasDerivWithinAt {f : ℝ → ℝ} (hf : IsSignal f) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt f (derivWithin f (Set.Ici 0) t) (Set.Ici 0) t :=
  (hf.contDiffOn.differentiableOn one_ne_zero t ht).hasDerivWithinAt
/-- Quantitative bounds and derivative decay from $|\frac{d}{dt}\log f(t)| < e^{-r t}$. -/
theorem IsSignal.bounds_of_rate {f : ℝ → ℝ} (hf : IsSignal f) {r : ℝ} (hr : 0 < r)
    (hlog : ∀ t ≥ 0, |derivWithin f (Set.Ici 0) t / f t| < Real.exp (-r * t)) {t : ℝ} (ht : 0 ≤ t) :
    f 0 * Real.exp (-1 / r) ≤ f t ∧ f t ≤ f 0 * Real.exp (1 / r) ∧
      |derivWithin f (Set.Ici 0) t| ≤ f 0 * Real.exp (1 / r) * Real.exp (-r * t) := by
  have hlog_c := hf.continuousOn.log fun _ hs ↦ (hf.pos hs).ne'
  have hexp_d : ∀ s : ℝ, HasDerivAt (fun τ ↦ Real.exp (-r * τ) / r) (-Real.exp (-r * s)) s :=
    fun s ↦ by convert! (hasDerivAt_exp_const_mul (-r) s).div_const r using 1; field_simp [hr.ne']
  have hgPos : AntitoneOn (fun s ↦ Real.log (f s) + Real.exp (-r * s) / r) (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) (hlog_c.add (by fun_prop))
      (f' := fun s ↦ derivWithin f (Set.Ici 0) s / f s - Real.exp (-r * s))
      (fun s hs ↦ by rw [interior_Ici] at hs ⊢; exact (((hf.hasDerivWithinAt hs.le).log
        (hf.pos hs.le).ne').mono Ioi_subset_Ici_self).fun_add ((hexp_d s).hasDerivWithinAt))
      (fun s hs ↦ by rw [interior_Ici] at hs; linarith [(abs_lt.mp (hlog s hs.le)).2])
  have hgNeg : MonotoneOn (fun s ↦ Real.log (f s) - Real.exp (-r * s) / r) (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (hlog_c.sub (by fun_prop))
      (f' := fun s ↦ derivWithin f (Set.Ici 0) s / f s + Real.exp (-r * s)) (fun s hs ↦ by
        rw [interior_Ici] at hs ⊢; convert! (((hf.hasDerivWithinAt hs.le).log
          (hf.pos hs.le).ne').mono Ioi_subset_Ici_self).fun_sub ((hexp_d s).hasDerivWithinAt)
          using 1; ring)
      (fun s hs ↦ by rw [interior_Ici] at hs; linarith [(abs_lt.mp (hlog s hs.le)).1])
  have hf0 := hf.pos le_rfl; have hft := hf.pos ht
  have hexp_pos : 0 < Real.exp (-r * t) / r := div_pos (Real.exp_pos _) hr
  have hle := hgPos (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  have hge := hgNeg (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  simp only [mul_zero, Real.exp_zero] at hle hge
  have hupp : f t ≤ f 0 * Real.exp (1 / r) := by
    rw [← Real.exp_log hft, ← Real.exp_log hf0, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hlow : f 0 * Real.exp (-1 / r) ≤ f t := by
    rw [← Real.exp_log hft, ← Real.exp_log hf0, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
  have h1 : |derivWithin f (Set.Ici 0) t| ≤ Real.exp (-r * t) * f t :=
    (div_le_iff₀ hft).mp (by rw [← abs_of_pos hft, ← abs_div]; exact (hlog t ht).le)
  exact ⟨hlow, hupp, by nlinarith [Real.exp_pos (-r * t)]⟩
/-- Any `IsSignal f` is bounded above and away from zero, with exponentially decaying $|f'|$. -/
theorem IsSignal.bounds {f : ℝ → ℝ} (hf : IsSignal f) :
    ∃ r > 0, ∀ t ≥ 0, f 0 * Real.exp (-1 / r) ≤ f t ∧ f t ≤ f 0 * Real.exp (1 / r) ∧
      |derivWithin f (Set.Ici 0) t| ≤ f 0 * Real.exp (1 / r) * Real.exp (-r * t) :=
  let ⟨_, _, ⟨r, hr, hlog⟩, _⟩ := (isSignal_def f).mp hf
  ⟨r, hr, fun _ ht ↦ hf.bounds_of_rate hr hlog ht⟩
/-- Explicit smooth signal connecting any $a > 0$ at $t = 0$ to any $b > 0$ as $t \to \infty$. -/
noncomputable def exampleSignal (a b : ℝ) (t : ℝ) : ℝ :=
  a * Real.exp (Real.log (b / a) * (1 - Real.exp (-t / (2 * (|Real.log (b / a)| + 1)))))
theorem exampleSignal_def (a b t : ℝ) : exampleSignal a b t = a * Real.exp (Real.log (b / a) *
    (1 - Real.exp (-t / (2 * (|Real.log (b / a)| + 1))))) := by rfl
@[simp] theorem exampleSignal_zero (a b : ℝ) : exampleSignal a b 0 = a := by simp [exampleSignal]
/-- The witness `exampleSignal a b` converges to `b` as $t \to \infty$. -/
theorem tendsto_exampleSignal_atTop {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (exampleSignal a b) atTop (𝓝 b) := by
  let D : ℝ := 2 * (|Real.log (b / a)| + 1)
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-t / D)) atTop (𝓝 0) :=
    (tendsto_exp_neg_mul_atTop (inv_pos.mpr (by positivity : 0 < D))).congr fun _ ↦ by congr 1; ring
  have hinner := ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).const_mul (Real.log (b / a))
  rw [sub_zero, mul_one] at hinner
  have hfull := ((Real.continuous_exp.tendsto _).comp hinner).const_mul a
  rwa [Real.exp_log (div_pos hb ha), mul_div_cancel₀ _ ha.ne'] at hfull
/-- For any $a, b > 0$, `exampleSignal a b` satisfies `IsSignal`. -/
theorem isSignal_exampleSignal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsSignal (exampleSignal a b) := by
  rw [isSignal_def]; let L : ℝ := Real.log (b / a); let D : ℝ := 2 * (|L| + 1); let r : ℝ := 1 / D
  have hD : 0 < D := by positivity
  have hr : 0 < r := div_pos one_pos hD
  have hsmooth : ContDiff ℝ (⊤ : WithTop ℕ∞) (exampleSignal a b) := by
    unfold exampleSignal; fun_prop
  refine ⟨(hsmooth.of_le le_top).contDiffOn, fun _ _ ↦ mul_pos ha (Real.exp_pos _),
    ⟨r, hr, fun t ht ↦ ?_⟩, ⟨b, hb, tendsto_exampleSignal_atTop ha hb⟩⟩
  have hf_deriv : HasDerivAt (exampleSignal a b)
      (exampleSignal a b t * (L * (r * Real.exp (-r * t)))) t := by
    have h0 : HasDerivAt (fun s ↦ -s / D) (-1 / D) t := by
      simpa using (hasDerivAt_id t).neg.div_const D
    have hd := (((hasDerivAt_const t (1 : ℝ)).fun_sub h0.exp).const_mul L).exp.const_mul a
    rw [show exampleSignal a b = fun s ↦ a * Real.exp (L * (1 - Real.exp (-s / D))) from rfl]
    convert! hd using 1; rw [show -r * t = -t / D by dsimp [r]; ring]; ring
  have hpos : 0 < exampleSignal a b t := mul_pos ha (Real.exp_pos _)
  rw [hf_deriv.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht),
    mul_div_cancel_left₀ _ hpos.ne', abs_mul, abs_mul, abs_of_pos hr, abs_of_pos (Real.exp_pos _)]
  have hLr : |L| * r < 1 := by
    simp only [r, D]; rw [mul_one_div, div_lt_one hD]; linarith [abs_nonneg L]
  nlinarith [Real.exp_pos (-r * t)]
/-- Any admissible signal (`IsAdmissibleSignal f`) necessarily satisfies $1 < f(0)$. -/
theorem IsAdmissibleSignal.one_lt_apply_zero {f : ℝ → ℝ} (hf : IsAdmissibleSignal f) : 1 < f 0 := by
  obtain ⟨hsig, hslope⟩ := (isAdmissibleSignal_def f).mp hf
  obtain ⟨_, _, ⟨r, _, hlog⟩, _⟩ := (isSignal_def f).mp hsig
  have hlim : Tendsto (fun t ↦ (f t - f 0) / t) (𝓝[>] 0) (𝓝 (derivWithin f (Set.Ici 0) 0)) :=
    ((hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Set.Ioi 0)).mp
      ((hsig.hasDerivWithinAt le_rfl).mono Ioi_subset_Ici_self)).congr fun _ ↦ by
      simp [slope_def_field]
  have hlt0 := hlog 0 le_rfl; have hf0 := hsig.pos le_rfl
  rwa [tendsto_nhds_unique hlim hslope, mul_zero, Real.exp_zero, abs_div, abs_one,
    abs_of_pos hf0, div_lt_one hf0] at hlt0
/-- Explicit smooth admissible signal connecting any $a > 1$ to any $b > 0$ with $f'(0^+) = 1$. -/
noncomputable def exampleAdmissibleSignal (a b : ℝ) (t : ℝ) : ℝ :=
  let c := min (1 / 2) ((1 - 1 / a) / (4 * (|Real.log (b / a) - 1 / a| + 1)))
  a * Real.exp ((1 - Real.exp (-t)) / a + (Real.log (b / a) - 1 / a) * (1 - Real.exp (-c * t)) ^ 2)
theorem exampleAdmissibleSignal_def (a b t : ℝ) : exampleAdmissibleSignal a b t =
    let c := min (1 / 2) ((1 - 1 / a) / (4 * (|Real.log (b / a) - 1 / a| + 1)))
    a * Real.exp ((1 - Real.exp (-t)) / a +
      (Real.log (b / a) - 1 / a) * (1 - Real.exp (-c * t)) ^ 2) := by rfl
@[simp] theorem exampleAdmissibleSignal_zero (a b : ℝ) : exampleAdmissibleSignal a b 0 = a := by
  simp [exampleAdmissibleSignal]
/-- The witness `exampleAdmissibleSignal a b` converges to `b` as $t \to \infty$. -/
theorem tendsto_exampleAdmissibleSignal_atTop {a b : ℝ} (ha : 1 < a) (hb : 0 < b) :
    Tendsto (exampleAdmissibleSignal a b) atTop (𝓝 b) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  let c : ℝ := min (1 / 2) ((1 - 1 / a) / (4 * (|Real.log (b / a) - 1 / a| + 1)))
  have h1a : 0 < 1 - 1 / a := sub_pos.mpr ((div_lt_one ha0).mpr ha)
  have hexp1 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hexpc := tendsto_exp_neg_mul_atTop (c := c) (lt_min (by norm_num) (by positivity))
  have hA := ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp1).div_const a
  have hB := (((tendsto_const_nhds (x := (1 : ℝ))).sub hexpc).pow 2).const_mul
    (Real.log (b / a) - 1 / a)
  have hinner : Tendsto (fun t ↦ (1 - Real.exp (-t)) / a +
      (Real.log (b / a) - 1 / a) * (1 - Real.exp (-c * t)) ^ 2) atTop (𝓝 (Real.log (b / a))) := by
    convert hA.add hB using 2; ring
  have hfull := ((Real.continuous_exp.tendsto _).comp hinner).const_mul a
  rwa [Real.exp_log (div_pos hb ha0), mul_div_cancel₀ _ ha0.ne'] at hfull
/-- For any $a > 1$ and $b > 0$, `exampleAdmissibleSignal a b` satisfies `IsAdmissibleSignal`. -/
theorem isAdmissibleSignal_exampleAdmissibleSignal {a b : ℝ} (ha : 1 < a) (hb : 0 < b) :
    IsAdmissibleSignal (exampleAdmissibleSignal a b) := by
  rw [isAdmissibleSignal_def]; have ha0 : 0 < a := zero_lt_one.trans ha
  have h1a : 0 < 1 - 1 / a := sub_pos.mpr ((div_lt_one ha0).mpr ha)
  let δ : ℝ := Real.log (b / a) - 1 / a; let c : ℝ := min (1 / 2) ((1 - 1 / a) / (4 * (|δ| + 1)))
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  have hc1 : c ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hsmooth : ContDiff ℝ (⊤ : WithTop ℕ∞) (exampleAdmissibleSignal a b) := by
    unfold exampleAdmissibleSignal; fun_prop
  have hf_deriv : ∀ t : ℝ, HasDerivAt (exampleAdmissibleSignal a b) (exampleAdmissibleSignal a b t *
      (Real.exp (-t) / a + 2 * δ * c * Real.exp (-c * t) * (1 - Real.exp (-c * t)))) t := fun t ↦ by
    have h1 := ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t).neg.exp).div_const a
    have h2 := ((hasDerivAt_const t (1 : ℝ)).fun_sub
      (hasDerivAt_exp_const_mul (-c) t)).pow 2 |>.const_mul δ
    have heq : exampleAdmissibleSignal a b = fun s ↦
        a * Real.exp ((1 - Real.exp (-s)) / a + δ * (1 - Real.exp (-c * s)) ^ 2) := rfl
    rw [heq]; convert! (h1.fun_add h2).exp.const_mul a using 1; simp; ring
  refine ⟨(isSignal_def _).mpr ⟨(hsmooth.of_le le_top).contDiffOn,
    fun _ _ ↦ mul_pos ha0 (Real.exp_pos _), ⟨c, hc, fun t ht ↦ ?_⟩,
    ⟨b, hb, tendsto_exampleAdmissibleSignal_atTop ha hb⟩⟩, ?_⟩
  · have hpos : 0 < exampleAdmissibleSignal a b t := mul_pos ha0 (Real.exp_pos _)
    rw [(hf_deriv t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht),
      mul_div_cancel_left₀ _ hpos.ne']
    have hexp_le : Real.exp (-t) ≤ Real.exp (-c * t) := Real.exp_le_exp.mpr (by nlinarith)
    have habs_sub : |1 - Real.exp (-c * t)| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))]
      linarith [Real.exp_pos (-c * t)]
    have hcoeff : 1 / a + 2 * |δ| * c < 1 := by
      have hfrac : 2 * |δ| / (4 * (|δ| + 1)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [abs_nonneg δ]
      have hprod : 2 * |δ| * c ≤ (1 - 1 / a) * (1 / 2) :=
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans (by
          rw [show 2 * |δ| * ((1 - 1 / a) / (4 * (|δ| + 1))) =
            (1 - 1 / a) * (2 * |δ| / (4 * (|δ| + 1))) by ring]
          exact mul_le_mul_of_nonneg_left hfrac h1a.le)
      linarith
    calc |Real.exp (-t) / a + 2 * δ * c * Real.exp (-c * t) * (1 - Real.exp (-c * t))|
        ≤ Real.exp (-t) / a + 2 * |δ| * c * Real.exp (-c * t) * |1 - Real.exp (-c * t)| :=
          (abs_add_le _ _).trans_eq (by
            rw [abs_of_pos (div_pos (Real.exp_pos _) ha0), abs_mul, abs_mul, abs_mul, abs_mul,
              abs_of_pos two_pos, abs_of_pos hc, abs_of_pos (Real.exp_pos _)])
      _ ≤ Real.exp (-c * t) / a + 2 * |δ| * c * Real.exp (-c * t) * 1 := by gcongr
      _ = (1 / a + 2 * |δ| * c) * Real.exp (-c * t) := by ring
      _ < Real.exp (-c * t) := by nlinarith [Real.exp_pos (-c * t)]
  · have hd0 : HasDerivWithinAt (exampleAdmissibleSignal a b) 1 (Set.Ioi 0) 0 := by
      convert! (hf_deriv 0).hasDerivWithinAt (s := Set.Ioi 0) using 1
      rw [exampleAdmissibleSignal_zero]; simp only [neg_zero, mul_zero, Real.exp_zero, sub_self,
        add_zero]; exact (mul_div_cancel₀ 1 ha0.ne').symm
    exact ((hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Set.Ioi 0)).mp hd0).congr
      fun _ ↦ by simp [slope_def_field]

/-! ## Elementary Scalar Helpers -/

private lemma finset_prod_pow_le {ι : Type*} {s : Finset ι} {f : ι → ℝ} {B : ℝ}
    (e : ι → ℕ) (hf : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ B) :
    ∏ i ∈ s, f i ^ e i ≤ ∏ i ∈ s, B ^ e i :=
  Finset.prod_le_prod₀ (fun i hi ↦ pow_nonneg (hf i hi) _)
    fun i hi ↦ pow_le_pow_left₀ (hf i hi) (hle i hi) _
private lemma continuousOn_finset_sum_real {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ}
    {A : Set ℝ} (h : ∀ i ∈ s, ContinuousOn (f i) A) : ContinuousOn (fun t ↦ ∑ i ∈ s, f i t) A := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuousOn_const
  | cons a s ha ih =>
    rw [funext fun t ↦ Finset.sum_cons ha]
    exact (h a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ h i (Finset.mem_cons_of_mem hi))
private theorem hasDerivAt_sq_min_zero_local (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (min s 0) ^ 2) (2 * min r 0) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [min_eq_left hr.le]; exact (by convert hasDerivAt_pow 2 r using 1; ring :
      HasDerivAt (fun s ↦ s ^ 2) (2 * r) r).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds hr] with s hs; simp [min_eq_left hs.le])
  · rw [min_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ |h|) ?_ (by
      simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [zero_add, min_self, sq, mul_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv,
      Real.norm_eq_abs]
    have hmin : |min h 0| ≤ |h| := by rcases le_total h 0 with h | h <;> simp [h]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hmin hmin (abs_nonneg _) (abs_nonneg _))
      (inv_nonneg.mpr (abs_nonneg h))).trans_eq
      (by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul])
  · rw [min_eq_right hr.le, mul_zero]; exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hr] with s hs; simp [min_eq_right hs.le])
private lemma le_mul_log_sub_one_add_exp_one {u : ℝ} (hu : 0 < u) :
    u ≤ u * (Real.log u - 1) + Real.exp 1 := by
  have h1 := Real.add_one_le_exp (1 - Real.log u); rw [Real.exp_sub, Real.exp_log hu] at h1
  nlinarith [(le_div_iff₀ hu).mp h1]
private lemma two_mul_sq_div_add_le_sub_mul_log_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 * (a - b) ^ 2 / (a + b) ≤ (a - b) * Real.log (a / b) := by
  have hlog1 : ∀ {x : ℝ}, 1 ≤ x → 2 * (x - 1) / (x + 1) ≤ Real.log x := fun {x} hx ↦ by
    let φ : ℝ → ℝ := fun y ↦ Real.log y - 2 + 4 * (y + 1)⁻¹
    have hcont : ContinuousOn φ (Set.Ici 1) := by
      have h1 : ∀ y ∈ Set.Ici (1 : ℝ), y ≠ 0 := fun y hy ↦ by linarith [Set.mem_Ici.mp hy]
      have h2 : ∀ y ∈ Set.Ici (1 : ℝ), y + 1 ≠ 0 := fun y hy ↦ by linarith [Set.mem_Ici.mp hy]
      fun_prop (disch := assumption)
    have hmono : MonotoneOn φ (Set.Ici 1) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
      hcont (f' := fun y ↦ y⁻¹ - 4 * (1 / (y + 1) ^ 2)) (fun y hy ↦ by
        rw [interior_Ici] at hy ⊢; have hy' : 1 < y := Set.mem_Ioi.mp hy
        have hd2 := (((hasDerivAt_id y).add_const (1 : ℝ)).inv (by dsimp; linarith)).const_mul 4
        convert! (((Real.hasDerivAt_log (by linarith)).sub_const 2).fun_add hd2).hasDerivWithinAt
          (s := Set.Ioi 1) using 1; dsimp; ring) (fun y hy ↦ by
        rw [interior_Ici] at hy; have hy0 : 0 < y := by linarith [Set.mem_Ioi.mp hy]
        rw [show y⁻¹ - 4 * (1 / (y + 1) ^ 2) = (y - 1) ^ 2 / (y * (y + 1) ^ 2) by field_simp; ring]
        positivity)
    have hle := hmono (le_rfl : (1 : ℝ) ∈ Set.Ici 1) hx hx
    have hφ1 : φ 1 = 0 := by simp [φ]; norm_num
    have hrew : 2 - 4 * (x + 1)⁻¹ = 2 * (x - 1) / (x + 1) := by
      field_simp [(by linarith : x + 1 ≠ 0)]; ring
    rw [hφ1] at hle; dsimp [φ] at hle; linarith
  have hge : ∀ {u v : ℝ}, 0 < u → 0 < v → v ≤ u →
      2 * (u - v) ^ 2 / (u + v) ≤ (u - v) * Real.log (u / v) := fun {u v} hu hv hvu ↦ by
    have h := hlog1 ((one_le_div hv).mpr hvu)
    rw [show 2 * (u / v - 1) / (u / v + 1) = 2 * (u - v) / (u + v) by
      field_simp [hv.ne', (add_pos hu hv).ne']] at h
    rw [show 2 * (u - v) ^ 2 / (u + v) = (u - v) * (2 * (u - v) / (u + v)) by ring]
    exact mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hvu)
  rcases le_total b a with hba | hab
  · exact hge ha hb hba
  · rw [show 2 * (a - b) ^ 2 / (a + b) = 2 * (b - a) ^ 2 / (b + a) by ring,
      show (a - b) * Real.log (a / b) = (b - a) * Real.log (b / a) by
        rw [Real.log_div ha.ne' hb.ne', Real.log_div hb.ne' ha.ne']; ring]; exact hge hb ha hab
private lemma dissipation_term_nonpos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a - b) * Real.log (b / a) ≤ 0 := by
  have hsq := two_mul_sq_div_add_le_sub_mul_log_div ha hb
  have hnn : 0 ≤ 2 * (a - b) ^ 2 / (a + b) := by positivity
  rw [show (a - b) * Real.log (b / a) = -((a - b) * Real.log (a / b)) by
    rw [Real.log_div ha.ne' hb.ne', Real.log_div hb.ne' ha.ne']; ring]; linarith
private lemma hasDerivWithinAt_coord_entropy {g E : ℝ → ℝ} {g' E' t : ℝ} {s : Set ℝ}
    (hg_pos : 0 < g t) (hg : HasDerivWithinAt g g' s t) (hE : HasDerivWithinAt E E' s t) :
    HasDerivWithinAt (fun τ ↦ g τ * (Real.log (g τ / Real.exp (-E τ)) - 1))
      (g' * Real.log (g t * Real.exp (E t)) + g t * E') s t := by
  have hu := hg.fun_mul hE.exp; have hu_pos := mul_pos hg_pos (Real.exp_pos (E t))
  rw [show (fun τ ↦ g τ * (Real.log (g τ / Real.exp (-E τ)) - 1)) =
    fun τ ↦ g τ * (Real.log (g τ * Real.exp (E τ)) - 1) from
      funext fun _ ↦ by rw [Real.exp_neg, div_inv_eq_mul]]
  convert! hg.fun_mul ((hu.log hu_pos.ne').sub_const 1) using 1
  field_simp [hg_pos.ne', (Real.exp_pos (E t)).ne']; ring
private lemma clampCoord_abs_le {B : ℝ} (hB : 0 ≤ B) (x : ℝ) : |max (-B) (min B x)| ≤ B :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
private lemma clampCoord_eq_of_abs_le {B x : ℝ} (hx : |x| ≤ B) : max (-B) (min B x) = x :=
  (abs_le.mp hx).elim fun h1 h2 ↦ by rw [min_eq_right h2, max_eq_right h1]
private lemma clampCoord_sub_abs_le (B x y : ℝ) :
    |max (-B) (min B x) - max (-B) (min B y)| ≤ |x - y| := by
  have hmin : ∀ c u v : ℝ, |min c u - min c v| ≤ |u - v| := fun c u v ↦ by
    rcases le_total c u with hu | hu <;> rcases le_total c v with hv | hv
    · simp [min_eq_left hu, min_eq_left hv]
    · rw [min_eq_left hu, min_eq_right hv, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_right hu, min_eq_left hv, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]; linarith
    · simp [min_eq_right hu, min_eq_right hv]
  have h := hmin (-(-B)) (-min B x) (-min B y)
  rw [min_neg_neg, min_neg_neg, show -max (-B) (min B x) - -max (-B) (min B y) =
    -(max (-B) (min B x) - max (-B) (min B y)) by ring, abs_neg,
    show -min B x - -min B y = -(min B x - min B y) by ring, abs_neg] at h
  exact h.trans (hmin B x y)

/-! ## Signalling ODE Conservation, Uniqueness, and Positivity -/

namespace KineticSystem
section NoNeZero
variable {N : ℕ} (S : KineticSystem N)
private lemma continuous_reactionFlux (R : Fin N → ℤ) : Continuous (S.reactionFlux R) := by
  rw [funext (S.reactionFlux_def R), funext (reactantMonomial_def R),
    funext (productMonomial_def R)]; fun_prop
/-- Relative entropy dissipation $\mathcal{D}_r(E, n)$ along reduced reactions. -/
noncomputable def relDissipation (E n : Fin N → ℝ) : ℝ :=
  let u : Fin N → ℝ := fun i ↦ n i * Real.exp (E i)
  ∑ R ∈ S.reducedReactions, S.rate R * energyWeight R E * ((reactantMonomial R u -
    productMonomial R u) * Real.log (productMonomial R u / reactantMonomial R u))
theorem relDissipation_def (E n : Fin N → ℝ) : S.relDissipation E n =
    let u : Fin N → ℝ := fun i ↦ n i * Real.exp (E i)
    ∑ R ∈ S.reducedReactions, S.rate R * energyWeight R E * ((reactantMonomial R u -
      productMonomial R u) * Real.log (productMonomial R u / reactantMonomial R u)) := by rfl
/-- Relative entropy dissipation $\mathcal{D}_r(E, n)$ is nonpositive for $n > 0$. -/
theorem relDissipation_nonpos {E n : Fin N → ℝ} (hn : ∀ i, 0 < n i) : S.relDissipation E n ≤ 0 := by
  rw [S.relDissipation_def]; have hu := fun i ↦ mul_pos (hn i) (Real.exp_pos (E i))
  exact Finset.sum_nonpos fun R hR ↦ mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (S.rate_pos R (S.reducedReactions_subset hR)).le (energyWeight_pos R E).le)
    (dissipation_term_nonpos (reactantMonomial_pos R hu) (productMonomial_pos R hu))
private lemma eq_of_sub_dotProduct_exp_neg_eq {E₁ E₂ : Fin N → ℝ}
    (h : (E₁ - E₂) ⬝ᵥ (fun i ↦ Real.exp (-E₁ i)) = (E₁ - E₂) ⬝ᵥ (fun i ↦ Real.exp (-E₂ i))) :
    E₁ = E₂ := by
  have hsum : ∑ i : Fin N, -((E₁ i - E₂ i) * (Real.exp (-E₁ i) - Real.exp (-E₂ i))) = 0 := by
    have hsub := sub_eq_zero.mpr h; simp only [dotProduct, Pi.sub_apply] at hsub
    rw [← Finset.sum_sub_distrib] at hsub; rw [Finset.sum_neg_distrib, neg_eq_zero, ← hsub]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      0 ≤ -((E₁ i - E₂ i) * (Real.exp (-E₁ i) - Real.exp (-E₂ i))) := fun i _ ↦ by
    rcases le_total (E₁ i) (E₂ i) with hle | hge
    · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle)
        (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))))
    · exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hge)
        (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith))))
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum; ext i
  rcases mul_eq_zero.mp (neg_eq_zero.mp (hall i (Finset.mem_univ i))) with h1 | h2
  · exact sub_eq_zero.mp h1
  · linarith [Real.exp_injective (sub_eq_zero.mp h2)]
end NoNeZero
variable {N : ℕ} [NeZero N] (S : KineticSystem N)
private def IsLocalSignallingSol (f : ℝ → ℝ) (T : ℝ) (n : ℝ → Fin N → ℝ) : Prop :=
  0 ≤ T ∧ ContinuousOn n (Set.Icc 0 T) ∧ (∀ t ∈ Set.Icc 0 T, n t 0 = f t) ∧
    ∀ i : Fin N, i ≠ 0 → ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun s ↦ n s i) (S.drift (n t) i) (Set.Icc 0 T) t
private lemma IsSignallingSolution.toLocal {f : ℝ → ℝ} {n : ℝ → Fin N → ℝ}
    (hn : S.IsSignallingSolution f n) {T : ℝ} (hT : 0 ≤ T) : S.IsLocalSignallingSol f T n :=
  let ⟨hcont, hsig, hderiv⟩ := (S.isSignallingSolution_def f n).mp hn
  ⟨hT, hcont.mono Icc_subset_Ici_self, fun t ht ↦ hsig t ht.1,
    fun i hi t ht ↦ (hderiv i hi t ht.1).mono Icc_subset_Ici_self⟩
/-- Conservation balance $m^T n(t) - m^T n(0) = m(1) \int_0^t J_1^F(s)\,ds$. -/
theorem signalling_conservation_integral {f : ℝ → ℝ} {n : ℝ → Fin N → ℝ} (hf : IsSignal f)
    (hn : S.IsSignallingSolution f n) {m : Fin N → ℝ} (hm : m ∈ S.conservationSpace)
    {t : ℝ} (ht : 0 ≤ t) : m ⬝ᵥ n t - m ⬝ᵥ n 0 = m 0 * ∫ s in (0 : ℝ)..t, S.externalFlux f n s := by
  obtain ⟨hcont, hsig, hderiv⟩ := (S.isSignallingSolution_def f n).mp hn
  have hdot_deriv : ∀ s ≥ 0, HasDerivWithinAt (fun τ ↦ m ⬝ᵥ n τ)
      (m 0 * S.externalFlux f n s) (Set.Ici 0) s := fun s hs ↦ by
    have hd0 := (hf.hasDerivWithinAt hs).congr (fun τ hτ ↦ hsig τ hτ) (hsig s hs)
    have hsum : HasDerivWithinAt (fun τ ↦ ∑ i : Fin N, m i * n τ i)
        (∑ i : Fin N, m i * (if i = 0 then derivWithin f (Set.Ici 0) s else S.drift (n s) i))
        (Set.Ici 0) s := HasDerivWithinAt.fun_sum fun i _ ↦
      if hi : i = 0 then by subst hi; simpa using hd0.const_mul (m 0)
      else by simpa [hi] using (hderiv i hi s hs).const_mul (m i)
    have horth : ∑ i : Fin N, m i * S.drift (n s) i = 0 := S.dotProduct_drift_eq_zero hm (n s)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin N))] at horth
    convert! hsum using 1; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin N)),
      ite_eq_left rfl, S.externalFlux_def, show ∑ i ∈ Finset.univ.erase (0 : Fin N),
        m i * (if i = 0 then derivWithin f (Set.Ici 0) s else S.drift (n s) i) =
        ∑ i ∈ Finset.univ.erase (0 : Fin N), m i * S.drift (n s) i from
        Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]]; linarith
  have hg_cont : ContinuousOn (fun τ ↦ m ⬝ᵥ n τ) (Set.Icc 0 t) :=
    continuousOn_finset_sum_real fun i _ ↦ continuousOn_const.mul
      ((continuous_apply i).comp_continuousOn (hcont.mono Icc_subset_Ici_self))
  have hint : IntervalIntegrable (fun s ↦ m 0 * S.externalFlux f n s) volume 0 t := by
    rw [funext fun s ↦ congrArg (m 0 * ·) (S.externalFlux_def f n s)]
    exact (continuousOn_const.mul ((hf.continuousOn_derivWithin.sub (((continuous_apply 0).comp
      S.continuous_drift).comp_continuousOn hcont)).mono
      Icc_subset_Ici_self)).intervalIntegrable_of_Icc (μ := volume) ht
  rw [← intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hg_cont
    (fun s hs ↦ (hdot_deriv s hs.1.le).mono fun u (hu : s < u) ↦ (hs.1.trans hu).le) hint,
    intervalIntegral.integral_const_mul]
/-- Any conservation law $m \in \mathcal{M}$ with $m(1) = 0$ is conserved along signalling paths. -/
theorem signalling_conservation_zero_signal {f : ℝ → ℝ} {n : ℝ → Fin N → ℝ}
    (hn : S.IsSignallingSolution f n) {m : Fin N → ℝ} (hm : m ∈ S.conservationSpace)
    (hm0 : m 0 = 0) {t : ℝ} (ht : 0 ≤ t) : m ⬝ᵥ n t = m ⬝ᵥ n 0 := by
  obtain ⟨hcont, _, hderiv⟩ := (S.isSignallingSolution_def f n).mp hn
  let g : ℝ → ℝ := fun τ ↦ ∑ i ∈ Finset.univ.erase (0 : Fin N), m i * n τ i
  have hg_eq : ∀ τ : ℝ, m ⬝ᵥ n τ = g τ := fun τ ↦ by
    change ∑ i : Fin N, m i * n τ i = _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin N)), hm0, zero_mul, zero_add]
  have hg_cont : ContinuousOn g (Set.Ici 0) := continuousOn_finset_sum_real fun i _ ↦
    continuousOn_const.mul ((continuous_apply i).comp_continuousOn hcont)
  have hg_deriv : ∀ s ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivWithinAt g 0 (interior (Set.Ici (0 : ℝ))) s := fun s hs ↦ by
    rw [interior_Ici] at hs ⊢
    have hsum : HasDerivWithinAt g
        (∑ i ∈ Finset.univ.erase (0 : Fin N), m i * S.drift (n s) i) (Set.Ici 0) s :=
      HasDerivWithinAt.fun_sum fun i hi ↦
        (hderiv i (Finset.mem_erase.mp hi).1 s (Set.mem_Ioi.mp hs).le).const_mul _
    have horth : ∑ i : Fin N, m i * S.drift (n s) i = 0 := S.dotProduct_drift_eq_zero hm (n s)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin N)), hm0, zero_mul,
      zero_add] at horth
    exact (horth ▸ hsum).mono Ioi_subset_Ici_self
  rw [hg_eq t, hg_eq 0]; exact le_antisymm
    (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hg_cont hg_deriv (fun _ _ ↦ le_rfl)
      (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht)
    (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hg_cont hg_deriv (fun _ _ ↦ le_rfl)
      (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht)
/-- Uniqueness of signalling trajectories on $[0, \infty)$ for prescribed initial state $n(0)$. -/
theorem signalling_solution_unique {f : ℝ → ℝ} {n₁ n₂ : ℝ → Fin N → ℝ}
    (hn₁ : S.IsSignallingSolution f n₁) (hn₂ : S.IsSignallingSolution f n₂)
    (h0 : n₁ 0 = n₂ 0) {t : ℝ} (ht : 0 ≤ t) : n₁ t = n₂ t := by
  obtain ⟨hc₁, hs₁, hd₁⟩ := (S.isSignallingSolution_def f n₁).mp hn₁
  obtain ⟨hc₂, hs₂, hd₂⟩ := (S.isSignallingSolution_def f n₂).mp hn₂
  obtain ⟨L, hL⟩ := S.locallyLipschitz_drift.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((isCompact_Icc.image_of_continuousOn (hc₁.mono Icc_subset_Ici_self)).union
      (isCompact_Icc.image_of_continuousOn (hc₂.mono Icc_subset_Ici_self)))
  let d : ℝ → Fin N → ℝ := fun s ↦ n₁ s - n₂ s
  let d' : ℝ → Fin N → ℝ := fun s i ↦ if i = 0 then 0 else S.drift (n₁ s) i - S.drift (n₂ s) i
  have hd_deriv : ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt d (d' s) (Set.Ici s) s := fun s hs ↦ by
    rw [hasDerivWithinAt_pi]; intro i; by_cases hi : i = 0
    · subst hi; have hzero : EqOn (fun τ ↦ d τ 0) (fun _ ↦ (0 : ℝ)) (Set.Ici s) := fun τ hτ ↦ by
        simp [d, hs₁ τ (hs.1.trans hτ), hs₂ τ (hs.1.trans hτ)]
      simpa [d'] using (hasDerivWithinAt_const s (Set.Ici s) (0 : ℝ)).congr hzero
        (hzero (le_rfl : s ∈ Set.Ici s))
    · simpa [d, d', hi] using ((hd₁ i hi s hs.1).fun_sub (hd₂ i hi s hs.1)).mono
        (Ici_subset_Ici.mpr hs.1)
  have hd_bound : ∀ s ∈ Set.Ico 0 t, ‖d' s‖ ≤ (L : ℝ) * ‖d s‖ := fun s hs ↦ by
    have hlip : ‖S.drift (n₁ s) - S.drift (n₂ s)‖ ≤ (L : ℝ) * ‖d s‖ := by
      simpa [dist_eq_norm, d] using hL.dist_le_mul (n₁ s) (Or.inl ⟨s, Ico_subset_Icc_self hs, rfl⟩)
        (n₂ s) (Or.inr ⟨s, Ico_subset_Icc_self hs, rfl⟩)
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg L.2 (norm_nonneg _))).mpr fun i ↦ ?_
    by_cases hi : i = 0
    · simp only [d', hi, ite_true, norm_zero]; exact mul_nonneg L.2 (norm_nonneg _)
    · simp only [d', ite_eq_right hi]; exact (norm_le_pi_norm _ i).trans hlip
  exact sub_eq_zero.mp <| eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    ((hc₁.sub hc₂).mono Icc_subset_Ici_self) hd_deriv (by simp [h0]) hd_bound t ⟨ht, le_rfl⟩
private lemma mem_closedBall_of_pos_le {N : ℕ} {x : Fin N → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hpos : ∀ j, 0 < x j) (hle : ∀ j, x j ≤ M) : x ∈ Metric.closedBall (0 : Fin N → ℝ) M := by
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hM]
  intro j; rw [Real.norm_eq_abs, abs_of_pos (hpos j)]; exact hle j
private lemma localSignalling_nonneg {f : ℝ → ℝ} {T : ℝ} {n : ℝ → Fin N → ℝ}
    (hf_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ f t) (hn : S.IsLocalSignallingSol f T n)
    (hn0 : ∀ j, 0 ≤ n 0 j) : ∀ t ∈ Set.Icc 0 T, ∀ j, 0 ≤ n t j := by
  obtain ⟨hT, hcont, hsig, hderiv⟩ := hn
  obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn hcont).isBounded.subset_closedBall 0
  let R₀ : ℝ := max R 0; let Eneg : ℝ → ℝ := fun t ↦ ∑ i ∈ Finset.univ.erase 0, (min (n t i) 0) ^ 2
  have hx_mem : ∀ t ∈ Set.Icc 0 T, n t ∈ Metric.closedBall (0 : Fin N → ℝ) R₀ := fun t ht ↦
    Metric.closedBall_subset_closedBall (le_max_left R 0) (hR (mem_image_of_mem n ht))
  obtain ⟨L, hL⟩ := S.locallyLipschitz_drift.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : Fin N → ℝ) R₀); let C : ℝ := 2 * (N : ℝ) * (L : ℝ)
  have hE_cont : ContinuousOn Eneg (Set.Icc 0 T) := continuousOn_finset_sum_real fun i _ ↦
    ((Continuous.min continuous_id continuous_const).comp_continuousOn
      ((continuous_apply i).comp_continuousOn hcont)).pow 2
  have hanti : AntitoneOn (fun t ↦ Eneg t * Real.exp (-C * t)) (Set.Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) (hE_cont.mul (by fun_prop))
      (f' := fun t ↦ ((2 * ∑ i ∈ Finset.univ.erase (0 : Fin N),
        min (n t i) 0 * S.drift (n t) i) - C * Eneg t) * Real.exp (-C * t)) ?_ ?_
    · intro t ht; rw [interior_Icc] at ht
      have hsum : HasDerivWithinAt Eneg
          (2 * ∑ i ∈ Finset.univ.erase (0 : Fin N), min (n t i) 0 * S.drift (n t) i)
          (Set.Icc 0 T) t := by
        convert! (HasDerivWithinAt.fun_sum (u := Finset.univ.erase (0 : Fin N)) fun i hi ↦
          ((hasDerivAt_sq_min_zero_local (n t i)).comp_hasDerivWithinAt t
            (hderiv i (Finset.mem_erase.mp hi).1 t (Set.Ioo_subset_Icc_self ht)))) using 1
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      convert! (hsum.fun_mul ((hasDerivAt_exp_const_mul (-C) t).hasDerivWithinAt
        (s := Set.Icc 0 T))).mono interior_subset using 1; ring
    · intro t ht; rw [interior_Icc] at ht; have ht_cc := Set.Ioo_subset_Icc_self ht
      let yPos : Fin N → ℝ := fun i ↦ max (n t i) 0
      have hyPos_mem : yPos ∈ Metric.closedBall (0 : Fin N → ℝ) R₀ := by
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right R 0)]
        intro i; rw [Real.norm_eq_abs]; rcases le_total (n t i) 0 with hle | hge
        · rw [show yPos i = 0 from max_eq_right hle, abs_zero]; exact le_max_right R 0
        · rw [show yPos i = n t i from max_eq_left hge]
          have hnt : ‖n t‖ ≤ R₀ := by
            simpa [dist_zero_right] using Metric.mem_closedBall.mp (hx_mem t ht_cc)
          exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm (n t) i).trans hnt
      have hdiff : ∀ i : Fin N, (n t - yPos) i = min (n t i) 0 := fun i ↦ by
        change n t i - max (n t i) 0 = _; rcases le_total (n t i) 0 with h | h <;> simp [h]
      have hnorm_sq : ‖n t - yPos‖ ^ 2 ≤ Eneg t := by
        have hle_s : ‖n t - yPos‖ ≤ Real.sqrt (Eneg t) := by
          rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]; intro j
          rw [hdiff j, Real.norm_eq_abs]; by_cases hj : j = 0
          · subst hj; rw [min_eq_right (hsig t ht_cc ▸ hf_nn t ht_cc), abs_zero]
            exact Real.sqrt_nonneg _
          · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (Finset.single_le_sum
              (f := fun k ↦ (min (n t k) 0) ^ 2) (fun _ _ ↦ sq_nonneg _)
              (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))
        exact (sq_le_sq' (by linarith [norm_nonneg (n t - yPos), Real.sqrt_nonneg (Eneg t)])
          hle_s).trans_eq (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      have hlip : ‖S.drift (n t) - S.drift yPos‖ ≤ (L : ℝ) * ‖n t - yPos‖ := by
        simpa [dist_eq_norm] using hL.dist_le_mul (n t) (hx_mem t ht_cc) yPos hyPos_mem
      have hterm : ∀ i ∈ Finset.univ.erase (0 : Fin N),
          min (n t i) 0 * S.drift (n t) i ≤ (L : ℝ) * Eneg t := fun i _ ↦ by
        have hbd : min (n t i) 0 * S.drift yPos i ≤ 0 := by
          rcases lt_or_ge (n t i) 0 with hlt | hge
          · exact mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _)
              (S.drift_nonneg_of_coord_eq_zero (fun _ ↦ le_max_right _ _) (max_eq_right hlt.le))
          · rw [min_eq_right hge, zero_mul]
        have h2 : |min (n t i) 0| ≤ ‖n t - yPos‖ := by
          rw [← hdiff i, ← Real.norm_eq_abs]; exact norm_le_pi_norm (n t - yPos) i
        have h3 : |S.drift (n t) i - S.drift yPos i| ≤ (L : ℝ) * ‖n t - yPos‖ := by
          simpa [Pi.sub_apply, Real.norm_eq_abs] using
            (norm_le_pi_norm (S.drift (n t) - S.drift yPos) i).trans hlip
        have hprod := ((mul_le_mul h2 h3 (abs_nonneg _) (norm_nonneg _)).trans_eq (by ring :
          ‖n t - yPos‖ * ((L : ℝ) * ‖n t - yPos‖) = (L : ℝ) * ‖n t - yPos‖ ^ 2)).trans
          (mul_le_mul_of_nonneg_left hnorm_sq L.2)
        have habs := le_abs_self (min (n t i) 0 * (S.drift (n t) i - S.drift yPos i))
        rw [abs_mul] at habs; linarith
      have hcard : ((Finset.univ.erase (0 : Fin N)).card : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
      have hEnn : 0 ≤ (L : ℝ) * Eneg t := mul_nonneg L.2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hsum_le := (Finset.sum_le_sum hterm).trans_eq (by simp) |>.trans (by
        nlinarith : ((Finset.univ.erase (0 : Fin N)).card : ℝ) * ((L : ℝ) * Eneg t) ≤
          (N : ℝ) * (L : ℝ) * Eneg t)
      exact mul_nonpos_of_nonpos_of_nonneg (by dsimp [C]; linarith) (Real.exp_pos _).le
  have hE0 : Eneg 0 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [min_eq_right (hn0 i), zero_pow two_ne_zero]
  intro t ht j; by_cases hj : j = 0
  · subst hj; exact hsig t ht ▸ hf_nn t ht
  · have hle := hanti ⟨le_rfl, hT⟩ ht ht.1; dsimp only at hle; rw [hE0, zero_mul] at hle
    exact min_eq_right_iff.mp (sq_eq_zero_iff.mp (le_antisymm ((Finset.single_le_sum
      (f := fun k ↦ (min (n t k) 0) ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)).trans
      (nonpos_of_mul_nonpos_left hle (Real.exp_pos (-C * t)))) (sq_nonneg _)))
private lemma localSignalling_pos {f : ℝ → ℝ} {T : ℝ} {n : ℝ → Fin N → ℝ}
    (hf_pos : ∀ t ∈ Set.Icc 0 T, 0 < f t) (hn : S.IsLocalSignallingSol f T n)
    (hn0 : ∀ j, 0 < n 0 j) : ∀ t ∈ Set.Icc 0 T, ∀ j, 0 < n t j := by
  have hnn := S.localSignalling_nonneg (fun t ht ↦ (hf_pos t ht).le) hn fun j ↦ (hn0 j).le
  obtain ⟨hT, hcont, hsig, hderiv⟩ := hn
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let B : ℝ := max 1 B₀; have hB_pos : 0 ≤ B := zero_le_one.trans (le_max_left _ _)
  have hn_le : ∀ t ∈ Set.Icc 0 T, ∀ k : Fin N, n t k ≤ B := fun t ht k ↦ (le_abs_self _).trans
    (((Real.norm_eq_abs _ ▸ norm_le_pi_norm (n t) k).trans (hB₀ t ht)).trans (le_max_right _ _))
  intro t ht j; by_cases hj : j = 0
  · subst hj; exact hsig t ht ▸ hf_pos t ht
  · let C : ℝ := ∑ R ∈ S.reactions.filter (fun R ↦ R j < 0),
        S.rate R * (-(R j : ℝ)) * (∏ i ∈ initialSet R, B ^ (-R i).toNat)
    have hdrift_lb : ∀ s ∈ Set.Icc 0 T, 0 ≤ S.drift (n s) j + C * n s j := fun s hs ↦ by
      rw [S.drift_apply]
      have hsplit : ∑ R ∈ S.reactions.filter (fun R ↦ R j < 0),
          S.rate R * (R j : ℝ) * reactantMonomial R (n s) ≤
          ∑ R ∈ S.reactions, S.rate R * (R j : ℝ) * reactantMonomial R (n s) := by
        rw [← Finset.sum_filter_add_sum_filter_not S.reactions (fun R ↦ R j < 0)]
        refine le_add_of_nonneg_right (Finset.sum_nonneg fun R hR ↦ ?_)
        rw [Finset.mem_filter, not_lt] at hR
        exact mul_nonneg (mul_nonneg (S.rate_pos R hR.1).le (by exact_mod_cast hR.2))
          (reactantMonomial_nonneg R (hnn s hs))
      have hneg_lb : 0 ≤ ∑ R ∈ S.reactions.filter (fun R ↦ R j < 0),
          S.rate R * (R j : ℝ) * reactantMonomial R (n s) + C * n s j := by
        dsimp only [C]; rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_nonneg fun R hR ↦ ?_; rw [Finset.mem_filter] at hR
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (-R j).toNat ≠ 0)
        have hjI : j ∈ initialSet R := mem_initialSet.mpr hR.2
        have hmon_le : reactantMonomial R (n s) ≤
            n s j * (∏ i ∈ initialSet R, B ^ (-R i).toNat) := by
          rw [reactantMonomial_def, ← Finset.mul_prod_erase _ _ hjI,
            ← Finset.mul_prod_erase (initialSet R) (fun i ↦ B ^ (-R i).toNat) hjI, hm,
            pow_succ', pow_succ', mul_assoc, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (hnn s hs j)
          have hpow_le : n s j ^ m * ∏ i ∈ (initialSet R).erase j, n s i ^ (-R i).toNat ≤
              B ^ m * ∏ i ∈ (initialSet R).erase j, B ^ (-R i).toNat :=
            mul_le_mul (pow_le_pow_left₀ (hnn s hs j) (hn_le s hs j) m)
              (finset_prod_pow_le (fun k ↦ (-R k).toNat) (fun k _ ↦ hnn s hs k)
                fun k _ ↦ hn_le s hs k)
              (Finset.prod_nonneg fun k _ ↦ pow_nonneg (hnn s hs k) _) (pow_nonneg hB_pos m)
          have h1B : 1 ≤ B := le_max_left _ _
          have hprod_nn : 0 ≤ B ^ m * ∏ i ∈ (initialSet R).erase j, B ^ (-R i).toNat :=
            mul_nonneg (pow_nonneg hB_pos m) (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hB_pos _)
          exact hpow_le.trans (by nlinarith)
        have hRj : (0 : ℝ) ≤ -(R j : ℝ) := neg_nonneg.mpr (by exact_mod_cast hR.2.le)
        linarith [mul_le_mul_of_nonneg_left hmon_le (mul_nonneg (S.rate_pos R hR.1).le hRj)]
      linarith
    have hmono : MonotoneOn (fun s ↦ Real.exp (C * s) * n s j) (Set.Icc 0 T) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
        ((by fun_prop : ContinuousOn (fun s ↦ Real.exp (C * s)) _).mul
          ((continuous_apply j).comp_continuousOn hcont))
        (f' := fun s ↦ Real.exp (C * s) * (S.drift (n s) j + C * n s j)) (fun s hs ↦ by
          rw [interior_Icc] at hs
          convert! (((hasDerivAt_exp_const_mul C s).hasDerivWithinAt (s := Set.Icc 0 T)).fun_mul
            (hderiv j hj s (Set.Ioo_subset_Icc_self hs))).mono interior_subset using 1; ring)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          exact mul_nonneg (Real.exp_pos _).le (hdrift_lb s (Set.Ioo_subset_Icc_self hs)))
    have hle := hmono ⟨le_rfl, hT⟩ ht ht.1; simp only [mul_zero, Real.exp_zero, one_mul] at hle
    exact pos_of_mul_pos_right (lt_of_lt_of_le (hn0 j) hle) (Real.exp_pos _).le
/-- Forward invariance of $\mathbb{R}_*^N$ along signalling trajectories with nonnegative signal. -/
theorem signalling_solution_nonneg_of_nonneg_init {f : ℝ → ℝ} {n : ℝ → Fin N → ℝ}
    (hf_nn : ∀ t ≥ 0, 0 ≤ f t) (hn : S.IsSignallingSolution f n) (hn0 : ∀ j, 0 ≤ n 0 j)
    {t : ℝ} (ht : 0 ≤ t) (j : Fin N) : 0 ≤ n t j :=
  S.localSignalling_nonneg (fun _ hs ↦ hf_nn _ hs.1) (hn.toLocal S ht) hn0 t ⟨ht, le_rfl⟩ j
/-- Strict forward positivity of $\mathbb{R}_+^N$ along signalling trajectories under `IsSignal`. -/
theorem signalling_solution_pos_of_pos_init {f : ℝ → ℝ} {n : ℝ → Fin N → ℝ}
    (hf : IsSignal f) (hn : S.IsSignallingSolution f n) (hn0 : ∀ j, 0 < n 0 j)
    {t : ℝ} (ht : 0 ≤ t) (j : Fin N) : 0 < n t j :=
  S.localSignalling_pos (fun _ hs ↦ hf.pos hs.1) (hn.toLocal S ht) hn0 t ⟨ht, le_rfl⟩ j

/-! ## Relative Entropy Lyapunov Functional, Global Well-Posedness, and Proposition 2.6 -/

/-- Negating $m \in \mathcal{M}$ if necessary produces a conservation law with $m(1) > 0$. -/
theorem exists_conservation_pos_zero (hm : ∃ m ∈ S.conservationSpace, m 0 ≠ 0) :
    ∃ m ∈ S.conservationSpace, 0 < m 0 := by
  obtain ⟨m, hm_mem, hm0⟩ := hm; rcases lt_or_gt_of_ne hm0 with hlt | hgt
  · exact ⟨-m, S.conservationSpace.neg_mem hm_mem, neg_pos.mpr hlt⟩
  · exact ⟨m, hm_mem, hgt⟩
/-- Realizes any $c \in \mathbb{R}$ as $E_0(1) = c$ for some energy $E_0$ of `S`. -/
theorem exists_isEnergy_apply_zero (hdb : S.SatisfiesDetailedBalance)
    (hm : ∃ m ∈ S.conservationSpace, m 0 ≠ 0) (c : ℝ) :
    ∃ E₀ : Fin N → ℝ, S.IsEnergy E₀ ∧ E₀ 0 = c := by
  obtain ⟨Ebar, hEbar⟩ := S.exists_isEnergy_of_detailedBalance hdb
  obtain ⟨m, hm_mem, hm_pos⟩ := S.exists_conservation_pos_zero hm
  refine ⟨Ebar + ((c - Ebar 0) / m 0) • m,
    S.isEnergy_add_of_mem_conservationSpace hEbar (S.conservationSpace.smul_mem _ hm_mem), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hm_pos.ne']; ring
/-- Time-dependent reference energy $E^s(t) = E_0 + \frac{m}{m(1)}(\log f(0) - \log f(t))$. -/
noncomputable def signalEnergy (E₀ m : Fin N → ℝ) (f : ℝ → ℝ) (t : ℝ) (i : Fin N) : ℝ :=
  E₀ i + (m i / m 0) * (Real.log (f 0) - Real.log (f t))
theorem signalEnergy_def (E₀ m : Fin N → ℝ) (f : ℝ → ℝ) (t : ℝ) (i : Fin N) :
    signalEnergy E₀ m f t i = E₀ i + (m i / m 0) * (Real.log (f 0) - Real.log (f t)) := by rfl
/-- The shifted reference energy `signalEnergy E₀ m f t` is an energy of `S`. -/
theorem isEnergy_signalEnergy {E₀ m : Fin N → ℝ} (hE₀ : S.IsEnergy E₀)
    (hm : m ∈ S.conservationSpace) (f : ℝ → ℝ) (t : ℝ) : S.IsEnergy (signalEnergy E₀ m f t) := by
  rw [show signalEnergy E₀ m f t = E₀ + ((Real.log (f 0) - Real.log (f t)) / m 0) • m from
    funext fun i ↦ by simp only [signalEnergy_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring]
  exact S.isEnergy_add_of_mem_conservationSpace hE₀ (S.conservationSpace.smul_mem _ hm)
/-- Evaluating `signalEnergy E₀ m f t` at the signal species `0` yields $-\log f(t)$. -/
theorem signalEnergy_apply_zero {E₀ m : Fin N → ℝ} {f : ℝ → ℝ}
    (hE₀ : E₀ 0 = -Real.log (f 0)) (hm0 : m 0 ≠ 0) (t : ℝ) :
    signalEnergy E₀ m f t 0 = -Real.log (f t) := by rw [signalEnergy_def, hE₀, div_self hm0]; ring
/-- Time-dependent reference equilibrium $n^s(t) = e^{-E^s(t)}$. -/
noncomputable def signalEquilibrium (E₀ m : Fin N → ℝ) (f : ℝ → ℝ) (t : ℝ) (i : Fin N) : ℝ :=
  Real.exp (-signalEnergy E₀ m f t i)
theorem signalEquilibrium_def (E₀ m : Fin N → ℝ) (f : ℝ → ℝ) (t : ℝ) (i : Fin N) :
    signalEquilibrium E₀ m f t i = Real.exp (-signalEnergy E₀ m f t i) := by rfl
/-- Every coordinate of `signalEquilibrium E₀ m f t` is strictly positive. -/
theorem signalEquilibrium_pos (E₀ m : Fin N → ℝ) (f : ℝ → ℝ) (t : ℝ) (i : Fin N) :
    0 < signalEquilibrium E₀ m f t i := Real.exp_pos _
/-- Reduced relative entropy $F_r(n, n^s) = \sum_{j \neq 0} n_j (\log(n_j / n_j^s) - 1)$. -/
noncomputable def relEntropy (ns n : Fin N → ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.erase (0 : Fin N), n j * (Real.log (n j / ns j) - 1)
theorem relEntropy_def (ns n : Fin N → ℝ) : relEntropy ns n =
    ∑ j ∈ Finset.univ.erase (0 : Fin N), n j * (Real.log (n j / ns j) - 1) := by rfl
private lemma drift_dot_log_eq_relDissipation (hbi : S.IsBidirectional) {E n : Fin N → ℝ}
    (hE : S.IsEnergy E) (hn : ∀ i, 0 < n i) (h0 : n 0 * Real.exp (E 0) = 1) :
    (∑ j ∈ Finset.univ.erase (0 : Fin N),
      S.drift n j * Real.log (n j * Real.exp (E j))) = S.relDissipation E n := by
  let u : Fin N → ℝ := fun i ↦ n i * Real.exp (E i)
  have hu_pos : ∀ i, 0 < u i := fun i ↦ mul_pos (hn i) (Real.exp_pos _)
  have hfull : (∑ j ∈ Finset.univ.erase (0 : Fin N), S.drift n j * Real.log (u j)) =
      ∑ j : Fin N, Real.log (u j) * S.fluxDrift n j := by
    rw [S.fluxDrift_eq_drift hbi, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin N))]
    have hz0 : Real.log (u 0) * S.drift n 0 = 0 := by
      change Real.log (n 0 * Real.exp (E 0)) * S.drift n 0 = 0; rw [h0, Real.log_one, zero_mul]
    rw [hz0, zero_add]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hfull, S.relDissipation_def]
  have hrew : (∑ j : Fin N, Real.log (u j) * S.fluxDrift n j) = ∑ R ∈ S.reducedReactions,
      (∑ i : Fin N, Real.log (u i) * (R i : ℝ)) * S.reactionFlux R n := by
    simp only [S.fluxDrift_apply, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun R _ ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew]; refine Finset.sum_congr rfl fun R hR ↦ ?_
  have hdiv := reactantMonomial_div_productMonomial_exp_neg R (fun i ↦ -Real.log (u i))
  rw [show (fun i ↦ Real.exp (-(-Real.log (u i)))) = u from
    funext fun i ↦ by rw [neg_neg, Real.exp_log (hu_pos i)]] at hdiv
  have hlog : ∑ i : Fin N, Real.log (u i) * (R i : ℝ) =
      Real.log (productMonomial R u / reactantMonomial R u) := by
    rw [← inv_div, Real.log_inv, hdiv, Real.log_exp, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlog, S.reactionFlux_eq_of_isEnergy hbi hE hR n]; ring
private lemma hasDerivWithinAt_relEntropy_local (hbi : S.IsBidirectional)
    {E₀ m : Fin N → ℝ} {f : ℝ → ℝ} (hE₀ : S.IsEnergy E₀) (hE₀_zero : E₀ 0 = -Real.log (f 0))
    (hm : m ∈ S.conservationSpace) (hm_pos : 0 < m 0) (hf : IsSignal f) {T : ℝ}
    {n : ℝ → Fin N → ℝ} (hn : S.IsLocalSignallingSol f T n) (hn0 : ∀ j, 0 < n 0 j)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun τ ↦ relEntropy (signalEquilibrium E₀ m f τ) (n τ))
      (S.relDissipation (signalEnergy E₀ m f t) (n t) - ∑ j ∈ Finset.univ.erase (0 : Fin N),
        (m j / m 0) * n t j * (derivWithin f (Set.Ici 0) t / f t)) (Set.Icc 0 T) t := by
  have hn_pos := S.localSignalling_pos (fun _ hs ↦ hf.pos hs.1) hn hn0 t ht
  obtain ⟨_, _, hsig, hderiv⟩ := hn
  have hsum : HasDerivWithinAt (fun τ ↦ relEntropy (signalEquilibrium E₀ m f τ) (n τ))
      (∑ j ∈ Finset.univ.erase (0 : Fin N),
        (S.drift (n t) j * Real.log (n t j * Real.exp (signalEnergy E₀ m f t j)) +
          n t j * (-(m j / m 0) * (derivWithin f (Set.Ici 0) t / f t)))) (Set.Icc 0 T) t := by
    rw [funext fun τ ↦ relEntropy_def (signalEquilibrium E₀ m f τ) (n τ)]
    refine HasDerivWithinAt.fun_sum fun j hj ↦ ?_
    have hf_log := ((hf.hasDerivWithinAt ht.1).log (hf.pos ht.1).ne').mono
      (Icc_subset_Ici_self : Set.Icc 0 T ⊆ Set.Ici 0)
    have hE_deriv : HasDerivWithinAt (fun τ ↦ signalEnergy E₀ m f τ j)
        (-(m j / m 0) * (derivWithin f (Set.Ici 0) t / f t)) (Set.Icc 0 T) t := by
      convert! (((hasDerivWithinAt_const t (Set.Icc 0 T) (Real.log (f 0))).fun_sub hf_log)
        |>.const_mul (m j / m 0)).const_add (E₀ j) using 1; ring
    exact hasDerivWithinAt_coord_entropy (hn_pos j) (hderiv j (Finset.mem_erase.mp hj).1 t ht)
      hE_deriv
  have h0 : n t 0 * Real.exp (signalEnergy E₀ m f t 0) = 1 := by
    rw [hsig t ht, signalEnergy_apply_zero hE₀_zero hm_pos.ne', Real.exp_neg,
      Real.exp_log (hf.pos ht.1), mul_inv_cancel₀ (hf.pos ht.1).ne']
  convert! hsum using 1; rw [← S.drift_dot_log_eq_relDissipation hbi
    (S.isEnergy_signalEnergy hE₀ hm f t) hn_pos h0, Finset.sum_add_distrib]
  have hneg : (∑ j ∈ Finset.univ.erase (0 : Fin N),
      n t j * (-(m j / m 0) * (derivWithin f (Set.Ici 0) t / f t))) =
      -∑ j ∈ Finset.univ.erase (0 : Fin N),
        (m j / m 0) * n t j * (derivWithin f (Set.Ici 0) t / f t) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith
/-- Exact derivative identity for the reduced relative entropy along a positive trajectory. -/
theorem hasDerivWithinAt_relEntropy (hbi : S.IsBidirectional) {E₀ m : Fin N → ℝ} {f : ℝ → ℝ}
    (hE₀ : S.IsEnergy E₀) (hE₀_zero : E₀ 0 = -Real.log (f 0)) (hm : m ∈ S.conservationSpace)
    (hm_pos : 0 < m 0) (hf : IsSignal f) {n : ℝ → Fin N → ℝ} (hn : S.IsSignallingSolution f n)
    (hn0 : ∀ j, 0 < n 0 j) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ relEntropy (signalEquilibrium E₀ m f τ) (n τ))
      (S.relDissipation (signalEnergy E₀ m f t) (n t) - ∑ j ∈ Finset.univ.erase (0 : Fin N),
        (m j / m 0) * n t j * (derivWithin f (Set.Ici 0) t / f t)) (Set.Ici 0) t :=
    (S.hasDerivWithinAt_relEntropy_local hbi hE₀ hE₀_zero hm hm_pos hf
      (hn.toLocal S (by linarith : 0 ≤ t + 1)) hn0 ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds (by linarith : t < t + 1)))
        fun _ hs ↦ ⟨hs.1, hs.2.le⟩)
private lemma signalEnergy_abs_le (E₀ : Fin N → ℝ) {m : Fin N → ℝ} (hm_pos : 0 < m 0) {f : ℝ → ℝ}
    (hf : IsSignal f) {r : ℝ} (hr : 0 < r)
    (hlog : ∀ t ≥ 0, |derivWithin f (Set.Ici 0) t / f t| < Real.exp (-r * t)) {t : ℝ}
    (ht : 0 ≤ t) (j : Fin N) : |signalEnergy E₀ m f t j| ≤ |E₀ j| + |m j| / m 0 * (1 / r) := by
  obtain ⟨hlow, hupp, _⟩ := hf.bounds_of_rate hr hlog ht; have hf0 : 0 < f 0 := hf.pos le_rfl
  have h1 := Real.log_le_log (mul_pos hf0 (Real.exp_pos _)) hlow
  have h2 := Real.log_le_log (hf.pos ht) hupp
  rw [Real.log_mul hf0.ne' (Real.exp_pos _).ne', Real.log_exp, neg_div] at h1
  rw [Real.log_mul hf0.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
  have hlog_diff : |Real.log (f 0) - Real.log (f t)| ≤ 1 / r :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [signalEnergy_def]
  exact ((abs_add_le _ _).trans_eq (by rw [abs_mul, abs_div, abs_of_pos hm_pos])).trans (by gcongr)
private lemma continuousOn_log_signal {f : ℝ → ℝ} (hf : IsSignal f) {s : Set ℝ}
    (hs_sub : s ⊆ Set.Ici 0) : ContinuousOn (fun t ↦ Real.log (f t)) s :=
  (hf.continuousOn.mono hs_sub).log fun _ ht ↦ (hf.pos (hs_sub ht)).ne'
private lemma continuousOn_signalEquilibrium_coord (E₀ m : Fin N → ℝ) {f : ℝ → ℝ} (hf : IsSignal f)
    {s : Set ℝ} (hs_sub : s ⊆ Set.Ici 0) (j : Fin N) :
    ContinuousOn (fun t ↦ signalEquilibrium E₀ m f t j) s := by
  have hf_log := continuousOn_log_signal hf hs_sub
  change ContinuousOn (fun t ↦ Real.exp (-(E₀ j + m j / m 0 * (Real.log (f 0) - Real.log (f t))))) s
  fun_prop
private lemma continuousOn_relDissipation (E₀ m : Fin N → ℝ) {f : ℝ → ℝ} (hf : IsSignal f)
    {s : Set ℝ} (hs_sub : s ⊆ Set.Ici 0) {n : ℝ → Fin N → ℝ} (hcont : ContinuousOn n s)
    (hn_pos : ∀ t ∈ s, ∀ i, 0 < n t i) :
    ContinuousOn (fun t ↦ S.relDissipation (signalEnergy E₀ m f t) (n t)) s := by
  have hf_log := continuousOn_log_signal hf hs_sub
  have hEs : ∀ i : Fin N, ContinuousOn (fun t ↦ signalEnergy E₀ m f t i) s := fun i ↦ by
    change ContinuousOn (fun t ↦ E₀ i + m i / m 0 * (Real.log (f 0) - Real.log (f t))) s; fun_prop
  have hu : ∀ i : Fin N, ContinuousOn (fun t ↦ n t i * Real.exp (signalEnergy E₀ m f t i)) s :=
    fun i ↦ ((continuous_apply i).comp_continuousOn hcont).mul (by fun_prop)
  have hmonR : ∀ R : Fin N → ℤ, ContinuousOn
      (fun t ↦ reactantMonomial R (fun i ↦ n t i * Real.exp (signalEnergy E₀ m f t i))) s :=
    fun R ↦ by rw [funext fun t ↦ reactantMonomial_def R _]; fun_prop
  have hmonP : ∀ R : Fin N → ℤ, ContinuousOn
      (fun t ↦ productMonomial R (fun i ↦ n t i * Real.exp (signalEnergy E₀ m f t i))) s :=
    fun R ↦ by rw [funext fun t ↦ productMonomial_def R _]; fun_prop
  rw [funext fun t ↦ S.relDissipation_def (signalEnergy E₀ m f t) (n t)]
  refine continuousOn_finset_sum_real fun R _ ↦ (continuousOn_const.mul (by
    rw [funext fun t ↦ energyWeight_eq_exp R _]; fun_prop)).mul
    (((hmonR R).sub (hmonP R)).mul (((hmonP R).div (hmonR R) fun t ht ↦
      (reactantMonomial_pos R fun i ↦ mul_pos (hn_pos t ht i) (Real.exp_pos _)).ne').log
      fun t ht ↦ (div_pos (productMonomial_pos R fun i ↦ mul_pos (hn_pos t ht i) (Real.exp_pos _))
        (reactantMonomial_pos R fun i ↦ mul_pos (hn_pos t ht i) (Real.exp_pos _))).ne'))
private noncomputable def lyapDissipationBound (E₀ m n₀ : Fin N → ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  (relEntropy (signalEquilibrium E₀ m f 0) n₀ + Real.exp 1 * ∑ j ∈ Finset.univ.erase (0 : Fin N),
      Real.exp (|E₀ j| + |m j| / m 0 * (1 / r))) *
    Real.exp ((∑ j ∈ Finset.univ.erase (0 : Fin N), |m j| / m 0) / r)
private noncomputable def lyapStateBound (E₀ m n₀ : Fin N → ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  max (f 0 * Real.exp (1 / r)) (lyapDissipationBound E₀ m n₀ f r) + 1
private lemma localSignalling_lyapunov_bound (hbi : S.IsBidirectional) {E₀ m : Fin N → ℝ}
    {f : ℝ → ℝ} (hE₀ : S.IsEnergy E₀) (hE₀_zero : E₀ 0 = -Real.log (f 0))
    (hm : m ∈ S.conservationSpace) (hm_pos : 0 < m 0) (hf : IsSignal f) {r : ℝ} (hr : 0 < r)
    (hlog : ∀ t ≥ 0, |derivWithin f (Set.Ici 0) t / f t| < Real.exp (-r * t)) {n₀ : Fin N → ℝ}
    (hn₀_pos : ∀ j, 0 < n₀ j) (hn₀_zero : n₀ 0 = f 0) :
    0 < lyapStateBound E₀ m n₀ f r ∧ 0 ≤ lyapDissipationBound E₀ m n₀ f r ∧
      (∀ j, n₀ j ≤ lyapStateBound E₀ m n₀ f r - 1) ∧
      ∀ {T : ℝ} {n : ℝ → Fin N → ℝ}, S.IsLocalSignallingSol f T n → n 0 = n₀ →
        (∀ t ∈ Set.Icc 0 T, ∀ j, 0 < n t j ∧ n t j ≤ lyapStateBound E₀ m n₀ f r - 1) ∧
          ∫ s in (0 : ℝ)..T, (-S.relDissipation (signalEnergy E₀ m f s) (n s)) ≤
            lyapDissipationBound E₀ m n₀ f r := by
  let nsMax : ℝ := ∑ j ∈ Finset.univ.erase (0 : Fin N), Real.exp (|E₀ j| + |m j| / m 0 * (1 / r))
  let c₁ : ℝ := ∑ j ∈ Finset.univ.erase (0 : Fin N), |m j| / m 0
  let G₀ : ℝ := relEntropy (signalEquilibrium E₀ m f 0) n₀ + Real.exp 1 * nsMax
  have hc₁_nn : 0 ≤ c₁ := Finset.sum_nonneg fun _ _ ↦ div_nonneg (abs_nonneg _) hm_pos.le
  have hsum_le_G : ∀ {t : ℝ}, 0 ≤ t → ∀ (y : Fin N → ℝ), (∀ j, 0 < y j) →
      ∑ j ∈ Finset.univ.erase (0 : Fin N), y j ≤
        relEntropy (signalEquilibrium E₀ m f t) y + Real.exp 1 * nsMax := fun {t} ht y hy ↦ by
    rw [relEntropy_def]; dsimp only [nsMax]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_; have hns_pos := signalEquilibrium_pos E₀ m f t j
    have hns_upp : signalEquilibrium E₀ m f t j ≤ Real.exp (|E₀ j| + |m j| / m 0 * (1 / r)) := by
      rw [signalEquilibrium_def]; exact Real.exp_le_exp.mpr
        (by linarith [(abs_le.mp (signalEnergy_abs_le E₀ hm_pos hf hr hlog ht j)).1])
    have hmul := mul_le_mul_of_nonneg_left
      (le_mul_log_sub_one_add_exp_one (div_pos (hy j) hns_pos)) hns_pos.le
    rw [mul_div_cancel₀ _ hns_pos.ne', mul_add, ← mul_assoc, mul_div_cancel₀ _ hns_pos.ne',
      mul_comm _ (Real.exp 1)] at hmul
    linarith [mul_le_mul_of_nonneg_left hns_upp (Real.exp_pos 1).le]
  have hG₀_nn : 0 ≤ G₀ := (Finset.sum_nonneg fun j _ ↦ (hn₀_pos j).le).trans
    (hsum_le_G le_rfl n₀ hn₀_pos)
  have hD_nn : 0 ≤ lyapDissipationBound E₀ m n₀ f r := mul_nonneg hG₀_nn (Real.exp_pos _).le
  have hM_pos : 0 < lyapStateBound E₀ m n₀ f r := by
    dsimp [lyapStateBound]
    linarith [le_max_right (f 0 * Real.exp (1 / r)) (lyapDissipationBound E₀ m n₀ f r)]
  have hn₀_bd : ∀ j, n₀ j ≤ lyapStateBound E₀ m n₀ f r - 1 := fun j ↦ by
    dsimp [lyapStateBound]; by_cases hj : j = 0
    · subst hj; rw [hn₀_zero]
      have h1 := le_mul_of_one_le_right (hf.pos le_rfl).le (Real.one_le_exp (div_pos one_pos hr).le)
      linarith [le_max_left (f 0 * Real.exp (1 / r)) (lyapDissipationBound E₀ m n₀ f r)]
    · have h1 := (Finset.single_le_sum (fun k _ ↦ (hn₀_pos k).le)
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)).trans (hsum_le_G le_rfl n₀ hn₀_pos)
      have h2 : G₀ ≤ lyapDissipationBound E₀ m n₀ f r :=
        le_mul_of_one_le_right hG₀_nn (Real.one_le_exp (div_nonneg hc₁_nn hr.le))
      linarith [le_max_right (f 0 * Real.exp (1 / r)) (lyapDissipationBound E₀ m n₀ f r)]
  refine ⟨hM_pos, hD_nn, hn₀_bd, fun {T n} hn hn0 ↦ ?_⟩
  have hn0_pos : ∀ j, 0 < n 0 j := hn0 ▸ hn₀_pos
  have hn_pos := S.localSignalling_pos (fun _ hs ↦ hf.pos hs.1) hn hn0_pos
  obtain ⟨hT, hcont, hsig, hderiv⟩ := hn
  let G : ℝ → ℝ := fun s ↦ relEntropy (signalEquilibrium E₀ m f s) (n s) + Real.exp 1 * nsMax
  let w : ℝ → ℝ := fun s ↦ Real.exp ((c₁ / r) * Real.exp (-r * s))
  let H : ℝ → ℝ := fun s ↦ G s * w s; have hw_cont : ContinuousOn w (Set.Icc 0 T) := by fun_prop
  let H' : ℝ → ℝ := fun s ↦ (S.relDissipation (signalEnergy E₀ m f s) (n s) -
    ∑ j ∈ Finset.univ.erase (0 : Fin N), (m j / m 0) * n s j * (derivWithin f (Set.Ici 0) s / f s) -
    c₁ * Real.exp (-r * s) * G s) * w s
  have hw_ge_one : ∀ s ≥ 0, 1 ≤ w s := fun _ _ ↦
    Real.one_le_exp (mul_nonneg (div_nonneg hc₁_nn hr.le) (Real.exp_pos _).le)
  have hG_nn : ∀ s ∈ Set.Icc 0 T, 0 ≤ G s := fun s hs ↦
    (Finset.sum_nonneg fun j _ ↦ (hn_pos s hs j).le).trans (hsum_le_G hs.1 (n s) (hn_pos s hs))
  have hG_cont : ContinuousOn G (Set.Icc 0 T) := by
    change ContinuousOn (fun s ↦ (∑ j ∈ Finset.univ.erase (0 : Fin N),
      n s j * (Real.log (n s j / signalEquilibrium E₀ m f s j) - 1)) + Real.exp 1 * nsMax) _
    refine (continuousOn_finset_sum_real fun j _ ↦ ?_).add continuousOn_const
    have hnj := (continuous_apply j).comp_continuousOn hcont
    exact hnj.mul (((hnj.div (continuousOn_signalEquilibrium_coord E₀ m hf Icc_subset_Ici_self j)
      fun s _ ↦ (signalEquilibrium_pos E₀ m f s j).ne').log fun s hs ↦
      (div_pos (hn_pos s hs j) (signalEquilibrium_pos E₀ m f s j)).ne').sub continuousOn_const)
  have hw_deriv : ∀ s : ℝ, HasDerivAt w (-c₁ * Real.exp (-r * s) * w s) s := fun s ↦ by
    convert! ((hasDerivAt_exp_const_mul (-r) s).const_mul (c₁ / r)).exp using 1
    dsimp [w]; field_simp [hr.ne']
  have hH_deriv : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt H (H' s) (Set.Icc 0 T) s := fun s hs ↦ by
    have hGd := (S.hasDerivWithinAt_relEntropy_local hbi hE₀ hE₀_zero hm hm_pos hf
      ⟨hT, hcont, hsig, hderiv⟩ hn0_pos hs).add_const (Real.exp 1 * nsMax)
    convert! hGd.fun_mul ((hw_deriv s).hasDerivWithinAt (s := Set.Icc 0 T)) using 1
    dsimp [H, H', G]; ring
  have hH'_le : ∀ s ∈ Set.Icc 0 T,
      H' s ≤ S.relDissipation (signalEnergy E₀ m f s) (n s) * w s := fun s hs ↦ by
    have hsum1 : ∑ j ∈ Finset.univ.erase (0 : Fin N),
        |(m j / m 0) * n s j * (derivWithin f (Set.Ici 0) s / f s)| ≤
        ∑ j ∈ Finset.univ.erase (0 : Fin N),
          (|m j| / m 0) * (∑ k ∈ Finset.univ.erase (0 : Fin N), n s k) * Real.exp (-r * s) :=
      Finset.sum_le_sum fun j hj ↦ by
        rw [abs_mul, abs_mul, abs_div, abs_of_pos hm_pos, abs_of_pos (hn_pos s hs j)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun k _ ↦
            (hn_pos s hs k).le) hj) (div_nonneg (abs_nonneg _) hm_pos.le)) (hlog s hs.1).le
          (abs_nonneg _) (mul_nonneg (div_nonneg (abs_nonneg _) hm_pos.le)
            (Finset.sum_nonneg fun k _ ↦ (hn_pos s hs k).le))
    have habs_sum : |∑ j ∈ Finset.univ.erase (0 : Fin N),
        (m j / m 0) * n s j * (derivWithin f (Set.Ici 0) s / f s)| ≤
        c₁ * Real.exp (-r * s) * (∑ k ∈ Finset.univ.erase (0 : Fin N), n s k) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (hsum1.trans_eq (by
        dsimp only [c₁]; rw [← Finset.sum_mul, ← Finset.sum_mul]; ring))
    have hG_mul := mul_le_mul_of_nonneg_left (hsum_le_G hs.1 (n s) (hn_pos s hs))
      (mul_nonneg hc₁_nn (Real.exp_pos (-r * s)).le)
    have hpert := neg_le_abs (∑ j ∈ Finset.univ.erase (0 : Fin N),
      (m j / m 0) * n s j * (derivWithin f (Set.Ici 0) s / f s))
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hH_anti : AntitoneOn H (Set.Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) (hG_cont.mul hw_cont)
      (f' := H') ?_ ?_
    · intro s hs; rw [interior_Icc] at hs
      exact (hH_deriv s (Set.Ioo_subset_Icc_self hs)).mono interior_subset
    · intro s hs; rw [interior_Icc] at hs
      exact (hH'_le s (Set.Ioo_subset_Icc_self hs)).trans (mul_nonpos_of_nonpos_of_nonneg
        (S.relDissipation_nonpos (hn_pos s (Set.Ioo_subset_Icc_self hs))) (Real.exp_pos _).le)
  have hH0 : H 0 = lyapDissipationBound E₀ m n₀ f r := by
    dsimp [lyapDissipationBound, H, G, G₀, w]; rw [hn0, mul_zero, Real.exp_zero, mul_one]
  refine ⟨fun t ht j ↦ ⟨hn_pos t ht j, ?_⟩, ?_⟩
  · by_cases hj : j = 0
    · subst hj; rw [hsig t ht]; dsimp [lyapStateBound]
      linarith [(hf.bounds_of_rate hr hlog ht.1).2.1,
        le_max_left (f 0 * Real.exp (1 / r)) (lyapDissipationBound E₀ m n₀ f r)]
    · have hleH : H t ≤ lyapDissipationBound E₀ m n₀ f r := hH0 ▸ hH_anti ⟨le_rfl, hT⟩ ht ht.1
      have hGt : G t ≤ H t := le_mul_of_one_le_right (hG_nn t ht) (hw_ge_one t ht.1)
      have hnj := (Finset.single_le_sum (fun k _ ↦ (hn_pos t ht k).le)
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)).trans (hsum_le_G ht.1 (n t) (hn_pos t ht))
      dsimp [lyapStateBound]
      linarith [le_max_right (f 0 * Real.exp (1 / r)) (lyapDissipationBound E₀ m n₀ f r)]
  · have hdiss_pos_c := S.continuousOn_relDissipation E₀ m hf Icc_subset_Ici_self hcont hn_pos
    have hH'_cont : ContinuousOn (fun s ↦ -H' s) (Set.Icc 0 T) := by
      have hpert : ContinuousOn (fun s ↦ ∑ j ∈ Finset.univ.erase (0 : Fin N),
          (m j / m 0) * n s j * (derivWithin f (Set.Ici 0) s / f s)) (Set.Icc 0 T) :=
        continuousOn_finset_sum_real fun j _ ↦
          (continuousOn_const.mul ((continuous_apply j).comp_continuousOn hcont)).mul
            ((hf.continuousOn_derivWithin.mono Icc_subset_Ici_self).div
              (hf.continuousOn.mono Icc_subset_Ici_self) fun _ hs ↦ (hf.pos hs.1).ne')
      exact (((hdiss_pos_c.sub hpert).sub ((by fun_prop : ContinuousOn
        (fun s ↦ c₁ * Real.exp (-r * s)) _).mul hG_cont)).mul hw_cont).neg
    have hint1 := hdiss_pos_c.neg.intervalIntegrable_of_Icc (μ := volume) hT
    have hint2 := hH'_cont.intervalIntegrable_of_Icc (μ := volume) hT
    have hmono_int : ∫ s in (0 : ℝ)..T, (-S.relDissipation (signalEnergy E₀ m f s) (n s)) ≤
        ∫ s in (0 : ℝ)..T, (-H' s) :=
      intervalIntegral.integral_mono_on hT hint1 hint2 fun s hs ↦ by
        have h1 := mul_le_mul_of_nonneg_left (hw_ge_one s hs.1)
          (neg_nonneg.mpr (S.relDissipation_nonpos (E := signalEnergy E₀ m f s) (hn_pos s hs)))
        rw [mul_one, neg_mul] at h1; linarith [hH'_le s hs]
    have hftc : ∫ s in (0 : ℝ)..T, (-H' s) = -H T - -H 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun s ↦ -H s) hT
        (hG_cont.mul hw_cont).neg (fun s hs ↦ ((hH_deriv s (Set.Ioo_subset_Icc_self hs)).hasDerivAt
          (Icc_mem_nhds hs.1 hs.2)).neg) hint2
    linarith [hH0, hmono_int, hftc, mul_nonneg (hG_nn T ⟨hT, le_rfl⟩)
      (Real.exp_pos ((c₁ / r) * Real.exp (-r * T))).le]
private lemma signalling_lyapunov_setup (hdb : S.SatisfiesDetailedBalance)
    (hm : ∃ m ∈ S.conservationSpace, m 0 ≠ 0) {f : ℝ → ℝ} (hf : IsSignal f) {n₀ : Fin N → ℝ}
    (hn₀_pos : ∀ j, 0 < n₀ j) (hn₀_zero : n₀ 0 = f 0) :
    ∃ (E₀ m : Fin N → ℝ) (r : ℝ), S.IsEnergy E₀ ∧ E₀ 0 = -Real.log (f 0) ∧
      m ∈ S.conservationSpace ∧ 0 < m 0 ∧ 0 < r ∧
      (∀ t ≥ 0, |derivWithin f (Set.Ici 0) t / f t| < Real.exp (-r * t)) ∧
      0 < lyapStateBound E₀ m n₀ f r ∧ 0 ≤ lyapDissipationBound E₀ m n₀ f r ∧
      (∀ j, n₀ j ≤ lyapStateBound E₀ m n₀ f r - 1) ∧
      ∀ {T : ℝ} {n : ℝ → Fin N → ℝ}, S.IsLocalSignallingSol f T n → n 0 = n₀ →
        (∀ t ∈ Set.Icc 0 T, ∀ j, 0 < n t j ∧ n t j ≤ lyapStateBound E₀ m n₀ f r - 1) ∧
          ∫ s in (0 : ℝ)..T, (-S.relDissipation (signalEnergy E₀ m f s) (n s)) ≤
            lyapDissipationBound E₀ m n₀ f r := by
  obtain ⟨E₀, hE₀, hE₀_zero⟩ := S.exists_isEnergy_apply_zero hdb hm (-Real.log (f 0))
  obtain ⟨m, hm_mem, hm_pos⟩ := S.exists_conservation_pos_zero hm
  obtain ⟨_, _, ⟨r, hr, hlog⟩, _⟩ := (isSignal_def f).mp hf
  obtain ⟨hM_pos, hD_nn, hn₀_bd, hloc⟩ := S.localSignalling_lyapunov_bound hdb.isBidirectional hE₀
    hE₀_zero hm_mem hm_pos hf hr hlog hn₀_pos hn₀_zero
  exact ⟨E₀, m, r, hE₀, hE₀_zero, hm_mem, hm_pos, hr, hlog, hM_pos, hD_nn, hn₀_bd, hloc⟩
/-- Uniform boundedness of positive signalling trajectories on $[0, \infty)$. -/
theorem signalling_bounded (hdb : S.SatisfiesDetailedBalance)
    (hm : ∃ m ∈ S.conservationSpace, m 0 ≠ 0) {f : ℝ → ℝ} (hf : IsSignal f) {n : ℝ → Fin N → ℝ}
    (hn : S.IsSignallingSolution f n) (hn0 : ∀ j, 0 < n 0 j) :
    ∃ M > 0, ∀ t ≥ 0, ∀ j, n t j ≤ M := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hM_pos, _, _, hloc⟩ := S.signalling_lyapunov_setup hdb hm hf
    hn0 (((S.isSignallingSolution_def f n).mp hn).2.1 0 le_rfl)
  exact ⟨_, hM_pos, fun t ht j ↦ by linarith [((hloc (hn.toLocal S ht) rfl).1 t ⟨ht, le_rfl⟩ j).2]⟩
/-- Square-integrability of every reduced reaction flux $J_R(n(t))$ on $[0, \infty)$. -/
theorem signalling_flux_sq_integrable (hdb : S.SatisfiesDetailedBalance)
    (hm : ∃ m ∈ S.conservationSpace, m 0 ≠ 0) {f : ℝ → ℝ} (hf : IsSignal f) {n : ℝ → Fin N → ℝ}
    (hn : S.IsSignallingSolution f n) (hn0 : ∀ j, 0 < n 0 j) {R : Fin N → ℤ}
    (hR : R ∈ S.reducedReactions) :
    IntegrableOn (fun t ↦ (S.reactionFlux R (n t)) ^ 2) (Set.Ici 0) volume := by
  obtain ⟨E₀, m, r, hE₀, _, hm_mem, hm_pos, hr, hlog, hM_pos, _, _, hloc⟩ :=
    S.signalling_lyapunov_setup hdb hm hf hn0
      (((S.isSignallingSolution_def f n).mp hn).2.1 0 le_rfl)
  let M_glob := lyapStateBound E₀ m (n 0) f r; let D_bound := lyapDissipationBound E₀ m (n 0) f r
  have hn_pos : ∀ t ≥ 0, ∀ i, 0 < n t i := fun _ ht i ↦
    S.signalling_solution_pos_of_pos_init hf hn hn0 ht i
  have hn_le : ∀ t ≥ 0, ∀ i, n t i ≤ M_glob := fun t ht i ↦ by
    linarith [((hloc (hn.toLocal S ht) rfl).1 t ⟨ht, le_rfl⟩ i).2]
  have hdiss_cont := S.continuousOn_relDissipation E₀ m hf Subset.rfl
    ((S.isSignallingSolution_def f n).mp hn).1 hn_pos
  have hdiss_int : IntegrableOn
      (fun t ↦ -S.relDissipation (signalEnergy E₀ m f t) (n t)) (Set.Ici 0) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (b := id) D_bound 0 (fun T ↦ ?_)
      tendsto_id ?_
    · rcases le_or_gt 0 T with hT | hT
      · exact ((hdiss_cont.neg.mono Icc_subset_Ici_self).integrableOn_Icc).mono_set
          Ioc_subset_Icc_self
      · rw [id, Ioc_eq_empty (not_lt.mpr hT.le)]; exact integrableOn_empty
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      change ∫ s in (0 : ℝ)..T, ‖-S.relDissipation (signalEnergy E₀ m f s) (n s)‖ ≤ D_bound
      rw [intervalIntegral.integral_congr fun s hs ↦ Real.norm_of_nonneg
        (neg_nonneg.mpr (S.relDissipation_nonpos (hn_pos s ((uIcc_of_le hT ▸ hs).1))))]
      exact (hloc (hn.toLocal S hT) rfl).2
  let Emax : ℝ := ∑ i : Fin N, (|E₀ i| + |m i| / m 0 * (1 / r))
  let Umax : ℝ := M_glob * Real.exp Emax; have hUmax_pos := mul_pos hM_pos (Real.exp_pos Emax)
  let Wmax : ℝ := ∏ i ∈ initialSet R, Real.exp Emax ^ (-R i).toNat
  let ABmax : ℝ := (∏ i ∈ initialSet R, Umax ^ (-R i).toNat) + ∏ i ∈ finalSet R, Umax ^ (R i).toNat
  let CR : ℝ := S.rate R * Wmax * (ABmax / 2)
  have hWmax_nn : 0 ≤ Wmax := Finset.prod_nonneg fun _ _ ↦ pow_nonneg (Real.exp_pos _).le _
  have hrate_pos := S.rate_pos R (S.reducedReactions_subset hR)
  have hCR_nn : 0 ≤ CR := by positivity
  refine (hdiss_int.const_mul CR).mono' ((((S.continuous_reactionFlux R).pow 2).comp_continuousOn
    ((S.isSignallingSolution_def f n).mp hn).1).aestronglyMeasurable measurableSet_Ici) ?_
  rw [ae_restrict_iff' measurableSet_Ici]; refine Eventually.of_forall fun t ht ↦ ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  let Et := signalEnergy E₀ m f t; let u : Fin N → ℝ := fun i ↦ n t i * Real.exp (Et i)
  have hu_pos : ∀ i, 0 < u i := fun i ↦ mul_pos (hn_pos t ht i) (Real.exp_pos _)
  have hE_le : ∀ i : Fin N, |Et i| ≤ Emax := fun i ↦
    (signalEnergy_abs_le E₀ hm_pos hf hr hlog ht i).trans (Finset.single_le_sum
      (f := fun k ↦ |E₀ k| + |m k| / m 0 * (1 / r)) (fun _ _ ↦ by positivity) (Finset.mem_univ i))
  have hu_le : ∀ i : Fin N, u i ≤ Umax := fun i ↦ mul_le_mul (hn_le t ht i)
    (Real.exp_le_exp.mpr ((le_abs_self _).trans (hE_le i))) (Real.exp_pos _).le hM_pos.le
  have hw_le : energyWeight R Et ≤ Wmax := by
    rw [energyWeight_def, reactantMonomial_def]; exact finset_prod_pow_le _
      (fun _ _ ↦ (Real.exp_pos _).le) fun i _ ↦ Real.exp_le_exp.mpr ((neg_le_abs _).trans (hE_le i))
  have hAB_le : reactantMonomial R u + productMonomial R u ≤ ABmax := by
    dsimp [ABmax]; rw [reactantMonomial_def, productMonomial_def]
    exact add_le_add (finset_prod_pow_le _ (fun i _ ↦ (hu_pos i).le) fun i _ ↦ hu_le i)
      (finset_prod_pow_le _ (fun i _ ↦ (hu_pos i).le) fun i _ ↦ hu_le i)
  have ha := reactantMonomial_pos R hu_pos; have hb := productMonomial_pos R hu_pos
  have hsingle : S.rate R * energyWeight R Et * (-((reactantMonomial R u - productMonomial R u) *
        Real.log (productMonomial R u / reactantMonomial R u))) ≤ -S.relDissipation Et (n t) := by
    rw [S.relDissipation_def, ← Finset.sum_neg_distrib]
    exact (Finset.single_le_sum (fun R' hR' ↦ neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (S.rate_pos R' (S.reducedReactions_subset hR')).le (energyWeight_pos R' Et).le)
      (dissipation_term_nonpos (reactantMonomial_pos R' hu_pos)
        (productMonomial_pos R' hu_pos)))) hR).trans_eq' (by ring)
  calc (S.reactionFlux R (n t)) ^ 2
      = (S.rate R * energyWeight R Et * ((reactantMonomial R u + productMonomial R u) / 2)) *
          (S.rate R * energyWeight R Et * (2 * (reactantMonomial R u - productMonomial R u) ^ 2 /
            (reactantMonomial R u + productMonomial R u))) := by
        rw [S.reactionFlux_eq_of_isEnergy hdb.isBidirectional (S.isEnergy_signalEnergy hE₀ hm_mem
          f t) hR (n t)]; field_simp [(add_pos ha hb).ne']; ring
    _ ≤ CR * (S.rate R * energyWeight R Et * ((reactantMonomial R u - productMonomial R u) *
          Real.log (reactantMonomial R u / productMonomial R u))) :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hw_le hrate_pos.le)
            (div_le_div_of_nonneg_right hAB_le two_pos.le) (by positivity)
            (mul_nonneg hrate_pos.le hWmax_nn))
          (mul_le_mul_of_nonneg_left (two_mul_sq_div_add_le_sub_mul_log_div ha hb)
            (mul_nonneg hrate_pos.le (energyWeight_pos R Et).le))
          (mul_nonneg (mul_nonneg hrate_pos.le (energyWeight_pos R Et).le) (by positivity)) hCR_nn
    _ = CR * (S.rate R * energyWeight R Et * (-((reactantMonomial R u - productMonomial R u) *
          Real.log (productMonomial R u / reactantMonomial R u)))) := by
        congr 2; rw [Real.log_div ha.ne' hb.ne', Real.log_div hb.ne' ha.ne']; ring
    _ ≤ CR * (-S.relDissipation Et (n t)) := mul_le_mul_of_nonneg_left hsingle hCR_nn
/-- Barbalat vanishing of every reduced reaction flux $J_R(n(t)) \to 0$ as $t \to \infty$. -/
theorem signalling_flux_tendsto_zero (hdb : S.SatisfiesDetailedBalance)
    (hm : ∃ m ∈ S.conservationSpace, m 0 ≠ 0) {f : ℝ → ℝ} (hf : IsSignal f) {n : ℝ → Fin N → ℝ}
    (hn : S.IsSignallingSolution f n) (hn0 : ∀ j, 0 < n 0 j) {R : Fin N → ℤ}
    (hR : R ∈ S.reducedReactions) : Tendsto (fun t ↦ S.reactionFlux R (n t)) atTop (𝓝 0) := by
  obtain ⟨M, hM_pos, hn_le⟩ := S.signalling_bounded hdb hm hf hn hn0
  have hn_pos : ∀ {t}, 0 ≤ t → ∀ j, 0 < n t j := fun ht j ↦
    S.signalling_solution_pos_of_pos_init hf hn hn0 ht j
  obtain ⟨r, hr, hf_bds⟩ := hf.bounds; obtain ⟨hcont, hsig, hderiv⟩ :=
    (S.isSignallingSolution_def f n).mp hn
  have hmem_box : ∀ t ≥ 0, n t ∈ Metric.closedBall (0 : Fin N → ℝ) M := fun t ht ↦
    mem_closedBall_of_pos_le hM_pos.le (hn_pos ht) (hn_le t ht)
  obtain ⟨B_drift, hB_drift⟩ := (isCompact_closedBall (0 : Fin N → ℝ)
    M).exists_bound_of_continuousOn S.continuous_drift.continuousOn
  let C_lip : ℝ := max (f 0 * Real.exp (1 / r)) (max B_drift 0)
  let n' : ℝ → Fin N → ℝ := fun s i ↦ if i = 0 then derivWithin f (Set.Ici 0) s else S.drift (n s) i
  have hn'_cont : ContinuousOn n' (Set.Ici 0) := continuousOn_pi.mpr fun i ↦ by
    by_cases hi : i = 0
    · subst hi; simpa [n'] using hf.continuousOn_derivWithin
    · rw [show (fun s ↦ n' s i) = fun s ↦ S.drift (n s) i from funext fun _ ↦ ite_eq_right hi]
      exact ((continuous_apply i).comp S.continuous_drift).comp_continuousOn hcont
  have hn_deriv : ∀ s > 0, HasDerivAt n (n' s) s := fun s hs ↦ hasDerivAt_pi.mpr fun i ↦ by
    by_cases hi : i = 0
    · subst hi; simpa [n'] using ((hf.hasDerivWithinAt hs.le).congr (fun τ hτ ↦ hsig τ hτ)
        (hsig s hs.le)).hasDerivAt (Ici_mem_nhds hs)
    · simpa [n', hi] using (hderiv i hi s hs.le).hasDerivAt (Ici_mem_nhds hs)
  have hn'_norm : ∀ s ≥ 0, ‖n' s‖ ≤ C_lip := fun s hs ↦
    (pi_norm_le_iff_of_nonneg (le_max_of_le_right (le_max_right _ _))).mpr fun i ↦ by
      by_cases hi : i = 0
      · subst hi; simp only [n', ite_eq_left rfl, Real.norm_eq_abs]
        exact ((hf_bds s hs).2.2.trans (mul_le_of_le_one_right (mul_pos (hf.pos le_rfl)
          (Real.exp_pos _)).le (Real.exp_le_one_iff.mpr (by nlinarith)))).trans (le_max_left _ _)
      · simp only [n', ite_eq_right hi]
        exact ((norm_le_pi_norm (S.drift (n s)) i).trans (hB_drift (n s) (hmem_box s hs))).trans
          ((le_max_left _ _).trans (le_max_right _ _))
  have hsq_lim := ODE.tendsto_zero_of_integrableOn_of_uniformContinuousOn
    (S.signalling_flux_sq_integrable hdb hm hf hn hn0 hR)
    (((isCompact_closedBall (0 : Fin N → ℝ) M).uniformContinuousOn_of_continuous
      ((S.continuous_reactionFlux R).pow 2).continuousOn).comp
      (ODE.uniformContinuousOn_of_hasDerivWithinAt_add (ξ := 0) (ν := n') hcont
        (fun s hs ↦ by simpa using (hn_deriv s hs).hasDerivWithinAt (s := Set.Ioi s))
        integrableOn_zero (memLp_top_of_bound (hn'_cont.aestronglyMeasurable measurableSet_Ici)
          C_lip ((ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall hn'_norm))))
      hmem_box)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hrt := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hsq_lim
  rw [Real.sqrt_zero] at hrt
  exact hrt.congr fun t ↦ by rw [Function.comp_apply, Real.sqrt_sq_eq_abs, ← Real.norm_eq_abs]
/-- Global existence, uniqueness, and positivity of signalling solutions on $[0, \infty)$. -/
theorem exists_unique_signallingSolution (hdb : S.SatisfiesDetailedBalance)
    (hm : ∃ m ∈ S.conservationSpace, m 0 ≠ 0) {f : ℝ → ℝ} (hf : IsSignal f) {n₀ : Fin N → ℝ}
    (hn₀_pos : ∀ j, 0 < n₀ j) (hn₀_zero : n₀ 0 = f 0) :
    ∃ n : ℝ → Fin N → ℝ, n 0 = n₀ ∧ S.IsSignallingSolution f n ∧ (∀ t ≥ 0, ∀ j, 0 < n t j) ∧
      ∀ n' : ℝ → Fin N → ℝ, n' 0 = n₀ → S.IsSignallingSolution f n' → ∀ t ≥ 0, n' t = n t := by
  obtain ⟨E₀, m, r, _, _, _, _, _, _, hM_pos, _, hn₀_bd, hloc⟩ :=
    S.signalling_lyapunov_setup hdb hm hf hn₀_pos hn₀_zero
  let M_glob := lyapStateBound E₀ m n₀ f r; let B : ℝ := M_glob + 1
  let FreeIdx := {i : Fin N // i ≠ 0}; have hB_nn : 0 ≤ B := by dsimp [B]; linarith
  let assemble : ℝ → (FreeIdx → ℝ) → (Fin N → ℝ) :=
    fun t u j ↦ if hj : j = 0 then f t else u ⟨j, hj⟩
  let clampVec : (Fin N → ℝ) → (Fin N → ℝ) := fun z j ↦ max (-B) (min B (z j))
  have hclamp_mem : ∀ z, clampVec z ∈ Metric.closedBall (0 : Fin N → ℝ) B := fun z ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hB_nn]
    intro j; rw [Real.norm_eq_abs]; exact clampCoord_abs_le hB_nn (z j)
  obtain ⟨K, hK⟩ := S.locallyLipschitz_drift.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : Fin N → ℝ) B)
  let v : ℝ → (FreeIdx → ℝ) → (FreeIdx → ℝ) := fun t u i ↦ S.drift (clampVec (assemble t u)) i.1
  have hv_cont : ∀ u : FreeIdx → ℝ, ContinuousOn (fun t ↦ v t u) (Set.Ici 0) := fun u ↦
    continuousOn_pi.mpr fun i ↦ ((continuous_apply i.1).comp S.continuous_drift).comp_continuousOn
      (continuousOn_pi.mpr fun j ↦ by
        by_cases hj : j = 0
        · subst hj; rw [show (fun t ↦ clampVec (assemble t u) 0) =
            fun t ↦ max (-B) (min B (f t)) by ext t; simp [clampVec, assemble]]
          exact (continuous_const.max (continuous_const.min continuous_id)).comp_continuousOn
            hf.continuousOn
        · simpa [clampVec, assemble, hj] using continuousOn_const)
  have hv_lip : ∀ t ∈ Set.Ici (0 : ℝ), ∀ u w : FreeIdx → ℝ,
      ‖v t u - v t w‖ ≤ (K : ℝ) * ‖u - w‖ := fun t _ u w ↦ by
    have hdist_clamp : ‖clampVec (assemble t u) - clampVec (assemble t w)‖ ≤ ‖u - w‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ by
        rw [Pi.sub_apply, Real.norm_eq_abs]; refine (clampCoord_sub_abs_le B _ _).trans ?_
        by_cases hj : j = 0
        · simp [assemble, hj]
        · simpa [assemble, hj, Real.norm_eq_abs] using norm_le_pi_norm (u - w) ⟨j, hj⟩
    have hdr : ‖S.drift (clampVec (assemble t u)) - S.drift (clampVec (assemble t w))‖ ≤
        (K : ℝ) * ‖clampVec (assemble t u) - clampVec (assemble t w)‖ := by
      simpa [dist_eq_norm] using hK.dist_le_mul _ (hclamp_mem _) _ (hclamp_mem _)
    exact (pi_norm_le_iff_of_nonneg (mul_nonneg K.2 (norm_nonneg _))).mpr fun i ↦
      (norm_le_pi_norm _ i.1).trans (hdr.trans (mul_le_mul_of_nonneg_left hdist_clamp K.2))
  obtain ⟨x, hx⟩ := ODE.exists_isGlobalODESolutionIci (L := fun _ ↦ (K : ℝ))
    continuousOn_const hv_cont hv_lip (fun i : FreeIdx ↦ n₀ i.1)
  obtain ⟨hx_cont, hx_zero, hx_deriv⟩ := ODE.isGlobalODESolutionIci_iff.mp hx
  let n : ℝ → Fin N → ℝ := fun t ↦ assemble t (x t); have hn_zero : n 0 = n₀ := by
    ext j; by_cases hj : j = 0 <;> simp [n, assemble, hj, hn₀_zero, hx_zero]
  have hn_cont : ContinuousOn n (Set.Ici 0) := continuousOn_pi.mpr fun j ↦ by
    by_cases hj : j = 0
    · subst hj; simpa [n, assemble] using hf.continuousOn
    · simpa [n, assemble, hj] using (continuousOn_pi.mp hx_cont) ⟨j, hj⟩
  have hn_bound : ∀ t ≥ 0, ‖n t‖ < M_glob := by
    by_contra hbad_ex; push Not at hbad_ex; obtain ⟨t₁, ht₁, ht₁_ge⟩ := hbad_ex
    let badSet : Set ℝ := Set.Icc 0 t₁ ∩ (fun s ↦ ‖n s‖) ⁻¹' Set.Ici M_glob; let T := sInf badSet
    have hnorm_cont : ContinuousOn (fun s ↦ ‖n s‖) (Set.Icc 0 t₁) :=
      continuous_norm.comp_continuousOn (hn_cont.mono Icc_subset_Ici_self)
    have hT_mem : T ∈ badSet := (hnorm_cont.preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Ici).csInf_mem ⟨t₁, ⟨ht₁, le_rfl⟩, ht₁_ge⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
    have hn0_le : ‖n 0‖ ≤ M_glob - 1 := by
      rw [hn_zero, ← dist_zero_right]; exact Metric.mem_closedBall.mp
        (mem_closedBall_of_pos_le (by linarith [hn₀_pos 0, hn₀_bd 0]) hn₀_pos hn₀_bd)
    have hT_pos : 0 < T := lt_of_le_of_ne hT_mem.1.1 fun h0 ↦ by
      rw [← h0] at hT_mem; linarith [show M_glob ≤ ‖n 0‖ from hT_mem.2]
    have hIco_le : ∀ s ∈ Set.Ico 0 T, ‖n s‖ ≤ M_glob := fun s hs ↦ le_of_not_ge fun hge ↦
      not_le_of_gt hs.2 (csInf_le ⟨0, fun _ hu ↦ hu.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hT_mem.1.2⟩, hge⟩)
    have hT_le : ‖n T‖ ≤ M_glob := (closure_minimal (s := Set.Ico 0 T)
      (t := Set.Icc 0 t₁ ∩ (fun s ↦ ‖n s‖) ⁻¹' Set.Iic M_glob)
      (fun s hs ↦ ⟨⟨hs.1, hs.2.le.trans hT_mem.1.2⟩, hIco_le s hs⟩)
      (hnorm_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      (by rw [closure_Ico hT_pos.ne]; exact ⟨hT_pos.le, le_rfl⟩)).2
    have hlocT : S.IsLocalSignallingSol f T n :=
      ⟨hT_pos.le, hn_cont.mono Icc_subset_Ici_self, fun s _ ↦ by simp [n, assemble],
        fun i hi s hs ↦ by
          have h1 : ‖n s‖ ≤ M_glob := hs.2.eq_or_lt.elim (· ▸ hT_le) (fun h ↦ hIco_le s ⟨hs.1, h⟩)
          have hclamp : clampVec (n s) = n s := funext fun j ↦ clampCoord_eq_of_abs_le
            ((Real.norm_eq_abs _ ▸ norm_le_pi_norm (n s) j).trans (by dsimp [B]; linarith))
          rw [← show v s (x s) ⟨i, hi⟩ = S.drift (n s) i by dsimp [v, n]; rw [hclamp]]
          simpa [n, assemble, hi] using hasDerivWithinAt_pi.mp
            ((hx_deriv s hs.1).mono (Icc_subset_Ici_self : Set.Icc 0 T ⊆ Set.Ici 0)) ⟨i, hi⟩⟩
    have hbT := (hloc hlocT hn_zero).1 T ⟨hT_pos.le, le_rfl⟩
    have hT_strict : ‖n T‖ ≤ M_glob - 1 := by
      rw [← dist_zero_right]; exact Metric.mem_closedBall.mp (mem_closedBall_of_pos_le
        (by linarith [(hbT 0).1, (hbT 0).2]) (fun j ↦ (hbT j).1) fun j ↦ (hbT j).2)
    have hT_ge : M_glob ≤ ‖n T‖ := hT_mem.2; linarith
  have hsol : S.IsSignallingSolution f n := (S.isSignallingSolution_def f n).mpr
    ⟨hn_cont, fun t _ ↦ by simp [n, assemble], fun i hi t ht ↦ by
      have hclamp : clampVec (n t) = n t := funext fun j ↦ clampCoord_eq_of_abs_le
        ((Real.norm_eq_abs _ ▸ norm_le_pi_norm (n t) j).trans
          (by dsimp [B]; linarith [hn_bound t ht]))
      rw [← show v t (x t) ⟨i, hi⟩ = S.drift (n t) i by dsimp [v, n]; rw [hclamp]]
      simpa [n, assemble, hi] using hasDerivWithinAt_pi.mp (hx_deriv t ht) ⟨i, hi⟩⟩
  exact ⟨n, hn_zero, hsol,
    fun t ht j ↦ S.signalling_solution_pos_of_pos_init hf hsol (hn_zero ▸ hn₀_pos) ht j,
    fun n' hn'0 hn' t ht ↦ S.signalling_solution_unique hn' hsol (hn'0.trans hn_zero.symm) ht⟩
/-- Uniqueness of the energy $E$ solving the flux-conservation balance identity. -/
theorem unique_energy_of_flux_balance (hbi : S.IsBidirectional) {E₁ E₂ n₀ : Fin N → ℝ} {Jbar : ℝ}
    (hE₁ : S.IsEnergy E₁) (hE₂ : S.IsEnergy E₂)
    (hb₁ : ∀ m ∈ S.conservationSpace, m ⬝ᵥ (fun i ↦ Real.exp (-E₁ i)) - m ⬝ᵥ n₀ = m 0 * Jbar)
    (hb₂ : ∀ m ∈ S.conservationSpace, m ⬝ᵥ (fun i ↦ Real.exp (-E₂ i)) - m ⬝ᵥ n₀ = m 0 * Jbar) :
    E₁ = E₂ := eq_of_sub_dotProduct_exp_neg_eq (by
  have hm := S.isEnergy_sub_mem_conservationSpace hbi hE₁ hE₂
  linarith [hb₁ (E₁ - E₂) hm, hb₂ (E₁ - E₂) hm])
/-- Uniqueness of the steady-state energy $E$ in a signal-free conservation class given $E(0)$. -/
theorem unique_energy_of_signal_limit (hbi : S.IsBidirectional) {E₁ E₂ : Fin N → ℝ}
    (hE₁ : S.IsEnergy E₁) (hE₂ : S.IsEnergy E₂) (h0 : E₁ 0 = E₂ 0)
    (hcons : ∀ m' ∈ S.conservationSpace, m' 0 = 0 →
      m' ⬝ᵥ (fun i ↦ Real.exp (-E₁ i)) = m' ⬝ᵥ (fun i ↦ Real.exp (-E₂ i))) : E₁ = E₂ :=
  eq_of_sub_dotProduct_exp_neg_eq
    (hcons (E₁ - E₂) (S.isEnergy_sub_mem_conservationSpace hbi hE₁ hE₂) (sub_eq_zero.mpr h0))
private lemma omegaLimitSet_properties (hdb : S.SatisfiesDetailedBalance)
    (hm : ∃ m ∈ S.conservationSpace, m 0 ≠ 0) {f : ℝ → ℝ} (hf : IsSignal f) {nbar : ℝ}
    (hf_lim : Tendsto f atTop (𝓝 nbar)) {n₀ : Fin N → ℝ} (hn₀_pos : ∀ j, 0 < n₀ j)
    {n : ℝ → Fin N → ℝ} (hn : S.IsSignallingSolution f n) (hn0 : n 0 = n₀) {y : Fin N → ℝ}
    (hy : y ∈ ODE.omegaLimitSet n) :
    (∀ j, 0 ≤ y j) ∧ y 0 = nbar ∧ (∀ R ∈ S.reducedReactions, S.reactionFlux R y = 0) ∧
      ∀ m' ∈ S.conservationSpace, m' 0 = 0 → m' ⬝ᵥ y = m' ⬝ᵥ n₀ := by
  obtain ⟨tk, htk_ge, htk_top, htk_lim⟩ := (ODE.mem_omegaLimitSet_iff_exists_seq_ge 0).mp hy
  obtain ⟨_, hsig, _⟩ := (S.isSignallingSolution_def f n).mp hn
  refine ⟨fun j ↦ ge_of_tendsto ((tendsto_pi_nhds.mp htk_lim) j) (Eventually.of_forall fun k ↦
      (S.signalling_solution_pos_of_pos_init hf hn (hn0 ▸ hn₀_pos) (htk_ge k) j).le),
    tendsto_nhds_unique ((tendsto_pi_nhds.mp htk_lim) 0)
      ((hf_lim.comp htk_top).congr fun k ↦ (hsig (tk k) (htk_ge k)).symm),
    fun R hR ↦ tendsto_nhds_unique (((S.continuous_reactionFlux R).tendsto y).comp htk_lim)
      ((S.signalling_flux_tendsto_zero hdb hm hf hn (hn0 ▸ hn₀_pos) hR).comp htk_top),
    fun m' hm' hm'0 ↦ tendsto_nhds_unique (((continuous_dotProduct m').tendsto y).comp htk_lim)
      ((tendsto_const_nhds (x := m' ⬝ᵥ n₀)).congr fun k ↦ by
        simp only [Function.comp_apply]
        rw [S.signalling_conservation_zero_signal hn hm' hm'0 (htk_ge k), hn0])⟩
/-- In a detailed-balanced system with $\exists m \in \mathcal{M},\, m(0) \neq 0$, any positive
trajectory with positive $\omega$-limit set converges to the unique flux-balanced $e^{-E}$. -/
theorem prop_signalling_convergence (hdb : S.SatisfiesDetailedBalance)
    (hm : ∃ m ∈ S.conservationSpace, m 0 ≠ 0) {f : ℝ → ℝ} (hf : IsSignal f) {nbar : ℝ}
    (hf_lim : Tendsto f atTop (𝓝 nbar)) {n₀ : Fin N → ℝ} (hn₀_pos : ∀ j, 0 < n₀ j)
    {n : ℝ → Fin N → ℝ} (hn : S.IsSignallingSolution f n) (hn0 : n 0 = n₀)
    (hpers : ∀ y ∈ ODE.omegaLimitSet n, ∀ j, 0 < y j) :
    ∃ E : Fin N → ℝ, ∃ Jbar : ℝ, S.IsEnergy E ∧ Tendsto n atTop (𝓝 (fun i ↦ Real.exp (-E i))) ∧
      Tendsto (fun T ↦ ∫ s in (0 : ℝ)..T, S.externalFlux f n s) atTop (𝓝 Jbar) ∧
      (∀ m ∈ S.conservationSpace, m ⬝ᵥ (fun i ↦ Real.exp (-E i)) - m ⬝ᵥ n₀ = m 0 * Jbar) ∧
      Real.exp (-E 0) = nbar ∧ ∀ E' : Fin N → ℝ, S.IsEnergy E' →
        (∀ m ∈ S.conservationSpace, m ⬝ᵥ (fun i ↦ Real.exp (-E' i)) - m ⬝ᵥ n₀ = m 0 * Jbar) →
        E' = E := by
  have hbi := hdb.isBidirectional
  obtain ⟨M, hM_pos, hn_le⟩ := S.signalling_bounded hdb hm hf hn (hn0 ▸ hn₀_pos)
  have hcomp : IsCompact (closure (n '' Set.Ici 0)) :=
    (isCompact_closedBall (0 : Fin N → ℝ) M).of_isClosed_subset isClosed_closure (closure_minimal
      (fun _ ⟨t, ht, hx⟩ ↦ hx ▸ mem_closedBall_of_pos_le hM_pos.le
        (S.signalling_solution_pos_of_pos_init hf hn (hn0 ▸ hn₀_pos) ht) (hn_le t ht))
      Metric.isClosed_closedBall)
  obtain ⟨y₁, hy₁⟩ := ODE.nonempty_omegaLimitSet_of_isCompact_closure hcomp
  have hy_energy : ∀ y ∈ ODE.omegaLimitSet n, ∃ Ey : Fin N → ℝ, S.IsEnergy Ey ∧
      y = (fun i ↦ Real.exp (-Ey i)) ∧ Real.exp (-Ey 0) = nbar ∧
      ∀ m' ∈ S.conservationSpace, m' 0 = 0 →
        m' ⬝ᵥ (fun i ↦ Real.exp (-Ey i)) = m' ⬝ᵥ n₀ := fun y hy ↦ by
    obtain ⟨_, hy0, hy_flux, hy_cons⟩ :=
      S.omegaLimitSet_properties hdb hm hf hf_lim hn₀_pos hn hn0 hy
    obtain ⟨Ey, hEy, rfl⟩ := (S.isPositiveSteadyState_iff_exists_isEnergy hdb y).mp
      ((S.isPositiveSteadyState_def y).mpr ⟨hpers y hy, by
        rw [← S.fluxDrift_eq_drift hbi]; ext i; rw [S.fluxDrift_apply]
        exact Finset.sum_eq_zero fun R hR ↦ by rw [hy_flux R hR, mul_zero]⟩)
    exact ⟨Ey, hEy, rfl, hy0, hy_cons⟩
  obtain ⟨E, hE, _, hE0, hy₁_cons⟩ := hy_energy y₁ hy₁
  have hΩ_sub : ODE.omegaLimitSet n ⊆ {fun i ↦ Real.exp (-E i)} := fun y hy ↦ by
    obtain ⟨Ey, hEy, rfl, hEy0, hy_cons⟩ := hy_energy y hy
    simp [S.unique_energy_of_signal_limit hbi hEy hE
      (by linarith [Real.exp_injective (hEy0.trans hE0.symm)])
      fun m' hm' hm'0 ↦ (hy_cons m' hm' hm'0).trans (hy₁_cons m' hm' hm'0).symm]
  have hn_tendsto : Tendsto n atTop (𝓝 (fun i ↦ Real.exp (-E i))) :=
    Metric.tendsto_atTop.mpr fun ε hε ↦ eventually_atTop.mp <|
      ODE.eventually_mem_of_isOpen_of_isCompact_closure hcomp Metric.isOpen_ball
        (hΩ_sub.trans (singleton_subset_iff.mpr (Metric.mem_ball_self hε)))
  obtain ⟨m_ref, hm_ref, hm_ref_pos⟩ := S.exists_conservation_pos_zero hm
  let Jbar : ℝ := (m_ref ⬝ᵥ (fun i ↦ Real.exp (-E i)) - m_ref ⬝ᵥ n₀) / m_ref 0
  have hJ_tendsto : Tendsto (fun T ↦ ∫ s in (0 : ℝ)..T, S.externalFlux f n s) atTop (𝓝 Jbar) :=
    ((((continuous_dotProduct m_ref).tendsto _).comp hn_tendsto |>.sub_const
      (m_ref ⬝ᵥ n₀)).div_const (m_ref 0)).congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      have hc := S.signalling_conservation_integral hf hn hm_ref hT
      rw [hn0] at hc; exact (div_eq_iff hm_ref_pos.ne').mpr (hc.trans (mul_comm _ _)))
  have hbal : ∀ m ∈ S.conservationSpace,
      m ⬝ᵥ (fun i ↦ Real.exp (-E i)) - m ⬝ᵥ n₀ = m 0 * Jbar := fun m hm_mem ↦
    tendsto_nhds_unique ((((continuous_dotProduct m).tendsto _).comp hn_tendsto).sub_const
      (m ⬝ᵥ n₀)) ((hJ_tendsto.const_mul (m 0)).congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      simpa [hn0] using (S.signalling_conservation_integral hf hn hm_mem hT).symm))
  exact ⟨E, Jbar, hE, hn_tendsto, hJ_tendsto, hbal, hE0,
    fun E' hE' hb' ↦ S.unique_energy_of_flux_balance hbi hE' hE hb' hbal⟩
/-- Convergence to $e^{-E}$ when no boundary equilibrium satisfies $y(0) = \overline{n}_1$. -/
theorem prop_signalling_convergence_of_noBoundaryEquilibria (hdb : S.SatisfiesDetailedBalance)
    (hm : ∃ m ∈ S.conservationSpace, m 0 ≠ 0) {f : ℝ → ℝ} (hf : IsSignal f) {nbar : ℝ}
    (hf_lim : Tendsto f atTop (𝓝 nbar)) {n₀ : Fin N → ℝ} (hn₀_pos : ∀ j, 0 < n₀ j)
    {n : ℝ → Fin N → ℝ} (hn : S.IsSignallingSolution f n) (hn0 : n 0 = n₀)
    (hnoBdry : ∀ y : Fin N → ℝ, (∀ j, 0 ≤ y j) → y 0 = nbar →
      (∀ R ∈ S.reducedReactions, S.reactionFlux R y = 0) →
      (∀ m' ∈ S.conservationSpace, m' 0 = 0 → m' ⬝ᵥ y = m' ⬝ᵥ n₀) → ∀ j, 0 < y j) :
    ∃ E : Fin N → ℝ, ∃ Jbar : ℝ, S.IsEnergy E ∧ Tendsto n atTop (𝓝 (fun i ↦ Real.exp (-E i))) ∧
      Tendsto (fun T ↦ ∫ s in (0 : ℝ)..T, S.externalFlux f n s) atTop (𝓝 Jbar) ∧
      (∀ m ∈ S.conservationSpace, m ⬝ᵥ (fun i ↦ Real.exp (-E i)) - m ⬝ᵥ n₀ = m 0 * Jbar) ∧
      Real.exp (-E 0) = nbar ∧ ∀ E' : Fin N → ℝ, S.IsEnergy E' →
        (∀ m ∈ S.conservationSpace, m ⬝ᵥ (fun i ↦ Real.exp (-E' i)) - m ⬝ᵥ n₀ = m 0 * Jbar) →
        E' = E := S.prop_signalling_convergence hdb hm hf hf_lim hn₀_pos hn hn0 fun y hy ↦
    let ⟨hnn, hy0, hflux, hcons⟩ := S.omegaLimitSet_properties hdb hm hf hf_lim hn₀_pos hn hn0 hy
    hnoBdry y hnn hy0 hflux hcons
/-- Flux-balance identification given convergence to a positive steady state $N^*$. -/
theorem prop_signalling_convergence_of_tendsto_positiveSteadyState
    (hdb : S.SatisfiesDetailedBalance) (hm : ∃ m ∈ S.conservationSpace, m 0 ≠ 0) {f : ℝ → ℝ}
    (hf : IsSignal f) {nbar : ℝ} (hf_lim : Tendsto f atTop (𝓝 nbar)) {n₀ Nstar : Fin N → ℝ}
    (hn₀_pos : ∀ j, 0 < n₀ j) {n : ℝ → Fin N → ℝ} (hn : S.IsSignallingSolution f n)
    (hn0 : n 0 = n₀) (hNstar : S.IsPositiveSteadyState Nstar) (htend : Tendsto n atTop (𝓝 Nstar)) :
    ∃ E : Fin N → ℝ, ∃ Jbar : ℝ, S.IsEnergy E ∧ Nstar = (fun i ↦ Real.exp (-E i)) ∧
      Tendsto (fun T ↦ ∫ s in (0 : ℝ)..T, S.externalFlux f n s) atTop (𝓝 Jbar) ∧
      (∀ m ∈ S.conservationSpace, m ⬝ᵥ (fun i ↦ Real.exp (-E i)) - m ⬝ᵥ n₀ = m 0 * Jbar) ∧
      Real.exp (-E 0) = nbar ∧ ∀ E' : Fin N → ℝ, S.IsEnergy E' →
        (∀ m ∈ S.conservationSpace, m ⬝ᵥ (fun i ↦ Real.exp (-E' i)) - m ⬝ᵥ n₀ = m 0 * Jbar) →
        E' = E := by
  obtain ⟨E, Jbar, hE, hn_lim, hJ, hbal, hE0, huniq⟩ :=
    S.prop_signalling_convergence hdb hm hf hf_lim hn₀_pos hn hn0 fun y hy ↦ by
      rw [ODE.omegaLimitSet_eq_singleton_of_tendsto htend, Set.mem_singleton_iff] at hy
      exact hy ▸ ((S.isPositiveSteadyState_def Nstar).mp hNstar).1
  exact ⟨E, Jbar, hE, tendsto_nhds_unique htend hn_lim, hJ, hbal, hE0, huniq⟩
end KineticSystem

/-! ## Counterexamples Without Signal-Coupled Conservation or Interior Initialization -/

private lemma isSignal_const {c : ℝ} (hc : 0 < c) : IsSignal (fun _ ↦ c) :=
  (isSignal_def _).mpr ⟨contDiffOn_const, fun _ _ ↦ hc, ⟨1, one_pos, fun t ht ↦ by
    rw [(hasDerivWithinAt_const t (Set.Ici 0) c).derivWithin (uniqueDiffOn_Ici 0 t ht), zero_div,
      abs_zero]; exact Real.exp_pos _⟩, ⟨c, hc, tendsto_const_nhds⟩⟩
private lemma finset4_mem_forall {α : Type*} [DecidableEq α] {s : Finset α} {a b c d : α}
    (hR : s = {a, b, c, d}) {P : α → Prop} (ha : P a) (hb : P b) (hc : P c) (hd : P d) :
    ∀ x ∈ s, P x := fun _ hx ↦ by
  rw [hR] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> assumption
private lemma unitRate_detailedBalance {N : ℕ} (S : KineticSystem N) (hbi : S.IsBidirectional)
    (hrate : ∀ R, S.rate R = 1) : S.SatisfiesDetailedBalance :=
  (S.satisfiesDetailedBalance_def).mpr ⟨hbi, fun _ ↦ 1, fun _ ↦ one_pos, fun _ _ ↦ by
    simp [hrate, reactantMonomial_def, productMonomial_def]⟩
private lemma const_isSignallingSolution {N : ℕ} [NeZero N] (S : KineticSystem N) {c : ℝ}
    {n₀ : Fin N → ℝ} (h0 : n₀ 0 = c) (hdr : ∀ i ≠ 0, S.drift n₀ i = 0) :
    S.IsSignallingSolution (fun _ ↦ c) (fun _ ↦ n₀) :=
  (S.isSignallingSolution_def _ _).mpr ⟨continuousOn_const, fun _ _ ↦ h0, fun i hi t _ ↦ by
    rw [hdr i hi]; exact hasDerivWithinAt_const t (Set.Ici 0) (n₀ i)⟩
/-- Detailed-balanced system $(1)\rightleftarrows\emptyset$, $(2)\rightleftarrows(3)$:
$\mathcal{M} = \mathrm{span}\{(0, 1, 1)\} \neq \{0\}$, yet $m(0) = 0$ on $\mathcal{M}$. -/
def noSignalConservationSystem : KineticSystem 3 where
  reactions := {![-1, 0, 0], ![1, 0, 0], ![0, -1, 1], ![0, 1, -1]}; rate _ := 1
  reactions_nonempty := ⟨![-1, 0, 0], by simp⟩
  ne_zero_of_mem := finset4_mem_forall rfl (by decide) (by decide) (by decide) (by decide)
  species_active i := by fin_cases i <;>
    first | exact ⟨![-1, 0, 0], by simp, by decide⟩ | exact ⟨![0, -1, 1], by simp, by decide⟩
  rate_pos _ _ := one_pos
theorem noSignalConservationSystem_def : noSignalConservationSystem.reactions =
    {![-1, 0, 0], ![1, 0, 0], ![0, -1, 1], ![0, 1, -1]} ∧
    noSignalConservationSystem.rate = fun _ ↦ (1 : ℝ) := ⟨rfl, rfl⟩
/-- For `noSignalConservationSystem` along $n(t) = (2, 1, 1)$ with $f \equiv 2$,
$\int_0^T J_0^F = T \to \infty$ and $(2, 1, 1) \notin \{e^{-E} : S.\mathrm{IsEnergy}\,E\}$. -/
theorem erratum_prop_property1_no_signal_conservation :
    let S := noSignalConservationSystem; let n₀ : Fin 3 → ℝ := ![2, 1, 1]
    let f : ℝ → ℝ := fun _ ↦ 2; let n : ℝ → Fin 3 → ℝ := fun _ ↦ n₀
    S.SatisfiesDetailedBalance ∧ S.conservationSpace ≠ ⊥ ∧ (∀ j, 0 < n₀ j) ∧ IsSignal f ∧
      f 0 = n₀ 0 ∧ S.IsSignallingSolution f n ∧ n 0 = n₀ ∧ Tendsto n atTop (𝓝 n₀) ∧
      Tendsto (fun T ↦ ∫ s in (0 : ℝ)..T, S.externalFlux f n s) atTop atTop ∧
      ¬ ∃ E : Fin 3 → ℝ, S.IsEnergy E ∧ n₀ = fun i ↦ Real.exp (-E i) := by
  intro S n₀ f n
  have hS : S.reactions = {![-1, 0, 0], ![1, 0, 0], ![0, -1, 1], ![0, 1, -1]} := rfl
  have hbi : S.IsBidirectional := (S.isBidirectional_def).mpr (finset4_mem_forall hS
    (by rw [hS]; decide) (by rw [hS]; decide) (by rw [hS]; decide) (by rw [hS]; decide))
  have hm_ne : S.conservationSpace ≠ ⊥ := fun hbot ↦ by
    have hm : (![0, 1, 1] : Fin 3 → ℝ) ∈ S.conservationSpace := (S.mem_conservationSpace_iff).mpr
      (finset4_mem_forall hS (by simp [dotProduct, Fin.sum_univ_three])
        (by simp [dotProduct, Fin.sum_univ_three]) (by simp [dotProduct, Fin.sum_univ_three])
        (by simp [dotProduct, Fin.sum_univ_three]))
    rw [hbot, Submodule.mem_bot] at hm; exact absurd (congrFun hm 1) (by norm_num)
  have hdrift : S.drift n₀ = ![-1, 0, 0] := by
    ext i; rw [S.drift_apply]; dsimp [S, noSignalConservationSystem]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]; simp only [reactantMonomial_eq_prod_univ, Fin.prod_univ_three, n₀]
    fin_cases i <;> norm_num
  have hflux_int : Tendsto (fun T ↦ ∫ s in (0 : ℝ)..T, S.externalFlux f n s) atTop atTop :=
    tendsto_id.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      rw [intervalIntegral.integral_congr fun s hs ↦ by
        rw [S.externalFlux_def, (hasDerivWithinAt_const s (Set.Ici 0) (2 : ℝ)).derivWithin
          (uniqueDiffOn_Ici 0 s (uIcc_of_le hT ▸ hs).1),
          show S.drift (n s) 0 = -1 by rw [show n s = n₀ from rfl, hdrift]; rfl]]; norm_num)
  have hno_E : ¬ ∃ E : Fin 3 → ℝ, S.IsEnergy E ∧ n₀ = fun i ↦ Real.exp (-E i) :=
    fun ⟨E, hE, hnE⟩ ↦ by
      have hE0 := S.isEnergy_forall_reactions hbi hE
        (by rw [hS]; simp : (![1, 0, 0] : Fin 3 → ℤ) ∈ S.reactions)
      rw [S.reactionEnergy_def, Fin.sum_univ_three] at hE0
      have hval0 : (2 : ℝ) = Real.exp (-E 0) := by simpa [n₀] using congrFun hnE 0
      rw [show E 0 = 0 by simpa [S, noSignalConservationSystem] using hE0.symm, neg_zero,
        Real.exp_zero] at hval0; norm_num at hval0
  exact ⟨unitRate_detailedBalance S hbi fun _ ↦ rfl, hm_ne, fun j ↦ by fin_cases j <;> simp [n₀],
    isSignal_const two_pos, rfl,
    const_isSignallingSolution S rfl (fun i hi ↦ by rw [hdrift]; fin_cases i <;> simp_all),
    rfl, tendsto_const_nhds, hflux_int, hno_E⟩
/-- Closed connected system $(1)\rightleftarrows(2)$, $(2)+(3)\rightleftarrows 2(4)$, unit rates. -/
def boundaryEquilibriumSystem : KineticSystem 4 where
  reactions := {![-1, 1, 0, 0], ![1, -1, 0, 0], ![0, -1, -1, 2], ![0, 1, 1, -2]}; rate _ := 1
  reactions_nonempty := ⟨![-1, 1, 0, 0], by simp⟩
  ne_zero_of_mem := finset4_mem_forall rfl (by decide) (by decide) (by decide) (by decide)
  species_active i := by fin_cases i <;> first
    | exact ⟨![-1, 1, 0, 0], by simp, by decide⟩ | exact ⟨![0, -1, -1, 2], by simp, by decide⟩
  rate_pos _ _ := one_pos
theorem boundaryEquilibriumSystem_def : boundaryEquilibriumSystem.reactions =
    {![-1, 1, 0, 0], ![1, -1, 0, 0], ![0, -1, -1, 2], ![0, 1, 1, -2]} ∧
    boundaryEquilibriumSystem.rate = fun _ ↦ (1 : ℝ) := ⟨rfl, rfl⟩
/-- For `boundaryEquilibriumSystem` at boundary $n_0 = (1, 1, 0, 0) \in \mathbb{R}_*^4$ with
$f \equiv 1$, the constant trajectory $n(t) = (1, 1, 0, 0)$ never approaches $\{e^{-E}\}$. -/
theorem erratum_prop_property1_boundary_init :
    let S := boundaryEquilibriumSystem; let n₀ : Fin 4 → ℝ := ![1, 1, 0, 0]
    let f : ℝ → ℝ := fun _ ↦ 1; let n : ℝ → Fin 4 → ℝ := fun _ ↦ n₀
    S.IsClosed ∧ S.networkGraph.Connected ∧ (∃ m ∈ S.conservationSpace, 0 < m 0) ∧
      (∀ j, 0 ≤ n₀ j) ∧ IsSignal f ∧ f 0 = n₀ 0 ∧ S.IsSignallingSolution f n ∧ n 0 = n₀ ∧
      Tendsto n atTop (𝓝 n₀) ∧ ¬ ∃ E : Fin 4 → ℝ, n₀ = fun i ↦ Real.exp (-E i) := by
  intro S n₀ f n
  have hS : S.reactions = {![-1, 1, 0, 0], ![1, -1, 0, 0], ![0, -1, -1, 2], ![0, 1, 1, -2]} := rfl
  have hbi : S.IsBidirectional := (S.isBidirectional_def).mpr (finset4_mem_forall hS
    (by rw [hS]; decide) (by rw [hS]; decide) (by rw [hS]; decide) (by rw [hS]; decide))
  have hm_ones : (![1, 1, 1, 1] : Fin 4 → ℝ) ∈ S.conservationSpace :=
    (S.mem_conservationSpace_iff).mpr (finset4_mem_forall hS
      (by simp [dotProduct, Fin.sum_univ_four]) (by simp [dotProduct, Fin.sum_univ_four])
      (by simp [dotProduct, Fin.sum_univ_four]; norm_num)
      (by simp [dotProduct, Fin.sum_univ_four]; norm_num))
  have hclosed : S.IsClosed := (S.isClosed_def).mpr ⟨unitRate_detailedBalance S hbi fun _ ↦ rfl,
    (S.isConservative_def).mpr ⟨![1, 1, 1, 1], hm_ones, fun i ↦ by fin_cases i <;> norm_num⟩,
    finset4_mem_forall hS ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩ ⟨⟨1, by simp⟩, ⟨0, by simp⟩⟩
      ⟨⟨1, by simp⟩, ⟨3, by simp⟩⟩ ⟨⟨3, by simp⟩, ⟨1, by simp⟩⟩⟩
  have hadj : ∀ k R, 1 ≠ k → R ∈ S.reactions → R 1 * R k ≠ 0 → S.networkGraph.Reachable 1 k :=
    fun k R hne hR hp ↦ SimpleGraph.Adj.reachable
      ((S.networkGraph_adj_iff 1 k).mpr ⟨hne, R, hR, hp⟩)
  have hconn : S.networkGraph.Connected := ⟨fun i j ↦ by
    have hreach1 : ∀ k : Fin 4, S.networkGraph.Reachable 1 k := fun k ↦ by
      fin_cases k
      · exact hadj 0 ![-1, 1, 0, 0] (by decide) (by rw [hS]; simp) (by decide)
      · exact SimpleGraph.Reachable.refl 1
      · exact hadj 2 ![0, -1, -1, 2] (by decide) (by rw [hS]; simp) (by decide)
      · exact hadj 3 ![0, -1, -1, 2] (by decide) (by rw [hS]; simp) (by decide)
    exact (hreach1 i).symm.trans (hreach1 j)⟩
  have hdr : S.drift n₀ = 0 := by
    ext i; rw [S.drift_apply]; dsimp [S, boundaryEquilibriumSystem]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]; simp only [reactantMonomial_eq_prod_univ, Fin.prod_univ_four, n₀]
    fin_cases i <;> norm_num
  exact ⟨hclosed, hconn, ⟨![1, 1, 1, 1], hm_ones, by simp⟩, fun j ↦ by fin_cases j <;>
    norm_num [n₀], isSignal_const one_pos, rfl,
    const_isSignallingSolution S rfl (fun i _ ↦ by rw [hdr]; rfl), rfl, tendsto_const_nhds,
    fun ⟨E, hE⟩ ↦ (Real.exp_pos (-E 2)).ne (by simpa [n₀] using (congrFun hE 2).symm)⟩
end Papers.arxiv_2502_17375
