module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petru Jebelean, Jean Mawhin, Calin Serban,
   "Periodic solutions for p(t)-Lienard equations with a singular nonlinearity of attractive
   type", arXiv:2506.04927 (v2), https://arxiv.org/abs/2506.04927v2, DOI:
   https://doi.org/10.1016/j.jde.2026.114620. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_04927.AuxiliaryProblems
public import Papers.arxiv_2506_04927.Defs
public import Papers.arxiv_2506_04927.LowerUpper

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.LiminfLimsup

/-!
# Main Existence Theorem, Attractive Corollary, Example, and Display `\eqref{estim2}` Notes

This module formalizes Section 4 of Jebelean, Mawhin, and Şerban
(`arXiv:2506.04927v2`), establishing the main existence theorem for periodic $p(t)$-Liénard
equations with attractive singular restoring forces, the necessary and sufficient mean-value
condition $\overline{h} > 0$, the inverse-power restoring force example $\sigma / u^\mu$,
concrete non-vacuous variable-exponent witnesses (including the $\limsup_{x \to +\infty} g(x)
= -\infty < \overline{h} < 0$ regime), and formal verification of the exponent sign in
display `\eqref{estim2}` (`Papers/arxiv_2506_04927/README.md`, `## Formalization Notes`) via an
explicit periodic solution of `\eqref{pbepsilon}`, all under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2506_04927.existence_attractive_lienard`: main existence theorem
  (`Theorem \ref{mainth}`, lines 549–555) guaranteeing a positive classical $T$-periodic
  solution $u \ge \alpha$ when $g(\alpha) \ge \max_{[0, T]} h$ and
  $\limsup_{x \to +\infty} g(x) < \overline{h}$ (stated totalization-free in `EReal`).
* `Papers.arxiv_2506_04927.exists_lienardSol_iff_mean_pos`: characterization corollary
  (`Corollary \ref{cormth}`, lines 600–606) proving that for continuous $g : (0, \infty) \to
  (0, \infty)$ with $\lim_{x \to 0^+} g(x) = +\infty$ and $\lim_{x \to +\infty} g(x) = 0$,
  problem `\eqref{pb1}` admits a positive classical solution if and only if $\overline{h} > 0$.
* `Papers.arxiv_2506_04927.example_inverse_power_nonlinearity`: application to
  $g(x) = \sigma / x^\mu$ with $\sigma > 0$, $\mu > 0$ (`Example`, lines 611–623).
* `Papers.arxiv_2506_04927.nonvacuity_witness_lienard`: concrete non-degenerate witness on
  $[0, 1]$ with $p(t) = 2 + \sin^2(2\pi t)$, $f(x) = x$, $g(x) = 1/x$, and $h(t) = 1$.
* `Papers.arxiv_2506_04927.nonvacuity_witness_lienard_neg_infty`: concrete non-degenerate
  witness directly invoking `existence_attractive_lienard` on $[0, 1]$ with
  $p(t) = 2 + \sin^2(2\pi t)$, $f(x) = x$, $g(x) = 1/x - x$ ($\limsup_{x \to +\infty} g(x) =
  -\infty$), and $h(t) = -1$ ($\overline{h} = -1 < 0$), with lower bound $\alpha = 1/2$.
* `Papers.arxiv_2506_04927.erratum_estim2_counterexample`,
  `Papers.arxiv_2506_04927.erratum_estim2_repaired`: disproof of the printed factor
  $T^{p_- / (p_- - 1)}$ in display `\eqref{estim2}` (`JeMaSe-arXiv.tex`, line 265) via an actual
  zero-mean `ODE.PeriodicC1 2` solution $u(t) = \sin(\pi t)$ of `\eqref{pbepsilon}` satisfying all
  hypotheses of `Theorem \ref{thepsilon}`, and proof of the sharp repaired bound
  $T^{-(p_- - 1) / p_-} \|u'\|_{L^1} \le \|u'\|_{L^{p_-}}$.

## Source correspondence

* `JeMaSe-arXiv.tex` (`arXiv:2506.04927v2`):
  * Section 4 (`\label{final}`, lines 549–623): `existence_attractive_lienard` (`\ref{mainth}`),
    `exists_lienardSol_iff_mean_pos` (`\ref{cormth}`), `example_inverse_power_nonlinearity`
    (lines 611–623).
  * Section 2 (display `\eqref{estim2}`, line 265): `erratum_estim2_counterexample`,
    `erratum_estim2_repaired`.

## Formalization notes

* Display `\eqref{estim2}` (line 265 of `JeMaSe-arXiv.tex`, `arXiv:2506.04927v2`) prints
  $T^{\frac{p_-}{p_- - 1}} \|u'\|_{L^1} \le \|u'\|_{L^{p_-}}$ instead of
  $T^{-\frac{p_- - 1}{p_-}} \|u'\|_{L^1} \le \|u'\|_{L^{p_-}}$. Verified on an explicit
  zero-mean solution of `\eqref{pbepsilon}` in `erratum_estim2_counterexample` and repaired in
  `erratum_estim2_repaired`; see `Papers/arxiv_2506_04927/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2506_04927

open Filter MeasureTheory PaperLib Set Topology

/-! ### 1. Main Existence Theorem -/

section MainTheorem

/-- Existence of a positive classical $T$-periodic solution for the $p(t)$-Liénard problem:
suppose $p : [0, T] \to (1, \infty)$ is continuous with $p(0) = p(T)$,
$f : [0, \infty) \to \mathbb{R}$, $g : (0, \infty) \to \mathbb{R}$, and
$h : [0, T] \to \mathbb{R}$ are continuous on their domains. If there exists $\alpha > 0$ such
that $g(\alpha) \ge h(t)$ for all $t \in [0, T]$ and
$\limsup_{x \to +\infty} g(x) < \overline{h}$ (in $\overline{\mathbb{R}}$, covering
$\limsup_{x \to +\infty} g(x) = -\infty$), then $(\phi_{p(t)}(u'))' + f(u)u' + g(u) = h(t)$
admits at least one positive classical $T$-periodic solution $u \in C_T^1$ satisfying
$u(t) \ge \alpha$ for all $t \in [0, T]$. -/
theorem existence_attractive_lienard {T : ℝ} {p f g h : ℝ → ℝ}
    (hp : IsPeriodicExponent T p) (hf : ContinuousOn f (Set.Ici 0))
    (hg : ContinuousOn g (Set.Ioi 0)) (hh : ContinuousOn h (Set.Icc 0 T))
    {α : ℝ} (hα : 0 < α) (hgα : ∀ t ∈ Set.Icc 0 T, h t ≤ g α)
    (hlim : Filter.limsup (fun x ↦ (g x : EReal)) Filter.atTop <
      (ODE.intervalMean T h : EReal)) :
    ∃ u : ODE.PeriodicC1 T,
      IsLienardSol T p f g h u ∧ ∀ t ∈ Set.Icc 0 T, α ≤ u.val hp.nonneg t := by
  have hlower : IsLowerSol T p f g h (fun _ ↦ α) := IsLowerSol.of_const hp.pos hα hgα
  have hev_lt : ∀ᶠ x in Filter.atTop, g x < ODE.intervalMean T h :=
    (Filter.eventually_lt_of_limsup_lt hlim).mono fun _ hx ↦ EReal.coe_lt_coe_iff.mp hx
  rw [Filter.eventually_atTop] at hev_lt
  obtain ⟨δ₀, hδ₀⟩ := hev_lt
  let δ : ℝ := max (α + 1) δ₀
  have hα_lt_δ : α < δ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hg_lt_mean : ∀ x : ℝ, δ ≤ x → g x < ODE.intervalMean T h := fun x hx ↦
    hδ₀ x ((le_max_right (α + 1) δ₀).trans hx)
  let f₀ : ℝ → ℝ := fun x ↦ f (max x 0)
  have hf₀_cont : Continuous f₀ :=
    hf.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _
  let e : ℝ → ℝ := ODE.zeroMeanPart T h
  have he_int : IntegrableOn e (Set.Icc 0 T) :=
    (hh.sub continuousOn_const).integrableOn_Icc
  have he_mean : ODE.intervalMean T e = 0 :=
    ODE.intervalMean_zeroMeanPart_eq_zero hp.pos.ne' (hh.intervalIntegrable_of_Icc hp.nonneg)
  obtain ⟨K, _, hK_spec⟩ := existence_and_uniform_bound_shifted hp he_int he_mean
  let c_δ : ℝ := δ + K
  obtain ⟨⟨v_δ, hv_sol, hv_mean⟩, hv_bound⟩ := hK_spec f₀ hf₀_cont c_δ
  have hv_le_K : ∀ t ∈ Set.Icc 0 T, |v_δ.val hp.nonneg t| ≤ K := hv_bound v_δ hv_sol hv_mean
  let ℓ_δ : ℝ → ℝ → ℝ → ℝ := dampedRhs (fun x ↦ f₀ (c_δ + x)) 0 e
  have hℓ_δ_cont :
      ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ ℓ_δ q.1 q.2.1 q.2.2) (Set.Icc 0 T ×ˢ Set.univ) := by
    have heq_rhs : (fun q : ℝ × ℝ × ℝ ↦ ℓ_δ q.1 q.2.1 q.2.2) =
        fun q ↦ (h q.1 - ODE.intervalMean T h) + (0 : ℝ) * q.2.1 -
          f₀ (c_δ + q.2.1) * q.2.2 := rfl
    rw [heq_rhs]
    refine (((hh.comp continuousOn_fst fun _ hq ↦ (Set.mem_prod.mp hq).1).sub
      (continuousOn_const (c := ODE.intervalMean T h))).add
      ((continuousOn_const (c := (0 : ℝ))).mul
        (continuous_fst.comp continuous_snd).continuousOn)).sub ?_
    exact ((hf₀_cont.comp (continuous_const.add (continuous_fst.comp continuous_snd))).mul
      (continuous_snd.comp continuous_snd)).continuousOn
  obtain ⟨hdϕ_cont, hdϕ_deriv⟩ := isClassicalBvpSol_of_continuousOn hp.pos hℓ_δ_cont hv_sol
  let β : ℝ → ℝ := fun t ↦ c_δ + v_δ.val hp.nonneg t
  have hβ_ge_δ : ∀ t ∈ Set.Icc 0 T, δ ≤ β t := fun t ht ↦ by
    have habs := abs_le.mp (hv_le_K t ht)
    dsimp only [β, c_δ]
    linarith
  have hβ_pos : ∀ t ∈ Set.Icc 0 T, 0 < β t := fun t ht ↦
    hα.trans (hα_lt_δ.trans_le (hβ_ge_δ t ht))
  have hβ_upper : IsUpperSol T p f g h β := by
    refine ⟨hp.pos, hβ_pos, v_δ.derivVal hp.nonneg,
      fun t ↦ ℓ_δ t (v_δ.val hp.nonneg t) (v_δ.derivVal hp.nonneg t),
      continuousOn_const.add (v_δ.continuous_val hp.nonneg).continuousOn,
      (v_δ.continuous_derivVal hp.nonneg).continuousOn, hdϕ_cont,
      fun t ht ↦ (v_δ.hasDerivWithinAt_val hp.pos ht).const_add c_δ,
      hdϕ_deriv, ?_, ?_, ?_⟩
    · dsimp only [β]
      rw [v_δ.val_zero_eq_val_T hp.nonneg]
    · exact (v_δ.derivVal_zero_eq_derivVal_T hp.nonneg).le
    · intro t ht
      have hf₀_eq : f₀ (β t) = f (β t) := by
        dsimp only [f₀]
        rw [max_eq_left (hβ_pos t ht).le]
      have hgβ_lt : g (β t) < ODE.intervalMean T h := hg_lt_mean (β t) (hβ_ge_δ t ht)
      dsimp only [ℓ_δ, e, β]
      rw [dampedRhs_apply, ODE.zeroMeanPart_apply, hf₀_eq]
      dsimp only [β] at hgβ_lt
      linarith
  obtain ⟨u, hu_sol, hu_bounds⟩ :=
    existence_between_lower_and_upper hp hf hg hh hlower hβ_upper
      fun t ht ↦ hα_lt_δ.le.trans (hβ_ge_δ t ht)
  exact ⟨u, hu_sol, fun t ht ↦ (hu_bounds t ht).1⟩

end MainTheorem

/-! ### 2. Attractive Singularities Characterization and Example -/

section CorollaryAndExample

/-- Necessary and sufficient mean-value characterization for attractive singularities: suppose
$p : [0, T] \to (1, \infty)$ is continuous with $p(0) = p(T)$,
$f : [0, \infty) \to \mathbb{R}$ and $h : [0, T] \to \mathbb{R}$ are continuous, and
$g : (0, \infty) \to (0, \infty)$ is continuous with $\lim_{x \to 0^+} g(x) = +\infty$ and
$\lim_{x \to +\infty} g(x) = 0$. Then $(\phi_{p(t)}(u'))' + f(u)u' + g(u) = h(t)$ has at least
one positive classical $T$-periodic solution if and only if $\overline{h} > 0$. -/
theorem exists_lienardSol_iff_mean_pos {T : ℝ} {p f g h : ℝ → ℝ}
    (hp : IsPeriodicExponent T p) (hf : ContinuousOn f (Set.Ici 0))
    (hg : ContinuousOn g (Set.Ioi 0)) (hg_pos : ∀ x > 0, 0 < g x)
    (hh : ContinuousOn h (Set.Icc 0 T))
    (hg_zero : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop)
    (hg_infty : Filter.Tendsto g Filter.atTop (nhds 0)) :
    (∃ u : ODE.PeriodicC1 T, IsLienardSol T p f g h u) ↔ 0 < ODE.intervalMean T h := by
  constructor
  · rintro ⟨u, hsol⟩
    have hpos : ∀ t ∈ Set.Icc 0 T, 0 < u.val hp.nonneg t := hsol.pos_val hp.nonneg
    have hint_eq := hsol.integral_g_eq_integral_h hp hf hg hh
    have hgu_cont : ContinuousOn (fun t ↦ g (u.val hp.nonneg t)) (Set.Icc 0 T) :=
      hg.comp (u.continuous_val hp.nonneg).continuousOn fun t ht ↦ hpos t ht
    have hgu_pos : 0 < ∫ t in (0 : ℝ)..T, g (u.val hp.nonneg t) :=
      intervalIntegral.integral_pos hp.pos hgu_cont
        (fun t ht ↦ (hg_pos _ (hpos t ⟨ht.1.le, ht.2⟩)).le)
        ⟨0, Set.left_mem_Icc.mpr hp.nonneg, hg_pos _ (hpos 0 (Set.left_mem_Icc.mpr hp.nonneg))⟩
    rw [ODE.intervalMean_def, ← hint_eq]
    exact mul_pos (inv_pos.mpr hp.pos) hgu_pos
  · intro hmean_pos
    have hev_top := hg_zero.eventually (Filter.eventually_ge_atTop (supNormIcc T h))
    rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hev_top
    obtain ⟨δ, hδ_pos, hδ⟩ := hev_top
    let α : ℝ := δ / 2
    have hα_pos : 0 < α := half_pos hδ_pos
    have hα_lt_δ : α < δ := half_lt_self hδ_pos
    have hα_mem : α ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi 0 :=
      ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hα_pos]; exact hα_lt_δ, hα_pos⟩
    have hgα : ∀ t ∈ Set.Icc 0 T, h t ≤ g α := fun t ht ↦
      (le_abs_self (h t)).trans ((abs_le_supNormIcc hh ht).trans (hδ hα_mem))
    have hlim_zero : Filter.limsup (fun x ↦ (g x : EReal)) Filter.atTop = ((0 : ℝ) : EReal) :=
      ((continuous_coe_real_ereal.tendsto (0 : ℝ)).comp hg_infty).limsup_eq
    have hlim_lt : Filter.limsup (fun x ↦ (g x : EReal)) Filter.atTop <
        (ODE.intervalMean T h : EReal) := by
      rw [hlim_zero]
      exact EReal.coe_lt_coe_iff.mpr hmean_pos
    obtain ⟨u, hsol, _⟩ := existence_attractive_lienard hp hf hg hh hα_pos hgα hlim_lt
    exact ⟨u, hsol⟩

/-- Inverse-power restoring force application: for continuous $f : [0, \infty) \to \mathbb{R}$,
$h \in C([0, T]; \mathbb{R})$, and constants $\sigma > 0$, $\mu > 0$, the singular $p(t)$-Liénard
problem $(\phi_{p(t)}(u'))' + f(u)u' + \sigma / u^\mu = h(t)$ with $T$-periodic boundary
conditions admits at least one positive classical solution if and only if $\overline{h} > 0$. -/
theorem example_inverse_power_nonlinearity {T : ℝ} {p f h : ℝ → ℝ}
    (hp : IsPeriodicExponent T p) (hf : ContinuousOn f (Set.Ici 0))
    (hh : ContinuousOn h (Set.Icc 0 T)) {σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ) :
    (∃ u : ODE.PeriodicC1 T, IsLienardSol T p f (fun x ↦ σ / x ^ μ) h u) ↔
      0 < ODE.intervalMean T h := by
  refine exists_lienardSol_iff_mean_pos hp hf ?_ ?_ hh ?_ ?_
  · refine continuousOn_const.div (continuousOn_id.rpow_const fun x hx ↦ Or.inl hx.ne') ?_
    intro x hx
    exact (Real.rpow_pos_of_pos hx μ).ne'
  · intro x hx
    exact div_pos hσ (Real.rpow_pos_of_pos hx μ)
  · have hcont0 : Filter.Tendsto (fun x : ℝ ↦ x ^ μ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hc : Filter.Tendsto (fun x : ℝ ↦ x ^ μ) (nhdsWithin 0 (Set.Ioi 0))
          (nhds ((0 : ℝ) ^ μ)) :=
        (continuous_id.rpow_const fun _ ↦ Or.inr hμ.le).continuousWithinAt
      rwa [Real.zero_rpow hμ.ne'] at hc
    have hpow_zero : Filter.Tendsto (fun x : ℝ ↦ x ^ μ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hcont0, eventually_nhdsWithin_of_forall fun _ hx ↦ Real.rpow_pos_of_pos hx μ⟩
    exact Filter.Tendsto.const_mul_atTop hσ (tendsto_inv_nhdsGT_zero.comp hpow_zero)
  · have hpow_top : Filter.Tendsto (fun x : ℝ ↦ x ^ μ) Filter.atTop Filter.atTop :=
      tendsto_rpow_atTop hμ
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero.comp hpow_top)

end CorollaryAndExample

/-! ### 3. Intended-Domain Non-Vacuity Witnesses and Exponent-Sign Verification -/

section WitnessAndNotes

/-- Intended-domain non-vacuity witness: on $[0, 1]$ with non-constant periodic exponent
$p(t) = 2 + \sin^2(2\pi t)$, damping $f(x) = x$, attractive singular force $g(x) = 1/x$, and
forcing $h(t) = 1$ ($\overline{h} = 1 > 0$), the $p(t)$-Liénard periodic boundary value problem
admits a positive classical $1$-periodic solution. -/
theorem nonvacuity_witness_lienard :
    ∃ u : ODE.PeriodicC1 1,
      IsLienardSol 1 (fun t ↦ 2 + Real.sin (2 * Real.pi * t) ^ 2)
        (fun x ↦ x) (fun x ↦ 1 / x) (fun _ ↦ 1) u := by
  have hp : IsPeriodicExponent 1 (fun t ↦ 2 + Real.sin (2 * Real.pi * t) ^ 2) := by
    refine ⟨zero_lt_one, (by fun_prop : Continuous fun t ↦ 2 + Real.sin (2 * Real.pi * t) ^ 2
      ).continuousOn, fun t _ ↦ ?_, ?_⟩
    · nlinarith [sq_nonneg (Real.sin (2 * Real.pi * t))]
    · simp [Real.sin_two_pi]
  have hiff := example_inverse_power_nonlinearity (f := fun x : ℝ ↦ x) (h := fun _ : ℝ ↦ (1 : ℝ))
    hp continuous_id.continuousOn continuousOn_const (σ := 1) (μ := 1) zero_lt_one zero_lt_one
  have hmean : 0 < ODE.intervalMean 1 (fun _ : ℝ ↦ (1 : ℝ)) := by
    rw [ODE.intervalMean_const one_ne_zero]
    exact zero_lt_one
  have hex := hiff.mpr hmean
  simpa only [Real.rpow_one] using hex

/-- Intended-domain non-vacuity witness in the $\limsup = -\infty$ regime: on $[0, 1]$ with
non-constant periodic exponent $p(t) = 2 + \sin^2(2\pi t)$, damping $f(x) = x$, restoring force
$g(x) = 1/x - x$ (satisfying $\lim_{x \to +\infty} g(x) = -\infty$), and negative forcing
$h(t) = -1$ ($\overline{h} = -1 < 0$), `existence_attractive_lienard` yields a positive classical
$1$-periodic solution satisfying $u(t) \ge 1/2$ on $[0, 1]$. -/
theorem nonvacuity_witness_lienard_neg_infty :
    ∃ u : ODE.PeriodicC1 1,
      IsLienardSol 1 (fun t ↦ 2 + Real.sin (2 * Real.pi * t) ^ 2)
        (fun x ↦ x) (fun x ↦ 1 / x - x) (fun _ ↦ -1) u ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 / 2 : ℝ) ≤ u.val zero_le_one t := by
  have hp : IsPeriodicExponent 1 (fun t ↦ 2 + Real.sin (2 * Real.pi * t) ^ 2) := by
    refine ⟨zero_lt_one, (by fun_prop : Continuous fun t ↦ 2 + Real.sin (2 * Real.pi * t) ^ 2
      ).continuousOn, fun t _ ↦ ?_, ?_⟩
    · nlinarith [sq_nonneg (Real.sin (2 * Real.pi * t))]
    · simp [Real.sin_two_pi]
  have hg : ContinuousOn (fun x : ℝ ↦ 1 / x - x) (Set.Ioi 0) :=
    (continuousOn_const.div continuousOn_id
      fun _ (hx : _ ∈ Set.Ioi (0 : ℝ)) ↦ hx.ne').sub continuousOn_id
  have hg_atBot : Filter.Tendsto (fun x : ℝ ↦ 1 / x - x) Filter.atTop Filter.atBot := by
    have hsum : Filter.Tendsto (fun x : ℝ ↦ -x + x⁻¹) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.atBot_add tendsto_inv_atTop_zero
    have heq : (fun x : ℝ ↦ -x + x⁻¹) = fun x : ℝ ↦ 1 / x - x := by
      ext x
      rw [one_div, add_comm, sub_eq_add_neg]
    rwa [heq] at hsum
  have hlim_bot :
      Filter.limsup (fun x : ℝ ↦ ((1 / x - x : ℝ) : EReal)) Filter.atTop = ⊥ :=
    (EReal.tendsto_coe_atBot.comp hg_atBot).limsup_eq
  have hlim : Filter.limsup (fun x : ℝ ↦ ((1 / x - x : ℝ) : EReal)) Filter.atTop <
      (ODE.intervalMean 1 (fun _ : ℝ ↦ (-1 : ℝ)) : EReal) := by
    rw [hlim_bot, ODE.intervalMean_const one_ne_zero]
    exact EReal.bot_lt_coe (-1)
  exact existence_attractive_lienard hp continuous_id.continuousOn hg continuousOn_const
    (by norm_num : (0 : ℝ) < 1 / 2) (fun _ _ ↦ by norm_num) hlim

/-- Explicit periodic solution counterexample showing that the positive-exponent bound
$T^{\frac{p_-}{p_- - 1}} \|u'\|_{L^1} \le \|u'\|_{L^{p_-}}$ fails for solutions of the damped
periodic $p(t)$-Laplacian problem when $T > 1$: at $T = 2$, $p(t) \equiv 2$ ($p_- = 2$),
$\theta \equiv 0$, $\varepsilon = 1$, and $e(t) = -(\pi^2 + 1)\sin(\pi t)$, the zero-mean
periodic function $u(t) = \sin(\pi t)$ solves $(\phi_2(u'))' + \theta(u)u' - \varepsilon u = e$
with $\|u'\|_{L^1} = 4$ and $\|u'\|_{L^2} = \pi$, so
$T^{\frac{p_-}{p_- - 1}} \|u'\|_{L^1} = 16 > \pi = \|u'\|_{L^2}$. -/
theorem erratum_estim2_counterexample :
    ∃ (T : ℝ) (p θ e : ℝ → ℝ) (eps : ℝ) (u : ODE.PeriodicC1 T)
      (hp : IsPeriodicExponent T p),
      Continuous θ ∧ IntegrableOn e (Set.Icc 0 T) ∧ ODE.intervalMean T e = 0 ∧
      0 < eps ∧ IsCaratheodoryBvpSol T p (dampedRhs θ eps e) u ∧
      ODE.intervalMean T (u.val hp.nonneg) = 0 ∧
      (∫ t in (0 : ℝ)..T, |u.derivVal hp.nonneg t| ^ pMin T p) ^ (1 / pMin T p) <
        T ^ (pMin T p / (pMin T p - 1)) * ∫ t in (0 : ℝ)..T, |u.derivVal hp.nonneg t| := by
  have hT2 : (0 : ℝ) < 2 := by norm_num
  let p : ℝ → ℝ := fun _ ↦ 2
  let θ : ℝ → ℝ := fun _ ↦ 0
  let e : ℝ → ℝ := fun t ↦ -(Real.pi ^ 2 + 1) * Real.sin (Real.pi * t)
  let v : ℝ → ℝ := fun t ↦ Real.sin (Real.pi * t)
  let v' : ℝ → ℝ := fun t ↦ Real.pi * Real.cos (Real.pi * t)
  have hv_deriv : ∀ t : ℝ, HasDerivAt v (v' t) t := fun t ↦ by
    have hd := (Real.hasDerivAt_sin (Real.pi * t)).comp t
      ((hasDerivAt_id t).const_mul Real.pi)
    simpa [v, v', Function.comp_def, mul_comm] using hd
  have hv_per : v 0 = v 2 := by
    simp [v, mul_comm Real.pi 2, Real.sin_two_pi]
  have hv'_per : v' 0 = v' 2 := by
    simp [v', mul_comm Real.pi 2, Real.cos_two_pi]
  let u : ODE.PeriodicC1 2 := ODE.PeriodicC1.ofHasDerivWithinAt hT2 v v'
    (by fun_prop : Continuous v).continuousOn
    (by fun_prop : Continuous v').continuousOn
    (fun t _ ↦ hv_deriv t) hv_per hv'_per
  have hp : IsPeriodicExponent 2 p := ⟨hT2, continuousOn_const, fun _ _ ↦ one_lt_two, rfl⟩
  have hpMin : pMin 2 p = 2 := by
    obtain ⟨_, _, hEq⟩ := exists_eq_pMin hp
    exact hEq.symm
  have hu_val : ∀ t ∈ Set.Icc (0 : ℝ) 2, u.val hp.nonneg t = v t := fun t ht ↦ by
    rw [ODE.PeriodicC1.val_of_mem_Icc u hp.nonneg ht]
    exact ODE.PeriodicC1.ofHasDerivWithinAt_toFun hT2 v v'
      (by fun_prop : Continuous v).continuousOn (by fun_prop : Continuous v').continuousOn
      (fun t _ ↦ hv_deriv t) hv_per hv'_per ⟨t, ht⟩
  have hu_derivVal : ∀ t ∈ Set.Icc (0 : ℝ) 2, u.derivVal hp.nonneg t = v' t := fun t ht ↦ by
    rw [ODE.PeriodicC1.derivVal_of_mem_Icc u hp.nonneg ht]
    exact ODE.PeriodicC1.ofHasDerivWithinAt_derivFun hT2 v v'
      (by fun_prop : Continuous v).continuousOn (by fun_prop : Continuous v').continuousOn
      (fun t _ ↦ hv_deriv t) hv_per hv'_per ⟨t, ht⟩
  have hsin_int : ∫ t in (0 : ℝ)..2, Real.sin (Real.pi * t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ -(1 / Real.pi) * Real.cos (Real.pi * t))
      (fun x _ ↦ by
        have hd := ((Real.hasDerivAt_cos (Real.pi * x)).comp x
          ((hasDerivAt_id x).const_mul Real.pi)).const_mul (-(1 / Real.pi))
        dsimp only [Function.comp_def] at hd
        convert hd using 1
        field_simp [Real.pi_ne_zero])
      ((by fun_prop : Continuous fun t ↦ Real.sin (Real.pi * t)).intervalIntegrable 0 2)]
    simp [mul_comm Real.pi 2, Real.cos_two_pi]
  have he_int : IntegrableOn e (Set.Icc 0 2) :=
    (by fun_prop : Continuous e).continuousOn.integrableOn_Icc
  have he_mean : ODE.intervalMean 2 e = 0 := by
    rw [ODE.intervalMean_def]
    have hmul : ∫ t in (0 : ℝ)..2, e t =
        -(Real.pi ^ 2 + 1) * ∫ t in (0 : ℝ)..2, Real.sin (Real.pi * t) :=
      intervalIntegral.integral_const_mul (-(Real.pi ^ 2 + 1)) (fun t ↦ Real.sin (Real.pi * t))
    rw [hmul, hsin_int, mul_zero, mul_zero]
  have hsol : IsCaratheodoryBvpSol 2 p (dampedRhs θ 1 e) u := by
    have hℓ_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ dampedRhs θ 1 e q.1 q.2.1 q.2.2)
        (Set.Icc 0 2 ×ˢ Set.univ) := by
      have hfun : (fun q : ℝ × ℝ × ℝ ↦ dampedRhs θ 1 e q.1 q.2.1 q.2.2) =
          fun q ↦ -(Real.pi ^ 2 + 1) * Real.sin (Real.pi * q.1) + (1 : ℝ) * q.2.1 -
            (0 : ℝ) * q.2.2 := rfl
      rw [hfun]
      exact (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ ↦
        -(Real.pi ^ 2 + 1) * Real.sin (Real.pi * q.1) + (1 : ℝ) * q.2.1 -
          (0 : ℝ) * q.2.2).continuousOn
    have hℓ_car : ODE.IsCaratheodoryOn 2 (dampedRhs θ 1 e) :=
      ODE.isCaratheodoryOn_of_continuousOn hℓ_cont
    rw [isCaratheodoryBvpSol_def, ODE.isPeriodicPLaplacianSol_iff_integral hT2 hℓ_car u]
    intro t ht
    rw [show p t = 2 from rfl, ODE.phiPower_two, ODE.phiPower_two,
      hu_derivVal t ht, hu_derivVal 0 (Set.left_mem_Icc.mpr hp.nonneg)]
    have hcongr : ∫ s in (0 : ℝ)..t,
        dampedRhs θ 1 e s (u.val hp.nonneg s) (u.derivVal hp.nonneg s) =
        ∫ s in (0 : ℝ)..t, -(Real.pi ^ 2) * Real.sin (Real.pi * s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le ht.1] at hs
      have hs2 : s ∈ Set.Icc (0 : ℝ) 2 := ⟨hs.1, hs.2.trans ht.2⟩
      rw [dampedRhs_apply, hu_val s hs2]
      dsimp only [θ, e, v]
      ring
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ Real.pi * Real.cos (Real.pi * s))
      (fun x _ ↦ by
        have hd := ((Real.hasDerivAt_cos (Real.pi * x)).comp x
          ((hasDerivAt_id x).const_mul Real.pi)).const_mul Real.pi
        dsimp only [Function.comp_def] at hd
        convert hd using 1
        ring)
      ((by fun_prop : Continuous fun s ↦ -(Real.pi ^ 2) * Real.sin (Real.pi * s)
        ).intervalIntegrable 0 t)]
    dsimp only [v']
    simp
  have hu_mean : ODE.intervalMean 2 (u.val hp.nonneg) = 0 := by
    rw [ODE.intervalMean_def]
    have hcongr : ∫ t in (0 : ℝ)..2, u.val hp.nonneg t =
        ∫ t in (0 : ℝ)..2, Real.sin (Real.pi * t) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hp.nonneg] at ht
      exact hu_val t ht
    rw [hcongr, hsin_int, mul_zero]
  refine ⟨2, p, θ, e, 1, u, hp, continuous_const, he_int, he_mean, zero_lt_one, hsol, hu_mean, ?_⟩
  rw [hpMin]
  have hL1_u : ∫ t in (0 : ℝ)..2, |u.derivVal hp.nonneg t| =
      ∫ t in (0 : ℝ)..2, |Real.pi * Real.cos (Real.pi * t)| := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hp.nonneg] at ht
    rw [hu_derivVal t ht]
  have hL2_u : ∫ t in (0 : ℝ)..2, |u.derivVal hp.nonneg t| ^ (2 : ℝ) =
      ∫ t in (0 : ℝ)..2, |Real.pi * Real.cos (Real.pi * t)| ^ (2 : ℝ) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hp.nonneg] at ht
    rw [hu_derivVal t ht]
  rw [hL1_u, hL2_u]
  have hL1 : ∫ t in (0 : ℝ)..2, |Real.pi * Real.cos (Real.pi * t)| = 4 := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((by fun_prop : Continuous fun t ↦ |Real.pi * Real.cos (Real.pi * t)|).intervalIntegrable
        0 1)
      ((by fun_prop : Continuous fun t ↦ |Real.pi * Real.cos (Real.pi * t)|).intervalIntegrable
        1 2)
    have h0_half : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), |Real.pi * Real.cos (Real.pi * t)| = 1 := by
      have hcongr : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), |Real.pi * Real.cos (Real.pi * t)| =
          ∫ t in (0 : ℝ)..(1 / 2 : ℝ), Real.pi * Real.cos (Real.pi * t) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le (by norm_num)] at ht
        refine abs_of_nonneg (mul_nonneg Real.pi_pos.le (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩))
        · nlinarith [Real.pi_pos, ht.1]
        · nlinarith [Real.pi_pos, ht.2]
      rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t ↦ Real.sin (Real.pi * t))
        (fun x _ ↦ by
          have hd := (Real.hasDerivAt_sin (Real.pi * x)).comp x
            ((hasDerivAt_id x).const_mul Real.pi)
          simpa [Function.comp_def, mul_comm] using hd)
        ((by fun_prop : Continuous fun t ↦ Real.pi * Real.cos (Real.pi * t)).intervalIntegrable
          0 (1 / 2))]
      have harg : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
      rw [harg, Real.sin_pi_div_two]
      simp
    have hhalf_1 : ∫ t in (1 / 2 : ℝ)..1, |Real.pi * Real.cos (Real.pi * t)| = 1 := by
      have hcongr : ∫ t in (1 / 2 : ℝ)..1, |Real.pi * Real.cos (Real.pi * t)| =
          ∫ t in (1 / 2 : ℝ)..1, -(Real.pi * Real.cos (Real.pi * t)) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le (by norm_num)] at ht
        have hcos_le : Real.cos (Real.pi * t) ≤ 0 := by
          have h1 : Real.pi / 2 ≤ Real.pi * t := by nlinarith [Real.pi_pos, ht.1]
          have h2 : Real.pi * t ≤ Real.pi := by nlinarith [Real.pi_pos, ht.2]
          have hshift : Real.cos (Real.pi * t) = -Real.sin (Real.pi * t - Real.pi / 2) := by
            rw [← Real.cos_sub_pi_div_two, show Real.pi * t - Real.pi / 2 - Real.pi / 2 =
              Real.pi * t - Real.pi by ring, Real.cos_sub_pi, neg_neg]
          rw [hshift]
          exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
        exact abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hcos_le)
      rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t ↦ -Real.sin (Real.pi * t))
        (fun x _ ↦ by
          have hd := ((Real.hasDerivAt_sin (Real.pi * x)).comp x
            ((hasDerivAt_id x).const_mul Real.pi)).neg
          dsimp only [Function.comp_def, Pi.neg_apply] at hd
          convert hd using 1
          ring)
        ((by fun_prop : Continuous fun t ↦ -(Real.pi * Real.cos (Real.pi * t))).intervalIntegrable
          (1 / 2) 1)]
      have harg : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
      rw [mul_one, Real.sin_pi, harg, Real.sin_pi_div_two]
      norm_num
    have h01 : ∫ t in (0 : ℝ)..1, |Real.pi * Real.cos (Real.pi * t)| = 2 := by
      have hs1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((by fun_prop : Continuous fun t ↦ |Real.pi * Real.cos (Real.pi * t)|).intervalIntegrable
          0 (1 / 2))
        ((by fun_prop : Continuous fun t ↦ |Real.pi * Real.cos (Real.pi * t)|).intervalIntegrable
          (1 / 2) 1)
      linarith
    have h12 : ∫ t in (1 : ℝ)..2, |Real.pi * Real.cos (Real.pi * t)| = 2 := by
      have hshift : ∫ t in (1 : ℝ)..2, |Real.pi * Real.cos (Real.pi * t)| =
          ∫ t in (0 : ℝ)..1, |Real.pi * Real.cos (Real.pi * (t + 1))| := by
        have hc := intervalIntegral.integral_comp_add_right
          (fun t ↦ |Real.pi * Real.cos (Real.pi * t)|) (1 : ℝ) (a := 0) (b := 1)
        simp only [zero_add, one_add_one_eq_two] at hc
        exact hc.symm
      rw [hshift]
      have hcongr : ∫ t in (0 : ℝ)..1, |Real.pi * Real.cos (Real.pi * (t + 1))| =
          ∫ t in (0 : ℝ)..1, |Real.pi * Real.cos (Real.pi * t)| := by
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        have hcos_add : Real.cos (Real.pi * (t + 1)) = -Real.cos (Real.pi * t) := by
          rw [mul_add, mul_one, Real.cos_add_pi]
        rw [hcos_add, mul_neg, abs_neg]
      rw [hcongr, h01]
    linarith
  have hL2_sq : ∫ t in (0 : ℝ)..2, |Real.pi * Real.cos (Real.pi * t)| ^ (2 : ℝ) = Real.pi ^ 2 := by
    have hcongr : ∫ t in (0 : ℝ)..2, |Real.pi * Real.cos (Real.pi * t)| ^ (2 : ℝ) =
        ∫ t in (0 : ℝ)..2, (Real.pi ^ 2 / 2 + (Real.pi ^ 2 / 2) * Real.cos (2 * Real.pi * t)) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [Real.rpow_two, sq_abs]
      have hcos2 : Real.cos (2 * Real.pi * t) = 2 * Real.cos (Real.pi * t) ^ 2 - 1 := by
        have harg : 2 * Real.pi * t = 2 * (Real.pi * t) := by ring
        rw [harg, Real.cos_two_mul]
      rw [hcos2]
      ring
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ (Real.pi ^ 2 / 2) * t + (Real.pi / 4) * Real.sin (2 * Real.pi * t))
      (fun x _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ (Real.pi ^ 2 / 2) * t) (Real.pi ^ 2 / 2) x := by
          simpa using (hasDerivAt_id x).const_mul (Real.pi ^ 2 / 2)
        have h2 : HasDerivAt (fun t : ℝ ↦ (Real.pi / 4) * Real.sin (2 * Real.pi * t))
            ((Real.pi ^ 2 / 2) * Real.cos (2 * Real.pi * x)) x := by
          have hs := ((Real.hasDerivAt_sin (2 * Real.pi * x)).comp x
            ((hasDerivAt_id x).const_mul (2 * Real.pi))).const_mul (Real.pi / 4)
          dsimp only [Function.comp_def] at hs
          convert hs using 1
          ring
        exact h1.add h2)
      ((by fun_prop : Continuous fun t ↦
        Real.pi ^ 2 / 2 + (Real.pi ^ 2 / 2) * Real.cos (2 * Real.pi * t)).intervalIntegrable
        0 2)]
    have h4pi : 2 * Real.pi * (2 : ℝ) = 2 * (2 * Real.pi) := by ring
    rw [h4pi, Real.sin_two_mul, Real.sin_two_pi]
    simp
  rw [hL1, hL2_sq]
  have hsqrt : (Real.pi ^ 2) ^ (1 / (2 : ℝ)) = Real.pi := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq Real.pi_pos.le]
  have hpow : (2 : ℝ) ^ ((2 : ℝ) / (2 - 1)) = 4 := by
    norm_num [show (2 : ℝ) / (2 - 1) = 2 by norm_num]
  rw [hsqrt, hpow]
  linarith [Real.pi_lt_four]

/-- Sharp Hölder lower bound for continuous functions on $[0, T]$: for $T > 0$, $p_- > 1$, and
continuous $w$ on $[0, T]$, $T^{-\frac{p_- - 1}{p_-}} \|w\|_{L^1} \le \|w\|_{L^{p_-}}$. -/
theorem erratum_estim2_repaired {T pMin : ℝ} {w : ℝ → ℝ} (hT : 0 < T) (hpMin : 1 < pMin)
    (hw : ContinuousOn w (Set.Icc 0 T)) :
    T ^ (-(pMin - 1) / pMin) * (∫ t in (0 : ℝ)..T, |w t|) ≤
      (∫ t in (0 : ℝ)..T, |w t| ^ pMin) ^ (1 / pMin) := by
  have hhold := ODE.integral_abs_le_rpow_mul_integral_rpow hT hpMin hw
  have hpos : 0 < T ^ (-(pMin - 1) / pMin) := Real.rpow_pos_of_pos hT _
  calc T ^ (-(pMin - 1) / pMin) * (∫ t in (0 : ℝ)..T, |w t|)
      ≤ T ^ (-(pMin - 1) / pMin) *
          (T ^ ((pMin - 1) / pMin) * (∫ t in (0 : ℝ)..T, |w t| ^ pMin) ^ (1 / pMin)) :=
        mul_le_mul_of_nonneg_left hhold hpos.le
    _ = (T ^ (-(pMin - 1) / pMin) * T ^ ((pMin - 1) / pMin)) *
          (∫ t in (0 : ℝ)..T, |w t| ^ pMin) ^ (1 / pMin) := by ring
    _ = (∫ t in (0 : ℝ)..T, |w t| ^ pMin) ^ (1 / pMin) := by
        rw [← Real.rpow_add hT, show -(pMin - 1) / pMin + (pMin - 1) / pMin = 0 by ring,
          Real.rpow_zero, one_mul]

end WitnessAndNotes

end Papers.arxiv_2506_04927
