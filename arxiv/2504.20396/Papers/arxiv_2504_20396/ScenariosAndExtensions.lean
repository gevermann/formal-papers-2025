module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Robledo, Ramiro Bustamante,
   "Generalizing the Levins metapopulation model to time varying colonization and extinction
   rates", arXiv:2504.20396 (v1), https://arxiv.org/abs/2504.20396. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PeriodicBernoulli
public import PaperLib.Dynamics.NonautonomousDichotomy.ScalarBohlSpectrum
public import PaperLib.Dynamics.NonautonomousDichotomy.ScalarCoppelAdmissibility
public import Papers.arxiv_2504_20396.LevinsModel

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Critical Regimes, Periodic Attractors, and Extensions of the Levins Model

Formalization of the Coppel admissibility specialization, critical spectral regime, Figure 1
periodic/extinction simulations, and Section 4.4 model extensions from Robledo and Bustamante,
*Generalizing the Levins metapopulation model to time varying colonization and extinction rates*
(`arXiv:2504.20396v1`):

1. **Coppel admissibility for `levinsDiff e c`**: four-way equivalence between exponential
   dichotomy of `x' = (e - c) x` on `[0, ∞)` and bounded solvability of forced linear equations,
   together with the sharp sign characterizations `β⁺(e - c) < 0` and `0 < β⁻(e - c)`.
2. **Critical spectral regime (`0 ∈ [β⁻(e - c), β⁺(e - c)]`)**: `liminf_{t → ∞} p(t) = 0` for
   general bounded continuous rates with `c(t) ≥ c⋆ > 0`, and full convergence
   `p(t) → 0` (`limsup_{t → ∞} p(t) = 0`) in Lean under standard Lean axioms when `c` and `e` are
   continuous and `ω`-periodic.
3. **Figure 1 seasonal regimes**: existence and global attractivity of the strictly positive
   `2π`-periodic solution for `c(t) = α + sin t`, `e(t) = β + cos t` with `1 ≤ β < α`, and
   verification of all four numerical parameter pairs `(3.5, 2)`, `(2.5, 2)`, `(1.5, 2)`, and
   `(1.1, 2)` from `species_all.png` at `p(0) = 1 / 10`.
4. **Section 4.4 metapopulation extensions**:
   - general form `IsGeneralLevinsSolOn`;
   - Case I (rescue effect with propagule rain): `IsRescuePropaguleSolOn`, exponential convergence
     to `1` when `β⁺(e - c) < 0`, repaired asymptotic representation under `p(0) < 1` when
     `0 < β⁻(e - c)`, constant-rate limit `c / e`, and counterexample at `p(0) = 1`;
   - Case II (rescue effect with Levins colonization): `IsRescueLevinsSolOn`, exponential
     convergence to `1` when `β⁺(e - c) < 0`, repaired exponential extinction under `p(0) < 1`
     when `0 < β⁻(e - c)`, and counterexample at `p(0) = 1`;
   - Case III (mainland–island model): `IsMainlandIslandSolOn`, propagator
     `mainlandIslandTransition`, and exponential asymptotic representation;
   - Hanski–Gyllenberg phenomenological model: `IsHanskiGyllenbergSolOn` and its `b = 1` (Levins)
     and `b = 0` (mainland–island, `p ≠ 0`) limit identifications.

## Main declarations

- `levins_hasScalarExpDichotomy_zero_iff_forall_bounded`,
  `levins_bohlUpper_neg_iff_forall_inhomog_bounded`,
  `levins_bohlLower_pos_iff_existsUnique_bounded`,
  `levins_hasScalarExpDichotomy_zero_iff_bounded_one`,
  `levins_hasScalarExpDichotomy_zero_iff_exists_liminf_pos_bounded`
- `levins_liminf_zero_of_zero_mem_spectrum`, `levins_periodic_critical_tendsto_zero`
- `levins_fig1_periodic_attractor`, `levins_fig1_regimes`
- `IsGeneralLevinsSolOn`, `isLevinsSolOn_iff_isGeneralLevinsSolOn`
- `IsRescuePropaguleSolOn`, `isRescuePropaguleSolOn_iff_isGeneralLevinsSolOn`,
  `rescuePropagule_persistence_of_bohlUpper_neg`, `rescuePropagule_asymptotic_of_bohlLower_pos`,
  `rescuePropagule_const_tendsto`, `rescuePropagule_erratum_counterexample`
- `IsRescueLevinsSolOn`, `isRescueLevinsSolOn_iff_isGeneralLevinsSolOn`,
  `rescueLevins_persistence_of_bohlUpper_neg`, `rescueLevins_extinction_of_bohlLower_pos`,
  `rescueLevins_erratum_counterexample`
- `IsMainlandIslandSolOn`, `isMainlandIslandSolOn_iff_isGeneralLevinsSolOn`,
  `mainlandIslandTransition`, `mainlandIslandSol`, `isMainlandIslandSolOn_mainlandIslandSol_Ici`,
  `eqOn_mainlandIslandSol_of_isMainlandIslandSolOn`, `mainlandIsland_asymptotic`
- `IsHanskiGyllenbergSolOn`, `isHanskiGyllenbergSolOn_one_iff`, `isHanskiGyllenbergSolOn_zero_iff`

## Source correspondence

Corresponds to `arXiv:2504.20396v1`:
- Section 3.2 (Figure 1): `levins_fig1_periodic_attractor`, `levins_fig1_regimes`.
- Section 3.3 (Eq. (3.12)) & Appendix B (Proposition 3, Eqs. (B.1)–(B.2), Theorem 2, Eq. (B.3)):
  Coppel admissibility theorems and `levins_liminf_zero_of_zero_mem_spectrum`.
- Section 4.2 (periodic critical case): `levins_periodic_critical_tendsto_zero`.
- Section 4.4 (Eq. (4.1), Table 1, Eqs. (4.2)–(4.4), and the Hanski–Gyllenberg model):
  `IsGeneralLevinsSolOn`, `IsRescuePropaguleSolOn`, `IsRescueLevinsSolOn`,
  `IsMainlandIslandSolOn`, `mainlandIslandTransition`, `mainlandIslandSol`,
  `IsHanskiGyllenbergSolOn`, and their asymptotic/limit theorems. See `README.md`
  (`## Formalization Notes`) for notes on the `p(0) < 1` condition in Cases I and II
  (`rescuePropagule_erratum_counterexample`, `rescueLevins_erratum_counterexample`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2504_20396

private lemma tendsto_zero_of_abs_le_exp_neg {f : ℝ → ℝ} (C : ℝ) {α : ℝ} (hα : 0 < α)
    (hbd : ∀ t ≥ 0, |f t| ≤ C * Real.exp (-α * t)) :
    Tendsto f atTop (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ ↦ C * Real.exp (-α * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα) tendsto_id)).const_mul C
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simpa only [Real.norm_eq_abs] using hbd t ht

private lemma bohlLower_levinsDiff_const (c e : ℝ) :
    Dynamics.bohlLower (levinsDiff (fun _ ↦ e) (fun _ ↦ c)) = e - c := by
  change Dynamics.bohlLower (fun _ ↦ e - c) = e - c; rw [Dynamics.bohlLower_const]

private lemma continuous_levinsTransition_snd {c e : ℝ → ℝ}
    (hc : Continuous c) (he : Continuous e) (t : ℝ) :
    Continuous (fun s ↦ levinsTransition e c t s) := by
  have hdiff_cont : Continuous (levinsDiff e c) := he.sub hc
  have hcongr : (fun s ↦ levinsTransition e c t s) =
      fun s ↦ Real.exp (-(∫ r in t..s, levinsDiff e c r)) := by
    ext s; rw [levinsTransition_apply, intervalIntegral.integral_symm t s]
  rw [hcongr]
  exact Real.continuous_exp.comp
    (intervalIntegral.continuous_primitive (fun x y ↦ hdiff_cont.intervalIntegrable x y) t).neg

/-! ### 1. Coppel admissibility specialization for `levinsDiff e c` -/

section CoppelSpecialization

/-- **Coppel admissibility (`(a) ↔ (b)`) for `levinsDiff e c`**: the linear equation
`x'(t) = levinsDiff e c t * x(t)` has an exponential dichotomy on `[0, ∞)` if and only if for
every bounded continuous forcing `v` on `[0, ∞)`, `x'(t) = levinsDiff e c t * x(t) + v(t)` admits
at least one bounded solution on `[0, ∞)`. -/
theorem levins_hasScalarExpDichotomy_zero_iff_forall_bounded {c e : ℝ → ℝ}
    (hc_cont : ContinuousOn c (Ici 0)) (he_cont : ContinuousOn e (Ici 0))
    (hc_bdd : ∃ M : ℝ, ∀ t ≥ 0, |c t| ≤ M) (he_bdd : ∃ M : ℝ, ∀ t ≥ 0, |e t| ≤ M) :
    Dynamics.HasScalarExpDichotomy (levinsDiff e c) 0 ↔
      ∀ v : ℝ → ℝ, ContinuousOn v (Ici 0) → (∃ Mv : ℝ, ∀ t ≥ 0, |v t| ≤ Mv) →
        ∃ x : ℝ → ℝ,
          (∀ t ∈ Ici 0, HasDerivWithinAt x (levinsDiff e c t * x t + v t) (Ici 0) t) ∧
          (∃ Bx : ℝ, ∀ t ≥ 0, |x t| ≤ Bx) :=
  Dynamics.hasScalarExpDichotomy_zero_iff_forall_bounded_inhomog
    (continuousOn_levinsDiff hc_cont he_cont) (bounded_levinsDiff hc_bdd he_bdd)

/-- **Coppel sign characterization (`(i)`) for `levinsDiff e c`**: `β⁺(levinsDiff e c) < 0` if
and only if for every bounded continuous forcing `v` on `[0, ∞)`, all solutions of
`x'(t) = levinsDiff e c t * x(t) + v(t)` on `[0, ∞)` are bounded. -/
theorem levins_bohlUpper_neg_iff_forall_inhomog_bounded {c e : ℝ → ℝ}
    (hc_cont : ContinuousOn c (Ici 0)) (he_cont : ContinuousOn e (Ici 0))
    (hc_bdd : ∃ M : ℝ, ∀ t ≥ 0, |c t| ≤ M) (he_bdd : ∃ M : ℝ, ∀ t ≥ 0, |e t| ≤ M) :
    Dynamics.bohlUpper (levinsDiff e c) < 0 ↔
      ∀ v : ℝ → ℝ, ContinuousOn v (Ici 0) → (∃ Mv : ℝ, ∀ t ≥ 0, |v t| ≤ Mv) →
        ∀ x : ℝ → ℝ,
          (∀ t ∈ Ici 0, HasDerivWithinAt x (levinsDiff e c t * x t + v t) (Ici 0) t) →
          ∃ Bx : ℝ, ∀ t ≥ 0, |x t| ≤ Bx :=
  Dynamics.bohlUpper_neg_iff_forall_inhomog_bounded
    (continuousOn_levinsDiff hc_cont he_cont) (bounded_levinsDiff hc_bdd he_bdd)

/-- **Coppel sign characterization (`(ii)`) for `levinsDiff e c`**: `0 < β⁻(levinsDiff e c)` if
and only if for every bounded continuous forcing `v` on `[0, ∞)`,
`x'(t) = levinsDiff e c t * x(t) + v(t)` admits a unique bounded solution on `[0, ∞)`. -/
theorem levins_bohlLower_pos_iff_existsUnique_bounded {c e : ℝ → ℝ}
    (hc_cont : ContinuousOn c (Ici 0)) (he_cont : ContinuousOn e (Ici 0))
    (hc_bdd : ∃ M : ℝ, ∀ t ≥ 0, |c t| ≤ M) (he_bdd : ∃ M : ℝ, ∀ t ≥ 0, |e t| ≤ M) :
    0 < Dynamics.bohlLower (levinsDiff e c) ↔
      ∀ v : ℝ → ℝ, ContinuousOn v (Ici 0) → (∃ Mv : ℝ, ∀ t ≥ 0, |v t| ≤ Mv) →
        (∃ x : ℝ → ℝ,
          (∀ t ∈ Ici 0, HasDerivWithinAt x (levinsDiff e c t * x t + v t) (Ici 0) t) ∧
          (∃ Bx : ℝ, ∀ t ≥ 0, |x t| ≤ Bx)) ∧
        (∀ x₁ x₂ : ℝ → ℝ,
          (∀ t ∈ Ici 0, HasDerivWithinAt x₁ (levinsDiff e c t * x₁ t + v t) (Ici 0) t) →
          (∃ B₁ : ℝ, ∀ t ≥ 0, |x₁ t| ≤ B₁) →
          (∀ t ∈ Ici 0, HasDerivWithinAt x₂ (levinsDiff e c t * x₂ t + v t) (Ici 0) t) →
          (∃ B₂ : ℝ, ∀ t ≥ 0, |x₂ t| ≤ B₂) →
          EqOn x₁ x₂ (Ici 0)) :=
  Dynamics.bohlLower_pos_iff_existsUnique_bounded_inhomog
    (continuousOn_levinsDiff hc_cont he_cont) (bounded_levinsDiff hc_bdd he_bdd)

/-- **Coppel admissibility (`(a) ↔ (c)`) for `levinsDiff e c`**: the linear equation
`x'(t) = levinsDiff e c t * x(t)` has an exponential dichotomy on `[0, ∞)` if and only if
`z'(t) = levinsDiff e c t * z(t) + 1` admits a bounded solution on `[0, ∞)`. -/
theorem levins_hasScalarExpDichotomy_zero_iff_bounded_one {c e : ℝ → ℝ}
    (hc_cont : ContinuousOn c (Ici 0)) (he_cont : ContinuousOn e (Ici 0))
    (hc_bdd : ∃ M : ℝ, ∀ t ≥ 0, |c t| ≤ M) (he_bdd : ∃ M : ℝ, ∀ t ≥ 0, |e t| ≤ M) :
    Dynamics.HasScalarExpDichotomy (levinsDiff e c) 0 ↔
      ∃ z : ℝ → ℝ,
        (∀ t ∈ Ici 0, HasDerivWithinAt z (levinsDiff e c t * z t + 1) (Ici 0) t) ∧
        (∃ Bz : ℝ, ∀ t ≥ 0, |z t| ≤ Bz) :=
  Dynamics.hasScalarExpDichotomy_zero_iff_bounded_one
    (continuousOn_levinsDiff hc_cont he_cont) (bounded_levinsDiff hc_bdd he_bdd)

/-- **Coppel admissibility (`(a) ↔ (d)`) for `levinsDiff e c`**: the linear equation
`x'(t) = levinsDiff e c t * x(t)` has an exponential dichotomy on `[0, ∞)` if and only if there
exist a bounded continuous forcing `v` on `[0, ∞)` with `0 < liminf_{t → ∞} |v(t)|` and a bounded
solution `x` of `x'(t) = levinsDiff e c t * x(t) + v(t)` on `[0, ∞)`. -/
theorem levins_hasScalarExpDichotomy_zero_iff_exists_liminf_pos_bounded {c e : ℝ → ℝ}
    (hc_cont : ContinuousOn c (Ici 0)) (he_cont : ContinuousOn e (Ici 0))
    (hc_bdd : ∃ M : ℝ, ∀ t ≥ 0, |c t| ≤ M) (he_bdd : ∃ M : ℝ, ∀ t ≥ 0, |e t| ≤ M) :
    Dynamics.HasScalarExpDichotomy (levinsDiff e c) 0 ↔
      ∃ v : ℝ → ℝ, ContinuousOn v (Ici 0) ∧ (∃ Mv : ℝ, ∀ t ≥ 0, |v t| ≤ Mv) ∧
        (0 < Filter.liminf (fun t ↦ |v t|) Filter.atTop) ∧
        ∃ x : ℝ → ℝ,
          (∀ t ∈ Ici 0, HasDerivWithinAt x (levinsDiff e c t * x t + v t) (Ici 0) t) ∧
          (∃ Bx : ℝ, ∀ t ≥ 0, |x t| ≤ Bx) :=
  Dynamics.hasScalarExpDichotomy_zero_iff_exists_liminf_pos_bounded
    (continuousOn_levinsDiff hc_cont he_cont) (bounded_levinsDiff hc_bdd he_bdd)

end CoppelSpecialization

/-! ### 2. Critical spectral regime and periodic critical extinction -/

section CriticalRegime

/-- **Critical spectral regime**: for bounded continuous rates `c, e` on `[0, ∞)` with
`c(t) ≥ c⋆ > 0`, if `0 ∈ [β⁻(e - c), β⁺(e - c)]`, then every positive solution `p` of the
nonautonomous Levins ODE on `[0, ∞)` satisfies `liminf_{t → ∞} p(t) = 0`. -/
theorem levins_liminf_zero_of_zero_mem_spectrum {c e p : ℝ → ℝ}
    (hc_cont : ContinuousOn c (Ici 0)) (he_cont : ContinuousOn e (Ici 0))
    (hc_bdd : ∃ M : ℝ, ∀ t ≥ 0, |c t| ≤ M) (he_bdd : ∃ M : ℝ, ∀ t ≥ 0, |e t| ≤ M)
    (hcStar : ∃ cStar > 0, ∀ t ≥ 0, cStar ≤ c t)
    (hp : IsLevinsSolOn c e p (Ici 0)) (hp₀ : 0 < p 0)
    (hzero : (0 : ℝ) ∈ Icc (Dynamics.bohlLower (levinsDiff e c))
      (Dynamics.bohlUpper (levinsDiff e c))) :
    Filter.liminf p Filter.atTop = 0 := by
  obtain ⟨cStar, hcStar_pos, hcStar_le⟩ := hcStar
  obtain ⟨Md, hMd⟩ := bounded_levinsDiff hc_bdd he_bdd
  have hMd_nn : 0 ≤ Md := (abs_nonneg _).trans (hMd 0 le_rfl)
  have hp_pos : ∀ t ≥ 0, 0 < p t := pos_of_isLevinsSolOn hc_cont he_cont hp hp₀
  let u : ℝ → ℝ := Dynamics.inhomogSol (levinsDiff e c) c 0 (p 0)⁻¹
  have hu_eq : ∀ t ≥ 0, u t = (p t)⁻¹ := fun t ht ↦ by
    have hform := levins_explicit_formula hc_cont he_cont hp₀ hp t ht
    rw [hform, levinsSol_apply, inv_inv]
    rfl
  have hu_deriv : ∀ t ∈ Ici 0, HasDerivWithinAt u (levinsDiff e c t * u t + c t) (Ici 0) t :=
    Dynamics.hasDerivWithinAt_inhomogSol (continuousOn_levinsDiff hc_cont he_cont) hc_cont le_rfl
      (p 0)⁻¹
  have hu_cont : ContinuousOn u (Ici 0) := fun t ht ↦ (hu_deriv t ht).continuousWithinAt
  have hc_abs_bdd_le : IsBoundedUnder (· ≤ ·) atTop (fun t ↦ |c t|) := by
    obtain ⟨Mc, hMc⟩ := hc_bdd
    exact isBoundedUnder_of_eventually_le ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hMc t ht)
  have hc_liminf_pos : 0 < Filter.liminf (fun t ↦ |c t|) atTop := by
    have hge : cStar ≤ Filter.liminf (fun t ↦ |c t|) atTop :=
      le_liminf_of_le hc_abs_bdd_le.isCoboundedUnder_ge
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hcStar_le t ht).trans (le_abs_self _))
    exact hcStar_pos.trans_le hge
  have hnodic : ¬ Dynamics.HasScalarExpDichotomy (levinsDiff e c) 0 := by
    rw [levins_hasScalarExpDichotomy_zero_iff hc_bdd he_bdd]; exact not_not.mpr hzero
  have hu_unbdd : ¬ ∃ Bu : ℝ, ∀ t ≥ 0, |u t| ≤ Bu := by
    intro hbdd
    apply hnodic
    exact (levins_hasScalarExpDichotomy_zero_iff_exists_liminf_pos_bounded
      hc_cont he_cont hc_bdd he_bdd).mpr
      ⟨c, hc_cont, hc_bdd, hc_liminf_pos, u, hu_deriv, hbdd⟩
  have htrans_lb : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t - s ≤ 1 →
      Real.exp (-Md) ≤ levinsTransition e c t s := fun s t hs hst hle1 ↦ by
    have hnorm : |∫ r in s..t, levinsDiff e c r| ≤ Md * |t - s| := by
      calc |∫ r in s..t, levinsDiff e c r|
          = ‖∫ r in s..t, levinsDiff e c r‖ := (Real.norm_eq_abs _).symm
        _ ≤ Md * |t - s| := intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ by
            have hr0 : 0 ≤ r := (ordConnected_Ici.uIcc_subset hs (hs.trans hst))
              (uIoc_subset_uIcc hr)
            simpa only [Real.norm_eq_abs] using hMd r hr0
    rw [abs_of_nonneg (sub_nonneg.mpr hst)] at hnorm
    have hneg_le : -Md ≤ ∫ r in s..t, levinsDiff e c r := by
      linarith [(abs_le.mp hnorm).1, mul_le_mul_of_nonneg_left hle1 hMd_nn]
    rw [levinsTransition_apply, Real.exp_le_exp]
    exact hneg_le
  let u_min : ℝ := min (Real.exp (-Md) * (p 0)⁻¹) (Real.exp (-Md) * cStar)
  have hu_min_pos : 0 < u_min :=
    lt_min (mul_pos (Real.exp_pos _) (inv_pos.mpr hp₀)) (mul_pos (Real.exp_pos _) hcStar_pos)
  have hp_ub : ∀ t ≥ 0, p t ≤ u_min⁻¹ := fun t ht ↦ by
    have hu_ge : u_min ≤ (p t)⁻¹ := by
      rw [← hu_eq t ht]
      dsimp only [u]
      rw [Dynamics.inhomogSol_apply]
      change u_min ≤ levinsTransition e c t 0 * (p 0)⁻¹ +
        ∫ s in (0 : ℝ)..t, levinsTransition e c t s * c s
      by_cases ht1 : t ≤ 1
      · have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, levinsTransition e c t s * c s :=
          intervalIntegral.integral_nonneg ht fun s hs ↦
            mul_nonneg (levinsTransition_pos e c t s).le (hcStar_pos.le.trans (hcStar_le s hs.1))
        have htr : Real.exp (-Md) ≤ levinsTransition e c t 0 :=
          htrans_lb 0 t le_rfl ht (by linarith)
        have hmul : Real.exp (-Md) * (p 0)⁻¹ ≤ levinsTransition e c t 0 * (p 0)⁻¹ :=
          mul_le_mul_of_nonneg_right htr (inv_pos.mpr hp₀).le
        exact (min_le_left _ _).trans (hmul.trans (le_add_of_nonneg_right hint_nn))
      · have htm1_nn : 0 ≤ t - 1 := by linarith [lt_of_not_ge ht1]
        have hint_all : ContinuousOn (fun s ↦ levinsTransition e c t s * c s) (Icc 0 t) :=
          (ContinuousOn.mono (fun s hs ↦
            (hasDerivWithinAt_levinsTransition_snd hc_cont he_cont ht hs).continuousWithinAt)
            Icc_subset_Ici_self).mul (hc_cont.mono Icc_subset_Ici_self)
        have hint1 : IntervalIntegrable (fun s ↦ levinsTransition e c t s * c s) volume 0 (t - 1) :=
          (hint_all.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc htm1_nn
        have hint2 : IntervalIntegrable (fun s ↦ levinsTransition e c t s * c s) volume (t - 1) t :=
          (hint_all.mono (Icc_subset_Icc htm1_nn le_rfl)).intervalIntegrable_of_Icc (by linarith)
        have hsplit := (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
        have hterm0_nn : 0 ≤ levinsTransition e c t 0 * (p 0)⁻¹ :=
          mul_nonneg (levinsTransition_pos e c t 0).le (inv_pos.mpr hp₀).le
        have hint1_nn : 0 ≤ ∫ s in (0 : ℝ)..(t - 1), levinsTransition e c t s * c s :=
          intervalIntegral.integral_nonneg htm1_nn fun s hs ↦
            mul_nonneg (levinsTransition_pos e c t s).le (hcStar_pos.le.trans (hcStar_le s hs.1))
        have hint2_ge : Real.exp (-Md) * cStar ≤
            ∫ s in (t - 1)..t, levinsTransition e c t s * c s := by
          rw [show Real.exp (-Md) * cStar = ∫ _ in (t - 1)..t, Real.exp (-Md) * cStar by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
          refine intervalIntegral.integral_mono_on (by linarith)
            continuousOn_const.intervalIntegrable hint2 fun s hs ↦
            mul_le_mul (htrans_lb s t (htm1_nn.trans hs.1) hs.2 (by linarith [hs.1]))
              (hcStar_le s (htm1_nn.trans hs.1)) hcStar_pos.le (Real.exp_pos _).le
        rw [hsplit]
        exact (min_le_right _ _).trans (hint2_ge.trans (by linarith))
    simpa only [inv_inv] using (inv_le_inv₀ (inv_pos.mpr (hp_pos t ht)) hu_min_pos).mpr hu_ge
  have hp_bdd_ge : IsBoundedUnder (· ≥ ·) atTop p :=
    isBoundedUnder_of_eventually_ge ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hp_pos t ht).le)
  have hp_bdd_le : IsBoundedUnder (· ≤ ·) atTop p :=
    isBoundedUnder_of_eventually_le ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hp_ub t ht)
  refine le_antisymm ?_ (le_liminf_of_le hp_bdd_le.isCoboundedUnder_ge
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hp_pos t ht).le))
  refine (liminf_le_iff' hp_bdd_le.isCoboundedUnder_ge hp_bdd_ge).mpr fun y hy ↦ ?_
  rw [frequently_atTop]
  intro T₀
  let T₁ : ℝ := max 0 T₀
  have hT₁_nn : 0 ≤ T₁ := le_max_left _ _
  obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT₁_nn⟩
    (hu_cont.mono Icc_subset_Ici_self)
  let M_target : ℝ := max (u t_max) y⁻¹
  have hex : ∃ t ≥ T₁, M_target < u t := by
    by_contra hnot; push Not at hnot
    refine hu_unbdd ⟨max M_target 0, fun t ht ↦ ?_⟩
    rw [abs_of_pos (by rw [hu_eq t ht]; exact inv_pos.mpr (hp_pos t ht))]
    by_cases htT : t ≤ T₁
    · exact (ht_max ⟨ht, htT⟩).trans ((le_max_left _ y⁻¹).trans (le_max_left _ 0))
    · exact (hnot t (le_of_not_ge htT)).trans (le_max_left _ 0)
  obtain ⟨t, htT₁, hgt⟩ := hex
  have ht0 : 0 ≤ t := hT₁_nn.trans htT₁
  have hy_inv_lt : y⁻¹ < (p t)⁻¹ := by
    rw [← hu_eq t ht0]; exact (le_max_right _ _).trans_lt hgt
  exact ⟨t, (le_max_right 0 T₀).trans htT₁, ((inv_lt_inv₀ hy (hp_pos t ht0)).mp hy_inv_lt).le⟩

/-- **Periodic critical extinction**: when `c, e` are continuous and `ω`-periodic (`ω > 0`) with
`c(t) ≥ c⋆ > 0` on `[0, ∞)` and `0 ∈ [β⁻(e - c), β⁺(e - c)]`, every positive solution `p` of the
nonautonomous Levins ODE on `[0, ∞)` satisfies `p(t) → 0` and `limsup_{t → ∞} p(t) = 0`. -/
theorem levins_periodic_critical_tendsto_zero {ω : ℝ} (hω : 0 < ω) {c e p : ℝ → ℝ}
    (hc_cont : Continuous c) (he_cont : Continuous e)
    (hc_per : Function.Periodic c ω) (he_per : Function.Periodic e ω)
    (hcStar : ∃ cStar > 0, ∀ t ≥ 0, cStar ≤ c t)
    (hp : IsLevinsSolOn c e p (Ici 0)) (hp₀ : 0 < p 0)
    (hzero : (0 : ℝ) ∈ Icc (Dynamics.bohlLower (levinsDiff e c))
      (Dynamics.bohlUpper (levinsDiff e c))) :
    Tendsto p atTop (𝓝 0) ∧ Filter.limsup p atTop = 0 := by
  obtain ⟨cStar, hcStar_pos, hcStar_le⟩ := hcStar
  let f : ℝ → ℝ := levinsDiff e c
  have hf_cont : Continuous f := he_cont.sub hc_cont
  have hf_per : Function.Periodic f ω := fun t ↦ by
    simp only [f, levinsDiff_apply, he_per t, hc_per t]
  have hf_int : IntervalIntegrable f volume 0 ω := hf_cont.intervalIntegrable 0 ω
  have havg_eq : ODE.periodicAverage ω f = 0 := by
    have hlb : Dynamics.bohlLower (levinsDiff e c) = ODE.periodicAverage ω f :=
      Dynamics.bohlLower_periodic hω hf_cont hf_per
    have hub : Dynamics.bohlUpper (levinsDiff e c) = ODE.periodicAverage ω f :=
      Dynamics.bohlUpper_periodic hω hf_cont hf_per
    exact le_antisymm (by rw [← hlb]; exact hzero.1) (by rw [← hub]; exact hzero.2)
  have hint_zero : ∫ s in (0 : ℝ)..ω, f s = 0 := by
    rw [ODE.periodicAverage_def] at havg_eq
    exact (mul_eq_zero.mp havg_eq).resolve_left (inv_ne_zero hω.ne')
  let m : ℝ := sInf ((fun t ↦ ∫ r in (0 : ℝ)..t, f r) '' Icc 0 ω)
  let M : ℝ := sSup ((fun t ↦ ∫ r in (0 : ℝ)..t, f r) '' Icc 0 ω)
  have hprim_bd : ∀ t : ℝ, m ≤ ∫ r in (0 : ℝ)..t, f r ∧ ∫ r in (0 : ℝ)..t, f r ≤ M := fun t ↦ by
    have hlow := hf_per.sInf_add_zsmul_le_integral_of_pos hf_int hω t
    have hhi := hf_per.integral_le_sSup_add_zsmul_of_pos hf_int hω t
    simp only [hint_zero, smul_zero, add_zero] at hlow hhi
    exact ⟨hlow, hhi⟩
  let m₀ : ℝ := Real.exp (m - M)
  have hm₀_pos : 0 < m₀ := Real.exp_pos _
  have htrans_lb : ∀ t s : ℝ, m₀ ≤ levinsTransition e c t s := fun t s ↦ by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) 0 s)
      (hf_cont.intervalIntegrable (μ := volume) s t)
    have hint_ge : m - M ≤ ∫ r in s..t, levinsDiff e c r := by
      change m - M ≤ ∫ r in s..t, f r
      linarith [(hprim_bd t).1, (hprim_bd s).2]
    rw [levinsTransition_apply]
    exact Real.exp_le_exp.mpr hint_ge
  have hp_pos : ∀ t ≥ 0, 0 < p t :=
    pos_of_isLevinsSolOn hc_cont.continuousOn he_cont.continuousOn hp hp₀
  have hp_bd : ∀ t > 0, p t ≤ (m₀ * cStar)⁻¹ / t := fun t ht ↦ by
    have hform := levins_explicit_formula hc_cont.continuousOn he_cont.continuousOn hp₀ hp t ht.le
    have hPhi_int : IntervalIntegrable (fun s ↦ levinsTransition e c t s * c s) volume 0 t :=
      ((continuous_levinsTransition_snd hc_cont he_cont t).mul hc_cont).intervalIntegrable 0 t
    have hint_ge : m₀ * cStar * t ≤ ∫ s in (0 : ℝ)..t, levinsTransition e c t s * c s := by
      have hconst : m₀ * cStar * t = ∫ _ in (0 : ℝ)..t, m₀ * cStar := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
      rw [hconst]
      refine intervalIntegral.integral_mono_on ht.le continuousOn_const.intervalIntegrable
        hPhi_int fun s hs ↦ ?_
      exact mul_le_mul (htrans_lb t s) (hcStar_le s hs.1) hcStar_pos.le
        (levinsTransition_pos e c t s).le
    have hterm0 : 0 ≤ levinsTransition e c t 0 * (p 0)⁻¹ :=
      mul_nonneg (levinsTransition_pos e c t 0).le (inv_pos.mpr hp₀).le
    have hinv_ge : m₀ * cStar * t ≤ (p t)⁻¹ := by
      rw [hform, levinsSol_apply, inv_inv]
      linarith
    have hmul_pos : 0 < m₀ * cStar * t := mul_pos (mul_pos hm₀_pos hcStar_pos) ht
    have hle := (inv_le_inv₀ (inv_pos.mpr (hp_pos t ht.le)) hmul_pos).mpr hinv_ge
    rw [inv_inv] at hle
    exact hle.trans_eq (by rw [mul_inv, div_eq_mul_inv])
  have hlim_rhs : Tendsto (fun t : ℝ ↦ (m₀ * cStar)⁻¹ / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hp_tendsto : Tendsto p atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_rhs)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs, abs_of_pos (hp_pos t ht.le)]
    exact hp_bd t ht
  exact ⟨hp_tendsto, hp_tendsto.limsup_eq⟩

end CriticalRegime

/-! ### 3. Figure 1 periodic attractors and simulation regimes -/

section FigureOneRegimes

/-- **Figure 1 periodic attractor**: for `c(t) = α + sin t` and `e(t) = β + cos t` with `1 ≤ α`,
`1 ≤ β`, and `β < α`, `p_per := ODE.bernoulliPeriodicSol (2 * π) (c - e) c` is a global
`2π`-periodic solution taking values in `(0, 1)`, and every solution `p` on `[0, ∞)` with
`p(0) > 0` satisfies `|p(t) - p_per(t)| → 0` as `t → +∞`. -/
theorem levins_fig1_periodic_attractor {α β : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (hba : β < α)
    {p : ℝ → ℝ}
    (hp : IsLevinsSolOn (fun t ↦ α + Real.sin t) (fun t ↦ β + Real.cos t) p (Ici 0))
    (hp₀ : 0 < p 0) :
    let c : ℝ → ℝ := fun t ↦ α + Real.sin t
    let e : ℝ → ℝ := fun t ↦ β + Real.cos t
    let p_per : ℝ → ℝ := ODE.bernoulliPeriodicSol (2 * Real.pi) (fun t ↦ c t - e t) c
    Function.Periodic p_per (2 * Real.pi) ∧
      (∀ t : ℝ, 0 < p_per t ∧ p_per t < 1) ∧
      IsLevinsSolOn c e p_per Set.univ ∧
      Tendsto (fun t ↦ |p t - p_per t|) atTop (𝓝 0) := by
  intro c e p_per
  have hω : (0 : ℝ) < 2 * Real.pi := by positivity
  have hc_cont : Continuous c := continuous_const.fun_add Real.continuous_sin
  have he_cont : Continuous e := continuous_const.fun_add Real.continuous_cos
  have ha_cont : Continuous (fun t ↦ c t - e t) := hc_cont.fun_sub he_cont
  have hc_per : Function.Periodic c (2 * Real.pi) := fun t ↦ by simp [c, Real.sin_add_two_pi]
  have he_per : Function.Periodic e (2 * Real.pi) := fun t ↦ by simp [e, Real.cos_add_two_pi]
  have ha_per : Function.Periodic (fun t ↦ c t - e t) (2 * Real.pi) :=
    fun t ↦ by simp only [hc_per t, he_per t]
  have hc_nn : ∀ t : ℝ, 0 ≤ c t := fun t ↦ by
    have := (abs_le.mp (Real.abs_sin_le_one t)).1; dsimp [c]; linarith
  have he_nn : ∀ t : ℝ, 0 ≤ e t := fun t ↦ by
    have := (abs_le.mp (Real.abs_cos_le_one t)).1; dsimp [e]; linarith
  have hdiff_avg : ODE.periodicAverage (2 * Real.pi) (levinsDiff e c) = β - α :=
    (Dynamics.bohlLower_periodic hω (he_cont.fun_sub hc_cont)
      (fun t ↦ by simp only [hc_per t, he_per t])).symm.trans
      (levins_sin_cos_bohl α β).1
  have ha_avg : 0 < ODE.periodicAverage (2 * Real.pi) (fun t ↦ c t - e t) := by
    have hneg_eq : (fun t ↦ c t - e t) = fun t ↦ -(levinsDiff e c t) :=
      funext fun t ↦ by simp [levinsDiff_apply]
    rw [hneg_eq, ODE.periodicAverage_neg, hdiff_avg]; linarith
  have hc_avg : 0 < ODE.periodicAverage (2 * Real.pi) c := by
    have hF : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t ↦ α * t - Real.cos t) (c x) x := fun x _ ↦ by
      refine (((hasDerivAt_id x).const_mul α).fun_sub (Real.hasDerivAt_cos x)).congr_deriv ?_
      simp [c]
    rw [ODE.periodicAverage_def,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc_cont.intervalIntegrable 0 _)]
    simp only [Real.cos_two_pi, Real.cos_zero, mul_zero]
    have hcalc : (2 * Real.pi)⁻¹ * (α * (2 * Real.pi) - 1 - (0 - 1)) = α := by
      field_simp [Real.pi_ne_zero]; ring
    rw [hcalc]
    exact zero_lt_one.trans_le hα
  have hp_per_per : Function.Periodic p_per (2 * Real.pi) :=
    ODE.periodic_bernoulliPeriodicSol hω ha_cont ha_per hc_cont hc_per ha_avg
  have hp_per_pos : ∀ t : ℝ, 0 < p_per t :=
    ODE.bernoulliPeriodicSol_pos hω ha_cont ha_per hc_cont hc_per hc_nn ha_avg hc_avg
  have hp_per_sol : IsLevinsSolOn c e p_per Set.univ := by
    rw [isLevinsSolOn_iff_isBernoulliLogisticSolOn]
    exact (ODE.isBernoulliLogisticSol_bernoulliPeriodicSol
      hω ha_cont ha_per hc_cont hc_per hc_nn ha_avg hc_avg).on Set.univ
  have hp_per_0_lt : p_per 0 < 1 := by
    by_contra hge
    push Not at hge
    have hp_per_0_pos : 0 < p_per 0 := hp_per_pos 0
    have hinv_le : (p_per 0)⁻¹ - 1 ≤ 0 := by
      have : (p_per 0)⁻¹ ≤ 1 := by
        simpa only [inv_one] using (inv_le_inv₀ hp_per_0_pos zero_lt_one).mpr hge
      linarith
    have hsol_ici : IsLevinsSolOn c e p_per (Ici 0) := hp_per_sol.mono (subset_univ _)
    have h2pi_eq : p_per (2 * Real.pi) = levinsSol c e (p_per 0) (2 * Real.pi) :=
      levins_explicit_formula hc_cont.continuousOn he_cont.continuousOn hp_per_0_pos hsol_ici
        (2 * Real.pi) hω.le
    have hinv_id := levinsSol_inv_eq_one_add hc_cont.continuousOn he_cont.continuousOn
      hω.le (p₀ := p_per 0)
    have hPhi_lt : levinsTransition e c (2 * Real.pi) 0 < 1 := by
      rw [levinsTransition_apply, Real.exp_lt_one_iff]
      have hint : ∫ r in (0 : ℝ)..(2 * Real.pi), levinsDiff e c r = 2 * Real.pi * (β - α) := by
        rw [ODE.periodicAverage_def] at hdiff_avg
        have hmul := congrArg (fun x ↦ (2 * Real.pi) * x) hdiff_avg
        rwa [← mul_assoc, mul_inv_cancel₀ hω.ne', one_mul] at hmul
      rw [hint]
      nlinarith
    have hterm1 :
        (p_per 0)⁻¹ - 1 ≤ levinsTransition e c (2 * Real.pi) 0 * ((p_per 0)⁻¹ - 1) := by
      nlinarith
    have hint_e_pos :
        0 < ∫ s in (0 : ℝ)..(2 * Real.pi), levinsTransition e c (2 * Real.pi) s * e s := by
      have hPhi_cont := continuous_levinsTransition_snd hc_cont he_cont (2 * Real.pi)
      refine intervalIntegral.integral_pos hω (hPhi_cont.mul he_cont).continuousOn
        (fun s _ ↦ mul_nonneg (levinsTransition_pos _ _ _ _).le (he_nn s))
        ⟨0, left_mem_Icc.mpr hω.le, mul_pos (levinsTransition_pos _ _ _ _)
          (by dsimp [e]; rw [Real.cos_zero]; linarith)⟩
    have hper_0 : p_per (2 * Real.pi) = p_per 0 := by
      simpa only [zero_add] using hp_per_per 0
    have hstrict : (p_per 0)⁻¹ < (p_per (2 * Real.pi))⁻¹ := by
      rw [h2pi_eq, hinv_id]; linarith
    rw [hper_0] at hstrict
    exact lt_irrefl _ hstrict
  have hp_per_lt : ∀ t : ℝ, p_per t < 1 := fun t ↦ by
    obtain ⟨n, hn⟩ := exists_nat_ge (-t / (2 * Real.pi))
    have hshift_nn : 0 ≤ t + (n : ℝ) * (2 * Real.pi) := by
      linarith [(div_le_iff₀ hω).mp hn]
    have hp_eq : p_per t = p_per (t + (n : ℝ) * (2 * Real.pi)) := by
      simpa only [nsmul_eq_mul] using (hp_per_per.nsmul n t).symm
    rw [hp_eq, levins_explicit_formula hc_cont.continuousOn he_cont.continuousOn (hp_per_pos 0)
      (hp_per_sol.mono (subset_univ _)) _ hshift_nn]
    exact (levinsSol_lt_one_of_lt_one hc_cont.continuousOn he_cont.continuousOn
      (fun s _ ↦ he_nn s) (hp_per_pos 0) hp_per_0_lt hshift_nn).2
  have hp_pos : ∀ t ∈ Ici 0, 0 < p t :=
    pos_of_isLevinsSolOn hc_cont.continuousOn he_cont.continuousOn hp hp₀
  have hp_bern : ODE.IsBernoulliLogisticSolOn (fun t ↦ c t - e t) c p (Ici 0) :=
    (isLevinsSolOn_iff_isBernoulliLogisticSolOn c e p (Ici 0)).mp hp
  exact ⟨hp_per_per, fun t ↦ ⟨hp_per_pos t, hp_per_lt t⟩, hp_per_sol,
    ODE.tendsto_abs_sub_bernoulliPeriodicSol_nhds_zero
      hω ha_cont ha_per hc_cont hc_per hc_nn ha_avg hc_avg hp_bern hp_pos⟩

private lemma fig1_persistent_regime {α β : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (hba : β < α) :
    let c : ℝ → ℝ := fun t ↦ α + Real.sin t
    let e : ℝ → ℝ := fun t ↦ β + Real.cos t
    let p_per : ℝ → ℝ := ODE.bernoulliPeriodicSol (2 * Real.pi) (fun t ↦ c t - e t) c
    Dynamics.bohlLower (levinsDiff e c) = β - α ∧
      Dynamics.bohlUpper (levinsDiff e c) = β - α ∧
      IsLevinsSolOn c e (levinsSol c e (1 / 10)) (Ici 0) ∧
      levinsSol c e (1 / 10) 0 = 1 / 10 ∧
      ∀ p : ℝ → ℝ, IsLevinsSolOn c e p (Ici 0) → p 0 = 1 / 10 →
        Function.Periodic p_per (2 * Real.pi) ∧
        (∀ t : ℝ, 0 < p_per t ∧ p_per t < 1) ∧
        IsLevinsSolOn c e p_per Set.univ ∧
        (∀ t ≥ 0, 0 < p t ∧ p t ≤ 1) ∧
        (∃ p_min T₀ : ℝ, 0 < p_min ∧ 0 ≤ T₀ ∧ ∀ t ≥ T₀, p_min ≤ p t) ∧
        Tendsto (fun t ↦ |p t - p_per t|) atTop (𝓝 0) := by
  intro c e p_per
  have hc_cont : ContinuousOn c (Ici 0) :=
    (continuous_const.fun_add Real.continuous_sin).continuousOn
  have he_cont : ContinuousOn e (Ici 0) :=
    (continuous_const.fun_add Real.continuous_cos).continuousOn
  have hc_nn : ∀ t ≥ 0, 0 ≤ c t := fun t _ ↦ by
    have := (abs_le.mp (Real.abs_sin_le_one t)).1; dsimp [c]; linarith
  obtain ⟨hlb, hub⟩ := levins_sin_cos_bohl α β
  refine ⟨hlb, hub, isLevinsSolOn_levinsSol_Ici hc_cont he_cont hc_nn (by norm_num),
    levinsSol_zero c e (1 / 10), fun p hp hp₀ ↦ ?_⟩
  have hp₀_pos : 0 < p 0 := by rw [hp₀]; norm_num
  have hp₀_le : p 0 ≤ 1 := by rw [hp₀]; norm_num
  obtain ⟨hper, hper_bd, hper_sol, hconv⟩ :=
    levins_fig1_periodic_attractor hα hβ hba hp hp₀_pos
  obtain ⟨hinv, hpers, _⟩ := levins_sin_cos_dichotomy hα hβ hp hp₀_pos
  exact ⟨hper, hper_bd, hper_sol, hinv hp₀_le, hpers hba, hconv⟩

private lemma fig1_extinct_regime {α β : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (hab : α < β) :
    let c : ℝ → ℝ := fun t ↦ α + Real.sin t
    let e : ℝ → ℝ := fun t ↦ β + Real.cos t
    Dynamics.bohlLower (levinsDiff e c) = β - α ∧
      Dynamics.bohlUpper (levinsDiff e c) = β - α ∧
      IsLevinsSolOn c e (levinsSol c e (1 / 10)) (Ici 0) ∧
      levinsSol c e (1 / 10) 0 = 1 / 10 ∧
      ∀ p : ℝ → ℝ, IsLevinsSolOn c e p (Ici 0) → p 0 = 1 / 10 →
        ∃ L η : ℝ, 1 ≤ L ∧ 0 < η ∧
          (∀ t ≥ 0, 0 < p t ∧ p t ≤ L * Real.exp (-η * t)) ∧
          Tendsto p atTop (𝓝 0) := by
  intro c e
  have hc_cont : ContinuousOn c (Ici 0) :=
    (continuous_const.fun_add Real.continuous_sin).continuousOn
  have he_cont : ContinuousOn e (Ici 0) :=
    (continuous_const.fun_add Real.continuous_cos).continuousOn
  have hc_nn : ∀ t ≥ 0, 0 ≤ c t := fun t _ ↦ by
    have := (abs_le.mp (Real.abs_sin_le_one t)).1; dsimp [c]; linarith
  obtain ⟨hlb, hub⟩ := levins_sin_cos_bohl α β
  refine ⟨hlb, hub, isLevinsSolOn_levinsSol_Ici hc_cont he_cont hc_nn (by norm_num),
    levinsSol_zero c e (1 / 10), fun p hp hp₀ ↦ ?_⟩
  have hp₀_pos : 0 < p 0 := by rw [hp₀]; norm_num
  exact (levins_sin_cos_dichotomy hα hβ hp hp₀_pos).2.2 hab

/-- **Four Figure 1 simulation regimes (`species_all.png`)**: for `c(t) = α + sin t`,
`e(t) = β + cos t`, and initial occupancy `p(0) = 1 / 10`:
1. `(α, β) = (3.5, 2)`: `β⁻ = β⁺ = -1.5`, persistence and convergence to the positive `2π`-periodic
   attractor `p_per₁`;
2. `(α, β) = (2.5, 2)`: `β⁻ = β⁺ = -0.5`, persistence and convergence to the positive `2π`-periodic
   attractor `p_per₂`;
3. `(α, β) = (1.5, 2)`: `β⁻ = β⁺ = 0.5`, exponential extinction to `0`;
4. `(α, β) = (1.1, 2)`: `β⁻ = β⁺ = 0.9`, exponential extinction to `0`. -/
theorem levins_fig1_regimes :
    (let c₁ : ℝ → ℝ := fun t ↦ 3.5 + Real.sin t
     let e₁ : ℝ → ℝ := fun t ↦ 2 + Real.cos t
     let p_per₁ : ℝ → ℝ := ODE.bernoulliPeriodicSol (2 * Real.pi) (fun t ↦ c₁ t - e₁ t) c₁
     Dynamics.bohlLower (levinsDiff e₁ c₁) = -1.5 ∧
       Dynamics.bohlUpper (levinsDiff e₁ c₁) = -1.5 ∧
       IsLevinsSolOn c₁ e₁ (levinsSol c₁ e₁ (1 / 10)) (Ici 0) ∧
       levinsSol c₁ e₁ (1 / 10) 0 = 1 / 10 ∧
       ∀ p : ℝ → ℝ, IsLevinsSolOn c₁ e₁ p (Ici 0) → p 0 = 1 / 10 →
         Function.Periodic p_per₁ (2 * Real.pi) ∧
         (∀ t : ℝ, 0 < p_per₁ t ∧ p_per₁ t < 1) ∧
         IsLevinsSolOn c₁ e₁ p_per₁ Set.univ ∧
         (∀ t ≥ 0, 0 < p t ∧ p t ≤ 1) ∧
         (∃ p_min T₀ : ℝ, 0 < p_min ∧ 0 ≤ T₀ ∧ ∀ t ≥ T₀, p_min ≤ p t) ∧
         Tendsto (fun t ↦ |p t - p_per₁ t|) atTop (𝓝 0)) ∧
    (let c₂ : ℝ → ℝ := fun t ↦ 2.5 + Real.sin t
     let e₂ : ℝ → ℝ := fun t ↦ 2 + Real.cos t
     let p_per₂ : ℝ → ℝ := ODE.bernoulliPeriodicSol (2 * Real.pi) (fun t ↦ c₂ t - e₂ t) c₂
     Dynamics.bohlLower (levinsDiff e₂ c₂) = -0.5 ∧
       Dynamics.bohlUpper (levinsDiff e₂ c₂) = -0.5 ∧
       IsLevinsSolOn c₂ e₂ (levinsSol c₂ e₂ (1 / 10)) (Ici 0) ∧
       levinsSol c₂ e₂ (1 / 10) 0 = 1 / 10 ∧
       ∀ p : ℝ → ℝ, IsLevinsSolOn c₂ e₂ p (Ici 0) → p 0 = 1 / 10 →
         Function.Periodic p_per₂ (2 * Real.pi) ∧
         (∀ t : ℝ, 0 < p_per₂ t ∧ p_per₂ t < 1) ∧
         IsLevinsSolOn c₂ e₂ p_per₂ Set.univ ∧
         (∀ t ≥ 0, 0 < p t ∧ p t ≤ 1) ∧
         (∃ p_min T₀ : ℝ, 0 < p_min ∧ 0 ≤ T₀ ∧ ∀ t ≥ T₀, p_min ≤ p t) ∧
         Tendsto (fun t ↦ |p t - p_per₂ t|) atTop (𝓝 0)) ∧
    (let c₃ : ℝ → ℝ := fun t ↦ 1.5 + Real.sin t
     let e₃ : ℝ → ℝ := fun t ↦ 2 + Real.cos t
     Dynamics.bohlLower (levinsDiff e₃ c₃) = 0.5 ∧
       Dynamics.bohlUpper (levinsDiff e₃ c₃) = 0.5 ∧
       IsLevinsSolOn c₃ e₃ (levinsSol c₃ e₃ (1 / 10)) (Ici 0) ∧
       levinsSol c₃ e₃ (1 / 10) 0 = 1 / 10 ∧
       ∀ p : ℝ → ℝ, IsLevinsSolOn c₃ e₃ p (Ici 0) → p 0 = 1 / 10 →
         ∃ L η : ℝ, 1 ≤ L ∧ 0 < η ∧
           (∀ t ≥ 0, 0 < p t ∧ p t ≤ L * Real.exp (-η * t)) ∧
           Tendsto p atTop (𝓝 0)) ∧
    (let c₄ : ℝ → ℝ := fun t ↦ 1.1 + Real.sin t
     let e₄ : ℝ → ℝ := fun t ↦ 2 + Real.cos t
     Dynamics.bohlLower (levinsDiff e₄ c₄) = 0.9 ∧
       Dynamics.bohlUpper (levinsDiff e₄ c₄) = 0.9 ∧
       IsLevinsSolOn c₄ e₄ (levinsSol c₄ e₄ (1 / 10)) (Ici 0) ∧
       levinsSol c₄ e₄ (1 / 10) 0 = 1 / 10 ∧
       ∀ p : ℝ → ℝ, IsLevinsSolOn c₄ e₄ p (Ici 0) → p 0 = 1 / 10 →
         ∃ L η : ℝ, 1 ≤ L ∧ 0 < η ∧
           (∀ t ≥ 0, 0 < p t ∧ p t ≤ L * Real.exp (-η * t)) ∧
           Tendsto p atTop (𝓝 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [show (2 : ℝ) - 3.5 = -1.5 by norm_num] using
      fig1_persistent_regime (α := 3.5) (β := 2) (by norm_num) (by norm_num) (by norm_num)
  · simpa only [show (2 : ℝ) - 2.5 = -0.5 by norm_num] using
      fig1_persistent_regime (α := 2.5) (β := 2) (by norm_num) (by norm_num) (by norm_num)
  · simpa only [show (2 : ℝ) - 1.5 = 0.5 by norm_num] using
      fig1_extinct_regime (α := 1.5) (β := 2) (by norm_num) (by norm_num) (by norm_num)
  · simpa only [show (2 : ℝ) - 1.1 = 0.9 by norm_num] using
      fig1_extinct_regime (α := 1.1) (β := 2) (by norm_num) (by norm_num) (by norm_num)

end FigureOneRegimes

/-! ### 4. Section 4.4 extensions of the Levins model -/

section Extensions

/-- Solution predicate for the general nonautonomous metapopulation ODE
`p'(t) = c(t) C(p(t)) - e(t) E(p(t))` within `S ⊆ ℝ`. -/
def IsGeneralLevinsSolOn (C E c e p : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, HasDerivWithinAt p (c t * C (p t) - e t * E (p t)) S t

/-- Definitional equality for `IsGeneralLevinsSolOn`. -/
theorem isGeneralLevinsSolOn_def (C E c e p : ℝ → ℝ) (S : Set ℝ) :
    IsGeneralLevinsSolOn C E c e p S =
      (∀ t ∈ S, HasDerivWithinAt p (c t * C (p t) - e t * E (p t)) S t) := rfl

/-- Characterization of `IsGeneralLevinsSolOn`. -/
@[simp, grind =]
theorem isGeneralLevinsSolOn_iff (C E c e p : ℝ → ℝ) (S : Set ℝ) :
    IsGeneralLevinsSolOn C E c e p S ↔
      ∀ t ∈ S, HasDerivWithinAt p (c t * C (p t) - e t * E (p t)) S t := Iff.rfl

/-- Subset restriction for `IsGeneralLevinsSolOn`. -/
theorem IsGeneralLevinsSolOn.mono {C E c e p : ℝ → ℝ} {S T : Set ℝ}
    (hp : IsGeneralLevinsSolOn C E c e p T) (hST : S ⊆ T) :
    IsGeneralLevinsSolOn C E c e p S :=
  fun t ht ↦ (hp t (hST ht)).mono hST

/-- Continuity on `S` of any solution of the general metapopulation ODE on `S`. -/
theorem IsGeneralLevinsSolOn.continuousOn {C E c e p : ℝ → ℝ} {S : Set ℝ}
    (hp : IsGeneralLevinsSolOn C E c e p S) : ContinuousOn p S :=
  fun t ht ↦ (hp t ht).continuousWithinAt

/-- The nonautonomous Levins model is the specialization of `IsGeneralLevinsSolOn` with
`C(x) = x (1 - x)` and `E(x) = x`. -/
theorem isLevinsSolOn_iff_isGeneralLevinsSolOn (c e p : ℝ → ℝ) (S : Set ℝ) :
    IsLevinsSolOn c e p S ↔
      IsGeneralLevinsSolOn (fun x ↦ x * (1 - x)) (fun x ↦ x) c e p S :=
  forall₂_congr fun _ _ ↦ by rw [mul_assoc]

/-! #### Case I: Rescue effect with propagule rain -/

/-- Solution predicate for Case I (rescue effect and propagule rain):
`p'(t) = c(t) (1 - p(t)) - e(t) p(t) (1 - p(t))` within `S ⊆ ℝ`. -/
def IsRescuePropaguleSolOn (c e p : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, HasDerivWithinAt p (c t * (1 - p t) - e t * p t * (1 - p t)) S t

/-- Definitional equality for `IsRescuePropaguleSolOn`. -/
theorem isRescuePropaguleSolOn_def (c e p : ℝ → ℝ) (S : Set ℝ) :
    IsRescuePropaguleSolOn c e p S =
      (∀ t ∈ S, HasDerivWithinAt p (c t * (1 - p t) - e t * p t * (1 - p t)) S t) := rfl

/-- Characterization of `IsRescuePropaguleSolOn`. -/
@[simp, grind =]
theorem isRescuePropaguleSolOn_iff (c e p : ℝ → ℝ) (S : Set ℝ) :
    IsRescuePropaguleSolOn c e p S ↔
      ∀ t ∈ S, HasDerivWithinAt p (c t * (1 - p t) - e t * p t * (1 - p t)) S t := Iff.rfl

/-- Subset restriction for `IsRescuePropaguleSolOn`. -/
theorem IsRescuePropaguleSolOn.mono {c e p : ℝ → ℝ} {S T : Set ℝ}
    (hp : IsRescuePropaguleSolOn c e p T) (hST : S ⊆ T) :
    IsRescuePropaguleSolOn c e p S :=
  fun t ht ↦ (hp t (hST ht)).mono hST

/-- Continuity on `S` of any solution of Case I on `S`. -/
theorem IsRescuePropaguleSolOn.continuousOn {c e p : ℝ → ℝ} {S : Set ℝ}
    (hp : IsRescuePropaguleSolOn c e p S) : ContinuousOn p S :=
  fun t ht ↦ (hp t ht).continuousWithinAt

/-- Case I is the specialization of `IsGeneralLevinsSolOn` with `C(x) = 1 - x` and
`E(x) = x (1 - x)`. -/
theorem isRescuePropaguleSolOn_iff_isGeneralLevinsSolOn (c e p : ℝ → ℝ) (S : Set ℝ) :
    IsRescuePropaguleSolOn c e p S ↔
      IsGeneralLevinsSolOn (fun x ↦ 1 - x) (fun x ↦ x * (1 - x)) c e p S :=
  forall₂_congr fun _ _ ↦ by rw [mul_assoc]

private lemma rescuePropagule_complement_linear {c e p : ℝ → ℝ}
    (hc_cont : ContinuousOn c (Ici 0)) (he_cont : ContinuousOn e (Ici 0))
    (hp : IsRescuePropaguleSolOn c e p (Ici 0)) :
    (∀ t ≥ 0, 1 - p t = Real.exp (∫ s in (0 : ℝ)..t, (e s * p s - c s)) * (1 - p 0)) ∧
      ODE.IsBernoulliLogisticSolOn (levinsDiff e c) e (fun t ↦ 1 - p t) (Ici 0) := by
  let q : ℝ → ℝ := fun t ↦ 1 - p t
  let g : ℝ → ℝ := fun t ↦ e t * p t - c t
  have hq_deriv : ∀ t ∈ Ici 0, HasDerivWithinAt q (g t • q t) (Ici 0) t := fun t ht ↦
    ((hasDerivWithinAt_const t (Ici 0) (1 : ℝ)).sub (hp t ht)).congr_deriv
      (by simp only [q, g, smul_eq_mul]; ring)
  have hg_cont : ContinuousOn g (Ici 0) := (he_cont.mul hp.continuousOn).sub hc_cont
  have hq_eq : ∀ t ≥ 0, q t = Real.exp (∫ s in (0 : ℝ)..t, g s) * q 0 := fun t ht ↦ by
    simpa only [smul_eq_mul] using
      TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Ici hg_cont hq_deriv
        self_mem_Ici ht
  exact ⟨hq_eq, fun t ht ↦ (hq_deriv t ht).congr_deriv
    (by simp only [q, g, levinsDiff_apply, smul_eq_mul]; ring)⟩

private lemma rescuePropagule_complement_formula {c e p : ℝ → ℝ}
    (hc_cont : ContinuousOn c (Ici 0)) (he_cont : ContinuousOn e (Ici 0))
    (hp : IsRescuePropaguleSolOn c e p (Ici 0)) (hp₀ : p 0 < 1) :
    ∀ t ≥ 0,
      1 - p t = levinsTransition e c t 0 /
        ((1 - p 0)⁻¹ + ∫ s in (0 : ℝ)..t, e s * levinsTransition e c s 0) := by
  intro t ht
  obtain ⟨hq_eq, hq_bern⟩ := rescuePropagule_complement_linear hc_cont he_cont hp
  have hq_pos : ∀ s ∈ Ici 0, 0 < 1 - p s := fun s hs ↦ by
    rw [hq_eq s hs]
    exact mul_pos (Real.exp_pos _) (sub_pos.mpr hp₀)
  have hbern := ODE.eqOn_bernoulliLogisticIVP_of_isBernoulliLogisticSolOn
    (continuousOn_levinsDiff hc_cont he_cont) he_cont hq_bern hq_pos ht
  rw [ODE.bernoulliLogisticIVP_def] at hbern
  simpa only [levinsTransition_apply] using hbern

/-- **Case I persistence under `β⁺(e - c) < 0`**: for bounded continuous rates on `[0, ∞)` with
`e ≥ 0`, `β⁺(e - c) < 0`, and `p(0) ≤ 1`, every solution `p` of Case I satisfies
`|1 - p(t)| ≤ K * |1 - p(0)| * exp(-α * t)` and converges exponentially to `1`. -/
theorem rescuePropagule_persistence_of_bohlUpper_neg {c e p : ℝ → ℝ}
    (hc_cont : ContinuousOn c (Ici 0)) (he_cont : ContinuousOn e (Ici 0))
    (hc_bdd : ∃ M : ℝ, ∀ t ≥ 0, |c t| ≤ M) (he_bdd : ∃ M : ℝ, ∀ t ≥ 0, |e t| ≤ M)
    (he_nn : ∀ t ≥ 0, 0 ≤ e t)
    (hp : IsRescuePropaguleSolOn c e p (Ici 0)) (hp₀ : p 0 ≤ 1)
    (hbohl : Dynamics.bohlUpper (levinsDiff e c) < 0) :
    ∃ K α : ℝ, 1 ≤ K ∧ 0 < α ∧
      (∀ t ≥ 0, |1 - p t| ≤ K * |1 - p 0| * Real.exp (-α * t)) ∧
      Tendsto p atTop (𝓝 1) := by
  obtain ⟨K, α, hK, hα, hfwd⟩ :=
    (levins_hasForwardScalarExpDichotomy_iff hc_bdd he_bdd 0).mpr hbohl
  have hbound : ∀ t ≥ 0, |1 - p t| ≤ K * |1 - p 0| * Real.exp (-α * t) := by
    rcases eq_or_lt_of_le hp₀ with hp1 | hp_lt
    · obtain ⟨hq_eq, _⟩ := rescuePropagule_complement_linear hc_cont he_cont hp
      intro t ht
      have hq0 : 1 - p 0 = 0 := sub_eq_zero.mpr hp1.symm
      rw [hq_eq t ht, hq0, mul_zero, abs_zero]
      positivity
    · intro t ht
      have hform := rescuePropagule_complement_formula hc_cont he_cont hp hp_lt t ht
      have hq0_pos : 0 < 1 - p 0 := sub_pos.mpr hp_lt
      have hden_ge : (1 - p 0)⁻¹ ≤
          (1 - p 0)⁻¹ + ∫ s in (0 : ℝ)..t, e s * levinsTransition e c s 0 :=
        le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht fun s hs ↦
          mul_nonneg (he_nn s hs.1) (levinsTransition_pos e c s 0).le)
      have hq_pos : 0 < 1 - p t := by
        rw [hform]; exact div_pos (levinsTransition_pos _ _ _ _)
          ((inv_pos.mpr hq0_pos).trans_le hden_ge)
      have hq_le : 1 - p t ≤ levinsTransition e c t 0 * (1 - p 0) := by
        rw [hform, ← div_inv_eq_mul]
        exact div_le_div_of_nonneg_left (levinsTransition_pos _ _ _ _).le
          (inv_pos.mpr hq0_pos) hden_ge
      have hprop := hfwd t 0 le_rfl ht
      simp only [sub_zero, neg_zero, zero_mul, Real.exp_zero, mul_one] at hprop
      rw [abs_of_pos hq_pos, abs_of_pos hq0_pos]
      exact hq_le.trans ((mul_le_mul_of_nonneg_right hprop hq0_pos.le).trans_eq (by ring))
  have hlim_sub : Tendsto (fun t : ℝ ↦ p t - 1) atTop (𝓝 0) :=
    tendsto_zero_of_abs_le_exp_neg (K * |1 - p 0|) hα fun t ht ↦ by
      rw [← abs_neg, neg_sub]; exact hbound t ht
  exact ⟨K, α, hK, hα, hbound, tendsto_sub_nhds_zero_iff.mp hlim_sub⟩

/-- **Repaired Case I asymptotic formula under `0 < β⁻(e - c)`**: for bounded continuous rates on
`[0, ∞)` with `e ≥ 0`, `0 < β⁻(e - c)`, and `p(0) < 1`, any solution `p` of Case I satisfies
`p(t) = 1 - ((∫ s in 0..t, (Φ(t, s))⁻¹ e(s)) + r(t))⁻¹` with `|r(t)| ≤ C exp(-η t)`. -/
theorem rescuePropagule_asymptotic_of_bohlLower_pos {c e p : ℝ → ℝ}
    (hc_cont : ContinuousOn c (Ici 0)) (he_cont : ContinuousOn e (Ici 0))
    (hc_bdd : ∃ M : ℝ, ∀ t ≥ 0, |c t| ≤ M) (he_bdd : ∃ M : ℝ, ∀ t ≥ 0, |e t| ≤ M)
    (he_nn : ∀ t ≥ 0, 0 ≤ e t)
    (hp : IsRescuePropaguleSolOn c e p (Ici 0)) (hp₀ : p 0 < 1)
    (hbohl : 0 < Dynamics.bohlLower (levinsDiff e c)) :
    ∃ r : ℝ → ℝ,
      (∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ t ≥ 0, |r t| ≤ C * Real.exp (-η * t)) ∧
      ∀ t ≥ 0,
        p t = 1 - ((∫ s in (0 : ℝ)..t, (levinsTransition e c t s)⁻¹ * e s) + r t)⁻¹ := by
  obtain ⟨L, η, hL, hη, hbwd⟩ :=
    (levins_hasBackwardScalarExpDichotomy_iff hc_bdd he_bdd 0).mpr hbohl
  let r : ℝ → ℝ := fun t ↦ levinsTransition e c 0 t * (1 - p 0)⁻¹
  have hq0_pos : 0 < 1 - p 0 := sub_pos.mpr hp₀
  let C : ℝ := L * (1 - p 0)⁻¹
  have hC_pos : 0 < C := mul_pos (zero_lt_one.trans_le hL) (inv_pos.mpr hq0_pos)
  have hr_bd : ∀ t ≥ 0, |r t| ≤ C * Real.exp (-η * t) := fun t ht ↦ by
    have hprop := hbwd 0 t le_rfl ht
    simp only [sub_zero, neg_zero, zero_mul, Real.exp_zero, mul_one] at hprop
    change levinsTransition e c 0 t ≤ L * Real.exp (-η * t) at hprop
    rw [abs_of_pos (mul_pos (levinsTransition_pos _ _ _ _) (inv_pos.mpr hq0_pos))]
    exact (mul_le_mul_of_nonneg_right hprop (inv_pos.mpr hq0_pos).le).trans_eq (by ring)
  refine ⟨r, ⟨C, η, hC_pos, hη, hr_bd⟩, fun t ht ↦ ?_⟩
  have hform := rescuePropagule_complement_formula hc_cont he_cont hp hp₀ t ht
  have hPhi_ne : levinsTransition e c t 0 ≠ 0 := levinsTransition_ne_zero e c t 0
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, e s * levinsTransition e c s 0 :=
    intervalIntegral.integral_nonneg ht fun s hs ↦
      mul_nonneg (he_nn s hs.1) (levinsTransition_pos e c s 0).le
  have hden_pos : 0 < (1 - p 0)⁻¹ + ∫ s in (0 : ℝ)..t, e s * levinsTransition e c s 0 :=
    add_pos_of_pos_of_nonneg (inv_pos.mpr hq0_pos) hint_nn
  have hint_eq : (levinsTransition e c t 0)⁻¹ * ∫ s in (0 : ℝ)..t, e s * levinsTransition e c s 0 =
      ∫ s in (0 : ℝ)..t, (levinsTransition e c t s)⁻¹ * e s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun (s : ℝ) hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    rw [levinsTransition_inv e c t 0, levinsTransition_inv e c t s,
      ← mul_assoc, mul_comm (levinsTransition e c 0 t) (e s), mul_assoc,
      mul_comm (levinsTransition e c 0 t), levinsTransition_mul hc_cont he_cont hs.1 le_rfl ht,
      mul_comm]
  have hmul : (1 - p t) *
      ((∫ s in (0 : ℝ)..t, (levinsTransition e c t s)⁻¹ * e s) + r t) = 1 := by
    rw [hform, ← hint_eq]
    dsimp only [r]
    rw [← levinsTransition_inv e c t 0]
    field_simp [hPhi_ne, hden_pos.ne']
    ring
  linarith [eq_inv_of_mul_eq_one_left hmul]

private lemma integral_inv_levinsTransition_const {c e : ℝ} (hce : c < e) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, (levinsTransition (fun _ ↦ e) (fun _ ↦ c) t s)⁻¹ * e =
      e * (1 - Real.exp (-(e - c) * t)) / (e - c) := by
  have hec_pos : 0 < e - c := sub_pos.mpr hce
  have hcongr : ∫ s in (0 : ℝ)..t, (levinsTransition (fun _ ↦ e) (fun _ ↦ c) t s)⁻¹ * e =
      ∫ s in (0 : ℝ)..t, Real.exp (-(e - c) * (t - s)) * e :=
    intervalIntegral.integral_congr fun (s : ℝ) _ ↦ by
      rw [levinsTransition_apply, levinsDiff_def, intervalIntegral.integral_const, smul_eq_mul,
        ← Real.exp_neg, mul_comm (t - s) (e - c), neg_mul]
  have hcont : Continuous (fun s : ℝ ↦ Real.exp (-(e - c) * (t - s)) * e) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.fun_sub continuous_id))).mul continuous_const
  have hF : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun x ↦ (e / (e - c)) * Real.exp (-(e - c) * (t - x)))
        (Real.exp (-(e - c) * (t - s)) * e) s := fun s _ ↦ by
    have hlin : HasDerivAt (fun x ↦ -(e - c) * (t - x)) (e - c) s :=
      (((hasDerivAt_const s t).fun_sub (hasDerivAt_id s)).const_mul (-(e - c))).congr_deriv
        (by ring)
    refine (hlin.exp.const_mul (e / (e - c))).congr_deriv ?_
    field_simp [hec_pos.ne']
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable 0 t)]
  simp only [sub_self, sub_zero, mul_zero, Real.exp_zero, mul_one]
  ring

/-- **Constant-rate limit for Case I**: when `0 < c < e` and `p(0) < 1`, every solution of
`p' = c (1 - p) - e p (1 - p)` on `[0, ∞)` converges to `c / e`. -/
theorem rescuePropagule_const_tendsto {c e : ℝ} {p : ℝ → ℝ}
    (hc : 0 < c) (hce : c < e)
    (hp : IsRescuePropaguleSolOn (fun _ ↦ c) (fun _ ↦ e) p (Ici 0)) (hp₀ : p 0 < 1) :
    Tendsto p atTop (𝓝 (c / e)) := by
  have he_pos : 0 < e := hc.trans hce
  have hbohl : 0 < Dynamics.bohlLower (levinsDiff (fun _ ↦ e) (fun _ ↦ c)) := by
    rw [bohlLower_levinsDiff_const]; linarith
  obtain ⟨r, ⟨C, η, _, hη, hr_bd⟩, hp_eq⟩ := rescuePropagule_asymptotic_of_bohlLower_pos
    continuousOn_const continuousOn_const ⟨|c|, fun _ _ ↦ le_rfl⟩ ⟨|e|, fun _ _ ↦ le_rfl⟩
    (fun _ _ ↦ he_pos.le) hp hp₀ hbohl
  have hr_lim : Tendsto r atTop (𝓝 0) := tendsto_zero_of_abs_le_exp_neg C hη hr_bd
  have hec_pos : 0 < e - c := sub_pos.mpr hce
  have hint_lim : Tendsto
      (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, (levinsTransition (fun _ ↦ e) (fun _ ↦ c) t s)⁻¹ * e)
      atTop (𝓝 (e / (e - c))) := by
    have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-(e - c) * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hec_pos) tendsto_id)
    have hlim' : Tendsto (fun t : ℝ ↦ e * (1 - Real.exp (-(e - c) * t)) / (e - c))
        atTop (𝓝 (e * (1 - 0) / (e - c))) :=
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hexp_lim).const_mul e).div_const (e - c)
    rw [sub_zero, mul_one] at hlim'
    exact hlim'.congr (fun t ↦ (integral_inv_levinsTransition_const hce t).symm)
  have hsum_lim : Tendsto
      (fun t : ℝ ↦ (∫ s in (0 : ℝ)..t, (levinsTransition (fun _ ↦ e) (fun _ ↦ c) t s)⁻¹ * e) +
        r t) atTop (𝓝 (e / (e - c))) := by
    simpa only [add_zero] using hint_lim.add hr_lim
  have hres_lim : Tendsto
      (fun t : ℝ ↦ 1 - ((∫ s in (0 : ℝ)..t,
        (levinsTransition (fun _ ↦ e) (fun _ ↦ c) t s)⁻¹ * e) + r t)⁻¹)
      atTop (𝓝 (c / e)) := by
    rw [show c / e = 1 - (e / (e - c))⁻¹ by field_simp [he_pos.ne', hec_pos.ne']; ring]
    exact tendsto_const_nhds.sub (hsum_lim.inv₀ (div_pos he_pos hec_pos).ne')
  exact hres_lim.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hp_eq t ht).symm)

/-- **Source erratum witness for Case I (`p(0) = 1`)**: for `c ≡ 2`, `e ≡ 3`, and `p ≡ 1`, all
standing assumptions (`c ≥ 2 > 0`, `e ≥ 0`, `0 < p(0) ≤ 1`, `β⁻(e - c) = 1 > 0`) hold and `p`
solves Case I on `[0, ∞)`, yet no remainder `r` with `r(t) → 0` (nor any `r` keeping the
denominator nonzero) satisfies `p(t) = 1 - ((∫ s in 0..t, (Φ(t, s))⁻¹ e(s)) + r(t))⁻¹` for all
`t ≥ 0`. -/
theorem rescuePropagule_erratum_counterexample :
    let c : ℝ → ℝ := fun _ ↦ 2
    let e : ℝ → ℝ := fun _ ↦ 3
    let p : ℝ → ℝ := fun _ ↦ 1
    ContinuousOn c (Ici 0) ∧ ContinuousOn e (Ici 0) ∧
      (∀ t ≥ 0, 2 ≤ c t) ∧ (∀ t ≥ 0, 0 ≤ e t) ∧
      IsRescuePropaguleSolOn c e p (Ici 0) ∧ (0 < p 0 ∧ p 0 ≤ 1) ∧
      Dynamics.bohlLower (levinsDiff e c) = 1 ∧
      ¬ (∃ r : ℝ → ℝ, Tendsto r atTop (𝓝 0) ∧
          ∀ t ≥ 0, p t = 1 -
            ((∫ s in (0 : ℝ)..t, (levinsTransition e c t s)⁻¹ * e s) + r t)⁻¹) ∧
      ¬ (∃ r : ℝ → ℝ,
          (∀ t ≥ 0, (∫ s in (0 : ℝ)..t, (levinsTransition e c t s)⁻¹ * e s) + r t ≠ 0) ∧
          ∀ t ≥ 0, p t = 1 -
            ((∫ s in (0 : ℝ)..t, (levinsTransition e c t s)⁻¹ * e s) + r t)⁻¹) := by
  intro c e p
  have hp_sol : IsRescuePropaguleSolOn c e p (Ici 0) := fun t _ ↦ by
    simpa only [c, e, p, sub_self, mul_zero, zero_sub] using
      hasDerivWithinAt_const t (Ici 0) (1 : ℝ)
  have hbohl : Dynamics.bohlLower (levinsDiff e c) = 1 := by
    rw [bohlLower_levinsDiff_const]; norm_num
  refine ⟨continuousOn_const, continuousOn_const, fun _ _ ↦ by norm_num [c],
    fun _ _ ↦ by norm_num [e], hp_sol, ⟨by norm_num [p], by norm_num [p]⟩, hbohl, ?_, ?_⟩
  · rintro ⟨r, hr_lim, hform⟩
    have hint_lim : Tendsto
        (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, (levinsTransition e c t s)⁻¹ * e s) atTop (𝓝 3) := by
      have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      have h3 : Tendsto (fun t : ℝ ↦ 3 * (1 - Real.exp (-t))) atTop (𝓝 3) := by
        simpa only [sub_zero, mul_one] using
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp_lim).const_mul (3 : ℝ)
      refine h3.congr fun t ↦ ?_
      have hev :=
        integral_inv_levinsTransition_const (c := (2 : ℝ)) (e := (3 : ℝ)) (by norm_num) t
      simpa only [c, e, show (3 : ℝ) - 2 = 1 by norm_num, one_mul, neg_one_mul, div_one]
        using hev.symm
    have hsum_lim : Tendsto
        (fun t : ℝ ↦ (∫ s in (0 : ℝ)..t, (levinsTransition e c t s)⁻¹ * e s) + r t)
        atTop (𝓝 3) := by
      simpa only [add_zero] using hint_lim.add hr_lim
    have hev_pos : ∀ᶠ t in atTop,
        0 < (∫ s in (0 : ℝ)..t, (levinsTransition e c t s)⁻¹ * e s) + r t :=
      hsum_lim.eventually (Ioi_mem_nhds (by norm_num))
    obtain ⟨t, ht_pos, ht0⟩ := (hev_pos.and (eventually_ge_atTop (0 : ℝ))).exists
    have hpt := hform t ht0; dsimp only [p] at hpt
    exact ht_pos.ne' (inv_eq_zero.mp (by linarith))
  · rintro ⟨r, hr_ne, hform⟩
    have h0 := hform 0 le_rfl; dsimp only [p] at h0
    exact hr_ne 0 le_rfl (inv_eq_zero.mp (by linarith))

/-! #### Case II: Rescue effect with Levins colonization -/

/-- Solution predicate for Case II (rescue effect with Levins colonization):
`p'(t) = c(t) p(t) (1 - p(t)) - e(t) p(t) (1 - p(t))` within `S ⊆ ℝ`. -/
def IsRescueLevinsSolOn (c e p : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, HasDerivWithinAt p (c t * p t * (1 - p t) - e t * p t * (1 - p t)) S t

/-- Definitional equality for `IsRescueLevinsSolOn`. -/
theorem isRescueLevinsSolOn_def (c e p : ℝ → ℝ) (S : Set ℝ) :
    IsRescueLevinsSolOn c e p S =
      (∀ t ∈ S, HasDerivWithinAt p (c t * p t * (1 - p t) - e t * p t * (1 - p t)) S t) := rfl

/-- Characterization of `IsRescueLevinsSolOn`. -/
@[simp, grind =]
theorem isRescueLevinsSolOn_iff (c e p : ℝ → ℝ) (S : Set ℝ) :
    IsRescueLevinsSolOn c e p S ↔
      ∀ t ∈ S, HasDerivWithinAt p (c t * p t * (1 - p t) - e t * p t * (1 - p t)) S t := Iff.rfl

/-- Subset restriction for `IsRescueLevinsSolOn`. -/
theorem IsRescueLevinsSolOn.mono {c e p : ℝ → ℝ} {S T : Set ℝ}
    (hp : IsRescueLevinsSolOn c e p T) (hST : S ⊆ T) :
    IsRescueLevinsSolOn c e p S :=
  fun t ht ↦ (hp t (hST ht)).mono hST

/-- Continuity on `S` of any solution of Case II on `S`. -/
theorem IsRescueLevinsSolOn.continuousOn {c e p : ℝ → ℝ} {S : Set ℝ}
    (hp : IsRescueLevinsSolOn c e p S) : ContinuousOn p S :=
  fun t ht ↦ (hp t ht).continuousWithinAt

/-- Case II is the specialization of `IsGeneralLevinsSolOn` with `C(x) = x (1 - x)` and
`E(x) = x (1 - x)`. -/
theorem isRescueLevinsSolOn_iff_isGeneralLevinsSolOn (c e p : ℝ → ℝ) (S : Set ℝ) :
    IsRescueLevinsSolOn c e p S ↔
      IsGeneralLevinsSolOn (fun x ↦ x * (1 - x)) (fun x ↦ x * (1 - x)) c e p S :=
  forall₂_congr fun _ _ ↦ by rw [mul_assoc, mul_assoc]

private lemma integral_levinsTransition_mul_levinsDiff {c e : ℝ → ℝ}
    (hc_cont : ContinuousOn c (Ici 0)) (he_cont : ContinuousOn e (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, levinsTransition e c t s * levinsDiff e c s =
      levinsTransition e c t 0 - 1 := by
  let g : ℝ → ℝ := fun s ↦ levinsTransition e c t s
  have hderiv_ici : ∀ s ∈ Ici 0,
      HasDerivWithinAt g (-levinsDiff e c s * g s) (Ici 0) s := fun s hs ↦
    hasDerivWithinAt_levinsTransition_snd hc_cont he_cont ht hs
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    ContinuousOn.mono (fun s hs ↦ (hderiv_ici s hs).continuousWithinAt) Icc_subset_Ici_self
  have hderiv_ioo : ∀ s ∈ Ioo 0 t, HasDerivAt g (-(g s * levinsDiff e c s)) s := fun s hs ↦
    ((hderiv_ici s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun s ↦ -(g s * levinsDiff e c s)) volume 0 t :=
    ((hg_cont.mul ((continuousOn_levinsDiff hc_cont he_cont).mono Icc_subset_Ici_self)).neg.mono
      (by rw [uIcc_of_le ht])).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hg_cont hderiv_ioo hint
  rw [intervalIntegral.integral_neg] at hftc
  have hgt : g t = 1 := levinsTransition_self e c t
  change -(∫ s in (0 : ℝ)..t, g s * levinsDiff e c s) = g t - g 0 at hftc
  linarith

private lemma rescueLevins_pos_formula {c e p : ℝ → ℝ}
    (hc_cont : ContinuousOn c (Ici 0)) (he_cont : ContinuousOn e (Ici 0))
    (hp : IsRescueLevinsSolOn c e p (Ici 0)) (hp₀ : 0 < p 0) :
    ∀ t ≥ 0, 0 < p t ∧
      p t = (1 + levinsTransition e c t 0 * ((p 0)⁻¹ - 1))⁻¹ ∧
      p t = (-(∫ s in (0 : ℝ)..t, levinsTransition e c t s * levinsDiff e c s) +
        levinsTransition e c t 0 * (p 0)⁻¹)⁻¹ := by
  have hp_lin : ∀ t ∈ Ici 0, HasDerivWithinAt p (((c t - e t) * (1 - p t)) • p t) (Ici 0) t :=
    fun t ht ↦ (hp t ht).congr_deriv (by simp only [smul_eq_mul]; ring)
  have hg_cont : ContinuousOn (fun t ↦ (c t - e t) * (1 - p t)) (Ici 0) :=
    (hc_cont.sub he_cont).mul (continuousOn_const.sub hp.continuousOn)
  have hp_pos : ∀ t ∈ Ici 0, 0 < p t := fun t ht ↦ by
    rw [TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Ici hg_cont hp_lin
      self_mem_Ici ht, smul_eq_mul]
    exact mul_pos (Real.exp_pos _) hp₀
  have hp_bern : ODE.IsBernoulliLogisticSolOn (fun t ↦ c t - e t) (fun t ↦ c t - e t) p (Ici 0) :=
    fun t ht ↦ (hp t ht).congr_deriv (by ring)
  have hbern := ODE.eqOn_bernoulliLogisticIVP_of_isBernoulliLogisticSolOn
    (hc_cont.sub he_cont) (hc_cont.sub he_cont) hp_bern hp_pos
  intro t ht
  have hbern_t := hbern ht
  rw [ODE.bernoulliLogisticIVP_def] at hbern_t; simp only [Pi.sub_apply] at hbern_t
  have hdiff_eq : levinsDiff e c = fun r ↦ -(c r - e r) := funext fun r ↦ by simp [levinsDiff_apply]
  have hneg : levinsTransition e c t 0 = Real.exp (-(∫ r in (0 : ℝ)..t, (c r - e r))) := by
    rw [levinsTransition_apply, hdiff_eq, intervalIntegral.integral_neg]
  have hint_eq : -(∫ s in (0 : ℝ)..t, levinsTransition e c t s * levinsDiff e c s) =
      Real.exp (-(∫ r in (0 : ℝ)..t, (c r - e r))) *
        ∫ s in (0 : ℝ)..t, (c s - e s) * Real.exp (∫ u in (0 : ℝ)..s, (c u - e u)) := by
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun (s : ℝ) hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    have hint₁ : IntervalIntegrable (fun u ↦ c u - e u) volume 0 s :=
      ((hc_cont.sub he_cont).mono (ordConnected_Ici.uIcc_subset le_rfl hs.1)).intervalIntegrable
    have hint₂ : IntervalIntegrable (fun u ↦ c u - e u) volume s t :=
      ((hc_cont.sub he_cont).mono (ordConnected_Ici.uIcc_subset hs.1 ht)).intervalIntegrable
    have hsplit : ∫ u in s..t, (c u - e u) =
        (∫ u in (0 : ℝ)..t, (c u - e u)) - ∫ u in (0 : ℝ)..s, (c u - e u) := by
      linarith [intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂]
    rw [levinsTransition_apply, hdiff_eq, intervalIntegral.integral_neg, hsplit,
      show -((∫ u in (0 : ℝ)..t, (c u - e u)) - ∫ u in (0 : ℝ)..s, (c u - e u)) =
        -(∫ u in (0 : ℝ)..t, (c u - e u)) + ∫ u in (0 : ℝ)..s, (c u - e u) by ring,
      Real.exp_add]
    ring
  have hp_form2 : p t = (-(∫ s in (0 : ℝ)..t, levinsTransition e c t s * levinsDiff e c s) +
      levinsTransition e c t 0 * (p 0)⁻¹)⁻¹ := by
    rw [hbern_t, hneg, hint_eq, add_comm, ← mul_add, mul_inv, ← Real.exp_neg, neg_neg,
      div_eq_mul_inv]
  exact ⟨hp_pos t ht, by
    rw [hp_form2, integral_levinsTransition_mul_levinsDiff hc_cont he_cont ht]; congr 1; ring,
    hp_form2⟩

/-- **Case II persistence under `β⁺(e - c) < 0`**: for bounded continuous rates on `[0, ∞)` with
`0 < p(0) ≤ 1` and `β⁺(e - c) < 0`, every solution `p` of Case II satisfies both asymptotic
representations `( -(∫ s in 0..t, Φ(t,s)(e(s)-c(s))) + r₁(t) )⁻¹` and `(1 + r₂(t))⁻¹` with
exponentially decaying remainders `r₁, r₂`, and converges to `1`. -/
theorem rescueLevins_persistence_of_bohlUpper_neg {c e p : ℝ → ℝ}
    (hc_cont : ContinuousOn c (Ici 0)) (he_cont : ContinuousOn e (Ici 0))
    (hc_bdd : ∃ M : ℝ, ∀ t ≥ 0, |c t| ≤ M) (he_bdd : ∃ M : ℝ, ∀ t ≥ 0, |e t| ≤ M)
    (hp : IsRescueLevinsSolOn c e p (Ici 0)) (hp₀_pos : 0 < p 0) (hp₀_le : p 0 ≤ 1)
    (hbohl : Dynamics.bohlUpper (levinsDiff e c) < 0) :
    ∃ r₁ r₂ : ℝ → ℝ,
      (∃ C₁ α₁ : ℝ, 0 < C₁ ∧ 0 < α₁ ∧ ∀ t ≥ 0, |r₁ t| ≤ C₁ * Real.exp (-α₁ * t)) ∧
      (∃ C₂ α₂ : ℝ, 0 < C₂ ∧ 0 < α₂ ∧ ∀ t ≥ 0, |r₂ t| ≤ C₂ * Real.exp (-α₂ * t)) ∧
      (∀ t ≥ 0, p t = (-(∫ s in (0 : ℝ)..t, levinsTransition e c t s * levinsDiff e c s) +
        r₁ t)⁻¹) ∧
      (∀ t ≥ 0, p t = (1 + r₂ t)⁻¹) ∧
      Tendsto p atTop (𝓝 1) := by
  obtain ⟨K, α, hK, hα, hfwd⟩ :=
    (levins_hasForwardScalarExpDichotomy_iff hc_bdd he_bdd 0).mpr hbohl
  let r₁ : ℝ → ℝ := fun t ↦ levinsTransition e c t 0 * (p 0)⁻¹
  let r₂ : ℝ → ℝ := fun t ↦ levinsTransition e c t 0 * ((p 0)⁻¹ - 1)
  have hsub_nn : 0 ≤ (p 0)⁻¹ - 1 := by
    have : 1 ≤ (p 0)⁻¹ := by
      simpa only [inv_one] using (inv_le_inv₀ zero_lt_one hp₀_pos).mpr hp₀_le
    linarith
  let C₁ : ℝ := K * (p 0)⁻¹
  let C₂ : ℝ := K * ((p 0)⁻¹ - 1) + 1
  have hC₁ : 0 < C₁ := mul_pos (zero_lt_one.trans_le hK) (inv_pos.mpr hp₀_pos)
  have hC₂ : 0 < C₂ := by positivity
  have hr₁_bd : ∀ t ≥ 0, |r₁ t| ≤ C₁ * Real.exp (-α * t) := fun t ht ↦ by
    have hprop := hfwd t 0 le_rfl ht
    simp only [sub_zero, neg_zero, zero_mul, Real.exp_zero, mul_one] at hprop
    rw [abs_of_pos (mul_pos (levinsTransition_pos _ _ _ _) (inv_pos.mpr hp₀_pos))]
    exact (mul_le_mul_of_nonneg_right hprop (inv_pos.mpr hp₀_pos).le).trans_eq (by ring)
  have hr₂_bd : ∀ t ≥ 0, |r₂ t| ≤ C₂ * Real.exp (-α * t) := fun t ht ↦ by
    have hprop := hfwd t 0 le_rfl ht
    simp only [sub_zero, neg_zero, zero_mul, Real.exp_zero, mul_one] at hprop
    rw [abs_of_nonneg (mul_nonneg (levinsTransition_pos _ _ _ _).le hsub_nn)]
    have h1 : levinsTransition e c t 0 * ((p 0)⁻¹ - 1) ≤
        (K * ((p 0)⁻¹ - 1)) * Real.exp (-α * t) :=
      (mul_le_mul_of_nonneg_right hprop hsub_nn).trans_eq (by ring)
    linarith [Real.exp_pos (-α * t)]
  have hr₂_lim : Tendsto r₂ atTop (𝓝 0) := tendsto_zero_of_abs_le_exp_neg C₂ hα hr₂_bd
  have hp_lim : Tendsto p atTop (𝓝 1) := by
    have h1_lim : Tendsto (fun t : ℝ ↦ (1 + r₂ t)⁻¹) atTop (𝓝 ((1 + 0)⁻¹)) :=
      (tendsto_const_nhds.add hr₂_lim).inv₀ (by norm_num)
    rw [add_zero, inv_one] at h1_lim
    exact h1_lim.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
      (rescueLevins_pos_formula hc_cont he_cont hp hp₀_pos t ht).2.1.symm)
  exact ⟨r₁, r₂, ⟨C₁, α, hC₁, hα, hr₁_bd⟩, ⟨C₂, α, hC₂, hα, hr₂_bd⟩,
    fun t ht ↦ (rescueLevins_pos_formula hc_cont he_cont hp hp₀_pos t ht).2.2,
    fun t ht ↦ (rescueLevins_pos_formula hc_cont he_cont hp hp₀_pos t ht).2.1, hp_lim⟩

/-- **Repaired Case II extinction under `0 < β⁻(e - c)`**: for bounded continuous rates on `[0, ∞)`
with `0 ≤ p(0) < 1` and `0 < β⁻(e - c)`, every solution `p` of Case II satisfies
`|p(t)| ≤ C * exp(-η * t)` and converges to `0`. -/
theorem rescueLevins_extinction_of_bohlLower_pos {c e p : ℝ → ℝ}
    (hc_cont : ContinuousOn c (Ici 0)) (he_cont : ContinuousOn e (Ici 0))
    (hc_bdd : ∃ M : ℝ, ∀ t ≥ 0, |c t| ≤ M) (he_bdd : ∃ M : ℝ, ∀ t ≥ 0, |e t| ≤ M)
    (hp : IsRescueLevinsSolOn c e p (Ici 0)) (hp₀_nn : 0 ≤ p 0) (hp₀_lt : p 0 < 1)
    (hbohl : 0 < Dynamics.bohlLower (levinsDiff e c)) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧
      (∀ t ≥ 0, |p t| ≤ C * Real.exp (-η * t)) ∧
      Tendsto p atTop (𝓝 0) := by
  obtain ⟨L, η, hL, hη, hbwd⟩ :=
    (levins_hasBackwardScalarExpDichotomy_iff hc_bdd he_bdd 0).mpr hbohl
  let C : ℝ := L / (1 - p 0)
  have h1mp_pos : 0 < 1 - p 0 := sub_pos.mpr hp₀_lt
  have hC_pos : 0 < C := div_pos (zero_lt_one.trans_le hL) h1mp_pos
  have hbound : ∀ t ≥ 0, |p t| ≤ C * Real.exp (-η * t) := by
    rcases eq_or_lt_of_le hp₀_nn with hp0 | hp0_pos
    · have hp_lin : ∀ t ∈ Ici 0, HasDerivWithinAt p (((c t - e t) * (1 - p t)) • p t) (Ici 0) t :=
        fun t ht ↦ by refine (hp t ht).congr_deriv ?_; simp only [smul_eq_mul]; ring
      have hg_cont : ContinuousOn (fun t ↦ (c t - e t) * (1 - p t)) (Ici 0) :=
        (hc_cont.sub he_cont).mul (continuousOn_const.sub hp.continuousOn)
      intro t ht
      have hpt0 : p t = 0 := by
        rw [TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Ici hg_cont hp_lin
          self_mem_Ici ht, smul_eq_mul, ← hp0, mul_zero]
      rw [hpt0, abs_zero]
      positivity
    · intro t ht
      obtain ⟨hpt_pos, hform, _⟩ := rescueLevins_pos_formula hc_cont he_cont hp hp0_pos t ht
      have hprop := hbwd 0 t le_rfl ht
      simp only [sub_zero, neg_zero, zero_mul, Real.exp_zero, mul_one] at hprop
      change levinsTransition e c 0 t ≤ L * Real.exp (-η * t) at hprop
      rw [← levinsTransition_inv e c t 0] at hprop
      have hsub_pos : 0 < (p 0)⁻¹ - 1 :=
        sub_pos.mpr (by simpa only [inv_one] using (inv_lt_inv₀ zero_lt_one hp0_pos).mpr hp₀_lt)
      have hlow_pos : 0 < levinsTransition e c t 0 * ((p 0)⁻¹ - 1) :=
        mul_pos (levinsTransition_pos _ _ _ _) hsub_pos
      have hp_le : p t ≤ (levinsTransition e c t 0 * ((p 0)⁻¹ - 1))⁻¹ := by
        rw [hform]
        exact (inv_le_inv₀ (by linarith) hlow_pos).mpr (by linarith)
      rw [abs_of_pos hpt_pos]
      calc p t
          ≤ (levinsTransition e c t 0)⁻¹ * ((p 0)⁻¹ - 1)⁻¹ := by rwa [← mul_inv]
        _ ≤ (L * Real.exp (-η * t)) * (p 0 / (1 - p 0)) := by
            rw [show ((p 0)⁻¹ - 1)⁻¹ = p 0 / (1 - p 0) by field_simp [hp0_pos.ne', h1mp_pos.ne']]
            exact mul_le_mul_of_nonneg_right hprop (div_nonneg hp0_pos.le h1mp_pos.le)
        _ ≤ (L * Real.exp (-η * t)) * (1 / (1 - p 0)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hp₀_lt.le h1mp_pos.le)
              (mul_nonneg (zero_lt_one.trans_le hL).le (Real.exp_pos _).le)
        _ = C * Real.exp (-η * t) := by simp only [C]; ring
  exact ⟨C, η, hC_pos, hη, hbound, tendsto_zero_of_abs_le_exp_neg C hη hbound⟩

/-- **Source erratum witness for Case II (`p(0) = 1`)**: for `c ≡ 2`, `e ≡ 3`, and `p ≡ 1`, all
standing assumptions (`c ≥ 2 > 0`, `e ≥ 0`, `0 < p(0) ≤ 1`, `β⁻(e - c) = 1 > 0`) hold and `p`
solves Case II on `[0, ∞)`, yet `p(t)` does not converge to `0`. -/
theorem rescueLevins_erratum_counterexample :
    let c : ℝ → ℝ := fun _ ↦ 2
    let e : ℝ → ℝ := fun _ ↦ 3
    let p : ℝ → ℝ := fun _ ↦ 1
    ContinuousOn c (Ici 0) ∧ ContinuousOn e (Ici 0) ∧
      (∀ t ≥ 0, 2 ≤ c t) ∧ (∀ t ≥ 0, 0 ≤ e t) ∧
      IsRescueLevinsSolOn c e p (Ici 0) ∧ (0 < p 0 ∧ p 0 ≤ 1) ∧
      Dynamics.bohlLower (levinsDiff e c) = 1 ∧
      ¬ Tendsto p atTop (𝓝 0) := by
  intro c e p
  have hp_sol : IsRescueLevinsSolOn c e p (Ici 0) := fun t _ ↦ by
    simpa only [c, e, p, sub_self, mul_zero] using hasDerivWithinAt_const t (Ici 0) (1 : ℝ)
  have hbohl : Dynamics.bohlLower (levinsDiff e c) = 1 := by
    rw [bohlLower_levinsDiff_const]; norm_num
  refine ⟨continuousOn_const, continuousOn_const, fun _ _ ↦ by norm_num [c],
    fun _ _ ↦ by norm_num [e], hp_sol, ⟨by norm_num [p], by norm_num [p]⟩, hbohl, fun hlim ↦ ?_⟩
  have h01 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  norm_num at h01

/-! #### Case III: Mainland–island model -/

/-- Solution predicate for Case III (mainland–island model):
`p'(t) = c(t) (1 - p(t)) - e(t) p(t)` within `S ⊆ ℝ`. -/
def IsMainlandIslandSolOn (c e p : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, HasDerivWithinAt p (c t * (1 - p t) - e t * p t) S t

/-- Definitional equality for `IsMainlandIslandSolOn`. -/
theorem isMainlandIslandSolOn_def (c e p : ℝ → ℝ) (S : Set ℝ) :
    IsMainlandIslandSolOn c e p S =
      (∀ t ∈ S, HasDerivWithinAt p (c t * (1 - p t) - e t * p t) S t) := rfl

/-- Characterization of `IsMainlandIslandSolOn`. -/
@[simp, grind =]
theorem isMainlandIslandSolOn_iff (c e p : ℝ → ℝ) (S : Set ℝ) :
    IsMainlandIslandSolOn c e p S ↔
      ∀ t ∈ S, HasDerivWithinAt p (c t * (1 - p t) - e t * p t) S t := Iff.rfl

/-- Subset restriction for `IsMainlandIslandSolOn`. -/
theorem IsMainlandIslandSolOn.mono {c e p : ℝ → ℝ} {S T : Set ℝ}
    (hp : IsMainlandIslandSolOn c e p T) (hST : S ⊆ T) :
    IsMainlandIslandSolOn c e p S :=
  fun t ht ↦ (hp t (hST ht)).mono hST

/-- Continuity on `S` of any solution of Case III on `S`. -/
theorem IsMainlandIslandSolOn.continuousOn {c e p : ℝ → ℝ} {S : Set ℝ}
    (hp : IsMainlandIslandSolOn c e p S) : ContinuousOn p S :=
  fun t ht ↦ (hp t ht).continuousWithinAt

/-- Case III is the specialization of `IsGeneralLevinsSolOn` with `C(x) = 1 - x` and
`E(x) = x`. -/
theorem isMainlandIslandSolOn_iff_isGeneralLevinsSolOn (c e p : ℝ → ℝ) (S : Set ℝ) :
    IsMainlandIslandSolOn c e p S ↔
      IsGeneralLevinsSolOn (fun x ↦ 1 - x) (fun x ↦ x) c e p S :=
  Iff.rfl

/-- Transition propagator `Ψ(t, s) = exp (-∫ r in s..t, (c r + e r))` associated to the
mainland–island equation `p' = -(c + e) p + c`. -/
noncomputable def mainlandIslandTransition (c e : ℝ → ℝ) (t s : ℝ) : ℝ :=
  Real.exp (-∫ r in s..t, (c r + e r))

/-- Definitional unfolding of `mainlandIslandTransition`. -/
theorem mainlandIslandTransition_def (c e : ℝ → ℝ) :
    mainlandIslandTransition c e = fun t s ↦ Real.exp (-∫ r in s..t, (c r + e r)) := rfl

/-- Pointwise evaluation of `mainlandIslandTransition`. -/
@[simp, grind =]
theorem mainlandIslandTransition_apply (c e : ℝ → ℝ) (t s : ℝ) :
    mainlandIslandTransition c e t s = Real.exp (-∫ r in s..t, (c r + e r)) := rfl

private lemma mainlandIslandTransition_eq_scalarPropagator (c e : ℝ → ℝ) (t s : ℝ) :
    mainlandIslandTransition c e t s = Dynamics.scalarPropagator (fun r ↦ -(c r + e r)) t s := by
  rw [mainlandIslandTransition_apply, Dynamics.scalarPropagator_apply,
    intervalIntegral.integral_neg]

/-- Diagonal identity `Ψ(t, t) = 1` for `mainlandIslandTransition`. -/
theorem mainlandIslandTransition_self (c e : ℝ → ℝ) (t : ℝ) :
    mainlandIslandTransition c e t t = 1 := by
  rw [mainlandIslandTransition_eq_scalarPropagator, Dynamics.scalarPropagator_self]

/-- Strict positivity of `mainlandIslandTransition c e t s` everywhere. -/
theorem mainlandIslandTransition_pos (c e : ℝ → ℝ) (t s : ℝ) :
    0 < mainlandIslandTransition c e t s :=
  Real.exp_pos _

/-- Cocycle property `Ψ(t, u) * Ψ(u, s) = Ψ(t, s)` on `[0, ∞)` for `mainlandIslandTransition`. -/
theorem mainlandIslandTransition_mul {c e : ℝ → ℝ}
    (hc : ContinuousOn c (Ici 0)) (he : ContinuousOn e (Ici 0))
    {t u s : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hs : 0 ≤ s) :
    mainlandIslandTransition c e t u * mainlandIslandTransition c e u s =
      mainlandIslandTransition c e t s := by
  simp only [mainlandIslandTransition_eq_scalarPropagator]
  exact Dynamics.scalarPropagator_mul (hc.add he).neg ht hu hs

/-- Half-line derivative of `τ ↦ mainlandIslandTransition c e τ s` on `[0, ∞)`. -/
theorem hasDerivWithinAt_mainlandIslandTransition_fst {c e : ℝ → ℝ}
    (hc : ContinuousOn c (Ici 0)) (he : ContinuousOn e (Ici 0))
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ mainlandIslandTransition c e τ s)
      (-(c t + e t) * mainlandIslandTransition c e t s) (Ici 0) t := by
  have hd := Dynamics.hasDerivWithinAt_scalarPropagator_fst
    (f := fun r ↦ -(c r + e r)) (hc.add he).neg hs ht
  rw [← mainlandIslandTransition_eq_scalarPropagator c e t s] at hd
  exact hd.congr (fun τ _ ↦ mainlandIslandTransition_eq_scalarPropagator c e τ s)
    (mainlandIslandTransition_eq_scalarPropagator c e t s)

/-- Explicit closed-form forward solution of the mainland–island ODE
`p'(t) = c(t) (1 - p(t)) - e(t) p(t)` starting from `p₀` at `t = 0`. -/
noncomputable def mainlandIslandSol (c e : ℝ → ℝ) (p₀ t : ℝ) : ℝ :=
  mainlandIslandTransition c e t 0 * p₀ +
    ∫ s in (0 : ℝ)..t, mainlandIslandTransition c e t s * c s

/-- Definitional unfolding of `mainlandIslandSol`. -/
theorem mainlandIslandSol_def (c e : ℝ → ℝ) :
    mainlandIslandSol c e = fun p₀ t ↦
      mainlandIslandTransition c e t 0 * p₀ +
        ∫ s in (0 : ℝ)..t, mainlandIslandTransition c e t s * c s := rfl

/-- Pointwise evaluation of `mainlandIslandSol`. -/
@[simp, grind =]
theorem mainlandIslandSol_apply (c e : ℝ → ℝ) (p₀ t : ℝ) :
    mainlandIslandSol c e p₀ t =
      mainlandIslandTransition c e t 0 * p₀ +
        ∫ s in (0 : ℝ)..t, mainlandIslandTransition c e t s * c s := rfl

/-- At `t = 0`, `mainlandIslandSol` recovers the initial value `p₀`. -/
theorem mainlandIslandSol_zero (c e : ℝ → ℝ) (p₀ : ℝ) :
    mainlandIslandSol c e p₀ 0 = p₀ := by
  simp only [mainlandIslandSol_apply, mainlandIslandTransition_self, one_mul,
    intervalIntegral.integral_same, add_zero]

private lemma mainlandIslandSol_eq_inhomogSol (c e : ℝ → ℝ) (p₀ t : ℝ) :
    mainlandIslandSol c e p₀ t = Dynamics.inhomogSol (fun r ↦ -(c r + e r)) c 0 p₀ t := by
  rw [mainlandIslandSol_apply, Dynamics.inhomogSol_apply,
    mainlandIslandTransition_eq_scalarPropagator c e t 0]
  congr 1
  exact intervalIntegral.integral_congr fun (s : ℝ) _ ↦ by
    rw [mainlandIslandTransition_eq_scalarPropagator]

/-- For continuous rates `c, e` on `[0, ∞)` and any initial value `p₀ : ℝ`,
`mainlandIslandSol c e p₀` solves the mainland–island ODE on `[0, ∞)`. -/
theorem isMainlandIslandSolOn_mainlandIslandSol_Ici {c e : ℝ → ℝ}
    (hc : ContinuousOn c (Ici 0)) (he : ContinuousOn e (Ici 0)) (p₀ : ℝ) :
    IsMainlandIslandSolOn c e (mainlandIslandSol c e p₀) (Ici 0) := by
  have hneg : ContinuousOn (fun r ↦ -(c r + e r)) (Ici 0) := (hc.add he).neg
  have hsol := Dynamics.hasDerivWithinAt_inhomogSol hneg hc le_rfl p₀
  have heq : EqOn (mainlandIslandSol c e p₀)
      (Dynamics.inhomogSol (fun r ↦ -(c r + e r)) c 0 p₀) (Ici 0) :=
    fun s _ ↦ mainlandIslandSol_eq_inhomogSol c e p₀ s
  intro t ht
  exact ((hsol t ht).congr heq (heq ht)).congr_deriv (by rw [← heq ht]; ring)

/-- Forward uniqueness on `[0, ∞)` for the mainland–island ODE: any solution `p` on `[0, ∞)`
agrees with `mainlandIslandSol c e (p 0)` on `[0, ∞)`. -/
theorem eqOn_mainlandIslandSol_of_isMainlandIslandSolOn {c e p : ℝ → ℝ}
    (hc : ContinuousOn c (Ici 0)) (he : ContinuousOn e (Ici 0))
    (hp : IsMainlandIslandSolOn c e p (Ici 0)) :
    EqOn p (mainlandIslandSol c e (p 0)) (Ici 0) := by
  have hneg : ContinuousOn (fun r ↦ -(c r + e r)) (Ici 0) := (hc.add he).neg
  intro t ht
  exact (Dynamics.eq_inhomogSol_of_hasDerivWithinAt hneg hc
    (fun s hs ↦ (hp s hs).congr_deriv (by ring)) t 0 ht le_rfl).trans
    (mainlandIslandSol_eq_inhomogSol c e (p 0) t).symm

/-- **Case III asymptotic representation**: for continuous rates `c, e` on `[0, ∞)` with
`c(t) ≥ c⋆ > 0` and `e(t) ≥ 0`, every solution `p` of the mainland–island ODE on `[0, ∞)`
satisfies `p(t) = (∫ s in 0..t, Ψ(t, s) c(s)) + r(t)` where `|r(t)| ≤ C exp(-α t)`. -/
theorem mainlandIsland_asymptotic {c e p : ℝ → ℝ}
    (hc_cont : ContinuousOn c (Ici 0)) (he_cont : ContinuousOn e (Ici 0))
    (hcStar : ∃ cStar > 0, ∀ t ≥ 0, cStar ≤ c t) (he_nn : ∀ t ≥ 0, 0 ≤ e t)
    (hp : IsMainlandIslandSolOn c e p (Ici 0)) :
    ∃ r : ℝ → ℝ,
      (∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ t ≥ 0, |r t| ≤ C * Real.exp (-α * t)) ∧
      ∀ t ≥ 0, p t = (∫ s in (0 : ℝ)..t, mainlandIslandTransition c e t s * c s) + r t := by
  obtain ⟨cStar, hcStar_pos, hcStar_le⟩ := hcStar
  let r : ℝ → ℝ := fun t ↦ mainlandIslandTransition c e t 0 * p 0
  let C : ℝ := |p 0| + 1
  have hr_bd : ∀ t ≥ 0, |r t| ≤ C * Real.exp (-cStar * t) := fun t ht ↦ by
    have hint_ge : cStar * t ≤ ∫ s in (0 : ℝ)..t, (c s + e s) := by
      rw [show cStar * t = ∫ _ in (0 : ℝ)..t, cStar by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring]
      refine intervalIntegral.integral_mono_on ht continuousOn_const.intervalIntegrable
        ((hc_cont.add he_cont).mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)
          |>.intervalIntegrable) fun s hs ↦ by linarith [hcStar_le s hs.1, he_nn s hs.1]
    have hpsi_le : mainlandIslandTransition c e t 0 ≤ Real.exp (-cStar * t) := by
      rw [mainlandIslandTransition_apply, Real.exp_le_exp]; linarith
    rw [abs_mul, abs_of_pos (mainlandIslandTransition_pos c e t 0)]
    calc mainlandIslandTransition c e t 0 * |p 0|
        ≤ Real.exp (-cStar * t) * |p 0| := mul_le_mul_of_nonneg_right hpsi_le (abs_nonneg _)
      _ ≤ Real.exp (-cStar * t) * C := mul_le_mul_of_nonneg_left (by simp [C]) (Real.exp_pos _).le
      _ = C * Real.exp (-cStar * t) := by ring
  refine ⟨r, ⟨C, cStar, by positivity, hcStar_pos, hr_bd⟩, fun t ht ↦ ?_⟩
  rw [eqOn_mainlandIslandSol_of_isMainlandIslandSolOn hc_cont he_cont hp ht,
    mainlandIslandSol_apply, add_comm]

/-! #### Hanski–Gyllenberg phenomenological model -/

/-- Solution predicate for the Hanski–Gyllenberg phenomenological metapopulation model with
parameter `b : ℝ` (`b ∈ [0, 1]`):
`p'(t) = (p(t) / (b + (1 - b) * p(t))) * (c(t) (1 - p(t)) - e(t) (b ^ 2 + (1 - b ^ 2) * p(t)))`
within `S ⊆ ℝ`. -/
def IsHanskiGyllenbergSolOn (b : ℝ) (c e p : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, HasDerivWithinAt p
    ((p t / (b + (1 - b) * p t)) * (c t * (1 - p t) - e t * (b ^ 2 + (1 - b ^ 2) * p t))) S t

/-- Definitional equality for `IsHanskiGyllenbergSolOn`. -/
theorem isHanskiGyllenbergSolOn_def (b : ℝ) (c e p : ℝ → ℝ) (S : Set ℝ) :
    IsHanskiGyllenbergSolOn b c e p S =
      (∀ t ∈ S, HasDerivWithinAt p
        ((p t / (b + (1 - b) * p t)) *
          (c t * (1 - p t) - e t * (b ^ 2 + (1 - b ^ 2) * p t))) S t) := rfl

/-- Characterization of `IsHanskiGyllenbergSolOn`. -/
@[simp, grind =]
theorem isHanskiGyllenbergSolOn_iff (b : ℝ) (c e p : ℝ → ℝ) (S : Set ℝ) :
    IsHanskiGyllenbergSolOn b c e p S ↔
      ∀ t ∈ S, HasDerivWithinAt p
        ((p t / (b + (1 - b) * p t)) *
          (c t * (1 - p t) - e t * (b ^ 2 + (1 - b ^ 2) * p t))) S t := Iff.rfl

/-- Subset restriction for `IsHanskiGyllenbergSolOn`. -/
theorem IsHanskiGyllenbergSolOn.mono {b : ℝ} {c e p : ℝ → ℝ} {S T : Set ℝ}
    (hp : IsHanskiGyllenbergSolOn b c e p T) (hST : S ⊆ T) :
    IsHanskiGyllenbergSolOn b c e p S :=
  fun t ht ↦ (hp t (hST ht)).mono hST

/-- Continuity on `S` of any solution of the Hanski–Gyllenberg ODE on `S`. -/
theorem IsHanskiGyllenbergSolOn.continuousOn {b : ℝ} {c e p : ℝ → ℝ} {S : Set ℝ}
    (hp : IsHanskiGyllenbergSolOn b c e p S) : ContinuousOn p S :=
  fun t ht ↦ (hp t ht).continuousWithinAt

/-- At `b = 1`, `IsHanskiGyllenbergSolOn` coincides identically with `IsLevinsSolOn`. -/
theorem isHanskiGyllenbergSolOn_one_iff (c e p : ℝ → ℝ) (S : Set ℝ) :
    IsHanskiGyllenbergSolOn 1 c e p S ↔ IsLevinsSolOn c e p S :=
  forall₂_congr fun t _ ↦ by
    rw [show (p t / (1 + (1 - 1) * p t)) *
        (c t * (1 - p t) - e t * (1 ^ 2 + (1 - 1 ^ 2) * p t)) =
      c t * p t * (1 - p t) - e t * p t by ring]

/-- At `b = 0`, on any domain `S` where `p(t) ≠ 0`, `IsHanskiGyllenbergSolOn` coincides with
`IsMainlandIslandSolOn`. -/
theorem isHanskiGyllenbergSolOn_zero_iff {c e p : ℝ → ℝ} {S : Set ℝ}
    (hp_ne : ∀ t ∈ S, p t ≠ 0) :
    IsHanskiGyllenbergSolOn 0 c e p S ↔ IsMainlandIslandSolOn c e p S :=
  ⟨fun h t ht ↦ (h t ht).congr_deriv (by have hpt := hp_ne t ht; field_simp [hpt]; ring),
   fun h t ht ↦ (h t ht).congr_deriv (by have hpt := hp_ne t ht; field_simp [hpt]; ring)⟩

end Extensions

end Papers.arxiv_2504_20396
