module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Zinihi, Matthias Ehrhardt, Moulay
   Rchid Sidi Ammi, "A Koopman Operator Framework for Nonlinear Epidemic Dynamics: Application
   to an SIRSD Model", arXiv:2508.16766 (v1), https://arxiv.org/abs/2508.16766, DOI:
   https://doi.org/10.1016/j.nls.2025.100095. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16766.Normalization

/-!
# Nonstandard Finite Difference (NSFD) Scheme and Representative Epidemic Regimes

Formalization of the nonstandard finite difference (NSFD) discretization of the normalized SIRSD
epidemic model, exact analysis of the Section 5 discretization equations, the repaired coupled
closed-form solver with unconditional invariance on the epidemic simplex $\mathcal{S}$, and
instantiation of all four representative epidemic parameter regimes from Section 6:

1. **NSFD denominator function**: `phiExp`, positivity `phiExp_pos` for $k > 0$,
   removable-singularity limit `tendsto_phiExp_nhds_zero` as $\eta \to 0$, and second-order
   consistency `phiExp_sub_self_isBigO` ($\varphi(k) - k = \mathcal{O}(k^2)$ as $k \to 0$).
2. **Sequential `\eqref{E:NSFD}` scheme and Section 5 discrepancies**: `nsfdSequentialStep`,
   exact solvability and uniqueness `nsfdSequentialStep_satisfies_E_NSFD` and
   `existsUnique_sol_E_NSFD`, exact deceased-difference identity
   `nsfdSequentialStep_deceased_diff`, sufficient simplex-preservation conditions
   (`nsfdSequentialStep_mem_epidemicSimplex_of_omega_zero` and
   `nsfdSequentialStep_mem_epidemicSimplex_of_threshold`), and concrete Section 5
   counterexamples `exists_nsfdSequentialStep_deceased_neg` and
   `exists_line604_sum_ne_one` at Table 1 Seasonal Influenza parameters.
3. **Repaired coupled `\eqref{E5.1}` solver and unconditional invariance**: `nsfdCoupledDet`
   with `det_pos`, `nsfdCoupledStep`, exact unique solvability of `\eqref{E5.1}`
   (`nsfdCoupledStep_satisfies_E5_1`, `existsUnique_sol_E5_1`), exact discrete
   mortality balance `nsfdCoupledStep_deceased_eq`, unconditional simplex invariance
   `nsfdCoupledStep_mem_epidemicSimplex`, strict positivity
   `nsfdCoupledStep_strict_pos`, agreement with the sequential step at $\omega = 0$
   (`nsfdCoupledStep_omega_zero_eq_sequential`), strict discrepancy for $\omega > 0$
   (`exists_nsfdCoupledStep_ne_sequential`), and global trajectory properties for
   `nsfdTrajectory` (`nsfdTrajectory_mem_epidemicSimplex`,
   `nsfdTrajectory_deceased_mono`, `nsfdTrajectory_pos_of_pos_init`).
4. **Section 6 representative epidemic regimes**: standard initialization
   `standardNormInit` and joint non-vacuity witnesses for COVID-19, Seasonal Influenza,
   Ebola, and Measles on both the continuous ODE (`existsUnique_global_normalized_sol`) and
   the discrete NSFD trajectory (`nsfdTrajectory`) at step size $k = 0.1$.

## Main declarations

- `phiExp`, `phiExp_pos`, `tendsto_phiExp_nhds_zero`,
  `phiExp_sub_self_isBigO`: NSFD denominator function and consistency estimates.
- `nsfdSequentialStep`, `nsfdSequentialStep_satisfies_E_NSFD`,
  `existsUnique_sol_E_NSFD`, `nsfdSequentialStep_deceased_diff`,
  `nsfdSequentialStep_mem_epidemicSimplex_of_omega_zero`,
  `nsfdSequentialStep_mem_epidemicSimplex_of_threshold`: sequential `\eqref{E:NSFD}`
  discretization and sufficient invariance criteria.
- `exists_nsfdSequentialStep_deceased_neg`, `exists_line604_sum_ne_one`: concrete
  Section 5 counterexamples for the $\omega r^n$ discretization and line 604 mortality formula.
- `nsfdCoupledDet`, `det_pos`, `nsfdCoupledStep`,
  `nsfdCoupledStep_satisfies_E5_1`, `existsUnique_sol_E5_1`,
  `nsfdCoupledStep_deceased_eq`, `nsfdCoupledStep_mem_epidemicSimplex`,
  `nsfdCoupledStep_strict_pos`, `nsfdCoupledStep_omega_zero_eq_sequential`,
  `exists_nsfdCoupledStep_ne_sequential`: exact closed-form solver for `\eqref{E5.1}`,
  unconditional simplex invariance, and discrepancy with `\eqref{E:NSFD}` for $\omega > 0$.
- `nsfdTrajectory`, `nsfdTrajectory_mem_epidemicSimplex`,
  `nsfdTrajectory_deceased_mono`, `nsfdTrajectory_pos_of_pos_init`: global discrete
  NSFD trajectory invariants.
- `standardNormInit`, `covid19_tab1_wellPosed_and_nsfd`,
  `seasonalInfluenza_tab1_wellPosed_and_nsfd`, `ebola_tab1_wellPosed_and_nsfd`,
  `measles_tab1_wellPosed_and_nsfd`: Section 6 Table 1 continuous and discrete witnesses.

## Source correspondence

- Source file: paper.tex (arXiv:2508.16766v1).
- Section 5 (`\label{S5}`, lines 569–647):
  - Denominator function $\varphi(k) = (e^{\eta k} - 1)/\eta$ and $\eta \to 0$ limit (lines
    580–584, 647): `phiExp`, `phiExp_pos`, `tendsto_phiExp_nhds_zero`,
    `phiExp_sub_self_isBigO`.
  - Sequential discretization `\eqref{E:NSFD}` (lines 588–594): `nsfdSequentialStep`,
    `nsfdSequentialStep_satisfies_E_NSFD`, `existsUnique_sol_E_NSFD`,
    `nsfdSequentialStep_deceased_diff`.
  - Mortality update formula (lines 602–605): `exists_line604_sum_ne_one`.
  - Coupled NSFD system `\eqref{E5.1}` (lines 624–632, 642–647): `nsfdCoupledDet`,
    `nsfdCoupledStep`, `nsfdCoupledStep_satisfies_E5_1`, `existsUnique_sol_E5_1`,
    `nsfdCoupledStep_mem_epidemicSimplex`, `nsfdCoupledStep_omega_zero_eq_sequential`,
    `exists_nsfdCoupledStep_ne_sequential`, `nsfdTrajectory`.
- Section 6 (`\label{S6}`, lines 652–699):
  - Normalized initial condition (lines 685–689): `standardNormInit`.
  - Table 1 and simulation parameter tuples (lines 660–697):
    `covid19_tab1_wellPosed_and_nsfd`, `seasonalInfluenza_tab1_wellPosed_and_nsfd`,
    `ebola_tab1_wellPosed_and_nsfd`, `measles_tab1_wellPosed_and_nsfd`.

## Formalization Notes

- **Line 604 mortality-update factor and `\eqref{E:NSFD}` nonnegativity**: In `\eqref{E:NSFD}`
  (lines 588–594), the susceptible equation uses $+\omega r^n$ while the recovered equation uses
  $-\omega r^{n+1}$. Eliminating $(s^{n+1}, i^{n+1}, r^{n+1})$ from `\eqref{E:NSFD}` together with
  the normalization $d^j = 1 - s^j - i^j - r^j$ (`\eqref{E:d}`) gives
  $(d^{n+1} - d^n)/\varphi(k) = \mu i^{n+1} + \omega (r^{n+1} - r^n)$, whereas line 604 writes
  $\mu i^{n+1} + \omega (r^{n+1} - r^n)/\varphi(k)$ (differing by
  $\omega (1 - \varphi(k))(r^{n+1} - r^n)$ whenever $\omega > 0$, $\varphi(k) \neq 1$, and
  $r^{n+1} \neq r^n$; see `exists_line604_sum_ne_one`). Furthermore, when $\omega > 0$,
  `\eqref{E:NSFD}` does not preserve $d^{n+1} \ge 0$ on all of $\mathcal{S}$
  (`exists_nsfdSequentialStep_deceased_neg`).
- **Line 624 sequential vs. coupled structure of `\eqref{E5.1}`**: Line 624 states that
  `\eqref{E:NSFD}` is rewritten as `\eqref{E5.1}` and solved sequentially, whereas `\eqref{E5.1}`
  uses $\omega r^{n+1}$ in the numerator of $s^{n+1}$. Thus `\eqref{E5.1}` agrees with
  `\eqref{E:NSFD}` when $\omega = 0$ (`nsfdCoupledStep_omega_zero_eq_sequential`), while for
  $\omega > 0$ the two schemes differ strictly on $\mathcal{S}$
  (`exists_nsfdCoupledStep_ne_sequential`), because equations one through three of `\eqref{E5.1}`
  form a linearly coupled system whose closed-form solver `nsfdCoupledStep` restores
  $(d^{n+1} - d^n)/\varphi(k) = \mu i^{n+1}$ and unconditional simplex invariance
  (`nsfdCoupledStep_mem_epidemicSimplex`).
-/

@[expose] public section

namespace Papers.arxiv_2508_16766

open Asymptotics Filter Metric Real Set
open scoped Topology

private lemma euclid4_ext {x y : EuclideanSpace ℝ (Fin 4)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) (h3 : x 3 = y 3) : x = y := by
  ext j; fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3

/-! ## NSFD Denominator Function -/

section DenominatorFunction

/-- Nonstandard finite difference denominator function `\varphi(k) = (e^{\eta k} - 1)/\eta` with
removable-singularity value `k` at `\eta = 0`. -/
noncomputable def phiExp (η k : ℝ) : ℝ :=
  if η = 0 then k else (Real.exp (η * k) - 1) / η

/-- Defining equality for `phiExp`. -/
lemma phiExp_def (η k : ℝ) :
    phiExp η k = if η = 0 then k else (Real.exp (η * k) - 1) / η := rfl

/-- Evaluation of `phiExp` at `\eta = 0`. -/
@[simp, grind =]
lemma phiExp_zero (k : ℝ) : phiExp 0 k = k := by
  simp [phiExp_def]

/-- Evaluation of `phiExp` at `k = 0`. -/
@[simp, grind =]
lemma phiExp_zero_step (η : ℝ) : phiExp η 0 = 0 := by
  by_cases hη : η = 0 <;> simp [phiExp_def, hη]

/-- Explicit quotient formula for `phiExp` when `\eta \ne 0`. -/
lemma phiExp_ne_zero {η : ℝ} (hη : η ≠ 0) (k : ℝ) :
    phiExp η k = (Real.exp (η * k) - 1) / η := by
  simp [phiExp_def, hη]

/-- **Strict positivity of the NSFD denominator**: for any `\eta : \mathbb{R}` and any positive
time step `0 < k`, `0 < phiExp \eta k`. -/
theorem phiExp_pos {η k : ℝ} (hk : 0 < k) : 0 < phiExp η k := by
  rcases lt_trichotomy η 0 with hη | rfl | hη
  · rw [phiExp_ne_zero hη.ne]
    exact div_pos_of_neg_of_neg
      (sub_neg.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hη hk))) hη
  · simpa only [phiExp_zero] using hk
  · rw [phiExp_ne_zero hη.ne']
    exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hη hk))) hη

/-- **Nonnegativity of the NSFD denominator**: for any `\eta : \mathbb{R}` and `0 \le k`,
`0 \le phiExp \eta k`. -/
theorem phiExp_nonneg {η k : ℝ} (hk : 0 ≤ k) : 0 ≤ phiExp η k := by
  rcases eq_or_lt_of_le hk with rfl | hk_pos
  · simp only [phiExp_zero_step, le_refl]
  · exact (phiExp_pos hk_pos).le

/-- **Removable-singularity limit**: for fixed `k : \mathbb{R}`, `phiExp \eta k \to k` as
`\eta \to 0`. -/
theorem tendsto_phiExp_nhds_zero (k : ℝ) :
    Tendsto (fun η ↦ phiExp η k) (𝓝 0) (𝓝 k) := by
  have hd : HasDerivAt (fun η : ℝ ↦ Real.exp (η * k)) k 0 := by
    simpa only [zero_mul, Real.exp_zero, mul_one, one_mul] using
      ((hasDerivAt_id' (0 : ℝ)).mul_const k).exp
  have hslope : Tendsto (fun η : ℝ ↦ (Real.exp (η * k) - 1) / η) (𝓝[≠] 0) (𝓝 k) := by
    refine hd.tendsto_slope_zero.congr fun η ↦ ?_
    simp only [smul_eq_mul, zero_add, zero_mul, Real.exp_zero, div_eq_inv_mul]
  have hne : Tendsto (fun η ↦ phiExp η k) (𝓝[≠] 0) (𝓝 k) := by
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact (phiExp_ne_zero hη k).symm
  rw [← nhdsNE_sup_pure (0 : ℝ)]
  exact hne.sup (tendsto_pure_nhds (fun η ↦ phiExp η k) 0 |>.mono_right
    (by simp only [phiExp_zero, le_refl]))

/-- **Second-order step consistency**: for every `\eta : \mathbb{R}`,
`phiExp \eta k - k = O(k^2)` as `k \to 0`. -/
theorem phiExp_sub_self_isBigO (η : ℝ) :
    (fun k ↦ phiExp η k - k) =O[𝓝 0] (fun k ↦ k ^ 2) := by
  by_cases hη : η = 0
  · subst hη
    simp only [phiExp_zero, sub_self]
    exact isBigO_zero _ _
  · refine IsBigO.of_bound |η| ?_
    have hcont : ContinuousAt (fun k : ℝ ↦ |η * k|) 0 := by fun_prop
    have hev : ∀ᶠ k in 𝓝 (0 : ℝ), |η * k| ≤ 1 := by
      have hball : Iio (1 : ℝ) ∈ 𝓝 (|η * (0 : ℝ)|) := by
        simpa only [mul_zero, abs_zero] using Iio_mem_nhds zero_lt_one
      filter_upwards [hcont.tendsto hball] with k hk
      exact le_of_lt hk
    filter_upwards [hev] with k hk
    have hk_norm : ‖η * k‖ ≤ 1 := by simpa only [Real.norm_eq_abs] using hk
    have hbound := Real.norm_exp_sub_one_sub_id_le hk_norm
    have hdiff : phiExp η k - k = (Real.exp (η * k) - 1 - η * k) / η := by
      rw [phiExp_ne_zero hη]
      field_simp [hη]
    have hη_pos : 0 < |η| := abs_pos.mpr hη
    rw [hdiff, norm_div, Real.norm_eq_abs, Real.norm_eq_abs, div_le_iff₀ hη_pos]
    calc ‖Real.exp (η * k) - 1 - η * k‖
      _ ≤ ‖η * k‖ ^ 2 := hbound
      _ = (|η| * |k|) ^ 2 := by rw [Real.norm_eq_abs, abs_mul]
      _ = |η| * |k ^ 2| * |η| := by rw [abs_pow]; ring

end DenominatorFunction

/-! ## Sequential NSFD Discretization and Section 5 Discrepancies -/

section SequentialScheme

/-- One time step of the sequential NSFD discretization with `\omega r^n` in the susceptible
equation and normalization `d^{n+1} = 1 - s^{n+1} - i^{n+1} - r^{n+1}`. -/
noncomputable def nsfdSequentialStep (β γ μ ω φ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  let s' : ℝ := (x 0 + φ * ω * x 2) / (1 + φ * β * x 1 / (1 - x 3))
  let i' : ℝ := (x 1 + φ * β * s' * x 1 / (1 - x 3)) / (1 + φ * (γ + μ))
  let r' : ℝ := (x 2 + φ * γ * i') / (1 + φ * ω)
  let d' : ℝ := 1 - s' - i' - r'
  WithLp.toLp 2 fun j : Fin 4 ↦
    match j with
    | 0 => s'
    | 1 => i'
    | 2 => r'
    | 3 => d'

/-- Defining equality for `nsfdSequentialStep`. -/
lemma nsfdSequentialStep_def (β γ μ ω φ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    nsfdSequentialStep β γ μ ω φ x =
      let s' : ℝ := (x 0 + φ * ω * x 2) / (1 + φ * β * x 1 / (1 - x 3))
      let i' : ℝ := (x 1 + φ * β * s' * x 1 / (1 - x 3)) / (1 + φ * (γ + μ))
      let r' : ℝ := (x 2 + φ * γ * i') / (1 + φ * ω)
      let d' : ℝ := 1 - s' - i' - r'
      WithLp.toLp 2 fun j : Fin 4 ↦
        match j with
        | 0 => s'
        | 1 => i'
        | 2 => r'
        | 3 => d' := rfl

/-- Susceptible coordinate `0` of `nsfdSequentialStep`. -/
@[simp, grind =]
lemma nsfdSequentialStep_apply_zero (β γ μ ω φ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    nsfdSequentialStep β γ μ ω φ x 0 =
      (x 0 + φ * ω * x 2) / (1 + φ * β * x 1 / (1 - x 3)) := rfl

/-- Infected coordinate `1` of `nsfdSequentialStep`. -/
@[simp, grind =]
lemma nsfdSequentialStep_apply_one (β γ μ ω φ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    nsfdSequentialStep β γ μ ω φ x 1 =
      (x 1 + φ * β * nsfdSequentialStep β γ μ ω φ x 0 * x 1 / (1 - x 3)) /
        (1 + φ * (γ + μ)) := rfl

/-- Recovered coordinate `2` of `nsfdSequentialStep`. -/
@[simp, grind =]
lemma nsfdSequentialStep_apply_two (β γ μ ω φ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    nsfdSequentialStep β γ μ ω φ x 2 =
      (x 2 + φ * γ * nsfdSequentialStep β γ μ ω φ x 1) / (1 + φ * ω) := rfl

/-- Deceased coordinate `3` of `nsfdSequentialStep`. -/
@[simp, grind =]
lemma nsfdSequentialStep_apply_three (β γ μ ω φ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    nsfdSequentialStep β γ μ ω φ x 3 =
      1 - nsfdSequentialStep β γ μ ω φ x 0 - nsfdSequentialStep β γ μ ω φ x 1 -
        nsfdSequentialStep β γ μ ω φ x 2 := rfl

/-- `nsfdSequentialStep` preserves unit total normalized population everywhere. -/
lemma totalPop_nsfdSequentialStep (β γ μ ω φ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    totalPop (nsfdSequentialStep β γ μ ω φ x) = 1 := by
  rw [totalPop_eq, nsfdSequentialStep_apply_three]
  ring

private lemma seq_denoms_pos {β γ μ ω φ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hω : 0 ≤ ω) (hφ : 0 ≤ φ)
    (hx : x ∈ epidemicSimplex) :
    0 < 1 - x 3 ∧
      0 < 1 + φ * β * x 1 / (1 - x 3) ∧
      0 < 1 + φ * (γ + μ) ∧
      0 < 1 + φ * ω := by
  have h1d : 0 < 1 - x 3 := sub_pos.mpr hx.2.2
  refine ⟨h1d, ?_, ?_, ?_⟩
  · have hα : 0 ≤ φ * β * x 1 / (1 - x 3) :=
      div_nonneg (mul_nonneg (mul_nonneg hφ hβ) (hx.1 1)) h1d.le
    linarith
  · have hgm : 0 ≤ φ * (γ + μ) := mul_nonneg hφ (add_nonneg hγ hμ)
    linarith
  · have hωp : 0 ≤ φ * ω := mul_nonneg hφ hω
    linarith

/-- **Solvability of the sequential NSFD step**: for nonnegative parameters, `0 < \varphi`, and
`x \in epidemicSimplex`, `nsfdSequentialStep` solves all three finite-difference
equations together with `d' = 1 - s' - i' - r'`. -/
theorem nsfdSequentialStep_satisfies_E_NSFD {β γ μ ω φ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hω : 0 ≤ ω) (hφ : 0 < φ)
    (hx : x ∈ epidemicSimplex) :
    let y := nsfdSequentialStep β γ μ ω φ x
    (y 0 - x 0) / φ = -β * (y 0 * x 1 / (1 - x 3)) + ω * x 2 ∧
      (y 1 - x 1) / φ = β * (y 0 * x 1 / (1 - x 3)) - (γ + μ) * y 1 ∧
      (y 2 - x 2) / φ = γ * y 1 - ω * y 2 ∧
      y 3 = 1 - y 0 - y 1 - y 2 := by
  intro y
  obtain ⟨h1d, hden0, hden1, hden2⟩ := seq_denoms_pos hβ hγ hμ hω hφ.le hx
  have hy0 : y 0 = (x 0 + φ * ω * x 2) / (1 + φ * β * x 1 / (1 - x 3)) :=
    nsfdSequentialStep_apply_zero β γ μ ω φ x
  have hy1 : y 1 = (x 1 + φ * β * y 0 * x 1 / (1 - x 3)) / (1 + φ * (γ + μ)) :=
    nsfdSequentialStep_apply_one β γ μ ω φ x
  have hy2 : y 2 = (x 2 + φ * γ * y 1) / (1 + φ * ω) :=
    nsfdSequentialStep_apply_two β γ μ ω φ x
  have hmul0 : y 0 * (1 + φ * β * x 1 / (1 - x 3)) = x 0 + φ * ω * x 2 := by
    rw [hy0, div_mul_cancel₀ _ hden0.ne']
  have hmul1 : y 1 * (1 + φ * (γ + μ)) = x 1 + φ * β * y 0 * x 1 / (1 - x 3) := by
    rw [hy1, div_mul_cancel₀ _ hden1.ne']
  have hmul2 : y 2 * (1 + φ * ω) = x 2 + φ * γ * y 1 := by
    rw [hy2, div_mul_cancel₀ _ hden2.ne']
  refine ⟨?_, ?_, ?_, nsfdSequentialStep_apply_three β γ μ ω φ x⟩
  · rw [div_eq_iff hφ.ne']
    have hα : y 0 * (φ * β * x 1 / (1 - x 3)) = (β * (y 0 * x 1 / (1 - x 3))) * φ := by ring
    linarith
  · rw [div_eq_iff hφ.ne']
    have hα : φ * β * y 0 * x 1 / (1 - x 3) = (β * (y 0 * x 1 / (1 - x 3))) * φ := by ring
    linarith
  · rw [div_eq_iff hφ.ne']
    linarith

/-- **Uniqueness for the sequential NSFD step**: for nonnegative parameters, `0 < \varphi`, and
`x \in epidemicSimplex`, `nsfdSequentialStep` is the unique state solving the
sequential semi-implicit finite-difference system with `d' = 1 - s' - i' - r'`. -/
theorem existsUnique_sol_E_NSFD {β γ μ ω φ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hω : 0 ≤ ω) (hφ : 0 < φ)
    (hx : x ∈ epidemicSimplex) :
    ∃! y : EuclideanSpace ℝ (Fin 4),
      (y 0 - x 0) / φ = -β * (y 0 * x 1 / (1 - x 3)) + ω * x 2 ∧
        (y 1 - x 1) / φ = β * (y 0 * x 1 / (1 - x 3)) - (γ + μ) * y 1 ∧
        (y 2 - x 2) / φ = γ * y 1 - ω * y 2 ∧
        y 3 = 1 - y 0 - y 1 - y 2 := by
  refine ⟨nsfdSequentialStep β γ μ ω φ x,
    nsfdSequentialStep_satisfies_E_NSFD hβ hγ hμ hω hφ hx, ?_⟩
  rintro y ⟨h0, h1, h2, h3⟩
  obtain ⟨-, hden0, hden1, hden2⟩ := seq_denoms_pos hβ hγ hμ hω hφ.le hx
  have hy0 : y 0 = nsfdSequentialStep β γ μ ω φ x 0 := by
    rw [nsfdSequentialStep_apply_zero, eq_div_iff hden0.ne']
    have h0' := (div_eq_iff hφ.ne').mp h0
    have hα : y 0 * (φ * β * x 1 / (1 - x 3)) = (β * (y 0 * x 1 / (1 - x 3))) * φ := by ring
    linarith
  have hy1 : y 1 = nsfdSequentialStep β γ μ ω φ x 1 := by
    rw [nsfdSequentialStep_apply_one, ← hy0, eq_div_iff hden1.ne']
    have h1' := (div_eq_iff hφ.ne').mp h1
    have hα : φ * β * y 0 * x 1 / (1 - x 3) = (β * (y 0 * x 1 / (1 - x 3))) * φ := by ring
    linarith
  have hy2 : y 2 = nsfdSequentialStep β γ μ ω φ x 2 := by
    rw [nsfdSequentialStep_apply_two, ← hy1, eq_div_iff hden2.ne']
    have h2' := (div_eq_iff hφ.ne').mp h2
    linarith
  have hy3 : y 3 = nsfdSequentialStep β γ μ ω φ x 3 := by
    rw [nsfdSequentialStep_apply_three, h3, hy0, hy1, hy2]
  exact euclid4_ext hy0 hy1 hy2 hy3

/-- **Exact deceased-proportion balance for the sequential NSFD step**: summing the
three living-compartment equations yields `(d' - x 3) / \varphi = \mu * i' + \omega * (r' - x 2)`
without a `1 / \varphi` factor on `\omega * (r' - x 2)`. -/
theorem nsfdSequentialStep_deceased_diff {β γ μ ω φ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hω : 0 ≤ ω) (hφ : 0 < φ)
    (hx : x ∈ epidemicSimplex) :
    let y := nsfdSequentialStep β γ μ ω φ x
    (y 3 - x 3) / φ = μ * y 1 + ω * (y 2 - x 2) := by
  intro y
  obtain ⟨h0, h1, h2, h3⟩ := nsfdSequentialStep_satisfies_E_NSFD hβ hγ hμ hω hφ hx
  have htot : x 0 + x 1 + x 2 + x 3 = 1 := (totalPop_eq x).symm.trans hx.2.1
  have hd_diff : (y 3 - x 3) / φ =
      -((y 0 - x 0) / φ + (y 1 - x 1) / φ + (y 2 - x 2) / φ) := by
    have heq : y 3 - x 3 = -((y 0 - x 0) + (y 1 - x 1) + (y 2 - x 2)) := by linarith
    rw [heq]
    ring
  rw [hd_diff, h0, h1, h2]
  ring

/-- Living coordinates `(s', i', r')` of `nsfdSequentialStep` are unconditionally nonnegative
and satisfy `totalPop y = 1` and `y 3 < 1` for `0 \le \beta, \gamma, \mu, \omega, \varphi` and
`x \in epidemicSimplex`. -/
lemma nsfdSequentialStep_living_nonneg {β γ μ ω φ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hω : 0 ≤ ω) (hφ : 0 ≤ φ)
    (hx : x ∈ epidemicSimplex) :
    let y := nsfdSequentialStep β γ μ ω φ x
    0 ≤ y 0 ∧ 0 ≤ y 1 ∧ 0 ≤ y 2 ∧ totalPop y = 1 ∧ y 3 < 1 := by
  intro y
  obtain ⟨h1d, hden0, hden1, hden2⟩ := seq_denoms_pos hβ hγ hμ hω hφ hx
  have hy0 : 0 ≤ y 0 := by
    rw [nsfdSequentialStep_apply_zero]
    exact div_nonneg (add_nonneg (hx.1 0) (mul_nonneg (mul_nonneg hφ hω) (hx.1 2))) hden0.le
  have hy1 : 0 ≤ y 1 := by
    rw [nsfdSequentialStep_apply_one]
    exact div_nonneg (add_nonneg (hx.1 1)
      (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hφ hβ) hy0) (hx.1 1)) h1d.le)) hden1.le
  have hy2 : 0 ≤ y 2 := by
    rw [nsfdSequentialStep_apply_two]
    exact div_nonneg (add_nonneg (hx.1 2) (mul_nonneg (mul_nonneg hφ hγ) hy1)) hden2.le
  have hliving_pos : 0 < x 0 + x 1 + x 2 := by
    have htot := hx.2.1
    rw [totalPop_eq] at htot
    linarith [hx.2.2]
  have hy_pos_sum : 0 < y 0 + y 1 + y 2 := by
    rcases lt_or_eq_of_le (hx.1 0) with hx0 | hx0
    · have h0 : 0 < y 0 := by
        rw [nsfdSequentialStep_apply_zero]
        exact div_pos (add_pos_of_pos_of_nonneg hx0
          (mul_nonneg (mul_nonneg hφ hω) (hx.1 2))) hden0
      linarith
    · rcases lt_or_eq_of_le (hx.1 1) with hx1 | hx1
      · have h1 : 0 < y 1 := by
          rw [nsfdSequentialStep_apply_one]
          exact div_pos (add_pos_of_pos_of_nonneg hx1
            (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hφ hβ) hy0) (hx.1 1)) h1d.le)) hden1
        linarith
      · have hx2 : 0 < x 2 := by linarith
        have h2 : 0 < y 2 := by
          rw [nsfdSequentialStep_apply_two]
          exact div_pos (add_pos_of_pos_of_nonneg hx2 (mul_nonneg (mul_nonneg hφ hγ) hy1)) hden2
        linarith
  have hy3 : y 3 < 1 := by
    rw [nsfdSequentialStep_apply_three]
    linarith
  exact ⟨hy0, hy1, hy2, totalPop_nsfdSequentialStep β γ μ ω φ x, hy3⟩

/-- Closed-form expression for the sequential deceased coordinate `y 3` showing the negative
`- \varphi^2 \omega^2 x_2 / (1 + \varphi \omega)` term when `\omega > 0`. -/
theorem nsfdSequentialStep_deceased_eq {β γ μ ω φ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hω : 0 ≤ ω) (hφ : 0 ≤ φ)
    (hx : x ∈ epidemicSimplex) :
    nsfdSequentialStep β γ μ ω φ x 3 = x 3 +
      (φ * (μ * (1 + φ * ω) + φ * ω * γ) * nsfdSequentialStep β γ μ ω φ x 1 -
        φ ^ 2 * ω ^ 2 * x 2) / (1 + φ * ω) := by
  let y := nsfdSequentialStep β γ μ ω φ x
  obtain ⟨-, hden0, hden1, hden2⟩ := seq_denoms_pos hβ hγ hμ hω hφ hx
  have htot : x 0 + x 1 + x 2 + x 3 = 1 := (totalPop_eq x).symm.trans hx.2.1
  have hy0_eq : y 0 * (1 + φ * β * x 1 / (1 - x 3)) = x 0 + φ * ω * x 2 := by
    rw [nsfdSequentialStep_apply_zero, div_mul_cancel₀ _ hden0.ne']
  have hy1_eq : y 1 * (1 + φ * (γ + μ)) = x 1 + φ * β * y 0 * x 1 / (1 - x 3) := by
    rw [nsfdSequentialStep_apply_one, div_mul_cancel₀ _ hden1.ne']
  have hy2_eq : y 2 * (1 + φ * ω) = x 2 + φ * γ * y 1 := by
    rw [nsfdSequentialStep_apply_two, div_mul_cancel₀ _ hden2.ne']
  have hinc : y 0 * (φ * β * x 1 / (1 - x 3)) = φ * β * y 0 * x 1 / (1 - x 3) := by ring
  have hsum : y 0 + y 1 - x 0 - x 1 = φ * ω * x 2 - φ * (γ + μ) * y 1 := by linarith
  have hy3 : y 3 = 1 - y 0 - y 1 - y 2 := nsfdSequentialStep_apply_three β γ μ ω φ x
  have hmul : y 3 * (1 + φ * ω) =
      x 3 * (1 + φ * ω) +
        (φ * (μ * (1 + φ * ω) + φ * ω * γ) * y 1 - φ ^ 2 * ω ^ 2 * x 2) := by
    linear_combination (1 + φ * ω) * hy3 - (1 + φ * ω) * hsum - (1 + φ * ω) * htot - hy2_eq
  calc y 3 = (y 3 * (1 + φ * ω)) / (1 + φ * ω) := (mul_div_cancel_right₀ _ hden2.ne').symm
    _ = (x 3 * (1 + φ * ω) +
          (φ * (μ * (1 + φ * ω) + φ * ω * γ) * y 1 - φ ^ 2 * ω ^ 2 * x 2)) / (1 + φ * ω) := by
        rw [hmul]
    _ = x 3 +
          (φ * (μ * (1 + φ * ω) + φ * ω * γ) * y 1 - φ ^ 2 * ω ^ 2 * x 2) / (1 + φ * ω) := by
        rw [add_div, mul_div_cancel_right₀ _ hden2.ne']

/-- **Exact characterization of simplex preservation for the sequential NSFD step**:
`nsfdSequentialStep \beta \gamma \mu \omega \varphi x \in epidemicSimplex` if and only if
`\varphi^2 \omega^2 x_2 \le (1 + \varphi \omega) x_3 +`
`\varphi (\mu (1 + \varphi \omega) + \varphi \omega \gamma) y_1`. -/
theorem nsfdSequentialStep_mem_epidemicSimplex_iff {β γ μ ω φ : ℝ}
    {x : EuclideanSpace ℝ (Fin 4)}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hω : 0 ≤ ω) (hφ : 0 ≤ φ)
    (hx : x ∈ epidemicSimplex) :
    nsfdSequentialStep β γ μ ω φ x ∈ epidemicSimplex ↔
      φ ^ 2 * ω ^ 2 * x 2 ≤
        (1 + φ * ω) * x 3 +
          φ * (μ * (1 + φ * ω) + φ * ω * γ) * nsfdSequentialStep β γ μ ω φ x 1 := by
  obtain ⟨hy0, hy1, hy2, htot, hy3_lt⟩ := nsfdSequentialStep_living_nonneg hβ hγ hμ hω hφ hx
  obtain ⟨-, -, -, hden2⟩ := seq_denoms_pos hβ hγ hμ hω hφ hx
  have hy3_eq := nsfdSequentialStep_deceased_eq hβ hγ hμ hω hφ hx
  have hnonneg_iff : 0 ≤ nsfdSequentialStep β γ μ ω φ x 3 ↔
      φ ^ 2 * ω ^ 2 * x 2 ≤
        (1 + φ * ω) * x 3 +
          φ * (μ * (1 + φ * ω) + φ * ω * γ) * nsfdSequentialStep β γ μ ω φ x 1 := by
    rw [hy3_eq]
    have hrewrite :
        x 3 + (φ * (μ * (1 + φ * ω) + φ * ω * γ) * nsfdSequentialStep β γ μ ω φ x 1 -
          φ ^ 2 * ω ^ 2 * x 2) / (1 + φ * ω) =
          ((1 + φ * ω) * x 3 +
            φ * (μ * (1 + φ * ω) + φ * ω * γ) * nsfdSequentialStep β γ μ ω φ x 1 -
              φ ^ 2 * ω ^ 2 * x 2) / (1 + φ * ω) := by
      field_simp [hden2.ne']
      ring
    rw [hrewrite, div_nonneg_iff]
    constructor
    · rintro (⟨hnum, _⟩ | ⟨_, hden_le⟩)
      · linarith
      · exfalso; linarith
    · intro hle
      left
      exact ⟨by linarith, hden2.le⟩
  rw [mem_epidemicSimplex_iff, ← hnonneg_iff]
  constructor
  · intro hy; exact hy.1 3
  · intro hy3
    refine ⟨fun j ↦ ?_, htot, hy3_lt⟩
    fin_cases j
    · exact hy0
    · exact hy1
    · exact hy2
    · exact hy3

/-- **Simplex preservation at `\omega = 0`**: when `\omega = 0`, `nsfdSequentialStep` maps
`epidemicSimplex` into `epidemicSimplex`. -/
theorem nsfdSequentialStep_mem_epidemicSimplex_of_omega_zero {β γ μ φ : ℝ}
    {x : EuclideanSpace ℝ (Fin 4)}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hφ : 0 ≤ φ) (hx : x ∈ epidemicSimplex) :
    nsfdSequentialStep β γ μ 0 φ x ∈ epidemicSimplex := by
  rw [nsfdSequentialStep_mem_epidemicSimplex_iff hβ hγ hμ le_rfl hφ hx]
  have hy1 := (nsfdSequentialStep_living_nonneg hβ hγ hμ le_rfl hφ hx).2.1
  simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero, one_mul, mul_one]
  exact add_nonneg (hx.1 3) (mul_nonneg (mul_nonneg hφ hμ) hy1)

/-- **Input-only threshold condition for sequential NSFD simplex preservation**: if
`\varphi^2 \omega^2 x_2 \le (1 + \varphi \omega) x_3 +`
`\varphi (\mu (1 + \varphi \omega) + \varphi \omega \gamma) x_1 / (1 + \varphi (\gamma + \mu))`,
then `nsfdSequentialStep \beta \gamma \mu \omega \varphi x \in epidemicSimplex`. -/
theorem nsfdSequentialStep_mem_epidemicSimplex_of_threshold {β γ μ ω φ : ℝ}
    {x : EuclideanSpace ℝ (Fin 4)}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hω : 0 ≤ ω) (hφ : 0 ≤ φ)
    (hx : x ∈ epidemicSimplex)
    (hthresh : φ ^ 2 * ω ^ 2 * x 2 ≤
      (1 + φ * ω) * x 3 +
        φ * (μ * (1 + φ * ω) + φ * ω * γ) * (x 1 / (1 + φ * (γ + μ)))) :
    nsfdSequentialStep β γ μ ω φ x ∈ epidemicSimplex := by
  rw [nsfdSequentialStep_mem_epidemicSimplex_iff hβ hγ hμ hω hφ hx]
  obtain ⟨h1d, -, hden1, hden2⟩ := seq_denoms_pos hβ hγ hμ hω hφ hx
  have hy0 := (nsfdSequentialStep_living_nonneg hβ hγ hμ hω hφ hx).1
  have hy1_ge : x 1 / (1 + φ * (γ + μ)) ≤ nsfdSequentialStep β γ μ ω φ x 1 := by
    rw [nsfdSequentialStep_apply_one]
    have hnum : x 1 ≤ x 1 + φ * β * nsfdSequentialStep β γ μ ω φ x 0 * x 1 / (1 - x 3) := by
      have hterm : 0 ≤ φ * β * nsfdSequentialStep β γ μ ω φ x 0 * x 1 / (1 - x 3) :=
        div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hφ hβ) hy0) (hx.1 1)) h1d.le
      linarith
    exact div_le_div_of_nonneg_right hnum hden1.le
  have hcoef : 0 ≤ φ * (μ * (1 + φ * ω) + φ * ω * γ) :=
    mul_nonneg hφ (add_nonneg (mul_nonneg hμ hden2.le) (mul_nonneg (mul_nonneg hφ hω) hγ))
  exact hthresh.trans (add_le_add_right (mul_le_mul_of_nonneg_left hy1_ge hcoef) _)

/-- **Counterexample to sequential NSFD nonnegativity for `ω > 0`**: at seasonal influenza
parameters `β = 2/5`, `γ = 1/5`, `μ = 1/10000`, `ω = 3/10`, step `φ = 1/10`, and admissible
initial state `x₀ = (1/200, 1/200, 99/100, 0)` in `epidemicSimplex`,
`nsfdSequentialStep` produces a strictly negative deceased proportion `y 3 < 0` and exits
`epidemicSimplex`. -/
theorem exists_nsfdSequentialStep_deceased_neg :
    ∃ (β γ μ ω φ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 4)),
      0 < β ∧ 0 < γ ∧ 0 < μ ∧ 0 < ω ∧ 0 < φ ∧
        (2 / 5 ≤ β ∧ β ≤ 4 / 5) ∧ (1 / 5 ≤ γ ∧ γ ≤ 33 / 100) ∧
        (1 / 10000 ≤ μ ∧ μ ≤ 1 / 1000) ∧ (1 / 10 ≤ ω ∧ ω ≤ 3 / 10) ∧
        x₀ ∈ epidemicSimplex ∧ IsAdmissibleInit x₀ ∧
        nsfdSequentialStep β γ μ ω φ x₀ 3 < 0 ∧
        nsfdSequentialStep β γ μ ω φ x₀ ∉ epidemicSimplex := by
  let x₀ : EuclideanSpace ℝ (Fin 4) :=
    WithLp.toLp 2 fun j : Fin 4 ↦
      match j with | 0 => 1 / 200 | 1 => 1 / 200 | 2 => 99 / 100 | 3 => 0
  have hx₀_sim : x₀ ∈ epidemicSimplex := by
    rw [mem_epidemicSimplex_iff, totalPop_eq]
    refine ⟨fun j ↦ ?_, by norm_num [x₀], by norm_num [x₀]⟩
    fin_cases j <;> norm_num [x₀]
  have hx₀_adm : IsAdmissibleInit x₀ := by
    rw [isAdmissibleInit_iff]
    norm_num [x₀]
  have hneg : nsfdSequentialStep (2 / 5) (1 / 5) (1 / 10000) (3 / 10) (1 / 10) x₀ 3 < 0 := by
    simp only [nsfdSequentialStep_apply_three, nsfdSequentialStep_apply_two,
      nsfdSequentialStep_apply_one, nsfdSequentialStep_apply_zero]
    norm_num [x₀]
  have hnot : nsfdSequentialStep (2 / 5) (1 / 5) (1 / 10000) (3 / 10) (1 / 10) x₀ ∉
      epidemicSimplex := fun hmem ↦ not_le_of_gt hneg (hmem.1 3)
  exact ⟨2 / 5, 1 / 5, 1 / 10000, 3 / 10, 1 / 10, x₀,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    hx₀_sim, hx₀_adm, hneg, hnot⟩

/-- **Counterexample to the modified mortality-update normalization**: on the same Seasonal
Influenza step as `exists_nsfdSequentialStep_deceased_neg`, updating `d_{bad}` from
`(d_{bad} - x_3) / φ = μ * y_1 + ω * ((y_2 - x_2) / φ)` violates total normalized
population conservation (`y_0 + y_1 + y_2 + d_{bad} ≠ 1`). -/
theorem exists_line604_sum_ne_one :
    ∃ (β γ μ ω φ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 4)),
      0 < β ∧ 0 < γ ∧ 0 < μ ∧ 0 < ω ∧ 0 < φ ∧
        (2 / 5 ≤ β ∧ β ≤ 4 / 5) ∧ (1 / 5 ≤ γ ∧ γ ≤ 33 / 100) ∧
        (1 / 10000 ≤ μ ∧ μ ≤ 1 / 1000) ∧ (1 / 10 ≤ ω ∧ ω ≤ 3 / 10) ∧
        x₀ ∈ epidemicSimplex ∧ IsAdmissibleInit x₀ ∧
        let y := nsfdSequentialStep β γ μ ω φ x₀
        let dBad := x₀ 3 + φ * (μ * y 1 + ω * ((y 2 - x₀ 2) / φ))
        (dBad - x₀ 3) / φ = μ * y 1 + ω * ((y 2 - x₀ 2) / φ) ∧
          y 0 + y 1 + y 2 + dBad ≠ 1 := by
  let x₀ : EuclideanSpace ℝ (Fin 4) :=
    WithLp.toLp 2 fun j : Fin 4 ↦
      match j with | 0 => 1 / 200 | 1 => 1 / 200 | 2 => 99 / 100 | 3 => 0
  have hx₀_sim : x₀ ∈ epidemicSimplex := by
    rw [mem_epidemicSimplex_iff, totalPop_eq]
    refine ⟨fun j ↦ ?_, by norm_num [x₀], by norm_num [x₀]⟩
    fin_cases j <;> norm_num [x₀]
  have hx₀_adm : IsAdmissibleInit x₀ := by
    rw [isAdmissibleInit_iff]
    norm_num [x₀]
  refine ⟨2 / 5, 1 / 5, 1 / 10000, 3 / 10, 1 / 10, x₀,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    hx₀_sim, hx₀_adm, ?_, ?_⟩
  · ring
  · dsimp only
    simp only [nsfdSequentialStep_apply_two, nsfdSequentialStep_apply_one,
      nsfdSequentialStep_apply_zero]
    norm_num [x₀]

end SequentialScheme

/-! ## Repaired Coupled `\eqref{E5.1}` Solver and Unconditional Invariance -/

section CoupledScheme

/-- Determinant `A * B + α * (A * B - φ^2 * ω * γ)` of the coupled semi-implicit linear NSFD
system for `(s', i', r')`, where `α = φ * β * x 1 / (1 - x 3)`, `A = 1 + φ * (γ + μ)`, and
`B = 1 + φ * ω`. -/
noncomputable def nsfdCoupledDet (β γ μ ω φ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (1 + φ * (γ + μ)) * (1 + φ * ω) +
    (φ * β * x 1 / (1 - x 3)) * ((1 + φ * (γ + μ)) * (1 + φ * ω) - φ ^ 2 * ω * γ)

/-- Defining equality for `nsfdCoupledDet`. -/
lemma nsfdCoupledDet_def (β γ μ ω φ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    nsfdCoupledDet β γ μ ω φ x =
      (1 + φ * (γ + μ)) * (1 + φ * ω) +
        (φ * β * x 1 / (1 - x 3)) * ((1 + φ * (γ + μ)) * (1 + φ * ω) - φ ^ 2 * ω * γ) := rfl

private lemma nsfdCoupledDet_eq_expanded (β γ μ ω φ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    nsfdCoupledDet β γ μ ω φ x =
      (1 + φ * (γ + μ)) * (1 + φ * ω) +
        (φ * β * x 1 / (1 - x 3)) * (1 + φ * (γ + μ + ω) + φ ^ 2 * ω * μ) := by
  rw [nsfdCoupledDet_def]
  ring

/-- Lower bound `1 \le nsfdCoupledDet \beta \gamma \mu \omega \varphi x` for all nonnegative
parameters, `0 \le \varphi`, and `x \in epidemicSimplex`. -/
theorem one_le_nsfdCoupledDet {β γ μ ω φ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hω : 0 ≤ ω) (hφ : 0 ≤ φ)
    (hx : x ∈ epidemicSimplex) :
    1 ≤ nsfdCoupledDet β γ μ ω φ x := by
  rw [nsfdCoupledDet_eq_expanded]
  have h1d : 0 < 1 - x 3 := sub_pos.mpr hx.2.2
  have hA : 1 ≤ 1 + φ * (γ + μ) := by linarith [mul_nonneg hφ (add_nonneg hγ hμ)]
  have hB : 1 ≤ 1 + φ * ω := by linarith [mul_nonneg hφ hω]
  have hAB : 1 ≤ (1 + φ * (γ + μ)) * (1 + φ * ω) := one_le_mul_of_one_le_of_one_le hA hB
  have hα : 0 ≤ φ * β * x 1 / (1 - x 3) :=
    div_nonneg (mul_nonneg (mul_nonneg hφ hβ) (hx.1 1)) h1d.le
  have hfac : 0 ≤ 1 + φ * (γ + μ + ω) + φ ^ 2 * ω * μ := by
    have h1 : 0 ≤ φ * (γ + μ + ω) := mul_nonneg hφ (add_nonneg (add_nonneg hγ hμ) hω)
    have h2 : 0 ≤ φ ^ 2 * ω * μ := mul_nonneg (mul_nonneg (sq_nonneg φ) hω) hμ
    linarith
  linarith [mul_nonneg hα hfac]

/-- **Strict positivity of `nsfdCoupledDet`**: for all nonnegative parameters,
`0 \le \varphi`, and `x \in epidemicSimplex`,
`0 < nsfdCoupledDet \beta \gamma \mu \omega \varphi x`. -/
theorem det_pos {β γ μ ω φ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hω : 0 ≤ ω) (hφ : 0 ≤ φ)
    (hx : x ∈ epidemicSimplex) :
    0 < nsfdCoupledDet β γ μ ω φ x :=
  zero_lt_one.trans_le (one_le_nsfdCoupledDet hβ hγ hμ hω hφ hx)

/-- Exact closed-form solver for one step of the coupled semi-implicit NSFD system. -/
noncomputable def nsfdCoupledStep (β γ μ ω φ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  let α : ℝ := φ * β * x 1 / (1 - x 3)
  let A : ℝ := 1 + φ * (γ + μ)
  let B : ℝ := 1 + φ * ω
  let det : ℝ := nsfdCoupledDet β γ μ ω φ x
  let s' : ℝ := (A * B * x 0 + A * φ * ω * x 2 + φ ^ 2 * ω * γ * x 1) / det
  let i' : ℝ := (x 1 + α * s') / A
  let r' : ℝ := (x 2 + φ * γ * i') / B
  let d' : ℝ := 1 - s' - i' - r'
  WithLp.toLp 2 fun j : Fin 4 ↦
    match j with
    | 0 => s'
    | 1 => i'
    | 2 => r'
    | 3 => d'

/-- Defining equality for `nsfdCoupledStep`. -/
lemma nsfdCoupledStep_def (β γ μ ω φ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    nsfdCoupledStep β γ μ ω φ x =
      let α : ℝ := φ * β * x 1 / (1 - x 3)
      let A : ℝ := 1 + φ * (γ + μ)
      let B : ℝ := 1 + φ * ω
      let det : ℝ := nsfdCoupledDet β γ μ ω φ x
      let s' : ℝ := (A * B * x 0 + A * φ * ω * x 2 + φ ^ 2 * ω * γ * x 1) / det
      let i' : ℝ := (x 1 + α * s') / A
      let r' : ℝ := (x 2 + φ * γ * i') / B
      let d' : ℝ := 1 - s' - i' - r'
      WithLp.toLp 2 fun j : Fin 4 ↦
        match j with
        | 0 => s'
        | 1 => i'
        | 2 => r'
        | 3 => d' := rfl

/-- Susceptible coordinate `0` of `nsfdCoupledStep`. -/
@[simp, grind =]
lemma nsfdCoupledStep_apply_zero (β γ μ ω φ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    nsfdCoupledStep β γ μ ω φ x 0 =
      ((1 + φ * (γ + μ)) * (1 + φ * ω) * x 0 + (1 + φ * (γ + μ)) * φ * ω * x 2 +
        φ ^ 2 * ω * γ * x 1) / nsfdCoupledDet β γ μ ω φ x := rfl

/-- Infected coordinate `1` of `nsfdCoupledStep`. -/
@[simp, grind =]
lemma nsfdCoupledStep_apply_one (β γ μ ω φ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    nsfdCoupledStep β γ μ ω φ x 1 =
      (x 1 + (φ * β * x 1 / (1 - x 3)) * nsfdCoupledStep β γ μ ω φ x 0) /
        (1 + φ * (γ + μ)) := rfl

/-- Recovered coordinate `2` of `nsfdCoupledStep`. -/
@[simp, grind =]
lemma nsfdCoupledStep_apply_two (β γ μ ω φ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    nsfdCoupledStep β γ μ ω φ x 2 =
      (x 2 + φ * γ * nsfdCoupledStep β γ μ ω φ x 1) / (1 + φ * ω) := rfl

/-- Deceased coordinate `3` of `nsfdCoupledStep`. -/
@[simp, grind =]
lemma nsfdCoupledStep_apply_three (β γ μ ω φ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    nsfdCoupledStep β γ μ ω φ x 3 =
      1 - nsfdCoupledStep β γ μ ω φ x 0 - nsfdCoupledStep β γ μ ω φ x 1 -
        nsfdCoupledStep β γ μ ω φ x 2 := rfl

/-- `nsfdCoupledStep` preserves unit total normalized population everywhere. -/
lemma totalPop_nsfdCoupledStep (β γ μ ω φ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    totalPop (nsfdCoupledStep β γ μ ω φ x) = 1 := by
  rw [totalPop_eq, nsfdCoupledStep_apply_three]
  ring

/-- **Solvability of the coupled NSFD step**: for nonnegative parameters, `0 ≤ φ`, and
`x ∈ epidemicSimplex`, `nsfdCoupledStep` satisfies all four semi-implicit
coupled difference equations (`y 3 = 1 - y 0 - y 1 - y 2`). -/
theorem nsfdCoupledStep_satisfies_E5_1 {β γ μ ω φ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hω : 0 ≤ ω) (hφ : 0 ≤ φ)
    (hx : x ∈ epidemicSimplex) :
    let y := nsfdCoupledStep β γ μ ω φ x
    y 0 = (x 0 + ω * y 2 * φ) / (1 + β * (x 1 / (1 - x 3)) * φ) ∧
      y 1 = (x 1 + β * (y 0 * x 1 / (1 - x 3)) * φ) / (1 + (γ + μ) * φ) ∧
      y 2 = (x 2 + γ * y 1 * φ) / (1 + ω * φ) ∧
      y 3 = 1 - y 0 - y 1 - y 2 := by
  intro y
  obtain ⟨h1d, hden0, hden1, hden2⟩ := seq_denoms_pos hβ hγ hμ hω hφ hx
  have hdet : 0 < nsfdCoupledDet β γ μ ω φ x := det_pos hβ hγ hμ hω hφ hx
  have hy1 : y 1 = (x 1 + β * (y 0 * x 1 / (1 - x 3)) * φ) / (1 + (γ + μ) * φ) := by
    rw [nsfdCoupledStep_apply_one]
    ring
  have hy2 : y 2 = (x 2 + γ * y 1 * φ) / (1 + ω * φ) := by
    rw [nsfdCoupledStep_apply_two]
    ring
  have hy0 : y 0 = (x 0 + ω * y 2 * φ) / (1 + β * (x 1 / (1 - x 3)) * φ) := by
    have hden0' : 1 + β * (x 1 / (1 - x 3)) * φ ≠ 0 := by
      have : 1 + β * (x 1 / (1 - x 3)) * φ = 1 + φ * β * x 1 / (1 - x 3) := by ring
      rw [this]
      exact hden0.ne'
    have hA_ne : 1 + φ * (γ + μ) ≠ 0 := hden1.ne'
    have hB_ne : 1 + φ * ω ≠ 0 := hden2.ne'
    have hy0_mul : y 0 * nsfdCoupledDet β γ μ ω φ x =
        (1 + φ * (γ + μ)) * (1 + φ * ω) * x 0 + (1 + φ * (γ + μ)) * φ * ω * x 2 +
          φ ^ 2 * ω * γ * x 1 := by
      rw [nsfdCoupledStep_apply_zero, div_mul_cancel₀ _ hdet.ne']
    have hy1_mul : y 1 * (1 + φ * (γ + μ)) = x 1 + (φ * β * x 1 / (1 - x 3)) * y 0 := by
      rw [nsfdCoupledStep_apply_one, div_mul_cancel₀ _ hA_ne]
    have hy2_mul : y 2 * (1 + φ * ω) = x 2 + φ * γ * y 1 := by
      rw [nsfdCoupledStep_apply_two, div_mul_cancel₀ _ hB_ne]
    rw [eq_div_iff hden0']
    rw [nsfdCoupledDet_def] at hy0_mul
    have hAB_ne : (1 + φ * (γ + μ)) * (1 + φ * ω) ≠ 0 := mul_ne_zero hA_ne hB_ne
    apply mul_left_cancel₀ hAB_ne
    rw [show β * (x 1 / (1 - x 3)) * φ = φ * β * x 1 / (1 - x 3) by ring,
      show ω * y 2 * φ = φ * ω * y 2 by ring]
    linear_combination hy0_mul - (1 + φ * (γ + μ)) * (φ * ω) * hy2_mul -
      (φ ^ 2 * ω * γ) * hy1_mul
  exact ⟨hy0, hy1, hy2, nsfdCoupledStep_apply_three β γ μ ω φ x⟩

/-- **Uniqueness for the coupled NSFD step**: for nonnegative parameters, `0 ≤ φ`, and
`x ∈ epidemicSimplex`, `nsfdCoupledStep` is the unique state solving
the semi-implicit coupled difference equations with `d' = 1 - s' - i' - r'`. -/
theorem existsUnique_sol_E5_1 {β γ μ ω φ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hω : 0 ≤ ω) (hφ : 0 ≤ φ)
    (hx : x ∈ epidemicSimplex) :
    ∃! y : EuclideanSpace ℝ (Fin 4),
      y 0 = (x 0 + ω * y 2 * φ) / (1 + β * (x 1 / (1 - x 3)) * φ) ∧
        y 1 = (x 1 + β * (y 0 * x 1 / (1 - x 3)) * φ) / (1 + (γ + μ) * φ) ∧
        y 2 = (x 2 + γ * y 1 * φ) / (1 + ω * φ) ∧
        y 3 = 1 - y 0 - y 1 - y 2 := by
  refine ⟨nsfdCoupledStep β γ μ ω φ x,
    nsfdCoupledStep_satisfies_E5_1 hβ hγ hμ hω hφ hx, ?_⟩
  rintro y ⟨h0, h1, h2, h3⟩
  obtain ⟨-, hden0, hden1, hden2⟩ := seq_denoms_pos hβ hγ hμ hω hφ hx
  have hdet : 0 < nsfdCoupledDet β γ μ ω φ x := det_pos hβ hγ hμ hω hφ hx
  have hden0' : 1 + β * (x 1 / (1 - x 3)) * φ ≠ 0 := by
    have : 1 + β * (x 1 / (1 - x 3)) * φ = 1 + φ * β * x 1 / (1 - x 3) := by ring
    rw [this]; exact hden0.ne'
  have hden1' : 1 + (γ + μ) * φ ≠ 0 := by
    have : 1 + (γ + μ) * φ = 1 + φ * (γ + μ) := by ring
    rw [this]; exact hden1.ne'
  have hden2' : 1 + ω * φ ≠ 0 := by
    have : 1 + ω * φ = 1 + φ * ω := by ring
    rw [this]; exact hden2.ne'
  have he0 : y 0 * (1 + φ * β * x 1 / (1 - x 3)) = x 0 + φ * ω * y 2 := by
    have h0m := (eq_div_iff hden0').mp h0
    rw [show β * (x 1 / (1 - x 3)) * φ = φ * β * x 1 / (1 - x 3) by ring,
      show ω * y 2 * φ = φ * ω * y 2 by ring] at h0m
    exact h0m
  have he1 : y 1 * (1 + φ * (γ + μ)) = x 1 + (φ * β * x 1 / (1 - x 3)) * y 0 := by
    have h1m := (eq_div_iff hden1').mp h1
    rw [show (γ + μ) * φ = φ * (γ + μ) by ring,
      show β * (y 0 * x 1 / (1 - x 3)) * φ = (φ * β * x 1 / (1 - x 3)) * y 0 by ring] at h1m
    exact h1m
  have he2 : y 2 * (1 + φ * ω) = x 2 + φ * γ * y 1 := by
    have h2m := (eq_div_iff hden2').mp h2
    rw [show ω * φ = φ * ω by ring, show γ * y 1 * φ = φ * γ * y 1 by ring] at h2m
    exact h2m
  have hy0 : y 0 = nsfdCoupledStep β γ μ ω φ x 0 := by
    rw [nsfdCoupledStep_apply_zero, eq_div_iff hdet.ne', nsfdCoupledDet_def]
    linear_combination (1 + φ * (γ + μ)) * (1 + φ * ω) * he0 +
      (1 + φ * (γ + μ)) * (φ * ω) * he2 + (φ ^ 2 * ω * γ) * he1
  have hy1 : y 1 = nsfdCoupledStep β γ μ ω φ x 1 := by
    rw [nsfdCoupledStep_apply_one, ← hy0, eq_div_iff hden1.ne']
    exact he1
  have hy2 : y 2 = nsfdCoupledStep β γ μ ω φ x 2 := by
    rw [nsfdCoupledStep_apply_two, ← hy1, eq_div_iff hden2.ne']
    exact he2
  have hy3 : y 3 = nsfdCoupledStep β γ μ ω φ x 3 := by
    rw [nsfdCoupledStep_apply_three, h3, hy0, hy1, hy2]
  exact euclid4_ext hy0 hy1 hy2 hy3

/-- **Exact discrete mortality balance for the coupled NSFD step**: for nonnegative parameters,
`0 ≤ φ`, and `x ∈ epidemicSimplex`, the deceased proportion satisfies
`y 3 = x 3 + φ * μ * y 1`. -/
theorem nsfdCoupledStep_deceased_eq {β γ μ ω φ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hω : 0 ≤ ω) (hφ : 0 ≤ φ)
    (hx : x ∈ epidemicSimplex) :
    nsfdCoupledStep β γ μ ω φ x 3 = x 3 + φ * μ * nsfdCoupledStep β γ μ ω φ x 1 := by
  let y := nsfdCoupledStep β γ μ ω φ x
  obtain ⟨h0, h1, h2, h3⟩ := nsfdCoupledStep_satisfies_E5_1 hβ hγ hμ hω hφ hx
  obtain ⟨h1d, hden0, hden1, hden2⟩ := seq_denoms_pos hβ hγ hμ hω hφ hx
  have hden0' : 1 + β * (x 1 / (1 - x 3)) * φ ≠ 0 := by
    have : 1 + β * (x 1 / (1 - x 3)) * φ = 1 + φ * β * x 1 / (1 - x 3) := by ring
    rw [this]; exact hden0.ne'
  have hden1' : 1 + (γ + μ) * φ ≠ 0 := by
    have : 1 + (γ + μ) * φ = 1 + φ * (γ + μ) := by ring
    rw [this]; exact hden1.ne'
  have hden2' : 1 + ω * φ ≠ 0 := by
    have : 1 + ω * φ = 1 + φ * ω := by ring
    rw [this]; exact hden2.ne'
  have he0 := (eq_div_iff hden0').mp h0
  have he1 := (eq_div_iff hden1').mp h1
  have he2 := (eq_div_iff hden2').mp h2
  have htot : x 0 + x 1 + x 2 + x 3 = 1 := (totalPop_eq x).symm.trans hx.2.1
  have hinc : β * (y 0 * x 1 / (1 - x 3)) * φ = y 0 * (β * (x 1 / (1 - x 3)) * φ) := by ring
  change y 3 = x 3 + φ * μ * y 1
  linarith

/-- **Discrete mortality-rate quotient for the coupled NSFD step**: when `0 < φ`,
`(y 3 - x 3) / φ = μ * y 1`. -/
theorem nsfdCoupledStep_deceased_div_eq {β γ μ ω φ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hω : 0 ≤ ω) (hφ : 0 < φ)
    (hx : x ∈ epidemicSimplex) :
    (nsfdCoupledStep β γ μ ω φ x 3 - x 3) / φ = μ * nsfdCoupledStep β γ μ ω φ x 1 := by
  rw [nsfdCoupledStep_deceased_eq hβ hγ hμ hω hφ.le hx]
  field_simp [hφ.ne']
  ring

private lemma nsfdCoupledStep_living_nonneg {β γ μ ω φ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hω : 0 ≤ ω) (hφ : 0 ≤ φ)
    (hx : x ∈ epidemicSimplex) :
    let y := nsfdCoupledStep β γ μ ω φ x
    0 ≤ y 0 ∧ 0 ≤ y 1 ∧ 0 ≤ y 2 := by
  intro y
  obtain ⟨h1d, -, hden1, hden2⟩ := seq_denoms_pos hβ hγ hμ hω hφ hx
  have hdet := det_pos hβ hγ hμ hω hφ hx
  have hy0 : 0 ≤ y 0 := by
    rw [nsfdCoupledStep_apply_zero]
    refine div_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) hdet.le
    · exact mul_nonneg (mul_nonneg hden1.le hden2.le) (hx.1 0)
    · exact mul_nonneg (mul_nonneg (mul_nonneg hden1.le hφ) hω) (hx.1 2)
    · exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg φ) hω) hγ) (hx.1 1)
  have hy1 : 0 ≤ y 1 := by
    rw [nsfdCoupledStep_apply_one]
    exact div_nonneg (add_nonneg (hx.1 1)
      (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hφ hβ) (hx.1 1)) h1d.le) hy0)) hden1.le
  have hy2 : 0 ≤ y 2 := by
    rw [nsfdCoupledStep_apply_two]
    exact div_nonneg (add_nonneg (hx.1 2) (mul_nonneg (mul_nonneg hφ hγ) hy1)) hden2.le
  exact ⟨hy0, hy1, hy2⟩

/-- **Discrete living-fraction lower bound**: for nonnegative parameters, `0 \le \varphi`, and
`x \in epidemicSimplex`, `(1 - x 3) / (1 + \varphi \mu) \le 1 - y 3`. -/
theorem nsfdCoupledStep_one_sub_deceased_ge {β γ μ ω φ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hω : 0 ≤ ω) (hφ : 0 ≤ φ)
    (hx : x ∈ epidemicSimplex) :
    (1 - x 3) / (1 + φ * μ) ≤ 1 - nsfdCoupledStep β γ μ ω φ x 3 := by
  let y := nsfdCoupledStep β γ μ ω φ x
  obtain ⟨hy0, -, hy2⟩ := nsfdCoupledStep_living_nonneg hβ hγ hμ hω hφ hx
  have hd_eq := nsfdCoupledStep_deceased_eq hβ hγ hμ hω hφ hx
  have hy3 : y 3 = 1 - y 0 - y 1 - y 2 := nsfdCoupledStep_apply_three β γ μ ω φ x
  have hy1_le : y 1 ≤ 1 - y 3 := by linarith
  have hφμ : 0 ≤ φ * μ := mul_nonneg hφ hμ
  have hden_pos : 0 < 1 + φ * μ := by linarith
  have hmul : 1 - x 3 ≤ (1 + φ * μ) * (1 - y 3) := by
    have h1 : φ * μ * y 1 ≤ φ * μ * (1 - y 3) := mul_le_mul_of_nonneg_left hy1_le hφμ
    change 1 - x 3 ≤ (1 + φ * μ) * (1 - y 3)
    linarith
  exact (div_le_iff₀' hden_pos).mpr hmul

/-- **Unconditional simplex invariance for the coupled NSFD step**: for all
`0 ≤ β, γ, μ, ω, φ` and any `x ∈ epidemicSimplex`,
`nsfdCoupledStep β γ μ ω φ x ∈ epidemicSimplex`. -/
theorem nsfdCoupledStep_mem_epidemicSimplex {β γ μ ω φ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hω : 0 ≤ ω) (hφ : 0 ≤ φ)
    (hx : x ∈ epidemicSimplex) :
    nsfdCoupledStep β γ μ ω φ x ∈ epidemicSimplex := by
  obtain ⟨hy0, hy1, hy2⟩ := nsfdCoupledStep_living_nonneg hβ hγ hμ hω hφ hx
  have hd_eq := nsfdCoupledStep_deceased_eq hβ hγ hμ hω hφ hx
  have hy3 : 0 ≤ nsfdCoupledStep β γ μ ω φ x 3 := by
    rw [hd_eq]
    exact add_nonneg (hx.1 3) (mul_nonneg (mul_nonneg hφ hμ) hy1)
  have hden_pos : 0 < 1 + φ * μ := by linarith [mul_nonneg hφ hμ]
  have h1d_pos : 0 < 1 - nsfdCoupledStep β γ μ ω φ x 3 :=
    lt_of_lt_of_le (div_pos (sub_pos.mpr hx.2.2) hden_pos)
      (nsfdCoupledStep_one_sub_deceased_ge hβ hγ hμ hω hφ hx)
  refine ⟨fun j ↦ ?_, totalPop_nsfdCoupledStep β γ μ ω φ x, sub_pos.mp h1d_pos⟩
  fin_cases j
  · exact hy0
  · exact hy1
  · exact hy2
  · exact hy3

/-- **Unit-interval bounds for `nsfdCoupledStep`**: every coordinate of
`nsfdCoupledStep \beta \gamma \mu \omega \varphi x` lies in `[0, 1]`. -/
theorem nsfdCoupledStep_coord_bounds {β γ μ ω φ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hω : 0 ≤ ω) (hφ : 0 ≤ φ)
    (hx : x ∈ epidemicSimplex) (j : Fin 4) :
    0 ≤ nsfdCoupledStep β γ μ ω φ x j ∧ nsfdCoupledStep β γ μ ω φ x j ≤ 1 :=
  have hmem := nsfdCoupledStep_mem_epidemicSimplex hβ hγ hμ hω hφ hx
  ⟨hmem.1 j, ODE.coord_le_of_mem_massSimplex (epidemicSimplex_subset_massSimplex hmem) j⟩

/-- **Single-step monotonicity of deceased proportion**:
`x 3 \le nsfdCoupledStep \beta \gamma \mu \omega \varphi x 3`. -/
theorem nsfdCoupledStep_deceased_ge {β γ μ ω φ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hω : 0 ≤ ω) (hφ : 0 ≤ φ)
    (hx : x ∈ epidemicSimplex) :
    x 3 ≤ nsfdCoupledStep β γ μ ω φ x 3 := by
  rw [nsfdCoupledStep_deceased_eq hβ hγ hμ hω hφ hx]
  have hy1 := (nsfdCoupledStep_living_nonneg hβ hγ hμ hω hφ hx).2.1
  linarith [mul_nonneg (mul_nonneg hφ hμ) hy1]

/-- **Strict positivity after one coupled step**: when `0 < \beta, \gamma, \mu, \varphi`,
`0 \le \omega`, `x \in epidemicSimplex`, `0 < x 0`, and `0 < x 1`, all four compartments
of `nsfdCoupledStep` are strictly positive. -/
theorem nsfdCoupledStep_strict_pos {β γ μ ω φ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω) (hφ : 0 < φ)
    (hx : x ∈ epidemicSimplex) (hx0 : 0 < x 0) (hx1 : 0 < x 1) :
    0 < nsfdCoupledStep β γ μ ω φ x 0 ∧
      0 < nsfdCoupledStep β γ μ ω φ x 1 ∧
      0 < nsfdCoupledStep β γ μ ω φ x 2 ∧
      0 < nsfdCoupledStep β γ μ ω φ x 3 := by
  obtain ⟨h1d, -, hden1, hden2⟩ := seq_denoms_pos hβ.le hγ.le hμ.le hω hφ.le hx
  have hdet := det_pos hβ.le hγ.le hμ.le hω hφ.le hx
  have hs : 0 < nsfdCoupledStep β γ μ ω φ x 0 := by
    rw [nsfdCoupledStep_apply_zero]
    have hlead : 0 < (1 + φ * (γ + μ)) * (1 + φ * ω) * x 0 :=
      mul_pos (mul_pos hden1 hden2) hx0
    have hrem1 : 0 ≤ (1 + φ * (γ + μ)) * φ * ω * x 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg hden1.le hφ.le) hω) (hx.1 2)
    have hrem2 : 0 ≤ φ ^ 2 * ω * γ * x 1 :=
      mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg φ) hω) hγ.le) hx1.le
    exact div_pos (by linarith) hdet
  have hi : 0 < nsfdCoupledStep β γ μ ω φ x 1 := by
    rw [nsfdCoupledStep_apply_one]
    have hterm : 0 ≤ (φ * β * x 1 / (1 - x 3)) * nsfdCoupledStep β γ μ ω φ x 0 :=
      mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hφ.le hβ.le) hx1.le) h1d.le) hs.le
    exact div_pos (by linarith) hden1
  have hr : 0 < nsfdCoupledStep β γ μ ω φ x 2 := by
    rw [nsfdCoupledStep_apply_two]
    have hterm : 0 < φ * γ * nsfdCoupledStep β γ μ ω φ x 1 := mul_pos (mul_pos hφ hγ) hi
    exact div_pos (add_pos_of_nonneg_of_pos (hx.1 2) hterm) hden2
  have hd : 0 < nsfdCoupledStep β γ μ ω φ x 3 := by
    rw [nsfdCoupledStep_deceased_eq hβ.le hγ.le hμ.le hω hφ.le hx]
    have hterm : 0 < φ * μ * nsfdCoupledStep β γ μ ω φ x 1 := mul_pos (mul_pos hφ hμ) hi
    exact add_pos_of_nonneg_of_pos (hx.1 3) hterm
  exact ⟨hs, hi, hr, hd⟩

/-- **Agreement at `\omega = 0`**: when `\omega = 0` and `1 + \varphi (\gamma + \mu) \ne 0`,
`nsfdCoupledStep` coincides identically with `nsfdSequentialStep`. -/
theorem nsfdCoupledStep_omega_zero_eq_sequential {β γ μ φ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hA : 1 + φ * (γ + μ) ≠ 0) :
    nsfdCoupledStep β γ μ 0 φ x = nsfdSequentialStep β γ μ 0 φ x := by
  have h0 : nsfdCoupledStep β γ μ 0 φ x 0 = nsfdSequentialStep β γ μ 0 φ x 0 := by
    rw [nsfdCoupledStep_apply_zero, nsfdSequentialStep_apply_zero, nsfdCoupledDet_def]
    have hnum : (1 + φ * (γ + μ)) * (1 + φ * 0) * x 0 + (1 + φ * (γ + μ)) * φ * 0 * x 2 +
        φ ^ 2 * 0 * γ * x 1 = (1 + φ * (γ + μ)) * (x 0 + φ * 0 * x 2) := by ring
    have hden : (1 + φ * (γ + μ)) * (1 + φ * 0) +
        φ * β * x 1 / (1 - x 3) * ((1 + φ * (γ + μ)) * (1 + φ * 0) - φ ^ 2 * 0 * γ) =
        (1 + φ * (γ + μ)) * (1 + φ * β * x 1 / (1 - x 3)) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ hA]
  have h1 : nsfdCoupledStep β γ μ 0 φ x 1 = nsfdSequentialStep β γ μ 0 φ x 1 := by
    rw [nsfdCoupledStep_apply_one, nsfdSequentialStep_apply_one, h0]
    ring
  have h2 : nsfdCoupledStep β γ μ 0 φ x 2 = nsfdSequentialStep β γ μ 0 φ x 2 := by
    rw [nsfdCoupledStep_apply_two, nsfdSequentialStep_apply_two, h1]
  have h3 : nsfdCoupledStep β γ μ 0 φ x 3 = nsfdSequentialStep β γ μ 0 φ x 3 := by
    rw [nsfdCoupledStep_apply_three, nsfdSequentialStep_apply_three, h0, h1, h2]
  exact euclid4_ext h0 h1 h2 h3

/-- **Disproof of equivalence between `\eqref{E:NSFD}` and `\eqref{E5.1}` for `ω > 0`**: at
admissible Table 1 Seasonal Influenza parameters and admissible `x₀ ∈ epidemicSimplex`, the unique
solution `nsfdCoupledStep` of `\eqref{E5.1}` stays in `epidemicSimplex` whereas the unique
solution `nsfdSequentialStep` of `\eqref{E:NSFD}` exits `epidemicSimplex`, so the two schemes
differ strictly. -/
theorem exists_nsfdCoupledStep_ne_sequential :
    ∃ (β γ μ ω φ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 4)),
      0 < β ∧ 0 < γ ∧ 0 < μ ∧ 0 < ω ∧ 0 < φ ∧
        (2 / 5 ≤ β ∧ β ≤ 4 / 5) ∧ (1 / 5 ≤ γ ∧ γ ≤ 33 / 100) ∧
        (1 / 10000 ≤ μ ∧ μ ≤ 1 / 1000) ∧ (1 / 10 ≤ ω ∧ ω ≤ 3 / 10) ∧
        x₀ ∈ epidemicSimplex ∧ IsAdmissibleInit x₀ ∧
        nsfdCoupledStep β γ μ ω φ x₀ ∈ epidemicSimplex ∧
        nsfdSequentialStep β γ μ ω φ x₀ ∉ epidemicSimplex ∧
        nsfdCoupledStep β γ μ ω φ x₀ ≠ nsfdSequentialStep β γ μ ω φ x₀ := by
  obtain ⟨β, γ, μ, ω, φ, x₀, hβ, hγ, hμ, hω, hφ,
      hβb, hγb, hμb, hωb, hx_sim, hx_adm, -, hnot⟩ :=
    exists_nsfdSequentialStep_deceased_neg
  have hc := nsfdCoupledStep_mem_epidemicSimplex hβ.le hγ.le hμ.le hω.le hφ.le hx_sim
  exact ⟨β, γ, μ, ω, φ, x₀, hβ, hγ, hμ, hω, hφ, hβb, hγb, hμb, hωb, hx_sim, hx_adm, hc, hnot,
    fun h ↦ hnot (h ▸ hc)⟩

/-- Discrete-time NSFD trajectory obtained by iterating `nsfdCoupledStep` from initial state
`x₀`. -/
noncomputable def nsfdTrajectory (β γ μ ω φ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 4)) (n : ℕ) : EuclideanSpace ℝ (Fin 4) :=
  (nsfdCoupledStep β γ μ ω φ)^[n] x₀

/-- Defining equality for `nsfdTrajectory`. -/
lemma nsfdTrajectory_def (β γ μ ω φ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 4)) (n : ℕ) :
    nsfdTrajectory β γ μ ω φ x₀ n = (nsfdCoupledStep β γ μ ω φ)^[n] x₀ := rfl

/-- Initial state `n = 0` of `nsfdTrajectory`. -/
@[simp, grind =]
lemma nsfdTrajectory_zero (β γ μ ω φ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 4)) :
    nsfdTrajectory β γ μ ω φ x₀ 0 = x₀ := rfl

/-- Step recurrence `n + 1` of `nsfdTrajectory`. -/
@[simp, grind =]
lemma nsfdTrajectory_succ (β γ μ ω φ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 4)) (n : ℕ) :
    nsfdTrajectory β γ μ ω φ x₀ (n + 1) =
      nsfdCoupledStep β γ μ ω φ (nsfdTrajectory β γ μ ω φ x₀ n) :=
  Function.iterate_succ_apply' (nsfdCoupledStep β γ μ ω φ) n x₀

/-- **Global simplex invariance of `nsfdTrajectory`**: for all
`0 \le \beta, \gamma, \mu, \omega, \varphi` and `x₀ \in epidemicSimplex`,
`nsfdTrajectory \beta \gamma \mu \omega \varphi x₀ n \in epidemicSimplex`
for every `n : \mathbb{N}`. -/
theorem nsfdTrajectory_mem_epidemicSimplex {β γ μ ω φ : ℝ} {x₀ : EuclideanSpace ℝ (Fin 4)}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hω : 0 ≤ ω) (hφ : 0 ≤ φ)
    (hx₀ : x₀ ∈ epidemicSimplex) (n : ℕ) :
    nsfdTrajectory β γ μ ω φ x₀ n ∈ epidemicSimplex := by
  induction n with
  | zero => simpa only [nsfdTrajectory_zero] using hx₀
  | succ n ih =>
      rw [nsfdTrajectory_succ]
      exact nsfdCoupledStep_mem_epidemicSimplex hβ hγ hμ hω hφ ih

/-- **Global `[0, 1]` bounds of `nsfdTrajectory`**: every coordinate of every iterate lies in
`[0, 1]`. -/
theorem nsfdTrajectory_coord_bounds {β γ μ ω φ : ℝ} {x₀ : EuclideanSpace ℝ (Fin 4)}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hω : 0 ≤ ω) (hφ : 0 ≤ φ)
    (hx₀ : x₀ ∈ epidemicSimplex) (n : ℕ) (j : Fin 4) :
    0 ≤ nsfdTrajectory β γ μ ω φ x₀ n j ∧ nsfdTrajectory β γ μ ω φ x₀ n j ≤ 1 :=
  have hmem := nsfdTrajectory_mem_epidemicSimplex hβ hγ hμ hω hφ hx₀ n
  ⟨hmem.1 j, ODE.coord_le_of_mem_massSimplex (epidemicSimplex_subset_massSimplex hmem) j⟩

/-- **Global discrete living-fraction lower bound**:
`(1 - x₀ 3) / (1 + \varphi \mu)^n \le 1 - nsfdTrajectory \beta \gamma \mu \omega \varphi x₀ n 3`
for all `n : \mathbb{N}`. -/
theorem nsfdTrajectory_one_sub_deceased_ge {β γ μ ω φ : ℝ} {x₀ : EuclideanSpace ℝ (Fin 4)}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hω : 0 ≤ ω) (hφ : 0 ≤ φ)
    (hx₀ : x₀ ∈ epidemicSimplex) (n : ℕ) :
    (1 - x₀ 3) / (1 + φ * μ) ^ n ≤ 1 - nsfdTrajectory β γ μ ω φ x₀ n 3 := by
  induction n with
  | zero => simp only [pow_zero, div_one, nsfdTrajectory_zero, le_refl]
  | succ n ih =>
      rw [nsfdTrajectory_succ, pow_succ, ← div_div]
      have hden_pos : 0 < 1 + φ * μ := by linarith [mul_nonneg hφ hμ]
      have hstep := nsfdCoupledStep_one_sub_deceased_ge hβ hγ hμ hω hφ
        (nsfdTrajectory_mem_epidemicSimplex hβ hγ hμ hω hφ hx₀ n)
      exact (div_le_div_of_nonneg_right ih hden_pos.le).trans hstep

/-- **Global monotonicity of deceased proportion along `nsfdTrajectory`**: `n \mapsto y_n 3`
is monotone nondecreasing. -/
theorem nsfdTrajectory_deceased_mono {β γ μ ω φ : ℝ} {x₀ : EuclideanSpace ℝ (Fin 4)}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hω : 0 ≤ ω) (hφ : 0 ≤ φ)
    (hx₀ : x₀ ∈ epidemicSimplex) :
    Monotone fun n ↦ nsfdTrajectory β γ μ ω φ x₀ n 3 :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [nsfdTrajectory_succ]
    exact nsfdCoupledStep_deceased_ge hβ hγ hμ hω hφ
      (nsfdTrajectory_mem_epidemicSimplex hβ hγ hμ hω hφ hx₀ n)

/-- **Global strict positivity of `nsfdTrajectory` from interior susceptible/infected seed**:
when `0 < \beta, \gamma, \mu, \varphi`, `0 \le \omega`, `x₀ \in epidemicSimplex`,
`0 < x₀ 0`, and `0 < x₀ 1`, `s_n, i_n > 0` for all `n \ge 0` and `r_n, d_n > 0` for `n \ge 1`. -/
theorem nsfdTrajectory_pos_of_pos_init {β γ μ ω φ : ℝ} {x₀ : EuclideanSpace ℝ (Fin 4)}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω) (hφ : 0 < φ)
    (hx₀ : x₀ ∈ epidemicSimplex) (hx0 : 0 < x₀ 0) (hx1 : 0 < x₀ 1) (n : ℕ) :
    0 < nsfdTrajectory β γ μ ω φ x₀ n 0 ∧
      0 < nsfdTrajectory β γ μ ω φ x₀ n 1 ∧
      (0 < n → 0 < nsfdTrajectory β γ μ ω φ x₀ n 2 ∧
        0 < nsfdTrajectory β γ μ ω φ x₀ n 3) := by
  have hsi : ∀ m : ℕ,
      0 < nsfdTrajectory β γ μ ω φ x₀ m 0 ∧ 0 < nsfdTrajectory β γ μ ω φ x₀ m 1 := by
    intro m
    induction m with
    | zero => exact ⟨hx0, hx1⟩
    | succ m ihm =>
        rw [nsfdTrajectory_succ]
        have hstep := nsfdCoupledStep_strict_pos hβ hγ hμ hω hφ
          (nsfdTrajectory_mem_epidemicSimplex hβ.le hγ.le hμ.le hω hφ.le hx₀ m) ihm.1 ihm.2
        exact ⟨hstep.1, hstep.2.1⟩
  refine ⟨(hsi n).1, (hsi n).2, fun hn ↦ ?_⟩
  rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨m, rfl⟩
  rw [nsfdTrajectory_succ]
  have hstep := nsfdCoupledStep_strict_pos hβ hγ hμ hω hφ
    (nsfdTrajectory_mem_epidemicSimplex hβ.le hγ.le hμ.le hω hφ.le hx₀ m) (hsi m).1 (hsi m).2
  exact ⟨hstep.2.2.1, hstep.2.2.2⟩

end CoupledScheme

/-! ## Section 6 Representative Epidemic Regimes -/

section NumericalExperiments

/-- Standard normalized epidemic initial condition `(9/10, 1/10, 0, 0)` representing an early
outbreak with `10%` infected seed (`i(0) = 10^{-1}`). -/
noncomputable def standardNormInit : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun j : Fin 4 ↦ match j with | 0 => 9 / 10 | 1 => 1 / 10 | _ => 0

/-- Defining equality for `standardNormInit`. -/
lemma standardNormInit_def :
    standardNormInit =
      WithLp.toLp 2 fun j : Fin 4 ↦ match j with | 0 => (9 / 10 : ℝ) | 1 => 1 / 10 | _ => 0 :=
  rfl

/-- Susceptible coordinate `0` of `standardNormInit`. -/
@[simp, grind =]
lemma standardNormInit_apply_zero : standardNormInit 0 = 9 / 10 := rfl

/-- Infected coordinate `1` of `standardNormInit`. -/
@[simp, grind =]
lemma standardNormInit_apply_one : standardNormInit 1 = 1 / 10 := rfl

/-- Recovered coordinate `2` of `standardNormInit`. -/
@[simp, grind =]
lemma standardNormInit_apply_two : standardNormInit 2 = 0 := rfl

/-- Deceased coordinate `3` of `standardNormInit`. -/
@[simp, grind =]
lemma standardNormInit_apply_three : standardNormInit 3 = 0 := rfl

/-- `standardNormInit` belongs to `epidemicSimplex`. -/
lemma standardNormInit_mem_epidemicSimplex : standardNormInit ∈ epidemicSimplex :=
  covid19NormalizedInit_mem_epidemicSimplex

/-- `standardNormInit` is an admissible initial state (`IsAdmissibleInit`). -/
lemma standardNormInit_isAdmissibleInit : IsAdmissibleInit standardNormInit := by
  rw [isAdmissibleInit_iff]
  norm_num [standardNormInit_apply_zero, standardNormInit_apply_one,
    standardNormInit_apply_two, standardNormInit_apply_three]

private lemma tab1_regime_witness {β γ μ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω) :
    (∃ x : ℝ → EuclideanSpace ℝ (Fin 4),
      x 0 = standardNormInit ∧
      (∀ t ∈ Ici (0 : ℝ),
        x t ∈ epidemicSimplex ∧
        HasDerivAt x (normalizedField β γ μ ω (x t)) t ∧
        Real.exp (-μ * t) ≤ 1 - x t 3 ∧
        (∀ j : Fin 4, 0 ≤ x t j ∧ x t j ≤ 1) ∧
        0 < x t 0 ∧ 0 < x t 1 ∧ (0 < t → 0 < x t 2 ∧ 0 < x t 3)) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 4), y 0 = standardNormInit →
        (∀ t ∈ Ici (0 : ℝ),
          y t ∈ normalizedDomain ∧
          HasDerivWithinAt y (normalizedField β γ μ ω (y t)) (Ici 0) t) →
        EqOn y x (Ici 0)) ∧
    (Monotone (fun n ↦ nsfdTrajectory β γ μ ω (1 / 10) standardNormInit n 3) ∧
      ∀ n : ℕ,
        nsfdTrajectory β γ μ ω (1 / 10) standardNormInit n ∈ epidemicSimplex ∧
        1 / (1 + (1 / 10) * μ) ^ n ≤ 1 - nsfdTrajectory β γ μ ω (1 / 10) standardNormInit n 3 ∧
        (∀ j : Fin 4, 0 ≤ nsfdTrajectory β γ μ ω (1 / 10) standardNormInit n j ∧
          nsfdTrajectory β γ μ ω (1 / 10) standardNormInit n j ≤ 1) ∧
        0 < nsfdTrajectory β γ μ ω (1 / 10) standardNormInit n 0 ∧
        0 < nsfdTrajectory β γ μ ω (1 / 10) standardNormInit n 1 ∧
        (0 < n → 0 < nsfdTrajectory β γ μ ω (1 / 10) standardNormInit n 2 ∧
          0 < nsfdTrajectory β γ μ ω (1 / 10) standardNormInit n 3)) := by
  obtain ⟨x, hx0, hsol, huniq⟩ :=
    existsUnique_global_normalized_sol hβ hγ hμ hω standardNormInit_mem_epidemicSimplex
  have hpos0 : 0 < standardNormInit 0 ∧ 0 < standardNormInit 1 := by
    norm_num [standardNormInit_apply_zero, standardNormInit_apply_one]
  have hcont : ∃ x : ℝ → EuclideanSpace ℝ (Fin 4),
      x 0 = standardNormInit ∧
      (∀ t ∈ Ici (0 : ℝ),
        x t ∈ epidemicSimplex ∧
        HasDerivAt x (normalizedField β γ μ ω (x t)) t ∧
        Real.exp (-μ * t) ≤ 1 - x t 3 ∧
        (∀ j : Fin 4, 0 ≤ x t j ∧ x t j ≤ 1) ∧
        0 < x t 0 ∧ 0 < x t 1 ∧ (0 < t → 0 < x t 2 ∧ 0 < x t 3)) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 4), y 0 = standardNormInit →
        (∀ t ∈ Ici (0 : ℝ),
          y t ∈ normalizedDomain ∧
          HasDerivWithinAt y (normalizedField β γ μ ω (y t)) (Ici 0) t) →
        EqOn y x (Ici 0) := by
    refine ⟨x, hx0, fun t ht ↦ ?_, huniq⟩
    rcases hsol t ht with ⟨hsim, hd, hexp, hbd, hpos⟩
    rw [standardNormInit_apply_three, sub_zero, one_mul] at hexp
    exact ⟨hsim, hd, hexp, hbd, hpos hpos0⟩
  have hφ_pos : 0 < (1 / 10 : ℝ) := by norm_num
  refine ⟨hcont,
    nsfdTrajectory_deceased_mono hβ.le hγ.le hμ.le hω hφ_pos.le
      standardNormInit_mem_epidemicSimplex,
    fun n ↦ ?_⟩
  have hge := nsfdTrajectory_one_sub_deceased_ge hβ.le hγ.le hμ.le hω hφ_pos.le
    standardNormInit_mem_epidemicSimplex n
  rw [standardNormInit_apply_three, sub_zero] at hge
  have hpos := nsfdTrajectory_pos_of_pos_init hβ hγ hμ hω hφ_pos
    standardNormInit_mem_epidemicSimplex hpos0.1 hpos0.2 n
  exact ⟨nsfdTrajectory_mem_epidemicSimplex hβ.le hγ.le hμ.le hω hφ_pos.le
      standardNormInit_mem_epidemicSimplex n,
    hge,
    nsfdTrajectory_coord_bounds hβ.le hγ.le hμ.le hω hφ_pos.le
      standardNormInit_mem_epidemicSimplex n,
    hpos.1, hpos.2.1, hpos.2.2⟩

/-- **COVID-19 parameter regime (`β = 0.5`, `γ = 0.08`, `μ = 0.01`, `ω = 0.005`)**:
the parameter tuple lies in the COVID-19 intervals `[0.3, 0.6]`, `[0.07, 0.1]`,
`[0.005, 0.01]`, `[0, 0.02]`, and both the continuous normalized ODE and the discrete NSFD
trajectory (`φ = phiExp 0 (1/10) = 0.1`) admit unique/invariant strictly positive
trajectories from `standardNormInit`. -/
theorem covid19_tab1_wellPosed_and_nsfd :
    ((3 / 10 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 6 / 10) ∧
    ((7 / 100 : ℝ) ≤ 2 / 25 ∧ (2 / 25 : ℝ) ≤ 1 / 10) ∧
    ((1 / 200 : ℝ) ≤ 1 / 100 ∧ (1 / 100 : ℝ) ≤ 1 / 100) ∧
    ((0 : ℝ) ≤ 1 / 200 ∧ (1 / 200 : ℝ) ≤ 1 / 50) ∧
    (∃ x : ℝ → EuclideanSpace ℝ (Fin 4),
      x 0 = standardNormInit ∧
      (∀ t ∈ Ici (0 : ℝ),
        x t ∈ epidemicSimplex ∧
        HasDerivAt x (normalizedField (1 / 2) (2 / 25) (1 / 100) (1 / 200) (x t)) t ∧
        Real.exp (-(1 / 100) * t) ≤ 1 - x t 3 ∧
        (∀ j : Fin 4, 0 ≤ x t j ∧ x t j ≤ 1) ∧
        0 < x t 0 ∧ 0 < x t 1 ∧ (0 < t → 0 < x t 2 ∧ 0 < x t 3)) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 4), y 0 = standardNormInit →
        (∀ t ∈ Ici (0 : ℝ),
          y t ∈ normalizedDomain ∧
          HasDerivWithinAt y
            (normalizedField (1 / 2) (2 / 25) (1 / 100) (1 / 200) (y t)) (Ici 0) t) →
        EqOn y x (Ici 0)) ∧
    (Monotone (fun n ↦
        nsfdTrajectory (1 / 2) (2 / 25) (1 / 100) (1 / 200) (1 / 10) standardNormInit n 3) ∧
      ∀ n : ℕ,
        nsfdTrajectory (1 / 2) (2 / 25) (1 / 100) (1 / 200) (1 / 10) standardNormInit n ∈
          epidemicSimplex ∧
        1 / (1 + (1 / 10) * (1 / 100)) ^ n ≤
          1 - nsfdTrajectory (1 / 2) (2 / 25) (1 / 100) (1 / 200) (1 / 10)
            standardNormInit n 3 ∧
        (∀ j : Fin 4,
          0 ≤ nsfdTrajectory (1 / 2) (2 / 25) (1 / 100) (1 / 200) (1 / 10)
            standardNormInit n j ∧
          nsfdTrajectory (1 / 2) (2 / 25) (1 / 100) (1 / 200) (1 / 10)
            standardNormInit n j ≤ 1) ∧
        0 < nsfdTrajectory (1 / 2) (2 / 25) (1 / 100) (1 / 200) (1 / 10)
          standardNormInit n 0 ∧
        0 < nsfdTrajectory (1 / 2) (2 / 25) (1 / 100) (1 / 200) (1 / 10)
          standardNormInit n 1 ∧
        (0 < n →
          0 < nsfdTrajectory (1 / 2) (2 / 25) (1 / 100) (1 / 200) (1 / 10)
            standardNormInit n 2 ∧
          0 < nsfdTrajectory (1 / 2) (2 / 25) (1 / 100) (1 / 200) (1 / 10)
            standardNormInit n 3)) :=
  let h := tab1_regime_witness (β := 1 / 2) (γ := 2 / 25) (μ := 1 / 100) (ω := 1 / 200)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, h.1, h.2⟩

/-- **Seasonal Influenza parameter regime (`β = 0.4`, `γ = 0.2`, `μ = 0.001`, `ω = 0.15`)**:
the parameter tuple lies in the seasonal influenza intervals `[0.4, 0.8]`, `[0.2, 0.33]`,
`[0.0001, 0.001]`, `[0.1, 0.3]`, and both the continuous normalized ODE and the discrete NSFD
trajectory (`φ = phiExp 0 (1/10) = 0.1`) admit unique/invariant strictly positive
trajectories from `standardNormInit`. -/
theorem seasonalInfluenza_tab1_wellPosed_and_nsfd :
    ((2 / 5 : ℝ) ≤ 2 / 5 ∧ (2 / 5 : ℝ) ≤ 4 / 5) ∧
    ((1 / 5 : ℝ) ≤ 1 / 5 ∧ (1 / 5 : ℝ) ≤ 33 / 100) ∧
    ((1 / 10000 : ℝ) ≤ 1 / 1000 ∧ (1 / 1000 : ℝ) ≤ 1 / 1000) ∧
    ((1 / 10 : ℝ) ≤ 3 / 20 ∧ (3 / 20 : ℝ) ≤ 3 / 10) ∧
    (∃ x : ℝ → EuclideanSpace ℝ (Fin 4),
      x 0 = standardNormInit ∧
      (∀ t ∈ Ici (0 : ℝ),
        x t ∈ epidemicSimplex ∧
        HasDerivAt x (normalizedField (2 / 5) (1 / 5) (1 / 1000) (3 / 20) (x t)) t ∧
        Real.exp (-(1 / 1000) * t) ≤ 1 - x t 3 ∧
        (∀ j : Fin 4, 0 ≤ x t j ∧ x t j ≤ 1) ∧
        0 < x t 0 ∧ 0 < x t 1 ∧ (0 < t → 0 < x t 2 ∧ 0 < x t 3)) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 4), y 0 = standardNormInit →
        (∀ t ∈ Ici (0 : ℝ),
          y t ∈ normalizedDomain ∧
          HasDerivWithinAt y
            (normalizedField (2 / 5) (1 / 5) (1 / 1000) (3 / 20) (y t)) (Ici 0) t) →
        EqOn y x (Ici 0)) ∧
    (Monotone (fun n ↦
        nsfdTrajectory (2 / 5) (1 / 5) (1 / 1000) (3 / 20) (1 / 10) standardNormInit n 3) ∧
      ∀ n : ℕ,
        nsfdTrajectory (2 / 5) (1 / 5) (1 / 1000) (3 / 20) (1 / 10) standardNormInit n ∈
          epidemicSimplex ∧
        1 / (1 + (1 / 10) * (1 / 1000)) ^ n ≤
          1 - nsfdTrajectory (2 / 5) (1 / 5) (1 / 1000) (3 / 20) (1 / 10)
            standardNormInit n 3 ∧
        (∀ j : Fin 4,
          0 ≤ nsfdTrajectory (2 / 5) (1 / 5) (1 / 1000) (3 / 20) (1 / 10)
            standardNormInit n j ∧
          nsfdTrajectory (2 / 5) (1 / 5) (1 / 1000) (3 / 20) (1 / 10)
            standardNormInit n j ≤ 1) ∧
        0 < nsfdTrajectory (2 / 5) (1 / 5) (1 / 1000) (3 / 20) (1 / 10)
          standardNormInit n 0 ∧
        0 < nsfdTrajectory (2 / 5) (1 / 5) (1 / 1000) (3 / 20) (1 / 10)
          standardNormInit n 1 ∧
        (0 < n →
          0 < nsfdTrajectory (2 / 5) (1 / 5) (1 / 1000) (3 / 20) (1 / 10)
            standardNormInit n 2 ∧
          0 < nsfdTrajectory (2 / 5) (1 / 5) (1 / 1000) (3 / 20) (1 / 10)
            standardNormInit n 3)) :=
  let h := tab1_regime_witness (β := 2 / 5) (γ := 1 / 5) (μ := 1 / 1000) (ω := 3 / 20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, h.1, h.2⟩

/-- **Ebola parameter regime (`β = 0.25`, `γ = 0.1`, `μ = 0.35`, `ω = 0`)**:
the parameter tuple lies in the Ebola parameter intervals `[0.18, 0.25]`, `[0.086, 0.1]`,
`[0.35, 0.5]`, `ω = 0`, and both the continuous normalized ODE and the discrete NSFD
trajectory (`φ = phiExp 0 (1/10) = 0.1`) admit unique/invariant strictly positive
trajectories from `standardNormInit`. -/
theorem ebola_tab1_wellPosed_and_nsfd :
    ((9 / 50 : ℝ) ≤ 1 / 4 ∧ (1 / 4 : ℝ) ≤ 1 / 4) ∧
    ((43 / 500 : ℝ) ≤ 1 / 10 ∧ (1 / 10 : ℝ) ≤ 1 / 10) ∧
    ((7 / 20 : ℝ) ≤ 7 / 20 ∧ (7 / 20 : ℝ) ≤ 1 / 2) ∧
    (0 : ℝ) = 0 ∧
    (∃ x : ℝ → EuclideanSpace ℝ (Fin 4),
      x 0 = standardNormInit ∧
      (∀ t ∈ Ici (0 : ℝ),
        x t ∈ epidemicSimplex ∧
        HasDerivAt x (normalizedField (1 / 4) (1 / 10) (7 / 20) 0 (x t)) t ∧
        Real.exp (-(7 / 20) * t) ≤ 1 - x t 3 ∧
        (∀ j : Fin 4, 0 ≤ x t j ∧ x t j ≤ 1) ∧
        0 < x t 0 ∧ 0 < x t 1 ∧ (0 < t → 0 < x t 2 ∧ 0 < x t 3)) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 4), y 0 = standardNormInit →
        (∀ t ∈ Ici (0 : ℝ),
          y t ∈ normalizedDomain ∧
          HasDerivWithinAt y
            (normalizedField (1 / 4) (1 / 10) (7 / 20) 0 (y t)) (Ici 0) t) →
        EqOn y x (Ici 0)) ∧
    (Monotone (fun n ↦
        nsfdTrajectory (1 / 4) (1 / 10) (7 / 20) 0 (1 / 10) standardNormInit n 3) ∧
      ∀ n : ℕ,
        nsfdTrajectory (1 / 4) (1 / 10) (7 / 20) 0 (1 / 10) standardNormInit n ∈
          epidemicSimplex ∧
        1 / (1 + (1 / 10) * (7 / 20)) ^ n ≤
          1 - nsfdTrajectory (1 / 4) (1 / 10) (7 / 20) 0 (1 / 10) standardNormInit n 3 ∧
        (∀ j : Fin 4,
          0 ≤ nsfdTrajectory (1 / 4) (1 / 10) (7 / 20) 0 (1 / 10) standardNormInit n j ∧
          nsfdTrajectory (1 / 4) (1 / 10) (7 / 20) 0 (1 / 10) standardNormInit n j ≤ 1) ∧
        0 < nsfdTrajectory (1 / 4) (1 / 10) (7 / 20) 0 (1 / 10) standardNormInit n 0 ∧
        0 < nsfdTrajectory (1 / 4) (1 / 10) (7 / 20) 0 (1 / 10) standardNormInit n 1 ∧
        (0 < n →
          0 < nsfdTrajectory (1 / 4) (1 / 10) (7 / 20) 0 (1 / 10) standardNormInit n 2 ∧
          0 < nsfdTrajectory (1 / 4) (1 / 10) (7 / 20) 0 (1 / 10) standardNormInit n 3)) :=
  let h := tab1_regime_witness (β := 1 / 4) (γ := 1 / 10) (μ := 7 / 20) (ω := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  ⟨by norm_num, by norm_num, by norm_num, rfl, h.1, h.2⟩

/-- **Measles parameter regime (`β = 1.5`, `γ = 0.12`, `μ = 0.001`, `ω = 0`)**:
the parameter tuple lies in the measles intervals `[1.5, 3.5]`, `[0.1, 0.14]`,
`[0.0001, 0.002]`, `ω = 0`, and both the continuous normalized ODE and the discrete NSFD
trajectory (`φ = phiExp 0 (1/10) = 0.1`) admit unique/invariant strictly positive
trajectories from `standardNormInit`. -/
theorem measles_tab1_wellPosed_and_nsfd :
    ((3 / 2 : ℝ) ≤ 3 / 2 ∧ (3 / 2 : ℝ) ≤ 7 / 2) ∧
    ((1 / 10 : ℝ) ≤ 3 / 25 ∧ (3 / 25 : ℝ) ≤ 7 / 50) ∧
    ((1 / 10000 : ℝ) ≤ 1 / 1000 ∧ (1 / 1000 : ℝ) ≤ 1 / 500) ∧
    (0 : ℝ) = 0 ∧
    (∃ x : ℝ → EuclideanSpace ℝ (Fin 4),
      x 0 = standardNormInit ∧
      (∀ t ∈ Ici (0 : ℝ),
        x t ∈ epidemicSimplex ∧
        HasDerivAt x (normalizedField (3 / 2) (3 / 25) (1 / 1000) 0 (x t)) t ∧
        Real.exp (-(1 / 1000) * t) ≤ 1 - x t 3 ∧
        (∀ j : Fin 4, 0 ≤ x t j ∧ x t j ≤ 1) ∧
        0 < x t 0 ∧ 0 < x t 1 ∧ (0 < t → 0 < x t 2 ∧ 0 < x t 3)) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 4), y 0 = standardNormInit →
        (∀ t ∈ Ici (0 : ℝ),
          y t ∈ normalizedDomain ∧
          HasDerivWithinAt y
            (normalizedField (3 / 2) (3 / 25) (1 / 1000) 0 (y t)) (Ici 0) t) →
        EqOn y x (Ici 0)) ∧
    (Monotone (fun n ↦
        nsfdTrajectory (3 / 2) (3 / 25) (1 / 1000) 0 (1 / 10) standardNormInit n 3) ∧
      ∀ n : ℕ,
        nsfdTrajectory (3 / 2) (3 / 25) (1 / 1000) 0 (1 / 10) standardNormInit n ∈
          epidemicSimplex ∧
        1 / (1 + (1 / 10) * (1 / 1000)) ^ n ≤
          1 - nsfdTrajectory (3 / 2) (3 / 25) (1 / 1000) 0 (1 / 10) standardNormInit n 3 ∧
        (∀ j : Fin 4,
          0 ≤ nsfdTrajectory (3 / 2) (3 / 25) (1 / 1000) 0 (1 / 10) standardNormInit n j ∧
          nsfdTrajectory (3 / 2) (3 / 25) (1 / 1000) 0 (1 / 10) standardNormInit n j ≤ 1) ∧
        0 < nsfdTrajectory (3 / 2) (3 / 25) (1 / 1000) 0 (1 / 10) standardNormInit n 0 ∧
        0 < nsfdTrajectory (3 / 2) (3 / 25) (1 / 1000) 0 (1 / 10) standardNormInit n 1 ∧
        (0 < n →
          0 < nsfdTrajectory (3 / 2) (3 / 25) (1 / 1000) 0 (1 / 10) standardNormInit n 2 ∧
          0 < nsfdTrajectory (3 / 2) (3 / 25) (1 / 1000) 0 (1 / 10) standardNormInit n 3)) :=
  let h := tab1_regime_witness (β := 3 / 2) (γ := 3 / 25) (μ := 1 / 1000) (ω := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  ⟨by norm_num, by norm_num, by norm_num, rfl, h.1, h.2⟩

end NumericalExperiments

end Papers.arxiv_2508_16766
