module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihan Wang, Vladimir Shikhman, "Ramsey
   model of optimal growth with Allee effect", arXiv:2509.14876v1,
   https://arxiv.org/abs/2509.14876v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14876.Model
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Allee Population Dynamics: Barrier Identities, Asymptotic Regimes, and Bounds

Analysis of the autonomous Allee population subsystem
`L'(t) = L(t) * alleeGrowthRate A (L(t))` on `[t₀, ∞)` (`arXiv:2509.14876v1`, Section 2):

1. **Linear integrating-factor barrier identities and sign invariance**:
   Exact exponential representations for `L(t) - A.N` and `L(t) - A.M` via integrating factors
   (`alleePopulation_sub_N_eq`, `alleePopulation_sub_M_eq`), yielding forward invariance of the
   thresholds `A.N` and `A.M` (`<`, `>`, `=`).
2. **Asymptotic equilibria of bounded monotone and antitone ODE trajectories**:
   Any bounded monotone or antitone solution `L` on `[t₀, ∞)` converges to an equilibrium
   `L_inf` satisfying `L_inf * alleeGrowthRate A L_inf = 0`, hence `L_inf ∈ {0, A.N, A.M}`
   (`mul_alleeGrowthRate_eq_zero_of_tendsto`, `tendsto_root_of_monotoneOn_bddAbove`,
   `tendsto_root_of_antitoneOn_bddBelow`).
3. **Five asymptotic regimes of the Allee population growth rate**:
   Complete characterization of sign, monotonicity, derivative sign, midpoint crossing, and
   long-run limit of `t ↦ alleeGrowthRate A (L(t))` across all initial regimes
   (`alleeGrowthRate_of_lt_N`, `alleeGrowthRate_of_N_lt_le_midpoint`,
   `alleeGrowthRate_of_midpoint_lt_lt_M`, `alleeGrowthRate_of_M_lt`,
   `alleeGrowthRate_of_eq_N_or_eq_M`).
4. **Sharp regime bounds and uniform growth-rate bound**:
   Explicit sharp bounds on `|alleeGrowthRate A (L(t))|` in each regime and uniform boundedness
   `|alleeGrowthRate A (L(t))| ≤ η` for all `t ≥ t₀` (`alleeGrowthRate_abs_le`,
   `alleeGrowthRate_abs_bounded`).

## Main declarations

- `Papers.arxiv_2509_14876.alleePopulation_sub_N_eq`,
  `Papers.arxiv_2509_14876.alleePopulation_sub_M_eq`,
  `Papers.arxiv_2509_14876.alleePopulation_lt_N_of_lt`,
  `Papers.arxiv_2509_14876.alleePopulation_gt_N_of_gt`,
  `Papers.arxiv_2509_14876.alleePopulation_lt_M_of_lt`,
  `Papers.arxiv_2509_14876.alleePopulation_gt_M_of_gt`,
  `Papers.arxiv_2509_14876.alleePopulation_eq_N_of_eq`,
  `Papers.arxiv_2509_14876.alleePopulation_eq_M_of_eq`.
- `Papers.arxiv_2509_14876.mul_alleeGrowthRate_eq_zero_of_tendsto`,
  `Papers.arxiv_2509_14876.eq_zero_or_eq_N_or_eq_M_of_mul_alleeGrowthRate_eq_zero`,
  `Papers.arxiv_2509_14876.tendsto_root_of_monotoneOn_bddAbove`,
  `Papers.arxiv_2509_14876.tendsto_root_of_antitoneOn_bddBelow`.
- `Papers.arxiv_2509_14876.alleeGrowthRate_of_lt_N`,
  `Papers.arxiv_2509_14876.alleeGrowthRate_of_N_lt_le_midpoint`,
  `Papers.arxiv_2509_14876.alleeGrowthRate_of_midpoint_lt_lt_M`,
  `Papers.arxiv_2509_14876.alleeGrowthRate_of_M_lt`,
  `Papers.arxiv_2509_14876.alleeGrowthRate_of_eq_N_or_eq_M`.
- `Papers.arxiv_2509_14876.alleeGrowthRate_abs_le`,
  `Papers.arxiv_2509_14876.alleeGrowthRate_abs_bounded`.

## Source correspondence

* `AIMS_template.tex`: Section 2,
  Remark 1, and eq..
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped intervalIntegral Topology

namespace Papers.arxiv_2509_14876

/-! ## Integrating-Factor Barrier Identities and Threshold Invariance -/

private theorem sub_const_eq_mul_exp_integral {a b c : ℝ} (hab : a ≤ b)
    {L g : ℝ → ℝ} (hLc : ContinuousOn L (Icc a b)) (hgc : ContinuousOn g (Icc a b))
    (hd : ∀ s ∈ Ioo a b, HasDerivAt L (g s * (L s - c)) s) :
    L b - c = (L a - c) * Real.exp (∫ s in a..b, g s) := by
  let u : ℝ → ℝ := fun s ↦ L s - c
  have huc : ContinuousOn u (Icc a b) := hLc.sub continuousOn_const
  have hgc_ioo : ContinuousOn g (Ioo a b) := hgc.mono Ioo_subset_Icc_self
  have hgInt : IntervalIntegrable g volume a b := hgc.intervalIntegrable_of_Icc hab
  have hud : ∀ s ∈ Ioo a b, HasDerivAt u (g s * u s) s := fun s hs ↦ (hd s hs).sub_const c
  have hle : u b ≤ u a * Real.exp (∫ s in a..b, g s) :=
    TauCeti.le_mul_exp_integral_of_deriv_le_mul hab huc hgc_ioo hgInt hud (fun _ _ ↦ le_rfl)
  have hge : u a * Real.exp (∫ s in a..b, g s) ≤ u b := by
    have hraw := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg hab (q := fun s ↦ -g s)
      huc hgc_ioo.neg hgInt.neg hud
      (fun s _ ↦ show (0 : ℝ) ≤ g s * u s + -g s * u s by ring_nf; exact le_rfl)
    simpa only [intervalIntegral.integral_neg, neg_neg] using hraw
  exact le_antisymm hle hge

/-- Linear integrating-factor representation for `L(t) - A.N` along an Allee population
trajectory on `[t₀, t]`. -/
theorem alleePopulation_sub_N_eq {A : AlleeParams} {L : ℝ → ℝ} {t₀ t : ℝ}
    (hL : IsAlleePopulationOn A L t₀) (ht : t₀ ≤ t) :
    L t - A.N =
      (L t₀ - A.N) * Real.exp (∫ s in t₀..t, -(A.r / (A.M * A.N)) * L s * (L s - A.M)) := by
  obtain ⟨hcont, hderiv, _⟩ := (isAlleePopulationOn_iff A L t₀).mp hL
  have hLc : ContinuousOn L (Icc t₀ t) := hcont.mono (fun _ hx ↦ hx.1)
  have hgc : ContinuousOn (fun s ↦ -(A.r / (A.M * A.N)) * L s * (L s - A.M)) (Icc t₀ t) :=
    (continuousOn_const.mul hLc).mul (hLc.sub continuousOn_const)
  refine sub_const_eq_mul_exp_integral ht hLc hgc fun s hs ↦ ?_
  refine (hderiv s hs.1).congr_deriv ?_
  rw [alleeGrowthRate_eq_neg_mul]
  ring

/-- Linear integrating-factor representation for `L(t) - A.M` along an Allee population
trajectory on `[t₀, t]`. -/
theorem alleePopulation_sub_M_eq {A : AlleeParams} {L : ℝ → ℝ} {t₀ t : ℝ}
    (hL : IsAlleePopulationOn A L t₀) (ht : t₀ ≤ t) :
    L t - A.M =
      (L t₀ - A.M) * Real.exp (∫ s in t₀..t, -(A.r / (A.M * A.N)) * L s * (L s - A.N)) := by
  obtain ⟨hcont, hderiv, _⟩ := (isAlleePopulationOn_iff A L t₀).mp hL
  have hLc : ContinuousOn L (Icc t₀ t) := hcont.mono (fun _ hx ↦ hx.1)
  have hgc : ContinuousOn (fun s ↦ -(A.r / (A.M * A.N)) * L s * (L s - A.N)) (Icc t₀ t) :=
    (continuousOn_const.mul hLc).mul (hLc.sub continuousOn_const)
  refine sub_const_eq_mul_exp_integral ht hLc hgc fun s hs ↦ ?_
  refine (hderiv s hs.1).congr_deriv ?_
  rw [alleeGrowthRate_eq_neg_mul]
  ring

/-- Positivity of an Allee population trajectory `L(t) > 0` for all `t ≥ t₀`. -/
theorem alleePopulation_pos {A : AlleeParams} {L : ℝ → ℝ} {t₀ : ℝ}
    (hL : IsAlleePopulationOn A L t₀) : ∀ t ≥ t₀, 0 < L t :=
  ((isAlleePopulationOn_iff A L t₀).mp hL).2.2

/-- Forward invariance of the sub-threshold region `L(t) < A.N` for `t ≥ t₀`. -/
theorem alleePopulation_lt_N_of_lt {A : AlleeParams} {L : ℝ → ℝ} {t₀ : ℝ}
    (hL : IsAlleePopulationOn A L t₀) (h0 : L t₀ < A.N) : ∀ t ≥ t₀, L t < A.N := by
  intro t ht
  have h := alleePopulation_sub_N_eq hL ht
  have hexp := Real.exp_pos (∫ s in t₀..t, -(A.r / (A.M * A.N)) * L s * (L s - A.M))
  nlinarith

/-- Forward invariance of `A.N < L(t)` for `t ≥ t₀`. -/
theorem alleePopulation_gt_N_of_gt {A : AlleeParams} {L : ℝ → ℝ} {t₀ : ℝ}
    (hL : IsAlleePopulationOn A L t₀) (h0 : A.N < L t₀) : ∀ t ≥ t₀, A.N < L t := by
  intro t ht
  have h := alleePopulation_sub_N_eq hL ht
  have hexp := Real.exp_pos (∫ s in t₀..t, -(A.r / (A.M * A.N)) * L s * (L s - A.M))
  nlinarith

/-- Forward invariance of `L(t) < A.M` for `t ≥ t₀`. -/
theorem alleePopulation_lt_M_of_lt {A : AlleeParams} {L : ℝ → ℝ} {t₀ : ℝ}
    (hL : IsAlleePopulationOn A L t₀) (h0 : L t₀ < A.M) : ∀ t ≥ t₀, L t < A.M := by
  intro t ht
  have h := alleePopulation_sub_M_eq hL ht
  have hexp := Real.exp_pos (∫ s in t₀..t, -(A.r / (A.M * A.N)) * L s * (L s - A.N))
  nlinarith

/-- Forward invariance of the super-carrying-capacity region `A.M < L(t)` for `t ≥ t₀`. -/
theorem alleePopulation_gt_M_of_gt {A : AlleeParams} {L : ℝ → ℝ} {t₀ : ℝ}
    (hL : IsAlleePopulationOn A L t₀) (h0 : A.M < L t₀) : ∀ t ≥ t₀, A.M < L t := by
  intro t ht
  have h := alleePopulation_sub_M_eq hL ht
  have hexp := Real.exp_pos (∫ s in t₀..t, -(A.r / (A.M * A.N)) * L s * (L s - A.N))
  nlinarith

/-- Forward invariance of the equilibrium `L(t) = A.N` for `t ≥ t₀`. -/
theorem alleePopulation_eq_N_of_eq {A : AlleeParams} {L : ℝ → ℝ} {t₀ : ℝ}
    (hL : IsAlleePopulationOn A L t₀) (h0 : L t₀ = A.N) : ∀ t ≥ t₀, L t = A.N := by
  intro t ht
  have h := alleePopulation_sub_N_eq hL ht
  rw [h0, sub_self, zero_mul, sub_eq_zero] at h
  exact h

/-- Forward invariance of the equilibrium `L(t) = A.M` for `t ≥ t₀`. -/
theorem alleePopulation_eq_M_of_eq {A : AlleeParams} {L : ℝ → ℝ} {t₀ : ℝ}
    (hL : IsAlleePopulationOn A L t₀) (h0 : L t₀ = A.M) : ∀ t ≥ t₀, L t = A.M := by
  intro t ht
  have h := alleePopulation_sub_M_eq hL ht
  rw [h0, sub_self, zero_mul, sub_eq_zero] at h
  exact h

/-! ## Asymptotic Equilibria of Bounded Monotone and Antitone Trajectories -/

private theorem tendsto_of_monotoneOn_bddAbove {L : ℝ → ℝ} {t₀ : ℝ}
    (hmono : MonotoneOn L (Ici t₀)) (hbdd : BddAbove (L '' Ici t₀)) :
    ∃ L_inf : ℝ, Tendsto L atTop (𝓝 L_inf) := by
  let Ltilde : ℝ → ℝ := fun t ↦ L (max t t₀)
  have hLtilde_mono : Monotone Ltilde := fun a b hab ↦
    hmono (le_max_right a t₀) (le_max_right b t₀) (max_le_max hab le_rfl)
  have hLtilde_bdd : BddAbove (range Ltilde) := by
    rcases hbdd with ⟨M, hM⟩
    exact ⟨M, fun y ⟨t, ht⟩ ↦ ht ▸ hM ⟨max t t₀, le_max_right t t₀, rfl⟩⟩
  refine ⟨⨆ t, Ltilde t, (tendsto_atTop_ciSup hLtilde_mono hLtilde_bdd).congr' ?_⟩
  filter_upwards [eventually_ge_atTop t₀] with t ht
  simp [Ltilde, max_eq_left ht]

private theorem tendsto_of_antitoneOn_bddBelow {L : ℝ → ℝ} {t₀ : ℝ}
    (hanti : AntitoneOn L (Ici t₀)) (hbdd : BddBelow (L '' Ici t₀)) :
    ∃ L_inf : ℝ, Tendsto L atTop (𝓝 L_inf) := by
  have hmono : MonotoneOn (fun t ↦ -L t) (Ici t₀) :=
    fun a ha b hb hab ↦ neg_le_neg (hanti ha hb hab)
  have hbdd' : BddAbove ((fun t ↦ -L t) '' Ici t₀) := by
    rcases hbdd with ⟨m, hm⟩
    exact ⟨-m, fun y ⟨t, ht, hty⟩ ↦ hty ▸ neg_le_neg (hm ⟨t, ht, rfl⟩)⟩
  obtain ⟨M, hM⟩ := tendsto_of_monotoneOn_bddAbove hmono hbdd'
  refine ⟨-M, ?_⟩
  simpa using hM.neg

/-- Any converging Allee population trajectory `L(t) → L_inf` as `t → ∞` approaches an
equilibrium satisfying `L_inf * alleeGrowthRate A L_inf = 0`. -/
theorem mul_alleeGrowthRate_eq_zero_of_tendsto {A : AlleeParams} {L : ℝ → ℝ} {t₀ L_inf : ℝ}
    (hL : IsAlleePopulationOn A L t₀) (hlim : Tendsto L atTop (𝓝 L_inf)) :
    L_inf * alleeGrowthRate A L_inf = 0 := by
  obtain ⟨hcont, hderiv, _⟩ := (isAlleePopulationOn_iff A L t₀).mp hL
  let φ : ℝ → ℝ := fun x ↦ x * alleeGrowthRate A x
  have hφ_cont : Continuous φ := by
    have heq : φ = fun x ↦ -(A.r / (A.M * A.N)) * x * (x - A.N) * (x - A.M) := by
      ext x
      simp only [φ]
      rw [alleeGrowthRate_eq_neg_mul]
      ring
    rw [heq]
    fun_prop
  have hφ_lim : Tendsto (fun t ↦ φ (L t)) atTop (𝓝 (φ L_inf)) :=
    (hφ_cont.tendsto L_inf).comp hlim
  let a : ℕ → ℝ := fun n ↦ max t₀ 0 + (n : ℝ) + 1
  have ha_gt : ∀ n : ℕ, t₀ < a n := fun n ↦ by
    have h1 : t₀ ≤ max t₀ 0 := le_max_left t₀ 0
    have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hmvt : ∀ n : ℕ, ∃ c ∈ Ioo (a n) (a n + 1), L (a n + 1) - L (a n) = φ (L c) := by
    intro n
    have hIcc : ContinuousOn L (Icc (a n) (a n + 1)) :=
      hcont.mono fun x hx ↦ (ha_gt n).le.trans hx.1
    have hIoo : DifferentiableOn ℝ L (Ioo (a n) (a n + 1)) := fun x hx ↦
      (hderiv x ((ha_gt n).trans hx.1)).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope L (lt_add_one (a n)) hIcc hIoo
    refine ⟨c, hc, ?_⟩
    have hd := (hderiv c ((ha_gt n).trans hc.1)).deriv
    have hsub : (a n + 1) - a n = 1 := by ring
    rw [hsub, div_one, hd] at hslope
    exact hslope.symm
  choose c hc_mem hc_eq using hmvt
  have ha_top : Tendsto a atTop atTop :=
    (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
  have ha1_top : Tendsto (fun n : ℕ ↦ a n + 1) atTop atTop :=
    ha_top.atTop_add tendsto_const_nhds
  have hc_top : Tendsto c atTop atTop := tendsto_atTop_mono (fun n ↦ (hc_mem n).1.le) ha_top
  have hdiff_lim : Tendsto (fun n : ℕ ↦ L (a n + 1) - L (a n)) atTop (𝓝 (L_inf - L_inf)) :=
    (hlim.comp ha1_top).sub (hlim.comp ha_top)
  rw [sub_self] at hdiff_lim
  have hrhs_lim : Tendsto (fun n : ℕ ↦ φ (L (c n))) atTop (𝓝 (φ L_inf)) :=
    hφ_lim.comp hc_top
  have hcongr : (fun n : ℕ ↦ L (a n + 1) - L (a n)) = fun n : ℕ ↦ φ (L (c n)) :=
    funext hc_eq
  rw [hcongr] at hdiff_lim
  exact tendsto_nhds_unique hrhs_lim hdiff_lim

/-- Any equilibrium `L_inf` solving `L_inf * alleeGrowthRate A L_inf = 0` belongs to
`{0, A.N, A.M}`. -/
theorem eq_zero_or_eq_N_or_eq_M_of_mul_alleeGrowthRate_eq_zero {A : AlleeParams} {L_inf : ℝ}
    (h : L_inf * alleeGrowthRate A L_inf = 0) :
    L_inf = 0 ∨ L_inf = A.N ∨ L_inf = A.M := by
  rw [alleeGrowthRate_eq_neg_mul] at h
  have hM : 0 < A.M := A.N_pos.trans A.N_lt_M
  have hc : -(A.r / (A.M * A.N)) ≠ 0 :=
    neg_ne_zero.mpr (div_pos A.r_pos (mul_pos hM A.N_pos)).ne'
  have hfac : -(A.r / (A.M * A.N)) * (L_inf * ((L_inf - A.N) * (L_inf - A.M))) = 0 := by
    calc
      -(A.r / (A.M * A.N)) * (L_inf * ((L_inf - A.N) * (L_inf - A.M)))
        = L_inf * (-(A.r / (A.M * A.N)) * (L_inf - A.N) * (L_inf - A.M)) := by ring
      _ = 0 := h
  rcases mul_eq_zero.mp hfac with h0 | hprod
  · exact absurd h0 hc
  · rcases mul_eq_zero.mp hprod with rfl | hNM
    · exact Or.inl rfl
    · rcases mul_eq_zero.mp hNM with hN | hM_eq
      · exact Or.inr (Or.inl (sub_eq_zero.mp hN))
      · exact Or.inr (Or.inr (sub_eq_zero.mp hM_eq))

/-- Any bounded monotone Allee population trajectory on `[t₀, ∞)` converges to an equilibrium
`L_inf ∈ {0, A.N, A.M}`. -/
theorem tendsto_root_of_monotoneOn_bddAbove {A : AlleeParams} {L : ℝ → ℝ} {t₀ : ℝ}
    (hL : IsAlleePopulationOn A L t₀) (hmono : MonotoneOn L (Ici t₀))
    (hbdd : BddAbove (L '' Ici t₀)) :
    ∃ L_inf : ℝ, Tendsto L atTop (𝓝 L_inf) ∧
      L_inf * alleeGrowthRate A L_inf = 0 ∧ (L_inf = 0 ∨ L_inf = A.N ∨ L_inf = A.M) := by
  obtain ⟨L_inf, hlim⟩ := tendsto_of_monotoneOn_bddAbove hmono hbdd
  have hmul := mul_alleeGrowthRate_eq_zero_of_tendsto hL hlim
  exact ⟨L_inf, hlim, hmul, eq_zero_or_eq_N_or_eq_M_of_mul_alleeGrowthRate_eq_zero hmul⟩

/-- Any bounded antitone Allee population trajectory on `[t₀, ∞)` converges to an equilibrium
`L_inf ∈ {0, A.N, A.M}`. -/
theorem tendsto_root_of_antitoneOn_bddBelow {A : AlleeParams} {L : ℝ → ℝ} {t₀ : ℝ}
    (hL : IsAlleePopulationOn A L t₀) (hanti : AntitoneOn L (Ici t₀))
    (hbdd : BddBelow (L '' Ici t₀)) :
    ∃ L_inf : ℝ, Tendsto L atTop (𝓝 L_inf) ∧
      L_inf * alleeGrowthRate A L_inf = 0 ∧ (L_inf = 0 ∨ L_inf = A.N ∨ L_inf = A.M) := by
  obtain ⟨L_inf, hlim⟩ := tendsto_of_antitoneOn_bddBelow hanti hbdd
  have hmul := mul_alleeGrowthRate_eq_zero_of_tendsto hL hlim
  exact ⟨L_inf, hlim, hmul, eq_zero_or_eq_N_or_eq_M_of_mul_alleeGrowthRate_eq_zero hmul⟩

/-! ## Pointwise Properties of `alleeGrowthRate` and Trajectory Regimes -/

/-- Continuity of `alleeGrowthRate A` on `ℝ`. -/
theorem continuous_alleeGrowthRate (A : AlleeParams) : Continuous (alleeGrowthRate A) := by
  have heq : alleeGrowthRate A = fun x ↦ -(A.r / (A.M * A.N)) * (x - A.N) * (x - A.M) := by
    ext x
    exact alleeGrowthRate_eq_neg_mul A x
  rw [heq]
  fun_prop

/-- Value of `alleeGrowthRate A` at `0`: `alleeGrowthRate A 0 = -A.r`. -/
@[grind =]
theorem alleeGrowthRate_zero (A : AlleeParams) : alleeGrowthRate A 0 = -A.r := by
  rw [alleeGrowthRate_apply]
  ring

/-- Value of `alleeGrowthRate A` at the Allee threshold `A.N`: `alleeGrowthRate A A.N = 0`. -/
@[grind =]
theorem alleeGrowthRate_N (A : AlleeParams) : alleeGrowthRate A A.N = 0 := by
  rw [alleeGrowthRate_eq_neg_mul, sub_self, mul_zero, zero_mul]

/-- Value of `alleeGrowthRate A` at carrying capacity `A.M`: `alleeGrowthRate A A.M = 0`. -/
@[grind =]
theorem alleeGrowthRate_M (A : AlleeParams) : alleeGrowthRate A A.M = 0 := by
  rw [alleeGrowthRate_eq_neg_mul, sub_self, mul_zero]

/-- Value of `alleeGrowthRate A` at the midpoint `(A.N + A.M) / 2`. -/
theorem alleeGrowthRate_midpoint (A : AlleeParams) :
    alleeGrowthRate A ((A.N + A.M) / 2) = A.r * (A.M - A.N) ^ 2 / (4 * A.M * A.N) := by
  rw [alleeGrowthRate_eq_neg_mul]
  ring

/-- Quadratic deficit from the midpoint maximum of `alleeGrowthRate A`. -/
theorem alleeGrowthRate_midpoint_sub (A : AlleeParams) (x : ℝ) :
    alleeGrowthRate A ((A.N + A.M) / 2) - alleeGrowthRate A x =
      (A.r / (A.M * A.N)) * (x - (A.N + A.M) / 2) ^ 2 := by
  rw [alleeGrowthRate_eq_neg_mul, alleeGrowthRate_eq_neg_mul]
  ring

/-- Global upper bound `alleeGrowthRate A x ≤ alleeGrowthRate A ((A.N + A.M) / 2)` for all `x`. -/
theorem alleeGrowthRate_le_midpoint (A : AlleeParams) (x : ℝ) :
    alleeGrowthRate A x ≤ alleeGrowthRate A ((A.N + A.M) / 2) := by
  have hsub := alleeGrowthRate_midpoint_sub A x
  have hr := A.r_pos
  have hN := A.N_pos
  have hM := A.N_pos.trans A.N_lt_M
  have hnonneg : 0 ≤ (A.r / (A.M * A.N)) * (x - (A.N + A.M) / 2) ^ 2 := by positivity
  linarith

/-- Strict antitonicity of `alleeGrowthRate A` on `[(A.N + A.M) / 2, ∞)`. -/
theorem strictAntiOn_alleeGrowthRate_Ici_midpoint (A : AlleeParams) :
    StrictAntiOn (alleeGrowthRate A) (Ici ((A.N + A.M) / 2)) := by
  intro x hx y hy hxy
  have hdiff : alleeGrowthRate A x - alleeGrowthRate A y =
      (A.r / (A.M * A.N)) * (y - x) * (x + y - A.N - A.M) := by
    rw [alleeGrowthRate_eq_neg_mul, alleeGrowthRate_eq_neg_mul]
    ring
  have hr := A.r_pos
  have hN := A.N_pos
  have hM := A.N_pos.trans A.N_lt_M
  have hyx : 0 < y - x := sub_pos.mpr hxy
  have hsum : 0 < x + y - A.N - A.M := by linarith [mem_Ici.mp hx, mem_Ici.mp hy]
  have hpos : 0 < alleeGrowthRate A x - alleeGrowthRate A y := by
    rw [hdiff]
    positivity
  linarith

/-- Strict bounds `-A.r < alleeGrowthRate A x < 0` on `(0, A.N)`. -/
theorem neg_r_lt_alleeGrowthRate_of_Ioo {A : AlleeParams} {x : ℝ} (hx0 : 0 < x) (hxN : x < A.N) :
    -A.r < alleeGrowthRate A x ∧ alleeGrowthRate A x < 0 := by
  have hr := A.r_pos
  have hN := A.N_pos
  have hM := A.N_pos.trans A.N_lt_M
  have hadd : alleeGrowthRate A x + A.r = A.r * x * (A.M + A.N - x) / (A.M * A.N) := by
    rw [alleeGrowthRate_apply]
    field_simp [hM.ne', hN.ne']
    ring
  have hrem : 0 < A.M + A.N - x := by linarith [A.N_lt_M]
  have hpos1 : 0 < alleeGrowthRate A x + A.r := by
    rw [hadd]
    positivity
  have hfac : alleeGrowthRate A x = -((A.r / (A.M * A.N)) * (A.N - x) * (A.M - x)) := by
    rw [alleeGrowthRate_eq_neg_mul]
    ring
  have hxN' : 0 < A.N - x := sub_pos.mpr hxN
  have hxM' : 0 < A.M - x := sub_pos.mpr (hxN.trans A.N_lt_M)
  have hpos2 : 0 < (A.r / (A.M * A.N)) * (A.N - x) * (A.M - x) := by positivity
  exact ⟨by linarith, by linarith⟩

/-- Positivity `0 < alleeGrowthRate A x` on `(A.N, A.M)`. -/
theorem alleeGrowthRate_pos_of_Ioo {A : AlleeParams} {x : ℝ} (hxN : A.N < x) (hxM : x < A.M) :
    0 < alleeGrowthRate A x := by
  have hr := A.r_pos
  have hN := A.N_pos
  have hM := A.N_pos.trans A.N_lt_M
  have hfac : alleeGrowthRate A x = (A.r / (A.M * A.N)) * (x - A.N) * (A.M - x) := by
    rw [alleeGrowthRate_eq_neg_mul]
    ring
  have h1 : 0 < x - A.N := sub_pos.mpr hxN
  have h2 : 0 < A.M - x := sub_pos.mpr hxM
  rw [hfac]
  positivity

/-- Negativity `alleeGrowthRate A x < 0` on `(A.M, ∞)`. -/
theorem alleeGrowthRate_neg_of_M_lt {A : AlleeParams} {x : ℝ} (hxM : A.M < x) :
    alleeGrowthRate A x < 0 := by
  have hr := A.r_pos
  have hN := A.N_pos
  have hM := A.N_pos.trans A.N_lt_M
  have h1 : 0 < x - A.N := sub_pos.mpr (A.N_lt_M.trans hxM)
  have h2 : 0 < x - A.M := sub_pos.mpr hxM
  have hpos : 0 < (A.r / (A.M * A.N)) * (x - A.N) * (x - A.M) := by positivity
  rw [alleeGrowthRate_eq_neg_mul]
  linarith

/-- Chain-rule derivative of `t ↦ alleeGrowthRate A (L t)` along an Allee population trajectory. -/
theorem hasDerivAt_alleeGrowthRate_comp {A : AlleeParams} {L : ℝ → ℝ} {t₀ t : ℝ}
    (hL : IsAlleePopulationOn A L t₀) (ht : t ∈ Ioi t₀) :
    HasDerivAt (fun s ↦ alleeGrowthRate A (L s))
      (-(A.r / (A.M * A.N)) * (2 * L t - A.N - A.M) * (L t * alleeGrowthRate A (L t))) t :=
  (hasDerivAt_alleeGrowthRate A (L t)).comp t (((isAlleePopulationOn_iff A L t₀).mp hL).2.1 t ht)

/-- Strict antitonicity of `L` on `[t₀, ∞)` when `L(t₀) < A.N`. -/
theorem strictAntiOn_alleePopulation_of_lt_N {A : AlleeParams} {L : ℝ → ℝ} {t₀ : ℝ}
    (hL : IsAlleePopulationOn A L t₀) (h0 : L t₀ < A.N) :
    StrictAntiOn L (Ici t₀) := by
  obtain ⟨hcont, hderiv, hpos⟩ := (isAlleePopulationOn_iff A L t₀).mp hL
  have hltN := alleePopulation_lt_N_of_lt hL h0
  refine strictAntiOn_of_deriv_neg (convex_Ici t₀) hcont fun t ht ↦ ?_
  rw [interior_Ici] at ht
  rw [(hderiv t ht).deriv]
  exact mul_neg_of_pos_of_neg (hpos t ht.le)
    (neg_r_lt_alleeGrowthRate_of_Ioo (hpos t ht.le) (hltN t ht.le)).2

/-- Extinction limit `L(t) → 0` as `t → ∞` when `L(t₀) < A.N`. -/
theorem tendsto_alleePopulation_of_lt_N {A : AlleeParams} {L : ℝ → ℝ} {t₀ : ℝ}
    (hL : IsAlleePopulationOn A L t₀) (h0 : L t₀ < A.N) :
    Tendsto L atTop (𝓝 0) := by
  have hpos := alleePopulation_pos hL
  have hanti := strictAntiOn_alleePopulation_of_lt_N hL h0
  have hbdd : BddBelow (L '' Ici t₀) := ⟨0, fun _ ⟨t, ht, htx⟩ ↦ htx ▸ (hpos t ht).le⟩
  obtain ⟨L_inf, hlim, _, hroot⟩ :=
    tendsto_root_of_antitoneOn_bddBelow hL hanti.antitoneOn hbdd
  have hge0 : 0 ≤ L_inf :=
    ge_of_tendsto hlim (eventually_ge_atTop t₀ |>.mono fun t ht ↦ (hpos t ht).le)
  have hle0 : L_inf ≤ L t₀ :=
    le_of_tendsto hlim (eventually_ge_atTop t₀ |>.mono fun t ht ↦ hanti.antitoneOn le_rfl ht ht)
  rcases hroot with rfl | rfl | rfl
  · exact hlim
  · linarith
  · linarith [A.N_lt_M]

/-- Strict monotonicity of `L` on `[t₀, ∞)` when `A.N < L(t₀) < A.M`. -/
theorem strictMonoOn_alleePopulation_of_Ioo_N_M {A : AlleeParams} {L : ℝ → ℝ} {t₀ : ℝ}
    (hL : IsAlleePopulationOn A L t₀) (hN : A.N < L t₀) (hM : L t₀ < A.M) :
    StrictMonoOn L (Ici t₀) := by
  obtain ⟨hcont, hderiv, hpos⟩ := (isAlleePopulationOn_iff A L t₀).mp hL
  have hgtN := alleePopulation_gt_N_of_gt hL hN
  have hltM := alleePopulation_lt_M_of_lt hL hM
  refine strictMonoOn_of_deriv_pos (convex_Ici t₀) hcont fun t ht ↦ ?_
  rw [interior_Ici] at ht
  rw [(hderiv t ht).deriv]
  exact mul_pos (hpos t ht.le) (alleeGrowthRate_pos_of_Ioo (hgtN t ht.le) (hltM t ht.le))

/-- Saturation limit `L(t) → A.M` as `t → ∞` when `A.N < L(t₀) < A.M`. -/
theorem tendsto_alleePopulation_of_Ioo_N_M {A : AlleeParams} {L : ℝ → ℝ} {t₀ : ℝ}
    (hL : IsAlleePopulationOn A L t₀) (hN : A.N < L t₀) (hM : L t₀ < A.M) :
    Tendsto L atTop (𝓝 A.M) := by
  have hltM := alleePopulation_lt_M_of_lt hL hM
  have hmono := strictMonoOn_alleePopulation_of_Ioo_N_M hL hN hM
  have hbdd : BddAbove (L '' Ici t₀) := ⟨A.M, fun _ ⟨t, ht, htx⟩ ↦ htx ▸ (hltM t ht).le⟩
  obtain ⟨L_inf, hlim, _, hroot⟩ :=
    tendsto_root_of_monotoneOn_bddAbove hL hmono.monotoneOn hbdd
  have hge0 : L t₀ ≤ L_inf :=
    ge_of_tendsto hlim (eventually_ge_atTop t₀ |>.mono fun t ht ↦ hmono.monotoneOn le_rfl ht ht)
  rcases hroot with rfl | rfl | rfl
  · linarith [A.N_pos]
  · linarith
  · exact hlim

/-- Strict antitonicity of `L` on `[t₀, ∞)` when `A.M < L(t₀)`. -/
theorem strictAntiOn_alleePopulation_of_M_lt {A : AlleeParams} {L : ℝ → ℝ} {t₀ : ℝ}
    (hL : IsAlleePopulationOn A L t₀) (hM : A.M < L t₀) :
    StrictAntiOn L (Ici t₀) := by
  obtain ⟨hcont, hderiv, hpos⟩ := (isAlleePopulationOn_iff A L t₀).mp hL
  have hgtM := alleePopulation_gt_M_of_gt hL hM
  refine strictAntiOn_of_deriv_neg (convex_Ici t₀) hcont fun t ht ↦ ?_
  rw [interior_Ici] at ht
  rw [(hderiv t ht).deriv]
  exact mul_neg_of_pos_of_neg (hpos t ht.le) (alleeGrowthRate_neg_of_M_lt (hgtM t ht.le))

/-- Carrying-capacity limit `L(t) → A.M` as `t → ∞` when `A.M < L(t₀)`. -/
theorem tendsto_alleePopulation_of_M_lt {A : AlleeParams} {L : ℝ → ℝ} {t₀ : ℝ}
    (hL : IsAlleePopulationOn A L t₀) (hM : A.M < L t₀) :
    Tendsto L atTop (𝓝 A.M) := by
  have hgtM := alleePopulation_gt_M_of_gt hL hM
  have hanti := strictAntiOn_alleePopulation_of_M_lt hL hM
  have hbdd : BddBelow (L '' Ici t₀) := ⟨A.M, fun _ ⟨t, ht, htx⟩ ↦ htx ▸ (hgtM t ht).le⟩
  obtain ⟨L_inf, hlim, _, hroot⟩ :=
    tendsto_root_of_antitoneOn_bddBelow hL hanti.antitoneOn hbdd
  have hgeM : A.M ≤ L_inf :=
    ge_of_tendsto hlim (eventually_ge_atTop t₀ |>.mono fun t ht ↦ (hgtM t ht).le)
  rcases hroot with rfl | rfl | rfl
  · linarith [A.N_pos, A.N_lt_M]
  · linarith [A.N_lt_M]
  · exact hlim

/-! ## Five Regimes of the Population Growth Rate -/

/-- Sub-threshold regime (`0 < L(t₀) < A.N`): for all `t ≥ t₀`, `-A.r < n(t) < 0`; for all
`t > t₀`, `n` is differentiable with `n'(t) < 0`; `n` is strictly antitone on `[t₀, ∞)`; and
`n(t) → -A.r` as `t → ∞`. -/
theorem alleeGrowthRate_of_lt_N {A : AlleeParams} {L : ℝ → ℝ} {t₀ : ℝ}
    (hL : IsAlleePopulationOn A L t₀) (h0 : L t₀ < A.N) :
    (∀ t ≥ t₀, -A.r < alleeGrowthRate A (L t) ∧ alleeGrowthRate A (L t) < 0) ∧
    (∀ t > t₀,
      HasDerivAt (fun s ↦ alleeGrowthRate A (L s))
        (deriv (fun s ↦ alleeGrowthRate A (L s)) t) t ∧
      deriv (fun s ↦ alleeGrowthRate A (L s)) t < 0) ∧
    StrictAntiOn (fun s ↦ alleeGrowthRate A (L s)) (Ici t₀) ∧
    Tendsto (fun t ↦ alleeGrowthRate A (L t)) atTop (𝓝 (-A.r)) := by
  have hpos := alleePopulation_pos hL
  have hltN := alleePopulation_lt_N_of_lt hL h0
  have hbounds : ∀ t ≥ t₀, -A.r < alleeGrowthRate A (L t) ∧ alleeGrowthRate A (L t) < 0 :=
    fun t ht ↦ neg_r_lt_alleeGrowthRate_of_Ioo (hpos t ht) (hltN t ht)
  have hderiv_neg : ∀ t > t₀,
      HasDerivAt (fun s ↦ alleeGrowthRate A (L s))
        (deriv (fun s ↦ alleeGrowthRate A (L s)) t) t ∧
      deriv (fun s ↦ alleeGrowthRate A (L s)) t < 0 := by
    intro t ht
    have hd := hasDerivAt_alleeGrowthRate_comp hL ht
    have hr := A.r_pos
    have hN := A.N_pos
    have hM := A.N_pos.trans A.N_lt_M
    have h2L : 2 * L t - A.N - A.M < 0 := by linarith [hltN t ht.le, A.N_lt_M]
    have hfac1 : 0 < -(A.r / (A.M * A.N)) * (2 * L t - A.N - A.M) := by
      nlinarith [div_pos hr (mul_pos hM hN)]
    have hfac2 : L t * alleeGrowthRate A (L t) < 0 :=
      mul_neg_of_pos_of_neg (hpos t ht.le) (hbounds t ht.le).2
    have hd_neg : -(A.r / (A.M * A.N)) * (2 * L t - A.N - A.M) *
        (L t * alleeGrowthRate A (L t)) < 0 :=
      mul_neg_of_pos_of_neg hfac1 hfac2
    refine ⟨hd.deriv ▸ hd, hd.deriv.symm ▸ hd_neg⟩
  have hcont_n : ContinuousOn (fun s ↦ alleeGrowthRate A (L s)) (Ici t₀) :=
    (continuous_alleeGrowthRate A).comp_continuousOn ((isAlleePopulationOn_iff A L t₀).mp hL).1
  have hanti_n : StrictAntiOn (fun s ↦ alleeGrowthRate A (L s)) (Ici t₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici t₀) hcont_n fun t ht ↦ ?_
    rw [interior_Ici] at ht
    exact (hderiv_neg t ht).2
  have hlim_n : Tendsto (fun t ↦ alleeGrowthRate A (L t)) atTop (𝓝 (-A.r)) := by
    have hlimL := tendsto_alleePopulation_of_lt_N hL h0
    have hcomp := ((continuous_alleeGrowthRate A).tendsto 0).comp hlimL
    rw [alleeGrowthRate_zero] at hcomp
    exact hcomp
  exact ⟨hbounds, hderiv_neg, hanti_n, hlim_n⟩

/-- Lower intermediate regime (`A.N < L(t₀) ≤ (A.N + A.M) / 2`): there exists a unique
`tBar ∈ [t₀, ∞)` with `L(tBar) = (A.N + A.M) / 2`, `0 < n(t) ≤ n(tBar)` for all `t ≥ t₀`, and
`n(t) → 0` as `t → ∞`. -/
theorem alleeGrowthRate_of_N_lt_le_midpoint {A : AlleeParams} {L : ℝ → ℝ} {t₀ : ℝ}
    (hL : IsAlleePopulationOn A L t₀) (hN : A.N < L t₀) (hm : L t₀ ≤ (A.N + A.M) / 2) :
    (∃! tBar ∈ Ici t₀, L tBar = (A.N + A.M) / 2) ∧
    (∀ tBar ∈ Ici t₀, L tBar = (A.N + A.M) / 2 →
      ∀ t ≥ t₀, 0 < alleeGrowthRate A (L t) ∧
        alleeGrowthRate A (L t) ≤ alleeGrowthRate A (L tBar)) ∧
    Tendsto (fun t ↦ alleeGrowthRate A (L t)) atTop (𝓝 0) := by
  have hM_lt : L t₀ < A.M := by linarith [A.N_lt_M]
  have hgtN := alleePopulation_gt_N_of_gt hL hN
  have hltM := alleePopulation_lt_M_of_lt hL hM_lt
  have hmono := strictMonoOn_alleePopulation_of_Ioo_N_M hL hN hM_lt
  have hlimL := tendsto_alleePopulation_of_Ioo_N_M hL hN hM_lt
  let m : ℝ := (A.N + A.M) / 2
  have hm_lt_M : m < A.M := by dsimp [m]; linarith [A.N_lt_M]
  have hev : ∀ᶠ t in atTop, m < L t := hlimL (Ioi_mem_nhds hm_lt_M)
  obtain ⟨T, hT⟩ := (hev.and (eventually_ge_atTop t₀)).exists
  have hcont_Icc : ContinuousOn L (Icc t₀ T) :=
    ((isAlleePopulationOn_iff A L t₀).mp hL).1.mono fun _ hx ↦ hx.1
  obtain ⟨tBar, htBar_icc, htBar_eq⟩ :=
    intermediate_value_Icc hT.2 hcont_Icc ⟨hm, hT.1.le⟩
  have hex_uniq : ∃! tBar ∈ Ici t₀, L tBar = m := by
    refine ⟨tBar, ⟨htBar_icc.1, htBar_eq⟩, fun t' ⟨ht'_mem, ht'_eq⟩ ↦ ?_⟩
    exact hmono.injOn ht'_mem htBar_icc.1 (ht'_eq.trans htBar_eq.symm)
  have hbound : ∀ tBar ∈ Ici t₀, L tBar = m →
      ∀ t ≥ t₀, 0 < alleeGrowthRate A (L t) ∧
        alleeGrowthRate A (L t) ≤ alleeGrowthRate A (L tBar) := by
    intro tBar' _ htBar'_eq t ht
    refine ⟨alleeGrowthRate_pos_of_Ioo (hgtN t ht) (hltM t ht), ?_⟩
    rw [htBar'_eq]
    exact alleeGrowthRate_le_midpoint A (L t)
  have hlim_n : Tendsto (fun t ↦ alleeGrowthRate A (L t)) atTop (𝓝 0) := by
    have hcomp := ((continuous_alleeGrowthRate A).tendsto A.M).comp hlimL
    rw [alleeGrowthRate_M] at hcomp
    exact hcomp
  exact ⟨hex_uniq, hbound, hlim_n⟩

/-- Upper intermediate regime (`(A.N + A.M) / 2 < L(t₀) < A.M`): for all `t ≥ t₀`,
`0 < n(t) ≤ n(t₀)`, `t ↦ n(t)` is strictly antitone on `[t₀, ∞)`, and `n(t) → 0` as `t → ∞`. -/
theorem alleeGrowthRate_of_midpoint_lt_lt_M {A : AlleeParams} {L : ℝ → ℝ} {t₀ : ℝ}
    (hL : IsAlleePopulationOn A L t₀) (hm : (A.N + A.M) / 2 < L t₀) (hM : L t₀ < A.M) :
    (∀ t ≥ t₀, 0 < alleeGrowthRate A (L t) ∧
      alleeGrowthRate A (L t) ≤ alleeGrowthRate A (L t₀)) ∧
    StrictAntiOn (fun s ↦ alleeGrowthRate A (L s)) (Ici t₀) ∧
    Tendsto (fun t ↦ alleeGrowthRate A (L t)) atTop (𝓝 0) := by
  have hN_lt : A.N < L t₀ := by linarith [A.N_lt_M]
  have hgtN := alleePopulation_gt_N_of_gt hL hN_lt
  have hltM := alleePopulation_lt_M_of_lt hL hM
  have hmono := strictMonoOn_alleePopulation_of_Ioo_N_M hL hN_lt hM
  have hlimL := tendsto_alleePopulation_of_Ioo_N_M hL hN_lt hM
  have hanti_n : StrictAntiOn (fun s ↦ alleeGrowthRate A (L s)) (Ici t₀) := by
    intro t₁ ht₁ t₂ ht₂ ht₁₂
    have hm1 : (A.N + A.M) / 2 ≤ L t₁ := hm.le.trans (hmono.monotoneOn le_rfl ht₁ ht₁)
    have hm2 : (A.N + A.M) / 2 ≤ L t₂ := hm.le.trans (hmono.monotoneOn le_rfl ht₂ ht₂)
    exact strictAntiOn_alleeGrowthRate_Ici_midpoint A hm1 hm2 (hmono ht₁ ht₂ ht₁₂)
  have hbounds : ∀ t ≥ t₀, 0 < alleeGrowthRate A (L t) ∧
      alleeGrowthRate A (L t) ≤ alleeGrowthRate A (L t₀) := by
    intro t ht
    exact ⟨alleeGrowthRate_pos_of_Ioo (hgtN t ht) (hltM t ht), hanti_n.antitoneOn le_rfl ht ht⟩
  have hlim_n : Tendsto (fun t ↦ alleeGrowthRate A (L t)) atTop (𝓝 0) := by
    have hcomp := ((continuous_alleeGrowthRate A).tendsto A.M).comp hlimL
    rw [alleeGrowthRate_M] at hcomp
    exact hcomp
  exact ⟨hbounds, hanti_n, hlim_n⟩

/-- Super-carrying-capacity regime (`A.M < L(t₀)`): for all `t > t₀`, `n(t₀) < n(t) < 0` and
`n` is differentiable with `n'(t) > 0`; `n` is strictly monotone on `[t₀, ∞)`; and `n(t) → 0`
as `t → ∞`. -/
theorem alleeGrowthRate_of_M_lt {A : AlleeParams} {L : ℝ → ℝ} {t₀ : ℝ}
    (hL : IsAlleePopulationOn A L t₀) (hM : A.M < L t₀) :
    (∀ t > t₀, alleeGrowthRate A (L t₀) < alleeGrowthRate A (L t) ∧
      alleeGrowthRate A (L t) < 0) ∧
    (∀ t > t₀,
      HasDerivAt (fun s ↦ alleeGrowthRate A (L s))
        (deriv (fun s ↦ alleeGrowthRate A (L s)) t) t ∧
      0 < deriv (fun s ↦ alleeGrowthRate A (L s)) t) ∧
    StrictMonoOn (fun s ↦ alleeGrowthRate A (L s)) (Ici t₀) ∧
    Tendsto (fun t ↦ alleeGrowthRate A (L t)) atTop (𝓝 0) := by
  have hpos := alleePopulation_pos hL
  have hgtM := alleePopulation_gt_M_of_gt hL hM
  have hantiL := strictAntiOn_alleePopulation_of_M_lt hL hM
  have hlimL := tendsto_alleePopulation_of_M_lt hL hM
  have hmono_n : StrictMonoOn (fun s ↦ alleeGrowthRate A (L s)) (Ici t₀) := by
    intro t₁ ht₁ t₂ ht₂ ht₁₂
    have hm1 : (A.N + A.M) / 2 ≤ L t₁ := by linarith [A.N_lt_M, hgtM t₁ ht₁]
    have hm2 : (A.N + A.M) / 2 ≤ L t₂ := by linarith [A.N_lt_M, hgtM t₂ ht₂]
    exact strictAntiOn_alleeGrowthRate_Ici_midpoint A hm2 hm1 (hantiL ht₁ ht₂ ht₁₂)
  have hbounds : ∀ t > t₀,
      alleeGrowthRate A (L t₀) < alleeGrowthRate A (L t) ∧ alleeGrowthRate A (L t) < 0 :=
    fun t ht ↦ ⟨hmono_n le_rfl ht.le ht, alleeGrowthRate_neg_of_M_lt (hgtM t ht.le)⟩
  have hderiv_pos : ∀ t > t₀,
      HasDerivAt (fun s ↦ alleeGrowthRate A (L s))
        (deriv (fun s ↦ alleeGrowthRate A (L s)) t) t ∧
      0 < deriv (fun s ↦ alleeGrowthRate A (L s)) t := by
    intro t ht
    have hd := hasDerivAt_alleeGrowthRate_comp hL ht
    have hr := A.r_pos
    have hN := A.N_pos
    have hM_pos := A.N_pos.trans A.N_lt_M
    have h2L : 0 < 2 * L t - A.N - A.M := by linarith [hgtM t ht.le, A.N_lt_M]
    have hfac1 : -(A.r / (A.M * A.N)) * (2 * L t - A.N - A.M) < 0 := by
      nlinarith [div_pos hr (mul_pos hM_pos hN)]
    have hfac2 : L t * alleeGrowthRate A (L t) < 0 :=
      mul_neg_of_pos_of_neg (hpos t ht.le) (hbounds t ht).2
    have hd_pos : 0 < -(A.r / (A.M * A.N)) * (2 * L t - A.N - A.M) *
        (L t * alleeGrowthRate A (L t)) :=
      mul_pos_of_neg_of_neg hfac1 hfac2
    refine ⟨hd.deriv ▸ hd, hd.deriv.symm ▸ hd_pos⟩
  have hlim_n : Tendsto (fun t ↦ alleeGrowthRate A (L t)) atTop (𝓝 0) := by
    have hcomp := ((continuous_alleeGrowthRate A).tendsto A.M).comp hlimL
    rw [alleeGrowthRate_M] at hcomp
    exact hcomp
  exact ⟨hbounds, hderiv_pos, hmono_n, hlim_n⟩

/-- Equilibrium regime (`L(t₀) = A.N` or `L(t₀) = A.M`): `n(t) = 0` for all `t ≥ t₀`. -/
theorem alleeGrowthRate_of_eq_N_or_eq_M {A : AlleeParams} {L : ℝ → ℝ} {t₀ : ℝ}
    (hL : IsAlleePopulationOn A L t₀) (h0 : L t₀ = A.N ∨ L t₀ = A.M) :
    ∀ t ≥ t₀, alleeGrowthRate A (L t) = 0 := by
  rcases h0 with hN | hM
  · intro t ht
    rw [alleePopulation_eq_N_of_eq hL hN t ht, alleeGrowthRate_N]
  · intro t ht
    rw [alleePopulation_eq_M_of_eq hL hM t ht, alleeGrowthRate_M]

/-! ## Sharp Regime Bounds and Uniform Growth-Rate Bound -/

/-- Sharp growth-rate magnitude bound `|n(t)| < A.r` when `L(t₀) < A.N`. -/
theorem abs_alleeGrowthRate_lt_of_lt_N {A : AlleeParams} {L : ℝ → ℝ} {t₀ : ℝ}
    (hL : IsAlleePopulationOn A L t₀) (h0 : L t₀ < A.N) :
    ∀ t ≥ t₀, |alleeGrowthRate A (L t)| < A.r := by
  have hbounds := (alleeGrowthRate_of_lt_N hL h0).1
  intro t ht
  obtain ⟨h1, h2⟩ := hbounds t ht
  rw [abs_of_neg h2]
  linarith

/-- Sharp growth-rate magnitude bound `|n(t)| ≤ A.r * (A.M - A.N)^2 / (4 * A.M * A.N)`
when `A.N < L(t₀) < A.M`. -/
theorem abs_alleeGrowthRate_le_of_Ioo_N_M {A : AlleeParams} {L : ℝ → ℝ} {t₀ : ℝ}
    (hL : IsAlleePopulationOn A L t₀) (hN : A.N < L t₀) (hM : L t₀ < A.M) :
    ∀ t ≥ t₀, |alleeGrowthRate A (L t)| ≤ A.r * (A.M - A.N) ^ 2 / (4 * A.M * A.N) := by
  have hgtN := alleePopulation_gt_N_of_gt hL hN
  have hltM := alleePopulation_lt_M_of_lt hL hM
  intro t ht
  have hpos := alleeGrowthRate_pos_of_Ioo (hgtN t ht) (hltM t ht)
  rw [abs_of_pos hpos, ← alleeGrowthRate_midpoint]
  exact alleeGrowthRate_le_midpoint A (L t)

/-- Sharp growth-rate magnitude bound `|n(t)| ≤ n(t₀)` when `(A.N + A.M) / 2 < L(t₀) < A.M`. -/
theorem abs_alleeGrowthRate_le_of_midpoint_lt_lt_M {A : AlleeParams} {L : ℝ → ℝ} {t₀ : ℝ}
    (hL : IsAlleePopulationOn A L t₀) (hm : (A.N + A.M) / 2 < L t₀) (hM : L t₀ < A.M) :
    ∀ t ≥ t₀, |alleeGrowthRate A (L t)| ≤ alleeGrowthRate A (L t₀) := by
  have hbounds := (alleeGrowthRate_of_midpoint_lt_lt_M hL hm hM).1
  intro t ht
  obtain ⟨hpos, hle⟩ := hbounds t ht
  rwa [abs_of_pos hpos]

/-- Sharp growth-rate magnitude bound `|n(t)| ≤ -n(t₀)` when `A.M < L(t₀)`. -/
theorem abs_alleeGrowthRate_le_of_M_lt {A : AlleeParams} {L : ℝ → ℝ} {t₀ : ℝ}
    (hL : IsAlleePopulationOn A L t₀) (hM : A.M < L t₀) :
    ∀ t ≥ t₀, |alleeGrowthRate A (L t)| ≤ -alleeGrowthRate A (L t₀) := by
  have hbounds := (alleeGrowthRate_of_M_lt hL hM).1
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | hgt
  · rw [abs_of_neg (alleeGrowthRate_neg_of_M_lt hM)]
  · obtain ⟨h1, h2⟩ := hbounds t hgt
    rw [abs_of_neg h2]
    linarith

/-- Strict bound `|n(t)| < A.r` when `L(t₀) < A.M` and `(A.M - A.N)^2 < 4 * A.M * A.N`. -/
theorem abs_alleeGrowthRate_lt_r_of_lt_M {A : AlleeParams} {L : ℝ → ℝ} {t₀ : ℝ}
    (hL : IsAlleePopulationOn A L t₀) (hM : L t₀ < A.M)
    (hshape : (A.M - A.N) ^ 2 < 4 * A.M * A.N) :
    ∀ t ≥ t₀, |alleeGrowthRate A (L t)| < A.r := by
  intro t ht
  rcases lt_trichotomy (L t₀) A.N with hltN | heqN | hgtN
  · exact abs_alleeGrowthRate_lt_of_lt_N hL hltN t ht
  · rw [alleeGrowthRate_of_eq_N_or_eq_M hL (Or.inl heqN) t ht, abs_zero]
    exact A.r_pos
  · have hle := abs_alleeGrowthRate_le_of_Ioo_N_M hL hgtN hM t ht
    have hN := A.N_pos
    have hM_pos := A.N_pos.trans A.N_lt_M
    have hdenom : 0 < 4 * A.M * A.N := by positivity
    have hdiv : A.r * (A.M - A.N) ^ 2 / (4 * A.M * A.N) < A.r := by
      rw [div_lt_iff₀ hdenom]
      nlinarith [A.r_pos]
    exact lt_of_le_of_lt hle hdiv

/-- Strict bound `|n(t)| < A.r` when `L(t₀) < A.M` and `A.M ≤ 5 * A.N`. -/
theorem abs_alleeGrowthRate_lt_r_of_le_five_mul {A : AlleeParams} {L : ℝ → ℝ} {t₀ : ℝ}
    (hL : IsAlleePopulationOn A L t₀) (hM : L t₀ < A.M) (h5 : A.M ≤ 5 * A.N) :
    ∀ t ≥ t₀, |alleeGrowthRate A (L t)| < A.r := by
  refine abs_alleeGrowthRate_lt_r_of_lt_M hL hM ?_
  have hM_pos := A.N_pos.trans A.N_lt_M
  nlinarith [A.N_pos, A.N_lt_M]

/-- Explicit uniform upper bound on `|alleeGrowthRate A (L t)|` for all `t ≥ t₀`. -/
theorem alleeGrowthRate_abs_le {A : AlleeParams} {L : ℝ → ℝ} {t₀ : ℝ}
    (hL : IsAlleePopulationOn A L t₀) :
    ∀ t ≥ t₀, |alleeGrowthRate A (L t)| ≤
      max A.r (max (A.r * (A.M - A.N) ^ 2 / (4 * A.M * A.N)) (-alleeGrowthRate A (L t₀))) := by
  intro t ht
  rcases lt_trichotomy (L t₀) A.N with hltN | heqN | hgtN
  · exact le_trans (abs_alleeGrowthRate_lt_of_lt_N hL hltN t ht).le (le_max_left _ _)
  · rw [alleeGrowthRate_of_eq_N_or_eq_M hL (Or.inl heqN) t ht, abs_zero]
    exact le_trans A.r_pos.le (le_max_left _ _)
  · rcases lt_trichotomy (L t₀) A.M with hltM | heqM | hgtM
    · exact le_trans (abs_alleeGrowthRate_le_of_Ioo_N_M hL hgtN hltM t ht)
        (le_trans (le_max_left _ _) (le_max_right _ _))
    · rw [alleeGrowthRate_of_eq_N_or_eq_M hL (Or.inr heqM) t ht, abs_zero]
      exact le_trans A.r_pos.le (le_max_left _ _)
    · exact le_trans (abs_alleeGrowthRate_le_of_M_lt hL hgtM t ht)
        (le_trans (le_max_right _ _) (le_max_right _ _))

/-- Uniform boundedness of the Allee population growth rate: there exists `η > 0` such that
`|alleeGrowthRate A (L t)| ≤ η` for all `t ≥ t₀`. -/
theorem alleeGrowthRate_abs_bounded {A : AlleeParams} {L : ℝ → ℝ} {t₀ : ℝ}
    (hL : IsAlleePopulationOn A L t₀) :
    ∃ η > 0, ∀ t ≥ t₀, |alleeGrowthRate A (L t)| ≤ η :=
  ⟨max A.r (max (A.r * (A.M - A.N) ^ 2 / (4 * A.M * A.N)) (-alleeGrowthRate A (L t₀))),
    lt_max_of_lt_left A.r_pos, alleeGrowthRate_abs_le hL⟩

end Papers.arxiv_2509_14876

end
