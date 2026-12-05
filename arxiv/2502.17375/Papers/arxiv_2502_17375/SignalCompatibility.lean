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
public import Papers.arxiv_2502_17375.ClosedNoAdaptation
public import Papers.arxiv_2502_17375.ConservationCone
public import Papers.arxiv_2502_17375.Defs
public import Papers.arxiv_2502_17375.DetailedBalance
public import Papers.arxiv_2502_17375.ExamplesAndModels
public import Papers.arxiv_2502_17375.ResponseHierarchy
public import Papers.arxiv_2502_17375.SignallingConvergence

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Signal Compatibility, Non-Conservative Counterexample, and Joint Non-Vacuity Witnesses

Formalizes the counterexample to literal Proposition 3.3 (`threeSpeciesNonConservative`), documents
and resolves the compatibility gap between Assumption 2.5 and equation `(3.1)` via scaled
admissible signals (`IsScaledAdmissibleSignal`, `exampleScaledSignal`), extends Proposition 3.3 and
Example 3.4 to arbitrary energies $E_0(0) \in \mathbb{R}$, and provides joint intended-domain
non-vacuity witnesses for all major theorems in Franco and Velázquez (`arXiv:2502.17375v1`).

## Main declarations

- `Papers.arxiv_2502_17375.threeSpeciesNonConservative`,
  `Papers.arxiv_2502_17375.erratum_prop_db_and_adaptation_no_invariant_product`: explicit
  3-species connected non-conservative detailed-balanced counterexample to literal Proposition 3.3.
- `Papers.arxiv_2502_17375.erratum_admissibleSignal_vacuous_of_nonneg_energy`,
  `Papers.arxiv_2502_17375.IsScaledAdmissibleSignal`,
  `Papers.arxiv_2502_17375.exampleScaledSignal`,
  `Papers.arxiv_2502_17375.exists_scaledAdmissibleSignal`: proof that `IsAdmissibleSignal f` is
  vacuous whenever $E_0(0) \ge 0$, together with smooth scaled-slope signals for all $a, b > 0$
  and $0 < |c| < a$.
- `Papers.arxiv_2502_17375.KineticSystem.prop_db_and_adaptation_of_slope`,
  `Papers.arxiv_2502_17375.KineticSystem.prop_db_and_adaptation_dichotomy_of_slope`,
  `Papers.arxiv_2502_17375.nonMConnectedExample_satisfiesAdaptation_of_slope`,
  `Papers.arxiv_2502_17375.nonMConnectedExample_exists_unique_satisfiesAdaptation_of_slope`:
  slope-generalized Proposition 3.3 and Example 3.4 valid for every energy $E_0 \in \mathbb{R}^N$.
- `Papers.arxiv_2502_17375.openAdaptationExample` and `nonvacuity_*` theorems: joint
  intended-domain witnesses for Proposition 2.6, Theorem 3.2, Proposition 3.3, Theorem 3.5,
  Example 3.2, and Example 3.4.

## Source correspondence

- `main.tex` (`arXiv:2502.17375v1`):
  - Section 2.3 (lines 455--460) and Section 3.2 (lines 606--609):
    `erratum_admissibleSignal_vacuous_of_nonneg_energy`, `IsScaledAdmissibleSignal`,
    `exampleScaledSignal`.
  - Section 3.3, Proposition `\label{prop:DB and adaptation}` (lines 899--917):
    `threeSpeciesNonConservative`, `erratum_prop_db_and_adaptation_no_invariant_product`,
    `prop_db_and_adaptation_of_slope`, `prop_db_and_adaptation_dichotomy_of_slope`.
  - Section 3.4, Example 3.4 (lines 935--947):
    `nonMConnectedExample_satisfiesAdaptation_of_slope`,
    `nonMConnectedExample_exists_unique_satisfiesAdaptation_of_slope`.

## Formalization Notes

- Proposition 3.3 (line 912) claims non-conservativeness implies $\exists p \neq 0,\ \forall m \in
  \mathcal{M},\ m(p) = 0$; `threeSpeciesNonConservative` refutes this implication.
- Assumption 2.5 (line 456) gives $|f'(0^+)| < f(0)$ while Eq. (3.1) (line 607) sets
  $f'(0^+) = 1$, forcing $f(0) > 1$ (`E₀ 0 < 0`):
  `erratum_admissibleSignal_vacuous_of_nonneg_energy` exhibits this; `IsScaledAdmissibleSignal`
  removes the vacuity via $0 < |c| < f(0)$.
-/

public section

open Filter Finset Set
open scoped Topology Matrix

namespace Papers.arxiv_2502_17375

/-! ## Non-Conservative Detailed-Balanced Counterexample Without Un-Conserved Products -/

/-- Explicit 3-species kinetic system with bidirectional reactions $(3) \leftrightarrows (1)$ and
$(3) \leftrightarrows 2(1) + (2)$ (stoichiometric vectors $\pm(1, 0, -1)$ and $\pm(2, 1, -1)$) at
unit rates. -/
def threeSpeciesNonConservative : KineticSystem 3 where
  reactions := {![1, 0, -1], ![-1, 0, 1], ![2, 1, -1], ![-2, -1, 1]}
  rate := fun _ ↦ 1
  reactions_nonempty := ⟨![1, 0, -1], by simp⟩
  ne_zero_of_mem := by
    intro R hR heq; have h0 : R 0 = 0 := congrFun heq 0
    simp only [Finset.mem_insert, Finset.mem_singleton] at hR
    rcases hR with rfl | rfl | rfl | rfl <;> norm_num at h0
  species_active := fun i ↦ by
    fin_cases i <;> first | exact ⟨![1, 0, -1], by simp, by decide⟩ |
      exact ⟨![2, 1, -1], by simp, by decide⟩
  rate_pos := fun _ _ ↦ zero_lt_one

/-- The 3-species system `threeSpeciesNonConservative` is bidirectional. -/
theorem threeSpeciesNonConservative_isBidirectional :
    threeSpeciesNonConservative.IsBidirectional := by
  rw [KineticSystem.isBidirectional_def]; intro R hR
  simp only [threeSpeciesNonConservative, Finset.mem_insert, Finset.mem_singleton] at hR ⊢
  rcases hR with rfl | rfl | rfl | rfl
  exacts [Or.inr (Or.inl (by ext i; fin_cases i <;> rfl)),
    Or.inl (by ext i; fin_cases i <;> rfl),
    Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> rfl))),
    Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> rfl)))]

/-- The 3-species system `threeSpeciesNonConservative` satisfies detailed balance. -/
theorem threeSpeciesNonConservative_satisfiesDetailedBalance :
    threeSpeciesNonConservative.SatisfiesDetailedBalance := by
  rw [KineticSystem.satisfiesDetailedBalance_def]
  exact ⟨threeSpeciesNonConservative_isBidirectional, fun _ ↦ 1, fun _ ↦ zero_lt_one,
    fun R _ ↦ by simp [threeSpeciesNonConservative, reactantMonomial_def, productMonomial_def]⟩

/-- The interaction graph of `threeSpeciesNonConservative` is connected. -/
theorem threeSpeciesNonConservative_connected :
    threeSpeciesNonConservative.networkGraph.Connected := ⟨fun i j ↦ by
  by_cases hij : i = j
  · subst hij; exact SimpleGraph.Reachable.refl i
  · refine SimpleGraph.Adj.reachable ((threeSpeciesNonConservative.networkGraph_adj_iff i j).mpr
      ⟨hij, ![2, 1, -1], by simp [threeSpeciesNonConservative], ?_⟩)
    fin_cases i <;> fin_cases j <;> decide⟩

/-- Every reaction of `threeSpeciesNonConservative` has nonempty initial and final species sets. -/
theorem threeSpeciesNonConservative_nonempty_initial_final :
    ∀ R ∈ threeSpeciesNonConservative.reactions,
      (initialSet R).Nonempty ∧ (finalSet R).Nonempty := by
  intro R hR; simp only [threeSpeciesNonConservative, Finset.mem_insert, Finset.mem_singleton] at hR
  rcases hR with rfl | rfl | rfl | rfl
  exacts [⟨⟨2, by simp⟩, ⟨0, by simp⟩⟩, ⟨⟨0, by simp⟩, ⟨2, by simp⟩⟩,
    ⟨⟨2, by simp⟩, ⟨0, by simp⟩⟩, ⟨⟨0, by simp⟩, ⟨2, by simp⟩⟩]

theorem mem_conservationSpace_threeSpeciesNonConservative_iff {m : Fin 3 → ℝ} :
    m ∈ threeSpeciesNonConservative.conservationSpace ↔ m 1 = -m 0 ∧ m 2 = m 0 := by
  rw [KineticSystem.mem_conservationSpace_iff]; constructor
  · intro hm
    have h1 := hm ![1, 0, -1] (by simp [threeSpeciesNonConservative])
    have h2 := hm ![2, 1, -1] (by simp [threeSpeciesNonConservative])
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two] at h1 h2; norm_num at h1 h2; constructor <;> linarith
  · rintro ⟨hm1, hm2⟩ R hR
    simp only [threeSpeciesNonConservative, Finset.mem_insert, Finset.mem_singleton] at hR
    rcases hR with rfl | rfl | rfl | rfl <;>
    · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two]; norm_num; linarith

/-- `threeSpeciesNonConservative` admits a conservation law positive at signal species `0`. -/
theorem threeSpeciesNonConservative_exists_conservation_signal_pos :
    ∃ m ∈ threeSpeciesNonConservative.conservationSpace, 0 < m 0 :=
  ⟨![1, -1, 1], by rw [mem_conservationSpace_threeSpeciesNonConservative_iff]; simp, by simp⟩

/-- `threeSpeciesNonConservative` is not conservative (no strictly positive conservation law). -/
theorem threeSpeciesNonConservative_not_isConservative :
    ¬ threeSpeciesNonConservative.IsConservative := by
  rw [KineticSystem.isConservative_def]; rintro ⟨m, hm, hpos⟩
  rw [mem_conservationSpace_threeSpeciesNonConservative_iff] at hm; linarith [hpos 0, hpos 1, hm.1]

/-- Although `threeSpeciesNonConservative` satisfies detailed balance, is connected, has no
source/sink reactions, is non-conservative, and admits $m \in \mathcal{M}$ with $m(0) > 0$, for
every positive rate perturbation $\overline{\mathcal{K}}$ preserving detailed balance and every
positive steady state $N^*$ with $N^*(0) \neq e^{-E_0(0)}$, every non-signal species $p \neq 0$
also satisfies $N^*(p) \neq e^{-E_0(p)}$. -/
theorem erratum_prop_db_and_adaptation_no_invariant_product
    {Kbar : (Fin 3 → ℤ) → ℝ} (hKbar : ∀ R ∈ threeSpeciesNonConservative.reactions, 0 < Kbar R)
    (hdb : (threeSpeciesNonConservative.withRate Kbar hKbar).SatisfiesDetailedBalance)
    {E₀ Nstar : Fin 3 → ℝ} (hE₀ : (threeSpeciesNonConservative.withRate Kbar hKbar).IsEnergy E₀)
    (hN : (threeSpeciesNonConservative.withRate Kbar hKbar).IsPositiveSteadyState Nstar)
    (hN0 : Nstar 0 ≠ Real.exp (-E₀ 0)) {p : Fin 3} (hp : p ≠ 0) :
    Nstar p ≠ Real.exp (-E₀ p) := by
  obtain ⟨E₁, hE₁, rfl⟩ :=
    ((threeSpeciesNonConservative.withRate Kbar hKbar).isPositiveSteadyState_iff_exists_isEnergy
      hdb Nstar).mp hN
  have hdiff : E₁ - E₀ ∈ threeSpeciesNonConservative.conservationSpace := by
    rw [← threeSpeciesNonConservative.conservationSpace_withRate Kbar hKbar]
    exact (threeSpeciesNonConservative.withRate Kbar hKbar).isEnergy_sub_mem_conservationSpace
      hdb.isBidirectional hE₁ hE₀
  rw [mem_conservationSpace_threeSpeciesNonConservative_iff] at hdiff
  have hE0_ne : (E₁ - E₀) 0 ≠ 0 := fun h0 ↦ hN0 (by simp [sub_eq_zero.mp h0])
  intro hp_eq
  have hEp0 : (E₁ - E₀) p = 0 := sub_eq_zero.mpr (neg_injective (Real.exp_injective hp_eq))
  fin_cases p
  · exact hp rfl
  · change (E₁ - E₀) 1 = 0 at hEp0; exact hE0_ne (by linarith [hdiff.1, hEp0])
  · change (E₁ - E₀) 2 = 0 at hEp0; exact hE0_ne (by linarith [hdiff.2, hEp0])

/-! ## Compatibility of Signal Decay Rate and Initial Slope -/

/-- Since `IsAdmissibleSignal f` forces $1 < f(0)$ (`IsAdmissibleSignal.one_lt_apply_zero`), no
admissible signal can satisfy $f(0) = e^{-E_0(0)}$ whenever $E_0(0) \ge 0$. -/
theorem erratum_admissibleSignal_vacuous_of_nonneg_energy {N : ℕ} [NeZero N] (E₀ : Fin N → ℝ)
    (hE₀ : 0 ≤ E₀ 0) : ¬ ∃ f : ℝ → ℝ, IsAdmissibleSignal f ∧ f 0 = Real.exp (-E₀ 0) := by
  rintro ⟨f, hf, hf0⟩
  have h1 : 1 < f 0 := hf.one_lt_apply_zero
  have h2 : Real.exp (-E₀ 0) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hE₀)
  linarith

/-- Scaled-slope admissible signal: `f` satisfies `IsSignal f` and has nonzero initial right
derivative $f(t) - f(0) \sim c\,t$ ($c \neq 0$) as $t \to 0^+$. -/
def IsScaledAdmissibleSignal (c : ℝ) (f : ℝ → ℝ) : Prop :=
  c ≠ 0 ∧ IsSignal f ∧ Tendsto (fun t ↦ (f t - f 0) / t) (𝓝[>] 0) (𝓝 c)

theorem isScaledAdmissibleSignal_def (c : ℝ) (f : ℝ → ℝ) :
    IsScaledAdmissibleSignal c f ↔
      c ≠ 0 ∧ IsSignal f ∧ Tendsto (fun t ↦ (f t - f 0) / t) (𝓝[>] 0) (𝓝 c) := Iff.rfl

theorem isScaledAdmissibleSignal_one_iff (f : ℝ → ℝ) :
    IsScaledAdmissibleSignal 1 f ↔ IsAdmissibleSignal f := by
  rw [isScaledAdmissibleSignal_def, isAdmissibleSignal_def]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨one_ne_zero, h1, h2⟩⟩

/-- Any `IsScaledAdmissibleSignal c f` necessarily satisfies $|c| < f(0)$. -/
theorem IsScaledAdmissibleSignal.abs_lt_apply_zero {c : ℝ} {f : ℝ → ℝ}
    (hf : IsScaledAdmissibleSignal c f) : |c| < f 0 := by
  obtain ⟨_, hsig, hslope⟩ := (isScaledAdmissibleSignal_def c f).mp hf
  obtain ⟨_, _, ⟨r, _, hlog⟩, _⟩ := (isSignal_def f).mp hsig
  have hlim : Tendsto (fun t ↦ (f t - f 0) / t) (𝓝[>] 0) (𝓝 (derivWithin f (Set.Ici 0) 0)) :=
    ((hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Set.Ioi 0)).mp
      ((hsig.hasDerivWithinAt le_rfl).mono Ioi_subset_Ici_self)).congr fun _ ↦ by
      simp [slope_def_field]
  have hlt0 := hlog 0 le_rfl; have hf0 := hsig.pos le_rfl
  rwa [tendsto_nhds_unique hlim hslope, mul_zero, Real.exp_zero, abs_div,
    abs_of_pos hf0, div_lt_one hf0] at hlt0

private lemma hasDerivAt_exp_const_mul' (c t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t := by
  have h1 : HasDerivAt (fun s ↦ c * s) c t := by simpa using (hasDerivAt_id t).const_mul c
  convert! h1.exp using 1; ring

private lemma tendsto_exp_neg_mul_atTop' {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ Real.exp (-c * t)) atTop (𝓝 0) :=
  (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hc))).congr
    fun _ ↦ by simp only [Function.comp_apply, id_eq]; ring_nf

/-- Explicit smooth scaled admissible signal connecting any $a > 0$ at $t = 0$ to any $b > 0$ as
$t \to \infty$ with initial slope $f'(0^+) = c$ whenever $0 < |c| < a$. -/
noncomputable def exampleScaledSignal (a b c : ℝ) (t : ℝ) : ℝ :=
  let r := min (1 / 2) ((1 - |c| / a) / (4 * (|Real.log (b / a) - c / a| + 1)))
  a * Real.exp ((c / a) * (1 - Real.exp (-t)) +
    (Real.log (b / a) - c / a) * (1 - Real.exp (-r * t)) ^ 2)

theorem exampleScaledSignal_def (a b c t : ℝ) : exampleScaledSignal a b c t =
    let r := min (1 / 2) ((1 - |c| / a) / (4 * (|Real.log (b / a) - c / a| + 1)))
    a * Real.exp ((c / a) * (1 - Real.exp (-t)) +
      (Real.log (b / a) - c / a) * (1 - Real.exp (-r * t)) ^ 2) := by rfl

@[simp]
theorem exampleScaledSignal_zero (a b c : ℝ) : exampleScaledSignal a b c 0 = a := by
  simp [exampleScaledSignal]

/-- The witness `exampleScaledSignal a b c` converges to `b` as $t \to \infty$. -/
theorem tendsto_exampleScaledSignal_atTop {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hca : |c| < a) : Tendsto (exampleScaledSignal a b c) atTop (𝓝 b) := by
  let r : ℝ := min (1 / 2) ((1 - |c| / a) / (4 * (|Real.log (b / a) - c / a| + 1)))
  have h1ca : 0 < 1 - |c| / a := sub_pos.mpr ((div_lt_one ha).mpr hca)
  have hexp1 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hexpr := tendsto_exp_neg_mul_atTop' (c := r) (lt_min (by norm_num) (by positivity))
  have hA := ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp1).const_mul (c / a)
  have hB := (((tendsto_const_nhds (x := (1 : ℝ))).sub hexpr).pow 2).const_mul
    (Real.log (b / a) - c / a)
  have hinner : Tendsto (fun t ↦ (c / a) * (1 - Real.exp (-t)) +
      (Real.log (b / a) - c / a) * (1 - Real.exp (-r * t)) ^ 2) atTop (𝓝 (Real.log (b / a))) := by
    convert hA.add hB using 2; ring
  have hfull := ((Real.continuous_exp.tendsto _).comp hinner).const_mul a
  rwa [Real.exp_log (div_pos hb ha), mul_div_cancel₀ _ ha.ne'] at hfull

/-- For $a, b > 0$, $c \neq 0$, and $|c| < a$, `exampleScaledSignal a b c` satisfies
`IsScaledAdmissibleSignal c`. -/
theorem isScaledAdmissibleSignal_exampleScaledSignal {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc0 : c ≠ 0) (hca : |c| < a) :
    IsScaledAdmissibleSignal c (exampleScaledSignal a b c) := by
  rw [isScaledAdmissibleSignal_def]
  have h1ca : 0 < 1 - |c| / a := sub_pos.mpr ((div_lt_one ha).mpr hca)
  let δ : ℝ := Real.log (b / a) - c / a
  let r : ℝ := min (1 / 2) ((1 - |c| / a) / (4 * (|δ| + 1)))
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hsmooth : ContDiff ℝ (⊤ : WithTop ℕ∞) (exampleScaledSignal a b c) := by
    unfold exampleScaledSignal; fun_prop
  have hf_deriv : ∀ t : ℝ, HasDerivAt (exampleScaledSignal a b c)
      (exampleScaledSignal a b c t *
        ((c / a) * Real.exp (-t) + 2 * δ * r * Real.exp (-r * t) * (1 - Real.exp (-r * t)))) t :=
    fun t ↦ by
      have h1 := ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t).neg.exp).const_mul (c / a)
      have h2 := ((hasDerivAt_const t (1 : ℝ)).fun_sub
        (hasDerivAt_exp_const_mul' (-r) t)).pow 2 |>.const_mul δ
      have heq : exampleScaledSignal a b c = fun s ↦
          a * Real.exp ((c / a) * (1 - Real.exp (-s)) + δ * (1 - Real.exp (-r * s)) ^ 2) := rfl
      rw [heq]; convert! (h1.fun_add h2).exp.const_mul a using 1; simp; ring
  refine ⟨hc0, (isSignal_def _).mpr ⟨(hsmooth.of_le le_top).contDiffOn,
    fun _ _ ↦ mul_pos ha (Real.exp_pos _), ⟨r, hr, fun t ht ↦ ?_⟩,
    ⟨b, hb, tendsto_exampleScaledSignal_atTop ha hb hca⟩⟩, ?_⟩
  · have hpos : 0 < exampleScaledSignal a b c t := mul_pos ha (Real.exp_pos _)
    rw [(hf_deriv t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht),
      mul_div_cancel_left₀ _ hpos.ne']
    have hexp_le : Real.exp (-t) ≤ Real.exp (-r * t) := Real.exp_le_exp.mpr (by nlinarith)
    have habs_sub : |1 - Real.exp (-r * t)| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))]
      linarith [Real.exp_pos (-r * t)]
    have hcoeff : |c| / a + 2 * |δ| * r < 1 := by
      have hfrac : 2 * |δ| / (4 * (|δ| + 1)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [abs_nonneg δ]
      have hprod : 2 * |δ| * r ≤ (1 - |c| / a) * (1 / 2) :=
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans (by
          rw [show 2 * |δ| * ((1 - |c| / a) / (4 * (|δ| + 1))) =
            (1 - |c| / a) * (2 * |δ| / (4 * (|δ| + 1))) by ring]
          exact mul_le_mul_of_nonneg_left hfrac h1ca.le)
      linarith
    calc |(c / a) * Real.exp (-t) + 2 * δ * r * Real.exp (-r * t) * (1 - Real.exp (-r * t))|
        ≤ |c / a| * Real.exp (-t) +
            2 * |δ| * r * Real.exp (-r * t) * |1 - Real.exp (-r * t)| :=
          (abs_add_le _ _).trans_eq (by
            rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_mul, abs_mul, abs_mul,
              abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos hr, abs_of_pos (Real.exp_pos _)])
      _ ≤ (|c| / a) * Real.exp (-r * t) + 2 * |δ| * r * Real.exp (-r * t) * 1 := by
          rw [abs_div, abs_of_pos ha]; gcongr
      _ = (|c| / a + 2 * |δ| * r) * Real.exp (-r * t) := by ring
      _ < Real.exp (-r * t) := by nlinarith [Real.exp_pos (-r * t)]
  · have hd0 : HasDerivWithinAt (exampleScaledSignal a b c) c (Set.Ioi 0) 0 := by
      convert! (hf_deriv 0).hasDerivWithinAt (s := Set.Ioi 0) using 1
      rw [exampleScaledSignal_zero]
      simp only [neg_zero, mul_zero, Real.exp_zero, sub_self, add_zero, mul_one]
      exact (mul_div_cancel₀ c ha.ne').symm
    exact ((hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Set.Ioi 0)).mp hd0).congr
      fun _ ↦ by simp [slope_def_field]

/-- Existence of a smooth scaled admissible signal connecting any $a > 0$ to any $b > 0$ (with
slope $c = a / 2$), removing the $a > 1$ restriction for arbitrary energies $E_0(0) \in \mathbb{R}$.
-/
theorem exists_scaledAdmissibleSignal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ (c : ℝ) (f : ℝ → ℝ),
      IsScaledAdmissibleSignal c f ∧ f 0 = a ∧ Tendsto f atTop (𝓝 b) := by
  have hca : |a / 2| < a := by rw [abs_of_pos (half_pos ha)]; linarith
  exact ⟨a / 2, exampleScaledSignal a b (a / 2),
    isScaledAdmissibleSignal_exampleScaledSignal ha hb (half_pos ha).ne' hca,
    exampleScaledSignal_zero a b (a / 2), tendsto_exampleScaledSignal_atTop ha hb hca⟩

/-! ## Slope-Generalized Un-Conserved Product and Closed Non-M-Connected Adaptation -/

namespace KineticSystem

section SlopePropDB

variable {N : ℕ} [NeZero N] (S : KineticSystem N)

omit [NeZero N] in
private lemma steadyState_product_eq_of_zero (hdb : S.SatisfiesDetailedBalance)
    {E₀ : Fin N → ℝ} (hE₀ : S.IsEnergy E₀) {p : Fin N}
    (hp0 : ∀ m ∈ S.conservationSpace, m p = 0) {Nstar : Fin N → ℝ}
    (hN : S.IsPositiveSteadyState Nstar) : Nstar p = Real.exp (-E₀ p) := by
  obtain ⟨E', hE', rfl⟩ := (S.isPositiveSteadyState_iff_exists_isEnergy hdb Nstar).mp hN
  have hsub := S.isEnergy_sub_mem_conservationSpace hdb.isBidirectional hE' hE₀
  have hEq : E' p = E₀ p := sub_eq_zero.mp (hp0 (E' - E₀) hsub)
  dsimp only
  rw [hEq]

private lemma adaptation_of_persistence_and_response' (hdb : S.SatisfiesDetailedBalance)
    (hm : ∃ m ∈ S.conservationSpace, 0 < m 0) {E₀ : Fin N → ℝ} (hE₀ : S.IsEnergy E₀)
    {p : Fin N} (hp_ne : p ≠ 0) (hp0 : ∀ m ∈ S.conservationSpace, m p = 0)
    {f : ℝ → ℝ} (hsig : IsSignal f) (hf0 : f 0 = Real.exp (-E₀ 0))
    {n : ℝ → Fin N → ℝ} (hn_sol : S.IsSignallingSolution f n)
    (hn0 : n 0 = fun i ↦ Real.exp (-E₀ i))
    (hresp : ∃ t > 0, n t p ≠ Real.exp (-E₀ p))
    (hpers : ∀ y ∈ ODE.omegaLimitSet n, ∀ j, 0 < y j) :
    S.SatisfiesAdaptation f E₀ n p := by
  obtain ⟨m, hm_mem, hm0⟩ := hm
  obtain ⟨nbar, _, hf_lim⟩ := ((isSignal_def f).mp hsig).2.2.2
  obtain ⟨E', _, hE', htend, _, _, _, _⟩ :=
    S.prop_signalling_convergence hdb ⟨m, hm_mem, hm0.ne'⟩ hsig hf_lim
      (fun _ ↦ Real.exp_pos _) hn_sol hn0 hpers
  have hNstar : S.IsPositiveSteadyState (fun i ↦ Real.exp (-E' i)) :=
    (S.isPositiveSteadyState_iff_exists_isEnergy hdb _).mpr ⟨E', hE', rfl⟩
  have hNp : Real.exp (-E' p) = Real.exp (-E₀ p) :=
    S.steadyState_product_eq_of_zero hdb hE₀ hp0 hNstar
  exact (S.satisfiesAdaptation_def f E₀ n p).mpr
    ⟨hp_ne, hE₀, hsig, hf0, hn0, hn_sol, ⟨_, hNstar, htend, hNp⟩, hresp⟩

/-- In a connected detailed-balanced system with $\exists m \in \mathcal{M},\, m(0) > 0$ and
$\exists p \neq 0,\, \forall m \in \mathcal{M},\, m(p) = 0$, for every energy $E_0$,
scaled admissible signal `IsScaledAdmissibleSignal c f` with $f(0) = e^{-E_0(0)}$, and
$\delta > 0$, a $\delta$-close perturbation responds transiently at $p$, preserves $N^*(p)$
at all positive steady states, and satisfies adaptation whenever persistent. -/
theorem prop_db_and_adaptation_of_slope (hdb : S.SatisfiesDetailedBalance)
    (hconn : S.networkGraph.Connected) (hm : ∃ m ∈ S.conservationSpace, 0 < m 0)
    (hp : ∃ p : Fin N, p ≠ 0 ∧ ∀ m ∈ S.conservationSpace, m p = 0)
    {E₀ : Fin N → ℝ} (hE₀ : S.IsEnergy E₀) {c : ℝ} {f : ℝ → ℝ}
    (hf : IsScaledAdmissibleSignal c f) (hf0 : f 0 = Real.exp (-E₀ 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (p : Fin N) (Kbar : (Fin N → ℤ) → ℝ) (hKbar : ∀ R ∈ S.reactions, 0 < Kbar R)
      (Ebar : Fin N → ℝ) (n : ℝ → Fin N → ℝ),
      p ≠ 0 ∧
      S.rateDist S.rate Kbar < δ ∧
      (S.withRate Kbar hKbar).SatisfiesDetailedBalance ∧
      (S.withRate Kbar hKbar).IsEnergy Ebar ∧
      Ebar 0 = E₀ 0 ∧
      n 0 = (fun i ↦ Real.exp (-Ebar i)) ∧
      (S.withRate Kbar hKbar).IsSignallingSolution f n ∧
      (∀ t ≥ 0, ∀ j, 0 < n t j) ∧
      (∀ n' : ℝ → Fin N → ℝ, n' 0 = (fun i ↦ Real.exp (-Ebar i)) →
        (S.withRate Kbar hKbar).IsSignallingSolution f n' → ∀ t ≥ 0, n' t = n t) ∧
      (∃ t > 0, n t p ≠ Real.exp (-Ebar p)) ∧
      (∀ Nstar : Fin N → ℝ, (S.withRate Kbar hKbar).IsPositiveSteadyState Nstar →
        Nstar p = Real.exp (-Ebar p)) ∧
      ((∀ y ∈ ODE.omegaLimitSet n, ∀ j, 0 < y j) →
        (S.withRate Kbar hKbar).SatisfiesAdaptation f Ebar n p) := by
  obtain ⟨p, hp_ne, hp0⟩ := hp
  obtain ⟨Kbar, hKbar, Ebar, hdist, hdb_bar, hEbar, hEbar0, _, hresp⟩ :=
    S.thm_reaction_of_slope hdb hE₀ (hconn 0 p) hp_ne hδ
  let Sbar := S.withRate Kbar hKbar
  have hsig : IsSignal f := hf.2.1
  obtain ⟨m, hm_mem, hm0⟩ := hm
  have hm_bar : ∃ m ∈ Sbar.conservationSpace, 0 < m 0 :=
    ⟨m, by simpa [Sbar] using hm_mem, hm0⟩
  have hp0_bar : ∀ m ∈ Sbar.conservationSpace, m p = 0 := fun m' hm' ↦
    hp0 m' (by simpa [Sbar] using hm')
  obtain ⟨n, hn0, hn_sol, hn_pos, hn_uniq⟩ :=
    Sbar.exists_unique_signallingSolution hdb_bar ⟨m, by simpa [Sbar] using hm_mem, hm0.ne'⟩ hsig
      (n₀ := fun i ↦ Real.exp (-Ebar i)) (fun _ ↦ Real.exp_pos _) (by rw [hEbar0, hf0])
  obtain ⟨t, htIoc, hne⟩ :=
    hresp c f n hf.1 hf.2.2 (by rw [hEbar0, hf0]) hn_sol hn0 1 zero_lt_one
  have hresp_ex : ∃ t > 0, n t p ≠ Real.exp (-Ebar p) := ⟨t, htIoc.1, hne⟩
  have hprop2 : ∀ Nstar : Fin N → ℝ, Sbar.IsPositiveSteadyState Nstar →
      Nstar p = Real.exp (-Ebar p) := fun Nstar hN ↦
    Sbar.steadyState_product_eq_of_zero hdb_bar hEbar hp0_bar hN
  have hadapt : (∀ y ∈ ODE.omegaLimitSet n, ∀ j, 0 < y j) →
      Sbar.SatisfiesAdaptation f Ebar n p := fun hpers ↦
    Sbar.adaptation_of_persistence_and_response' hdb_bar hm_bar hEbar hp_ne hp0_bar hsig
      (by rw [hEbar0, hf0]) hn_sol hn0 hresp_ex hpers
  exact ⟨p, Kbar, hKbar, Ebar, n, hp_ne, hdist, hdb_bar, hEbar, hEbar0, hn0, hn_sol, hn_pos,
    hn_uniq, hresp_ex, hprop2, hadapt⟩

/-- Slope-generalized dichotomy for connected detailed-balanced systems with an un-conserved
product `p ≠ 0`: either `S` responds and adapts at `p` under persistence, or every
$\delta$-neighborhood contains a detailed-balanced perturbation that does. -/
theorem prop_db_and_adaptation_dichotomy_of_slope (hdb : S.SatisfiesDetailedBalance)
    (hconn : S.networkGraph.Connected) (hm : ∃ m ∈ S.conservationSpace, 0 < m 0)
    (hp : ∃ p : Fin N, p ≠ 0 ∧ ∀ m ∈ S.conservationSpace, m p = 0)
    {E₀ : Fin N → ℝ} (hE₀ : S.IsEnergy E₀) {c : ℝ} {f : ℝ → ℝ}
    (hf : IsScaledAdmissibleSignal c f) (hf0 : f 0 = Real.exp (-E₀ 0)) :
    (∃ (p : Fin N) (n : ℝ → Fin N → ℝ),
      p ≠ 0 ∧
      n 0 = (fun i ↦ Real.exp (-E₀ i)) ∧
      S.IsSignallingSolution f n ∧
      (∃ t > 0, n t p ≠ Real.exp (-E₀ p)) ∧
      (∀ Nstar : Fin N → ℝ, S.IsPositiveSteadyState Nstar → Nstar p = Real.exp (-E₀ p)) ∧
      ((∀ y ∈ ODE.omegaLimitSet n, ∀ j, 0 < y j) → S.SatisfiesAdaptation f E₀ n p)) ∨
    (∀ δ > 0, ∃ (p : Fin N) (Kbar : (Fin N → ℤ) → ℝ) (hKbar : ∀ R ∈ S.reactions, 0 < Kbar R)
      (Ebar : Fin N → ℝ) (n : ℝ → Fin N → ℝ),
      p ≠ 0 ∧
      S.rateDist S.rate Kbar < δ ∧
      (S.withRate Kbar hKbar).SatisfiesDetailedBalance ∧
      (S.withRate Kbar hKbar).IsEnergy Ebar ∧
      Ebar 0 = E₀ 0 ∧
      n 0 = (fun i ↦ Real.exp (-Ebar i)) ∧
      (S.withRate Kbar hKbar).IsSignallingSolution f n ∧
      (∃ t > 0, n t p ≠ Real.exp (-Ebar p)) ∧
      (∀ Nstar : Fin N → ℝ, (S.withRate Kbar hKbar).IsPositiveSteadyState Nstar →
        Nstar p = Real.exp (-Ebar p)) ∧
      ((∀ y ∈ ODE.omegaLimitSet n, ∀ j, 0 < y j) →
        (S.withRate Kbar hKbar).SatisfiesAdaptation f Ebar n p)) := by
  obtain ⟨p, hp_ne, hp0⟩ := hp
  set L : ℕ := S.networkGraph.dist 0 p with hLdef
  by_cases hc : S.responseCoeff E₀ L p ≠ 0
  · left
    have hsig : IsSignal f := hf.2.1
    obtain ⟨m, hm_mem, hm0⟩ := hm
    obtain ⟨n, hn0, hn_sol, _, _⟩ :=
      S.exists_unique_signallingSolution hdb ⟨m, hm_mem, hm0.ne'⟩ hsig
        (n₀ := fun i ↦ Real.exp (-E₀ i)) (fun _ ↦ Real.exp_pos _) hf0.symm
    have hp_layer : p ∈ S.distLayer L :=
      S.mem_distLayer_iff.mpr (hLdef ▸ (hconn 0 p).coe_dist_eq_edist.symm)
    obtain ⟨t, htIoc, hne⟩ := S.exists_response_of_responseCoeff_ne_zero_of_slope hdb hE₀
      hf.1 hf.2.2 hf0 hn_sol hn0 hp_layer hc zero_lt_one
    have hresp_ex : ∃ t > 0, n t p ≠ Real.exp (-E₀ p) := ⟨t, htIoc.1, hne⟩
    refine ⟨p, n, hp_ne, hn0, hn_sol, hresp_ex,
      fun Nstar hN ↦ S.steadyState_product_eq_of_zero hdb hE₀ hp0 hN,
      fun hpers ↦ S.adaptation_of_persistence_and_response' hdb ⟨m, hm_mem, hm0⟩ hE₀ hp_ne hp0 hsig
        hf0 hn_sol hn0 hresp_ex hpers⟩
  · right
    intro δ hδ
    obtain ⟨p', Kbar, hKbar, Ebar, n, hp', hdist, hdb', hEbar, hEbar0, hn0, hn_sol, _, _,
      hresp', hprop2', hadapt'⟩ :=
      S.prop_db_and_adaptation_of_slope hdb hconn hm ⟨p, hp_ne, hp0⟩ hE₀ hf hf0 hδ
    exact ⟨p', Kbar, hKbar, Ebar, n, hp', hdist, hdb', hEbar, hEbar0, hn0, hn_sol, hresp', hprop2',
      hadapt'⟩

end SlopePropDB
end KineticSystem

/-- For any energy $E_0 \in \mathbb{R}^4$ and any `IsScaledAdmissibleSignal c f` with
$f(0) = e^{-E_0(0)}$, `nonMConnectedExample` satisfies adaptation at product `3 : Fin 4`. -/
theorem nonMConnectedExample_satisfiesAdaptation_of_slope (K₁ K₂ K₃ : ℝ) (hK₁ : 0 < K₁)
    (hK₂ : 0 < K₂) (hK₃ : 0 < K₃) (E₀ : Fin 4 → ℝ) {c : ℝ} {f : ℝ → ℝ}
    (hf : IsScaledAdmissibleSignal c f) (hf0 : f 0 = Real.exp (-E₀ 0))
    {n : ℝ → Fin 4 → ℝ}
    (hn : (nonMConnectedExample K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀).IsSignallingSolution f n)
    (hn0 : n 0 = fun i ↦ Real.exp (-E₀ i)) :
    (nonMConnectedExample K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀).SatisfiesAdaptation f E₀ n 3 := by
  let S := nonMConnectedExample K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀
  have hE₀ : S.IsEnergy E₀ := nonMConnectedExample_isEnergy K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀
  have hdb : S.SatisfiesDetailedBalance :=
    (S.isClosed_def.mp (nonMConnectedExample_isClosed K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀)).1
  obtain ⟨E, hE, hn_lim, hE3_eq⟩ :=
    nonMConnectedExample_tendsto_equilibrium K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀ hf.2.1 hn hn0
  have hresp := nonMConnectedExample_responseCoeff_one K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀
  obtain ⟨t, ht, hne⟩ := S.exists_response_of_responseCoeff_ne_zero_of_slope hdb hE₀ hf.1 hf.2.2
    hf0 hn hn0 hresp.1 hresp.2.2.ne' one_pos
  rw [KineticSystem.satisfiesAdaptation_def]
  exact ⟨by decide, hE₀, hf.2.1, hf0, hn0, hn,
    ⟨fun i ↦ Real.exp (-E i), (S.isPositiveSteadyState_iff_exists_isEnergy hdb _).mpr ⟨E, hE, rfl⟩,
      hn_lim, hE3_eq⟩,
    t, ht.1, hne⟩

/-- Uniqueness and adaptation for `nonMConnectedExample` under `IsScaledAdmissibleSignal c f`
for any energy $E_0 \in \mathbb{R}^4$. -/
theorem nonMConnectedExample_exists_unique_satisfiesAdaptation_of_slope (K₁ K₂ K₃ : ℝ)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hK₃ : 0 < K₃) (E₀ : Fin 4 → ℝ) {c : ℝ} {f : ℝ → ℝ}
    (hf : IsScaledAdmissibleSignal c f) (hf0 : f 0 = Real.exp (-E₀ 0)) :
    let S := nonMConnectedExample K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀
    ∃ n : ℝ → Fin 4 → ℝ, n 0 = (fun i ↦ Real.exp (-E₀ i)) ∧ S.SatisfiesAdaptation f E₀ n 3 ∧
      ∀ n' : ℝ → Fin 4 → ℝ, n' 0 = (fun i ↦ Real.exp (-E₀ i)) →
        S.IsSignallingSolution f n' → ∀ t ≥ 0, n' t = n t := by
  intro S
  have hdb : S.SatisfiesDetailedBalance :=
    (S.isClosed_def.mp (nonMConnectedExample_isClosed K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀)).1
  have hm0 : ∃ m ∈ S.conservationSpace, m 0 ≠ 0 :=
    ⟨![1, 1, 1, 1],
      (nonMConnectedExample_mem_conservationSpace_iff K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀).mpr ⟨rfl, rfl⟩,
      by simp⟩
  obtain ⟨n, hn0, hsol, _, huniq⟩ := S.exists_unique_signallingSolution hdb hm0
    hf.2.1 (n₀ := fun i ↦ Real.exp (-E₀ i)) (fun _ ↦ Real.exp_pos _) hf0.symm
  exact ⟨n, hn0, nonMConnectedExample_satisfiesAdaptation_of_slope K₁ K₂ K₃ hK₁ hK₂ hK₃ E₀ hf hf0
    hsol hn0, huniq⟩

/-! ## Open Adaptation Network and Joint Intended-Domain Non-Vacuity Witnesses -/

/-- Genuine 3-species open connected detailed-balanced network $(1) \leftrightarrows (2)$ and
$(1) \leftrightarrows (2) + (3)$ with unit rates: $\mathcal{M} = \mathrm{span}\{(1, 1, 0)^T\}$,
so $m(0) > 0$ holds and product species $p = 2$ has $m(2) = 0$ for all $m \in \mathcal{M}$. -/
def openAdaptationExample : KineticSystem 3 where
  reactions := {![-1, 1, 0], ![1, -1, 0], ![-1, 1, 1], ![1, -1, -1]}
  rate := fun _ ↦ 1
  reactions_nonempty := ⟨![-1, 1, 0], by simp⟩
  ne_zero_of_mem := by
    intro R hR heq; have h0 : R 0 = 0 := congrFun heq 0
    simp only [Finset.mem_insert, Finset.mem_singleton] at hR
    rcases hR with rfl | rfl | rfl | rfl <;> norm_num at h0
  species_active := fun i ↦ ⟨![-1, 1, 1], by simp, by fin_cases i <;> decide⟩
  rate_pos := fun _ _ ↦ zero_lt_one

/-- `openAdaptationExample` is a bidirectional kinetic system. -/
theorem openAdaptationExample_isBidirectional : openAdaptationExample.IsBidirectional := by
  rw [KineticSystem.isBidirectional_def]; intro R hR
  simp only [openAdaptationExample, Finset.mem_insert, Finset.mem_singleton] at hR ⊢
  rcases hR with rfl | rfl | rfl | rfl
  exacts [Or.inr (Or.inl (by ext i; fin_cases i <;> rfl)),
    Or.inl (by ext i; fin_cases i <;> rfl),
    Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> rfl))),
    Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> rfl)))]

/-- Any vector `E` with `E 0 = E 1` and `E 2 = 0` is an energy of `openAdaptationExample`. -/
theorem openAdaptationExample_isEnergy_of {E : Fin 3 → ℝ} (h01 : E 0 = E 1) (h2 : E 2 = 0) :
    openAdaptationExample.IsEnergy E := by
  rw [openAdaptationExample.isEnergy_def]; intro R hR
  have hmem := openAdaptationExample.reducedReactions_subset hR
  simp only [openAdaptationExample, Finset.mem_insert, Finset.mem_singleton] at hmem
  rw [openAdaptationExample.reactionEnergy_def]
  have hr1 : openAdaptationExample.rate (-R) = 1 := rfl
  have hr2 : openAdaptationExample.rate R = 1 := rfl
  rw [hr1, hr2, div_one, Real.log_one]
  rcases hmem with rfl | rfl | rfl | rfl <;>
  · simp [Fin.sum_univ_three, h01, h2]

/-- `openAdaptationExample` satisfies detailed balance. -/
theorem openAdaptationExample_satisfiesDetailedBalance :
    openAdaptationExample.SatisfiesDetailedBalance :=
  openAdaptationExample.satisfiesDetailedBalance_of_isEnergy openAdaptationExample_isBidirectional
    (openAdaptationExample_isEnergy_of (E := 0) rfl rfl)

/-- The species interaction graph of `openAdaptationExample` is connected. -/
theorem openAdaptationExample_connected :
    openAdaptationExample.networkGraph.Connected := ⟨fun i j ↦ by
  by_cases hij : i = j
  · subst hij; exact SimpleGraph.Reachable.refl i
  · refine SimpleGraph.Adj.reachable ((openAdaptationExample.networkGraph_adj_iff i j).mpr
      ⟨hij, ![-1, 1, 1], by simp [openAdaptationExample], ?_⟩)
    fin_cases i <;> fin_cases j <;> decide⟩

theorem mem_conservationSpace_openAdaptationExample_iff {m : Fin 3 → ℝ} :
    m ∈ openAdaptationExample.conservationSpace ↔ m 0 = m 1 ∧ m 2 = 0 := by
  rw [KineticSystem.mem_conservationSpace_iff]; constructor
  · intro hm
    have h1 := hm ![-1, 1, 0] (by simp [openAdaptationExample])
    have h2 := hm ![-1, 1, 1] (by simp [openAdaptationExample])
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two] at h1 h2
    norm_num at h1 h2; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h01, h2⟩ R hR
    simp only [openAdaptationExample, Finset.mem_insert, Finset.mem_singleton] at hR
    rcases hR with rfl | rfl | rfl | rfl <;>
    · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two]; norm_num; linarith

private lemma initialSet_min_lt_finalSet_min' {N : ℕ} {R : Fin N → ℤ} (i₀ : Fin N)
    (hi₀ : R i₀ < 0) (hgt : ∀ j : Fin N, 0 < R j → i₀ < j) :
    (initialSet R).min < (finalSet R).min := by
  have hi₀_mem : i₀ ∈ initialSet R := mem_initialSet.mpr hi₀
  obtain ⟨a, ha⟩ := Finset.min_of_nonempty ⟨i₀, hi₀_mem⟩
  have hale : a ≤ i₀ := Finset.min_le_of_eq hi₀_mem ha
  rw [ha]
  cases hf : (finalSet R).min with
  | top => exact WithTop.coe_lt_top a
  | coe b =>
    exact WithTop.coe_lt_coe.mpr
      (lt_of_le_of_lt hale (hgt b (mem_finalSet.mp (Finset.mem_of_min hf))))

private lemma openAdaptationExample_noBoundaryEquilibria_of
    {S' : KineticSystem 3} (hS' : S'.reactions = openAdaptationExample.reactions)
    {E' : Fin 3 → ℝ} (hE' : S'.IsEnergy E')
    {nbar : ℝ} (hnbar : 0 < nbar) :
    ∀ y : Fin 3 → ℝ, (∀ j, 0 ≤ y j) → y 0 = nbar →
      (∀ R ∈ S'.reducedReactions, S'.reactionFlux R y = 0) →
      (∀ m' ∈ S'.conservationSpace, m' 0 = 0 → m' ⬝ᵥ y = m' ⬝ᵥ fun i ↦ Real.exp (-E' i)) →
      ∀ j, 0 < y j := by
  have hbi : S'.IsBidirectional := by
    rw [KineticSystem.isBidirectional_def]; intro R hR; rw [hS'] at hR ⊢
    exact (openAdaptationExample.isBidirectional_def.mp openAdaptationExample_isBidirectional) R hR
  have hR₁ : (![-1, 1, 0] : Fin 3 → ℤ) ∈ S'.reducedReactions := by
    rw [S'.mem_reducedReactions_iff, hS']
    exact ⟨by simp [openAdaptationExample],
      Or.inr (initialSet_min_lt_finalSet_min' 0 (by decide) (by decide))⟩
  have hR₂ : (![-1, 1, 1] : Fin 3 → ℤ) ∈ S'.reducedReactions := by
    rw [S'.mem_reducedReactions_iff, hS']
    exact ⟨by simp [openAdaptationExample],
      Or.inr (initialSet_min_lt_finalSet_min' 0 (by decide) (by decide))⟩
  intro y _ hy0 hflux _
  have hf1 := hflux ![-1, 1, 0] hR₁
  have hf2 := hflux ![-1, 1, 1] hR₂
  rw [S'.reactionFlux_eq_of_isEnergy hbi hE' hR₁, reactantMonomial_eq_prod_univ,
    productMonomial_eq_prod_univ] at hf1
  rw [S'.reactionFlux_eq_of_isEnergy hbi hE' hR₂, reactantMonomial_eq_prod_univ,
    productMonomial_eq_prod_univ] at hf2
  have hw1 : 0 < S'.rate ![-1, 1, 0] * KineticSystem.energyWeight ![-1, 1, 0] E' :=
    mul_pos (S'.rate_pos _ (S'.reducedReactions_subset hR₁)) (KineticSystem.energyWeight_pos _ _)
  have hw2 : 0 < S'.rate ![-1, 1, 1] * KineticSystem.energyWeight ![-1, 1, 1] E' :=
    mul_pos (S'.rate_pos _ (S'.reducedReactions_subset hR₂)) (KineticSystem.energyWeight_pos _ _)
  have hrel1 : y 0 * Real.exp (E' 0) = y 1 * Real.exp (E' 1) := by
    have h0 := (mul_eq_zero.mp hf1).resolve_left hw1.ne'
    simp only [Fin.prod_univ_three] at h0; norm_num at h0; linarith
  have hrel2 : y 0 * Real.exp (E' 0) = y 1 * Real.exp (E' 1) * (y 2 * Real.exp (E' 2)) := by
    have h0 := (mul_eq_zero.mp hf2).resolve_left hw2.ne'
    simp only [Fin.prod_univ_three] at h0; norm_num at h0; linarith
  have hy0_pos : 0 < y 0 := hy0 ▸ hnbar
  have hy1_pos : 0 < y 1 := by
    have hpos : 0 < y 0 * Real.exp (E' 0) := mul_pos hy0_pos (Real.exp_pos _)
    rw [hrel1] at hpos; exact pos_of_mul_pos_left hpos (Real.exp_pos _).le
  have hprod0 : 0 < y 0 * Real.exp (E' 0) := mul_pos hy0_pos (Real.exp_pos _)
  have hy2e : y 2 * Real.exp (E' 2) = 1 := by
    rw [← hrel1] at hrel2
    have hmul : y 0 * Real.exp (E' 0) * (1 - y 2 * Real.exp (E' 2)) = 0 := by linarith
    have h1 : 1 - y 2 * Real.exp (E' 2) = 0 := (mul_eq_zero.mp hmul).resolve_left hprod0.ne'
    linarith
  have hy2_pos : 0 < y 2 := by
    have hpos : 0 < y 2 * Real.exp (E' 2) := by rw [hy2e]; exact one_pos
    exact pos_of_mul_pos_left hpos (Real.exp_pos _).le
  intro j; fin_cases j <;> assumption

/-- Joint non-vacuity witness for `prop_signalling_convergence`: on `openAdaptationExample` with
non-constant `IsSignal` $f(0) = 1 \to 2$, the unique global positive signalling solution $n$ has
strictly positive $\omega$-limit set and satisfies every conclusion. -/
theorem nonvacuity_prop_signalling_convergence :
    let S := openAdaptationExample
    let f := exampleSignal 1 2
    let n₀ : Fin 3 → ℝ := ![1, 1, 1]
    ∃ n : ℝ → Fin 3 → ℝ, ∃ E : Fin 3 → ℝ, ∃ Jbar : ℝ,
      S.SatisfiesDetailedBalance ∧
      (∃ m ∈ S.conservationSpace, m 0 ≠ 0) ∧
      IsSignal f ∧
      Tendsto f atTop (𝓝 (2 : ℝ)) ∧
      (∀ j, 0 < n₀ j) ∧
      S.IsSignallingSolution f n ∧
      n 0 = n₀ ∧
      (∀ y ∈ ODE.omegaLimitSet n, ∀ j, 0 < y j) ∧
      S.IsEnergy E ∧
      Tendsto n atTop (𝓝 (fun i ↦ Real.exp (-E i))) ∧
      Tendsto (fun T ↦ ∫ s in (0 : ℝ)..T, S.externalFlux f n s) atTop (𝓝 Jbar) ∧
      (∀ m ∈ S.conservationSpace, m ⬝ᵥ (fun i ↦ Real.exp (-E i)) - m ⬝ᵥ n₀ = m 0 * Jbar) ∧
      Real.exp (-E 0) = 2 := by
  intro S f n₀
  have hdb := openAdaptationExample_satisfiesDetailedBalance
  have hE0 : S.IsEnergy 0 := openAdaptationExample_isEnergy_of (E := 0) rfl rfl
  have hm0 : ∃ m ∈ S.conservationSpace, m 0 ≠ 0 :=
    ⟨![1, 1, 0], mem_conservationSpace_openAdaptationExample_iff.mpr ⟨rfl, rfl⟩, by simp⟩
  have hsig : IsSignal f := isSignal_exampleSignal one_pos zero_lt_two
  have hflim : Tendsto f atTop (𝓝 (2 : ℝ)) := tendsto_exampleSignal_atTop one_pos zero_lt_two
  have hn₀_pos : ∀ j : Fin 3, 0 < n₀ j := fun j ↦ by fin_cases j <;> norm_num [n₀]
  obtain ⟨n, hn0, hn_sol, _, _⟩ := S.exists_unique_signallingSolution hdb hm0 hsig (n₀ := n₀)
    hn₀_pos (by simp [f, n₀])
  have hnoBdry : ∀ y : Fin 3 → ℝ, (∀ j, 0 ≤ y j) → y 0 = 2 →
      (∀ R ∈ S.reducedReactions, S.reactionFlux R y = 0) →
      (∀ m' ∈ S.conservationSpace, m' 0 = 0 → m' ⬝ᵥ y = m' ⬝ᵥ n₀) → ∀ j, 0 < y j := by
    intro y hy_nn hy0 hflux hcons
    refine openAdaptationExample_noBoundaryEquilibria_of rfl hE0 zero_lt_two y hy_nn hy0 hflux
      fun m' hm' hm'0 ↦ (hcons m' hm' hm'0).trans ?_
    congr 1; ext j; fin_cases j <;> simp [n₀]
  obtain ⟨E, Jbar, hE, hn_lim, hJ, hbal, hE_zero, _⟩ :=
    S.prop_signalling_convergence_of_noBoundaryEquilibria hdb hm0 hsig hflim hn₀_pos hn_sol hn0
      hnoBdry
  have hpers : ∀ y ∈ ODE.omegaLimitSet n, ∀ j, 0 < y j := by
    intro y hy j
    rw [ODE.omegaLimitSet_eq_singleton_of_tendsto hn_lim, Set.mem_singleton_iff] at hy
    subst hy; exact Real.exp_pos _
  exact ⟨n, E, Jbar, hdb, hm0, hsig, hflim, hn₀_pos, hn_sol, hn0, hpers, hE, hn_lim, hJ, hbal,
    hE_zero⟩

/-- Joint non-vacuity witness for `thm_reaction`: on `genericResponseExample` at the fine-tuned
energy $E = (-1, 0, 0, 0)$ (where unperturbed $c_{2,3} = 0$), `thm_reaction` produces a
$\delta$-close detailed-balanced system and `exampleAdmissibleSignal (exp 1) 2` drives a genuine
global response at product `3`. -/
theorem nonvacuity_thm_reaction :
    let E : Fin 4 → ℝ := ![-1, 0, 0, 0]
    let S := genericResponseExample 1 1 zero_lt_one zero_lt_one E
    let f := exampleAdmissibleSignal (Real.exp 1) 2
    ∃ (Kbar : (Fin 4 → ℤ) → ℝ) (hKbar : ∀ R ∈ S.reactions, 0 < Kbar R)
      (Ebar : Fin 4 → ℝ) (n : ℝ → Fin 4 → ℝ),
      S.SatisfiesDetailedBalance ∧ S.IsEnergy E ∧ S.networkGraph.Reachable 0 3 ∧
      S.responseCoeff E 2 3 = 0 ∧
      S.rateDist S.rate Kbar < (1 / 2 : ℝ) ∧
      (S.withRate Kbar hKbar).SatisfiesDetailedBalance ∧
      (S.withRate Kbar hKbar).IsEnergy Ebar ∧
      Ebar 0 = -1 ∧
      IsAdmissibleSignal f ∧ f 0 = Real.exp (-Ebar 0) ∧
      (S.withRate Kbar hKbar).IsSignallingSolution f n ∧
      n 0 = (fun i ↦ Real.exp (-Ebar i)) ∧
      ∃ t ∈ Set.Ioc (0 : ℝ) 1, n t 3 ≠ Real.exp (-Ebar 3) := by
  intro E S f
  have hdb := genericResponseExample_satisfiesDetailedBalance 1 1 zero_lt_one zero_lt_one E
  have hE := genericResponseExample_isEnergy 1 1 zero_lt_one zero_lt_one E
  have hconn := (genericResponseExample_connected 1 1 zero_lt_one zero_lt_one E).1 0 3
  have hc0 : S.responseCoeff E 2 3 = 0 := by
    rw [genericResponseExample_responseCoeff_two]; simp [E]
  obtain ⟨Kbar, hKbar, Ebar, hdist, hdb_bar, hEbar, hEbar0, _, hresp⟩ :=
    S.thm_reaction hdb hE hconn (by decide) (by norm_num : (0 : ℝ) < 1 / 2)
  have hf : IsAdmissibleSignal f :=
    isAdmissibleSignal_exampleAdmissibleSignal (Real.one_lt_exp_iff.mpr one_pos) zero_lt_two
  have hf0 : f 0 = Real.exp (-Ebar 0) := by
    simp [f, exampleAdmissibleSignal_zero, hEbar0, E]
  obtain ⟨m, hm_mem, hm0⟩ :=
    genericResponseExample_exists_conservation_signal_ne_zero 1 1 zero_lt_one zero_lt_one E
  obtain ⟨n, hn0, hn_sol, _, _⟩ := (S.withRate Kbar hKbar).exists_unique_signallingSolution hdb_bar
    ⟨m, (S.conservationSpace_withRate Kbar hKbar).symm ▸ hm_mem, hm0⟩
    ((isAdmissibleSignal_def f).mp hf).1 (n₀ := fun i ↦ Real.exp (-Ebar i))
    (fun _ ↦ Real.exp_pos _) hf0.symm
  obtain ⟨t, htIoc, hne⟩ := hresp f n hf hf0 hn_sol hn0 1 zero_lt_one
  exact ⟨Kbar, hKbar, Ebar, n, hdb, hE, hconn, hc0, hdist, hdb_bar, hEbar, hEbar0, hf, hf0,
    hn_sol, hn0, t, htIoc, hne⟩

/-- Joint non-vacuity witness for `thm_reaction_of_slope` at zero energy $E = 0$ (where
`IsAdmissibleSignal` would be vacuous). -/
theorem nonvacuity_thm_reaction_of_slope :
    let E : Fin 4 → ℝ := 0
    let S := genericResponseExample 1 1 zero_lt_one zero_lt_one E
    let f := exampleScaledSignal 1 2 (1 / 2)
    ∃ (Kbar : (Fin 4 → ℤ) → ℝ) (hKbar : ∀ R ∈ S.reactions, 0 < Kbar R)
      (Ebar : Fin 4 → ℝ) (n : ℝ → Fin 4 → ℝ),
      S.rateDist S.rate Kbar < (1 / 2 : ℝ) ∧
      (S.withRate Kbar hKbar).SatisfiesDetailedBalance ∧
      (S.withRate Kbar hKbar).IsEnergy Ebar ∧
      Ebar 0 = 0 ∧
      IsScaledAdmissibleSignal (1 / 2) f ∧ f 0 = Real.exp (-Ebar 0) ∧
      (S.withRate Kbar hKbar).IsSignallingSolution f n ∧
      n 0 = (fun i ↦ Real.exp (-Ebar i)) ∧
      ∃ t ∈ Set.Ioc (0 : ℝ) 1, n t 3 ≠ Real.exp (-Ebar 3) := by
  intro E S f
  have hdb := genericResponseExample_satisfiesDetailedBalance 1 1 zero_lt_one zero_lt_one E
  have hE := genericResponseExample_isEnergy 1 1 zero_lt_one zero_lt_one E
  have hconn := (genericResponseExample_connected 1 1 zero_lt_one zero_lt_one E).1 0 3
  obtain ⟨Kbar, hKbar, Ebar, hdist, hdb_bar, hEbar, hEbar0, _, hresp⟩ :=
    S.thm_reaction_of_slope hdb hE hconn (by decide) (by norm_num : (0 : ℝ) < 1 / 2)
  have hf : IsScaledAdmissibleSignal (1 / 2) f := isScaledAdmissibleSignal_exampleScaledSignal
    one_pos zero_lt_two (by norm_num) (by rw [abs_of_pos (by norm_num)]; norm_num)
  have hf0 : f 0 = Real.exp (-Ebar 0) := by simp [f, exampleScaledSignal_zero, hEbar0, E]
  obtain ⟨m, hm_mem, hm0⟩ :=
    genericResponseExample_exists_conservation_signal_ne_zero 1 1 zero_lt_one zero_lt_one E
  obtain ⟨n, hn0, hn_sol, _, _⟩ := (S.withRate Kbar hKbar).exists_unique_signallingSolution hdb_bar
    ⟨m, (S.conservationSpace_withRate Kbar hKbar).symm ▸ hm_mem, hm0⟩ hf.2.1
    (n₀ := fun i ↦ Real.exp (-Ebar i)) (fun _ ↦ Real.exp_pos _) hf0.symm
  obtain ⟨t, htIoc, hne⟩ := hresp (1 / 2) f n (by norm_num) hf.2.2 hf0 hn_sol hn0 1 zero_lt_one
  exact ⟨Kbar, hKbar, Ebar, n, hdist, hdb_bar, hEbar, hEbar0, hf, hf0, hn_sol, hn0, t, htIoc, hne⟩

/-- Joint non-vacuity witness for `prop_db_and_adaptation`: on `openAdaptationExample` at
$E_0 = (-1, -1, 0)$ with `exampleAdmissibleSignal (exp 1) 2`, all hypotheses hold jointly and
persistence holds automatically, yielding full `SatisfiesAdaptation` at product `2`. -/
theorem nonvacuity_prop_db_and_adaptation :
    let S := openAdaptationExample
    let f := exampleAdmissibleSignal (Real.exp 1) 2
    ∃ (p : Fin 3) (Kbar : (Fin 3 → ℤ) → ℝ) (hKbar : ∀ R ∈ S.reactions, 0 < Kbar R)
      (Ebar : Fin 3 → ℝ) (n : ℝ → Fin 3 → ℝ),
      p ≠ 0 ∧ S.rateDist S.rate Kbar < (1 / 2 : ℝ) ∧
      (S.withRate Kbar hKbar).SatisfiesDetailedBalance ∧
      (S.withRate Kbar hKbar).IsEnergy Ebar ∧
      Ebar 0 = -1 ∧
      (S.withRate Kbar hKbar).SatisfiesAdaptation f Ebar n p := by
  intro S f
  let E₀ : Fin 3 → ℝ := ![-1, -1, 0]
  have hdb := openAdaptationExample_satisfiesDetailedBalance
  have hconn := openAdaptationExample_connected
  have hm : ∃ m ∈ S.conservationSpace, 0 < m 0 :=
    ⟨![1, 1, 0], mem_conservationSpace_openAdaptationExample_iff.mpr ⟨rfl, rfl⟩, zero_lt_one⟩
  have hp : ∃ p : Fin 3, p ≠ 0 ∧ ∀ m ∈ S.conservationSpace, m p = 0 :=
    ⟨2, by decide, fun m hm' ↦ (mem_conservationSpace_openAdaptationExample_iff.mp hm').2⟩
  have hE₀ : S.IsEnergy E₀ := openAdaptationExample_isEnergy_of rfl rfl
  have hf : IsAdmissibleSignal f :=
    isAdmissibleSignal_exampleAdmissibleSignal (Real.one_lt_exp_iff.mpr one_pos) zero_lt_two
  have hf0 : f 0 = Real.exp (-E₀ 0) := by simp [f, exampleAdmissibleSignal_zero, E₀]
  obtain ⟨p, Kbar, hKbar, Ebar, n, hp_ne, hdist, hdb_bar, hEbar, hEbar0, hn0, hn_sol, _, _, _, _,
    hadapt⟩ := S.prop_db_and_adaptation hdb hconn hm hp hE₀ hf hf0 (by norm_num : (0 : ℝ) < 1 / 2)
  have hm_bar : ∃ m ∈ (S.withRate Kbar hKbar).conservationSpace, m 0 ≠ 0 :=
    ⟨![1, 1, 0], (S.conservationSpace_withRate Kbar hKbar).symm ▸
      mem_conservationSpace_openAdaptationExample_iff.mpr ⟨rfl, rfl⟩, by simp⟩
  have hflim : Tendsto f atTop (𝓝 (2 : ℝ)) :=
    tendsto_exampleAdmissibleSignal_atTop (Real.one_lt_exp_iff.mpr one_pos) zero_lt_two
  obtain ⟨_, _, _, hn_lim, _, _, _, _⟩ :=
    (S.withRate Kbar hKbar).prop_signalling_convergence_of_noBoundaryEquilibria hdb_bar hm_bar
      ((isAdmissibleSignal_def f).mp hf).1 hflim (fun _ ↦ Real.exp_pos _) hn_sol hn0
      (openAdaptationExample_noBoundaryEquilibria_of (S.withRate_reactions Kbar hKbar) hEbar
        zero_lt_two)
  have hpers : ∀ y ∈ ODE.omegaLimitSet n, ∀ j, 0 < y j := by
    intro y hy j; rw [ODE.omegaLimitSet_eq_singleton_of_tendsto hn_lim, Set.mem_singleton_iff] at hy
    subst hy; exact Real.exp_pos _
  exact ⟨p, Kbar, hKbar, Ebar, n, hp_ne, hdist, hdb_bar, hEbar, hEbar0, hadapt hpers⟩

/-- Joint non-vacuity witness for `prop_db_and_adaptation_of_slope` at $E_0 = 0$ with
`exampleScaledSignal 1 2 (1 / 2)`. -/
theorem nonvacuity_prop_db_and_adaptation_of_slope :
    let S := openAdaptationExample
    let f := exampleScaledSignal 1 2 (1 / 2)
    ∃ (p : Fin 3) (Kbar : (Fin 3 → ℤ) → ℝ) (hKbar : ∀ R ∈ S.reactions, 0 < Kbar R)
      (Ebar : Fin 3 → ℝ) (n : ℝ → Fin 3 → ℝ),
      p ≠ 0 ∧ S.rateDist S.rate Kbar < (1 / 2 : ℝ) ∧
      (S.withRate Kbar hKbar).SatisfiesDetailedBalance ∧
      (S.withRate Kbar hKbar).IsEnergy Ebar ∧
      Ebar 0 = 0 ∧
      (S.withRate Kbar hKbar).SatisfiesAdaptation f Ebar n p := by
  intro S f
  let E₀ : Fin 3 → ℝ := 0
  have hdb := openAdaptationExample_satisfiesDetailedBalance
  have hconn := openAdaptationExample_connected
  have hm : ∃ m ∈ S.conservationSpace, 0 < m 0 :=
    ⟨![1, 1, 0], mem_conservationSpace_openAdaptationExample_iff.mpr ⟨rfl, rfl⟩, zero_lt_one⟩
  have hp : ∃ p : Fin 3, p ≠ 0 ∧ ∀ m ∈ S.conservationSpace, m p = 0 :=
    ⟨2, by decide, fun m hm' ↦ (mem_conservationSpace_openAdaptationExample_iff.mp hm').2⟩
  have hE₀ : S.IsEnergy E₀ := openAdaptationExample_isEnergy_of (E := 0) rfl rfl
  have hf : IsScaledAdmissibleSignal (1 / 2) f := isScaledAdmissibleSignal_exampleScaledSignal
    one_pos zero_lt_two (by norm_num) (by rw [abs_of_pos (by norm_num)]; norm_num)
  have hf0 : f 0 = Real.exp (-E₀ 0) := by simp [f, exampleScaledSignal_zero, E₀]
  obtain ⟨p, Kbar, hKbar, Ebar, n, hp_ne, hdist, hdb_bar, hEbar, hEbar0, hn0, hn_sol, _, _, _, _,
    hadapt⟩ :=
    S.prop_db_and_adaptation_of_slope hdb hconn hm hp hE₀ hf hf0 (by norm_num : (0 : ℝ) < 1 / 2)
  have hm_bar : ∃ m ∈ (S.withRate Kbar hKbar).conservationSpace, m 0 ≠ 0 :=
    ⟨![1, 1, 0], (S.conservationSpace_withRate Kbar hKbar).symm ▸
      mem_conservationSpace_openAdaptationExample_iff.mpr ⟨rfl, rfl⟩, by simp⟩
  have hflim : Tendsto f atTop (𝓝 (2 : ℝ)) := tendsto_exampleScaledSignal_atTop one_pos zero_lt_two
    (by rw [abs_of_pos (by norm_num)]; norm_num)
  obtain ⟨_, _, _, hn_lim, _, _, _, _⟩ :=
    (S.withRate Kbar hKbar).prop_signalling_convergence_of_noBoundaryEquilibria hdb_bar hm_bar
      hf.2.1 hflim (fun _ ↦ Real.exp_pos _) hn_sol hn0
      (openAdaptationExample_noBoundaryEquilibria_of (S.withRate_reactions Kbar hKbar) hEbar
        zero_lt_two)
  have hpers : ∀ y ∈ ODE.omegaLimitSet n, ∀ j, 0 < y j := by
    intro y hy j; rw [ODE.omegaLimitSet_eq_singleton_of_tendsto hn_lim, Set.mem_singleton_iff] at hy
    subst hy; exact Real.exp_pos _
  exact ⟨p, Kbar, hKbar, Ebar, n, hp_ne, hdist, hdb_bar, hEbar, hEbar0, hadapt hpers⟩

/-- Joint non-vacuity witness for closed $\mathcal{M}$-connected non-adaptation: on
`threeSpeciesChain`, `thm_no_adaptation_in_closed_systems` yields a closed rate perturbation
$(K_\delta, \overline{E})$ together with a concrete `IsSignal` $f$ and unique global positive
trajectory $n$ failing `SatisfiesAdaptation` at product `2`. -/
theorem nonvacuity_thm_no_adaptation_in_closed_systems :
    ∃ (Kδ : (Fin 3 → ℤ) → ℝ) (hKδ : ∀ R ∈ threeSpeciesChain.reactions, 0 < Kδ R)
      (Ebar : Fin 3 → ℝ) (f : ℝ → ℝ) (n : ℝ → Fin 3 → ℝ),
      threeSpeciesChain.IsClosed ∧
      threeSpeciesChain.IsPairwiseMConnected ∧
      threeSpeciesChain.rateDist threeSpeciesChain.rate Kδ < 1 ∧
      (threeSpeciesChain.withRate Kδ hKδ).IsClosed ∧
      (threeSpeciesChain.withRate Kδ hKδ).IsEnergy Ebar ∧
      IsSignal f ∧ f 0 = Real.exp (-Ebar 0) ∧
      n 0 = (fun i ↦ Real.exp (-Ebar i)) ∧
      (threeSpeciesChain.withRate Kδ hKδ).IsSignallingSolution f n ∧
      (∀ t ≥ 0, ∀ j, 0 < n t j) ∧
      ¬ (threeSpeciesChain.withRate Kδ hKδ).SatisfiesAdaptation f Ebar n 2 := by
  obtain ⟨hclosed, hpw, _, _⟩ := threeSpeciesChain_closed_pairwiseMConnected
  obtain ⟨hdb, hcons, _⟩ := (threeSpeciesChain.isClosed_def).mp hclosed
  obtain ⟨E₀, hE₀⟩ := threeSpeciesChain.exists_isEnergy_of_detailedBalance hdb
  have hres := threeSpeciesChain.thm_no_adaptation_in_closed_systems hpw 2
  have hnot : ¬ ¬ threeSpeciesChain.IsClosed := not_not.mpr hclosed
  obtain ⟨Kδ, hKδ, Ebar, ε, hdist, hclδ, hEbar, hε, hno⟩ := hres.resolve_left hnot E₀ hE₀ 1 one_pos
  let Sδ := threeSpeciesChain.withRate Kδ hKδ
  let nbar : ℝ := Real.exp (-Ebar 0) + min (ε / 2) (Real.exp (-Ebar 0) / 2)
  have hnbar_pos : 0 < nbar := add_pos (Real.exp_pos _) (lt_min (half_pos hε)
    (half_pos (Real.exp_pos _)))
  have hnbar_Ioo : nbar ∈ Set.Ioo (Real.exp (-Ebar 0) - ε) (Real.exp (-Ebar 0) + ε) := by
    have hmin_pos : 0 < min (ε / 2) (Real.exp (-Ebar 0) / 2) :=
      lt_min (half_pos hε) (half_pos (Real.exp_pos _))
    have hmin_lt : min (ε / 2) (Real.exp (-Ebar 0) / 2) < ε :=
      (min_le_left _ _).trans_lt (half_lt_self hε)
    exact ⟨by linarith, by linarith⟩
  have hnbar_ne : nbar ≠ Real.exp (-Ebar 0) := by
    have hmin_pos : 0 < min (ε / 2) (Real.exp (-Ebar 0) / 2) :=
      lt_min (half_pos hε) (half_pos (Real.exp_pos _))
    linarith
  let f := exampleSignal (Real.exp (-Ebar 0)) nbar
  have hsig : IsSignal f := isSignal_exampleSignal (Real.exp_pos _) hnbar_pos
  have hf0 : f 0 = Real.exp (-Ebar 0) := exampleSignal_zero _ _
  have hf_lim : Tendsto f atTop (𝓝 nbar) :=
    tendsto_exampleSignal_atTop (Real.exp_pos _) hnbar_pos
  obtain ⟨m, hm_mem, hm_pos⟩ := (threeSpeciesChain.isConservative_def).mp hcons
  have hdbδ : Sδ.SatisfiesDetailedBalance := (Sδ.isClosed_def.mp hclδ).1
  obtain ⟨n, hn0, hn_sol, hn_pos, _⟩ := Sδ.exists_unique_signallingSolution hdbδ
    ⟨m, (threeSpeciesChain.conservationSpace_withRate Kδ hKδ).symm ▸ hm_mem, (hm_pos 0).ne'⟩ hsig
    (n₀ := fun i ↦ Real.exp (-Ebar i)) (fun _ ↦ Real.exp_pos _) hf0.symm
  exact ⟨Kδ, hKδ, Ebar, f, n, hclosed, hpw, hdist, hclδ, hEbar, hsig, hf0, hn0, hn_sol, hn_pos,
    hno nbar hnbar_Ioo hnbar_ne f n hsig hf0 hf_lim⟩

/-- Joint non-vacuity witness for `genericResponseExample_exists_response` and
`nonMConnectedExample_exists_unique_satisfiesAdaptation` (including its scaled-slope variant). -/
theorem nonvacuity_examples_3_2_and_3_4 :
    (let E : Fin 4 → ℝ := ![-1, 0, 1, 0]
     let S := genericResponseExample 1 1 zero_lt_one zero_lt_one E
     let f := exampleAdmissibleSignal (Real.exp 1) 2
     ∃ n : ℝ → Fin 4 → ℝ,
       IsAdmissibleSignal f ∧ f 0 = Real.exp (-E 0) ∧
       S.IsSignallingSolution f n ∧ n 0 = (fun i ↦ Real.exp (-E i)) ∧
       ∃ t > 0, n t 3 ≠ Real.exp (-E 3)) ∧
    (let E₀ : Fin 4 → ℝ := ![-1, 0, 0, 0]
     let S := nonMConnectedExample 1 1 1 zero_lt_one zero_lt_one zero_lt_one E₀
     let f := exampleAdmissibleSignal (Real.exp 1) 2
     ∃ n : ℝ → Fin 4 → ℝ, n 0 = (fun i ↦ Real.exp (-E₀ i)) ∧ S.SatisfiesAdaptation f E₀ n 3) ∧
    (let E₀ : Fin 4 → ℝ := 0
     let S := nonMConnectedExample 1 1 1 zero_lt_one zero_lt_one zero_lt_one E₀
     let f := exampleScaledSignal 1 2 (1 / 2)
     ∃ n : ℝ → Fin 4 → ℝ, n 0 = (fun i ↦ Real.exp (-E₀ i)) ∧ S.SatisfiesAdaptation f E₀ n 3) := by
  refine ⟨?_, ?_, ?_⟩
  · intro E S f
    have hdb := genericResponseExample_satisfiesDetailedBalance 1 1 zero_lt_one zero_lt_one E
    have hf : IsAdmissibleSignal f :=
      isAdmissibleSignal_exampleAdmissibleSignal (Real.one_lt_exp_iff.mpr one_pos) zero_lt_two
    have hf0 : f 0 = Real.exp (-E 0) := by simp [f, exampleAdmissibleSignal_zero, E]
    obtain ⟨m, hm_mem, hm0⟩ :=
      genericResponseExample_exists_conservation_signal_ne_zero 1 1 zero_lt_one zero_lt_one E
    obtain ⟨n, hn0, hn_sol, _, _⟩ := S.exists_unique_signallingSolution hdb ⟨m, hm_mem, hm0⟩
      ((isAdmissibleSignal_def f).mp hf).1 (n₀ := fun i ↦ Real.exp (-E i))
      (fun _ ↦ Real.exp_pos _) hf0.symm
    have hne12 : E 1 ≠ E 2 := by simp [E]
    exact ⟨n, hf, hf0, hn_sol, hn0,
      genericResponseExample_exists_response 1 1 zero_lt_one zero_lt_one hne12 hf hf0 hn_sol hn0⟩
  · intro E₀ S f
    have hf : IsAdmissibleSignal f :=
      isAdmissibleSignal_exampleAdmissibleSignal (Real.one_lt_exp_iff.mpr one_pos) zero_lt_two
    have hf0 : f 0 = Real.exp (-E₀ 0) := by simp [f, exampleAdmissibleSignal_zero, E₀]
    obtain ⟨n, hn0, hadapt, _⟩ := nonMConnectedExample_exists_unique_satisfiesAdaptation
      1 1 1 zero_lt_one zero_lt_one zero_lt_one E₀ hf hf0
    exact ⟨n, hn0, hadapt⟩
  · intro E₀ S f
    have hf : IsScaledAdmissibleSignal (1 / 2) f := isScaledAdmissibleSignal_exampleScaledSignal
      one_pos zero_lt_two (by norm_num) (by rw [abs_of_pos (by norm_num)]; norm_num)
    have hf0 : f 0 = Real.exp (-E₀ 0) := by simp [f, exampleScaledSignal_zero, E₀]
    obtain ⟨n, hn0, hadapt, _⟩ := nonMConnectedExample_exists_unique_satisfiesAdaptation_of_slope
      1 1 1 zero_lt_one zero_lt_one zero_lt_one E₀ hf hf0
    exact ⟨n, hn0, hadapt⟩

end Papers.arxiv_2502_17375
