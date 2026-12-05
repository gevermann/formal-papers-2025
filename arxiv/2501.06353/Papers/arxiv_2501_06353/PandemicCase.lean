module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ovalle, Stefan Mazzadi, Carl D.
   Laird, Ignacio E. Grossmann, Joshua L. Pulsipher, "Event Constrained Programming",
   arXiv:2501.06353, https://arxiv.org/abs/2501.06353v1, DOI:
   https://doi.org/10.1016/j.compchemeng.2025.109145. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_06353.MPCC
public import Papers.arxiv_2501_06353.SigVaR
public import Papers.arxiv_2501_06353.ChanceApprox
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Optimal Disease Control Event Constraints, Approximations, and Integral Squared Error

Formalization of the SEIR optimal pandemic control case study, dynamic time-domain event
constraints, exact Big-`M` and MPCC/CVaR/SigVaR reformulations, and integral squared error (ISE)
analysis from Ovalle, Mazzadi, Laird, Grossmann, and Pulsipher, *Event Constrained Programming*
(`arXiv:2501.06353v1`), proved under standard Lean axioms.

## Source correspondence (`arXiv:2501.06353`, `arXiv:2501.06353v1`)
- `\label{sec:pandemic_case}`, `\eqref{eq:pandemic_SEIR}`--`\eqref{eq:pandemic_constraint}`,
  `\label{tab:pandemic_parameters}` (`main.tex:989--1039`): `IsSEIRTrajectory`, `pandemicRho`,
  `pandemicEta`, `pandemicZeta`, `pandemicS0`, `pandemicE0`, `pandemicI0`, `pandemicR0`,
  `pandemicTf`, `pandemicIMax`, `pandemicUMax`, `pandemicBigM`, `IsSEIRTrajectory.sum_eq_one`,
  `IsSEIRTrajectory.antitoneOn_susceptible`, `IsSEIRTrajectory.monotoneOn_recovered`,
  `IsSEIRTrajectory.sub_pandemicIMax_le_pandemicBigM`, `isSEIRTrajectory_diseaseFree`,
  `decayInfected`, `decayRecovered`, `isSEIRTrajectory_decay`.
- `\label{sec:pandemic_event}`,
  `\eqref{eq:pandemic_event_constraint}`--`\eqref{eq:pandemic_sigvar}`, `\label{tab:tolerances}`
  (`main.tex:1040--1253`, `appendix.tex:34--165`): `uniformTimeMeasure`, `pandemicObjective`,
  `IsPandemicEventFeasible`, `isPandemicEventFeasible_iff_intervalIntegral`,
  `unconstrained_pandemic_optimal_of_le`, `decayInfected_benchmark_eventFeasible_not_hard`,
  `IsPandemicBigMFeasible`, `exists_isPandemicBigMFeasible_pandemicBigM_iff`,
  `IsPandemicMPCCFeasible`, `exists_isPandemicMPCCFeasible_zero_iff`,
  `IsPandemicMPCCFeasible.relaxed_eventFeasible`, `mpccToleranceSchedule`,
  `IsPrintedPandemicCVaR`, `IsRepairedPandemicCVaR`, `IsPandemicSigVaRFeasible`,
  `exists_isPandemicSigVaRFeasible_iff`, `IsRepairedInfiniteSigVaR.isPandemicEventFeasible`.
- `\label{app:pandemic_error}`, `\eqref{eq:pandemic_ISE_indicator}`,
  `\eqref{eq:pandemic_ISE_i(t)}` (`appendix.tex:166--266`): `profileISE`, `indicatorISE`,
  `indicatorISE_eq_measureReal_symmDiff`, `abs_measureReal_sub_le_indicatorISE`,
  `exists_seir_indicatorISE_zero_profileISE_pos`.

## Formalization Notes
- **Positive sign `+\lambda(1 - \alpha)` in `\eqref{eq:pandemic_cvar}` (`main.tex:1139--1143`)**:
  Display `\eqref{eq:pandemic_cvar}` writes `\mathbb{E}_t[\phi(t)] \leq \lambda(1 - \alpha)`
  (`IsPrintedPandemicCVaR`) rather than `-\lambda(1 - \alpha)` (`\eqref{eq:infinite_cvar}`). For
  every trajectory `i \leq 1` and `\alpha \in (0, 1)`, `(\lambda, \phi) = (1, 0)` satisfies
  `IsPrintedPandemicCVaR` even when `IsPandemicEventFeasible` fails
  (`printedPandemicCVaR_const_half_counterexample`, `printedPandemicCVaR_seir_counterexample`).
  Restoring `-\lambda(1 - \alpha)` (`IsRepairedPandemicCVaR`) recovers soundness.
-/

public section
open Filter MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2501_06353

section SEIR
/-- Controlled SEIR differential equations on `[0, tf]` with rates `(ρ, ζ, η)`, initial fractions
`(s₀, e₀, i₀, r₀)`, compartment trajectories `(s, e, i, r)`, and isolation control `u`. -/
def IsSEIRTrajectory (ρ ζ η tf s₀ e₀ i₀ r₀ : ℝ) (s e i r u : ℝ → ℝ) : Prop :=
  s 0 = s₀ ∧ e 0 = e₀ ∧ i 0 = i₀ ∧ r 0 = r₀ ∧ ∀ t ∈ Set.Icc (0 : ℝ) tf,
    HasDerivWithinAt s ((u t - 1) * ρ * s t * i t) (Set.Icc 0 tf) t ∧
    HasDerivWithinAt e ((1 - u t) * ρ * s t * i t - ζ * e t) (Set.Icc 0 tf) t ∧
    HasDerivWithinAt i (ζ * e t - η * i t) (Set.Icc 0 tf) t ∧
    HasDerivWithinAt r (η * i t) (Set.Icc 0 tf) t
lemma isSEIRTrajectory_def (ρ ζ η tf s₀ e₀ i₀ r₀ : ℝ) (s e i r u : ℝ → ℝ) :
    IsSEIRTrajectory ρ ζ η tf s₀ e₀ i₀ r₀ s e i r u = (s 0 = s₀ ∧ e 0 = e₀ ∧ i 0 = i₀ ∧
      r 0 = r₀ ∧ ∀ t ∈ Set.Icc (0 : ℝ) tf,
        HasDerivWithinAt s ((u t - 1) * ρ * s t * i t) (Set.Icc 0 tf) t ∧
        HasDerivWithinAt e ((1 - u t) * ρ * s t * i t - ζ * e t) (Set.Icc 0 tf) t ∧
        HasDerivWithinAt i (ζ * e t - η * i t) (Set.Icc 0 tf) t ∧
        HasDerivWithinAt r (η * i t) (Set.Icc 0 tf) t) := by rfl
@[simp, grind =] theorem isSEIRTrajectory_iff {ρ ζ η tf s₀ e₀ i₀ r₀ : ℝ} {s e i r u : ℝ → ℝ} :
    IsSEIRTrajectory ρ ζ η tf s₀ e₀ i₀ r₀ s e i r u ↔ s 0 = s₀ ∧ e 0 = e₀ ∧ i 0 = i₀ ∧
      r 0 = r₀ ∧ ∀ t ∈ Set.Icc (0 : ℝ) tf,
        HasDerivWithinAt s ((u t - 1) * ρ * s t * i t) (Set.Icc 0 tf) t ∧
        HasDerivWithinAt e ((1 - u t) * ρ * s t * i t - ζ * e t) (Set.Icc 0 tf) t ∧
        HasDerivWithinAt i (ζ * e t - η * i t) (Set.Icc 0 tf) t ∧
        HasDerivWithinAt r (η * i t) (Set.Icc 0 tf) t := by exact Iff.rfl
/-- Benchmark infection rate `ρ = 0.727`. -/
noncomputable def pandemicRho : ℝ := 727 / 1000
@[simp, grind =] lemma pandemicRho_def : pandemicRho = 727 / 1000 := by rfl
/-- Benchmark recovery rate `η = 0.303`. -/
noncomputable def pandemicEta : ℝ := 303 / 1000
@[simp, grind =] lemma pandemicEta_def : pandemicEta = 303 / 1000 := by rfl
/-- Benchmark incubation rate `ζ = 0.3`. -/
noncomputable def pandemicZeta : ℝ := 3 / 10
@[simp, grind =] lemma pandemicZeta_def : pandemicZeta = 3 / 10 := by rfl
/-- Benchmark initial susceptible fraction `s₀ = 1 - 10⁻⁵`. -/
noncomputable def pandemicS0 : ℝ := 1 - (10 : ℝ)⁻¹ ^ 5
@[simp, grind =] lemma pandemicS0_def : pandemicS0 = 1 - (10 : ℝ)⁻¹ ^ 5 := by rfl
/-- Benchmark initial exposed fraction `e₀ = 10⁻⁵`. -/
noncomputable def pandemicE0 : ℝ := (10 : ℝ)⁻¹ ^ 5
@[simp, grind =] lemma pandemicE0_def : pandemicE0 = (10 : ℝ)⁻¹ ^ 5 := by rfl
/-- Benchmark initial infectious fraction `i₀ = 0`. -/
def pandemicI0 : ℝ := 0
@[simp, grind =] lemma pandemicI0_def : pandemicI0 = 0 := by rfl
/-- Benchmark initial recovered fraction `r₀ = 0`. -/
def pandemicR0 : ℝ := 0
@[simp, grind =] lemma pandemicR0_def : pandemicR0 = 0 := by rfl
/-- Benchmark pandemic control horizon length `tf = 200`. -/
def pandemicTf : ℝ := 200
@[simp, grind =] lemma pandemicTf_def : pandemicTf = 200 := by rfl
/-- Healthcare-capacity threshold `i_max = 0.02`. -/
noncomputable def pandemicIMax : ℝ := 2 / 100
@[simp, grind =] lemma pandemicIMax_def : pandemicIMax = 2 / 100 := by rfl
/-- Maximum isolation control bound `u_max = 0.8`. -/
noncomputable def pandemicUMax : ℝ := 4 / 5
@[simp, grind =] lemma pandemicUMax_def : pandemicUMax = 4 / 5 := by rfl
/-- One-sided Big-`M` upper bound constant `M = 0.98 = 1 - i_max`. -/
noncomputable def pandemicBigM : ℝ := 98 / 100
@[simp, grind =] lemma pandemicBigM_def : pandemicBigM = 98 / 100 := by rfl
theorem pandemic_initial_sum_eq_one : pandemicS0 + pandemicE0 + pandemicI0 + pandemicR0 = 1 := by
  simp
theorem pandemic_initial_pos : 0 < pandemicS0 ∧ 0 < pandemicE0 ∧ 0 < pandemicRho ∧
    0 < pandemicZeta ∧ 0 < pandemicEta ∧ 0 < pandemicTf := by simp; norm_num
theorem pandemicIMax_add_pandemicBigM : pandemicIMax + pandemicBigM = 1 := by simp; norm_num

private lemma monotoneOn_Icc_of_hasDerivWithinAt_nonneg {tf : ℝ} {f f' : ℝ → ℝ}
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) tf, HasDerivWithinAt f (f' t) (Set.Icc 0 tf) t)
    (hnn : ∀ t ∈ Set.Icc (0 : ℝ) tf, 0 ≤ f' t) : MonotoneOn f (Set.Icc 0 tf) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 tf) (fun t ht ↦ (hd t ht).continuousWithinAt)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) <;> rw [interior_Icc] at ht
  · exact ((hd t ⟨ht.1.le, ht.2.le⟩).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).differentiableAt.differentiableWithinAt
  · exact (((hd t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv.symm ▸
      hnn t ⟨ht.1.le, ht.2.le⟩)
private lemma antitoneOn_Icc_of_hasDerivWithinAt_nonpos {tf : ℝ} {f f' : ℝ → ℝ}
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) tf, HasDerivWithinAt f (f' t) (Set.Icc 0 tf) t)
    (hnp : ∀ t ∈ Set.Icc (0 : ℝ) tf, f' t ≤ 0) : AntitoneOn f (Set.Icc 0 tf) :=
  fun _ ht₁ _ ht₂ h ↦ neg_le_neg_iff.mp (monotoneOn_Icc_of_hasDerivWithinAt_nonneg
    (fun t ht ↦ (hd t ht).neg) (fun t ht ↦ neg_nonneg.mpr (hnp t ht)) ht₁ ht₂ h)

/-- Conservation of total population `s t + e t + i t + r t = s₀ + e₀ + i₀ + r₀` on `[0, tf]`. -/
theorem IsSEIRTrajectory.sum_eq_initial {ρ ζ η tf s₀ e₀ i₀ r₀ : ℝ} {s e i r u : ℝ → ℝ}
    (hseir : IsSEIRTrajectory ρ ζ η tf s₀ e₀ i₀ r₀ s e i r u) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) tf) : s t + e t + i t + r t = s₀ + e₀ + i₀ + r₀ := by
  rcases hseir with ⟨hs0, he0, hi0, hr0, hode⟩; let g : ℝ → ℝ := fun τ ↦ s τ + e τ + i τ + r τ
  have hg : ∀ τ ∈ Set.Icc (0 : ℝ) tf, HasDerivWithinAt g 0 (Set.Icc 0 tf) τ := fun τ hτ ↦ by
    rcases hode τ hτ with ⟨ds, de, di, dr⟩
    exact (((ds.add de).add di).add dr).congr_deriv (by ring)
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) tf := ⟨le_rfl, ht.1.trans ht.2⟩
  have heq : g t = g 0 := le_antisymm
    (antitoneOn_Icc_of_hasDerivWithinAt_nonpos hg (fun _ _ ↦ le_rfl) h0 ht ht.1)
    (monotoneOn_Icc_of_hasDerivWithinAt_nonneg hg (fun _ _ ↦ le_rfl) h0 ht ht.1)
  dsimp only [g] at heq; rw [heq, hs0, he0, hi0, hr0]
theorem IsSEIRTrajectory.sum_eq_one {ρ ζ η tf s₀ e₀ i₀ r₀ : ℝ} {s e i r u : ℝ → ℝ}
    (hseir : IsSEIRTrajectory ρ ζ η tf s₀ e₀ i₀ r₀ s e i r u) (hsum : s₀ + e₀ + i₀ + r₀ = 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) tf) : s t + e t + i t + r t = 1 :=
  (hseir.sum_eq_initial ht).trans hsum
theorem IsSEIRTrajectory.antitoneOn_susceptible {ρ ζ η tf s₀ e₀ i₀ r₀ : ℝ} {s e i r u : ℝ → ℝ}
    (hseir : IsSEIRTrajectory ρ ζ η tf s₀ e₀ i₀ r₀ s e i r u) (hρ : 0 ≤ ρ)
    (hu : ∀ t ∈ Set.Icc (0 : ℝ) tf, u t ≤ 1) (hs : ∀ t ∈ Set.Icc (0 : ℝ) tf, 0 ≤ s t)
    (hi : ∀ t ∈ Set.Icc (0 : ℝ) tf, 0 ≤ i t) : AntitoneOn s (Set.Icc 0 tf) := by
  rw [isSEIRTrajectory_iff] at hseir
  exact antitoneOn_Icc_of_hasDerivWithinAt_nonpos (fun t ht ↦ (hseir.2.2.2.2 t ht).1) fun t ht ↦
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hu t ht)) hρ) (hs t ht)) (hi t ht)
theorem IsSEIRTrajectory.monotoneOn_recovered {ρ ζ η tf s₀ e₀ i₀ r₀ : ℝ} {s e i r u : ℝ → ℝ}
    (hseir : IsSEIRTrajectory ρ ζ η tf s₀ e₀ i₀ r₀ s e i r u) (hη : 0 ≤ η)
    (hi : ∀ t ∈ Set.Icc (0 : ℝ) tf, 0 ≤ i t) : MonotoneOn r (Set.Icc 0 tf) := by
  rw [isSEIRTrajectory_iff] at hseir
  exact monotoneOn_Icc_of_hasDerivWithinAt_nonneg (fun t ht ↦ (hseir.2.2.2.2 t ht).2.2.2)
    fun t ht ↦ mul_nonneg hη (hi t ht)
theorem IsSEIRTrajectory.mem_Icc_zero_one {ρ ζ η tf s₀ e₀ i₀ r₀ : ℝ} {s e i r u : ℝ → ℝ}
    (hseir : IsSEIRTrajectory ρ ζ η tf s₀ e₀ i₀ r₀ s e i r u) (hsum : s₀ + e₀ + i₀ + r₀ = 1)
    (hnn : ∀ t ∈ Set.Icc (0 : ℝ) tf, 0 ≤ s t ∧ 0 ≤ e t ∧ 0 ≤ i t ∧ 0 ≤ r t) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) tf) : s t ∈ Set.Icc (0 : ℝ) 1 ∧ e t ∈ Set.Icc (0 : ℝ) 1 ∧
      i t ∈ Set.Icc (0 : ℝ) 1 ∧ r t ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 := hseir.sum_eq_one hsum ht; rcases hnn t ht with ⟨hs, he, hi, hr⟩
  exact ⟨⟨hs, by linarith⟩, ⟨he, by linarith⟩, ⟨hi, by linarith⟩, ⟨hr, by linarith⟩⟩
/-- Exact Big-`M` bound validity `i t - pandemicIMax ≤ pandemicBigM` on `[0, tf]`. -/
theorem IsSEIRTrajectory.sub_pandemicIMax_le_pandemicBigM {ρ ζ η tf s₀ e₀ i₀ r₀ : ℝ}
    {s e i r u : ℝ → ℝ} (hseir : IsSEIRTrajectory ρ ζ η tf s₀ e₀ i₀ r₀ s e i r u)
    (hsum : s₀ + e₀ + i₀ + r₀ = 1)
    (hnn : ∀ t ∈ Set.Icc (0 : ℝ) tf, 0 ≤ s t ∧ 0 ≤ e t ∧ 0 ≤ i t ∧ 0 ≤ r t) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) tf) :
    i t ∈ Set.Icc (0 : ℝ) 1 ∧ i t - pandemicIMax ≤ pandemicBigM := by
  have hi := (hseir.mem_Icc_zero_one hsum hnn ht).2.2.1
  exact ⟨hi, by linarith [hi.2, pandemicIMax_add_pandemicBigM]⟩
theorem isSEIRTrajectory_diseaseFree (ρ ζ η tf s₀ r₀ : ℝ) (u : ℝ → ℝ) :
    IsSEIRTrajectory ρ ζ η tf s₀ 0 0 r₀ (fun _ ↦ s₀) 0 0 (fun _ ↦ r₀) u := by
  refine ⟨rfl, rfl, rfl, rfl, fun t _ ↦ ?_⟩; simp only [Pi.zero_apply, mul_zero, sub_zero]
  exact ⟨hasDerivWithinAt_const t _ s₀, hasDerivWithinAt_const t _ 0,
    hasDerivWithinAt_const t _ 0, hasDerivWithinAt_const t _ r₀⟩
/-- Analytical infected-compartment decay `i(t) = i₀ * exp(-η * t)` when `s = 0` and `e = 0`. -/
noncomputable def decayInfected (i₀ η t : ℝ) : ℝ := i₀ * Real.exp (-η * t)
lemma decayInfected_def (i₀ η : ℝ) :
    decayInfected i₀ η = fun t ↦ i₀ * Real.exp (-η * t) := by rfl
@[simp, grind =] lemma decayInfected_apply (i₀ η t : ℝ) :
    decayInfected i₀ η t = i₀ * Real.exp (-η * t) := by rfl
/-- Analytical recovered-compartment growth `r(t) = 1 - i₀ * exp(-η * t)`. -/
noncomputable def decayRecovered (i₀ η t : ℝ) : ℝ := 1 - i₀ * Real.exp (-η * t)
lemma decayRecovered_def (i₀ η : ℝ) :
    decayRecovered i₀ η = fun t ↦ 1 - i₀ * Real.exp (-η * t) := by rfl
@[simp, grind =] lemma decayRecovered_apply (i₀ η t : ℝ) :
    decayRecovered i₀ η t = 1 - i₀ * Real.exp (-η * t) := by rfl
theorem isSEIRTrajectory_decay (ρ ζ η tf i₀ : ℝ) (u : ℝ → ℝ) :
    IsSEIRTrajectory ρ ζ η tf 0 0 i₀ (1 - i₀) 0 0
      (decayInfected i₀ η) (decayRecovered i₀ η) u := by
  refine ⟨rfl, rfl, by simp, by simp, fun t _ ↦ ?_⟩
  have hexp : HasDerivAt (fun τ ↦ Real.exp (-η * τ)) (Real.exp (-η * t) * (-η)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-η)).exp
  have hi : HasDerivAt (decayInfected i₀ η) (0 - η * decayInfected i₀ η t) t :=
    (hexp.const_mul i₀).congr_deriv (by simp only [decayInfected_apply]; ring)
  have hr : HasDerivAt (decayRecovered i₀ η) (η * decayInfected i₀ η t) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub (hexp.const_mul i₀)).congr_deriv
      (by simp only [decayInfected_apply]; ring)
  simp only [Pi.zero_apply, mul_zero, zero_mul, sub_zero] at hi ⊢
  exact ⟨hasDerivWithinAt_const t _ 0, hasDerivWithinAt_const t _ 0,
    hi.hasDerivWithinAt, hr.hasDerivWithinAt⟩
end SEIR

section EventConstraint
/-- Uniform measure on `[0, tf]` induced by `uniformTimeDensity tf` wrt Lebesgue measure. -/
noncomputable def uniformTimeMeasure (tf : ℝ) : Measure ℝ :=
  volume.withDensity (fun t ↦ ENNReal.ofReal (uniformTimeDensity tf t))
lemma uniformTimeMeasure_def (tf : ℝ) : uniformTimeMeasure tf =
    volume.withDensity (fun t ↦ ENNReal.ofReal (uniformTimeDensity tf t)) := by rfl
theorem uniformTimeMeasure_eq_smul_restrict (tf : ℝ) :
    uniformTimeMeasure tf = ENNReal.ofReal (1 / tf) • volume.restrict (Set.Icc 0 tf) := by
  ext s hs; rw [uniformTimeMeasure_def, withDensity_apply _ hs, smul_apply, smul_eq_mul]
  have hfn : (fun t : ℝ ↦ ENNReal.ofReal (uniformTimeDensity tf t)) =
      (Set.Icc (0 : ℝ) tf).indicator (fun _ ↦ ENNReal.ofReal (1 / tf)) := by
    ext t; by_cases ht : t ∈ Set.Icc (0 : ℝ) tf <;> simp [uniformTimeDensity_def, ht]
  rw [hfn, lintegral_indicator measurableSet_Icc, lintegral_const,
    Measure.restrict_restrict measurableSet_Icc, Measure.restrict_apply_univ, inter_comm,
    ← Measure.restrict_apply hs]
theorem isProbabilityMeasure_uniformTimeMeasure {tf : ℝ} (htf : 0 < tf) :
    IsProbabilityMeasure (uniformTimeMeasure tf) :=
  ⟨by rw [uniformTimeMeasure_eq_smul_restrict, smul_apply, Measure.restrict_apply_univ,
    Real.volume_Icc, sub_zero, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity),
    one_div_mul_cancel htf.ne', ENNReal.ofReal_one]⟩
theorem integral_uniformTimeMeasure {tf : ℝ} (htf : 0 ≤ tf) (f : ℝ → ℝ) :
    ∫ t, f t ∂(uniformTimeMeasure tf) = (1 / tf) * ∫ t in (0 : ℝ)..tf, f t := by
  rw [uniformTimeMeasure_eq_smul_restrict, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (one_div_nonneg.mpr htf), MeasureTheory.integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le htf]
private lemma ae_mem_Icc_uniformTimeMeasure (tf : ℝ) :
    ∀ᵐ t ∂(uniformTimeMeasure tf), t ∈ Set.Icc (0 : ℝ) tf := by
  rw [ae_iff, uniformTimeMeasure_eq_smul_restrict, smul_apply,
    Measure.restrict_apply' measurableSet_Icc,
    show {t : ℝ | ¬ t ∈ Set.Icc (0 : ℝ) tf} ∩ Set.Icc 0 tf = ∅ from compl_inter_self _,
    measure_empty, smul_zero]
private lemma uniformTimeMeasure_real_Icc {tf a b : ℝ} (htf : 0 < tf) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ tf) : (uniformTimeMeasure tf).real (Set.Icc a b) = (b - a) / tf := by
  have hsub : Set.Icc a b ∩ Set.Icc 0 tf = Set.Icc a b :=
    inter_eq_left.mpr fun _ hx ↦ ⟨ha.trans hx.1, hx.2.trans hb⟩
  rw [Measure.real, uniformTimeMeasure_eq_smul_restrict, smul_apply,
    Measure.restrict_apply measurableSet_Icc, hsub, Real.volume_Icc, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (one_div_nonneg.mpr htf.le),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]; ring
/-- Pandemic isolation control objective `∫ t in 0..tf, u t`. -/
noncomputable def pandemicObjective (tf : ℝ) (u : ℝ → ℝ) : ℝ := ∫ t in (0 : ℝ)..tf, u t
lemma pandemicObjective_def (tf : ℝ) :
    pandemicObjective tf = fun u ↦ ∫ t in (0 : ℝ)..tf, u t := by rfl
@[simp, grind =] lemma pandemicObjective_apply (tf : ℝ) (u : ℝ → ℝ) :
    pandemicObjective tf u = ∫ t in (0 : ℝ)..tf, u t := by rfl
theorem pandemicObjective_zero (tf : ℝ) : pandemicObjective tf 0 = 0 := by simp
/-- Dynamic pandemic event-constraint feasibility under uniform time density on `[0, tf]`. -/
def IsPandemicEventFeasible (tf iMax α : ℝ) (i : ℝ → ℝ) : Prop :=
  IsDensityEventFeasible volume (uniformTimeDensity tf) logicAll ![fun t ↦ i t - iMax] α
lemma isPandemicEventFeasible_def (tf iMax α : ℝ) (i : ℝ → ℝ) :
    IsPandemicEventFeasible tf iMax α i =
      IsDensityEventFeasible volume (uniformTimeDensity tf) logicAll ![fun t ↦ i t - iMax] α :=
  by rfl
@[simp, grind =] theorem isPandemicEventFeasible_iff {tf iMax α : ℝ} {i : ℝ → ℝ} :
    IsPandemicEventFeasible tf iMax α i ↔
      IsMeasureEventFeasible (uniformTimeMeasure tf) logicAll ![fun t ↦ i t - iMax] α :=
  isDensityEventFeasible_iff_isMeasureEventFeasible _ _ _ _ _
theorem IsPandemicEventFeasible.mono_alpha {tf iMax α₁ α₂ : ℝ} {i : ℝ → ℝ} (hα : α₁ ≤ α₂)
    (hfeas : IsPandemicEventFeasible tf iMax α₂ i) : IsPandemicEventFeasible tf iMax α₁ i :=
  IsDensityEventFeasible.mono_alpha hα hfeas
private lemma eventSatisfiedSet_pandemic_eq (iMax : ℝ) (i : ℝ → ℝ) :
    eventSatisfiedSet logicAll (![fun t ↦ i t - iMax] : Fin 1 → ℝ → ℝ) = {t | i t ≤ iMax} := by
  ext t; simp
private lemma measurableSet_pandemic_event (iMax : ℝ) {i : ℝ → ℝ} (hi : Measurable i) :
    MeasurableSet (eventSatisfiedSet logicAll (![fun t ↦ i t - iMax] : Fin 1 → ℝ → ℝ)) :=
  measurableSet_eventSatisfiedSet logicAll _ fun j ↦ by fin_cases j; exact hi.sub measurable_const
theorem isPandemicEventFeasible_iff_intervalIntegral {tf iMax α : ℝ} (htf : 0 < tf) {i : ℝ → ℝ}
    (hi : Measurable i) : IsPandemicEventFeasible tf iMax α i ↔
      α ≤ (1 / tf) * ∫ t in (0 : ℝ)..tf, if i t ≤ iMax then (1 : ℝ) else 0 := by
  rw [isPandemicEventFeasible_iff,
    isMeasureEventFeasible_iff_integral _ _ _ _ (measurableSet_pandemic_event iMax hi),
    integral_uniformTimeMeasure htf.le]
  have hc : ∀ t : ℝ,
      (eventSatisfiedSet logicAll (![fun τ ↦ i τ - iMax] : Fin 1 → ℝ → ℝ)).indicator
        (1 : ℝ → ℝ) t = if i t ≤ iMax then (1 : ℝ) else 0 := fun t ↦ by
    rw [eventSatisfiedSet_pandemic_eq]; by_cases hle : i t ≤ iMax <;> simp [hle]
  simp_rw [hc]
theorem unconstrained_pandemic_optimal_of_le {tf iMax α α_unc : ℝ} (htf : 0 ≤ tf)
    {i_unc u : ℝ → ℝ} (hunc : IsPandemicEventFeasible tf iMax α_unc i_unc) (hα : α ≤ α_unc)
    (hu : ∀ t ∈ Set.Icc (0 : ℝ) tf, 0 ≤ u t) : IsPandemicEventFeasible tf iMax α i_unc ∧
      0 = pandemicObjective tf 0 ∧ pandemicObjective tf 0 ≤ pandemicObjective tf u :=
  ⟨hunc.mono_alpha hα, (pandemicObjective_zero tf).symm, by
    rw [pandemicObjective_zero, pandemicObjective_apply]
    exact intervalIntegral.integral_nonneg htf hu⟩
/-- Non-equilibrium SEIR trajectory at benchmark rates on `[0, pandemicTf]` satisfying
`IsPandemicEventFeasible` for all `α ≤ 97 / 100` while violating `i t ≤ pandemicIMax`. -/
theorem decayInfected_benchmark_eventFeasible_not_hard {α : ℝ} (hα : α ≤ 97 / 100) :
    let i := decayInfected (1 / 10) pandemicEta; let r := decayRecovered (1 / 10) pandemicEta
    IsSEIRTrajectory pandemicRho pandemicZeta pandemicEta pandemicTf 0 0 (1 / 10) (9 / 10)
        0 0 i r 0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) pandemicTf,
        (0 : ℝ) + 0 + i t + r t = 1 ∧ i t ∈ Set.Icc (0 : ℝ) 1 ∧ r t ∈ Set.Icc (0 : ℝ) 1) ∧
      IsPandemicEventFeasible pandemicTf pandemicIMax α i ∧
      ¬ (∀ t ∈ Set.Icc (0 : ℝ) pandemicTf, i t ≤ pandemicIMax) := by
  dsimp only; refine ⟨(show (1 : ℝ) - 1 / 10 = 9 / 10 by norm_num) ▸
    isSEIRTrajectory_decay pandemicRho pandemicZeta pandemicEta pandemicTf (1 / 10) 0,
    fun t ht ↦ ?_, ?_, fun hhard ↦ ?_⟩
  · have hexp_pos : 0 ≤ Real.exp (-pandemicEta * t) := (Real.exp_pos _).le
    have hexp_le : Real.exp (-pandemicEta * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by simp [pandemicEta_def]; nlinarith [ht.1])
    simp only [decayInfected_apply, decayRecovered_apply, mem_Icc]
    exact ⟨by ring, ⟨by positivity, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · have hsub : Set.Icc (6 : ℝ) pandemicTf ⊆ eventSatisfiedSet logicAll
        (![fun t ↦ decayInfected (1 / 10) pandemicEta t - pandemicIMax] : Fin 1 → ℝ → ℝ) := by
      intro t ht; rw [eventSatisfiedSet_pandemic_eq, mem_ofPred_eq, decayInfected_apply,
        pandemicIMax_def]
      have h1 : (4909 / 4000 : ℝ) ≤ Real.exp (1818 / 8000) := by
        simpa [show (1818 / 8000 : ℝ) + 1 = 4909 / 4000 by norm_num] using
          Real.add_one_le_exp (1818 / 8000 : ℝ)
      have hp8 : (4909 / 4000 : ℝ) ^ (8 : ℕ) ≤ Real.exp (1818 / 1000) :=
        (pow_le_pow_left₀ (by norm_num) h1 8).trans_eq
          (by rw [← Real.exp_nat_mul]; congr 1; norm_num)
      have hpow : (5 : ℝ) ≤ Real.exp (pandemicEta * t) := (by norm_num : (5 : ℝ) ≤
        (4909 / 4000) ^ 8).trans (hp8.trans (Real.exp_le_exp.mpr
          (by simp [pandemicEta_def]; linarith [ht.1])))
      have hmul := mul_le_mul_of_nonneg_right hpow (Real.exp_pos (-pandemicEta * t)).le
      rw [← Real.exp_add, show pandemicEta * t + -pandemicEta * t = 0 by ring, Real.exp_zero]
        at hmul; linarith
    have := isProbabilityMeasure_uniformTimeMeasure (by simp : (0 : ℝ) < pandemicTf)
    rw [isPandemicEventFeasible_iff, isMeasureEventFeasible_iff]
    refine hα.trans ((?_ : (97 / 100 : ℝ) ≤ _).trans (measureReal_mono hsub))
    rw [uniformTimeMeasure_real_Icc (by simp) (by norm_num) (by norm_num [pandemicTf_def]) le_rfl,
      pandemicTf_def]; norm_num
  · have h0 := hhard 0 ⟨le_rfl, by simp⟩
    simp only [decayInfected_apply, mul_zero, Real.exp_zero, pandemicIMax_def] at h0
    norm_num at h0
end EventConstraint

section Reformulations
/-- One-sided binary Big-`M` reformulation of the pandemic event constraint on `[0, tf]`. -/
def IsPandemicBigMFeasible (tf iMax M α : ℝ) (i y : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) tf, Optimization.IsBinary (y t)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) tf, i t - iMax ≤ M * (1 - y t)) ∧
    Integrable y (uniformTimeMeasure tf) ∧ α ≤ ∫ t, y t ∂(uniformTimeMeasure tf)
lemma isPandemicBigMFeasible_def (tf iMax M α : ℝ) (i y : ℝ → ℝ) :
    IsPandemicBigMFeasible tf iMax M α i y =
      ((∀ t ∈ Set.Icc (0 : ℝ) tf, Optimization.IsBinary (y t)) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) tf, i t - iMax ≤ M * (1 - y t)) ∧
        Integrable y (uniformTimeMeasure tf) ∧ α ≤ ∫ t, y t ∂(uniformTimeMeasure tf)) := by rfl
@[simp, grind =] theorem isPandemicBigMFeasible_iff {tf iMax M α : ℝ} {i y : ℝ → ℝ} :
    IsPandemicBigMFeasible tf iMax M α i y ↔
      (∀ t ∈ Set.Icc (0 : ℝ) tf, Optimization.IsBinary (y t)) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) tf, i t - iMax ≤ M * (1 - y t)) ∧
        Integrable y (uniformTimeMeasure tf) ∧ α ≤ ∫ t, y t ∂(uniformTimeMeasure tf) := by
  exact Iff.rfl
theorem IsPandemicBigMFeasible.isPandemicEventFeasible {tf iMax M α : ℝ} (htf : 0 < tf)
    {i y : ℝ → ℝ} (hi : Measurable i) (hbm : IsPandemicBigMFeasible tf iMax M α i y) :
    IsPandemicEventFeasible tf iMax α i := by
  have := isProbabilityMeasure_uniformTimeMeasure htf
  rcases hbm with ⟨hy_bin, hle_M, hy_int, hα⟩; have hm := measurableSet_pandemic_event iMax hi
  rw [isPandemicEventFeasible_iff, isMeasureEventFeasible_iff_integral _ _ _ _ hm]
  refine hα.trans (integral_mono_ae hy_int ((integrable_const (1 : ℝ)).indicator hm) ?_)
  filter_upwards [ae_mem_Icc_uniformTimeMeasure tf] with t ht
  rcases (Optimization.isBinary_iff (y t)).mp (hy_bin t ht) with hy0 | hy1
  · exact hy0 ▸ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t
  · have hsat : t ∈ eventSatisfiedSet logicAll (![fun τ ↦ i τ - iMax] : Fin 1 → ℝ → ℝ) := by
      rw [eventSatisfiedSet_pandemic_eq, mem_ofPred_eq]
      have hm0 := hle_M t ht; rw [hy1, sub_self, mul_zero] at hm0; linarith
    simp [hy1, hsat]
theorem exists_isPandemicBigMFeasible_iff {tf iMax M α : ℝ} (htf : 0 < tf) {i : ℝ → ℝ}
    (hi : Measurable i) (hM : ∀ t ∈ Set.Icc (0 : ℝ) tf, i t - iMax ≤ M) :
    (∃ y, IsPandemicBigMFeasible tf iMax M α i y) ↔ IsPandemicEventFeasible tf iMax α i := by
  have := isProbabilityMeasure_uniformTimeMeasure htf
  refine ⟨fun ⟨y, hy⟩ ↦ hy.isPandemicEventFeasible htf hi, fun hfeas ↦ ?_⟩
  let E := eventSatisfiedSet logicAll (![fun t ↦ i t - iMax] : Fin 1 → ℝ → ℝ)
  have hm : MeasurableSet E := measurableSet_pandemic_event iMax hi
  refine ⟨E.indicator (1 : ℝ → ℝ), fun t _ ↦ by by_cases ht : t ∈ E <;> simp [ht],
    fun t ht ↦ ?_, (integrable_const (1 : ℝ)).indicator hm,
    (isMeasureEventFeasible_iff_integral _ _ _ _ hm).mp (isPandemicEventFeasible_iff.mp hfeas)⟩
  by_cases hE : t ∈ E
  · rw [indicator_of_mem hE, Pi.one_apply, sub_self, mul_zero]
    linarith [show i t ≤ iMax by simpa [E, eventSatisfiedSet_pandemic_eq] using hE]
  · rw [indicator_of_notMem hE, sub_zero, mul_one]; exact hM t ht
theorem exists_isPandemicBigMFeasible_pandemicBigM_iff {tf α : ℝ} (htf : 0 < tf) {i : ℝ → ℝ}
    (hi : Measurable i) (hi1 : ∀ t ∈ Set.Icc (0 : ℝ) tf, i t ≤ 1) :
    (∃ y, IsPandemicBigMFeasible tf pandemicIMax pandemicBigM α i y) ↔
      IsPandemicEventFeasible tf pandemicIMax α i :=
  exists_isPandemicBigMFeasible_iff htf hi fun t ht ↦ by
    linarith [hi1 t ht, pandemicIMax_add_pandemicBigM]

/-- Smooth-max MPCC reformulation of the pandemic event constraint on `[0, tf]`. -/
def IsPandemicMPCCFeasible (tf iMax M δ ε α : ℝ) (i y₀ y₁ : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) tf, IsPointwiseMPCCBigM (i t - iMax) M δ ε (y₀ t) (y₁ t)) ∧
    Integrable y₁ (uniformTimeMeasure tf) ∧ α ≤ ∫ t, y₁ t ∂(uniformTimeMeasure tf)
lemma isPandemicMPCCFeasible_def (tf iMax M δ ε α : ℝ) (i y₀ y₁ : ℝ → ℝ) :
    IsPandemicMPCCFeasible tf iMax M δ ε α i y₀ y₁ =
      ((∀ t ∈ Set.Icc (0 : ℝ) tf, IsPointwiseMPCCBigM (i t - iMax) M δ ε (y₀ t) (y₁ t)) ∧
        Integrable y₁ (uniformTimeMeasure tf) ∧ α ≤ ∫ t, y₁ t ∂(uniformTimeMeasure tf)) := by rfl
@[simp, grind =] theorem isPandemicMPCCFeasible_iff {tf iMax M δ ε α : ℝ} {i y₀ y₁ : ℝ → ℝ} :
    IsPandemicMPCCFeasible tf iMax M δ ε α i y₀ y₁ ↔
      (∀ t ∈ Set.Icc (0 : ℝ) tf, IsPointwiseMPCCBigM (i t - iMax) M δ ε (y₀ t) (y₁ t)) ∧
        Integrable y₁ (uniformTimeMeasure tf) ∧ α ≤ ∫ t, y₁ t ∂(uniformTimeMeasure tf) := by
  exact Iff.rfl
theorem exists_isPandemicMPCCFeasible_zero_iff_bigM {tf iMax M α : ℝ} {i : ℝ → ℝ} :
    (∃ y₀ y₁, IsPandemicMPCCFeasible tf iMax M 0 0 α i y₀ y₁) ↔
      ∃ y₁, IsPandemicBigMFeasible tf iMax M α i y₁ :=
  ⟨fun ⟨_, y₁, hpt, hint, hα⟩ ↦ ⟨y₁, fun t ht ↦ (isPointwiseMPCCBigM_zero_iff.mp (hpt t ht)).1,
    fun t ht ↦ (isPointwiseMPCCBigM_zero_iff.mp (hpt t ht)).2.1, hint, hα⟩,
   fun ⟨y₁, hbin, hle, hint, hα⟩ ↦ ⟨fun t ↦ 1 - y₁ t, y₁,
    fun t ht ↦ isPointwiseMPCCBigM_zero_iff.mpr ⟨hbin t ht, hle t ht, rfl⟩, hint, hα⟩⟩
theorem exists_isPandemicMPCCFeasible_zero_iff {tf α : ℝ} (htf : 0 < tf) {i : ℝ → ℝ}
    (hi : Measurable i) (hi1 : ∀ t ∈ Set.Icc (0 : ℝ) tf, i t ≤ 1) :
    (∃ y₀ y₁, IsPandemicMPCCFeasible tf pandemicIMax pandemicBigM 0 0 α i y₀ y₁) ↔
      IsPandemicEventFeasible tf pandemicIMax α i :=
  exists_isPandemicMPCCFeasible_zero_iff_bigM.trans
    (exists_isPandemicBigMFeasible_pandemicBigM_iff htf hi hi1)
theorem IsPandemicMPCCFeasible.relaxed_eventFeasible {tf iMax M δ ε α : ℝ} (htf : 0 < tf)
    (hM : 0 ≤ M) {i y₀ y₁ : ℝ → ℝ} (hi : Measurable i)
    (hmpcc : IsPandemicMPCCFeasible tf iMax M δ ε α i y₀ y₁) :
    IsPandemicEventFeasible tf (iMax + M * (2 * ε + |δ| / 2)) (α - (ε + |δ| / 2)) i := by
  have := isProbabilityMeasure_uniformTimeMeasure htf; rcases hmpcc with ⟨hpt, hy₁_int, hα⟩
  let c := iMax + M * (2 * ε + |δ| / 2)
  let E := eventSatisfiedSet logicAll (![fun t ↦ i t - c] : Fin 1 → ℝ → ℝ)
  have hm : MeasurableSet E := measurableSet_pandemic_event c hi
  rw [isPandemicEventFeasible_iff, isMeasureEventFeasible_iff_integral _ _ _ _ hm]
  have hε0 : 0 ≤ ε :=
    ((isPointwiseMPCCBigM_iff _ _ _ _ _ _).mp (hpt 0 ⟨le_rfl, htf.le⟩)).2.eps_nonneg
  have hIntE : Integrable (E.indicator (1 : ℝ → ℝ)) (uniformTimeMeasure tf) :=
    (integrable_indicator_iff hm).mpr (integrableOn_const (measure_ne_top _ _))
  have hle_int := integral_mono_ae hy₁_int ((integrable_const (ε + |δ| / 2)).add hIntE) ?_
  · simp only [Pi.add_apply] at hle_int
    rw [integral_add (integrable_const (ε + |δ| / 2)) hIntE,
      integral_const, probReal_univ, one_smul] at hle_int; linarith
  · filter_upwards [ae_mem_Icc_uniformTimeMeasure tf] with t ht
    change y₁ t ≤ (ε + |δ| / 2) + E.indicator (1 : ℝ → ℝ) t; by_cases hE : t ∈ E
    · have hp := (isPointwiseMPCCBigM_iff _ _ _ _ _ _).mp (hpt t ht)
      have hy₁1 : y₁ t ≤ 1 := ((isSmoothMaxMPCC_iff _ _ _ _).mp hp.2).2.2.2.2.2.2.2
      rw [indicator_of_mem hE, Pi.one_apply]; linarith [abs_nonneg δ]
    · rcases (hpt t ht).le_or_le_mul_tolerance hM with hsmall | htol
      · rw [indicator_of_notMem hE, add_zero]; exact hsmall
      · exact (hE (by simpa [E, eventSatisfiedSet_pandemic_eq] using
          (by dsimp only [c]; linarith : i t ≤ c))).elim
/-- Piecewise linear-then-geometric MPCC relaxation schedule from `1` down to `0`. -/
noncomputable def mpccToleranceSchedule (r : ℝ) (k : ℕ) : ℝ :=
  if k ≤ 20 then 1 - (9 / 200 : ℝ) * k else (1 / 10 : ℝ) * r ^ (k - 20)
lemma mpccToleranceSchedule_def (r : ℝ) : mpccToleranceSchedule r =
    fun k : ℕ ↦ if k ≤ 20 then 1 - (9 / 200 : ℝ) * k else (1 / 10 : ℝ) * r ^ (k - 20) := by rfl
@[simp, grind =] lemma mpccToleranceSchedule_apply (r : ℝ) (k : ℕ) : mpccToleranceSchedule r k =
    if k ≤ 20 then 1 - (9 / 200 : ℝ) * k else (1 / 10 : ℝ) * r ^ (k - 20) := by rfl
/-- Positivity, strict decrease, and convergence to `0` of `mpccToleranceSchedule`. -/
theorem mpccToleranceSchedule_properties {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    mpccToleranceSchedule r 0 = 1 ∧ mpccToleranceSchedule r 20 = 1 / 10 ∧
      (∀ k, 0 < mpccToleranceSchedule r k) ∧ StrictAnti (mpccToleranceSchedule r) ∧
      Tendsto (mpccToleranceSchedule r) Filter.atTop (nhds 0) := by
  refine ⟨by simp, by norm_num [mpccToleranceSchedule_apply], fun k ↦ ?_,
    strictAnti_nat_of_succ_lt fun k ↦ ?_, ?_⟩
  · rw [mpccToleranceSchedule_apply]; split_ifs with hk
    · linarith [show (k : ℝ) ≤ 20 by exact_mod_cast hk]
    · exact mul_pos (by norm_num) (pow_pos hr.1 _)
  · simp only [mpccToleranceSchedule_apply]; by_cases hk19 : k < 20
    · simp only [hk19.le, show k + 1 ≤ 20 from hk19, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      linarith
    · by_cases hk20 : k = 20
      · subst hk20; norm_num; linarith [hr.2]
      · simp only [show ¬ k ≤ 20 by omega, show ¬ k + 1 ≤ 20 by omega, ↓reduceIte,
          show k + 1 - 20 = (k - 20) + 1 by omega, pow_succ]
        nlinarith [pow_pos hr.1 (k - 20), hr.2]
  · refine ((show Tendsto (fun k : ℕ ↦ (1 / 10 : ℝ) * r ^ (k - 20)) Filter.atTop (nhds 0) by
      simpa using tendsto_const_nhds.mul
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2).comp
          (tendsto_sub_atTop_nat 20)))).congr' (Filter.eventually_atTop.mpr ⟨21, fun k hk ↦ ?_⟩)
    simp [mpccToleranceSchedule_apply, show ¬ k ≤ 20 by omega]

/-- Literal printed pandemic CVaR formulation with `+\lambda * (1 - \alpha)` on the right. -/
def IsPrintedPandemicCVaR (tf iMax α lam : ℝ) (i φ : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) tf, 0 ≤ φ t) ∧ (∀ t ∈ Set.Icc (0 : ℝ) tf, i t - iMax - lam ≤ φ t) ∧
    Integrable φ (uniformTimeMeasure tf) ∧ ∫ t, φ t ∂(uniformTimeMeasure tf) ≤ lam * (1 - α)
lemma isPrintedPandemicCVaR_def (tf iMax α lam : ℝ) (i φ : ℝ → ℝ) :
    IsPrintedPandemicCVaR tf iMax α lam i φ = ((∀ t ∈ Set.Icc (0 : ℝ) tf, 0 ≤ φ t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) tf, i t - iMax - lam ≤ φ t) ∧ Integrable φ (uniformTimeMeasure tf) ∧
      ∫ t, φ t ∂(uniformTimeMeasure tf) ≤ lam * (1 - α)) := by rfl
@[simp, grind =] theorem isPrintedPandemicCVaR_iff {tf iMax α lam : ℝ} {i φ : ℝ → ℝ} :
    IsPrintedPandemicCVaR tf iMax α lam i φ ↔ (∀ t ∈ Set.Icc (0 : ℝ) tf, 0 ≤ φ t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) tf, i t - iMax - lam ≤ φ t) ∧ Integrable φ (uniformTimeMeasure tf) ∧
      ∫ t, φ t ∂(uniformTimeMeasure tf) ≤ lam * (1 - α) := by exact Iff.rfl
theorem isPrintedPandemicCVaR_trivial_of_le_one {tf iMax α : ℝ} (hiMax : 0 ≤ iMax) (hα1 : α ≤ 1)
    {i : ℝ → ℝ} (hi1 : ∀ t ∈ Set.Icc (0 : ℝ) tf, i t ≤ 1) :
    IsPrintedPandemicCVaR tf iMax α 1 i 0 :=
  ⟨fun _ _ ↦ le_rfl, fun t ht ↦ by simp; linarith [hi1 t ht], integrable_zero _ _ _,
    by simp; linarith⟩
theorem printedPandemicCVaR_const_half_counterexample {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {i : ℝ → ℝ} (hi1 : ∀ t, i t ≤ 1) :
    IsPrintedPandemicCVaR pandemicTf pandemicIMax α 1 i 0 ∧
      IsPrintedPandemicCVaR pandemicTf pandemicIMax α 1 (fun _ ↦ 1 / 2) 0 ∧
      ¬ IsPandemicEventFeasible pandemicTf pandemicIMax α (fun _ ↦ 1 / 2) := by
  have hiMax : 0 ≤ pandemicIMax := by norm_num [pandemicIMax_def]
  refine ⟨isPrintedPandemicCVaR_trivial_of_le_one hiMax hα.2.le fun t _ ↦ hi1 t,
    isPrintedPandemicCVaR_trivial_of_le_one hiMax hα.2.le fun _ _ ↦ by norm_num, ?_⟩
  rw [isPandemicEventFeasible_iff, isMeasureEventFeasible_iff, eventSatisfiedSet_pandemic_eq,
    show {t : ℝ | (1 / 2 : ℝ) ≤ pandemicIMax} = ∅ by ext t; simp [pandemicIMax_def]; norm_num,
    measureReal_empty]; linarith [hα.1]
theorem printedPandemicCVaR_seir_counterexample :
    let i := decayInfected (1 / 10) pandemicEta; let r := decayRecovered (1 / 10) pandemicEta
    IsSEIRTrajectory pandemicRho pandemicZeta pandemicEta pandemicTf 0 0 (1 / 10) (9 / 10)
        0 0 i r 0 ∧
      IsPrintedPandemicCVaR pandemicTf pandemicIMax (99 / 100) 1 i 0 ∧
      ¬ IsPandemicEventFeasible pandemicTf pandemicIMax (99 / 100) i := by
  dsimp only; have hdec := decayInfected_benchmark_eventFeasible_not_hard (α := 97 / 100) le_rfl
  refine ⟨hdec.1, isPrintedPandemicCVaR_trivial_of_le_one (by norm_num [pandemicIMax_def])
    (by norm_num) fun t ht ↦ (hdec.2.1 t ht).2.1.2, fun hfeas ↦ ?_⟩
  have := isProbabilityMeasure_uniformTimeMeasure (by simp : (0 : ℝ) < pandemicTf)
  have hsub : eventSatisfiedSet logicAll
      (![fun t ↦ decayInfected (1 / 10) pandemicEta t - pandemicIMax] : Fin 1 → ℝ → ℝ) ⊆
        (Set.Icc 0 pandemicTf)ᶜ ∪ Set.Icc 3 pandemicTf := fun t htE ↦ by
    by_cases ht : t ∈ Set.Icc (0 : ℝ) pandemicTf; swap; · exact Or.inl ht
    refine Or.inr ⟨?_, ht.2⟩; by_contra hlt3; push Not at hlt3
    rw [eventSatisfiedSet_pandemic_eq, mem_ofPred_eq, decayInfected_apply,
      pandemicIMax_def] at htE
    have hexpt : Real.exp (pandemicEta * t) < 5 :=
      (Real.exp_lt_exp.mpr (by simp [pandemicEta_def]; linarith)).trans
        (Real.exp_one_lt_d9.trans (by norm_num))
    have hmul := mul_lt_mul_of_pos_right hexpt (Real.exp_pos (-pandemicEta * t))
    rw [← Real.exp_add, show pandemicEta * t + -pandemicEta * t = 0 by ring,
      Real.exp_zero] at hmul
    linarith
  have hc0 : (uniformTimeMeasure pandemicTf) (Set.Icc 0 pandemicTf)ᶜ = 0 :=
    ae_iff.mp (ae_mem_Icc_uniformTimeMeasure pandemicTf)
  have hnull : (uniformTimeMeasure pandemicTf).real (Set.Icc 0 pandemicTf)ᶜ = 0 := by
    rw [Measure.real, hc0, ENNReal.toReal_zero]
  have hle := ((isMeasureEventFeasible_iff.mp (isPandemicEventFeasible_iff.mp hfeas)).trans
    (measureReal_mono hsub)).trans (measureReal_union_le _ _)
  rw [hnull, zero_add, uniformTimeMeasure_real_Icc (by simp) (by norm_num)
    (by norm_num [pandemicTf_def]) le_rfl, pandemicTf_def] at hle; norm_num at hle

/-- Repaired pandemic CVaR formulation with `-\lambda * (1 - \alpha)` on the right. -/
def IsRepairedPandemicCVaR (tf iMax α lam : ℝ) (i φ : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) tf, 0 ≤ φ t) ∧ (∀ t ∈ Set.Icc (0 : ℝ) tf, i t - iMax - lam ≤ φ t) ∧
    Integrable φ (uniformTimeMeasure tf) ∧ ∫ t, φ t ∂(uniformTimeMeasure tf) ≤ -lam * (1 - α)
lemma isRepairedPandemicCVaR_def (tf iMax α lam : ℝ) (i φ : ℝ → ℝ) :
    IsRepairedPandemicCVaR tf iMax α lam i φ = ((∀ t ∈ Set.Icc (0 : ℝ) tf, 0 ≤ φ t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) tf, i t - iMax - lam ≤ φ t) ∧ Integrable φ (uniformTimeMeasure tf) ∧
      ∫ t, φ t ∂(uniformTimeMeasure tf) ≤ -lam * (1 - α)) := by rfl
@[simp, grind =] theorem isRepairedPandemicCVaR_iff {tf iMax α lam : ℝ} {i φ : ℝ → ℝ} :
    IsRepairedPandemicCVaR tf iMax α lam i φ ↔ (∀ t ∈ Set.Icc (0 : ℝ) tf, 0 ≤ φ t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) tf, i t - iMax - lam ≤ φ t) ∧ Integrable φ (uniformTimeMeasure tf) ∧
      ∫ t, φ t ∂(uniformTimeMeasure tf) ≤ -lam * (1 - α) := by exact Iff.rfl
theorem IsRepairedPandemicCVaR.isPandemicEventFeasible {tf iMax α lam : ℝ} (htf : 0 < tf)
    (hα1 : α < 1) {i φ : ℝ → ℝ} (hi : Measurable i)
    (hcvar : IsRepairedPandemicCVaR tf iMax α lam i φ) : IsPandemicEventFeasible tf iMax α i := by
  have := isProbabilityMeasure_uniformTimeMeasure htf
  rcases hcvar with ⟨hφ0, hφ_ge, hφ_int, hφ_le⟩
  have hae0 : 0 ≤ᵐ[uniformTimeMeasure tf] φ := by
    filter_upwards [ae_mem_Icc_uniformTimeMeasure tf] with t ht using hφ0 t ht
  have hint0 : 0 ≤ ∫ t, φ t ∂(uniformTimeMeasure tf) := integral_nonneg_of_ae hae0
  rcases lt_or_eq_of_le (by nlinarith [sub_pos.mpr hα1] : lam ≤ 0) with hlam_neg | rfl
  · let B : Set ℝ := {t : ℝ | iMax < i t}
    have hB : MeasurableSet B := measurableSet_lt measurable_const hi
    have hle_B := integral_mono_ae ((integrable_const (-lam)).indicator hB) hφ_int ?_
    · rw [integral_indicator hB, integral_const, Measure.real, Measure.restrict_apply_univ,
        ← Measure.real, smul_eq_mul, mul_comm] at hle_B
      have hprobB := le_of_mul_le_mul_left (hle_B.trans hφ_le) (neg_pos.mpr hlam_neg)
      rw [isPandemicEventFeasible_iff, isMeasureEventFeasible_iff, eventSatisfiedSet_pandemic_eq,
        show {t : ℝ | i t ≤ iMax} = Bᶜ by ext t; simp [B], measureReal_compl hB, probReal_univ]
      linarith
    · filter_upwards [ae_mem_Icc_uniformTimeMeasure tf] with t ht
      by_cases htB : t ∈ B
      · rw [indicator_of_mem htB]; linarith [show iMax < i t from htB, hφ_ge t ht]
      · rw [indicator_of_notMem htB]; exact hφ0 t ht
  · simp only [neg_zero, zero_mul] at hφ_le
    have hae_eq : φ =ᵐ[uniformTimeMeasure tf] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hae0 hφ_int).mp (le_antisymm hφ_le hint0)
    have hae_sat : ∀ᵐ t ∂(uniformTimeMeasure tf),
        logicAll (constraintBool (![fun τ ↦ i τ - iMax] : Fin 1 → ℝ → ℝ) t) = true := by
      filter_upwards [ae_mem_Icc_uniformTimeMeasure tf, hae_eq] with t ht h0t
      simp only [logicAll_eq_true_iff, Fin.forall_fin_one, Fin.isValue, constraintBool_apply,
        Matrix.cons_val_zero, decide_eq_true_eq]
      have hge := hφ_ge t ht; simp only [sub_zero, h0t, Pi.zero_apply] at hge; exact hge
    exact isPandemicEventFeasible_iff.mpr
      (((isMeasureEventFeasible_one_iff_ae (uniformTimeMeasure tf) logicAll
        (fun j ↦ by fin_cases j; exact hi.sub measurable_const)).mpr hae_sat).mono_alpha hα1.le)

/-- Sigmoidal VaR conservative reformulation of the pandemic event constraint on `[0, tf]`. -/
def IsPandemicSigVaRFeasible (tf iMax β γ α : ℝ) (i φ : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) tf, 0 ≤ φ t) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) tf, rawSigmoid β γ (i t - iMax) ≤ φ t) ∧
    Integrable φ (uniformTimeMeasure tf) ∧ ∫ t, φ t ∂(uniformTimeMeasure tf) ≤ 1 - α
lemma isPandemicSigVaRFeasible_def (tf iMax β γ α : ℝ) (i φ : ℝ → ℝ) :
    IsPandemicSigVaRFeasible tf iMax β γ α i φ = ((∀ t ∈ Set.Icc (0 : ℝ) tf, 0 ≤ φ t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) tf, rawSigmoid β γ (i t - iMax) ≤ φ t) ∧
      Integrable φ (uniformTimeMeasure tf) ∧ ∫ t, φ t ∂(uniformTimeMeasure tf) ≤ 1 - α) := by rfl
@[simp, grind =] theorem isPandemicSigVaRFeasible_iff {tf iMax β γ α : ℝ} {i φ : ℝ → ℝ} :
    IsPandemicSigVaRFeasible tf iMax β γ α i φ ↔ (∀ t ∈ Set.Icc (0 : ℝ) tf, 0 ≤ φ t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) tf, rawSigmoid β γ (i t - iMax) ≤ φ t) ∧
      Integrable φ (uniformTimeMeasure tf) ∧ ∫ t, φ t ∂(uniformTimeMeasure tf) ≤ 1 - α := by
  exact Iff.rfl
theorem exists_isPandemicSigVaRFeasible_iff {tf iMax β γ α : ℝ} (htf : 0 < tf) (hβ : 0 < β)
    {i : ℝ → ℝ} (hi : Measurable i) :
    (∃ φ, IsPandemicSigVaRFeasible tf iMax β γ α i φ) ↔
      ∫ t, phiSig β γ (i t - iMax) ∂(uniformTimeMeasure tf) ≤ 1 - α := by
  have := isProbabilityMeasure_uniformTimeMeasure htf
  have hh : Measurable (fun t ↦ i t - iMax) := hi.sub measurable_const
  refine ⟨fun ⟨_, h0, hraw, hint_φ, hle⟩ ↦ (integral_mono_ae
    (integrable_phiSig_comp hβ γ hh.aemeasurable) hint_φ ?_).trans hle, fun hle ↦
    ⟨fun t ↦ phiSig β γ (i t - iMax), fun t _ ↦ phiSig_nonneg β γ _,
      fun t _ ↦ rawSigmoid_le_phiSig β γ _, integrable_phiSig_comp hβ γ hh.aemeasurable, hle⟩⟩
  filter_upwards [ae_mem_Icc_uniformTimeMeasure tf] with t ht
  rw [phiSig_apply]; exact max_le (h0 t ht) (hraw t ht)
theorem IsPandemicSigVaRFeasible.isPandemicEventFeasible {tf iMax β γ α : ℝ} (htf : 0 < tf)
    (hβ : 0 < β) (hγ : 0 ≤ γ) {i φ : ℝ → ℝ} (hi : Measurable i)
    (hsig : IsPandemicSigVaRFeasible tf iMax β γ α i φ) :
    IsPandemicEventFeasible tf iMax α i := by
  have := isProbabilityMeasure_uniformTimeMeasure htf
  exact isPandemicEventFeasible_iff.mpr (isMeasureEventFeasible_of_integral_phiSig_le hβ hγ
    (hi.sub measurable_const) ((exists_isPandemicSigVaRFeasible_iff htf hβ hi).mp ⟨φ, hsig⟩))
theorem IsRepairedInfiniteSigVaR.isPandemicEventFeasible {tf iMax β γ α : ℝ} (htf : 0 < tf)
    (hβ : 0 < β) (hγ : 0 ≤ γ) {i φ : ℝ → ℝ} (hi : Measurable i)
    (hsig : IsRepairedInfiniteSigVaR (uniformTimeMeasure tf) β γ α (fun t ↦ i t - iMax) φ) :
    IsPandemicEventFeasible tf iMax α i := by
  have := isProbabilityMeasure_uniformTimeMeasure htf
  exact isPandemicEventFeasible_iff.mpr
    (hsig.isMeasureEventFeasible hβ hγ (h := fun t ↦ i t - iMax) (hi.sub measurable_const))
end Reformulations

section ISE
variable {D : Type*} [MeasurableSpace D]
/-- Integral squared error `∫ d, (f₁ d - f₂ d) ^ 2 ∂μ` between two functions on `D`. -/
noncomputable def profileISE (μ : Measure D) (f₁ f₂ : D → ℝ) : ℝ := ∫ d, (f₁ d - f₂ d) ^ 2 ∂μ
lemma profileISE_def (μ : Measure D) (f₁ f₂ : D → ℝ) :
    profileISE μ f₁ f₂ = ∫ d, (f₁ d - f₂ d) ^ 2 ∂μ := by rfl
@[simp, grind =] lemma profileISE_apply (μ : Measure D) (f₁ f₂ : D → ℝ) :
    profileISE μ f₁ f₂ = ∫ d, (f₁ d - f₂ d) ^ 2 ∂μ := by rfl
/-- Integral squared error between the `{0, 1}` sublevel indicators of `f₁` and `f₂` at `c`. -/
noncomputable def indicatorISE (μ : Measure D) (c : ℝ) (f₁ f₂ : D → ℝ) : ℝ :=
  ∫ d, ((if f₁ d ≤ c then (1 : ℝ) else 0) - (if f₂ d ≤ c then (1 : ℝ) else 0)) ^ 2 ∂μ
lemma indicatorISE_def (μ : Measure D) (c : ℝ) (f₁ f₂ : D → ℝ) : indicatorISE μ c f₁ f₂ =
    ∫ d, ((if f₁ d ≤ c then (1 : ℝ) else 0) - (if f₂ d ≤ c then (1 : ℝ) else 0)) ^ 2 ∂μ := by rfl
@[simp, grind =] lemma indicatorISE_apply (μ : Measure D) (c : ℝ) (f₁ f₂ : D → ℝ) :
    indicatorISE μ c f₁ f₂ =
      ∫ d, ((if f₁ d ≤ c then (1 : ℝ) else 0) - (if f₂ d ≤ c then (1 : ℝ) else 0)) ^ 2 ∂μ :=
  by rfl
theorem indicatorISE_eq_profileISE (μ : Measure D) (c : ℝ) (f₁ f₂ : D → ℝ) :
    indicatorISE μ c f₁ f₂ = profileISE μ (fun d ↦ if f₁ d ≤ c then (1 : ℝ) else 0)
      (fun d ↦ if f₂ d ≤ c then (1 : ℝ) else 0) := by rfl
theorem profileISE_nonneg (μ : Measure D) (f₁ f₂ : D → ℝ) : 0 ≤ profileISE μ f₁ f₂ :=
  integral_nonneg fun d ↦ sq_nonneg (f₁ d - f₂ d)
theorem indicatorISE_nonneg (μ : Measure D) (c : ℝ) (f₁ f₂ : D → ℝ) :
    0 ≤ indicatorISE μ c f₁ f₂ := profileISE_nonneg μ _ _
theorem profileISE_comm (μ : Measure D) (f₁ f₂ : D → ℝ) :
    profileISE μ f₁ f₂ = profileISE μ f₂ f₁ :=
  integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
theorem indicatorISE_comm (μ : Measure D) (c : ℝ) (f₁ f₂ : D → ℝ) :
    indicatorISE μ c f₁ f₂ = indicatorISE μ c f₂ f₁ := profileISE_comm μ _ _
theorem profileISE_self (μ : Measure D) (f : D → ℝ) : profileISE μ f f = 0 := by simp
theorem indicatorISE_self (μ : Measure D) (c : ℝ) (f : D → ℝ) : indicatorISE μ c f f = 0 := by
  simp
theorem profileISE_restrict_Icc {tf : ℝ} (htf : 0 ≤ tf) (f₁ f₂ : ℝ → ℝ) :
    profileISE (volume.restrict (Set.Icc (0 : ℝ) tf)) f₁ f₂ =
      ∫ t in (0 : ℝ)..tf, (f₁ t - f₂ t) ^ 2 := by
  rw [profileISE_apply, MeasureTheory.integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le htf]
theorem indicatorISE_restrict_Icc {tf : ℝ} (htf : 0 ≤ tf) (c : ℝ) (f₁ f₂ : ℝ → ℝ) :
    indicatorISE (volume.restrict (Set.Icc (0 : ℝ) tf)) c f₁ f₂ =
      ∫ t in (0 : ℝ)..tf,
        ((if f₁ t ≤ c then (1 : ℝ) else 0) - (if f₂ t ≤ c then (1 : ℝ) else 0)) ^ 2 :=
  profileISE_restrict_Icc htf _ _
theorem indicatorISE_eq_measureReal_symmDiff (μ : Measure D) (c : ℝ) {f₁ f₂ : D → ℝ}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    indicatorISE μ c f₁ f₂ = μ.real (symmDiff {d | f₁ d ≤ c} {d | f₂ d ≤ c}) := by
  have hsd : MeasurableSet (symmDiff {d | f₁ d ≤ c} {d | f₂ d ≤ c}) :=
    (measurableSet_le hf₁ measurable_const).symmDiff (measurableSet_le hf₂ measurable_const)
  rw [indicatorISE_apply, ← integral_indicator_one hsd]
  refine integral_congr_ae (Filter.Eventually.of_forall fun d ↦ ?_)
  by_cases h1 : f₁ d ≤ c <;> by_cases h2 : f₂ d ≤ c <;> simp [Set.mem_symmDiff, h1, h2]
theorem abs_measureReal_sub_le_indicatorISE (μ : Measure D) [IsFiniteMeasure μ] (c : ℝ)
    {f₁ f₂ : D → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    |μ.real {d | f₁ d ≤ c} - μ.real {d | f₂ d ≤ c}| ≤ indicatorISE μ c f₁ f₂ := by
  rw [indicatorISE_eq_measureReal_symmDiff μ c hf₁ hf₂, abs_sub_le_iff]
  have hsub₁ : {d | f₁ d ≤ c} ⊆ {d | f₂ d ≤ c} ∪ symmDiff {d | f₁ d ≤ c} {d | f₂ d ≤ c} :=
    fun d hd ↦ by by_cases h2 : f₂ d ≤ c <;> [exact Or.inl h2; exact Or.inr (Or.inl ⟨hd, h2⟩)]
  have hsub₂ : {d | f₂ d ≤ c} ⊆ {d | f₁ d ≤ c} ∪ symmDiff {d | f₁ d ≤ c} {d | f₂ d ≤ c} :=
    fun d hd ↦ by by_cases h1 : f₁ d ≤ c <;> [exact Or.inl h1; exact Or.inr (Or.inr ⟨hd, h1⟩)]
  have hm₁ := (measureReal_mono hsub₁ (measure_ne_top μ _)).trans (measureReal_union_le _ _)
  have hm₂ := (measureReal_mono hsub₂ (measure_ne_top μ _)).trans (measureReal_union_le _ _)
  exact ⟨by linarith, by linarith⟩
theorem exists_seir_indicatorISE_zero_profileISE_pos :
    let μ := volume.restrict (Set.Icc (0 : ℝ) pandemicTf)
    let i₂ := decayInfected (1 / 100) pandemicEta
    IsSEIRTrajectory pandemicRho pandemicZeta pandemicEta pandemicTf 1 0 0 0
        (fun _ ↦ 1) 0 0 0 0 ∧
      IsSEIRTrajectory pandemicRho pandemicZeta pandemicEta pandemicTf 0 0 (1 / 100) (99 / 100)
        0 0 i₂ (decayRecovered (1 / 100) pandemicEta) 0 ∧
      indicatorISE μ pandemicIMax 0 i₂ = 0 ∧ 0 < profileISE μ 0 i₂ := by
  dsimp only; set μ := volume.restrict (Set.Icc (0 : ℝ) pandemicTf)
  refine ⟨isSEIRTrajectory_diseaseFree _ _ _ _ 1 0 0,
    (show (1 : ℝ) - 1 / 100 = 99 / 100 by norm_num) ▸
      isSEIRTrajectory_decay pandemicRho pandemicZeta pandemicEta pandemicTf (1 / 100) 0, ?_, ?_⟩
  · rw [indicatorISE_restrict_Icc (by simp : (0 : ℝ) ≤ pandemicTf)]
    have hzero : ∀ t ∈ Set.uIcc (0 : ℝ) pandemicTf, ((if (0 : ℝ → ℝ) t ≤ pandemicIMax then (1 : ℝ)
        else 0) - (if decayInfected (1 / 100) pandemicEta t ≤ pandemicIMax then (1 : ℝ) else 0)) ^
        2 = 0 := fun t ht ↦ by
      rw [Set.uIcc_of_le (by simp : (0 : ℝ) ≤ pandemicTf)] at ht
      have hexp_le : Real.exp (-pandemicEta * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by simp [pandemicEta_def]; nlinarith [ht.1])
      have hi₂ : decayInfected (1 / 100) pandemicEta t ≤ pandemicIMax := by
        simp only [decayInfected_apply, pandemicIMax_def]; linarith
      have h0 : (0 : ℝ → ℝ) t ≤ pandemicIMax := by simp [pandemicIMax_def]; norm_num
      rw [ite_eq_left_iff.mpr fun h ↦ (h h0).elim, ite_eq_left_iff.mpr fun h ↦ (h hi₂).elim]; ring
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
  · rw [profileISE_restrict_Icc (by simp : (0 : ℝ) ≤ pandemicTf)]
    set c := ((1 / 100 : ℝ) * Real.exp (-pandemicEta * pandemicTf)) ^ 2
    have hc_pos : 0 < c := sq_pos_of_pos (mul_pos (by norm_num) (Real.exp_pos _))
    have hcont : Continuous (fun t : ℝ ↦ ((0 : ℝ) - decayInfected (1 / 100) pandemicEta t) ^ 2) :=
      (continuous_const.sub (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).pow 2
    have hle : ∀ t ∈ Set.Icc (0 : ℝ) pandemicTf,
        c ≤ ((0 : ℝ) - decayInfected (1 / 100) pandemicEta t) ^ 2 := fun t ht ↦ by
      dsimp only [c]; rw [zero_sub, neg_sq, decayInfected_apply]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by simp [pandemicEta_def, pandemicTf_def] at ht ⊢; linarith [ht.2]))
        (by norm_num)) 2
    have hint_le := intervalIntegral.integral_mono_on (by simp : (0 : ℝ) ≤ pandemicTf)
      (intervalIntegrable_const (μ := volume)) (hcont.intervalIntegrable 0 pandemicTf) hle
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_le
    exact (mul_pos (by simp) hc_pos).trans_le hint_le
end ISE
end Papers.arxiv_2501_06353
