module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. M. Heidema, H. J. van Waarde, B.
   Besselink, "Learning in Memristive Neural Networks", arXiv:2507.15324,
   https://arxiv.org/abs/2507.15324v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15324.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Interconnected Hardware ANN Circuit Dynamics and Problem Formulations

This module formalizes the interconnected multi-layer memristive crossbar circuit implementing a
feedforward ANN (`arXiv:2507.15324v1`, Section II-D), signal regularity and multi-stage time
concatenation laws across sequentially executed experiments, and the formal specifications of the
Inference, Reading, and Writing problems (Section III).

## Main declarations

- `Papers.arxiv_2507_15324.hardwareVoltage`,
  `Papers.arxiv_2507_15324.hardwareFlux`,
  `Papers.arxiv_2507_15324.hardwareCurrent`,
  `Papers.arxiv_2507_15324.hardwareOutput`: interconnected hardware ANN circuit dynamics.
- `Papers.arxiv_2507_15324.IsLocallyBoundedMeasurable`,
  `Papers.arxiv_2507_15324.concatSignal`,
  `Papers.arxiv_2507_15324.isLocallyBoundedMeasurable_concatSignal_proj`,
  `Papers.arxiv_2507_15324.hardwareTrajectory_concatSignal_left`,
  `Papers.arxiv_2507_15324.hardwareTrajectory_concatSignal_right`,
  `Papers.arxiv_2507_15324.crossbarRowCurrent_concatSignal_left`,
  `Papers.arxiv_2507_15324.crossbarRowCurrent_concatSignal_right`: integrability propagation
  and exact semigroup concatenation of multi-stage hardware experiments.
- `Papers.arxiv_2507_15324.AdmissibleSchedule`,
  `Papers.arxiv_2507_15324.AdmissibleSchedule.idle`,
  `Papers.arxiv_2507_15324.AdmissibleSchedule.flux_idle`,
  `Papers.arxiv_2507_15324.AdmissibleSchedule.seq`,
  `Papers.arxiv_2507_15324.AdmissibleSchedule.flux_seq`,
  `Papers.arxiv_2507_15324.AdmissibleSchedule.u_intervalIntegrable`,
  `Papers.arxiv_2507_15324.AdmissibleSchedule.flux_intervalIntegrable`: bundled admissible
  hardware schedules, sequential composition semigroup laws, and interval integrability.
- `Papers.arxiv_2507_15324.SolvesInferenceProblem`,
  `Papers.arxiv_2507_15324.SolvesReadingProblem`,
  `Papers.arxiv_2507_15324.SolvesWritingProblem`: formal specifications of Problems 1, 2, and 3.

## Source correspondence

- `Memristors/ANN_in_hardware.tex` (`\label{eqn: hardware ANN}`, lines 15--24): circuit
  implementation of a multi-layer feedforward ANN.
- `Memristors/Problem.tex` (`\label{inference problem}`, lines 21--67): inference, reading, and
  writing problem statements.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2507_15324

open MeasureTheory Set
open scoped Matrix

/-! ### Section II-D: Interconnected Hardware Implementation of an ANN -/

section HardwareANN

/-- Layer-by-layer voltage potentials `P^0, …, P^L` of the interconnected hardware ANN circuit
with input `u`, initial flux matrices `φ₀`, and switch schedules `S`. -/
noncomputable def hardwareVoltage {L : ℕ} {n : Fin (L + 1) → ℕ} (σ W : ℝ → ℝ)
    (φ₀ : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (S : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (u : ℝ → Fin (n 0) → ℝ) : ∀ κ : Fin (L + 1), ℝ → Fin (n κ) → ℝ :=
  Fin.induction u fun ℓ prev t ↦
    applyActivation σ (crossbarRowCurrent W (φ₀ ℓ) (S ℓ) prev t)

/-- Flux matrix trajectory `φ^ℓ(t; φ₀^ℓ, P^{ℓ-1})` of the `ℓ`-th crossbar array in the hardware
ANN circuit. -/
noncomputable def hardwareFlux {L : ℕ} {n : Fin (L + 1) → ℕ} (σ W : ℝ → ℝ)
    (φ₀ : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (S : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (u : ℝ → Fin (n 0) → ℝ) (ℓ : Fin L) (t : ℝ) :
    Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ :=
  crossbarFluxTrajectory (φ₀ ℓ) (S ℓ) (hardwareVoltage σ W φ₀ S u ℓ.castSucc) t

/-- Row-terminal current `J_bar^ℓ(t; φ₀^ℓ, P^{ℓ-1})` of the `ℓ`-th crossbar array in the hardware
ANN circuit. -/
noncomputable def hardwareCurrent {L : ℕ} {n : Fin (L + 1) → ℕ} (σ W : ℝ → ℝ)
    (φ₀ : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (S : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (u : ℝ → Fin (n 0) → ℝ) (ℓ : Fin L) (t : ℝ) : Fin (n ℓ.succ) → ℝ :=
  crossbarRowCurrent W (φ₀ ℓ) (S ℓ) (hardwareVoltage σ W φ₀ S u ℓ.castSucc) t

/-- Network output `y(t) = P^L(t)` of the hardware ANN circuit. -/
noncomputable def hardwareOutput {L : ℕ} {n : Fin (L + 1) → ℕ} (σ W : ℝ → ℝ)
    (φ₀ : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (S : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (u : ℝ → Fin (n 0) → ℝ) (t : ℝ) : Fin (n (Fin.last L)) → ℝ :=
  hardwareVoltage σ W φ₀ S u (Fin.last L) t

@[simp]
theorem hardwareVoltage_zero {L : ℕ} {n : Fin (L + 1) → ℕ} (σ W : ℝ → ℝ)
    (φ₀ : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (S : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (u : ℝ → Fin (n 0) → ℝ) :
    hardwareVoltage σ W φ₀ S u 0 = u := by rfl

theorem hardwareFlux_def {L : ℕ} {n : Fin (L + 1) → ℕ} (σ W : ℝ → ℝ)
    (φ₀ : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (S : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (u : ℝ → Fin (n 0) → ℝ) (ℓ : Fin L) (t : ℝ) :
    hardwareFlux σ W φ₀ S u ℓ t =
      crossbarFluxTrajectory (φ₀ ℓ) (S ℓ) (hardwareVoltage σ W φ₀ S u ℓ.castSucc) t := by rfl

theorem hardwareCurrent_def {L : ℕ} {n : Fin (L + 1) → ℕ} (σ W : ℝ → ℝ)
    (φ₀ : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (S : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (u : ℝ → Fin (n 0) → ℝ) (ℓ : Fin L) (t : ℝ) :
    hardwareCurrent σ W φ₀ S u ℓ t =
      crossbarRowCurrent W (φ₀ ℓ) (S ℓ) (hardwareVoltage σ W φ₀ S u ℓ.castSucc) t := by rfl

@[simp]
theorem hardwareVoltage_succ {L : ℕ} {n : Fin (L + 1) → ℕ} (σ W : ℝ → ℝ)
    (φ₀ : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (S : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (u : ℝ → Fin (n 0) → ℝ) (ℓ : Fin L) (t : ℝ) :
    hardwareVoltage σ W φ₀ S u ℓ.succ t =
      applyActivation σ (hardwareCurrent σ W φ₀ S u ℓ t) := by rfl

@[simp]
theorem hardwareFlux_apply {L : ℕ} {n : Fin (L + 1) → ℕ} (σ W : ℝ → ℝ)
    (φ₀ : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (S : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (u : ℝ → Fin (n 0) → ℝ) (ℓ : Fin L) (t : ℝ)
    (a : Fin (n ℓ.succ)) (b : Fin (n ℓ.castSucc)) :
    hardwareFlux σ W φ₀ S u ℓ t a b =
      φ₀ ℓ a b + ∫ r in (0 : ℝ)..t, S ℓ r a b * hardwareVoltage σ W φ₀ S u ℓ.castSucc r b := by
  simp [hardwareFlux]

@[simp]
theorem hardwareFlux_zero {L : ℕ} {n : Fin (L + 1) → ℕ} (σ W : ℝ → ℝ)
    (φ₀ : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (S : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (u : ℝ → Fin (n 0) → ℝ) (ℓ : Fin L) :
    hardwareFlux σ W φ₀ S u ℓ 0 = φ₀ ℓ := by
  ext a b
  simp

@[simp]
theorem hardwareCurrent_apply {L : ℕ} {n : Fin (L + 1) → ℕ} (σ W : ℝ → ℝ)
    (φ₀ : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (S : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (u : ℝ → Fin (n 0) → ℝ) (ℓ : Fin L) (t : ℝ) (a : Fin (n ℓ.succ)) :
    hardwareCurrent σ W φ₀ S u ℓ t a =
      ∑ b : Fin (n ℓ.castSucc),
        W (hardwareFlux σ W φ₀ S u ℓ t a b) * S ℓ t a b *
          hardwareVoltage σ W φ₀ S u ℓ.castSucc t b := by
  exact crossbarRowCurrent_apply W (φ₀ ℓ) (S ℓ) (hardwareVoltage σ W φ₀ S u ℓ.castSucc) t a

theorem hardwareOutput_def {L : ℕ} {n : Fin (L + 1) → ℕ} (σ W : ℝ → ℝ)
    (φ₀ : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (S : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (u : ℝ → Fin (n 0) → ℝ) (t : ℝ) :
    hardwareOutput σ W φ₀ S u t = hardwareVoltage σ W φ₀ S u (Fin.last L) t := by rfl

@[simp]
theorem hardwareOutput_apply {L : ℕ} {n : Fin (L + 1) → ℕ} (σ W : ℝ → ℝ)
    (φ₀ : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (S : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (u : ℝ → Fin (n 0) → ℝ) (t : ℝ) (k : Fin (n (Fin.last L))) :
    hardwareOutput σ W φ₀ S u t k = hardwareVoltage σ W φ₀ S u (Fin.last L) t k := by rfl

/-! ### Regularity, Integrability, and Time-Concatenation of Hardware Signals -/

/-- A scalar signal `g : ℝ → ℝ` is measurable and bounded on every compact interval, ensuring
`IntervalIntegrable` across all layers of the hardware ANN circuit. -/
def IsLocallyBoundedMeasurable (g : ℝ → ℝ) : Prop :=
  Measurable g ∧ ∀ a b : ℝ, ∃ M : ℝ, ∀ t ∈ uIcc a b, |g t| ≤ M

theorem isLocallyBoundedMeasurable_def (g : ℝ → ℝ) :
    IsLocallyBoundedMeasurable g =
      (Measurable g ∧ ∀ a b : ℝ, ∃ M : ℝ, ∀ t ∈ uIcc a b, |g t| ≤ M) := by rfl

@[simp]
theorem isLocallyBoundedMeasurable_iff {g : ℝ → ℝ} :
    IsLocallyBoundedMeasurable g ↔
      Measurable g ∧ ∀ a b : ℝ, ∃ M : ℝ, ∀ t ∈ uIcc a b, |g t| ≤ M := by rfl

theorem IsLocallyBoundedMeasurable.measurable {g : ℝ → ℝ} (hg : IsLocallyBoundedMeasurable g) :
    Measurable g := hg.1

theorem IsLocallyBoundedMeasurable.bounded {g : ℝ → ℝ} (hg : IsLocallyBoundedMeasurable g)
    (a b : ℝ) : ∃ M : ℝ, ∀ t ∈ uIcc a b, |g t| ≤ M := hg.2 a b

theorem isLocallyBoundedMeasurable_const (c : ℝ) :
    IsLocallyBoundedMeasurable (fun _ : ℝ ↦ c) :=
  ⟨measurable_const, fun _ _ ↦ ⟨|c|, fun _ _ ↦ le_rfl⟩⟩

theorem isLocallyBoundedMeasurable_of_continuous {g : ℝ → ℝ} (hg : Continuous g) :
    IsLocallyBoundedMeasurable g := by
  refine ⟨hg.measurable, fun a b ↦ ?_⟩
  obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn hg.continuousOn
  exact ⟨M, fun t ht ↦ by simpa [Real.norm_eq_abs] using hM t ht⟩

theorem IsLocallyBoundedMeasurable.mul {f g : ℝ → ℝ}
    (hf : IsLocallyBoundedMeasurable f) (hg : IsLocallyBoundedMeasurable g) :
    IsLocallyBoundedMeasurable (fun t ↦ f t * g t) := by
  refine ⟨hf.1.mul hg.1, fun a b ↦ ?_⟩
  obtain ⟨Mf, hMf⟩ := hf.2 a b
  obtain ⟨Mg, hMg⟩ := hg.2 a b
  refine ⟨|Mf| * |Mg|, fun t ht ↦ ?_⟩
  rw [abs_mul]
  exact mul_le_mul (le_trans (hMf t ht) (le_abs_self Mf))
    (le_trans (hMg t ht) (le_abs_self Mg)) (abs_nonneg _) (abs_nonneg _)

theorem IsLocallyBoundedMeasurable.add {f g : ℝ → ℝ}
    (hf : IsLocallyBoundedMeasurable f) (hg : IsLocallyBoundedMeasurable g) :
    IsLocallyBoundedMeasurable (fun t ↦ f t + g t) := by
  refine ⟨hf.1.add hg.1, fun a b ↦ ?_⟩
  obtain ⟨Mf, hMf⟩ := hf.2 a b
  obtain ⟨Mg, hMg⟩ := hg.2 a b
  exact ⟨Mf + Mg, fun t ht ↦ le_trans (abs_add_le _ _) (add_le_add (hMf t ht) (hMg t ht))⟩

theorem IsLocallyBoundedMeasurable.comp_continuous {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : IsLocallyBoundedMeasurable g) :
    IsLocallyBoundedMeasurable (fun t ↦ f (g t)) := by
  refine ⟨hf.measurable.comp hg.1, fun a b ↦ ?_⟩
  obtain ⟨Mg, hMg⟩ := hg.2 a b
  have hcomp : IsCompact (Icc (-|Mg|) |Mg|) := isCompact_Icc
  obtain ⟨Mf, hMf⟩ := hcomp.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨Mf, fun t ht ↦ ?_⟩
  have hgt : g t ∈ Icc (-|Mg|) |Mg| := abs_le.mp (le_trans (hMg t ht) (le_abs_self Mg))
  simpa [Real.norm_eq_abs] using hMf (g t) hgt

theorem IsLocallyBoundedMeasurable.intervalIntegrable {g : ℝ → ℝ}
    (hg : IsLocallyBoundedMeasurable g) (a b : ℝ) :
    IntervalIntegrable g volume a b := by
  obtain ⟨M, hM⟩ := hg.2 a b
  refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := |M|))
    hg.1.aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_uIoc fun t ht ↦ ?_
  dsimp only
  rw [Real.norm_eq_abs]
  exact le_trans (hM t (uIoc_subset_uIcc ht)) (le_abs_self M)

private lemma continuous_intervalIntegral_of_locallyBoundedMeasurable {g : ℝ → ℝ}
    (hg : IsLocallyBoundedMeasurable g) :
    Continuous (fun t : ℝ ↦ ∫ r in (0 : ℝ)..t, g r) :=
  intervalIntegral.continuous_primitive (fun a b ↦ hg.intervalIntegrable a b) 0

/-- Every layer voltage `P^κ` in the hardware ANN is locally bounded and measurable (hence
`IntervalIntegrable` on all compact intervals) whenever `σ` and `W` are continuous and the external
input `u` and switches `S` are locally bounded and measurable. -/
theorem isLocallyBoundedMeasurable_hardwareVoltage {L : ℕ} {n : Fin (L + 1) → ℕ}
    {σ W : ℝ → ℝ} (hσ : Continuous σ) (hW : Continuous W)
    (φ₀ : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    {S : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ}
    {u : ℝ → Fin (n 0) → ℝ}
    (hS : ∀ ℓ a b, IsLocallyBoundedMeasurable (fun t ↦ S ℓ t a b))
    (hu : ∀ j, IsLocallyBoundedMeasurable (fun t ↦ u t j)) :
    ∀ (κ : Fin (L + 1)) (i : Fin (n κ)),
      IsLocallyBoundedMeasurable (fun t ↦ hardwareVoltage σ W φ₀ S u κ t i) := by
  refine Fin.induction (fun j ↦ by simpa using hu j) (fun ℓ ih a ↦ ?_)
  have hflux : ∀ b : Fin (n ℓ.castSucc),
      Continuous (fun t ↦ hardwareFlux σ W φ₀ S u ℓ t a b) := fun b ↦ by
    have hprod := (hS ℓ a b).mul (ih b)
    have hc : Continuous (fun t ↦ φ₀ ℓ a b +
        ∫ r in (0 : ℝ)..t, S ℓ r a b * hardwareVoltage σ W φ₀ S u ℓ.castSucc r b) :=
      continuous_const.add (continuous_intervalIntegral_of_locallyBoundedMeasurable hprod)
    exact hc.congr fun t ↦ (hardwareFlux_apply σ W φ₀ S u ℓ t a b).symm
  have hsum : IsLocallyBoundedMeasurable (fun t ↦ hardwareCurrent σ W φ₀ S u ℓ t a) := by
    have hterm : ∀ b : Fin (n ℓ.castSucc), IsLocallyBoundedMeasurable
        (fun t ↦ W (hardwareFlux σ W φ₀ S u ℓ t a b) * S ℓ t a b *
          hardwareVoltage σ W φ₀ S u ℓ.castSucc t b) := fun b ↦
      ((isLocallyBoundedMeasurable_of_continuous (hW.comp (hflux b))).mul (hS ℓ a b)).mul (ih b)
    classical
    simpa [hardwareCurrent_apply] using
      Finset.induction_on (Finset.univ : Finset (Fin (n ℓ.castSucc)))
        (by simpa using isLocallyBoundedMeasurable_const 0)
        (fun b s hbs hs ↦ by simpa [Finset.sum_insert hbs] using (hterm b).add hs)
  simpa [hardwareVoltage_succ] using hsum.comp_continuous hσ

/-- Concatenation of two time-indexed signals at switching time `T₁`: follows `g₁` on `(-∞, T₁]`
and the time-shifted signal `t ↦ g₂ (t - T₁)` on `(T₁, ∞)`. -/
noncomputable def concatSignal {α : Type*} (T₁ : ℝ) (g₁ g₂ : ℝ → α) (t : ℝ) : α :=
  if t ≤ T₁ then g₁ t else g₂ (t - T₁)

theorem concatSignal_def {α : Type*} (T₁ : ℝ) (g₁ g₂ : ℝ → α) (t : ℝ) :
    concatSignal T₁ g₁ g₂ t = if t ≤ T₁ then g₁ t else g₂ (t - T₁) := by rfl

@[simp]
theorem concatSignal_of_le {α : Type*} {T₁ t : ℝ} (ht : t ≤ T₁) (g₁ g₂ : ℝ → α) :
    concatSignal T₁ g₁ g₂ t = g₁ t := by
  simp [concatSignal, ht]

@[simp]
theorem concatSignal_of_gt {α : Type*} {T₁ t : ℝ} (ht : T₁ < t) (g₁ g₂ : ℝ → α) :
    concatSignal T₁ g₁ g₂ t = g₂ (t - T₁) := by
  simp [concatSignal, not_le.mpr ht]

theorem IsLocallyBoundedMeasurable.concatSignal {T₁ : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hg₁ : IsLocallyBoundedMeasurable g₁) (hg₂ : IsLocallyBoundedMeasurable g₂) :
    IsLocallyBoundedMeasurable (Papers.arxiv_2507_15324.concatSignal T₁ g₁ g₂) := by
  refine ⟨Measurable.ite measurableSet_Iic hg₁.1 (hg₂.1.comp (measurable_id.sub_const T₁)),
    fun a b ↦ ?_⟩
  obtain ⟨M₁, hM₁⟩ := hg₁.2 a b
  obtain ⟨M₂, hM₂⟩ := hg₂.2 (a - T₁) (b - T₁)
  refine ⟨max M₁ M₂, fun t ht ↦ ?_⟩
  by_cases hle : t ≤ T₁
  · rw [concatSignal_of_le hle]
    exact le_trans (hM₁ t ht) (le_max_left _ _)
  · rw [concatSignal_of_gt (not_le.mp hle)]
    have ht' : t - T₁ ∈ uIcc (a - T₁) (b - T₁) := by
      rcases le_total a b with hab | hba
      · rw [uIcc_of_le hab] at ht
        rw [uIcc_of_le (by linarith)]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · rw [uIcc_of_ge hba] at ht
        rw [uIcc_of_ge (by linarith)]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact le_trans (hM₂ (t - T₁) ht') (le_max_right _ _)

/-- Pointwise projection of a concatenated signal `concatSignal T₁ g₁ g₂` preserves local
boundedness and measurability. -/
theorem isLocallyBoundedMeasurable_concatSignal_proj {α : Type*} (T₁ : ℝ) (g₁ g₂ : ℝ → α)
    (p : α → ℝ) (h₁ : IsLocallyBoundedMeasurable (fun t ↦ p (g₁ t)))
    (h₂ : IsLocallyBoundedMeasurable (fun t ↦ p (g₂ t))) :
    IsLocallyBoundedMeasurable (fun t ↦ p (concatSignal T₁ g₁ g₂ t)) := by
  have heq : (fun t ↦ p (concatSignal T₁ g₁ g₂ t)) =
      concatSignal T₁ (fun t ↦ p (g₁ t)) (fun t ↦ p (g₂ t)) := by
    ext t
    by_cases ht : t ≤ T₁
    · simp [concatSignal_of_le ht]
    · simp [concatSignal_of_gt (not_le.mp ht)]
  exact heq ▸ h₁.concatSignal h₂

/-- On `[0, T₁]`, concatenating inputs `(u₁, S₁)` with `(u₂, S₂)` at `T₁` produces the exact same
hardware voltages, fluxes, and currents as `(u₁, S₁)`. -/
theorem hardwareTrajectory_concatSignal_left {L : ℕ} {n : Fin (L + 1) → ℕ}
    (σ W : ℝ → ℝ)
    (φ₀ : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (S₁ S₂ : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (u₁ u₂ : ℝ → Fin (n 0) → ℝ) {T₁ : ℝ} :
    let Scat : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ :=
      fun ℓ ↦ concatSignal T₁ (S₁ ℓ) (S₂ ℓ)
    let ucat : ℝ → Fin (n 0) → ℝ := concatSignal T₁ u₁ u₂
    (∀ κ : Fin (L + 1), ∀ t ∈ Icc 0 T₁,
      hardwareVoltage σ W φ₀ Scat ucat κ t = hardwareVoltage σ W φ₀ S₁ u₁ κ t) ∧
    (∀ ℓ : Fin L, ∀ t ∈ Icc 0 T₁,
      hardwareFlux σ W φ₀ Scat ucat ℓ t = hardwareFlux σ W φ₀ S₁ u₁ ℓ t ∧
      hardwareCurrent σ W φ₀ Scat ucat ℓ t = hardwareCurrent σ W φ₀ S₁ u₁ ℓ t) := by
  intro Scat ucat
  have hflux_of_volt : ∀ (ℓ : Fin L),
      (∀ t ∈ Icc 0 T₁,
        hardwareVoltage σ W φ₀ Scat ucat ℓ.castSucc t =
          hardwareVoltage σ W φ₀ S₁ u₁ ℓ.castSucc t) →
      ∀ t ∈ Icc 0 T₁,
        hardwareFlux σ W φ₀ Scat ucat ℓ t = hardwareFlux σ W φ₀ S₁ u₁ ℓ t ∧
        hardwareCurrent σ W φ₀ Scat ucat ℓ t = hardwareCurrent σ W φ₀ S₁ u₁ ℓ t := by
    intro ℓ hv t ht
    have hfl : hardwareFlux σ W φ₀ Scat ucat ℓ t = hardwareFlux σ W φ₀ S₁ u₁ ℓ t := by
      ext a b
      simp only [hardwareFlux_apply]
      congr 1
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le ht.1] at hr
      have hrT : r ∈ Icc 0 T₁ := ⟨hr.1, le_trans hr.2 ht.2⟩
      have hSr : Scat ℓ r a b = S₁ ℓ r a b := by simp [Scat, concatSignal_of_le hrT.2]
      rw [hSr, hv r hrT]
    refine ⟨hfl, ?_⟩
    ext a
    rw [hardwareCurrent_apply, hardwareCurrent_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hfb : hardwareFlux σ W φ₀ Scat ucat ℓ t a b = hardwareFlux σ W φ₀ S₁ u₁ ℓ t a b :=
      congrArg (fun M ↦ M a b) hfl
    have hSt : Scat ℓ t a b = S₁ ℓ t a b := by simp [Scat, concatSignal_of_le ht.2]
    rw [hfb, hSt, hv t ht]
  have hvolt : ∀ κ : Fin (L + 1), ∀ t ∈ Icc 0 T₁,
      hardwareVoltage σ W φ₀ Scat ucat κ t = hardwareVoltage σ W φ₀ S₁ u₁ κ t := by
    refine Fin.induction (fun t ht ↦ ?_) (fun ℓ ih t ht ↦ ?_)
    · simp [ucat, concatSignal_of_le ht.2]
    · simp [hardwareVoltage_succ, (hflux_of_volt ℓ ih t ht).2]
  exact ⟨hvolt, fun ℓ t ht ↦ hflux_of_volt ℓ (hvolt ℓ.castSucc) t ht⟩

/-- After switching time `T₁ ≥ 0`, the concatenated hardware flux at `T₁ + τ` (`τ ≥ 0`) equals the
stage-2 hardware flux at `τ` initialized from `φ₁ = hardwareFlux … T₁`, and for `τ > 0` the layer
voltages and currents at `T₁ + τ` equal those of stage 2 at `τ`. -/
theorem hardwareTrajectory_concatSignal_right {L : ℕ} {n : Fin (L + 1) → ℕ}
    {σ W : ℝ → ℝ} (hσ : Continuous σ) (hW : Continuous W)
    (φ₀ : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    {S₁ S₂ : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ}
    {u₁ u₂ : ℝ → Fin (n 0) → ℝ}
    (hS₁ : ∀ ℓ a b, IsLocallyBoundedMeasurable (fun t ↦ S₁ ℓ t a b))
    (hS₂ : ∀ ℓ a b, IsLocallyBoundedMeasurable (fun t ↦ S₂ ℓ t a b))
    (hu₁ : ∀ j, IsLocallyBoundedMeasurable (fun t ↦ u₁ t j))
    (hu₂ : ∀ j, IsLocallyBoundedMeasurable (fun t ↦ u₂ t j))
    {T₁ : ℝ} (hT₁ : 0 ≤ T₁) :
    let Scat : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ :=
      fun ℓ ↦ concatSignal T₁ (S₁ ℓ) (S₂ ℓ)
    let ucat : ℝ → Fin (n 0) → ℝ := concatSignal T₁ u₁ u₂
    let φ₁ : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ :=
      fun ℓ ↦ hardwareFlux σ W φ₀ S₁ u₁ ℓ T₁
    (∀ κ : Fin (L + 1), ∀ τ > 0,
      hardwareVoltage σ W φ₀ Scat ucat κ (T₁ + τ) = hardwareVoltage σ W φ₁ S₂ u₂ κ τ) ∧
    (∀ ℓ : Fin L,
      (∀ τ ≥ 0, hardwareFlux σ W φ₀ Scat ucat ℓ (T₁ + τ) = hardwareFlux σ W φ₁ S₂ u₂ ℓ τ) ∧
      (∀ τ > 0, hardwareCurrent σ W φ₀ Scat ucat ℓ (T₁ + τ) = hardwareCurrent σ W φ₁ S₂ u₂ ℓ τ)) :=
  by
  intro Scat ucat φ₁
  have hScat : ∀ ℓ a b, IsLocallyBoundedMeasurable (fun t ↦ Scat ℓ t a b) := fun ℓ a b ↦
    isLocallyBoundedMeasurable_concatSignal_proj T₁ (S₁ ℓ) (S₂ ℓ) (fun M ↦ M a b)
      (hS₁ ℓ a b) (hS₂ ℓ a b)
  have hucat : ∀ j, IsLocallyBoundedMeasurable (fun t ↦ ucat t j) := fun j ↦
    isLocallyBoundedMeasurable_concatSignal_proj T₁ u₁ u₂ (fun v ↦ v j) (hu₁ j) (hu₂ j)
  have hVcat := isLocallyBoundedMeasurable_hardwareVoltage hσ hW φ₀ hScat hucat
  have hleft := hardwareTrajectory_concatSignal_left σ W φ₀ S₁ S₂ u₁ u₂ (T₁ := T₁)
  have hflux_of_volt : ∀ (ℓ : Fin L),
      (∀ τ > 0,
        hardwareVoltage σ W φ₀ Scat ucat ℓ.castSucc (T₁ + τ) =
          hardwareVoltage σ W φ₁ S₂ u₂ ℓ.castSucc τ) →
      ∀ τ ≥ 0, hardwareFlux σ W φ₀ Scat ucat ℓ (T₁ + τ) = hardwareFlux σ W φ₁ S₂ u₂ ℓ τ := by
    intro ℓ hv τ hτ
    rcases eq_or_lt_of_le hτ with rfl | hτpos
    · simpa [φ₁] using (hleft.2 ℓ T₁ ⟨hT₁, le_rfl⟩).1
    · ext a b
      let g : ℝ → ℝ := fun r ↦ Scat ℓ r a b * hardwareVoltage σ W φ₀ Scat ucat ℓ.castSucc r b
      have hint1 : IntervalIntegrable g volume 0 T₁ :=
        ((hScat ℓ a b).mul (hVcat ℓ.castSucc b)).intervalIntegrable 0 T₁
      have hint2 : IntervalIntegrable g volume T₁ (T₁ + τ) :=
        ((hScat ℓ a b).mul (hVcat ℓ.castSucc b)).intervalIntegrable T₁ (T₁ + τ)
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
      have h1 : φ₀ ℓ a b + ∫ r in (0 : ℝ)..T₁, g r = φ₁ ℓ a b := by
        have hm := congrArg (fun M ↦ M a b) (hleft.2 ℓ T₁ ⟨hT₁, le_rfl⟩).1
        rw [hardwareFlux_apply] at hm
        exact hm
      have hshift : (∫ r in T₁..(T₁ + τ), g r) =
          ∫ s in (0 : ℝ)..τ,
            S₂ ℓ s a b * hardwareVoltage σ W φ₁ S₂ u₂ ℓ.castSucc s b := by
        have hcomp := intervalIntegral.integral_comp_add_left g T₁ (a := 0) (b := τ)
        rw [add_zero] at hcomp
        rw [← hcomp]
        refine intervalIntegral.integral_congr_ae
          (Filter.Eventually.of_forall fun s hs_mem ↦ ?_)
        rw [uIoc_of_le hτpos.le] at hs_mem
        have hspos : 0 < s := hs_mem.1
        have hgt : T₁ < T₁ + s := by linarith
        have hSc : Scat ℓ (T₁ + s) a b = S₂ ℓ s a b := by
          simp [Scat, concatSignal_of_gt hgt]
        change Scat ℓ (T₁ + s) a b * hardwareVoltage σ W φ₀ Scat ucat ℓ.castSucc (T₁ + s) b = _
        rw [hSc, hv s hspos]
      rw [hardwareFlux_apply, hardwareFlux_apply]
      change φ₀ ℓ a b + ∫ r in (0 : ℝ)..(T₁ + τ), g r = _
      linarith
  have hcurr_of_volt : ∀ (ℓ : Fin L),
      (∀ τ > 0,
        hardwareVoltage σ W φ₀ Scat ucat ℓ.castSucc (T₁ + τ) =
          hardwareVoltage σ W φ₁ S₂ u₂ ℓ.castSucc τ) →
      ∀ τ > 0, hardwareCurrent σ W φ₀ Scat ucat ℓ (T₁ + τ) = hardwareCurrent σ W φ₁ S₂ u₂ ℓ τ := by
    intro ℓ hv τ hτ
    have hfl := hflux_of_volt ℓ hv τ hτ.le
    have hgt : T₁ < T₁ + τ := by linarith
    ext a
    rw [hardwareCurrent_apply, hardwareCurrent_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hfb : hardwareFlux σ W φ₀ Scat ucat ℓ (T₁ + τ) a b =
        hardwareFlux σ W φ₁ S₂ u₂ ℓ τ a b := congrArg (fun M ↦ M a b) hfl
    have hSt : Scat ℓ (T₁ + τ) a b = S₂ ℓ τ a b := by simp [Scat, concatSignal_of_gt hgt]
    rw [hfb, hSt, hv τ hτ]
  have hvolt : ∀ κ : Fin (L + 1), ∀ τ > 0,
      hardwareVoltage σ W φ₀ Scat ucat κ (T₁ + τ) = hardwareVoltage σ W φ₁ S₂ u₂ κ τ := by
    refine Fin.induction (fun τ hτ ↦ ?_) (fun ℓ ih τ hτ ↦ ?_)
    · have hgt : T₁ < T₁ + τ := by linarith
      ext j
      simp [ucat, concatSignal_of_gt hgt]
    · simp [hardwareVoltage_succ, hcurr_of_volt ℓ ih τ hτ]
  exact ⟨hvolt, fun ℓ ↦ ⟨hflux_of_volt ℓ (hvolt ℓ.castSucc), hcurr_of_volt ℓ (hvolt ℓ.castSucc)⟩⟩

/-- On `[0, T₁]`, the crossbar row current measured from an arbitrary reference flux `φ_bar` under
concatenated inputs equals the stage-1 row current from `φ_bar`. -/
theorem crossbarRowCurrent_concatSignal_left {L : ℕ} {n : Fin (L + 1) → ℕ} (σ W : ℝ → ℝ)
    (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ)
    (S₁ S₂ : ∀ κ : Fin L, ℝ → Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ)
    (u₁ u₂ : ℝ → Fin (n 0) → ℝ) {T₁ : ℝ} (ℓ : Fin L)
    (φ_bar : Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ) {t : ℝ} (ht : t ∈ Icc 0 T₁) :
    crossbarRowCurrent W φ_bar (concatSignal T₁ (S₁ ℓ) (S₂ ℓ))
        (hardwareVoltage σ W φ₀ (fun κ ↦ concatSignal T₁ (S₁ κ) (S₂ κ))
          (concatSignal T₁ u₁ u₂) ℓ.castSucc) t =
      crossbarRowCurrent W φ_bar (S₁ ℓ) (hardwareVoltage σ W φ₀ S₁ u₁ ℓ.castSucc) t := by
  have hleft := hardwareTrajectory_concatSignal_left σ W φ₀ S₁ S₂ u₁ u₂ (T₁ := T₁)
  have hfl_bar : crossbarFluxTrajectory φ_bar (concatSignal T₁ (S₁ ℓ) (S₂ ℓ))
      (hardwareVoltage σ W φ₀ (fun κ ↦ concatSignal T₁ (S₁ κ) (S₂ κ))
        (concatSignal T₁ u₁ u₂) ℓ.castSucc) t =
      crossbarFluxTrajectory φ_bar (S₁ ℓ) (hardwareVoltage σ W φ₀ S₁ u₁ ℓ.castSucc) t := by
    ext a b
    have hfl0 := congrArg (fun M ↦ M a b) (hleft.2 ℓ t ht).1
    rw [hardwareFlux_apply, hardwareFlux_apply] at hfl0
    rw [crossbarFluxTrajectory_apply, crossbarFluxTrajectory_apply]
    linarith
  rw [crossbarRowCurrent_def, crossbarRowCurrent_def, hfl_bar, concatSignal_of_le ht.2,
    hleft.1 ℓ.castSucc t ht]

/-- After switching time `T₁ ≥ 0`, if stage 1 restores `hardwareFlux ... T₁ = φ₀`, then the
crossbar row current measured from an arbitrary reference flux `φ_mat` at `T₁ + s` (`s > 0`)
equals the stage-2 row current from `φ_mat` at `s`. -/
theorem crossbarRowCurrent_concatSignal_right {L : ℕ} {n : Fin (L + 1) → ℕ} {σ W : ℝ → ℝ}
    (hσ : Continuous σ) (hW : Continuous W)
    (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ)
    {S₁ S₂ : ∀ κ : Fin L, ℝ → Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ}
    {u₁ u₂ : ℝ → Fin (n 0) → ℝ}
    (hS₁ : ∀ κ a b, IsLocallyBoundedMeasurable (fun t ↦ S₁ κ t a b))
    (hS₂ : ∀ κ a b, IsLocallyBoundedMeasurable (fun t ↦ S₂ κ t a b))
    (hu₁ : ∀ i, IsLocallyBoundedMeasurable (fun t ↦ u₁ t i))
    (hu₂ : ∀ i, IsLocallyBoundedMeasurable (fun t ↦ u₂ t i))
    {T₁ : ℝ} (hT₁ : 0 ≤ T₁) (hRest₁ : ∀ κ : Fin L, hardwareFlux σ W φ₀ S₁ u₁ κ T₁ = φ₀ κ)
    (ℓ : Fin L) (φ_mat : Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ) {s : ℝ} (hs : 0 < s) :
    crossbarRowCurrent W φ_mat (concatSignal T₁ (S₁ ℓ) (S₂ ℓ))
        (hardwareVoltage σ W φ₀ (fun κ ↦ concatSignal T₁ (S₁ κ) (S₂ κ))
          (concatSignal T₁ u₁ u₂) ℓ.castSucc) (T₁ + s) =
      crossbarRowCurrent W φ_mat (S₂ ℓ) (hardwareVoltage σ W φ₀ S₂ u₂ ℓ.castSucc) s := by
  have hright := hardwareTrajectory_concatSignal_right hσ hW φ₀ hS₁ hS₂ hu₁ hu₂ hT₁
  have hφ₁ : (fun κ ↦ hardwareFlux σ W φ₀ S₁ u₁ κ T₁) = φ₀ := funext hRest₁
  have hV : hardwareVoltage σ W φ₀ (fun κ ↦ concatSignal T₁ (S₁ κ) (S₂ κ))
      (concatSignal T₁ u₁ u₂) ℓ.castSucc (T₁ + s) =
      hardwareVoltage σ W φ₀ S₂ u₂ ℓ.castSucc s := by
    simpa [hφ₁] using hright.1 ℓ.castSucc s hs
  have hF : hardwareFlux σ W φ₀ (fun κ ↦ concatSignal T₁ (S₁ κ) (S₂ κ))
      (concatSignal T₁ u₁ u₂) ℓ (T₁ + s) = hardwareFlux σ W φ₀ S₂ u₂ ℓ s := by
    simpa [hφ₁] using (hright.2 ℓ).1 s hs.le
  have hfl_mat : crossbarFluxTrajectory φ_mat (concatSignal T₁ (S₁ ℓ) (S₂ ℓ))
      (hardwareVoltage σ W φ₀ (fun κ ↦ concatSignal T₁ (S₁ κ) (S₂ κ))
        (concatSignal T₁ u₁ u₂) ℓ.castSucc) (T₁ + s) =
      crossbarFluxTrajectory φ_mat (S₂ ℓ) (hardwareVoltage σ W φ₀ S₂ u₂ ℓ.castSucc) s := by
    ext a b
    have hfl0 := congrArg (fun M ↦ M a b) hF
    rw [hardwareFlux_apply, hardwareFlux_apply] at hfl0
    rw [crossbarFluxTrajectory_apply, crossbarFluxTrajectory_apply]
    linarith
  rw [crossbarRowCurrent_def, crossbarRowCurrent_def, hfl_mat,
    concatSignal_of_gt (by linarith : T₁ < T₁ + s), add_sub_cancel_left, hV]

end HardwareANN

/-! ### Admissible Hardware Schedules and Sequential Composition -/

section AdmissibleSchedules

/-- Bundled admissible hardware control schedule `(T, u, S)` with non-negative horizon `T`,
locally bounded measurable input voltages `u` and switch matrices `S`, and binary `{0, 1}`
switch values at all times. -/
structure AdmissibleSchedule (L : ℕ) (n : Fin (L + 1) → ℕ) where
  /-- Horizon duration `T ≥ 0`. -/
  T : ℝ
  /-- External input voltage schedule `u : ℝ → ℝ^{n_0}`. -/
  u : ℝ → Fin (n 0) → ℝ
  /-- Layer-wise crossbar switch schedule `S^κ : ℝ → ℝ^{n_κ × n_{κ-1}}`. -/
  S : ∀ κ : Fin L, ℝ → Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ
  /-- Non-negativity of the horizon `T`. -/
  hT : 0 ≤ T
  /-- Local boundedness and measurability of every input voltage channel. -/
  hu : ∀ idx : Fin (n 0), IsLocallyBoundedMeasurable (fun t ↦ u t idx)
  /-- Local boundedness and measurability of every switch matrix entry. -/
  hS_meas : ∀ (κ : Fin L) (a : Fin (n κ.succ)) (b : Fin (n κ.castSucc)),
    IsLocallyBoundedMeasurable (fun t ↦ S κ t a b)
  /-- Binary `{0, 1}` switch condition across all layers and times. -/
  hS_sw : ∀ (κ : Fin L) (t : ℝ), IsSwitchMatrix (S κ t)

/-- Zero-duration idle schedule `(T = 0, u = 0, S = 0)`. -/
def AdmissibleSchedule.idle {L : ℕ} {n : Fin (L + 1) → ℕ} : AdmissibleSchedule L n where
  T := 0
  u := fun _ _ ↦ 0
  S := fun _ _ _ ↦ 0
  hT := le_rfl
  hu _ := isLocallyBoundedMeasurable_const 0
  hS_meas _ _ _ := isLocallyBoundedMeasurable_const 0
  hS_sw _ _ := isSwitchMatrix_zero

@[simp]
theorem AdmissibleSchedule.idle_T {L : ℕ} {n : Fin (L + 1) → ℕ} :
    (AdmissibleSchedule.idle (L := L) (n := n)).T = 0 := by rfl

@[simp]
theorem AdmissibleSchedule.idle_u {L : ℕ} {n : Fin (L + 1) → ℕ} :
    (AdmissibleSchedule.idle (L := L) (n := n)).u = fun _ _ ↦ 0 := by rfl

@[simp]
theorem AdmissibleSchedule.idle_S {L : ℕ} {n : Fin (L + 1) → ℕ} :
    (AdmissibleSchedule.idle (L := L) (n := n)).S = fun _ _ _ ↦ 0 := by rfl

/-- The zero-duration idle schedule leaves every crossbar flux matrix unchanged at `φ₀ κ`. -/
theorem AdmissibleSchedule.flux_idle {L : ℕ} {n : Fin (L + 1) → ℕ} (σ W : ℝ → ℝ)
    (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ) (κ : Fin L) :
    hardwareFlux σ W φ₀ (AdmissibleSchedule.idle (L := L) (n := n)).S
      AdmissibleSchedule.idle.u κ (AdmissibleSchedule.idle (L := L) (n := n)).T = φ₀ κ := by
  simp only [AdmissibleSchedule.idle_T, hardwareFlux_zero]

/-- Sequential composition `c₁.seq c₂` executing `c₁` on `[0, c₁.T]` followed by `c₂` shifted
to `(c₁.T, c₁.T + c₂.T]`. -/
noncomputable def AdmissibleSchedule.seq {L : ℕ} {n : Fin (L + 1) → ℕ}
    (c₁ c₂ : AdmissibleSchedule L n) : AdmissibleSchedule L n where
  T := c₁.T + c₂.T
  u := concatSignal c₁.T c₁.u c₂.u
  S κ := concatSignal c₁.T (c₁.S κ) (c₂.S κ)
  hT := add_nonneg c₁.hT c₂.hT
  hu idx := isLocallyBoundedMeasurable_concatSignal_proj c₁.T c₁.u c₂.u (fun v ↦ v idx)
    (c₁.hu idx) (c₂.hu idx)
  hS_meas κ a b := isLocallyBoundedMeasurable_concatSignal_proj c₁.T (c₁.S κ) (c₂.S κ)
    (fun M ↦ M a b) (c₁.hS_meas κ a b) (c₂.hS_meas κ a b)
  hS_sw κ t := by
    by_cases ht : t ≤ c₁.T
    · rw [concatSignal_of_le ht]
      exact c₁.hS_sw κ t
    · rw [concatSignal_of_gt (not_le.mp ht)]
      exact c₂.hS_sw κ (t - c₁.T)

@[simp]
theorem AdmissibleSchedule.seq_T {L : ℕ} {n : Fin (L + 1) → ℕ}
    (c₁ c₂ : AdmissibleSchedule L n) : (c₁.seq c₂).T = c₁.T + c₂.T := by rfl

@[simp]
theorem AdmissibleSchedule.seq_u {L : ℕ} {n : Fin (L + 1) → ℕ}
    (c₁ c₂ : AdmissibleSchedule L n) : (c₁.seq c₂).u = concatSignal c₁.T c₁.u c₂.u := by rfl

@[simp]
theorem AdmissibleSchedule.seq_S {L : ℕ} {n : Fin (L + 1) → ℕ}
    (c₁ c₂ : AdmissibleSchedule L n) :
    (c₁.seq c₂).S = fun κ ↦ concatSignal c₁.T (c₁.S κ) (c₂.S κ) := by rfl

/-- Semigroup law for hardware flux under sequential schedule composition `c₁.seq c₂`. -/
theorem AdmissibleSchedule.flux_seq {L : ℕ} {n : Fin (L + 1) → ℕ} {σ W : ℝ → ℝ}
    (hσ : Continuous σ) (hW : Continuous W)
    (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ)
    (c₁ c₂ : AdmissibleSchedule L n) (κ : Fin L) :
    hardwareFlux σ W φ₀ (c₁.seq c₂).S (c₁.seq c₂).u κ (c₁.seq c₂).T =
      hardwareFlux σ W (fun κ' ↦ hardwareFlux σ W φ₀ c₁.S c₁.u κ' c₁.T) c₂.S c₂.u κ c₂.T :=
  ((hardwareTrajectory_concatSignal_right hσ hW φ₀
    c₁.hS_meas c₂.hS_meas c₁.hu c₂.hu c₁.hT).2 κ).1 c₂.T c₂.hT

/-- Every input voltage channel of an admissible schedule `c` is interval integrable on
`[0, c.T]`. -/
theorem AdmissibleSchedule.u_intervalIntegrable {L : ℕ} {n : Fin (L + 1) → ℕ}
    (c : AdmissibleSchedule L n) (j : Fin (n 0)) :
    IntervalIntegrable (fun r ↦ c.u r j) volume 0 c.T :=
  (c.hu j).intervalIntegrable 0 c.T

/-- Every crossbar flux integrand `S^ℓ_{ab}(r) P^{ℓ-1}_b(r)` induced by an admissible schedule `c`
is interval integrable on `[0, c.T]`. -/
theorem AdmissibleSchedule.flux_intervalIntegrable {L : ℕ} {n : Fin (L + 1) → ℕ}
    (c : AdmissibleSchedule L n) {σ W : ℝ → ℝ} (hσ : Continuous σ) (hW : Continuous W)
    (φ₀ : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (ℓ : Fin L) (a : Fin (n ℓ.succ)) (b : Fin (n ℓ.castSucc)) :
    IntervalIntegrable (fun r ↦ c.S ℓ r a b * hardwareVoltage σ W φ₀ c.S c.u ℓ.castSucc r b)
      volume 0 c.T :=
  ((c.hS_meas ℓ a b).mul
    (isLocallyBoundedMeasurable_hardwareVoltage hσ hW φ₀ c.hS_meas c.hu
      ℓ.castSucc b)).intervalIntegrable 0 c.T

end AdmissibleSchedules

/-! ### Section III: Inference, Reading, and Writing Problem Specifications -/

section Problems

/-- All-ones switch schedule `S^ℓ(t) = 1_{n_ℓ × n_{ℓ-1}}` used in the inference problem. -/
def allClosedSwitches {L : ℕ} {n : Fin (L + 1) → ℕ} :
    ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ :=
  fun _ _ ↦ Matrix.of fun _ _ ↦ 1

@[simp]
theorem allClosedSwitches_apply {L : ℕ} {n : Fin (L + 1) → ℕ} (ℓ : Fin L) (t : ℝ)
    (a : Fin (n ℓ.succ)) (b : Fin (n ℓ.castSucc)) :
    allClosedSwitches ℓ t a b = 1 := by rfl

theorem isSwitchMatrix_allClosedSwitches {L : ℕ} {n : Fin (L + 1) → ℕ} (ℓ : Fin L) (t : ℝ) :
    IsSwitchMatrix (allClosedSwitches (n := n) ℓ t) :=
  isSwitchMatrix_ones

/-- Formal specification of the **Inference Problem** (`Problem 1`): horizon `T > 0` and
encoding/decoding maps `(Λ_enc, Λ_dec)` (with `Λ_dec` depending only on `y|_{[0, T]}`) evaluate
`annEval σ M_hat u_hat` on the all-switches-closed hardware ANN with integrable trajectories on
`[0, T]` while restoring every flux matrix `φ^ℓ(T) = φ₀^ℓ` non-invasively. -/
def SolvesInferenceProblem {L : ℕ} {n : Fin (L + 1) → ℕ} (σ W : ℝ → ℝ)
    (M_hat : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (T : ℝ)
    (Λ_enc : (Fin (n 0) → ℝ) → ℝ → Fin (n 0) → ℝ)
    (Λ_dec : (ℝ → Fin (n (Fin.last L)) → ℝ) → Fin (n (Fin.last L)) → ℝ) : Prop :=
  0 < T ∧
    (∀ y₁ y₂ : ℝ → Fin (n (Fin.last L)) → ℝ, (∀ t ∈ Icc 0 T, y₁ t = y₂ t) → Λ_dec y₁ = Λ_dec y₂) ∧
    ∀ (u_hat : Fin (n 0) → ℝ)
      (φ₀ : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ),
      (∀ ℓ : Fin L, memductanceMatrix W (φ₀ ℓ) = M_hat ℓ) →
        (∀ j : Fin (n 0), IntervalIntegrable (fun r ↦ Λ_enc u_hat r j) volume 0 T) ∧
        (∀ (ℓ : Fin L) (a : Fin (n ℓ.succ)) (b : Fin (n ℓ.castSucc)),
          IntervalIntegrable
            (fun r ↦ allClosedSwitches (n := n) ℓ r a b *
              hardwareVoltage σ W φ₀ allClosedSwitches (Λ_enc u_hat) ℓ.castSucc r b)
            volume 0 T) ∧
        Λ_dec (hardwareOutput σ W φ₀ allClosedSwitches (Λ_enc u_hat)) = annEval σ M_hat u_hat ∧
        ∀ ℓ : Fin L, hardwareFlux σ W φ₀ allClosedSwitches (Λ_enc u_hat) ℓ T = φ₀ ℓ

theorem solvesInferenceProblem_def {L : ℕ} {n : Fin (L + 1) → ℕ} (σ W : ℝ → ℝ)
    (M_hat : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (T : ℝ)
    (Λ_enc : (Fin (n 0) → ℝ) → ℝ → Fin (n 0) → ℝ)
    (Λ_dec : (ℝ → Fin (n (Fin.last L)) → ℝ) → Fin (n (Fin.last L)) → ℝ) :
    SolvesInferenceProblem σ W M_hat T Λ_enc Λ_dec =
      (0 < T ∧
        (∀ y₁ y₂ : ℝ → Fin (n (Fin.last L)) → ℝ,
          (∀ t ∈ Icc 0 T, y₁ t = y₂ t) → Λ_dec y₁ = Λ_dec y₂) ∧
        ∀ (u_hat : Fin (n 0) → ℝ)
          (φ₀ : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ),
          (∀ ℓ : Fin L, memductanceMatrix W (φ₀ ℓ) = M_hat ℓ) →
            (∀ j : Fin (n 0), IntervalIntegrable (fun r ↦ Λ_enc u_hat r j) volume 0 T) ∧
            (∀ (ℓ : Fin L) (a : Fin (n ℓ.succ)) (b : Fin (n ℓ.castSucc)),
              IntervalIntegrable
                (fun r ↦ allClosedSwitches (n := n) ℓ r a b *
                  hardwareVoltage σ W φ₀ allClosedSwitches (Λ_enc u_hat) ℓ.castSucc r b)
                volume 0 T) ∧
            Λ_dec (hardwareOutput σ W φ₀ allClosedSwitches (Λ_enc u_hat)) = annEval σ M_hat u_hat ∧
            ∀ ℓ : Fin L, hardwareFlux σ W φ₀ allClosedSwitches (Λ_enc u_hat) ℓ T = φ₀ ℓ) := by rfl

/-- Formal specification of the **Reading Problem** (`Problem 2`): horizon `T ≥ 0`, integrable input
voltage `P₀`, and binary switch schedules `S` induce integrable layer trajectories on `[0, T]` and
uniquely identify every initial memductance matrix `W(φ₀^ℓ)` from measured row currents
`J_bar^ℓ(t; φ₀^ℓ, P^{ℓ-1})` on `[0, T]` while restoring `φ^ℓ(T) = φ₀^ℓ`. -/
def SolvesReadingProblem {L : ℕ} {n : Fin (L + 1) → ℕ} (σ W : ℝ → ℝ)
    (T : ℝ) (P₀ : ℝ → Fin (n 0) → ℝ)
    (S : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ) : Prop :=
  0 ≤ T ∧
    (∀ (ℓ : Fin L), ∀ t ∈ Icc 0 T, IsSwitchMatrix (S ℓ t)) ∧
    (∀ j : Fin (n 0), IntervalIntegrable (fun r ↦ P₀ r j) volume 0 T) ∧
    ∀ (φ₀ : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ) (ℓ : Fin L),
      (∀ (a : Fin (n ℓ.succ)) (b : Fin (n ℓ.castSucc)),
        IntervalIntegrable
          (fun r ↦ S ℓ r a b * hardwareVoltage σ W φ₀ S P₀ ℓ.castSucc r b) volume 0 T) ∧
      (∀ φ₀_bar : Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ,
        (∀ t ∈ Icc 0 T,
          crossbarRowCurrent W (φ₀ ℓ) (S ℓ) (hardwareVoltage σ W φ₀ S P₀ ℓ.castSucc) t =
            crossbarRowCurrent W φ₀_bar (S ℓ) (hardwareVoltage σ W φ₀ S P₀ ℓ.castSucc) t) →
          memductanceMatrix W (φ₀ ℓ) = memductanceMatrix W φ₀_bar) ∧
      hardwareFlux σ W φ₀ S P₀ ℓ T = φ₀ ℓ

theorem solvesReadingProblem_def {L : ℕ} {n : Fin (L + 1) → ℕ} (σ W : ℝ → ℝ)
    (T : ℝ) (P₀ : ℝ → Fin (n 0) → ℝ)
    (S : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ) :
    SolvesReadingProblem σ W T P₀ S =
      (0 ≤ T ∧
        (∀ (ℓ : Fin L), ∀ t ∈ Icc 0 T, IsSwitchMatrix (S ℓ t)) ∧
        (∀ j : Fin (n 0), IntervalIntegrable (fun r ↦ P₀ r j) volume 0 T) ∧
        ∀ (φ₀ : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ) (ℓ : Fin L),
          (∀ (a : Fin (n ℓ.succ)) (b : Fin (n ℓ.castSucc)),
            IntervalIntegrable
              (fun r ↦ S ℓ r a b * hardwareVoltage σ W φ₀ S P₀ ℓ.castSucc r b) volume 0 T) ∧
          (∀ φ₀_bar : Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ,
            (∀ t ∈ Icc 0 T,
              crossbarRowCurrent W (φ₀ ℓ) (S ℓ) (hardwareVoltage σ W φ₀ S P₀ ℓ.castSucc) t =
                crossbarRowCurrent W φ₀_bar (S ℓ) (hardwareVoltage σ W φ₀ S P₀ ℓ.castSucc) t) →
              memductanceMatrix W (φ₀ ℓ) = memductanceMatrix W φ₀_bar) ∧
          hardwareFlux σ W φ₀ S P₀ ℓ T = φ₀ ℓ) := by rfl

/-- Full-network consequence of `SolvesReadingProblem`: if two complete initial flux configurations
`φ₀` and `φ₀_bar` produce identical measured currents `J_bar^ℓ(t)` across all layers `ℓ ∈ [L]` for
all `t ∈ [0, T]`, then `W(φ₀^ℓ) = W(φ₀_bar^ℓ)` for every `ℓ ∈ [L]`. -/
theorem SolvesReadingProblem.memductanceMatrix_eq_of_hardwareCurrent_eq
    {L : ℕ} {n : Fin (L + 1) → ℕ} {σ W : ℝ → ℝ} {T : ℝ} {P₀ : ℝ → Fin (n 0) → ℝ}
    {S : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ}
    (hRead : SolvesReadingProblem σ W T P₀ S)
    {φ₀ φ₀_bar : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ}
    (hJ : ∀ (ℓ : Fin L), ∀ t ∈ Icc 0 T,
      hardwareCurrent σ W φ₀ S P₀ ℓ t = hardwareCurrent σ W φ₀_bar S P₀ ℓ t) :
    ∀ ℓ : Fin L, memductanceMatrix W (φ₀ ℓ) = memductanceMatrix W (φ₀_bar ℓ) := by
  have hV : ∀ (κ : Fin (L + 1)), ∀ t ∈ Icc 0 T,
      hardwareVoltage σ W φ₀ S P₀ κ t = hardwareVoltage σ W φ₀_bar S P₀ κ t := by
    refine Fin.induction (fun t _ ↦ rfl) (fun ℓ _ t ht ↦ ?_)
    simp [hardwareVoltage_succ, hJ ℓ t ht]
  intro ℓ
  refine (hRead.2.2.2 φ₀ ℓ).2.1 (φ₀_bar ℓ) fun t ht ↦ ?_
  have hcur := hJ ℓ t ht
  have hv_all : crossbarRowCurrent W (φ₀_bar ℓ) (S ℓ)
      (hardwareVoltage σ W φ₀_bar S P₀ ℓ.castSucc) t =
      crossbarRowCurrent W (φ₀_bar ℓ) (S ℓ)
        (hardwareVoltage σ W φ₀ S P₀ ℓ.castSucc) t := by
    ext a
    rw [crossbarRowCurrent_apply, crossbarRowCurrent_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hfl : crossbarFluxTrajectory (φ₀_bar ℓ) (S ℓ)
        (hardwareVoltage σ W φ₀_bar S P₀ ℓ.castSucc) t a b =
        crossbarFluxTrajectory (φ₀_bar ℓ) (S ℓ)
          (hardwareVoltage σ W φ₀ S P₀ ℓ.castSucc) t a b := by
      simp only [crossbarFluxTrajectory_apply]
      congr 1
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le ht.1] at hr
      rw [hV ℓ.castSucc r ⟨hr.1, le_trans hr.2 ht.2⟩]
    rw [hfl, hV ℓ.castSucc t ht]
  simpa [hardwareCurrent_def, hv_all] using hcur

/-- Formal specification of the **Writing Problem** (`Problem 3`): for tolerance `ε > 0`, desired
positive memductance matrices `W_d^ℓ`, and initial fluxes `φ₀`, horizon `T ≥ 0`, integrable input
voltage `P₀`, and binary switch schedules `S` induce integrable layer trajectories on `[0, T]` and
steer every memristor within `ε` of `W_{d, kj}^ℓ` at time `T`. -/
def SolvesWritingProblem {L : ℕ} {n : Fin (L + 1) → ℕ} (σ W : ℝ → ℝ)
    (ε : ℝ)
    (W_d : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (φ₀ : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (T : ℝ) (P₀ : ℝ → Fin (n 0) → ℝ)
    (S : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ) : Prop :=
  0 ≤ T ∧
    (∀ (ℓ : Fin L), ∀ t ∈ Icc 0 T, IsSwitchMatrix (S ℓ t)) ∧
    (∀ j : Fin (n 0), IntervalIntegrable (fun r ↦ P₀ r j) volume 0 T) ∧
    (∀ (ℓ : Fin L) (a : Fin (n ℓ.succ)) (b : Fin (n ℓ.castSucc)),
      IntervalIntegrable
        (fun r ↦ S ℓ r a b * hardwareVoltage σ W φ₀ S P₀ ℓ.castSucc r b) volume 0 T) ∧
    ∀ (ℓ : Fin L) (k : Fin (n ℓ.succ)) (j : Fin (n ℓ.castSucc)),
      |W_d ℓ k j - W (hardwareFlux σ W φ₀ S P₀ ℓ T k j)| ≤ ε

theorem solvesWritingProblem_def {L : ℕ} {n : Fin (L + 1) → ℕ} (σ W : ℝ → ℝ)
    (ε : ℝ)
    (W_d : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (φ₀ : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
    (T : ℝ) (P₀ : ℝ → Fin (n 0) → ℝ)
    (S : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ) :
    SolvesWritingProblem σ W ε W_d φ₀ T P₀ S =
      (0 ≤ T ∧
        (∀ (ℓ : Fin L), ∀ t ∈ Icc 0 T, IsSwitchMatrix (S ℓ t)) ∧
        (∀ j : Fin (n 0), IntervalIntegrable (fun r ↦ P₀ r j) volume 0 T) ∧
        (∀ (ℓ : Fin L) (a : Fin (n ℓ.succ)) (b : Fin (n ℓ.castSucc)),
          IntervalIntegrable
            (fun r ↦ S ℓ r a b * hardwareVoltage σ W φ₀ S P₀ ℓ.castSucc r b) volume 0 T) ∧
        ∀ (ℓ : Fin L) (k : Fin (n ℓ.succ)) (j : Fin (n ℓ.castSucc)),
          |W_d ℓ k j - W (hardwareFlux σ W φ₀ S P₀ ℓ T k j)| ≤ ε) := by rfl

end Problems

end Papers.arxiv_2507_15324
