module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Atamas, Sergey Dashkovskiy, Vitalii
   Slynko, "Integral gains for non-autonomous Wazewski systems", arXiv:2503.09471,
   https://arxiv.org/abs/2503.09471. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_09471/README.md.
-/

public import PaperLib.Analysis.ODE.LogarithmicNorm

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Non-Autonomous Linear Systems, Evolution Operator, and Cauchy Solutions

Formalizes the linear-ODE and evolution-operator preliminaries of Atamas, Dashkovskiy, and Slynko
(`arXiv:2503.09471v1`, Section II, `main.tex` lines 145–168) on complete real normed spaces:
* Locally Bochner-integrable operator families (`IsLocBochnerIntegrableFrom`) and Carathéodory
  Cauchy solutions (`IsCauchySolutionFrom`).
* The two-parameter evolution operator (`evolutionOp`) and forward trajectory (`trajFrom`), with
  cocycle (`evolutionOp_comp`), inverse (`ringInverse_evolutionOp`), joint continuity
  (`continuousOn_evolutionOp`), almost-everywhere forward/backward derivative identities
  (`ae_hasDerivAt_evolutionOp_fst`, `ae_hasDerivAt_evolutionOp_snd`), backward absolute continuity
  (`evolutionOp_snd_ac_and_ae_hasDerivAt`), and Cauchy-solution existence and uniqueness.

## Main declarations

* `Papers.arxiv_2503_09471.IsLocBochnerIntegrableFrom`,
  `Papers.arxiv_2503_09471.IsCauchySolutionFrom`,
  `Papers.arxiv_2503_09471.evolutionOp`, `Papers.arxiv_2503_09471.trajFrom`.
* `Papers.arxiv_2503_09471.evolutionOp_comp`,
  `Papers.arxiv_2503_09471.ae_hasDerivAt_evolutionOp_fst`,
  `Papers.arxiv_2503_09471.ae_hasDerivAt_evolutionOp_snd`,
  `Papers.arxiv_2503_09471.isCauchySolutionFrom_trajFrom`,
  `Papers.arxiv_2503_09471.eqOn_trajFrom_of_isCauchySolutionFrom`.

## Source correspondence

* `main.tex` lines 146–168 (`\eqref{1}`, `\eqref{1*}`, `\eqref{1**}`):
  `IsLocBochnerIntegrableFrom`, `IsCauchySolutionFrom`, `evolutionOp`, `trajFrom`,
  `evolutionOp_comp`, `continuousOn_evolutionOp`, `ae_hasDerivAt_evolutionOp_fst`,
  `ae_hasDerivAt_evolutionOp_snd`, `isCauchySolutionFrom_trajFrom`,
  `eqOn_trajFrom_of_isCauchySolutionFrom`.

## Formalization Notes

* In `main.tex` line 166 (`\eqref{1**}`), the backward time derivative of the evolution operator
  is written as $\frac{\partial}{\partial s}\Omega(t,s) = -A(s)\Omega(t,s)$, reversing the
  non-commuting composition order; the true identity proved in `ae_hasDerivAt_evolutionOp_snd` is
  $\frac{\partial}{\partial s}\Omega(t,s) = -\Omega(t,s) A(s)$.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal ENNReal

namespace Papers.arxiv_2503_09471

section LinearSystems

/-- A time-dependent operator or vector family `A : ℝ → G` is *locally Bochner integrable on
`[τ, ∞)`* if for every `a ≤ b` with `τ ≤ a`, `A` is a.e. strongly measurable on `[a, b]` and
`s ↦ ‖A s‖` is integrable on `[a, b]`. -/
@[expose] def IsLocBochnerIntegrableFrom {G : Type*} [NormedAddCommGroup G]
    (τ : ℝ) (A : ℝ → G) : Prop :=
  ∀ a b : ℝ, τ ≤ a → a ≤ b →
    AEStronglyMeasurable A (volume.restrict (Icc a b)) ∧
      IntegrableOn (fun s ↦ ‖A s‖) (Icc a b) volume

theorem isLocBochnerIntegrableFrom_def {G : Type*} [NormedAddCommGroup G] (τ : ℝ) (A : ℝ → G) :
    IsLocBochnerIntegrableFrom τ A =
      (∀ a b : ℝ, τ ≤ a → a ≤ b →
        AEStronglyMeasurable A (volume.restrict (Icc a b)) ∧
          IntegrableOn (fun s ↦ ‖A s‖) (Icc a b) volume) := rfl

@[simp, grind =]
theorem isLocBochnerIntegrableFrom_iff {G : Type*} [NormedAddCommGroup G] (τ : ℝ) (A : ℝ → G) :
    IsLocBochnerIntegrableFrom τ A ↔
      ∀ a b : ℝ, τ ≤ a → a ≤ b →
        AEStronglyMeasurable A (volume.restrict (Icc a b)) ∧
          IntegrableOn (fun s ↦ ‖A s‖) (Icc a b) volume := Iff.rfl

section LocIntAPI

variable {G : Type*} [NormedAddCommGroup G]

theorem IsLocBochnerIntegrableFrom.aestronglyMeasurable {τ : ℝ} {A : ℝ → G}
    (hA : IsLocBochnerIntegrableFrom τ A) {a b : ℝ} (ha : τ ≤ a) (hab : a ≤ b) :
    AEStronglyMeasurable A (volume.restrict (Icc a b)) := (hA a b ha hab).1

theorem IsLocBochnerIntegrableFrom.integrableOn_norm {τ : ℝ} {A : ℝ → G}
    (hA : IsLocBochnerIntegrableFrom τ A) {a b : ℝ} (ha : τ ≤ a) (hab : a ≤ b) :
    IntegrableOn (fun s ↦ ‖A s‖) (Icc a b) volume := (hA a b ha hab).2

theorem IsLocBochnerIntegrableFrom.integrableOn {τ : ℝ} {A : ℝ → G}
    (hA : IsLocBochnerIntegrableFrom τ A) {a b : ℝ} (ha : τ ≤ a) (hab : a ≤ b) :
    IntegrableOn A (Icc a b) volume :=
  (integrable_norm_iff (hA.aestronglyMeasurable ha hab)).mp (hA.integrableOn_norm ha hab)

theorem IsLocBochnerIntegrableFrom.aestronglyMeasurable_uIcc {τ : ℝ} {A : ℝ → G}
    (hA : IsLocBochnerIntegrableFrom τ A) {s t : ℝ} (hs : τ ≤ s) (ht : τ ≤ t) :
    AEStronglyMeasurable A (volume.restrict (uIcc s t)) :=
  hA.aestronglyMeasurable (le_min hs ht) min_le_max

theorem IsLocBochnerIntegrableFrom.integrableOn_norm_uIcc {τ : ℝ} {A : ℝ → G}
    (hA : IsLocBochnerIntegrableFrom τ A) {s t : ℝ} (hs : τ ≤ s) (ht : τ ≤ t) :
    IntegrableOn (fun r ↦ ‖A r‖) (uIcc s t) volume :=
  hA.integrableOn_norm (le_min hs ht) min_le_max

theorem IsLocBochnerIntegrableFrom.mono_tau {τ τ' : ℝ} {A : ℝ → G}
    (hA : IsLocBochnerIntegrableFrom τ A) (hτ : τ ≤ τ') : IsLocBochnerIntegrableFrom τ' A :=
  fun a b ha hab ↦ hA a b (hτ.trans ha) hab

theorem ContinuousOn.isLocBochnerIntegrableFrom {τ : ℝ} {A : ℝ → G}
    (hA : ContinuousOn A (Ici τ)) : IsLocBochnerIntegrableFrom τ A := by
  intro a b ha hab
  have hsub : Icc a b ⊆ Ici τ := fun _ hx ↦ ha.trans hx.1
  have hI : IntegrableOn A (Icc a b) volume := (hA.mono hsub).integrableOn_Icc
  exact ⟨hI.aestronglyMeasurable, hI.norm⟩

end LocIntAPI

/-- A curve `x : ℝ → E` is a *Cauchy solution from `(t₀, x₀)`* if it is continuous on `[t₀, ∞)` and
satisfies `x(t) = x₀ + ∫ s in t₀..t, A s (x s)` for all `t ≥ t₀`. -/
@[expose] def IsCauchySolutionFrom {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℝ → E →L[ℝ] E) (t₀ : ℝ) (x₀ : E) (x : ℝ → E) : Prop :=
  ContinuousOn x (Ici t₀) ∧ ∀ t : ℝ, t₀ ≤ t → x t = x₀ + ∫ s in t₀..t, A s (x s)

theorem isCauchySolutionFrom_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℝ → E →L[ℝ] E) (t₀ : ℝ) (x₀ : E) (x : ℝ → E) :
    IsCauchySolutionFrom A t₀ x₀ x =
      (ContinuousOn x (Ici t₀) ∧ ∀ t : ℝ, t₀ ≤ t → x t = x₀ + ∫ s in t₀..t, A s (x s)) := rfl

@[simp, grind =]
theorem isCauchySolutionFrom_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℝ → E →L[ℝ] E) (t₀ : ℝ) (x₀ : E) (x : ℝ → E) :
    IsCauchySolutionFrom A t₀ x₀ x ↔
      ContinuousOn x (Ici t₀) ∧ ∀ t : ℝ, t₀ ≤ t → x t = x₀ + ∫ s in t₀..t, A s (x s) := Iff.rfl

theorem IsCauchySolutionFrom.continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → E →L[ℝ] E} {t₀ : ℝ} {x₀ : E} {x : ℝ → E} (hx : IsCauchySolutionFrom A t₀ x₀ x) :
    ContinuousOn x (Ici t₀) := hx.1

theorem IsCauchySolutionFrom.at_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → E →L[ℝ] E} {t₀ : ℝ} {x₀ : E} {x : ℝ → E} (hx : IsCauchySolutionFrom A t₀ x₀ x) :
    x t₀ = x₀ := by
  simpa using hx.2 t₀ le_rfl

section EvolutionOp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The two-parameter evolution operator `Ω(t, s)` of `ẋ = A(t)x`. -/
@[expose] noncomputable def evolutionOp (A : ℝ → E →L[ℝ] E) (t s : ℝ) : E →L[ℝ] E :=
  ODE.l1LinearPropagator A t s

theorem evolutionOp_def (A : ℝ → E →L[ℝ] E) (t s : ℝ) :
    evolutionOp A t s = ODE.l1LinearPropagator A t s := rfl

@[simp, grind =]
theorem evolutionOp_self (A : ℝ → E →L[ℝ] E) (t : ℝ) :
    evolutionOp A t t = 1 :=
  ODE.l1LinearPropagator_self A t

/-- The forward trajectory `t ↦ evolutionOp A t t₀ x₀` starting at `(t₀, x₀)`. -/
@[expose] noncomputable def trajFrom (A : ℝ → E →L[ℝ] E) (t₀ : ℝ) (x₀ : E) (t : ℝ) : E :=
  evolutionOp A t t₀ x₀

theorem trajFrom_def (A : ℝ → E →L[ℝ] E) (t₀ : ℝ) (x₀ : E) (t : ℝ) :
    trajFrom A t₀ x₀ t = evolutionOp A t t₀ x₀ := rfl

@[simp, grind =]
theorem trajFrom_apply (A : ℝ → E →L[ℝ] E) (t₀ : ℝ) (x₀ : E) (t : ℝ) :
    trajFrom A t₀ x₀ t = evolutionOp A t t₀ x₀ := rfl

theorem trajFrom_self (A : ℝ → E →L[ℝ] E) (t₀ : ℝ) (x₀ : E) :
    trajFrom A t₀ x₀ t₀ = x₀ := by
  simp [trajFrom]

/-- Cocycle (Chapman–Kolmogorov) property `Ω(t, s) ∘L Ω(s, t₀) = Ω(t, t₀)` for `t, s, t₀ ≥ τ`. -/
theorem evolutionOp_comp {τ : ℝ} {A : ℝ → E →L[ℝ] E} (hA : IsLocBochnerIntegrableFrom τ A)
    {t s t₀ : ℝ} (ht : τ ≤ t) (hs : τ ≤ s) (ht₀ : τ ≤ t₀) :
    (evolutionOp A t s).comp (evolutionOp A s t₀) = evolutionOp A t t₀ := by
  set a := min t (min s t₀)
  set b := max t (max s t₀)
  have ha : τ ≤ a := le_min ht (le_min hs ht₀)
  have hab : a ≤ b := le_trans (min_le_left _ _) (le_max_left _ _)
  exact ODE.l1LinearPropagator_comp hab (hA.aestronglyMeasurable ha hab)
    (hA.integrableOn_norm ha hab)
    ⟨(min_le_right _ _).trans (min_le_right _ _),
      (le_max_right _ _).trans' (le_max_right _ _)⟩
    ⟨(min_le_right _ _).trans (min_le_left _ _),
      (le_max_right _ _).trans' (le_max_left _ _)⟩
    ⟨min_le_left _ _, le_max_left _ _⟩

theorem evolutionOp_comp_swap {τ : ℝ} {A : ℝ → E →L[ℝ] E} (hA : IsLocBochnerIntegrableFrom τ A)
    {t s : ℝ} (ht : τ ≤ t) (hs : τ ≤ s) :
    (evolutionOp A s t).comp (evolutionOp A t s) = 1 :=
  ODE.l1LinearPropagator_comp_swap (hA.aestronglyMeasurable_uIcc hs ht)
    (hA.integrableOn_norm_uIcc hs ht)

theorem isUnit_evolutionOp {τ : ℝ} {A : ℝ → E →L[ℝ] E} (hA : IsLocBochnerIntegrableFrom τ A)
    {t s : ℝ} (ht : τ ≤ t) (hs : τ ≤ s) : IsUnit (evolutionOp A t s) :=
  ODE.isUnit_l1LinearPropagator (hA.aestronglyMeasurable_uIcc hs ht)
    (hA.integrableOn_norm_uIcc hs ht)

theorem ringInverse_evolutionOp {τ : ℝ} {A : ℝ → E →L[ℝ] E} (hA : IsLocBochnerIntegrableFrom τ A)
    {t s : ℝ} (ht : τ ≤ t) (hs : τ ≤ s) :
    Ring.inverse (evolutionOp A t s) = evolutionOp A s t := by
  have h1 : evolutionOp A s t * evolutionOp A t s = 1 := evolutionOp_comp_swap hA ht hs
  have h2 : evolutionOp A t s * evolutionOp A s t = 1 := evolutionOp_comp_swap hA hs ht
  let u : (E →L[ℝ] E)ˣ := ⟨evolutionOp A t s, evolutionOp A s t, h2, h1⟩
  simpa [u] using Ring.inverse_unit u

/-- Continuity of `t ↦ evolutionOp A t s` on `Ici τ` for each `s ≥ τ`. -/
theorem continuousOn_evolutionOp_fst {τ : ℝ} {A : ℝ → E →L[ℝ] E}
    (hA : IsLocBochnerIntegrableFrom τ A) {s : ℝ} (hs : τ ≤ s) :
    ContinuousOn (fun t ↦ evolutionOp A t s) (Ici τ) := by
  intro t (ht : τ ≤ t)
  set b := max t s + 1
  have hτb : τ ≤ b := by
    have h1 : τ ≤ max t s := ht.trans (le_max_left t s)
    dsimp [b]; linarith
  have htb : t < b := by
    have h1 : t ≤ max t s := le_max_left t s
    dsimp [b]; linarith
  have hsb : s ≤ b := by
    have h1 : s ≤ max t s := le_max_right t s
    dsimp [b]; linarith
  have hs_mem : s ∈ Icc τ b := ⟨hs, hsb⟩
  have h_ac := ODE.absolutelyContinuousOnInterval_l1LinearPropagator hτb
    (hA.aestronglyMeasurable le_rfl hτb) (hA.integrableOn_norm le_rfl hτb) hs_mem
  have h_nhds : Icc τ b ∈ 𝓝[Ici τ] t := by
    rw [mem_nhdsWithin]
    refine ⟨Iio b, isOpen_Iio, htb, ?_⟩
    rintro r ⟨hr_lt, hr_ge⟩
    exact ⟨hr_ge, hr_lt.le⟩
  have hcont : ContinuousOn (fun r ↦ evolutionOp A r s) (Icc τ b) := by
    have hcont' : ContinuousOn (fun r ↦ ODE.l1LinearPropagator A r s) (uIcc τ b) :=
      h_ac.continuousOn
    rwa [uIcc_of_le hτb] at hcont'
  exact (hcont t ⟨ht, htb.le⟩).mono_of_mem_nhdsWithin h_nhds

/-- Continuity of `s ↦ evolutionOp A t s` on `Ici τ` for each `t ≥ τ`. -/
theorem continuousOn_evolutionOp_snd {τ : ℝ} {A : ℝ → E →L[ℝ] E}
    (hA : IsLocBochnerIntegrableFrom τ A) {t : ℝ} (ht : τ ≤ t) :
    ContinuousOn (fun s ↦ evolutionOp A t s) (Ici τ) := by
  have heq : EqOn (fun s ↦ evolutionOp A t s)
      (fun s ↦ (evolutionOp A t τ).comp (Ring.inverse (evolutionOp A s τ))) (Ici τ) := by
    intro s hs
    change evolutionOp A t s = (evolutionOp A t τ).comp (Ring.inverse (evolutionOp A s τ))
    rw [ringInverse_evolutionOp hA hs le_rfl, evolutionOp_comp hA ht le_rfl hs]
  have hinv : ContinuousOn (fun s ↦ Ring.inverse (evolutionOp A s τ)) (Ici τ) := by
    intro s hs
    have hunit := isUnit_evolutionOp hA hs le_rfl
    have hcat : ContinuousAt Ring.inverse (evolutionOp A s τ) := by
      simpa [hunit.unit_spec] using NormedRing.inverse_continuousAt hunit.unit
    exact ContinuousAt.comp_continuousWithinAt (f := fun r ↦ evolutionOp A r τ) hcat
      (continuousOn_evolutionOp_fst hA le_rfl s hs)
  exact (((ContinuousLinearMap.compL ℝ E E E (evolutionOp A t τ)).continuous.comp_continuousOn
    hinv)).congr heq

/-- Joint continuity of `(t, s) ↦ evolutionOp A t s` on `Ici τ ×ˢ Ici τ`. -/
theorem continuousOn_evolutionOp {τ : ℝ} {A : ℝ → E →L[ℝ] E}
    (hA : IsLocBochnerIntegrableFrom τ A) :
    ContinuousOn (fun p : ℝ × ℝ ↦ evolutionOp A p.1 p.2) (Ici τ ×ˢ Ici τ) := by
  have hcomp : ContinuousOn
      (fun p : ℝ × ℝ ↦ (evolutionOp A p.1 τ).comp (evolutionOp A τ p.2)) (Ici τ ×ˢ Ici τ) := by
    have hf : ContinuousOn (fun p : ℝ × ℝ ↦ evolutionOp A p.1 τ) (Ici τ ×ˢ Ici τ) :=
      (continuousOn_evolutionOp_fst hA le_rfl).comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
    have hg : ContinuousOn (fun p : ℝ × ℝ ↦ evolutionOp A τ p.2) (Ici τ ×ˢ Ici τ) :=
      (continuousOn_evolutionOp_snd hA le_rfl).comp continuous_snd.continuousOn (fun _ hp ↦ hp.2)
    exact hf.clm_comp hg
  refine hcomp.congr fun p hp ↦ ?_
  exact (evolutionOp_comp hA hp.1 le_rfl hp.2).symm

/-- Almost-everywhere forward time derivative `∂_t Ω(t, s) = A(t) ∘L Ω(t, s)` on `[τ, ∞)`. -/
theorem ae_hasDerivAt_evolutionOp_fst {τ : ℝ} {A : ℝ → E →L[ℝ] E}
    (hA : IsLocBochnerIntegrableFrom τ A) {s : ℝ} (hs : τ ≤ s) :
    ∀ᵐ t ∂volume.restrict (Ici τ),
      HasDerivAt (fun r ↦ evolutionOp A r s) (A t ∘L evolutionOp A t s) t := by
  have hunion : (⋃ n : ℕ, Icc τ (s + n)) = Ici τ := by
    ext t
    simp only [mem_iUnion, mem_Icc, mem_Ici]
    constructor
    · rintro ⟨_, h, _⟩; exact h
    · intro ht
      obtain ⟨n, hn⟩ := exists_nat_gt (t - s)
      exact ⟨n, ht, by linarith⟩
  rw [← hunion, ae_restrict_iUnion_iff]
  intro n
  have hτb : τ ≤ s + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact ODE.ae_hasDerivAt_l1LinearPropagator hτb (hA.aestronglyMeasurable le_rfl hτb)
    (hA.integrableOn_norm le_rfl hτb) ⟨hs, by linarith [Nat.cast_nonneg (α := ℝ) n]⟩

/-- Almost-everywhere backward time derivative `∂_s Ω(t, s) = -(Ω(t, s) ∘L A(s))` on `[τ, ∞)`. -/
theorem ae_hasDerivAt_evolutionOp_snd {τ : ℝ} {A : ℝ → E →L[ℝ] E}
    (hA : IsLocBochnerIntegrableFrom τ A) {t : ℝ} (ht : τ ≤ t) :
    ∀ᵐ s ∂volume.restrict (Ici τ),
      HasDerivAt (fun r ↦ evolutionOp A t r) (-(evolutionOp A t s ∘L A s)) s := by
  have hfst := ae_hasDerivAt_evolutionOp_fst hA (s := τ) le_rfl
  have hne : ∀ᵐ s : ℝ ∂volume.restrict (Ici τ), s ≠ τ := by
    rw [ae_restrict_iff' measurableSet_Ici]
    have h0 : ∀ᵐ s : ℝ, s ≠ τ := by simp [ae_iff, measure_singleton]
    exact h0.mono fun _ hs _ ↦ hs
  rw [ae_restrict_iff' measurableSet_Ici] at hfst hne ⊢
  filter_upwards [hfst, hne] with s hs_deriv hs_ne hs
  have hs_gt : τ < s := lt_of_le_of_ne hs (Ne.symm (hs_ne hs))
  have hunit : IsUnit (evolutionOp A s τ) := isUnit_evolutionOp hA hs le_rfl
  let u : (E →L[ℝ] E)ˣ := hunit.unit
  have hu_inv : (u⁻¹ : (E →L[ℝ] E)ˣ) = evolutionOp A τ s := by
    have hmul : (u : E →L[ℝ] E) * evolutionOp A τ s = 1 :=
      evolutionOp_comp_swap hA le_rfl hs
    calc ((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E)
      _ = ((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) * 1 := (mul_one _).symm
      _ = ((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) * ((u : E →L[ℝ] E) * evolutionOp A τ s) := by
          rw [hmul]
      _ = (((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) * (u : E →L[ℝ] E)) * evolutionOp A τ s :=
          (mul_assoc _ _ _).symm
      _ = 1 * evolutionOp A τ s := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      _ = evolutionOp A τ s := one_mul _
  have hinv_d : HasDerivAt (fun r ↦ Ring.inverse (evolutionOp A r τ))
      (-(evolutionOp A τ s ∘L A s ∘L evolutionOp A s τ ∘L evolutionOp A τ s)) s := by
    have hf := (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt s (hs_deriv hs)
    refine hf.congr_deriv ?_
    change -((u⁻¹ : (E →L[ℝ] E)ˣ) * (A s * (u : E →L[ℝ] E)) * (u⁻¹ : (E →L[ℝ] E)ˣ)) = _
    rw [hu_inv, hunit.unit_spec]
    rfl
  have hleft_d :
      HasDerivAt (fun r ↦ (evolutionOp A t τ).comp (Ring.inverse (evolutionOp A r τ)))
        (-(evolutionOp A t s ∘L A s)) s := by
    have hcomp :=
      (ContinuousLinearMap.compL ℝ E E E (evolutionOp A t τ)).hasFDerivAt.comp_hasDerivAt s hinv_d
    refine hcomp.congr_deriv ?_
    have hswap : evolutionOp A s τ ∘L evolutionOp A τ s = 1 := evolutionOp_comp_swap hA le_rfl hs
    have hct : evolutionOp A t τ ∘L evolutionOp A τ s = evolutionOp A t s :=
      evolutionOp_comp hA ht le_rfl hs
    change evolutionOp A t τ ∘L
        (-(evolutionOp A τ s ∘L A s ∘L evolutionOp A s τ ∘L evolutionOp A τ s)) =
      -(evolutionOp A t s ∘L A s)
    rw [ContinuousLinearMap.comp_neg]
    congr 1
    calc evolutionOp A t τ ∘L (evolutionOp A τ s ∘L A s ∘L evolutionOp A s τ ∘L evolutionOp A τ s)
      _ = (evolutionOp A t τ ∘L evolutionOp A τ s) ∘L A s ∘L
            (evolutionOp A s τ ∘L evolutionOp A τ s) := rfl
      _ = evolutionOp A t s ∘L A s ∘L 1 := by rw [hct, hswap]
      _ = evolutionOp A t s ∘L A s := rfl
  have hev : (fun r ↦ (evolutionOp A t τ).comp (Ring.inverse (evolutionOp A r τ))) =ᶠ[𝓝 s]
      fun r ↦ evolutionOp A t r := by
    filter_upwards [Ioi_mem_nhds hs_gt] with r (hr : τ < r)
    rw [ringInverse_evolutionOp hA hr.le le_rfl, evolutionOp_comp hA ht le_rfl hr.le]
  exact hleft_d.congr_of_eventuallyEq hev.symm

/-- Absolute continuity and a.e. backward derivative of `s ↦ evolutionOp A t s` on `[a, b]`. -/
theorem evolutionOp_snd_ac_and_ae_hasDerivAt {τ : ℝ} {A : ℝ → E →L[ℝ] E}
    (hA : IsLocBochnerIntegrableFrom τ A) {a b t : ℝ} (ha : τ ≤ a) (hab : a ≤ b) (ht : τ ≤ t) :
    AbsolutelyContinuousOnInterval (fun s ↦ evolutionOp A t s) a b ∧
      ∀ᵐ s ∂volume.restrict (Icc a b),
        HasDerivAt (fun r ↦ evolutionOp A t r) (-(evolutionOp A t s ∘L A s)) s := by
  have hUinv_cont : ContinuousOn (fun s ↦ evolutionOp A τ s) (Icc a b) :=
    (continuousOn_evolutionOp_snd hA le_rfl).mono fun _ hs ↦ ha.trans hs.1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hUinv_cont.norm
  have hU_ac : AbsolutelyContinuousOnInterval (fun s ↦ evolutionOp A s τ) a b := by
    have hτb : τ ≤ b := ha.trans hab
    have hac := ODE.absolutelyContinuousOnInterval_l1LinearPropagator hτb
      (hA.aestronglyMeasurable le_rfl hτb) (hA.integrableOn_norm le_rfl hτb)
      (left_mem_Icc.mpr hτb)
    exact hac.mono (by rw [uIcc_of_le hab, uIcc_of_le hτb]; exact Icc_subset_Icc_left ha)
  have hinv_ac : AbsolutelyContinuousOnInterval (fun s ↦ evolutionOp A τ s) a b := by
    rw [absolutelyContinuousOnInterval_iff]
    intro ε hε
    obtain ⟨δ, hδpos, hδ⟩ := (absolutelyContinuousOnInterval_iff _ a b).mp hU_ac
      (ε / ((max M 0 + 1) * (max M 0 + 1))) (by positivity)
    refine ⟨δ, hδpos, fun F hF hsum ↦ ?_⟩
    have hbound :
        ∑ k ∈ Finset.range F.1, dist (evolutionOp A τ (F.2 k).1) (evolutionOp A τ (F.2 k).2) ≤
        (max M 0 + 1) * (max M 0 + 1) *
          ∑ k ∈ Finset.range F.1, dist (evolutionOp A (F.2 k).1 τ) (evolutionOp A (F.2 k).2 τ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have h1_mem : (F.2 k).1 ∈ Icc a b := by
        rw [← uIcc_of_le hab]; exact (hF.1 k hk).1
      have h2_mem : (F.2 k).2 ∈ Icc a b := by
        rw [← uIcc_of_le hab]; exact (hF.1 k hk).2
      have h1τ : τ ≤ (F.2 k).1 := ha.trans h1_mem.1
      have h2τ : τ ≤ (F.2 k).2 := ha.trans h2_mem.1
      have hdiff : evolutionOp A τ (F.2 k).1 - evolutionOp A τ (F.2 k).2 =
          -((evolutionOp A τ (F.2 k).1).comp
            ((evolutionOp A (F.2 k).1 τ - evolutionOp A (F.2 k).2 τ).comp
              (evolutionOp A τ (F.2 k).2))) := by
        have hcomp1 : (evolutionOp A τ (F.2 k).1).comp (evolutionOp A (F.2 k).1 τ) = 1 :=
          evolutionOp_comp_swap hA h1τ le_rfl
        have hcomp2 : (evolutionOp A (F.2 k).2 τ).comp (evolutionOp A τ (F.2 k).2) = 1 :=
          evolutionOp_comp_swap hA le_rfl h2τ
        have h1eq : (evolutionOp A τ (F.2 k).1).comp
              ((evolutionOp A (F.2 k).1 τ).comp (evolutionOp A τ (F.2 k).2)) =
            evolutionOp A τ (F.2 k).2 := by
          rw [← ContinuousLinearMap.comp_assoc, hcomp1]
          ext y
          simp
        have h2eq : (evolutionOp A τ (F.2 k).1).comp
              ((evolutionOp A (F.2 k).2 τ).comp (evolutionOp A τ (F.2 k).2)) =
            evolutionOp A τ (F.2 k).1 := by
          rw [hcomp2]
          ext y
          simp
        rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, h1eq, h2eq, neg_sub]
      rw [dist_eq_norm, dist_eq_norm, hdiff, norm_neg]
      have hn1 : ‖evolutionOp A τ (F.2 k).1‖ ≤ max M 0 + 1 := by
        have h := hM _ h1_mem
        have h' : ‖evolutionOp A τ (F.2 k).1‖ ≤ M := by
          simpa [Real.norm_of_nonneg (norm_nonneg _)] using h
        linarith [le_max_left M 0]
      have hn2 : ‖evolutionOp A τ (F.2 k).2‖ ≤ max M 0 + 1 := by
        have h := hM _ h2_mem
        have h' : ‖evolutionOp A τ (F.2 k).2‖ ≤ M := by
          simpa [Real.norm_of_nonneg (norm_nonneg _)] using h
        linarith [le_max_left M 0]
      calc ‖(evolutionOp A τ (F.2 k).1).comp
              ((evolutionOp A (F.2 k).1 τ - evolutionOp A (F.2 k).2 τ).comp
                (evolutionOp A τ (F.2 k).2))‖
        _ ≤ ‖evolutionOp A τ (F.2 k).1‖ *
              ‖(evolutionOp A (F.2 k).1 τ - evolutionOp A (F.2 k).2 τ).comp
                (evolutionOp A τ (F.2 k).2)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖evolutionOp A τ (F.2 k).1‖ *
              (‖evolutionOp A (F.2 k).1 τ - evolutionOp A (F.2 k).2 τ‖ *
                ‖evolutionOp A τ (F.2 k).2‖) := by
            gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (max M 0 + 1) *
              (‖evolutionOp A (F.2 k).1 τ - evolutionOp A (F.2 k).2 τ‖ * (max M 0 + 1)) := by
            gcongr
        _ = (max M 0 + 1) * (max M 0 + 1) *
              ‖evolutionOp A (F.2 k).1 τ - evolutionOp A (F.2 k).2 τ‖ := by ring
    refine lt_of_le_of_lt hbound ?_
    have hmul := mul_lt_mul_of_pos_left (hδ F hF hsum)
      (by positivity : 0 < (max M 0 + 1) * (max M 0 + 1))
    rwa [mul_div_cancel₀ _ (by positivity)] at hmul
  have heq : ∀ s ∈ uIcc a b,
      evolutionOp A t s = (evolutionOp A t τ).comp (evolutionOp A τ s) := fun s hs ↦ by
    rw [uIcc_of_le hab] at hs
    exact (evolutionOp_comp hA ht le_rfl (ha.trans hs.1)).symm
  refine ⟨((ContinuousLinearMap.compL ℝ E E E
    (evolutionOp A t τ)).lipschitzWith.comp_absolutelyContinuousOnInterval hinv_ac).congr
      (fun s hs ↦ (heq s hs).symm), ?_⟩
  exact ae_restrict_of_ae_restrict_of_subset (fun _ hs ↦ ha.trans hs.1)
    (ae_hasDerivAt_evolutionOp_snd hA ht)

/-- Forward integral representation `Ω(t, t₀) x₀ = x₀ + ∫ s in t₀..t, A s (Ω(s, t₀) x₀)` for
`τ ≤ t₀ ≤ t`. -/
theorem evolutionOp_apply_eq_add_intervalIntegral {τ : ℝ} {A : ℝ → E →L[ℝ] E}
    (hA : IsLocBochnerIntegrableFrom τ A) {t₀ t : ℝ} (ht₀ : τ ≤ t₀) (ht : t₀ ≤ t) (x₀ : E) :
    evolutionOp A t t₀ x₀ = x₀ + ∫ s in t₀..t, A s (evolutionOp A s t₀ x₀) := by
  have hτt : τ ≤ t := ht₀.trans ht
  have hU := ODE.l1LinearPropagator_eq_one_add_intervalIntegral
    (hA.aestronglyMeasurable_uIcc ht₀ hτt) (hA.integrableOn_norm_uIcc ht₀ hτt)
    t right_mem_uIcc
  have hU_cont : ContinuousOn (fun s ↦ evolutionOp A s t₀) (Icc t₀ t) :=
    (continuousOn_evolutionOp_fst hA ht₀).mono fun _ hs ↦ ht₀.trans hs.1
  have hAU_int : IntervalIntegrable (fun s ↦ A s ∘L evolutionOp A s t₀) volume t₀ t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    have hcomp := ((ContinuousLinearMap.compL ℝ E E E).continuous₂).comp_aestronglyMeasurable₂
      (hA.aestronglyMeasurable ht₀ ht) (hU_cont.aestronglyMeasurable measurableSet_Icc)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hU_cont.norm
    refine ((hA.integrableOn_norm ht₀ ht).mul_const (max M 0)).mono' hcomp ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hMs : ‖evolutionOp A s t₀‖ ≤ max M 0 := by
      have h := hM s hs
      have h' : ‖evolutionOp A s t₀‖ ≤ M := by
        simpa [Real.norm_of_nonneg (norm_nonneg _)] using h
      exact h'.trans (le_max_left M 0)
    exact ((A s).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left hMs (norm_nonneg _))
  let ev : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E x₀
  have h1 := congrArg ev hU
  change evolutionOp A t t₀ x₀ = _ at h1
  rw [map_add, ContinuousLinearMap.apply_apply, ContinuousLinearMap.apply_apply,
    one_apply_eq_self] at h1
  have hcomm := ev.intervalIntegral_comp_comm hAU_int
  change ∫ s in t₀..t, A s (evolutionOp A s t₀ x₀) =
    ev (∫ s in t₀..t, A s ∘L evolutionOp A s t₀) at hcomm
  change evolutionOp A t t₀ x₀ = x₀ + ev (∫ τ in t₀..t, A τ ∘L evolutionOp A τ t₀) at h1
  rw [← hcomm] at h1
  exact h1

/-- `trajFrom A t₀ x₀` is a Carathéodory Cauchy solution from `(t₀, x₀)` whenever `t₀ ≥ τ`. -/
theorem isCauchySolutionFrom_trajFrom {τ : ℝ} {A : ℝ → E →L[ℝ] E}
    (hA : IsLocBochnerIntegrableFrom τ A) {t₀ : ℝ} (ht₀ : τ ≤ t₀) (x₀ : E) :
    IsCauchySolutionFrom A t₀ x₀ (trajFrom A t₀ x₀) := by
  refine ⟨?_, fun t ht ↦ evolutionOp_apply_eq_add_intervalIntegral hA ht₀ ht x₀⟩
  exact (ContinuousLinearMap.apply ℝ E x₀).continuous.comp_continuousOn
    ((continuousOn_evolutionOp_fst hA ht₀).mono fun _ hs ↦ ht₀.trans hs)

/-- Uniqueness of Carathéodory Cauchy solutions from `(t₀, x₀)` for `t₀ ≥ τ`. -/
theorem eqOn_trajFrom_of_isCauchySolutionFrom {τ : ℝ} {A : ℝ → E →L[ℝ] E}
    (hA : IsLocBochnerIntegrableFrom τ A) {t₀ : ℝ} (ht₀ : τ ≤ t₀) {x₀ : E} {x : ℝ → E}
    (hx : IsCauchySolutionFrom A t₀ x₀ x) : EqOn x (trajFrom A t₀ x₀) (Ici t₀) := by
  intro t (ht : t₀ ≤ t)
  have hτt : τ ≤ t := ht₀.trans ht
  have hsub : uIcc t₀ t ⊆ Ici t₀ := by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self
  have hrep := ODE.eq_l1LinearPropagator_apply (hA.aestronglyMeasurable_uIcc ht₀ hτt)
    (hA.integrableOn_norm_uIcc ht₀ hτt) (hx.continuousOn.mono hsub) fun r hr ↦ by
      rw [uIcc_of_le ht] at hr
      rw [hx.at_self]
      exact hx.2 r hr.1
  rw [hrep, hx.at_self]
  rfl

end EvolutionOp
end LinearSystems

end Papers.arxiv_2503_09471
