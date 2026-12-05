module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Junquera, "A non-local quenching
   system with coupled and uncoupled singular absorption terms", arXiv:2512.13291,
   https://arxiv.org/abs/2512.13291. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13291.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Solutions, Quenching Sets, Asymptotics, and Non-Vacuity Benchmarks

Definitions and basic API for classical, stationary, super-, and subsolutions of the non-local
quenching system, spatial minima, quenching criteria and quenching sets, asymptotic equivalences,
and concrete intended-domain non-vacuity benchmarks.

## Main declarations

* `Papers.arxiv_2512_13291.IsClassicalSolution`,
  `Papers.arxiv_2512_13291.IsStationarySolution`,
  `Papers.arxiv_2512_13291.IsSupersolution`,
  `Papers.arxiv_2512_13291.IsSubsolution`: classical, stationary, super-, and subsolutions.
* `Papers.arxiv_2512_13291.spatialMin`, `Papers.arxiv_2512_13291.spatialMinPt`,
  `Papers.arxiv_2512_13291.Quenches`, `Papers.arxiv_2512_13291.QuenchesComponent`,
  `Papers.arxiv_2512_13291.quenchingSet`, `Papers.arxiv_2512_13291.quenchingSetU`,
  `Papers.arxiv_2512_13291.quenchingSetV`, `Papers.arxiv_2512_13291.IsSimultaneousQuenching`,
  `Papers.arxiv_2512_13291.AsympEquiv`, `Papers.arxiv_2512_13291.AsympEquivSeq`:
  spatial minima, quenching criteria and quenching sets, and two-sided asymptotic equivalence.
* `Papers.arxiv_2512_13291.isNonlocalDomain_ball`,
  `Papers.arxiv_2512_13291.isNonlocalDomain_Ioo_oneDim`,
  `Papers.arxiv_2512_13291.isNonlocalKernel_gaussian`: concrete non-vacuity benchmarks.

## Source correspondence

* `quenching_system_with_extra_terms_251021.tex` (arXiv:2512.13291):
  Section 1 (Definitions 1.1–1.3, quenching, quenching sets, simultaneous vs. non-simultaneous
  quenching, and asymptotic equivalence).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ContDiff ENNReal NNReal

namespace Papers.arxiv_2512_13291

/-! ### Section 1: Classical, Stationary, Super-, and Subsolutions -/

section Solutions

/-- Classical solution $(u, v) \in C^\infty([0, T), C(\overline{\Omega}) \times
C(\overline{\Omega}))$ of system (1.1) on $[0, T)$ with positive initial data $(u_0, v_0)$
(Definition 1.1). -/
def IsClassicalSolution {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (hΩ_bdd : Bornology.IsBounded Ω)
    (J : EuclideanSpace ℝ (Fin N) → ℝ) (lam mu p q alpha beta : ℝ)
    (u₀ v₀ : C(closure Ω, ℝ)) (T : WithTop ℝ)
    (u v : ℝ → C(closure Ω, ℝ)) : Prop :=
  let : CompactSpace (closure Ω) :=
    isCompact_iff_compactSpace.mp
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure)
  0 < T ∧
  ContDiffOn ℝ ∞ (fun t ↦ (u t, v t)) (timeInterval T) ∧
  u 0 = u₀ ∧
  v 0 = v₀ ∧
  (∀ t ∈ timeInterval T, ∀ x : closure Ω, 0 < u t x ∧ 0 < v t x) ∧
  (∀ t ∈ timeInterval T, ∀ x : closure Ω,
    HasDerivWithinAt (fun s ↦ u s x)
      (nonlocalDiff Ω J (u t) x - lam * (v t x) ^ (-p) * (u t x) ^ (-alpha))
      (timeInterval T) t ∧
    HasDerivWithinAt (fun s ↦ v s x)
      (nonlocalDiff Ω J (v t) x - mu * (u t x) ^ (-q) * (v t x) ^ (-beta))
      (timeInterval T) t)

@[simp, grind =]
theorem isClassicalSolution_iff {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (hΩ_bdd : Bornology.IsBounded Ω)
    (J : EuclideanSpace ℝ (Fin N) → ℝ) (lam mu p q alpha beta : ℝ)
    (u₀ v₀ : C(closure Ω, ℝ)) (T : WithTop ℝ)
    (u v : ℝ → C(closure Ω, ℝ)) :
    IsClassicalSolution Ω hΩ_bdd J lam mu p q alpha beta u₀ v₀ T u v ↔
      (let : CompactSpace (closure Ω) :=
        isCompact_iff_compactSpace.mp
          (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure)
      0 < T ∧
      ContDiffOn ℝ ∞ (fun t ↦ (u t, v t)) (timeInterval T) ∧
      u 0 = u₀ ∧
      v 0 = v₀ ∧
      (∀ t ∈ timeInterval T, ∀ x : closure Ω, 0 < u t x ∧ 0 < v t x) ∧
      (∀ t ∈ timeInterval T, ∀ x : closure Ω,
        HasDerivWithinAt (fun s ↦ u s x)
          (nonlocalDiff Ω J (u t) x - lam * (v t x) ^ (-p) * (u t x) ^ (-alpha))
          (timeInterval T) t ∧
        HasDerivWithinAt (fun s ↦ v s x)
          (nonlocalDiff Ω J (v t) x - mu * (u t x) ^ (-q) * (v t x) ^ (-beta))
          (timeInterval T) t)) := Iff.rfl

section ClassicalProps
variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {hΩ_bdd : Bornology.IsBounded Ω}
  {J : EuclideanSpace ℝ (Fin N) → ℝ} {lam mu p q alpha beta : ℝ}
  {u₀ v₀ : C(closure Ω, ℝ)} {T : WithTop ℝ} {u v : ℝ → C(closure Ω, ℝ)}

theorem IsClassicalSolution.pos_time
    (h : IsClassicalSolution Ω hΩ_bdd J lam mu p q alpha beta u₀ v₀ T u v) : 0 < T := h.1

theorem IsClassicalSolution.u_init
    (h : IsClassicalSolution Ω hΩ_bdd J lam mu p q alpha beta u₀ v₀ T u v) : u 0 = u₀ := h.2.2.1

theorem IsClassicalSolution.v_init
    (h : IsClassicalSolution Ω hΩ_bdd J lam mu p q alpha beta u₀ v₀ T u v) : v 0 = v₀ := h.2.2.2.1

theorem IsClassicalSolution.u_pos
    (h : IsClassicalSolution Ω hΩ_bdd J lam mu p q alpha beta u₀ v₀ T u v)
    {t : ℝ} (ht : t ∈ timeInterval T) (x : closure Ω) : 0 < u t x :=
  (h.2.2.2.2.1 t ht x).1

theorem IsClassicalSolution.v_pos
    (h : IsClassicalSolution Ω hΩ_bdd J lam mu p q alpha beta u₀ v₀ T u v)
    {t : ℝ} (ht : t ∈ timeInterval T) (x : closure Ω) : 0 < v t x :=
  (h.2.2.2.2.1 t ht x).2

theorem IsClassicalSolution.u₀_pos
    (h : IsClassicalSolution Ω hΩ_bdd J lam mu p q alpha beta u₀ v₀ T u v)
    (x : closure Ω) : 0 < u₀ x := by
  simpa [h.u_init] using h.u_pos (zero_mem_timeInterval h.pos_time) x

theorem IsClassicalSolution.v₀_pos
    (h : IsClassicalSolution Ω hΩ_bdd J lam mu p q alpha beta u₀ v₀ T u v)
    (x : closure Ω) : 0 < v₀ x := by
  simpa [h.v_init] using h.v_pos (zero_mem_timeInterval h.pos_time) x

theorem IsClassicalSolution.hasDerivWithinAt_u
    (h : IsClassicalSolution Ω hΩ_bdd J lam mu p q alpha beta u₀ v₀ T u v)
    {t : ℝ} (ht : t ∈ timeInterval T) (x : closure Ω) :
    HasDerivWithinAt (fun s ↦ u s x)
      (nonlocalDiff Ω J (u t) x - lam * (v t x) ^ (-p) * (u t x) ^ (-alpha))
      (timeInterval T) t :=
  (h.2.2.2.2.2 t ht x).1

theorem IsClassicalSolution.hasDerivWithinAt_v
    (h : IsClassicalSolution Ω hΩ_bdd J lam mu p q alpha beta u₀ v₀ T u v)
    {t : ℝ} (ht : t ∈ timeInterval T) (x : closure Ω) :
    HasDerivWithinAt (fun s ↦ v s x)
      (nonlocalDiff Ω J (v t) x - mu * (u t x) ^ (-q) * (v t x) ^ (-beta))
      (timeInterval T) t :=
  (h.2.2.2.2.2 t ht x).2

theorem IsClassicalSolution.derivWithin_u
    (h : IsClassicalSolution Ω hΩ_bdd J lam mu p q alpha beta u₀ v₀ T u v)
    {t : ℝ} (ht : t ∈ timeInterval T) (x : closure Ω) :
    derivWithin (fun s ↦ u s x) (timeInterval T) t =
      nonlocalDiff Ω J (u t) x - lam * (v t x) ^ (-p) * (u t x) ^ (-alpha) :=
  (h.hasDerivWithinAt_u ht x).derivWithin ((uniqueDiffOn_timeInterval h.pos_time) t ht)

theorem IsClassicalSolution.derivWithin_v
    (h : IsClassicalSolution Ω hΩ_bdd J lam mu p q alpha beta u₀ v₀ T u v)
    {t : ℝ} (ht : t ∈ timeInterval T) (x : closure Ω) :
    derivWithin (fun s ↦ v s x) (timeInterval T) t =
      nonlocalDiff Ω J (v t) x - mu * (u t x) ^ (-q) * (v t x) ^ (-beta) :=
  (h.hasDerivWithinAt_v ht x).derivWithin ((uniqueDiffOn_timeInterval h.pos_time) t ht)

theorem IsClassicalSolution.continuousOn_u
    (h : IsClassicalSolution Ω hΩ_bdd J lam mu p q alpha beta u₀ v₀ T u v) :
    let : CompactSpace (closure Ω) :=
      isCompact_iff_compactSpace.mp
        (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure)
    ContinuousOn u (timeInterval T) := by
  let : CompactSpace (closure Ω) :=
    isCompact_iff_compactSpace.mp
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure)
  exact continuous_fst.comp_continuousOn h.2.1.continuousOn

theorem IsClassicalSolution.continuousOn_v
    (h : IsClassicalSolution Ω hΩ_bdd J lam mu p q alpha beta u₀ v₀ T u v) :
    let : CompactSpace (closure Ω) :=
      isCompact_iff_compactSpace.mp
        (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure)
    ContinuousOn v (timeInterval T) := by
  let : CompactSpace (closure Ω) :=
    isCompact_iff_compactSpace.mp
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure)
  exact continuous_snd.comp_continuousOn h.2.1.continuousOn

end ClassicalProps

/-- Stationary solution $(w, z) \in C(\overline{\Omega}) \times C(\overline{\Omega})$ of
system (1.1): positive functions satisfying the steady-state equations pointwise on
$\overline{\Omega}$. -/
def IsStationarySolution {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (J : EuclideanSpace ℝ (Fin N) → ℝ) (lam mu p q alpha beta : ℝ)
    (w z : C(closure Ω, ℝ)) : Prop :=
  (∀ x : closure Ω, 0 < w x ∧ 0 < z x) ∧
  (∀ x : closure Ω,
    nonlocalDiff Ω J w x - lam * (z x) ^ (-p) * (w x) ^ (-alpha) = 0 ∧
    nonlocalDiff Ω J z x - mu * (w x) ^ (-q) * (z x) ^ (-beta) = 0)

@[simp, grind =]
theorem isStationarySolution_iff {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (J : EuclideanSpace ℝ (Fin N) → ℝ) (lam mu p q alpha beta : ℝ)
    (w z : C(closure Ω, ℝ)) :
    IsStationarySolution Ω J lam mu p q alpha beta w z ↔
      (∀ x : closure Ω, 0 < w x ∧ 0 < z x) ∧
      (∀ x : closure Ω,
        nonlocalDiff Ω J w x - lam * (z x) ^ (-p) * (w x) ^ (-alpha) = 0 ∧
        nonlocalDiff Ω J z x - mu * (w x) ^ (-q) * (z x) ^ (-beta) = 0) := Iff.rfl

theorem isStationarySolution_iff_isClassicalSolution {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_bdd : Bornology.IsBounded Ω)
    {J : EuclideanSpace ℝ (Fin N) → ℝ} {lam mu p q alpha beta : ℝ}
    {w z : C(closure Ω, ℝ)} :
    IsStationarySolution Ω J lam mu p q alpha beta w z ↔
      IsClassicalSolution Ω hΩ_bdd J lam mu p q alpha beta w z ⊤
        (fun _ ↦ w) (fun _ ↦ z) := by
  let : CompactSpace (closure Ω) :=
    isCompact_iff_compactSpace.mp
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure)
  constructor
  · intro h
    refine ⟨WithTop.coe_lt_top 0, contDiffOn_const, rfl, rfl, fun _ _ ↦ h.1, fun t ht x ↦ ?_⟩
    have h1 : nonlocalDiff Ω J w x - lam * (z x) ^ (-p) * (w x) ^ (-alpha) = 0 := (h.2 x).1
    have h2 : nonlocalDiff Ω J z x - mu * (w x) ^ (-q) * (z x) ^ (-beta) = 0 := (h.2 x).2
    rw [h1, h2]
    exact ⟨hasDerivWithinAt_const t _ (w x), hasDerivWithinAt_const t _ (z x)⟩
  · intro h
    refine ⟨fun x ↦ ⟨h.u_pos (zero_mem_timeInterval h.pos_time) x,
      h.v_pos (zero_mem_timeInterval h.pos_time) x⟩, fun x ↦ ?_⟩
    have ht0 : (0 : ℝ) ∈ timeInterval ⊤ := zero_mem_timeInterval h.pos_time
    have hdu := h.derivWithin_u ht0 x
    have hdv := h.derivWithin_v ht0 x
    have hc : derivWithin (fun _ : ℝ ↦ w x) (timeInterval ⊤) 0 = 0 :=
      (hasDerivWithinAt_const 0 (timeInterval ⊤) (w x)).derivWithin
        ((uniqueDiffOn_timeInterval h.pos_time) 0 ht0)
    have hcz : derivWithin (fun _ : ℝ ↦ z x) (timeInterval ⊤) 0 = 0 :=
      (hasDerivWithinAt_const 0 (timeInterval ⊤) (z x)).derivWithin
        ((uniqueDiffOn_timeInterval h.pos_time) 0 ht0)
    exact ⟨by linarith, by linarith⟩

theorem isStationarySolution_one_zero {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ_meas : MeasurableSet Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ}
    (hJ : IsNonlocalKernel J) (p q alpha beta : ℝ) :
    IsStationarySolution Ω J 0 0 p q alpha beta 1 1 := by
  refine ⟨fun x ↦ ⟨by simp, by simp⟩, fun x ↦ ?_⟩
  simp [nonlocalDiff_const_one hΩ_meas hJ x]

/-- Supersolution $(\overline{u}, \overline{v}) \in C^1([\tau_0, \tau),
C(\overline{\Omega}) \times C(\overline{\Omega}))$ of system (1.1) on $[\tau_0, \tau)$
relative to data $(u_0, v_0)$ at $\tau_0$ (Definition 1.2). -/
def IsSupersolution {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (hΩ_bdd : Bornology.IsBounded Ω)
    (J : EuclideanSpace ℝ (Fin N) → ℝ) (lam mu p q alpha beta : ℝ)
    (u₀ v₀ : C(closure Ω, ℝ)) (τ₀ : ℝ) (τ : WithTop ℝ)
    (uBar vBar : ℝ → C(closure Ω, ℝ)) : Prop :=
  let : CompactSpace (closure Ω) :=
    isCompact_iff_compactSpace.mp
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure)
  (τ₀ : WithTop ℝ) < τ ∧
  ContDiffOn ℝ 1 (fun t ↦ (uBar t, vBar t)) (shiftedTimeInterval τ₀ τ) ∧
  (∀ x : closure Ω, u₀ x ≤ uBar τ₀ x ∧ v₀ x ≤ vBar τ₀ x) ∧
  (∀ t ∈ shiftedTimeInterval τ₀ τ, ∀ x : closure Ω, 0 < uBar t x ∧ 0 < vBar t x) ∧
  (∀ t ∈ shiftedTimeInterval τ₀ τ, ∀ x : closure Ω,
    nonlocalDiff Ω J (uBar t) x - lam * (vBar t x) ^ (-p) * (uBar t x) ^ (-alpha) ≤
      derivWithin (fun s ↦ uBar s x) (shiftedTimeInterval τ₀ τ) t ∧
    nonlocalDiff Ω J (vBar t) x - mu * (uBar t x) ^ (-q) * (vBar t x) ^ (-beta) ≤
      derivWithin (fun s ↦ vBar s x) (shiftedTimeInterval τ₀ τ) t)

/-- Subsolution $(\underline{u}, \underline{v}) \in C^1([\tau_0, \tau),
C(\overline{\Omega}) \times C(\overline{\Omega}))$ of system (1.1) on $[\tau_0, \tau)$
relative to data $(u_0, v_0)$ at $\tau_0$ (Definition 1.2). -/
def IsSubsolution {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (hΩ_bdd : Bornology.IsBounded Ω)
    (J : EuclideanSpace ℝ (Fin N) → ℝ) (lam mu p q alpha beta : ℝ)
    (u₀ v₀ : C(closure Ω, ℝ)) (τ₀ : ℝ) (τ : WithTop ℝ)
    (uUnder vUnder : ℝ → C(closure Ω, ℝ)) : Prop :=
  let : CompactSpace (closure Ω) :=
    isCompact_iff_compactSpace.mp
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure)
  (τ₀ : WithTop ℝ) < τ ∧
  ContDiffOn ℝ 1 (fun t ↦ (uUnder t, vUnder t)) (shiftedTimeInterval τ₀ τ) ∧
  (∀ x : closure Ω, uUnder τ₀ x ≤ u₀ x ∧ vUnder τ₀ x ≤ v₀ x) ∧
  (∀ t ∈ shiftedTimeInterval τ₀ τ, ∀ x : closure Ω, 0 < uUnder t x ∧ 0 < vUnder t x) ∧
  (∀ t ∈ shiftedTimeInterval τ₀ τ, ∀ x : closure Ω,
    derivWithin (fun s ↦ uUnder s x) (shiftedTimeInterval τ₀ τ) t ≤
      nonlocalDiff Ω J (uUnder t) x - lam * (vUnder t x) ^ (-p) * (uUnder t x) ^ (-alpha) ∧
    derivWithin (fun s ↦ vUnder s x) (shiftedTimeInterval τ₀ τ) t ≤
      nonlocalDiff Ω J (vUnder t) x - mu * (uUnder t x) ^ (-q) * (vUnder t x) ^ (-beta))

@[simp, grind =]
theorem isSupersolution_iff {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (hΩ_bdd : Bornology.IsBounded Ω)
    (J : EuclideanSpace ℝ (Fin N) → ℝ) (lam mu p q alpha beta : ℝ)
    (u₀ v₀ : C(closure Ω, ℝ)) (τ₀ : ℝ) (τ : WithTop ℝ)
    (uBar vBar : ℝ → C(closure Ω, ℝ)) :
    IsSupersolution Ω hΩ_bdd J lam mu p q alpha beta u₀ v₀ τ₀ τ uBar vBar ↔
      (let : CompactSpace (closure Ω) :=
        isCompact_iff_compactSpace.mp
          (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure)
      (τ₀ : WithTop ℝ) < τ ∧
      ContDiffOn ℝ 1 (fun t ↦ (uBar t, vBar t)) (shiftedTimeInterval τ₀ τ) ∧
      (∀ x : closure Ω, u₀ x ≤ uBar τ₀ x ∧ v₀ x ≤ vBar τ₀ x) ∧
      (∀ t ∈ shiftedTimeInterval τ₀ τ, ∀ x : closure Ω, 0 < uBar t x ∧ 0 < vBar t x) ∧
      (∀ t ∈ shiftedTimeInterval τ₀ τ, ∀ x : closure Ω,
        nonlocalDiff Ω J (uBar t) x - lam * (vBar t x) ^ (-p) * (uBar t x) ^ (-alpha) ≤
          derivWithin (fun s ↦ uBar s x) (shiftedTimeInterval τ₀ τ) t ∧
        nonlocalDiff Ω J (vBar t) x - mu * (uBar t x) ^ (-q) * (vBar t x) ^ (-beta) ≤
          derivWithin (fun s ↦ vBar s x) (shiftedTimeInterval τ₀ τ) t)) := Iff.rfl

@[simp, grind =]
theorem isSubsolution_iff {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (hΩ_bdd : Bornology.IsBounded Ω)
    (J : EuclideanSpace ℝ (Fin N) → ℝ) (lam mu p q alpha beta : ℝ)
    (u₀ v₀ : C(closure Ω, ℝ)) (τ₀ : ℝ) (τ : WithTop ℝ)
    (uUnder vUnder : ℝ → C(closure Ω, ℝ)) :
    IsSubsolution Ω hΩ_bdd J lam mu p q alpha beta u₀ v₀ τ₀ τ uUnder vUnder ↔
      (let : CompactSpace (closure Ω) :=
        isCompact_iff_compactSpace.mp
          (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure)
      (τ₀ : WithTop ℝ) < τ ∧
      ContDiffOn ℝ 1 (fun t ↦ (uUnder t, vUnder t)) (shiftedTimeInterval τ₀ τ) ∧
      (∀ x : closure Ω, uUnder τ₀ x ≤ u₀ x ∧ vUnder τ₀ x ≤ v₀ x) ∧
      (∀ t ∈ shiftedTimeInterval τ₀ τ, ∀ x : closure Ω, 0 < uUnder t x ∧ 0 < vUnder t x) ∧
      (∀ t ∈ shiftedTimeInterval τ₀ τ, ∀ x : closure Ω,
        derivWithin (fun s ↦ uUnder s x) (shiftedTimeInterval τ₀ τ) t ≤
          nonlocalDiff Ω J (uUnder t) x - lam * (vUnder t x) ^ (-p) * (uUnder t x) ^ (-alpha) ∧
        derivWithin (fun s ↦ vUnder s x) (shiftedTimeInterval τ₀ τ) t ≤
          nonlocalDiff Ω J (vUnder t) x - mu * (uUnder t x) ^ (-q) * (vUnder t x) ^ (-beta))) :=
  Iff.rfl

theorem IsClassicalSolution.isSupersolution_of_zero {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {hΩ_bdd : Bornology.IsBounded Ω}
    {J : EuclideanSpace ℝ (Fin N) → ℝ} {lam mu p q alpha beta : ℝ}
    {u₀ v₀ : C(closure Ω, ℝ)} {T : WithTop ℝ} {u v : ℝ → C(closure Ω, ℝ)}
    (h : IsClassicalSolution Ω hΩ_bdd J lam mu p q alpha beta u₀ v₀ T u v) :
    IsSupersolution Ω hΩ_bdd J lam mu p q alpha beta u₀ v₀ 0 T u v := by
  let : CompactSpace (closure Ω) :=
    isCompact_iff_compactSpace.mp
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure)
  refine ⟨h.pos_time, ?_, fun x ↦ by simp [h.u_init, h.v_init],
    fun t ht x ↦ ?_, fun t ht x ↦ ?_⟩
  · rw [← timeInterval_eq_shiftedTimeInterval]
    exact h.2.1.of_le (WithTop.coe_le_coe.mpr le_top)
  · rw [← timeInterval_eq_shiftedTimeInterval] at ht
    exact ⟨h.u_pos ht x, h.v_pos ht x⟩
  · rw [← timeInterval_eq_shiftedTimeInterval] at ht ⊢
    exact ⟨(h.derivWithin_u ht x).ge, (h.derivWithin_v ht x).ge⟩

theorem IsClassicalSolution.isSubsolution_of_zero {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {hΩ_bdd : Bornology.IsBounded Ω}
    {J : EuclideanSpace ℝ (Fin N) → ℝ} {lam mu p q alpha beta : ℝ}
    {u₀ v₀ : C(closure Ω, ℝ)} {T : WithTop ℝ} {u v : ℝ → C(closure Ω, ℝ)}
    (h : IsClassicalSolution Ω hΩ_bdd J lam mu p q alpha beta u₀ v₀ T u v) :
    IsSubsolution Ω hΩ_bdd J lam mu p q alpha beta u₀ v₀ 0 T u v := by
  let : CompactSpace (closure Ω) :=
    isCompact_iff_compactSpace.mp
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure)
  refine ⟨h.pos_time, ?_, fun x ↦ by simp [h.u_init, h.v_init],
    fun t ht x ↦ ?_, fun t ht x ↦ ?_⟩
  · rw [← timeInterval_eq_shiftedTimeInterval]
    exact h.2.1.of_le (WithTop.coe_le_coe.mpr le_top)
  · rw [← timeInterval_eq_shiftedTimeInterval] at ht
    exact ⟨h.u_pos ht x, h.v_pos ht x⟩
  · rw [← timeInterval_eq_shiftedTimeInterval] at ht ⊢
    exact ⟨(h.derivWithin_u ht x).le, (h.derivWithin_v ht x).le⟩

theorem IsStationarySolution.isSupersolution {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_bdd : Bornology.IsBounded Ω)
    {J : EuclideanSpace ℝ (Fin N) → ℝ} {lam mu p q alpha beta : ℝ}
    {w z u₀ v₀ : C(closure Ω, ℝ)}
    (hs : IsStationarySolution Ω J lam mu p q alpha beta w z)
    (hinit : ∀ x : closure Ω, u₀ x ≤ w x ∧ v₀ x ≤ z x) (τ₀ : ℝ) (τ : WithTop ℝ)
    (hτ : (τ₀ : WithTop ℝ) < τ) :
    IsSupersolution Ω hΩ_bdd J lam mu p q alpha beta u₀ v₀ τ₀ τ (fun _ ↦ w) (fun _ ↦ z) := by
  let : CompactSpace (closure Ω) :=
    isCompact_iff_compactSpace.mp
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure)
  refine ⟨hτ, contDiffOn_const, hinit, fun _ _ ↦ hs.1, fun t ht x ↦ ?_⟩
  have hcw : derivWithin (fun _ : ℝ ↦ w x) (shiftedTimeInterval τ₀ τ) t = 0 :=
    (hasDerivWithinAt_const t (shiftedTimeInterval τ₀ τ) (w x)).derivWithin
      ((uniqueDiffOn_shiftedTimeInterval hτ) t ht)
  have hcz : derivWithin (fun _ : ℝ ↦ z x) (shiftedTimeInterval τ₀ τ) t = 0 :=
    (hasDerivWithinAt_const t (shiftedTimeInterval τ₀ τ) (z x)).derivWithin
      ((uniqueDiffOn_shiftedTimeInterval hτ) t ht)
  rw [hcw, hcz]
  exact ⟨(hs.2 x).1.le, (hs.2 x).2.le⟩

theorem IsStationarySolution.isSubsolution {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_bdd : Bornology.IsBounded Ω)
    {J : EuclideanSpace ℝ (Fin N) → ℝ} {lam mu p q alpha beta : ℝ}
    {w z u₀ v₀ : C(closure Ω, ℝ)}
    (hs : IsStationarySolution Ω J lam mu p q alpha beta w z)
    (hinit : ∀ x : closure Ω, w x ≤ u₀ x ∧ z x ≤ v₀ x) (τ₀ : ℝ) (τ : WithTop ℝ)
    (hτ : (τ₀ : WithTop ℝ) < τ) :
    IsSubsolution Ω hΩ_bdd J lam mu p q alpha beta u₀ v₀ τ₀ τ (fun _ ↦ w) (fun _ ↦ z) := by
  let : CompactSpace (closure Ω) :=
    isCompact_iff_compactSpace.mp
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure)
  refine ⟨hτ, contDiffOn_const, hinit, fun _ _ ↦ hs.1, fun t ht x ↦ ?_⟩
  have hcw : derivWithin (fun _ : ℝ ↦ w x) (shiftedTimeInterval τ₀ τ) t = 0 :=
    (hasDerivWithinAt_const t (shiftedTimeInterval τ₀ τ) (w x)).derivWithin
      ((uniqueDiffOn_shiftedTimeInterval hτ) t ht)
  have hcz : derivWithin (fun _ : ℝ ↦ z x) (shiftedTimeInterval τ₀ τ) t = 0 :=
    (hasDerivWithinAt_const t (shiftedTimeInterval τ₀ τ) (z x)).derivWithin
      ((uniqueDiffOn_shiftedTimeInterval hτ) t ht)
  rw [hcw, hcz]
  exact ⟨(hs.2 x).1.ge, (hs.2 x).2.ge⟩

theorem isSupersolution_const {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_meas : MeasurableSet Ω)
    {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} {M K : ℝ}
    (hM : 1 ≤ M) (hK : 1 ≤ K) (hinit : ∀ x : closure Ω, u₀ x ≤ M ∧ v₀ x ≤ K) :
    IsSupersolution Ω hΩ_bdd J lam mu p q alpha beta u₀ v₀ 0 ⊤
      (fun _ ↦ ContinuousMap.const _ M) (fun _ ↦ ContinuousMap.const _ K) := by
  let : CompactSpace (closure Ω) :=
    isCompact_iff_compactSpace.mp
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure)
  refine ⟨WithTop.coe_lt_top 0, contDiffOn_const, hinit,
    fun _ _ _ ↦ ⟨lt_of_lt_of_le zero_lt_one hM, lt_of_lt_of_le zero_lt_one hK⟩, fun t ht x ↦ ?_⟩
  have hcm : derivWithin (fun _ : ℝ ↦ (ContinuousMap.const (closure Ω) M) x)
      (shiftedTimeInterval 0 ⊤) t = 0 :=
    (hasDerivWithinAt_const t _ _).derivWithin
      ((uniqueDiffOn_shiftedTimeInterval (WithTop.coe_lt_top 0)) t ht)
  have hck : derivWithin (fun _ : ℝ ↦ (ContinuousMap.const (closure Ω) K) x)
      (shiftedTimeInterval 0 ⊤) t = 0 :=
    (hasDerivWithinAt_const t _ _).derivWithin
      ((uniqueDiffOn_shiftedTimeInterval (WithTop.coe_lt_top 0)) t ht)
  rw [hcm, hck]
  have hdM := nonlocalDiff_const_le_zero hΩ_bdd hΩ_meas hJ hM x
  have hdK := nonlocalDiff_const_le_zero hΩ_bdd hΩ_meas hJ hK x
  have h1 : 0 ≤ lam * K ^ (-p) * M ^ (-alpha) := by
    refine mul_nonneg (mul_nonneg hp.lam_pos.le ?_) ?_
    · exact Real.rpow_nonneg (by linarith) _
    · exact Real.rpow_nonneg (by linarith) _
  have h2 : 0 ≤ mu * M ^ (-q) * K ^ (-beta) := by
    refine mul_nonneg (mul_nonneg hp.mu_pos.le ?_) ?_
    · exact Real.rpow_nonneg (by linarith) _
    · exact Real.rpow_nonneg (by linarith) _
  dsimp only
  simp only [ContinuousMap.const_apply]
  exact ⟨by linarith, by linarith⟩

end Solutions

/-! ### Section 2: Spatial Minima, Quenching, Quenching Sets, and Asymptotics -/

section QuenchingAndAsymptotics

/-- Global spatial minimum $\min_{x \in \overline{\Omega}} f(x)$ of
$f \in C(\overline{\Omega}, \mathbb{R})$. -/
@[expose] def spatialMin {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (f : C(closure Ω, ℝ)) : ℝ :=
  sInf (Set.range f)

theorem spatialMin_def {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} (f : C(closure Ω, ℝ)) :
    spatialMin f = sInf (Set.range f) := rfl

theorem bddBelow_range_continuousMap {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ_bdd : Bornology.IsBounded Ω) (f : C(closure Ω, ℝ)) :
    BddBelow (Set.range f) := by
  let : CompactSpace (closure Ω) :=
    isCompact_iff_compactSpace.mp
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure)
  exact (isCompact_range f.continuous).bddBelow

theorem spatialMin_le {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ_bdd : Bornology.IsBounded Ω) (f : C(closure Ω, ℝ)) (x : closure Ω) :
    spatialMin f ≤ f x :=
  csInf_le (bddBelow_range_continuousMap hΩ_bdd f) ⟨x, rfl⟩

theorem le_spatialMin {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ_ne : Ω.Nonempty) (f : C(closure Ω, ℝ)) {c : ℝ} (hc : ∀ x : closure Ω, c ≤ f x) :
    c ≤ spatialMin f := by
  have hne : (Set.range f).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hΩ_ne
    exact ⟨f ⟨x₀, subset_closure hx₀⟩, ⟨x₀, subset_closure hx₀⟩, rfl⟩
  exact le_csInf hne (by rintro _ ⟨x, rfl⟩; exact hc x)

theorem exists_spatialMin_eq {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω) (f : C(closure Ω, ℝ)) :
    ∃ x : closure Ω, f x = spatialMin f := by
  let : CompactSpace (closure Ω) :=
    isCompact_iff_compactSpace.mp
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure)
  have hne : (Set.univ : Set (closure Ω)).Nonempty := by
    obtain ⟨a, ha⟩ := hΩ_ne
    exact ⟨⟨a, subset_closure ha⟩, Set.mem_univ _⟩
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMinOn hne f.continuous.continuousOn
  refine ⟨x, le_antisymm ?_ (spatialMin_le hΩ_bdd f x)⟩
  exact le_spatialMin hΩ_ne f fun y ↦ hx (Set.mem_univ y)

theorem spatialMin_pos_of_pos {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω) (f : C(closure Ω, ℝ))
    (hf : ∀ x : closure Ω, 0 < f x) : 0 < spatialMin f := by
  obtain ⟨x, hx⟩ := exists_spatialMin_eq hΩ_ne hΩ_bdd f
  rw [← hx]
  exact hf x

theorem spatialMin_mono {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    {f g : C(closure Ω, ℝ)} (hfg : ∀ x : closure Ω, f x ≤ g x) :
    spatialMin f ≤ spatialMin g :=
  le_spatialMin hΩ_ne g fun x ↦ (spatialMin_le hΩ_bdd f x).trans (hfg x)

theorem abs_spatialMin_sub_le {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    [CompactSpace (closure Ω)] (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (f g : C(closure Ω, ℝ)) :
    |spatialMin f - spatialMin g| ≤ ‖f - g‖ := by
  have h1 : spatialMin f - spatialMin g ≤ ‖f - g‖ := by
    obtain ⟨x, hx⟩ := exists_spatialMin_eq hΩ_ne hΩ_bdd g
    have hle := spatialMin_le hΩ_bdd f x
    have hnorm : f x - g x ≤ ‖f - g‖ := by
      simpa [ContinuousMap.sub_apply] using (f - g).apply_le_norm x
    linarith
  have h2 : spatialMin g - spatialMin f ≤ ‖f - g‖ := by
    obtain ⟨x, hx⟩ := exists_spatialMin_eq hΩ_ne hΩ_bdd f
    have hle := spatialMin_le hΩ_bdd g x
    have hnorm : g x - f x ≤ ‖f - g‖ := by
      rw [← norm_neg]
      simpa [ContinuousMap.neg_apply, ContinuousMap.sub_apply] using (-(f - g)).apply_le_norm x
    linarith
  exact abs_le.mpr ⟨by linarith, h1⟩

theorem continuous_spatialMin {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω) :
    Continuous (spatialMin (Ω := Ω)) := by
  let : CompactSpace (closure Ω) :=
    isCompact_iff_compactSpace.mp
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure)
  rw [Metric.continuous_iff]
  intro f ε hε
  refine ⟨ε, hε, fun g hg ↦ ?_⟩
  rw [dist_eq_norm] at hg
  exact (abs_spatialMin_sub_le hΩ_ne hΩ_bdd g f).trans_lt hg

/-- Selected minimizer $x_f \in \overline{\Omega}$ attaining `spatialMin f` when $\Omega$ is
nonempty and bounded. -/
def spatialMinPt {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω) (f : C(closure Ω, ℝ)) : closure Ω :=
  Classical.choose (exists_spatialMin_eq hΩ_ne hΩ_bdd f)

theorem spatialMinPt_spec {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω) (f : C(closure Ω, ℝ)) :
    f (spatialMinPt hΩ_ne hΩ_bdd f) = spatialMin f :=
  Classical.choose_spec (exists_spatialMin_eq hΩ_ne hΩ_bdd f)

/-- A solution $(u, v)$ on $[0, T)$ quenches at finite time $T > 0$ if
$\liminf_{t \nearrow T} \min \{ \min_{\overline{\Omega}} u(\cdot, t),
\min_{\overline{\Omega}} v(\cdot, t) \} = 0$. -/
def Quenches {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (T : ℝ) (u v : ℝ → C(closure Ω, ℝ)) : Prop :=
  0 < T ∧
  (∀ᶠ t in nhdsWithin T (Set.Iio T), 0 ≤ min (spatialMin (u t)) (spatialMin (v t))) ∧
  ∀ ε > 0, ∃ᶠ t in nhdsWithin T (Set.Iio T), min (spatialMin (u t)) (spatialMin (v t)) < ε

@[simp, grind =]
theorem quenches_iff {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (T : ℝ) (u v : ℝ → C(closure Ω, ℝ)) :
    Quenches T u v ↔
      0 < T ∧
      (∀ᶠ t in nhdsWithin T (Set.Iio T), 0 ≤ min (spatialMin (u t)) (spatialMin (v t))) ∧
      ∀ ε > 0, ∃ᶠ t in nhdsWithin T (Set.Iio T),
        min (spatialMin (u t)) (spatialMin (v t)) < ε := Iff.rfl

theorem Quenches.pos_time {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {T : ℝ} {u v : ℝ → C(closure Ω, ℝ)} (h : Quenches T u v) : 0 < T := h.1

theorem Quenches.liminf_eq_zero {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {T : ℝ} {u v : ℝ → C(closure Ω, ℝ)} (h : Quenches T u v) :
    Filter.liminf (fun t ↦ min (spatialMin (u t)) (spatialMin (v t)))
      (nhdsWithin T (Set.Iio T)) = 0 := by
  have : (nhdsWithin T (Set.Iio T)).NeBot := inferInstance
  let f : ℝ → ℝ := fun t ↦ min (spatialMin (u t)) (spatialMin (v t))
  have hbdd : BddAbove {a : ℝ | ∀ᶠ t in nhdsWithin T (Set.Iio T), a ≤ f t} := by
    obtain ⟨t₀, ht₀⟩ := (h.2.2 1 zero_lt_one).exists
    refine ⟨1, fun a ha ↦ ?_⟩
    obtain ⟨t₁, ht₁_a, ht₁_lt⟩ := (ha.and_frequently (h.2.2 1 zero_lt_one)).exists
    exact ht₁_a.trans ht₁_lt.le
  rw [Filter.liminf_eq]
  refine le_antisymm ?_ (le_csSup hbdd h.2.1)
  refine csSup_le ⟨0, h.2.1⟩ fun a ha ↦ ?_
  by_contra hpos
  push Not at hpos
  obtain ⟨t₁, ht₁_a, ht₁_lt⟩ := (ha.and_frequently (h.2.2 a hpos)).exists
  linarith

/-- Single-component quenching at finite time $T > 0$:
$\liminf_{t \nearrow T} \min_{\overline{\Omega}} w(\cdot, t) = 0$. -/
def QuenchesComponent {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (T : ℝ) (w : ℝ → C(closure Ω, ℝ)) : Prop :=
  0 < T ∧
  (∀ᶠ t in nhdsWithin T (Set.Iio T), 0 ≤ spatialMin (w t)) ∧
  ∀ ε > 0, ∃ᶠ t in nhdsWithin T (Set.Iio T), spatialMin (w t) < ε

@[simp, grind =]
theorem quenchesComponent_iff {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (T : ℝ) (w : ℝ → C(closure Ω, ℝ)) :
    QuenchesComponent T w ↔
      0 < T ∧
      (∀ᶠ t in nhdsWithin T (Set.Iio T), 0 ≤ spatialMin (w t)) ∧
      ∀ ε > 0, ∃ᶠ t in nhdsWithin T (Set.Iio T), spatialMin (w t) < ε := Iff.rfl

/-- Joint quenching set $Q((u, v)) \subset \overline{\Omega}$ (Definition 1.3):
points $x \in \overline{\Omega}$ admitting $(x_n, t_n) \to (x, T^-)$ with $t_n \in [0, T)$ and
$\min \{ u(x_n, t_n), v(x_n, t_n) \} \to 0$. -/
def quenchingSet {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (T : ℝ) (u v : ℝ → C(closure Ω, ℝ)) : Set (closure Ω) :=
  {x | ∃ (t : ℕ → ℝ) (xs : ℕ → closure Ω),
    (∀ n, t n ∈ Set.Ico 0 T) ∧
    Tendsto t atTop (nhdsWithin T (Set.Iio T)) ∧
    Tendsto xs atTop (nhds x) ∧
    Tendsto (fun n ↦ min (u (t n) (xs n)) (v (t n) (xs n))) atTop (nhds 0)}

/-- Component quenching set $Q(w) \subset \overline{\Omega}$ (Definition 1.3):
points $x \in \overline{\Omega}$ admitting $(x_n, t_n) \to (x, T^-)$ with $t_n \in [0, T)$ and
$w(x_n, t_n) \to 0$. -/
def quenchingSetU {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (T : ℝ) (w : ℝ → C(closure Ω, ℝ)) : Set (closure Ω) :=
  {x | ∃ (t : ℕ → ℝ) (xs : ℕ → closure Ω),
    (∀ n, t n ∈ Set.Ico 0 T) ∧
    Tendsto t atTop (nhdsWithin T (Set.Iio T)) ∧
    Tendsto xs atTop (nhds x) ∧
    Tendsto (fun n ↦ w (t n) (xs n)) atTop (nhds 0)}

/-- Second-component quenching set $Q(v) \subset \overline{\Omega}$. -/
@[expose] def quenchingSetV {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (T : ℝ) (v : ℝ → C(closure Ω, ℝ)) : Set (closure Ω) :=
  quenchingSetU Ω T v

theorem quenchingSetV_eq {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (T : ℝ) (v : ℝ → C(closure Ω, ℝ)) :
    quenchingSetV Ω T v = quenchingSetU Ω T v := rfl

@[simp, grind =]
theorem mem_quenchingSet_iff {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {T : ℝ} {u v : ℝ → C(closure Ω, ℝ)} {x : closure Ω} :
    x ∈ quenchingSet Ω T u v ↔
      ∃ (t : ℕ → ℝ) (xs : ℕ → closure Ω),
        (∀ n, t n ∈ Set.Ico 0 T) ∧
        Tendsto t atTop (nhdsWithin T (Set.Iio T)) ∧
        Tendsto xs atTop (nhds x) ∧
        Tendsto (fun n ↦ min (u (t n) (xs n)) (v (t n) (xs n))) atTop (nhds 0) := Iff.rfl

@[simp, grind =]
theorem mem_quenchingSetU_iff {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {T : ℝ} {w : ℝ → C(closure Ω, ℝ)} {x : closure Ω} :
    x ∈ quenchingSetU Ω T w ↔
      ∃ (t : ℕ → ℝ) (xs : ℕ → closure Ω),
        (∀ n, t n ∈ Set.Ico 0 T) ∧
        Tendsto t atTop (nhdsWithin T (Set.Iio T)) ∧
        Tendsto xs atTop (nhds x) ∧
        Tendsto (fun n ↦ w (t n) (xs n)) atTop (nhds 0) := Iff.rfl

@[simp, grind =]
theorem mem_quenchingSetV_iff {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {T : ℝ} {v : ℝ → C(closure Ω, ℝ)} {x : closure Ω} :
    x ∈ quenchingSetV Ω T v ↔
      ∃ (t : ℕ → ℝ) (xs : ℕ → closure Ω),
        (∀ n, t n ∈ Set.Ico 0 T) ∧
        Tendsto t atTop (nhdsWithin T (Set.Iio T)) ∧
        Tendsto xs atTop (nhds x) ∧
        Tendsto (fun n ↦ v (t n) (xs n)) atTop (nhds 0) := Iff.rfl

theorem quenchingSetU_subset_quenchingSet {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {T : ℝ} {u v : ℝ → C(closure Ω, ℝ)}
    (hu : ∀ t ∈ Set.Ico 0 T, ∀ x, 0 ≤ u t x) (hv : ∀ t ∈ Set.Ico 0 T, ∀ x, 0 ≤ v t x) :
    quenchingSetU Ω T u ⊆ quenchingSet Ω T u v := by
  rintro x ⟨t, xs, ht_mem, ht, hxs, hlim⟩
  refine ⟨t, xs, ht_mem, ht, hxs, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n ↦ le_min (hu _ (ht_mem n) _) (hv _ (ht_mem n) _))
    (fun n ↦ min_le_left _ _)

theorem quenchingSetV_subset_quenchingSet {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {T : ℝ} {u v : ℝ → C(closure Ω, ℝ)}
    (hu : ∀ t ∈ Set.Ico 0 T, ∀ x, 0 ≤ u t x) (hv : ∀ t ∈ Set.Ico 0 T, ∀ x, 0 ≤ v t x) :
    quenchingSetV Ω T v ⊆ quenchingSet Ω T u v := by
  rintro x ⟨t, xs, ht_mem, ht, hxs, hlim⟩
  refine ⟨t, xs, ht_mem, ht, hxs, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n ↦ le_min (hu _ (ht_mem n) _) (hv _ (ht_mem n) _))
    (fun n ↦ min_le_right _ _)

theorem quenchingSet_eq_union {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {T : ℝ} {u v : ℝ → C(closure Ω, ℝ)}
    (hu : ∀ t ∈ Set.Ico 0 T, ∀ x, 0 ≤ u t x) (hv : ∀ t ∈ Set.Ico 0 T, ∀ x, 0 ≤ v t x) :
    quenchingSet Ω T u v = quenchingSetU Ω T u ∪ quenchingSetV Ω T v := by
  ext x
  constructor
  · rintro ⟨t, xs, ht_mem, ht, hxs, hlim⟩
    by_cases hinf : ∃ᶠ n in atTop, u (t n) (xs n) ≤ v (t n) (xs n)
    · left
      obtain ⟨φ, hφ_mono, hφ_le⟩ := Filter.extraction_of_frequently_atTop hinf
      refine ⟨t ∘ φ, xs ∘ φ, fun n ↦ ht_mem (φ n), ht.comp hφ_mono.tendsto_atTop,
        hxs.comp hφ_mono.tendsto_atTop, ?_⟩
      have heq : (fun n ↦ u ((t ∘ φ) n) ((xs ∘ φ) n)) =
          fun n ↦ min (u (t (φ n)) (xs (φ n))) (v (t (φ n)) (xs (φ n))) :=
        funext fun n ↦ (min_eq_left (hφ_le n)).symm
      rw [heq]
      exact hlim.comp hφ_mono.tendsto_atTop
    · right
      rw [Filter.not_frequently] at hinf
      refine ⟨t, xs, ht_mem, ht, hxs, ?_⟩
      refine hlim.congr' ?_
      filter_upwards [hinf] with n hn
      exact min_eq_right (not_le.mp hn).le
  · rintro (hx | hx)
    · exact quenchingSetU_subset_quenchingSet hu hv hx
    · exact quenchingSetV_subset_quenchingSet hu hv hx

/-- Simultaneous quenching at finite time $T > 0$: both components $u$ and $v$ quench at $T$. -/
def IsSimultaneousQuenching {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (T : ℝ) (u v : ℝ → C(closure Ω, ℝ)) : Prop :=
  QuenchesComponent T u ∧ QuenchesComponent T v

@[simp, grind =]
theorem isSimultaneousQuenching_iff {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (T : ℝ) (u v : ℝ → C(closure Ω, ℝ)) :
    IsSimultaneousQuenching T u v ↔ QuenchesComponent T u ∧ QuenchesComponent T v := Iff.rfl

theorem IsSimultaneousQuenching.quenches {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {T : ℝ} {u v : ℝ → C(closure Ω, ℝ)} (h : IsSimultaneousQuenching T u v) :
    Quenches T u v := by
  refine ⟨h.1.1, ?_, ?_⟩
  · filter_upwards [h.1.2.1, h.2.2.1] with t ht1 ht2
    exact le_min ht1 ht2
  · intro ε hε
    exact (h.1.2.2 ε hε).mono fun t ht ↦ lt_of_le_of_lt (min_le_left _ _) ht

/-- Two-sided asymptotic equivalence $f(t) \sim g(t)$ as $t \nearrow T$:
$\exists C_1, C_2 > 0,\, t_0 \in [0, T)$ such that $C_1 f(t) \le g(t) \le C_2 f(t)$
for all $t \in [t_0, T)$. -/
def AsympEquiv (T : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∃ C₁ > 0, ∃ C₂ > 0, ∃ t₀ ∈ Set.Ico 0 T,
    ∀ t ∈ Set.Ico t₀ T, C₁ * f t ≤ g t ∧ g t ≤ C₂ * f t

@[simp, grind =]
theorem asympEquiv_iff (T : ℝ) (f g : ℝ → ℝ) :
    AsympEquiv T f g ↔
      ∃ C₁ > 0, ∃ C₂ > 0, ∃ t₀ ∈ Set.Ico 0 T,
        ∀ t ∈ Set.Ico t₀ T, C₁ * f t ≤ g t ∧ g t ≤ C₂ * f t := Iff.rfl

theorem AsympEquiv.refl {T : ℝ} (hT : 0 < T) (f : ℝ → ℝ) : AsympEquiv T f f :=
  ⟨1, zero_lt_one, 1, zero_lt_one, 0, ⟨le_rfl, hT⟩, fun _ _ ↦ by simp⟩

theorem AsympEquiv.symm {T : ℝ} {f g : ℝ → ℝ} (h : AsympEquiv T f g) : AsympEquiv T g f := by
  rcases h with ⟨C₁, hC₁, C₂, hC₂, t₀, ht₀, hfg⟩
  refine ⟨C₂⁻¹, inv_pos.mpr hC₂, C₁⁻¹, inv_pos.mpr hC₁, t₀, ht₀, fun t ht ↦ ?_⟩
  have h1 := (hfg t ht).1
  have h2 := (hfg t ht).2
  exact ⟨(inv_mul_le_iff₀ hC₂).mpr (by linarith), (le_inv_mul_iff₀ hC₁).mpr (by linarith)⟩

theorem AsympEquiv.trans {T : ℝ} {f g h : ℝ → ℝ}
    (h1 : AsympEquiv T f g) (h2 : AsympEquiv T g h) : AsympEquiv T f h := by
  rcases h1 with ⟨C₁, hC₁, C₂, hC₂, t₁, ht₁, hfg⟩
  rcases h2 with ⟨D₁, hD₁, D₂, hD₂, t₂, ht₂, hgh⟩
  refine ⟨D₁ * C₁, mul_pos hD₁ hC₁, D₂ * C₂, mul_pos hD₂ hC₂, max t₁ t₂,
    ⟨le_max_of_le_left ht₁.1, max_lt ht₁.2 ht₂.2⟩, fun t ht ↦ ?_⟩
  have ht1 : t ∈ Set.Ico t₁ T := ⟨(le_max_left t₁ t₂).trans ht.1, ht.2⟩
  have ht2 : t ∈ Set.Ico t₂ T := ⟨(le_max_right t₁ t₂).trans ht.1, ht.2⟩
  have ha := hfg t ht1
  have hb := hgh t ht2
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left ha.1 hD₁.le],
    by nlinarith [mul_le_mul_of_nonneg_left ha.2 hD₂.le]⟩

/-- Two-sided asymptotic equivalence $a_n \sim b_n$ as $n \to \infty$ for sequences. -/
def AsympEquivSeq (a b : ℕ → ℝ) : Prop :=
  ∃ C₁ > 0, ∃ C₂ > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, C₁ * a n ≤ b n ∧ b n ≤ C₂ * a n

@[simp, grind =]
theorem asympEquivSeq_iff (a b : ℕ → ℝ) :
    AsympEquivSeq a b ↔
      ∃ C₁ > 0, ∃ C₂ > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, C₁ * a n ≤ b n ∧ b n ≤ C₂ * a n := Iff.rfl

theorem AsympEquivSeq.refl (a : ℕ → ℝ) : AsympEquivSeq a a :=
  ⟨1, zero_lt_one, 1, zero_lt_one, 0, fun _ _ ↦ by simp⟩

theorem AsympEquivSeq.symm {a b : ℕ → ℝ} (h : AsympEquivSeq a b) : AsympEquivSeq b a := by
  rcases h with ⟨C₁, hC₁, C₂, hC₂, N₀, hab⟩
  refine ⟨C₂⁻¹, inv_pos.mpr hC₂, C₁⁻¹, inv_pos.mpr hC₁, N₀, fun n hn ↦ ?_⟩
  have h1 := (hab n hn).1
  have h2 := (hab n hn).2
  exact ⟨(inv_mul_le_iff₀ hC₂).mpr (by linarith), (le_inv_mul_iff₀ hC₁).mpr (by linarith)⟩

theorem AsympEquivSeq.trans {a b c : ℕ → ℝ}
    (h1 : AsympEquivSeq a b) (h2 : AsympEquivSeq b c) : AsympEquivSeq a c := by
  rcases h1 with ⟨C₁, hC₁, C₂, hC₂, N₁, hab⟩
  rcases h2 with ⟨D₁, hD₁, D₂, hD₂, N₂, hbc⟩
  refine ⟨D₁ * C₁, mul_pos hD₁ hC₁, D₂ * C₂, mul_pos hD₂ hC₂, max N₁ N₂, fun n hn ↦ ?_⟩
  have ha := hab n ((le_max_left N₁ N₂).trans hn)
  have hb := hbc n ((le_max_right N₁ N₂).trans hn)
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left ha.1 hD₁.le],
    by nlinarith [mul_le_mul_of_nonneg_left ha.2 hD₂.le]⟩

end QuenchingAndAsymptotics

/-- Extension of `u : C(closure Ω, ℝ)` to `EuclideanSpace ℝ (Fin N)` by `1` outside `Ω`
(matching the exterior Dirichlet condition of equation (1.2) up to boundary measure). -/
def extendOne {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (u : C(closure Ω, ℝ))
    (y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  have := Classical.propDecidable (y ∈ Ω)
  if hy : y ∈ Ω then u ⟨y, subset_closure hy⟩ else 1

/-- Definitional formula for `extendOne` inside `Ω`. -/
@[simp, grind =]
theorem extendOne_of_mem {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} (u : C(closure Ω, ℝ))
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ Ω) :
    extendOne Ω u y = u ⟨y, subset_closure hy⟩ := by
  simp [extendOne, hy]

/-- Definitional formula for `extendOne` outside `Ω`. -/
@[simp, grind =]
theorem extendOne_of_notMem {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} (u : C(closure Ω, ℝ))
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∉ Ω) :
    extendOne Ω u y = 1 := by
  simp [extendOne, hy]

/-- Equivalence of the non-local diffusion operator with the whole-space convolution
$(J * \hat{u})(x) - u(x)$ of the exterior-$1$ extension $\hat{u}$ (equation (1.2)). -/
theorem nonlocalDiff_eq_convolution_extendOne {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    (u : C(closure Ω, ℝ)) (x : closure Ω) :
    nonlocalDiff Ω J u x = (∫ y, J (x.1 - y) * extendOne Ω u y) - u x := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  have hcont_on : ContinuousOn (extendOne Ω u) Ω := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hsub : Ω.domRestrict (extendOne Ω u) = fun y : Ω ↦ u ⟨y.1, subset_closure y.2⟩ := by
      ext y
      exact extendOne_of_mem u y.2
    rw [hsub]
    exact u.continuous.comp (continuous_subtype_val.subtype_mk fun y : Ω ↦ subset_closure y.2)
  have haesm : AEStronglyMeasurable (extendOne Ω u) volume := by
    have : DecidablePred (· ∈ Ω) := Classical.decPred _
    have hpw : extendOne Ω u = Ω.piecewise (extendOne Ω u) (fun _ ↦ (1 : ℝ)) := by
      ext y
      by_cases hy : y ∈ Ω <;> simp [Set.piecewise, hy]
    rw [hpw]
    exact AEStronglyMeasurable.piecewise hΩ.measurableSet.nullMeasurableSet
      (hcont_on.aestronglyMeasurable hΩ.measurableSet) aestronglyMeasurable_const
  have hint : Integrable (fun y ↦ J (x.1 - y) * extendOne Ω u y) volume := by
    refine ((hJ.integrable_sub_left x.1).const_mul (max ‖u‖ 1)).mono'
      ((hJ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul haesm)
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ.nonneg _), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (hJ.nonneg _)
    by_cases hy : y ∈ Ω
    · rw [extendOne_of_mem u hy]
      exact (u.norm_coe_le_norm ⟨y, subset_closure hy⟩).trans (le_max_left _ _)
    · rw [extendOne_of_notMem u hy, abs_one]
      exact le_max_right _ _
  rw [← integral_add_compl hΩ.measurableSet hint, nonlocalDiff_def, complementIntegral_def]
  have h1 : (∫ y in Ω, J (x.1 - y) * extendOne Ω u y) =
      ∫ y in Ω, J (x.1 - y) * extendZero u y := by
    refine setIntegral_congr_fun hΩ.measurableSet fun y hy ↦ ?_
    rw [extendOne_of_mem u hy, extendZero_of_mem u (subset_closure hy)]
  have h2 : (∫ y in Ωᶜ, J (x.1 - y) * extendOne Ω u y) = ∫ y in Ωᶜ, J (x.1 - y) := by
    refine setIntegral_congr_fun hΩ.measurableSet.compl fun y hy ↦ ?_
    rw [extendOne_of_notMem u hy, mul_one]
  rw [h1, h2]

/-! ### Section 3: Concrete Non-Vacuity Benchmarks -/

section NonVacuity

/-- Open Euclidean balls of positive radius in positive dimension satisfy `IsNonlocalDomain`. -/
theorem isNonlocalDomain_ball {N : ℕ} (hN : 0 < N)
    (c : EuclideanSpace ℝ (Fin N)) {R : ℝ} (hR : 0 < R) :
    IsNonlocalDomain (Metric.ball c R) :=
  (isNonlocalDomain_iff (Metric.ball c R)).mpr
    ⟨hN, Metric.isOpen_ball, Metric.isBounded_ball, ⟨c, Metric.mem_ball_self hR⟩,
      (convex_ball c R).isPreconnected⟩

/-- The unit open interval $(-1, 1) \subset \mathbb{R}^1$ satisfies `IsNonlocalDomain`. -/
theorem isNonlocalDomain_Ioo_oneDim :
    IsNonlocalDomain
      {x : EuclideanSpace ℝ (Fin 1) | -1 < x 0 ∧ x 0 < 1} := by
  have heq : {x : EuclideanSpace ℝ (Fin 1) | -1 < x 0 ∧ x 0 < 1} = Metric.ball 0 1 := by
    ext x
    simp [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq,
      Real.sqrt_sq_eq_abs, abs_lt]
  rw [heq]
  exact isNonlocalDomain_ball Nat.zero_lt_one 0 zero_lt_one

/-- Normalized Gaussian kernel in $\mathbb{R}^N$:
$J_\sigma(s) = (\sqrt{\pi}\,\sigma)^{-N} \exp(-\|s\|^2 / \sigma^2)$. -/
def gaussianKernel {N : ℕ} (σ : ℝ) (s : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (Real.sqrt Real.pi * σ)⁻¹ ^ N * Real.exp (-(‖s‖ ^ 2) / σ ^ 2)

/-- The normalized Gaussian kernel satisfies `IsNonlocalKernel` for every $\sigma > 0$. -/
theorem isNonlocalKernel_gaussian {N : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    IsNonlocalKernel (gaussianKernel (N := N) σ) := by
  have hpi : 0 < Real.sqrt Real.pi * σ := mul_pos (Real.sqrt_pos.mpr Real.pi_pos) hσ
  have hnonneg : ∀ x, 0 ≤ gaussianKernel (N := N) σ x := fun x ↦
    mul_nonneg (pow_nonneg (inv_nonneg.mpr hpi.le) N) (Real.exp_pos _).le
  have hcontDiff : ContDiff ℝ 1 (gaussianKernel (N := N) σ) := by
    refine contDiff_const.mul (ContDiff.exp ?_)
    exact ((contDiff_norm_sq ℝ).neg).div_const (σ ^ 2)
  have hantitone : ∀ x y : EuclideanSpace ℝ (Fin N), ‖x‖ ≤ ‖y‖ →
      gaussianKernel σ y ≤ gaussianKernel σ x := by
    intro x y hxy
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (pow_nonneg (inv_nonneg.mpr hpi.le) N)
    refine div_le_div_of_nonneg_right (neg_le_neg ?_) (sq_nonneg σ)
    exact sq_le_sq' (by linarith [norm_nonneg x, norm_nonneg y]) hxy
  let f : ℝ → ℝ := fun r ↦ (Real.sqrt Real.pi * σ)⁻¹ * Real.exp (-(r ^ 2) / σ ^ 2)
  have hf_int : Integrable f volume := by
    have h1 : Integrable (fun r : ℝ ↦ Real.exp (-(σ ^ 2)⁻¹ * r ^ 2)) volume :=
      integrable_exp_neg_mul_sq (inv_pos.mpr (sq_pos_of_pos hσ))
    convert h1.const_mul (Real.sqrt Real.pi * σ)⁻¹ using 2 with r
    simp only [f, div_eq_mul_inv, mul_neg, mul_comm]
  have hf_integral : ∫ r, f r = 1 := by
    have h1 : ∫ r : ℝ, Real.exp (-(σ ^ 2)⁻¹ * r ^ 2) = √(Real.pi / (σ ^ 2)⁻¹) :=
      integral_gaussian (σ ^ 2)⁻¹
    have hsqrt : √(Real.pi / (σ ^ 2)⁻¹) = Real.sqrt Real.pi * σ := by
      rw [div_inv_eq_mul, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hσ.le]
    have h2 : ∫ r, f r = (Real.sqrt Real.pi * σ)⁻¹ * ∫ r : ℝ, Real.exp (-(σ ^ 2)⁻¹ * r ^ 2) := by
      rw [← integral_const_mul]
      congr 1 with r
      simp only [f, div_eq_mul_inv, mul_neg, mul_comm]
    rw [h2, h1, hsqrt, inv_mul_cancel₀ hpi.ne']
  have hpi_eq : (fun x : Fin N → ℝ ↦ gaussianKernel (N := N) σ (WithLp.toLp 2 x)) =
      fun x ↦ ∏ i : Fin N, f (x i) := by
    ext x
    simp only [gaussianKernel, f, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← Real.exp_sum]
    congr 2
    rw [EuclideanSpace.norm_sq_eq]
    simp [Finset.sum_div, neg_div]
  have hint_pi : Integrable (fun x : Fin N → ℝ ↦ ∏ i : Fin N, f (x i)) volume :=
    Integrable.fintype_prod fun _ ↦ hf_int
  have hint_eucl : Integrable (gaussianKernel (N := N) σ) volume := by
    have hmp := (PiLp.volume_preserving_toLp (Fin N)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin N → ℝ)).measurableEmbedding (g := gaussianKernel (N := N) σ)
    exact hmp.mp (by simpa [Function.comp_def, hpi_eq] using hint_pi)
  have hint_val : ∫ s, gaussianKernel (N := N) σ s = 1 := by
    rw [← (PiLp.volume_preserving_toLp (Fin N)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin N → ℝ)).measurableEmbedding (gaussianKernel (N := N) σ)]
    change ∫ x : Fin N → ℝ, gaussianKernel (N := N) σ (WithLp.toLp 2 x) = 1
    rw [hpi_eq, integral_fintype_prod_volume_eq_pow f, hf_integral, one_pow]
  exact (isNonlocalKernel_iff (gaussianKernel (N := N) σ)).mpr
    ⟨hnonneg, hcontDiff, hantitone, hint_eucl, hint_val⟩

end NonVacuity

end Papers.arxiv_2512_13291
