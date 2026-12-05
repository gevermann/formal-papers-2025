module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bangti Jin, Fengru Wang, Jun Zou, "A Stable
   Iterative Direct Sampling Method for Elliptic Inverse Problems with Partial Cauchy Data",
   arXiv:2511.08171, https://arxiv.org/abs/2511.08171. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_08171.RepairedResolver

/-!
# Coupled Algorithm 1 (`alg1`) for Partial-Data Iterative Direct Sampling

Formalizes the constructive Lax--Milgram linear forward solver `linearForwardState` and the full
coupled Algorithm 1 trajectory (`idsmStep`, `idsmIter`, `idsmU`, `idsmResolver`, `idsmStabResolver`,
`idsmDamping`, `idsmDual`, `idsmAuxDual`, `idsmAuxEta`, `idsmCalibratedCLam`), together with
admissibility, Lemma 2 adjoint realization, Gramian identity, exact coupling to
`stabilizedResolverRep`, secant law (`eqn15`), projection consistency, uniform spectral stability
(`eqn19`), and exact initial calibration `λ_{0,p} = 1` (`main.tex` L781).

## Main declarations

* `Papers.«arxiv-2511.08171».linearForwardState`,
  `Papers.«arxiv-2511.08171».isForwardSolution_linearForwardState`: Lax--Milgram forward state
  solver for linear elliptic perturbations `A₀ + B u`.
* `Papers.«arxiv-2511.08171».idsmStep`, `Papers.«arxiv-2511.08171».idsmIter`,
  `Papers.«arxiv-2511.08171».idsmU`, `Papers.«arxiv-2511.08171».idsmResolver`,
  `Papers.«arxiv-2511.08171».idsmStabResolver`, `Papers.«arxiv-2511.08171».idsmDamping`: coupled
  Algorithm 1 state and iterates.
* `Papers.«arxiv-2511.08171».idsmDual`, `Papers.«arxiv-2511.08171».idsmAuxDual`,
  `Papers.«arxiv-2511.08171».idsmAuxEta`, `Papers.«arxiv-2511.08171».idsmCalibratedCLam`: primary
  and auxiliary dual functionals, safeguarded auxiliary index function, and `k = 0` calibration.
* `Papers.«arxiv-2511.08171».idsm_stabResolver_eq`,
  `Papers.«arxiv-2511.08171».idsm_resolver_secant`,
  `Papers.«arxiv-2511.08171».idsm_auxEta_pos_and_proj`,
  `Papers.«arxiv-2511.08171».idsm_uniform_stability`,
  `Papers.«arxiv-2511.08171».idsm_damping_zero_calibrated`: coupled invariants of Algorithm 1.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2511.08171v1`) Section 4.3 and
Section 5 (`sec:IMP`, `alg1`, L746--799). Uses the repaired safeguard `auxEtaOfResolver`
(`auxEtaWeightRep`) and coarse DFP positivity from `RepairedResolver`; see
`README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_08171

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

variable {d : ℕ} {Ω : Opens (Euclid d)}

/-- Constructive Lax--Milgram forward state solver for a linear elliptic operator `A₀` and linear
inclusion operator `B : L^∞(Ω) → H¹(Ω) →L (H¹(Ω))'`. -/
def linearForwardState (A₀ : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (B : LinftySpace Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : StrongDual ℝ (H1Space Ω)) {a b : ℝ}
    (hAu : ∀ u ∈ admissibleSet Ω a b, IsCoercive (A₀ + B u))
    (hA₀ : IsCoercive A₀) (u : LinftySpace Ω) : H1Space Ω := by
  classical
  exact if hu : u ∈ admissibleSet Ω a b then (hAu u hu).solutionOfFunctional f
    else hA₀.solutionOfFunctional f

/-- Unfolding of `linearForwardState` on admissible `u ∈ admissibleSet Ω a b`. -/
theorem linearForwardState_of_mem (A₀ : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (B : LinftySpace Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : StrongDual ℝ (H1Space Ω)) {a b : ℝ}
    (hAu : ∀ u ∈ admissibleSet Ω a b, IsCoercive (A₀ + B u))
    (hA₀ : IsCoercive A₀) {u : LinftySpace Ω} (hu : u ∈ admissibleSet Ω a b) :
    linearForwardState A₀ B f hAu hA₀ u = (hAu u hu).solutionOfFunctional f := by
  classical
  exact dite_eq_left hu

/-- At zero contrast `u = 0` (when `B 0 = 0`), `linearForwardState` coincides with the background
solution `backgroundSolution hA₀ f`. -/
theorem linearForwardState_zero (A₀ : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (B : LinftySpace Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (hB0 : B 0 = 0) (f : StrongDual ℝ (H1Space Ω)) {a b : ℝ}
    (hAu : ∀ u ∈ admissibleSet Ω a b, IsCoercive (A₀ + B u))
    (hA₀ : IsCoercive A₀) :
    linearForwardState A₀ B f hAu hA₀ 0 = backgroundSolution hA₀ f := by
  classical
  by_cases h0 : (0 : LinftySpace Ω) ∈ admissibleSet Ω a b
  · refine (linearForwardState_of_mem A₀ B f hAu hA₀ h0).trans ?_
    refine ((hAu 0 h0).eq_solutionOfFunctional fun v ↦ ?_).symm.trans
      (backgroundSolution_def hA₀ f).symm
    let y := hA₀.solutionOfFunctional f
    have h1 := add_apply A₀ (B 0) y
    have h2 : ((A₀ + B 0) y) v = A₀ y v + B 0 y v :=
      (congrArg (· v) h1).trans (add_apply (A₀ y) (B 0 y) v)
    have h3 : B 0 y v = 0 :=
      (congrArg (fun T : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω) ↦ T y v) hB0).trans
        ((congrArg (· v) (zero_apply (F := H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)) y)).trans
          (zero_apply v))
    exact h2.trans ((congrArg (A₀ y v + ·) h3).trans ((add_zero (A₀ y v)).trans
      (hA₀.apply_solutionOfFunctional_eq f v)))
  · exact dite_eq_right h0

/-- Weak forward equation `IsForwardSolution (fun _ ↦ A₀) Bτ f u (linearForwardState ... u)` for
any `u ∈ admissibleSet Ω a b`. -/
theorem isForwardSolution_linearForwardState (A₀ : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (B : LinftySpace Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (hBτ : ∀ u y, Bτ y u = B u y)
    (f : StrongDual ℝ (H1Space Ω)) {a b : ℝ}
    (hAu : ∀ u ∈ admissibleSet Ω a b, IsCoercive (A₀ + B u))
    (hA₀ : IsCoercive A₀) {u : LinftySpace Ω} (hu : u ∈ admissibleSet Ω a b) :
    IsForwardSolution (fun _ ↦ A₀) Bτ f u (linearForwardState A₀ B f hAu hA₀ u) := by
  rw [isForwardSolution_iff_forall]
  intro v
  let y := (hAu u hu).solutionOfFunctional f
  have hy := linearForwardState_of_mem A₀ B f hAu hA₀ hu
  have hl : A₀ (linearForwardState A₀ B f hAu hA₀ u) v +
      Bτ (linearForwardState A₀ B f hAu hA₀ u) u v = A₀ y v + B u y v :=
    congrArg₂ (· + ·) (congrArg (fun z ↦ A₀ z v) hy)
      ((congrArg (fun z ↦ Bτ z u v) hy).trans (congrArg (· v) (hBτ u y)))
  have h1 := add_apply A₀ (B u) y
  have h2 : ((A₀ + B u) y) v = A₀ y v + B u y v :=
    (congrArg (· v) h1).trans (add_apply (A₀ y) (B u y) v)
  exact hl.trans (h2.symm.trans ((hAu u hu).apply_solutionOfFunctional_eq f v))

/-- One full iteration of Algorithm 1 (`alg1`) on state `(u^k, R^k, R̃^{k-1}, λ_{k-1})`. -/
def idsmStep (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (D : LinftySpace Ω) (a b : ℝ) (p pstar : ℝ≥0∞) (cLam : ℝ)
    (𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : StrongDual ℝ (H1Space Ω)) (yd : BoundaryL2 Ω)
    (ySol : LinftySpace Ω → H1Space Ω) (hA : ∀ u, IsCoercive (𝒜 (ySol u)))
    (st : LinftySpace Ω × (StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω) ×
      (StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω) × ℝ) :
    LinftySpace Ω × (StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω) ×
      (StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω) × ℝ :=
  let u := st.1
  let R := st.2.1
  let RtildePrev := st.2.2.1
  let lamPrev := st.2.2.2
  let y := ySol u
  let y0 := backgroundSolution (hA u) f
  let ζ := hrAdjointLift hd hΩ ΓD hΓD hαd hαn (hA u) (Bτ y)
    (completedScattering hd hΩ ΓD hΓD yd y0 y)
  let uNext := boxProj a b (R ζ)
  let yNext := ySol uNext
  let y0Next := backgroundSolution (hA uNext) f
  let ζhatNext := hrAdjointLift hd hΩ ΓD hΓD hαd hαn (hA uNext) (Bτ yNext)
    (traceOp hd hΩ y0Next - traceOp hd hΩ yNext)
  let RtildeCurr := initialResolver P D + (1 + lamPrev)⁻¹ •
    (RtildePrev - initialResolver P D + stabilizerConjugate P hfin (R - RtildePrev))
  let ηhatNext := auxEtaOfResolver a b ζhatNext uNext RtildeCurr
  let RNext := RtildeCurr + resolverCorrection scheme ζhatNext ηhatNext (RtildeCurr ζhatNext)
  let lamCurr := resolverDamping Ω scheme p pstar cLam ζhatNext ηhatNext (RtildeCurr ζhatNext)
  (uNext, RNext, RtildeCurr, lamCurr)

/-- Trajectory `(u^k, R^k, R̃^{k-1}, λ_{k-1})` of Algorithm 1 initialized at `(0, ℛ⁰, ℛ⁰, 0)`. -/
def idsmIter (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (D : LinftySpace Ω) (a b : ℝ) (p pstar : ℝ≥0∞) (cLam : ℝ)
    (𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : StrongDual ℝ (H1Space Ω)) (yd : BoundaryL2 Ω)
    (ySol : LinftySpace Ω → H1Space Ω) (hA : ∀ u, IsCoercive (𝒜 (ySol u))) :
    ℕ → LinftySpace Ω × (StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω) ×
      (StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω) × ℝ
  | 0 => (0, initialResolver P D, initialResolver P D, 0)
  | k + 1 => idsmStep hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA
      (idsmIter hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA k)

/-- Base case `idsmIter ... 0 = (0, ℛ⁰, ℛ⁰, 0)`. -/
theorem idsmIter_zero (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (D : LinftySpace Ω) (a b : ℝ) (p pstar : ℝ≥0∞) (cLam : ℝ)
    (𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : StrongDual ℝ (H1Space Ω)) (yd : BoundaryL2 Ω)
    (ySol : LinftySpace Ω → H1Space Ω) (hA : ∀ u, IsCoercive (𝒜 (ySol u))) :
    idsmIter hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA 0 =
      (0, initialResolver P D, initialResolver P D, 0) := by rfl

/-- Step relation `idsmIter ... (k + 1) = idsmStep ... (idsmIter ... k)`. -/
theorem idsmIter_succ (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (D : LinftySpace Ω) (a b : ℝ) (p pstar : ℝ≥0∞) (cLam : ℝ)
    (𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : StrongDual ℝ (H1Space Ω)) (yd : BoundaryL2 Ω)
    (ySol : LinftySpace Ω → H1Space Ω) (hA : ∀ u, IsCoercive (𝒜 (ySol u))) (k : ℕ) :
    idsmIter hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA (k + 1) =
      idsmStep hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA
        (idsmIter hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA k) := by
  rfl

/-- Reconstructed inclusion `u^k` at step `k` of Algorithm 1. -/
def idsmU (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (D : LinftySpace Ω) (a b : ℝ) (p pstar : ℝ≥0∞) (cLam : ℝ)
    (𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : StrongDual ℝ (H1Space Ω)) (yd : BoundaryL2 Ω)
    (ySol : LinftySpace Ω → H1Space Ω) (hA : ∀ u, IsCoercive (𝒜 (ySol u))) (k : ℕ) :
    LinftySpace Ω :=
  (idsmIter hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA k).1

/-- Definitional unfolding of `idsmU`. -/
theorem idsmU_def (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (D : LinftySpace Ω) (a b : ℝ) (p pstar : ℝ≥0∞) (cLam : ℝ)
    (𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : StrongDual ℝ (H1Space Ω)) (yd : BoundaryL2 Ω)
    (ySol : LinftySpace Ω → H1Space Ω) (hA : ∀ u, IsCoercive (𝒜 (ySol u))) (k : ℕ) :
    idsmU hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA k =
      (idsmIter hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam
        𝒜 Bτ f yd ySol hA k).1 := by rfl

/-- Unstabilized resolver `R^k` at step `k` of Algorithm 1. -/
def idsmResolver (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (D : LinftySpace Ω) (a b : ℝ) (p pstar : ℝ≥0∞) (cLam : ℝ)
    (𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : StrongDual ℝ (H1Space Ω)) (yd : BoundaryL2 Ω)
    (ySol : LinftySpace Ω → H1Space Ω) (hA : ∀ u, IsCoercive (𝒜 (ySol u))) (k : ℕ) :
    StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω :=
  (idsmIter hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA k).2.1

/-- Definitional unfolding of `idsmResolver`. -/
theorem idsmResolver_def (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (D : LinftySpace Ω) (a b : ℝ) (p pstar : ℝ≥0∞) (cLam : ℝ)
    (𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : StrongDual ℝ (H1Space Ω)) (yd : BoundaryL2 Ω)
    (ySol : LinftySpace Ω → H1Space Ω) (hA : ∀ u, IsCoercive (𝒜 (ySol u))) (k : ℕ) :
    idsmResolver hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA k =
      (idsmIter hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam
        𝒜 Bτ f yd ySol hA k).2.1 := by rfl

/-- Stabilized resolver `R̃^k` computed during iteration `k` of Algorithm 1. -/
def idsmStabResolver (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (D : LinftySpace Ω) (a b : ℝ) (p pstar : ℝ≥0∞) (cLam : ℝ)
    (𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : StrongDual ℝ (H1Space Ω)) (yd : BoundaryL2 Ω)
    (ySol : LinftySpace Ω → H1Space Ω) (hA : ∀ u, IsCoercive (𝒜 (ySol u))) (k : ℕ) :
    StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω :=
  (idsmIter hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA (k + 1)).2.2.1

/-- Definitional unfolding of `idsmStabResolver`. -/
theorem idsmStabResolver_def (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (D : LinftySpace Ω) (a b : ℝ) (p pstar : ℝ≥0∞) (cLam : ℝ)
    (𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : StrongDual ℝ (H1Space Ω)) (yd : BoundaryL2 Ω)
    (ySol : LinftySpace Ω → H1Space Ω) (hA : ∀ u, IsCoercive (𝒜 (ySol u))) (k : ℕ) :
    idsmStabResolver hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA k =
      (idsmIter hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam
        𝒜 Bτ f yd ySol hA (k + 1)).2.2.1 := by rfl

/-- Damping parameter `λ_{k,p}` computed during iteration `k` of Algorithm 1. -/
def idsmDamping (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (D : LinftySpace Ω) (a b : ℝ) (p pstar : ℝ≥0∞) (cLam : ℝ)
    (𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : StrongDual ℝ (H1Space Ω)) (yd : BoundaryL2 Ω)
    (ySol : LinftySpace Ω → H1Space Ω) (hA : ∀ u, IsCoercive (𝒜 (ySol u))) (k : ℕ) : ℝ :=
  (idsmIter hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA (k + 1)).2.2.2

/-- Definitional unfolding of `idsmDamping`. -/
theorem idsmDamping_def (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (D : LinftySpace Ω) (a b : ℝ) (p pstar : ℝ≥0∞) (cLam : ℝ)
    (𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : StrongDual ℝ (H1Space Ω)) (yd : BoundaryL2 Ω)
    (ySol : LinftySpace Ω → H1Space Ω) (hA : ∀ u, IsCoercive (𝒜 (ySol u))) (k : ℕ) :
    idsmDamping hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA k =
      (idsmIter hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam
        𝒜 Bτ f yd ySol hA (k + 1)).2.2.2 := by rfl

/-- Primary dual function `ζ^k = ℋ_D[u^k]^* ỹ_d^s(u^k)` at step `k` of Algorithm 1. -/
def idsmDual (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (D : LinftySpace Ω) (a b : ℝ) (p pstar : ℝ≥0∞) (cLam : ℝ)
    (𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : StrongDual ℝ (H1Space Ω)) (yd : BoundaryL2 Ω)
    (ySol : LinftySpace Ω → H1Space Ω) (hA : ∀ u, IsCoercive (𝒜 (ySol u))) (k : ℕ) :
    StrongDual ℝ (LinftySpace Ω) :=
  let uk := idsmU hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA k
  hrAdjointLift hd hΩ ΓD hΓD hαd hαn (hA uk) (Bτ (ySol uk))
    (completedScattering hd hΩ ΓD hΓD yd (backgroundSolution (hA uk) f) (ySol uk))

/-- Definitional unfolding of `idsmDual`. -/
theorem idsmDual_def (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (D : LinftySpace Ω) (a b : ℝ) (p pstar : ℝ≥0∞) (cLam : ℝ)
    (𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : StrongDual ℝ (H1Space Ω)) (yd : BoundaryL2 Ω)
    (ySol : LinftySpace Ω → H1Space Ω) (hA : ∀ u, IsCoercive (𝒜 (ySol u))) (k : ℕ) :
    idsmDual hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA k =
      let uk := idsmU hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA k
      hrAdjointLift hd hΩ ΓD hΓD hαd hαn (hA uk) (Bτ (ySol uk))
        (completedScattering hd hΩ ΓD hΓD yd (backgroundSolution (hA uk) f) (ySol uk)) := by rfl

/-- Auxiliary dual function `ζ̂^{k+1} = ℋ_D[u^{k+1}]^* (𝒯 y_∅(u^{k+1}) - 𝒯 y(u^{k+1}))` at
iteration `k` of Algorithm 1. -/
def idsmAuxDual (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (D : LinftySpace Ω) (a b : ℝ) (p pstar : ℝ≥0∞) (cLam : ℝ)
    (𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : StrongDual ℝ (H1Space Ω)) (yd : BoundaryL2 Ω)
    (ySol : LinftySpace Ω → H1Space Ω) (hA : ∀ u, IsCoercive (𝒜 (ySol u))) (k : ℕ) :
    StrongDual ℝ (LinftySpace Ω) :=
  let uk1 :=
    idsmU hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA (k + 1)
  hrAdjointLift hd hΩ ΓD hΓD hαd hαn (hA uk1) (Bτ (ySol uk1))
    (traceOp hd hΩ (backgroundSolution (hA uk1) f) - traceOp hd hΩ (ySol uk1))

/-- Definitional unfolding of `idsmAuxDual`. -/
theorem idsmAuxDual_def (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (D : LinftySpace Ω) (a b : ℝ) (p pstar : ℝ≥0∞) (cLam : ℝ)
    (𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : StrongDual ℝ (H1Space Ω)) (yd : BoundaryL2 Ω)
    (ySol : LinftySpace Ω → H1Space Ω) (hA : ∀ u, IsCoercive (𝒜 (ySol u))) (k : ℕ) :
    idsmAuxDual hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA k =
      let uk1 :=
        idsmU hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA (k + 1)
      hrAdjointLift hd hΩ ΓD hΓD hαd hαn (hA uk1) (Bτ (ySol uk1))
        (traceOp hd hΩ (backgroundSolution (hA uk1) f) - traceOp hd hΩ (ySol uk1)) := by rfl

/-- Auxiliary index function `η̂^{k+1}` at iteration `k` of Algorithm 1. -/
def idsmAuxEta (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (D : LinftySpace Ω) (a b : ℝ) (p pstar : ℝ≥0∞) (cLam : ℝ)
    (𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : StrongDual ℝ (H1Space Ω)) (yd : BoundaryL2 Ω)
    (ySol : LinftySpace Ω → H1Space Ω) (hA : ∀ u, IsCoercive (𝒜 (ySol u))) (k : ℕ) :
    LinftySpace Ω :=
  auxEtaOfResolver a b
    (idsmAuxDual hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA k)
    (idsmU hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA (k + 1))
    (idsmStabResolver hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA k)

/-- Definitional unfolding of `idsmAuxEta`. -/
theorem idsmAuxEta_def (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (D : LinftySpace Ω) (a b : ℝ) (p pstar : ℝ≥0∞) (cLam : ℝ)
    (𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : StrongDual ℝ (H1Space Ω)) (yd : BoundaryL2 Ω)
    (ySol : LinftySpace Ω → H1Space Ω) (hA : ∀ u, IsCoercive (𝒜 (ySol u))) (k : ℕ) :
    idsmAuxEta hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA k =
      auxEtaOfResolver a b
        (idsmAuxDual hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA k)
        (idsmU hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA (k + 1))
        (idsmStabResolver hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam
          𝒜 Bτ f yd ySol hA k) := by rfl

/-- Calibration constant `C_λ` for Algorithm 1 determined from the `k = 0` quantities
`(ζ̂¹, η̂¹, R̃⁰ ζ̂¹)` so that `λ_{0,p} = 1` (`main.tex` L780--782). -/
def idsmCalibratedCLam (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (D : LinftySpace Ω) (a b : ℝ) (p pstar : ℝ≥0∞)
    (𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : StrongDual ℝ (H1Space Ω)) (yd : BoundaryL2 Ω)
    (ySol : LinftySpace Ω → H1Space Ω) (hA : ∀ u, IsCoercive (𝒜 (ySol u))) : ℝ :=
  calibrateCLam Ω scheme p pstar
    (idsmAuxDual hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar 0 𝒜 Bτ f yd ySol hA 0)
    (idsmAuxEta hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar 0 𝒜 Bτ f yd ySol hA 0)
    (initialResolver P D
      (idsmAuxDual hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar 0 𝒜 Bτ f yd ySol hA 0))

/-- Definitional unfolding of `idsmCalibratedCLam`. -/
theorem idsmCalibratedCLam_def (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (D : LinftySpace Ω) (a b : ℝ) (p pstar : ℝ≥0∞)
    (𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : StrongDual ℝ (H1Space Ω)) (yd : BoundaryL2 Ω)
    (ySol : LinftySpace Ω → H1Space Ω) (hA : ∀ u, IsCoercive (𝒜 (ySol u))) :
    idsmCalibratedCLam hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar 𝒜 Bτ f yd ySol hA =
      calibrateCLam Ω scheme p pstar
        (idsmAuxDual hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar 0 𝒜 Bτ f yd ySol hA 0)
        (idsmAuxEta hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar 0 𝒜 Bτ f yd ySol hA 0)
        (initialResolver P D (idsmAuxDual hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar 0
          𝒜 Bτ f yd ySol hA 0)) := by rfl

/-- Initial guess `u⁰ = 0` in Algorithm 1. -/
theorem idsm_u_zero (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (D : LinftySpace Ω) (a b : ℝ) (p pstar : ℝ≥0∞) (cLam : ℝ)
    (𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : StrongDual ℝ (H1Space Ω)) (yd : BoundaryL2 Ω)
    (ySol : LinftySpace Ω → H1Space Ω) (hA : ∀ u, IsCoercive (𝒜 (ySol u))) :
    idsmU hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA 0 = 0 := by
  rw [idsmU_def, idsmIter_zero]

/-- Recursive update relation `u^{k+1} = 𝒫_{[a,b]}(R^k ζ^k)` for `idsmU`. -/
theorem idsmU_succ (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (D : LinftySpace Ω) (a b : ℝ) (p pstar : ℝ≥0∞) (cLam : ℝ)
    (𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : StrongDual ℝ (H1Space Ω)) (yd : BoundaryL2 Ω)
    (ySol : LinftySpace Ω → H1Space Ω) (hA : ∀ u, IsCoercive (𝒜 (ySol u))) (k : ℕ) :
    idsmU hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA (k + 1) =
      boxProj a b
        (idsmResolver hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA k
          (idsmDual hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam
            𝒜 Bτ f yd ySol hA k)) := by
  rfl

/-- Initial resolver `R⁰ = initialResolver P D` in Algorithm 1. -/
theorem idsmResolver_zero (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (D : LinftySpace Ω) (a b : ℝ) (p pstar : ℝ≥0∞) (cLam : ℝ)
    (𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : StrongDual ℝ (H1Space Ω)) (yd : BoundaryL2 Ω)
    (ySol : LinftySpace Ω → H1Space Ω) (hA : ∀ u, IsCoercive (𝒜 (ySol u))) :
    idsmResolver hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA 0 =
      initialResolver P D := by
  rw [idsmResolver_def, idsmIter_zero]

/-- Recursive update `R^{k+1} = R̃^k + δℛ^k` for `idsmResolver`. -/
theorem idsmResolver_succ (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (D : LinftySpace Ω) (a b : ℝ) (p pstar : ℝ≥0∞) (cLam : ℝ)
    (𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : StrongDual ℝ (H1Space Ω)) (yd : BoundaryL2 Ω)
    (ySol : LinftySpace Ω → H1Space Ω) (hA : ∀ u, IsCoercive (𝒜 (ySol u))) (k : ℕ) :
    idsmResolver hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA (k + 1) =
      idsmStabResolver hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam
          𝒜 Bτ f yd ySol hA k +
        resolverCorrection scheme
          (idsmAuxDual hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA k)
          (idsmAuxEta hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA k)
          (idsmStabResolver hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam
              𝒜 Bτ f yd ySol hA k
            (idsmAuxDual hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam
              𝒜 Bτ f yd ySol hA k)) := by
  rfl

/-- Evaluation formula for `idsmDamping k` in terms of `resolverDamping`. -/
theorem idsmDamping_eq (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (D : LinftySpace Ω) (a b : ℝ) (p pstar : ℝ≥0∞) (cLam : ℝ)
    (𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : StrongDual ℝ (H1Space Ω)) (yd : BoundaryL2 Ω)
    (ySol : LinftySpace Ω → H1Space Ω) (hA : ∀ u, IsCoercive (𝒜 (ySol u))) (k : ℕ) :
    idsmDamping hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA k =
      resolverDamping Ω scheme p pstar cLam
        (idsmAuxDual hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA k)
        (idsmAuxEta hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA k)
        (idsmStabResolver hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam
            𝒜 Bτ f yd ySol hA k
          (idsmAuxDual hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam
            𝒜 Bτ f yd ySol hA k)) := by
  rfl

private lemma stabilizerConjugate_zero (P : CoarsePartition Ω)
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) :
    stabilizerConjugate P hfin 0 = 0 :=
  ContinuousLinearMap.ext fun _ ↦ by
    rw [stabilizerConjugate_apply, zero_apply, map_zero, map_zero, zero_apply]

/-- Single-step formula expressing `idsmStabResolver k` from `(idsmIter k)`. -/
theorem idsmStabResolver_eq_step (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (D : LinftySpace Ω) (a b : ℝ) (p pstar : ℝ≥0∞) (cLam : ℝ)
    (𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : StrongDual ℝ (H1Space Ω)) (yd : BoundaryL2 Ω)
    (ySol : LinftySpace Ω → H1Space Ω) (hA : ∀ u, IsCoercive (𝒜 (ySol u))) (k : ℕ) :
    let st := idsmIter hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA k
    idsmStabResolver hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA k =
      initialResolver P D + (1 + st.2.2.2)⁻¹ •
        (st.2.2.1 - initialResolver P D + stabilizerConjugate P hfin (st.2.1 - st.2.2.1)) := by
  rfl

/-- Base case `R̃^0 = initialResolver P D` of `idsmStabResolver`. -/
theorem idsmStabResolver_zero (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (D : LinftySpace Ω) (a b : ℝ) (p pstar : ℝ≥0∞) (cLam : ℝ)
    (𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : StrongDual ℝ (H1Space Ω)) (yd : BoundaryL2 Ω)
    (ySol : LinftySpace Ω → H1Space Ω) (hA : ∀ u, IsCoercive (𝒜 (ySol u))) :
    idsmStabResolver hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA 0 =
      initialResolver P D := by
  rw [idsmStabResolver_eq_step, idsmIter_zero]
  let R₀ := initialResolver P D
  have h1 : R₀ - R₀ + stabilizerConjugate P hfin (R₀ - R₀) = 0 :=
    (congrArg₂ (· + ·) (sub_self R₀)
      ((congrArg (stabilizerConjugate P hfin) (sub_self R₀)).trans
        (stabilizerConjugate_zero P hfin))).trans (add_zero 0)
  exact (congrArg (R₀ + ·)
    ((congrArg ((1 + (0 : ℝ))⁻¹ • ·) h1).trans (smul_zero _))).trans (add_zero R₀)

/-- Recursive step `R̃^{k+1}` of `idsmStabResolver`. -/
theorem idsmStabResolver_succ (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (D : LinftySpace Ω) (a b : ℝ) (p pstar : ℝ≥0∞) (cLam : ℝ)
    (𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : StrongDual ℝ (H1Space Ω)) (yd : BoundaryL2 Ω)
    (ySol : LinftySpace Ω → H1Space Ω) (hA : ∀ u, IsCoercive (𝒜 (ySol u))) (k : ℕ) :
    idsmStabResolver hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam
        𝒜 Bτ f yd ySol hA (k + 1) =
      initialResolver P D +
        (1 + idsmDamping hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam
          𝒜 Bτ f yd ySol hA k)⁻¹ •
          (idsmStabResolver hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam
              𝒜 Bτ f yd ySol hA k - initialResolver P D +
            stabilizerConjugate P hfin
              (idsmResolver hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam
                  𝒜 Bτ f yd ySol hA (k + 1) -
                idsmStabResolver hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam
                  𝒜 Bτ f yd ySol hA k)) :=
  idsmStabResolver_eq_step hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam
    𝒜 Bτ f yd ySol hA (k + 1)

/-- Box admissibility `u^{k+1} ∈ admissibleSet Ω a b` for every step `k + 1` of Algorithm 1. -/
theorem idsm_u_succ_mem (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (D : LinftySpace Ω) {a b : ℝ} (hab : a ≤ b) (p pstar : ℝ≥0∞) (cLam : ℝ)
    (𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : StrongDual ℝ (H1Space Ω)) (yd : BoundaryL2 Ω)
    (ySol : LinftySpace Ω → H1Space Ω) (hA : ∀ u, IsCoercive (𝒜 (ySol u))) (k : ℕ) :
    idsmU hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA (k + 1) ∈
      admissibleSet Ω a b := by
  rw [idsmU_succ]
  exact boxProj_mem_admissibleSet hab _

/-- Lemma 2 realization of `idsmDual k` via the primal and adjoint HR-DtN PDE solvers. -/
theorem idsm_dual_eq_neg_adjoint (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (D : LinftySpace Ω) (a b : ℝ) (p pstar : ℝ≥0∞) (cLam : ℝ)
    (𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : StrongDual ℝ (H1Space Ω)) (yd : BoundaryL2 Ω)
    (ySol : LinftySpace Ω → H1Space Ω) (hA : ∀ u, IsCoercive (𝒜 (ySol u))) (k : ℕ) :
    let uk := idsmU hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA k
    let ys := completedScattering hd hΩ ΓD hΓD yd (backgroundSolution (hA uk) f) (ySol uk)
    idsmDual hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA k =
      -(adjointTransposeOp (Bτ (ySol uk))
        (hrdtnAdjointState hd hΩ ΓD hΓD hαd hαn (hA uk)
          (hrdtnMap hd hΩ ΓD hΓD hαd hαn (hA uk) ys))) := by
  rw [idsmDual_def]
  exact hrAdjointLift_eq_neg_adjointTransposeOp hd hΩ ΓD hΓD hαd hαn (hA _) (Bτ _) _

/-- Gramian representation `ζ̂^{k+1} = 𝒢_D[u^{k+1}] u^{k+1}` whenever `ySol u^{k+1}` solves the
forward problem (`eqn7`). -/
theorem idsm_auxDual_eq_hrGramian (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (D : LinftySpace Ω) (a b : ℝ) (p pstar : ℝ≥0∞) (cLam : ℝ)
    (𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : StrongDual ℝ (H1Space Ω)) (yd : BoundaryL2 Ω)
    (ySol : LinftySpace Ω → H1Space Ω) (hA : ∀ u, IsCoercive (𝒜 (ySol u))) (k : ℕ)
    (hsol : IsForwardSolution 𝒜 Bτ f
      (idsmU hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA (k + 1))
      (ySol (idsmU hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam
        𝒜 Bτ f yd ySol hA (k + 1)))) :
    let uk1 :=
      idsmU hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA (k + 1)
    idsmAuxDual hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA k =
      hrGramian hd hΩ ΓD hΓD hαd hαn (hA uk1) (Bτ (ySol uk1)) uk1 := by
  rw [idsmAuxDual_def]
  exact hrAuxDual_eq_hrGramian hd hΩ ΓD hΓD hαd hαn hsol (hA _)

/-- Exact agreement between `idsmStabResolver` and `stabilizedResolverRep` driven by the
coupled `(ζ̂^{j+1}, u^{j+1})` trajectory. -/
theorem idsm_stabResolver_eq (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (D : LinftySpace Ω) (a b : ℝ) (p pstar : ℝ≥0∞) (cLam : ℝ)
    (𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : StrongDual ℝ (H1Space Ω)) (yd : BoundaryL2 Ω)
    (ySol : LinftySpace Ω → H1Space Ω) (hA : ∀ u, IsCoercive (𝒜 (ySol u))) (k : ℕ) :
    idsmStabResolver hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA k =
      stabilizedResolverRep scheme P hfin D a b p pstar cLam
        (idsmAuxDual hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA)
        (fun j ↦
          idsmU hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA (j + 1))
        k := by
  induction k with
  | zero =>
    exact (idsmStabResolver_zero hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam
      𝒜 Bτ f yd ySol hA).trans
      (stabilizedResolverRep_zero scheme P hfin D a b p pstar cLam _ _).symm
  | succ m ih =>
    let ζ := idsmAuxDual hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam
      𝒜 Bτ f yd ySol hA m
    let u1 := idsmU hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam
      𝒜 Bτ f yd ySol hA (m + 1)
    let R_L := idsmStabResolver hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam
      𝒜 Bτ f yd ySol hA m
    let R_R := stabilizedResolverRep scheme P hfin D a b p pstar cLam
      (idsmAuxDual hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA)
      (fun j ↦
        idsmU hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA (j + 1))
      m
    have hR : R_L = R_R := ih
    have hη : idsmAuxEta hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam
        𝒜 Bτ f yd ySol hA m = auxEtaOfResolver a b ζ u1 R_R :=
      (idsmAuxEta_def hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam
        𝒜 Bτ f yd ySol hA m).trans (congrArg (auxEtaOfResolver a b ζ u1) hR)
    have hδ : idsmResolver hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam
          𝒜 Bτ f yd ySol hA (m + 1) - R_L =
        resolverCorrection scheme ζ (auxEtaOfResolver a b ζ u1 R_R) (R_R ζ) :=
      (congrArg (· - R_L) (idsmResolver_succ hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam
        𝒜 Bτ f yd ySol hA m)).trans ((add_sub_cancel_left R_L _).trans
          (congrArg₂ (resolverCorrection scheme ζ) hη (congrArg (· ζ) hR)))
    have hlam : idsmDamping hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam
          𝒜 Bτ f yd ySol hA m =
        resolverDamping Ω scheme p pstar cLam ζ (auxEtaOfResolver a b ζ u1 R_R) (R_R ζ) :=
      (idsmDamping_eq hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam
        𝒜 Bτ f yd ySol hA m).trans
        (congrArg₂ (resolverDamping Ω scheme p pstar cLam ζ) hη (congrArg (· ζ) hR))
    have hcomb := congrArg₂
      (fun (lam : ℝ) (body : StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω) ↦
        initialResolver P D + (1 + lam)⁻¹ • body)
      hlam
      (congrArg₂ (· + ·) (congrArg (· - initialResolver P D) hR)
        (congrArg (stabilizerConjugate P hfin) hδ))
    exact (idsmStabResolver_succ hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam
      𝒜 Bτ f yd ySol hA m).trans
      (hcomb.trans (stabilizedResolverRep_succ scheme P hfin D a b p pstar cLam _ _ m).symm)

/-- Secant identity `R^{k+1} ζ̂^{k+1} = η̂^{k+1}` (`eqn15`) for Algorithm 1. -/
theorem idsm_resolver_secant (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (D : LinftySpace Ω) {a b : ℝ} (hab : a ≤ b) (p pstar : ℝ≥0∞) (cLam : ℝ)
    (𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : StrongDual ℝ (H1Space Ω)) (yd : BoundaryL2 Ω)
    (ySol : LinftySpace Ω → H1Space Ω) (hA : ∀ u, IsCoercive (𝒜 (ySol u))) (k : ℕ)
    (hpos_u : 0 <
      idsmAuxDual hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA k
        (idsmU hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA (k + 1)))
    (hpos_R : scheme = .dfp → 0 <
      idsmAuxDual hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA k
        (idsmStabResolver hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam
          𝒜 Bτ f yd ySol hA k
          (idsmAuxDual hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam
            𝒜 Bτ f yd ySol hA k))) :
    idsmResolver hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA (k + 1)
        (idsmAuxDual hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA k) =
      idsmAuxEta hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA k := by
  have hmem : idsmU hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA
      (k + 1) ∈ admissibleSet Ω a b :=
    idsm_u_succ_mem hd hΩ hfin ΓD hΓD hαd hαn scheme P D hab p pstar cLam 𝒜 Bτ f yd ySol hA k
  have hpos_eta : 0 < idsmAuxDual hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam
      𝒜 Bτ f yd ySol hA k
      (idsmAuxEta hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA k) := by
    rw [idsmAuxEta_def, auxEtaOfResolver_def]
    exact (lemma3_repaired hab hmem hpos_u _).2.2
  rw [idsmResolver_succ]
  exact resolverCorrection_secant scheme _ hpos_eta.ne' fun hs ↦ (hpos_R hs).ne'

/-- Box-projection consistency `𝒫_{[a,b]}(η̂^{k+1}) = u^{k+1}` and strict positivity
`0 < ⟨ζ̂^{k+1}, η̂^{k+1}⟩` whenever `0 < ⟨ζ̂^{k+1}, u^{k+1}⟩`. -/
theorem idsm_auxEta_pos_and_proj (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (D : LinftySpace Ω) {a b : ℝ} (hab : a ≤ b) (p pstar : ℝ≥0∞) (cLam : ℝ)
    (𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : StrongDual ℝ (H1Space Ω)) (yd : BoundaryL2 Ω)
    (ySol : LinftySpace Ω → H1Space Ω) (hA : ∀ u, IsCoercive (𝒜 (ySol u))) (k : ℕ)
    (hpos_u : 0 <
      idsmAuxDual hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA k
        (idsmU hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA (k + 1))) :
    boxProj a b
        (idsmAuxEta hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA k) =
        idsmU hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA (k + 1) ∧
      0 < idsmAuxDual hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA k
        (idsmAuxEta hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA k) := by
  have hmem := idsm_u_succ_mem hd hΩ hfin ΓD hΓD hαd hαn scheme P D hab p pstar cLam
    𝒜 Bτ f yd ySol hA k
  have hrep := lemma3_repaired hab hmem hpos_u
    (idsmStabResolver hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA k
      (idsmAuxDual hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA k))
  rw [idsmAuxEta_def, auxEtaOfResolver_def]
  exact ⟨hrep.2.1, hrep.2.2⟩

/-- Uniform spectral stability `⟨ζ, R̃^k ζ⟩ ≤ (h⁻¹ ‖D‖ + (cLam h²)⁻¹) ‖ζ‖²` for Algorithm 1. -/
theorem idsm_uniform_stability (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (D : LinftySpace Ω) {a b : ℝ} (hab : a ≤ b) {p pstar : ℝ≥0∞} [p.HolderConjugate pstar]
    {cLam : ℝ} (hcLam : 0 < cLam)
    (𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : StrongDual ℝ (H1Space Ω)) (yd : BoundaryL2 Ω)
    (ySol : LinftySpace Ω → H1Space Ω) (hA : ∀ u, IsCoercive (𝒜 (ySol u))) (k : ℕ)
    (hpos_u : ∀ j < k, 0 <
      idsmAuxDual hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA j
        (idsmU hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA (j + 1)))
    (hcoarse_dfp : scheme = .dfp →
      stabilizerConjugate P hfin (initialResolver P D) = initialResolver P D ∧
      ∀ j < k, 0 <
        idsmAuxDual hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam 𝒜 Bτ f yd ySol hA j
          (initialResolver P D
            (idsmAuxDual hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam
              𝒜 Bτ f yd ySol hA j)))
    (ζ : StrongDual ℝ (LinftySpace Ω)) :
    ζ (idsmStabResolver hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar cLam
        𝒜 Bτ f yd ySol hA k ζ) ≤
      (P.meshFloor⁻¹ * ‖D‖ + (cLam * P.meshFloor ^ 2)⁻¹) * ‖ζ‖ ^ 2 := by
  rw [idsm_stabResolver_eq]
  exact thm1_repaired_auxiliary scheme P hfin D hab hcLam _ _ k
    (fun j _ ↦ idsm_u_succ_mem hd hΩ hfin ΓD hΓD hαd hαn scheme P D hab p pstar cLam 𝒜 Bτ f yd
      ySol hA j)
    hpos_u hcoarse_dfp ζ

/-- Independence of the first step `(u¹, R̃⁰, ζ̂¹, η̂¹)` from `cLam` and exact calibration
`idsmDamping ... idsmCalibratedCLam ... 0 = 1`. -/
theorem idsm_damping_zero_calibrated (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) (scheme : UpdateScheme) (P : CoarsePartition Ω)
    (D : LinftySpace Ω) {a b : ℝ} (hab : a ≤ b) {p pstar : ℝ≥0∞} [p.HolderConjugate pstar]
    (𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : StrongDual ℝ (H1Space Ω)) (yd : BoundaryL2 Ω)
    (ySol : LinftySpace Ω → H1Space Ω) (hA : ∀ u, IsCoercive (𝒜 (ySol u)))
    (hposV : 0 < (VolMeasure Ω Set.univ).toReal)
    (hpos_u0 : 0 <
      idsmAuxDual hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar 0 𝒜 Bτ f yd ySol hA 0
        (idsmU hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar 0 𝒜 Bτ f yd ySol hA 1))
    (hpos_r0 : scheme = .dfp → 0 <
      idsmAuxDual hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar 0 𝒜 Bτ f yd ySol hA 0
        (initialResolver P D
          (idsmAuxDual hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar 0 𝒜 Bτ f yd ySol hA 0)))
    (hne0 :
      idsmAuxDual hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar 0 𝒜 Bτ f yd ySol hA 0
        (idsmAuxEta hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar 0 𝒜 Bτ f yd ySol hA 0) ≠
      idsmAuxDual hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar 0 𝒜 Bτ f yd ySol hA 0
        (initialResolver P D
          (idsmAuxDual hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar 0 𝒜 Bτ f yd ySol hA 0))) :
    let cLam :=
      idsmCalibratedCLam hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar 𝒜 Bτ f yd ySol hA
    0 < cLam ∧
      idsmDamping hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar
        cLam 𝒜 Bτ f yd ySol hA 0 = 1 := by
  intro cLam
  have hu0_eq : ∀ c : ℝ,
      idsmU hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar c 𝒜 Bτ f yd ySol hA 0 = 0 :=
    fun c ↦ idsm_u_zero hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar c 𝒜 Bτ f yd ySol hA
  have hR0_init : ∀ c : ℝ,
      idsmResolver hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar c 𝒜 Bτ f yd ySol hA 0 =
        initialResolver P D :=
    fun c ↦ idsmResolver_zero hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar c 𝒜 Bτ f yd ySol hA
  have hζ0_eq : ∀ c : ℝ,
      idsmDual hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar c 𝒜 Bτ f yd ySol hA 0 =
        idsmDual hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar 0 𝒜 Bτ f yd ySol hA 0 :=
    fun c ↦ by rw [idsmDual_def, idsmDual_def, hu0_eq c, hu0_eq 0]
  have hu1_eq : ∀ c : ℝ,
      idsmU hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar c 𝒜 Bτ f yd ySol hA 1 =
        idsmU hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar 0 𝒜 Bτ f yd ySol hA 1 :=
    fun c ↦ by rw [idsmU_succ, idsmU_succ, hR0_init c, hR0_init 0, hζ0_eq c, hζ0_eq 0]
  have hζ1_eq : ∀ c : ℝ,
      idsmAuxDual hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar c 𝒜 Bτ f yd ySol hA 0 =
        idsmAuxDual hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar 0 𝒜 Bτ f yd ySol hA 0 :=
    fun c ↦ by rw [idsmAuxDual_def, idsmAuxDual_def, hu1_eq c, hu1_eq 0]
  have hR0_eq : ∀ c : ℝ,
      idsmStabResolver hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar c 𝒜 Bτ f yd ySol hA 0 =
        initialResolver P D :=
    fun c ↦ idsmStabResolver_zero hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar c
      𝒜 Bτ f yd ySol hA
  have hη1_eq : ∀ c : ℝ,
      idsmAuxEta hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar c 𝒜 Bτ f yd ySol hA 0 =
        idsmAuxEta hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar 0 𝒜 Bτ f yd ySol hA 0 :=
    fun c ↦ by rw [idsmAuxEta_def, idsmAuxEta_def, hζ1_eq c, hu1_eq c, hR0_eq c, hR0_eq 0]
  have hp0 : p ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (ENNReal.HolderConjugate.one_le p pstar)).ne'
  have hpos_eta0 : 0 <
      idsmAuxDual hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar 0 𝒜 Bτ f yd ySol hA 0
        (idsmAuxEta hd hΩ hfin ΓD hΓD hαd hαn scheme P D a b p pstar 0 𝒜 Bτ f yd ySol hA 0) :=
    (idsm_auxEta_pos_and_proj hd hΩ hfin ΓD hΓD hαd hαn scheme P D hab p pstar 0 𝒜 Bτ f yd ySol
      hA 0 hpos_u0).2
  refine ⟨?_, ?_⟩
  · dsimp only [cLam]
    rw [idsmCalibratedCLam_def]
    exact calibrateCLam_pos hfin hposV scheme hp0 hpos_eta0 hpos_r0 hne0
  · rw [idsmDamping_eq, hζ1_eq cLam, hη1_eq cLam, hR0_eq cLam]
    exact resolverDamping_calibrateCLam_eq_one hfin hposV scheme hp0 hpos_eta0 hpos_r0 hne0

end Papers.arxiv_2511_08171
