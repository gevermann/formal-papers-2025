module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lane P. Hughston, Levent A. Mengütürk,
   "Martingale Projections and Quantum Decoherence", arXiv:2509.19491 (v1),
   https://arxiv.org/abs/2509.19491. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_19491.PathSpace
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Condexp
public import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-!
# Martingale Projections on Polish Path Spaces

This module formalizes Section 3 of Hughston and Mengütürk (`arXiv:2509.19491v1`): generated
window $\sigma$-algebras $\mathcal{G}^{\boldsymbol{X}}_{\mathbb{T}_{[r,t]}}$, window filtrations
$\mathcal{G}_{\mathbb{T}_{[r,t]}} \subseteq \mathcal{F}$, regular conditional laws on the Polish
product space $\mathbb{M} \times \mathbb{T}_{[r,t]}$, boundedness-preserving path transformations
$\mathbb{B}_{\nu,\mathcal{G}}$, supermartingale / submartingale / martingale projections
($\mathbb{H}^{(-)}_{\nu,\mathcal{G}}$, $\mathbb{H}^{(+)}_{\nu,\mathcal{G}}$,
$\mathbb{H}_{\nu,\mathcal{G}}$), the intersection identity
$\mathbb{H}_{\nu,\mathcal{G}} = \mathbb{H}^{(-)}_{\nu,\mathcal{G}} \cap
\mathbb{H}^{(+)}_{\nu,\mathcal{G}}$, equivalence with classical $(\nu, \mathcal{G})$-martingales,
and Example 3.5.

## Main declarations

- `windowSigmaAlgebra`, `windowSigmaAlgebra_le_of_measurable`, `windowSigmaAlgebra_mono`:
  natural $\sigma$-algebra $\mathcal{G}^{\boldsymbol{X}}_{\mathbb{T}_{[r,t]}} =
  \sigma(\{X_s : s \in \mathbb{T}_{[r,t]}\})$ and monotonicity in the right endpoint (Eq. (13)).
- `WindowFiltration`, `naturalWindowFiltration`: family of sub-$\sigma$-algebras
  $\mathcal{G}_{\mathbb{T}_{[r,t]}} \subseteq \mathcal{F}$ monotone in $t$.
- `regularCondLaw_exists`: Remark 3.1 existence of a regular
  conditional law Markov kernel for any $(\mathbb{M} \times \mathbb{T}_{[r,t]})$-valued random
  variable when $\mathbb{M}$ is Polish and $\mathbb{T}$ is compact.
- `IsBoundednessPreserving`, `boundednessPreservingSet`: Definition 3.2
  ($\mathbb{B}_{\nu,\mathcal{G}}$).
- `IsSupermartingaleProjection`, `IsSubmartingaleProjection`, `IsMartingaleProjection`,
  `supermartingaleProjectionSet`, `submartingaleProjectionSet`, `martingaleProjectionSet`,
  `martingaleProjectionSet_eq_inter`: Definitions 3.3–3.4 and Equation (17).
- `IsWindowSupermartingale`, `IsWindowSubmartingale`, `IsWindowMartingale`,
  `canonicalStateProjection_isBoundednessPreserving`, `windowMartingale_iff_condExp`,
  `windowMartingale_iff_canonicalProjection`: Equations (18)–(19) equivalence with classical
  $(\nu, \mathcal{G})$-martingales.
- `infProjection`, `supProjection`, `endpointProjection`,
  `infProjection_isBoundednessPreserving`, `supProjection_isBoundednessPreserving`,
  `endpointProjection_isBoundednessPreserving`,
  `infProjection_isSupermartingaleProjection`, `supProjection_isSubmartingaleProjection`,
  `endpointProjection_isMartingaleProjection`,
  `endpointProjection_martingaleProjection_witness`: Example 3.5 (Equations (20)–(22)) and its
  non-vacuity witness.

## Source correspondence

- `Martingale_Projections_arxiv_revised_3_Feb_2026.tex`, Section 3:
  - Equation (13): `windowSigmaAlgebra`, `windowSigmaAlgebra_le_of_measurable`,
    `windowSigmaAlgebra_mono`.
  - Remark 3.1: `regularCondLaw_exists`.
  - Definition 3.2 (Equation (14)): `IsBoundednessPreserving`, `boundednessPreservingSet`.
  - Definition 3.3 (`\label{martingaletransformationdefinitionmain}`, Equations (15)–(16)):
    `IsSupermartingaleProjection`, `IsSubmartingaleProjection`, `IsMartingaleProjection`.
  - Definition 3.4 & Equation (17): `supermartingaleProjectionSet`,
    `submartingaleProjectionSet`, `martingaleProjectionSet`, `martingaleProjectionSet_eq_inter`.
  - Equations (18)–(19): `IsWindowMartingale`, `windowMartingale_iff_condExp`,
    `windowMartingale_iff_canonicalProjection`.
  - Example 3.5 (Equations (20)–(22)): `infProjection_isSupermartingaleProjection`,
    `supProjection_isSubmartingaleProjection`, `endpointProjection_isMartingaleProjection`,
    `endpointProjection_martingaleProjection_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace Papers.arxiv_2509_19491

/-! ### Window $\sigma$-Algebras and Filtrations -/

section WindowFiltrations

/-- The natural $\sigma$-algebra $\mathcal{G}^{\boldsymbol{X}}_{\mathbb{T}_{[r,t]}} =
\sigma(\{X_s : s \in \mathbb{T}_{[r,t]}\})$ generated by a process $X$ on the closed sub-window
$\mathbb{T}_{[r,t]}$. -/
abbrev windowSigmaAlgebra {Ω M : Type*} [MeasurableSpace M] {T : Set ℝ}
    (X : T → Ω → M) (r t : T) : MeasurableSpace Ω :=
  ⨆ s : TimeWindow T r t, MeasurableSpace.comap (X s.toHorizon) inferInstance

/-- If every $X_s$ for $s \in \mathbb{T}_{[r,t]}$ is $\mathcal{G}$-measurable, then
$\mathcal{G}^{\boldsymbol{X}}_{\mathbb{T}_{[r,t]}} \subseteq \mathcal{G}$. -/
theorem windowSigmaAlgebra_le_of_measurable {Ω M : Type*} {mG : MeasurableSpace Ω}
    [MeasurableSpace M] {T : Set ℝ} (X : T → Ω → M) (r t : T)
    (hX : ∀ s : TimeWindow T r t, Measurable[mG] (X s.toHorizon)) :
    windowSigmaAlgebra X r t ≤ mG := by
  refine iSup_le fun s ↦ ?_
  intro A hA
  rcases hA with ⟨B, hB, rfl⟩
  exact hX s hB

/-- Each coordinate $X_s$ for $s \in \mathbb{T}_{[r,t]}$ is measurable with respect to
$\mathcal{G}^{\boldsymbol{X}}_{\mathbb{T}_{[r,t]}}$. -/
theorem measurable_windowSigmaAlgebra {Ω M : Type*} [MeasurableSpace M] {T : Set ℝ}
    (X : T → Ω → M) (r t : T) (s : TimeWindow T r t) :
    Measurable[windowSigmaAlgebra X r t] (X s.toHorizon) := by
  intro A hA
  exact le_iSup (fun u : TimeWindow T r t ↦ MeasurableSpace.comap (X u.toHorizon) inferInstance)
    s (X s.toHorizon ⁻¹' A) (MeasurableSpace.measurableSet_comap.mpr ⟨A, hA, rfl⟩)

/-- Equation (13): monotonicity of generated window $\sigma$-algebras in the right endpoint:
$\mathcal{G}^{\boldsymbol{X}}_{\mathbb{T}_{[r,s]}} \subseteq
\mathcal{G}^{\boldsymbol{X}}_{\mathbb{T}_{[r,t]}}$ for $r \le s \le t$. -/
theorem windowSigmaAlgebra_mono {Ω M : Type*} [MeasurableSpace M] {T : Set ℝ}
    (X : T → Ω → M) {r s t : T} (hst : s ≤ t) :
    windowSigmaAlgebra X r s ≤ windowSigmaAlgebra X r t := by
  refine iSup_le fun u ↦ ?_
  exact le_iSup (fun v : TimeWindow T r t ↦ MeasurableSpace.comap (X v.toHorizon) inferInstance)
    (u.castLe hst)

/-- A family of sub-$\sigma$-algebras
$\{\mathcal{G}_{\mathbb{T}_{[r,t]}}\}_{r \le t \in \mathbb{T}}$ bounded above by the ambient
$\sigma$-algebra $\mathcal{F}$ and monotone in the right endpoint (Equation (13)). -/
structure WindowFiltration (Ω : Type*) [m₀ : MeasurableSpace Ω] (T : Set ℝ) : Type _ where
  /-- Sub-$\sigma$-algebra $\mathcal{G}_{\mathbb{T}_{[r,t]}}$ for $r \le t$ in $\mathbb{T}$. -/
  sigma : (r t : T) → r ≤ t → MeasurableSpace Ω
  /-- Ambient measurability $\mathcal{G}_{\mathbb{T}_{[r,t]}} \subseteq \mathcal{F}$. -/
  le_ambient : ∀ {r t : T} (hrt : r ≤ t), sigma r t hrt ≤ m₀
  /-- Monotonicity $\mathcal{G}_{\mathbb{T}_{[r,s]}} \subseteq \mathcal{G}_{\mathbb{T}_{[r,t]}}$
  for $r \le s \le t$. -/
  mono : ∀ {r s t : T} (hrs : r ≤ s) (hst : s ≤ t),
    sigma r s hrs ≤ sigma r t (hrs.trans hst)

/-- The canonical natural window filtration $\mathcal{G}^{\boldsymbol{X}}_{\mathbb{T}_{[r,t]}}$
generated by an $\mathcal{F}$-measurable stochastic process $X$. -/
def naturalWindowFiltration {Ω M : Type*} [m₀ : MeasurableSpace Ω] [MeasurableSpace M]
    {T : Set ℝ} (X : T → Ω → M) (hX : ∀ t : T, Measurable (X t)) :
    WindowFiltration Ω T where
  sigma r t _ := windowSigmaAlgebra X r t
  le_ambient _ := windowSigmaAlgebra_le_of_measurable X _ _ fun s ↦ hX s.toHorizon
  mono _ hst := windowSigmaAlgebra_mono X hst

/-- Remark 3.1: when $\mathbb{M}$ is a Polish space and
$\mathbb{T} \subset \mathbb{R}$ is compact, for any $r \le t$ in $\mathbb{T}$ with
$\mathbb{M}$ nonempty, any measurable $(\mathbb{M} \times \mathbb{T}_{[r,t]})$-valued random
variable $Z$ admits a regular conditional distribution Markov kernel given any measurable
conditioning variable $Y$. -/
theorem regularCondDistrib_exists {Ω β M : Type*} [m₀ : MeasurableSpace Ω]
    [MeasurableSpace β] {ν : Measure[m₀] Ω} [IsProbabilityMeasure ν]
    [TopologicalSpace M] [PolishSpace M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    {T : Set ℝ} (hT : IsCompact T) {r t : T} (hrt : r ≤ t)
    (Y : Ω → β) (hY : Measurable Y)
    (Z : Ω → StateTimeProduct M T r t) (hZ : Measurable Z) :
    ∃ κ : Kernel β (StateTimeProduct M T r t),
      IsMarkovKernel κ ∧
      ∀ {B : Set (StateTimeProduct M T r t)}, MeasurableSet B →
        (fun ω ↦ (κ (Y ω)).real B) =ᵐ[ν] ν⟦Z ⁻¹' B | MeasurableSpace.comap Y inferInstance⟧ := by
  have : PolishSpace (StateTimeProduct M T r t) := polishSpace_stateTimeProduct hT r t
  have : StandardBorelSpace (StateTimeProduct M T r t) := inferInstance
  have : Nonempty (StateTimeProduct M T r t) :=
    ⟨⟨Classical.arbitrary M, TimeWindow.leftEndpoint hrt⟩⟩
  refine ⟨condDistrib Z Y ν, inferInstance, fun {B} hB ↦ ?_⟩
  exact condDistrib_ae_eq_condExp hY hZ hB

/-- Remark 3.1 on a standard Borel probability space:
a regular conditional law Markov kernel exists given any sub-$\sigma$-algebra
$\mathcal{G} \subseteq \mathcal{F}$. -/
theorem regularCondLaw_exists {Ω M : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {ν : Measure[m₀] Ω} [IsProbabilityMeasure ν]
    [TopologicalSpace M] [PolishSpace M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    {T : Set ℝ} (hT : IsCompact T) {r t : T} (hrt : r ≤ t)
    (mG : MeasurableSpace Ω) (hmG : mG ≤ m₀)
    (Z : Ω → StateTimeProduct M T r t) (hZ : Measurable[m₀] Z) :
    ∃ κ : Kernel[mG, inferInstance] Ω (StateTimeProduct M T r t),
      IsMarkovKernel κ ∧
      ∀ {B : Set (StateTimeProduct M T r t)}, MeasurableSet B →
        (fun ω ↦ (κ ω).real B) =ᵐ[ν] ν⟦Z ⁻¹' B | mG⟧ := by
  have : PolishSpace (StateTimeProduct M T r t) := polishSpace_stateTimeProduct hT r t
  have : StandardBorelSpace (StateTimeProduct M T r t) := inferInstance
  have : Nonempty (StateTimeProduct M T r t) :=
    ⟨⟨Classical.arbitrary M, TimeWindow.leftEndpoint hrt⟩⟩
  refine ⟨Kernel.deterministic Z hZ ∘ₖ condExpKernel (mΩ := m₀) ν mG,
    inferInstance, fun {B} hB ↦ ?_⟩
  have hmap : ∀ ω, ((Kernel.deterministic Z hZ ∘ₖ condExpKernel (mΩ := m₀) ν mG) ω).real B =
      (condExpKernel (mΩ := m₀) ν mG ω).real (Z ⁻¹' B) := by
    intro ω
    rw [Measure.real, Measure.real, Kernel.comp_apply' _ _ _ hB]
    have hlint : ∫⁻ a, (Kernel.deterministic Z hZ a) B ∂condExpKernel (mΩ := m₀) ν mG ω =
        condExpKernel (mΩ := m₀) ν mG ω (Z ⁻¹' B) := by
      simp_rw [Kernel.deterministic_apply' hZ _ hB, ← indicator_comp_right]
      change ∫⁻ a, (Z ⁻¹' B).indicator (fun _ ↦ 1) a ∂condExpKernel (mΩ := m₀) ν mG ω = _
      rw [lintegral_indicator_const (hZ hB) 1, one_mul]
    rw [hlint]
  simp_rw [hmap]
  exact condExpKernel_ae_eq_condExp (mΩ := m₀) hmG (hZ hB)

end WindowFiltrations

/-! ### Boundedness Preservation and Super/Sub/Martingale Projections -/

section MartingaleProjections

/-- Definition 3.2 (Equation (14)): a random path transformation
$\boldsymbol{\Gamma}^{(p,r)\mapsto(s,t)}$ is boundedness preserving with respect to
$\mathcal{G}_{\mathbb{T}_{[p,r]}}$ under $\nu$ on normed state space $\mathbb{M}$ if for every
uniformly bounded family of measurable input paths on $\mathbb{T}_{[p,r]}$, the conditional
expectation of the transformed path on $\mathbb{T}_{[s,t]}$ is integrable and uniformly bounded
$\nu$-almost surely. -/
def IsBoundednessPreserving {Ω M : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M]
    (ν : Measure[m₀] Ω) {T : Set ℝ} (G : WindowFiltration Ω T)
    (Γ : RandomPathTransformation Ω M T) {p r s t : T} (hpr : p ≤ r) (hst : s ≤ t) : Prop :=
  IsRandomPathTransformationBetween Γ p r s t ∧
  ∀ (X : T → Ω → M) (C : ℝ),
    (∀ u : TimeWindow T p r, Measurable (X u.toHorizon)) →
    (∀ (u : TimeWindow T p r) (ω : Ω), ‖X u.toHorizon ω‖ ≤ C) →
    ∃ C' : ℝ, ∀ (v : TimeWindow T s t),
      let Y : Ω → M := fun ω ↦ by
        classical
        exact if h : (Γ ω (restrictPath (fun a ↦ X a ω) hpr)).window = ⟨s, t, hst⟩
          then (h ▸ (Γ ω (restrictPath (fun a ↦ X a ω) hpr)).path) v
          else 0
      Integrable Y ν ∧ ∀ᵐ ω ∂ν, ‖ν[Y | G.sigma p r hpr] ω‖ ≤ C'

private lemma evalAtEnd_eq_dite {M : Type*} {T : Set ℝ} (lam : LambdaPath M T)
    {t : T} (h : lam.window = ⟨t, t, le_rfl⟩) :
    (h ▸ lam.path) (TimeWindow.rightEndpoint le_rfl) = evalAtEnd lam := by
  rcases lam with ⟨w, p⟩
  dsimp only at h ⊢
  subst h
  rfl

/-- A boundedness-preserving projection transformation yields an integrable projected random
variable on any uniformly bounded measurable process on $\mathbb{T}_{[p,r]}$
(Definition 3.2). -/
theorem IsBoundednessPreserving.integrable_evalProjection {Ω M : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M]
    {ν : Measure[m₀] Ω} {T : Set ℝ} {G : WindowFiltration Ω T}
    {Γ : RandomPathTransformation Ω M T} {p r t : T} {hpr : p ≤ r}
    (hBdd : IsBoundednessPreserving ν G Γ (s := t) (t := t) hpr le_rfl)
    {X : T → Ω → M} {C : ℝ}
    (hX_meas : ∀ u : TimeWindow T p r, Measurable (X u.toHorizon))
    (hX : ∀ (u : TimeWindow T p r) (ω : Ω), ‖X u.toHorizon ω‖ ≤ C) :
    Integrable (evalProjection Γ X hpr) ν := by
  obtain ⟨hbetween, hbound⟩ := hBdd
  obtain ⟨_, hv⟩ := hbound X C hX_meas hX
  have hint := (hv (TimeWindow.rightEndpoint le_rfl)).1
  have heq : (fun ω ↦ by
      classical
      exact if h : (Γ ω (restrictPath (fun a ↦ X a ω) hpr)).window = ⟨t, t, le_rfl⟩
        then (h ▸ (Γ ω (restrictPath (fun a ↦ X a ω) hpr)).path)
          (TimeWindow.rightEndpoint le_rfl)
        else 0) = evalProjection Γ X hpr := by
    funext ω
    have hw := (hbetween.isPathTransformationBetween ω).window_eq
      (rfl : (restrictPath (fun a ↦ X a ω) hpr).window = ⟨p, r, hpr⟩)
    dsimp only
    split_ifs with h
    · exact evalAtEnd_eq_dite _ h
    · exact absurd hw h
  rwa [heq] at hint

/-- The class $\mathbb{B}_{\nu,\mathcal{G}}(\boldsymbol{\Lambda}(\mathbb{M}, \mathbb{T}))$ of
boundedness-preserving path transformations from $\mathbb{T}_{[p,r]}$ to $\mathbb{T}_{[s,t]}$
(Definition 3.2). -/
def boundednessPreservingSet {Ω M : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M]
    (ν : Measure[m₀] Ω) {T : Set ℝ} (G : WindowFiltration Ω T)
    {p r s t : T} (hpr : p ≤ r) (hst : s ≤ t) : Set (RandomPathTransformation Ω M T) :=
  {Γ | IsBoundednessPreserving ν G Γ hpr hst}

/-- Definition 3.3 (`\label{martingaletransformationdefinitionmain}`, Equation (15)):
for $p \le r \le t$ in $\mathbb{T}$, a boundedness-preserving projection path transformation
$\boldsymbol{\Gamma}^{(p,r)\mapsto(t)} \in \mathbb{B}_{\nu,\mathcal{G}}$ is a
**supermartingale projection** of process $X$ with respect to $\mathcal{G}_{\mathbb{T}_{[p,r]}}$
under $\nu$ if its output is integrable and
$$\mathbb{E}^\nu[\boldsymbol{\Gamma}^{(p,r)\mapsto(t)}(\boldsymbol{X}_{\mathbb{T}_{[p,r]}})
\mid \mathcal{G}_{\mathbb{T}_{[p,r]}}] \preceq X_r \quad \nu\text{-a.s.}$$ -/
def IsSupermartingaleProjection {Ω M : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M]
    [PartialOrder M]
    (ν : Measure[m₀] Ω) {T : Set ℝ} (G : WindowFiltration Ω T)
    (Γ : RandomPathTransformation Ω M T) (X : T → Ω → M)
    {p r : T} (hpr : p ≤ r) (t : T) : Prop :=
  r ≤ t ∧
  IsBoundednessPreserving ν G Γ (s := t) (t := t) hpr le_rfl ∧
  Integrable (evalProjection Γ X hpr) ν ∧
  ∀ᵐ ω ∂ν, ν[evalProjection Γ X hpr | G.sigma p r hpr] ω ≤ X r ω

theorem IsSupermartingaleProjection.le_right {Ω M : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M]
    [PartialOrder M]
    {ν : Measure[m₀] Ω} {T : Set ℝ} {G : WindowFiltration Ω T}
    {Γ : RandomPathTransformation Ω M T} {X : T → Ω → M} {p r : T} {hpr : p ≤ r} {t : T}
    (h : IsSupermartingaleProjection ν G Γ X hpr t) : r ≤ t :=
  h.1

theorem IsSupermartingaleProjection.isBoundednessPreserving {Ω M : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M]
    [PartialOrder M]
    {ν : Measure[m₀] Ω} {T : Set ℝ} {G : WindowFiltration Ω T}
    {Γ : RandomPathTransformation Ω M T} {X : T → Ω → M} {p r : T} {hpr : p ≤ r} {t : T}
    (h : IsSupermartingaleProjection ν G Γ X hpr t) :
    IsBoundednessPreserving ν G Γ (s := t) (t := t) hpr le_rfl :=
  h.2.1

theorem IsSupermartingaleProjection.isProjection {Ω M : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M]
    [PartialOrder M]
    {ν : Measure[m₀] Ω} {T : Set ℝ} {G : WindowFiltration Ω T}
    {Γ : RandomPathTransformation Ω M T} {X : T → Ω → M} {p r : T} {hpr : p ≤ r} {t : T}
    (h : IsSupermartingaleProjection ν G Γ X hpr t) :
    IsProjectionTransformation Γ p r t :=
  h.2.1.1

theorem IsSupermartingaleProjection.integrable {Ω M : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M]
    [PartialOrder M]
    {ν : Measure[m₀] Ω} {T : Set ℝ} {G : WindowFiltration Ω T}
    {Γ : RandomPathTransformation Ω M T} {X : T → Ω → M} {p r : T} {hpr : p ≤ r} {t : T}
    (h : IsSupermartingaleProjection ν G Γ X hpr t) :
    Integrable (evalProjection Γ X hpr) ν :=
  h.2.2.1

theorem IsSupermartingaleProjection.condExp_le {Ω M : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M]
    [PartialOrder M]
    {ν : Measure[m₀] Ω} {T : Set ℝ} {G : WindowFiltration Ω T}
    {Γ : RandomPathTransformation Ω M T} {X : T → Ω → M} {p r : T} {hpr : p ≤ r} {t : T}
    (h : IsSupermartingaleProjection ν G Γ X hpr t) :
    ∀ᵐ ω ∂ν, ν[evalProjection Γ X hpr | G.sigma p r hpr] ω ≤ X r ω :=
  h.2.2.2

/-- Definition 3.3 (`\label{martingaletransformationdefinitionmain}`, Equation (16)):
for $p \le r \le t$ in $\mathbb{T}$, a boundedness-preserving projection path transformation
$\boldsymbol{\Gamma}^{(p,r)\mapsto(t)} \in \mathbb{B}_{\nu,\mathcal{G}}$ is a
**submartingale projection** of process $X$ with respect to $\mathcal{G}_{\mathbb{T}_{[p,r]}}$
under $\nu$ if its output is integrable and
$$X_r \preceq
\mathbb{E}^\nu[\boldsymbol{\Gamma}^{(p,r)\mapsto(t)}(\boldsymbol{X}_{\mathbb{T}_{[p,r]}})
\mid \mathcal{G}_{\mathbb{T}_{[p,r]}}] \quad \nu\text{-a.s.}$$ -/
def IsSubmartingaleProjection {Ω M : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M]
    [PartialOrder M]
    (ν : Measure[m₀] Ω) {T : Set ℝ} (G : WindowFiltration Ω T)
    (Γ : RandomPathTransformation Ω M T) (X : T → Ω → M)
    {p r : T} (hpr : p ≤ r) (t : T) : Prop :=
  r ≤ t ∧
  IsBoundednessPreserving ν G Γ (s := t) (t := t) hpr le_rfl ∧
  Integrable (evalProjection Γ X hpr) ν ∧
  ∀ᵐ ω ∂ν, X r ω ≤ ν[evalProjection Γ X hpr | G.sigma p r hpr] ω

theorem IsSubmartingaleProjection.le_right {Ω M : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M]
    [PartialOrder M]
    {ν : Measure[m₀] Ω} {T : Set ℝ} {G : WindowFiltration Ω T}
    {Γ : RandomPathTransformation Ω M T} {X : T → Ω → M} {p r : T} {hpr : p ≤ r} {t : T}
    (h : IsSubmartingaleProjection ν G Γ X hpr t) : r ≤ t :=
  h.1

theorem IsSubmartingaleProjection.isBoundednessPreserving {Ω M : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M]
    [PartialOrder M]
    {ν : Measure[m₀] Ω} {T : Set ℝ} {G : WindowFiltration Ω T}
    {Γ : RandomPathTransformation Ω M T} {X : T → Ω → M} {p r : T} {hpr : p ≤ r} {t : T}
    (h : IsSubmartingaleProjection ν G Γ X hpr t) :
    IsBoundednessPreserving ν G Γ (s := t) (t := t) hpr le_rfl :=
  h.2.1

theorem IsSubmartingaleProjection.isProjection {Ω M : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M]
    [PartialOrder M]
    {ν : Measure[m₀] Ω} {T : Set ℝ} {G : WindowFiltration Ω T}
    {Γ : RandomPathTransformation Ω M T} {X : T → Ω → M} {p r : T} {hpr : p ≤ r} {t : T}
    (h : IsSubmartingaleProjection ν G Γ X hpr t) :
    IsProjectionTransformation Γ p r t :=
  h.2.1.1

theorem IsSubmartingaleProjection.integrable {Ω M : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M]
    [PartialOrder M]
    {ν : Measure[m₀] Ω} {T : Set ℝ} {G : WindowFiltration Ω T}
    {Γ : RandomPathTransformation Ω M T} {X : T → Ω → M} {p r : T} {hpr : p ≤ r} {t : T}
    (h : IsSubmartingaleProjection ν G Γ X hpr t) :
    Integrable (evalProjection Γ X hpr) ν :=
  h.2.2.1

theorem IsSubmartingaleProjection.le_condExp {Ω M : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M]
    [PartialOrder M]
    {ν : Measure[m₀] Ω} {T : Set ℝ} {G : WindowFiltration Ω T}
    {Γ : RandomPathTransformation Ω M T} {X : T → Ω → M} {p r : T} {hpr : p ≤ r} {t : T}
    (h : IsSubmartingaleProjection ν G Γ X hpr t) :
    ∀ᵐ ω ∂ν, X r ω ≤ ν[evalProjection Γ X hpr | G.sigma p r hpr] ω :=
  h.2.2.2

/-- Definition 3.3 (`\label{martingaletransformationdefinitionmain}`, Equation (17)):
for $p \le r \le t$ in $\mathbb{T}$, a boundedness-preserving projection path transformation
$\boldsymbol{\Gamma}^{(p,r)\mapsto(t)} \in \mathbb{B}_{\nu,\mathcal{G}}$ is a
**martingale projection** of process $X$ with respect to $\mathcal{G}_{\mathbb{T}_{[p,r]}}$
under $\nu$ if its output is integrable and
$$\mathbb{E}^\nu[\boldsymbol{\Gamma}^{(p,r)\mapsto(t)}(\boldsymbol{X}_{\mathbb{T}_{[p,r]}})
\mid \mathcal{G}_{\mathbb{T}_{[p,r]}}] = X_r \quad \nu\text{-a.s.}$$
Note that this definition applies even when $\mathbb{M}$ does not carry a partial order
(Remark 3.4). -/
def IsMartingaleProjection {Ω M : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M]
    (ν : Measure[m₀] Ω) {T : Set ℝ} (G : WindowFiltration Ω T)
    (Γ : RandomPathTransformation Ω M T) (X : T → Ω → M)
    {p r : T} (hpr : p ≤ r) (t : T) : Prop :=
  r ≤ t ∧
  IsBoundednessPreserving ν G Γ (s := t) (t := t) hpr le_rfl ∧
  Integrable (evalProjection Γ X hpr) ν ∧
  ∀ᵐ ω ∂ν, ν[evalProjection Γ X hpr | G.sigma p r hpr] ω = X r ω

theorem IsMartingaleProjection.le_right {Ω M : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M]
    {ν : Measure[m₀] Ω} {T : Set ℝ} {G : WindowFiltration Ω T}
    {Γ : RandomPathTransformation Ω M T} {X : T → Ω → M} {p r : T} {hpr : p ≤ r} {t : T}
    (h : IsMartingaleProjection ν G Γ X hpr t) : r ≤ t :=
  h.1

theorem IsMartingaleProjection.isBoundednessPreserving {Ω M : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M]
    {ν : Measure[m₀] Ω} {T : Set ℝ} {G : WindowFiltration Ω T}
    {Γ : RandomPathTransformation Ω M T} {X : T → Ω → M} {p r : T} {hpr : p ≤ r} {t : T}
    (h : IsMartingaleProjection ν G Γ X hpr t) :
    IsBoundednessPreserving ν G Γ (s := t) (t := t) hpr le_rfl :=
  h.2.1

theorem IsMartingaleProjection.isProjection {Ω M : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M]
    {ν : Measure[m₀] Ω} {T : Set ℝ} {G : WindowFiltration Ω T}
    {Γ : RandomPathTransformation Ω M T} {X : T → Ω → M} {p r : T} {hpr : p ≤ r} {t : T}
    (h : IsMartingaleProjection ν G Γ X hpr t) :
    IsProjectionTransformation Γ p r t :=
  h.2.1.1

theorem IsMartingaleProjection.integrable {Ω M : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M]
    {ν : Measure[m₀] Ω} {T : Set ℝ} {G : WindowFiltration Ω T}
    {Γ : RandomPathTransformation Ω M T} {X : T → Ω → M} {p r : T} {hpr : p ≤ r} {t : T}
    (h : IsMartingaleProjection ν G Γ X hpr t) :
    Integrable (evalProjection Γ X hpr) ν :=
  h.2.2.1

theorem IsMartingaleProjection.condExp_eq {Ω M : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M]
    {ν : Measure[m₀] Ω} {T : Set ℝ} {G : WindowFiltration Ω T}
    {Γ : RandomPathTransformation Ω M T} {X : T → Ω → M} {p r : T} {hpr : p ≤ r} {t : T}
    (h : IsMartingaleProjection ν G Γ X hpr t) :
    ∀ᵐ ω ∂ν, ν[evalProjection Γ X hpr | G.sigma p r hpr] ω = X r ω :=
  h.2.2.2

/-- Definition 3.4 (1): the set $\mathbb{H}^{(-)}_{\nu,\mathcal{G}}$ of all supermartingale
projections of $X$ from $\mathbb{T}_{[p,r]}$ to $\{t\}$. -/
def supermartingaleProjectionSet {Ω M : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M]
    [PartialOrder M]
    (ν : Measure[m₀] Ω) {T : Set ℝ} (G : WindowFiltration Ω T)
    (X : T → Ω → M) {p r : T} (hpr : p ≤ r) (t : T) :
    Set (RandomPathTransformation Ω M T) :=
  {Γ | IsSupermartingaleProjection ν G Γ X hpr t}

@[simp]
theorem mem_supermartingaleProjectionSet_iff {Ω M : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M]
    [PartialOrder M]
    {ν : Measure[m₀] Ω} {T : Set ℝ} {G : WindowFiltration Ω T}
    {Γ : RandomPathTransformation Ω M T} {X : T → Ω → M} {p r : T} {hpr : p ≤ r} {t : T} :
    Γ ∈ supermartingaleProjectionSet ν G X hpr t ↔ IsSupermartingaleProjection ν G Γ X hpr t :=
  Iff.rfl

/-- Definition 3.4 (2): the set $\mathbb{H}^{(+)}_{\nu,\mathcal{G}}$ of all submartingale
projections of $X$ from $\mathbb{T}_{[p,r]}$ to $\{t\}$. -/
def submartingaleProjectionSet {Ω M : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M]
    [PartialOrder M]
    (ν : Measure[m₀] Ω) {T : Set ℝ} (G : WindowFiltration Ω T)
    (X : T → Ω → M) {p r : T} (hpr : p ≤ r) (t : T) :
    Set (RandomPathTransformation Ω M T) :=
  {Γ | IsSubmartingaleProjection ν G Γ X hpr t}

@[simp]
theorem mem_submartingaleProjectionSet_iff {Ω M : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M]
    [PartialOrder M]
    {ν : Measure[m₀] Ω} {T : Set ℝ} {G : WindowFiltration Ω T}
    {Γ : RandomPathTransformation Ω M T} {X : T → Ω → M} {p r : T} {hpr : p ≤ r} {t : T} :
    Γ ∈ submartingaleProjectionSet ν G X hpr t ↔ IsSubmartingaleProjection ν G Γ X hpr t :=
  Iff.rfl

/-- Definition 3.4 (3): the set $\mathbb{H}_{\nu,\mathcal{G}}$ of all martingale projections of
$X$ from $\mathbb{T}_{[p,r]}$ to $\{t\}$. -/
def martingaleProjectionSet {Ω M : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M]
    (ν : Measure[m₀] Ω) {T : Set ℝ} (G : WindowFiltration Ω T)
    (X : T → Ω → M) {p r : T} (hpr : p ≤ r) (t : T) :
    Set (RandomPathTransformation Ω M T) :=
  {Γ | IsMartingaleProjection ν G Γ X hpr t}

@[simp]
theorem mem_martingaleProjectionSet_iff {Ω M : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M]
    {ν : Measure[m₀] Ω} {T : Set ℝ} {G : WindowFiltration Ω T}
    {Γ : RandomPathTransformation Ω M T} {X : T → Ω → M} {p r : T} {hpr : p ≤ r} {t : T} :
    Γ ∈ martingaleProjectionSet ν G X hpr t ↔ IsMartingaleProjection ν G Γ X hpr t :=
  Iff.rfl

/-- Equation (17): when $\mathbb{M}$ is equipped with a partial order $\preceq$, the set of
martingale projections equals the intersection of supermartingale and submartingale projections:
$$\mathbb{H}_{\nu,\mathcal{G}}(\boldsymbol{\Lambda}(\mathbb{M}, \mathbb{T})) =
\mathbb{H}^{(-)}_{\nu,\mathcal{G}}(\boldsymbol{\Lambda}(\mathbb{M}, \mathbb{T})) \cap
\mathbb{H}^{(+)}_{\nu,\mathcal{G}}(\boldsymbol{\Lambda}(\mathbb{M}, \mathbb{T})).$$ -/
theorem martingaleProjectionSet_eq_inter {Ω M : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M]
    [PartialOrder M]
    (ν : Measure[m₀] Ω) {T : Set ℝ} (G : WindowFiltration Ω T)
    (X : T → Ω → M) {p r : T} (hpr : p ≤ r) (t : T) :
    martingaleProjectionSet ν G X hpr t =
      supermartingaleProjectionSet ν G X hpr t ∩ submartingaleProjectionSet ν G X hpr t := by
  ext Γ
  simp only [martingaleProjectionSet, supermartingaleProjectionSet, submartingaleProjectionSet,
    IsMartingaleProjection, IsSupermartingaleProjection, IsSubmartingaleProjection,
    mem_ofPred_eq, mem_inter_iff]
  constructor
  · rintro ⟨hrt, hbdd, hint, heq⟩
    exact ⟨⟨hrt, hbdd, hint, heq.mono fun _ h ↦ le_of_eq h⟩,
      ⟨hrt, hbdd, hint, heq.mono fun _ h ↦ ge_of_eq h⟩⟩
  · rintro ⟨⟨hrt, hbdd, hint, hle⟩, ⟨_, _, _, hge⟩⟩
    refine ⟨hrt, hbdd, hint, ?_⟩
    filter_upwards [hle, hge] with ω h1 h2
    exact le_antisymm h1 h2

end MartingaleProjections

/-! ### Classical $(\nu, \mathcal{G})$-Martingales and Example 3.5 -/

section ClassicalMartingalesAndExamples

/-- Classical $(\nu, \mathcal{G})$-supermartingale on $\mathbb{T}$ with initial time
$t_0 \in \mathbb{T}$ (Equations (18)–(19) with $\preceq$). -/
def IsWindowSupermartingale {Ω M : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [PartialOrder M]
    (ν : Measure[m₀] Ω) {T : Set ℝ} (G : WindowFiltration Ω T) (t₀ : T)
    (X : T → Ω → M) : Prop :=
  (∀ t : T, Integrable (X t) ν) ∧
  (∀ {s t : T} (ht₀s : t₀ ≤ s) (_ : s ≤ t),
    ∀ᵐ ω ∂ν, ν[X t | G.sigma t₀ s ht₀s] ω ≤ X s ω)

/-- Classical $(\nu, \mathcal{G})$-submartingale on $\mathbb{T}$ with initial time
$t_0 \in \mathbb{T}$ (Equations (18)–(19) with $\succeq$). -/
def IsWindowSubmartingale {Ω M : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [PartialOrder M]
    (ν : Measure[m₀] Ω) {T : Set ℝ} (G : WindowFiltration Ω T) (t₀ : T)
    (X : T → Ω → M) : Prop :=
  (∀ t : T, Integrable (X t) ν) ∧
  (∀ {s t : T} (ht₀s : t₀ ≤ s) (_ : s ≤ t),
    ∀ᵐ ω ∂ν, X s ω ≤ ν[X t | G.sigma t₀ s ht₀s] ω)

/-- Classical $(\nu, \mathcal{G})$-martingale on $\mathbb{T}$ with initial time
$t_0 \in \mathbb{T}$ (Equations (18)–(19)). -/
def IsWindowMartingale {Ω M : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    (ν : Measure[m₀] Ω) {T : Set ℝ} (G : WindowFiltration Ω T) (t₀ : T)
    (X : T → Ω → M) : Prop :=
  (∀ t : T, Integrable (X t) ν) ∧
  (∀ {s t : T} (ht₀s : t₀ ≤ s) (_ : s ≤ t),
    ∀ᵐ ω ∂ν, ν[X t | G.sigma t₀ s ht₀s] ω = X s ω)

/-- Canonical state-evaluation projection $\boldsymbol{\Gamma}^{(t_0,s)\mapsto(t)}$ mapping every
path to the singleton path $\{X_t(\omega)\}$. -/
def canonicalStateProjection {Ω M : Type*} {T : Set ℝ}
    (X : T → Ω → M) (t : T) : RandomPathTransformation Ω M T :=
  fun ω _ ↦ singletonPath t (X t ω)

theorem canonicalStateProjection_isProjection {Ω M : Type*} {T : Set ℝ}
    (X : T → Ω → M) {p r : T} (hpr : p ≤ r) (t : T) :
    IsProjectionTransformation (canonicalStateProjection X t) p r t :=
  ⟨hpr, le_rfl, fun _ ↦ ⟨hpr, le_rfl, fun _ _ _ _ ↦ rfl⟩⟩

@[simp]
theorem evalProjection_canonicalStateProjection {Ω M : Type*} {T : Set ℝ}
    (X : T → Ω → M) {p r : T} (hpr : p ≤ r) (t : T) :
    evalProjection (canonicalStateProjection X t) X hpr = X t :=
  rfl

private lemma dite_singletonPath_apply {M : Type*} {T : Set ℝ} [Zero M]
    {t : T} (m : M) (v : TimeWindow T t t) :
    (by
      classical
      exact if h : (singletonPath t m).window = ⟨t, t, le_rfl⟩
        then (h ▸ (singletonPath t m).path) v
        else 0) = m := by
  dsimp only
  split_ifs with h
  · rfl
  · exact absurd rfl h

/-- On a separable Banach state space $\mathbb{M}$ under a finite measure $\nu$, the canonical
state projection of any uniformly bounded measurable process is boundedness preserving. -/
theorem canonicalStateProjection_isBoundednessPreserving {Ω M : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M] [BorelSpace M]
    [CompleteSpace M] [SecondCountableTopology M]
    {ν : Measure[m₀] Ω} [IsFiniteMeasure ν]
    {T : Set ℝ} (G : WindowFiltration Ω T)
    (X : T → Ω → M) (hX_meas : ∀ u : T, Measurable (X u))
    (hX_bdd : ∃ C : ℝ, ∀ (u : T) (ω : Ω), ‖X u ω‖ ≤ C)
    {p r : T} (hpr : p ≤ r) (t : T) :
    IsBoundednessPreserving ν G (canonicalStateProjection X t) (s := t) (t := t) hpr le_rfl := by
  refine ⟨canonicalStateProjection_isProjection X hpr t, fun Z _ _ _ ↦ ?_⟩
  obtain ⟨C₀, hC₀⟩ := hX_bdd
  refine ⟨max C₀ 0, fun v ↦ ?_⟩
  have hY_eq : (fun ω ↦ by
      classical
      exact if h : (canonicalStateProjection X t ω
          (restrictPath (fun a ↦ Z a ω) hpr)).window = ⟨t, t, le_rfl⟩
        then (h ▸ (canonicalStateProjection X t ω
          (restrictPath (fun a ↦ Z a ω) hpr)).path) v
        else 0) = X t := by
    funext ω
    exact dite_singletonPath_apply (X t ω) v
  rw [hY_eq]
  have hsm : StronglyMeasurable (X t) := (hX_meas t).stronglyMeasurable
  have hbound : ∀ᵐ ω ∂ν, ‖X t ω‖ ≤ max C₀ 0 :=
    Filter.Eventually.of_forall fun ω ↦ le_trans (hC₀ t ω) (le_max_left C₀ 0)
  have hint : Integrable (X t) ν :=
    Integrable.of_bound hsm.aestronglyMeasurable (max C₀ 0) hbound
  refine ⟨hint, ?_⟩
  have hmono : ν[fun ω ↦ ‖X t ω‖ | G.sigma p r hpr] ≤ᵐ[ν]
      ν[fun _ ↦ max C₀ 0 | G.sigma p r hpr] :=
    condExp_mono hint.norm (integrable_const (max C₀ 0)) hbound
  have hconst : ν[fun _ ↦ max C₀ 0 | G.sigma p r hpr] = fun _ ↦ max C₀ 0 :=
    condExp_const (G.le_ambient hpr) (max C₀ 0)
  filter_upwards [norm_condExp_le (X t) (m := G.sigma p r hpr), hmono] with ω h1 h2
  exact h1.trans (h2.trans_eq (congrFun hconst ω))

/-- Conditional-expectation characterization of classical $(\nu, \mathcal{G})$-martingales via
canonical state projections for general $L^1$ processes (without requiring boundedness
preservation). -/
theorem windowMartingale_iff_condExp {Ω M : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    (ν : Measure[m₀] Ω) {T : Set ℝ} (G : WindowFiltration Ω T)
    (t₀ : T) (ht₀ : ∀ t : T, t₀ ≤ t) (X : T → Ω → M) :
    IsWindowMartingale ν G t₀ X ↔
      ∀ {s t : T} (ht₀s : t₀ ≤ s) (_ : s ≤ t),
        IsProjectionTransformation (canonicalStateProjection X t) t₀ s t ∧
        Integrable (evalProjection (canonicalStateProjection X t) X ht₀s) ν ∧
        ∀ᵐ ω ∂ν,
          ν[evalProjection (canonicalStateProjection X t) X ht₀s | G.sigma t₀ s ht₀s] ω =
            X s ω := by
  constructor
  · rintro ⟨hint, hmart⟩ s t ht₀s hst
    exact ⟨canonicalStateProjection_isProjection X ht₀s t, hint t, hmart ht₀s hst⟩
  · intro hproj
    refine ⟨fun t ↦ ?_, fun {s t} ht₀s hst ↦ (hproj ht₀s hst).2.2⟩
    exact (hproj (ht₀ t) le_rfl).2.1

/-- Connection between classical $(\nu, \mathcal{G})$-martingales (Equations (18)–(19)) and
martingale projections (Definition 3.3): when $t_0 = \min \mathbb{T}$ and $\{X_t\}_{t \in
\mathbb{T}}$ is a uniformly bounded measurable process in a separable Banach space,
$\{X_t\}_{t \in \mathbb{T}}$ is a $(\nu, \mathcal{G})$-martingale if and only if the canonical
state projections $\boldsymbol{\Gamma}^{(t_0, s)\mapsto(t)}$ are martingale projections for all
$t_0 \le s \le t$. -/
theorem windowMartingale_iff_canonicalProjection {Ω M : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M] [BorelSpace M]
    [CompleteSpace M] [SecondCountableTopology M]
    (ν : Measure[m₀] Ω) [IsFiniteMeasure ν] {T : Set ℝ} (G : WindowFiltration Ω T)
    (t₀ : T) (ht₀ : ∀ t : T, t₀ ≤ t) (X : T → Ω → M)
    (hX_meas : ∀ t : T, Measurable (X t))
    (hX_bdd : ∃ C : ℝ, ∀ (t : T) (ω : Ω), ‖X t ω‖ ≤ C) :
    IsWindowMartingale ν G t₀ X ↔
      ∀ {s t : T} (ht₀s : t₀ ≤ s) (_ : s ≤ t),
        IsMartingaleProjection ν G (canonicalStateProjection X t) X ht₀s t := by
  constructor
  · rintro ⟨hint, hmart⟩ s t ht₀s hst
    exact ⟨hst, canonicalStateProjection_isBoundednessPreserving G X hX_meas hX_bdd ht₀s t,
      hint t, hmart ht₀s hst⟩
  · intro hproj
    refine ⟨fun t ↦ ?_, fun {s t} ht₀s hst ↦ (hproj ht₀s hst).condExp_eq⟩
    exact (hproj (ht₀ t) le_rfl).integrable

/-- Example 3.5 (1): $\boldsymbol{\Gamma}^{(p,r)\mapsto(t)}(\boldsymbol{X}_{\mathbb{T}_{[p,r]}})
= \inf\{\boldsymbol{X}_{\mathbb{T}_{[p,r]}}\} + t\epsilon$. -/
noncomputable def infProjection {Ω : Type*} {T : Set ℝ}
    (ε : Ω → ℝ) (t : T) : RandomPathTransformation Ω ℝ T :=
  fun ω lam ↦ singletonPath t (sInf (range lam.path) + (t : ℝ) * ε ω)

/-- Example 3.5 (2): $\boldsymbol{\Gamma}^{(p,r)\mapsto(t)}(\boldsymbol{X}_{\mathbb{T}_{[p,r]}})
= \sup\{\boldsymbol{X}_{\mathbb{T}_{[p,r]}}\} + t\epsilon$. -/
noncomputable def supProjection {Ω : Type*} {T : Set ℝ}
    (ε : Ω → ℝ) (t : T) : RandomPathTransformation Ω ℝ T :=
  fun ω lam ↦ singletonPath t (sSup (range lam.path) + (t : ℝ) * ε ω)

/-- Example 3.5 (3): $\boldsymbol{\Gamma}^{(p,r)\mapsto(t)}(\boldsymbol{X}_{\mathbb{T}_{[p,r]}})
= X_r + t\epsilon$. -/
def endpointProjection {Ω : Type*} {T : Set ℝ}
    (ε : Ω → ℝ) (t : T) : RandomPathTransformation Ω ℝ T :=
  fun ω lam ↦ singletonPath t (evalAtEnd lam + (t : ℝ) * ε ω)

private lemma integrable_and_condExp_bound_add_smul {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {ν : Measure[m₀] Ω} [IsProbabilityMeasure ν]
    (mG : MeasurableSpace Ω) (hmG : mG ≤ m₀)
    {F ε : Ω → ℝ} {C : ℝ} (hF_meas : Measurable[m₀] F) (hF_bdd : ∀ ω, ‖F ω‖ ≤ max C 0)
    (hε_meas : StronglyMeasurable[m₀] ε) (hε_int : Integrable ε ν)
    (hε_indep : Indep (MeasurableSpace.comap ε inferInstance) mG ν) (c : ℝ) :
    Integrable (F + c • ε) ν ∧
      ∀ᵐ ω ∂ν, ‖ν[F + c • ε | mG] ω‖ ≤ max C 0 + |c * ν[ε]| := by
  have hF_sm : StronglyMeasurable[m₀] F := hF_meas.stronglyMeasurable
  have hF_ae : ∀ᵐ ω ∂ν, ‖F ω‖ ≤ max C 0 := Filter.Eventually.of_forall hF_bdd
  have hF_int : Integrable F ν := Integrable.of_bound hF_sm.aestronglyMeasurable (max C 0) hF_ae
  refine ⟨hF_int.add (hε_int.smul c), ?_⟩
  have hlin := condExp_add (μ := ν) hF_int (hε_int.smul c) mG
  have hsmul := condExp_smul (μ := ν) c ε mG
  have hmono : ν[fun ω ↦ ‖F ω‖ | mG] ≤ᵐ[ν] ν[fun _ ↦ max C 0 | mG] :=
    condExp_mono hF_int.norm (integrable_const (max C 0)) hF_ae
  have hconst : ν[fun _ ↦ max C 0 | mG] = fun _ ↦ max C 0 :=
    condExp_const hmG (max C 0)
  have hce_F : ∀ᵐ ω ∂ν, ‖ν[F | mG] ω‖ ≤ max C 0 := by
    filter_upwards [norm_condExp_le F (m := mG), hmono] with ω h1 h2
    exact h1.trans (h2.trans_eq (congrFun hconst ω))
  have hε_comap : StronglyMeasurable[MeasurableSpace.comap ε inferInstance] ε :=
    (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable
  have hce_ε : ν[ε | mG] =ᵐ[ν] fun _ ↦ ν[ε] :=
    condExp_indep_eq hε_meas.measurable.comap_le hmG hε_comap hε_indep
  filter_upwards [hlin, hsmul, hce_F, hce_ε] with ω hl hsm hFω hεω
  rw [hl, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hεω]
  refine (norm_add_le _ _).trans (add_le_add hFω ?_)
  rw [Real.norm_eq_abs]

/-- For a countable horizon $\mathbb{T}$, the infimum-plus-noise projection is boundedness
preserving for any integrable noise $\epsilon$ independent of $\mathcal{G}_{\mathbb{T}_{[p,r]}}$.
-/
theorem infProjection_isBoundednessPreserving {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {ν : Measure[m₀] Ω} [IsProbabilityMeasure ν]
    {T : Set ℝ} [Countable T] (G : WindowFiltration Ω T)
    {p r : T} (hpr : p ≤ r) (t : T)
    (ε : Ω → ℝ) (hε_meas : StronglyMeasurable ε) (hε_int : Integrable ε ν)
    (hε_indep : Indep (MeasurableSpace.comap ε inferInstance) (G.sigma p r hpr) ν) :
    IsBoundednessPreserving ν G (infProjection ε t) (s := t) (t := t) hpr le_rfl := by
  refine ⟨⟨hpr, le_rfl, fun _ ↦ ⟨hpr, le_rfl, fun _ _ _ _ ↦ rfl⟩⟩,
    fun X C hX_meas hX_bdd ↦ ?_⟩
  refine ⟨max C 0 + |(t : ℝ) * ν[ε]|, fun v ↦ ?_⟩
  let F : Ω → ℝ := fun ω ↦ sInf (range (restrictSegment (fun a ↦ X a ω) p r))
  have hY_eq : (fun ω ↦ by
      classical
      exact if h : (infProjection ε t ω
          (restrictPath (fun a ↦ X a ω) hpr)).window = ⟨t, t, le_rfl⟩
        then (h ▸ (infProjection ε t ω (restrictPath (fun a ↦ X a ω) hpr)).path) v
        else 0) = F + (t : ℝ) • ε := by
    funext ω
    exact dite_singletonPath_apply (F ω + (t : ℝ) * ε ω) v
  rw [hY_eq]
  have : Countable (TimeWindow T p r) :=
    Function.Injective.countable (f := TimeWindow.toHorizon)
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : T → ℝ) h)
  have hF_meas : Measurable F := Measurable.iInf fun u ↦ hX_meas u
  have hF_bdd : ∀ ω, ‖F ω‖ ≤ max C 0 := by
    intro ω
    have hne : (range (restrictSegment (fun a ↦ X a ω) p r)).Nonempty :=
      ⟨_, ⟨TimeWindow.leftEndpoint hpr, rfl⟩⟩
    have hbb : BddBelow (range (restrictSegment (fun a ↦ X a ω) p r)) :=
      ⟨-C, by rintro _ ⟨u, rfl⟩; exact (abs_le.mp (hX_bdd u ω)).1⟩
    have hlow : -C ≤ F ω := le_csInf hne (by rintro _ ⟨u, rfl⟩; exact (abs_le.mp (hX_bdd u ω)).1)
    have hup : F ω ≤ C :=
      (csInf_le hbb ⟨TimeWindow.leftEndpoint hpr, rfl⟩).trans
        (abs_le.mp (hX_bdd (TimeWindow.leftEndpoint hpr) ω)).2
    exact le_trans (abs_le.mpr ⟨hlow, hup⟩) (le_max_left C 0)
  exact integrable_and_condExp_bound_add_smul (G.sigma p r hpr) (G.le_ambient hpr)
    hF_meas hF_bdd hε_meas hε_int hε_indep (t : ℝ)

/-- For a countable horizon $\mathbb{T}$, the supremum-plus-noise projection is boundedness
preserving for any integrable noise $\epsilon$ independent of $\mathcal{G}_{\mathbb{T}_{[p,r]}}$.
-/
theorem supProjection_isBoundednessPreserving {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {ν : Measure[m₀] Ω} [IsProbabilityMeasure ν]
    {T : Set ℝ} [Countable T] (G : WindowFiltration Ω T)
    {p r : T} (hpr : p ≤ r) (t : T)
    (ε : Ω → ℝ) (hε_meas : StronglyMeasurable ε) (hε_int : Integrable ε ν)
    (hε_indep : Indep (MeasurableSpace.comap ε inferInstance) (G.sigma p r hpr) ν) :
    IsBoundednessPreserving ν G (supProjection ε t) (s := t) (t := t) hpr le_rfl := by
  refine ⟨⟨hpr, le_rfl, fun _ ↦ ⟨hpr, le_rfl, fun _ _ _ _ ↦ rfl⟩⟩,
    fun X C hX_meas hX_bdd ↦ ?_⟩
  refine ⟨max C 0 + |(t : ℝ) * ν[ε]|, fun v ↦ ?_⟩
  let F : Ω → ℝ := fun ω ↦ sSup (range (restrictSegment (fun a ↦ X a ω) p r))
  have hY_eq : (fun ω ↦ by
      classical
      exact if h : (supProjection ε t ω
          (restrictPath (fun a ↦ X a ω) hpr)).window = ⟨t, t, le_rfl⟩
        then (h ▸ (supProjection ε t ω (restrictPath (fun a ↦ X a ω) hpr)).path) v
        else 0) = F + (t : ℝ) • ε := by
    funext ω
    exact dite_singletonPath_apply (F ω + (t : ℝ) * ε ω) v
  rw [hY_eq]
  have : Countable (TimeWindow T p r) :=
    Function.Injective.countable (f := TimeWindow.toHorizon)
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : T → ℝ) h)
  have hF_meas : Measurable F := Measurable.iSup fun u ↦ hX_meas u
  have hF_bdd : ∀ ω, ‖F ω‖ ≤ max C 0 := by
    intro ω
    have hne : (range (restrictSegment (fun a ↦ X a ω) p r)).Nonempty :=
      ⟨_, ⟨TimeWindow.leftEndpoint hpr, rfl⟩⟩
    have hba : BddAbove (range (restrictSegment (fun a ↦ X a ω) p r)) :=
      ⟨C, by rintro _ ⟨u, rfl⟩; exact (abs_le.mp (hX_bdd u ω)).2⟩
    have hlow : -C ≤ F ω :=
      (abs_le.mp (hX_bdd (TimeWindow.leftEndpoint hpr) ω)).1.trans
        (le_csSup hba ⟨TimeWindow.leftEndpoint hpr, rfl⟩)
    have hup : F ω ≤ C := csSup_le hne (by rintro _ ⟨u, rfl⟩; exact (abs_le.mp (hX_bdd u ω)).2)
    exact le_trans (abs_le.mpr ⟨hlow, hup⟩) (le_max_left C 0)
  exact integrable_and_condExp_bound_add_smul (G.sigma p r hpr) (G.le_ambient hpr)
    hF_meas hF_bdd hε_meas hε_int hε_indep (t : ℝ)

/-- For any horizon $\mathbb{T} \subseteq \mathbb{R}$, the endpoint-plus-noise projection is
boundedness preserving for any integrable noise $\epsilon$ independent of
$\mathcal{G}_{\mathbb{T}_{[p,r]}}$. -/
theorem endpointProjection_isBoundednessPreserving {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {ν : Measure[m₀] Ω} [IsProbabilityMeasure ν]
    {T : Set ℝ} (G : WindowFiltration Ω T)
    {p r : T} (hpr : p ≤ r) (t : T)
    (ε : Ω → ℝ) (hε_meas : StronglyMeasurable ε) (hε_int : Integrable ε ν)
    (hε_indep : Indep (MeasurableSpace.comap ε inferInstance) (G.sigma p r hpr) ν) :
    IsBoundednessPreserving ν G (endpointProjection ε t) (s := t) (t := t) hpr le_rfl := by
  refine ⟨⟨hpr, le_rfl, fun _ ↦ ⟨hpr, le_rfl, fun _ _ _ _ ↦ rfl⟩⟩,
    fun X C hX_meas hX_bdd ↦ ?_⟩
  refine ⟨max C 0 + |(t : ℝ) * ν[ε]|, fun v ↦ ?_⟩
  have hY_eq : (fun ω ↦ by
      classical
      exact if h : (endpointProjection ε t ω
          (restrictPath (fun a ↦ X a ω) hpr)).window = ⟨t, t, le_rfl⟩
        then (h ▸ (endpointProjection ε t ω (restrictPath (fun a ↦ X a ω) hpr)).path) v
        else 0) = X r + (t : ℝ) • ε := by
    funext ω
    exact dite_singletonPath_apply (X r ω + (t : ℝ) * ε ω) v
  rw [hY_eq]
  have hXr_meas : Measurable (X r) := hX_meas (TimeWindow.rightEndpoint hpr)
  have hXr_bdd : ∀ ω, ‖X r ω‖ ≤ max C 0 := fun ω ↦
    le_trans (hX_bdd (TimeWindow.rightEndpoint hpr) ω) (le_max_left C 0)
  exact integrable_and_condExp_bound_add_smul (G.sigma p r hpr) (G.le_ambient hpr)
    hXr_meas hXr_bdd hε_meas hε_int hε_indep (t : ℝ)

/-- Example 3.5 (1), Equation (20): for $p \le r \le t$ in a countable horizon $\mathbb{T}$,
a $\mathcal{G}_{\mathbb{T}_{[p,r]}}$-measurable path infimum, and a zero-mean noise $\epsilon$
independent of $\mathcal{G}_{\mathbb{T}_{[p,r]}}$, the infimum-plus-noise projection belongs to
$\mathbb{H}^{(-)}_{\nu,\mathcal{G}}(\boldsymbol{\Lambda}(\mathbb{R}, \mathbb{T}))$. -/
theorem infProjection_isSupermartingaleProjection {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {ν : Measure[m₀] Ω} [IsProbabilityMeasure ν]
    {T : Set ℝ} [Countable T] (G : WindowFiltration Ω T)
    (X : T → Ω → ℝ) {p r : T} (hpr : p ≤ r) {t : T} (hrt : r ≤ t)
    (hInf_meas : StronglyMeasurable[G.sigma p r hpr]
      (fun ω ↦ sInf (range (restrictSegment (fun s ↦ X s ω) p r))))
    (hInf_int : Integrable (fun ω ↦ sInf (range (restrictSegment (fun s ↦ X s ω) p r))) ν)
    (hBdd : ∀ ω, BddBelow (range (restrictSegment (fun s ↦ X s ω) p r)))
    (ε : Ω → ℝ) (hε_meas : StronglyMeasurable ε) (hε_int : Integrable ε ν)
    (hε_indep : Indep (MeasurableSpace.comap ε inferInstance) (G.sigma p r hpr) ν)
    (hε_mean : ν[ε] = 0) :
    IsSupermartingaleProjection ν G (infProjection ε t) X hpr t := by
  refine ⟨hrt, infProjection_isBoundednessPreserving G hpr t ε hε_meas hε_int hε_indep,
    hInf_int.add (hε_int.const_mul (t : ℝ)), ?_⟩
  have heval : evalProjection (infProjection ε t) X hpr =
      (fun ω ↦ sInf (range (restrictSegment (fun s ↦ X s ω) p r))) + ((t : ℝ) • ε) := by
    funext ω; rfl
  rw [heval]
  have hlin := condExp_add (μ := ν) hInf_int (hε_int.smul (t : ℝ)) (G.sigma p r hpr)
  have hsmul := condExp_smul (μ := ν) (t : ℝ) ε (G.sigma p r hpr)
  have hce_inf : ν[fun ω ↦ sInf (range (restrictSegment (fun s ↦ X s ω) p r)) |
      G.sigma p r hpr] =ᵐ[ν]
      fun ω ↦ sInf (range (restrictSegment (fun s ↦ X s ω) p r)) :=
    EventuallyEq.of_eq (condExp_of_stronglyMeasurable (G.le_ambient hpr) hInf_meas hInf_int)
  have hε_comap : StronglyMeasurable[MeasurableSpace.comap ε inferInstance] ε :=
    (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable
  have hce_ε : ν[ε | G.sigma p r hpr] =ᵐ[ν] fun _ ↦ ν[ε] :=
    condExp_indep_eq hε_meas.measurable.comap_le (G.le_ambient hpr) hε_comap hε_indep
  filter_upwards [hlin, hsmul, hce_inf, hce_ε] with ω hl hsm hi hε0
  rw [hl, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hi, hε0, hε_mean, mul_zero, add_zero]
  exact csInf_le (hBdd ω) ⟨TimeWindow.rightEndpoint hpr, rfl⟩

/-- Example 3.5 (2), Equation (21): for $p \le r \le t$ in a countable horizon $\mathbb{T}$,
the supremum-plus-noise projection belongs to
$\mathbb{H}^{(+)}_{\nu,\mathcal{G}}(\boldsymbol{\Lambda}(\mathbb{R}, \mathbb{T}))$. -/
theorem supProjection_isSubmartingaleProjection {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {ν : Measure[m₀] Ω} [IsProbabilityMeasure ν]
    {T : Set ℝ} [Countable T] (G : WindowFiltration Ω T)
    (X : T → Ω → ℝ) {p r : T} (hpr : p ≤ r) {t : T} (hrt : r ≤ t)
    (hSup_meas : StronglyMeasurable[G.sigma p r hpr]
      (fun ω ↦ sSup (range (restrictSegment (fun s ↦ X s ω) p r))))
    (hSup_int : Integrable (fun ω ↦ sSup (range (restrictSegment (fun s ↦ X s ω) p r))) ν)
    (hBdd : ∀ ω, BddAbove (range (restrictSegment (fun s ↦ X s ω) p r)))
    (ε : Ω → ℝ) (hε_meas : StronglyMeasurable ε) (hε_int : Integrable ε ν)
    (hε_indep : Indep (MeasurableSpace.comap ε inferInstance) (G.sigma p r hpr) ν)
    (hε_mean : ν[ε] = 0) :
    IsSubmartingaleProjection ν G (supProjection ε t) X hpr t := by
  refine ⟨hrt, supProjection_isBoundednessPreserving G hpr t ε hε_meas hε_int hε_indep,
    hSup_int.add (hε_int.const_mul (t : ℝ)), ?_⟩
  have heval : evalProjection (supProjection ε t) X hpr =
      (fun ω ↦ sSup (range (restrictSegment (fun s ↦ X s ω) p r))) + ((t : ℝ) • ε) := by
    funext ω; rfl
  rw [heval]
  have hlin := condExp_add (μ := ν) hSup_int (hε_int.smul (t : ℝ)) (G.sigma p r hpr)
  have hsmul := condExp_smul (μ := ν) (t : ℝ) ε (G.sigma p r hpr)
  have hce_sup : ν[fun ω ↦ sSup (range (restrictSegment (fun s ↦ X s ω) p r)) |
      G.sigma p r hpr] =ᵐ[ν]
      fun ω ↦ sSup (range (restrictSegment (fun s ↦ X s ω) p r)) :=
    EventuallyEq.of_eq (condExp_of_stronglyMeasurable (G.le_ambient hpr) hSup_meas hSup_int)
  have hε_comap : StronglyMeasurable[MeasurableSpace.comap ε inferInstance] ε :=
    (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable
  have hce_ε : ν[ε | G.sigma p r hpr] =ᵐ[ν] fun _ ↦ ν[ε] :=
    condExp_indep_eq hε_meas.measurable.comap_le (G.le_ambient hpr) hε_comap hε_indep
  filter_upwards [hlin, hsmul, hce_sup, hce_ε] with ω hl hsm hs hε0
  rw [hl, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hs, hε0, hε_mean, mul_zero, add_zero]
  exact le_csSup (hBdd ω) ⟨TimeWindow.rightEndpoint hpr, rfl⟩

/-- Example 3.5 (3), Equation (22): for $p \le r \le t$ in $\mathbb{T}$, the endpoint-plus-noise
projection belongs to
$\mathbb{H}_{\nu,\mathcal{G}}(\boldsymbol{\Lambda}(\mathbb{R}, \mathbb{T}))$. -/
theorem endpointProjection_isMartingaleProjection {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {ν : Measure[m₀] Ω} [IsProbabilityMeasure ν]
    {T : Set ℝ} (G : WindowFiltration Ω T)
    (X : T → Ω → ℝ) {p r : T} (hpr : p ≤ r) {t : T} (hrt : r ≤ t)
    (hXr_meas : StronglyMeasurable[G.sigma p r hpr] (X r))
    (hXr_int : Integrable (X r) ν)
    (ε : Ω → ℝ) (hε_meas : StronglyMeasurable ε) (hε_int : Integrable ε ν)
    (hε_indep : Indep (MeasurableSpace.comap ε inferInstance) (G.sigma p r hpr) ν)
    (hε_mean : ν[ε] = 0) :
    IsMartingaleProjection ν G (endpointProjection ε t) X hpr t := by
  refine ⟨hrt, endpointProjection_isBoundednessPreserving G hpr t ε hε_meas hε_int hε_indep,
    hXr_int.add (hε_int.const_mul (t : ℝ)), ?_⟩
  have heval : evalProjection (endpointProjection ε t) X hpr = X r + ((t : ℝ) • ε) := by
    funext ω; rfl
  rw [heval]
  have hlin := condExp_add (μ := ν) hXr_int (hε_int.smul (t : ℝ)) (G.sigma p r hpr)
  have hsmul := condExp_smul (μ := ν) (t : ℝ) ε (G.sigma p r hpr)
  have hce_xr : ν[X r | G.sigma p r hpr] =ᵐ[ν] X r :=
    EventuallyEq.of_eq (condExp_of_stronglyMeasurable (G.le_ambient hpr) hXr_meas hXr_int)
  have hε_comap : StronglyMeasurable[MeasurableSpace.comap ε inferInstance] ε :=
    (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable
  have hce_ε : ν[ε | G.sigma p r hpr] =ᵐ[ν] fun _ ↦ ν[ε] :=
    condExp_indep_eq hε_meas.measurable.comap_le (G.le_ambient hpr) hε_comap hε_indep
  filter_upwards [hlin, hsmul, hce_xr, hce_ε] with ω hl hsm hx hε0
  rw [hl, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hx, hε0, hε_mean, mul_zero, add_zero]

/-- Non-vacuity witness for Example 3.5 and Definition 3.3 on $\Omega = \mathrm{Bool}$ and
$\mathbb{T} = \{0, 1\}$, exhibiting a non-constant martingale projection with strictly positive
horizon gap $p < t$ and non-degenerate zero-mean noise $\epsilon$. -/
theorem endpointProjection_martingaleProjection_witness :
    ∃ (ν : Measure Bool) (_ : IsProbabilityMeasure ν)
      (G : WindowFiltration Bool ({0, 1} : Set ℝ))
      (X : ({0, 1} : Set ℝ) → Bool → ℝ)
      (ε : Bool → ℝ)
      (p r t : ({0, 1} : Set ℝ)) (hpr : p ≤ r),
      p < t ∧
      (∃ ω₁ ω₂ : Bool, ε ω₁ ≠ ε ω₂) ∧
      IsMartingaleProjection ν G (endpointProjection ε t) X hpr t := by
  let ν : Measure Bool := (2⁻¹ : ℝ≥0∞) • (Measure.count : Measure Bool)
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [smul_apply, smul_eq_mul, Measure.count_univ]
    norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  let X : ({0, 1} : Set ℝ) → Bool → ℝ := fun _ _ ↦ 1
  let G : WindowFiltration Bool ({0, 1} : Set ℝ) :=
    naturalWindowFiltration X (fun _ ↦ measurable_const)
  let ε : Bool → ℝ := fun b ↦ if b then 1 else -1
  let p : ({0, 1} : Set ℝ) := ⟨0, by simp⟩
  let t : ({0, 1} : Set ℝ) := ⟨1, by simp⟩
  have hpt : p < t := by norm_num [p, t]
  have hG_bot : G.sigma p p le_rfl = ⊥ := by
    refine le_antisymm ?_ bot_le
    exact windowSigmaAlgebra_le_of_measurable X p p fun _ ↦ measurable_const
  have hε_meas : StronglyMeasurable ε := (measurable_of_countable ε).stronglyMeasurable
  have hε_int : Integrable ε ν := Integrable.of_finite
  have hε_indep : Indep (MeasurableSpace.comap ε inferInstance) (G.sigma p p le_rfl) ν := by
    rw [hG_bot]
    exact indep_bot_right _
  have hε_mean : ν[ε] = 0 := by
    rw [integral_fintype hε_int]
    have ht : ν.real {true} = (2⁻¹ : ℝ) := by
      simp [ν, Measure.real]
    have hf : ν.real {false} = (2⁻¹ : ℝ) := by
      simp [ν, Measure.real]
    simp [ε, ht, hf]
  have hXr_meas : StronglyMeasurable[G.sigma p p le_rfl] (X p) :=
    stronglyMeasurable_const
  have hXr_int : Integrable (X p) ν := Integrable.of_finite
  refine ⟨ν, hν_prob, G, X, ε, p, p, t, le_rfl, hpt, ⟨true, false, by norm_num [ε]⟩, ?_⟩
  exact endpointProjection_isMartingaleProjection G X le_rfl hpt.le hXr_meas hXr_int
    ε hε_meas hε_int hε_indep hε_mean

end ClassicalMartingalesAndExamples

end Papers.arxiv_2509_19491
