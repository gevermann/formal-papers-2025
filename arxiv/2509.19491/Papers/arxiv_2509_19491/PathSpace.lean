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

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Order.Compact

/-!
# Time Horizons, Polish Path Spaces, and Path Transformations

This module formalizes Section 2 of Hughston and Mengütürk (`arXiv:2509.19491v1`): compact time
horizons $\mathbb{T} \subset \mathbb{R}_+$, closed sub-windows $\mathbb{T}_{[r,t]} = [r,t] \cap
\mathbb{T}$, Polish product and path spaces, the double-union path space
$\boldsymbol{\Lambda}(\mathbb{M}, \mathbb{T})$, path transformations
$\boldsymbol{\Gamma}^{(p,r) \mapsto (s,t)}$, projection path transformations, finite chain
composition, and law-consistent generating families.

## Main declarations

- `TimeWindow`: closed time sub-window $\mathbb{T}_{[r,t]} = [r,t] \cap \mathbb{T}$ for
  $r \le t$ in $\mathbb{T}$, with `timeWindow_nonempty`, `sInf_timeWindowSet_eq`,
  `sSup_timeWindowSet_eq`, and `polishSpace_timeWindow`.
- `SegmentPath`, `TimeEndpointPair`, `LambdaPath`: path segment space on $\mathbb{T}_{[r,t]}$,
  Polish product space $\mathbb{M} \times \mathbb{T}_{[r,t]}$, and the double-union path space
  $\boldsymbol{\Lambda}(\mathbb{M}, \mathbb{T})$, together with `restrictPath`,
  `singletonPath`, `evalAtEnd`, and `segmentPathSelfEquiv`.
- `PathTransformation`, `RandomPathTransformation`, `IsPathTransformationBetween`,
  `IsProjectionTransformation`, `pathTransformation_chain_comp`: endomorphisms on
  $\boldsymbol{\Lambda}(\mathbb{M}, \mathbb{T})$ mapping $\mathbb{T}_{[p,r]}$-paths to
  $\mathbb{T}_{[s,t]}$-paths, projections onto singleton paths, and closure under finite chain
  composition.
- `IsLawConsistentFamily`: law-consistent family $\mathcal{P}^{(\rho,s)}$ of projection path
  transformations generating marginal distributions of a stochastic process from its history.

## Source correspondence

- `Martingale_Projections_arxiv_revised_3_Feb_2026.tex`, Section 2:
  - Equations (1)–(3) and Remark 2.1: `TimeWindow`, `timeWindow_nonempty`,
    `timeWindowSet_mono`, `sInf_timeWindowSet_eq`, `sSup_timeWindowSet_eq`,
    `timeWindowSet_full_eq`, `segmentPathSelfEquiv`.
  - Equations (4)–(5): `SegmentPath`, `LambdaPath`, `restrictPath`, `singletonPath`.
  - Definition 2.2 & Equations (8)–(10): `PathTransformation`,
    `RandomPathTransformation`, `IsPathTransformationBetween`, `IsProjectionTransformation`.
  - Proposition 2.4 (Equation (7)): `pathTransformation_chain_comp`.
  - Remark 2.5 (`\label{stochasticassociation}`, Equations (11)–(12)): `IsLawConsistentFamily`.

## Formalization Notes

None.
-/

@[expose] public section

open Set MeasureTheory ProbabilityTheory Topology
open scoped ENNReal

namespace Papers.arxiv_2509_19491

/-! ### Compact Time Horizons and Closed Time Windows -/

section TimeWindows

variable {T : Set ℝ}

/-- The closed time sub-window $\mathbb{T}_{[r,t]} = [r,t] \cap \mathbb{T}$ for elements
$r \le t$ of a time horizon $\mathbb{T} \subseteq \mathbb{R}$. -/
abbrev TimeWindow (T : Set ℝ) (r t : T) : Type :=
  {s : ℝ // (r : ℝ) ≤ s ∧ s ≤ (t : ℝ) ∧ s ∈ T}

/-- The carrier set $\{s \in \mathbb{R} \mid r \le s \le t \land s \in \mathbb{T}\}$ underlying
`TimeWindow T r t`. -/
def timeWindowSet (T : Set ℝ) (r t : T) : Set ℝ :=
  Icc (r : ℝ) (t : ℝ) ∩ T

theorem mem_timeWindowSet_iff {r t : T} {s : ℝ} :
    s ∈ timeWindowSet T r t ↔ (r : ℝ) ≤ s ∧ s ≤ (t : ℝ) ∧ s ∈ T := by
  simp [timeWindowSet, and_assoc]

/-- Coercion of a point in `TimeWindow T r t` into `ℝ`. -/
def TimeWindow.valReal {r t : T} (s : TimeWindow T r t) : ℝ := s.1

/-- Coercion of a point in `TimeWindow T r t` into `T`. -/
def TimeWindow.toHorizon {r t : T} (s : TimeWindow T r t) : T := ⟨s.1, s.2.2.2⟩

/-- Left endpoint $r \in \mathbb{T}_{[r,t]}$ whenever $r \le t$. -/
def TimeWindow.leftEndpoint {r t : T} (hrt : r ≤ t) : TimeWindow T r t :=
  ⟨r.1, le_rfl, hrt, r.2⟩

/-- Right endpoint $t \in \mathbb{T}_{[r,t]}$ whenever $r \le t$. -/
def TimeWindow.rightEndpoint {r t : T} (hrt : r ≤ t) : TimeWindow T r t :=
  ⟨t.1, hrt, le_rfl, t.2⟩

/-- Elements of a closed sub-window $\mathbb{T}_{[r,t]}$ are nonnegative whenever
$\mathbb{T} \subseteq \mathbb{R}_+$. -/
theorem TimeWindow.nonneg (hT : ∀ x ∈ T, 0 ≤ x) {r t : T} (s : TimeWindow T r t) :
    0 ≤ (s : ℝ) :=
  hT s.1 s.2.2.2

theorem timeWindow_nonempty {r t : T} (hrt : r ≤ t) : Nonempty (TimeWindow T r t) :=
  ⟨TimeWindow.leftEndpoint hrt⟩

theorem timeWindowSet_nonempty {r t : T} (hrt : r ≤ t) : (timeWindowSet T r t).Nonempty :=
  ⟨r.1, ⟨le_rfl, hrt⟩, r.2⟩

theorem timeWindowSet_mono {r s t : T} (hrs : r ≤ s) (hst : s ≤ t) :
    timeWindowSet T r s ⊆ timeWindowSet T r t := by
  have _ := hrs
  intro x hx
  rcases mem_timeWindowSet_iff.mp hx with ⟨hrx, hxs, hxT⟩
  exact mem_timeWindowSet_iff.mpr ⟨hrx, hxs.trans hst, hxT⟩

theorem timeWindowSet_subset_horizon (r t : T) : timeWindowSet T r t ⊆ T :=
  inter_subset_right

/-- Inclusion map from $\mathbb{T}_{[r,s]}$ into $\mathbb{T}_{[r,t]}$ for $r \le s \le t$. -/
def TimeWindow.castLe {r s t : T} (hst : s ≤ t) (x : TimeWindow T r s) : TimeWindow T r t :=
  ⟨x.1, x.2.1, x.2.2.1.trans hst, x.2.2.2⟩

theorem sInf_timeWindowSet_eq {r t : T} (hrt : r ≤ t) : sInf (timeWindowSet T r t) = (r : ℝ) := by
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨(r : ℝ), fun x hx ↦ hx.1.1⟩ ⟨⟨le_rfl, hrt⟩, r.2⟩
  · exact le_csInf (timeWindowSet_nonempty hrt) fun x hx ↦ hx.1.1

theorem sSup_timeWindowSet_eq {r t : T} (hrt : r ≤ t) : sSup (timeWindowSet T r t) = (t : ℝ) := by
  refine le_antisymm ?_ ?_
  · exact csSup_le (timeWindowSet_nonempty hrt) fun x hx ↦ hx.1.2
  · exact le_csSup ⟨(t : ℝ), fun x hx ↦ hx.1.2⟩ ⟨⟨hrt, le_rfl⟩, t.2⟩

/-- Remark 2.1: if $\rho = \inf \mathbb{T}$ and $\tau = \sup \mathbb{T}$ belong to $\mathbb{T}$,
then $\mathbb{T}_{[\rho, \tau]} = \mathbb{T}$. -/
theorem timeWindowSet_full_eq (hT : IsCompact T) (hTne : T.Nonempty) :
    timeWindowSet T ⟨sInf T, hT.sInf_mem hTne⟩ ⟨sSup T, hT.sSup_mem hTne⟩ = T := by
  ext x
  simp only [timeWindowSet, mem_inter_iff, mem_Icc, and_iff_right_iff_imp]
  intro hx
  exact ⟨csInf_le hT.bddBelow hx, le_csSup hT.bddAbove hx⟩

/-- Remark 2.1: at a single timestamp $t \in \mathbb{T}$, $\mathbb{T}_{[t,t]} = \{t\}$. -/
theorem timeWindowSet_self_eq (t : T) : timeWindowSet T t t = {(t : ℝ)} := by
  ext x
  simp only [timeWindowSet, mem_inter_iff, mem_Icc, mem_singleton_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, _⟩
    exact le_antisymm h2 h1
  · rintro rfl
    exact ⟨⟨le_rfl, le_rfl⟩, t.2⟩

instance instUniqueTimeWindowSelf (t : T) : Unique (TimeWindow T t t) where
  default := TimeWindow.leftEndpoint le_rfl
  uniq x := Subtype.ext (le_antisymm x.2.2.1 x.2.1)

/-- For a compact horizon $\mathbb{T} \subset \mathbb{R}$, every closed sub-window
$\mathbb{T}_{[r,t]}$ is a Polish space. -/
theorem polishSpace_timeWindow (hT : IsCompact T) (r t : T) : PolishSpace (TimeWindow T r t) := by
  have hclosed : IsClosed {s : ℝ | (r : ℝ) ≤ s ∧ s ≤ (t : ℝ) ∧ s ∈ T} := by
    have heq : {s : ℝ | (r : ℝ) ≤ s ∧ s ≤ (t : ℝ) ∧ s ∈ T} = Icc (r : ℝ) (t : ℝ) ∩ T := by
      ext s
      simp [and_assoc]
    rw [heq]
    exact isClosed_Icc.inter hT.isClosed
  exact hclosed.polishSpace

end TimeWindows

/-! ### Polish Path Spaces and the Double-Union Space -/

section PathSpaces

/-- Ordered endpoint pair $(r, t) \in \mathbb{T} \times \mathbb{T}$ with $r \le t$. -/
@[ext]
structure TimeEndpointPair (T : Set ℝ) : Type where
  /-- Left endpoint $r \in \mathbb{T}$. -/
  startTime : T
  /-- Right endpoint $t \in \mathbb{T}$. -/
  endTime : T
  /-- Ordering constraint $r \le t$. -/
  le : startTime ≤ endTime

/-- Diagonal endpoint pair $(t, t)$ corresponding to a singleton window $\mathbb{T}_{[t,t]}$. -/
def TimeEndpointPair.singleton {T : Set ℝ} (t : T) : TimeEndpointPair T :=
  ⟨t, t, le_rfl⟩

/-- A path segment $\boldsymbol{x}_{\mathbb{T}_{[r,t]}} : \mathbb{T}_{[r,t]} \to \mathbb{M}$ on
the closed time window $\mathbb{T}_{[r,t]}$. -/
abbrev SegmentPath (M : Type*) (T : Set ℝ) (r t : T) : Type _ :=
  TimeWindow T r t → M

/-- The product Polish space $\mathbb{M} \times \mathbb{T}_{[r,t]}$ of state-time pairs. -/
abbrev StateTimeProduct (M : Type*) (T : Set ℝ) (r t : T) : Type _ :=
  M × TimeWindow T r t

/-- When $\mathbb{M}$ is Polish and $\mathbb{T} \subset \mathbb{R}$ is compact, the state-time
product space $\mathbb{M} \times \mathbb{T}_{[r,t]}$ is a Polish space. -/
theorem polishSpace_stateTimeProduct {M : Type*} [TopologicalSpace M] [PolishSpace M]
    {T : Set ℝ} (hT : IsCompact T) (r t : T) :
    PolishSpace (StateTimeProduct M T r t) := by
  have : PolishSpace (TimeWindow T r t) := polishSpace_timeWindow hT r t
  infer_instance

/-- Remark 2.1: equivalence between singleton-window paths
$\mathbb{T}_{[t,t]} \to \mathbb{M}$ and points of $\mathbb{M}$. -/
def segmentPathSelfEquiv (M : Type*) {T : Set ℝ} (t : T) : SegmentPath M T t t ≃ M where
  toFun x := x (TimeWindow.leftEndpoint le_rfl)
  invFun m _ := m
  left_inv x := by
    funext s
    rw [Subsingleton.elim s (TimeWindow.leftEndpoint le_rfl)]
  right_inv _ := rfl

@[simp]
theorem segmentPathSelfEquiv_apply {M : Type*} {T : Set ℝ} (t : T) (x : SegmentPath M T t t) :
    segmentPathSelfEquiv M t x = x (TimeWindow.leftEndpoint le_rfl) := rfl

@[simp]
theorem segmentPathSelfEquiv_symm_apply {M : Type*} {T : Set ℝ} (t : T) (m : M)
    (s : TimeWindow T t t) :
    (segmentPathSelfEquiv M t).symm m s = m := rfl

/-- The double-union path space
$\boldsymbol{\Lambda}(\mathbb{M}, \mathbb{T}) = \bigcup_{t \in \mathbb{T}}
\bigcup_{r \in \mathbb{T}, r \le t} (\mathbb{M} \times \mathbb{T}_{[r,t]})$,
represented as the tagged union of path segments over all ordered endpoint pairs $r \le t$ in
$\mathbb{T}$. -/
@[ext]
structure LambdaPath (M : Type*) (T : Set ℝ) : Type _ where
  /-- Ordered time-window endpoints $(r, t)$ with $r \le t$. -/
  window : TimeEndpointPair T
  /-- Trajectory values on $\mathbb{T}_{[r,t]}$. -/
  path : SegmentPath M T window.startTime window.endTime

/-- Embed a path segment on $\mathbb{T}_{[r,t]}$ into
$\boldsymbol{\Lambda}(\mathbb{M}, \mathbb{T})$. -/
def LambdaPath.ofSegment {M : Type*} {T : Set ℝ} {r t : T} (hrt : r ≤ t)
    (x : SegmentPath M T r t) : LambdaPath M T :=
  ⟨⟨r, t, hrt⟩, x⟩

/-- Embed a single state $x_t \in \mathbb{M}$ at $t \in \mathbb{T}$ as a singleton path in
$\boldsymbol{\Lambda}(\mathbb{M}, \mathbb{T})$ (Remark 2.1). -/
def singletonPath {M : Type*} {T : Set ℝ} (t : T) (m : M) : LambdaPath M T :=
  LambdaPath.ofSegment le_rfl ((segmentPathSelfEquiv M t).symm m)

/-- Restrict a $\mathbb{T}$-indexed process $X : \mathbb{T} \to \mathbb{M}$ to the closed
sub-window $\mathbb{T}_{[r,t]}$ as a segment path (Equation (4)). -/
def restrictSegment {M : Type*} {T : Set ℝ} (X : T → M) (r t : T) : SegmentPath M T r t :=
  fun s ↦ X s.toHorizon

/-- Restrict a $\mathbb{T}$-indexed process $X : \mathbb{T} \to \mathbb{M}$ to the closed
sub-window $\mathbb{T}_{[r,t]}$ as an element
$\boldsymbol{X}_{\mathbb{T}_{[r,t]}} \in \boldsymbol{\Lambda}(\mathbb{M}, \mathbb{T})$. -/
def restrictPath {M : Type*} {T : Set ℝ} (X : T → M) {r t : T} (hrt : r ≤ t) :
    LambdaPath M T :=
  LambdaPath.ofSegment hrt (restrictSegment X r t)

/-- Evaluate a path in $\boldsymbol{\Lambda}(\mathbb{M}, \mathbb{T})$ at its right endpoint
$\sup(\mathbb{T}_{[r,t]}) = t$. -/
def evalAtEnd {M : Type*} {T : Set ℝ} (lam : LambdaPath M T) : M :=
  lam.path (TimeWindow.rightEndpoint lam.window.le)

@[simp]
theorem evalAtEnd_singletonPath {M : Type*} {T : Set ℝ} (t : T) (m : M) :
    evalAtEnd (singletonPath t m) = m := rfl

@[simp]
theorem evalAtEnd_restrictPath {M : Type*} {T : Set ℝ} (X : T → M) {r t : T} (hrt : r ≤ t) :
    evalAtEnd (restrictPath X hrt) = X t := rfl

end PathSpaces

/-! ### Path Transformations, Projections, Chain Composition, and Law Consistency -/

section PathTransformations

/-- Deterministic path transformation (Definition 2.2): an endomorphism
$\boldsymbol{\Gamma} : \boldsymbol{\Lambda}(\mathbb{M}, \mathbb{T}) \to
\boldsymbol{\Lambda}(\mathbb{M}, \mathbb{T})$. -/
abbrev PathTransformation (M : Type*) (T : Set ℝ) : Type _ :=
  LambdaPath M T → LambdaPath M T

/-- Random path transformation (Definition 2.2 & Example 2.3): an $\Omega$-indexed family of
endomorphisms $\boldsymbol{\Gamma}(\omega) : \boldsymbol{\Lambda}(\mathbb{M}, \mathbb{T}) \to
\boldsymbol{\Lambda}(\mathbb{M}, \mathbb{T})$. -/
abbrev RandomPathTransformation (Ω M : Type*) (T : Set ℝ) : Type _ :=
  Ω → PathTransformation M T

/-- A deterministic path transformation $\boldsymbol{\Gamma}$ is a path transformation from
$\mathbb{T}_{[p,r]}$ to $\mathbb{T}_{[s,t]}$ if $p \le r$, $s \le t$, and $\boldsymbol{\Gamma}$
maps every path supported on $\mathbb{T}_{[p,r]}$ to a path supported on $\mathbb{T}_{[s,t]}$
(Definition 2.2, Equation (6)). -/
def IsPathTransformationBetween {M : Type*} {T : Set ℝ}
    (Γ : PathTransformation M T) (p r s t : T) : Prop :=
  p ≤ r ∧ s ≤ t ∧
  ∀ (lam : LambdaPath M T) (hpr : p ≤ r) (hst : s ≤ t),
    lam.window = ⟨p, r, hpr⟩ → (Γ lam).window = ⟨s, t, hst⟩

theorem IsPathTransformationBetween.le_left {M : Type*} {T : Set ℝ}
    {Γ : PathTransformation M T} {p r s t : T}
    (h : IsPathTransformationBetween Γ p r s t) : p ≤ r :=
  h.1

theorem IsPathTransformationBetween.le_right {M : Type*} {T : Set ℝ}
    {Γ : PathTransformation M T} {p r s t : T}
    (h : IsPathTransformationBetween Γ p r s t) : s ≤ t :=
  h.2.1

theorem IsPathTransformationBetween.window_eq {M : Type*} {T : Set ℝ}
    {Γ : PathTransformation M T} {p r s t : T}
    (h : IsPathTransformationBetween Γ p r s t) {lam : LambdaPath M T} {hpr : p ≤ r}
    (hlam : lam.window = ⟨p, r, hpr⟩) : (Γ lam).window = ⟨s, t, h.le_right⟩ :=
  h.2.2 lam hpr h.le_right hlam

/-- Random path transformation from $\mathbb{T}_{[p,r]}$ to $\mathbb{T}_{[s,t]}$: $p \le r$,
$s \le t$, and for every $\omega \in \Omega$, $\boldsymbol{\Gamma}(\omega)$ maps
$\mathbb{T}_{[p,r]}$-paths to $\mathbb{T}_{[s,t]}$-paths. -/
def IsRandomPathTransformationBetween {Ω M : Type*} {T : Set ℝ}
    (Γ : RandomPathTransformation Ω M T) (p r s t : T) : Prop :=
  p ≤ r ∧ s ≤ t ∧ ∀ ω : Ω, IsPathTransformationBetween (Γ ω) p r s t

theorem IsRandomPathTransformationBetween.isPathTransformationBetween {Ω M : Type*} {T : Set ℝ}
    {Γ : RandomPathTransformation Ω M T} {p r s t : T}
    (h : IsRandomPathTransformationBetween Γ p r s t) (ω : Ω) :
    IsPathTransformationBetween (Γ ω) p r s t :=
  h.2.2 ω

/-- A projection path transformation $\boldsymbol{\Gamma}^{(p,r) \mapsto (t)}$ maps paths on
$\mathbb{T}_{[p,r]}$ to singleton paths on $\mathbb{T}_{[t,t]}$ (Equations (8)–(10)). -/
def IsProjectionTransformation {Ω M : Type*} {T : Set ℝ}
    (Γ : RandomPathTransformation Ω M T) (p r t : T) : Prop :=
  IsRandomPathTransformationBetween Γ p r t t

theorem IsProjectionTransformation.le_left {Ω M : Type*} {T : Set ℝ}
    {Γ : RandomPathTransformation Ω M T} {p r t : T}
    (h : IsProjectionTransformation Γ p r t) : p ≤ r :=
  h.1

/-- Evaluate the singleton-path output of a random projection transformation
$\boldsymbol{\Gamma}^{(p,r) \mapsto (t)}$ on a process $X$ as an $\mathbb{M}$-valued random
variable (Equation (8)). -/
def evalProjection {Ω M : Type*} {T : Set ℝ}
    (Γ : RandomPathTransformation Ω M T) (X : T → Ω → M) {p r : T} (hpr : p ≤ r) (ω : Ω) : M :=
  evalAtEnd (Γ ω (restrictPath (fun s ↦ X s ω) hpr))

/-- Proposition 2.4 (Equation (7)): for $K \ge 2$ and ordered pairs
$\alpha^{(i)} \le \beta^{(i)} \in \mathbb{T}$ ($i = 1, \dots, K$), the sequential composition of
path transformations from $\mathbb{T}_{[\alpha^{(i)}, \beta^{(i)}]}$ to
$\mathbb{T}_{[\alpha^{(i+1)}, \beta^{(i+1)}]}$ is a path transformation from
$\mathbb{T}_{[\alpha^{(1)}, \beta^{(1)}]}$ to $\mathbb{T}_{[\alpha^{(K)}, \beta^{(K)}]}$.

Note: Equation (7) in the paper writes the chain composition in diagrammatic left-to-right order,
whereas standard function composition `(g ∘ f) x = g (f x)` applies `Γ 0` first through
`Γ (K - 2)` last (`Fin.foldl (K - 1) (fun acc i ↦ Γ i ∘ acc) id`). -/
theorem pathTransformation_chain_comp {M : Type*} {T : Set ℝ}
    {K : ℕ} (hK : 2 ≤ K) (α β : Fin K → T)
    (hαβ : ∀ i : Fin K, α i ≤ β i)
    (Γ : (i : Fin (K - 1)) → PathTransformation M T)
    (hΓ : ∀ i : Fin (K - 1),
      IsPathTransformationBetween (Γ i)
        (α ⟨i.1, by omega⟩) (β ⟨i.1, by omega⟩)
        (α ⟨i.1 + 1, by omega⟩) (β ⟨i.1 + 1, by omega⟩)) :
    IsPathTransformationBetween
      (Fin.foldl (K - 1) (fun acc i ↦ Γ i ∘ acc) id)
      (α ⟨0, by omega⟩) (β ⟨0, by omega⟩)
      (α ⟨K - 1, by omega⟩) (β ⟨K - 1, by omega⟩) := by
  have hind : ∀ (m : ℕ) (hm : m ≤ K - 1),
      IsPathTransformationBetween
        (Fin.foldl m (fun acc (i : Fin m) ↦ Γ ⟨i.1, by omega⟩ ∘ acc) id)
        (α ⟨0, by omega⟩) (β ⟨0, by omega⟩)
        (α ⟨m, by omega⟩) (β ⟨m, by omega⟩) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨hαβ ⟨0, by omega⟩, hαβ ⟨0, by omega⟩, ?_⟩
      intro lam hpr hst hlam
      simpa using hlam
    | succ m ih =>
      intro hm
      refine ⟨hαβ ⟨0, by omega⟩, hαβ ⟨m + 1, by omega⟩, ?_⟩
      intro lam hpr hst hlam
      have hw_m := (ih (by omega)).window_eq hlam
      rw [Fin.foldl_succ_last]
      exact (hΓ ⟨m, by omega⟩).2.2 _ (hαβ ⟨m, by omega⟩) hst hw_m
  exact hind (K - 1) le_rfl

/-- Remark 2.5 (`\label{stochasticassociation}`, Equations (11)–(12)): a family
$\mathcal{P}^{(\rho,s)} =
\{\boldsymbol{\Gamma}^{(\rho,s) \mapsto (u)} : u \in \mathbb{T}_{[s,\tau]}\}$
of projection path transformations is law-consistent with an $\mathbb{M}$-valued process
$\{X_t\}_{t \in \mathbb{T}}$ under measure $\nu$ (with $\rho = \inf \mathbb{T}$,
$\tau = \sup \mathbb{T}$, and $\rho \le s \le \tau$) if for every $u \in \mathbb{T}_{[s,\tau]}$,
the evaluated projection
$\boldsymbol{\Gamma}^{(\rho,s) \mapsto (u)}(\boldsymbol{X}_{\mathbb{T}_{[\rho,s]}})$ has the
same conditional/joint distribution given $\boldsymbol{X}_{\mathbb{T}_{[\rho,s]}}$ under $\nu$
as $X_u$. -/
def IsLawConsistentFamily {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    {T : Set ℝ} (ν : Measure Ω) (X : T → Ω → M) (ρ s τ : T)
    (_hρ : IsLeast (T : Set ℝ) ρ) (_hτ : IsGreatest (T : Set ℝ) τ)
    (hρs : ρ ≤ s) (_hsτ : s ≤ τ)
    (P : (u : TimeWindow T s τ) → RandomPathTransformation Ω M T) : Prop :=
  ∀ u : TimeWindow T s τ,
    IsProjectionTransformation (P u) ρ s u.toHorizon ∧
      IdentDistrib
        (fun ω ↦ (restrictSegment (fun a ↦ X a ω) ρ s, evalProjection (P u) X hρs ω))
        (fun ω ↦ (restrictSegment (fun a ↦ X a ω) ρ s, X u.toHorizon ω))
        ν ν

/-- Marginal law consistency from `IsLawConsistentFamily`: for every $u \in \mathbb{T}_{[s,\tau]}$,
$\boldsymbol{\Gamma}^{(\rho,s) \mapsto (u)}(\boldsymbol{X}_{\mathbb{T}_{[\rho,s]}})$ has the
same distribution under $\nu$ as $X_u$. -/
theorem IsLawConsistentFamily.identDistrib {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    {T : Set ℝ} {ν : Measure Ω} {X : T → Ω → M} {ρ s τ : T}
    {_hρ : IsLeast (T : Set ℝ) ρ} {_hτ : IsGreatest (T : Set ℝ) τ}
    {hρs : ρ ≤ s} {_hsτ : s ≤ τ}
    {P : (u : TimeWindow T s τ) → RandomPathTransformation Ω M T}
    (hP : IsLawConsistentFamily ν X ρ s τ _hρ _hτ hρs _hsτ P) (u : TimeWindow T s τ) :
    IdentDistrib (evalProjection (P u) X hρs) (X u.toHorizon) ν ν :=
  (hP u).2.comp measurable_snd

/-- Remark 2.5 (final sentence): when $s = \rho$, a law-consistent family
$\mathcal{P}^{(\rho,\rho)}$ generates the joint law with $X_\rho$ and the marginal law of
$X_t$ for every $t \in \mathbb{T}$ from the initial state $X_\rho$. -/
theorem IsLawConsistentFamily.initial_identDistrib {Ω M : Type*} [MeasurableSpace Ω]
    [MeasurableSpace M] {T : Set ℝ} {ν : Measure Ω} {X : T → Ω → M} {ρ τ : T}
    {hρ : IsLeast (T : Set ℝ) ρ} {hτ : IsGreatest (T : Set ℝ) τ} {_hρτ : ρ ≤ τ}
    {P : (u : TimeWindow T ρ τ) → RandomPathTransformation Ω M T}
    (hP : IsLawConsistentFamily ν X ρ ρ τ hρ hτ le_rfl _hρτ P) (t : T) :
    IdentDistrib
      (fun ω ↦ (X ρ ω, evalProjection (P ⟨t.1, hρ.2 t.2, hτ.2 t.2, t.2⟩) X
        (le_rfl : ρ ≤ ρ) ω))
      (fun ω ↦ (X ρ ω, X t ω)) ν ν ∧
    IdentDistrib (evalProjection (P ⟨t.1, hρ.2 t.2, hτ.2 t.2, t.2⟩) X (le_rfl : ρ ≤ ρ))
      (X t) ν ν := by
  let u : TimeWindow T ρ τ := ⟨t.1, hρ.2 t.2, hτ.2 t.2, t.2⟩
  refine ⟨?_, hP.identDistrib u⟩
  have hmeas : Measurable (fun p : SegmentPath M T ρ ρ × M ↦
      (p.1 (TimeWindow.leftEndpoint le_rfl), p.2)) :=
    ((measurable_pi_apply (TimeWindow.leftEndpoint le_rfl)).comp measurable_fst).prodMk
      measurable_snd
  exact (hP u).2.comp hmeas

/-- Non-vacuity witness for `IsLawConsistentFamily` on $\mathbb{T} = \{0, 1\} \subset \mathbb{R}_+$
and $\Omega = \mathbb{M} = \mathrm{Bool}$ under the symmetric Bernoulli measure. -/
theorem isLawConsistentFamily_witness :
    let T : Set ℝ := {0, 1}
    let ρ : T := ⟨0, by simp [T]⟩
    let τ : T := ⟨1, by simp [T]⟩
    let hρ : IsLeast T ρ := ⟨ρ.2, fun x hx ↦ by
      rcases hx with rfl | rfl <;> norm_num⟩
    let hτ : IsGreatest T τ := ⟨τ.2, fun x hx ↦ by
      rcases hx with rfl | rfl <;> norm_num⟩
    let X : T → Bool → Bool := fun t ω ↦ if t.1 = 0 then false else ω
    let ν : Measure Bool := Measure.dirac true + Measure.dirac false
    let P : (u : TimeWindow T ρ τ) → RandomPathTransformation Bool Bool T :=
      fun u ω lam ↦ singletonPath u.toHorizon (if u.1 = 0 then evalAtEnd lam else !ω)
    IsLawConsistentFamily ν X ρ ρ τ hρ hτ le_rfl (show (ρ : ℝ) ≤ τ by norm_num) P := by
  intro T ρ τ hρ hτ X ν P u
  refine ⟨⟨le_rfl, le_rfl, fun _ ↦ ⟨le_rfl, le_rfl, fun _ _ _ _ ↦ rfl⟩⟩, ?_⟩
  let f : Bool → SegmentPath Bool T ρ ρ × Bool := fun ω ↦
    (restrictSegment (fun a ↦ X a ω) ρ ρ, evalProjection (P u) X (le_rfl : ρ ≤ ρ) ω)
  let g : Bool → SegmentPath Bool T ρ ρ × Bool := fun ω ↦
    (restrictSegment (fun a ↦ X a ω) ρ ρ, X u.toHorizon ω)
  have hf : Measurable f := measurable_of_countable f
  have hg : Measurable g := measurable_of_countable g
  refine ⟨hf.aemeasurable, hg.aemeasurable, ?_⟩
  have hseg : ∀ ω : Bool, restrictSegment (fun a ↦ X a ω) ρ ρ = fun _ ↦ false := by
    intro ω
    funext a
    have ha0 : a.1 = 0 := le_antisymm a.2.2.1 a.2.1
    simp [restrictSegment, X, TimeWindow.toHorizon, ha0]
  change Measure.map f (Measure.dirac true + Measure.dirac false) =
    Measure.map g (Measure.dirac true + Measure.dirac false)
  rw [Measure.map_add _ _ hf, Measure.map_add _ _ hg,
    Measure.map_dirac' hf, Measure.map_dirac' hf,
    Measure.map_dirac' hg, Measure.map_dirac' hg]
  by_cases hu : u.1 = 0
  · have hfg : ∀ ω, f ω = g ω := by
      intro ω
      simp [f, g, evalProjection, P, hu, X, TimeWindow.toHorizon, ρ]
    rw [hfg true, hfg false]
  · have hu1 : u.1 = 1 := by
      rcases u.2.2.2 with h0 | h1
      · exact False.elim (hu h0)
      · exact h1
    have htf : f true = g false := by
      ext x
      · simp [f, g, hseg]
      · simp [f, g, evalProjection, P, hu1, X, TimeWindow.toHorizon]
    have hft : f false = g true := by
      ext x
      · simp [f, g, hseg]
      · simp [f, g, evalProjection, P, hu1, X, TimeWindow.toHorizon]
    rw [htf, hft, add_comm]

end PathTransformations

end Papers.arxiv_2509_19491
