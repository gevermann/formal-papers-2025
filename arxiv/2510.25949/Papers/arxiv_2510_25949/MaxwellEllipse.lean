module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Şahin Koçak, "Fractals as Sculptures",
   arXiv:2510.25949, https://arxiv.org/abs/2510.25949. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Attractor.Continuity
public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson

/-!
# Invariant Multi-Foci Maxwell Ellipses and Nested IFS Attractors

This module formalizes the general metric-space results of Şahin Koçak, *Fractals as
Sculptures* (`FractalsAsSculptures.tex`, `arXiv:2510.25949`),
building directly on `PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson` and
`PaperLib.Dynamics.Attractor.Continuity`:

1. **Nested IFS "Sculpture" Representation**: if a finite nonempty hyperbolic iterated function
   system $w : \iota \to X \to X$ on a nonempty complete metric space $X$ admits a nonempty
   compact set $B$ forward-invariant under every $w_i$ (equivalently $\mathcal{H}_w(B) \le B$),
   then the Hutchinson iterates $\mathcal{H}_w^{[n]}(B)$ form a decreasing sequence whose
   intersection $\bigcap_{n \ge 0} \mathcal{H}_w^{[n]}(B)$ coincides with the unique attractor
   (and hence the Hausdorff limit). Moreover, every fixed point of a branch $w_i$ lies in the
   attractor.
2. **Multi-foci Maxwell Ellipses and Existence of Compact Invariant Sets**: for a finite nonempty
   family of points $a : \iota \to X$ in a pseudometric space $X$ and a bound $M \in \mathbb{R}$,
   the multi-foci Maxwell ellipse $\{x \in X \mid \sum_{j \in \iota} d(x, a_j) \le M\}$
   is closed and bounded, hence compact whenever $X$ is boundedly compact (`ProperSpace X`).
   Given strict contractions $f_i : X \to X$ with contraction ratios $r_i < 1$ and fixed points
   $a_i$, taking $\lambda = \max_i r_i$, $D = \max_i \sum_j d(a_i, a_j)$, and
   $M = \frac{1+\lambda}{1-\lambda} D$ produces a nonempty compact multi-foci Maxwell ellipse
   forward-invariant under every $f_i$.

## Main declarations

- `Papers.arxiv_2510_25949.existsUnique_attractor_of_forall_exists_contractingWith`,
  `Papers.arxiv_2510_25949.iterate_hutchinsonOp_succ_le`,
  `Papers.arxiv_2510_25949.antitone_iterate_hutchinsonOp`,
  `Papers.arxiv_2510_25949.hutchinsonOp_le_iff_forall_mapsTo`,
  `Papers.arxiv_2510_25949.iInterNonemptyCompacts_iterate_hutchinsonOp_eq_attractor`,
  `Papers.arxiv_2510_25949.iInter_coe_iterate_hutchinsonOp_eq_attractor`,
  `Papers.arxiv_2510_25949.tendsto_hausdorffDist_iterate_hutchinsonOp_iInter`,
  `Papers.arxiv_2510_25949.tendsto_hausdorffDist_iterate_hutchinsonOp_attractor`,
  `Papers.arxiv_2510_25949.mem_attractor_of_isFixedPt`:
  unique attractor existence, decreasing Hutchinson iteration, nested-intersection and
  Hausdorff-limit identification with the attractor, and branch fixed-point membership.
- `Papers.arxiv_2510_25949.maxwellEllipse`,
  `Papers.arxiv_2510_25949.isClosed_maxwellEllipse`,
  `Papers.arxiv_2510_25949.isBounded_maxwellEllipse`,
  `Papers.arxiv_2510_25949.isCompact_maxwellEllipse`,
  `Papers.arxiv_2510_25949.maxwellEllipseCompacts`:
  multi-foci Maxwell ellipses in pseudometric and proper metric spaces.
- `Papers.arxiv_2510_25949.maxwellInvariantRadius`,
  `Papers.arxiv_2510_25949.mapsTo_maxwellEllipse_of_contractingWith`,
  `Papers.arxiv_2510_25949.mapsTo_maxwellEllipse_maxwellInvariantRadius`,
  `Papers.arxiv_2510_25949.invariantMaxwellCompacts`,
  `Papers.arxiv_2510_25949.exists_invariant_nonemptyCompacts`,
  `Papers.arxiv_2510_25949.exists_nonempty_isCompact_mapsTo`,
  `Papers.arxiv_2510_25949.exists_invariant_nonemptyCompacts_of_isHyperbolicIFS`,
  `Papers.arxiv_2510_25949.exists_sculpture_nonemptyCompacts`:
  invariant multi-foci Maxwell ellipse construction and existence of compact invariant subspaces on
  proper metric spaces whose nested Hutchinson iterates intersect to the IFS attractor.

## Source correspondence

- Abstract (`lines 25–29`) & Introduction (`lines 80–104`):
  `Papers.arxiv_2510_25949.existsUnique_attractor_of_forall_exists_contractingWith`,
  `Papers.arxiv_2510_25949.iterate_hutchinsonOp_succ_le`,
  `Papers.arxiv_2510_25949.antitone_iterate_hutchinsonOp`,
  `Papers.arxiv_2510_25949.hutchinsonOp_le_iff_forall_mapsTo`,
  `Papers.arxiv_2510_25949.iInterNonemptyCompacts_iterate_hutchinsonOp_eq_attractor`,
  `Papers.arxiv_2510_25949.iInter_coe_iterate_hutchinsonOp_eq_attractor`,
  `Papers.arxiv_2510_25949.tendsto_hausdorffDist_iterate_hutchinsonOp_iInter`,
  `Papers.arxiv_2510_25949.tendsto_hausdorffDist_iterate_hutchinsonOp_attractor`,
  `Papers.arxiv_2510_25949.exists_sculpture_nonemptyCompacts`,
  `Papers.arxiv_2510_25949.exists_sculpture_nonemptyCompacts_of_exists_contractingWith`.
- Multi-foci Maxwell ellipse (`lines 106–112`) & Proposition 1 (`lines 123–157`):
  `Papers.arxiv_2510_25949.maxwellEllipse`,
  `Papers.arxiv_2510_25949.maxwellEllipseCompacts`,
  `Papers.arxiv_2510_25949.maxwellInvariantRadius`,
  `Papers.arxiv_2510_25949.mapsTo_maxwellEllipse_of_contractingWith`,
  `Papers.arxiv_2510_25949.mapsTo_maxwellEllipse_maxwellInvariantRadius`,
  `Papers.arxiv_2510_25949.invariantMaxwellCompacts`,
  `Papers.arxiv_2510_25949.exists_invariant_nonemptyCompacts_of_contractingWith`,
  `Papers.arxiv_2510_25949.exists_invariant_nonemptyCompacts`,
  `Papers.arxiv_2510_25949.exists_nonempty_isCompact_mapsTo`,
  `Papers.arxiv_2510_25949.exists_invariant_nonemptyCompacts_of_isHyperbolicIFS`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_25949

open Dynamics Filter Function Metric Set TopologicalSpace
open scoped NNReal Topology

/-! ### Nested Hutchinson iteration and the Sculpture intersection theorem -/

section NestedHutchinson

variable {ι X : Type*}

/-- If $B \in \mathcal{K}(X)$ satisfies $\mathcal{H}_w(B) \le B$ for a finite nonempty family of
continuous maps $w : \iota \to X \to X$, then the Hutchinson iterates are step-decreasing:
$\mathcal{H}_w^{[n+1]}(B) \le \mathcal{H}_w^{[n]}(B)$ for all $n \in \mathbb{N}$. -/
theorem iterate_hutchinsonOp_succ_le [TopologicalSpace X] [Finite ι] [Nonempty ι]
    {w : ι → X → X} (hw : ∀ i : ι, Continuous (w i)) {B : NonemptyCompacts X}
    (hB : hutchinsonOp w hw B ≤ B) (n : ℕ) :
    (hutchinsonOp w hw)^[n + 1] B ≤ (hutchinsonOp w hw)^[n] B := by
  induction n with
  | zero => simpa using hB
  | succ n ih =>
    conv_lhs => rw [Function.iterate_succ_apply']
    conv_rhs => rw [Function.iterate_succ_apply']
    exact hutchinsonOp_mono w hw ih

/-- If $B \in \mathcal{K}(X)$ satisfies $\mathcal{H}_w(B) \le B$, then the sequence of Hutchinson
iterates $n \mapsto \mathcal{H}_w^{[n]}(B)$ is antitone in $\mathcal{K}(X)$. -/
theorem antitone_iterate_hutchinsonOp [TopologicalSpace X] [Finite ι] [Nonempty ι]
    {w : ι → X → X} (hw : ∀ i : ι, Continuous (w i)) {B : NonemptyCompacts X}
    (hB : hutchinsonOp w hw B ≤ B) :
    Antitone fun n : ℕ ↦ (hutchinsonOp w hw)^[n] B :=
  antitone_nat_of_succ_le (iterate_hutchinsonOp_succ_le hw hB)

/-- If every branch $w_i$ maps $B \in \mathcal{K}(X)$ into $B$, then the Hutchinson iterates are
step-decreasing: $\mathcal{H}_w^{[n+1]}(B) \le \mathcal{H}_w^{[n]}(B)$ for all $n \in \mathbb{N}$.
-/
theorem iterate_hutchinsonOp_succ_le_of_mapsTo [TopologicalSpace X] [Finite ι] [Nonempty ι]
    {w : ι → X → X} (hw : ∀ i : ι, Continuous (w i)) {B : NonemptyCompacts X}
    (hB : ∀ i : ι, MapsTo (w i) (B : Set X) (B : Set X)) (n : ℕ) :
    (hutchinsonOp w hw)^[n + 1] B ≤ (hutchinsonOp w hw)^[n] B :=
  iterate_hutchinsonOp_succ_le hw (hutchinsonOp_le_of_mapsTo w hw hB) n

/-- If every branch $w_i$ maps $B \in \mathcal{K}(X)$ into $B$, then $n \mapsto
\mathcal{H}_w^{[n]}(B)$ is antitone in $\mathcal{K}(X)$. -/
theorem antitone_iterate_hutchinsonOp_of_mapsTo [TopologicalSpace X] [Finite ι] [Nonempty ι]
    {w : ι → X → X} (hw : ∀ i : ι, Continuous (w i)) {B : NonemptyCompacts X}
    (hB : ∀ i : ι, MapsTo (w i) (B : Set X) (B : Set X)) :
    Antitone fun n : ℕ ↦ (hutchinsonOp w hw)^[n] B :=
  antitone_iterate_hutchinsonOp hw (hutchinsonOp_le_of_mapsTo w hw hB)

/-- Branch-wise forward invariance is equivalent to $\mathcal{H}_w(B) \le B$. -/
theorem hutchinsonOp_le_iff_forall_mapsTo [TopologicalSpace X] [Finite ι] [Nonempty ι]
    (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i)) (B : NonemptyCompacts X) :
    hutchinsonOp w hw B ≤ B ↔ ∀ i : ι, MapsTo (w i) (B : Set X) (B : Set X) :=
  ⟨fun hB i _ hx ↦ hB (image_subset_hutchinsonOp w hw B i (mem_image_of_mem _ hx)),
    hutchinsonOp_le_of_mapsTo w hw⟩

/-- For any finite nonempty hyperbolic IFS $w$ on a metric space $X$ and any
$B \in \mathcal{K}(X)$ satisfying $\mathcal{H}_w(B) \le B$, the Hausdorff distance between
$\mathcal{H}_w^{[n]}(B)$ and the nested intersection $\bigcap_{m \in \mathbb{N}}
\mathcal{H}_w^{[m]}(B)$ converges to $0$. -/
theorem tendsto_hausdorffDist_iterate_hutchinsonOp_iInter [MetricSpace X]
    [Finite ι] [Nonempty ι] {w : ι → X → X} (hw : IsHyperbolicIFS w) {B : NonemptyCompacts X}
    (hB : hutchinsonOp w hw.continuous B ≤ B) :
    Tendsto (fun n : ℕ ↦ Metric.hausdorffDist
        ((hutchinsonOp w hw.continuous)^[n] B : Set X)
        (⋂ m : ℕ, ((hutchinsonOp w hw.continuous)^[m] B : Set X)))
      atTop (𝓝 0) :=
  tendsto_hausdorffDist_antitone_nonemptyCompacts_iInter
    (fun n ↦ (hutchinsonOp w hw.continuous)^[n] B)
    (fun n ↦ iterate_hutchinsonOp_succ_le hw.continuous hB n)

section CompleteMetric

variable [MetricSpace X] [CompleteSpace X] [Nonempty X] [Finite ι] [Nonempty ι]

/-- For a finite nonempty hyperbolic IFS $w$ on a nonempty complete metric space $X$ and any
$B \in \mathcal{K}(X)$ with $\mathcal{H}_w(B) \le B$, the nested intersection
`iInterNonemptyCompacts` of the decreasing sequence $\mathcal{H}_w^{[n]}(B)$ equals the unique
attractor `hw.attractor`. -/
theorem iInterNonemptyCompacts_iterate_hutchinsonOp_eq_attractor
    {w : ι → X → X} (hw : IsHyperbolicIFS w) {B : NonemptyCompacts X}
    (hB : hutchinsonOp w hw.continuous B ≤ B) :
    iInterNonemptyCompacts (fun n ↦ (hutchinsonOp w hw.continuous)^[n] B)
        (fun n ↦ iterate_hutchinsonOp_succ_le hw.continuous hB n) =
      hw.attractor := by
  refine tendsto_nhds_unique (tendsto_antitone_nonemptyCompacts_iInter
    (fun n ↦ (hutchinsonOp w hw.continuous)^[n] B)
    (fun n ↦ iterate_hutchinsonOp_succ_le hw.continuous hB n)) ?_
  exact tendsto_iterate_hutchinsonOp hw B

/-- Set-level nested-intersection identity: for a finite nonempty hyperbolic IFS $w$ on a nonempty
complete metric space $X$ and any $B \in \mathcal{K}(X)$ with $\mathcal{H}_w(B) \le B$,
$\bigcap_{n \in \mathbb{N}} \mathcal{H}_w^{[n]}(B) = G$, where $G$ is the attractor. -/
theorem iInter_coe_iterate_hutchinsonOp_eq_attractor
    {w : ι → X → X} (hw : IsHyperbolicIFS w) {B : NonemptyCompacts X}
    (hB : hutchinsonOp w hw.continuous B ≤ B) :
    (⋂ n : ℕ, ((hutchinsonOp w hw.continuous)^[n] B : Set X)) = (hw.attractor : Set X) := by
  rw [← coe_iInterNonemptyCompacts (fun n ↦ (hutchinsonOp w hw.continuous)^[n] B)
    (fun n ↦ iterate_hutchinsonOp_succ_le hw.continuous hB n),
    iInterNonemptyCompacts_iterate_hutchinsonOp_eq_attractor hw hB]

/-- Set-level nested-intersection identity from branch-wise invariance: if $w_i(B) \subseteq B$ for
every $i \in \iota$, then $\bigcap_{n \in \mathbb{N}} \mathcal{H}_w^{[n]}(B)$ equals the IFS
attractor. -/
theorem iInter_coe_iterate_hutchinsonOp_eq_attractor_of_mapsTo
    {w : ι → X → X} (hw : IsHyperbolicIFS w) {B : NonemptyCompacts X}
    (hB : ∀ i : ι, MapsTo (w i) (B : Set X) (B : Set X)) :
    (⋂ n : ℕ, ((hutchinsonOp w hw.continuous)^[n] B : Set X)) = (hw.attractor : Set X) :=
  iInter_coe_iterate_hutchinsonOp_eq_attractor hw (hutchinsonOp_le_of_mapsTo w hw.continuous hB)

/-- For any finite nonempty hyperbolic IFS $w$ on a nonempty complete metric space $X$ and any
$B \in \mathcal{K}(X)$, the Hausdorff distance between $\mathcal{H}_w^{[n]}(B)$ and the unique
attractor `hw.attractor` converges to $0$. -/
theorem tendsto_hausdorffDist_iterate_hutchinsonOp_attractor
    {w : ι → X → X} (hw : IsHyperbolicIFS w) (B : NonemptyCompacts X) :
    Tendsto (fun n : ℕ ↦ Metric.hausdorffDist
        ((hutchinsonOp w hw.continuous)^[n] B : Set X) (hw.attractor : Set X))
      atTop (𝓝 0) :=
  (tendsto_iff_dist_tendsto_zero.mp (tendsto_iterate_hutchinsonOp hw B)).congr fun _ ↦
    TopologicalSpace.NonemptyCompacts.dist_eq

/-- Any fixed point $x \in X$ of an individual branch $w_i$ of a finite nonempty hyperbolic IFS
belongs to the attractor `hw.attractor`. -/
theorem mem_attractor_of_isFixedPt {w : ι → X → X} (hw : IsHyperbolicIFS w)
    {i : ι} {x : X} (hx : IsFixedPt (w i) x) :
    x ∈ (hw.attractor : Set X) := by
  let B₀ : NonemptyCompacts X := {x}
  have hmem : ∀ n : ℕ, x ∈ ((hutchinsonOp w hw.continuous)^[n] B₀ : Set X) := by
    intro n
    induction n with
    | zero => simp [B₀]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact image_subset_hutchinsonOp w hw.continuous ((hutchinsonOp w hw.continuous)^[n] B₀) i
        ⟨x, ih, hx.eq⟩
  rw [mem_iff_infEDist_zero_of_closed hw.attractor.isCompact.isClosed]
  have htend0 :
      Tendsto (fun n : ℕ ↦ edist ((hutchinsonOp w hw.continuous)^[n] B₀) hw.attractor)
        atTop (𝓝 0) :=
    ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦
      (EMetric.tendsto_nhds.mp (tendsto_iterate_hutchinsonOp hw B₀) ε hε).mono fun _ hn ↦ hn.le
  refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend0 fun n ↦ ?_) zero_le
  rw [NonemptyCompacts.edist_eq]
  exact infEDist_le_hausdorffEDist_of_mem (hmem n)

end CompleteMetric

end NestedHutchinson

/-! ### Multi-foci Maxwell ellipses and existence of compact invariant subspaces -/

section MaxwellEllipse

variable {ι X : Type*}

/-- The multi-foci Maxwell ellipse with focal points $a : \iota \to X$ and distance-sum bound
$M \in \mathbb{R}$, defined as $\{x \in X \mid \sum_{j \in \iota} d(x, a_j) \le M\}$. -/
def maxwellEllipse [PseudoMetricSpace X] [Fintype ι] (a : ι → X) (M : ℝ) : Set X :=
  {x : X | ∑ j : ι, dist x (a j) ≤ M}

/-- Definitional equality for `Papers.arxiv_2510_25949.maxwellEllipse`. -/
lemma maxwellEllipse_def [PseudoMetricSpace X] [Fintype ι] (a : ι → X) (M : ℝ) :
    maxwellEllipse a M = {x : X | ∑ j : ι, dist x (a j) ≤ M} := by
  rfl

/-- Membership characterization for `Papers.arxiv_2510_25949.maxwellEllipse`. -/
@[simp, grind =]
lemma mem_maxwellEllipse_iff [PseudoMetricSpace X] [Fintype ι] {a : ι → X} {M : ℝ} {x : X} :
    x ∈ maxwellEllipse a M ↔ ∑ j : ι, dist x (a j) ≤ M :=
  Iff.rfl

/-- Every multi-foci Maxwell ellipse in a pseudometric space is closed. -/
theorem isClosed_maxwellEllipse [PseudoMetricSpace X] [Fintype ι] (a : ι → X) (M : ℝ) :
    IsClosed (maxwellEllipse a M) := by
  have hcont : Continuous fun x : X ↦ ∑ j : ι, dist x (a j) :=
    by fun_prop
  exact isClosed_le hcont continuous_const

/-- For any chosen focus $a_{i_0}$, the multi-foci Maxwell ellipse `maxwellEllipse a M` is
contained in the closed ball $\overline{B}(a_{i_0}, M)$. -/
theorem maxwellEllipse_subset_closedBall [PseudoMetricSpace X] [Fintype ι]
    (a : ι → X) (M : ℝ) (i₀ : ι) :
    maxwellEllipse a M ⊆ closedBall (a i₀) M := by
  intro x hx
  rw [mem_closedBall]
  calc dist x (a i₀) ≤ ∑ j : ι, dist x (a j) :=
        Finset.single_le_sum (fun j _ ↦ dist_nonneg) (Finset.mem_univ i₀)
    _ ≤ M := mem_maxwellEllipse_iff.mp hx

/-- Over a nonempty finite focal set $\iota$, every multi-foci Maxwell ellipse is bounded. -/
theorem isBounded_maxwellEllipse [PseudoMetricSpace X] [Fintype ι] [Nonempty ι]
    (a : ι → X) (M : ℝ) :
    Bornology.IsBounded (maxwellEllipse a M) :=
  let ⟨i₀⟩ := ‹Nonempty ι›
  isBounded_closedBall.subset (maxwellEllipse_subset_closedBall a M i₀)

/-- In a boundedly compact (`ProperSpace`) pseudometric space, every multi-foci Maxwell ellipse
over a finite nonempty focal set $\iota$ is compact. -/
theorem isCompact_maxwellEllipse [PseudoMetricSpace X] [ProperSpace X] [Fintype ι] [Nonempty ι]
    (a : ι → X) (M : ℝ) :
    IsCompact (maxwellEllipse a M) :=
  isCompact_of_isClosed_isBounded (isClosed_maxwellEllipse a M) (isBounded_maxwellEllipse a M)

/-- Over a finite focal set $\iota$, a multi-foci Maxwell ellipse with strictly negative radius
$M < 0$ is empty. -/
theorem maxwellEllipse_eq_empty_of_lt_zero [PseudoMetricSpace X] [Fintype ι] (a : ι → X)
    {M : ℝ} (hM : M < 0) :
    maxwellEllipse a M = ∅ := by
  ext x
  simp only [mem_maxwellEllipse_iff, mem_empty_iff_false, iff_false, not_le]
  exact hM.trans_le (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)

/-- A focal point $a_i$ belongs to `maxwellEllipse a M` whenever $\sum_j d(a_i, a_j) \le M$. -/
lemma focus_mem_maxwellEllipse [PseudoMetricSpace X] [Fintype ι] {a : ι → X} {M : ℝ} {i : ι}
    (hi : ∑ j : ι, dist (a i) (a j) ≤ M) :
    a i ∈ maxwellEllipse a M :=
  hi

/-- Packages a nonempty multi-foci Maxwell ellipse in a proper metric space as an element of
`TopologicalSpace.NonemptyCompacts X`. -/
def maxwellEllipseCompacts [MetricSpace X] [ProperSpace X] [Fintype ι] [Nonempty ι]
    (a : ι → X) (M : ℝ) (hne : (maxwellEllipse a M).Nonempty) : NonemptyCompacts X :=
  ⟨⟨maxwellEllipse a M, isCompact_maxwellEllipse a M⟩, hne⟩

/-- Definitional equality for `Papers.arxiv_2510_25949.maxwellEllipseCompacts`. -/
lemma maxwellEllipseCompacts_def [MetricSpace X] [ProperSpace X] [Fintype ι] [Nonempty ι]
    (a : ι → X) (M : ℝ) (hne : (maxwellEllipse a M).Nonempty) :
    maxwellEllipseCompacts a M hne =
      ⟨⟨maxwellEllipse a M, isCompact_maxwellEllipse a M⟩, hne⟩ := by
  rfl

/-- Coercion of `Papers.arxiv_2510_25949.maxwellEllipseCompacts` to `Set X`. -/
@[simp, norm_cast, grind =]
lemma coe_maxwellEllipseCompacts [MetricSpace X] [ProperSpace X] [Fintype ι] [Nonempty ι]
    (a : ι → X) (M : ℝ) (hne : (maxwellEllipse a M).Nonempty) :
    (maxwellEllipseCompacts a M hne : Set X) = maxwellEllipse a M := by
  rfl

/-- Membership characterization for `Papers.arxiv_2510_25949.maxwellEllipseCompacts`. -/
@[simp, grind =]
lemma mem_maxwellEllipseCompacts [MetricSpace X] [ProperSpace X] [Fintype ι] [Nonempty ι]
    (a : ι → X) (M : ℝ) (hne : (maxwellEllipse a M).Nonempty) {x : X} :
    x ∈ maxwellEllipseCompacts a M hne ↔ ∑ j : ι, dist x (a j) ≤ M :=
  Iff.rfl

end MaxwellEllipse

section InvariantConstruction

variable {ι X : Type*}

/-- The invariant Maxwell distance-sum threshold
$M = \frac{1 + \lambda}{1 - \lambda} D$, where $\lambda = \max_{i \in \iota} r_i$ and
$D = \max_{i \in \iota} \sum_{j \in \iota} d(a_i, a_j)$. -/
noncomputable def maxwellInvariantRadius [PseudoMetricSpace X] [Fintype ι] [Nonempty ι]
    (r : ι → ℝ≥0) (a : ι → X) : ℝ :=
  let lam : ℝ := ((Finset.univ.sup' Finset.univ_nonempty r : ℝ≥0) : ℝ)
  let D : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ j : ι, dist (a i) (a j)
  ((1 + lam) / (1 - lam)) * D

/-- Definitional equality for `Papers.arxiv_2510_25949.maxwellInvariantRadius`. -/
lemma maxwellInvariantRadius_def [PseudoMetricSpace X] [Fintype ι] [Nonempty ι]
    (r : ι → ℝ≥0) (a : ι → X) :
    maxwellInvariantRadius r a =
      ((1 + ((Finset.univ.sup' Finset.univ_nonempty r : ℝ≥0) : ℝ)) /
          (1 - ((Finset.univ.sup' Finset.univ_nonempty r : ℝ≥0) : ℝ))) *
        (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ j : ι, dist (a i) (a j)) := by
  rfl

private lemma sup'_lt_one_of_forall_lt_one [Fintype ι] [Nonempty ι] {r : ι → ℝ≥0}
    (hr : ∀ i : ι, r i < 1) :
    ((Finset.univ.sup' Finset.univ_nonempty r : ℝ≥0) : ℝ) < 1 := by
  exact_mod_cast (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hr i

private lemma one_sub_sup'_pos [Fintype ι] [Nonempty ι] {r : ι → ℝ≥0}
    (hr : ∀ i : ι, r i < 1) :
    0 < 1 - ((Finset.univ.sup' Finset.univ_nonempty r : ℝ≥0) : ℝ) :=
  sub_pos.mpr (sup'_lt_one_of_forall_lt_one hr)

private lemma focalSum_nonneg [PseudoMetricSpace X] [Fintype ι] [Nonempty ι] (a : ι → X) :
    0 ≤ Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ j : ι, dist (a i) (a j) :=
  let ⟨i₀⟩ := ‹Nonempty ι›
  le_trans (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
    (Finset.le_sup' (fun i ↦ ∑ j : ι, dist (a i) (a j)) (Finset.mem_univ i₀))

/-- When every contraction ratio satisfies $r_i < 1$, the invariant Maxwell radius
`Papers.arxiv_2510_25949.maxwellInvariantRadius r a` is nonnegative. -/
theorem maxwellInvariantRadius_nonneg [PseudoMetricSpace X] [Fintype ι] [Nonempty ι]
    {r : ι → ℝ≥0} (hr : ∀ i : ι, r i < 1) (a : ι → X) :
    0 ≤ maxwellInvariantRadius r a := by
  rw [maxwellInvariantRadius_def]
  have hden : 0 < 1 - ((Finset.univ.sup' Finset.univ_nonempty r : ℝ≥0) : ℝ) :=
    one_sub_sup'_pos hr
  have hnum : 0 ≤ 1 + ((Finset.univ.sup' Finset.univ_nonempty r : ℝ≥0) : ℝ) :=
    add_nonneg zero_le_one (NNReal.coe_nonneg _)
  exact mul_nonneg (div_nonneg hnum hden.le) (focalSum_nonneg a)

/-- When every ratio satisfies $r_i < 1$, each focal distance sum $\sum_j d(a_i, a_j)$ is at most
`Papers.arxiv_2510_25949.maxwellInvariantRadius r a`. -/
theorem focus_sum_le_maxwellInvariantRadius [PseudoMetricSpace X] [Fintype ι] [Nonempty ι]
    {r : ι → ℝ≥0} (hr : ∀ i : ι, r i < 1) (a : ι → X) (i : ι) :
    ∑ j : ι, dist (a i) (a j) ≤ maxwellInvariantRadius r a := by
  rw [maxwellInvariantRadius_def]
  set lam : ℝ := ((Finset.univ.sup' Finset.univ_nonempty r : ℝ≥0) : ℝ)
  set D : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k ↦ ∑ j : ι, dist (a k) (a j)
  have hden : 0 < 1 - lam := one_sub_sup'_pos hr
  have hone_le : 1 ≤ (1 + lam) / (1 - lam) := by
    rw [le_div_iff₀ hden, one_mul]
    linarith [NNReal.coe_nonneg (Finset.univ.sup' Finset.univ_nonempty r)]
  have hDi : ∑ j : ι, dist (a i) (a j) ≤ D :=
    Finset.le_sup' (fun k ↦ ∑ j : ι, dist (a k) (a j)) (Finset.mem_univ i)
  have hD0 : 0 ≤ D := focalSum_nonneg a
  calc ∑ j : ι, dist (a i) (a j) ≤ 1 * D := by simpa using hDi
    _ ≤ ((1 + lam) / (1 - lam)) * D := mul_le_mul_of_nonneg_right hone_le hD0

/-- When $r_i < 1$ for all $i \in \iota$ and $M \ge \mathrm{maxwellInvariantRadius}\, r\, a$, every
focal point $a_i$ lies in `maxwellEllipse a M`, so the Maxwell ellipse is nonempty. -/
theorem focus_mem_maxwellEllipse_of_le [PseudoMetricSpace X] [Fintype ι] [Nonempty ι]
    {r : ι → ℝ≥0} (hr : ∀ i : ι, r i < 1) {a : ι → X} {M : ℝ}
    (hM : maxwellInvariantRadius r a ≤ M) (i : ι) :
    a i ∈ maxwellEllipse a M :=
  focus_mem_maxwellEllipse ((focus_sum_le_maxwellInvariantRadius hr a i).trans hM)

/-- **Forward invariance of the multi-foci Maxwell ellipse**: given contractions $f_i$ on a
nonempty complete metric space $X$ with contraction factors $r_i < 1$ and fixed points $a_i$,
every multi-foci Maxwell ellipse `maxwellEllipse a M` with radius
$M \ge \mathrm{maxwellInvariantRadius}\, r\, a$ is forward-invariant under every $f_i$. -/
theorem mapsTo_maxwellEllipse_of_contractingWith [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [Fintype ι] [Nonempty ι] {r : ι → ℝ≥0} {f : ι → X → X}
    (hf : ∀ i : ι, ContractingWith (r i) (f i)) {M : ℝ}
    (hM : maxwellInvariantRadius r (fun i ↦ (hf i).fixedPoint (f i)) ≤ M) (i : ι) :
    MapsTo (f i) (maxwellEllipse (fun j ↦ (hf j).fixedPoint (f j)) M)
      (maxwellEllipse (fun j ↦ (hf j).fixedPoint (f j)) M) := by
  let a : ι → X := fun j ↦ (hf j).fixedPoint (f j)
  let lam : ℝ≥0 := Finset.univ.sup' Finset.univ_nonempty r
  have hr_lt : ∀ k : ι, r k < 1 := fun k ↦ (hf k).1
  have hden : 0 < 1 - (lam : ℝ) := one_sub_sup'_pos hr_lt
  have hlam0 : 0 ≤ (lam : ℝ) := NNReal.coe_nonneg lam
  have hri : (r i : ℝ) ≤ (lam : ℝ) :=
    NNReal.coe_le_coe.mpr (Finset.le_sup' r (Finset.mem_univ i))
  intro x hx
  rw [mem_maxwellEllipse_iff] at hx ⊢
  have hterm : ∀ j : ι,
      dist (f i x) (a j) ≤ (lam : ℝ) * dist x (a j) + ((lam : ℝ) + 1) * dist (a i) (a j) := by
    intro j
    have hfix : f i (a i) = a i := ((hf i).fixedPoint_isFixedPt).eq
    have hdist_fi : dist (f i x) (a i) ≤ (lam : ℝ) * dist x (a i) := by
      calc dist (f i x) (a i) = dist (f i x) (f i (a i)) := by rw [hfix]
        _ ≤ (r i : ℝ) * dist x (a i) := (hf i).2.dist_le_mul x (a i)
        _ ≤ (lam : ℝ) * dist x (a i) := mul_le_mul_of_nonneg_right hri dist_nonneg
    have htri_x : dist x (a i) ≤ dist x (a j) + dist (a j) (a i) := dist_triangle x (a j) (a i)
    calc dist (f i x) (a j)
        ≤ dist (f i x) (a i) + dist (a i) (a j) := dist_triangle (f i x) (a i) (a j)
      _ ≤ (lam : ℝ) * dist x (a i) + dist (a i) (a j) :=
            add_le_add hdist_fi le_rfl
      _ ≤ (lam : ℝ) * (dist x (a j) + dist (a j) (a i)) + dist (a i) (a j) :=
            add_le_add (mul_le_mul_of_nonneg_left htri_x hlam0) le_rfl
      _ = (lam : ℝ) * dist x (a j) + ((lam : ℝ) + 1) * dist (a i) (a j) := by
            rw [dist_comm (a j) (a i)]
            ring
  set D : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k ↦ ∑ j : ι, dist (a k) (a j)
  have hDi : ∑ j : ι, dist (a i) (a j) ≤ D :=
    Finset.le_sup' (fun k ↦ ∑ j : ι, dist (a k) (a j)) (Finset.mem_univ i)
  have hM_eq : (lam : ℝ) * maxwellInvariantRadius r a + ((lam : ℝ) + 1) * D =
      maxwellInvariantRadius r a := by
    rw [maxwellInvariantRadius_def]
    change (lam : ℝ) * (((1 + (lam : ℝ)) / (1 - (lam : ℝ))) * D) + ((lam : ℝ) + 1) * D =
      ((1 + (lam : ℝ)) / (1 - (lam : ℝ))) * D
    field_simp [hden.ne']
    ring
  have hM_le : (1 - (lam : ℝ)) * maxwellInvariantRadius r a ≤ (1 - (lam : ℝ)) * M :=
    mul_le_mul_of_nonneg_left hM hden.le
  have hM_mul : (lam : ℝ) * M + ((lam : ℝ) + 1) * D ≤ M := by
    linarith [hM_eq, hM_le]
  calc ∑ j : ι, dist (f i x) (a j)
      ≤ ∑ j : ι, ((lam : ℝ) * dist x (a j) + ((lam : ℝ) + 1) * dist (a i) (a j)) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (lam : ℝ) * (∑ j : ι, dist x (a j)) + ((lam : ℝ) + 1) * (∑ j : ι, dist (a i) (a j)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (lam : ℝ) * M + ((lam : ℝ) + 1) * D := by
          gcongr
    _ ≤ M := hM_mul

/-- Exact-threshold forward invariance of the multi-foci Maxwell ellipse: at radius
$M = \mathrm{maxwellInvariantRadius}\, r\, a$, the multi-foci Maxwell ellipse centered at the
branch fixed points $a_j$ is forward-invariant under every contraction $f_i$. -/
theorem mapsTo_maxwellEllipse_maxwellInvariantRadius [MetricSpace X] [CompleteSpace X]
    [Nonempty X] [Fintype ι] [Nonempty ι] {r : ι → ℝ≥0} {f : ι → X → X}
    (hf : ∀ i : ι, ContractingWith (r i) (f i)) (i : ι) :
    let a : ι → X := fun j ↦ (hf j).fixedPoint (f j)
    MapsTo (f i) (maxwellEllipse a (maxwellInvariantRadius r a))
      (maxwellEllipse a (maxwellInvariantRadius r a)) :=
  mapsTo_maxwellEllipse_of_contractingWith hf le_rfl i

/-- Given contractions $f_i : X \to X$ on a nonempty proper metric space $X$, packages the
invariant multi-foci Maxwell ellipse at radius
`Papers.arxiv_2510_25949.maxwellInvariantRadius` as an element of
`TopologicalSpace.NonemptyCompacts X`. -/
noncomputable def invariantMaxwellCompacts [MetricSpace X] [ProperSpace X] [Nonempty X]
    [Fintype ι] [Nonempty ι] {r : ι → ℝ≥0} {f : ι → X → X}
    (hf : ∀ i : ι, ContractingWith (r i) (f i)) : NonemptyCompacts X :=
  let a : ι → X := fun j ↦ (hf j).fixedPoint (f j)
  let i₀ : ι := ‹Nonempty ι›.some
  maxwellEllipseCompacts a (maxwellInvariantRadius r a)
    ⟨a i₀, focus_mem_maxwellEllipse_of_le (fun j ↦ (hf j).1) le_rfl i₀⟩

/-- Definitional equality for `Papers.arxiv_2510_25949.invariantMaxwellCompacts`. -/
lemma invariantMaxwellCompacts_def [MetricSpace X] [ProperSpace X] [Nonempty X]
    [Fintype ι] [Nonempty ι] {r : ι → ℝ≥0} {f : ι → X → X}
    (hf : ∀ i : ι, ContractingWith (r i) (f i)) :
    invariantMaxwellCompacts hf =
      let a : ι → X := fun j ↦ (hf j).fixedPoint (f j)
      let i₀ : ι := ‹Nonempty ι›.some
      maxwellEllipseCompacts a (maxwellInvariantRadius r a)
        ⟨a i₀, focus_mem_maxwellEllipse_of_le (fun j ↦ (hf j).1) le_rfl i₀⟩ := by
  rfl

/-- Coercion of `Papers.arxiv_2510_25949.invariantMaxwellCompacts hf` to `Set X`. -/
@[simp, norm_cast, grind =]
lemma coe_invariantMaxwellCompacts [MetricSpace X] [ProperSpace X] [Nonempty X]
    [Fintype ι] [Nonempty ι] {r : ι → ℝ≥0} {f : ι → X → X}
    (hf : ∀ i : ι, ContractingWith (r i) (f i)) :
    (invariantMaxwellCompacts hf : Set X) =
      maxwellEllipse (fun j ↦ (hf j).fixedPoint (f j))
        (maxwellInvariantRadius r (fun j ↦ (hf j).fixedPoint (f j))) := by
  rfl

/-- Every branch $f_i$ maps `Papers.arxiv_2510_25949.invariantMaxwellCompacts hf` into itself. -/
theorem invariantMaxwellCompacts_mapsTo [MetricSpace X] [ProperSpace X] [Nonempty X]
    [Fintype ι] [Nonempty ι] {r : ι → ℝ≥0} {f : ι → X → X}
    (hf : ∀ i : ι, ContractingWith (r i) (f i)) (i : ι) :
    MapsTo (f i) (invariantMaxwellCompacts hf : Set X) (invariantMaxwellCompacts hf : Set X) :=
  mapsTo_maxwellEllipse_of_contractingWith hf le_rfl i

/-- The Hutchinson operator maps `Papers.arxiv_2510_25949.invariantMaxwellCompacts hf` into
itself: $\mathcal{H}_f(B) \le B$. -/
theorem hutchinsonOp_invariantMaxwellCompacts_le [MetricSpace X] [ProperSpace X] [Nonempty X]
    [Fintype ι] [Nonempty ι] {r : ι → ℝ≥0} {f : ι → X → X}
    (hf : ∀ i : ι, ContractingWith (r i) (f i)) :
    hutchinsonOp f (fun i ↦ (hf i).2.continuous) (invariantMaxwellCompacts hf) ≤
      invariantMaxwellCompacts hf :=
  hutchinsonOp_le_of_mapsTo f (fun i ↦ (hf i).2.continuous) (invariantMaxwellCompacts_mapsTo hf)

end InvariantConstruction

/-! ### Existence of invariant compact sets and Sculpture representation -/

section ExistenceAndSculpture

variable {ι X : Type*}

/-- Every finite family of strict contractions $f_i$ with individual factors $r_i < 1$ on an
extended metric space satisfies `Dynamics.IsHyperbolicIFS`. -/
theorem isHyperbolicIFS_of_forall_exists_contractingWith [EMetricSpace X] [Finite ι]
    {f : ι → X → X} (hf : ∀ i : ι, ∃ r : ℝ≥0, ContractingWith r (f i)) :
    IsHyperbolicIFS f := by
  classical
  cases nonempty_fintype ι
  choose r hr using hf
  refine ⟨Finset.univ.sup r, ?_, fun i ↦ ?_⟩
  · rw [Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr one_ne_zero)]
    exact fun i _ ↦ (hr i).1
  · exact (hr i).2.weaken (Finset.le_sup (Finset.mem_univ i))

/-- Every finite nonempty family of strict contractions $f_i : X \to X$ on a nonempty complete
metric space $X$ admits a unique nonempty compact self-similar attractor
$A = \bigcup_{i \in \iota} f_i(A)$. -/
theorem existsUnique_attractor_of_forall_exists_contractingWith [MetricSpace X] [CompleteSpace X]
    [Nonempty X] [Finite ι] [Nonempty ι] {f : ι → X → X}
    (hf : ∀ i : ι, ∃ r : ℝ≥0, ContractingWith r (f i)) :
    ∃! A : NonemptyCompacts X, (⋃ i : ι, f i '' (A : Set X)) = (A : Set X) := by
  have hifs : IsHyperbolicIFS f := isHyperbolicIFS_of_forall_exists_contractingWith hf
  exact ⟨hifs.attractor, iUnion_image_attractor hifs,
    fun _ hB ↦ eq_attractor_of_iUnion_image_eq hifs hB⟩

/-- For a finite nonempty family of contractions $f_i$ with explicit contraction factors $r_i < 1$
on a nonempty proper metric space $X$, there exists a nonempty compact subset $B \in \mathcal{K}(X)$
such that $f_i(B) \subseteq B$ for every $i \in \iota$. -/
theorem exists_invariant_nonemptyCompacts_of_contractingWith [MetricSpace X] [ProperSpace X]
    [Nonempty X] [Finite ι] [Nonempty ι] {r : ι → ℝ≥0} {f : ι → X → X}
    (hf : ∀ i : ι, ContractingWith (r i) (f i)) :
    ∃ B : NonemptyCompacts X, ∀ i : ι, MapsTo (f i) (B : Set X) (B : Set X) := by
  cases nonempty_fintype ι
  exact ⟨invariantMaxwellCompacts hf, invariantMaxwellCompacts_mapsTo hf⟩

/-- For a finite nonempty family of contractions $f_i : X \to X$ on a nonempty proper metric
space $X$, there exists a nonempty compact subset $B \in \mathcal{K}(X)$ satisfying
$f_i(B) \subseteq B$ for all $i \in \iota$. -/
theorem exists_invariant_nonemptyCompacts [MetricSpace X] [ProperSpace X] [Nonempty X]
    [Finite ι] [Nonempty ι] {f : ι → X → X}
    (hf : ∀ i : ι, ∃ r : ℝ≥0, ContractingWith r (f i)) :
    ∃ B : NonemptyCompacts X, ∀ i : ι, MapsTo (f i) (B : Set X) (B : Set X) := by
  classical
  choose r hr using hf
  exact exists_invariant_nonemptyCompacts_of_contractingWith hr

/-- Set-level existence of an invariant compact subspace: for a finite nonempty family of
contractions $f_i : X \to X$ on a nonempty proper metric space $X$, there exists a nonempty
compact subset $B \subseteq X$ with $f_i(B) \subseteq B$ for all $i \in \iota$. -/
theorem exists_nonempty_isCompact_mapsTo [MetricSpace X] [ProperSpace X] [Nonempty X]
    [Finite ι] [Nonempty ι] {f : ι → X → X}
    (hf : ∀ i : ι, ∃ r : ℝ≥0, ContractingWith r (f i)) :
    ∃ B : Set X, B.Nonempty ∧ IsCompact B ∧ ∀ i : ι, MapsTo (f i) B B := by
  obtain ⟨B, hB⟩ := exists_invariant_nonemptyCompacts hf
  exact ⟨(B : Set X), B.nonempty, B.isCompact, hB⟩

/-- For a finite nonempty hyperbolic IFS $f$ on a nonempty proper metric space $X$, there exists a
nonempty compact subset $B \in \mathcal{K}(X)$ satisfying $f_i(B) \subseteq B$ for all
$i \in \iota$. -/
theorem exists_invariant_nonemptyCompacts_of_isHyperbolicIFS [MetricSpace X] [ProperSpace X]
    [Nonempty X] [Finite ι] [Nonempty ι] {f : ι → X → X} (hf : IsHyperbolicIFS f) :
    ∃ B : NonemptyCompacts X, ∀ i : ι, MapsTo (f i) (B : Set X) (B : Set X) := by
  obtain ⟨r, hr⟩ := hf
  exact exists_invariant_nonemptyCompacts_of_contractingWith (r := fun _ ↦ r)
    fun i ↦ hr.contractingWith i

/-- **Sculpture representation theorem**: for any finite nonempty hyperbolic IFS $f$ on a nonempty
proper metric space $X$, there exists a nonempty compact subset $B \in \mathcal{K}(X)$ invariant
under every $f_i$ (and hence satisfying $\mathcal{H}_f(B) \le B$) whose Hutchinson iterates are
decreasing and intersect to the unique IFS attractor. -/
theorem exists_sculpture_nonemptyCompacts [MetricSpace X] [ProperSpace X]
    [Nonempty X] [Finite ι] [Nonempty ι] {f : ι → X → X} (hf : IsHyperbolicIFS f) :
    ∃ B : NonemptyCompacts X,
      (∀ i : ι, MapsTo (f i) (B : Set X) (B : Set X)) ∧
      hutchinsonOp f hf.continuous B ≤ B ∧
      (∀ n : ℕ,
        ((hutchinsonOp f hf.continuous)^[n + 1] B : Set X) ⊆
          ((hutchinsonOp f hf.continuous)^[n] B : Set X)) ∧
      (⋂ n : ℕ, ((hutchinsonOp f hf.continuous)^[n] B : Set X)) = (hf.attractor : Set X) := by
  obtain ⟨B, hB⟩ := exists_invariant_nonemptyCompacts_of_isHyperbolicIFS hf
  refine ⟨B, hB, hutchinsonOp_le_of_mapsTo f hf.continuous hB, ?_,
    iInter_coe_iterate_hutchinsonOp_eq_attractor_of_mapsTo hf hB⟩
  intro n
  exact iterate_hutchinsonOp_succ_le_of_mapsTo hf.continuous hB n

/-- **Sculpture representation theorem from branch-wise contractions**: for any finite nonempty
family of strict contractions $f_i$ on a nonempty proper metric space $X$, there exists a nonempty
compact invariant subset $B \in \mathcal{K}(X)$ whose decreasing Hutchinson iterates intersect to
the attractor of `isHyperbolicIFS_of_forall_exists_contractingWith hf`. -/
theorem exists_sculpture_nonemptyCompacts_of_exists_contractingWith [MetricSpace X] [ProperSpace X]
    [Nonempty X] [Finite ι] [Nonempty ι] {f : ι → X → X}
    (hf : ∀ i : ι, ∃ r : ℝ≥0, ContractingWith r (f i)) :
    let hifs := isHyperbolicIFS_of_forall_exists_contractingWith hf
    ∃ B : NonemptyCompacts X,
      (∀ i : ι, MapsTo (f i) (B : Set X) (B : Set X)) ∧
      hutchinsonOp f hifs.continuous B ≤ B ∧
      (∀ n : ℕ,
        ((hutchinsonOp f hifs.continuous)^[n + 1] B : Set X) ⊆
          ((hutchinsonOp f hifs.continuous)^[n] B : Set X)) ∧
      (⋂ n : ℕ, ((hutchinsonOp f hifs.continuous)^[n] B : Set X)) = (hifs.attractor : Set X) :=
  exists_sculpture_nonemptyCompacts (isHyperbolicIFS_of_forall_exists_contractingWith hf)

end ExistenceAndSculpture

end Papers.arxiv_2510_25949
