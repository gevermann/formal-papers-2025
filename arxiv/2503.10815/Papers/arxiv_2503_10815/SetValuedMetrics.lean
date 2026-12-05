module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Earnest Akofor, "Set-valued metrics and generalized Hausdorff distances", arXiv:2503.10815
(2026-03-11), https://arxiv.org/abs/2503.10815. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2503_10815.Hyperspace
public import Papers.arxiv_2503_10815.GeneralizedMetrics
public import PaperLib.Topology.MetricSpace.FiniteSubset
public import PaperLib.Topology.EMetricSpace.RectifiableCurve
public import TauCeti.Topology.Path.Variation
public import TauCeti.Topology.MetricSpace.Length

import Mathlib.Topology.Bases
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Set-Valued Metrics, Postmeasures, and Decompositions of $d_H$

Formalizes Section 2 (`Definition PartAlgDfn`, `Definition SVmetdfn`, `Definition SvOpenSetDfn`,
`Example IntSvMetEx`, `Definition svMetrizDfn`, `Definition PostMeasDfn`, `Lemma dHausCompLmm`,
`Definition PostMeasFam`, `Theorem HausDistDec`, `Example PractSvMetEx1`, `Remark PracSvMetRmk`),
the measure-theoretical family in `Question A`, and the $T_1$ separation answer to
`Question GHDQuestion3(i)` from Earnest Akofor, *Set-valued metrics and generalized Hausdorff
distances* (`arXiv:2503.10815`, `2026-03-11`).

## Main declarations

- `PartialAlgebra`: partial algebras $(\Sigma, \preceq, \uplus)$ with minimum element $0_\Sigma$,
  commutativity, weak monotonicity, and strict monotonicity (`PartAlgAx1`–`PartAlgAx5`), with
  instances on `ℝ≥0`, `ℝ≥0∞`, `ULift V`, `HausdorffInterval`, union-closed `⊆`-chains
  (`ChainSetAlgebra`), and function spaces `ℝ → ℝ≥0`.
- `IsSVDistance`, `IsSVPseudometric`, `IsSVQuasimetric`, `IsSVSemimetric`, `IsSVMetric`,
  `IsNontrivialSVMetric`: set-valued metric hierarchy, order-embedding nontriviality, and a
  canonical nontrivial witness into `ℝ → ℝ≥0`.
- `svBall`, `svMetricTopology`, `svMetricTopology_isTopologicalBasis`,
  `t1Space_svMetricTopology`: open $(\varepsilon, d)$-balls, finite-intersection basis, and
  unconditional $T_1$ separation (`Question GHDQuestion3(i)`).
- `symmDiffBall_singleton`, `symmDiffBall_pair_subset`, `symmDiffBall_subset_diff_union`,
  `isChain_iff_partAlgAx5_union`: symmetric-difference ball formulas (`Example IntSvMetEx`) and
  exact chain characterization for `(⊆, ∪)`.
- `IsSVMetrizable`, `isSVMetrizable_of_metrizableSpace`: sv-metrizable spaces and embedding of
  metrizable spaces.
- `IsPostmeasure`, `IsStrictlyMonotonePostmeasure`, `IsSVMetric.isMetricDist_comp_postmeasure`,
  `svMetricTopology_le_metricSpace_comp_postmeasure`, `InPostmeasureFamily`,
  `measureSymmDiffDist_inPostmeasureFamily`: postmeasures, the composition metric and
  topology-comparison lemma (`Lemma dHausCompLmm`), the postmeasure family, and membership of the
  measure-theoretic symmetric-difference distance (`Question A`).
- `HausdorffInterval`, `hausdorffSVMetric`, `hausdorffDist_eq_sSup_svMetric`,
  `hausdorffDist_inPostmeasureFamily`: genuine interval partial algebra on
  $\mathbb{R}_+ = [0, \infty)$ realizing $d_H = \sup \circ d^{sv}$ (`Theorem HausDistDec`).
- `gridY`, `discreteGridSubset`, `minPathLength`, `multipathEDist`,
  `multipathEDist_eq_edist_of_isLengthSpace`: discrete grid approximation into
  `Metric.FiniteSubset X ((k + 1) ^ n)`, path-length additivity over concatenation via
  `Path.eVariationOn_trans`, and length-space recovery (`Example PractSvMetEx1`,
  `Remark PracSvMetRmk`).

## Source correspondence

- `main.tex` (Section 1.3, lines 185–191; Section 2, lines 226–412;
  Section 4, line 654):
  - `Question A` (`InPostmeasureFamily`, `measureSymmDiffDist_inPostmeasureFamily`,
    `hausdorffDist_inPostmeasureFamily`)
  - `\label{PartAlgDfn}` (`PartialAlgebra`, `PartialAlgebra.zero_unique`,
    `PartialAlgebra.uplus_le_uplus_iff`)
  - `\label{SVmetdfn}` (`IsSVDistance`, `IsSVPseudometric`, `IsSVQuasimetric`, `IsSVSemimetric`,
    `IsSVMetric`, `IsNontrivialSVMetric`)
  - `\label{SvOpenSetDfn}`, `\label{SvBallEqn}` (`svBall`, `svMetricTopology`,
    `svMetricTopology_isTopologicalBasis`)
  - `\label{IntSvMetEx}` (`symmDiffBall_singleton`, `symmDiffBall_pair_subset`,
    `symmDiffBall_subset_diff_union`, `isChain_iff_partAlgAx5_union`)
  - `\label{svMetrizDfn}` (`IsSVMetrizable`, `isSVMetrizable_of_metrizableSpace`)
  - `\label{PostMeasDfn}` (`IsPostmeasure`, `IsStrictlyMonotonePostmeasure`)
  - `\label{dHausCompLmm}` (`IsSVMetric.isMetricDist_comp_postmeasure`,
    `svMetricTopology_le_metricSpace_comp_postmeasure`)
  - `\label{PostMeasFam}` (`InPostmeasureFamily`)
  - `\label{HausDistDec}` (`HausdorffInterval`, `hausdorffSVMetric`,
    `hausdorffDist_eq_sSup_svMetric`, `hausdorffDist_inPostmeasureFamily`)
  - `\label{PractSvMetEx1}`, `\label{PracSvMetRmk}` (`gridY`, `discreteGridSubset`,
    `minPathLength`, `multipathEDist`, `multipathEDist_eq_edist_of_isLengthSpace`)
  - `\label{GHDQuestion3}` (partial $T_1$ answer `t1Space_svMetricTopology`)
-/

@[expose] public section

namespace Papers.arxiv_2503_10815

open Filter Metric Set Topology TopologicalSpace
open scoped ENNReal NNReal unitInterval

/-! ### Partial Algebras (`Definition PartAlgDfn`) -/

/-- A partial algebra $(\Sigma, \preceq, \uplus)$ (`Definition PartAlgDfn`): a poset with a
minimum element `zero`, a commutative binary operation `uplus` respecting `≤` (`PartAlgAx4`) and
`<` (`PartAlgAx5`). -/
class PartialAlgebra (V : Type*) extends PartialOrder V where
  /-- The unique minimum element $0_\Sigma = \min(\Sigma)$. -/
  zero : V
  /-- The binary addition-like operation $\uplus : \Sigma \times \Sigma \to \Sigma$. -/
  uplus : V → V → V
  /-- `PartAlgAx1`: $0_\Sigma \preceq E$ for every $E \in \Sigma$. -/
  zero_le : ∀ E : V, zero ≤ E
  /-- `PartAlgAx3`: commutativity $R \uplus S = S \uplus R$. -/
  uplus_comm : ∀ R S : V, uplus R S = uplus S R
  /-- `PartAlgAx4`: monotonicity $R \preceq S \implies R \uplus T \preceq S \uplus T$. -/
  uplus_le_uplus_left : ∀ R S T : V, R ≤ S → uplus R T ≤ uplus S T
  /-- `PartAlgAx5`: strict monotonicity in both arguments. -/
  uplus_lt_uplus : ∀ R S R' S' : V, R < S → R' < S' → uplus R R' < uplus S S'

section PartialAlgebraLemmas

variable {V : Type*} [PartialAlgebra V]

/-- Uniqueness of the minimum element (`Definition PartAlgDfn` footnote 1). -/
theorem PartialAlgebra.zero_unique {E₀ : V} (hE₀ : ∀ E : V, E₀ ≤ E) :
    E₀ = PartialAlgebra.zero :=
  le_antisymm (hE₀ PartialAlgebra.zero) (PartialAlgebra.zero_le E₀)

/-- Right monotonicity of `PartialAlgebra.uplus`. -/
theorem PartialAlgebra.uplus_le_uplus_right (R S T : V) (hST : S ≤ T) :
    PartialAlgebra.uplus R S ≤ PartialAlgebra.uplus R T := by
  rw [PartialAlgebra.uplus_comm R S, PartialAlgebra.uplus_comm R T]
  exact PartialAlgebra.uplus_le_uplus_left S T R hST

/-- Simultaneous weak monotonicity of `PartialAlgebra.uplus`. -/
theorem PartialAlgebra.uplus_le_uplus {R S R' S' : V} (h1 : R ≤ S) (h2 : R' ≤ S') :
    PartialAlgebra.uplus R R' ≤ PartialAlgebra.uplus S S' :=
  (PartialAlgebra.uplus_le_uplus_left R S R' h1).trans
    (PartialAlgebra.uplus_le_uplus_right S R' S' h2)

/-- Equivalence in the remark after `Definition PartAlgDfn` (`lines 239–241`):
single-variable monotonicity (`PartAlgAx4`) is equivalent to two-variable monotonicity for any
commutative binary operation on a poset. -/
theorem PartialAlgebra.uplus_le_uplus_iff {P : Type*} [PartialOrder P] (u : P → P → P)
    (hcomm : ∀ R S : P, u R S = u S R) :
    (∀ R S T : P, R ≤ S → u R T ≤ u S T) ↔
      (∀ R S R' S' : P, R ≤ S → R' ≤ S' → u R R' ≤ u S S') := by
  refine ⟨fun h R S R' S' h1 h2 ↦ ?_, fun h R S T h1 ↦ h R S T T h1 le_rfl⟩
  calc
    u R R' ≤ u S R' := h R S R' h1
    _ = u R' S := hcomm S R'
    _ ≤ u S' S := h R' S' S h2
    _ = u S S' := hcomm S' S

end PartialAlgebraLemmas

/-- `ℝ≥0` is a canonical partial algebra under `≤` and `+`. -/
@[instance_reducible]
noncomputable instance instPartialAlgebraNNReal : PartialAlgebra ℝ≥0 where
  zero := 0
  uplus := (· + ·)
  zero_le _ := zero_le
  uplus_comm := add_comm
  uplus_le_uplus_left _ _ _ h := add_le_add_left h _
  uplus_lt_uplus _ _ _ _ h1 h2 := add_lt_add h1 h2

/-- `ℝ≥0∞` is a canonical partial algebra under `≤` and `+`. -/
@[instance_reducible]
noncomputable instance instPartialAlgebraENNReal : PartialAlgebra ℝ≥0∞ where
  zero := 0
  uplus := (· + ·)
  zero_le _ := zero_le
  uplus_comm := add_comm
  uplus_le_uplus_left _ _ _ h := add_le_add_left h _
  uplus_lt_uplus _ _ _ _ h1 h2 := ENNReal.add_lt_add h1 h2

/-- Universe lift of a `PartialAlgebra`. -/
@[instance_reducible]
instance instPartialAlgebraULift.{u} (V : Type*) [PartialAlgebra V] :
    PartialAlgebra (ULift.{u} V) :=
  { PartialOrder.lift (ULift.down : ULift.{u} V → V) ULift.down_injective with
    zero := ⟨PartialAlgebra.zero⟩
    uplus := fun R S ↦ ⟨PartialAlgebra.uplus R.down S.down⟩
    zero_le := fun E ↦ PartialAlgebra.zero_le E.down
    uplus_comm := fun R S ↦ congrArg ULift.up (PartialAlgebra.uplus_comm R.down S.down)
    uplus_le_uplus_left := fun R S T h ↦ PartialAlgebra.uplus_le_uplus_left R.down S.down T.down h
    uplus_lt_uplus := fun R S R' S' h1 h2 ↦
      PartialAlgebra.uplus_lt_uplus R.down S.down R'.down S'.down h1 h2 }

/-- Any function space `ι → ℝ≥0` carries a pointwise partial algebra under `≤` and `+`, yielding
a nontrivial partial algebra whenever `#ι ≥ #ℝ` (e.g. `ι = ℝ`). -/
@[instance_reducible]
noncomputable instance instPartialAlgebraPiNNReal (ι : Type*) : PartialAlgebra (ι → ℝ≥0) where
  zero := 0
  uplus := (· + ·)
  zero_le _ := fun _ ↦ zero_le
  uplus_comm := add_comm
  uplus_le_uplus_left _ _ _ h i := add_le_add_left (h i) _
  uplus_lt_uplus R S R' S' h1 h2 := by
    refine lt_of_le_of_ne (fun i ↦ add_le_add (h1.le i) (h2.le i)) ?_
    obtain ⟨i₀, hi₀⟩ := (Pi.lt_def.mp h1).2
    intro heq
    have hpt := congrFun heq i₀
    have hlt : R i₀ + R' i₀ < S i₀ + S' i₀ := add_lt_add_of_lt_of_le hi₀ (h2.le i₀)
    exact hlt.ne hpt

/-! ### Set-Valued Metric Hierarchy (`Definition SVmetdfn`) -/

section SVMetricHierarchy

variable {M V : Type*} [PartialAlgebra V]

/-- A map `d : M → M → V` is a *set-valued distance* (`sv-distance`) if it is symmetric and
vanishes on the diagonal (`Definition SVmetdfn`). -/
def IsSVDistance (d : M → M → V) : Prop :=
  (∀ a b, d a b = d b a) ∧ ∀ a, d a a = PartialAlgebra.zero

/-- Definitional unfolding of `IsSVDistance`. -/
theorem isSVDistance_def (d : M → M → V) :
    IsSVDistance d = ((∀ a b, d a b = d b a) ∧ ∀ a, d a a = PartialAlgebra.zero) := rfl

@[simp, grind =]
theorem isSVDistance_iff {d : M → M → V} :
    IsSVDistance d ↔ (∀ a b, d a b = d b a) ∧ ∀ a, d a a = PartialAlgebra.zero := Iff.rfl

/-- A map `d : M → M → V` is a *set-valued pseudometric* (`sv-pseudometric`) if it is symmetric,
satisfies the triangle inequality `d a b ≤ d a c ⊎ d c b`, and vanishes on the diagonal. -/
def IsSVPseudometric (d : M → M → V) : Prop :=
  (∀ a b, d a b = d b a) ∧
    (∀ a b c, d a b ≤ PartialAlgebra.uplus (d a c) (d c b)) ∧
    ∀ a, d a a = PartialAlgebra.zero

/-- Definitional unfolding of `Metric.IsSVPseudometric`. -/
theorem isSVPseudometric_def (d : M → M → V) :
    IsSVPseudometric d =
      ((∀ a b, d a b = d b a) ∧
        (∀ a b c, d a b ≤ PartialAlgebra.uplus (d a c) (d c b)) ∧
        ∀ a, d a a = PartialAlgebra.zero) := rfl

@[simp, grind =]
theorem isSVPseudometric_iff {d : M → M → V} :
    IsSVPseudometric d ↔
      (∀ a b, d a b = d b a) ∧
        (∀ a b c, d a b ≤ PartialAlgebra.uplus (d a c) (d c b)) ∧
        ∀ a, d a a = PartialAlgebra.zero := Iff.rfl

/-- A map `d : M → M → V` is a *set-valued quasimetric* (`sv-quasimetric`) if it satisfies the
triangle inequality and faithfulness (`d a b = 0 ↔ a = b`). -/
def IsSVQuasimetric (d : M → M → V) : Prop :=
  (∀ a b c, d a b ≤ PartialAlgebra.uplus (d a c) (d c b)) ∧
    ∀ a b, d a b = PartialAlgebra.zero ↔ a = b

/-- Definitional unfolding of `Metric.IsSVQuasimetric`. -/
theorem isSVQuasimetric_def (d : M → M → V) :
    IsSVQuasimetric d =
      ((∀ a b c, d a b ≤ PartialAlgebra.uplus (d a c) (d c b)) ∧
        ∀ a b, d a b = PartialAlgebra.zero ↔ a = b) := rfl

@[simp, grind =]
theorem isSVQuasimetric_iff {d : M → M → V} :
    IsSVQuasimetric d ↔
      (∀ a b c, d a b ≤ PartialAlgebra.uplus (d a c) (d c b)) ∧
        ∀ a b, d a b = PartialAlgebra.zero ↔ a = b := Iff.rfl

/-- A map `d : M → M → V` is a *set-valued semimetric* (`sv-semimetric`) if it is symmetric and
faithful (`d a b = 0 ↔ a = b`). -/
def IsSVSemimetric (d : M → M → V) : Prop :=
  (∀ a b, d a b = d b a) ∧ ∀ a b, d a b = PartialAlgebra.zero ↔ a = b

/-- Definitional unfolding of `Metric.IsSVSemimetric`. -/
theorem isSVSemimetric_def (d : M → M → V) :
    IsSVSemimetric d =
      ((∀ a b, d a b = d b a) ∧ ∀ a b, d a b = PartialAlgebra.zero ↔ a = b) := rfl

@[simp, grind =]
theorem isSVSemimetric_iff {d : M → M → V} :
    IsSVSemimetric d ↔
      (∀ a b, d a b = d b a) ∧ ∀ a b, d a b = PartialAlgebra.zero ↔ a = b := Iff.rfl

/-- A map `d : M → M → V` is a *set-valued metric* (`sv-metric`) if it is symmetric, satisfies
the triangle inequality, and is faithful (`Definition SVmetdfn`). -/
def IsSVMetric (d : M → M → V) : Prop :=
  (∀ a b, d a b = d b a) ∧
    (∀ a b c, d a b ≤ PartialAlgebra.uplus (d a c) (d c b)) ∧
    ∀ a b, d a b = PartialAlgebra.zero ↔ a = b

/-- Definitional unfolding of `Metric.IsSVMetric`. -/
theorem isSVMetric_def (d : M → M → V) :
    IsSVMetric d =
      ((∀ a b, d a b = d b a) ∧
        (∀ a b c, d a b ≤ PartialAlgebra.uplus (d a c) (d c b)) ∧
        ∀ a b, d a b = PartialAlgebra.zero ↔ a = b) := rfl

@[simp, grind =]
theorem isSVMetric_iff {d : M → M → V} :
    IsSVMetric d ↔
      (∀ a b, d a b = d b a) ∧
        (∀ a b c, d a b ≤ PartialAlgebra.uplus (d a c) (d c b)) ∧
        ∀ a b, d a b = PartialAlgebra.zero ↔ a = b := Iff.rfl

theorem IsSVMetric.isSVPseudometric {d : M → M → V} (hd : IsSVMetric d) : IsSVPseudometric d :=
  ⟨hd.1, hd.2.1, fun a ↦ (hd.2.2 a a).mpr rfl⟩

theorem IsSVMetric.isSVQuasimetric {d : M → M → V} (hd : IsSVMetric d) : IsSVQuasimetric d :=
  ⟨hd.2.1, hd.2.2⟩

theorem IsSVMetric.isSVSemimetric {d : M → M → V} (hd : IsSVMetric d) : IsSVSemimetric d :=
  ⟨hd.1, hd.2.2⟩

theorem IsSVPseudometric.isSVDistance {d : M → M → V} (hd : IsSVPseudometric d) :
    IsSVDistance d :=
  ⟨hd.1, hd.2.2⟩

theorem IsSVSemimetric.isSVDistance {d : M → M → V} (hd : IsSVSemimetric d) : IsSVDistance d :=
  ⟨hd.1, fun a ↦ (hd.2 a a).mpr rfl⟩

/-- Any ordinary `MetricSpace M` defines an `sv-metric` valued in `ℝ≥0` via `nndist`. -/
theorem isSVMetric_nndist [MetricSpace M] : IsSVMetric (nndist : M → M → ℝ≥0) :=
  ⟨nndist_comm, fun a b c ↦ nndist_triangle a c b, fun _ _ ↦ nndist_eq_zero⟩

/-- Any `EMetricSpace M` defines an `sv-metric` valued in `ℝ≥0∞` via `edist`. -/
theorem isSVMetric_edist [EMetricSpace M] : IsSVMetric (edist : M → M → ℝ≥0∞) :=
  ⟨edist_comm, fun a b c ↦ edist_triangle a c b, fun _ _ ↦ edist_eq_zero⟩

/-- An order embedding `f : V → ℝ` in the sense of `Definition SVmetdfn` (`line 252`):
injective and strictly monotone. -/
def IsRealOrderEmbedding (f : V → ℝ) : Prop :=
  Function.Injective f ∧ ∀ a b : V, a < b → f a < f b

/-- Definitional unfolding of `Metric.IsRealOrderEmbedding`. -/
theorem isRealOrderEmbedding_def (f : V → ℝ) :
    IsRealOrderEmbedding f = (Function.Injective f ∧ ∀ a b : V, a < b → f a < f b) := rfl

@[simp, grind =]
theorem isRealOrderEmbedding_iff {f : V → ℝ} :
    IsRealOrderEmbedding f ↔ Function.Injective f ∧ ∀ a b : V, a < b → f a < f b := Iff.rfl

/-- An `sv-metric` `d : M → M → V` is *nontrivial* (`Definition SVmetdfn`, `line 252`) if there
exists no order embedding `V → ℝ`. -/
def IsNontrivialSVMetric (d : M → M → V) : Prop :=
  IsSVMetric d ∧ ¬ ∃ f : V → ℝ, IsRealOrderEmbedding f

/-- Definitional unfolding of `Metric.IsNontrivialSVMetric`. -/
theorem isNontrivialSVMetric_def (d : M → M → V) :
    IsNontrivialSVMetric d = (IsSVMetric d ∧ ¬ ∃ f : V → ℝ, IsRealOrderEmbedding f) := rfl

@[simp, grind =]
theorem isNontrivialSVMetric_iff {d : M → M → V} :
    IsNontrivialSVMetric d ↔ IsSVMetric d ∧ ¬ ∃ f : V → ℝ, IsRealOrderEmbedding f := Iff.rfl

end SVMetricHierarchy

/-- Pointwise `ℝ≥0`-valued function distance `(f, g) ↦ (fun x ↦ nndist (f x) (g x))` on `ℝ → ℝ`
is a genuine nontrivial `sv-metric` (`Definition SVmetdfn`). -/
noncomputable def pointwiseRealSVDist (f g : ℝ → ℝ) : ℝ → ℝ≥0 :=
  fun x ↦ nndist (f x) (g x)

theorem isSVMetric_pointwiseRealSVDist : IsSVMetric pointwiseRealSVDist := by
  refine ⟨fun f g ↦ funext fun x ↦ nndist_comm _ _,
    fun f g h x ↦ nndist_triangle (f x) (h x) (g x), fun f g ↦ ?_⟩
  change (fun x ↦ nndist (f x) (g x)) = (0 : ℝ → ℝ≥0) ↔ f = g
  simp only [funext_iff, Pi.zero_apply, nndist_eq_zero]

theorem not_injective_pi_nnreal : ¬ ∃ φ : (ℝ → ℝ≥0) → ℝ, Function.Injective φ := by
  classical
  rintro ⟨φ, hφ⟩
  let S : ℝ → Prop := fun x ↦ ∃ f : ℝ → ℝ≥0, φ f = x ∧ f x = 0
  let g : ℝ → ℝ≥0 := fun x ↦ if S x then 1 else 0
  by_cases hg : S (φ g)
  · have hsg : S (φ g) := hg
    obtain ⟨f, hfeq, hf0⟩ := hg
    have hfg : f = g := hφ hfeq
    have h1 : f (φ g) = 1 := by
      rw [hfg]
      simp only [g, hsg, ↓reduceIte]
    rw [hf0] at h1
    exact zero_ne_one h1
  · have h0 : g (φ g) = 0 := by simp only [g, hg, ↓reduceIte]
    exact hg ⟨g, rfl, h0⟩

/-- Witness of a genuine nontrivial `sv-metric` (`Definition SVmetdfn`). -/
theorem isNontrivialSVMetric_pointwiseRealSVDist :
    IsNontrivialSVMetric pointwiseRealSVDist :=
  ⟨isSVMetric_pointwiseRealSVDist, fun ⟨f, hf, _⟩ ↦ not_injective_pi_nnreal ⟨f, hf⟩⟩

/-! ### Open $(\varepsilon, d)$-Balls and `sv-metric` Topology (`Definition SvOpenSetDfn`) -/

section SVMetricTopology

variable {M V : Type*} [PartialAlgebra V]

/-- Open $(\varepsilon, d)$-neighborhood (`Eq. (SvBallEqn)` in `Definition SvOpenSetDfn`):
$B_\varepsilon(m) := \{m' \in M \mid d(m, m') \prec \varepsilon\}$. -/
def svBall (d : M → M → V) (ε : V) (m : M) : Set M :=
  {m' : M | d m m' < ε}

/-- Definitional unfolding of `Metric.svBall`. -/
theorem svBall_def (d : M → M → V) (ε : V) (m : M) :
    svBall d ε m = {m' : M | d m m' < ε} := rfl

@[simp, grind =]
theorem mem_svBall {d : M → M → V} {ε : V} {m m' : M} :
    m' ∈ svBall d ε m ↔ d m m' < ε := Iff.rfl

theorem mem_svBall_self {d : M → M → V} (hd0 : ∀ a, d a a = PartialAlgebra.zero)
    {ε : V} (hε : PartialAlgebra.zero < ε) (m : M) : m ∈ svBall d ε m := by
  simpa [svBall, hd0 m] using hε

/-- The $d$-topology (sv-metric topology) generated by the subbase of open $(\varepsilon, d)$-balls
(`Definition SvOpenSetDfn`). -/
@[instance_reducible]
def svMetricTopology (d : M → M → V) : TopologicalSpace M :=
  TopologicalSpace.generateFrom {B : Set M | ∃ ε : V, PartialAlgebra.zero < ε ∧ ∃ m : M,
    B = svBall d ε m}

theorem isOpen_svBall (d : M → M → V) {ε : V} (hε : PartialAlgebra.zero < ε) (m : M) :
    @IsOpen M (svMetricTopology d) (svBall d ε m) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨ε, hε, m, rfl⟩

/-- Finite intersections of open $(\varepsilon, d)$-balls form a topological basis for
`svMetricTopology d` (`Definition SvOpenSetDfn`). -/
theorem svMetricTopology_isTopologicalBasis (d : M → M → V) :
    @TopologicalSpace.IsTopologicalBasis M (svMetricTopology d)
      {U : Set M | ∃ (n : ℕ) (ε : Fin n → V) (m : Fin n → M),
        (∀ i, PartialAlgebra.zero < ε i) ∧ U = ⋂ i, svBall d (ε i) (m i)} := by
  let _ : TopologicalSpace M := svMetricTopology d
  let S : Set (Set M) := {B : Set M | ∃ ε : V, PartialAlgebra.zero < ε ∧ ∃ m : M,
    B = svBall d ε m}
  have hb := TopologicalSpace.isTopologicalBasis_of_subbasis (s := S) (t := svMetricTopology d) rfl
  let B' : Set (Set M) := {U : Set M | ∃ (n : ℕ) (ε : Fin n → V) (m : Fin n → M),
    (∀ i, PartialAlgebra.zero < ε i) ∧ U = ⋂ i, svBall d (ε i) (m i)}
  suffices hEq : B' = (fun f : Set (Set M) ↦ ⋂₀ f) '' {f | f.Finite ∧ f ⊆ S} by
    simpa only [← hEq] using hb
  ext U
  constructor
  · rintro ⟨n, ε, m, hε, rfl⟩
    classical
    refine ⟨↑(Finset.univ.image fun i ↦ svBall d (ε i) (m i)),
      ⟨Finset.finite_toSet _, ?_⟩, ?_⟩
    · intro B hB
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hB
      obtain ⟨i, rfl⟩ := hB
      exact ⟨ε i, hε i, m i, rfl⟩
    · ext x
      simp
  · rintro ⟨f0, ⟨hfin, hf⟩, rfl⟩
    classical
    let f := hfin.toFinset
    let e := f.equivFin
    have hsub : ∀ i : Fin f.card, (e.symm i).1 ∈ S := fun i ↦
      hf (hfin.mem_toFinset.mp (e.symm i).2)
    choose ε hε m hm using hsub
    refine ⟨f.card, ε, m, hε, ?_⟩
    ext x
    simp only [Set.mem_sInter, Set.mem_iInter]
    constructor
    · intro hx i
      have hi := hx (e.symm i).1 (hfin.mem_toFinset.mp (e.symm i).2)
      rwa [← hm i]
    · intro hx B hB
      have hBf : B ∈ f := hfin.mem_toFinset.mpr hB
      have hi := hx (e ⟨B, hBf⟩)
      have hB_eq : (e.symm (e ⟨B, hBf⟩)).1 = B := congrArg Subtype.val (e.symm_apply_apply ⟨B, hBf⟩)
      rw [← hm (e ⟨B, hBf⟩), hB_eq] at hi
      exact hi

/-- Every `sv-semimetric` (and hence every `sv-metric`) generates a $T_1$ topology
(`Question GHDQuestion3(i)` partial answer). -/
theorem t1Space_svMetricTopology {d : M → M → V} (hd : IsSVSemimetric d) :
    @T1Space M (svMetricTopology d) := by
  let _ : TopologicalSpace M := svMetricTopology d
  refine @T1Space.mk M (svMetricTopology d) fun x ↦
    (@isOpen_compl_iff M {x} (svMetricTopology d)).mp
      (@isOpen_iff_forall_mem_open M (svMetricTopology d) {x}ᶜ |>.mpr fun y hy ↦ ?_)
  have hxy : x ≠ y := Ne.symm hy
  have hpos : PartialAlgebra.zero < d y x :=
    lt_of_le_of_ne (PartialAlgebra.zero_le _) fun h0 ↦ hxy ((hd.2 y x).mp h0.symm).symm
  refine ⟨svBall d (d y x) y, ?_, isOpen_svBall d hpos y,
    mem_svBall_self (fun a ↦ (hd.2 a a).mpr rfl) hpos y⟩
  intro z hz hzx
  rw [mem_svBall] at hz
  rw [hzx] at hz
  exact lt_irrefl _ hz

end SVMetricTopology

/-! ### Internal `sv-metric` and Chain Characterization (`Example IntSvMetEx`) -/

section InternalSVMetric

/-- Four equivalent formulas for symmetric set difference (`Example IntSvMetEx`, `line 271`). -/
theorem symmDiff_eq_forms {Z : Type*} (A B : Set Z) :
    symmDiff A B = (A ∪ B) \ (A ∩ B) ∧
      (A ∪ B) \ (A ∩ B) = (A ∪ B) ∩ (A ∩ B)ᶜ ∧
      (A ∪ B) ∩ (A ∩ B)ᶜ = (A ∩ Bᶜ) ∪ (B ∩ Aᶜ) ∧
      (A ∩ Bᶜ) ∪ (B ∩ Aᶜ) = (A \ B) ∪ (B \ A) := by
  refine ⟨?_, Set.sdiff_eq _ _, ?_, by simp only [Set.sdiff_eq]⟩
  · ext x; simp only [symmDiff_def, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]; tauto
  · ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]; tauto

/-- A union-closed family `S_Z ⊆ Set Z` equipped with `(⊆, ∪)` satisfies strict monotonicity
`PartAlgAx5` (`R ⊂ S ∧ R' ⊂ S' → R ∪ R' ⊂ S ∪ S'`) if and only if `S_Z` is totally ordered by `⊆`.
When `|Z| ≥ 2` and `S_Z` contains incomparable sets (as in `Set Z`), `PartAlgAx5` fails
(`Example IntSvMetEx`). -/
theorem isChain_iff_partAlgAx5_union {Z : Type*} (S_Z : Set (Set Z))
    (hunion : ∀ R ∈ S_Z, ∀ S ∈ S_Z, R ∪ S ∈ S_Z) :
    IsChain (· ⊆ ·) S_Z ↔
      ∀ R ∈ S_Z, ∀ S ∈ S_Z, ∀ R' ∈ S_Z, ∀ S' ∈ S_Z,
        R ⊂ S → R' ⊂ S' → R ∪ R' ⊂ S ∪ S' := by
  constructor
  · intro hch R hR S hS R' hR' S' hS' hRS hR'S'
    refine ssubset_iff_subset_ne.mpr ⟨Set.union_subset_union hRS.1 hR'S'.1, fun heq ↦ ?_⟩
    rcases hch.total hS hS' with hSS' | hS'S
    · have hRR' := hch.total hR hR'
      have hunion_eq : S ∪ S' = S' := Set.union_eq_right.mpr hSS'
      rw [hunion_eq] at heq
      rcases hRR' with h1 | h1
      · rw [Set.union_eq_right.mpr h1] at heq
        exact hR'S'.ne heq
      · rw [Set.union_eq_left.mpr h1] at heq
        exact (hRS.trans_le hSS').ne heq
    · have hRR' := hch.total hR hR'
      have hunion_eq : S ∪ S' = S := Set.union_eq_left.mpr hS'S
      rw [hunion_eq] at heq
      rcases hRR' with h1 | h1
      · rw [Set.union_eq_right.mpr h1] at heq
        exact (hR'S'.trans_le hS'S).ne heq
      · rw [Set.union_eq_left.mpr h1] at heq
        exact hRS.ne heq
  · intro hax U hU V hV _
    by_contra hnc
    have h1 : ¬ (U ⊆ V) := fun h ↦ hnc (Or.inl h)
    have h2 : ¬ (V ⊆ U) := fun h ↦ hnc (Or.inr h)
    have hUUV : U ⊂ U ∪ V := ssubset_iff_subset_ne.mpr
      ⟨Set.subset_union_left, fun heq ↦ h2 (heq ▸ Set.subset_union_right)⟩
    have hVUV : V ⊂ U ∪ V := ssubset_iff_subset_ne.mpr
      ⟨Set.subset_union_right, fun heq ↦ h1 (heq ▸ Set.subset_union_left)⟩
    have hsub := hax U hU (U ∪ V) (hunion U hU V hV) V hV (U ∪ V) (hunion U hU V hV) hUUV hVUV
    rw [Set.union_self] at hsub
    exact lt_irrefl (U ∪ V) hsub

/-- Any union-closed `⊆`-chain containing `∅` forms a genuine `PartialAlgebra` under `(⊆, ∪)`. -/
@[ext]
structure ChainSetAlgebra {Z : Type*} (S_Z : Set (Set Z)) where
  /-- The underlying subset of `Z`. -/
  carrier : Set Z
  /-- Membership in the chain family `S_Z`. -/
  mem' : carrier ∈ S_Z

namespace ChainSetAlgebra

variable {Z : Type*} {S_Z : Set (Set Z)}

instance instSetLike : SetLike (ChainSetAlgebra S_Z) Z where
  coe s := s.carrier
  coe_injective s t h := by cases s; cases t; congr

instance instPartialOrder : PartialOrder (ChainSetAlgebra S_Z) :=
  fast_instance% .ofSetLike (ChainSetAlgebra S_Z)

/-- Any union-closed `⊆`-chain containing `∅` gives a `PartialAlgebra` on `ChainSetAlgebra S_Z`. -/
@[instance_reducible]
def instPartialAlgebra (h0 : (∅ : Set Z) ∈ S_Z)
    (hunion : ∀ R ∈ S_Z, ∀ S ∈ S_Z, R ∪ S ∈ S_Z) (hch : IsChain (· ⊆ ·) S_Z) :
    PartialAlgebra (ChainSetAlgebra S_Z) where
  zero := ⟨∅, h0⟩
  uplus R S := ⟨(R : Set Z) ∪ S, hunion R.1 R.2 S.1 S.2⟩
  zero_le _ := Set.empty_subset _
  uplus_comm R S := SetLike.coe_injective (Set.union_comm (R : Set Z) S)
  uplus_le_uplus_left _ _ _ h := Set.union_subset_union_left _ h
  uplus_lt_uplus R S R' S' hRS hR'S' :=
    (isChain_iff_partAlgAx5_union S_Z hunion).mp hch R.1 R.2 S.1 S.2 R'.1 R'.2 S'.1 S'.2 hRS hR'S'

end ChainSetAlgebra

/-- Open symmetric-difference ball `{B ∈ M | symmDiff A B ⊂ ε}` (`Example IntSvMetEx`). -/
def symmDiffBall {Z : Type*} (M : Set (Set Z)) (ε A : Set Z) : Set (Set Z) :=
  {B ∈ M | symmDiff A B ⊂ ε}

/-- Definitional unfolding of `Metric.symmDiffBall`. -/
theorem symmDiffBall_def {Z : Type*} (M : Set (Set Z)) (ε A : Set Z) :
    symmDiffBall M ε A = {B ∈ M | symmDiff A B ⊂ ε} := rfl

@[simp, grind =]
theorem mem_symmDiffBall {Z : Type*} {M : Set (Set Z)} {ε A B : Set Z} :
    B ∈ symmDiffBall M ε A ↔ B ∈ M ∧ symmDiff A B ⊂ ε := Iff.rfl

/-- Singleton ball in `Example IntSvMetEx` (`line 273`): `B_{{x}}(A) = {A}` when `A ∈ M`. -/
theorem symmDiffBall_singleton {Z : Type*} {M : Set (Set Z)} {A : Set Z} (hA : A ∈ M) (x : Z) :
    symmDiffBall M {x} A = {A} := by
  ext B
  simp only [mem_symmDiffBall, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hss⟩
    have h0 : symmDiff A B = ∅ := by
      rcases Set.subset_singleton_iff_eq.mp hss.1 with h | h
      · exact h
      · exact absurd h hss.ne
    exact (symmDiff_eq_bot.mp h0).symm
  · rintro rfl
    exact ⟨hA, by simp [symmDiff_self]⟩

private lemma symmDiff_singleton_of_mem {Z : Type*} {A : Set Z} {x : Z} (hx : x ∈ A) :
    symmDiff A {x} = A \ {x} := by
  ext z
  simp only [symmDiff_def, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨hz, hzx⟩ | ⟨rfl, hnot⟩)
    · exact ⟨hz, hzx⟩
    · exact absurd hx hnot
  · rintro ⟨hz, hzx⟩
    exact Or.inl ⟨hz, hzx⟩

private lemma symmDiff_singleton_of_notMem {Z : Type*} {A : Set Z} {x : Z} (hx : x ∉ A) :
    symmDiff A {x} = A ∪ {x} := by
  ext z
  simp only [symmDiff_def, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨hz, _⟩ | ⟨rfl, _⟩)
    · exact Or.inl hz
    · exact Or.inr rfl
  · rintro (hz | rfl)
    · exact Or.inl ⟨hz, fun hzx ↦ hx (hzx ▸ hz)⟩
    · exact Or.inr ⟨rfl, hx⟩

/-- Pair ball inclusion in `Example IntSvMetEx` (`lines 274–282`), covering all membership cases of
`x, y` with respect to `A`. -/
theorem symmDiffBall_pair_subset {Z : Type*} {M : Set (Set Z)} (A : Set Z) (x y : Z) :
    symmDiffBall M {x, y} A ⊆
      {A, symmDiff A {x}, symmDiff A {y}} ∧
    (x ∈ A → y ∈ A → symmDiffBall M {x, y} A ⊆ {A, A \ {x}, A \ {y}}) ∧
    (x ∈ A → y ∉ A → symmDiffBall M {x, y} A ⊆ {A, A \ {x}, A ∪ {y}}) ∧
    (x ∉ A → y ∉ A → symmDiffBall M {x, y} A ⊆ {A, A ∪ {x}, A ∪ {y}}) := by
  have hmain : symmDiffBall M {x, y} A ⊆ {A, symmDiff A {x}, symmDiff A {y}} := by
    intro B ⟨_, hss⟩
    have hmem : ∀ z ∈ symmDiff A B, z = x ∨ z = y := fun z hz ↦ by
      simpa using hss.1 hz
    by_cases h0 : symmDiff A B = ∅
    · left; exact (symmDiff_eq_bot.mp h0).symm
    · have hne : (symmDiff A B).Nonempty := Set.nonempty_iff_ne_empty.mpr h0
      obtain ⟨z₀, hz₀⟩ := hne
      have hne_pair : ∃ w ∈ ({x, y} : Set Z), w ∉ symmDiff A B := by
        by_contra hall
        push Not at hall
        exact hss.ne (Set.Subset.antisymm hss.1 hall)
      obtain ⟨w, hw, hwnot⟩ := hne_pair
      rcases hmem z₀ hz₀ with rfl | rfl
      · right; left
        have hsd : symmDiff A B = {z₀} := by
          ext u
          refine ⟨fun hu ↦ ?_, fun hu ↦ by simpa [Set.mem_singleton_iff.mp hu] using hz₀⟩
          rcases hmem u hu with rfl | rfl
          · rfl
          · rcases hw with rfl | rfl
            · exact absurd hz₀ hwnot
            · exact absurd hu hwnot
        calc
          B = symmDiff A (symmDiff A B) := by simp [symmDiff_symmDiff_cancel_left]
          _ = symmDiff A {z₀} := by rw [hsd]
      · right; right
        have hsd : symmDiff A B = {z₀} := by
          ext u
          refine ⟨fun hu ↦ ?_, fun hu ↦ by simpa [Set.mem_singleton_iff.mp hu] using hz₀⟩
          rcases hmem u hu with rfl | rfl
          · rcases hw with rfl | rfl
            · exact absurd hu hwnot
            · exact absurd hz₀ hwnot
          · rfl
        calc
          B = symmDiff A (symmDiff A B) := by simp [symmDiff_symmDiff_cancel_left]
          _ = symmDiff A {z₀} := by rw [hsd]
  refine ⟨hmain, fun hx hy B hB ↦ ?_, fun hx hy B hB ↦ ?_, fun hx hy B hB ↦ ?_⟩
  · have h := hmain hB
    simpa [symmDiff_singleton_of_mem hx, symmDiff_singleton_of_mem hy] using h
  · have h := hmain hB
    simpa [symmDiff_singleton_of_mem hx, symmDiff_singleton_of_notMem hy] using h
  · have h := hmain hB
    simpa [symmDiff_singleton_of_notMem hx, symmDiff_singleton_of_notMem hy] using h

/-- General ball inclusion in `Example IntSvMetEx` (`lines 283–286`). -/
theorem symmDiffBall_subset_diff_union {Z : Type*} {M : Set (Set Z)} (ε A : Set Z) :
    symmDiffBall M ε A ⊆
      {S : Set Z | ∃ α β : Set Z, α ⊆ ε ∩ A ∧ β ⊆ ε ∩ Aᶜ ∧ α ∪ β ⊂ ε ∧ S = (A \ α) ∪ β} := by
  intro B ⟨_, hss⟩
  refine ⟨A \ B, B \ A, ?_, ?_, ?_, ?_⟩
  · intro x ⟨hxA, hxB⟩
    exact ⟨hss.1 (Set.mem_symmDiff.mpr (Or.inl ⟨hxA, hxB⟩)), hxA⟩
  · intro x ⟨hxB, hxA⟩
    exact ⟨hss.1 (Set.mem_symmDiff.mpr (Or.inr ⟨hxB, hxA⟩)), hxA⟩
  · simpa only [symmDiff_def] using hss
  · ext x; simp only [Set.mem_union, Set.mem_sdiff]; tauto

end InternalSVMetric

/-! ### `sv-metrizable` Spaces, Postmeasures, and `Lemma dHausCompLmm` -/

section SVMetrizableAndPostmeasure

/-- A topological space $X$ is *sv-metrizable* (`Definition svMetrizDfn`, `line 289`) if it is
homeomorphic to `(M, svMetricTopology d)` for some partial algebra `V` and `sv-metric` `d`. -/
def IsSVMetrizable.{u} (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (V : Type u) (_ : PartialAlgebra V) (M : Type u) (d : M → M → V),
    IsSVMetric d ∧ Nonempty (@Homeomorph X M _ (svMetricTopology d))

/-- Definitional unfolding of `IsSVMetrizable`. -/
theorem isSVMetrizable_def.{u} (X : Type u) [TopologicalSpace X] :
    IsSVMetrizable X =
      ∃ (V : Type u) (_ : PartialAlgebra V) (M : Type u) (d : M → M → V),
        IsSVMetric d ∧ Nonempty (@Homeomorph X M _ (svMetricTopology d)) := rfl

/-- For any `MetricSpace X`, `svMetricTopology (nndist : X → X → ℝ≥0)` equals the metric
topology (`line 293`). -/
theorem svMetricTopology_nndist_eq (X : Type*) [m : MetricSpace X] :
    svMetricTopology (nndist : X → X → ℝ≥0) = m.toUniformSpace.toTopologicalSpace := by
  ext U
  rw [@isOpen_iff_mem_nhds _ (svMetricTopology _),
    @isOpen_iff_mem_nhds _ m.toUniformSpace.toTopologicalSpace]
  refine forall₂_congr fun x _ ↦ ?_
  constructor
  · intro hx
    have hbasis := svMetricTopology_isTopologicalBasis (nndist : X → X → ℝ≥0)
    rw [@TopologicalSpace.IsTopologicalBasis.mem_nhds_iff X (svMetricTopology _) x U _ hbasis]
      at hx
    obtain ⟨V, ⟨n, ε, y, hε, rfl⟩, hxV, hVU⟩ := hx
    have hxU : ∀ i : Fin n, ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ svBall nndist (ε i) (y i) := by
      intro i
      have hlt : nndist (y i) x < ε i := mem_svBall.mp (Set.mem_iInter.mp hxV i)
      refine ⟨((ε i : ℝ) - nndist (y i) x), sub_pos.mpr hlt, fun z hz ↦ ?_⟩
      rw [mem_svBall, ← NNReal.coe_lt_coe, coe_nndist]
      rw [Metric.mem_ball] at hz
      have htri := dist_triangle (y i) x z
      rw [dist_comm z x, coe_nndist] at hz
      linarith
    choose r hrpos hrball using hxU
    by_cases hn : n = 0
    · refine Filter.mem_of_superset (Metric.ball_mem_nhds x zero_lt_one) fun z _ ↦ hVU ?_
      simp [hn]
    · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      let rmin := Finset.univ.inf' Finset.univ_nonempty r
      have hrmin : 0 < rmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hrpos i
      refine Filter.mem_of_superset (Metric.ball_mem_nhds x hrmin) fun z hz ↦ hVU ?_
      refine Set.mem_iInter.mpr fun i ↦ hrball i ?_
      exact Metric.mem_ball.mpr
        ((Metric.mem_ball.mp hz).trans_le (Finset.inf'_le r (Finset.mem_univ i)))
  · intro hx
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hx
    let ε : ℝ≥0 := ⟨r, hr.le⟩
    have hε : PartialAlgebra.zero < ε := by
      change (0 : ℝ≥0) < ε
      exact NNReal.coe_lt_coe.mp hr
    refine Filter.mem_of_superset
      (@IsOpen.mem_nhds _ (svMetricTopology _) _ _ (isOpen_svBall _ hε x)
        (mem_svBall_self nndist_self hε x))
      fun z hz ↦ hball (Metric.mem_ball'.mpr hz)

/-- Every metrizable space is `sv-metrizable` (`line 293`). -/
theorem isSVMetrizable_of_metrizableSpace.{u} (X : Type u)
    [t : TopologicalSpace X] [MetrizableSpace X] :
    IsSVMetrizable X := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have hm : (TopologicalSpace.metrizableSpaceMetric X).toUniformSpace.toTopologicalSpace = t := rfl
  let d' : X → X → ULift.{u} ℝ≥0 := fun x y ↦ ⟨nndist x y⟩
  have hd' : IsSVMetric d' :=
    ⟨fun x y ↦ congrArg ULift.up (nndist_comm x y),
     fun x y z ↦ nndist_triangle x z y,
     fun x y ↦ ⟨fun h ↦ nndist_eq_zero.mp (congrArg ULift.down h),
       fun h ↦ congrArg ULift.up (nndist_eq_zero.mpr h)⟩⟩
  have htop : svMetricTopology d' = svMetricTopology (nndist : X → X → ℝ≥0) := by
    refine le_antisymm (le_generateFrom fun B hB ↦ ?_) (le_generateFrom fun B hB ↦ ?_)
    · obtain ⟨ε, hε, m, rfl⟩ := hB
      exact isOpen_svBall d' (ε := ULift.up ε) hε m
    · obtain ⟨ε, hε, m, rfl⟩ := hB
      exact isOpen_svBall (nndist : X → X → ℝ≥0) (ε := ε.down) hε m
  refine ⟨ULift.{u} ℝ≥0, instPartialAlgebraULift ℝ≥0, X, d', hd', ?_⟩
  refine ⟨@Homeomorph.mk X X t (svMetricTopology d') (Equiv.refl X) ?_ ?_⟩
  · rw [htop, ← hm, svMetricTopology_nndist_eq]
    exact @continuous_id X
      (TopologicalSpace.metrizableSpaceMetric X).toUniformSpace.toTopologicalSpace
  · rw [htop, ← hm, svMetricTopology_nndist_eq]
    exact @continuous_id X
      (TopologicalSpace.metrizableSpaceMetric X).toUniformSpace.toTopologicalSpace

section Postmeasures

variable {V K : Type*} [PartialAlgebra V] [AddCommGroup K] [PartialOrder K]

/-- A *postmeasure* $\mu : (\Sigma, \preceq, \uplus) \to (K, \leq, +)$ (`Definition PostMeasDfn`)
satisfies faithfulness, monotonicity, and subadditivity. -/
def IsPostmeasure (μ : V → K) : Prop :=
  (∀ R : V, μ R = 0 ↔ R = PartialAlgebra.zero) ∧
    (∀ R S : V, R < S → μ R ≤ μ S) ∧
    ∀ R S : V, μ (PartialAlgebra.uplus R S) ≤ μ R + μ S

/-- Definitional unfolding of `IsPostmeasure`. -/
theorem isPostmeasure_def (μ : V → K) :
    IsPostmeasure μ =
      ((∀ R : V, μ R = 0 ↔ R = PartialAlgebra.zero) ∧
        (∀ R S : V, R < S → μ R ≤ μ S) ∧
        ∀ R S : V, μ (PartialAlgebra.uplus R S) ≤ μ R + μ S) := rfl

@[simp, grind =]
theorem isPostmeasure_iff {μ : V → K} :
    IsPostmeasure μ ↔
      (∀ R : V, μ R = 0 ↔ R = PartialAlgebra.zero) ∧
        (∀ R S : V, R < S → μ R ≤ μ S) ∧
        ∀ R S : V, μ (PartialAlgebra.uplus R S) ≤ μ R + μ S := Iff.rfl

theorem IsPostmeasure.nonneg {μ : V → K} (hμ : IsPostmeasure μ) (R : V) : 0 ≤ μ R := by
  rcases eq_or_lt_of_le (PartialAlgebra.zero_le R) with h0 | hpos
  · rw [← h0, (hμ.1 PartialAlgebra.zero).mpr rfl]
  · simpa only [(hμ.1 PartialAlgebra.zero).mpr rfl] using hμ.2.1 _ _ hpos

theorem IsPostmeasure.mono {μ : V → K} (hμ : IsPostmeasure μ) {R S : V} (hRS : R ≤ S) :
    μ R ≤ μ S := by
  rcases hRS.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact hμ.2.1 R S hlt

/-- A *strictly monotone postmeasure* satisfies $R \prec S \implies \mu(R) < \mu(S)$
(`Lemma dHausCompLmm`). -/
def IsStrictlyMonotonePostmeasure (μ : V → K) : Prop :=
  IsPostmeasure μ ∧ ∀ R S : V, R < S → μ R < μ S

/-- Definitional unfolding of `IsStrictlyMonotonePostmeasure`. -/
theorem isStrictlyMonotonePostmeasure_def (μ : V → K) :
    IsStrictlyMonotonePostmeasure μ = (IsPostmeasure μ ∧ ∀ R S : V, R < S → μ R < μ S) := rfl

@[simp, grind =]
theorem isStrictlyMonotonePostmeasure_iff {μ : V → K} :
    IsStrictlyMonotonePostmeasure μ ↔ IsPostmeasure μ ∧ ∀ R S : V, R < S → μ R < μ S := Iff.rfl

/-- First part of `Lemma dHausCompLmm` (`lines 315–316`): composing an `sv-metric` with a
real-valued postmeasure yields a real-valued metric. -/
theorem IsSVMetric.isMetricDist_comp_postmeasure {M : Type*} {d : M → M → V}
    (hd : IsSVMetric d) {μ : V → ℝ} (hμ : IsPostmeasure μ) :
    QuasiUniformity.IsMetricDist (fun x y ↦ μ (d x y)) := by
  refine ⟨⟨⟨⟨fun x y ↦ hμ.nonneg (d x y), fun x ↦ ?_⟩, fun x y z ↦ ?_⟩, fun x y ↦ ?_⟩,
    fun {x y} h ↦ ?_⟩
  · dsimp only
    rw [(hd.2.2 x x).mpr rfl, (hμ.1 PartialAlgebra.zero).mpr rfl]
  · exact (hμ.mono (hd.2.1 x z y)).trans (hμ.2.2 _ _)
  · dsimp only
    rw [hd.1 x y]
  · exact (hd.2.2 x y).mp ((hμ.1 (d x y)).mp h)

/-- Canonical `MetricSpace` structure on `M` induced by `μ ∘ d` (`Lemma dHausCompLmm`). -/
@[instance_reducible]
noncomputable def IsSVMetric.metricSpaceCompPostmeasure {M : Type*} {d : M → M → V}
    (hd : IsSVMetric d) {μ : V → ℝ} (hμ : IsPostmeasure μ) : MetricSpace M where
  dist x y := μ (d x y)
  dist_self x :=
    (hd.isMetricDist_comp_postmeasure hμ).isPseudometric.isQuasiPseudometric.isPremetric.self x
  dist_comm x y := (hd.isMetricDist_comp_postmeasure hμ).isPseudometric.symm x y
  dist_triangle x y z :=
    (hd.isMetricDist_comp_postmeasure hμ).isPseudometric.isQuasiPseudometric.triangle x y z
  eq_of_dist_eq_zero := (hd.isMetricDist_comp_postmeasure hμ).eq_of_eq_zero

/-- Ball inclusion and topology comparison in `Lemma dHausCompLmm` (`lines 316–320`):
if `μ` is strictly monotone and `∀ r > 0, ∃ ε > 0, μ ε = r`, then
`B_ε^{d_sv}(m) ⊆ B_r^{μ ∘ d_sv}(m)` and `τ_{μ ∘ d_sv} ⊆ τ_{d_sv}`. -/
theorem svMetricTopology_le_metricSpace_comp_postmeasure {M : Type*} {d : M → M → V}
    (hd : IsSVMetric d) {μ : V → ℝ} (hμ : IsStrictlyMonotonePostmeasure μ)
    (hsurj : ∀ r : ℝ, 0 < r → ∃ ε : V, PartialAlgebra.zero < ε ∧ μ ε = r) :
    (∀ (r : ℝ) (ε : V) (m : M), PartialAlgebra.zero < ε → μ ε = r →
      svBall d ε m ⊆ {m' : M | μ (d m m') < r}) ∧
    svMetricTopology d ≤
      (hd.metricSpaceCompPostmeasure hμ.1).toUniformSpace.toTopologicalSpace := by
  have hsub : ∀ (r : ℝ) (ε : V) (m : M), PartialAlgebra.zero < ε → μ ε = r →
      svBall d ε m ⊆ {m' : M | μ (d m m') < r} := by
    intro r ε m _ hε m' hm'
    exact hε ▸ hμ.2 _ _ hm'
  refine ⟨hsub, ?_⟩
  rw [@TopologicalSpace.le_def]
  intro U hU
  rw [@Metric.isOpen_iff _ (hd.metricSpaceCompPostmeasure hμ.1).toPseudoMetricSpace] at hU
  rw [@isOpen_iff_mem_nhds _ (svMetricTopology d)]
  intro x hx
  obtain ⟨r, hr, hball⟩ := hU x hx
  obtain ⟨ε, hεpos, hεeq⟩ := hsurj r hr
  refine Filter.mem_of_superset
    (@IsOpen.mem_nhds _ (svMetricTopology d) _ _ (isOpen_svBall d hεpos x)
      (mem_svBall_self (fun a ↦ (hd.2.2 a a).mpr rfl) hεpos x))
    fun y hy ↦ hball (by
      change μ (d y x) < r
      rw [hd.1 y x]
      exact hsub r ε x hεpos hεeq hy)

end Postmeasures

/-- Postmeasure family (`Definition PostMeasFam`, `lines 325–327`): a distance `d` on `Cl(X)`
(or a hyperspace `H`) belongs to the postmeasure family if it factors as `μ ∘ d_sv` for a real
postmeasure `μ` and an `sv-distance` `d_sv`. -/
def InPostmeasureFamily.{u} {H : Type u} (d : H → H → ℝ) : Prop :=
  ∃ (V : Type u) (_ : PartialAlgebra V) (d_sv : H → H → V) (μ : V → ℝ),
    IsSVDistance d_sv ∧ IsPostmeasure μ ∧ ∀ A B : H, d A B = μ (d_sv A B)

/-- Definitional unfolding of `InPostmeasureFamily`. -/
theorem inPostmeasureFamily_def.{u} {H : Type u} (d : H → H → ℝ) :
    InPostmeasureFamily d =
      (∃ (V : Type u) (_ : PartialAlgebra V) (d_sv : H → H → V) (μ : V → ℝ),
        IsSVDistance d_sv ∧ IsPostmeasure μ ∧ ∀ A B : H, d A B = μ (d_sv A B)) := rfl

end SVMetrizableAndPostmeasure

/-! ### Decomposition of Hausdorff Distance (`Theorem HausDistDec`) -/

section HausdorffDecomposition

/-- Canonical interval subsets of $\mathbb{R}_+ = [0, \infty)$: either `{0}` or `[0, δ)` for some
`δ > 0`. This repairs the preorder `≤_sup` on `𝒫*(ℝ_+)` in the proof of `Theorem HausDistDec`
(`lines 348–351`) into a genuine partial algebra under `(⊆, +_{cpwise})`. -/
@[ext]
structure HausdorffInterval where
  /-- The underlying subset of `[0, ∞)`. -/
  carrier : Set ℝ
  /-- Either `{0}` or `[0, δ)` for some `δ > 0`. -/
  spec' : carrier = {(0 : ℝ)} ∨ ∃ δ : ℝ, 0 < δ ∧ carrier = Set.Ico 0 δ

namespace HausdorffInterval

instance instSetLike : SetLike HausdorffInterval ℝ where
  coe R := R.carrier
  coe_injective R S h := by cases R; cases S; congr

instance instPartialOrder : PartialOrder HausdorffInterval :=
  fast_instance% .ofSetLike HausdorffInterval

/-- Construct the `HausdorffInterval` `{0}` if `r ≤ 0`, or `[0, r)` if `0 < r`. -/
noncomputable def ofReal (r : ℝ) : HausdorffInterval :=
  if h : 0 < r then ⟨Set.Ico 0 r, Or.inr ⟨r, h, rfl⟩⟩ else ⟨{0}, Or.inl rfl⟩

@[simp, grind =]
theorem coe_ofReal_nonpos {r : ℝ} (hr : r ≤ 0) : (ofReal r : Set ℝ) = {0} := by
  simp [ofReal, not_lt.mpr hr]
  rfl

@[simp, grind =]
theorem coe_ofReal_pos {r : ℝ} (hr : 0 < r) : (ofReal r : Set ℝ) = Set.Ico 0 r := by
  simp [ofReal, hr]
  rfl

private lemma spec (R : HausdorffInterval) :
    (R : Set ℝ) = {0} ∨ ∃ δ : ℝ, 0 < δ ∧ (R : Set ℝ) = Set.Ico 0 δ := R.spec'

private lemma sSup_Ico_zero {δ : ℝ} (hδ : 0 < δ) : sSup (Set.Ico (0 : ℝ) δ) = δ := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, Set.left_mem_Ico.mpr hδ⟩ fun _ hx ↦ (Set.mem_Ico.mp hx).2.le
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rcases le_or_gt δ ε with h | h
    · have h0 : (0 : ℝ) ≤ sSup (Set.Ico 0 δ) :=
        le_csSup (s := Set.Ico (0 : ℝ) δ) bddAbove_Ico (Set.left_mem_Ico.mpr hδ)
      linarith
    · have hmem : δ - ε ∈ Set.Ico (0 : ℝ) δ := ⟨sub_nonneg.mpr h.le, sub_lt_self δ hε⟩
      have hle := le_csSup (s := Set.Ico (0 : ℝ) δ) bddAbove_Ico hmem
      linarith

/-- Radius `sSup (R : Set ℝ)` of a `HausdorffInterval`. -/
noncomputable def radius (R : HausdorffInterval) : ℝ := sSup (R : Set ℝ)

theorem radius_nonneg (R : HausdorffInterval) : 0 ≤ R.radius := by
  rcases R.spec with h | ⟨δ, hδ, h⟩
  · simp [radius, h]
  · simp [radius, h, sSup_Ico_zero hδ, hδ.le]

@[simp]
theorem radius_ofReal {r : ℝ} (hr : 0 ≤ r) : (ofReal r).radius = r := by
  rcases hr.eq_or_lt with rfl | hpos
  · simp [radius]
  · simp [radius, coe_ofReal_pos hpos, sSup_Ico_zero hpos]

theorem ofReal_radius (R : HausdorffInterval) : ofReal R.radius = R := by
  refine SetLike.coe_injective ?_
  rcases R.spec with h | ⟨δ, hδ, h⟩
  · have hr : R.radius = 0 := by simp [radius, h]
    rw [hr, coe_ofReal_nonpos le_rfl, h]
  · have hr : R.radius = δ := by simp [radius, h, sSup_Ico_zero hδ]
    rw [hr, coe_ofReal_pos hδ, h]

theorem le_iff_radius_le (R S : HausdorffInterval) : R ≤ S ↔ R.radius ≤ S.radius := by
  change (R : Set ℝ) ⊆ S ↔ R.radius ≤ S.radius
  rcases R.spec with hR | ⟨δR, hδR, hR⟩ <;> rcases S.spec with hS | ⟨δS, hδS, hS⟩
  · simp [radius, hR, hS]
  · simp [radius, hR, hS, sSup_Ico_zero hδS, hδS.le, Set.singleton_subset_iff,
      Set.left_mem_Ico.mpr hδS]
  · simp only [radius, hR, hS, sSup_Ico_zero hδR, csSup_singleton]
    refine ⟨fun hsub ↦ ?_, fun hle ↦ absurd hle (not_le.mpr hδR)⟩
    exfalso
    have hmem : δR / 2 ∈ Set.Ico 0 δR := ⟨by linarith, by linarith⟩
    have := hsub hmem
    simp only [Set.mem_singleton_iff] at this
    linarith
  · simp only [radius, hR, hS, sSup_Ico_zero hδR, sSup_Ico_zero hδS]
    exact ⟨fun hsub ↦ by
      by_contra hlt
      rw [not_le] at hlt
      have := hsub ⟨hδS.le, hlt⟩
      exact this.2.ne rfl, fun hle x hx ↦ ⟨hx.1, hx.2.trans_le hle⟩⟩

theorem lt_iff_radius_lt (R S : HausdorffInterval) : R < S ↔ R.radius < S.radius := by
  rw [lt_iff_le_and_ne, lt_iff_le_not_ge]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(le_iff_radius_le R S).mp h1, fun h3 ↦ h2 ?_⟩
    rw [← R.ofReal_radius, ← S.ofReal_radius, le_antisymm ((le_iff_radius_le R S).mp h1) h3]
  · rintro ⟨h1, h2⟩
    exact ⟨(le_iff_radius_le R S).mpr h1, fun heq ↦ h2 (heq ▸ le_rfl)⟩

private lemma image2_add_Ico {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Set.image2 (· + ·) (Set.Ico 0 a) (Set.Ico 0 b) = Set.Ico 0 (a + b) := by
  ext x
  simp only [Set.mem_image2, Set.mem_Ico]
  constructor
  · rintro ⟨r, ⟨hr0, hr1⟩, s, ⟨hs0, hs1⟩, rfl⟩
    exact ⟨add_nonneg hr0 hs0, add_lt_add hr1 hs1⟩
  · rintro ⟨hx0, hx1⟩
    have hsum : 0 < a + b := add_pos ha hb
    have hr1 : a / (a + b) * x < a :=
      (mul_lt_mul_of_pos_left hx1 (div_pos ha hsum)).trans_eq (div_mul_cancel₀ _ hsum.ne')
    have hs1 : b / (a + b) * x < b :=
      (mul_lt_mul_of_pos_left hx1 (div_pos hb hsum)).trans_eq (div_mul_cancel₀ _ hsum.ne')
    refine ⟨(a / (a + b)) * x, ⟨mul_nonneg (div_nonneg ha.le hsum.le) hx0, hr1⟩,
      (b / (a + b)) * x, ⟨mul_nonneg (div_nonneg hb.le hsum.le) hx0, hs1⟩, ?_⟩
    field_simp

/-- Componentwise addition $R +_{\mathrm{cpwise}} S = \{r + s \mid r \in R, s \in S\}$. -/
noncomputable def cpwiseAdd (R S : HausdorffInterval) : HausdorffInterval :=
  ⟨Set.image2 (· + ·) (R : Set ℝ) (S : Set ℝ), by
    rcases R.spec with hR | ⟨δR, hδR, hR⟩ <;> rcases S.spec with hS | ⟨δS, hδS, hS⟩
    · left; ext x; simp [hR, hS]
    · right; refine ⟨δS, hδS, ?_⟩
      ext x; simp [hR, hS]
    · right; refine ⟨δR, hδR, ?_⟩
      ext x; simp [hR, hS]
    · right
      exact ⟨δR + δS, add_pos hδR hδS, by simpa only [hR, hS] using image2_add_Ico hδR hδS⟩⟩

@[simp]
theorem coe_cpwiseAdd (R S : HausdorffInterval) :
    (cpwiseAdd R S : Set ℝ) = Set.image2 (· + ·) R S := rfl

@[simp]
theorem radius_cpwiseAdd (R S : HausdorffInterval) :
    (cpwiseAdd R S).radius = R.radius + S.radius := by
  rcases R.spec with hR | ⟨δR, hδR, hR⟩ <;> rcases S.spec with hS | ⟨δS, hδS, hS⟩
  · have h : (cpwiseAdd R S : Set ℝ) = {0} := by ext x; simp [hR, hS]
    simp [radius, h, hR, hS]
  · have h : (cpwiseAdd R S : Set ℝ) = Set.Ico 0 δS := by ext x; simp [hR, hS]
    simp [radius, h, hR, hS, sSup_Ico_zero hδS]
  · have h : (cpwiseAdd R S : Set ℝ) = Set.Ico 0 δR := by ext x; simp [hR, hS]
    simp [radius, h, hR, hS, sSup_Ico_zero hδR]
  · have h : (cpwiseAdd R S : Set ℝ) = Set.Ico 0 (δR + δS) := by
      simpa only [coe_cpwiseAdd, hR, hS] using image2_add_Ico hδR hδS
    simp [radius, h, hR, hS, sSup_Ico_zero hδR, sSup_Ico_zero hδS,
      sSup_Ico_zero (add_pos hδR hδS)]

/-- `HausdorffInterval` forms a genuine partial algebra on $\mathbb{R}_+$ (`Theorem HausDistDec`,
`lines 348–351`). -/
@[instance_reducible]
noncomputable instance instPartialAlgebra : PartialAlgebra HausdorffInterval where
  zero := ⟨{0}, Or.inl rfl⟩
  uplus := cpwiseAdd
  zero_le R := by
    change ({0} : Set ℝ) ⊆ R
    rcases R.spec with hR | ⟨δ, hδ, hR⟩
    · simp [hR]
    · simpa [hR] using hδ
  uplus_comm R S := SetLike.coe_injective (Set.image2_comm add_comm)
  uplus_le_uplus_left R S T h := Set.image2_subset h Subset.rfl
  uplus_lt_uplus R S R' S' hRS hR'S' := by
    rw [lt_iff_radius_lt] at hRS hR'S' ⊢
    rw [radius_cpwiseAdd, radius_cpwiseAdd]
    exact add_lt_add hRS hR'S'

/-- `sSup` (`HausdorffInterval.radius`) is a strictly monotone real-valued postmeasure on
`HausdorffInterval` (`Theorem HausDistDec`). -/
theorem isStrictlyMonotonePostmeasure_radius :
    IsStrictlyMonotonePostmeasure HausdorffInterval.radius := by
  refine ⟨⟨fun R ↦ ?_, fun R S hRS ↦ (lt_iff_radius_lt R S).mp hRS |>.le,
    fun R S ↦ (radius_cpwiseAdd R S).le⟩, fun R S hRS ↦ (lt_iff_radius_lt R S).mp hRS⟩
  change R.radius = 0 ↔ R = ⟨{0}, Or.inl rfl⟩
  constructor
  · intro hr
    rw [← R.ofReal_radius, hr]
    exact SetLike.coe_injective (coe_ofReal_nonpos le_rfl)
  · rintro rfl; change sSup ({0} : Set ℝ) = 0; simp

end HausdorffInterval

/-- Any nonnegative, symmetric, diagonal-vanishing distance `d : H → H → ℝ` belongs to
`InPostmeasureFamily` via `HausdorffInterval.ofReal`. -/
theorem inPostmeasureFamily_of_nonneg_symm_self.{u} {H : Type u} {d : H → H → ℝ}
    (hnn : ∀ A B, 0 ≤ d A B) (hcomm : ∀ A B, d A B = d B A) (hself : ∀ A, d A A = 0) :
    InPostmeasureFamily d :=
  ⟨ULift.{u} HausdorffInterval, instPartialAlgebraULift HausdorffInterval,
    fun A B ↦ ⟨HausdorffInterval.ofReal (d A B)⟩,
    fun R ↦ HausdorffInterval.radius R.down,
    ⟨fun A B ↦ congrArg (ULift.up ∘ HausdorffInterval.ofReal) (hcomm A B),
     fun A ↦ by
       dsimp only
       rw [hself A]
       exact congrArg ULift.up
         (SetLike.coe_injective (HausdorffInterval.coe_ofReal_nonpos le_rfl))⟩,
    ⟨fun R ↦ HausdorffInterval.isStrictlyMonotonePostmeasure_radius.1.1 R.down |>.trans
        ⟨fun h ↦ congrArg ULift.up h, fun h ↦ congrArg ULift.down h⟩,
     fun R S hRS ↦ HausdorffInterval.isStrictlyMonotonePostmeasure_radius.1.2.1 R.down S.down hRS,
     fun R S ↦ HausdorffInterval.isStrictlyMonotonePostmeasure_radius.1.2.2 R.down S.down⟩,
    fun A B ↦ (HausdorffInterval.radius_ofReal (hnn A B)).symm⟩

section HausdorffSVMetric

variable {X : Type*} [MetricSpace X]

private lemma hausdorffSVSet_eq_ofReal (A B : BoundedCloseds X) :
    {r : ℝ | 0 ≤ r ∧ (r = 0 ∨
        ¬ ((A : Set X) ∪ B ⊆ closedInfDistBall r A ∩ closedInfDistBall r B))} =
      (HausdorffInterval.ofReal (dist A B) : Set ℝ) := by
  ext r
  rw [Set.mem_ofPred_eq]
  by_cases h : A = B
  · subst h
    rw [dist_self, HausdorffInterval.coe_ofReal_nonpos le_rfl, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hr0, hr | hnot⟩
      · exact hr
      · exfalso
        exact hnot fun x hx ↦ by
          rcases hx with hxA | hxA <;>
            exact ⟨(infDist_zero_of_mem hxA).trans_le hr0, (infDist_zero_of_mem hxA).trans_le hr0⟩
    · rintro rfl; exact ⟨le_rfl, Or.inl rfl⟩
  · have hpos : 0 < dist A B := dist_pos.mpr h
    rw [HausdorffInterval.coe_ofReal_pos hpos, Set.mem_Ico]
    constructor
    · rintro ⟨hr0, rfl | hnot⟩
      · exact ⟨le_rfl, hpos⟩
      · refine ⟨hr0, not_le.mp fun hle ↦ hnot fun x hx ↦ ?_⟩
        have hfin : hausdorffEDist (A : Set X) B ≠ ⊤ := BoundedCloseds.hausdorffEDist_ne_top A B
        have hfin' : hausdorffEDist (B : Set X) A ≠ ⊤ := by rwa [hausdorffEDist_comm]
        rw [BoundedCloseds.dist_eq] at hle
        rcases hx with hxA | hxB
        · exact ⟨(infDist_zero_of_mem hxA).trans_le hr0,
            (infDist_le_hausdorffDist_of_mem hxA hfin).trans hle⟩
        · exact ⟨(infDist_le_hausdorffDist_of_mem hxB hfin').trans
              (by rw [hausdorffDist_comm]; exact hle),
            (infDist_zero_of_mem hxB).trans_le hr0⟩
    · rintro ⟨hr0, hrlt⟩
      refine ⟨hr0, ?_⟩
      rcases hr0.eq_or_lt with rfl | _
      · exact Or.inl rfl
      · right
        intro hsub
        apply hrlt.not_ge
        rw [BoundedCloseds.dist_eq]
        exact hausdorffDist_le_of_infDist hr0
          (fun a ha ↦ (hsub (Set.subset_union_left ha)).2)
          (fun b hb ↦ (hsub (Set.subset_union_right hb)).1)

/-- The set-valued Hausdorff metric $d^{sv}(A, B) \subset \mathbb{R}_+$ (`Theorem HausDistDec`,
`lines 348–350`): `{0} ∪ {r > 0 | ¬ (A ∪ B ⊆ A_r ∩ B_r)}`, realized inside `HausdorffInterval`. -/
noncomputable def hausdorffSVMetric (A B : BoundedCloseds X) : HausdorffInterval :=
  ⟨{r : ℝ | 0 ≤ r ∧ (r = 0 ∨
      ¬ ((A : Set X) ∪ B ⊆ closedInfDistBall r A ∩ closedInfDistBall r B))},
    by
      rw [hausdorffSVSet_eq_ofReal A B]
      exact (HausdorffInterval.ofReal (dist A B)).spec'⟩

@[simp, grind =]
theorem hausdorffSVMetric_eq_ofReal (A B : BoundedCloseds X) :
    hausdorffSVMetric A B = HausdorffInterval.ofReal (dist A B) :=
  SetLike.coe_injective (hausdorffSVSet_eq_ofReal A B)

theorem hausdorffSVMetric_radius (A B : BoundedCloseds X) :
    (hausdorffSVMetric A B).radius = dist A B := by
  rw [hausdorffSVMetric_eq_ofReal, HausdorffInterval.radius_ofReal dist_nonneg]

/-- `hausdorffSVMetric` is a genuine `sv-metric` on `BoundedCloseds X` (`Theorem HausDistDec`). -/
theorem isSVMetric_hausdorffSVMetric :
    IsSVMetric (hausdorffSVMetric (X := X)) := by
  refine ⟨fun A B ↦ ?_, fun A B C ↦ ?_, fun A B ↦ ?_⟩
  · rw [hausdorffSVMetric_eq_ofReal, hausdorffSVMetric_eq_ofReal, dist_comm]
  · rw [hausdorffSVMetric_eq_ofReal, hausdorffSVMetric_eq_ofReal, hausdorffSVMetric_eq_ofReal]
    change HausdorffInterval.ofReal (dist A B) ≤
      HausdorffInterval.cpwiseAdd (HausdorffInterval.ofReal (dist A C))
        (HausdorffInterval.ofReal (dist C B))
    rw [HausdorffInterval.le_iff_radius_le, HausdorffInterval.radius_cpwiseAdd,
      HausdorffInterval.radius_ofReal dist_nonneg, HausdorffInterval.radius_ofReal dist_nonneg,
      HausdorffInterval.radius_ofReal dist_nonneg]
    exact dist_triangle A C B
  · constructor
    · intro h
      have hr := congrArg HausdorffInterval.radius h
      have hz : (PartialAlgebra.zero : HausdorffInterval).radius = 0 := by
        change sSup ({0} : Set ℝ) = 0
        simp
      rw [hausdorffSVMetric_radius, hz] at hr
      exact eq_of_dist_eq_zero hr
    · rintro rfl
      apply SetLike.coe_injective
      change (hausdorffSVMetric A A : Set ℝ) = {0}
      rw [hausdorffSVMetric_eq_ofReal, dist_self, HausdorffInterval.coe_ofReal_nonpos le_rfl]

/-- Decomposition of the Hausdorff distance (`Theorem HausDistDec`, `lines 329–351`):
$d_H = \sup \circ d^{sv}$ as a real-valued postmeasure composed with an `sv-metric`. -/
theorem hausdorffDist_eq_sSup_svMetric (A B : BoundedCloseds X) :
    hausdorffDist (A : Set X) B = HausdorffInterval.radius (hausdorffSVMetric A B) := by
  rw [hausdorffSVMetric_radius, BoundedCloseds.dist_eq]

/-- `hausdorffDist` on `BoundedCloseds X` belongs to the postmeasure family
(`Theorem HausDistDec`, `line 334`). -/
theorem hausdorffDist_inPostmeasureFamily :
    InPostmeasureFamily (fun A B : BoundedCloseds X ↦ hausdorffDist (A : Set X) B) :=
  ⟨ULift HausdorffInterval, inferInstance, fun A B ↦ ⟨hausdorffSVMetric A B⟩,
    fun R ↦ HausdorffInterval.radius R.down,
    ⟨fun A B ↦ congrArg ULift.up (isSVMetric_hausdorffSVMetric.1 A B),
     fun A ↦ congrArg ULift.up (isSVMetric_hausdorffSVMetric.isSVPseudometric.isSVDistance.2 A)⟩,
    ⟨fun R ↦ (HausdorffInterval.isStrictlyMonotonePostmeasure_radius.1.1 R.down).trans
        ⟨fun h ↦ congrArg ULift.up h, fun h ↦ congrArg ULift.down h⟩,
     fun R S hRS ↦ HausdorffInterval.isStrictlyMonotonePostmeasure_radius.1.2.1 R.down S.down hRS,
     fun R S ↦ HausdorffInterval.isStrictlyMonotonePostmeasure_radius.1.2.2 R.down S.down⟩,
    fun A B ↦ hausdorffDist_eq_sSup_svMetric A B⟩

/-- First set-valued distance expression in `Theorem HausDistDec` (`lines 341–342`):
its supremum equals `hausdorffDist A B`. -/
theorem sSup_hausdorffPointwiseSet_eq (A B : BoundedCloseds X) :
    sSup ((fun a : X ↦ infDist a B) '' (A : Set X) ∪
      (fun b : X ↦ infDist b A) '' (B : Set X)) = hausdorffDist (A : Set X) B := by
  have hne : ((fun a : X ↦ infDist a B) '' (A : Set X) ∪
      (fun b : X ↦ infDist b A) '' (B : Set X)).Nonempty :=
    ⟨infDist A.nonempty.some B, Or.inl ⟨A.nonempty.some, A.nonempty.some_mem, rfl⟩⟩
  have hfin : hausdorffEDist (A : Set X) B ≠ ⊤ := BoundedCloseds.hausdorffEDist_ne_top A B
  have hfin' : hausdorffEDist (B : Set X) A ≠ ⊤ := by rwa [hausdorffEDist_comm]
  refine le_antisymm ?_ ?_
  · refine csSup_le hne ?_
    rintro r (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact infDist_le_hausdorffDist_of_mem ha hfin
    · rw [hausdorffDist_comm]
      exact infDist_le_hausdorffDist_of_mem hb hfin'
  · have hbdd : BddAbove ((fun a : X ↦ infDist a B) '' (A : Set X) ∪
        (fun b : X ↦ infDist b A) '' (B : Set X)) := ⟨hausdorffDist (A : Set X) B, by
      rintro r (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact infDist_le_hausdorffDist_of_mem ha hfin
      · rw [hausdorffDist_comm]; exact infDist_le_hausdorffDist_of_mem hb hfin'⟩
    refine hausdorffDist_le_of_infDist (le_trans infDist_nonneg
      (le_csSup hbdd (Or.inl ⟨A.nonempty.some, A.nonempty.some_mem, rfl⟩))) ?_ ?_
    · exact fun a ha ↦ le_csSup hbdd (Or.inl ⟨a, ha, rfl⟩)
    · exact fun b hb ↦ le_csSup hbdd (Or.inr ⟨b, hb, rfl⟩)

end HausdorffSVMetric

end HausdorffDecomposition

/-! ### Multipath-Valued Metric and Length Spaces (`Example PractSvMetEx1`, `Remark PracSvMetRmk`)
-/

section MultipathMetric

/-- The discrete grid $Y_m = \{0/k, 1/k, \dots, k/k\}^n \subset [0, 1]^n$ (`Example PractSvMetEx1`,
`line 360`). Note that `Y_m` has `(k + 1)^n` points rather than `k^n`. -/
def gridY (n k : ℕ) : Set (Fin n → ℝ) :=
  {y | ∀ i : Fin n, ∃ j : Fin (k + 1), y i = (j : ℝ) / k}

/-- Definitional unfolding of `Metric.gridY`. -/
theorem gridY_def (n k : ℕ) :
    gridY n k = {y | ∀ i : Fin n, ∃ j : Fin (k + 1), y i = (j : ℝ) / k} := rfl

theorem gridY_subset_unitCube {n k : ℕ} (hk : 1 ≤ k) :
    gridY n k ⊆ {y : Fin n → ℝ | ∀ i, y i ∈ Set.Icc (0 : ℝ) 1} := by
  intro y hy i
  obtain ⟨j, hj⟩ := hy i
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [hj]
  refine ⟨div_nonneg (Nat.cast_nonneg _) hkpos.le, div_le_one_of_le₀ ?_ hkpos.le⟩
  exact_mod_cast Nat.le_of_lt_succ j.isLt

theorem gridY_finite (n k : ℕ) : (gridY n k).Finite := by
  have heq : gridY n k =
      Set.range (fun f : Fin n → Fin (k + 1) ↦ fun i ↦ ((f i : ℕ) : ℝ) / k) := by
    ext y
    simp only [gridY, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · intro hy
      choose f hf using hy
      exact ⟨f, funext fun i ↦ (hf i).symm⟩
    · rintro ⟨f, rfl⟩ i
      exact ⟨f i, rfl⟩
  rw [heq]
  exact Set.finite_range _

theorem gridY_nonempty (n k : ℕ) : (gridY n k).Nonempty :=
  ⟨fun _ ↦ 0, fun _ ↦ ⟨0, by simp⟩⟩

/-- Discrete grid approximation $f(Y_m)$ inside `Metric.FiniteSubset X ((k + 1) ^ n)`
(`Example PractSvMetEx1`, `line 362`–`364`). -/
noncomputable def discreteGridSubset {X : Type*} {n k : ℕ} (f : (Fin n → ℝ) → X) :
    Metric.FiniteSubset X ((k + 1) ^ n) := by
  classical
  let s : Finset X := Finset.univ.image (fun g : Fin n → Fin (k + 1) ↦ f fun i ↦ (g i : ℝ) / k)
  refine ⟨s, Finset.image_nonempty.mpr Finset.univ_nonempty, ?_⟩
  exact Finset.card_image_le.trans (by simp)

@[simp]
theorem mem_discreteGridSubset_iff {X : Type*} {n k : ℕ} {f : (Fin n → ℝ) → X} {x : X} :
    x ∈ (discreteGridSubset (k := k) f).val ↔ ∃ y ∈ gridY n k, f y = x := by
  classical
  simp only [discreteGridSubset, Finset.mem_image, Finset.mem_univ, true_and, gridY,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨fun i ↦ (g i : ℝ) / k, fun i ↦ ⟨g i, rfl⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    choose g hg using hy
    refine ⟨g, congrArg f (funext fun i ↦ (hg i).symm)⟩

section PathLengthAlgebra

variable {X : Type*} [MetricSpace X] {m : ℕ}

/-- Extended path length of a continuous path `γ : Path A B` in `Metric.FiniteSubset X m` using
`curveLength` from `PaperLib.Topology.EMetricSpace.RectifiableCurve`. -/
noncomputable def pathLength {A B : Metric.FiniteSubset X m} (γ : Path A B) : ℝ≥0∞ :=
  curveLength (γ : unitInterval → Metric.FiniteSubset X m)

/-- Definitional unfolding of `Metric.pathLength`. -/
theorem pathLength_def {A B : Metric.FiniteSubset X m} (γ : Path A B) :
    pathLength γ = curveLength (γ : unitInterval → Metric.FiniteSubset X m) := rfl

@[simp]
theorem pathLength_refl (A : Metric.FiniteSubset X m) : pathLength (Path.refl A) = 0 := by
  rw [pathLength_def, curveLength_def]
  exact Path.eVariationOn_refl A

/-- Additivity of path length under path concatenation (`Remark PracSvMetRmk`, `line 398`),
proved via `TauCeti`'s `Path.eVariationOn_trans`. -/
@[simp]
theorem pathLength_trans {A B C : Metric.FiniteSubset X m} (γ : Path A B) (η : Path B C) :
    pathLength (γ.trans η) = pathLength γ + pathLength η := by
  rw [pathLength_def, curveLength_def, Path.eVariationOn_trans]
  rfl

/-- Lower bound: the Hausdorff edistance between endpoints is at most `pathLength γ`. -/
theorem edist_le_pathLength {A B : Metric.FiniteSubset X m} (γ : Path A B) :
    edist A B ≤ pathLength γ := by
  rw [pathLength_def, curveLength_def]
  simpa only [γ.source, γ.target] using
    eVariationOn.edist_le (γ : unitInterval → Metric.FiniteSubset X m)
      (Set.mem_univ (0 : unitInterval)) (Set.mem_univ (1 : unitInterval))

/-- A family of paths between objects in `Metric.FiniteSubset X m`, evaluated by minimum path
length $l_{\min}(\Gamma) := \inf_{\gamma \in \Gamma} \mathrm{length}(\gamma)$
(`Example PractSvMetEx1`, `lines 375–389`). -/
noncomputable def minPathLength (Γ : Set (Σ A B : Metric.FiniteSubset X m, Path A B)) : ℝ≥0∞ :=
  ⨅ γ ∈ Γ, pathLength γ.2.2

/-- Pointwise concatenation of two path families (`Example PractSvMetEx1`, `line 381`). -/
def pathConcat (Γ Γ' : Set (Σ A B : Metric.FiniteSubset X m, Path A B)) :
    Set (Σ A B : Metric.FiniteSubset X m, Path A B) :=
  {p | ∃ (A B C : Metric.FiniteSubset X m) (γ : Path A B) (η : Path B C),
    ⟨A, B, γ⟩ ∈ Γ ∧ ⟨B, C, η⟩ ∈ Γ' ∧ p = ⟨A, C, γ.trans η⟩}

/-- Minimum path length turns pointwise concatenation into addition when endpoints match
(`Remark PracSvMetRmk`, `line 398`). -/
theorem minPathLength_pathConcat_eq_add
    {Γ Γ' : Set (Σ A B : Metric.FiniteSubset X m, Path A B)}
    (hmatch : ∀ p ∈ Γ, ∀ q ∈ Γ', p.2.1 = q.1) :
    minPathLength (pathConcat Γ Γ') = minPathLength Γ + minPathLength Γ' := by
  refine le_antisymm ?_ ?_
  · rw [minPathLength, minPathLength, minPathLength, ENNReal.iInf_add]
    refine le_iInf fun p ↦ ?_
    rw [ENNReal.iInf_add]
    refine le_iInf fun hp ↦ ?_
    rw [ENNReal.add_iInf]
    refine le_iInf fun q ↦ ?_
    rw [ENNReal.add_iInf]
    refine le_iInf fun hq ↦ ?_
    rcases p with ⟨A, B, γ⟩
    rcases q with ⟨B', C, η⟩
    have hB : B = B' := hmatch ⟨A, B, γ⟩ hp ⟨B', C, η⟩ hq
    subst hB
    calc
      ⨅ r ∈ pathConcat Γ Γ', pathLength r.2.2 ≤ pathLength (γ.trans η) :=
        iInf₂_le (f := fun r (_ : r ∈ pathConcat Γ Γ') ↦ pathLength r.2.2)
          ⟨A, C, γ.trans η⟩ ⟨A, B, C, γ, η, hp, hq, rfl⟩
      _ = pathLength γ + pathLength η := pathLength_trans γ η
  · rw [minPathLength, minPathLength, minPathLength]
    refine le_iInf₂ fun p ⟨A, B, C, γ, η, hγ, hη, hp⟩ ↦ ?_
    rw [hp, pathLength_trans]
    exact add_le_add
      (iInf₂_le (f := fun q (_ : q ∈ Γ) ↦ pathLength q.2.2) ⟨A, B, γ⟩ hγ)
      (iInf₂_le (f := fun q (_ : q ∈ Γ') ↦ pathLength q.2.2) ⟨B, C, η⟩ hη)

/-- The extended multipath distance $d_m(f, g) := l_{\min}(\mathrm{Paths}_{A_m, B_m}(FS_m(X)))$
(`Remark PracSvMetRmk`, `line 396`) defined on parameterizations `f, g : (Fin n → ℝ) → X`. -/
noncomputable def multipathEDist {n k : ℕ} (f g : (Fin n → ℝ) → X) : ℝ≥0∞ :=
  ⨅ γ : Path (discreteGridSubset (k := k) f) (discreteGridSubset (k := k) g), pathLength γ

/-- Definitional unfolding of `Metric.multipathEDist`. -/
theorem multipathEDist_def {n k : ℕ} (f g : (Fin n → ℝ) → X) :
    multipathEDist (k := k) f g =
      ⨅ γ : Path (discreteGridSubset (k := k) f) (discreteGridSubset (k := k) g), pathLength γ :=
  rfl

/-- `multipathEDist` is an extended pseudometric on parameterizations `(Fin n → ℝ) → X`
(`Remark PracSvMetRmk`). -/
theorem isEPseudometricFun_multipathEDist (n k : ℕ) :
    IsEPseudometricFun (fun f g : (Fin n → ℝ) → X ↦ multipathEDist (k := k) f g) := by
  refine ⟨fun f g ↦ ?_, fun f g h ↦ ?_, fun f ↦ ?_⟩
  · refine le_antisymm (le_iInf fun γ ↦ ?_) (le_iInf fun γ ↦ ?_)
    · refine (iInf_le _ γ.symm).trans_eq ?_
      simp [pathLength_def, curveLength_def]
    · refine (iInf_le _ γ.symm).trans_eq ?_
      simp [pathLength_def, curveLength_def]
  · dsimp only
    rw [multipathEDist_def f h, ENNReal.iInf_add]
    refine le_iInf fun γ ↦ ?_
    rw [multipathEDist_def h g, ENNReal.add_iInf]
    refine le_iInf fun η ↦ ?_
    exact (iInf_le _ (γ.trans η)).trans_eq (pathLength_trans γ η)
  · exact le_antisymm ((iInf_le _ (Path.refl _)).trans_eq (pathLength_refl _)) zero_le

/-- Hausdorff distance lower bound: $d_H(A_m, B_m) \le d_m(f, g)$ (`Remark PracSvMetRmk`). -/
theorem edist_discreteGridSubset_le_multipathEDist {n k : ℕ} (f g : (Fin n → ℝ) → X) :
    edist (discreteGridSubset (k := k) f) (discreteGridSubset (k := k) g) ≤
      multipathEDist (k := k) f g :=
  le_iInf fun γ ↦ edist_le_pathLength γ

/-- Exact coincidence $d_m(f, g) = d_H(A_m, B_m)$ whenever `Metric.FiniteSubset X ((k + 1) ^ n)`
is a length space (`Remark PracSvMetRmk`, `line 400`). -/
theorem multipathEDist_eq_edist_of_isLengthSpace {n k : ℕ}
    [TauCeti.IsLengthSpace (Metric.FiniteSubset X ((k + 1) ^ n))] (f g : (Fin n → ℝ) → X) :
    multipathEDist (k := k) f g =
      edist (discreteGridSubset (k := k) f) (discreteGridSubset (k := k) g) := by
  refine le_antisymm ?_ (edist_discreteGridSubset_le_multipathEDist f g)
  rw [TauCeti.IsLengthSpace.edist_eq_iInf]
  refine le_iInf₂ fun η hη ↦ ?_
  let γ : Path (discreteGridSubset (k := k) f) (discreteGridSubset (k := k) g) :=
    { toFun := (Set.Icc (0 : ℝ) 1).domRestrict η
      continuous_toFun := hη.continuousOn.domRestrict
      source' := hη.source
      target' := hη.target }
  have hlen : pathLength γ = eVariationOn η (Set.Icc 0 1) := by
    rw [pathLength_def, curveLength_def, ← Path.eVariationOn_extend]
    refine eVariationOn.eq_of_eqOn fun t ht ↦ ?_
    exact γ.extend_apply ht
  exact (iInf_le _ γ).trans_eq hlen

end PathLengthAlgebra

end MultipathMetric

end Papers.arxiv_2503_10815

end
