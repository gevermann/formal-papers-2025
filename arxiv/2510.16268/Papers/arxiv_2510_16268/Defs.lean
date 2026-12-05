module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Babu G. V. R., Ratna Babu D, Alemayehu
   Negash, "Common Fixed Point Theorems Of Weakly Compatible Maps Satisfying (f,g)-Weakly
   Contractive Condition And Invariant Approximation Results", arXiv:2510.16268,
   https://arxiv.org/abs/2510.16268v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.WeakContraction
public import PaperLib.Analysis.Normed.BestApproximation
public import Mathlib.Analysis.Convex.Basic

/-!
# Core Definitions and Upstream Recalls for $(f, g)$-Weak Contractions

Foundational definitions, upstream recalls, and basic metric-space bridges supporting the
formalization of Babu, Ratna Babu, and Negash (*Common Fixed Point Theorems Of Weakly Compatible
Maps Satisfying $(f, g)$-Weakly Contractive Condition And Invariant Approximation Results*,
`arXiv:2510.16268v1`, `D_Ratna_Babu.tex`).

## Main declarations

- **Upstream recalls**: `WeakContractionClass`, `WeaklyContractiveOn`, `WeaklyContractive`,
  `rhoades_weaklyContractive_principle`, `WeaklyCompatible`, `WeaklyContractiveWrt`,
  `beg_abbas_commonFixedPt`, `bestApproxSet`, `setOf_dist_eq_infDist_eq_metricProjSet`.
- **Contractions and nonexpansive maps**: `IsContractionMap`, `IsNonexpansiveMap`, and bridges to
  `ContractingWith`, `LipschitzWith 1`, and `IsWeaklyContractive`.
- **Azam–Shakeel contractive condition**: `IsAzamShakeelContractive`,
  `IsAzamShakeelContractive.dist_le`, `IsAzamShakeelContractive.eq_of_commonFixedPt`.
- **$(f, g)$-weakly contractive maps and max variant**: `IsFGWeaklyContractive`,
  `IsFGWeaklyContractive.symm`, `isFGWeaklyContractive_comm`, `isFGWeaklyContractive_self_iff`,
  `isFGWeaklyContractive_id_iff`, `IsFGWeaklyContractive.dist_le_min`,
  `IsFGWeaklyContractive.dist_le_left`, `IsFGWeaklyContractive.dist_le_right`,
  `IsFGWeaklyContractive.restrict`, `IsFGWeaklyContractive.eq_of_commonFixedPt`,
  `IsWeakContractiveMax`, `IsFGWeaklyContractive.isWeakContractiveMax`.

## Source correspondence

- `D_Ratna_Babu.tex` (`arXiv:2510.16268v1`), Section 1 & Section 3:
  - Definition 1.1: `IsContractionMap`, `IsNonexpansiveMap`.
  - Control class $\Psi$, Definition 1.2 & Theorem 1.4: `WeakContractionClass`,
    `WeaklyContractiveOn`, `WeaklyContractive`, `rhoades_weaklyContractive_principle`.
  - Definition 1.5 & Theorem 1.6: `WeaklyCompatible`, `WeaklyContractiveWrt`,
    `beg_abbas_commonFixedPt`.
  - Theorem 1.7 predicate: `IsAzamShakeelContractive`.
  - Definition 1.8 & Remark 2.4: `IsFGWeaklyContractive`, `IsWeakContractiveMax`.
  - Definition 3.1: `bestApproxSet`, `setOf_dist_eq_infDist_eq_metricProjSet`.
-/

public section

namespace Papers.arxiv_2510_16268

open Filter Function Set
open scoped Topology NNReal

section UpstreamRecalls

/-- Recall of the Alber–Guerre-Delabrière / Rhoades control-function class $\Psi$
(`D_Ratna_Babu.tex`, lines 84–86) from `PaperLib.Topology.FixedPoint.WeakContraction`. -/
abbrev WeakContractionClass : (ℝ → ℝ) → Prop :=
  IsWeakContractionFun

/-- Recall of Rhoades weak contractivity on a nonempty subset $K$ (`D_Ratna_Babu.tex`,
Definition 1.2, lines 90–93) from `PaperLib.Topology.FixedPoint.WeakContraction`. -/
abbrev WeaklyContractiveOn {X : Type*} [PseudoMetricSpace X] : Set X → (X → X) → Prop :=
  IsWeaklyContractiveOn

/-- Recall of global Rhoades weak contractivity (`D_Ratna_Babu.tex`, Definition 1.2) from
`PaperLib.Topology.FixedPoint.WeakContraction`. -/
abbrev WeaklyContractive {X : Type*} [PseudoMetricSpace X] : (X → X) → Prop :=
  IsWeaklyContractive

/-- **Theorem 1.4 (Rhoades weakly contractive principle)** (`D_Ratna_Babu.tex`, lines 109–111):
every weakly contractive self-map on a nonempty complete metric space admits a unique fixed point.
Recalled from `PaperLib.Topology.FixedPoint.WeakContraction`. -/
theorem rhoades_weaklyContractive_principle {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {T : X → X} (hT : IsWeaklyContractive T) :
    ∃! p : X, IsFixedPt T p :=
  hT.existsUnique_fixedPt

/-- Recall of Jungck weak compatibility (`D_Ratna_Babu.tex`, Theorem 1.6) from
`PaperLib.Topology.FixedPoint.WeakContraction`. -/
abbrev WeaklyCompatible {X : Type*} : (X → X) → (X → X) → Prop :=
  Function.WeaklyCompatible

/-- Recall of weak contractivity of $T$ with respect to $f$ (`D_Ratna_Babu.tex`, Definition 1.5,
lines 119–125) from `PaperLib.Topology.FixedPoint.WeakContraction`. -/
abbrev WeaklyContractiveWrt {X : Type*} [PseudoMetricSpace X] : (X → X) → (X → X) → Prop :=
  IsWeaklyContractiveWrt

/-- **Theorem 1.6 (Beg and Abbas)** (`D_Ratna_Babu.tex`, lines 127–129): if $T$ is weakly
contractive with respect to $f$, $(T, f)$ is weakly compatible, $T(X) \subseteq f(X)$, and $f(X)$
is complete, then $T$ and $f$ have a unique common fixed point in $X$. Recalled from
`PaperLib.Topology.FixedPoint.WeakContraction`. -/
theorem beg_abbas_commonFixedPt {X : Type*} [MetricSpace X] [Nonempty X] {T f : X → X}
    (h : IsWeaklyContractiveWrt T f) (hcompat : Function.WeaklyCompatible T f)
    (hrange : range T ⊆ range f) (hcomp : IsComplete (range f)) :
    ∃! z : X, T z = z ∧ f z = z :=
  h.existsUnique_commonFixedPt hcompat hrange hcomp

/-- Recall of the set of best approximations $P_M(u)$ (`D_Ratna_Babu.tex`, Definition 3.1,
lines 757–759) as `NormedSpace.metricProjSet M u`. -/
abbrev bestApproxSet {X : Type*} [PseudoMetricSpace X] (M : Set X) (u : X) : Set X :=
  NormedSpace.metricProjSet M u

/-- The best-approximation set $\{x \in M \mid d(x, u) = \mathrm{infDist}(u, M)\}$ coincides with
`NormedSpace.metricProjSet M u`. -/
theorem setOf_dist_eq_infDist_eq_metricProjSet {X : Type*} [PseudoMetricSpace X]
    (M : Set X) (u : X) :
    {x ∈ M | dist x u = Metric.infDist u M} = NormedSpace.metricProjSet M u := by
  ext x
  simp only [Set.mem_sep_iff, NormedSpace.mem_metricProjSet_iff, dist_comm]

end UpstreamRecalls

section ContractionsAndNonexpansive

variable {X : Type*}

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *contraction map* if there exists
$k \in [0, 1)$ such that $d(Tx, Ty) \le k\, d(x, y)$ for all $x, y \in X$. -/
def IsContractionMap [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ x y, dist (T x) (T y) ≤ k * dist x y

/-- Unfolding identity for `IsContractionMap T`. -/
lemma isContractionMap_def [PseudoMetricSpace X] (T : X → X) :
    IsContractionMap T =
      (∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ x y, dist (T x) (T y) ≤ k * dist x y) := by
  rfl

/-- Unfolding characterization of `IsContractionMap T`. -/
@[grind =]
lemma isContractionMap_iff [PseudoMetricSpace X] {T : X → X} :
    IsContractionMap T ↔
      ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ x y, dist (T x) (T y) ≤ k * dist x y :=
  Iff.rfl

/-- On a metric space, `IsContractionMap T` holds if and only if `T` is `ContractingWith K` for
some $K : \mathbb{R}_{\ge 0}$. -/
theorem isContractionMap_iff_exists_contractingWith [MetricSpace X] {T : X → X} :
    IsContractionMap T ↔ ∃ K : ℝ≥0, ContractingWith K T := by
  refine ⟨fun ⟨k, hk0, hk1, hdist⟩ ↦ ?_, fun ⟨K, hK⟩ ↦ ?_⟩
  · refine ⟨⟨k, hk0⟩, Subtype.mk_lt_mk.mpr hk1, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    exact hdist x y
  · exact ⟨(K : ℝ), K.coe_nonneg, NNReal.coe_lt_one.mpr hK.1, hK.dist_le_mul⟩

/-- Every contraction map on a pseudometric space is Rhoades weakly contractive with linear control
function $t \mapsto (1 - k) t$. -/
theorem IsContractionMap.isWeaklyContractive [PseudoMetricSpace X] {T : X → X}
    (hT : IsContractionMap T) : IsWeaklyContractive T := by
  obtain ⟨k, _, hk1, hdist⟩ := hT
  refine ⟨fun t ↦ (1 - k) * t, isWeakContractionFun_const_mul (sub_pos.mpr hk1), fun x y ↦ ?_⟩
  linarith [hdist x y]

/-- A self-mapping $T : X \to X$ on a pseudometric space is *nonexpansive* if
$d(Tx, Ty) \le d(x, y)$ for all $x, y \in X$. -/
def IsNonexpansiveMap [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∀ x y, dist (T x) (T y) ≤ dist x y

/-- Unfolding identity for `IsNonexpansiveMap T`. -/
lemma isNonexpansiveMap_def [PseudoMetricSpace X] (T : X → X) :
    IsNonexpansiveMap T = ∀ x y, dist (T x) (T y) ≤ dist x y := by
  rfl

/-- Unfolding characterization of `IsNonexpansiveMap T`. -/
@[grind =]
lemma isNonexpansiveMap_iff [PseudoMetricSpace X] {T : X → X} :
    IsNonexpansiveMap T ↔ ∀ x y, dist (T x) (T y) ≤ dist x y :=
  Iff.rfl

/-- A self-mapping on a pseudometric space is nonexpansive if and only if it is $1$-Lipschitz. -/
theorem isNonexpansiveMap_iff_lipschitzWith_one [PseudoMetricSpace X] {T : X → X} :
    IsNonexpansiveMap T ↔ LipschitzWith 1 T := by
  simp only [isNonexpansiveMap_iff, lipschitzWith_iff_dist_le_mul, NNReal.coe_one, one_mul]

/-- Every contraction map on a pseudometric space is nonexpansive. -/
theorem IsContractionMap.isNonexpansiveMap [PseudoMetricSpace X] {T : X → X}
    (hT : IsContractionMap T) : IsNonexpansiveMap T :=
  fun x y ↦ hT.isWeaklyContractive.dist_le x y

end ContractionsAndNonexpansive

section AzamShakeel

variable {X : Type*}

/-- Three self-mappings $T, f, g : X \to X$ on a pseudometric space satisfy the *Azam–Shakeel
contractive condition* if there exists $\psi \in \Psi$ such that
$d(gx, Ty) \le d(fx, fy) - \psi(d(fx, fy))$ for all $x, y \in X$. -/
def IsAzamShakeelContractive [PseudoMetricSpace X] (T f g : X → X) : Prop :=
  ∃ ψ, IsWeakContractionFun ψ ∧ ∀ x y, dist (g x) (T y) ≤ dist (f x) (f y) - ψ (dist (f x) (f y))

/-- Unfolding identity for `IsAzamShakeelContractive T f g`. -/
lemma isAzamShakeelContractive_def [PseudoMetricSpace X] (T f g : X → X) :
    IsAzamShakeelContractive T f g =
      (∃ ψ, IsWeakContractionFun ψ ∧
        ∀ x y, dist (g x) (T y) ≤ dist (f x) (f y) - ψ (dist (f x) (f y))) := by
  rfl

/-- Unfolding characterization of `IsAzamShakeelContractive T f g`. -/
@[grind =]
lemma isAzamShakeelContractive_iff [PseudoMetricSpace X] {T f g : X → X} :
    IsAzamShakeelContractive T f g ↔
      ∃ ψ, IsWeakContractionFun ψ ∧
        ∀ x y, dist (g x) (T y) ≤ dist (f x) (f y) - ψ (dist (f x) (f y)) :=
  Iff.rfl

namespace IsAzamShakeelContractive

/-- Nonexpansiveness bound relative to $f$ for an Azam–Shakeel contractive triple:
$d(gx, Ty) \le d(fx, fy)$ for all $x, y \in X$. -/
lemma dist_le [PseudoMetricSpace X] {T f g : X → X}
    (h : IsAzamShakeelContractive T f g) (x y : X) :
    dist (g x) (T y) ≤ dist (f x) (f y) := by
  obtain ⟨ψ, hψ, hdist⟩ := h
  exact (hdist x y).trans (sub_le_self _ (hψ.map_nonneg dist_nonneg))

/-- Any two common fixed points of an Azam–Shakeel contractive triple on a metric space coincide. -/
theorem eq_of_commonFixedPt [MetricSpace X] {T f g : X → X}
    (h : IsAzamShakeelContractive T f g) {p q : X}
    (hp : T p = p ∧ f p = p ∧ g p = p) (hq : T q = q ∧ f q = q ∧ g q = q) : p = q := by
  obtain ⟨ψ, hψ, hdist⟩ := h
  have hle : dist p q ≤ dist p q - ψ (dist p q) := by
    calc dist p q
        = dist (g p) (T q) := by rw [hp.2.2, hq.1]
      _ ≤ dist (f p) (f q) - ψ (dist (f p) (f q)) := hdist p q
      _ = dist p q - ψ (dist p q) := by rw [hp.2.1, hq.2.1]
  exact dist_eq_zero.mp
    ((hψ.map_eq_zero_iff dist_nonneg).mp (le_antisymm (by linarith) (hψ.map_nonneg dist_nonneg)))

end IsAzamShakeelContractive

end AzamShakeel

section FGWeaklyContractive

variable {X : Type*}

/-- A self-mapping $T : X \to X$ on a pseudometric space is *$(f, g)$-weakly contractive* if there
exists $\psi \in \Psi$ such that
$d(Tx, Ty) \le \min\{d(fx, gy) - \psi(d(fx, gy)),\, d(gx, fy) - \psi(d(gx, fy))\}$
for all $x, y \in X$. -/
def IsFGWeaklyContractive [PseudoMetricSpace X] (T f g : X → X) : Prop :=
  ∃ ψ, IsWeakContractionFun ψ ∧
    ∀ x y, dist (T x) (T y) ≤
      min (dist (f x) (g y) - ψ (dist (f x) (g y))) (dist (g x) (f y) - ψ (dist (g x) (f y)))

/-- Unfolding identity for `IsFGWeaklyContractive T f g`. -/
lemma isFGWeaklyContractive_def [PseudoMetricSpace X] (T f g : X → X) :
    IsFGWeaklyContractive T f g =
      (∃ ψ, IsWeakContractionFun ψ ∧
        ∀ x y, dist (T x) (T y) ≤
          min (dist (f x) (g y) - ψ (dist (f x) (g y)))
            (dist (g x) (f y) - ψ (dist (g x) (f y)))) := by
  rfl

/-- Unfolding characterization of `IsFGWeaklyContractive T f g`. -/
@[grind =]
lemma isFGWeaklyContractive_iff [PseudoMetricSpace X] {T f g : X → X} :
    IsFGWeaklyContractive T f g ↔
      ∃ ψ, IsWeakContractionFun ψ ∧
        ∀ x y, dist (T x) (T y) ≤
          min (dist (f x) (g y) - ψ (dist (f x) (g y)))
            (dist (g x) (f y) - ψ (dist (g x) (f y))) :=
  Iff.rfl

/-- Symmetry of `IsFGWeaklyContractive` in the companion maps $f$ and $g$. -/
theorem IsFGWeaklyContractive.symm [PseudoMetricSpace X] {T f g : X → X}
    (h : IsFGWeaklyContractive T f g) : IsFGWeaklyContractive T g f := by
  obtain ⟨ψ, hψ, hdist⟩ := h
  exact ⟨ψ, hψ, fun x y ↦ by simpa only [min_comm] using hdist x y⟩

/-- Symmetry equivalence for `IsFGWeaklyContractive` in the companion maps $f$ and $g$. -/
theorem isFGWeaklyContractive_comm [PseudoMetricSpace X] {T f g : X → X} :
    IsFGWeaklyContractive T f g ↔ IsFGWeaklyContractive T g f :=
  ⟨IsFGWeaklyContractive.symm, IsFGWeaklyContractive.symm⟩

/-- Specialization of `IsFGWeaklyContractive` to equal companion maps coincides with
`IsWeaklyContractiveWrt`. -/
theorem isFGWeaklyContractive_self_iff [PseudoMetricSpace X] {T f : X → X} :
    IsFGWeaklyContractive T f f ↔ IsWeaklyContractiveWrt T f := by
  simp only [isFGWeaklyContractive_iff, isWeaklyContractiveWrt_iff, min_self]

/-- Specialization of `IsFGWeaklyContractive` to `(id, id)` coincides with
`IsWeaklyContractive`. -/
theorem isFGWeaklyContractive_id_iff [PseudoMetricSpace X] {T : X → X} :
    IsFGWeaklyContractive T id id ↔ IsWeaklyContractive T :=
  isFGWeaklyContractive_self_iff.trans isWeaklyContractiveWrt_id_iff

namespace IsFGWeaklyContractive

/-- Minimum nonexpansiveness bound for an $(f, g)$-weakly contractive map:
$d(Tx, Ty) \le \min\{d(fx, gy),\, d(gx, fy)\}$. -/
lemma dist_le_min [PseudoMetricSpace X] {T f g : X → X}
    (h : IsFGWeaklyContractive T f g) (x y : X) :
    dist (T x) (T y) ≤ min (dist (f x) (g y)) (dist (g x) (f y)) := by
  obtain ⟨ψ, hψ, hdist⟩ := h
  exact (hdist x y).trans (min_le_min
    (sub_le_self _ (hψ.map_nonneg dist_nonneg))
    (sub_le_self _ (hψ.map_nonneg dist_nonneg)))

/-- Left nonexpansiveness bound for an $(f, g)$-weakly contractive map:
$d(Tx, Ty) \le d(fx, gy)$. -/
lemma dist_le_left [PseudoMetricSpace X] {T f g : X → X}
    (h : IsFGWeaklyContractive T f g) (x y : X) :
    dist (T x) (T y) ≤ dist (f x) (g y) :=
  (h.dist_le_min x y).trans (min_le_left _ _)

/-- Right nonexpansiveness bound for an $(f, g)$-weakly contractive map:
$d(Tx, Ty) \le d(gx, fy)$. -/
lemma dist_le_right [PseudoMetricSpace X] {T f g : X → X}
    (h : IsFGWeaklyContractive T f g) (x y : X) :
    dist (T x) (T y) ≤ dist (g x) (f y) :=
  (h.dist_le_min x y).trans (min_le_right _ _)

/-- Restriction of an $(f, g)$-weakly contractive map to a common invariant subset $s$ remains
$(f|_s, g|_s)$-weakly contractive on $s$. -/
theorem restrict [PseudoMetricSpace X] {T f g : X → X}
    (h : IsFGWeaklyContractive T f g) {s : Set X}
    (hT : MapsTo T s s) (hf : MapsTo f s s) (hg : MapsTo g s s) :
    IsFGWeaklyContractive (hT.restrict T s s) (hf.restrict f s s) (hg.restrict g s s) := by
  obtain ⟨ψ, hψ, hdist⟩ := h
  exact ⟨ψ, hψ, fun x y ↦ hdist x.1 y.1⟩

/-- Any two common fixed points of an $(f, g)$-weakly contractive triple on a metric space
coincide. -/
theorem eq_of_commonFixedPt [MetricSpace X] {T f g : X → X}
    (h : IsFGWeaklyContractive T f g) {p q : X}
    (hp : T p = p ∧ f p = p ∧ g p = p) (hq : T q = q ∧ f q = q ∧ g q = q) : p = q := by
  obtain ⟨ψ, hψ, hdist⟩ := h
  have hle : dist p q ≤ dist p q - ψ (dist p q) := by
    calc dist p q
        = dist (T p) (T q) := by rw [hp.1, hq.1]
      _ ≤ min (dist (f p) (g q) - ψ (dist (f p) (g q)))
            (dist (g p) (f q) - ψ (dist (g p) (f q))) := hdist p q
      _ ≤ dist (f p) (g q) - ψ (dist (f p) (g q)) := min_le_left _ _
      _ = dist p q - ψ (dist p q) := by rw [hp.2.1, hq.2.2]
  exact dist_eq_zero.mp
    ((hψ.map_eq_zero_iff dist_nonneg).mp (le_antisymm (by linarith) (hψ.map_nonneg dist_nonneg)))

end IsFGWeaklyContractive

/-- Variant of $(f, g)$-weak contractivity replacing $\min$ with $\max$: there exists
$\psi \in \Psi$ such that
$d(Tx, Ty) \le \max\{d(fx, gy) - \psi(d(fx, gy)),\, d(gx, fy) - \psi(d(gx, fy))\}$
for all $x, y \in X$. -/
def IsWeakContractiveMax [PseudoMetricSpace X] (T f g : X → X) : Prop :=
  ∃ ψ, IsWeakContractionFun ψ ∧
    ∀ x y, dist (T x) (T y) ≤
      max (dist (f x) (g y) - ψ (dist (f x) (g y))) (dist (g x) (f y) - ψ (dist (g x) (f y)))

/-- Unfolding identity for `IsWeakContractiveMax T f g`. -/
lemma isWeakContractiveMax_def [PseudoMetricSpace X] (T f g : X → X) :
    IsWeakContractiveMax T f g =
      (∃ ψ, IsWeakContractionFun ψ ∧
        ∀ x y, dist (T x) (T y) ≤
          max (dist (f x) (g y) - ψ (dist (f x) (g y)))
            (dist (g x) (f y) - ψ (dist (g x) (f y)))) := by
  rfl

/-- Unfolding characterization of `IsWeakContractiveMax T f g`. -/
@[grind =]
lemma isWeakContractiveMax_iff [PseudoMetricSpace X] {T f g : X → X} :
    IsWeakContractiveMax T f g ↔
      ∃ ψ, IsWeakContractionFun ψ ∧
        ∀ x y, dist (T x) (T y) ≤
          max (dist (f x) (g y) - ψ (dist (f x) (g y)))
            (dist (g x) (f y) - ψ (dist (g x) (f y))) :=
  Iff.rfl

/-- Every $(f, g)$-weakly contractive map satisfies `IsWeakContractiveMax`. -/
theorem IsFGWeaklyContractive.isWeakContractiveMax [PseudoMetricSpace X] {T f g : X → X}
    (h : IsFGWeaklyContractive T f g) : IsWeakContractiveMax T f g := by
  obtain ⟨ψ, hψ, hdist⟩ := h
  exact ⟨ψ, hψ, fun x y ↦ (hdist x y).trans min_le_max⟩

end FGWeaklyContractive

end Papers.arxiv_2510_16268
