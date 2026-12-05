module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer, "Remarks on Fixed Point
   Assertions in Digital Topology, 10", arXiv:2504.04593 (v1), https://arxiv.org/abs/2504.04593v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DigitalTopology.Basic
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TightGeodesic.RipsHyperbolic
public import PaperLib.Topology.Coarse.AssouadNagataProduct
public import PaperLib.Topology.MetricSpace.CompatibleMetric.Defs
public import PaperLib.Topology.Digital.Continuity
public import PaperLib.Topology.Digital.GridAdjacency
public import PaperLib.Topology.FixedPoint.AdmissibleContraction
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Order.Filter.EventuallyConst

import Mathlib.Tactic.FinCases

/-!
# Preliminaries on Digital Images, Digital Metric Spaces, and Uniform Discreteness

Formalizes Section 2 (`\section{Preliminaries}`) of Laurence Boxer, *Remarks on Fixed Point
Assertions in Digital Topology, 10* (`arXiv:2504.04593v1`), reusing canonical `Mathlib` and
`PaperLib` digital topology (`SimpleGraph.DigitalImage`, `Combinatorics.Grid.cuAdj`,
`SimpleGraph.DigitalContinuous`, `SimpleGraph.IsDigitalContinuous`, `SimpleGraph.AdjOrEq`),
uniform-discreteness (`Metric.IsUniformlyDiscreteSpace`), and filter (`Filter.EventuallyConst`)
carriers.

## Main declarations

- Section 2.1: `cuAdj_iff_digitalGridGraph_adj`, `IsKappaPath`, `exists_isKappaPath_iff_reachable`,
  `IsKappaConnected`, `isKappaConnected_iff_preconnected`, `kappaComponent`,
  `digitalContinuous_iff_isDigitalContinuous`, `digitalContinuous_iff_image_connected`,
  `digitalContinuous_iff_adjOrEq`.
- Section 2.2: `lpDist`, `lpDist_def`, `lpDist_nonneg`, `lpDist_self`, `lpDist_comm`,
  `one_le_lpDist_of_ne`, `lpDist_eq_zero_iff`, `lpDist_triangle`, `not_lpDist_triangle_of_lt_one`,
  `isUniformlyDiscreteDist_lpDist`, `lpMetricSpace`, `subsetLpMetricSpace`,
  `shortestPathMetricSpace`, `isUniformlyDiscreteSpace_of_finite`,
  `isUniformlyDiscreteSpace_subsetLpMetricSpace`,
  `isUniformlyDiscreteSpace_shortestPathMetricSpace`, `IsEventuallyConstant`,
  `isEventuallyConstant_iff_filter`, `isEventuallyConstant_of_cauchySeq`,
  `completeSpace_of_isUniformlyDiscreteSpace`.
- Section 2.3: `continuous_of_isUniformlyDiscreteSpace`, `contractionNotDigitalContinuousCarrier`,
  `contractionNotDigitalContinuousImage`, `not_digitalContinuous_of_contraction_witness`.

## Source correspondence

- `main-4-6-25.tex` (`arXiv:2504.04593v1`):
  - Definition 2.1: `cuAdj_iff_digitalGridGraph_adj`.
  - Definition 2.2: `IsKappaPath`, `exists_isKappaPath_iff_reachable`.
  - Definition 2.3: `IsKappaConnected`, `isKappaConnected_iff_preconnected`, `kappaComponent`.
  - Definition 2.4 & Theorem 2.5: `digitalContinuous_iff_isDigitalContinuous`,
    `digitalContinuous_iff_image_connected`, `digitalContinuous_iff_adjOrEq`.
  - Subsection 2.2, Remark 2.6, Proposition 2.7: `lpDist`, `lpMetricSpace`, `subsetLpMetricSpace`,
    `shortestPathMetricSpace`, `isUniformlyDiscreteSpace_of_finite`,
    `isUniformlyDiscreteSpace_subsetLpMetricSpace`,
    `isUniformlyDiscreteSpace_shortestPathMetricSpace`, `IsEventuallyConstant`,
    `isEventuallyConstant_iff_filter`, `isEventuallyConstant_of_cauchySeq`,
    `completeSpace_of_isUniformlyDiscreteSpace`.
  - Subsection 2.3: `continuous_of_isUniformlyDiscreteSpace`,
    `not_digitalContinuous_of_contraction_witness`.

## Formalization Notes

- Minor parameter-range note in Subsection 2.2 (`main-4-6-25.tex:266`): $d_p$ is stated for $p > 0$,
  whereas for $n \ge 2$ and $0 < p < 1$ the $\ell_p$ formula violates the triangle inequality
  (`not_lpDist_triangle_of_lt_one`); restricting to $1 \le p$ yields a metric (`lpMetricSpace`),
  while the separation bound `isUniformlyDiscreteDist_lpDist` holds for all $p > 0$.
-/

public section

namespace Papers.arxiv_2504_04593

open Filter Set
open scoped Topology

/-! ### 1. Section 2.1: Digital Images, $c_u$-Adjacencies, Paths, and Continuity -/

section DigitalImages

variable {V W : Type*}

/-- On $\mathbb{Z}^n$ (`Fin n → ℤ`), Boxer's $c_u$-adjacency (`Combinatorics.Grid.cuAdj n u`)
agrees with adjacency in `SimpleGraph.digitalGridGraph n u`. -/
theorem cuAdj_iff_digitalGridGraph_adj {n u : ℕ} {x y : Fin n → ℤ} :
    Combinatorics.Grid.cuAdj n u x y ↔ (SimpleGraph.digitalGridGraph n u).Adj x y := by
  rw [Combinatorics.Grid.cuAdj_iff_intLInfDist_eq_one_and_card_le,
    SimpleGraph.digitalGridGraph_adj_iff_coords]
  constructor
  · rintro ⟨hinf, hcard⟩
    have hne : x ≠ y := fun h ↦ by subst h; simp at hinf
    refine ⟨hne, hcard, fun i ↦ ?_⟩
    have hi := Combinatorics.Grid.intLInfDist_le_iff.mp hinf.le i
    by_cases heq : x i = y i
    · exact Or.inl heq
    · right
      have h1 : (x i - y i).natAbs = 1 := by omega
      rw [← Int.natCast_natAbs, h1]
      rfl
  · rintro ⟨hne, hcard, hcoord⟩
    refine ⟨?_, hcard⟩
    have hle : Combinatorics.Grid.intLInfDist x y ≤ 1 :=
      Combinatorics.Grid.intLInfDist_le_iff.mpr fun i ↦ by
        rcases hcoord i with heq | habs
        · simp [heq]
        · have h1 : ((x i - y i).natAbs : ℤ) = 1 := by
            rw [Int.natCast_natAbs]
            exact habs
          omega
    have hne0 : Combinatorics.Grid.intLInfDist x y ≠ 0 :=
      fun h0 ↦ hne (Combinatorics.Grid.intLInfDist_eq_zero_iff.mp h0)
    omega

/-- A **$\kappa$-path** of length $n$ from $x$ to $y$ in `(V, G)`: a sequence
`p : Fin (n + 1) → V` with `p 0 = x`, `p (Fin.last n) = y`, and `G.Adj (p i) (p (i + 1))`
for all $0 \le i < n$. -/
def IsKappaPath (G : SimpleGraph V) (x y : V) (n : ℕ) (p : Fin (n + 1) → V) : Prop :=
  p 0 = x ∧ p (Fin.last n) = y ∧ ∀ i : Fin n, G.Adj (p i.castSucc) (p i.succ)

/-- Definitional expansion of `IsKappaPath`. -/
lemma isKappaPath_def (G : SimpleGraph V) (x y : V) (n : ℕ) (p : Fin (n + 1) → V) :
    IsKappaPath G x y n p =
      (p 0 = x ∧ p (Fin.last n) = y ∧ ∀ i : Fin n, G.Adj (p i.castSucc) (p i.succ)) := by
  rfl

/-- Logical characterization of `IsKappaPath`. -/
@[simp, grind =]
lemma isKappaPath_iff {G : SimpleGraph V} {x y : V} {n : ℕ} {p : Fin (n + 1) → V} :
    IsKappaPath G x y n p ↔
      p 0 = x ∧ p (Fin.last n) = y ∧ ∀ i : Fin n, G.Adj (p i.castSucc) (p i.succ) :=
  Iff.rfl

private def walkOfIsKappaPath {G : SimpleGraph V} :
    ∀ {n : ℕ} {x y : V} {p : Fin (n + 1) → V}, IsKappaPath G x y n p → G.Walk x y
  | 0, x, y, p, hp =>
    SimpleGraph.Walk.copy SimpleGraph.Walk.nil hp.1 (by simpa [Fin.last] using hp.2.1)
  | n + 1, x, y, p, hp =>
    have hadj : G.Adj x (p 1) := by
      rw [← hp.1]
      exact hp.2.2 0
    have htail : IsKappaPath G (p 1) y n (fun i ↦ p i.succ) := by
      refine ⟨congrArg p (Fin.ext (by simp)), ?_, fun i ↦ ?_⟩
      · simpa only [Fin.succ_last] using hp.2.1
      · simpa only [Fin.castSucc_succ] using hp.2.2 i.succ
    SimpleGraph.Walk.cons hadj (walkOfIsKappaPath htail)

/-- There exists a $\kappa$-path in `G` from `x` to `y` if and only if `x` and `y` are reachable
in `G` (equivalently, joined by a `SimpleGraph.DigitalPath`). -/
theorem exists_isKappaPath_iff_reachable {G : SimpleGraph V} {x y : V} :
    (∃ (n : ℕ) (p : Fin (n + 1) → V), IsKappaPath G x y n p) ↔ G.Reachable x y := by
  constructor
  · rintro ⟨n, p, hp⟩
    exact ⟨walkOfIsKappaPath hp⟩
  · rintro ⟨w⟩
    refine ⟨w.length, fun i ↦ w.getVert i.1, w.getVert_zero, w.getVert_length, fun i ↦ ?_⟩
    exact w.adj_getVert_succ i.isLt

/-- A digital image `(V, G)` is **$\kappa$-connected** if every pair of vertices is joined by a
$\kappa$-path. -/
def IsKappaConnected (G : SimpleGraph V) : Prop :=
  ∀ x y : V, ∃ (n : ℕ) (p : Fin (n + 1) → V), IsKappaPath G x y n p

/-- Definitional expansion of `IsKappaConnected`. -/
lemma isKappaConnected_def (G : SimpleGraph V) :
    IsKappaConnected G = ∀ x y : V, ∃ (n : ℕ) (p : Fin (n + 1) → V), IsKappaPath G x y n p := by
  rfl

/-- Characterization of `IsKappaConnected` via `SimpleGraph.Preconnected`. -/
theorem isKappaConnected_iff_preconnected (G : SimpleGraph V) :
    IsKappaConnected G ↔ G.Preconnected := by
  constructor
  · intro h x y
    exact exists_isKappaPath_iff_reachable.mp (h x y)
  · intro h x y
    exact exists_isKappaPath_iff_reachable.mpr (h x y)

/-- Characterization of `IsKappaConnected` via `SimpleGraph.IsDigitalConnected`. -/
theorem isKappaConnected_iff_isDigitalConnected (G : SimpleGraph V) :
    IsKappaConnected G ↔ G.IsDigitalConnected :=
  (isKappaConnected_iff_preconnected G).trans
    (SimpleGraph.isDigitalConnected_iff_preconnected G).symm

/-- For nonempty vertex sets, `IsKappaConnected G` is equivalent to `G.Connected`. -/
theorem isKappaConnected_iff_connected [Nonempty V] (G : SimpleGraph V) :
    IsKappaConnected G ↔ G.Connected := by
  rw [isKappaConnected_iff_preconnected]
  exact ⟨fun h ↦ ⟨h⟩, fun h ↦ h.preconnected⟩

/-- The **$\kappa$-component** of a vertex $x$ in `(V, G)`, i.e. the connected component
consisting of all vertices reachable from $x$ by a $\kappa$-path. -/
def kappaComponent (G : SimpleGraph V) (x : V) : Set V :=
  {y : V | G.Reachable x y}

/-- Membership in `kappaComponent G x` is existence of a $\kappa$-path from $x$. -/
@[simp, grind =]
lemma mem_kappaComponent_iff {G : SimpleGraph V} {x y : V} :
    y ∈ kappaComponent G x ↔ ∃ (n : ℕ) (p : Fin (n + 1) → V), IsKappaPath G x y n p :=
  exists_isKappaPath_iff_reachable.symm

/-- Bridge from Boxer's Definition 2.4 (`SimpleGraph.IsDigitalContinuous`, preservation of connected
subsets) to `SimpleGraph.DigitalContinuous`. -/
theorem digitalContinuous_iff_isDigitalContinuous (G₁ : SimpleGraph V) (G₂ : SimpleGraph W)
    (f : V → W) :
    G₁.DigitalContinuous G₂ f ↔ G₁.IsDigitalContinuous G₂ f := by
  rw [SimpleGraph.isDigitalContinuous_iff_adjOrEq, SimpleGraph.digitalContinuous_iff]
  constructor
  · intro h x y hadj
    exact SimpleGraph.adjOrEq_iff.mpr (h hadj).symm
  · intro h x y hadj
    exact (SimpleGraph.adjOrEq_iff.mp (h hadj)).symm

/-- Boxer's Definition 2.4: $f$ is digitally continuous if and only if every $\kappa$-connected
subset maps to a $\lambda$-connected subset. -/
theorem digitalContinuous_iff_image_connected (G₁ : SimpleGraph V) (G₂ : SimpleGraph W)
    (f : V → W) :
    G₁.DigitalContinuous G₂ f ↔
      ∀ A : Set V, IsKappaConnected (G₁.induce A) → IsKappaConnected (G₂.induce (f '' A)) := by
  simp only [isKappaConnected_iff_preconnected]
  exact SimpleGraph.digitalContinuous_iff_image_preconnected

/-- Rosenfeld's characterization (Theorem 2.5): $f : V \to W$ is digitally continuous from
`(V, G₁)` to `(W, G₂)` if and only if $x \leftrightarrow_{G_1} y$ implies
$f(x) \leftrightarroweq_{G_2} f(y)$. -/
theorem digitalContinuous_iff_adjOrEq (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (f : V → W) :
    G₁.IsDigitalContinuous G₂ f ↔ ∀ ⦃x y : V⦄, G₁.Adj x y → G₂.AdjOrEq (f x) (f y) :=
  SimpleGraph.isDigitalContinuous_iff_adjOrEq

end DigitalImages

/-! ### 2. Section 2.2: Digital Metric Spaces, $\ell_p$ Metrics, and Uniform Discreteness -/

section DigitalMetricSpaces

/-- The $\ell_p$ distance on $\mathbb{Z}^n$ (`Fin n → ℤ`) for $p > 0$:
$$d_p(x, y) = \left( \sum_{i=1}^n |x_i - y_i|^p \right)^{1/p}.$$ -/
noncomputable def lpDist {n : ℕ} (p : ℝ) (x y : Fin n → ℤ) : ℝ :=
  (∑ i : Fin n, |(x i : ℝ) - (y i : ℝ)| ^ p) ^ (1 / p)

/-- Definitional unfolding of `lpDist`. -/
lemma lpDist_def {n : ℕ} (p : ℝ) (x y : Fin n → ℤ) :
    lpDist p x y = (∑ i : Fin n, |(x i : ℝ) - (y i : ℝ)| ^ p) ^ (1 / p) := by
  rfl

/-- Nonnegativity of `lpDist`. -/
lemma lpDist_nonneg {n : ℕ} (p : ℝ) (x y : Fin n → ℤ) : 0 ≤ lpDist p x y := by
  rw [lpDist_def]
  exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _

/-- Self-distance vanishes for `lpDist` when $0 < p$. -/
@[simp, grind =]
lemma lpDist_self {n : ℕ} {p : ℝ} (hp : 0 < p) (x : Fin n → ℤ) : lpDist p x x = 0 := by
  rw [lpDist_def]
  simp only [sub_self, abs_zero, Real.zero_rpow hp.ne', Finset.sum_const_zero]
  exact Real.zero_rpow (one_div_ne_zero hp.ne')

/-- Symmetry of `lpDist`. -/
lemma lpDist_comm {n : ℕ} (p : ℝ) (x y : Fin n → ℤ) : lpDist p x y = lpDist p y x := by
  rw [lpDist_def, lpDist_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [abs_sub_comm]

/-- Distinct integer lattice points are at $\ell_p$-distance at least $1$ for every $p > 0$. -/
theorem one_le_lpDist_of_ne {n : ℕ} {p : ℝ} (hp : 0 < p) {x y : Fin n → ℤ} (hxy : x ≠ y) :
    1 ≤ lpDist p x y := by
  have hex : ∃ i : Fin n, x i ≠ y i := by
    by_contra hall
    push Not at hall
    exact hxy (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have habs : (1 : ℝ) ≤ |(x i₀ : ℝ) - (y i₀ : ℝ)| := by
    have hint : (1 : ℤ) ≤ |x i₀ - y i₀| := Int.one_le_abs (sub_ne_zero.mpr hi₀)
    have hcast : ((1 : ℤ) : ℝ) ≤ ((|x i₀ - y i₀| : ℤ) : ℝ) := Int.cast_le.mpr hint
    simpa [Int.cast_abs, Int.cast_sub] using hcast
  have hpow : (1 : ℝ) ≤ |(x i₀ : ℝ) - (y i₀ : ℝ)| ^ p := by
    simpa using Real.rpow_le_rpow zero_le_one habs hp.le
  have hsingle : |(x i₀ : ℝ) - (y i₀ : ℝ)| ^ p ≤
      ∑ i : Fin n, |(x i : ℝ) - (y i : ℝ)| ^ p :=
    Finset.single_le_sum (f := fun i : Fin n ↦ |(x i : ℝ) - (y i : ℝ)| ^ p)
      (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i₀)
  have hsum : (1 : ℝ) ≤ ∑ i : Fin n, |(x i : ℝ) - (y i : ℝ)| ^ p := le_trans hpow hsingle
  rw [lpDist_def]
  simpa using Real.rpow_le_rpow zero_le_one hsum (one_div_nonneg.mpr hp.le)

/-- For every $p > 0$, `lpDist p` on $\mathbb{Z}^n$ is a uniformly discrete distance function in
the sense of `Metric.IsUniformlyDiscreteDist`. -/
theorem isUniformlyDiscreteDist_lpDist (n : ℕ) {p : ℝ} (hp : 0 < p) :
    PaperLib.Metric.IsUniformlyDiscreteDist (lpDist (n := n) p) := by
  refine ⟨1 / 2, by norm_num, fun x y hxy ↦ ?_⟩
  linarith [one_le_lpDist_of_ne hp hxy]

/-- Sharpness witness for Subsection 2.2: when $0 < p < 1$ and $n = 2$, `lpDist p` fails the
triangle inequality on $(0, 0), (1, 0), (1, 1) \in \mathbb{Z}^2$. -/
theorem not_lpDist_triangle_of_lt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let x : Fin 2 → ℤ := fun _ ↦ 0
    let y : Fin 2 → ℤ := fun i ↦ if i = 0 then 1 else 0
    let z : Fin 2 → ℤ := fun _ ↦ 1
    lpDist p x y + lpDist p y z < lpDist p x z := by
  intro x y z
  have hxy : lpDist p x y = 1 := by
    simp [lpDist_def, Fin.sum_univ_two, x, y, hp0.ne']
  have hyz : lpDist p y z = 1 := by
    simp [lpDist_def, Fin.sum_univ_two, y, z, hp0.ne']
  have hxz : lpDist p x z = (2 : ℝ) ^ (1 / p) := by
    simp [lpDist_def, x, z]
  have hexp : 1 < 1 / p := one_lt_one_div hp0 hp1
  have hpow : (2 : ℝ) < (2 : ℝ) ^ (1 / p) := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hexp
  linarith

/-- `lpDist p x y = 0` if and only if `x = y` (for $0 < p$). -/
@[simp, grind =]
lemma lpDist_eq_zero_iff {n : ℕ} {p : ℝ} (hp : 0 < p) {x y : Fin n → ℤ} :
    lpDist p x y = 0 ↔ x = y := by
  constructor
  · intro h
    by_contra hne
    have h1 := one_le_lpDist_of_ne hp hne
    linarith
  · rintro rfl
    exact lpDist_self hp x

/-- Minkowski triangle inequality for `lpDist` when $1 \le p$. -/
theorem lpDist_triangle {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (x y z : Fin n → ℤ) :
    lpDist p x z ≤ lpDist p x y + lpDist p y z := by
  rw [lpDist_def, lpDist_def, lpDist_def]
  have hmink := Real.Lp_add_le (s := Finset.univ)
    (f := fun i : Fin n ↦ (x i : ℝ) - (y i : ℝ))
    (g := fun i : Fin n ↦ (y i : ℝ) - (z i : ℝ)) hp
  have hsub : ∀ i : Fin n,
      ((x i : ℝ) - (y i : ℝ)) + ((y i : ℝ) - (z i : ℝ)) = (x i : ℝ) - (z i : ℝ) := fun i ↦ by ring
  simpa only [hsub] using hmink

/-- The $\ell_p$ metric space structure on $\mathbb{Z}^n$ (`Fin n → ℤ`) for $1 \le p$
(including Manhattan $p = 1$ and Euclidean $p = 2$). -/
@[instance_reducible]
noncomputable def lpMetricSpace (n : ℕ) {p : ℝ} (hp : 1 ≤ p) : MetricSpace (Fin n → ℤ) where
  dist := lpDist p
  dist_self := lpDist_self (lt_of_lt_of_le zero_lt_one hp)
  dist_comm := lpDist_comm p
  dist_triangle := lpDist_triangle hp
  eq_of_dist_eq_zero h := (lpDist_eq_zero_iff (lt_of_lt_of_le zero_lt_one hp)).mp h
  edist_dist x y := by simp [ENNReal.ofReal_eq_coe_nnreal (lpDist_nonneg p x y)]

/-- Distance formula for `lpMetricSpace`. -/
@[simp]
lemma lpMetricSpace_dist {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (x y : Fin n → ℤ) :
    @dist (Fin n → ℤ) (lpMetricSpace n hp).toDist x y = lpDist p x y := by
  rfl

/-- The induced $\ell_p$ metric space structure on any subset $X \subseteq \mathbb{Z}^n$ for
$1 \le p$. -/
@[instance_reducible]
noncomputable def subsetLpMetricSpace {n : ℕ} (X : Set (Fin n → ℤ)) {p : ℝ} (hp : 1 ≤ p) :
    MetricSpace X :=
  @MetricSpace.induced X (Fin n → ℤ) Subtype.val Subtype.val_injective (lpMetricSpace n hp)

/-- Distance formula for `subsetLpMetricSpace`. -/
@[simp]
lemma subsetLpMetricSpace_dist {n : ℕ} (X : Set (Fin n → ℤ)) {p : ℝ} (hp : 1 ≤ p) (x y : X) :
    @dist X (subsetLpMetricSpace X hp).toDist x y = lpDist p x.1 y.1 := by
  rfl

/-- The shortest-path metric space structure on a connected simple graph `(V, G)`
(`SimpleGraph.Connected.metricSpace`). -/
noncomputable abbrev shortestPathMetricSpace {V : Type*} (_G : SimpleGraph V)
    (hconn : _G.Connected) : MetricSpace V :=
  hconn.metricSpace

/-- Distance formula for `shortestPathMetricSpace` (`SimpleGraph.Connected.metricSpace_dist_eq`).
-/
lemma shortestPathMetricSpace_dist {V : Type*} (G : SimpleGraph V) (hconn : G.Connected)
    (x y : V) :
    @dist V (shortestPathMetricSpace G hconn).toDist x y = (G.dist x y : ℝ) :=
  hconn.metricSpace_dist_eq x y

end DigitalMetricSpaces

/-! ### 3. Remark 2.6 & Proposition 2.7: Uniformly Discrete Spaces and Eventually Constant
Sequences -/

section UniformlyDiscrete

/-- Boxer's threshold phrasing for `Metric.IsUniformlyDiscreteSpace`: there exists $\varepsilon > 0$
such that $d(x, y) < \varepsilon \implies x = y$. -/
theorem isUniformlyDiscreteSpace_iff_lt_imp_eq (X : Type*) [MetricSpace X] :
    Metric.IsUniformlyDiscreteSpace X ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ x y : X, dist x y < ε → x = y :=
  Metric.isUniformlyDiscreteSpace_iff_lt_imp_eq

/-- Equivalence between `Metric.IsUniformlyDiscreteSpace X` and `toUniformSpace = ⊥`. -/
theorem isUniformlyDiscreteSpace_iff_uniformSpace_eq_bot (X : Type*) [PseudoMetricSpace X] :
    Metric.IsUniformlyDiscreteSpace X ↔ ‹PseudoMetricSpace X›.toUniformSpace = ⊥ := by
  rw [Metric.isUniformlyDiscreteSpace_iff, Metric.uniformSpace_eq_bot]
  constructor
  · rintro ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, fun x y hxy ↦ h x y hxy⟩
  · rintro ⟨r, hr, h⟩
    exact ⟨r, hr, fun x y hxy ↦ h hxy⟩

/-- Remark 2.6 (1): Every finite metric space is uniformly discrete. -/
theorem isUniformlyDiscreteSpace_of_finite (X : Type*) [MetricSpace X] [Finite X] :
    Metric.IsUniformlyDiscreteSpace X :=
  Metric.isUniformlyDiscreteSpace_of_finite X

/-- Remark 2.6 (2): Any subset $X \subseteq \mathbb{Z}^n$ equipped with an $\ell_p$ metric
($1 \le p$) is uniformly discrete. -/
theorem isUniformlyDiscreteSpace_subsetLpMetricSpace {n : ℕ} (X : Set (Fin n → ℤ))
    {p : ℝ} (hp : 1 ≤ p) :
    @Metric.IsUniformlyDiscreteSpace X
      (@MetricSpace.toPseudoMetricSpace X (subsetLpMetricSpace X hp)) := by
  rw [@Metric.isUniformlyDiscreteSpace_iff X
    (@MetricSpace.toPseudoMetricSpace X (subsetLpMetricSpace X hp))]
  refine ⟨1, zero_lt_one, fun x y hne ↦ ?_⟩
  have hval : (x : Fin n → ℤ) ≠ (y : Fin n → ℤ) := Subtype.coe_ne_coe.mpr hne
  exact one_le_lpDist_of_ne (lt_of_lt_of_le zero_lt_one hp) hval

/-- Remark 2.6 (3): A connected digital image equipped with the shortest-path metric is uniformly
discrete (`SimpleGraph.Connected.isUniformlyDiscreteSpace_metricSpace`). -/
theorem isUniformlyDiscreteSpace_shortestPathMetricSpace {V : Type*} (G : SimpleGraph V)
    (hconn : G.Connected) :
    @Metric.IsUniformlyDiscreteSpace V
      (@MetricSpace.toPseudoMetricSpace V (shortestPathMetricSpace G hconn)) :=
  hconn.isUniformlyDiscreteSpace_metricSpace

/-- Boxer's definition of an **eventually constant** sequence: there exists $m > 0$ such that
$x_n = x_m$ for all $n > m$. -/
def IsEventuallyConstant {X : Type*} (x : ℕ → X) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, m < n → x n = x m

/-- Definitional expansion of `IsEventuallyConstant`. -/
lemma isEventuallyConstant_def {X : Type*} (x : ℕ → X) :
    IsEventuallyConstant x = ∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, m < n → x n = x m := by
  rfl

/-- Logical characterization of `IsEventuallyConstant`. -/
@[simp, grind =]
lemma isEventuallyConstant_iff {X : Type*} {x : ℕ → X} :
    IsEventuallyConstant x ↔ ∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, m < n → x n = x m :=
  Iff.rfl

/-- Equivalence between Boxer's `IsEventuallyConstant x` and Mathlib's
`Filter.EventuallyConst x atTop`. -/
theorem isEventuallyConstant_iff_filter {X : Type*} (x : ℕ → X) :
    IsEventuallyConstant x ↔ EventuallyConst x atTop := by
  rw [isEventuallyConstant_iff, eventuallyConst_atTop]
  constructor
  · rintro ⟨m, _, hm⟩
    refine ⟨m, fun j hj ↦ ?_⟩
    rcases eq_or_lt_of_le hj with rfl | hlt
    · rfl
    · exact hm j hlt
  · rintro ⟨i, hi⟩
    refine ⟨i + 1, Nat.succ_pos i, fun n hn ↦ ?_⟩
    rw [hi n (by omega), hi (i + 1) (Nat.le_succ i)]

/-- Proposition 2.7 (part 1): In a uniformly discrete metric space, every Cauchy sequence is
eventually constant. -/
theorem isEventuallyConstant_of_cauchySeq {X : Type*} [MetricSpace X]
    (hud : Metric.IsUniformlyDiscreteSpace X) {x : ℕ → X} (hcauchy : CauchySeq x) :
    IsEventuallyConstant x := by
  obtain ⟨N, hN⟩ := hud.eventually_eq_of_cauchySeq hcauchy
  refine ⟨N + 1, Nat.succ_pos N, fun n hn ↦ ?_⟩
  rw [hN n (by omega), hN (N + 1) (Nat.le_succ N)]

/-- Proposition 2.7 (part 2): Every uniformly discrete metric space is complete. -/
theorem completeSpace_of_isUniformlyDiscreteSpace {X : Type*} [MetricSpace X]
    (hud : Metric.IsUniformlyDiscreteSpace X) : CompleteSpace X :=
  hud.completeSpace

end UniformlyDiscrete

/-! ### 4. Subsection 2.3: Metric Continuity vs. Digital Continuity -/

section ContinuityDistinction

/-- Every map from a uniformly discrete metric space to any metric space is metrically
continuous. -/
theorem continuous_of_isUniformlyDiscreteSpace {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (hud : Metric.IsUniformlyDiscreteSpace X) (f : X → Y) : Continuous f := by
  have _inst : DiscreteTopology X := hud.discreteTopology
  exact continuous_of_discreteTopology

/-- Carrier subset $\{0, 1, 3\} \subset \mathbb{Z}$ for a strict metric contraction that fails to
be digitally continuous. -/
def contractionNotDigitalContinuousCarrier : Set (Fin 1 → ℤ) :=
  {x | x 0 = 0 ∨ x 0 = 1 ∨ x 0 = 3}

/-- Canonical `SimpleGraph.DigitalImage 1` on `{0, 1, 3} ⊂ ℤ` with $c_1$-adjacency. -/
def contractionNotDigitalContinuousImage : SimpleGraph.DigitalImage 1 :=
  SimpleGraph.cuDigitalImage 1 1 Nat.one_pos contractionNotDigitalContinuousCarrier
    ⟨fun _ ↦ 0, Or.inl rfl⟩

/-- Membership in `contractionNotDigitalContinuousCarrier`. -/
@[simp]
lemma mem_contractionNotDigitalContinuousCarrier {x : Fin 1 → ℤ} :
    x ∈ contractionNotDigitalContinuousCarrier ↔
      x 0 = 0 ∨ x 0 = 1 ∨ x 0 = 3 := by
  rfl

/-- Carrier of `contractionNotDigitalContinuousImage`. -/
@[simp]
lemma contractionNotDigitalContinuousImage_carrier :
    contractionNotDigitalContinuousImage.carrier = contractionNotDigitalContinuousCarrier := by
  unfold contractionNotDigitalContinuousImage
  exact SimpleGraph.cuDigitalImage_carrier _ _ _ _ _

/-- Adjacency characterization for `contractionNotDigitalContinuousImage`. -/
@[simp]
lemma contractionNotDigitalContinuousImage_adj_iff
    (x y : contractionNotDigitalContinuousImage.carrier) :
    contractionNotDigitalContinuousImage.adj.Adj x y ↔
      Combinatorics.Grid.cuAdj 1 1 x.1 y.1 := by
  change (Combinatorics.Grid.cuAdjGraph 1 1).Adj x.1 y.1 ↔ Combinatorics.Grid.cuAdj 1 1 x.1 y.1
  exact Combinatorics.Grid.cuAdjGraph_adj

private noncomputable def witnessDist
    (x y : contractionNotDigitalContinuousImage.carrier) : ℝ :=
  if x = y then 0 else if (x.1 0 - y.1 0).natAbs = 3 then 2 else 4

private lemma witnessDist_nonneg (x y : contractionNotDigitalContinuousImage.carrier) :
    0 ≤ witnessDist x y := by
  unfold witnessDist
  split_ifs <;> norm_num

private lemma witnessDist_le_four (x y : contractionNotDigitalContinuousImage.carrier) :
    witnessDist x y ≤ 4 := by
  unfold witnessDist
  split_ifs <;> norm_num

private lemma two_le_witnessDist_of_ne {x y : contractionNotDigitalContinuousImage.carrier}
    (hne : x ≠ y) : 2 ≤ witnessDist x y := by
  unfold witnessDist
  split_ifs with h1 h2
  · exact absurd h1 hne
  · norm_num
  · norm_num

@[instance_reducible]
private noncomputable def witnessMetricSpace :
    MetricSpace contractionNotDigitalContinuousImage.carrier where
  dist := witnessDist
  dist_self x := by simp [witnessDist]
  dist_comm x y := by
    unfold witnessDist
    have habs : (x.1 0 - y.1 0).natAbs = (y.1 0 - x.1 0).natAbs := by omega
    simp only [habs, eq_comm (a := x) (b := y)]
  dist_triangle x y z := by
    by_cases hxz : x = z
    · subst hxz
      have h1 := witnessDist_nonneg x y
      have h2 := witnessDist_nonneg y x
      simp only [witnessDist, ↓reduceIte]
      exact add_nonneg h1 h2
    · by_cases hxy : x = y
      · subst hxy
        simp [witnessDist]
      · by_cases hyz : y = z
        · subst hyz
          simp [witnessDist]
        · have h1 := witnessDist_le_four x z
          have h2 := two_le_witnessDist_of_ne hxy
          have h3 := two_le_witnessDist_of_ne hyz
          linarith
  eq_of_dist_eq_zero {x y} h := by
    by_contra hne
    have h2 := two_le_witnessDist_of_ne hne
    linarith
  edist_dist x y := by simp [ENNReal.ofReal_eq_coe_nnreal (witnessDist_nonneg x y)]

private def witnessMap (x : contractionNotDigitalContinuousImage.carrier) :
    contractionNotDigitalContinuousImage.carrier :=
  if x.1 0 = 1 then ⟨fun _ ↦ 3, Or.inr (Or.inr rfl)⟩ else ⟨fun _ ↦ 0, Or.inl rfl⟩

private lemma witnessMap_zero_of_ne_one {x : contractionNotDigitalContinuousImage.carrier}
    (hx : x.1 0 ≠ 1) : (witnessMap x).1 0 = 0 := by
  simp [witnessMap, hx]

private lemma witnessMap_three_of_eq_one {x : contractionNotDigitalContinuousImage.carrier}
    (hx : x.1 0 = 1) : (witnessMap x).1 0 = 3 := by
  simp [witnessMap, hx]

/-- Subsection 2.3 counterexample: there exists a uniformly discrete digital metric space `(I, d)`
(`I : SimpleGraph.DigitalImage 1` with `I.carrier ⊂ ℤ`) and a self-map $f$ that is a $1/2$-metric
contraction yet fails to be digitally continuous. -/
theorem not_digitalContinuous_of_contraction_witness :
    ∃ (I : SimpleGraph.DigitalImage 1) (m : MetricSpace I.carrier)
      (f : I.carrier → I.carrier),
      @Metric.IsUniformlyDiscreteSpace I.carrier m.toPseudoMetricSpace ∧
      (∀ x y : I.carrier, @dist I.carrier m.toDist (f x) (f y) ≤
        (1 / 2 : ℝ) * @dist I.carrier m.toDist x y) ∧
      ¬ I.adj.IsDigitalContinuous I.adj f := by
  refine ⟨contractionNotDigitalContinuousImage, witnessMetricSpace, witnessMap, ?_, ?_, ?_⟩
  · rw [@Metric.isUniformlyDiscreteSpace_iff contractionNotDigitalContinuousImage.carrier
      witnessMetricSpace.toPseudoMetricSpace]
    refine ⟨1, zero_lt_one, fun x y hne ↦ ?_⟩
    have h2 := two_le_witnessDist_of_ne hne
    have hdist : @dist contractionNotDigitalContinuousImage.carrier
        witnessMetricSpace.toPseudoMetricSpace.toDist x y = witnessDist x y := rfl
    linarith
  · intro x y
    change witnessDist (witnessMap x) (witnessMap y) ≤ (1 / 2 : ℝ) * witnessDist x y
    by_cases hxy : x = y
    · subst hxy
      simp [witnessDist]
    · set a : ℤ := x.1 0
      set b : ℤ := y.1 0
      have hxy0 : a ≠ b := fun h0 ↦ hxy (Subtype.ext (funext fun i ↦ by
        fin_cases i; exact h0))
      by_cases hx1 : a = 1
      · by_cases hy1 : b = 1
        · exact absurd (hx1.trans hy1.symm) hxy0
        · have hy03 : b = 0 ∨ b = 3 := by
            rcases y.2 with h0 | h1 | h3
            · exact Or.inl h0
            · exact absurd h1 hy1
            · exact Or.inr h3
          have hdist : witnessDist x y = 4 := by
            unfold witnessDist
            simp only [hxy, ↓reduceIte, ite_eq_right_iff]
            intro h
            change (a - b).natAbs = 3 at h
            omega
          set fa : ℤ := (witnessMap x).1 0
          set fb : ℤ := (witnessMap y).1 0
          have hfx : fa = 3 := witnessMap_three_of_eq_one hx1
          have hfy : fb = 0 := witnessMap_zero_of_ne_one hy1
          have hfd : witnessDist (witnessMap x) (witnessMap y) = 2 := by
            unfold witnessDist
            split_ifs with h1 h2
            · have := congrArg (fun z ↦ z.1 0) h1
              change fa = fb at this
              omega
            · rfl
            · change ¬ (fa - fb).natAbs = 3 at h2
              omega
          linarith
      · by_cases hy1 : b = 1
        · have hx03 : a = 0 ∨ a = 3 := by
            rcases x.2 with h0 | h1 | h3
            · exact Or.inl h0
            · exact absurd h1 hx1
            · exact Or.inr h3
          have hdist : witnessDist x y = 4 := by
            unfold witnessDist
            simp only [hxy, ↓reduceIte, ite_eq_right_iff]
            intro h
            change (a - b).natAbs = 3 at h
            omega
          set fa : ℤ := (witnessMap x).1 0
          set fb : ℤ := (witnessMap y).1 0
          have hfx : fa = 0 := witnessMap_zero_of_ne_one hx1
          have hfy : fb = 3 := witnessMap_three_of_eq_one hy1
          have hfd : witnessDist (witnessMap x) (witnessMap y) = 2 := by
            unfold witnessDist
            split_ifs with h1 h2
            · have := congrArg (fun z ↦ z.1 0) h1
              change fa = fb at this
              omega
            · rfl
            · change ¬ (fa - fb).natAbs = 3 at h2
              omega
          linarith
        · have hfx := witnessMap_zero_of_ne_one hx1
          have hfy := witnessMap_zero_of_ne_one hy1
          have hfeq : witnessMap x = witnessMap y := Subtype.ext (funext fun i ↦ by
            fin_cases i; exact hfx.trans hfy.symm)
          rw [hfeq]
          have hself : witnessDist (witnessMap y) (witnessMap y) = 0 := by simp [witnessDist]
          have hnonneg : 0 ≤ witnessDist x y := witnessDist_nonneg x y
          linarith
  · intro hcont
    let x₀ : contractionNotDigitalContinuousImage.carrier := ⟨fun _ ↦ 0, Or.inl rfl⟩
    let x₁ : contractionNotDigitalContinuousImage.carrier := ⟨fun _ ↦ 1, Or.inr (Or.inl rfl)⟩
    have hadj : contractionNotDigitalContinuousImage.adj.Adj x₀ x₁ := by
      rw [contractionNotDigitalContinuousImage_adj_iff, Combinatorics.Grid.cuAdj_iff]
      refine ⟨fun h ↦ by have := congrArg (fun v ↦ v 0) h; norm_num at this,
        (Finset.card_le_univ _).trans (by simp), fun j hj ↦ ?_⟩
      fin_cases j
      norm_num [x₀, x₁] at hj
    have hadj_or := SimpleGraph.isDigitalContinuous_iff_adjOrEq.mp hcont hadj
    rcases SimpleGraph.adjOrEq_iff.mp hadj_or with hadj' | heq
    · rw [contractionNotDigitalContinuousImage_adj_iff, Combinatorics.Grid.cuAdj_iff] at hadj'
      have h0 := hadj'.2.2 0 (by simp [witnessMap, x₀, x₁])
      simp [witnessMap, x₀, x₁] at h0
    · have := congrArg (fun z ↦ z.1 0) heq
      simp [witnessMap, x₀, x₁] at this

end ContinuityDistinction

end Papers.arxiv_2504_04593
