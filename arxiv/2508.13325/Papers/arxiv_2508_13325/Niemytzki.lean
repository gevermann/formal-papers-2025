module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaas Pieter Hart, "An Infinite Library",
   arXiv:2508.13325, https://arxiv.org/abs/2508.13325v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.Separation.NormalMap
public import PaperLib.Topology.Separation.NiemytzkyPlane
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.UnitInterval

import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.Sequences

/-!
# The Niemytzki Plane, Boundary Continuity, and Closed $G_\delta$-Sets

This module formalizes the Niemytzki-plane analysis in Klaas Pieter Hart, *An Infinite Library*
(`arXiv:2508.13325v1`, Section 1 and the $G_\delta$-lemma in Section 2), in Lean with standard
axioms.

Building directly on the canonical carrier `TopologicalSpace.NiemytzkyPlane` from
`PaperLib.Topology.Separation.NiemytzkyPlane` and the canonical $F_\sigma$-predicate
`TopologicalSpace.IsFσ` from `PaperLib.Topology.FiberwiseSeparation.NormalMap`, we establish:

- Hart's $2^{-n}$-indexed basic neighborhoods $U(x, y, n)$, punctured tangent discs $U'(x, n)$,
  and boundary basic neighborhoods $U(x, n) = U'(x, n) \cup \{(x, 0)\}$ on
  `TopologicalSpace.NiemytzkyPlane`, together with local-base characterizations and closure
  incidence $(x, 0) \in \overline{U'(x, n)}$.
- The irrational and rational boundary sets $P$ (`irrationalAxis`) and $Q$ (`rationalAxis`),
  closedness of every subset of the horizontal axis, and explicit continuous Urysohn bump maps into
  `unitInterval` isolating singletons on the axis and in the open upper half-plane.
- Covering identities for punctured tangent discs along convergent sequences and dense subsets of
  intervals.
- Quantitative propagation of zero-values between dense $G_\delta$-subsets of $\mathbb{R}$ and
  rational boundary infima of continuous maps $f : N \to [0, 1]$ (both in localized open-set form
  and global form, including unguarded `sInf` forms), together with inseparability of $P$ and $Q$
  in $N$ by disjoint open sets and by continuous real-valued functions.
- Proof that every closed subset of `TopologicalSpace.NiemytzkyPlane` is a $G_\delta$-set (and
  dually every open subset is an $F_\sigma$-set in the sense of `TopologicalSpace.IsFσ`).

## Main declarations

- `Papers.arxiv_2508_13325.upperBasicNhds`, `Papers.arxiv_2508_13325.openTangentDisc`,
  `Papers.arxiv_2508_13325.axisBasicNhds`,
  `Papers.arxiv_2508_13325.hasBasis_nhds_upperBasicNhds`,
  `Papers.arxiv_2508_13325.hasBasis_nhds_axisBasicNhds`:
  $2^{-n}$-indexed basic neighborhoods $U(x, y, n)$, $U'(x, n)$, and $U(x, n)$ on
  `TopologicalSpace.NiemytzkyPlane`.
- `Papers.arxiv_2508_13325.irrationalAxis`, `Papers.arxiv_2508_13325.rationalAxis`,
  `Papers.arxiv_2508_13325.isClosed_of_subset_niemytzkyAxis`,
  `Papers.arxiv_2508_13325.tangentBump`, `Papers.arxiv_2508_13325.upperBallBump`:
  irrational and rational boundary sets $P$ and $Q$, closedness of axis subsets, and explicit
  continuous Urysohn bumps into $[0, 1]$.
- `Papers.arxiv_2508_13325.openTangentDisc_subset_iUnion_of_tendsto`,
  `Papers.arxiv_2508_13325.iUnion_openTangentDisc_eq_of_subset_closure`,
  `Papers.arxiv_2508_13325.iUnion_openTangentDisc_Icc_eq`,
  `Papers.arxiv_2508_13325.iUnion_openTangentDisc_Icc_eq_of_dense_subset`:
  punctured tangent-disc union lemmas along convergent sequences and dense subsets.
- `Papers.arxiv_2508_13325.ratBoundaryValues`,
  `Papers.arxiv_2508_13325.sInf_ratBoundaryValues_eq_zero_on`,
  `Papers.arxiv_2508_13325.exists_isGδ_dense_subset_boundary_zero_on`,
  `Papers.arxiv_2508_13325.sInf_ratBoundaryValues_eq_zero_of_isGδ_dense`,
  `Papers.arxiv_2508_13325.sInf_ratBoundaryValues_eq_zero_of_isGδ_dense_of_ordConnected`,
  `Papers.arxiv_2508_13325.sInf_ratBoundaryValues_Ioo_eq_zero_of_isGδ_dense'`,
  `Papers.arxiv_2508_13325.exists_isGδ_dense_subset_boundary_zero`,
  `Papers.arxiv_2508_13325.not_disjoint_isOpen_irrationalAxis_rationalAxis`,
  `Papers.arxiv_2508_13325.not_separated_continuous_irrationalAxis_rationalAxis`:
  Baire-category transfer between dense $G_\delta$-sets on the boundary and rational infima on open
  intervals, plus inseparability of $P$ and $Q$ by disjoint open sets and continuous functions.
- `Papers.arxiv_2508_13325.isGδ_of_isClosed_niemytzkyPlane`,
  `Papers.arxiv_2508_13325.isFSigma_of_isOpen_niemytzkyPlane`:
  every closed set in the Niemytzki plane is $G_\delta$, and every open set is $F_\sigma$.

## Source correspondence

- `library.tex`, lines 93–114 ($2^{-n}$-indexed neighborhood bases
  $U(x, y, n)$, $U'(x, n)$, $U(x, n)$ on $N$): `upperBasicNhds`, `openTangentDisc`,
  `axisBasicNhds`, `hasBasis_nhds_upperBasicNhds`, `hasBasis_nhds_axisBasicNhds`.
- `library.tex`, lines 116–125 (sets $P$ and $Q$ on the $x$-axis and
  their inseparability by open sets and continuous functions): `irrationalAxis`, `rationalAxis`,
  `isClosed_irrationalAxis`, `isClosed_rationalAxis`, `disjoint_irrationalAxis_rationalAxis`,
  `not_disjoint_isOpen_irrationalAxis_rationalAxis`,
  `not_separated_continuous_irrationalAxis_rationalAxis`.
- `library.tex`, `\label{lemma:seq}` (lines 132–145):
  `openTangentDisc_subset_iUnion_of_tendsto`.
- `library.tex`, `\label{lemma:interval}` (lines 149–162):
  `iUnion_openTangentDisc_eq_of_subset_closure`, `iUnion_openTangentDisc_Icc_eq`,
  `iUnion_openTangentDisc_Icc_eq_of_dense_subset`.
- `library.tex`, `\label{lemma.PtoQ}` (lines 167–193):
  `sInf_ratBoundaryValues_eq_zero_on`, `sInf_ratBoundaryValues_eq_zero_of_isGδ_dense`,
  `sInf_ratBoundaryValues_Ioo_eq_zero_of_isGδ_dense`,
  `sInf_ratBoundaryValues_eq_zero_of_isGδ_dense_of_ordConnected`,
  `sInf_ratBoundaryValues_Ioo_eq_zero_of_isGδ_dense'`,
  `isGLB_ratBoundaryValues_zero_of_isGδ_dense`.
- `library.tex`, `\label{lemma.QtoP}` (lines 197–236):
  `exists_isGδ_dense_subset_boundary_zero_on`, `exists_isGδ_dense_subset_boundary_zero`,
  `exists_isGδ_dense_subset_boundary_zero_of_Ioo`.
- `library.tex`, `\label{lemma:Nperfect}` (lines 317–333):
  `isGδ_of_isClosed_niemytzkyPlane`, `isFSigma_of_isOpen_niemytzkyPlane`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_13325

open Filter Set PaperLib.TopologicalSpace TopologicalSpace Topology

/-! ### 1. $2^{-n}$-indexed basic neighborhoods on `NiemytzkyPlane` -/

/-- Euclidean distance in $\mathbb{R}^2$ between `p : ℝ × ℝ` and `(x, y)`. -/
private noncomputable def euclidDist (p : ℝ × ℝ) (x y : ℝ) : ℝ :=
  Real.sqrt ((p.1 - x) ^ 2 + (p.2 - y) ^ 2)

private lemma continuous_euclidDist (x y : ℝ) :
    Continuous (fun q : NiemytzkyPlane ↦ euclidDist q.1 x y) := by
  unfold euclidDist
  exact Real.continuous_sqrt.comp
    ((((continuous_fst_niemytzkyPlane.sub continuous_const).pow 2).add
      ((continuous_snd_niemytzkyPlane.sub continuous_const).pow 2)))

private lemma euclidDist_triangle_first (p : ℝ × ℝ) (a b y : ℝ) :
    euclidDist p b y ≤ euclidDist p a y + |b - a| := by
  unfold euclidDist
  have hnonneg : 0 ≤ Real.sqrt ((p.1 - a) ^ 2 + (p.2 - y) ^ 2) + |b - a| :=
    add_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  rw [Real.sqrt_le_left hnonneg]
  have hsub : p.1 - b = (p.1 - a) - (b - a) := by ring
  have habs_le : (p.1 - a) * (b - a) ≥ -(|p.1 - a| * |b - a|) := by
    have h := neg_abs_le ((p.1 - a) * (b - a))
    rwa [abs_mul] at h
  have hpa_le : |p.1 - a| ≤ Real.sqrt ((p.1 - a) ^ 2 + (p.2 - y) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (p.2 - y)])
  have hmul : |p.1 - a| * |b - a| ≤
      Real.sqrt ((p.1 - a) ^ 2 + (p.2 - y) ^ 2) * |b - a| :=
    mul_le_mul_of_nonneg_right hpa_le (abs_nonneg _)
  have hsq_sqrt : (Real.sqrt ((p.1 - a) ^ 2 + (p.2 - y) ^ 2)) ^ 2 =
      (p.1 - a) ^ 2 + (p.2 - y) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hsq_abs : |b - a| ^ 2 = (b - a) ^ 2 := sq_abs (b - a)
  rw [hsub]
  nlinarith

/-- Hart's $n$-th basic neighborhood $U(x, y, n)$ of an upper-half-plane point $(x, y)$ in the
Niemytzki plane: all points $q \in N$ at Euclidean distance strictly less than $2^{-n}$ from
$(x, y)$. -/
noncomputable def upperBasicNhds (x y : ℝ) (n : ℕ) : Set NiemytzkyPlane :=
  {q | Real.sqrt ((q.1.1 - x) ^ 2 + (q.1.2 - y) ^ 2) < ((2 : ℝ) ^ n)⁻¹}

/-- Explicit equational unfolding of `upperBasicNhds`. -/
lemma upperBasicNhds_def (x y : ℝ) (n : ℕ) :
    upperBasicNhds x y n =
      {q | Real.sqrt ((q.1.1 - x) ^ 2 + (q.1.2 - y) ^ 2) < ((2 : ℝ) ^ n)⁻¹} := by
  rfl

/-- Membership characterization for `upperBasicNhds x y n`. -/
@[simp, grind =]
lemma mem_upperBasicNhds {x y : ℝ} {n : ℕ} {q : NiemytzkyPlane} :
    q ∈ upperBasicNhds x y n ↔
      Real.sqrt ((q.1.1 - x) ^ 2 + (q.1.2 - y) ^ 2) < ((2 : ℝ) ^ n)⁻¹ := by
  rfl

/-- Every Euclidean disc neighborhood `upperBasicNhds x y n` is open in `NiemytzkyPlane`. -/
theorem isOpen_upperBasicNhds (x y : ℝ) (n : ℕ) : IsOpen (upperBasicNhds x y n) :=
  isOpen_lt (continuous_euclidDist x y) continuous_const

/-- For any point $p \in N$ in the open upper half-plane ($p.1.2 > 0$), the countable family
$\{U(p.1.1, p.1.2, n) \mid n \in \mathbb{N}\}$ is a neighborhood basis at $p$. -/
theorem hasBasis_nhds_upperBasicNhds {p : NiemytzkyPlane} (hp : 0 < p.1.2) :
    (𝓝 p).HasBasis (fun _ : ℕ ↦ True) (upperBasicNhds p.1.1 p.1.2) := by
  rw [Filter.hasBasis_iff]
  intro S
  rw [(hasBasis_nhds_of_snd_pos hp).mem_iff]
  refine ⟨fun ⟨ε, hε, hsub⟩ ↦ ?_, fun ⟨n, _, hsub⟩ ↦ ?_⟩
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, (1 / 2 : ℝ) ^ n < ε :=
      exists_pow_lt_of_lt_one hε (by norm_num)
    have hn' : ((2 : ℝ) ^ n)⁻¹ < ε := by simpa [one_div, inv_pow] using hn
    refine ⟨n, trivial, fun q hq ↦ hsub ?_⟩
    have hr : 0 < ((2 : ℝ) ^ n)⁻¹ := by positivity
    have hsq : (q.1.1 - p.1.1) ^ 2 + (q.1.2 - p.1.2) ^ 2 < (((2 : ℝ) ^ n)⁻¹) ^ 2 :=
      (Real.sqrt_lt' hr).mp hq
    have hx_sq : (q.1.1 - p.1.1) ^ 2 < (((2 : ℝ) ^ n)⁻¹) ^ 2 := by
      nlinarith [sq_nonneg (q.1.2 - p.1.2)]
    have hy_sq : (q.1.2 - p.1.2) ^ 2 < (((2 : ℝ) ^ n)⁻¹) ^ 2 := by
      nlinarith [sq_nonneg (q.1.1 - p.1.1)]
    have hx_abs : |q.1.1 - p.1.1| < ((2 : ℝ) ^ n)⁻¹ := by
      simpa [abs_of_pos hr] using sq_lt_sq.mp hx_sq
    have hy_abs : |q.1.2 - p.1.2| < ((2 : ℝ) ^ n)⁻¹ := by
      simpa [abs_of_pos hr] using sq_lt_sq.mp hy_sq
    change dist q.1 p.1 < ε
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact (max_lt hx_abs hy_abs).trans hn'
  · let δ : ℝ := ((2 : ℝ) ^ n)⁻¹ / 2
    have hδ : 0 < δ := by positivity
    refine ⟨δ, hδ, fun q (hq : dist q.1 p.1 < δ) ↦ hsub ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at hq
    rcases hq with ⟨hqx, hqy⟩
    rw [mem_upperBasicNhds, Real.sqrt_lt' (by positivity)]
    have hx_sq : (q.1.1 - p.1.1) ^ 2 < δ ^ 2 := by
      simpa [abs_of_pos hδ] using sq_lt_sq.mpr (by simpa [abs_of_pos hδ] using hqx)
    have hy_sq : (q.1.2 - p.1.2) ^ 2 < δ ^ 2 := by
      simpa [abs_of_pos hδ] using sq_lt_sq.mpr (by simpa [abs_of_pos hδ] using hqy)
    have hsum : δ ^ 2 + δ ^ 2 < (((2 : ℝ) ^ n)⁻¹) ^ 2 := by
      dsimp [δ]
      have hpos : 0 < ((2 : ℝ) ^ n)⁻¹ := by positivity
      nlinarith
    linarith

/-- Hart's punctured open tangent disc $U'(x, n)$ at $(x, 0)$: the open Euclidean disc in $N$ of
center $(x, 2^{-n})$ and radius $2^{-n}$. -/
noncomputable def openTangentDisc (x : ℝ) (n : ℕ) : Set NiemytzkyPlane :=
  {q | Real.sqrt ((q.1.1 - x) ^ 2 + (q.1.2 - ((2 : ℝ) ^ n)⁻¹) ^ 2) < ((2 : ℝ) ^ n)⁻¹}

/-- Explicit equational unfolding of `openTangentDisc`. -/
lemma openTangentDisc_def (x : ℝ) (n : ℕ) :
    openTangentDisc x n =
      {q | Real.sqrt ((q.1.1 - x) ^ 2 + (q.1.2 - ((2 : ℝ) ^ n)⁻¹) ^ 2) < ((2 : ℝ) ^ n)⁻¹} := by
  rfl

/-- Membership characterization for `openTangentDisc x n`. -/
@[simp, grind =]
lemma mem_openTangentDisc {x : ℝ} {n : ℕ} {q : NiemytzkyPlane} :
    q ∈ openTangentDisc x n ↔
      Real.sqrt ((q.1.1 - x) ^ 2 + (q.1.2 - ((2 : ℝ) ^ n)⁻¹) ^ 2) < ((2 : ℝ) ^ n)⁻¹ := by
  rfl

/-- Squared-distance characterization of membership in `openTangentDisc x n`. -/
theorem mem_openTangentDisc_iff_sq {x : ℝ} {n : ℕ} {q : NiemytzkyPlane} :
    q ∈ openTangentDisc x n ↔
      (q.1.1 - x) ^ 2 + (q.1.2 - ((2 : ℝ) ^ n)⁻¹) ^ 2 < (((2 : ℝ) ^ n)⁻¹) ^ 2 := by
  rw [mem_openTangentDisc]
  exact Real.sqrt_lt' (by positivity)

/-- Polynomial characterization of membership in `openTangentDisc x n`: a point $q \in N$ lies in
$U'(x, n)$ if and only if $q.1.2 > 0$ and $(q.1.1 - x)^2 + q.1.2^2 < 2 \cdot 2^{-n} \cdot q.1.2$. -/
theorem mem_openTangentDisc_iff_pos_lt {x : ℝ} {n : ℕ} {q : NiemytzkyPlane} :
    q ∈ openTangentDisc x n ↔
      0 < q.1.2 ∧ (q.1.1 - x) ^ 2 + q.1.2 ^ 2 < 2 * ((2 : ℝ) ^ n)⁻¹ * q.1.2 := by
  rw [mem_openTangentDisc_iff_sq]
  refine ⟨fun hlt ↦ ⟨?_, by linarith⟩, fun ⟨_, hlt⟩ ↦ by linarith⟩
  have hne : q.1.2 ≠ 0 := by
    intro h0
    rw [h0] at hlt
    nlinarith [sq_nonneg (q.1.1 - x)]
  exact lt_of_le_of_ne q.2 hne.symm

/-- Every punctured tangent disc `openTangentDisc x n` is open in `NiemytzkyPlane`. -/
theorem isOpen_openTangentDisc (x : ℝ) (n : ℕ) : IsOpen (openTangentDisc x n) :=
  isOpen_lt (continuous_euclidDist x (((2 : ℝ) ^ n)⁻¹)) continuous_const

/-- Hart's $n$-th basic neighborhood $U(x, n) = U'(x, n) \cup \{(x, 0)\}$ of the boundary point
$(x, 0)$ in the Niemytzki plane. -/
noncomputable def axisBasicNhds (x : ℝ) (n : ℕ) : Set NiemytzkyPlane :=
  openTangentDisc x n ∪ {niemytzkyBoundaryPt x}

/-- Explicit equational unfolding of `axisBasicNhds`. -/
lemma axisBasicNhds_def (x : ℝ) (n : ℕ) :
    axisBasicNhds x n = openTangentDisc x n ∪ {niemytzkyBoundaryPt x} := by
  rfl

/-- Membership characterization for `axisBasicNhds x n`. -/
@[simp, grind =]
lemma mem_axisBasicNhds {x : ℝ} {n : ℕ} {q : NiemytzkyPlane} :
    q ∈ axisBasicNhds x n ↔ q ∈ openTangentDisc x n ∨ q = niemytzkyBoundaryPt x := by
  rfl

/-- `axisBasicNhds x n` coincides with `TopologicalSpace.niemytzkyTangentDisc x ((2 : ℝ) ^ n)⁻¹`. -/
theorem axisBasicNhds_eq_niemytzkyTangentDisc (x : ℝ) (n : ℕ) :
    axisBasicNhds x n = niemytzkyTangentDisc x (((2 : ℝ) ^ n)⁻¹) := by
  ext q
  rw [mem_axisBasicNhds, mem_openTangentDisc_iff_pos_lt, mem_niemytzkyTangentDisc, or_comm]

/-- Every boundary basic neighborhood `axisBasicNhds x n` is open in `NiemytzkyPlane`. -/
theorem isOpen_axisBasicNhds (x : ℝ) (n : ℕ) : IsOpen (axisBasicNhds x n) := by
  rw [axisBasicNhds_eq_niemytzkyTangentDisc]
  exact isOpen_niemytzkyTangentDisc x (by positivity)

/-- For every $x \in \mathbb{R}$, the countable family $\{U(x, n) \mid n \in \mathbb{N}\}$ is a
neighborhood basis at `niemytzkyBoundaryPt x` in `NiemytzkyPlane`. -/
theorem hasBasis_nhds_axisBasicNhds (x : ℝ) :
    (𝓝 (niemytzkyBoundaryPt x)).HasBasis (fun _ : ℕ ↦ True) (axisBasicNhds x) := by
  rw [Filter.hasBasis_iff]
  intro S
  rw [(hasBasis_nhds_niemytzkyBoundaryPt x).mem_iff]
  refine ⟨fun ⟨r, hr, hsub⟩ ↦ ?_, fun ⟨n, _, hsub⟩ ↦ ?_⟩
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, (1 / 2 : ℝ) ^ n < r :=
      exists_pow_lt_of_lt_one hr (by norm_num)
    have hn' : ((2 : ℝ) ^ n)⁻¹ < r := by simpa [one_div, inv_pow] using hn
    refine ⟨n, trivial, ?_⟩
    rw [axisBasicNhds_eq_niemytzkyTangentDisc]
    exact (niemytzkyTangentDisc_mono x hn'.le).trans hsub
  · refine ⟨((2 : ℝ) ^ n)⁻¹, by positivity, ?_⟩
    rwa [← axisBasicNhds_eq_niemytzkyTangentDisc]

/-- The boundary point $(x, 0)$ lies in the Niemytzki closure of its punctured tangent disc
$U'(x, n)$. -/
theorem niemytzkyBoundaryPt_mem_closure_openTangentDisc (x : ℝ) (n : ℕ) :
    niemytzkyBoundaryPt x ∈ closure (openTangentDisc x n) := by
  rw [mem_closure_iff_nhds_basis (hasBasis_nhds_niemytzkyBoundaryPt x)]
  intro r hr
  let v : ℝ := min (((2 : ℝ) ^ n)⁻¹) r
  have hv_pos : 0 < v := lt_min (by positivity) hr
  have hv_le_n : v ≤ ((2 : ℝ) ^ n)⁻¹ := min_le_left _ _
  have hv_le_r : v ≤ r := min_le_right _ _
  let q : NiemytzkyPlane := NiemytzkyPlane.mk x v hv_pos.le
  have hq_val : q.1 = (x, v) := NiemytzkyPlane.val_mk _ _ _
  refine ⟨q, ?_, ?_⟩
  · rw [mem_openTangentDisc_iff_pos_lt, hq_val]
    refine ⟨hv_pos, ?_⟩
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    nlinarith
  · rw [mem_niemytzkyTangentDisc, hq_val]
    refine Or.inr ⟨hv_pos, ?_⟩
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    nlinarith

/-! ### 2. Boundary subsets $P$ and $Q$, closedness of axis subsets, and Urysohn bumps -/

/-- The irrational boundary set $P = \{(x, 0) \in N \mid x \text{ is irrational}\}$. -/
def irrationalAxis : Set NiemytzkyPlane :=
  {p | ∃ x : ℝ, Irrational x ∧ p = niemytzkyBoundaryPt x}

/-- Explicit equational unfolding of `irrationalAxis`. -/
lemma irrationalAxis_def :
    irrationalAxis = {p | ∃ x : ℝ, Irrational x ∧ p = niemytzkyBoundaryPt x} := by
  rfl

/-- Membership characterization for `irrationalAxis`. -/
@[simp, grind =]
lemma mem_irrationalAxis {p : NiemytzkyPlane} :
    p ∈ irrationalAxis ↔ ∃ x : ℝ, Irrational x ∧ p = niemytzkyBoundaryPt x := by
  rfl

/-- The rational boundary set $Q = \{(q, 0) \in N \mid q \in \mathbb{Q}\}$. -/
def rationalAxis : Set NiemytzkyPlane :=
  {p | ∃ q : ℚ, p = niemytzkyBoundaryPt q}

/-- Explicit equational unfolding of `rationalAxis`. -/
lemma rationalAxis_def :
    rationalAxis = {p | ∃ q : ℚ, p = niemytzkyBoundaryPt q} := by
  rfl

/-- Membership characterization for `rationalAxis`. -/
@[simp, grind =]
lemma mem_rationalAxis {p : NiemytzkyPlane} :
    p ∈ rationalAxis ↔ ∃ q : ℚ, p = niemytzkyBoundaryPt q := by
  rfl

/-- Every subset of the horizontal axis `TopologicalSpace.niemytzkyAxis` is closed in
`TopologicalSpace.NiemytzkyPlane`, since the axis is closed and carries the discrete subspace
topology. -/
theorem isClosed_of_subset_niemytzkyAxis {s : Set NiemytzkyPlane}
    (hs : s ⊆ niemytzkyAxis) : IsClosed s := by
  let s' : Set niemytzkyAxis := (Subtype.val : niemytzkyAxis → NiemytzkyPlane) ⁻¹' s
  have hs'_closed : IsClosed s' := isClosed_discrete s'
  have himage : (Subtype.val : niemytzkyAxis → NiemytzkyPlane) '' s' = s :=
    Set.image_preimage_eq_of_subset (by rwa [Subtype.range_coe])
  rw [← himage]
  exact isClosed_niemytzkyAxis.isClosedEmbedding_subtypeVal.isClosedMap s' hs'_closed

/-- The irrational boundary subset $P$ (`irrationalAxis`) is closed in `NiemytzkyPlane`. -/
theorem isClosed_irrationalAxis : IsClosed irrationalAxis := by
  refine isClosed_of_subset_niemytzkyAxis ?_
  rintro p ⟨x, _, rfl⟩
  simp

/-- The rational boundary subset $Q$ (`rationalAxis`) is closed in `NiemytzkyPlane`. -/
theorem isClosed_rationalAxis : IsClosed rationalAxis := by
  refine isClosed_of_subset_niemytzkyAxis ?_
  rintro p ⟨q, rfl⟩
  simp

/-- The irrational and rational boundary subsets $P$ and $Q$ are disjoint. -/
theorem disjoint_irrationalAxis_rationalAxis : Disjoint irrationalAxis rationalAxis := by
  rw [Set.disjoint_left]
  rintro p ⟨x, hx_irr, rfl⟩ ⟨q, hq_eq⟩
  have hxq : x = (q : ℝ) := niemytzkyBoundaryPt_injective hq_eq
  exact hx_irr ⟨q, hxq.symm⟩

private noncomputable def tangentBumpAux (x r : ℝ) (q : NiemytzkyPlane) : ℝ :=
  if q.1.2 = 0 then
    if q.1.1 = x then 0 else 1
  else
    min 1 (((q.1.1 - x) ^ 2 + q.1.2 ^ 2) / (2 * r * q.1.2))

private lemma tangentBumpAux_mem_Icc (x r : ℝ) (hr : 0 < r) (q : NiemytzkyPlane) :
    tangentBumpAux x r q ∈ Set.Icc (0 : ℝ) 1 := by
  unfold tangentBumpAux
  split_ifs with h0 hx
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · have hq_pos : 0 < q.1.2 := lt_of_le_of_ne q.2 (Ne.symm h0)
    exact ⟨le_min zero_le_one (div_nonneg (by positivity) (by positivity)), min_le_left _ _⟩

private lemma tangentBumpAux_eq_one_of_notMem {x r : ℝ} (hr : 0 < r) {q : NiemytzkyPlane}
    (hq : q ∉ niemytzkyTangentDisc x r) : tangentBumpAux x r q = 1 := by
  unfold tangentBumpAux
  split_ifs with h0 hx
  · exfalso
    exact hq (mem_niemytzkyTangentDisc.mpr (Or.inl (eq_niemytzkyBoundaryPt_iff.mpr ⟨hx, h0⟩)))
  · rfl
  · have hq_pos : 0 < q.1.2 := lt_of_le_of_ne q.2 (Ne.symm h0)
    have hge : 2 * r * q.1.2 ≤ (q.1.1 - x) ^ 2 + q.1.2 ^ 2 := by
      by_contra hlt
      push Not at hlt
      exact hq (mem_niemytzkyTangentDisc.mpr (Or.inr ⟨hq_pos, hlt⟩))
    exact min_eq_left ((one_le_div (by positivity)).mpr hge)

private lemma continuous_tangentBumpAux (x r : ℝ) (hr : 0 < r) :
    Continuous (tangentBumpAux x r) := by
  rw [continuous_iff_continuousAt]
  intro q₀
  rcases q₀.snd_eq_zero_or_pos with hq₀0 | hq₀_pos
  · by_cases hqx : q₀.1.1 = x
    · have hq₀_eq : q₀ = niemytzkyBoundaryPt x := eq_niemytzkyBoundaryPt_iff.mpr ⟨hqx, hq₀0⟩
      rw [hq₀_eq, ContinuousAt, Metric.tendsto_nhds]
      have hself : tangentBumpAux x r (niemytzkyBoundaryPt x) = 0 := by simp [tangentBumpAux]
      rw [hself]
      intro ε hε
      let δ : ℝ := min ε 1
      have hδ_pos : 0 < δ := lt_min hε zero_lt_one
      have hδ_le_ε : δ ≤ ε := min_le_left _ _
      filter_upwards [(isOpen_niemytzkyTangentDisc x (mul_pos hδ_pos hr)).mem_nhds
        (niemytzkyBoundaryPt_mem_niemytzkyTangentDisc x (δ * r))] with q hq
      have hnonneg : 0 ≤ tangentBumpAux x r q := (tangentBumpAux_mem_Icc x r hr q).1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
      rw [mem_niemytzkyTangentDisc] at hq
      rcases hq with rfl | ⟨hq_pos, hlt⟩
      · simpa [hself] using hε
      · have h0 : q.1.2 ≠ 0 := hq_pos.ne'
        have hdiv : ((q.1.1 - x) ^ 2 + q.1.2 ^ 2) / (2 * r * q.1.2) < δ :=
          (div_lt_iff₀ (by positivity)).mpr (by linarith)
        have hval : tangentBumpAux x r q ≤ ((q.1.1 - x) ^ 2 + q.1.2 ^ 2) / (2 * r * q.1.2) := by
          simp only [tangentBumpAux, h0, ↓reduceIte]
          exact min_le_right _ _
        exact (hval.trans_lt hdiv).trans_le hδ_le_ε
    · let y : ℝ := q₀.1.1
      have hq₀_eq : q₀ = niemytzkyBoundaryPt y := eq_niemytzkyBoundaryPt_iff.mpr ⟨rfl, hq₀0⟩
      have hxy : x ≠ y := Ne.symm hqx
      let s : ℝ := min (|y - x| / 4) (|y - x| ^ 2 / (16 * r))
      have hs : 0 < s :=
        lt_min (div_pos (abs_pos.mpr (sub_ne_zero.mpr hqx)) (by norm_num))
          (div_pos (pow_pos (abs_pos.mpr (sub_ne_zero.mpr hqx)) 2) (by positivity))
      have hdisj := disjoint_niemytzkyTangentDisc_of_ne hxy hr
      rw [hq₀_eq]
      refine (continuousAt_const (y := (1 : ℝ))).congr ?_
      filter_upwards [(isOpen_niemytzkyTangentDisc y hs).mem_nhds
        (niemytzkyBoundaryPt_mem_niemytzkyTangentDisc y s)] with q hq
      exact (tangentBumpAux_eq_one_of_notMem hr (Set.disjoint_left.mp hdisj hq)).symm
  · let ψ : NiemytzkyPlane → ℝ :=
      fun q ↦ min 1 (((q.1.1 - x) ^ 2 + q.1.2 ^ 2) / (2 * r * q.1.2))
    have hnum : ContinuousAt (fun q : NiemytzkyPlane ↦ (q.1.1 - x) ^ 2 + q.1.2 ^ 2) q₀ :=
      (((continuous_fst_niemytzkyPlane.sub continuous_const).pow 2).add
        (continuous_snd_niemytzkyPlane.pow 2)).continuousAt
    have hden : ContinuousAt (fun q : NiemytzkyPlane ↦ 2 * r * q.1.2) q₀ :=
      (continuous_const.mul continuous_snd_niemytzkyPlane).continuousAt
    have hden_ne : 2 * r * q₀.1.2 ≠ 0 := by positivity
    have hψ : ContinuousAt ψ q₀ := continuousAt_const.min (hnum.div hden hden_ne)
    refine hψ.congr ?_
    filter_upwards [isOpen_niemytzkyUpperHalfPlane.mem_nhds hq₀_pos] with q hq
    have hne : q.1.2 ≠ 0 := (mem_niemytzkyUpperHalfPlane.mp hq).ne'
    simp [tangentBumpAux, ψ, hne]

/-- Continuous Urysohn bump function on `NiemytzkyPlane` into `unitInterval` vanishing uniquely at
`niemytzkyBoundaryPt x` and identically equal to $1$ outside `niemytzkyTangentDisc x r`. -/
noncomputable def tangentBump (x r : ℝ) (hr : 0 < r) :
    C(NiemytzkyPlane, unitInterval) where
  toFun q := ⟨tangentBumpAux x r q, tangentBumpAux_mem_Icc x r hr q⟩
  continuous_toFun := (continuous_tangentBumpAux x r hr).subtype_mk _

/-- `tangentBump x r hr` vanishes at a point $q \in N$ if and only if
$q = \mathrm{niemytzkyBoundaryPt}\,x$. -/
theorem tangentBump_eq_zero_iff {x r : ℝ} (hr : 0 < r) {q : NiemytzkyPlane} :
    tangentBump x r hr q = 0 ↔ q = niemytzkyBoundaryPt x := by
  rw [Subtype.ext_iff]
  change tangentBumpAux x r q = 0 ↔ q = niemytzkyBoundaryPt x
  unfold tangentBumpAux
  split_ifs with h0 hx
  · exact ⟨fun _ ↦ eq_niemytzkyBoundaryPt_iff.mpr ⟨hx, h0⟩, fun _ ↦ rfl⟩
  · refine ⟨fun h ↦ (one_ne_zero h).elim, fun h ↦ ?_⟩
    exact (hx (eq_niemytzkyBoundaryPt_iff.mp h).1).elim
  · have hq_pos : 0 < q.1.2 := lt_of_le_of_ne q.2 (Ne.symm h0)
    have hnum_pos : 0 < (q.1.1 - x) ^ 2 + q.1.2 ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hq_pos 2)
    have hdiv_pos : 0 < ((q.1.1 - x) ^ 2 + q.1.2 ^ 2) / (2 * r * q.1.2) :=
      div_pos hnum_pos (by positivity)
    have hmin_pos : 0 < min 1 (((q.1.1 - x) ^ 2 + q.1.2 ^ 2) / (2 * r * q.1.2)) :=
      lt_min zero_lt_one hdiv_pos
    refine ⟨fun h ↦ (hmin_pos.ne' h).elim, fun h ↦ ?_⟩
    exact (h0 (eq_niemytzkyBoundaryPt_iff.mp h).2).elim

/-- Outside `niemytzkyTangentDisc x r`, `tangentBump x r hr` takes the value $1$. -/
theorem tangentBump_eq_one_of_notMem {x r : ℝ} (hr : 0 < r) {q : NiemytzkyPlane}
    (hq : q ∉ niemytzkyTangentDisc x r) : tangentBump x r hr q = 1 :=
  Subtype.ext (tangentBumpAux_eq_one_of_notMem hr hq)

/-- At every boundary point `niemytzkyBoundaryPt y` with $y \neq x$, `tangentBump x r hr` takes the
value $1$. -/
theorem tangentBump_boundary_of_ne {x y r : ℝ} (hr : 0 < r) (hyx : y ≠ x) :
    tangentBump x r hr (niemytzkyBoundaryPt y) = 1 := by
  refine tangentBump_eq_one_of_notMem hr ?_
  simpa using hyx

/-- Continuous Urysohn bump function on `NiemytzkyPlane` into `unitInterval` vanishing uniquely at
an open-upper-half-plane point $p$ ($p.1.2 > 0$) and identically equal to $1$ whenever
$\mathrm{dist}(q.1, p.1) \ge \min(\varepsilon, p.1.2)$ (in particular along the entire boundary
axis). -/
noncomputable def upperBallBump (p : NiemytzkyPlane) (hp : 0 < p.1.2) (ε : ℝ) (hε : 0 < ε) :
    C(NiemytzkyPlane, unitInterval) where
  toFun q :=
    ⟨min 1 (dist q.1 p.1 / min ε p.1.2),
      ⟨le_min zero_le_one (div_nonneg dist_nonneg (lt_min hε hp).le), min_le_left _ _⟩⟩
  continuous_toFun :=
    (continuous_const.min
      ((continuous_val_niemytzkyPlane.dist continuous_const).div_const (min ε p.1.2))).subtype_mk _

/-- `upperBallBump p hp ε hε` vanishes at $q \in N$ if and only if $q = p$. -/
theorem upperBallBump_eq_zero_iff {p : NiemytzkyPlane} (hp : 0 < p.1.2) {ε : ℝ} (hε : 0 < ε)
    {q : NiemytzkyPlane} :
    upperBallBump p hp ε hε q = 0 ↔ q = p := by
  have hδ : 0 < min ε p.1.2 := lt_min hε hp
  rw [Subtype.ext_iff]
  change min 1 (dist q.1 p.1 / min ε p.1.2) = 0 ↔ q = p
  constructor
  · intro h0
    rcases min_cases (1 : ℝ) (dist q.1 p.1 / min ε p.1.2) with ⟨h1, _⟩ | ⟨hdiv, _⟩
    · rw [h1] at h0
      exact (one_ne_zero h0).elim
    · rw [hdiv, div_eq_zero_iff] at h0
      rcases h0 with hdist | hδ0
      · exact NiemytzkyPlane.ext (dist_eq_zero.mp hdist)
      · exact (hδ.ne' hδ0).elim
  · rintro rfl
    simp

/-- Whenever $\min(\varepsilon, p.1.2) \le \mathrm{dist}(q.1, p.1)$,
`upperBallBump p hp ε hε q = 1`. -/
theorem upperBallBump_eq_one_of_dist_ge {p : NiemytzkyPlane} (hp : 0 < p.1.2) {ε : ℝ}
    (hε : 0 < ε) {q : NiemytzkyPlane} (hdist : min ε p.1.2 ≤ dist q.1 p.1) :
    upperBallBump p hp ε hε q = 1 := by
  have hδ : 0 < min ε p.1.2 := lt_min hε hp
  exact Subtype.ext (min_eq_left ((one_le_div hδ).mpr hdist))

/-- `upperBallBump p hp ε hε` takes the value $1$ at every boundary point
`niemytzkyBoundaryPt x`. -/
theorem upperBallBump_boundary (p : NiemytzkyPlane) (hp : 0 < p.1.2) (ε : ℝ) (hε : 0 < ε)
    (x : ℝ) : upperBallBump p hp ε hε (niemytzkyBoundaryPt x) = 1 := by
  refine upperBallBump_eq_one_of_dist_ge hp hε ?_
  have hle_snd : min ε p.1.2 ≤ p.1.2 := min_le_right _ _
  have hsnd_le_dist : p.1.2 ≤ dist (niemytzkyBoundaryPt x).1 p.1 := by
    rw [val_niemytzkyBoundaryPt, Prod.dist_eq, Real.dist_eq, Real.dist_eq, zero_sub, abs_neg,
      abs_of_pos hp]
    exact le_max_right _ _
  exact hle_snd.trans hsnd_le_dist

/-! ### 3. Punctured tangent-disc union lemmas -/

/-- If a sequence $u_k$ in $\mathbb{R}$ converges to $a \in \mathbb{R}$, then for every
$n \in \mathbb{N}$ the punctured tangent disc $U'(a, n)$ is covered by
$\bigcup_{k \in \mathbb{N}} U'(u_k, n)$. -/
theorem openTangentDisc_subset_iUnion_of_tendsto {a : ℝ} {u : ℕ → ℝ}
    (hu : Filter.Tendsto u Filter.atTop (𝓝 a)) (n : ℕ) :
    openTangentDisc a n ⊆ ⋃ k : ℕ, openTangentDisc (u k) n := by
  intro q hq
  rw [mem_openTangentDisc] at hq
  have hgap : 0 < ((2 : ℝ) ^ n)⁻¹ - euclidDist q.1 a (((2 : ℝ) ^ n)⁻¹) :=
    sub_pos.mpr hq
  have hev :=
    Metric.tendsto_atTop.mp hu (((2 : ℝ) ^ n)⁻¹ - euclidDist q.1 a (((2 : ℝ) ^ n)⁻¹)) hgap
  rcases hev with ⟨N, hN⟩
  have hdist : |u N - a| < ((2 : ℝ) ^ n)⁻¹ - euclidDist q.1 a (((2 : ℝ) ^ n)⁻¹) := by
    simpa [Real.dist_eq] using hN N le_rfl
  refine Set.mem_iUnion.mpr ⟨N, ?_⟩
  rw [mem_openTangentDisc]
  have htri := euclidDist_triangle_first q.1 a (u N) (((2 : ℝ) ^ n)⁻¹)
  change euclidDist q.1 (u N) (((2 : ℝ) ^ n)⁻¹) < ((2 : ℝ) ^ n)⁻¹
  linarith

/-- If $D \subseteq S \subseteq \overline{D}$ in $\mathbb{R}$, then for every $n \in \mathbb{N}$
the unions of punctured tangent discs over $D$ and over $S$ coincide. -/
theorem iUnion_openTangentDisc_eq_of_subset_closure {S D : Set ℝ} (hDS : D ⊆ S)
    (hS_cl : S ⊆ closure D) (n : ℕ) :
    (⋃ d ∈ D, openTangentDisc d n) = ⋃ x ∈ S, openTangentDisc x n := by
  apply Set.Subset.antisymm
  · exact Set.iUnion₂_mono' fun d hd ↦ ⟨d, hDS hd, Subset.rfl⟩
  · refine Set.iUnion₂_subset fun x hxS ↦ ?_
    rcases mem_closure_iff_seq_limit.mp (hS_cl hxS) with ⟨u, huD, hu_lim⟩
    refine (openTangentDisc_subset_iUnion_of_tendsto hu_lim n).trans ?_
    exact Set.iUnion_subset fun k z hz ↦ Set.mem_biUnion (huD k) hz

/-- For any dense subset $D$ of the closed interval $[a, b] \subseteq \mathbb{R}$ (viewed in the
subspace `Set.Icc a b`) and any $n \in \mathbb{N}$,
$\bigcup_{d \in D} U'(d, n) = \bigcup_{x \in [a, b]} U'(x, n)$. -/
theorem iUnion_openTangentDisc_Icc_eq {a b : ℝ} {D : Set (Set.Icc a b)} (hdense : Dense D)
    (n : ℕ) :
    (⋃ d : D, openTangentDisc (d.1 : ℝ) n) = ⋃ x ∈ Set.Icc a b, openTangentDisc x n := by
  let D' : Set ℝ := (Subtype.val : Set.Icc a b → ℝ) '' D
  have hD'_sub : D' ⊆ Set.Icc a b := by
    rintro _ ⟨y, _, rfl⟩
    exact y.2
  have hIcc_sub : Set.Icc a b ⊆ closure D' := by
    intro x hx
    have hx_cl : (⟨x, hx⟩ : Set.Icc a b) ∈ closure D := hdense ⟨x, hx⟩
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image] at hx_cl
    exact hx_cl
  have heq := iUnion_openTangentDisc_eq_of_subset_closure hD'_sub hIcc_sub n
  rw [← heq]
  ext q
  simp [D']

/-- Set-level version of the interval tangent-disc union lemma for $D \subseteq [a, b]$ satisfying
$[a, b] \subseteq \overline{D}$. -/
theorem iUnion_openTangentDisc_Icc_eq_of_dense_subset {a b : ℝ} {D : Set ℝ}
    (hDI : D ⊆ Set.Icc a b) (hdense : Set.Icc a b ⊆ closure D) (n : ℕ) :
    (⋃ d ∈ D, openTangentDisc d n) = ⋃ x ∈ Set.Icc a b, openTangentDisc x n :=
  iUnion_openTangentDisc_eq_of_subset_closure hDI hdense n

/-! ### 4. Baire-category transfer between $P$ and $Q$, localized variants, and inseparability -/

/-- Set of real values $\{f(q, 0) \mid q \in I \cap \mathbb{Q}\}$ taken by a $[0, 1]$-valued map
$f : N \to [0, 1]$ at rational boundary points in $I \subseteq \mathbb{R}$. -/
def ratBoundaryValues (f : NiemytzkyPlane → unitInterval) (I : Set ℝ) : Set ℝ :=
  (fun q : ℚ ↦ (f (niemytzkyBoundaryPt q) : ℝ)) '' {q : ℚ | (q : ℝ) ∈ I}

/-- Explicit equational unfolding of `ratBoundaryValues`. -/
lemma ratBoundaryValues_def (f : NiemytzkyPlane → unitInterval) (I : Set ℝ) :
    ratBoundaryValues f I =
      (fun q : ℚ ↦ (f (niemytzkyBoundaryPt q) : ℝ)) '' {q : ℚ | (q : ℝ) ∈ I} := by
  rfl

/-- Every element of `ratBoundaryValues f I` is nonnegative. -/
theorem nonneg_of_mem_ratBoundaryValues {f : NiemytzkyPlane → unitInterval} {I : Set ℝ} {y : ℝ}
    (hy : y ∈ ratBoundaryValues f I) : 0 ≤ y := by
  rcases hy with ⟨q, _, rfl⟩
  exact unitInterval.nonneg _

/-- `ratBoundaryValues f I` is bounded below (by $0$) for every $I \subseteq \mathbb{R}$. -/
theorem bddBelow_ratBoundaryValues (f : NiemytzkyPlane → unitInterval) (I : Set ℝ) :
    BddBelow (ratBoundaryValues f I) :=
  ⟨0, fun _ hy ↦ nonneg_of_mem_ratBoundaryValues hy⟩

/-- Whenever $I \subseteq \mathbb{R}$ is open and nonempty, `ratBoundaryValues f I` is nonempty
(since $\mathbb{Q}$ is dense in $\mathbb{R}$). -/
theorem nonempty_ratBoundaryValues (f : NiemytzkyPlane → unitInterval) {I : Set ℝ}
    (hI_open : IsOpen I) (hI_ne : I.Nonempty) : (ratBoundaryValues f I).Nonempty := by
  rcases Rat.denseRange_cast.inter_open_nonempty I hI_open hI_ne with ⟨_, ⟨hI, q, rfl⟩⟩
  exact ⟨(f (niemytzkyBoundaryPt q) : ℝ), q, hI, rfl⟩

/-- Baire-category helper on an open nonempty set: if an open nonempty subset
$I \subseteq \mathbb{R}$ satisfies $I \subseteq \overline{G \cap I}$ for a $G_\delta$-set
$G \subseteq \mathbb{R}$ and $G \cap I \subseteq \bigcup_{m \in \iota} A_m$ for a countable index
type $\iota$, then some $A_m$ is dense in a nonempty open subinterval $(a, b) \subseteq I$. -/
private lemma exists_Ioo_subset_closure_of_isGδ_cover {ι : Type*} [Countable ι]
    {G I : Set ℝ} (hG : IsGδ G) (hI_open : IsOpen I) (hI_ne : I.Nonempty)
    (hI_cl : I ⊆ closure (G ∩ I)) {A : ι → Set ℝ} (hcover : G ∩ I ⊆ ⋃ m : ι, A m) :
    ∃ (m : ι) (a b : ℝ), a < b ∧ Set.Ioo a b ⊆ I ∧ Set.Ioo a b ⊆ closure (A m) := by
  have _ : Nonempty I := hI_ne.to_subtype
  have _ : BaireSpace I := hI_open.baireSpace
  let G' : Set I := (Subtype.val : I → ℝ) ⁻¹' G
  have hG'_gdelta : IsGδ G' := hG.preimage continuous_subtype_val
  have hG'_dense : Dense G' := by
    rw [Subtype.dense_iff]
    refine hI_cl.trans (closure_mono ?_)
    rintro x ⟨hxG, hxI⟩
    exact ⟨⟨x, hxI⟩, hxG, rfl⟩
  have hnot_meagre : ¬ IsMeagre G' := not_isMeagre_of_isGδ_of_dense hG'_gdelta hG'_dense
  let B : ι → Set I := fun m ↦ (Subtype.val : I → ℝ) ⁻¹' A m
  have hG'_sub : G' ⊆ ⋃ m : ι, B m := by
    intro y hy
    rcases Set.mem_iUnion.mp (hcover ⟨hy, y.2⟩) with ⟨m, hm⟩
    exact Set.mem_iUnion.mpr ⟨m, hm⟩
  have hex_nonmeagre : ∃ m : ι, ¬ IsMeagre (B m) := by
    by_contra! hall
    exact hnot_meagre ((isMeagre_iUnion hall).mono hG'_sub)
  rcases hex_nonmeagre with ⟨m, hm_nm⟩
  have hnot_nd : ¬ IsNowhereDense (B m) := fun hnd ↦ hm_nm hnd.isMeagre
  have hint_ne : (interior (closure (B m))).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr hnot_nd
  let W : Set ℝ := (Subtype.val : I → ℝ) '' interior (closure (B m))
  have hW_open : IsOpen W := hI_open.isOpenMap_subtype_val _ isOpen_interior
  have hW_ne : W.Nonempty := hint_ne.image _
  have hW_sub_I : W ⊆ I := by
    rintro _ ⟨y, _, rfl⟩
    exact y.2
  have hW_sub_cl : W ⊆ closure (A m) := by
    rintro _ ⟨y, hy, rfl⟩
    have hy_cl : y ∈ closure (B m) := interior_subset hy
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image] at hy_cl
    exact closure_mono (Set.image_preimage_subset _ _) hy_cl
  rcases hW_open.exists_Ioo_subset hW_ne with ⟨a, b, hab, hIoo_W⟩
  exact ⟨m, a, b, hab, hIoo_W.trans hW_sub_I, hIoo_W.trans hW_sub_cl⟩

/-- For any open interval $(a, b)$, if $A \subseteq \mathbb{R}$ satisfies
$(a, b) \subseteq \overline{A}$, then the union of $U'(p, n)$ over $p \in A \cap (a, b)$ coincides
with the union of $U'(q, n)$ over $q \in \mathbb{Q} \cap (a, b)$. -/
private lemma iUnion_openTangentDisc_Ioo_eq_of_dense {a b : ℝ} {A : Set ℝ}
    (hA : Set.Ioo a b ⊆ closure A) (n : ℕ) :
    (⋃ p ∈ A ∩ Set.Ioo a b, openTangentDisc p n) =
      ⋃ q ∈ {r : ℝ | ∃ q₀ : ℚ, r = q₀} ∩ Set.Ioo a b, openTangentDisc q n := by
  have hA_cl : Set.Ioo a b ⊆ closure (A ∩ Set.Ioo a b) := by
    intro x hx
    exact mem_closure_iff.mpr fun V hV hxV ↦
      let ⟨z, hzVI, hzA⟩ := mem_closure_iff.mp (hA hx) (V ∩ Set.Ioo a b)
        (hV.inter isOpen_Ioo) ⟨hxV, hx⟩
      ⟨z, hzVI.1, hzA, hzVI.2⟩
  have hQ_cl : Set.Ioo a b ⊆ closure ({r : ℝ | ∃ q₀ : ℚ, r = q₀} ∩ Set.Ioo a b) := by
    intro x hx
    refine mem_closure_iff.mpr fun V hV hxV ↦ ?_
    rcases Rat.denseRange_cast.inter_open_nonempty (V ∩ Set.Ioo a b)
      (hV.inter isOpen_Ioo) ⟨x, hxV, hx⟩ with ⟨_, ⟨hzV, hzI⟩, q₀, rfl⟩
    exact ⟨q₀, hzV, ⟨q₀, rfl⟩, hzI⟩
  calc
    (⋃ p ∈ A ∩ Set.Ioo a b, openTangentDisc p n)
        = ⋃ x ∈ Set.Ioo a b, openTangentDisc x n :=
      iUnion_openTangentDisc_eq_of_subset_closure Set.inter_subset_right hA_cl n
    _ = ⋃ q ∈ {r : ℝ | ∃ q₀ : ℚ, r = q₀} ∩ Set.Ioo a b, openTangentDisc q n :=
      (iUnion_openTangentDisc_eq_of_subset_closure Set.inter_subset_right hQ_cl n).symm

/-- Localized greatest-lower-bound form of the irrational-to-rational boundary propagation lemma on
an open set $U_0 \subseteq \mathbb{R}$: if $f : N \to [0, 1]$ is continuous and vanishes at
$(x, 0)$ for all $x$ in a $G_\delta$-set $G$ such that $G \cap U_0$ is dense in $U_0$, then for
every nonempty open subset $I \subseteq U_0$, $0$ is the greatest lower bound of
`ratBoundaryValues f I`. -/
theorem isGLB_ratBoundaryValues_zero_on {U₀ : Set ℝ} (hU₀ : IsOpen U₀)
    {f : NiemytzkyPlane → unitInterval} (hf : Continuous f) {G : Set ℝ} (hG : IsGδ G)
    (hdense : U₀ ⊆ closure (G ∩ U₀))
    (hfG : ∀ x ∈ G ∩ U₀, f (niemytzkyBoundaryPt x) = 0)
    {I : Set ℝ} (hI_open : IsOpen I) (hI_ne : I.Nonempty) (hI_sub : I ⊆ U₀) :
    IsGLB (ratBoundaryValues f I) 0 := by
  refine isGLB_iff_le_iff.mpr fun b ↦ ⟨fun hb y hy ↦
    hb.trans (nonneg_of_mem_ratBoundaryValues hy), fun hb ↦ ?_⟩
  by_contra! hb_pos
  let ε : ℝ := b
  have hε : 0 < ε := hb_pos
  have hI_cl : I ⊆ closure (G ∩ I) := by
    intro x hxI
    refine mem_closure_iff.mpr fun V hV hxV ↦ ?_
    rcases mem_closure_iff.mp (hdense (hI_sub hxI)) ((V ∩ I) ∩ U₀)
      ((hV.inter hI_open).inter hU₀) ⟨⟨hxV, hxI⟩, hI_sub hxI⟩ with
      ⟨z, ⟨⟨hzV, hzI⟩, _⟩, hzG, _⟩
    exact ⟨z, hzV, hzG, hzI⟩
  let A : ℕ → Set ℝ := fun n ↦
    {p : ℝ | ∀ z ∈ axisBasicNhds p n, (f z : ℝ) < ε / 2}
  have hcover : G ∩ I ⊆ ⋃ n : ℕ, A n := by
    rintro p ⟨hpG, hpI⟩
    have hfp : (f (niemytzkyBoundaryPt p) : ℝ) = 0 := by
      simpa using congrArg (Subtype.val : unitInterval → ℝ) (hfG p ⟨hpG, hI_sub hpI⟩)
    have hpre : IsOpen {z : NiemytzkyPlane | (f z : ℝ) < ε / 2} :=
      isOpen_lt (continuous_subtype_val.comp hf) continuous_const
    have hmem : {z : NiemytzkyPlane | (f z : ℝ) < ε / 2} ∈ 𝓝 (niemytzkyBoundaryPt p) :=
      hpre.mem_nhds (by simp [hfp, half_pos hε])
    rcases (hasBasis_nhds_axisBasicNhds p).mem_iff.mp hmem with ⟨n, _, hn_sub⟩
    exact Set.mem_iUnion.mpr ⟨n, hn_sub⟩
  rcases exists_Ioo_subset_closure_of_isGδ_cover hG hI_open hI_ne hI_cl hcover with
    ⟨n, a₁, b₁, hab₁, hIoo_sub_I, hIoo_cl⟩
  have hdisc_eq := iUnion_openTangentDisc_Ioo_eq_of_dense hIoo_cl n
  rcases exists_rat_btwn hab₁ with ⟨q, hqa, hqb⟩
  have hq_Ioo : (q : ℝ) ∈ Set.Ioo a₁ b₁ := ⟨hqa, hqb⟩
  have hq_I : (q : ℝ) ∈ I := hIoo_sub_I hq_Ioo
  have hdisc_lt : ∀ z ∈ openTangentDisc (q : ℝ) n, (f z : ℝ) < ε / 2 := by
    intro z hz
    have hz_union : z ∈ ⋃ r ∈ {r : ℝ | ∃ q₀ : ℚ, r = q₀} ∩ Set.Ioo a₁ b₁, openTangentDisc r n :=
      Set.mem_biUnion (x := (q : ℝ)) ⟨⟨q, rfl⟩, hq_Ioo⟩ hz
    rw [← hdisc_eq] at hz_union
    rcases Set.mem_iUnion₂.mp hz_union with ⟨p, ⟨hpA, _⟩, hzp⟩
    exact hpA z (Or.inl hzp)
  have hfq_le : (f (niemytzkyBoundaryPt q) : ℝ) ≤ ε / 2 := by
    have hcl_mem : niemytzkyBoundaryPt (q : ℝ) ∈ closure (openTangentDisc (q : ℝ) n) :=
      niemytzkyBoundaryPt_mem_closure_openTangentDisc (q : ℝ) n
    have hclosed : IsClosed {z : NiemytzkyPlane | (f z : ℝ) ≤ ε / 2} :=
      isClosed_le (continuous_subtype_val.comp hf) continuous_const
    exact closure_minimal (fun z hz ↦ (hdisc_lt z hz).le) hclosed hcl_mem
  have hfq_ge : ε ≤ (f (niemytzkyBoundaryPt q) : ℝ) := hb ⟨q, hq_I, rfl⟩
  linarith

/-- Localized `sInf` form of the irrational-to-rational boundary propagation lemma on an open set
$U_0 \subseteq \mathbb{R}$. -/
theorem sInf_ratBoundaryValues_eq_zero_on {U₀ : Set ℝ} (hU₀ : IsOpen U₀)
    {f : NiemytzkyPlane → unitInterval} (hf : Continuous f) {G : Set ℝ} (hG : IsGδ G)
    (hdense : U₀ ⊆ closure (G ∩ U₀))
    (hfG : ∀ x ∈ G ∩ U₀, f (niemytzkyBoundaryPt x) = 0)
    {I : Set ℝ} (hI_open : IsOpen I) (hI_ne : I.Nonempty) (hI_sub : I ⊆ U₀) :
    sInf (ratBoundaryValues f I) = 0 :=
  (isGLB_csInf (nonempty_ratBoundaryValues f hI_open hI_ne)
    (bddBelow_ratBoundaryValues f I)).unique
    (isGLB_ratBoundaryValues_zero_on hU₀ hf hG hdense hfG hI_open hI_ne hI_sub)

/-- Global greatest-lower-bound form of the irrational-to-rational boundary propagation lemma: if
$f : N \to [0, 1]$ is continuous and vanishes along a dense $G_\delta$-subset
$G \subseteq \mathbb{R}$, then $0$ is the greatest lower bound of
$\{f(q, 0) \mid q \in I \cap \mathbb{Q}\}$ on every nonempty open interval
$I \subseteq \mathbb{R}$. -/
theorem isGLB_ratBoundaryValues_zero_of_isGδ_dense
    {f : NiemytzkyPlane → unitInterval} (hf : Continuous f) {G : Set ℝ} (hG : IsGδ G)
    (hdense : Dense G) (hfG : ∀ x ∈ G, f (niemytzkyBoundaryPt x) = 0)
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conn : I.OrdConnected) (hI_ne : I.Nonempty) :
    IsGLB (ratBoundaryValues f I) 0 := by
  rcases hI_ne with ⟨x₀, hx₀⟩
  rcases hI_open.exists_Ioo_subset ⟨x₀, hx₀⟩ with ⟨a, b, hab, hab_sub⟩
  have hconn_sub : Set.Ioo a b ⊆ I := by
    intro z ⟨haz, hzb⟩
    obtain ⟨w₁, hw₁_mem, hw₁_lt⟩ : ∃ w₁ ∈ I, w₁ < z :=
      ⟨(a + z) / 2, hab_sub ⟨by linarith, by linarith⟩, by linarith⟩
    obtain ⟨w₂, hw₂_mem, hw₂_gt⟩ : ∃ w₂ ∈ I, z < w₂ :=
      ⟨(z + b) / 2, hab_sub ⟨by linarith, by linarith⟩, by linarith⟩
    exact hI_conn.out hw₁_mem hw₂_mem ⟨hw₁_lt.le, hw₂_gt.le⟩
  refine isGLB_iff_le_iff.mpr fun c ↦ ⟨fun hc y hy ↦
    hc.trans (nonneg_of_mem_ratBoundaryValues hy), fun hc ↦ ?_⟩
  have hglb_sub : IsGLB (ratBoundaryValues f (Set.Ioo a b)) 0 :=
    isGLB_ratBoundaryValues_zero_on isOpen_univ hf hG
      (by simpa [Set.inter_univ] using hdense.closure_eq.ge)
      (fun x hx ↦ hfG x hx.1) isOpen_Ioo (Set.nonempty_Ioo.mpr hab) (Set.subset_univ _)
  refine hglb_sub.2 fun y hy ↦ hc ?_
  rcases hy with ⟨q, hq, rfl⟩
  exact ⟨q, hconn_sub hq, rfl⟩

/-- If $f : N \to [0, 1]$ is continuous and $G$ is a dense $G_\delta$-subset of $\mathbb{R}$ on
which $f(x, 0) = 0$, then for every nonempty open interval $I$ in $\mathbb{R}$,
$\inf \{f(q, 0) \mid q \in I \cap \mathbb{Q}\} = 0$ (with $0$ verified as the greatest lower bound
by `isGLB_ratBoundaryValues_zero_of_isGδ_dense`). -/
theorem sInf_ratBoundaryValues_eq_zero_of_isGδ_dense
    {f : NiemytzkyPlane → unitInterval} (hf : Continuous f) {G : Set ℝ} (hG : IsGδ G)
    (hdense : Dense G) (hfG : ∀ x ∈ G, f (niemytzkyBoundaryPt x) = 0)
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conn : I.OrdConnected) (hI_ne : I.Nonempty) :
    sInf (ratBoundaryValues f I) = 0 :=
  (isGLB_csInf (nonempty_ratBoundaryValues f hI_open hI_ne)
    (bddBelow_ratBoundaryValues f I)).unique
    (isGLB_ratBoundaryValues_zero_of_isGδ_dense hf hG hdense hfG hI_open hI_conn hI_ne)

/-- Explicit `(a, b)` open-interval specialization of
`sInf_ratBoundaryValues_eq_zero_of_isGδ_dense`. -/
theorem sInf_ratBoundaryValues_Ioo_eq_zero_of_isGδ_dense
    {f : NiemytzkyPlane → unitInterval} (hf : Continuous f) {G : Set ℝ} (hG : IsGδ G)
    (hdense : Dense G) (hfG : ∀ x ∈ G, f (niemytzkyBoundaryPt x) = 0)
    {a b : ℝ} (hab : a < b) :
    sInf (ratBoundaryValues f (Set.Ioo a b)) = 0 :=
  sInf_ratBoundaryValues_eq_zero_of_isGδ_dense hf hG hdense hfG isOpen_Ioo
    Set.ordConnected_Ioo (Set.nonempty_Ioo.mpr hab)

/-- Unguarded `sInf` form of `sInf_ratBoundaryValues_eq_zero_of_isGδ_dense` for any open
order-connected set $I \subseteq \mathbb{R}$ (including the empty interval, since `Real.sInf ∅ =
  0`). -/
theorem sInf_ratBoundaryValues_eq_zero_of_isGδ_dense_of_ordConnected
    {f : NiemytzkyPlane → unitInterval} (hf : Continuous f) {G : Set ℝ} (hG : IsGδ G)
    (hdense : Dense G) (hfG : ∀ x ∈ G, f (niemytzkyBoundaryPt x) = 0)
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conn : I.OrdConnected) :
    sInf (ratBoundaryValues f I) = 0 := by
  rcases I.eq_empty_or_nonempty with rfl | hI_ne
  · simp [ratBoundaryValues]
  · exact sInf_ratBoundaryValues_eq_zero_of_isGδ_dense hf hG hdense hfG hI_open hI_conn hI_ne

/-- Unguarded `(a, b)` open-interval specialization of
`sInf_ratBoundaryValues_eq_zero_of_isGδ_dense_of_ordConnected` (valid for all $a, b \in \mathbb{R}$,
without assuming $a < b$). -/
theorem sInf_ratBoundaryValues_Ioo_eq_zero_of_isGδ_dense'
    {f : NiemytzkyPlane → unitInterval} (hf : Continuous f) {G : Set ℝ} (hG : IsGδ G)
    (hdense : Dense G) (hfG : ∀ x ∈ G, f (niemytzkyBoundaryPt x) = 0)
    (a b : ℝ) :
    sInf (ratBoundaryValues f (Set.Ioo a b)) = 0 :=
  sInf_ratBoundaryValues_eq_zero_of_isGδ_dense_of_ordConnected hf hG hdense hfG
    isOpen_Ioo Set.ordConnected_Ioo

/-- Key step of the rational-to-irrational boundary propagation lemma: on any nonempty open interval
$(a, b)$ where $\inf \{f(q, 0) \mid q \in J \cap \mathbb{Q}\} = 0$ holds on all nonempty open
subintervals $J \subseteq (a, b)$, for every $k \in \mathbb{N}$ there exists a nonempty open
subinterval $(a', b') \subseteq (a, b)$ on which $f(x, 0) < 2^{-k}$. -/
private lemma exists_subinterval_boundary_lt_two_pow_inv
    {f : NiemytzkyPlane → unitInterval} (hf : Continuous f)
    {a b : ℝ} (hab : a < b)
    (hinf : ∀ ⦃c d : ℝ⦄, a ≤ c → c < d → d ≤ b → sInf (ratBoundaryValues f (Set.Ioo c d)) = 0)
    (k : ℕ) :
    ∃ a' b' : ℝ, a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧
      ∀ x ∈ Set.Ioo a' b', (f (niemytzkyBoundaryPt x) : ℝ) < ((2 : ℝ) ^ k)⁻¹ := by
  let ε : ℝ := (1 / 3 : ℝ) * ((2 : ℝ) ^ k)⁻¹
  have hε_pos : 0 < ε := by positivity
  let K : ℤ → Set ℝ := fun i ↦ Set.Ioo ((i : ℝ) * ε) (((i : ℝ) + 2) * ε)
  let A : ℤ × ℕ → Set ℝ := fun ⟨i, n⟩ ↦
    {p : ℝ | ∀ z ∈ axisBasicNhds p n, (f z : ℝ) ∈ K i}
  have hcover : Set.Ioo a b ⊆ ⋃ p : ℤ × ℕ, A p := by
    intro x _
    let y : ℝ := (f (niemytzkyBoundaryPt x) : ℝ)
    let i : ℤ := ⌊y / ε⌋
    have hi_le : (i : ℝ) ≤ y / ε := Int.floor_le (y / ε)
    have hlt_succ : y / ε < (i : ℝ) + 1 := Int.lt_floor_add_one (y / ε)
    have hy_lo : ((i - 1 : ℤ) : ℝ) * ε < y := by
      push_cast
      have hmul : (i : ℝ) * ε ≤ y := (le_div_iff₀ hε_pos).mp hi_le
      linarith
    have hy_hi : y < (((i - 1 : ℤ) : ℝ) + 2) * ε := by
      push_cast
      have hmul : y < ((i : ℝ) + 1) * ε := (div_lt_iff₀ hε_pos).mp hlt_succ
      linarith
    have hy_mem : y ∈ K (i - 1) := ⟨hy_lo, hy_hi⟩
    have hpre_open : IsOpen {z : NiemytzkyPlane | (f z : ℝ) ∈ K (i - 1)} :=
      isOpen_Ioo.preimage (continuous_subtype_val.comp hf)
    have hnhds : {z : NiemytzkyPlane | (f z : ℝ) ∈ K (i - 1)} ∈ 𝓝 (niemytzkyBoundaryPt x) :=
      hpre_open.mem_nhds hy_mem
    rcases (hasBasis_nhds_axisBasicNhds x).mem_iff.mp hnhds with ⟨n, _, hn_sub⟩
    exact Set.mem_iUnion.mpr ⟨(i - 1, n), hn_sub⟩
  have hcl_triv : Set.Ioo a b ⊆ closure (Set.univ ∩ Set.Ioo a b) := by
    rw [Set.univ_inter]
    exact subset_closure
  have hcover' : Set.univ ∩ Set.Ioo a b ⊆ ⋃ p : ℤ × ℕ, A p := by
    rwa [Set.univ_inter]
  rcases exists_Ioo_subset_closure_of_isGδ_cover IsGδ.univ isOpen_Ioo
    (Set.nonempty_Ioo.mpr hab) hcl_triv hcover' with
    ⟨⟨i, n⟩, a', b', hab', hsub_Ioo, hcl_A⟩
  have ha_le : a ≤ a' := by
    by_contra! hlt
    let m : ℝ := min ((a' + a) / 2) b'
    have hm_gt : a' < m := lt_min (by linarith) hab'
    have hm_le_a : m ≤ a := (min_le_left _ _).trans (by linarith)
    have hw_mem : (a' + m) / 2 ∈ Set.Ioo a' b' :=
      ⟨by linarith, by linarith [min_le_right ((a' + a) / 2) b']⟩
    have hw_ab : (a' + m) / 2 ∈ Set.Ioo a b := hsub_Ioo hw_mem
    linarith [hw_ab.1]
  have hb_ge : b' ≤ b := by
    by_contra! hlt
    let m : ℝ := max ((b + b') / 2) a'
    have hm_lt : m < b' := max_lt (by linarith) hab'
    have hm_ge_b : b ≤ m := (by linarith : b ≤ (b + b') / 2).trans (le_max_left _ _)
    have hw_mem : (m + b') / 2 ∈ Set.Ioo a' b' :=
      ⟨by linarith [le_max_right ((b + b') / 2) a'], by linarith⟩
    have hw_ab : (m + b') / 2 ∈ Set.Ioo a b := hsub_Ioo hw_mem
    linarith [hw_ab.2]
  have hdisc_eq := iUnion_openTangentDisc_Ioo_eq_of_dense hcl_A n
  have hrat_lb : ∀ q : ℚ, (q : ℝ) ∈ Set.Ioo a' b' →
      (i : ℝ) * ε ≤ (f (niemytzkyBoundaryPt q) : ℝ) := by
    intro q hq
    have hdisc_in_K : ∀ z ∈ openTangentDisc (q : ℝ) n, (f z : ℝ) ∈ K i := by
      intro z hz
      have hz_union : z ∈ ⋃ r ∈ {r : ℝ | ∃ q₀ : ℚ, r = q₀} ∩ Set.Ioo a' b', openTangentDisc r n :=
        Set.mem_biUnion (x := (q : ℝ)) ⟨⟨q, rfl⟩, hq⟩ hz
      rw [← hdisc_eq] at hz_union
      rcases Set.mem_iUnion₂.mp hz_union with ⟨p, ⟨hpA, _⟩, hzp⟩
      exact hpA z (Or.inl hzp)
    have hcl_mem : niemytzkyBoundaryPt (q : ℝ) ∈ closure (openTangentDisc (q : ℝ) n) :=
      niemytzkyBoundaryPt_mem_closure_openTangentDisc (q : ℝ) n
    have hclosed : IsClosed {z : NiemytzkyPlane | (i : ℝ) * ε ≤ (f z : ℝ)} :=
      isClosed_le continuous_const (continuous_subtype_val.comp hf)
    exact closure_minimal (fun z hz ↦ (hdisc_in_K z hz).1.le) hclosed hcl_mem
  have hglb : IsGLB (ratBoundaryValues f (Set.Ioo a' b')) 0 := by
    have hinf_eq : sInf (ratBoundaryValues f (Set.Ioo a' b')) = 0 :=
      hinf ha_le hab' hb_ge
    rw [← hinf_eq]
    exact isGLB_csInf (nonempty_ratBoundaryValues f isOpen_Ioo (Set.nonempty_Ioo.mpr hab'))
      (bddBelow_ratBoundaryValues f (Set.Ioo a' b'))
  have hi_le_zero : (i : ℝ) * ε ≤ 0 := by
    refine hglb.2 ?_
    rintro y ⟨q, hq, rfl⟩
    exact hrat_lb q hq
  have hi_le : i ≤ 0 := by
    have h_le : (i : ℝ) ≤ 0 := nonpos_of_mul_nonpos_left hi_le_zero hε_pos
    exact_mod_cast h_le
  have hIoo_union :
      (⋃ p ∈ A (i, n) ∩ Set.Ioo a' b', openTangentDisc p n) =
        ⋃ x ∈ Set.Ioo a' b', openTangentDisc x n := by
    have hA_cl' : Set.Ioo a' b' ⊆ closure (A (i, n) ∩ Set.Ioo a' b') := by
      intro x hx
      exact mem_closure_iff.mpr fun V hV hxV ↦
        let ⟨z, hzVI, hzA⟩ := mem_closure_iff.mp (hcl_A hx) (V ∩ Set.Ioo a' b')
          (hV.inter isOpen_Ioo) ⟨hxV, hx⟩
        ⟨z, hzVI.1, hzA, hzVI.2⟩
    exact iUnion_openTangentDisc_eq_of_subset_closure Set.inter_subset_right hA_cl' n
  refine ⟨a', b', ha_le, hab', hb_ge, fun x hx ↦ ?_⟩
  have hdisc_ub : ∀ z ∈ openTangentDisc x n, (f z : ℝ) ≤ ((i : ℝ) + 2) * ε := by
    intro z hz
    have hz_u : z ∈ ⋃ y ∈ Set.Ioo a' b', openTangentDisc y n :=
      Set.mem_biUnion hx hz
    rw [← hIoo_union] at hz_u
    rcases Set.mem_iUnion₂.mp hz_u with ⟨p, ⟨hpA, _⟩, hzp⟩
    exact (hpA z (Or.inl hzp)).2.le
  have hcl_x : niemytzkyBoundaryPt x ∈ closure (openTangentDisc x n) :=
    niemytzkyBoundaryPt_mem_closure_openTangentDisc x n
  have hclosed_ub : IsClosed {z : NiemytzkyPlane | (f z : ℝ) ≤ ((i : ℝ) + 2) * ε} :=
    isClosed_le (continuous_subtype_val.comp hf) continuous_const
  have hfx_le : (f (niemytzkyBoundaryPt x) : ℝ) ≤ ((i : ℝ) + 2) * ε :=
    closure_minimal (fun z hz ↦ hdisc_ub z hz) hclosed_ub hcl_x
  have hi_real_le : (i : ℝ) ≤ 0 := by exact_mod_cast hi_le
  have htwo_eps : (((i : ℝ) + 2) * ε) < ((2 : ℝ) ^ k)⁻¹ := by
    dsimp [ε]
    have hpow_pos : 0 < ((2 : ℝ) ^ k)⁻¹ := by positivity
    nlinarith
  exact hfx_le.trans_lt htwo_eps

/-- Localized open-set form of the rational-to-irrational boundary propagation lemma on an open set
$U_0 \subseteq \mathbb{R}$: if $f : N \to [0, 1]$ is continuous and
$\inf \{f(q, 0) \mid q \in (a, b) \cap \mathbb{Q}\} = 0$ for every nonempty open interval
$(a, b) \subseteq U_0$, then there exists a $G_\delta$-subset $G \subseteq U_0$ with
$U_0 \subseteq \overline{G}$ on which $f(x, 0) = 0$. -/
theorem exists_isGδ_dense_subset_boundary_zero_on {U₀ : Set ℝ} (hU₀ : IsOpen U₀)
    {f : NiemytzkyPlane → unitInterval} (hf : Continuous f)
    (hinf : ∀ ⦃a b : ℝ⦄, a < b → Set.Ioo a b ⊆ U₀ → sInf (ratBoundaryValues f (Set.Ioo a b)) = 0) :
    ∃ G : Set ℝ, IsGδ G ∧ G ⊆ U₀ ∧ U₀ ⊆ closure G ∧
      ∀ x ∈ G, f (niemytzkyBoundaryPt x) = 0 := by
  let O : ℕ → Set ℝ := fun k ↦
    ⋃ (a : ℝ) (b : ℝ) (_ : a < b) (_ : Set.Ioo a b ⊆ U₀)
      (_ : ∀ x ∈ Set.Ioo a b, (f (niemytzkyBoundaryPt x) : ℝ) < ((2 : ℝ) ^ k)⁻¹), Set.Ioo a b
  have hO_open : ∀ k : ℕ, IsOpen (O k) := fun k ↦
    isOpen_iUnion fun a ↦ isOpen_iUnion fun b ↦ isOpen_iUnion fun _ ↦
      isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_Ioo
  have hO_sub : ∀ k : ℕ, O k ⊆ U₀ := by
    intro k x hx
    rcases Set.mem_iUnion.mp hx with ⟨a, hx⟩
    rcases Set.mem_iUnion.mp hx with ⟨b, hx⟩
    rcases Set.mem_iUnion.mp hx with ⟨_, hx⟩
    rcases Set.mem_iUnion.mp hx with ⟨hsub, hx⟩
    rcases Set.mem_iUnion.mp hx with ⟨_, hxIoo⟩
    exact hsub hxIoo
  have hO_lt : ∀ (k : ℕ) {x : ℝ}, x ∈ O k →
      (f (niemytzkyBoundaryPt x) : ℝ) < ((2 : ℝ) ^ k)⁻¹ := by
    intro k x hx
    rcases Set.mem_iUnion.mp hx with ⟨a, hx⟩
    rcases Set.mem_iUnion.mp hx with ⟨b, hx⟩
    rcases Set.mem_iUnion.mp hx with ⟨_, hx⟩
    rcases Set.mem_iUnion.mp hx with ⟨_, hx⟩
    rcases Set.mem_iUnion.mp hx with ⟨hbound, hxIoo⟩
    exact hbound x hxIoo
  have hO_dense_on : ∀ k : ℕ, U₀ ⊆ closure (O k) := by
    intro k x₀ hx₀
    refine mem_closure_iff.mpr fun V hV hx₀V ↦ ?_
    rcases (hV.inter hU₀).exists_Ioo_subset ⟨x₀, hx₀V, hx₀⟩ with ⟨a, b, hab, hab_sub⟩
    have hab_V : Set.Ioo a b ⊆ V := fun z hz ↦ (hab_sub hz).1
    have hab_U₀ : Set.Ioo a b ⊆ U₀ := fun z hz ↦ (hab_sub hz).2
    rcases exists_subinterval_boundary_lt_two_pow_inv hf hab
      (fun c d hac hcd hdb ↦ hinf hcd (fun z hz ↦ hab_U₀ ⟨hac.trans_lt hz.1, hz.2.trans_le hdb⟩))
      k with ⟨a', b', ha_le, hab', hb_ge, hlt_sub⟩
    have hsub_ab : Set.Ioo a' b' ⊆ Set.Ioo a b :=
      fun z hz ↦ ⟨ha_le.trans_lt hz.1, hz.2.trans_le hb_ge⟩
    have hm_a'b' : (a' + b') / 2 ∈ Set.Ioo a' b' := ⟨by linarith, by linarith⟩
    refine ⟨(a' + b') / 2, hab_V (hsub_ab hm_a'b'), ?_⟩
    exact Set.mem_iUnion.mpr ⟨a', Set.mem_iUnion.mpr ⟨b', Set.mem_iUnion.mpr ⟨hab',
      Set.mem_iUnion.mpr ⟨hsub_ab.trans hab_U₀, Set.mem_iUnion.mpr ⟨hlt_sub, hm_a'b'⟩⟩⟩⟩⟩
  let G : Set ℝ := U₀ ∩ ⋂ k : ℕ, O k
  have hG_gdelta : IsGδ G :=
    hU₀.isGδ.inter (IsGδ.iInter_of_isOpen hO_open)
  have hG_sub : G ⊆ U₀ := Set.inter_subset_left
  have hU₀_cl : U₀ ⊆ closure G := by
    rcases U₀.eq_empty_or_nonempty with rfl | hU₀_ne
    · exact Set.empty_subset _
    · have _ : Nonempty U₀ := hU₀_ne.to_subtype
      have _ : BaireSpace U₀ := hU₀.baireSpace
      let O' : ℕ → Set U₀ := fun k ↦ (Subtype.val : U₀ → ℝ) ⁻¹' O k
      have hO'_open : ∀ k : ℕ, IsOpen (O' k) :=
        fun k ↦ (hO_open k).preimage continuous_subtype_val
      have hO'_dense : ∀ k : ℕ, Dense (O' k) := by
        intro k
        rw [Subtype.dense_iff]
        refine (hO_dense_on k).trans (closure_mono ?_)
        intro z hz
        exact ⟨⟨z, hO_sub k hz⟩, hz, rfl⟩
      have hinter_dense : Dense (⋂ k : ℕ, O' k) := dense_iInter_of_isOpen_nat hO'_open hO'_dense
      rw [Subtype.dense_iff] at hinter_dense
      refine hinter_dense.trans (closure_mono ?_)
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨y.2, by simpa [O'] using hy⟩
  refine ⟨G, hG_gdelta, hG_sub, hU₀_cl, fun x hxG ↦ ?_⟩
  rw [Subtype.ext_iff]
  change (f (niemytzkyBoundaryPt x) : ℝ) = 0
  refine le_antisymm ?_ (unitInterval.nonneg _)
  by_contra! hpos
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (1 / 2 : ℝ) ^ k < (f (niemytzkyBoundaryPt x) : ℝ) :=
    exists_pow_lt_of_lt_one hpos (by norm_num)
  have hk' : ((2 : ℝ) ^ k)⁻¹ < (f (niemytzkyBoundaryPt x) : ℝ) := by
    simpa [one_div, inv_pow] using hk
  have hx_Ok : x ∈ O k := (Set.mem_iInter.mp hxG.2) k
  exact lt_asymm hk' (hO_lt k hx_Ok)

/-- Explicit `(a, b)` open-interval form of the rational-to-irrational boundary propagation lemma:
if $f : N \to [0, 1]$ is continuous and
$\inf \{f(q, 0) \mid q \in (a, b) \cap \mathbb{Q}\} = 0$ for all $a < b$, then
$\{x \in \mathbb{R} \mid f(x, 0) = 0\}$ contains a dense $G_\delta$-subset of $\mathbb{R}$. -/
theorem exists_isGδ_dense_subset_boundary_zero_of_Ioo
    {f : NiemytzkyPlane → unitInterval} (hf : Continuous f)
    (hinf : ∀ ⦃a b : ℝ⦄, a < b → sInf (ratBoundaryValues f (Set.Ioo a b)) = 0) :
    ∃ G : Set ℝ, IsGδ G ∧ Dense G ∧
      G ⊆ {x : ℝ | f (niemytzkyBoundaryPt x) = 0} := by
  rcases exists_isGδ_dense_subset_boundary_zero_on isOpen_univ hf
    (fun a b hab _ ↦ hinf hab) with ⟨G, hG, _, hcl, hzero⟩
  exact ⟨G, hG, dense_iff_closure_eq.mpr (Set.Subset.antisymm (Set.subset_univ _) hcl), hzero⟩

/-- If $f : N \to [0, 1]$ is continuous and $\inf \{f(q, 0) \mid q \in I \cap \mathbb{Q}\} = 0$ for
every nonempty open interval $I$ in $\mathbb{R}$, then $\{x \in \mathbb{R} \mid f(x, 0) = 0\}$
contains a dense $G_\delta$-subset of $\mathbb{R}$. -/
theorem exists_isGδ_dense_subset_boundary_zero
    {f : NiemytzkyPlane → unitInterval} (hf : Continuous f)
    (hinf : ∀ ⦃I : Set ℝ⦄, IsOpen I → I.OrdConnected → I.Nonempty →
      sInf (ratBoundaryValues f I) = 0) :
    ∃ G : Set ℝ, IsGδ G ∧ Dense G ∧
      G ⊆ {x : ℝ | f (niemytzkyBoundaryPt x) = 0} :=
  exists_isGδ_dense_subset_boundary_zero_of_Ioo hf fun _ _ hab ↦
    hinf isOpen_Ioo Set.ordConnected_Ioo (Set.nonempty_Ioo.mpr hab)

/-- The closed subsets $P$ (`irrationalAxis`) and $Q$ (`rationalAxis`) of `NiemytzkyPlane` cannot
be separated by disjoint open neighborhoods. -/
theorem not_disjoint_isOpen_irrationalAxis_rationalAxis :
    ¬ ∃ U V : Set NiemytzkyPlane,
      IsOpen U ∧ IsOpen V ∧ irrationalAxis ⊆ U ∧ rationalAxis ⊆ V ∧ Disjoint U V := by
  rintro ⟨U, V, hU_open, hV_open, hPU, hQV, hdisj⟩
  let A : ℕ → Set ℝ := fun n ↦ {x : ℝ | axisBasicNhds x n ⊆ U}
  have hcover : {x : ℝ | Irrational x} ∩ Set.univ ⊆ ⋃ n : ℕ, A n := by
    rintro x ⟨hx_irr, _⟩
    have hxU : niemytzkyBoundaryPt x ∈ U := hPU ⟨x, hx_irr, rfl⟩
    rcases (hasBasis_nhds_axisBasicNhds x).mem_iff.mp (hU_open.mem_nhds hxU) with ⟨n, _, hn⟩
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  have hcl : (Set.univ : Set ℝ) ⊆ closure ({x : ℝ | Irrational x} ∩ Set.univ) := by
    simpa [Set.inter_univ] using dense_irrational.closure_eq.ge
  rcases exists_Ioo_subset_closure_of_isGδ_cover IsGδ.setOfPred_irrational isOpen_univ
    ⟨0, trivial⟩ hcl hcover with ⟨n, a, b, hab, _, hIoo_cl⟩
  have hdisc_eq := iUnion_openTangentDisc_Ioo_eq_of_dense hIoo_cl n
  rcases exists_rat_btwn hab with ⟨q, hqa, hqb⟩
  have hqV : niemytzkyBoundaryPt q ∈ V := hQV ⟨q, rfl⟩
  rcases (hasBasis_nhds_axisBasicNhds q).mem_iff.mp (hV_open.mem_nhds hqV) with ⟨m, _, hmV⟩
  let k : ℕ := max n m
  have h_le_n : ((2 : ℝ) ^ k)⁻¹ ≤ ((2 : ℝ) ^ n)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (le_max_left n m))
  have h_le_m : ((2 : ℝ) ^ k)⁻¹ ≤ ((2 : ℝ) ^ m)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (le_max_right n m))
  have hk_pos : 0 < ((2 : ℝ) ^ k)⁻¹ := by positivity
  let z : NiemytzkyPlane := NiemytzkyPlane.mk (q : ℝ) (((2 : ℝ) ^ k)⁻¹) hk_pos.le
  have hz_val : z.1 = ((q : ℝ), ((2 : ℝ) ^ k)⁻¹) := NiemytzkyPlane.val_mk _ _ _
  have hz_n : z ∈ openTangentDisc (q : ℝ) n := by
    rw [mem_openTangentDisc_iff_pos_lt, hz_val]
    refine ⟨hk_pos, ?_⟩
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    nlinarith
  have hz_m : z ∈ openTangentDisc (q : ℝ) m := by
    rw [mem_openTangentDisc_iff_pos_lt, hz_val]
    refine ⟨hk_pos, ?_⟩
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    nlinarith
  have hz_V : z ∈ V := hmV (Or.inl hz_m)
  have hz_u : z ∈ ⋃ r ∈ {r : ℝ | ∃ q₀ : ℚ, r = q₀} ∩ Set.Ioo a b, openTangentDisc r n :=
    Set.mem_biUnion (x := (q : ℝ)) ⟨⟨q, rfl⟩, ⟨hqa, hqb⟩⟩ hz_n
  rw [← hdisc_eq] at hz_u
  rcases Set.mem_iUnion₂.mp hz_u with ⟨p, ⟨hpA, _⟩, hzp⟩
  have hz_U : z ∈ U := hpA (Or.inl hzp)
  exact Set.disjoint_left.mp hdisj hz_U hz_V

/-- A fortiori, the closed subsets $P$ (`irrationalAxis`) and $Q$ (`rationalAxis`) of
`NiemytzkyPlane` cannot be separated by a continuous real-valued function. -/
theorem not_separated_continuous_irrationalAxis_rationalAxis :
    ¬ ∃ f : C(NiemytzkyPlane, ℝ),
      (∀ p ∈ irrationalAxis, f p = 0) ∧ (∀ q ∈ rationalAxis, f q = 1) := by
  rintro ⟨f, hfP, hfQ⟩
  refine not_disjoint_isOpen_irrationalAxis_rationalAxis
    ⟨f ⁻¹' Set.Iio (1 / 2), f ⁻¹' Set.Ioi (1 / 2),
      isOpen_Iio.preimage f.continuous, isOpen_Ioi.preimage f.continuous, ?_, ?_, ?_⟩
  · intro p hp
    simp only [Set.mem_preimage, Set.mem_Iio, hfP p hp]
    norm_num
  · intro q hq
    simp only [Set.mem_preimage, Set.mem_Ioi, hfQ q hq]
    norm_num
  · rw [Set.disjoint_left]
    intro x hxU hxV
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi] at hxU hxV
    linarith

/-! ### 5. Every closed subset of `NiemytzkyPlane` is a $G_\delta$-set -/

/-- The coordinate inclusion restricted to `TopologicalSpace.niemytzkyUpperHalfPlane` is a
topological embedding into $\mathbb{R} \times \mathbb{R}$, showing that the open upper half-plane in
`NiemytzkyPlane` carries its Euclidean subspace topology. -/
private theorem isEmbedding_val_niemytzkyUpperHalfPlane :
    Topology.IsEmbedding (fun p : niemytzkyUpperHalfPlane ↦ p.1.1) := by
  refine Topology.IsEmbedding.mk ⟨?_⟩ (fun p q h ↦ Subtype.ext (NiemytzkyPlane.ext h))
  ext W
  constructor
  · intro hW
    have hW' : IsOpen ((Subtype.val : niemytzkyUpperHalfPlane → NiemytzkyPlane) '' W) :=
      isOpen_niemytzkyUpperHalfPlane.isOpenMap_subtype_val W hW
    let U : Set (ℝ × ℝ) :=
      ⋃ (p : niemytzkyUpperHalfPlane) (_ : p ∈ W),
        Metric.ball p.1.1
          (Classical.choose
            ((isOpen_niemytzkyPlane_iff.mp hW').1 p.1 ⟨p, ‹_›, rfl⟩ p.2))
    have hU_open : IsOpen U :=
      isOpen_iUnion fun p ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
    refine ⟨U, hU_open, ?_⟩
    ext q
    simp only [Set.mem_preimage, U, Set.mem_iUnion, Metric.mem_ball]
    constructor
    · rintro ⟨p, hpW, hdist⟩
      have hspec := Classical.choose_spec
        ((isOpen_niemytzkyPlane_iff.mp hW').1 p.1 ⟨p, hpW, rfl⟩ p.2)
      rcases hspec.2 hdist with ⟨q', hq'W, hq'_eq⟩
      have hqq' : q = q' := Subtype.ext hq'_eq.symm
      rwa [hqq']
    · intro hqW
      have hspec := Classical.choose_spec
        ((isOpen_niemytzkyPlane_iff.mp hW').1 q.1 ⟨q, hqW, rfl⟩ q.2)
      exact ⟨q, hqW, by simp [hspec.1]⟩
  · rintro ⟨U, hU_open, rfl⟩
    exact hU_open.preimage (continuous_val_niemytzkyPlane.comp continuous_subtype_val)

/-- Every closed subset of `TopologicalSpace.NiemytzkyPlane` is a $G_\delta$-set. Any closed set
$F \subseteq N$ decomposes into
$F_1 = F \cap L = \bigcap_{k \in \mathbb{N}} \bigcup_{x \in A} U(x, k)$ along the horizontal axis
and $F_2 = F \cap H_+$, which is closed in the metrizable open subspace $H_+$. -/
theorem isGδ_of_isClosed_niemytzkyPlane {F : Set NiemytzkyPlane} (hF : IsClosed F) : IsGδ F := by
  let F₁ : Set NiemytzkyPlane := F ∩ niemytzkyAxis
  let F₂ : Set NiemytzkyPlane := F ∩ niemytzkyUpperHalfPlane
  have hF_eq : F = F₁ ∪ F₂ := by
    ext p
    simp only [F₁, F₂, Set.mem_union, Set.mem_inter_iff, mem_niemytzkyAxis,
      mem_niemytzkyUpperHalfPlane]
    refine ⟨fun hpF ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    rcases p.snd_eq_zero_or_pos with hp0 | hp_pos
    · exact Or.inl ⟨hpF, hp0⟩
    · exact Or.inr ⟨hpF, hp_pos⟩
  let A : Set ℝ := {x : ℝ | niemytzkyBoundaryPt x ∈ F}
  have hF₁_eq : F₁ = ⋂ k : ℕ, ⋃ x ∈ A, axisBasicNhds x k := by
    ext q
    simp only [F₁, Set.mem_inter_iff, mem_niemytzkyAxis, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · rintro ⟨hqF, hq0⟩ k
      have hq_eq : q = niemytzkyBoundaryPt q.1.1 := eq_niemytzkyBoundaryPt_iff.mpr ⟨rfl, hq0⟩
      refine ⟨q.1.1, ?_, ?_⟩
      · simpa [A, ← hq_eq] using hqF
      · rw [hq_eq, mem_axisBasicNhds]
        exact Or.inr rfl
    · intro hall
      rcases q.snd_eq_zero_or_pos with hq0 | hq_pos
      · have hq_eq : q = niemytzkyBoundaryPt q.1.1 := eq_niemytzkyBoundaryPt_iff.mpr ⟨rfl, hq0⟩
        rcases hall 0 with ⟨x, hxA, hqx⟩
        rw [hq_eq, axisBasicNhds_eq_niemytzkyTangentDisc,
          niemytzkyBoundaryPt_mem_niemytzkyTangentDisc_iff] at hqx
        rw [hq_eq, hqx]
        exact ⟨hxA, rfl⟩
      · exfalso
        obtain ⟨k, hk⟩ : ∃ k : ℕ, (1 / 2 : ℝ) ^ k < q.1.2 / 2 :=
          exists_pow_lt_of_lt_one (half_pos hq_pos) (by norm_num)
        have hk' : ((2 : ℝ) ^ k)⁻¹ < q.1.2 / 2 := by simpa [one_div, inv_pow] using hk
        rcases hall k with ⟨x, _, hqx⟩
        rw [mem_axisBasicNhds] at hqx
        rcases hqx with hdisc | hbd
        · rw [mem_openTangentDisc_iff_pos_lt] at hdisc
          nlinarith [sq_nonneg (q.1.1 - x), hdisc.2]
        · have h0 : q.1.2 = 0 := (eq_niemytzkyBoundaryPt_iff.mp hbd).2
          linarith
  have hF₁_gdelta : IsGδ F₁ := by
    rw [hF₁_eq]
    exact IsGδ.iInter_of_isOpen fun k ↦ isOpen_biUnion fun x _ ↦ isOpen_axisBasicNhds x k
  have _ : PerfectlyNormalSpace niemytzkyUpperHalfPlane :=
    isEmbedding_val_niemytzkyUpperHalfPlane.toIsInducing.perfectlyNormalSpace
  let K : Set niemytzkyUpperHalfPlane :=
    (Subtype.val : niemytzkyUpperHalfPlane → NiemytzkyPlane) ⁻¹' F
  have hK_closed : IsClosed K := hF.preimage continuous_subtype_val
  have hK_gdelta : IsGδ K := hK_closed.isGδ
  rcases isGδ_iff_eq_iInter_nat.mp hK_gdelta with ⟨V, hV_open, hK_eq⟩
  have hF₂_eq : F₂ = ⋂ n : ℕ, (Subtype.val : niemytzkyUpperHalfPlane → NiemytzkyPlane) '' V n := by
    ext q
    simp only [F₂, Set.mem_inter_iff, mem_niemytzkyUpperHalfPlane, Set.mem_iInter, Set.mem_image]
    constructor
    · rintro ⟨hqF, hq_pos⟩ n
      have hmem_K : (⟨q, hq_pos⟩ : niemytzkyUpperHalfPlane) ∈ K := hqF
      rw [hK_eq, Set.mem_iInter] at hmem_K
      exact ⟨⟨q, hq_pos⟩, hmem_K n, rfl⟩
    · intro hall
      rcases hall 0 with ⟨p₀, _, rfl⟩
      refine ⟨?_, p₀.2⟩
      change p₀ ∈ K
      rw [hK_eq, Set.mem_iInter]
      intro n
      rcases hall n with ⟨pₙ, hpₙ, hp_eq⟩
      have heq : p₀ = pₙ := Subtype.ext hp_eq.symm
      rwa [heq]
  have hF₂_gdelta : IsGδ F₂ := by
    rw [hF₂_eq]
    exact IsGδ.iInter_of_isOpen fun n ↦
      isOpen_niemytzkyUpperHalfPlane.isOpenMap_subtype_val (V n) (hV_open n)
  rw [hF_eq]
  exact hF₁_gdelta.union hF₂_gdelta

/-- Dual form of `isGδ_of_isClosed_niemytzkyPlane`: every open subset of
`TopologicalSpace.NiemytzkyPlane` is an $F_\sigma$-set. -/
theorem isFSigma_of_isOpen_niemytzkyPlane {O : Set NiemytzkyPlane} (hO : IsOpen O) :
    IsFσ O :=
  isFσ_iff_isGδ_compl.mpr (isGδ_of_isClosed_niemytzkyPlane hO.isClosed_compl)

end Papers.arxiv_2508_13325
