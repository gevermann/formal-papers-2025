module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lai Jiang, Xiao-Hui Li, Zhen Liang, Huo-Jun
   Ruan, "Box dimension of the graphs of recurrent fractal interpolation functions",
   arXiv:2510.02754, https://arxiv.org/abs/2510.02754. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.Order.Compact

/-!
# Core Definitions for Generalized Affine Recurrent Fractal Interpolation Functions

Foundational data structures, graph of a function on a subset, adjacency digraph on subintervals,
positive-length directed paths, strongly connected components, and conditions (A1)--(A4) for
generalized affine recurrent fractal interpolation functions (RFIFs).

## Main declarations

- `Papers.arxiv_2510_02754.graph`, `Papers.arxiv_2510_02754.RFIFData`,
  `Papers.arxiv_2510_02754.RFIFData.subinterval`,
  `Papers.arxiv_2510_02754.RFIFData.domainInterval`,
  `Papers.arxiv_2510_02754.RFIFData.totalInterval`, `Papers.arxiv_2510_02754.RFIFData.skewMap`
- `Papers.arxiv_2510_02754.rfifDigraph`, `Papers.arxiv_2510_02754.HasPathIn`,
  `Papers.arxiv_2510_02754.IsStronglyConnectedSet`, `Papers.arxiv_2510_02754.IsSCC`,
  `Papers.arxiv_2510_02754.sccFinset`, `Papers.arxiv_2510_02754.sccFinset_nonempty`,
  `Papers.arxiv_2510_02754.RFIFData.sccCount`, `Papers.arxiv_2510_02754.RFIFData.scc`
- `Papers.arxiv_2510_02754.GenAffineRFIF`

## Source correspondence

- `RFIF-JLLR-1002.tex`:
  - Section 1 (`L271-L307`): `RFIFData`, `graph`, `GenAffineRFIF` (conditions (A1)--(A3))
  - Section 2.1 (`L327-L356`): `rfifDigraph`, `HasPathIn`, `IsStronglyConnectedSet`, `IsSCC`,
    `sccFinset`, `sccFinset_nonempty`, `RFIFData.sccCount`, `RFIFData.scc`, and (A4) in
    `GenAffineRFIF`

## Formalization Notes

- Section 2.1 (`RFIF-JLLR-1002.tex:328`): directed "path" is formalized with positive step count
  $t \ge 1$ (`Relation.TransGen`), matching lines 342, 572, 1719, and the Section 6 components
  $\Lambda_1 = \{2,3,4\}$ and $\Lambda_2 = \{5,6\}$ (excluding vertex $1$).
-/

public section

namespace Papers.arxiv_2510_02754

open Set

section Graph

/-- The graph $\Gamma g|_E = \{(x, g(x)) : x \in E\} \subseteq \mathbb{R} \times \mathbb{R}$
of a function $g : \mathbb{R} \to \mathbb{R}$ restricted to a subset $E \subseteq \mathbb{R}$. -/
@[expose]
def graph (g : ℝ → ℝ) (E : Set ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ E ∧ p.2 = g p.1}

/-- Definitional unfolding of `graph`. -/
lemma graph_def (g : ℝ → ℝ) (E : Set ℝ) :
    graph g E = {p : ℝ × ℝ | p.1 ∈ E ∧ p.2 = g p.1} :=
  rfl

/-- Membership characterization for `graph`. -/
@[simp, grind =]
theorem mem_graph_iff {g : ℝ → ℝ} {E : Set ℝ} {p : ℝ × ℝ} :
    p ∈ graph g E ↔ p.1 ∈ E ∧ p.2 = g p.1 :=
  Iff.rfl

/-- Image characterization of `graph g E` as `(fun x ↦ (x, g x)) '' E`. -/
theorem graph_eq_image (g : ℝ → ℝ) (E : Set ℝ) :
    graph g E = (fun x ↦ (x, g x)) '' E := by
  ext ⟨x, y⟩
  simp only [mem_graph_iff, mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨hx, rfl⟩
    exact ⟨x, hx, rfl, rfl⟩
  · rintro ⟨u, hu, rfl, rfl⟩
    exact ⟨hu, rfl⟩

/-- Monotonicity of `graph` in the domain set. -/
@[gcongr]
theorem graph_mono (g : ℝ → ℝ) {E₁ E₂ : Set ℝ} (h : E₁ ⊆ E₂) :
    graph g E₁ ⊆ graph g E₂ :=
  fun _ hp ↦ ⟨h hp.1, hp.2⟩

/-- Union distribution for `graph`. -/
theorem graph_union (g : ℝ → ℝ) (E₁ E₂ : Set ℝ) :
    graph g (E₁ ∪ E₂) = graph g E₁ ∪ graph g E₂ := by
  ext p
  simp only [mem_graph_iff, mem_union]
  tauto

/-- Empty domain gives the empty graph. -/
@[simp]
theorem graph_empty (g : ℝ → ℝ) : graph g ∅ = ∅ := by
  ext p
  simp

/-- Finite indexed union distribution for `graph`. -/
theorem graph_iUnion {ι : Type*} (g : ℝ → ℝ) (E : ι → Set ℝ) :
    graph g (⋃ i, E i) = ⋃ i, graph g (E i) := by
  ext p
  simp only [mem_graph_iff, mem_iUnion]
  exact ⟨fun ⟨⟨i, hi⟩, hp⟩ ↦ ⟨i, hi, hp⟩, fun ⟨i, hi, hp⟩ ↦ ⟨⟨i, hi⟩, hp⟩⟩

end Graph

/-- Data determining a recurrent fractal interpolation function (RFIF) on $[x_0, x_N]$:
interpolation data $\{(x_n, y_n)\}_{n=0}^N$ with $N \ge 2$, domain index pairs
$\ell(n) < r(n)$, contractive homeomorphisms $L_n : D_n \to I_n$, continuous vertically
contractive maps $F_n : D_n \times \mathbb{R} \to \mathbb{R}$ with Lipschitz constants
$\beta_n \in (0, 1)$, and the endpoint interpolation constraint. -/
structure RFIFData where
  /-- Number of subintervals ($N \ge 2$). -/
  N : ℕ
  /-- Standing assumption $N \ge 2$. -/
  hN : 2 ≤ N
  /-- Strictly increasing abscissae $x_0 < x_1 < \dots < x_N$. -/
  x : Fin (N + 1) → ℝ
  /-- Strict monotonicity of the abscissae. -/
  hx : StrictMono x
  /-- Interpolation ordinates $y_0, y_1, \dots, y_N$. -/
  y : Fin (N + 1) → ℝ
  /-- Left domain endpoint index $\ell(n)$ for each $n \in \{0, \dots, N-1\}$. -/
  l : Fin N → Fin (N + 1)
  /-- Right domain endpoint index $r(n)$ for each $n \in \{0, \dots, N-1\}$. -/
  r : Fin N → Fin (N + 1)
  /-- Standing index ordering $\ell(n) < r(n)$. -/
  hlr : ∀ n : Fin N, l n < r n
  /-- Contractive homeomorphism $L_n : D_n \to I_n$. -/
  L : Fin N → ℝ → ℝ
  /-- Vertical map $F_n : D_n \times \mathbb{R} \to \mathbb{R}$. -/
  F : Fin N → ℝ → ℝ → ℝ
  /-- Vertical contraction factor $\beta_n \in (0, 1)$. -/
  β : Fin N → ℝ
  /-- Positivity of $\beta_n$. -/
  hβ_pos : ∀ n : Fin N, 0 < β n
  /-- Strict sub-unity bound $\beta_n < 1$. -/
  hβ_lt : ∀ n : Fin N, β n < 1
  /-- Continuity of $L_n$ on $D_n = [x_{\ell(n)}, x_{r(n)}]$. -/
  hL_cont : ∀ n : Fin N, ContinuousOn (L n) (Set.Icc (x (l n)) (x (r n)))
  /-- Bijectivity of $L_n$ from $D_n$ onto $I_n = [x_n, x_{n+1}]$ (0-indexed). -/
  hL_bij : ∀ n : Fin N,
    Set.BijOn (L n) (Set.Icc (x (l n)) (x (r n))) (Set.Icc (x n.castSucc) (x n.succ))
  /-- Horizontal contractivity of $L_n$ on $D_n$. -/
  hL_contract : ∀ n : Fin N, ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
    ∀ u ∈ Set.Icc (x (l n)) (x (r n)), ∀ v ∈ Set.Icc (x (l n)) (x (r n)),
      |L n u - L n v| ≤ c * |u - v|
  /-- Joint continuity of $F_n$ on $D_n \times \mathbb{R}$. -/
  hF_cont : ∀ n : Fin N, ContinuousOn (Function.uncurry (F n))
    (Set.Icc (x (l n)) (x (r n)) ×ˢ Set.univ)
  /-- Uniform vertical Lipschitz bound $|F_n(u, y') - F_n(u, y'')| \le \beta_n |y' - y''|$. -/
  hF_lip : ∀ n : Fin N, ∀ u ∈ Set.Icc (x (l n)) (x (r n)), ∀ y₁ y₂ : ℝ,
    |F n u y₁ - F n u y₂| ≤ β n * |y₁ - y₂|
  /-- Endpoint interpolation constraint $W_n(\{(x_{\ell(n)}, y_{\ell(n)}),
  (x_{r(n)}, y_{r(n)})\}) = \{(x_n, y_n), (x_{n+1}, y_{n+1})\}$. -/
  hW_interp : ∀ n : Fin N,
    (fun p : ℝ × ℝ ↦ (L n p.1, F n p.1 p.2)) ''
      {(x (l n), y (l n)), (x (r n), y (r n))} =
      {(x n.castSucc, y n.castSucc), (x n.succ, y n.succ)}

namespace RFIFData

/-- The subinterval $I_n = [x_n, x_{n+1}]$ (0-indexed for $n \in \mathrm{Fin}\, N$). -/
@[expose]
def subinterval (d : RFIFData) (n : Fin d.N) : Set ℝ :=
  Set.Icc (d.x n.castSucc) (d.x n.succ)

/-- The domain interval $D_n = [x_{\ell(n)}, x_{r(n)}]$. -/
@[expose]
def domainInterval (d : RFIFData) (n : Fin d.N) : Set ℝ :=
  Set.Icc (d.x (d.l n)) (d.x (d.r n))

/-- The full interpolation interval $[x_0, x_N]$. -/
@[expose]
def totalInterval (d : RFIFData) : Set ℝ :=
  Set.Icc (d.x 0) (d.x (Fin.last d.N))

/-- The recurrent IFS skew-product map $W_n(x, y) = (L_n(x), F_n(x, y))$. -/
@[expose]
def skewMap (d : RFIFData) (n : Fin d.N) (p : ℝ × ℝ) : ℝ × ℝ :=
  (d.L n p.1, d.F n p.1 p.2)

/-- Definitional unfolding of `RFIFData.subinterval`. -/
lemma subinterval_def (d : RFIFData) (n : Fin d.N) :
    d.subinterval n = Set.Icc (d.x n.castSucc) (d.x n.succ) :=
  rfl

/-- Membership characterization for `RFIFData.subinterval`. -/
@[simp, grind =]
theorem mem_subinterval_iff (d : RFIFData) (n : Fin d.N) (t : ℝ) :
    t ∈ d.subinterval n ↔ d.x n.castSucc ≤ t ∧ t ≤ d.x n.succ :=
  Iff.rfl

/-- Definitional unfolding of `RFIFData.domainInterval`. -/
lemma domainInterval_def (d : RFIFData) (n : Fin d.N) :
    d.domainInterval n = Set.Icc (d.x (d.l n)) (d.x (d.r n)) :=
  rfl

/-- Membership characterization for `RFIFData.domainInterval`. -/
@[simp, grind =]
theorem mem_domainInterval_iff (d : RFIFData) (n : Fin d.N) (t : ℝ) :
    t ∈ d.domainInterval n ↔ d.x (d.l n) ≤ t ∧ t ≤ d.x (d.r n) :=
  Iff.rfl

/-- Definitional unfolding of `RFIFData.totalInterval`. -/
lemma totalInterval_def (d : RFIFData) :
    d.totalInterval = Set.Icc (d.x 0) (d.x (Fin.last d.N)) :=
  rfl

/-- Membership characterization for `RFIFData.totalInterval`. -/
@[simp, grind =]
theorem mem_totalInterval_iff (d : RFIFData) (t : ℝ) :
    t ∈ d.totalInterval ↔ d.x 0 ≤ t ∧ t ≤ d.x (Fin.last d.N) :=
  Iff.rfl

/-- Definitional unfolding of `RFIFData.skewMap`. -/
lemma skewMap_def (d : RFIFData) (n : Fin d.N) :
    d.skewMap n = fun p : ℝ × ℝ ↦ (d.L n p.1, d.F n p.1 p.2) :=
  rfl

/-- Pointwise evaluation of `RFIFData.skewMap`. -/
@[simp, grind =]
theorem skewMap_apply (d : RFIFData) (n : Fin d.N) (p : ℝ × ℝ) :
    d.skewMap n p = (d.L n p.1, d.F n p.1 p.2) :=
  rfl

/-- Strict positivity of `d.N`. -/
theorem N_pos (d : RFIFData) : 0 < d.N := by
  have := d.hN; omega

instance instNeZeroN (d : RFIFData) : NeZero d.N := ⟨d.N_pos.ne'⟩

instance instNonemptyFinN (d : RFIFData) : Nonempty (Fin d.N) := ⟨⟨0, d.N_pos⟩⟩

/-- Strict endpoint ordering $x_n < x_{n+1}$ on each subinterval $I_n$. -/
theorem x_castSucc_lt_succ (d : RFIFData) (n : Fin d.N) :
    d.x n.castSucc < d.x n.succ :=
  d.hx n.castSucc_lt_succ

/-- Strict endpoint ordering $x_{\ell(n)} < x_{r(n)}$ on each domain interval $D_n$. -/
theorem x_l_lt_r (d : RFIFData) (n : Fin d.N) :
    d.x (d.l n) < d.x (d.r n) :=
  d.hx (d.hlr n)

/-- Global interval ordering $x_0 < x_N$. -/
theorem x_zero_lt_last (d : RFIFData) :
    d.x 0 < d.x (Fin.last d.N) :=
  d.hx (Fin.lt_def.mpr d.N_pos)

/-- Every subinterval $I_n$ is contained in $[x_0, x_N]$. -/
theorem subinterval_subset_total (d : RFIFData) (n : Fin d.N) :
    d.subinterval n ⊆ d.totalInterval :=
  Icc_subset_Icc (d.hx.monotone (Fin.zero_le _)) (d.hx.monotone (Fin.le_last _))

/-- Every domain interval $D_n$ is contained in $[x_0, x_N]$. -/
theorem domainInterval_subset_total (d : RFIFData) (n : Fin d.N) :
    d.domainInterval n ⊆ d.totalInterval :=
  Icc_subset_Icc (d.hx.monotone (Fin.zero_le _)) (d.hx.monotone (Fin.le_last _))

/-- Every domain interval $D_n$ is nonempty. -/
theorem domainInterval_nonempty (d : RFIFData) (n : Fin d.N) :
    (d.domainInterval n).Nonempty :=
  ⟨d.x (d.l n), le_rfl, (d.x_l_lt_r n).le⟩

/-- Every domain interval $D_n$ is compact. -/
theorem isCompact_domainInterval (d : RFIFData) (n : Fin d.N) :
    IsCompact (d.domainInterval n) :=
  isCompact_Icc

/-- Every subinterval $I_n$ is nonempty. -/
theorem subinterval_nonempty (d : RFIFData) (n : Fin d.N) :
    (d.subinterval n).Nonempty :=
  ⟨d.x n.castSucc, le_rfl, (d.x_castSucc_lt_succ n).le⟩

/-- Every subinterval $I_n$ is compact. -/
theorem isCompact_subinterval (d : RFIFData) (n : Fin d.N) :
    IsCompact (d.subinterval n) :=
  isCompact_Icc

/-- The subintervals $I_n$ cover $[x_0, x_N]$. -/
theorem iUnion_subinterval_eq_total (d : RFIFData) :
    (⋃ n : Fin d.N, d.subinterval n) = d.totalInterval := by
  refine Subset.antisymm (iUnion_subset d.subinterval_subset_total) fun t ht ↦ ?_
  rw [mem_totalInterval_iff] at ht
  have hex : ∃ n : Fin d.N, t ∈ d.subinterval n := by
    by_contra! hnone
    have hle : ∀ k : ℕ, (hk : k ≤ d.N) → d.x ⟨k, Nat.lt_succ_of_le hk⟩ ≤ t := by
      intro k hk
      induction k with
      | zero => exact ht.1
      | succ k ih =>
        have hk0 : k < d.N := hk
        have ih' := ih hk0.le
        by_contra! htlt
        exact hnone ⟨k, hk0⟩ ⟨ih', htlt.le⟩
    have hlast : d.x (Fin.last d.N) ≤ t := hle d.N le_rfl
    rcases eq_or_lt_of_le hlast with hEq | hlt_last
    · have hN1 : d.N - 1 < d.N := Nat.sub_lt d.N_pos zero_lt_one
      have hcast : d.x ⟨d.N - 1, Nat.lt_succ_of_le hN1.le⟩ ≤ t := hle (d.N - 1) hN1.le
      have hsucc : (⟨d.N - 1, hN1⟩ : Fin d.N).succ = Fin.last d.N := by
        ext; exact Nat.sub_add_cancel d.N_pos
      exact hnone ⟨d.N - 1, hN1⟩ ⟨hcast, hsucc ▸ hEq.ge⟩
    · exact absurd ht.2 (not_le_of_gt hlt_last)
  exact mem_iUnion.mpr hex

end RFIFData

section DigraphAndSCC

/-- The transition digraph on `Fin d.N` where there is a directed edge from $j$ to $i$ iff
$I_j \subseteq D_i$. -/
@[expose]
def rfifDigraph (d : RFIFData) : Digraph (Fin d.N) where
  Adj j i := d.subinterval j ⊆ d.domainInterval i

/-- Definitional unfolding of `rfifDigraph`. -/
lemma rfifDigraph_def (d : RFIFData) :
    rfifDigraph d = ⟨fun j i ↦ d.subinterval j ⊆ d.domainInterval i⟩ :=
  rfl

/-- Adjacency characterization for `rfifDigraph`. -/
@[simp, grind =]
theorem rfifDigraph_adj (d : RFIFData) (j i : Fin d.N) :
    (rfifDigraph d).Adj j i ↔ d.subinterval j ⊆ d.domainInterval i :=
  Iff.rfl

/-- Positive-length directed path inside a vertex subset $V \subseteq \mathrm{Fin}\, N$ from $j$ to
$i$ (`Relation.TransGen` of edges restricted to $V$). -/
def HasPathIn (d : RFIFData) (V : Set (Fin d.N)) (j i : Fin d.N) : Prop :=
  Relation.TransGen (fun u v ↦ u ∈ V ∧ v ∈ V ∧ (rfifDigraph d).Adj u v) j i

/-- Definitional unfolding of `HasPathIn`. -/
lemma hasPathIn_def (d : RFIFData) (V : Set (Fin d.N)) (j i : Fin d.N) :
    HasPathIn d V j i =
      Relation.TransGen (fun u v ↦ u ∈ V ∧ v ∈ V ∧ (rfifDigraph d).Adj u v) j i := by
  rfl

/-- Single-edge witness for `HasPathIn`. -/
theorem HasPathIn.single {d : RFIFData} {V : Set (Fin d.N)} {j i : Fin d.N}
    (hj : j ∈ V) (hi : i ∈ V) (hadj : (rfifDigraph d).Adj j i) :
    HasPathIn d V j i :=
  Relation.TransGen.single ⟨hj, hi, hadj⟩

/-- Transitivity of `HasPathIn`. -/
theorem HasPathIn.trans {d : RFIFData} {V : Set (Fin d.N)} {u v w : Fin d.N}
    (huv : HasPathIn d V u v) (hvw : HasPathIn d V v w) :
    HasPathIn d V u w :=
  Relation.TransGen.trans huv hvw

/-- Upward monotonicity of `HasPathIn` in the vertex subset $V$. -/
theorem HasPathIn.mono {d : RFIFData} {V U : Set (Fin d.N)} (hVU : V ⊆ U)
    {j i : Fin d.N} (h : HasPathIn d V j i) : HasPathIn d U j i :=
  Relation.TransGen.mono (fun _ _ ⟨ha, hb, hadj⟩ ↦ ⟨hVU ha, hVU hb, hadj⟩) j i h

/-- Left endpoint of `HasPathIn` belongs to $V$. -/
theorem HasPathIn.left_mem {d : RFIFData} {V : Set (Fin d.N)} {j i : Fin d.N}
    (h : HasPathIn d V j i) : j ∈ V := by
  induction h with
  | single hab => exact hab.1
  | tail _ _ ih => exact ih

/-- Right endpoint of `HasPathIn` belongs to $V$. -/
theorem HasPathIn.right_mem {d : RFIFData} {V : Set (Fin d.N)} {j i : Fin d.N}
    (h : HasPathIn d V j i) : i ∈ V := by
  induction h with
  | single hab => exact hab.2.1
  | tail _ hbc _ => exact hbc.2.1

/-- Equivalence between `HasPathIn d V j i` and existence of a finite path sequence
$\{i_\ell\}_{\ell=0}^t$ of length $t \ge 1$ inside $V$ with edges $i_{\ell-1} \to i_\ell$. -/
theorem hasPathIn_iff_exists_seq (d : RFIFData) (V : Set (Fin d.N)) (j i : Fin d.N) :
    HasPathIn d V j i ↔ ∃ (t : ℕ) (seq : ℕ → Fin d.N),
      1 ≤ t ∧ seq 0 = j ∧ seq t = i ∧ (∀ ℓ ≤ t, seq ℓ ∈ V) ∧
        (∀ ℓ, 1 ≤ ℓ → ℓ ≤ t → (rfifDigraph d).Adj (seq (ℓ - 1)) (seq ℓ)) := by
  constructor
  · intro h
    induction h with
    | @single b hjb =>
      refine ⟨1, fun k ↦ if k = 0 then j else b, le_rfl, rfl, rfl, fun ℓ hℓ ↦ ?_,
        fun ℓ h1 h2 ↦ ?_⟩
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hℓ with rfl | rfl <;> simp [hjb.1, hjb.2.1]
      · have hℓ1 : ℓ = 1 := by omega
        subst hℓ1
        exact hjb.2.2
    | @tail b c _ hbc ih =>
      rcases ih with ⟨t, seq, ht, h0, htb, hmem, hadj⟩
      refine ⟨t + 1, fun k ↦ if k ≤ t then seq k else c, by omega,
        by simp [Nat.zero_le t, h0], by simp, fun ℓ hℓ ↦ ?_, fun ℓ h1 h2 ↦ ?_⟩
      · dsimp only
        split_ifs with hlt
        · exact hmem ℓ hlt
        · exact hbc.2.1
      · dsimp only
        rcases eq_or_lt_of_le h2 with rfl | hlt
        · rw [Nat.add_sub_cancel]
          split_ifs <;> try omega
          rw [htb]
          exact hbc.2.2
        · split_ifs <;> try omega
          exact hadj ℓ h1 (by omega)
  · rintro ⟨t, seq, ht, h0, hti, hmem, hadj⟩
    have hrec : ∀ k : ℕ, 1 ≤ k → k ≤ t → HasPathIn d V (seq 0) (seq k) := by
      intro k hk1 hk
      induction k with
      | zero => omega
      | succ k ih =>
        rcases eq_or_lt_of_le hk1 with h1 | hkgt
        · have hk0 : k = 0 := by omega
          subst hk0
          exact HasPathIn.single (hmem 0 (Nat.zero_le t)) (hmem 1 hk) (hadj 1 le_rfl hk)
        · have ih' := ih (by omega) (by omega)
          exact ih'.trans (HasPathIn.single (hmem k (by omega)) (hmem (k + 1) hk)
            (hadj (k + 1) hk1 hk))
    rw [← h0, ← hti]
    exact hrec t ht le_rfl

/-- A nonempty subset $V \subseteq \mathrm{Fin}\, N$ is strongly connected if every ordered pair
$(j, i)$ in $V$ is connected by a positive-length directed path inside $V$. -/
def IsStronglyConnectedSet (d : RFIFData) (V : Set (Fin d.N)) : Prop :=
  V.Nonempty ∧ ∀ i ∈ V, ∀ j ∈ V, HasPathIn d V j i

/-- Definitional unfolding of `IsStronglyConnectedSet`. -/
lemma isStronglyConnectedSet_def (d : RFIFData) (V : Set (Fin d.N)) :
    IsStronglyConnectedSet d V = (V.Nonempty ∧ ∀ i ∈ V, ∀ j ∈ V, HasPathIn d V j i) := by
  rfl

/-- A subset $V \subseteq \mathrm{Fin}\, N$ is a strongly connected component (SCC) if it is
strongly connected and maximal among strongly connected subsets. -/
def IsSCC (d : RFIFData) (V : Set (Fin d.N)) : Prop :=
  IsStronglyConnectedSet d V ∧ ∀ U, IsStronglyConnectedSet d U → V ⊆ U → U = V

/-- Definitional unfolding of `IsSCC`. -/
lemma isSCC_def (d : RFIFData) (V : Set (Fin d.N)) :
    IsSCC d V = (IsStronglyConnectedSet d V ∧ ∀ U, IsStronglyConnectedSet d U → V ⊆ U → U = V) := by
  rfl

/-- Union of two intersecting strongly connected sets is strongly connected. -/
theorem IsStronglyConnectedSet.union {d : RFIFData} {V₁ V₂ : Set (Fin d.N)}
    (h₁ : IsStronglyConnectedSet d V₁) (h₂ : IsStronglyConnectedSet d V₂)
    {x : Fin d.N} (hx₁ : x ∈ V₁) (hx₂ : x ∈ V₂) :
    IsStronglyConnectedSet d (V₁ ∪ V₂) := by
  refine ⟨⟨x, Or.inl hx₁⟩, fun i hi j hj ↦ ?_⟩
  rcases hi with hi₁ | hi₂ <;> rcases hj with hj₁ | hj₂
  · exact (h₁.2 i hi₁ j hj₁).mono subset_union_left
  · exact ((h₂.2 x hx₂ j hj₂).mono subset_union_right).trans
      ((h₁.2 i hi₁ x hx₁).mono subset_union_left)
  · exact ((h₁.2 x hx₁ j hj₁).mono subset_union_left).trans
      ((h₂.2 i hi₂ x hx₂).mono subset_union_right)
  · exact (h₂.2 i hi₂ j hj₂).mono subset_union_right

/-- Two SCCs that share an element are equal. -/
theorem IsSCC.eq_of_mem {d : RFIFData} {V₁ V₂ : Set (Fin d.N)}
    (h₁ : IsSCC d V₁) (h₂ : IsSCC d V₂) {x : Fin d.N} (hx₁ : x ∈ V₁) (hx₂ : x ∈ V₂) :
    V₁ = V₂ := by
  have hu := h₁.1.union h₂.1 hx₁ hx₂
  exact (h₁.2 (V₁ ∪ V₂) hu subset_union_left).symm.trans
    (h₂.2 (V₁ ∪ V₂) hu subset_union_right)

/-- Distinct SCCs are disjoint. -/
theorem IsSCC.disjoint_of_ne {d : RFIFData} {V₁ V₂ : Set (Fin d.N)}
    (h₁ : IsSCC d V₁) (h₂ : IsSCC d V₂) (hne : V₁ ≠ V₂) : Disjoint V₁ V₂ :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne (h₁.eq_of_mem h₂ hx₁ hx₂)

/-- Every domain interval $D_i$ contains at least one subinterval $I_j$ (specifically
$j = \ell(i)$ since $\ell(i) < r(i)$). -/
theorem exists_subinterval_subset_domainInterval (d : RFIFData) (i : Fin d.N) :
    ∃ j : Fin d.N, d.subinterval j ⊆ d.domainInterval i := by
  have hl_lt : (d.l i).1 < d.N := by
    have hr := (d.r i).isLt
    have hlr : (d.l i).1 < (d.r i).1 := d.hlr i
    omega
  refine ⟨⟨(d.l i).1, hl_lt⟩, Icc_subset_Icc le_rfl (d.hx.monotone ?_)⟩
  change (d.l i).1 + 1 ≤ (d.r i).1
  exact d.hlr i

/-- Every vertex $i$ on a cycle (`HasPathIn d univ i i`) determines the SCC of all vertices
mutually reachable with $i$. -/
theorem isSCC_mutualClass {d : RFIFData} {i : Fin d.N} (hii : HasPathIn d univ i i) :
    IsSCC d {j : Fin d.N | HasPathIn d univ i j ∧ HasPathIn d univ j i} := by
  let V : Set (Fin d.N) := {j : Fin d.N | HasPathIn d univ i j ∧ HasPathIn d univ j i}
  have hmem_path : ∀ {a b : Fin d.N}, HasPathIn d univ a b → a ∈ V → b ∈ V →
      HasPathIn d V a b := by
    intro a b hab
    induction hab with
    | @single y hay =>
      intro hx hy
      exact HasPathIn.single hx hy hay.2.2
    | @tail x y hax hxy ih =>
      intro ha hy
      have hx : x ∈ V :=
        ⟨ha.1.trans hax, (HasPathIn.single (mem_univ x) (mem_univ y) hxy.2.2).trans hy.2⟩
      exact (ih ha hx).trans (HasPathIn.single hx hy hxy.2.2)
  refine ⟨⟨⟨i, hii, hii⟩, fun u hu v hv ↦ hmem_path (hv.2.trans hu.1) hv hu⟩, ?_⟩
  intro U hU hVU
  refine Subset.antisymm (fun u hu ↦ ?_) hVU
  have hiU : i ∈ U := hVU ⟨hii, hii⟩
  exact ⟨(hU.2 u hu i hiU).mono (subset_univ U), (hU.2 i hiU u hu).mono (subset_univ U)⟩

/-- Characterization of SCCs as mutual reachability classes of cyclic vertices. -/
theorem isSCC_iff_exists_cycle {d : RFIFData} (V : Set (Fin d.N)) :
    IsSCC d V ↔ ∃ i : Fin d.N, HasPathIn d univ i i ∧
      V = {j : Fin d.N | HasPathIn d univ i j ∧ HasPathIn d univ j i} := by
  constructor
  · intro hV
    obtain ⟨i, hiV⟩ := hV.1.1
    have hii : HasPathIn d univ i i := (hV.1.2 i hiV i hiV).mono (subset_univ V)
    exact ⟨i, hii, hV.eq_of_mem (isSCC_mutualClass hii) hiV ⟨hii, hii⟩⟩
  · rintro ⟨i, hii, rfl⟩
    exact isSCC_mutualClass hii

/-- Every RFIF admits at least one vertex lying on a directed cycle of `rfifDigraph`. -/
theorem exists_cycle_rfifDigraph (d : RFIFData) :
    ∃ i : Fin d.N, HasPathIn d univ i i := by
  classical
  let prev : Fin d.N → Fin d.N := fun u ↦ (exists_subinterval_subset_domainInterval d u).choose
  have hprev : ∀ u : Fin d.N, (rfifDigraph d).Adj (prev u) u :=
    fun u ↦ (exists_subinterval_subset_domainInterval d u).choose_spec
  let seq : Fin (d.N + 1) → Fin d.N := fun k ↦ Nat.rec ⟨0, d.N_pos⟩ (fun _ cur ↦ prev cur) k.1
  have hne : Fintype.card (Fin d.N) < Fintype.card (Fin (d.N + 1)) := by simp
  obtain ⟨a, b, hab_ne, hab_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt seq hne
  wlog hab : a < b generalizing a b
  · exact this b a hab_ne.symm hab_eq.symm (lt_of_le_of_ne (not_lt.mp hab) hab_ne.symm)
  have hstep : ∀ m n : ℕ, m < n →
      HasPathIn d univ (Nat.rec ⟨0, d.N_pos⟩ (fun _ cur ↦ prev cur) n)
        (Nat.rec ⟨0, d.N_pos⟩ (fun _ cur ↦ prev cur) m) := by
    intro m n hmn
    induction n with
    | zero => omega
    | succ n ih =>
      have hed : (rfifDigraph d).Adj
          (Nat.rec ⟨0, d.N_pos⟩ (fun _ cur ↦ prev cur) (n + 1))
          (Nat.rec ⟨0, d.N_pos⟩ (fun _ cur ↦ prev cur) n) := hprev _
      have hed_path := HasPathIn.single (mem_univ _) (mem_univ _) hed
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hmn) with rfl | hlt
      · exact hed_path
      · exact hed_path.trans (ih hlt)
  refine ⟨seq a, ?_⟩
  have hp := hstep a.1 b.1 hab
  change HasPathIn d univ (seq b) (seq a) at hp
  rwa [← hab_eq] at hp

/-- The finite set of all strongly connected components of `d`. -/
noncomputable def sccFinset (d : RFIFData) : Finset (Finset (Fin d.N)) := by
  classical
  exact Finset.univ.filter fun V : Finset (Fin d.N) ↦ IsSCC d (V : Set (Fin d.N))

/-- Definitional unfolding of `sccFinset`. -/
lemma sccFinset_def (d : RFIFData) :
    sccFinset d = by
      classical
      exact Finset.univ.filter fun V : Finset (Fin d.N) ↦ IsSCC d (V : Set (Fin d.N)) := by
  rfl

/-- Membership characterization for `sccFinset`. -/
@[simp, grind =]
theorem mem_sccFinset_iff (d : RFIFData) (V : Finset (Fin d.N)) :
    V ∈ sccFinset d ↔ IsSCC d (V : Set (Fin d.N)) := by
  classical
  simp [sccFinset]

/-- The family of strongly connected components of `d` is nonempty ($m \ge 1$). -/
theorem sccFinset_nonempty (d : RFIFData) : (sccFinset d).Nonempty := by
  classical
  let V : Finset (Fin d.N) :=
    let i := (exists_cycle_rfifDigraph d).choose
    Finset.univ.filter fun j ↦ HasPathIn d univ i j ∧ HasPathIn d univ j i
  have hii := (exists_cycle_rfifDigraph d).choose_spec
  refine ⟨V, (mem_sccFinset_iff d V).mpr ?_⟩
  have hV_eq : (V : Set (Fin d.N)) =
      {j : Fin d.N | HasPathIn d univ (exists_cycle_rfifDigraph d).choose j ∧
        HasPathIn d univ j (exists_cycle_rfifDigraph d).choose} := by
    ext j; simp [V]
  rw [hV_eq]
  exact isSCC_mutualClass hii

/-- Number of strongly connected components $m = |\Lambda| \ge 1$. -/
noncomputable def RFIFData.sccCount (d : RFIFData) : ℕ :=
  (sccFinset d).card

/-- Strict positivity $1 \le m$ of the number of strongly connected components. -/
theorem RFIFData.sccCount_pos (d : RFIFData) : 0 < d.sccCount :=
  Finset.card_pos.mpr (sccFinset_nonempty d)

instance RFIFData.instNeZeroSccCount (d : RFIFData) : NeZero d.sccCount :=
  ⟨d.sccCount_pos.ne'⟩

/-- The $r$-th strongly connected component $\Lambda_r$ ($0$-indexed by `r : Fin d.sccCount`). -/
noncomputable def RFIFData.scc (d : RFIFData) (r : Fin d.sccCount) : Finset (Fin d.N) :=
  ((sccFinset d).equivFin.symm r).1

/-- Every `d.scc r` belongs to `sccFinset d`, hence is an SCC of `d`. -/
theorem RFIFData.scc_mem_sccFinset (d : RFIFData) (r : Fin d.sccCount) :
    d.scc r ∈ sccFinset d := by
  exact ((sccFinset d).equivFin.symm r).2

/-- Every `d.scc r` satisfies `IsSCC`. -/
theorem RFIFData.isSCC_scc (d : RFIFData) (r : Fin d.sccCount) :
    IsSCC d ((d.scc r : Finset (Fin d.N)) : Set (Fin d.N)) :=
  (mem_sccFinset_iff d (d.scc r)).mp (d.scc_mem_sccFinset r)

/-- Injectivity of the SCC enumeration `d.scc`. -/
theorem RFIFData.scc_injective (d : RFIFData) : Function.Injective d.scc := by
  intro r₁ r₂ heq
  exact (sccFinset d).equivFin.symm.injective (Subtype.ext heq)

/-- Surjectivity of `d.scc` onto all strongly connected components. -/
theorem RFIFData.exists_scc_eq_of_isSCC (d : RFIFData) {V : Set (Fin d.N)} (hV : IsSCC d V) :
    ∃ r : Fin d.sccCount, ((d.scc r : Finset (Fin d.N)) : Set (Fin d.N)) = V := by
  classical
  let Vf : Finset (Fin d.N) := Finset.univ.filter fun j ↦ j ∈ V
  have hVf_coe : (Vf : Set (Fin d.N)) = V := by ext j; simp [Vf]
  have hVf_mem : Vf ∈ sccFinset d := (mem_sccFinset_iff d Vf).mpr (hVf_coe ▸ hV)
  let r : Fin d.sccCount := (sccFinset d).equivFin ⟨Vf, hVf_mem⟩
  refine ⟨r, ?_⟩
  have hget : d.scc r = Vf := by
    change ((sccFinset d).equivFin.symm r).1 = Vf
    simp [r]
  rw [hget, hVf_coe]

/-- Distinct SCCs $\Lambda_{r_1}$ and $\Lambda_{r_2}$ ($r_1 \ne r_2$) are disjoint. -/
theorem RFIFData.disjoint_scc (d : RFIFData) {r₁ r₂ : Fin d.sccCount} (hne : r₁ ≠ r₂) :
    Disjoint (d.scc r₁) (d.scc r₂) := by
  rw [← Finset.disjoint_coe]
  exact (d.isSCC_scc r₁).disjoint_of_ne (d.isSCC_scc r₂)
    fun h ↦ hne (d.scc_injective (Finset.coe_injective h))

end DigraphAndSCC

/-- A generalized affine RFIF satisfying standing conditions (A1)--(A4):
$L_n(x) = a_n x + b_n$, $F_n(x, y) = S_n(x) y + q_n(x)$, uniform node spacing (A1),
continuous bounded-variation scaling $|S_n| < 1$ (A2) and offset $q_n$ (A3), and uniform local
contraction ratios $T_r \in \mathbb{Z}_{\ge 2}$ on each SCC $\Lambda_r$ (A4). -/
structure GenAffineRFIF extends RFIFData where
  /-- Affine horizontal slope $a_n \in \mathbb{R}$. -/
  a : Fin N → ℝ
  /-- Affine horizontal shift $b_n \in \mathbb{R}$. -/
  b : Fin N → ℝ
  /-- Vertical scaling function $S_n : \mathbb{R} \to \mathbb{R}$. -/
  S : Fin N → ℝ → ℝ
  /-- Vertical offset function $q_n : \mathbb{R} \to \mathbb{R}$. -/
  q : Fin N → ℝ → ℝ
  /-- Affine form $L_n(x) = a_n x + b_n$. -/
  hL_eq : ∀ (n : Fin N) (u : ℝ), L n u = a n * u + b n
  /-- Generalized affine form $F_n(x, y) = S_n(x) y + q_n(x)$. -/
  hF_eq : ∀ (n : Fin N) (u v : ℝ), F n u v = S n u * v + q n u
  /-- Condition (A1): uniform partition $x_{n+1} - x_n = (x_N - x_0) / N$. -/
  hA1 : ∀ n : Fin N, x n.succ - x n.castSucc = (x (Fin.last N) - x 0) / N
  /-- Condition (A2): $S_n$ is continuous of bounded variation on $D_n$ with $|S_n| < 1$. -/
  hA2 : ∀ n : Fin N,
    ContinuousOn (S n) (Set.Icc (x (l n)) (x (r n))) ∧
      BoundedVariationOn (S n) (Set.Icc (x (l n)) (x (r n))) ∧
      ∀ u ∈ Set.Icc (x (l n)) (x (r n)), |S n u| < 1
  /-- Condition (A3): $q_n$ is continuous of bounded variation on $D_n$. -/
  hA3 : ∀ n : Fin N,
    ContinuousOn (q n) (Set.Icc (x (l n)) (x (r n))) ∧
      BoundedVariationOn (q n) (Set.Icc (x (l n)) (x (r n)))
  /-- Condition (A4): for each SCC $\Lambda_r$, there exists $T_r \in \mathbb{Z}_{\ge 2}$ such
  that $|D_n| / |I_n| = T_r$ for all $n \in \Lambda_r$. -/
  hA4 : ∀ r : Fin toRFIFData.sccCount, ∃ T : ℕ, 2 ≤ T ∧
    ∀ n ∈ toRFIFData.scc r,
      (x (toRFIFData.r n) - x (l n)) / (x n.succ - x n.castSucc) = (T : ℝ)

namespace GenAffineRFIF

/-- The uniform horizontal contraction ratio $T_r \ge 2$ on the $r$-th SCC $\Lambda_r$. -/
noncomputable def period (g : GenAffineRFIF) (r : Fin g.sccCount) : ℕ :=
  (g.hA4 r).choose

/-- Definitional unfolding of `GenAffineRFIF.period`. -/
lemma period_def (g : GenAffineRFIF) (r : Fin g.sccCount) :
    g.period r = (g.hA4 r).choose := by
  rfl

/-- Standing bound $2 \le T_r$ from Condition (A4). -/
theorem two_le_period (g : GenAffineRFIF) (r : Fin g.sccCount) : 2 ≤ g.period r :=
  (g.hA4 r).choose_spec.1

/-- Strict positivity $0 < T_r$ of the contraction ratio. -/
theorem period_pos (g : GenAffineRFIF) (r : Fin g.sccCount) : 0 < g.period r :=
  lt_of_lt_of_le (by norm_num) (g.two_le_period r)

/-- Exact length ratio $|D_n| / |I_n| = T_r$ for every $n \in \Lambda_r$. -/
theorem length_ratio_eq_period (g : GenAffineRFIF) (r : Fin g.sccCount)
    {n : Fin g.N} (hn : n ∈ g.toRFIFData.scc r) :
    (g.x (g.r n) - g.x (g.l n)) / (g.x n.succ - g.x n.castSucc) = (g.period r : ℝ) :=
  (g.hA4 r).choose_spec.2 n hn

/-- Uniform subinterval length $\Delta := (x_N - x_0) / N > 0$. -/
noncomputable def stepLen (g : GenAffineRFIF) : ℝ :=
  (g.x (Fin.last g.N) - g.x 0) / g.N

/-- Positivity of `g.stepLen`. -/
theorem stepLen_pos (g : GenAffineRFIF) : 0 < g.stepLen :=
  div_pos (sub_pos.mpr g.toRFIFData.x_zero_lt_last) (Nat.cast_pos.mpr g.toRFIFData.N_pos)

/-- Uniform abscissa formula $x_k = x_0 + k \cdot \Delta$ from Condition (A1). -/
theorem x_eq_add_mul_stepLen (g : GenAffineRFIF) (k : Fin (g.N + 1)) :
    g.x k = g.x 0 + (k.1 : ℝ) * g.stepLen := by
  have hrec : ∀ m : ℕ, (hm : m < g.N + 1) →
      g.x ⟨m, hm⟩ = g.x 0 + (m : ℝ) * g.stepLen := by
    intro m
    induction m with
    | zero => intro hm; simp
    | succ m ih =>
      intro hm
      have hmN : m < g.N := Nat.lt_of_succ_lt_succ hm
      have hdiff := g.hA1 ⟨m, hmN⟩
      have hcast : (⟨m, hmN⟩ : Fin g.N).castSucc = ⟨m, Nat.lt_succ_of_lt hmN⟩ := rfl
      have hsucc : (⟨m, hmN⟩ : Fin g.N).succ = ⟨m + 1, hm⟩ := rfl
      rw [hcast, hsucc] at hdiff
      have ih' := ih (Nat.lt_succ_of_lt hmN)
      change g.x ⟨m + 1, hm⟩ = g.x 0 + ((m + 1 : ℕ) : ℝ) * g.stepLen
      push_cast
      linarith [show g.stepLen = (g.x (Fin.last g.N) - g.x 0) / g.N from rfl]
  exact hrec k.1 k.isLt

/-- For every $n \in \mathrm{Fin}\, N$, $a_n \ne 0$ (since $L_n$ maps $D_n$ bijectively onto $I_n$).
-/
theorem a_ne_zero (g : GenAffineRFIF) (n : Fin g.N) : g.a n ≠ 0 := by
  intro ha0
  obtain ⟨u, _, hu⟩ := (g.hL_bij n).surjOn
    (right_mem_Icc.mpr (g.toRFIFData.x_castSucc_lt_succ n).le)
  obtain ⟨v, _, hv⟩ := (g.hL_bij n).surjOn
    (left_mem_Icc.mpr (g.toRFIFData.x_castSucc_lt_succ n).le)
  rw [g.hL_eq, ha0, zero_mul, zero_add] at hu hv
  exact (g.toRFIFData.x_castSucc_lt_succ n).ne (hv.symm.trans hu)

/-- Exact formula $|a_n| = |I_n| / |D_n|$ for the affine contraction slope. -/
theorem abs_a_eq (g : GenAffineRFIF) (n : Fin g.N) :
    |g.a n| = (g.x n.succ - g.x n.castSucc) / (g.x (g.r n) - g.x (g.l n)) := by
  have hbij := g.hL_bij n
  have hDx : 0 < g.x (g.r n) - g.x (g.l n) := sub_pos.mpr (g.toRFIFData.x_l_lt_r n)
  have hIx : 0 < g.x n.succ - g.x n.castSucc := sub_pos.mpr (g.toRFIFData.x_castSucc_lt_succ n)
  have hle : g.L n (g.x (g.l n)) ∈ g.toRFIFData.subinterval n :=
    hbij.mapsTo (left_mem_Icc.mpr (g.toRFIFData.x_l_lt_r n).le)
  have hri : g.L n (g.x (g.r n)) ∈ g.toRFIFData.subinterval n :=
    hbij.mapsTo (right_mem_Icc.mpr (g.toRFIFData.x_l_lt_r n).le)
  obtain ⟨u₀, hu₀, hu₀_eq⟩ := hbij.surjOn
    (left_mem_Icc.mpr (g.toRFIFData.x_castSucc_lt_succ n).le)
  obtain ⟨u₁, hu₁, hu₁_eq⟩ := hbij.surjOn
    (right_mem_Icc.mpr (g.toRFIFData.x_castSucc_lt_succ n).le)
  have hdiff_le : |g.L n (g.x (g.r n)) - g.L n (g.x (g.l n))| ≤
      g.x n.succ - g.x n.castSucc := by
    rw [abs_le]
    constructor <;> linarith [hle.1, hle.2, hri.1, hri.2]
  have hdiff_ge : g.x n.succ - g.x n.castSucc ≤
      |g.L n (g.x (g.r n)) - g.L n (g.x (g.l n))| := by
    have hu_diff : |u₁ - u₀| ≤ g.x (g.r n) - g.x (g.l n) := by
      rw [abs_le]; constructor <;> linarith [hu₀.1, hu₀.2, hu₁.1, hu₁.2]
    calc g.x n.succ - g.x n.castSucc
        = |g.L n u₁ - g.L n u₀| := by rw [hu₁_eq, hu₀_eq, abs_of_pos hIx]
      _ = |g.a n| * |u₁ - u₀| := by
        rw [g.hL_eq, g.hL_eq,
          show g.a n * u₁ + g.b n - (g.a n * u₀ + g.b n) = g.a n * (u₁ - u₀) by ring, abs_mul]
      _ ≤ |g.a n| * (g.x (g.r n) - g.x (g.l n)) :=
        mul_le_mul_of_nonneg_left hu_diff (abs_nonneg _)
      _ = |g.L n (g.x (g.r n)) - g.L n (g.x (g.l n))| := by
        rw [g.hL_eq, g.hL_eq,
          show g.a n * g.x (g.r n) + g.b n - (g.a n * g.x (g.l n) + g.b n) =
            g.a n * (g.x (g.r n) - g.x (g.l n)) by ring,
          abs_mul, abs_of_pos hDx]
  have heq : |g.a n| * (g.x (g.r n) - g.x (g.l n)) = g.x n.succ - g.x n.castSucc := by
    have hval := le_antisymm hdiff_le hdiff_ge
    rw [g.hL_eq, g.hL_eq,
      show g.a n * g.x (g.r n) + g.b n - (g.a n * g.x (g.l n) + g.b n) =
        g.a n * (g.x (g.r n) - g.x (g.l n)) by ring,
      abs_mul, abs_of_pos hDx] at hval
    exact hval
  exact (eq_div_iff hDx.ne').mpr heq

/-- For $n \in \Lambda_r$, $|a_n| = 1 / T_r$. -/
theorem abs_a_eq_inv_period (g : GenAffineRFIF) (r : Fin g.sccCount)
    {n : Fin g.N} (hn : n ∈ g.toRFIFData.scc r) :
    |g.a n| = (g.period r : ℝ)⁻¹ := by
  rw [g.abs_a_eq n, ← inv_div, g.length_ratio_eq_period r hn]

end GenAffineRFIF

end Papers.arxiv_2510_02754
