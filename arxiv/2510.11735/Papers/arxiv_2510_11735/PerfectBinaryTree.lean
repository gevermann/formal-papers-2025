module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. M. Fedin, A. A. Morozov, "Mathematical
   aspects of the decomposition of diagonal U(N) operators", arXiv:2510.11735 (v1),
   https://arxiv.org/abs/2510.11735. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2510_11735.Validity
public import PaperLib.Combinatorics.VertexSpan.PerfectBinaryTree

/-!
# Perfect Binary Tree Structure, Fractal Control Sequence $A_n$, and $\mathbf{SU}(2)$ Reduction

Formalization of Section 3.3 (`sec:linearityL`) of M. M. Fedin and A. A. Morozov,
*"Mathematical aspects of the decomposition of diagonal U(N) operators"*, `arXiv:2510.11735v1`,
bridging the recursive Perfect Binary Tree definition (`def:PBT`) and fractal control sequence
(`fractal_sequence`, `fig:PBT_steps`) to `SimpleGraph.PerfectBinaryTreeVertex` and
`SimpleGraph.perfectBinaryTree` in `PaperLib.Combinatorics.VertexSpan.PerfectBinaryTree`.

## Main declarations

- `Papers.«arxiv-2510.11735».IsRootedPBT`, `Papers.«arxiv-2510.11735».IsPerfectBinaryTree`,
  `Papers.«arxiv-2510.11735».card_vertices_of_isPerfectBinaryTree`,
  `Papers.«arxiv-2510.11735».canonicalPBT`,
  `Papers.«arxiv-2510.11735».canonicalPBT_isPerfectBinaryTree`: recursive Perfect Binary Trees
  $\mathcal{P}_h$ (`def:PBT`).
- `Papers.«arxiv-2510.11735».pbtVertexInOrder`, `Papers.«arxiv-2510.11735».pbtVertexInOrder_depths`,
  `Papers.«arxiv-2510.11735».exists_graphIso_perfectBinaryTree_of_isRootedPBT`: bridges to
  `SimpleGraph.PerfectBinaryTreeVertex` and `SimpleGraph.perfectBinaryTree`.
- `Papers.«arxiv-2510.11735».pbtHalfList`, `Papers.«arxiv-2510.11735».pbtList`,
  `Papers.«arxiv-2510.11735».pbtSeq`, `Papers.«arxiv-2510.11735».pbtSeq_surjective`,
  `Papers.«arxiv-2510.11735».IsEvenControlSeq`, `Papers.«arxiv-2510.11735».pbtSeq_isEvenControlSeq`:
  fractal control sequence (`fractal_sequence`, `fig:PBT_steps`) and even multiplicity.
- `Papers.«arxiv-2510.11735».chiSeq_sum_mod_two_eq_zero`,
  `Papers.«arxiv-2510.11735».prod_uTail_block_mem_specialUnitaryGroup`,
  `Papers.«arxiv-2510.11735».uTail_succ_eq_blockDiagSU2`: $\mathbf{SU}(2)$-block-diagonal form
  of $U_{\mathrm{tail}}$ (`eq:U_tail_block_diagonal`).

## Source correspondence

- `def:PBT` (`parts/Chapter5.tex:168-177`): `IsRootedPBT`, `IsPerfectBinaryTree`,
  `card_vertices_of_isPerfectBinaryTree`, `canonicalPBT`, `canonicalPBT_isPerfectBinaryTree`,
  `exists_graphIso_perfectBinaryTree_of_isRootedPBT`.
- `fig:PBT_steps` and `fractal_sequence` (`parts/Chapter5.tex:185-490`): `pbtVertexInOrder`,
  `pbtVertexInOrder_length`, `pbtVertexInOrder_nodup`, `pbtVertexInOrder_depths`, `pbtHalfList`,
  `pbtList`, `pbtList_one_eq`–`pbtList_four_eq`, `pbtSeq`, `ofFn_pbtSeq`, `pbtSeq_surjective`,
  `IsEvenControlSeq`, `isEvenControlSeq_of_isDiag_uTail`, `pbtSeq_isEvenControlSeq`.
- `eq:sumprodprod`–`eq:U_tail_block_diagonal` (`parts/Chapter5.tex:496-539`):
  `chiSeq_sum_mod_two_eq_zero`, `prod_uTail_block_mem_specialUnitaryGroup`,
  `uTail_succ_eq_blockDiagSU2`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_11735

open Matrix Complex
open scoped BigOperators

/-! ### Recursive Perfect Binary Trees $\mathcal{P}_h$ (`def:PBT`) -/

/-- Recursive predicate characterizing a rooted Perfect Binary Tree $T = (V, E)$ of height
$h \ge 1$ with root $r \in V$ (`def:PBT`). -/
def IsRootedPBT {α : Type*} [DecidableEq α] : ℕ → Finset α → Finset (α × α) → α → Prop
  | 0, _, _, _ => False
  | 1, V, E, r => V = {r} ∧ E = ∅
  | h + 2, V, E, r =>
    ∃ V_L E_L r_L V_R E_R r_R,
      IsRootedPBT (h + 1) V_L E_L r_L ∧ IsRootedPBT (h + 1) V_R E_R r_R ∧
      Disjoint V_L V_R ∧ r ∉ V_L ∧ r ∉ V_R ∧
      V = V_L ∪ {r} ∪ V_R ∧ E = E_L ∪ {(r, r_L), (r, r_R)} ∪ E_R

@[simp] theorem isRootedPBT_zero {α : Type*} [DecidableEq α] (V : Finset α)
    (E : Finset (α × α)) (r : α) : IsRootedPBT 0 V E r ↔ False := Iff.rfl

@[simp] theorem isRootedPBT_one {α : Type*} [DecidableEq α] (V : Finset α)
    (E : Finset (α × α)) (r : α) : IsRootedPBT 1 V E r ↔ V = {r} ∧ E = ∅ := Iff.rfl

@[simp] theorem isRootedPBT_add_two {α : Type*} [DecidableEq α] (h : ℕ) (V : Finset α)
    (E : Finset (α × α)) (r : α) :
    IsRootedPBT (h + 2) V E r ↔
      ∃ V_L E_L r_L V_R E_R r_R,
        IsRootedPBT (h + 1) V_L E_L r_L ∧ IsRootedPBT (h + 1) V_R E_R r_R ∧
        Disjoint V_L V_R ∧ r ∉ V_L ∧ r ∉ V_R ∧
        V = V_L ∪ {r} ∪ V_R ∧ E = E_L ∪ {(r, r_L), (r, r_R)} ∪ E_R := Iff.rfl

/-- A pair $T = (V, E)$ belongs to the set $\mathcal{P}_h$ of Perfect Binary Trees of height $h$ if
it admits a root $r$ satisfying `IsRootedPBT h T.1 T.2 r` (`def:PBT`). -/
def IsPerfectBinaryTree {α : Type*} [DecidableEq α] (h : ℕ)
    (T : Finset α × Finset (α × α)) : Prop :=
  ∃ r : α, IsRootedPBT h T.1 T.2 r

theorem isPerfectBinaryTree_iff {α : Type*} [DecidableEq α] (h : ℕ)
    (T : Finset α × Finset (α × α)) :
    IsPerfectBinaryTree h T ↔ ∃ r : α, IsRootedPBT h T.1 T.2 r := Iff.rfl

@[simp] theorem isPerfectBinaryTree_zero {α : Type*} [DecidableEq α]
    (T : Finset α × Finset (α × α)) : ¬ IsPerfectBinaryTree 0 T := by rintro ⟨_, ⟨⟩⟩

private theorem card_vertices_of_isRootedPBT {α : Type*} [DecidableEq α] :
    ∀ {h : ℕ} {V : Finset α} {E : Finset (α × α)} {r : α},
      IsRootedPBT h V E r → V.card = 2 ^ h - 1
  | 0, _, _, _, hT => False.elim hT
  | 1, _, _, _, ⟨rfl, _⟩ => by simp
  | h + 2, _, _, r, ⟨V_L, _, _, V_R, _, _, hL, hR, hdisj, hrL, hrR, rfl, _⟩ => by
    have hcL := card_vertices_of_isRootedPBT hL
    have hcR := card_vertices_of_isRootedPBT hR
    have hdisj1 : Disjoint V_L {r} := Finset.disjoint_singleton_right.mpr hrL
    have hdisj2 : Disjoint (V_L ∪ {r}) V_R :=
      Finset.disjoint_union_left.mpr ⟨hdisj, Finset.disjoint_singleton_left.mpr hrR⟩
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      Finset.card_singleton, hcL, hcR]
    have hpow : 1 ≤ 2 ^ (h + 1) := Nat.one_le_two_pow
    rw [pow_succ _ (h + 1)]; omega

/-- Every Perfect Binary Tree of height $h \ge 1$ has exactly $2^h - 1$ vertices (`def:PBT`). -/
theorem card_vertices_of_isPerfectBinaryTree {α : Type*} [DecidableEq α] {h : ℕ}
    {T : Finset α × Finset (α × α)} (hh : 1 ≤ h) (hT : IsPerfectBinaryTree h T) :
    T.1.card = 2 ^ h - 1 := by
  rcases h with _ | _
  · omega
  · obtain ⟨r, hr⟩ := hT; exact card_vertices_of_isRootedPBT hr

private def shiftTree (d : ℕ) (T : Finset ℕ × Finset (ℕ × ℕ)) : Finset ℕ × Finset (ℕ × ℕ) :=
  (T.1.map ⟨(· + d), add_left_injective d⟩,
   T.2.map ⟨fun e ↦ (e.1 + d, e.2 + d), fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
     simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)⟩)

private theorem isRootedPBT_shiftTree (d : ℕ) :
    ∀ {h : ℕ} {V : Finset ℕ} {E : Finset (ℕ × ℕ)} {r : ℕ},
      IsRootedPBT h V E r →
        IsRootedPBT h (shiftTree d (V, E)).1 (shiftTree d (V, E)).2 (r + d)
  | 0, _, _, _, hT => False.elim hT
  | 1, _, _, _, ⟨rfl, rfl⟩ => by simp [shiftTree]
  | h + 2, _, _, r, ⟨V_L, E_L, r_L, V_R, E_R, r_R, hL, hR, hdisj, hrL, hrR, rfl, rfl⟩ => by
    refine ⟨(shiftTree d (V_L, E_L)).1, (shiftTree d (V_L, E_L)).2, r_L + d,
      (shiftTree d (V_R, E_R)).1, (shiftTree d (V_R, E_R)).2, r_R + d,
      isRootedPBT_shiftTree d hL, isRootedPBT_shiftTree d hR, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [shiftTree, Finset.disjoint_map]; exact hdisj
    · simp [shiftTree, hrL]
    · simp [shiftTree, hrR]
    · simp only [shiftTree, Finset.map_union, Finset.map_singleton, Function.Embedding.coeFn_mk]
    · simp only [shiftTree, Finset.map_union, Finset.map_insert, Finset.map_singleton]; rfl

/-- Canonical Perfect Binary Tree of height $h$ on natural-number vertices $\{0, \dots, 2^h - 2\}$
with root $0$ for $h \ge 1$. -/
def canonicalPBT : ℕ → Finset ℕ × Finset (ℕ × ℕ)
  | 0 => (∅, ∅)
  | 1 => ({0}, ∅)
  | h + 2 =>
    let T := canonicalPBT (h + 1)
    ((shiftTree 1 T).1 ∪ {0} ∪ (shiftTree (2 ^ (h + 1)) T).1,
      (shiftTree 1 T).2 ∪ {(0, 1), (0, 2 ^ (h + 1))} ∪ (shiftTree (2 ^ (h + 1)) T).2)

private theorem canonicalPBT_mem_lt :
    ∀ (h x : ℕ), x ∈ (canonicalPBT h).1 → x < 2 ^ h - 1
  | 0, _, hx => by simp [canonicalPBT] at hx
  | 1, x, hx => by simp [canonicalPBT] at hx; omega
  | h + 2, x, hx => by
    simp only [canonicalPBT, shiftTree, Finset.mem_union, Finset.mem_map,
      Function.Embedding.coeFn_mk, Finset.mem_singleton] at hx
    have hpow : 1 ≤ 2 ^ (h + 1) := Nat.one_le_two_pow
    rw [pow_succ]
    rcases hx with (⟨y, hy, rfl⟩ | rfl) | ⟨y, hy, rfl⟩
    · have := canonicalPBT_mem_lt (h + 1) y hy; omega
    · omega
    · have := canonicalPBT_mem_lt (h + 1) y hy; omega

private theorem canonicalPBT_isRootedPBT :
    ∀ h : ℕ, IsRootedPBT (h + 1) (canonicalPBT (h + 1)).1 (canonicalPBT (h + 1)).2 0
  | 0 => by simp [canonicalPBT]
  | h + 1 => by
    refine ⟨(shiftTree 1 (canonicalPBT (h + 1))).1, (shiftTree 1 (canonicalPBT (h + 1))).2, 1,
      (shiftTree (2 ^ (h + 1)) (canonicalPBT (h + 1))).1,
      (shiftTree (2 ^ (h + 1)) (canonicalPBT (h + 1))).2, 2 ^ (h + 1),
      by simpa using isRootedPBT_shiftTree 1 (canonicalPBT_isRootedPBT h),
      by simpa using isRootedPBT_shiftTree (2 ^ (h + 1)) (canonicalPBT_isRootedPBT h),
      ?_, ?_, ?_, rfl, rfl⟩
    · rw [Finset.disjoint_left]
      intro x hxL hxR
      simp only [shiftTree, Finset.mem_map, Function.Embedding.coeFn_mk] at hxL hxR
      rcases hxL with ⟨y₁, hy₁, rfl⟩; rcases hxR with ⟨y₂, _, heq⟩
      have hlt := canonicalPBT_mem_lt (h + 1) y₁ hy₁; omega
    · simp [shiftTree]
    · have hpow : 1 ≤ 2 ^ (h + 1) := Nat.one_le_two_pow
      simp only [shiftTree, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
      intro y _; omega

/-- For every $h \ge 1$, `canonicalPBT h` is a Perfect Binary Tree of height $h$ (`def:PBT`). -/
theorem canonicalPBT_isPerfectBinaryTree {h : ℕ} (hh : 1 ≤ h) :
    IsPerfectBinaryTree h (canonicalPBT h) := by
  rcases h with _ | h'
  · omega
  · exact ⟨0, canonicalPBT_isRootedPBT h'⟩

private theorem root_mem_of_isRootedPBT {α : Type*} [DecidableEq α] :
    ∀ {h : ℕ} {V : Finset α} {E : Finset (α × α)} {r : α}, IsRootedPBT h V E r → r ∈ V
  | 0, _, _, _, hT => False.elim hT
  | 1, _, _, r, ⟨rfl, _⟩ => Finset.mem_singleton_self r
  | _ + 2, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ => by simp

private theorem mem_treeEdges_iff {α : Type*} [DecidableEq α]
    (E_L E_R : Finset (α × α)) (r r_L r_R a b : α) :
    (a, b) ∈ E_L ∪ {(r, r_L), (r, r_R)} ∪ E_R ↔
      (a, b) ∈ E_L ∨ (a = r ∧ b = r_L) ∨ (a = r ∧ b = r_R) ∨ (a, b) ∈ E_R := by
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; tauto

private theorem mem_treeEdges_symm_iff {α : Type*} [DecidableEq α]
    (E_L E_R : Finset (α × α)) (r r_L r_R a b : α) :
    ((a, b) ∈ E_L ∪ {(r, r_L), (r, r_R)} ∪ E_R ∨
      (b, a) ∈ E_L ∪ {(r, r_L), (r, r_R)} ∪ E_R) ↔
      ((a, b) ∈ E_L ∨ (b, a) ∈ E_L) ∨ ((a = r ∧ b = r_L) ∨ (b = r ∧ a = r_L)) ∨
      ((a = r ∧ b = r_R) ∨ (b = r ∧ a = r_R)) ∨ ((a, b) ∈ E_R ∨ (b, a) ∈ E_R) := by
  rw [mem_treeEdges_iff, mem_treeEdges_iff]; tauto

private theorem mem_treeEdges_comm {α : Type*} [DecidableEq α]
    (E_L E_R : Finset (α × α)) (r r_L r_R a b : α) :
    ((a, b) ∈ E_L ∪ {(r, r_L), (r, r_R)} ∪ E_R ∨
      (b, a) ∈ E_L ∪ {(r, r_L), (r, r_R)} ∪ E_R) ↔
      ((a, b) ∈ E_R ∪ {(r, r_R), (r, r_L)} ∪ E_L ∨
      (b, a) ∈ E_R ∪ {(r, r_R), (r, r_L)} ∪ E_L) := by
  rw [mem_treeEdges_symm_iff, mem_treeEdges_symm_iff]; tauto

private theorem mem_vertices_of_mem_edges_of_isRootedPBT {α : Type*} [DecidableEq α] :
    ∀ {h : ℕ} {V : Finset α} {E : Finset (α × α)} {r : α},
      IsRootedPBT h V E r → ∀ (u v : α), (u, v) ∈ E → u ∈ V ∧ v ∈ V
  | 0, _, _, _, hT, _, _, _ => False.elim hT
  | 1, _, _, _, ⟨_, rfl⟩, _, _, huv => by simp at huv
  | _ + 2, _, _, _, ⟨_, _, _, _, _, _, hL, hR, _, _, _, rfl, rfl⟩, u, v, huv => by
    rw [mem_treeEdges_iff] at huv
    rcases huv with huvL | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | huvR
    · obtain ⟨hu, hv⟩ := mem_vertices_of_mem_edges_of_isRootedPBT hL u v huvL
      exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hu),
        Finset.mem_union_left _ (Finset.mem_union_left _ hv)⟩
    · exact ⟨by simp, Finset.mem_union_left _ (Finset.mem_union_left _
        (root_mem_of_isRootedPBT hL))⟩
    · exact ⟨by simp, Finset.mem_union_right _ (root_mem_of_isRootedPBT hR)⟩
    · obtain ⟨hu, hv⟩ := mem_vertices_of_mem_edges_of_isRootedPBT hR u v huvR
      exact ⟨Finset.mem_union_right _ hu, Finset.mem_union_right _ hv⟩

private theorem mem_edge_fst {α : Type*} [DecidableEq α] {h : ℕ}
    {V : Finset α} {E : Finset (α × α)} {r a b : α}
    (hT : IsRootedPBT (h + 1) V E r) (hab : (a, b) ∈ E) : a ∈ V :=
  (mem_vertices_of_mem_edges_of_isRootedPBT hT a b hab).1

private theorem mem_edge_snd {α : Type*} [DecidableEq α] {h : ℕ}
    {V : Finset α} {E : Finset (α × α)} {r a b : α}
    (hT : IsRootedPBT (h + 1) V E r) (hab : (a, b) ∈ E) : b ∈ V :=
  (mem_vertices_of_mem_edges_of_isRootedPBT hT a b hab).2

private theorem not_mem_treeEdges_self {α : Type*} [DecidableEq α] {h : ℕ}
    {V_L V_R : Finset α} {E_L E_R : Finset (α × α)} {r r_L r_R : α}
    (hL : IsRootedPBT (h + 1) V_L E_L r_L) (hR : IsRootedPBT (h + 1) V_R E_R r_R)
    (hrL : r ∉ V_L) (hrR : r ∉ V_R) :
    ¬ ((r, r) ∈ E_L ∪ {(r, r_L), (r, r_R)} ∪ E_R ∨
      (r, r) ∈ E_L ∪ {(r, r_L), (r, r_R)} ∪ E_R) := by
  rw [or_self, mem_treeEdges_iff]
  rintro (h1 | ⟨_, rfl⟩ | ⟨_, rfl⟩ | h2)
  exacts [hrL (mem_edge_fst hL h1), hrL (root_mem_of_isRootedPBT hL),
    hrR (root_mem_of_isRootedPBT hR), hrR (mem_edge_fst hR h2)]

private theorem mem_treeEdges_root_left_iff {α : Type*} [DecidableEq α] {h : ℕ}
    {V_L V_R : Finset α} {E_L E_R : Finset (α × α)} {r r_L r_R b : α}
    (hL : IsRootedPBT (h + 1) V_L E_L r_L) (hR : IsRootedPBT (h + 1) V_R E_R r_R)
    (hdisj : Disjoint V_L V_R) (hrL : r ∉ V_L) (hrR : r ∉ V_R) (hb : b ∈ V_L) :
    ((r, b) ∈ E_L ∪ {(r, r_L), (r, r_R)} ∪ E_R ∨
      (b, r) ∈ E_L ∪ {(r, r_L), (r, r_R)} ∪ E_R) ↔ b = r_L := by
  rw [mem_treeEdges_symm_iff]
  refine ⟨?_, fun h1 ↦ Or.inr (Or.inl (Or.inl ⟨rfl, h1⟩))⟩
  rintro ((h1 | h1) | (⟨_, rfl⟩ | ⟨h1, _⟩) | (⟨_, rfl⟩ | ⟨h1, _⟩) | (h2 | h2))
  exacts [absurd (mem_edge_fst hL h1) hrL, absurd (mem_edge_snd hL h1) hrL, rfl,
    absurd (h1 ▸ hb) hrL, absurd (root_mem_of_isRootedPBT hR) (Finset.disjoint_left.mp hdisj hb),
    absurd (h1 ▸ hb) hrL, absurd (mem_edge_fst hR h2) hrR, absurd (mem_edge_snd hR h2) hrR]

private theorem mem_treeEdges_left_iff {α : Type*} [DecidableEq α] {h : ℕ}
    {V_L V_R : Finset α} {E_L E_R : Finset (α × α)} {r r_L r_R a b : α}
    (hR : IsRootedPBT (h + 1) V_R E_R r_R) (hdisj : Disjoint V_L V_R) (hrL : r ∉ V_L)
    (ha : a ∈ V_L) (hb : b ∈ V_L) :
    ((a, b) ∈ E_L ∪ {(r, r_L), (r, r_R)} ∪ E_R ∨
      (b, a) ∈ E_L ∪ {(r, r_L), (r, r_R)} ∪ E_R) ↔ ((a, b) ∈ E_L ∨ (b, a) ∈ E_L) := by
  rw [mem_treeEdges_symm_iff]
  refine ⟨?_, Or.inl⟩
  rintro (h1 | (⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩) | (h2 | h2))
  exacts [h1, absurd (h1 ▸ ha) hrL, absurd (h1 ▸ hb) hrL, absurd (h1 ▸ ha) hrL,
    absurd (h1 ▸ hb) hrL, absurd (mem_edge_fst hR h2) (Finset.disjoint_left.mp hdisj ha),
    absurd (mem_edge_fst hR h2) (Finset.disjoint_left.mp hdisj hb)]

private theorem not_mem_treeEdges_left_right {α : Type*} [DecidableEq α] {h : ℕ}
    {V_L V_R : Finset α} {E_L E_R : Finset (α × α)} {r r_L r_R a b : α}
    (hL : IsRootedPBT (h + 1) V_L E_L r_L) (hR : IsRootedPBT (h + 1) V_R E_R r_R)
    (hdisj : Disjoint V_L V_R) (hrL : r ∉ V_L) (hrR : r ∉ V_R) (ha : a ∈ V_L) (hb : b ∈ V_R) :
    ¬ ((a, b) ∈ E_L ∪ {(r, r_L), (r, r_R)} ∪ E_R ∨
      (b, a) ∈ E_L ∪ {(r, r_L), (r, r_R)} ∪ E_R) := by
  rw [mem_treeEdges_symm_iff]
  rintro ((h1 | h1) | (⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩) | (h2 | h2))
  exacts [absurd (mem_edge_snd hL h1) (Finset.disjoint_right.mp hdisj hb),
    absurd (mem_edge_fst hL h1) (Finset.disjoint_right.mp hdisj hb),
    absurd (h1 ▸ ha) hrL, absurd (h1 ▸ hb) hrR, absurd (h1 ▸ ha) hrL, absurd (h1 ▸ hb) hrR,
    absurd (mem_edge_fst hR h2) (Finset.disjoint_left.mp hdisj ha),
    absurd (mem_edge_snd hR h2) (Finset.disjoint_left.mp hdisj ha)]

/-- Every rooted Perfect Binary Tree of height $h + 1$ (`IsRootedPBT (h + 1) V E r`) is
canonically isomorphic as a graph to `SimpleGraph.perfectBinaryTree h` from
`PaperLib.Combinatorics.VertexSpan.PerfectBinaryTree`, sending `.root` to `r` (`def:PBT`). -/
theorem exists_graphIso_perfectBinaryTree_of_isRootedPBT (h : ℕ) {α : Type*} [DecidableEq α]
    {V : Finset α} {E : Finset (α × α)} {r : α} (hT : IsRootedPBT (h + 1) V E r) :
    ∃ e : SimpleGraph.PerfectBinaryTreeVertex h ≃ V,
      e .root = r ∧
      ∀ u v : SimpleGraph.PerfectBinaryTreeVertex h,
        (SimpleGraph.perfectBinaryTree h).Adj u v ↔
          ((e u : α), (e v : α)) ∈ E ∨ ((e v : α), (e u : α)) ∈ E := by
  induction h generalizing V E r with
  | zero =>
    rw [isRootedPBT_one] at hT; rcases hT with ⟨rfl, rfl⟩
    refine ⟨⟨fun _ ↦ ⟨r, Finset.mem_singleton_self r⟩, fun _ ↦ .root,
      fun u ↦ by cases u; rfl,
      fun x ↦ Subtype.ext (Finset.mem_singleton.mp x.2).symm⟩, rfl, fun u v ↦ ?_⟩
    cases u; cases v; simp
  | succ h ih =>
    rw [isRootedPBT_add_two] at hT
    rcases hT with ⟨V_L, E_L, r_L, V_R, E_R, r_R, hL, hR, hdisj, hrL, hrR, rfl, rfl⟩
    obtain ⟨eL, heL_root, heL_adj⟩ := ih hL
    obtain ⟨eR, heR_root, heR_adj⟩ := ih hR
    let toFun : SimpleGraph.PerfectBinaryTreeVertex (h + 1) → ↥(V_L ∪ {r} ∪ V_R)
      | .root => ⟨r, by simp⟩
      | .left u => ⟨eL u, Finset.mem_union_left _ (Finset.mem_union_left _ (eL u).2)⟩
      | .right u => ⟨eR u, Finset.mem_union_right _ (eR u).2⟩
    let invFun : ↥(V_L ∪ {r} ∪ V_R) → SimpleGraph.PerfectBinaryTreeVertex (h + 1)
      | ⟨x, _⟩ =>
        if hxL : x ∈ V_L then .left (eL.symm ⟨x, hxL⟩)
        else if hxR : x ∈ V_R then .right (eR.symm ⟨x, hxR⟩)
        else .root
    have hleft : Function.LeftInverse invFun toFun := by
      rintro (_ | u | u)
      · simp [toFun, invFun, hrL, hrR]
      · simp [toFun, invFun, (eL u).2]
      · simp [toFun, invFun, Finset.disjoint_right.mp hdisj (eR u).2, (eR u).2]
    have hright : Function.RightInverse invFun toFun := by
      rintro ⟨x, hx⟩
      by_cases hxL : x ∈ V_L
      · simp [invFun, toFun, hxL]
      · by_cases hxR : x ∈ V_R
        · simp [invFun, toFun, hxL, hxR]
        · have hxr : x = r := by
            simp only [Finset.mem_union, Finset.mem_singleton] at hx
            rcases hx with (h1 | rfl) | h2
            exacts [absurd h1 hxL, rfl, absurd h2 hxR]
          subst hxr; simp [invFun, toFun, hrL, hrR]
    let e : SimpleGraph.PerfectBinaryTreeVertex (h + 1) ≃ ↥(V_L ∪ {r} ∪ V_R) :=
      ⟨toFun, invFun, hleft, hright⟩
    have he_root : (e .root : α) = r := rfl
    have he_left : ∀ u, (e (.left u) : α) = eL u := fun _ ↦ rfl
    have he_right : ∀ u, (e (.right u) : α) = eR u := fun _ ↦ rfl
    refine ⟨e, he_root, fun u v ↦ ?_⟩
    cases u <;> cases v <;> simp only [he_root, he_left, he_right]
    · exact iff_of_false (SimpleGraph.irrefl _) (not_mem_treeEdges_self hL hR hrL hrR)
    · simp only [SimpleGraph.perfectBinaryTree_adj_root_iff,
        SimpleGraph.PerfectBinaryTreeVertex.left.injEq, reduceCtorEq, or_false]
      rw [mem_treeEdges_root_left_iff hL hR hdisj hrL hrR (eL _).2,
        ← heL_root, Subtype.coe_inj, eL.apply_eq_iff_eq]
    · simp only [SimpleGraph.perfectBinaryTree_adj_root_iff,
        SimpleGraph.PerfectBinaryTreeVertex.right.injEq, reduceCtorEq, false_or]
      rw [mem_treeEdges_comm, mem_treeEdges_root_left_iff hR hL hdisj.symm hrR hrL (eR _).2,
        ← heR_root, Subtype.coe_inj, eR.apply_eq_iff_eq]
    · simp only [SimpleGraph.perfectBinaryTree_adj_left_root]
      rw [or_comm, mem_treeEdges_root_left_iff hL hR hdisj hrL hrR (eL _).2,
        ← heL_root, Subtype.coe_inj, eL.apply_eq_iff_eq]
    · simp only [SimpleGraph.perfectBinaryTree_adj_left_left]
      rw [mem_treeEdges_left_iff hR hdisj hrL (eL _).2 (eL _).2, heL_adj]
    · exact iff_of_false (SimpleGraph.not_perfectBinaryTree_adj_left_right _ _)
        (not_mem_treeEdges_left_right hL hR hdisj hrL hrR (eL _).2 (eR _).2)
    · simp only [SimpleGraph.perfectBinaryTree_adj_right_root]
      rw [or_comm, mem_treeEdges_comm,
        mem_treeEdges_root_left_iff hR hL hdisj.symm hrR hrL (eR _).2,
        ← heR_root, Subtype.coe_inj, eR.apply_eq_iff_eq]
    · exact iff_of_false (SimpleGraph.not_perfectBinaryTree_adj_right_left _ _)
        (fun h1 ↦ not_mem_treeEdges_left_right hL hR hdisj hrL hrR (eL _).2 (eR _).2 h1.symm)
    · simp only [SimpleGraph.perfectBinaryTree_adj_right_right]
      rw [mem_treeEdges_comm, mem_treeEdges_left_iff hL hdisj.symm hrR (eR _).2 (eR _).2, heR_adj]

/-! ### Fractal Perfect Binary Tree sequence (`fractal_sequence`, `fig:PBT_steps`) -/

/-- Recursive sequence $a_{\cdot, m+1}$ of $2^m - 1$ Perfect Binary Tree level indices in `Fin m`
(`fractal_sequence`, 0-based). -/
def pbtHalfList : (m : ℕ) → List (Fin m)
  | 0 => []
  | 1 => [0]
  | m + 2 => (pbtHalfList (m + 1)).map Fin.succ ++ [0] ++ (pbtHalfList (m + 1)).map Fin.succ

@[simp] theorem pbtHalfList_zero : pbtHalfList 0 = [] := by rfl
@[simp] theorem pbtHalfList_one : pbtHalfList 1 = [0] := by rfl
@[simp] theorem pbtHalfList_add_two (m : ℕ) :
    pbtHalfList (m + 2) =
      (pbtHalfList (m + 1)).map Fin.succ ++ [0] ++ (pbtHalfList (m + 1)).map Fin.succ := by rfl

/-- Full binary-tree control list $A_{\cdot, m+1} = a_{\cdot, m+1} \circ \{0\}$ of length $2^m$ in
`Fin m` (`fractal_sequence`, 0-based). -/
def pbtList (m : ℕ) (hm : 1 ≤ m) : List (Fin m) := pbtHalfList m ++ [⟨0, hm⟩]

theorem pbtList_def (m : ℕ) (hm : 1 ≤ m) : pbtList m hm = pbtHalfList m ++ [⟨0, hm⟩] := by rfl

@[simp] theorem pbtHalfList_length : ∀ m : ℕ, (pbtHalfList m).length = 2 ^ m - 1
  | 0 => by rfl
  | 1 => by rfl
  | m + 2 => by
    simp only [pbtHalfList_add_two, List.length_append, List.length_map,
      pbtHalfList_length (m + 1), List.length_singleton]
    have hpow : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
    rw [pow_succ _ (m + 1)]; omega

@[simp] theorem pbtList_length {m : ℕ} (hm : 1 ≤ m) : (pbtList m hm).length = 2 ^ m := by
  rw [pbtList_def, List.length_append, pbtHalfList_length, List.length_singleton]
  have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega

/-- Left-to-right in-order traversal of `SimpleGraph.PerfectBinaryTreeVertex h` (`fig:PBT_steps`).
-/
def pbtVertexInOrder : (h : ℕ) → List (SimpleGraph.PerfectBinaryTreeVertex h)
  | 0 => [.root]
  | h + 1 => (pbtVertexInOrder h).map .left ++ [.root] ++ (pbtVertexInOrder h).map .right

@[simp] theorem pbtVertexInOrder_zero : pbtVertexInOrder 0 = [.root] := by rfl
@[simp] theorem pbtVertexInOrder_succ (h : ℕ) :
    pbtVertexInOrder (h + 1) =
      (pbtVertexInOrder h).map .left ++ [.root] ++ (pbtVertexInOrder h).map .right := by rfl

@[simp] theorem pbtVertexInOrder_length (h : ℕ) :
    (pbtVertexInOrder h).length = 2 ^ (h + 1) - 1 := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [pbtVertexInOrder_succ, List.length_append, List.length_map, ih,
      List.length_singleton]
    have hpow : 1 ≤ 2 ^ (h + 1) := Nat.one_le_two_pow
    rw [pow_succ]; omega

/-- The in-order traversal `pbtVertexInOrder h` visits each vertex of
`SimpleGraph.perfectBinaryTree h` at most once. -/
theorem pbtVertexInOrder_nodup (h : ℕ) : (pbtVertexInOrder h).Nodup := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pbtVertexInOrder_succ, List.nodup_append, List.nodup_append]
    refine ⟨⟨ih.map (fun _ _ ↦ SimpleGraph.PerfectBinaryTreeVertex.left.inj),
      List.nodup_singleton _, fun x hxL y hyR hEq ↦ ?_⟩,
      ih.map (fun _ _ ↦ SimpleGraph.PerfectBinaryTreeVertex.right.inj),
      fun x hx1 y hy2 hEq ↦ ?_⟩
    · simp only [List.mem_map, List.mem_singleton] at hxL hyR
      rcases hxL with ⟨u, _, rfl⟩; subst hyR; cases hEq
    · simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx1 hy2
      rcases hy2 with ⟨v, _, rfl⟩
      rcases hx1 with ⟨u, _, rfl⟩ | rfl <;> cases hEq

/-- Projecting `pbtVertexInOrder h` by vertex depth recovers the recursive level sequence
`pbtHalfList (h + 1)` (`fig:PBT_steps`). -/
theorem pbtVertexInOrder_depths (h : ℕ) :
    (pbtVertexInOrder h).map
      (fun v ↦ (⟨v.depth, Nat.lt_succ_of_le v.depth_le⟩ : Fin (h + 1))) =
      pbtHalfList (h + 1) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [pbtVertexInOrder_succ, List.map_append, List.map_map, List.map_singleton,
      pbtHalfList_add_two]
    congr 1
    · congr 1; rw [← ih, List.map_map]; rfl
    · rw [← ih, List.map_map]; rfl

/-- Concrete evaluation of `pbtList 1` for $n = 2$ qubits (`fig:PBT_steps`, step 1: $[0, 0]$). -/
theorem pbtList_one_eq : pbtList 1 (by decide) = [0, 0] := by simp [pbtList_def]

/-- Concrete evaluation of `pbtList 2` for $n = 3$ qubits (`fig:PBT_steps`, step 2). -/
theorem pbtList_two_eq : pbtList 2 (by decide) = [1, 0, 1, 0] := by simp [pbtList_def]

/-- Concrete evaluation of `pbtList 3` for $n = 4$ qubits (`fig:PBT_steps`, step 3). -/
theorem pbtList_three_eq : pbtList 3 (by decide) = [2, 1, 2, 0, 2, 1, 2, 0] := by
  simp [pbtList_def]

/-- Concrete evaluation of `pbtList 4` for $n = 5$ qubits (`fig:PBT_steps`, step 4). -/
theorem pbtList_four_eq :
    pbtList 4 (by decide) = [3, 2, 3, 1, 3, 2, 3, 0, 3, 2, 3, 1, 3, 2, 3, 0] := by
  simp [pbtList_def]

/-- The root level `0` occurs exactly once in `pbtHalfList m` for every $m \ge 1$. -/
theorem pbtHalfList_count_zero : ∀ {m : ℕ} (hm : 1 ≤ m), (pbtHalfList m).count ⟨0, hm⟩ = 1
  | 0, hm => by omega
  | 1, _ => by change ([0] : List (Fin 1)).count 0 = 1; decide
  | m + 2, _ => by
    change (pbtHalfList (m + 2)).count 0 = 1
    rw [pbtHalfList_add_two, List.count_append, List.count_append]
    have h0 : ((pbtHalfList (m + 1)).map Fin.succ).count (0 : Fin (m + 2)) = 0 := by
      rw [List.count_eq_zero]; simp
    rw [h0]; simp

private theorem list_count_map_succ {m : ℕ} (L : List (Fin m)) (k : Fin m) :
    (L.map Fin.succ).count k.succ = L.count k := by
  induction L with
  | nil => rfl
  | cons x xs ih => by_cases hx : x = k <;> simp [hx, ih]

/-- Every non-root level `k.succ` occurs in `pbtHalfList (m + 1)` twice as often as `k` occurs in
`pbtHalfList m`. -/
theorem pbtHalfList_count_succ : ∀ {m : ℕ} (k : Fin m),
    (pbtHalfList (m + 1)).count k.succ = 2 * (pbtHalfList m).count k
  | 0, k => k.elim0
  | m + 1, k => by
    rw [pbtHalfList_add_two, List.count_append, List.count_append, list_count_map_succ]
    have h0 : ([0] : List (Fin (m + 2))).count k.succ = 0 := by
      rw [List.count_eq_zero]; simp [Fin.succ_ne_zero]
    rw [h0]; omega

/-- Exact multiplicity formula: level `q : Fin m` appears $2^q$ times in `pbtHalfList m`. -/
theorem pbtHalfList_count : ∀ {m : ℕ} (q : Fin m), (pbtHalfList m).count q = 2 ^ q.1
  | 0, q => q.elim0
  | m + 1, q => by
    refine Fin.cases ?_ ?_ q
    · simpa using pbtHalfList_count_zero (Nat.succ_le_succ (Nat.zero_le m))
    · intro k; rw [pbtHalfList_count_succ, pbtHalfList_count k, Fin.val_succ, pow_succ']

/-- Fractal Perfect Binary Tree control sequence $A_n : \mathrm{Fin}(2^{n-1}) \to \mathrm{Fin}(n-1)$
for $n \ge 2$ (`fractal_sequence`). -/
def pbtSeq (n : ℕ) (hn : 2 ≤ n) : ControlSeq n :=
  fun i ↦ (pbtList (n - 1) (by omega)).get (i.cast (pbtList_length (by omega)).symm)

theorem pbtSeq_def (n : ℕ) (hn : 2 ≤ n) :
    pbtSeq n hn =
      fun i ↦ (pbtList (n - 1) (by omega)).get (i.cast (pbtList_length (by omega)).symm) := by rfl

@[simp] theorem pbtSeq_apply (n : ℕ) (hn : 2 ≤ n) (i : Fin (2 ^ (n - 1))) :
    pbtSeq n hn i =
      (pbtList (n - 1) (by omega))[i.1]'(by rw [pbtList_length]; exact i.isLt) := by rfl

/-- Converting `pbtSeq n hn` back to a list via `List.ofFn` recovers `pbtList (n - 1)`. -/
theorem ofFn_pbtSeq (n : ℕ) (hn : 2 ≤ n) :
    List.ofFn (pbtSeq n hn) = pbtList (n - 1) (by omega) := by
  refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ ?_; simp

/-- Every control wire $q \in \{1, \dots, n - 1\}$ occurs at least once in `pbtSeq n hn`
(`parts/Chapter5.tex:498`). -/
theorem pbtSeq_surjective (n : ℕ) (hn : 2 ≤ n) : Function.Surjective (pbtSeq n hn) := by
  intro q
  have hcnt : 0 < (pbtList (n - 1) (by omega)).count q := by
    rw [pbtList_def, List.count_append, pbtHalfList_count q]
    have : 1 ≤ 2 ^ q.1 := Nat.one_le_two_pow; omega
  exact List.mem_ofFn.mp (by rw [ofFn_pbtSeq]; exact List.count_pos_iff.mp hcnt)

/-! ### Even-multiplicity condition and $\mathbf{SU}(2)$ block reduction
(`eq:U_tail_block_diagonal`) -/

/-- Even-multiplicity condition on a control sequence $A_n$: every control index
$q \in \{1, \dots, n - 1\}$ occurs an even number of times (`parts/Chapter5.tex:114`). -/
def IsEvenControlSeq {n : ℕ} (A : ControlSeq n) : Prop :=
  ∀ q : Fin (n - 1), (∑ i : Fin (2 ^ (n - 1)), if A i = q then 1 else 0) % 2 = 0

@[simp] theorem isEvenControlSeq_iff {n : ℕ} (A : ControlSeq n) :
    IsEvenControlSeq A ↔
      ∀ q : Fin (n - 1), (∑ i : Fin (2 ^ (n - 1)), if A i = q then 1 else 0) % 2 = 0 := Iff.rfl

/-- Contrapositive of `not_isDiag_uTail_of_odd_count`: if $U_{\mathrm{tail}}$ is diagonal for some
$X$ satisfying `IsXMatrix X` and some $\beta$, then $A_n$ satisfies `IsEvenControlSeq`. -/
theorem isEvenControlSeq_of_isDiag_uTail {n : ℕ} {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsXMatrix X)
    {A : ControlSeq n} {β : Fin (2 ^ (n - 1)) → ℝ} (hdiag : (uTail n X A β).IsDiag) :
    IsEvenControlSeq A := by
  intro q; by_contra hne
  exact not_isDiag_uTail_of_odd_count hX A β ⟨q, by omega⟩ hdiag

private theorem list_count_ofFn {α : Type*} [DecidableEq α] :
    ∀ {N : ℕ} (f : Fin N → α) (q : α),
      (List.ofFn f).count q = ∑ i : Fin N, if f i = q then 1 else 0
  | 0, _, _ => by simp
  | M + 1, f, q => by
    rw [List.ofFn_succ', List.concat_eq_append, List.count_append,
      list_count_ofFn (fun i : Fin M ↦ f i.castSucc) q, Fin.sum_univ_castSucc]
    by_cases h : f (Fin.last M) = q <;> simp [h]

/-- The concatenated Perfect Binary Tree sequence `pbtSeq n hn` satisfies the even-multiplicity
condition for every $n \ge 2$ (`parts/Chapter5.tex:469-490`). -/
theorem pbtSeq_isEvenControlSeq (n : ℕ) (hn : 2 ≤ n) : IsEvenControlSeq (pbtSeq n hn) := by
  intro q
  rw [← list_count_ofFn (pbtSeq n hn) q, ofFn_pbtSeq n hn, pbtList_def, List.count_append,
    pbtHalfList_count q]
  by_cases hq : q = ⟨0, by omega⟩
  · subst hq; simp
  · have hsingle : ([⟨0, by omega⟩] : List (Fin (n - 1))).count q = 0 := by
      rw [List.count_eq_zero]; simpa using hq
    rw [hsingle, add_zero]
    exact Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (fun h0 ↦ hq (Fin.ext h0)))

/-- Under `IsEvenControlSeq A`, the total exponent sum $\sum_i \chi(A_n, \rho)_i$ is even for every
control bitstring $\rho \in \{0, 1\}^{n-1}$ (`parts/Chapter5.tex:510-512`). -/
theorem chiSeq_sum_mod_two_eq_zero {n : ℕ} {A : ControlSeq n} (hA : IsEvenControlSeq A)
    (ρ : Fin (n - 1) → Fin 2) :
    (∑ i : Fin (2 ^ (n - 1)), chiSeq A ρ i) % 2 = 0 := by
  have hfiber : (∑ i : Fin (2 ^ (n - 1)), chiSeq A ρ i) =
      ∑ q : Fin (n - 1), (∑ i : Fin (2 ^ (n - 1)), if A i = q then 1 else 0) * (ρ q).1 := by
    simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [chiSeq_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hfiber]
  exact Nat.mod_eq_zero_of_dvd (Finset.dvd_sum fun q _ ↦
    dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero (hA q)) _)

/-- Under `IsXMatrix X` and `IsEvenControlSeq A`, each $2 \times 2$ block product
$\prod_i D_1(\beta_i) X^{\chi(A_n, \rho)_i}$ lies in $\mathbf{SU}(2)$
(`parts/Chapter5.tex:521-523`). -/
theorem prod_uTail_block_mem_specialUnitaryGroup {n : ℕ} {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : IsXMatrix X) {A : ControlSeq n} (hA : IsEvenControlSeq A)
    (β : Fin (2 ^ (n - 1)) → ℝ) (ρ : Fin (n - 1) → Fin 2) :
    (List.ofFn fun i : Fin (2 ^ (n - 1)) ↦ diagSU2 (β i) * X ^ chiSeq A ρ i).prod ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [prod_diagSU2_mul_pow_isXMatrix hX β (chiSeq A ρ), chiSeq_sum_mod_two_eq_zero hA ρ,
    pow_zero, mul_one]
  exact diagSU2_mem_specialUnitaryGroup _

/-- For every gate $X$ satisfying `IsXMatrix X` and every even control sequence $A_{m+1}$,
$U_{\mathrm{tail}}$ reduces to the $\mathbf{SU}(2)$-block-diagonal matrix `blockDiagSU2` with linear
alternating-sign phases $\gamma_j(\beta)$ (`eq:U_tail_block_diagonal`). -/
theorem uTail_succ_eq_blockDiagSU2 {m : ℕ} {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : IsXMatrix X) {A : ControlSeq (m + 1)} (hA : IsEvenControlSeq A)
    (β : Fin (2 ^ m) → ℝ) :
    uTail (m + 1) X A β =
      blockDiagSU2 m (fun j ↦
        ∑ i : Fin (2 ^ m),
          (-1 : ℝ) ^ (∑ k ∈ Finset.univ.filter (· < i),
            chiSeq A ((bitsEquiv m).symm j) k) * β i) := by
  ext p q
  obtain ⟨⟨j₁, b₁⟩, rfl⟩ := (qubitSplitEquiv m).surjective p
  obtain ⟨⟨j₂, b₂⟩, rfl⟩ := (qubitSplitEquiv m).surjective q
  obtain ⟨ρ, rfl⟩ := (bitsEquiv m).surjective j₁
  obtain ⟨σ, rfl⟩ := (bitsEquiv m).surjective j₂
  have hmod : (∑ i : Fin (2 ^ m), chiSeq A ρ i) % 2 = 0 := chiSeq_sum_mod_two_eq_zero hA ρ
  have hprod : (List.ofFn fun i : Fin (2 ^ m) ↦ diagSU2 (β i) * X ^ chiSeq A ρ i).prod =
      diagSU2 (∑ i : Fin (2 ^ m),
        (-1 : ℝ) ^ (∑ k ∈ Finset.univ.filter (· < i), chiSeq A ρ k) * β i) := by
    rw [prod_diagSU2_mul_pow_isXMatrix hX β (chiSeq A ρ), hmod, pow_zero, mul_one]
  rw [uTail_succ_apply_split, hprod, blockDiagSU2_apply_split]
  simp only [(bitsEquiv m).injective.eq_iff, Equiv.symm_apply_apply]

end Papers.arxiv_2510_11735
