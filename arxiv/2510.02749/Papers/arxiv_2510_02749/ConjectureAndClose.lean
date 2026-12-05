module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtás, Vesna Iršič Chenoweth,
   Sandi Klavžar, Gang Zhang, "On $d$-distance $p$-packing domination number in strong
   products", arXiv:2510.02749, https://arxiv.org/abs/2510.02749. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PackingDomination
public import PaperLib.Combinatorics.SimpleGraph.StrongProduct.Metric
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Papers.arxiv_2510_02749.Preliminaries

/-!
# Infinite Strong-Product Conjecture, $(d, p)$-Close Vertices, and Strong Toruses

Formalization of Section 3 ("A conjecture and supporting results") of Bujtás, Iršič Chenoweth,
Klavžar, and Zhang, *"On $d$-distance $p$-packing domination number in strong products"*
(`arXiv:2510.02749`).

## Main declarations

- `Papers.arxiv_2510_02749.remark_3_2_reverse`: unconditional converse
  $\gamma_d^p(G \boxtimes H) = \infty \implies \gamma_d^p(G) = \infty \lor \gamma_d^p(H) = \infty$.
- `Papers.arxiv_2510_02749.remark_3_2_piStrongProd`: equivalence
  $\gamma_d^p(\boxtimes_{i} G_i) = \infty \iff \exists i,\, \gamma_d^p(G_i) = \infty$ under
  `SimpleGraph.StrongProdPackingDomInfiniteConjecture`.
- `Papers.arxiv_2510_02749.remark_3_2_perfectCode_iff`,
  `Papers.arxiv_2510_02749.remark_3_2_piStrongProd_perfectCode_iff`,
  `Papers.arxiv_2510_02749.remark_3_2_two_mul`,
  `Papers.arxiv_2510_02749.remark_3_2_ge_two_mul_add_one`,
  `Papers.arxiv_2510_02749.remark_3_2_le`: perfect $r$-code equivalence with
  $\gamma_r^{2r}(G) < \infty$, the Abay-Asmerom–Hammack–Taylor $n$-fold product theorem, and
  resolution of the conjecture outside $d < p < 2d$.
- `Papers.arxiv_2510_02749.theorem_3_3`: if $\gamma_d^p(G) = \infty$ and $H$ contains a
  $(d, p)$-close vertex, then $\gamma_d^p(G \boxtimes H) = \infty$.
- `Papers.arxiv_2510_02749.isCloseVertex_of_ediam_le`,
  `Papers.arxiv_2510_02749.isCloseVertex_top`,
  `Papers.arxiv_2510_02749.isCloseVertex_of_isClique_neighborSet`,
  `Papers.arxiv_2510_02749.packingDomNum_strongProd_eq_top_of_simplicial`: complete graphs,
  graphs of diameter at most $p$, and simplicial vertices for $p = 2d - 1$.
- `Papers.arxiv_2510_02749.corollary_3_4`: if $G$ is finite, $p < 2d$, $n \ge 2$, and
  $\gamma_d^p(G) = \infty$, then $\gamma_d^p(G \boxtimes P_n) = \infty$.
- `Papers.arxiv_2510_02749.IsPendantPath`,
  `Papers.arxiv_2510_02749.isCloseVertex_of_isPendantPath`,
  `Papers.arxiv_2510_02749.corollary_3_5`: pendant-path $(d, p)$-closeness criterion and
  $\gamma_d^p(G \boxtimes H) = \infty$ when $H$ contains a pendant path of order
  $k \ge (2d - p) / 2$.

## Source correspondence

- `\label{con:infinite}` (Conjecture 3.1): imported as
  `SimpleGraph.StrongProdPackingDomInfiniteConjecture`.
- `\label{other-direction-of-conjecture}` (Remark 3.2 and perfect-$r$-code discussion):
  `remark_3_2_reverse`, `remark_3_2_piStrongProd`, `remark_3_2_perfectCode_iff`,
  `remark_3_2_piStrongProd_perfectCode_iff`, `remark_3_2_two_mul`,
  `remark_3_2_ge_two_mul_add_one`, `remark_3_2_le`.
- `\label{thm:pendant-path-infty-neighborhood}` (Theorem 3.3 and following close-vertex remarks):
  `theorem_3_3`, `isCloseVertex_of_ediam_le`, `isCloseVertex_top`,
  `isCloseVertex_of_isClique_neighborSet`, `packingDomNum_strongProd_eq_top_of_simplicial`.
- `\label{cor:path-infty}` (Corollary 3.4): `corollary_3_4`.
- `\label{cor:pendant-path-infty}` (Corollary 3.5): `IsPendantPath`,
  `isCloseVertex_of_isPendantPath`, `corollary_3_5`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_02749

open SimpleGraph
open PaperLib.SimpleGraph (piStrongProd)

/-! ### 1. Converse, Perfect `r`-Codes, and Close-Vertex Theorem -/

/-- Unconditional converse of `StrongProdPackingDomInfiniteConjecture`: if
$\gamma_d^p(G \boxtimes H) = \infty$, then $\gamma_d^p(G) = \infty$ or
$\gamma_d^p(H) = \infty$. -/
theorem remark_3_2_reverse {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {d p : ℕ}
    (hGH : (G ⊠ H).packingDomNum d p = ⊤) :
    G.packingDomNum d p = ⊤ ∨ H.packingDomNum d p = ⊤ :=
  eq_top_or_eq_top_of_packingDomNum_strongProd_eq_top hGH

/-- Assuming `StrongProdPackingDomInfiniteConjecture`, the $n$-fold strong product
`piStrongProd G` has $\gamma_d^p(\boxtimes_i G_i) = \infty$ if and only if at least one factor
has $\gamma_d^p(G_i) = \infty$. -/
theorem remark_3_2_piStrongProd {n : ℕ} {V : Fin n → Type*}
    [∀ i, Finite (V i)] [∀ i, Nonempty (V i)]
    (hconj : StrongProdPackingDomInfiniteConjecture)
    (G : ∀ i, SimpleGraph (V i)) (d p : ℕ) :
    (piStrongProd G).packingDomNum d p = ⊤ ↔ ∃ i : Fin n, (G i).packingDomNum d p = ⊤ :=
  packingDomNum_piStrongProd_eq_top_iff_of_conjecture hconj G d p

/-- On any finite graph $G$, $G$ admits a perfect $r$-code if and only if
$\gamma_r^{2r}(G) < \infty$. -/
theorem remark_3_2_perfectCode_iff {V : Type*} [Finite V] (G : SimpleGraph V) (r : ℕ) :
    (∃ X : Set V, G.IsDistPerfectCode r X) ↔ G.packingDomNum r (2 * r) < ⊤ :=
  exists_isDistPerfectCode_iff_packingDomNum_lt_top G r

/-- Abay-Asmerom–Hammack–Taylor theorem: `piStrongProd G` admits a perfect $r$-code if and only
if every factor `G i` admits a perfect $r$-code. -/
theorem remark_3_2_piStrongProd_perfectCode_iff {n : ℕ} {V : Fin n → Type*}
    [∀ i, Nonempty (V i)] (G : ∀ i, SimpleGraph (V i)) (r : ℕ) :
    (∃ Z : Set (∀ i, V i), (piStrongProd G).IsDistPerfectCode r Z) ↔
      ∀ i : Fin n, ∃ X : Set (V i), (G i).IsDistPerfectCode r X :=
  exists_isDistPerfectCode_piStrongProd_iff G r

/-- Verification of `StrongProdPackingDomInfiniteConjecture` for $p = 2d$: if $G$ and $H$ are
finite nonempty graphs and $\gamma_d^{2d}(G) = \infty$, then
$\gamma_d^{2d}(G \boxtimes H) = \infty$. -/
theorem remark_3_2_two_mul {V W : Type*} [Finite V] [Nonempty V] [Finite W] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) (d : ℕ)
    (hG : G.packingDomNum d (2 * d) = ⊤) :
    (G ⊠ H).packingDomNum d (2 * d) = ⊤ :=
  packingDomNum_strongProd_two_mul_eq_top G H d hG

/-- Verification of `StrongProdPackingDomInfiniteConjecture` for $p \ge 2d + 1$: if $H$ is
nonempty and $\gamma_d^p(G) = \infty$, then $\gamma_d^p(G \boxtimes H) = \infty$. -/
theorem remark_3_2_ge_two_mul_add_one {V W : Type*} [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) {d p : ℕ} (hp : 2 * d + 1 ≤ p)
    (hG : G.packingDomNum d p = ⊤) :
    (G ⊠ H).packingDomNum d p = ⊤ :=
  packingDomNum_strongProd_eq_top_of_isCloseVertex hG
    ⟨Classical.arbitrary W, isCloseVertex_of_two_mul_le H (by omega) _⟩

/-- On any finite graph $G$, the hypothesis $\gamma_d^p(G) = \infty$ never holds when
$p \le d$. -/
theorem remark_3_2_le {V : Type*} [Finite V] (G : SimpleGraph V) {d p : ℕ} (hp : p ≤ d) :
    G.packingDomNum d p ≠ ⊤ :=
  (observation_2_2_iii G hp).ne

/-- If $\gamma_d^p(G) = \infty$ and $H$ contains a $(d, p)$-close vertex, then
$\gamma_d^p(G \boxtimes H) = \infty$. -/
theorem theorem_3_3 {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {d p : ℕ}
    (hG : G.packingDomNum d p = ⊤) (hclose : ∃ u : W, H.IsCloseVertex d p u) :
    (G ⊠ H).packingDomNum d p = ⊤ :=
  packingDomNum_strongProd_eq_top_of_isCloseVertex hG hclose

/-- If `H.ediam ≤ p`, then every vertex of `H` is `(d, p)`-close. -/
theorem isCloseVertex_of_ediam_le {W : Type*} (H : SimpleGraph W) {d p : ℕ}
    (hdiam : H.ediam ≤ p) (u : W) : H.IsCloseVertex d p u :=
  fun x _ y _ ↦ ediam_le_iff.mp hdiam x y

/-- For `1 ≤ p`, every vertex of a complete graph `(⊤ : SimpleGraph W)` is `(d, p)`-close. -/
theorem isCloseVertex_top {W : Type*} (d : ℕ) {p : ℕ} (hp : 1 ≤ p) (u : W) :
    (⊤ : SimpleGraph W).IsCloseVertex d p u :=
  isCloseVertex_of_ediam_le ⊤
    (ediam_le_of_edist_le fun x y ↦ by
      by_cases hxy : x = y
      · subst hxy; simp
      · have h1 : (⊤ : SimpleGraph W).edist x y ≤ 1 := (edist_eq_one_iff_adj.mpr hxy).le
        exact h1.trans (Nat.cast_le.mpr hp)) u

/-- For `1 ≤ d`, every simplicial vertex `u` (one whose neighbor set `H.neighborSet u` is a
clique) is `(d, 2 * d - 1)`-close in `H`. -/
theorem isCloseVertex_of_isClique_neighborSet {W : Type*} (H : SimpleGraph W) {d : ℕ}
    (hd : 1 ≤ d) {u : W} (hsim : H.IsClique (H.neighborSet u)) :
    H.IsCloseVertex d (2 * d - 1) u := by
  have hstep : ∀ z ∈ H.metricBall u d, z ≠ u →
      ∃ w ∈ H.neighborSet u, H.edist w z ≤ ((d - 1 : ℕ) : ℕ∞) := by
    intro z hz hne
    rw [mem_metricBall_iff] at hz
    have hreach : H.Reachable u z :=
      edist_ne_top_iff_reachable.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top d) hz)
    obtain ⟨q, hq⟩ := hreach.exists_walk_length_eq_edist
    have hq_len : q.length ≤ d := by rw [← Nat.cast_le (α := ℕ∞), hq]; exact hz
    cases q with
    | nil => exact absurd rfl hne.symm
    | @cons _ w _ hadj q' =>
      rw [Walk.length_cons] at hq_len
      refine ⟨w, hadj, q'.edist_le.trans (Nat.cast_le.mpr (by omega))⟩
  intro x hx y hy
  by_cases hxu : x = u
  · subst hxu
    exact (mem_metricBall_iff.mp hy).trans (Nat.cast_le.mpr (by omega))
  by_cases hyu : y = u
  · subst hyu
    rw [H.edist_comm]
    exact (mem_metricBall_iff.mp hx).trans (Nat.cast_le.mpr (by omega))
  obtain ⟨wx, hwx, hdx⟩ := hstep x hx hxu
  obtain ⟨wy, hwy, hdy⟩ := hstep y hy hyu
  have hww : H.edist wx wy ≤ 1 := by
    rcases eq_or_ne wx wy with rfl | hne
    · simp
    · exact (edist_eq_one_iff_adj.mpr (hsim hwx hwy hne)).le
  calc H.edist x y
      ≤ H.edist x wx + H.edist wx y := H.edist_triangle
    _ ≤ H.edist x wx + (H.edist wx wy + H.edist wy y) := add_le_add le_rfl H.edist_triangle
    _ = H.edist wx x + H.edist wx wy + H.edist wy y := by
        rw [H.edist_comm (u := x) (v := wx), add_assoc]
    _ ≤ ((d - 1 : ℕ) : ℕ∞) + 1 + ((d - 1 : ℕ) : ℕ∞) := add_le_add (add_le_add hdx hww) hdy
    _ = ((2 * d - 1 : ℕ) : ℕ∞) := by norm_cast; omega

/-- If `1 ≤ d`, $\gamma_d^{2d-1}(G) = \infty$, and `H` contains a simplicial vertex `u`, then
$\gamma_d^{2d-1}(G \boxtimes H) = \infty$. -/
theorem packingDomNum_strongProd_eq_top_of_simplicial {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {d : ℕ} (hd : 1 ≤ d) (hG : G.packingDomNum d (2 * d - 1) = ⊤)
    (u : W) (hsim : H.IsClique (H.neighborSet u)) :
    (G ⊠ H).packingDomNum d (2 * d - 1) = ⊤ :=
  theorem_3_3 hG ⟨u, isCloseVertex_of_isClique_neighborSet H hd hsim⟩

/-- If $G$ is finite, $p < 2d$, $n \ge 2$, and $\gamma_d^p(G) = \infty$, then
$\gamma_d^p(G \boxtimes P_n) = \infty$. -/
theorem corollary_3_4 {V : Type*} [Finite V] {G : SimpleGraph V} {d p n : ℕ}
    (hp : p < 2 * d) (hn : 2 ≤ n) (hG : G.packingDomNum d p = ⊤) :
    (G ⊠ pathGraph n).packingDomNum d p = ⊤ := by
  have hdp_lt : d < p := by
    by_contra hlt
    push Not at hlt
    exact (observation_2_2_iii G hlt).ne hG
  let u₀ : Fin n := ⟨0, by omega⟩
  refine theorem_3_3 hG ⟨u₀, fun x hx y hy ↦ ?_⟩
  rw [mem_metricBall_iff, edist_pathGraph, Nat.cast_le] at hx hy
  rw [edist_pathGraph, Nat.cast_le]
  dsimp [u₀] at hx hy
  have hle : Int.natAbs ((x.val : ℤ) - (y.val : ℤ)) ≤ 2 * d - (2 * d - p) := by omega
  rwa [Nat.sub_sub_self hp.le] at hle

/-! ### 2. Pendant Paths and Close-Vertex Criterion -/

/-- A **pendant path** of order $k$ in $H$ attached to $z$: an injective sequence of vertices
$v_0, \dots, v_{k-1}$ ($k \ge 1$) with consecutive vertices adjacent in $H$, $v_{k-1}$ adjacent
to an external vertex $z \notin \mathrm{range}(v)$, and every neighbor of $v_i$ in $H$ lying
along the path (or equal to $z$ when $i = k - 1$). -/
structure IsPendantPath {W : Type*} (H : SimpleGraph W) (k : ℕ) (v : Fin k → W) (z : W) :
    Prop where
  /-- The pendant path has at least one vertex (`1 ≤ k`). -/
  one_le : 1 ≤ k
  /-- The path vertices `v 0, ..., v (k - 1)` are pairwise distinct. -/
  injective : Function.Injective v
  /-- The attachment vertex `z` lies outside the pendant path. -/
  not_mem_range : z ∉ Set.range v
  /-- Consecutive vertices along the pendant path are adjacent in `H`. -/
  adj_step : ∀ i : ℕ, (hi : i + 1 < k) → H.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩)
  /-- The last vertex `v (k - 1)` of the pendant path is adjacent to `z`. -/
  adj_last : H.Adj (v ⟨k - 1, by omega⟩) z
  /-- Neighbors of `v i` in `H` lie exclusively along the path, or at `z` when `i = k - 1`. -/
  adj_mem : ∀ (i : Fin k) (w : W), H.Adj (v i) w →
    (i.val + 1 = k ∧ w = z) ∨
      ∃ j : Fin k, w = v j ∧ (j.val + 1 = i.val ∨ i.val + 1 = j.val)

private noncomputable def pendantIndex {W : Type*} {k : ℕ} (v : Fin k → W) (w : W) : ℕ := by
  classical
  exact if h : ∃ i : Fin k, v i = w then h.choose.val else k

private lemma pendantIndex_apply {W : Type*} {k : ℕ} {v : Fin k → W}
    (hinj : Function.Injective v) (i : Fin k) :
    pendantIndex v (v i) = i.val := by
  classical
  have h : ∃ j : Fin k, v j = v i := ⟨i, rfl⟩
  rw [pendantIndex, dite_eq_left h]
  exact congrArg Fin.val (hinj h.choose_spec)

private lemma pendantIndex_of_notMem {W : Type*} {k : ℕ} (v : Fin k → W) {w : W}
    (hw : w ∉ Set.range v) :
    pendantIndex v w = k := by
  classical
  have h : ¬ ∃ i : Fin k, v i = w := hw
  rw [pendantIndex, dite_eq_right h]

private lemma pendantIndex_lt_of_mem {W : Type*} {k : ℕ} (v : Fin k → W) {w : W}
    (hw : w ∈ Set.range v) :
    pendantIndex v w < k := by
  classical
  obtain ⟨i, rfl⟩ := hw
  have h : ∃ j : Fin k, v j = v i := ⟨i, rfl⟩
  rw [pendantIndex, dite_eq_left h]
  exact h.choose.isLt

private lemma adj_last_eq_of_mem {W : Type*} {H : SimpleGraph W} {k : ℕ}
    {v : Fin k → W} {z : W} (hp : IsPendantPath H k v z) (hk : 1 ≤ k) {j : Fin k}
    (hadj : H.Adj (v ⟨k - 1, by omega⟩) (v j)) :
    2 ≤ k ∧ j.val = k - 2 := by
  have hj_lt : j.val < k := j.isLt
  have hlast_val : (⟨k - 1, by omega⟩ : Fin k).val = k - 1 := rfl
  rcases hp.adj_mem ⟨k - 1, by omega⟩ (v j) hadj with ⟨_, hjz⟩ | ⟨m, hvm, hm⟩
  · have hne : j.val ≠ k - 1 := fun heq ↦
      hadj.ne (congrArg v (Fin.ext heq).symm)
    have hk2 : 2 ≤ k := by omega
    have hadj' : H.Adj (v j) (v ⟨k - 1, by omega⟩) := by
      rw [hjz]
      exact hp.adj_last.symm
    rcases hp.adj_mem j (v ⟨k - 1, by omega⟩) hadj' with ⟨hjk, _⟩ | ⟨m, hvm, hm⟩
    · omega
    · have hm_val : m.val = k - 1 := (congrArg Fin.val (hp.injective hvm)).symm
      omega
  · have hm_val : m.val = j.val := (congrArg Fin.val (hp.injective hvm)).symm
    omega

private lemma natAbs_pendantIndex_sub_le_one_of_adj {W : Type*} {H : SimpleGraph W} {k : ℕ}
    {v : Fin k → W} {z : W} (hp : IsPendantPath H k v z) {u w : W} (hadj : H.Adj u w) :
    Int.natAbs ((pendantIndex v u : ℤ) - (pendantIndex v w : ℤ)) ≤ 1 := by
  have hk := hp.one_le
  by_cases hu : u ∈ Set.range v <;> by_cases hw : w ∈ Set.range v
  · obtain ⟨i, rfl⟩ := hu
    obtain ⟨j, rfl⟩ := hw
    rw [pendantIndex_apply hp.injective i, pendantIndex_apply hp.injective j]
    rcases hp.adj_mem i (v j) hadj with ⟨hik, hjz⟩ | ⟨m, hvm, hm⟩
    · have hi_val : i.val = k - 1 := by omega
      have hi_eq : i = ⟨k - 1, by omega⟩ := Fin.ext hi_val
      have hadj' : H.Adj (v ⟨k - 1, by omega⟩) (v j) := by
        rw [← hi_eq]
        exact hadj
      obtain ⟨_, hj⟩ := adj_last_eq_of_mem hp hk hadj'
      omega
    · have hm_val : m.val = j.val := (congrArg Fin.val (hp.injective hvm)).symm
      omega
  · obtain ⟨i, rfl⟩ := hu
    rw [pendantIndex_apply hp.injective i, pendantIndex_of_notMem v hw]
    rcases hp.adj_mem i w hadj with ⟨hik, _⟩ | ⟨j, rfl, _⟩
    · omega
    · exact False.elim (hw ⟨j, rfl⟩)
  · obtain ⟨j, rfl⟩ := hw
    rw [pendantIndex_of_notMem v hu, pendantIndex_apply hp.injective j]
    rcases hp.adj_mem j u hadj.symm with ⟨hjk, _⟩ | ⟨i, rfl, _⟩
    · omega
    · exact False.elim (hu ⟨i, rfl⟩)
  · rw [pendantIndex_of_notMem v hu, pendantIndex_of_notMem v hw]
    omega

private lemma natAbs_pendantIndex_sub_le_walk_length {W : Type*} {H : SimpleGraph W} {k : ℕ}
    {v : Fin k → W} {z : W} (hp : IsPendantPath H k v z) {u w : W} (q : H.Walk u w) :
    Int.natAbs ((pendantIndex v u : ℤ) - (pendantIndex v w : ℤ)) ≤ q.length := by
  induction q with
  | nil => simp
  | @cons a b c hadj q' ih =>
    have h1 := natAbs_pendantIndex_sub_le_one_of_adj hp hadj
    rw [Walk.length_cons]
    omega

private lemma natAbs_pendantIndex_sub_le_of_edist_le {W : Type*} {H : SimpleGraph W} {k d : ℕ}
    {v : Fin k → W} {z : W} (hp : IsPendantPath H k v z) {u w : W}
    (hdist : H.edist u w ≤ d) :
    Int.natAbs ((pendantIndex v u : ℤ) - (pendantIndex v w : ℤ)) ≤ d := by
  have hne : H.edist u w ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top d) hdist
  obtain ⟨q, hq⟩ := (edist_ne_top_iff_reachable.mp hne).exists_walk_length_eq_edist
  have hlen : q.length ≤ d := by
    rw [← Nat.cast_le (α := ℕ∞), hq]
    exact hdist
  exact (natAbs_pendantIndex_sub_le_walk_length hp q).trans hlen

private lemma edist_v_le_of_le {W : Type*} {H : SimpleGraph W} {k : ℕ}
    {v : Fin k → W} {z : W} (hp : IsPendantPath H k v z) :
    ∀ (t a : ℕ) (hat : a + t < k),
      H.edist (v ⟨a, by omega⟩) (v ⟨a + t, hat⟩) ≤ t
  | 0, a, hat => by simp
  | t + 1, a, hat => by
    have ih := edist_v_le_of_le hp t a (by omega)
    have hadj : H.edist (v ⟨a + t, by omega⟩) (v ⟨a + t + 1, hat⟩) ≤ 1 :=
      (edist_eq_one_iff_adj.mpr (hp.adj_step (a + t) hat)).le
    calc H.edist (v ⟨a, by omega⟩) (v ⟨a + (t + 1), hat⟩)
        ≤ H.edist (v ⟨a, by omega⟩) (v ⟨a + t, by omega⟩) +
            H.edist (v ⟨a + t, by omega⟩) (v ⟨a + t + 1, hat⟩) :=
          H.edist_triangle
      _ ≤ (t : ℕ∞) + 1 := add_le_add ih hadj
      _ = ((t + 1 : ℕ) : ℕ∞) := by push_cast; rfl

private lemma edist_v_le {W : Type*} {H : SimpleGraph W} {k : ℕ}
    {v : Fin k → W} {z : W} (hp : IsPendantPath H k v z) (i j : Fin k) :
    H.edist (v i) (v j) ≤ Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) := by
  rcases le_total i.val j.val with hij | hij
  · obtain ⟨t, ht⟩ : ∃ t, i.val + t = j.val := ⟨j.val - i.val, by omega⟩
    have hat : i.val + t < k := ht ▸ j.isLt
    have h1 := edist_v_le_of_le hp t i.val hat
    have hveq : (⟨i.val + t, hat⟩ : Fin k) = j := Fin.ext ht
    rw [hveq] at h1
    have habs : Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) = t := by omega
    rwa [habs]
  · obtain ⟨t, ht⟩ : ∃ t, j.val + t = i.val := ⟨i.val - j.val, by omega⟩
    have hat : j.val + t < k := ht ▸ i.isLt
    have h1 := edist_v_le_of_le hp t j.val hat
    have hveq : (⟨j.val + t, hat⟩ : Fin k) = i := Fin.ext ht
    rw [hveq, H.edist_comm] at h1
    have habs : Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) = t := by omega
    rwa [habs]

private lemma edist_v_z_le {W : Type*} {H : SimpleGraph W} {k : ℕ}
    {v : Fin k → W} {z : W} (hp : IsPendantPath H k v z) (i : Fin k) :
    H.edist (v i) z ≤ ((k - i.val : ℕ) : ℕ∞) := by
  have hk := hp.one_le
  have h1 := edist_v_le hp i ⟨k - 1, by omega⟩
  have habs : Int.natAbs ((i.val : ℤ) - ((k - 1 : ℕ) : ℤ)) = k - 1 - i.val := by omega
  rw [habs] at h1
  have h2 : H.edist (v ⟨k - 1, by omega⟩) z ≤ 1 :=
    (edist_eq_one_iff_adj.mpr hp.adj_last).le
  calc H.edist (v i) z
      ≤ H.edist (v i) (v ⟨k - 1, by omega⟩) + H.edist (v ⟨k - 1, by omega⟩) z :=
        H.edist_triangle
    _ ≤ ((k - 1 - i.val : ℕ) : ℕ∞) + 1 := add_le_add h1 h2
    _ = ((k - i.val : ℕ) : ℕ∞) := by norm_cast; omega

private lemma walk_notMem_range_bound {W : Type*} {H : SimpleGraph W} {k : ℕ}
    {v : Fin k → W} {z : W} (hp : IsPendantPath H k v z) {u w : W}
    (q : H.Walk u w) (hu : u ∈ Set.range v) (hw : w ∉ Set.range v) :
    ((k - pendantIndex v u : ℕ) : ℕ∞) + H.edist z w ≤ q.length := by
  induction q with
  | nil => exact False.elim (hw hu)
  | @cons a b c hadj q' ih =>
    by_cases hb : b ∈ Set.range v
    · have ih' := ih hb hw
      have h1 := natAbs_pendantIndex_sub_le_one_of_adj hp hadj
      have hlt := pendantIndex_lt_of_mem v hu
      have hsub : ((k - pendantIndex v a : ℕ) : ℕ∞) ≤
          ((k - pendantIndex v b : ℕ) : ℕ∞) + 1 := by
        norm_cast
        omega
      rw [Walk.length_cons, Nat.cast_add, Nat.cast_one]
      calc ((k - pendantIndex v a : ℕ) : ℕ∞) + H.edist z c
          ≤ (((k - pendantIndex v b : ℕ) : ℕ∞) + 1) + H.edist z c := by gcongr
        _ = (((k - pendantIndex v b : ℕ) : ℕ∞) + H.edist z c) + 1 := by abel
        _ ≤ (q'.length : ℕ∞) + 1 := by gcongr
    · obtain ⟨i, rfl⟩ := hu
      rw [pendantIndex_apply hp.injective i]
      rcases hp.adj_mem i b hadj with ⟨hik, rfl⟩ | ⟨j, rfl, _⟩
      · have hsub : k - i.val = 1 := by omega
        rw [hsub, Nat.cast_one, Walk.length_cons, Nat.cast_add, Nat.cast_one]
        have hq' := edist_le q'
        calc (1 : ℕ∞) + H.edist b c
            ≤ 1 + (q'.length : ℕ∞) := by gcongr
          _ = (q'.length : ℕ∞) + 1 := add_comm _ _
      · exact False.elim (hb ⟨j, rfl⟩)

private lemma edist_z_le_of_notMem {W : Type*} {H : SimpleGraph W} {k d : ℕ}
    {v : Fin k → W} {z : W} (hp : IsPendantPath H k v z) {w : W}
    (hdist : H.edist (v ⟨0, hp.one_le⟩) w ≤ d) (hw : w ∉ Set.range v) :
    k ≤ d ∧ H.edist z w ≤ ((d - k : ℕ) : ℕ∞) := by
  have hne : H.edist (v ⟨0, hp.one_le⟩) w ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top d) hdist
  obtain ⟨q, hq⟩ := (edist_ne_top_iff_reachable.mp hne).exists_walk_length_eq_edist
  have hbound := walk_notMem_range_bound hp q ⟨⟨0, hp.one_le⟩, rfl⟩ hw
  rw [pendantIndex_apply hp.injective ⟨0, hp.one_le⟩, Nat.sub_zero, hq] at hbound
  have hle_d : (k : ℕ∞) + H.edist z w ≤ (d : ℕ∞) := hbound.trans hdist
  have hkd : k ≤ d := Nat.cast_le.mp (le_self_add.trans hle_d)
  have hzw_ne : H.edist z w ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top d) (le_add_self.trans hle_d)
  set m := (H.edist z w).toNat
  have hm_eq : (m : ℕ∞) = H.edist z w := ENat.natCast_toNat hzw_ne
  have hkm_le : k + m ≤ d := by
    have h1 : ((k + m : ℕ) : ℕ∞) ≤ (d : ℕ∞) := by
      push_cast
      rw [hm_eq]
      exact hle_d
    exact Nat.cast_le.mp h1
  have hzw : H.edist z w ≤ ((d - k : ℕ) : ℕ∞) := by
    rw [← hm_eq, Nat.cast_le]
    omega
  exact ⟨hkd, hzw⟩

/-- The pendant leaf $v_0$ of a pendant path of order $k$ attached to $z$ is $(d, p)$-close in
$H$ whenever $d \le p$ and $2d - p \le 2k$. -/
theorem isCloseVertex_of_isPendantPath {W : Type*} {H : SimpleGraph W} {k d p : ℕ}
    {v : Fin k → W} {z : W} (hp : IsPendantPath H k v z) (hdp : d ≤ p)
    (hk : 2 * d - p ≤ 2 * k) :
    H.IsCloseVertex d p (v ⟨0, hp.one_le⟩) := by
  intro x hx y hy
  rw [mem_metricBall_iff] at hx hy
  by_cases hxr : x ∈ Set.range v <;> by_cases hyr : y ∈ Set.range v
  · obtain ⟨i, rfl⟩ := hxr
    obtain ⟨j, rfl⟩ := hyr
    have hi := natAbs_pendantIndex_sub_le_of_edist_le hp hx
    have hj := natAbs_pendantIndex_sub_le_of_edist_le hp hy
    rw [pendantIndex_apply hp.injective ⟨0, hp.one_le⟩,
      pendantIndex_apply hp.injective i] at hi
    rw [pendantIndex_apply hp.injective ⟨0, hp.one_le⟩,
      pendantIndex_apply hp.injective j] at hj
    dsimp at hi hj
    have hle : Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ p := by omega
    exact (edist_v_le hp i j).trans (Nat.cast_le.mpr hle)
  · obtain ⟨i, rfl⟩ := hxr
    obtain ⟨_, hyz⟩ := edist_z_le_of_notMem hp hy hyr
    calc H.edist (v i) y
        ≤ H.edist (v i) z + H.edist z y := H.edist_triangle
      _ ≤ ((k - i.val : ℕ) : ℕ∞) + ((d - k : ℕ) : ℕ∞) :=
          add_le_add (edist_v_z_le hp i) hyz
      _ ≤ p := by norm_cast; omega
  · obtain ⟨j, rfl⟩ := hyr
    obtain ⟨_, hxz⟩ := edist_z_le_of_notMem hp hx hxr
    rw [H.edist_comm]
    calc H.edist (v j) x
        ≤ H.edist (v j) z + H.edist z x := H.edist_triangle
      _ ≤ ((k - j.val : ℕ) : ℕ∞) + ((d - k : ℕ) : ℕ∞) :=
          add_le_add (edist_v_z_le hp j) hxz
      _ ≤ p := by norm_cast; omega
  · obtain ⟨hkd, hxz⟩ := edist_z_le_of_notMem hp hx hxr
    obtain ⟨_, hyz⟩ := edist_z_le_of_notMem hp hy hyr
    calc H.edist x y
        ≤ H.edist x z + H.edist z y := H.edist_triangle
      _ = H.edist z x + H.edist z y := by nth_rw 1 [H.edist_comm]
      _ ≤ ((d - k : ℕ) : ℕ∞) + ((d - k : ℕ) : ℕ∞) := add_le_add hxz hyz
      _ ≤ p := by norm_cast; omega

/-- If $G$ is finite, $p < 2d$, $\gamma_d^p(G) = \infty$, and $H$ contains a pendant path of
order $k$ with $2d - p \le 2k$, then $\gamma_d^p(G \boxtimes H) = \infty$. -/
theorem corollary_3_5 {V W : Type*} [Finite V] {G : SimpleGraph V} {H : SimpleGraph W}
    {k d p : ℕ} {v : Fin k → W} {z : W} (hp : p < 2 * d) (hpend : IsPendantPath H k v z)
    (hk : 2 * d - p ≤ 2 * k) (hG : G.packingDomNum d p = ⊤) :
    (G ⊠ H).packingDomNum d p = ⊤ := by
  have hdp_lt : d < p := by
    by_contra hlt
    push Not at hlt
    exact (observation_2_2_iii G hlt).ne hG
  have hdp : d ≤ p := by
    have h1 : d ≤ 2 * d - (2 * d - p) := by omega
    rwa [Nat.sub_sub_self hp.le] at h1
  exact theorem_3_3 hG ⟨v ⟨0, hpend.one_le⟩, isCloseVertex_of_isPendantPath hpend hdp hk⟩

private lemma isPendantPath_pathGraph_four :
    IsPendantPath (pathGraph 4) 2 (fun i : Fin 2 ↦ ⟨i.val, by omega⟩) 2 where
  one_le := by decide
  injective := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
  not_mem_range := by rintro ⟨i, hi⟩; fin_cases i <;> simp at hi
  adj_step := fun _ _ ↦ by simp [pathGraph_adj]
  adj_last := by decide
  adj_mem := by decide

private lemma packingDomNum_cycleGraph_six_two_three :
    (cycleGraph 6).packingDomNum 2 3 = ⊤ := by
  rw [theorem_2_4_nat 6 2 3 (by decide) (by decide) (by decide)]
  decide

private lemma packingDomNum_cycleGraph_six_strongProd_pathGraph_four :
    (cycleGraph 6 ⊠ pathGraph 4).packingDomNum 2 3 = ⊤ :=
  corollary_3_5 (by decide) isPendantPath_pathGraph_four (by decide)
    packingDomNum_cycleGraph_six_two_three

private lemma packingDomNum_cycleGraph_six_strongProd_pathGraph_four_simplicial :
    (cycleGraph 6 ⊠ pathGraph 4).packingDomNum 2 (2 * 2 - 1) = ⊤ :=
  packingDomNum_strongProd_eq_top_of_simplicial (by decide)
    packingDomNum_cycleGraph_six_two_three 0 (fun a ha b hb hne ↦ by
      simp only [mem_neighborSet, pathGraph_adj] at ha hb
      omega)

end Papers.arxiv_2510_02749

end
