module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nawaf Shafi Alshammari, Sergey Kitaev,
   Artem Pyatkin, "On the representation number of grid graphs and cylindric grid graphs",
   arXiv:2507.16469 (arXiv:2507.16469v1), https://arxiv.org/abs/2507.16469v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.RectGrid
public import PaperLib.Combinatorics.SimpleGraph.WordRepresentable
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# Grid, Cylindric Grid, and Toroidal Grid Graph Carriers and Word-Representation Preliminaries

This module sets up the shared graph abbreviations, induced-subgraph embeddings, occurrence-factor
predicates, row-subword projections, and the 3-uniform path base word `pathWord` for the
formalization of *On the representation number of grid graphs and cylindric grid graphs*
(`arXiv:2507.16469v1`) by Nawaf Shafi Alshammari, Sergey Kitaev, and Artem Pyatkin.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2507_16469

open SimpleGraph

/-! ### Graph Abbreviations and Adjacency Characterizations -/

/-- The $m \times n$ grid graph $\mathrm{Gr}_{m,n} = P_m \mathbin{\square} P_n$ on
$\mathrm{Fin}\,m \times \mathrm{Fin}\,n$. -/
abbrev gridGraph (m n : ℕ) : SimpleGraph (Fin m × Fin n) :=
  SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n

/-- `gridGraph m n` coincides with `Combinatorics.Grid.rectGridGraph m n`. -/
lemma gridGraph_eq_rectGridGraph (m n : ℕ) :
    gridGraph m n = Combinatorics.Grid.rectGridGraph m n :=
  (Combinatorics.Grid.rectGridGraph_eq_boxProd m n).symm

/-- Explicit coordinate-step adjacency characterization of `gridGraph m n`. -/
lemma gridGraph_adj_iff {m n : ℕ} {u v : Fin m × Fin n} :
    (gridGraph m n).Adj u v ↔
      ((u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val) ∧ u.2 = v.2) ∨
      ((u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val) ∧ u.1 = v.1) := by
  rw [gridGraph, boxProd_adj, pathGraph_adj, pathGraph_adj]

/-- The ladder graph $\mathrm{Gr}_{2,n} = P_2 \mathbin{\square} P_n$ on
$\mathrm{Fin}\,2 \times \mathrm{Fin}\,n$. -/
abbrev ladderGraph (n : ℕ) : SimpleGraph (Fin 2 × Fin n) :=
  gridGraph 2 n

/-- The $m \times n$ cylindric grid graph $\mathrm{CGr}_{m,n} = P_m \mathbin{\square} C_n$ on
$\mathrm{Fin}\,m \times \mathrm{Fin}\,n$. -/
abbrev cylindricGridGraph (m n : ℕ) : SimpleGraph (Fin m × Fin n) :=
  SimpleGraph.pathGraph m □ SimpleGraph.cycleGraph n

/-- The prism graph $\mathrm{Pr}_n = \mathrm{CGr}_{2,n} = P_2 \mathbin{\square} C_n$ on
$\mathrm{Fin}\,2 \times \mathrm{Fin}\,n$. -/
abbrev prismGraph (n : ℕ) : SimpleGraph (Fin 2 × Fin n) :=
  cylindricGridGraph 2 n

/-- The $m \times n$ toroidal grid graph $\mathrm{TGr}_{m,n} = C_m \mathbin{\square} C_n$ on
$\mathrm{Fin}\,m \times \mathrm{Fin}\,n$. -/
abbrev toroidalGridGraph (m n : ℕ) : SimpleGraph (Fin m × Fin n) :=
  SimpleGraph.cycleGraph m □ SimpleGraph.cycleGraph n

private lemma cycleGraph_adj_iff_pathGraph_or_wrap {n : ℕ} (hn : 3 ≤ n) {a b : Fin n} :
    (SimpleGraph.cycleGraph n).Adj a b ↔
      (SimpleGraph.pathGraph n).Adj a b ∨
        (a.val = 0 ∧ b.val = n - 1) ∨ (b.val = 0 ∧ a.val = n - 1) := by
  have hsub : ∀ x y : Fin n, (x - y).val = 1 ↔
      y.val + 1 = x.val ∨ (x.val = 0 ∧ y.val = n - 1) := by
    intro x y
    rcases le_or_gt y x with hyx | hxy
    · rw [Fin.sub_val_of_le hyx]
      have hyx' : y.val ≤ x.val := hyx
      omega
    · have hxy' : x.val < y.val := hxy
      have hval : (x - y).val = n - y.val + x.val := by
        rw [Fin.coe_sub_iff_lt.mpr hxy]
        omega
      rw [hval]
      omega
  rw [cycleGraph_adj', hsub a b, hsub b a, pathGraph_adj]
  tauto

/-- For $n \ge 3$, `cylindricGridGraph m n` is obtained from `gridGraph m n` by adding the
row-wraparound edges between column `0` and column `n - 1` in each row. -/
lemma cylindricGridGraph_adj_iff_of_three_le {m n : ℕ} (hn : 3 ≤ n) {u v : Fin m × Fin n} :
    (cylindricGridGraph m n).Adj u v ↔
      (gridGraph m n).Adj u v ∨
        (u.1 = v.1 ∧ ((u.2.val = 0 ∧ v.2.val = n - 1) ∨ (v.2.val = 0 ∧ u.2.val = n - 1))) := by
  rw [cylindricGridGraph, gridGraph, boxProd_adj, boxProd_adj,
    cycleGraph_adj_iff_pathGraph_or_wrap hn]
  tauto

/-- For $m \ge 3$, `toroidalGridGraph m n` is obtained from `cylindricGridGraph m n` by adding
the column-wraparound edges between row `0` and row `m - 1` in each column. -/
lemma toroidalGridGraph_adj_iff_of_three_le {m n : ℕ} (hm : 3 ≤ m) {u v : Fin m × Fin n} :
    (toroidalGridGraph m n).Adj u v ↔
      (cylindricGridGraph m n).Adj u v ∨
        (u.2 = v.2 ∧ ((u.1.val = 0 ∧ v.1.val = m - 1) ∨ (v.1.val = 0 ∧ u.1.val = m - 1))) := by
  rw [toroidalGridGraph, cylindricGridGraph, boxProd_adj, boxProd_adj,
    cycleGraph_adj_iff_pathGraph_or_wrap hm]
  tauto

/-! ### Induced Subgraph Embeddings and Isomorphisms -/

private def pathOneBoxProdIso {V : Type*} (G : SimpleGraph V) :
    (SimpleGraph.pathGraph 1 □ G) ≃g G where
  toFun u := u.2
  invFun v := (0, v)
  left_inv u := Prod.ext (Subsingleton.elim 0 u.1) rfl
  right_inv _ := rfl
  map_rel_iff' {u w} := by
    have hfst : u.1 = w.1 := Subsingleton.elim u.1 w.1
    rw [Equiv.coe_fn_mk, boxProd_adj]
    simp [hfst]

/-- Graph isomorphism $\mathrm{Gr}_{1,n} \simeq P_n$. -/
def gridGraphOneIso (n : ℕ) : gridGraph 1 n ≃g SimpleGraph.pathGraph n :=
  pathOneBoxProdIso (SimpleGraph.pathGraph n)

/-- Forward evaluation of `gridGraphOneIso`. -/
@[simp] lemma gridGraphOneIso_apply {n : ℕ} (u : Fin 1 × Fin n) :
    gridGraphOneIso n u = u.2 := by
  rw [gridGraphOneIso, pathOneBoxProdIso]; rfl

/-- Inverse evaluation of `gridGraphOneIso`. -/
@[simp] lemma gridGraphOneIso_symm_apply {n : ℕ} (v : Fin n) :
    (gridGraphOneIso n).symm v = (0, v) := by
  rw [gridGraphOneIso, pathOneBoxProdIso]; rfl

/-- Graph isomorphism $\mathrm{CGr}_{1,n} \simeq C_n$. -/
def cylindricGridGraphOneIso (n : ℕ) : cylindricGridGraph 1 n ≃g SimpleGraph.cycleGraph n :=
  pathOneBoxProdIso (SimpleGraph.cycleGraph n)

/-- Forward evaluation of `cylindricGridGraphOneIso`. -/
@[simp] lemma cylindricGridGraphOneIso_apply {n : ℕ} (u : Fin 1 × Fin n) :
    cylindricGridGraphOneIso n u = u.2 := by
  rw [cylindricGridGraphOneIso, pathOneBoxProdIso]; rfl

/-- Inverse evaluation of `cylindricGridGraphOneIso`. -/
@[simp] lemma cylindricGridGraphOneIso_symm_apply {n : ℕ} (v : Fin n) :
    (cylindricGridGraphOneIso n).symm v = (0, v) := by
  rw [cylindricGridGraphOneIso, pathOneBoxProdIso]; rfl

/-- Transpose isomorphism $\mathrm{Gr}_{m,n} \simeq \mathrm{Gr}_{n,m}$ swapping coordinates. -/
def gridGraphSwapIso (m n : ℕ) : gridGraph m n ≃g gridGraph n m :=
  SimpleGraph.boxProdComm (SimpleGraph.pathGraph m) (SimpleGraph.pathGraph n)

/-- Forward evaluation of `gridGraphSwapIso`. -/
@[simp] lemma gridGraphSwapIso_apply {m n : ℕ} (u : Fin m × Fin n) :
    gridGraphSwapIso m n u = u.swap := by
  rw [gridGraphSwapIso]; rfl

/-- Inverse evaluation of `gridGraphSwapIso`. -/
@[simp] lemma gridGraphSwapIso_symm_apply {m n : ℕ} (v : Fin n × Fin m) :
    (gridGraphSwapIso m n).symm v = v.swap := by
  rw [gridGraphSwapIso]; rfl

/-- Induced subgraph embedding $P_m \hookrightarrow P_{m'}$ for $m \le m'$ via `Fin.castLE`. -/
def pathGraphEmbedLe {m m' : ℕ} (hm : m ≤ m') :
    SimpleGraph.pathGraph m ↪g SimpleGraph.pathGraph m' where
  toEmbedding := ⟨Fin.castLE hm, Fin.castLE_injective hm⟩
  map_rel_iff' {u v} := by
    simp only [Function.Embedding.coeFn_mk, pathGraph_adj, Fin.val_castLE]

/-- Coordinate evaluation of `pathGraphEmbedLe`. -/
@[simp] lemma pathGraphEmbedLe_apply {m m' : ℕ} (hm : m ≤ m') (u : Fin m) :
    pathGraphEmbedLe hm u = Fin.castLE hm u := by
  rw [pathGraphEmbedLe]; rfl

/-- Induced subgraph embedding $P_n \hookrightarrow C_{n'}$ for $n < n'$ via `Fin.castLE`. -/
def pathEmbedCycle {n n' : ℕ} (hn : n < n') :
    SimpleGraph.pathGraph n ↪g SimpleGraph.cycleGraph n' where
  toEmbedding := ⟨Fin.castLE hn.le, Fin.castLE_injective hn.le⟩
  map_rel_iff' {u v} := by
    simp only [Function.Embedding.coeFn_mk]
    rcases n with _ | _ | n₀
    · exact u.elim0
    · have huv : u = v := Fin.ext (by omega)
      subst huv
      simp
    · have hn' : 3 ≤ n' := by omega
      rw [cycleGraph_adj_iff_pathGraph_or_wrap hn', pathGraph_adj, pathGraph_adj]
      simp only [Fin.val_castLE]
      omega

/-- Coordinate evaluation of `pathEmbedCycle`. -/
@[simp] lemma pathEmbedCycle_apply {n n' : ℕ} (hn : n < n') (u : Fin n) :
    pathEmbedCycle hn u = Fin.castLE hn.le u := by
  rw [pathEmbedCycle]; rfl

private def boxProdEmbed {α α' β β' : Type*}
    {G : SimpleGraph α} {G' : SimpleGraph α'} {H : SimpleGraph β} {H' : SimpleGraph β'}
    (f : G ↪g G') (g : H ↪g H') : (G □ H) ↪g (G' □ H') where
  toFun u := (f u.1, g u.2)
  inj' u v h := Prod.ext (f.injective (Prod.mk.inj h).1) (g.injective (Prod.mk.inj h).2)
  map_rel_iff' {u v} := by
    change (G' □ H').Adj (f u.1, g u.2) (f v.1, g v.2) ↔ (G □ H).Adj u v
    rw [boxProd_adj, boxProd_adj, f.map_rel_iff, g.map_rel_iff,
      f.injective.eq_iff, g.injective.eq_iff]

/-- Induced subgraph embedding $\mathrm{Gr}_{m,n} \hookrightarrow \mathrm{Gr}_{m',n'}$ for
$m \le m'$ and $n \le n'$. -/
def gridGraphEmbed {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n') :
    gridGraph m n ↪g gridGraph m' n' :=
  boxProdEmbed (pathGraphEmbedLe hm) (pathGraphEmbedLe hn)

/-- Coordinate evaluation of `gridGraphEmbed`. -/
@[simp] lemma gridGraphEmbed_apply {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (u : Fin m × Fin n) :
    gridGraphEmbed hm hn u = (Fin.castLE hm u.1, Fin.castLE hn u.2) := by
  rw [gridGraphEmbed, boxProdEmbed, pathGraphEmbedLe, pathGraphEmbedLe]; rfl

/-- Induced subgraph embedding $\mathrm{CGr}_{m,n} \hookrightarrow \mathrm{CGr}_{m',n}$ along
rows for $m \le m'$. -/
def cylindricGridGraphEmbedRows {m m' n : ℕ} (hm : m ≤ m') :
    cylindricGridGraph m n ↪g cylindricGridGraph m' n :=
  boxProdEmbed (pathGraphEmbedLe hm) (RelEmbedding.refl _)

/-- Coordinate evaluation of `cylindricGridGraphEmbedRows`. -/
@[simp] lemma cylindricGridGraphEmbedRows_apply {m m' n : ℕ} (hm : m ≤ m')
    (u : Fin m × Fin n) :
    cylindricGridGraphEmbedRows hm u = (Fin.castLE hm u.1, u.2) := by
  rw [cylindricGridGraphEmbedRows, boxProdEmbed, pathGraphEmbedLe]; rfl

/-- Induced subgraph embedding $\mathrm{Pr}_n \hookrightarrow \mathrm{CGr}_{m,n}$ for
$2 \le m$. -/
def prismEmbedCylindric {m n : ℕ} (hm : 2 ≤ m) :
    prismGraph n ↪g cylindricGridGraph m n :=
  cylindricGridGraphEmbedRows hm

/-- Coordinate evaluation of `prismEmbedCylindric`. -/
@[simp] lemma prismEmbedCylindric_apply {m n : ℕ} (hm : 2 ≤ m) (u : Fin 2 × Fin n) :
    prismEmbedCylindric hm u = (Fin.castLE hm u.1, u.2) := by
  rw [prismEmbedCylindric, cylindricGridGraphEmbedRows_apply]

/-- Induced subgraph embedding $\mathrm{Gr}_{m,n} \hookrightarrow \mathrm{CGr}_{m',n'}$ for
$m \le m'$ and $n < n'$. -/
def gridEmbedCylindric {m n m' n' : ℕ} (hm : m ≤ m') (hn : n < n') :
    gridGraph m n ↪g cylindricGridGraph m' n' :=
  boxProdEmbed (pathGraphEmbedLe hm) (pathEmbedCycle hn)

/-- Coordinate evaluation of `gridEmbedCylindric`. -/
@[simp] lemma gridEmbedCylindric_apply {m n m' n' : ℕ} (hm : m ≤ m') (hn : n < n')
    (u : Fin m × Fin n) :
    gridEmbedCylindric hm hn u = (Fin.castLE hm u.1, Fin.castLE hn.le u.2) := by
  rw [gridEmbedCylindric, boxProdEmbed, pathGraphEmbedLe, pathEmbedCycle]; rfl

/-- Induced subgraph embedding $\mathrm{CGr}_{m,n} \hookrightarrow \mathrm{TGr}_{m',n}$ for
$m < m'$. -/
def cylindricEmbedToroidal {m m' n : ℕ} (hm : m < m') :
    cylindricGridGraph m n ↪g toroidalGridGraph m' n :=
  boxProdEmbed (pathEmbedCycle hm) (RelEmbedding.refl _)

/-- Coordinate evaluation of `cylindricEmbedToroidal`. -/
@[simp] lemma cylindricEmbedToroidal_apply {m m' n : ℕ} (hm : m < m') (u : Fin m × Fin n) :
    cylindricEmbedToroidal hm u = (Fin.castLE hm.le u.1, u.2) := by
  rw [cylindricEmbedToroidal, boxProdEmbed, pathEmbedCycle]; rfl

/-! ### Contiguous Two-Letter Occurrence Factors and Edge-Occurrence Inequalities -/

/-- The `i`-th (0-indexed) occurrence of `x` in `w` is immediately followed by the `j`-th
(0-indexed) occurrence of `y`, forming a contiguous two-letter factor $x^{i+1} y^{j+1}$. -/
def HasOccFactor {V : Type*} (w : List V) (x : V) (i : ℕ) (y : V) (j : ℕ) : Prop :=
  i < SimpleGraph.letterCount w x ∧
    j < SimpleGraph.letterCount w y ∧
    SimpleGraph.occPos w x i + 1 = SimpleGraph.occPos w y j

/-- Definitional unfolding of `HasOccFactor`. -/
lemma hasOccFactor_def {V : Type*} (w : List V) (x : V) (i : ℕ) (y : V) (j : ℕ) :
    HasOccFactor w x i y j ↔
      i < SimpleGraph.letterCount w x ∧
        j < SimpleGraph.letterCount w y ∧
        SimpleGraph.occPos w x i + 1 = SimpleGraph.occPos w y j := by
  rw [HasOccFactor]

/-- Characterization of `HasOccFactor` via `List.count` when `[DecidableEq V]` is available. -/
@[simp] lemma hasOccFactor_iff_count {V : Type*} [DecidableEq V]
    (w : List V) (x : V) (i : ℕ) (y : V) (j : ℕ) :
    HasOccFactor w x i y j ↔
      i < w.count x ∧ j < w.count y ∧
        SimpleGraph.occPos w x i + 1 = SimpleGraph.occPos w y j := by
  simp [HasOccFactor]

/-- Multiplicity bound on `x` from `HasOccFactor w x i y j`. -/
lemma HasOccFactor.left_lt_count {V : Type*} [DecidableEq V]
    {w : List V} {x y : V} {i j : ℕ} (h : HasOccFactor w x i y j) :
    i < w.count x :=
  (hasOccFactor_iff_count w x i y j).mp h |>.1

/-- Multiplicity bound on `y` from `HasOccFactor w x i y j`. -/
lemma HasOccFactor.right_lt_count {V : Type*} [DecidableEq V]
    {w : List V} {x y : V} {i j : ℕ} (h : HasOccFactor w x i y j) :
    j < w.count y :=
  (hasOccFactor_iff_count w x i y j).mp h |>.2.1

/-- Adjacent occurrence-position identity from `HasOccFactor w x i y j`. -/
lemma HasOccFactor.occPos_eq {V : Type*}
    {w : List V} {x y : V} {i j : ℕ} (h : HasOccFactor w x i y j) :
    SimpleGraph.occPos w x i + 1 = SimpleGraph.occPos w y j :=
  h.2.2

/-- Strict occurrence-position inequality from `HasOccFactor w x i y j`. -/
lemma HasOccFactor.occPos_lt {V : Type*}
    {w : List V} {x y : V} {i j : ℕ} (h : HasOccFactor w x i y j) :
    SimpleGraph.occPos w x i < SimpleGraph.occPos w y j := by
  have heq := h.occPos_eq
  omega

/-- Every `HasOccFactor w x i y j` witnesses that `[x, y]` is a contiguous infix of `w`. -/
lemma HasOccFactor.isInfix {V : Type*}
    {w : List V} {x y : V} {i j : ℕ} (h : HasOccFactor w x i y j) :
    [x, y] <:+: w := by
  classical
  obtain ⟨hi, hj, hpos⟩ := (hasOccFactor_iff_count w x i y j).mp h
  set p := SimpleGraph.occPos w x i
  have hp1 : p + 1 < w.length := hpos ▸ SimpleGraph.occPos_lt_length_iff.mpr hj
  have hp0 : p < w.length := Nat.lt_of_succ_lt hp1
  have hwx : w[p]'hp0 = x := SimpleGraph.getElem_occPos hi
  have hwy : w[p + 1]'hp1 = y := by
    have hget := SimpleGraph.getElem_occPos hj
    simpa [← hpos] using hget
  refine ⟨w.take p, w.drop (p + 2), ?_⟩
  have hdrop0 : w.drop p = x :: w.drop (p + 1) := by
    rw [List.drop_eq_getElem_cons hp0, hwx]
  have hdrop1 : w.drop (p + 1) = y :: w.drop (p + 2) := by
    rw [List.drop_eq_getElem_cons hp1, hwy]
  calc
    w.take p ++ [x, y] ++ w.drop (p + 2)
        = w.take p ++ (x :: y :: w.drop (p + 2)) := by simp
    _ = w.take p ++ w.drop p := by rw [hdrop0, hdrop1]
    _ = w := List.take_append_drop p w

/-- Splitting criterion for `HasOccFactor` from an explicit decomposition `w = u ++ x :: y :: v`. -/
lemma hasOccFactor_of_eq_append {V : Type*} [DecidableEq V]
    {w u v : List V} {x y : V} {i j : ℕ}
    (hw : w = u ++ x :: y :: v) (hi : u.count x = i) (hj : (u ++ [x]).count y = j) :
    HasOccFactor w x i y j := by
  subst hw
  rw [hasOccFactor_iff_count]
  have hcntx : i < (u ++ x :: y :: v).count x := by
    rw [List.count_append, List.count_cons_self]
    omega
  have hcnty : j < (u ++ x :: y :: v).count y := by
    have heq : u ++ x :: y :: v = (u ++ [x]) ++ y :: v := by simp
    rw [heq, List.count_append, List.count_cons_self]
    omega
  refine ⟨hcntx, hcnty, ?_⟩
  have hposx : SimpleGraph.occPos (u ++ x :: y :: v) x i = u.length := by
    rw [SimpleGraph.occPos_append_right (by omega), hi, Nat.sub_self,
      SimpleGraph.occPos_cons_zero, Nat.add_zero]
  have hposy : SimpleGraph.occPos (u ++ x :: y :: v) y j = u.length + 1 := by
    have heq : u ++ x :: y :: v = (u ++ [x]) ++ y :: v := by simp
    rw [heq, SimpleGraph.occPos_append_right (by omega), hj, Nat.sub_self,
      SimpleGraph.occPos_cons_zero, List.length_append, List.length_singleton, Nat.add_zero]
  omega

/-- If an occurrence $u^{a+1}$ precedes $y^{c+1}$, $z^{b+1} y^{c+1}$ is a contiguous two-letter
factor, and $(u, a) \ne (z, b)$, then $u^{a+1}$ strictly precedes $z^{b+1}$. -/
lemma occPos_lt_of_lt_of_hasOccFactor {V : Type*} [DecidableEq V]
    {w : List V} {u z y : V} {a b c : ℕ}
    (hu : a < w.count u) (hzy : HasOccFactor w z b y c)
    (huy : SimpleGraph.occPos w u a < SimpleGraph.occPos w y c)
    (huz : ¬(u = z ∧ a = b)) :
    SimpleGraph.occPos w u a < SimpleGraph.occPos w z b := by
  have hb : b < w.count z := hzy.left_lt_count
  have hpos : SimpleGraph.occPos w z b + 1 = SimpleGraph.occPos w y c := hzy.occPos_eq
  have hle : SimpleGraph.occPos w u a ≤ SimpleGraph.occPos w z b := by omega
  rcases eq_or_lt_of_le hle with heq | hlt
  · exfalso
    have hlen : SimpleGraph.occPos w u a < w.length :=
      SimpleGraph.occPos_lt_length_iff.mpr hu
    have hwu : w[SimpleGraph.occPos w u a]'hlen = u := SimpleGraph.getElem_occPos hu
    have hwz : w[SimpleGraph.occPos w u a]'hlen = z := by
      have hget := SimpleGraph.getElem_occPos hb
      simpa [← heq] using hget
    have hequz : u = z := hwu.symm.trans hwz
    subst hequz
    have hab : a = b := by
      rcases lt_trichotomy a b with hltab | rfl | hgtab
      · exact absurd heq (ne_of_lt (SimpleGraph.occPos_strictMono hltab hb))
      · rfl
      · exact absurd heq.symm (ne_of_lt (SimpleGraph.occPos_strictMono hgtab hu))
    exact huz ⟨rfl, hab⟩
  · exact hlt

/-- Symmetric occurrence-interleaving inequality along an edge of a represented graph: if `x` and
`y` are adjacent in `G` and `w` represents `G`, then $y^i < x^{i+1}$ and $x^i < y^{i+1}$ (0-indexed)
whenever both `(i + 1)`-st occurrences exist. -/
theorem occPos_gt_pred_of_adj {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : List V} (hw : G.Represents w)
    {x y : V} (hadj : G.Adj x y) {i : ℕ}
    (hxi : i + 1 < w.count x) (hyi : i + 1 < w.count y) :
    SimpleGraph.occPos w y i < SimpleGraph.occPos w x (i + 1) ∧
      SimpleGraph.occPos w x i < SimpleGraph.occPos w y (i + 1) :=
  ⟨hw.occPos_lt_succ hadj hxi, hw.occPos_lt_succ hadj.symm hyi⟩

/-! ### Row Subwords -/

/-- Projection of a grid word `w : List (Fin m × Fin n)` onto row `r : Fin m`, keeping column
coordinates in order of appearance. -/
def rowSubword {m n : ℕ} (w : List (Fin m × Fin n)) (r : Fin m) : List (Fin n) :=
  (w.filter (fun p ↦ p.1 == r)).map Prod.snd

/-- Definitional unfolding of `rowSubword`. -/
lemma rowSubword_def {m n : ℕ} (w : List (Fin m × Fin n)) (r : Fin m) :
    rowSubword w r = (w.filter (fun p ↦ p.1 == r)).map Prod.snd := by
  rw [rowSubword]

/-- `rowSubword` of the empty word is empty. -/
@[simp] lemma rowSubword_nil {m n : ℕ} (r : Fin m) :
    rowSubword ([] : List (Fin m × Fin n)) r = [] := by
  rw [rowSubword]; rfl

/-- `rowSubword` on a `cons` cell keeps `p.2` iff `p.1 = r`. -/
@[simp] lemma rowSubword_cons {m n : ℕ} (p : Fin m × Fin n) (w : List (Fin m × Fin n))
    (r : Fin m) :
    rowSubword (p :: w) r = if p.1 = r then p.2 :: rowSubword w r else rowSubword w r := by
  rw [rowSubword_def, List.filter_cons]
  by_cases h : p.1 = r <;> simp [h, rowSubword_def]

/-- `rowSubword` distributes over list concatenation. -/
@[simp] lemma rowSubword_append {m n : ℕ} (w₁ w₂ : List (Fin m × Fin n)) (r : Fin m) :
    rowSubword (w₁ ++ w₂) r = rowSubword w₁ r ++ rowSubword w₂ r := by
  rw [rowSubword_def, List.filter_append, List.map_append, ← rowSubword_def, ← rowSubword_def]

/-- `rowSubword` commutes with `List.flatMap`. -/
@[simp] lemma rowSubword_flatMap {α : Type*} {m n : ℕ} (l : List α)
    (f : α → List (Fin m × Fin n)) (r : Fin m) :
    rowSubword (l.flatMap f) r = l.flatMap (fun a ↦ rowSubword (f a) r) := by
  induction l with
  | nil => simp
  | cons a as ih => rw [List.flatMap_cons, rowSubword_append, ih, List.flatMap_cons]

/-- `rowSubword` on a single-row lift `l.map (Prod.mk r)` recovers `l`. -/
@[simp] lemma rowSubword_map_prodMk_self {m n : ℕ} (l : List (Fin n)) (r : Fin m) :
    rowSubword (l.map (Prod.mk r)) r = l := by
  induction l with
  | nil => simp
  | cons c cs ih => simp [ih]

/-- `rowSubword` on a distinct-row lift `l.map (Prod.mk r')` (`r' ≠ r`) is empty. -/
lemma rowSubword_map_prodMk_of_ne {m n : ℕ} (l : List (Fin n)) {r' r : Fin m} (h : r' ≠ r) :
    rowSubword (l.map (Prod.mk r')) r = [] := by
  induction l with
  | nil => simp
  | cons c cs ih => simp [h, ih]

private lemma map_prodMk_rowSubword {m n : ℕ} (w : List (Fin m × Fin n)) (r : Fin m) :
    (rowSubword w r).map (Prod.mk r) = w.filter (fun p ↦ p.1 == r) := by
  induction w with
  | nil => simp
  | cons p ws ih =>
    rcases p with ⟨r', c⟩
    rw [rowSubword_cons, List.filter_cons]
    by_cases hr : r' = r
    · subst hr
      simp [ih]
    · simp [hr, ih]

/-- Membership in `rowSubword w r` is equivalent to membership of `(r, c)` in `w`. -/
@[simp] lemma mem_rowSubword_iff {m n : ℕ} {w : List (Fin m × Fin n)} {r : Fin m} {c : Fin n} :
    c ∈ rowSubword w r ↔ (r, c) ∈ w := by
  rw [rowSubword_def, List.mem_map]
  constructor
  · rintro ⟨⟨r', c'⟩, hmem, rfl⟩
    rw [List.mem_filter, beq_iff_eq] at hmem
    exact hmem.2 ▸ hmem.1
  · intro hmem
    exact ⟨(r, c), List.mem_filter.mpr ⟨hmem, by simp⟩, rfl⟩

/-- Letter multiplicity of `c` in `rowSubword w r` equals the multiplicity of `(r, c)` in `w`. -/
@[simp] lemma count_rowSubword {m n : ℕ} (w : List (Fin m × Fin n)) (r : Fin m) (c : Fin n) :
    (rowSubword w r).count c = w.count (r, c) := by
  induction w with
  | nil => simp
  | cons p ws ih =>
    rcases p with ⟨r', c'⟩
    rw [rowSubword_cons]
    by_cases hr : r' = r
    · subst hr
      simp [List.count_cons, ih]
    · have hne : (r', c') ≠ (r, c) := fun h ↦ hr (congrArg Prod.fst h)
      simp [hr, ih, hne]

/-- Two columns `a, b` alternate in `rowSubword w r` iff `(r, a)` and `(r, b)` alternate in `w`. -/
@[simp] lemma alternatesIn_rowSubword_iff {m n : ℕ} {w : List (Fin m × Fin n)} {r : Fin m}
    {a b : Fin n} :
    SimpleGraph.AlternatesIn (rowSubword w r) a b ↔
      SimpleGraph.AlternatesIn w (r, a) (r, b) := by
  rw [← SimpleGraph.alternatesIn_map_iff (Prod.mk_right_injective r) a b,
    map_prodMk_rowSubword, SimpleGraph.alternatesIn_filter_iff (by simp) (by simp)]

/-- Relative order of occurrences within row `r` matches relative order in `w`. -/
lemma occPos_rowSubword_lt_iff {m n : ℕ} {w : List (Fin m × Fin n)} {r : Fin m}
    {a b : Fin n} {c d : ℕ} :
    SimpleGraph.occPos (rowSubword w r) a c < SimpleGraph.occPos (rowSubword w r) b d ↔
      SimpleGraph.occPos w (r, a) c < SimpleGraph.occPos w (r, b) d := by
  rw [← SimpleGraph.occPos_map (Prod.mk_right_injective r) a c,
    ← SimpleGraph.occPos_map (Prod.mk_right_injective r) b d,
    map_prodMk_rowSubword, SimpleGraph.occPos_filter_lt_iff (by simp) (by simp)]

/-! ### 3-Uniform Path Base Word `pathWord` -/

/-- The 3-uniform word $W$ over $\mathrm{Fin}\,n$ ($n \ge 3$) representing the path graph $P_n$:
$$W = x_1^1 x_2^1 x_1^2\, x_3^1 x_2^2 x_1^3\, x_4^1 x_3^2 x_2^3 \dots
  x_n^1 x_{n-1}^2 x_{n-2}^3\, x_n^2 x_{n-1}^3 x_n^3$$
(0-indexed on $\mathrm{Fin}\,n$, returning `[]` when $n < 3$). -/
def pathWord (n : ℕ) : List (Fin n) :=
  if hn : 3 ≤ n then
    [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] ++
      (List.range (n - 2)).flatMap (fun d ↦
        if hd : d + 2 < n then
          [⟨d + 2, hd⟩, ⟨d + 1, by omega⟩, ⟨d, by omega⟩]
        else []) ++
      [⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩]
  else []

/-- Definitional unfolding of `pathWord`. -/
lemma pathWord_def (n : ℕ) :
    pathWord n =
      if hn : 3 ≤ n then
        [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] ++
          (List.range (n - 2)).flatMap (fun d ↦
            if hd : d + 2 < n then
              [⟨d + 2, hd⟩, ⟨d + 1, by omega⟩, ⟨d, by omega⟩]
            else []) ++
          [⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩]
      else [] := by
  rw [pathWord]

private def pathPrefixMid (n : ℕ) (hn : 3 ≤ n) (m : ℕ) : List (Fin n) :=
  [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] ++
    (List.range m).flatMap (fun d ↦
      if hd : d + 2 < n then
        [⟨d + 2, hd⟩, ⟨d + 1, by omega⟩, ⟨d, by omega⟩]
      else [])

private lemma pathPrefixMid_zero {n : ℕ} (hn : 3 ≤ n) :
    pathPrefixMid n hn 0 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] :=
  rfl

private lemma pathPrefixMid_succ {n : ℕ} (hn : 3 ≤ n) {m : ℕ} (hm : m + 1 ≤ n - 2) :
    pathPrefixMid n hn (m + 1) =
      pathPrefixMid n hn m ++ [⟨m + 2, by omega⟩, ⟨m + 1, by omega⟩, ⟨m, by omega⟩] := by
  simp only [pathPrefixMid, List.range_succ, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc]
  split_ifs with h
  · rfl
  · omega

private lemma length_pathPrefixMid {n : ℕ} (hn : 3 ≤ n) :
    ∀ {m : ℕ}, m ≤ n - 2 → (pathPrefixMid n hn m).length = 3 * m + 3
  | 0, _ => rfl
  | m + 1, hm => by
    rw [pathPrefixMid_succ hn hm, List.length_append, length_pathPrefixMid hn (by omega)]
    simp
    omega

private lemma count_pathPrefixMid {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    ∀ {m : ℕ}, m ≤ n - 2 →
      (pathPrefixMid n hn m).count v =
        if v.val < m then 3
        else if v.val = m then 2
        else if v.val = m + 1 then 1
        else 0
  | 0, _ => by
    rw [pathPrefixMid_zero]
    simp only [List.count_cons, List.count_nil, Fin.ext_iff, beq_iff_eq]
    split_ifs <;> omega
  | m + 1, hm => by
    rw [pathPrefixMid_succ hn hm, List.count_append, count_pathPrefixMid hn v (by omega)]
    simp only [List.count_cons, List.count_nil, Fin.ext_iff, beq_iff_eq]
    split_ifs <;> omega

private lemma occPos_pathPrefixMid_zero {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    ∀ {m : ℕ}, m ≤ n - 2 → v.val ≤ m + 1 →
      SimpleGraph.occPos (pathPrefixMid n hn m) v 0 =
        if v.val = 0 then 0 else if v.val = 1 then 1 else 3 * v.val - 3
  | 0, _, hv => by
    rw [pathPrefixMid_zero]
    rcases (by omega : v.val = 0 ∨ v.val = 1) with hv0 | hv1
    · have hv' : v = ⟨0, by omega⟩ := Fin.ext hv0
      rw [hv']
      simp [SimpleGraph.occPos_cons_zero]
    · have hv' : v = ⟨1, by omega⟩ := Fin.ext hv1
      have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      rw [hv']
      simp [SimpleGraph.occPos_cons_ne hne, SimpleGraph.occPos_cons_zero]
  | m + 1, hm, hv => by
    rw [pathPrefixMid_succ hn hm]
    rcases (by omega : v.val ≤ m + 1 ∨ v.val = m + 2) with hle | heq
    · have hcnt : 0 < (pathPrefixMid n hn m).count v := by
        rw [count_pathPrefixMid hn v (by omega)]
        split_ifs <;> omega
      rw [SimpleGraph.occPos_append_left hcnt]
      exact occPos_pathPrefixMid_zero hn v (by omega) hle
    · have hcnt : (pathPrefixMid n hn m).count v = 0 := by
        rw [count_pathPrefixMid hn v (by omega)]
        split_ifs <;> omega
      have hv' : v = ⟨m + 2, by omega⟩ := Fin.ext heq
      rw [SimpleGraph.occPos_append_right (by omega), length_pathPrefixMid hn (by omega),
        hcnt, Nat.sub_zero, hv', SimpleGraph.occPos_cons_zero]
      dsimp only
      split_ifs <;> omega

private lemma occPos_pathPrefixMid_one {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    ∀ {m : ℕ}, m ≤ n - 2 → v.val ≤ m →
      SimpleGraph.occPos (pathPrefixMid n hn m) v 1 =
        if v.val = 0 then 2 else 3 * v.val + 1
  | 0, _, hv => by
    rw [pathPrefixMid_zero]
    have hv0 : v.val = 0 := by omega
    have hv' : v = ⟨0, by omega⟩ := Fin.ext hv0
    have hne : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
    rw [hv']
    simp [SimpleGraph.occPos_cons_succ, SimpleGraph.occPos_cons_ne hne,
      SimpleGraph.occPos_cons_zero]
  | m + 1, hm, hv => by
    rw [pathPrefixMid_succ hn hm]
    rcases (by omega : v.val ≤ m ∨ v.val = m + 1) with hle | heq
    · have hcnt : 1 < (pathPrefixMid n hn m).count v := by
        rw [count_pathPrefixMid hn v (by omega)]
        split_ifs <;> omega
      rw [SimpleGraph.occPos_append_left hcnt]
      exact occPos_pathPrefixMid_one hn v (by omega) hle
    · have hcnt : (pathPrefixMid n hn m).count v = 1 := by
        rw [count_pathPrefixMid hn v (by omega)]
        split_ifs <;> omega
      have hne : (⟨m + 2, by omega⟩ : Fin n) ≠ v := by simp [Fin.ext_iff]; omega
      have heqv : (⟨m + 1, by omega⟩ : Fin n) = v := Fin.ext heq.symm
      rw [SimpleGraph.occPos_append_right (by omega), length_pathPrefixMid hn (by omega),
        hcnt, Nat.sub_self, SimpleGraph.occPos_cons_ne hne, heqv,
        SimpleGraph.occPos_cons_zero, ite_eq_right_iff.mpr (by omega)]
      omega

private lemma occPos_pathPrefixMid_two {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    ∀ {m : ℕ}, m ≤ n - 2 → v.val < m →
      SimpleGraph.occPos (pathPrefixMid n hn m) v 2 = 3 * v.val + 5
  | 0, _, hv => by omega
  | m + 1, hm, hv => by
    rw [pathPrefixMid_succ hn hm]
    rcases (by omega : v.val < m ∨ v.val = m) with hlt | heq
    · have hcnt : 2 < (pathPrefixMid n hn m).count v := by
        rw [count_pathPrefixMid hn v (by omega),
          ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
        omega
      rw [SimpleGraph.occPos_append_left hcnt]
      exact occPos_pathPrefixMid_two hn v (by omega) hlt
    · have hcnt : (pathPrefixMid n hn m).count v = 2 := by
        rw [count_pathPrefixMid hn v (by omega)]
        split_ifs <;> omega
      have hv' : v = ⟨m, by omega⟩ := Fin.ext heq
      have hne2 : (⟨m + 2, by omega⟩ : Fin n) ≠ ⟨m, by omega⟩ := by
        simp [Fin.ext_iff]
      have hne1 : (⟨m + 1, by omega⟩ : Fin n) ≠ ⟨m, by omega⟩ := by
        simp [Fin.ext_iff]
      rw [SimpleGraph.occPos_append_right (by omega), length_pathPrefixMid hn (by omega),
        hcnt, Nat.sub_self, hv', SimpleGraph.occPos_cons_ne hne2,
        SimpleGraph.occPos_cons_ne hne1, SimpleGraph.occPos_cons_zero]

private lemma pathWord_eq_append_suffix {n : ℕ} (hn : 3 ≤ n) :
    pathWord n =
      pathPrefixMid n hn (n - 2) ++
        [⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩] := by
  rw [pathWord_def]
  split_ifs
  rfl

/-- Length of `pathWord n` for $n \ge 3$ is $3n$. -/
lemma length_pathWord {n : ℕ} (hn : 3 ≤ n) : (pathWord n).length = 3 * n := by
  rw [pathWord_eq_append_suffix hn, List.length_append, length_pathPrefixMid hn le_rfl]
  simp
  omega

/-- Every vertex $v \in \mathrm{Fin}\,n$ appears exactly $3$ times in `pathWord n` for $n \ge 3$. -/
lemma count_pathWord {n : ℕ} (hn : 3 ≤ n) (v : Fin n) : (pathWord n).count v = 3 := by
  rw [pathWord_eq_append_suffix hn, List.count_append, count_pathPrefixMid hn v le_rfl]
  simp only [List.count_cons, List.count_nil, Fin.ext_iff, beq_iff_eq]
  split_ifs <;> omega

/-- Exact 0-indexed position of the first (`c = 0`) occurrence of `v` in `pathWord n`. -/
lemma occPos_pathWord_zero {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    SimpleGraph.occPos (pathWord n) v 0 =
      if v.val = 0 then 0 else if v.val = 1 then 1 else 3 * v.val - 3 := by
  rw [pathWord_eq_append_suffix hn]
  have hcnt : 0 < (pathPrefixMid n hn (n - 2)).count v := by
    rw [count_pathPrefixMid hn v le_rfl]
    split_ifs <;> omega
  rw [SimpleGraph.occPos_append_left hcnt]
  exact occPos_pathPrefixMid_zero hn v le_rfl (by omega)

/-- Exact 0-indexed position of the second (`c = 1`) occurrence of `v` in `pathWord n`. -/
lemma occPos_pathWord_one {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    SimpleGraph.occPos (pathWord n) v 1 =
      if v.val = 0 then 2 else if v.val ≤ n - 2 then 3 * v.val + 1 else 3 * n - 3 := by
  rw [pathWord_eq_append_suffix hn]
  rcases (by omega : v.val ≤ n - 2 ∨ v.val = n - 1) with hle | heq
  · have hcnt : 1 < (pathPrefixMid n hn (n - 2)).count v := by
      rw [count_pathPrefixMid hn v le_rfl]
      split_ifs <;> omega
    rw [SimpleGraph.occPos_append_left hcnt, occPos_pathPrefixMid_one hn v le_rfl hle]
    split_ifs <;> omega
  · have hcnt : (pathPrefixMid n hn (n - 2)).count v = 1 := by
      rw [count_pathPrefixMid hn v le_rfl]
      split_ifs <;> omega
    have hv' : v = ⟨n - 1, by omega⟩ := Fin.ext heq
    rw [SimpleGraph.occPos_append_right (by omega), length_pathPrefixMid hn le_rfl,
      hcnt, Nat.sub_self, hv', SimpleGraph.occPos_cons_zero]
    dsimp only
    split_ifs <;> omega

/-- Exact 0-indexed position of the third (`c = 2`) occurrence of `v` in `pathWord n`. -/
lemma occPos_pathWord_two {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    SimpleGraph.occPos (pathWord n) v 2 =
      if v.val ≤ n - 3 then 3 * v.val + 5
      else if v.val = n - 2 then 3 * n - 2
      else 3 * n - 1 := by
  rw [pathWord_eq_append_suffix hn]
  rcases (by omega : v.val ≤ n - 3 ∨ v.val = n - 2 ∨ v.val = n - 1) with hle | heq | heq
  · have hcnt : 2 < (pathPrefixMid n hn (n - 2)).count v := by
      rw [count_pathPrefixMid hn v le_rfl]
      split_ifs <;> omega
    rw [SimpleGraph.occPos_append_left hcnt, occPos_pathPrefixMid_two hn v le_rfl (by omega)]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
  · have hcnt : (pathPrefixMid n hn (n - 2)).count v = 2 := by
      rw [count_pathPrefixMid hn v le_rfl]
      split_ifs <;> omega
    have hv' : v = ⟨n - 2, by omega⟩ := Fin.ext heq
    have hne : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨n - 2, by omega⟩ := by
      simp [Fin.ext_iff]
      omega
    rw [SimpleGraph.occPos_append_right (by omega), length_pathPrefixMid hn le_rfl,
      hcnt, Nat.sub_self, hv', SimpleGraph.occPos_cons_ne hne, SimpleGraph.occPos_cons_zero]
    dsimp only
    split_ifs <;> omega
  · have hcnt : (pathPrefixMid n hn (n - 2)).count v = 1 := by
      rw [count_pathPrefixMid hn v le_rfl]
      split_ifs <;> omega
    have hv' : v = ⟨n - 1, by omega⟩ := Fin.ext heq
    have hne : (⟨n - 2, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
      simp [Fin.ext_iff]
      omega
    rw [SimpleGraph.occPos_append_right (by omega), length_pathPrefixMid hn le_rfl,
      hcnt, show 2 - 1 = 0 + 1 by rfl, hv', SimpleGraph.occPos_cons_succ,
      SimpleGraph.occPos_cons_ne hne, SimpleGraph.occPos_cons_zero]
    dsimp only
    split_ifs <;> omega

/-- Strict monotonicity of occurrence positions in `pathWord n` with respect to the vertex order:
for $u < v$ and $c \in \{0, 1, 2\}$, $u^{c+1} < v^{c+1}$. -/
theorem pathWord_prop_b {n : ℕ} (hn : 3 ≤ n) {u v : Fin n} (huv : u < v) {c : ℕ} (hc : c < 3) :
    SimpleGraph.occPos (pathWord n) u c < SimpleGraph.occPos (pathWord n) v c := by
  have huv' : u.val < v.val := huv
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl
  · rw [occPos_pathWord_zero hn u, occPos_pathWord_zero hn v]
    split_ifs <;> omega
  · rw [occPos_pathWord_one hn u, occPos_pathWord_one hn v]
    split_ifs <;> omega
  · rw [occPos_pathWord_two hn u, occPos_pathWord_two hn v]
    split_ifs <;> omega

/-- For $n \ge 3$ and $2 \le t \le \lfloor n / 2 \rfloor$, the third occurrence of $x_{2t-2}$
strictly precedes the second occurrence of $x_{2t}$ in `pathWord n` ($x_{2t-2}^3 < x_{2t}^2$). -/
theorem pathWord_prop_a {n t : ℕ} (hn : 3 ≤ n) (ht1 : 2 ≤ t) (ht2 : t ≤ n / 2) :
    SimpleGraph.occPos (pathWord n) ⟨2 * t - 3, by omega⟩ 2 <
      SimpleGraph.occPos (pathWord n) ⟨2 * t - 1, by omega⟩ 1 := by
  rw [occPos_pathWord_two hn, occPos_pathWord_one hn]
  dsimp only
  split_ifs <;> omega

/-- For $n \ge 3$ and $1 \le t < \lfloor n / 2 \rfloor$, `pathWord n` contains the contiguous
two-letter factor $x_{2t+1}^2 x_{2t}^3$. -/
theorem pathWord_hasOccFactor_odd {n t : ℕ} (hn : 3 ≤ n) (ht1 : 1 ≤ t) (ht2 : t < n / 2) :
    HasOccFactor (pathWord n) ⟨2 * t, by omega⟩ 1 ⟨2 * t - 1, by omega⟩ 2 := by
  rw [hasOccFactor_iff_count, count_pathWord hn, count_pathWord hn,
    occPos_pathWord_one hn, occPos_pathWord_two hn]
  refine ⟨by omega, by omega, ?_⟩
  dsimp only
  split_ifs <;> omega

/-- For $n \ge 3$, `pathWord n` contains the contiguous two-letter factor $x_n^2 x_{n-1}^3$. -/
theorem pathWord_hasOccFactor_last {n : ℕ} (hn : 3 ≤ n) :
    HasOccFactor (pathWord n) ⟨n - 1, by omega⟩ 1 ⟨n - 2, by omega⟩ 2 := by
  rw [hasOccFactor_iff_count, count_pathWord hn, count_pathWord hn,
    occPos_pathWord_one hn, occPos_pathWord_two hn]
  refine ⟨by omega, by omega, ?_⟩
  dsimp only
  split_ifs <;> omega

private lemma alternatesIn_pathWord_of_lt {n : ℕ} (hn : 3 ≤ n) {x y : Fin n} (hxy : x < y) :
    SimpleGraph.AlternatesIn (pathWord n) x y ↔ x.val + 1 = y.val := by
  have hne : x ≠ y := ne_of_lt hxy
  have hlt0 : SimpleGraph.occPos (pathWord n) x 0 < SimpleGraph.occPos (pathWord n) y 0 :=
    pathWord_prop_b hn hxy (by omega)
  have hlt1 : SimpleGraph.occPos (pathWord n) x 1 < SimpleGraph.occPos (pathWord n) y 1 :=
    pathWord_prop_b hn hxy (by omega)
  have hlt2 : SimpleGraph.occPos (pathWord n) x 2 < SimpleGraph.occPos (pathWord n) y 2 :=
    pathWord_prop_b hn hxy (by omega)
  have hstep1 :
      SimpleGraph.occPos (pathWord n) y 0 < SimpleGraph.occPos (pathWord n) x 1 ↔
        x.val + 1 = y.val := by
    have hxy' : x.val < y.val := hxy
    rw [occPos_pathWord_zero hn y, occPos_pathWord_one hn x]
    split_ifs <;> omega
  have hstep2 :
      x.val + 1 = y.val →
        SimpleGraph.occPos (pathWord n) y 1 < SimpleGraph.occPos (pathWord n) x 2 := by
    intro hsucc
    rw [occPos_pathWord_one hn y, occPos_pathWord_two hn x]
    split_ifs <;> omega
  rw [SimpleGraph.alternatesIn_iff_occPos_three (count_pathWord hn x) (count_pathWord hn y)]
  refine ⟨fun ⟨_, hord⟩ ↦ ?_, fun hsucc ↦ ⟨hne, Or.inl ⟨hlt0, hstep1.mpr hsucc, hlt1,
    hstep2 hsucc, hlt2⟩⟩⟩
  rcases hord with ⟨_, hy0x1, _⟩ | ⟨hy0x0, _⟩
  · exact hstep1.mp hy0x1
  · exact absurd hy0x0 (not_lt_of_gt hlt0)

/-- For $n \ge 3$, `pathWord n` represents the path graph `SimpleGraph.pathGraph n`. -/
theorem represents_pathWord {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.pathGraph n).Represents (pathWord n) := by
  rw [SimpleGraph.represents_def]
  refine ⟨fun v ↦ List.count_pos_iff.mp (by rw [count_pathWord hn]; omega), fun {x y} hxy ↦ ?_⟩
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · rw [alternatesIn_pathWord_of_lt hn hlt, pathGraph_adj]
    have hlt' : x.val < y.val := hlt
    omega
  · exact absurd rfl hxy
  · rw [SimpleGraph.alternatesIn_comm, alternatesIn_pathWord_of_lt hn hgt, pathGraph_adj]
    have hgt' : y.val < x.val := hgt
    omega

/-! ### Small-Case Grid Representation Numbers -/

/-- The $1 \times 1$ grid graph $\mathrm{Gr}_{1,1} \cong K_1$ has representation number $1$. -/
theorem repNumber_gridGraph_one_one : (gridGraph 1 1).repNumber = 1 := by
  have htop : gridGraph 1 1 = ⊤ := by
    ext u v
    have huv : u = v := Subsingleton.elim u v
    subst huv
    simp
  rw [htop]
  exact SimpleGraph.repNumber_top (Fin 1 × Fin 1)

/-- The $2 \times 1$ grid graph $\mathrm{Gr}_{2,1} \cong K_2$ has representation number $1$. -/
theorem repNumber_gridGraph_two_one : (gridGraph 2 1).repNumber = 1 := by
  have htop : gridGraph 2 1 = ⊤ := by
    ext u v
    have hsnd : u.2 = v.2 := Subsingleton.elim u.2 v.2
    rw [gridGraph, boxProd_adj, SimpleGraph.pathGraph_two_eq_top, top_adj, top_adj]
    simp [hsnd, Prod.ext_iff]
  rw [htop]
  exact SimpleGraph.repNumber_top (Fin 2 × Fin 1)

end Papers.arxiv_2507_16469
