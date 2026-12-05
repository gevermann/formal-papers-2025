module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Galvin, Emily McMillon, JD Nir,
   Amanda Redlich, "Long paths need not minimize $H$-colorings among trees", arXiv:2510.18770v1,
   https://arxiv.org/abs/2510.18770. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18770.Defs

import Mathlib.Data.Fintype.Prod

/-!
# Path-Like Tree Families, the Family $E_n$, and Double-Tree Homomorphism Scaling

This module formalizes the path-like graph families and tree homomorphism reductions of
`arXiv:2510.18770v1`: appending paths of length `n` to a designated vertex of a seed graph, the
explicit tree family $E_n$, graph isomorphisms identifying `pathAppend` from $P_1$ and $P_4$ with
$P_{n + 1}$, $P_{n + 4}$, and $E_{n + 4}$, and the exact factor-of-2 homomorphism scaling between
the root-looped target $\widehat{T}(x, y, z)$ and the simple double tree `doubleTxyz x y z` for all
source trees.

## Main declarations

* `Papers.arxiv_2510_18770.pathAppend`, `Papers.arxiv_2510_18770.pathAppendZeroIso`,
  `Papers.arxiv_2510_18770.pathAppendSuccIso`, `Papers.arxiv_2510_18770.isTree_pathAppend`:
  path-like graph extensions from a seed graph and preservation of the tree property.
* `Papers.arxiv_2510_18770.pathAppendPathOneIso`: isomorphism identifying the path-like family
  seeded at the 1-vertex path $P_1$ with all paths $P_{n + 1}$.
* `Papers.arxiv_2510_18770.enGraph`, `Papers.arxiv_2510_18770.pathAppendPathFourLeafIso`,
  `Papers.arxiv_2510_18770.pathAppendPathFourNonleafIso`,
  `Papers.arxiv_2510_18770.isTree_enGraph`: the $n$-vertex tree $E_n$ and its realization from
  an interior vertex of $P_4$.
* `Papers.arxiv_2510_18770.homCount_doubleTxyz_eq_two_mul`: for any source tree `G`, the number
  of homomorphisms from `G` into `doubleTxyz x y z` equals twice the number of homomorphisms into
  `TxyzHat x y z`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_18770

open SimpleGraph

/-! ### Path-Like Graph Extensions -/

section PathExtensions

/-- The graph obtained from a seed graph `G₀` by appending a path of `n` new vertices to `v₀`. -/
def pathAppend {U : Type*} (G₀ : SimpleGraph U) (v₀ : U) (n : ℕ) : SimpleGraph (U ⊕ Fin n) where
  Adj x y := match x, y with
    | .inl u, .inl w => G₀.Adj u w
    | .inl u, .inr i => u = v₀ ∧ i.1 = 0
    | .inr i, .inl u => u = v₀ ∧ i.1 = 0
    | .inr i, .inr j => (SimpleGraph.pathGraph n).Adj i j
  symm := ⟨fun x y h ↦ match x, y with
    | .inl _, .inl _ => h.symm
    | .inl _, .inr _ => h
    | .inr _, .inl _ => h
    | .inr _, .inr _ => h.symm⟩
  loopless := ⟨fun x h ↦ match x with
    | .inl u => G₀.loopless.irrefl u h
    | .inr i => (SimpleGraph.pathGraph n).loopless.irrefl i h⟩

/-- Definitional unfolding of `pathAppend`. -/
theorem pathAppend_def {U : Type*} (G₀ : SimpleGraph U) (v₀ : U) (n : ℕ) :
    (pathAppend G₀ v₀ n).Adj = fun x y ↦ match x, y with
      | .inl u, .inl w => G₀.Adj u w
      | .inl u, .inr i => u = v₀ ∧ i.1 = 0
      | .inr i, .inl u => u = v₀ ∧ i.1 = 0
      | .inr i, .inr j => (SimpleGraph.pathGraph n).Adj i j := by rfl

/-- Adjacency between two seed vertices in `pathAppend G₀ v₀ n`. -/
@[simp]
theorem pathAppend_adj_inl_inl {U : Type*} (G₀ : SimpleGraph U) (v₀ : U) (n : ℕ) (u w : U) :
    (pathAppend G₀ v₀ n).Adj (.inl u) (.inl w) ↔ G₀.Adj u w := by rfl

/-- Adjacency from a seed vertex to an appended path vertex in `pathAppend G₀ v₀ n`. -/
@[simp]
theorem pathAppend_adj_inl_inr {U : Type*} (G₀ : SimpleGraph U) (v₀ : U) (n : ℕ)
    (u : U) (i : Fin n) :
    (pathAppend G₀ v₀ n).Adj (.inl u) (.inr i) ↔ u = v₀ ∧ i.1 = 0 := by rfl

/-- Adjacency from an appended path vertex to a seed vertex in `pathAppend G₀ v₀ n`. -/
@[simp]
theorem pathAppend_adj_inr_inl {U : Type*} (G₀ : SimpleGraph U) (v₀ : U) (n : ℕ)
    (i : Fin n) (u : U) :
    (pathAppend G₀ v₀ n).Adj (.inr i) (.inl u) ↔ u = v₀ ∧ i.1 = 0 := by rfl

/-- Adjacency between two appended path vertices in `pathAppend G₀ v₀ n`. -/
@[simp]
theorem pathAppend_adj_inr_inr {U : Type*} (G₀ : SimpleGraph U) (v₀ : U) (n : ℕ)
    (i j : Fin n) :
    (pathAppend G₀ v₀ n).Adj (.inr i) (.inr j) ↔ (SimpleGraph.pathGraph n).Adj i j := by rfl

/-- Appending `0` vertices yields a graph isomorphic to the seed graph `G₀`. -/
def pathAppendZeroIso {U : Type*} (G₀ : SimpleGraph U) (v₀ : U) :
    pathAppend G₀ v₀ 0 ≃g G₀ where
  toFun
    | .inl u => u
    | .inr i => Fin.elim0 i
  invFun := .inl
  left_inv
    | .inl _ => rfl
    | .inr i => Fin.elim0 i
  right_inv _ := rfl
  map_rel_iff' := by
    rintro (u | i) (w | j)
    · simp
    · exact Fin.elim0 j
    · exact Fin.elim0 i
    · exact Fin.elim0 i

/-- Evaluation of `pathAppendZeroIso` on a seed vertex. -/
@[simp]
theorem pathAppendZeroIso_apply_inl {U : Type*} (G₀ : SimpleGraph U) (v₀ : U) (u : U) :
    pathAppendZeroIso G₀ v₀ (.inl u) = u := by rfl

/-- Evaluation of `(pathAppendZeroIso G₀ v₀).symm`. -/
@[simp]
theorem pathAppendZeroIso_symm_apply {U : Type*} (G₀ : SimpleGraph U) (v₀ : U) (u : U) :
    (pathAppendZeroIso G₀ v₀).symm u = .inl u := by rfl

/-- One-step inductive decomposition of `pathAppend G₀ v₀ (n + 1)` as attaching a single leaf to
the end vertex of `pathAppend G₀ v₀ n`. -/
def pathAppendSuccIso {U : Type*} (G₀ : SimpleGraph U) (v₀ : U) (n : ℕ) :
    pathAppend G₀ v₀ (n + 1) ≃g
      pathAppend (pathAppend G₀ v₀ n)
        (if hn : n = 0 then Sum.inl v₀
         else Sum.inr ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero hn) Nat.one_pos⟩) 1 where
  toFun
    | .inl u => .inl (.inl u)
    | .inr i => if hi : i.1 < n then .inl (.inr ⟨i.1, hi⟩) else .inr 0
  invFun
    | .inl (.inl u) => .inl u
    | .inl (.inr i) => .inr ⟨i.1, Nat.lt_succ_of_lt i.2⟩
    | .inr _ => .inr ⟨n, Nat.lt_succ_self n⟩
  left_inv
    | .inl _ => rfl
    | .inr i => by
      dsimp only
      split_ifs with hi
      · rfl
      · exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
  right_inv
    | .inl (.inl _) => rfl
    | .inl (.inr i) => by simp [i.2]
    | .inr j => by simp [Fin.fin_one_eq_zero j]
  map_rel_iff' := by
    rintro (u | i) (w | j) <;> simp only [Equiv.coe_fn_mk]
    · simp
    · by_cases hj : j.1 < n
      · rw [dite_eq_left_of_eq_true (eq_true hj)]
        simp
      · rw [dite_eq_right_of_eq_false (eq_false hj)]
        by_cases hn : n = 0
        · subst hn; simp
        · rw [dite_eq_right_of_eq_false (eq_false hn)]
          have hj0 : j.1 ≠ 0 := by omega
          simp [hj0]
    · by_cases hi : i.1 < n
      · rw [dite_eq_left_of_eq_true (eq_true hi)]
        simp
      · rw [dite_eq_right_of_eq_false (eq_false hi)]
        by_cases hn : n = 0
        · subst hn; simp
        · rw [dite_eq_right_of_eq_false (eq_false hn)]
          have hi0 : i.1 ≠ 0 := by omega
          simp [hi0]
    · by_cases hi : i.1 < n <;> by_cases hj : j.1 < n
      · rw [dite_eq_left_of_eq_true (eq_true hi), dite_eq_left_of_eq_true (eq_true hj)]
        simp [SimpleGraph.pathGraph_adj]
      · have hn : n ≠ 0 := by omega
        rw [dite_eq_left_of_eq_true (eq_true hi), dite_eq_right_of_eq_false (eq_false hj),
          dite_eq_right_of_eq_false (eq_false hn)]
        simp only [pathAppend_adj_inl_inr, pathAppend_adj_inr_inr, SimpleGraph.pathGraph_adj,
          Fin.val_zero, and_true, Sum.inr.injEq, Fin.ext_iff]
        omega
      · have hn : n ≠ 0 := by omega
        rw [dite_eq_right_of_eq_false (eq_false hi), dite_eq_left_of_eq_true (eq_true hj),
          dite_eq_right_of_eq_false (eq_false hn)]
        simp only [pathAppend_adj_inr_inl, pathAppend_adj_inr_inr, SimpleGraph.pathGraph_adj,
          Fin.val_zero, and_true, Sum.inr.injEq, Fin.ext_iff]
        omega
      · rw [dite_eq_right_of_eq_false (eq_false hi), dite_eq_right_of_eq_false (eq_false hj)]
        simp only [pathAppend_adj_inr_inr, SimpleGraph.pathGraph_adj, Fin.val_zero]
        omega

/-- Evaluation of `pathAppendSuccIso` on a seed vertex. -/
@[simp]
theorem pathAppendSuccIso_apply_inl {U : Type*} (G₀ : SimpleGraph U) (v₀ : U) (n : ℕ) (u : U) :
    pathAppendSuccIso G₀ v₀ n (.inl u) = .inl (.inl u) := by rfl

/-- Evaluation of `pathAppendSuccIso` on an earlier appended path vertex. -/
@[simp]
theorem pathAppendSuccIso_apply_inr_of_lt {U : Type*} (G₀ : SimpleGraph U) (v₀ : U) (n : ℕ)
    {i : Fin (n + 1)} (hi : i.1 < n) :
    pathAppendSuccIso G₀ v₀ n (.inr i) = .inl (.inr ⟨i.1, hi⟩) := by
  simp [pathAppendSuccIso, hi]

/-- Evaluation of `pathAppendSuccIso` on the terminal leaf of the appended path. -/
@[simp]
theorem pathAppendSuccIso_apply_inr_last {U : Type*} (G₀ : SimpleGraph U) (v₀ : U) (n : ℕ) :
    pathAppendSuccIso G₀ v₀ n (.inr ⟨n, Nat.lt_succ_self n⟩) = .inr 0 := by
  simp [pathAppendSuccIso]

/-- Evaluation of `(pathAppendSuccIso G₀ v₀ n).symm` on `.inl (.inl u)`. -/
@[simp]
theorem pathAppendSuccIso_symm_apply_inl_inl {U : Type*} (G₀ : SimpleGraph U) (v₀ : U) (n : ℕ)
    (u : U) :
    (pathAppendSuccIso G₀ v₀ n).symm (.inl (.inl u)) = .inl u := by rfl

/-- Evaluation of `(pathAppendSuccIso G₀ v₀ n).symm` on `.inl (.inr i)`. -/
@[simp]
theorem pathAppendSuccIso_symm_apply_inl_inr {U : Type*} (G₀ : SimpleGraph U) (v₀ : U) (n : ℕ)
    (i : Fin n) :
    (pathAppendSuccIso G₀ v₀ n).symm (.inl (.inr i)) = .inr ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := by rfl

/-- Evaluation of `(pathAppendSuccIso G₀ v₀ n).symm` on `.inr j`. -/
@[simp]
theorem pathAppendSuccIso_symm_apply_inr {U : Type*} (G₀ : SimpleGraph U) (v₀ : U) (n : ℕ)
    (j : Fin 1) :
    (pathAppendSuccIso G₀ v₀ n).symm (.inr j) = .inr ⟨n, Nat.lt_succ_self n⟩ := by rfl

private lemma isTree_pathAppend_one {U : Type*} {G₀ : SimpleGraph U} (hG₀ : G₀.IsTree)
    (v₀ : U) : (pathAppend G₀ v₀ 1).IsTree := by
  classical
  let hom : G₀ →g pathAppend G₀ v₀ 1 :=
    ⟨.inl, fun h ↦ (pathAppend_adj_inl_inl G₀ v₀ 1 _ _).mpr h⟩
  have hadj0 : (pathAppend G₀ v₀ 1).Adj (.inr 0) (.inl v₀) :=
    (pathAppend_adj_inr_inl G₀ v₀ 1 0 v₀).mpr ⟨rfl, rfl⟩
  have : Nonempty (U ⊕ Fin 1) := ⟨.inl v₀⟩
  refine ⟨Connected.mk fun x y ↦ ?_, fun x c hc ↦ ?_⟩
  · have hreach : ∀ z : U ⊕ Fin 1, (pathAppend G₀ v₀ 1).Reachable z (.inl v₀) := by
      rintro (u | i)
      · obtain ⟨p⟩ := hG₀.connected u v₀
        exact ⟨p.map hom⟩
      · rw [Fin.fin_one_eq_zero i]
        exact hadj0.reachable
    exact (hreach x).trans (hreach y).symm
  · by_cases hmem : (.inr 0 : U ⊕ Fin 1) ∈ c.support
    · let c' := c.rotate (.inr 0) hmem
      have hc' : c'.IsCycle := hc.rotate hmem
      cases hc_eq : c' with
      | nil => exact hc'.ne_nil hc_eq
      | @cons _ y _ h₁ q =>
        have hy : y = .inl v₀ := by
          rcases y with u | j
          · simp only [pathAppend_adj_inr_inl] at h₁
            exact congrArg Sum.inl h₁.1
          · rw [Fin.fin_one_eq_zero j] at h₁
            exact False.elim ((pathAppend G₀ v₀ 1).loopless.irrefl (.inr 0) h₁)
        cases hqr : q.reverse with
        | nil => cases hy
        | @cons _ z _ h₂ r =>
          have hz : z = .inl v₀ := by
            rcases z with u | j
            · simp only [pathAppend_adj_inr_inl] at h₂
              exact congrArg Sum.inl h₂.1
            · rw [Fin.fin_one_eq_zero j] at h₂
              exact False.elim ((pathAppend G₀ v₀ 1).loopless.irrefl (.inr 0) h₂)
          have hnodup : (Walk.cons h₁ q).edges.Nodup := hc_eq ▸ hc'.isTrail.edges_nodup
          rw [Walk.edges_cons, List.nodup_cons] at hnodup
          have hmem_q : s(.inr (0 : Fin 1), .inl v₀) ∈ q.edges := by
            have hmem_rev : s(.inr (0 : Fin 1), z) ∈ q.reverse.edges := by
              rw [hqr, Walk.edges_cons]
              exact List.mem_cons_self
            rw [hz, Walk.edges_reverse, List.mem_reverse] at hmem_rev
            exact hmem_rev
          exact hnodup.1 (hy ▸ hmem_q)
    · have hlift : ∀ {x' y' : U ⊕ Fin 1} (p : (pathAppend G₀ v₀ 1).Walk x' y') (a b : U),
          x' = .inl a → y' = .inl b → (∀ z ∈ p.support, z ≠ .inr 0) →
            ∃ p₀ : G₀.Walk a b, HEq (p₀.map hom) p := by
        intro x' y' p
        induction p with
        | nil =>
          intro a b ha hb _
          cases Sum.inl.inj (ha.symm.trans hb)
          subst ha
          exact ⟨.nil, HEq.rfl⟩
        | @cons x₁ y₁ z₁ hxy tail ih =>
          intro a b hx hz hp
          subst hx hz
          rcases y₁ with uy | iy
          · obtain ⟨p₀, hp₀⟩ :=
              ih uy b rfl rfl (fun w hw ↦ hp w (List.mem_cons_of_mem _ hw))
            have hp₀' : p₀.map hom = tail := eq_of_heq hp₀
            have hxy' : G₀.Adj a uy := (pathAppend_adj_inl_inl G₀ v₀ 1 a uy).mp hxy
            exact ⟨.cons hxy' p₀, heq_of_eq (by simp [hp₀'])⟩
          · exfalso
            refine hp (.inr iy) (List.mem_cons_of_mem _ tail.start_mem_support) ?_
            rw [Fin.fin_one_eq_zero iy]
      rcases x with u₀ | i₀
      · obtain ⟨c₀, hc₀_heq⟩ := hlift c u₀ u₀ rfl rfl fun z hz heq ↦ hmem (heq ▸ hz)
        have hc₀ : c₀.map hom = c := eq_of_heq hc₀_heq
        refine hG₀.isAcyclic c₀ ?_
        have hnodup := hc.isTrail.edges_nodup
        rw [← hc₀, Walk.edges_map] at hnodup
        have htrail : c₀.IsTrail := ⟨List.Nodup.of_map _ hnodup⟩
        have hne : c₀ ≠ .nil := by
          intro hnil
          rw [hnil, Walk.map_nil] at hc₀
          exact hc.ne_nil hc₀.symm
        have hsup : c₀.support.tail.Nodup := by
          have htail := hc.support_nodup
          rw [← hc₀, Walk.support_map, ← List.map_tail] at htail
          exact List.Nodup.of_map _ htail
        exact ⟨⟨htrail, hne⟩, hsup⟩
      · exact hmem (Fin.fin_one_eq_zero i₀ ▸ c.start_mem_support)

/-- Appending a path of any length `n` to a vertex `v₀` of a tree `G₀` produces a tree. -/
theorem isTree_pathAppend {U : Type*} {G₀ : SimpleGraph U} (hG₀ : G₀.IsTree) (v₀ : U) (n : ℕ) :
    (pathAppend G₀ v₀ n).IsTree := by
  induction n with
  | zero => exact (pathAppendZeroIso G₀ v₀).isTree_iff.mpr hG₀
  | succ n ih => exact (pathAppendSuccIso G₀ v₀ n).isTree_iff.mpr (isTree_pathAppend_one ih _)

/-- Taking the seed graph `G₀` to be the single-vertex path `pathGraph 1` realizes all paths
`pathGraph (n + 1)` as a path-like family. -/
def pathAppendPathOneIso (n : ℕ) :
    pathAppend (SimpleGraph.pathGraph 1) 0 n ≃g SimpleGraph.pathGraph (n + 1) where
  toFun
    | .inl _ => 0
    | .inr i => ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
  invFun k :=
    if hk : k.1 = 0 then .inl 0 else .inr ⟨k.1 - 1, by omega⟩
  left_inv
    | .inl u => by simp [Fin.fin_one_eq_zero u]
    | .inr i => by
      dsimp only
      have h : i.1 + 1 ≠ 0 := by omega
      simp only [h, ↓reduceDIte]
      exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
  right_inv k := by
    dsimp only
    split_ifs with hk
    · exact Fin.ext (by simpa using hk.symm)
    · exact Fin.ext (by dsimp only; omega)
  map_rel_iff' := by
    rintro (u | i) (w | j) <;> simp only [Equiv.coe_fn_mk]
    · rw [Fin.fin_one_eq_zero u, Fin.fin_one_eq_zero w]
      simp
    · rw [Fin.fin_one_eq_zero u]
      simp only [SimpleGraph.pathGraph_adj, pathAppend_adj_inl_inr, true_and, Fin.val_zero]
      omega
    · rw [Fin.fin_one_eq_zero w]
      simp only [SimpleGraph.pathGraph_adj, pathAppend_adj_inr_inl, true_and, Fin.val_zero]
      omega
    · simp only [SimpleGraph.pathGraph_adj, pathAppend_adj_inr_inr]
      omega

/-- Evaluation of `pathAppendPathOneIso` on the seed vertex. -/
@[simp]
theorem pathAppendPathOneIso_apply_inl (n : ℕ) (u : Fin 1) :
    pathAppendPathOneIso n (.inl u) = 0 := by rfl

/-- Evaluation of `pathAppendPathOneIso` on an appended path vertex. -/
@[simp]
theorem pathAppendPathOneIso_apply_inr (n : ℕ) (i : Fin n) :
    pathAppendPathOneIso n (.inr i) = ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ := by rfl

end PathExtensions

/-! ### The Tree Family $E_n$ and Realizations from $P_4$ -/

section EnFamily

/-- The `n`-vertex tree $E_n$: for `n < 4`, the path graph `pathGraph n`, and for `4 ≤ n`, the
path `pathGraph (n - 1)` on `{0, ..., n - 2}` together with a pendant edge between `n - 4` and
`n - 1`. -/
def enGraph (n : ℕ) : SimpleGraph (Fin n) :=
  if _ : n < 4 then SimpleGraph.pathGraph n
  else
    { Adj := fun i j ↦
        (i.1 < n - 1 ∧ j.1 < n - 1 ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)) ∨
          (i.1 = n - 4 ∧ j.1 = n - 1) ∨ (i.1 = n - 1 ∧ j.1 = n - 4)
      symm := ⟨fun _ _ hij ↦ by rcases hij with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩
      loopless := ⟨fun _ hii ↦ by rcases hii with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩ }

/-- Definitional unfolding of `enGraph`. -/
theorem enGraph_def (n : ℕ) :
    enGraph n =
      if _ : n < 4 then SimpleGraph.pathGraph n
      else
        { Adj := fun i j ↦
            (i.1 < n - 1 ∧ j.1 < n - 1 ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)) ∨
              (i.1 = n - 4 ∧ j.1 = n - 1) ∨ (i.1 = n - 1 ∧ j.1 = n - 4)
          symm := ⟨fun _ _ hij ↦ by rcases hij with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩
          loopless := ⟨fun _ hii ↦ by
            rcases hii with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩ } := by rfl

/-- For `n < 4`, `enGraph n` equals `SimpleGraph.pathGraph n`. -/
theorem enGraph_eq_pathGraph {n : ℕ} (hn : n < 4) : enGraph n = SimpleGraph.pathGraph n := by
  simp [enGraph, hn]

/-- Adjacency characterization of `enGraph n` for `4 ≤ n`. -/
theorem enGraph_adj_iff_of_le {n : ℕ} (hn : 4 ≤ n) {i j : Fin n} :
    (enGraph n).Adj i j ↔
      (i.1 < n - 1 ∧ j.1 < n - 1 ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)) ∨
        (i.1 = n - 4 ∧ j.1 = n - 1) ∨ (i.1 = n - 1 ∧ j.1 = n - 4) := by
  have h : ¬ n < 4 := by omega
  simp [enGraph, h]

/-- Adjacency characterization of `enGraph n`. -/
@[simp]
theorem enGraph_adj_iff {n : ℕ} {i j : Fin n} :
    (enGraph n).Adj i j ↔
      if n < 4 then (SimpleGraph.pathGraph n).Adj i j
      else (i.1 < n - 1 ∧ j.1 < n - 1 ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)) ∨
        (i.1 = n - 4 ∧ j.1 = n - 1) ∨ (i.1 = n - 1 ∧ j.1 = n - 4) := by
  by_cases h : n < 4 <;> simp [enGraph, h]

/-- Appending an `n`-vertex path to a leaf `0` of `P_4` yields `P_{n + 4}`. -/
def pathAppendPathFourLeafIso (n : ℕ) :
    pathAppend (SimpleGraph.pathGraph 4) 0 n ≃g SimpleGraph.pathGraph (n + 4) where
  toFun
    | .inl u => ⟨n + u.1, by omega⟩
    | .inr i => ⟨n - 1 - i.1, by omega⟩
  invFun k :=
    if hk : k.1 < n then .inr ⟨n - 1 - k.1, by omega⟩
    else .inl ⟨k.1 - n, by omega⟩
  left_inv
    | .inl u => by
      dsimp only
      have h : ¬ n + u.1 < n := by omega
      simp [h]
    | .inr i => by
      dsimp only
      have h : n - 1 - i.1 < n := by omega
      simp only [h, ↓reduceDIte]
      exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
  right_inv k := by
    dsimp only
    split_ifs with hk
    · exact Fin.ext (by dsimp only; omega)
    · exact Fin.ext (by dsimp only; omega)
  map_rel_iff' := by
    rintro (u | i) (w | j) <;> simp only [Equiv.coe_fn_mk]
    · simp only [SimpleGraph.pathGraph_adj, pathAppend_adj_inl_inl]; omega
    · simp only [SimpleGraph.pathGraph_adj, pathAppend_adj_inl_inr, Fin.ext_iff, Fin.val_zero]
      omega
    · simp only [SimpleGraph.pathGraph_adj, pathAppend_adj_inr_inl, Fin.ext_iff, Fin.val_zero]
      omega
    · simp only [SimpleGraph.pathGraph_adj, pathAppend_adj_inr_inr]; omega

/-- Evaluation of `pathAppendPathFourLeafIso` on a seed vertex. -/
@[simp]
theorem pathAppendPathFourLeafIso_apply_inl (n : ℕ) (u : Fin 4) :
    pathAppendPathFourLeafIso n (.inl u) = ⟨n + u.1, by omega⟩ := by rfl

/-- Evaluation of `pathAppendPathFourLeafIso` on an appended path vertex. -/
@[simp]
theorem pathAppendPathFourLeafIso_apply_inr (n : ℕ) (i : Fin n) :
    pathAppendPathFourLeafIso n (.inr i) = ⟨n - 1 - i.1, by omega⟩ := by rfl

/-- Appending an `n`-vertex path to an interior vertex `1` of `P_4` yields `E_{n + 4}`. -/
def pathAppendPathFourNonleafIso (n : ℕ) :
    pathAppend (SimpleGraph.pathGraph 4) 1 n ≃g enGraph (n + 4) where
  toFun
    | .inl u => if u.1 = 0 then ⟨n + 3, by omega⟩ else ⟨n + (u.1 - 1), by omega⟩
    | .inr i => ⟨n - 1 - i.1, by omega⟩
  invFun k :=
    if hk : k.1 < n then .inr ⟨n - 1 - k.1, by omega⟩
    else if _ : k.1 = n + 3 then .inl 0
    else .inl ⟨k.1 - n + 1, by omega⟩
  left_inv
    | .inl u => by
      dsimp only
      by_cases hu0 : u.1 = 0
      · have h1 : ¬ n + 3 < n := by omega
        simp only [hu0, ↓reduceIte, h1, ↓reduceDIte]
        exact congrArg Sum.inl (Fin.ext (by simp [hu0]))
      · have h1 : ¬ n + (u.1 - 1) < n := by omega
        have h2 : n + (u.1 - 1) ≠ n + 3 := by omega
        simp only [hu0, ↓reduceIte, h1, ↓reduceDIte, h2]
        exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
    | .inr i => by
      dsimp only
      have h : n - 1 - i.1 < n := by omega
      simp only [h, ↓reduceDIte]
      exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
  right_inv k := by
    dsimp only
    split_ifs with hk hk3
    · exact Fin.ext (by dsimp only; omega)
    · exact Fin.ext (by simp [hk3])
    · refine Fin.ext ?_
      have hne : k.1 - n + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      omega
  map_rel_iff' := by
    rintro (u | i) (w | j) <;> simp only [Equiv.coe_fn_mk] <;>
      rw [enGraph_adj_iff_of_le (by omega)]
    · by_cases hu0 : u.1 = 0 <;> by_cases hw0 : w.1 = 0 <;>
        simp only [hu0, hw0, ↓reduceIte, pathAppend_adj_inl_inl, SimpleGraph.pathGraph_adj] <;>
        omega
    · by_cases hu0 : u.1 = 0 <;>
        simp only [hu0, ↓reduceIte, pathAppend_adj_inl_inr, Fin.ext_iff, Fin.val_one] <;>
        omega
    · by_cases hw0 : w.1 = 0 <;>
        simp only [hw0, ↓reduceIte, pathAppend_adj_inr_inl, Fin.ext_iff, Fin.val_one] <;>
        omega
    · simp only [pathAppend_adj_inr_inr, SimpleGraph.pathGraph_adj]; omega

/-- Evaluation of `pathAppendPathFourNonleafIso` on the pendant seed leaf `0`. -/
@[simp]
theorem pathAppendPathFourNonleafIso_apply_inl_zero (n : ℕ) :
    pathAppendPathFourNonleafIso n (.inl 0) = ⟨n + 3, by omega⟩ := by rfl

/-- Evaluation of `pathAppendPathFourNonleafIso` on a positive seed vertex `u ≠ 0`. -/
@[simp]
theorem pathAppendPathFourNonleafIso_apply_inl_of_pos (n : ℕ) {u : Fin 4} (hu : 0 < u.1) :
    pathAppendPathFourNonleafIso n (.inl u) = ⟨n + (u.1 - 1), by omega⟩ := by
  have hu0 : u ≠ 0 := Fin.ne_of_gt hu
  simp [pathAppendPathFourNonleafIso, hu0]

/-- Evaluation of `pathAppendPathFourNonleafIso` on an appended path vertex. -/
@[simp]
theorem pathAppendPathFourNonleafIso_apply_inr (n : ℕ) (i : Fin n) :
    pathAppendPathFourNonleafIso n (.inr i) = ⟨n - 1 - i.1, by omega⟩ := by rfl

/-- For every `n ≥ 1`, `enGraph n` is a tree. -/
theorem isTree_enGraph {n : ℕ} (hn : 1 ≤ n) : (enGraph n).IsTree := by
  rcases lt_or_ge n 4 with hlt | hge
  · rw [enGraph_eq_pathGraph hlt, SimpleGraph.isTree_pathGraph]; omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hge
    exact (pathAppendPathFourNonleafIso k).isTree_iff.mp
      (isTree_pathAppend (SimpleGraph.isTree_pathGraph.mpr (by decide)) 1 k)

end EnFamily

/-! ### Double-Tree Homomorphism Scaling -/

section DoubleTreeScaling

private def isRootSym2 {U : Type*} {x y z : ℕ} (f : U → TxyzVertex x y z) : Sym2 U → Bool :=
  Sym2.lift ⟨fun u v ↦ decide ((f u).1 = [] ∧ (f v).1 = []), fun _ _ ↦ by simp [and_comm]⟩

private def edgeListParity {U : Type*} {x y z : ℕ} (f : U → TxyzVertex x y z)
    (L : List (Sym2 U)) : Bool :=
  L.foldr (fun e acc ↦ bne (isRootSym2 f e) acc) false

private lemma edgeListParity_concat {U : Type*} {x y z : ℕ} (f : U → TxyzVertex x y z)
    (L : List (Sym2 U)) (e : Sym2 U) :
    edgeListParity f (L.concat e) = bne (edgeListParity f L) (isRootSym2 f e) := by
  rw [List.concat_eq_append]
  induction L with
  | nil => simp [edgeListParity]
  | cons hd tl ih =>
    change bne (isRootSym2 f hd) (edgeListParity f (tl ++ [e])) =
      bne (bne (isRootSym2 f hd) (edgeListParity f tl)) (isRootSym2 f e)
    rw [ih]
    cases isRootSym2 f hd <;> cases edgeListParity f tl <;> cases isRootSym2 f e <;> rfl

private noncomputable def treeUniqueWalk {U : Type*} {G : SimpleGraph U} (hG : G.IsTree)
    (r₀ u : U) : G.Walk r₀ u :=
  (hG.existsUnique_path r₀ u).choose

private lemma treeUniqueWalk_isPath {U : Type*} {G : SimpleGraph U} (hG : G.IsTree) (r₀ u : U) :
    (treeUniqueWalk hG r₀ u).IsPath :=
  (hG.existsUnique_path r₀ u).choose_spec.1

private lemma treeUniqueWalk_self {U : Type*} {G : SimpleGraph U} (hG : G.IsTree) (r₀ : U) :
    treeUniqueWalk hG r₀ r₀ = .nil :=
  (hG.existsUnique_path r₀ r₀).unique (treeUniqueWalk_isPath hG r₀ r₀) Walk.IsPath.nil

private lemma treeUniqueWalk_step {U : Type*} {G : SimpleGraph U} (hG : G.IsTree) (r₀ : U)
    {u v : U} (huv : G.Adj u v) :
    treeUniqueWalk hG r₀ v = (treeUniqueWalk hG r₀ u).concat huv ∨
      treeUniqueWalk hG r₀ u = (treeUniqueWalk hG r₀ v).concat huv.symm := by
  by_cases hv : v ∈ (treeUniqueWalk hG r₀ u).support
  · exact Or.inr (hG.isAcyclic.path_concat
      (treeUniqueWalk_isPath hG r₀ v) (treeUniqueWalk_isPath hG r₀ u) huv.symm hv)
  · exact Or.inl ((hG.existsUnique_path r₀ v).unique
      (treeUniqueWalk_isPath hG r₀ v) ((treeUniqueWalk_isPath hG r₀ u).concat hv huv))

private lemma bne_edgeListParity_treeUniqueWalk {U : Type*} {G : SimpleGraph U} (hG : G.IsTree)
    (r₀ : U) {x y z : ℕ} (f : U → TxyzVertex x y z) {u v : U} (huv : G.Adj u v) :
    bne (edgeListParity f (treeUniqueWalk hG r₀ u).edges)
        (edgeListParity f (treeUniqueWalk hG r₀ v).edges) =
      isRootSym2 f s(u, v) := by
  rcases treeUniqueWalk_step hG r₀ huv with hv | hu
  · rw [hv, Walk.edges_concat, edgeListParity_concat]
    cases edgeListParity f (treeUniqueWalk hG r₀ u).edges <;> cases isRootSym2 f s(u, v) <;> rfl
  · rw [hu, Walk.edges_concat, edgeListParity_concat, Sym2.eq_swap]
    cases edgeListParity f (treeUniqueWalk hG r₀ v).edges <;> cases isRootSym2 f s(u, v) <;> rfl

private lemma walk_fst_eq_bne_edgeListParity {U : Type*} {G : SimpleGraph U} {x y z : ℕ}
    {g : U → Bool × TxyzVertex x y z}
    (hg : PaperLib.SimpleGraph.IsRelHom G (doubleTxyz x y z).toDigraph.Adj g)
    {a b : U} (w : G.Walk a b) :
    (g b).1 = bne (g a).1 (edgeListParity (fun u ↦ (g u).2) w.edges) := by
  induction w with
  | nil => simp [edgeListParity]
  | @cons u c b huc tail ih =>
    rw [Walk.edges_cons]
    change (g b).1 = bne (g u).1
      (bne (isRootSym2 (fun w ↦ (g w).2) s(u, c))
        (edgeListParity (fun w ↦ (g w).2) tail.edges))
    rw [ih]
    have hstep : (g c).1 = bne (g u).1 (isRootSym2 (fun w ↦ (g w).2) s(u, c)) := by
      have hadj := doubleTxyz_adj_iff.mp (((doubleTxyz x y z).toDigraph_adj _ _).mp (hg huc))
      rcases hadj with ⟨hb, hT⟩ | ⟨hne, hu, hc⟩
      · have hnr : ¬ ((g u).2.1 = [] ∧ (g c).2.1 = []) := by
          rintro ⟨hu0, hc0⟩
          rw [eq_txyzRoot_iff.mpr hu0, eq_txyzRoot_iff.mpr hc0] at hT
          exact (Txyz x y z).loopless.irrefl _ hT
        have hfalse : isRootSym2 (fun w ↦ (g w).2) s(u, c) = false := by
          simp only [isRootSym2, Sym2.lift_mk]; exact decide_eq_false hnr
        rw [hfalse, hb]; simp
      · have hr : (g u).2.1 = [] ∧ (g c).2.1 = [] := ⟨by simp [hu], by simp [hc]⟩
        simp only [isRootSym2, Sym2.lift_mk, hr, and_self, decide_true]
        cases h1 : (g u).1 <;> cases h2 : (g c).1
        · exact False.elim (hne (h1.trans h2.symm))
        · rfl
        · rfl
        · exact False.elim (hne (h1.trans h2.symm))
    rw [hstep]
    cases (g u).1 <;> cases isRootSym2 (fun w ↦ (g w).2) s(u, c) <;>
      cases edgeListParity (fun w ↦ (g w).2) tail.edges <;> rfl

/-- For any source tree `G`, the number of homomorphisms from `G` into the simple double tree
`doubleTxyz x y z` equals twice the number of homomorphisms from `G` into the root-looped target
`TxyzHat x y z`. -/
theorem homCount_doubleTxyz_eq_two_mul {U : Type*} {G : SimpleGraph U}
    (hG : G.IsTree) (x y z : ℕ) :
    homCount G (doubleTxyz x y z).toDigraph = 2 * homCount G (TxyzHat x y z) := by
  obtain ⟨r₀⟩ := hG.connected.nonempty
  rw [homCount_def, homCount_def]
  have e :
      {g : U → Bool × TxyzVertex x y z //
        PaperLib.SimpleGraph.IsRelHom G (doubleTxyz x y z).toDigraph.Adj g} ≃
      Bool × {f : U → TxyzVertex x y z // PaperLib.SimpleGraph.IsRelHom G (TxyzHat x y z).Adj f} :=
    { toFun := fun g ↦
        ((g.1 r₀).1, ⟨fun u ↦ (g.1 u).2, fun u v huv ↦ by
          have hadj :=
            doubleTxyz_adj_iff.mp (((doubleTxyz x y z).toDigraph_adj _ _).mp (g.2 huv))
          rcases hadj with ⟨_, hT⟩ | ⟨_, hu, hv⟩
          · exact TxyzHat_adj_iff.mpr (Or.inl hT)
          · exact TxyzHat_adj_iff.mpr (Or.inr ⟨hu, hv⟩)⟩)
      invFun := fun ⟨b₀, f⟩ ↦
        ⟨fun u ↦ (bne b₀ (edgeListParity f.1 (treeUniqueWalk hG r₀ u).edges), f.1 u),
         fun u v huv ↦ by
          rw [(doubleTxyz x y z).toDigraph_adj, doubleTxyz_adj_iff]
          have hpar := bne_edgeListParity_treeUniqueWalk hG r₀ f.1 huv
          rcases TxyzHat_adj_iff.mp (f.2 huv) with hT | ⟨hu, hv⟩
          · have hnr : ¬ ((f.1 u).1 = [] ∧ (f.1 v).1 = []) := by
              rintro ⟨hu0, hv0⟩
              rw [eq_txyzRoot_iff.mpr hu0, eq_txyzRoot_iff.mpr hv0] at hT
              exact (Txyz x y z).loopless.irrefl _ hT
            have hfalse : isRootSym2 f.1 s(u, v) = false := by
              simp only [isRootSym2, Sym2.lift_mk]; exact decide_eq_false hnr
            rw [hfalse] at hpar
            refine Or.inl ⟨?_, hT⟩
            cases b₀ <;> cases edgeListParity f.1 (treeUniqueWalk hG r₀ u).edges <;>
              cases edgeListParity f.1 (treeUniqueWalk hG r₀ v).edges <;> simp_all
          · have hr : isRootSym2 f.1 s(u, v) = true := by simp [isRootSym2, hu, hv]
            rw [hr] at hpar
            refine Or.inr ⟨?_, hu, hv⟩
            cases b₀ <;> cases edgeListParity f.1 (treeUniqueWalk hG r₀ u).edges <;>
              cases edgeListParity f.1 (treeUniqueWalk hG r₀ v).edges <;> simp_all⟩
      left_inv := fun g ↦ Subtype.ext (funext fun u ↦ Prod.ext
        (walk_fst_eq_bne_edgeListParity g.2 (treeUniqueWalk hG r₀ u)).symm rfl)
      right_inv := fun ⟨b₀, f⟩ ↦ Prod.ext
        (by simp [treeUniqueWalk_self, edgeListParity])
        (Subtype.ext rfl) }
  rw [Nat.card_congr e, Nat.card_prod]
  simp

end DoubleTreeScaling

end Papers.arxiv_2510_18770
