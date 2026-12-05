module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Tent, "On universal-homogeneous
   hyperbolic graphs and spaces and their isometry groups", arXiv:2502.14813,
   https://arxiv.org/abs/2502.14813, DOI: https://doi.org/10.1112/blms.70307. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2502_14813.HyperbolicGraphs

/-!
# Countably-Infinite-Valency Tree $T_\infty$: Finite-Diameter Counterexamples and Finite Subtrees

Formalizes Example 2.3(3) (`\label{examples marked}` (3), `hyperbolicUrysohn.tex:270-275`) of
Katrin Tent, *On universal-homogeneous hyperbolic graphs and spaces and their isometry groups*
(`arXiv:2502.14813`):

1. **Countably-infinite-valency tree $T_\infty$**:
   - Constructs $T_\infty$ on `List ℕ` (`infValTreeGraph`), proving `SimpleGraph.IsTree`
     (`infValTreeGraph_isTree`), countably infinite valency at every vertex
     (`infValTreeNeighborEquiv`), and Gromov `0`-hyperbolicity
     (`isDeltaHyperbolic_infValTree_zero`).
2. **Erratum counterexamples for finite-diameter subtrees (`hyperbolicUrysohn.tex:270`)**:
   - The radius-`1` star subtree `{[]} ∪ {[n] | n : ℕ}` has diameter `2`, yet contains uncountably
     many nonempty connected subtrees (`uncountable_subtrees_of_rootStar`), violating
     `MarkedMetricSpace.countable_distinguished`.
   - $T_\infty$ contains uncountably many pairwise non-isometric connected subtrees of diameter at
     most `4` (`uncountable_nonisometric_diam_four_subtrees_infValTree`), violating essential
     countability up to isometry.
3. **Repaired theorem for finite subtrees**:
   - The class `finiteSubtreeMarkedClass` of finite nonempty trees equipped with their graph metric
     and nonempty connected subtrees distinguished is a marked Fraïssé class
     (`isMarkedFraisse_finiteSubtreeMarkedClass`), and $T_\infty$ itself (`infValTreeMarkedSpace`)
     is its marked Fraïssé limit (`isMarkedFraisseLimit_infValTreeMarkedSpace`).

## Main declarations

- `infValTreeGraph`, `infValTreeNeighborEquiv`, `infValTreeGraph_connected`,
  `infValTreeGraph_isTree`, `infValTreeMetricSpace`, `infValTreeGraph_dist`,
  `isDeltaHyperbolic_infValTree_zero`, `IsInfValSubtree`
- `uncountable_subtrees_of_rootStar`, `uncountable_nonisometric_diam_four_subtrees_infValTree`
- `infValTreeMarkedSpace`, `finiteSubtreeMarkedClass`,
  `isMarkedFraisseLimit_infValTreeMarkedSpace`, `isMarkedFraisse_finiteSubtreeMarkedClass`

## Source correspondence

- `hyperbolicUrysohn.tex`:
  `\label{examples marked}` (3) (`L270-275`).

## Formalization Notes

- In `\label{examples marked}` (3) (`hyperbolicUrysohn.tex:270`), the literal class of all
  finite-diameter subtrees of $T_\infty$ fails both countability of distinguished subtrees
  (`uncountable_subtrees_of_rootStar`, at diameter `2`) and essential countability up to isometry
  (`uncountable_nonisometric_diam_four_subtrees_infValTree`, at diameter `≤ 4`); restricting to
  *finite* nonempty subtrees gives a genuine marked Fraïssé class with $T_\infty$ as its marked
  Fraïssé limit (`isMarkedFraisse_finiteSubtreeMarkedClass`,
  `isMarkedFraisseLimit_infValTreeMarkedSpace`). See `README.md#formalization-notes`.
-/

public section

open Function Set
open Metric (IsDeltaHyperbolic IsMetricConvex isDeltaHyperbolic_two_mul_of_basepoint
  isGeodeticTriple_iff isMetricConvex_iff)

namespace Papers.arxiv_2502_14813

section InfiniteValencyTree

/-- The countably-infinite-valency tree $T_\infty$ on `List ℕ`, joining `w` and `n :: w`. -/
@[expose] def infValTreeGraph : SimpleGraph (List ℕ) where
  Adj u v := (∃ n : ℕ, v = n :: u) ∨ (∃ n : ℕ, u = n :: v)
  symm.symm _ _ h := h.symm
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, ha⟩ | ⟨_, ha⟩ <;> have hlen := congrArg List.length ha <;> simp at hlen⟩

@[simp, grind =] lemma infValTreeGraph_adj_iff {u v : List ℕ} :
    infValTreeGraph.Adj u v ↔ (∃ n : ℕ, v = n :: u) ∨ (∃ n : ℕ, u = n :: v) := Iff.rfl

/-- Every vertex `v : List ℕ` of `infValTreeGraph` has neighbor set in bijection with `ℕ`. -/
def infValTreeNeighborEquiv : (v : List ℕ) → (infValTreeGraph.neighborSet v) ≃ ℕ
  | [] =>
    { toFun := fun u ↦ match h : u.1 with
        | a :: _ => a
        | [] => False.elim (by
            rcases (SimpleGraph.mem_neighborSet _ _ _).mp u.2 with ⟨_, ha⟩ | ⟨_, ha⟩ <;>
              simp [h] at ha)
      invFun := fun a ↦ ⟨[a], (SimpleGraph.mem_neighborSet _ _ _).mpr (Or.inl ⟨a, rfl⟩)⟩
      left_inv := fun ⟨_, hl⟩ ↦ by
        rcases (SimpleGraph.mem_neighborSet _ _ _).mp hl with ⟨_, rfl⟩ | ⟨_, ha⟩
        · rfl
        · cases ha
      right_inv := fun _ ↦ rfl }
  | b :: rest =>
    { toFun := fun u ↦ if h : u.1 = rest then 0 else match h' : u.1 with
        | a :: _ => a + 1
        | [] => False.elim (h (by
            rcases (SimpleGraph.mem_neighborSet _ _ _).mp u.2 with ⟨_, ha⟩ | ⟨_, ha⟩
            · simp [h'] at ha
            · exact (List.cons.inj ha).2.symm))
      invFun := fun c ↦ match c with
        | 0 => ⟨rest, (SimpleGraph.mem_neighborSet _ _ _).mpr (Or.inr ⟨b, rfl⟩)⟩
        | a + 1 => ⟨a :: b :: rest, (SimpleGraph.mem_neighborSet _ _ _).mpr (Or.inl ⟨a, rfl⟩)⟩
      left_inv := fun ⟨_, hl⟩ ↦ by
        rcases (SimpleGraph.mem_neighborSet _ _ _).mp hl with ⟨a, rfl⟩ | ⟨_, ha⟩
        · have hne : a :: b :: rest ≠ rest := fun h ↦ by
            have := congrArg List.length h; simp at this; omega
          dsimp only; rw [dite_eq_right hne]
        · obtain ⟨_, rfl⟩ := List.cons.inj ha; dsimp only; simp only [↓reduceDIte]
      right_inv := fun c ↦ by
        cases c with
        | zero => dsimp only; simp only [↓reduceDIte]
        | succ a =>
          have hne : a :: b :: rest ≠ rest := fun h ↦ by
            have := congrArg List.length h; simp at this; omega
          dsimp only; rw [dite_eq_right hne] }

private def listDropWalk : ∀ (pref suf : List ℕ), infValTreeGraph.Walk (pref ++ suf) suf
  | [], _ => .nil | a :: ps, suf => .cons (Or.inr ⟨a, rfl⟩) (listDropWalk ps suf)

private lemma listDropWalk_length :
    ∀ (pref suf : List ℕ), (listDropWalk pref suf).length = pref.length
  | [], _ => rfl | _ :: ps, suf => congrArg (· + 1) (listDropWalk_length ps suf)

/-- `infValTreeGraph` is connected. -/
theorem infValTreeGraph_connected : infValTreeGraph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hroot : ∀ w : List ℕ, infValTreeGraph.Reachable w [] := fun w ↦
    ⟨(listDropWalk w []).copy (List.append_nil w) rfl⟩
  exact (hroot u).trans (hroot v).symm

private lemma infValTreeGraph_isAcyclic : infValTreeGraph.IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  have hparent : ∀ (a : ℕ) (w : List ℕ), infValTreeGraph.IsBridge s(a :: w, w) := fun a w ↦ by
    rw [SimpleGraph.isBridge_iff]; rintro ⟨p⟩
    let side : List ℕ → Prop := fun x ↦ ∃ pref : List ℕ, x = pref ++ a :: w
    have hstep : ∀ ⦃x y : List ℕ⦄,
        (infValTreeGraph.deleteEdges {s(a :: w, w)}).Adj x y → (side x ↔ side y) := by
      intro x y ⟨hadj, hne⟩
      have hne' : s(x, y) ≠ s(a :: w, w) := fun h ↦
        hne ((SimpleGraph.fromEdgeSet_adj ..).mpr ⟨h, hadj.ne⟩)
      have hdir : ∀ (c : ℕ) (z : List ℕ), s(c :: z, z) ≠ s(a :: w, w) →
          (side (c :: z) ↔ side z) := fun c z hcz ↦ by
        refine ⟨fun ⟨pref, hp⟩ ↦ ?_, fun ⟨pref, hp⟩ ↦ ⟨c :: pref, hp ▸ rfl⟩⟩
        cases pref with
        | nil =>
          simp only [List.nil_append] at hp; obtain ⟨rfl, rfl⟩ := List.cons.inj hp
          exact False.elim (hcz rfl)
        | cons _ ps => exact ⟨ps, (List.cons.inj hp).2⟩
      rcases hadj with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · exact (hdir c x (fun h ↦ hne' (Sym2.eq_swap.trans h))).symm
      · exact hdir c y hne'
    have hwalk : ∀ ⦃x y : List ℕ⦄,
        (infValTreeGraph.deleteEdges {s(a :: w, w)}).Walk x y → (side x ↔ side y) := by
      intro x y q; induction q with
      | nil => exact Iff.rfl | cons h _ ih => exact (hstep h).trans ih
    obtain ⟨pref, hp⟩ := (hwalk p).mp ⟨[], rfl⟩
    have hlen := congrArg List.length hp; simp only [List.length_append, List.length_cons] at hlen
    omega
  intro u v hadj; rcases hadj with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rw [Sym2.eq_swap]; exact hparent a u
  · exact hparent a v

/-- `infValTreeGraph` is a tree (`SimpleGraph.IsTree`). -/
theorem infValTreeGraph_isTree : infValTreeGraph.IsTree :=
  ⟨infValTreeGraph_connected, infValTreeGraph_isAcyclic⟩

/-- Canonical graph metric on `List ℕ` from `infValTreeGraph`. -/
@[expose, instance_reducible] noncomputable def infValTreeMetricSpace : MetricSpace (List ℕ) :=
  graphMetricSpace infValTreeGraph infValTreeGraph_connected

/-- Longest common prefix length of two lists of natural numbers. -/
@[expose] def natLcp : List ℕ → List ℕ → ℕ
  | a :: as, b :: bs => if a = b then natLcp as bs + 1 else 0
  | _, _ => 0

private lemma natLcp_self : ∀ p : List ℕ, natLcp p p = p.length
  | [] => rfl | _ :: ps => by simp [natLcp, natLcp_self ps]

private lemma natLcp_le_left : ∀ p q : List ℕ, natLcp p q ≤ p.length
  | [], _ | _ :: _, [] => Nat.zero_le _
  | _ :: as, _ :: bs => by simp only [natLcp, List.length_cons]; split_ifs <;>
      [exact Nat.succ_le_succ (natLcp_le_left as bs); exact Nat.zero_le _]

private lemma natLcp_comm : ∀ p q : List ℕ, natLcp p q = natLcp q p
  | [], _ | _ :: _, [] => by cases ‹List ℕ› <;> rfl
  | a :: as, b :: bs => by
    simp only [natLcp]; split_ifs with h1 h2 h2
    · exact congrArg (· + 1) (natLcp_comm as bs)
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl

private lemma natLcp_le_right (p q : List ℕ) : natLcp p q ≤ q.length :=
  natLcp_comm p q ▸ natLcp_le_left q p

private lemma natLcp_min_le : ∀ p q r : List ℕ, min (natLcp p q) (natLcp q r) ≤ natLcp p r
  | [], _, _ | _ :: _, [], _ | _ :: _, _ :: _, [] => by simp [natLcp]
  | a :: as, b :: bs, c :: cs => by
    simp only [natLcp]; by_cases h1 : a = b
    · subst h1; by_cases h2 : a = c
      · subst h2; simp only [↓reduceIte]; have := natLcp_min_le as bs cs; omega
      · simp only [↓reduceIte, h2]; omega
    · simp only [h1, ↓reduceIte, Nat.zero_min, Nat.zero_le]

private lemma natLcp_take_eq : ∀ p q : List ℕ, p.take (natLcp p q) = q.take (natLcp p q)
  | [], _ => by simp [natLcp] | _ :: _, [] => by simp [natLcp]
  | a :: as, b :: bs => by
    simp only [natLcp]; split_ifs with h
    · subst h; simp only [List.take_succ_cons, natLcp_take_eq as bs]
    · simp

private lemma natLcp_mono_append (a : ℕ) : ∀ p q : List ℕ, natLcp p q ≤ natLcp (p ++ [a]) q
  | [], _ | _ :: _, [] => Nat.zero_le _
  | _ :: ps, _ :: qs => by simp only [List.cons_append, natLcp]; split_ifs <;>
      [exact Nat.succ_le_succ (natLcp_mono_append a ps qs); exact Nat.zero_le _]

private lemma natLcp_append_le (a : ℕ) : ∀ p q : List ℕ, natLcp (p ++ [a]) q ≤ natLcp p q + 1
  | [], [] | _ :: _, [] => by simp [natLcp]
  | [], _ :: _ => by simp only [List.nil_append, natLcp]; split_ifs <;> simp
  | _ :: ps, _ :: qs => by simp only [List.cons_append, natLcp]; split_ifs <;>
      [exact Nat.succ_le_succ (natLcp_append_le a ps qs); exact Nat.zero_le _]

/-- Exact distance formula in `infValTreeGraph`. -/
theorem infValTreeGraph_dist (u v : List ℕ) :
    infValTreeGraph.dist u v = u.length + v.length - 2 * natLcp u.reverse v.reverse := by
  let treeD (x y : List ℕ) : ℕ := x.length + y.length - 2 * natLcp x.reverse y.reverse
  have hedge : ∀ x y z : List ℕ, infValTreeGraph.Adj x y → treeD x z ≤ treeD y z + 1 := by
    intro x y z hadj
    have hstep : ∀ (a : ℕ) (w : List ℕ),
        treeD (a :: w) z ≤ treeD w z + 1 ∧ treeD w z ≤ treeD (a :: w) z + 1 := fun a w ↦ by
      dsimp only [treeD]; simp only [List.length_cons, List.reverse_cons]
      have h1 := natLcp_mono_append a w.reverse z.reverse
      have h2 := natLcp_append_le a w.reverse z.reverse
      have h3 := natLcp_le_left w.reverse z.reverse
      have h4 := natLcp_le_right w.reverse z.reverse
      have h5 := natLcp_le_left (w.reverse ++ [a]) z.reverse
      have h6 := natLcp_le_right (w.reverse ++ [a]) z.reverse
      simp only [List.length_reverse, List.length_append, List.length_singleton] at h3 h4 h5 h6
      omega
    rcases hadj with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact (hstep a x).2
    · exact (hstep a y).1
  have hle : treeD u v ≤ infValTreeGraph.dist u v := by
    obtain ⟨p, hp⟩ := infValTreeGraph_connected.exists_walk_length_eq_dist u v
    rw [← hp]; clear hp; induction p with
    | nil => dsimp only [treeD]; rw [natLcp_self, List.length_reverse]; omega
    | @cons x y z hxy _ ih =>
      simp only [SimpleGraph.Walk.length_cons]; exact (hedge x y z hxy).trans (Nat.succ_le_succ ih)
  have hge : infValTreeGraph.dist u v ≤ treeD u v := by
    let m := natLcp u.reverse v.reverse
    let p₁ := (u.reverse.drop m).reverse; let p₂ := (v.reverse.drop m).reverse
    let s := (u.reverse.take m).reverse
    have hu_eq : p₁ ++ s = u := by
      simp only [p₁, s, ← List.reverse_append, List.take_append_drop, List.reverse_reverse]
    have hv_eq : p₂ ++ s = v := by
      dsimp only [p₂, s]; rw [← List.reverse_append, natLcp_take_eq,
        List.take_append_drop, List.reverse_reverse]
    let w := ((listDropWalk p₁ s).copy hu_eq rfl).append
      ((listDropWalk p₂ s).copy hv_eq rfl).reverse
    have hlen : w.length = treeD u v := by
      have hm1 : m ≤ u.length := by
        simpa only [List.length_reverse] using natLcp_le_left u.reverse v.reverse
      have hm2 : m ≤ v.length := by
        simpa only [List.length_reverse] using natLcp_le_right u.reverse v.reverse
      simp only [w, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_copy,
        SimpleGraph.Walk.length_reverse, listDropWalk_length, p₁, p₂,
        List.length_reverse, List.length_drop, treeD]; omega
    exact hlen ▸ SimpleGraph.dist_le w
  exact le_antisymm hge hle

/-- With its graph metric, $T_\infty$ is Gromov `0`-hyperbolic. -/
theorem isDeltaHyperbolic_infValTree_zero :
    @IsDeltaHyperbolic (List ℕ) infValTreeMetricSpace.toPseudoMetricSpace 0 := by
  let _ : MetricSpace (List ℕ) := infValTreeMetricSpace
  have hdist_eq : ∀ a b : List ℕ, dist a b = (infValTreeGraph.dist a b : ℝ) := fun _ _ ↦ rfl
  simpa only [mul_zero] using isDeltaHyperbolic_two_mul_of_basepoint le_rfl ([] : List ℕ)
    fun x y z ↦ by
      have hroot : ∀ w : List ℕ, dist ([] : List ℕ) w = (w.length : ℝ) := fun w ↦ by
        rw [hdist_eq, infValTreeGraph_dist]; simp [natLcp]
      have hgp : ∀ a b : List ℕ, Metric.gromovProduct ([] : List ℕ) a b =
          (natLcp a.reverse b.reverse : ℝ) := fun a b ↦ by
        rw [Metric.gromovProduct_eq, hroot a, hroot b, hdist_eq, infValTreeGraph_dist]
        have hla := natLcp_le_left a.reverse b.reverse
        have hlb := natLcp_le_right a.reverse b.reverse
        simp only [List.length_reverse] at hla hlb
        have hsub : ((a.length + b.length - 2 * natLcp a.reverse b.reverse : ℕ) : ℝ) =
            (a.length : ℝ) + (b.length : ℝ) - 2 * (natLcp a.reverse b.reverse : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hsub]; ring
      rw [hgp x y, hgp y z, hgp x z, sub_zero]
      have hmin : (min (natLcp x.reverse y.reverse) (natLcp y.reverse z.reverse) : ℝ) =
          min (natLcp x.reverse y.reverse : ℝ) (natLcp y.reverse z.reverse : ℝ) := by
        exact_mod_cast (Nat.cast_min ..).symm
      rw [← hmin]; exact_mod_cast natLcp_min_le x.reverse y.reverse z.reverse

/-- A subset `S : Set (List ℕ)` is a *subtree* of $T_\infty$ if `(infValTreeGraph.induce S)` is
connected (hence a tree, since `infValTreeGraph` is acyclic). -/
@[expose] def IsInfValSubtree (S : Set (List ℕ)) : Prop := (infValTreeGraph.induce S).Connected

private lemma isTree_induce_dist_eq {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {S : Set V} (hS : (G.induce S).Connected) (u v : S) :
    (G.induce S).dist u v = G.dist u.1 v.1 := by
  obtain ⟨p, hp⟩ := hS.exists_walk_length_eq_dist u v
  let emb : G.induce S ↪g G := SimpleGraph.Embedding.induce S
  let q : G.Walk u.1 v.1 := p.map emb.toHom
  have hq_path : q.IsPath := (p.isPath_of_length_eq_dist hp).map emb.injective
  obtain ⟨r, hr⟩ := hT.connected.exists_walk_length_eq_dist u.1 v.1
  have hr_path : r.IsPath := r.isPath_of_length_eq_dist hr
  have _ := hT.isAcyclic.subsingleton_path u.1 v.1
  have heq : q = r :=
    congrArg Subtype.val (Subsingleton.elim (⟨q, hq_path⟩ : {w : G.Walk u.1 v.1 // w.IsPath})
      ⟨r, hr_path⟩)
  rw [← hp, ← hr, ← congrArg SimpleGraph.Walk.length heq]
  exact (SimpleGraph.Walk.length_map _ _).symm

/-- Nonempty intersection of two connected induced subgraphs of a tree is connected. -/
lemma isTree_induce_inter_connected {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {A B : Set V} (hA : (G.induce A).Connected) (hB : (G.induce B).Connected)
    (hne : (A ∩ B).Nonempty) : (G.induce (A ∩ B)).Connected := by
  have _ : Nonempty (↥(A ∩ B)) := hne.to_subtype
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨pA, hpA⟩ := (⟨hA, hT.isAcyclic.induce A⟩ : (G.induce A).IsTree).existsUnique_path
    ⟨u.1, u.2.1⟩ ⟨v.1, v.2.1⟩
  obtain ⟨pB, hpB⟩ := (⟨hB, hT.isAcyclic.induce B⟩ : (G.induce B).IsTree).existsUnique_path
    ⟨u.1, u.2.2⟩ ⟨v.1, v.2.2⟩
  let embA : G.induce A ↪g G := SimpleGraph.Embedding.induce A
  let embB : G.induce B ↪g G := SimpleGraph.Embedding.induce B
  let qA : G.Walk u.1 v.1 := pA.map embA.toHom
  let qB : G.Walk u.1 v.1 := pB.map embB.toHom
  have _ := hT.isAcyclic.subsingleton_path u.1 v.1
  have hq : qA = qB := congrArg Subtype.val
    (Subsingleton.elim (⟨qA, hpA.1.map embA.injective⟩ : {w : G.Walk u.1 v.1 // w.IsPath})
      ⟨qB, hpB.1.map embB.injective⟩)
  have hmem : ∀ w ∈ qA.support, w ∈ A ∩ B := fun w hw ↦ by
    refine ⟨?_, ?_⟩
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp
        (Eq.mp (congrArg (w ∈ ·) (SimpleGraph.Walk.support_map embA.toHom pA)) hw)
      exact x.2
    · rw [hq] at hw
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp
        (Eq.mp (congrArg (w ∈ ·) (SimpleGraph.Walk.support_map embB.toHom pB)) hw)
      exact x.2
  have hlift : ∀ {x y : V} (hx : x ∈ A ∩ B) (hy : y ∈ A ∩ B) (q : G.Walk x y),
      (∀ z ∈ q.support, z ∈ A ∩ B) → (G.induce (A ∩ B)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y hx hy q hq_mem; induction q with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x z y hxz _ ih =>
      have hz : z ∈ A ∩ B := hq_mem z (by simp [SimpleGraph.Walk.start_mem_support])
      exact (SimpleGraph.Adj.reachable
          (show (G.induce (A ∩ B)).Adj ⟨x, hx⟩ ⟨z, hz⟩ from hxz)).trans
        (ih hz hy fun w hw ↦ hq_mem w (List.mem_cons_of_mem x hw))
  exact hlift u.2 v.2 qA hmem

/-- **Erratum witness (1) for `\label{examples marked}` (3) (`hyperbolicUrysohn.tex:270`)**:
the radius-`1` star subtree `{[]} ∪ {[n] | n : ℕ}` of $T_\infty$ has diameter `2`, yet contains
uncountably many nonempty connected subtrees, violating `MarkedMetricSpace.countable_distinguished`.
-/
theorem uncountable_subtrees_of_rootStar :
    let rootStar : Set (List ℕ) := {w | w = [] ∨ ∃ n : ℕ, w = [n]}
    IsInfValSubtree rootStar ∧
      (∀ u ∈ rootStar, ∀ v ∈ rootStar, infValTreeGraph.dist u v ≤ 2) ∧
      ¬ Set.Countable {S : Set (List ℕ) | S ⊆ rootStar ∧ IsInfValSubtree S} := by
  let rootStar : Set (List ℕ) := {w | w = [] ∨ ∃ n : ℕ, w = [n]}
  have hstar_conn : ∀ A : Set ℕ, IsInfValSubtree ({[]} ∪ (fun n ↦ [n]) '' A) := fun A ↦ by
    let S : Set (List ℕ) := {[]} ∪ (fun n ↦ [n]) '' A
    have h0 : ([] : List ℕ) ∈ S := Or.inl rfl; have _ : Nonempty S := ⟨⟨[], h0⟩⟩
    refine ⟨fun u v ↦ ?_⟩
    have hto0 : ∀ x : S, (infValTreeGraph.induce S).Reachable x ⟨[], h0⟩ := fun x ↦ by
      rcases x.2 with hx0 | ⟨n, _, hxn⟩
      · have : x = ⟨[], h0⟩ := Subtype.ext hx0; rw [this]
      · exact SimpleGraph.Adj.reachable (Or.inr ⟨n, hxn.symm⟩)
    exact (hto0 u).trans (hto0 v).symm
  have hrootEq : rootStar = {[]} ∪ (fun n ↦ [n]) '' Set.univ := by ext w; simp [rootStar, eq_comm]
  refine ⟨?_, ?_, ?_⟩
  · change IsInfValSubtree rootStar
    rw [hrootEq]
    exact hstar_conn Set.univ
  · intro u hu v hv; rw [infValTreeGraph_dist]
    rcases hu with rfl | ⟨m, rfl⟩ <;> rcases hv with rfl | ⟨n, rfl⟩ <;> simp [natLcp]
  · intro hcnt
    let φ : (ℕ → Bool) → {S : Set (List ℕ) // S ⊆ rootStar ∧ IsInfValSubtree S} := fun s ↦
      ⟨{[]} ∪ (fun n ↦ [n]) '' {n | s n = true},
        fun _ h ↦ h.elim (fun h ↦ h ▸ Or.inl rfl) (fun ⟨n, _, hn⟩ ↦ hn ▸ Or.inr ⟨n, rfl⟩),
        hstar_conn _⟩
    have hinj : Injective φ := fun s₁ s₂ hEq ↦ by
      have hset := congrArg Subtype.val hEq; ext n
      have hmem : ([n] : List ℕ) ∈ ({[]} ∪ (fun k ↦ [k]) '' {k | s₁ k = true} : Set (List ℕ)) ↔
          ([n] : List ℕ) ∈ ({[]} ∪ (fun k ↦ [k]) '' {k | s₂ k = true} : Set (List ℕ)) := by
        change ([n] : List ℕ) ∈ (φ s₁).1 ↔ ([n] : List ℕ) ∈ (φ s₂).1
        rw [hset]
      simp only [Set.mem_union, Set.mem_singleton_iff, List.cons_ne_nil, false_or, Set.mem_image,
        Set.mem_ofPred_eq, List.cons.injEq, and_true, exists_eq_right] at hmem
      cases h1 : s₁ n <;> cases h2 : s₂ n <;> simp_all
    have hcnt_bool : Countable (ℕ → Bool) := @Function.Injective.countable _ _ hcnt φ hinj
    obtain ⟨f, hf⟩ := @exists_surjective_nat (ℕ → Bool) _ hcnt_bool
    obtain ⟨n, hn⟩ := hf (fun m ↦ !(f m m))
    have hnn := congrFun hn n; cases h : f n n <;> simp [h] at hnn

/-- **Erratum witness (2) for `\label{examples marked}` (3) (`hyperbolicUrysohn.tex:270`)**:
$T_\infty$ contains an uncountable family `T : (ℕ → Bool) → Set (List ℕ)` of connected subtrees of
diameter at most `4` that are pairwise non-isometric, so the literal class of all finite-diameter
subtrees of $T_\infty$ is not even essentially countable up to isometry. -/
theorem uncountable_nonisometric_diam_four_subtrees_infValTree :
    ∃ T : (ℕ → Bool) → Set (List ℕ),
      (∀ s, IsInfValSubtree (T s)) ∧
      (∀ s, ∀ u ∈ T s, ∀ v ∈ T s, infValTreeGraph.dist u v ≤ 4) ∧
      ∀ s₁ s₂, s₁ ≠ s₂ →
        ¬ Nonempty (let _ : MetricSpace (List ℕ) := infValTreeMetricSpace; ↥(T s₁) ≃ᵢ ↥(T s₂)) := by
  let T : (ℕ → Bool) → Set (List ℕ) := fun s ↦
    {w | w = [] ∨ (∃ n : ℕ, w = [n]) ∨ ∃ (n j : ℕ), s n = true ∧ j < n + 2 ∧ w = [j, n]}
  refine ⟨T, ?_, ?_, ?_⟩
  · intro s; have h0 : ([] : List ℕ) ∈ T s := Or.inl rfl; have _ : Nonempty (T s) := ⟨⟨[], h0⟩⟩
    refine ⟨fun u v ↦ ?_⟩
    have hto0 : ∀ x : T s, (infValTreeGraph.induce (T s)).Reachable x ⟨[], h0⟩ := fun x ↦ by
      rcases x.2 with hx0 | ⟨n, hxn⟩ | ⟨n, j, _, _, hxw⟩
      · have : x = ⟨[], h0⟩ := Subtype.ext hx0; rw [this]
      · exact SimpleGraph.Adj.reachable (Or.inr ⟨n, hxn⟩)
      · have hn : ([n] : List ℕ) ∈ T s := Or.inr (Or.inl ⟨n, rfl⟩)
        exact (SimpleGraph.Adj.reachable (show (infValTreeGraph.induce (T s)).Adj x ⟨[n], hn⟩ from
            Or.inr ⟨j, hxw⟩)).trans
          (SimpleGraph.Adj.reachable (Or.inr ⟨n, rfl⟩))
    exact (hto0 u).trans (hto0 v).symm
  · intro s u hu v hv; rw [infValTreeGraph_dist]
    have hlen : ∀ w ∈ T s, w.length ≤ 2 := by
      rintro w (rfl | ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩) <;> simp
    have h1 := hlen u hu; have h2 := hlen v hv; omega
  · intro s₁ s₂ hne ⟨e⟩; let _ : MetricSpace (List ℕ) := infValTreeMetricSpace
    let giso : infValTreeGraph.induce (T s₁) ≃g infValTreeGraph.induce (T s₂) :=
      ⟨e.toEquiv, fun {u v} ↦ by
        have hd : (infValTreeGraph.dist (e u).1 (e v).1 : ℝ) =
            (infValTreeGraph.dist u.1 v.1 : ℝ) := e.dist_eq u v
        have hdn : infValTreeGraph.dist (e u).1 (e v).1 = infValTreeGraph.dist u.1 v.1 := by
          exact_mod_cast hd
        change infValTreeGraph.Adj (e u).1 (e v).1 ↔ infValTreeGraph.Adj u.1 v.1
        rw [← SimpleGraph.dist_eq_one_iff_adj, ← SimpleGraph.dist_eq_one_iff_adj, hdn]⟩
    have hinf_deg : ∀ (s : ℕ → Bool) (x : T s),
        Infinite ((infValTreeGraph.induce (T s)).neighborSet x) ↔ x.1 = [] := fun s x ↦ by
      constructor
      · intro hinf; rcases x.2 with hx0 | ⟨n, hxn⟩ | ⟨n, j, _, _, hxw⟩
        · exact hx0
        · exfalso
          let f : ((infValTreeGraph.induce (T s)).neighborSet x) → Option (Fin (n + 2)) :=
            fun y ↦ if y.1.1 = [] then none else match y.1.1 with
              | j :: _ => if hj : j < n + 2 then some ⟨j, hj⟩ else none | [] => none
          have hfin_nb : Finite ((infValTreeGraph.induce (T s)).neighborSet x) := by
            refine Finite.of_injective f fun y₁ y₂ hEq ↦ ?_
            have hcase : ∀ y : (infValTreeGraph.induce (T s)).neighborSet x,
                y.1.1 = [] ∨ ∃ j : ℕ, ∃ _ : j < n + 2, y.1.1 = [j, n] := fun y ↦ by
              have hadj : infValTreeGraph.Adj x.1 y.1.1 := y.2; rw [hxn] at hadj
              rcases hadj with ⟨j, hjy⟩ | ⟨_, ha⟩
              · rcases y.1.2 with h0 | ⟨_, hm⟩ | ⟨_, k, _, hk, hmk⟩
                · rw [h0] at hjy; cases hjy
                · rw [hm] at hjy; cases hjy
                · rw [hmk] at hjy; obtain ⟨rfl, hm'⟩ := List.cons.inj hjy
                  obtain ⟨rfl, -⟩ := List.cons.inj hm'; exact Or.inr ⟨k, hk, hmk⟩
              · exact Or.inl (List.cons.inj ha).2.symm
            rcases hcase y₁ with h1 | ⟨j₁, hj₁, h1⟩ <;> rcases hcase y₂ with h2 | ⟨j₂, hj₂, h2⟩
            · exact Subtype.ext (Subtype.ext (h1.trans h2.symm))
            · have hf1 : f y₁ = none := by simp [f, h1]
              have hf2 : f y₂ = some ⟨j₂, hj₂⟩ := by simp [f, h2, hj₂]
              rw [hf1, hf2] at hEq; cases hEq
            · have hf1 : f y₁ = some ⟨j₁, hj₁⟩ := by simp [f, h1, hj₁]
              have hf2 : f y₂ = none := by simp [f, h2]
              rw [hf1, hf2] at hEq; cases hEq
            · have hf1 : f y₁ = some ⟨j₁, hj₁⟩ := by simp [f, h1, hj₁]
              have hf2 : f y₂ = some ⟨j₂, hj₂⟩ := by simp [f, h2, hj₂]
              rw [hf1, hf2] at hEq
              have hj_eq : j₁ = j₂ := congrArg Fin.val (Option.some.inj hEq)
              exact Subtype.ext (Subtype.ext (by rw [h1, h2, hj_eq]))
          exact @not_finite _ hinf hfin_nb
        · exfalso
          have hsub : Subsingleton ((infValTreeGraph.induce (T s)).neighborSet x) :=
            ⟨fun y₁ y₂ ↦ by
              have honly : ∀ y : (infValTreeGraph.induce (T s)).neighborSet x, y.1.1 = [n] :=
                fun y ↦ by
                  have hadj : infValTreeGraph.Adj x.1 y.1.1 := y.2; rw [hxw] at hadj
                  rcases hadj with ⟨_, hay⟩ | ⟨_, ha⟩
                  · rcases y.1.2 with h0 | ⟨_, hm⟩ | ⟨_, _, _, _, hmk⟩ <;>
                      [rw [h0] at hay; rw [hm] at hay; rw [hmk] at hay] <;>
                      (have := congrArg List.length hay; simp at this)
                  · exact (List.cons.inj ha).2.symm
              exact Subtype.ext (Subtype.ext ((honly y₁).trans (honly y₂).symm))⟩
          exact @not_finite _ hinf inferInstance
      · intro hx0
        refine Infinite.of_injective
          (fun n : ℕ ↦ (⟨⟨[n], Or.inr (Or.inl ⟨n, rfl⟩)⟩, by
            change infValTreeGraph.Adj x.1 [n]; rw [hx0]; exact Or.inl ⟨n, rfl⟩⟩ :
            (infValTreeGraph.induce (T s)).neighborSet x))
          fun _ _ h ↦ (List.cons.inj (congrArg
            (fun y : (infValTreeGraph.induce (T s)).neighborSet x ↦ y.1.1) h)).1
    have hnb_card : ∀ (s : ℕ → Bool) (n : ℕ),
        (s n = true → Nonempty (((infValTreeGraph.induce (T s)).neighborSet
          ⟨[n], Or.inr (Or.inl ⟨n, rfl⟩)⟩) ≃ Fin (n + 3))) ∧
        (s n = false → Nonempty (((infValTreeGraph.induce (T s)).neighborSet
          ⟨[n], Or.inr (Or.inl ⟨n, rfl⟩)⟩) ≃ Fin 1)) := fun s n ↦ by
      constructor
      · intro hsn
        let toF : ((infValTreeGraph.induce (T s)).neighborSet ⟨[n], Or.inr (Or.inl ⟨n, rfl⟩)⟩) →
            Fin (n + 3) := fun y ↦ if y.1.1 = [] then ⟨0, by omega⟩ else match y.1.1 with
              | j :: _ => if hj : j < n + 2 then ⟨j + 1, by omega⟩ else ⟨0, by omega⟩
              | [] => ⟨0, by omega⟩
        let invF : Fin (n + 3) →
            ((infValTreeGraph.induce (T s)).neighborSet ⟨[n], Or.inr (Or.inl ⟨n, rfl⟩)⟩) :=
          fun i ↦ if hi : i.1 = 0 then ⟨⟨[], Or.inl rfl⟩, Or.inr ⟨n, rfl⟩⟩
            else ⟨⟨[i.1 - 1, n], Or.inr (Or.inr ⟨n, i.1 - 1, hsn, by omega, rfl⟩)⟩,
              Or.inl ⟨i.1 - 1, rfl⟩⟩
        refine ⟨⟨toF, invF, fun y ↦ ?_, fun i ↦ ?_⟩⟩
        · have hadj : infValTreeGraph.Adj [n] y.1.1 := y.2
          rcases hadj with ⟨_, hjy⟩ | ⟨_, ha⟩
          · rcases y.1.2 with h0 | ⟨_, hm⟩ | ⟨_, _, _, hk, hmk⟩
            · rw [h0] at hjy; cases hjy
            · rw [hm] at hjy; cases hjy
            · rw [hmk] at hjy; obtain ⟨rfl, hm'⟩ := List.cons.inj hjy
              obtain ⟨rfl, -⟩ := List.cons.inj hm'
              apply Subtype.ext; apply Subtype.ext
              simp only [toF, invF, hmk, List.cons_ne_nil, ↓reduceDIte, ↓reduceIte, hk,
                Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
          · obtain ⟨-, h0⟩ := List.cons.inj ha
            apply Subtype.ext; apply Subtype.ext; simp [toF, invF, h0.symm]
        · apply Fin.ext; dsimp only [invF, toF]; by_cases hi : i.1 = 0
          · simp [hi]
          · have hlt : i.1 - 1 < n + 2 := by omega
            simp only [hi, ↓reduceDIte, List.cons_ne_nil, ↓reduceIte, hlt]; omega
      · intro hsn
        refine ⟨⟨fun _ ↦ 0, fun _ ↦ ⟨⟨[], Or.inl rfl⟩, Or.inr ⟨n, rfl⟩⟩, fun y ↦ ?_,
          fun _ ↦ Subsingleton.elim _ _⟩⟩
        have hadj : infValTreeGraph.Adj [n] y.1.1 := y.2
        rcases hadj with ⟨_, hjy⟩ | ⟨_, ha⟩
        · rcases y.1.2 with h0 | ⟨_, hm⟩ | ⟨_, _, hsm, _, hmk⟩
          · rw [h0] at hjy; cases hjy
          · rw [hm] at hjy; cases hjy
          · rw [hmk] at hjy; obtain ⟨rfl, hm'⟩ := List.cons.inj hjy
            obtain ⟨rfl, -⟩ := List.cons.inj hm'; rw [hsn] at hsm; cases hsm
        · exact Subtype.ext (Subtype.ext (List.cons.inj ha).2)
    have hroot : (e ⟨[], Or.inl rfl⟩).1 = [] :=
      (hinf_deg s₂ _).mp ((giso.mapNeighborSet ⟨[], Or.inl rfl⟩).infinite_iff.mp
        ((hinf_deg s₁ ⟨[], Or.inl rfl⟩).mpr rfl))
    have h_exists_deg : ∀ (s : ℕ → Bool) (k : ℕ),
        (∃ v : T s, (infValTreeGraph.induce (T s)).Adj ⟨[], Or.inl rfl⟩ v ∧
          Nonempty (((infValTreeGraph.induce (T s)).neighborSet v) ≃ Fin (k + 3))) ↔
        s k = true := fun s k ↦ by
      refine ⟨fun ⟨v, hadj, ⟨ev⟩⟩ ↦ ?_, fun hsk ↦
        ⟨⟨[k], Or.inr (Or.inl ⟨k, rfl⟩)⟩, Or.inl ⟨k, rfl⟩, (hnb_card s k).1 hsk⟩⟩
      have ⟨m, hvm⟩ : ∃ m : ℕ, v.1 = [m] := by
        rcases hadj with ⟨m, hm⟩ | ⟨_, hm⟩
        · exact ⟨m, hm⟩
        · cases hm
      have hv_eq : v = ⟨[m], Or.inr (Or.inl ⟨m, rfl⟩)⟩ := Subtype.ext hvm; subst hv_eq
      cases hsm : s m
      · obtain ⟨e1⟩ := (hnb_card s m).2 hsm
        have hcard := Fintype.card_congr (e1.symm.trans ev); simp at hcard
      · obtain ⟨em⟩ := (hnb_card s m).1 hsm
        have hcard := Fintype.card_congr (em.symm.trans ev)
        simp only [Fintype.card_fin] at hcard; exact (show m = k by omega) ▸ hsm
    refine hne (funext fun k ↦ ?_)
    have hroot_eq : giso ⟨[], Or.inl rfl⟩ = ⟨[], Or.inl rfl⟩ := Subtype.ext hroot
    have hiff : s₁ k = true ↔ s₂ k = true := by
      rw [← h_exists_deg s₁ k, ← h_exists_deg s₂ k]
      refine ⟨fun ⟨v, hadj, ⟨ev⟩⟩ ↦ ?_, fun ⟨w, hadj, ⟨ew⟩⟩ ↦ ?_⟩
      · have hadj2 := giso.map_rel_iff.mpr hadj
        rw [hroot_eq] at hadj2
        exact ⟨e v, hadj2, ⟨(giso.mapNeighborSet v).symm.trans ev⟩⟩
      · have hadj1 := giso.symm.map_rel_iff.mpr hadj
        have hsym_root : giso.symm ⟨[], Or.inl rfl⟩ = ⟨[], Or.inl rfl⟩ :=
          giso.injective (by rw [giso.apply_symm_apply, hroot_eq])
        rw [hsym_root] at hadj1
        exact ⟨e.symm w, hadj1, ⟨(giso.symm.mapNeighborSet w).symm.trans ew⟩⟩
    cases h1 : s₁ k <;> cases h2 : s₂ k <;> simp_all

/-- **Repaired marked Fraïssé limit for `\label{examples marked}` (3)**: $T_\infty$ equipped with
its finite nonempty subtrees as distinguished subsets. -/
@[expose] noncomputable def infValTreeMarkedSpace : MarkedMetricSpace.{0} where
  carrier := List ℕ
  metricSpace := infValTreeMetricSpace
  distinguished := {S : Set (List ℕ) | S.Finite ∧ IsInfValSubtree S}
  countable_distinguished := by
    classical
    refine (Set.countable_range (fun s : Finset (List ℕ) ↦ (s : Set (List ℕ)))).mono fun S hS ↦ ?_
    exact Set.mem_range.mpr ⟨hS.1.toFinset, hS.1.coe_toFinset⟩
  inter_mem _ _ hA hB hne :=
    ⟨hA.1.subset Set.inter_subset_left,
      isTree_induce_inter_connected infValTreeGraph_isTree hA.2 hB.2 hne⟩

@[simp, grind =]
lemma mem_infValTreeMarkedSpace_distinguished_iff {S : Set (List ℕ)} :
    S ∈ infValTreeMarkedSpace.distinguished ↔ S.Finite ∧ IsInfValSubtree S := Iff.rfl

/-- The marked class of finite nonempty trees equipped with their graph metric and all nonempty
connected induced subgraphs (subtrees) as distinguished subsets (the sharp repair of
`\label{examples marked}` (3)). -/
@[expose] def finiteSubtreeMarkedClass : Set MarkedMetricSpace.{0} :=
  {M : MarkedMetricSpace.{0} |
    Finite M ∧ Nonempty M ∧ IsGraphMetric M ∧ (unitGraph M).IsTree ∧
      M.distinguished = {S : Set M | ((unitGraph M).induce S).Connected}}

@[simp, grind =]
lemma mem_finiteSubtreeMarkedClass_iff {M : MarkedMetricSpace.{0}} :
    M ∈ finiteSubtreeMarkedClass ↔
      Finite M ∧ Nonempty M ∧ IsGraphMetric M ∧ (unitGraph M).IsTree ∧
        M.distinguished = {S : Set M | ((unitGraph M).induce S).Connected} := Iff.rfl

private lemma isTree_induce_isMetricConvex {X : Type*} [MetricSpace X] (hgm : IsGraphMetric X)
    (hT : (unitGraph X).IsTree) {S : Set X} (hS : ((unitGraph X).induce S).Connected) :
    IsMetricConvex S := by
  have hdistX := (isGraphMetricSpace_iff.mp hgm).2
  rw [isMetricConvex_iff]; intro a c b ha hc hgeo
  rw [isGeodeticTriple_iff, ← hdistX a c, ← hdistX a b, ← hdistX b c] at hgeo
  have hgeo_nat : (unitGraph X).dist a c = (unitGraph X).dist a b + (unitGraph X).dist b c := by
    exact_mod_cast hgeo
  obtain ⟨p₁, hp₁⟩ := hT.connected.exists_walk_length_eq_dist a b
  obtain ⟨p₂, hp₂⟩ := hT.connected.exists_walk_length_eq_dist b c
  let p : (unitGraph X).Walk a c := p₁.append p₂
  have hp_path : p.IsPath := p.isPath_of_length_eq_dist (by
    simp only [p, SimpleGraph.Walk.length_append, hp₁, hp₂, hgeo_nat])
  obtain ⟨qS, hqS⟩ :=
    (⟨hS, hT.isAcyclic.induce S⟩ : ((unitGraph X).induce S).IsTree).existsUnique_path
      ⟨a, ha⟩ ⟨c, hc⟩
  let emb : (unitGraph X).induce S ↪g unitGraph X := SimpleGraph.Embedding.induce S
  let q : (unitGraph X).Walk a c := qS.map emb.toHom
  have hq_path : q.IsPath := hqS.1.map emb.injective
  have _ := hT.isAcyclic.subsingleton_path a c
  have heq : p = q := congrArg Subtype.val
    (Subsingleton.elim (⟨p, hp_path⟩ : {w : (unitGraph X).Walk a c // w.IsPath}) ⟨q, hq_path⟩)
  have hb_mem : b ∈ p.support := by
    simp only [p, SimpleGraph.Walk.support_append, List.mem_append]
    exact Or.inl (SimpleGraph.Walk.end_mem_support p₁)
  rw [heq] at hb_mem
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp
    (Eq.mp (congrArg (b ∈ ·) (SimpleGraph.Walk.support_map emb.toHom qS)) hb_mem)
  exact x.2

private lemma exists_subtree_graph_emb_extend {V : Type} [Fintype V] {G : SimpleGraph V}
    (hT : G.IsTree) : ∀ (n : ℕ) (S : Set V), Fintype.card V - S.ncard = n →
      (G.induce S).Connected → ∀ (f : (G.induce S) ↪g infValTreeGraph),
      ∃ g : G ↪g infValTreeGraph, ∀ s : S, g s.1 = f s := by
  intro n; induction n with
  | zero =>
    intro S hcard _ f; classical
    have hS_univ : S = Set.univ := by
      by_contra hnot
      obtain ⟨v, hv⟩ := Set.nonempty_compl.mpr hnot
      have h1 : (insert v S).ncard = S.ncard + 1 := Set.ncard_insert_of_notMem hv (Set.toFinite S)
      have h2 : (insert v S).ncard ≤ Fintype.card V :=
        (Set.ncard_le_ncard (Set.subset_univ (insert v S))
          (Set.toFinite (Set.univ : Set V))).trans_eq
          (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])
      omega
    refine ⟨{ toFun := fun v ↦ f ⟨v, hS_univ ▸ trivial⟩
              inj' := fun _ _ h ↦ congrArg Subtype.val (f.injective h)
              map_rel_iff' := fun {_ _} ↦ f.map_rel_iff }, fun _ ↦ rfl⟩
  | succ k ih =>
    intro S hcard hSconn f; classical
    have hne_compl : (Sᶜ : Set V).Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
      subst hempty; rw [Set.ncard_univ, Nat.card_eq_fintype_card] at hcard; omega
    obtain ⟨v₀, hv₀⟩ := hne_compl
    obtain ⟨s₀, hs₀⟩ := Set.nonempty_coe_sort.mp hSconn.nonempty
    obtain ⟨p, _⟩ := hT.existsUnique_path v₀ s₀
    have hwalk : ∀ {x y : V} (q : G.Walk x y), x ∉ S → y ∈ S →
        ∃ (u : S) (w : V), w ∉ S ∧ G.Adj u.1 w := by
      intro x y q hx hy; induction q with
      | nil => exact False.elim (hx hy)
      | @cons x z _ hxz _ ihq =>
        by_cases hz : z ∈ S
        · exact ⟨⟨z, hz⟩, x, hx, hxz.symm⟩
        · exact ihq hz hy
    obtain ⟨u, w, hwS, huw⟩ := hwalk p hv₀ hs₀
    have hinf_nb : Infinite (infValTreeGraph.neighborSet (f u)) :=
      (infValTreeNeighborEquiv (f u)).infinite_iff.mpr inferInstance
    have hex_nb : ∃ y : infValTreeGraph.neighborSet (f u), y.1 ∉ Set.range f := by
      by_contra hall; push Not at hall
      have _ : Finite (Set.range f) := Set.finite_range f
      let g : infValTreeGraph.neighborSet (f u) → Set.range f := fun y ↦ ⟨y.1, hall y⟩
      exact hinf_nb.not_finite (Finite.of_injective g fun _ _ h ↦
        Subtype.ext (congrArg (Subtype.val : Set.range f → List ℕ) h))
    obtain ⟨⟨y, hy_adj⟩, hy_not⟩ := hex_nb
    have hy_adj' : infValTreeGraph.Adj (f u) y := hy_adj
    let S' : Set V := insert w S
    have hS'conn : (G.induce S').Connected := by
      have _ : Nonempty S' := ⟨⟨u.1, Or.inr u.2⟩⟩; refine ⟨fun a b ↦ ?_⟩
      have hto : ∀ x : S', (G.induce S').Reachable x ⟨u.1, Or.inr u.2⟩ := fun x ↦ by
        rcases x.2 with hxw | hxS
        · have hx_eq : x = ⟨w, Or.inl rfl⟩ := Subtype.ext hxw
          rw [hx_eq]; exact SimpleGraph.Adj.reachable huw.symm
        · obtain ⟨q⟩ := hSconn ⟨x.1, hxS⟩ u
          let incHom : G.induce S →g G.induce S' := ⟨fun z ↦ ⟨z.1, Or.inr z.2⟩, fun h ↦ h⟩
          exact ⟨q.map incHom⟩
      exact (hto a).trans (hto b).symm
    have huniq_adj : ∀ s : S, G.Adj w s.1 → s = u := fun s hws ↦ by
      by_contra hsu
      obtain ⟨qS, hqS⟩ :=
        (⟨hSconn, hT.isAcyclic.induce S⟩ : (G.induce S).IsTree).existsUnique_path u s
      let emb : G.induce S ↪g G := SimpleGraph.Embedding.induce S
      let q : G.Walk u.1 s.1 := qS.map emb.toHom
      have hw_not_supp : w ∉ q.support := fun hwq ↦ by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp
          (Eq.mp (congrArg (w ∈ ·) (SimpleGraph.Walk.support_map emb.toHom qS)) hwq)
        exact hwS x.2
      let p2 : G.Walk u.1 s.1 := .cons huw (.cons hws .nil)
      have hp2_path : p2.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]
        simp [p2, huw.ne, hws.ne, Subtype.coe_ne_coe.mpr (Ne.symm hsu)]
      have _ := hT.isAcyclic.subsingleton_path u.1 s.1
      have heq : p2 = q := congrArg Subtype.val
        (Subsingleton.elim (⟨p2, hp2_path⟩ : {r : G.Walk u.1 s.1 // r.IsPath})
          ⟨q, hqS.1.map emb.injective⟩)
      exact hw_not_supp (heq ▸ by simp [p2])
    have huniq_adj_T : ∀ s : S, infValTreeGraph.Adj y (f s) → s = u := fun s hys ↦ by
      by_contra hsu
      obtain ⟨qS, hqS⟩ :=
        (⟨hSconn, hT.isAcyclic.induce S⟩ : (G.induce S).IsTree).existsUnique_path u s
      let q : infValTreeGraph.Walk (f u) (f s) := qS.map f.toHom
      have hy_not_supp : y ∉ q.support := fun hyq ↦ by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp
          (Eq.mp (congrArg (y ∈ ·) (SimpleGraph.Walk.support_map f.toHom qS)) hyq)
        exact hy_not ⟨x, rfl⟩
      let p2 : infValTreeGraph.Walk (f u) (f s) := .cons hy_adj' (.cons hys .nil)
      have hp2_path : p2.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]
        simp [p2, hy_adj'.ne, hys.ne, f.injective.ne (Ne.symm hsu)]
      have _ := infValTreeGraph_isAcyclic.subsingleton_path (f u) (f s)
      have heq : p2 = q := congrArg Subtype.val
        (Subsingleton.elim (⟨p2, hp2_path⟩ : {r : infValTreeGraph.Walk (f u) (f s) // r.IsPath})
          ⟨q, hqS.1.map f.injective⟩)
      exact hy_not_supp (heq ▸ by simp [p2])
    let f'Fun : S' → List ℕ := fun x ↦ if hx : x.1 ∈ S then f ⟨x.1, hx⟩ else y
    let f' : (G.induce S') ↪g infValTreeGraph :=
      { toFun := f'Fun
        inj' := fun a b h ↦ by
          dsimp only [f'Fun] at h; by_cases ha : a.1 ∈ S <;> by_cases hb : b.1 ∈ S
          · simp only [ha, hb, ↓reduceDIte] at h
            exact Subtype.ext (congrArg (Subtype.val : S → V) (f.injective h))
          · simp only [ha, hb, ↓reduceDIte] at h; exact False.elim (hy_not ⟨⟨a.1, ha⟩, h⟩)
          · simp only [ha, hb, ↓reduceDIte] at h; exact False.elim (hy_not ⟨⟨b.1, hb⟩, h.symm⟩)
          · exact Subtype.ext ((a.2.resolve_right ha).trans (b.2.resolve_right hb).symm)
        map_rel_iff' := fun {a b} ↦ by
          change infValTreeGraph.Adj (f'Fun a) (f'Fun b) ↔ G.Adj a.1 b.1
          dsimp only [f'Fun]; by_cases ha : a.1 ∈ S <;> by_cases hb : b.1 ∈ S
          · simp only [ha, hb, ↓reduceDIte]; exact f.map_rel_iff
          · simp only [ha, hb, ↓reduceDIte]
            change infValTreeGraph.Adj (f ⟨a.1, ha⟩) y ↔ G.Adj a.1 b.1
            rw [b.2.resolve_right hb, infValTreeGraph.adj_comm, G.adj_comm]
            exact ⟨fun h ↦ by
                rw [congrArg (Subtype.val : S → V) (huniq_adj_T ⟨a.1, ha⟩ h)]; exact huw.symm,
              fun h ↦ by rw [huniq_adj ⟨a.1, ha⟩ h]; exact hy_adj'.symm⟩
          · simp only [ha, hb, ↓reduceDIte]
            change infValTreeGraph.Adj y (f ⟨b.1, hb⟩) ↔ G.Adj a.1 b.1
            rw [a.2.resolve_right ha]
            exact ⟨fun h ↦ by
                rw [congrArg (Subtype.val : S → V) (huniq_adj_T ⟨b.1, hb⟩ h)]; exact huw.symm,
              fun h ↦ by rw [huniq_adj ⟨b.1, hb⟩ h]; exact hy_adj'.symm⟩
          · simp only [ha, hb, ↓reduceDIte]
            rw [a.2.resolve_right ha, b.2.resolve_right hb]; simp }
    have hcard' : Fintype.card V - S'.ncard = k := by
      have hnc : S'.ncard = S.ncard + 1 := Set.ncard_insert_of_notMem hwS (Set.toFinite S)
      have hle : S'.ncard ≤ Fintype.card V :=
        (Set.ncard_le_ncard (Set.subset_univ S')
          (Set.toFinite (Set.univ : Set V))).trans_eq
          (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])
      omega
    obtain ⟨g, hg⟩ := ih S' hcard' hS'conn f'
    exact ⟨g, fun s ↦ (hg ⟨s.1, Or.inr s.2⟩).trans (dite_eq_left s.2)⟩

/-- **Repaired Fraïssé limit (`\label{examples marked}` (3))**: the countably-infinite-valency
tree $T_\infty$ (`infValTreeMarkedSpace`), equipped with its finite nonempty subtrees as
distinguished subsets, is a marked Fraïssé limit of `finiteSubtreeMarkedClass`. -/
theorem isMarkedFraisseLimit_infValTreeMarkedSpace :
    IsMarkedFraisseLimit finiteSubtreeMarkedClass infValTreeMarkedSpace := by
  classical
  have hgmT : IsGraphMetric infValTreeMarkedSpace :=
    isGraphMetric_graphMetricSpace infValTreeGraph infValTreeGraph_connected
  have hunitT : unitGraph infValTreeMarkedSpace = infValTreeGraph :=
    unitGraph_graphMetricSpace infValTreeGraph infValTreeGraph_connected
  have hage : ∀ (S : Set infValTreeMarkedSpace) (hS : S ∈ infValTreeMarkedSpace.distinguished),
      ∃ A ∈ finiteSubtreeMarkedClass,
        Nonempty (MarkedMetricIso (infValTreeMarkedSpace.restrict S hS) A) := fun S hS ↦ by
    have hSubTree : (unitGraph (infValTreeMarkedSpace.restrict S hS)).IsTree := by
      change (unitGraph S).IsTree; rw [unitGraph_subtype_eq_induce, hunitT]
      exact ⟨hS.2, infValTreeGraph_isAcyclic.induce S⟩
    have hSubDist : (infValTreeMarkedSpace.restrict S hS).distinguished =
        {T : Set (infValTreeMarkedSpace.restrict S hS) |
          ((unitGraph (infValTreeMarkedSpace.restrict S hS)).induce T).Connected} := by
      ext T
      let T' : Set S := T
      let imgT : Set (List ℕ) := (fun s : S ↦ (s.1 : List ℕ)) '' T'
      change imgT.Finite ∧ IsInfValSubtree imgT ↔
        ((unitGraph (infValTreeMarkedSpace.restrict S hS)).induce T).Connected
      let giso : ((unitGraph (infValTreeMarkedSpace.restrict S hS)).induce T) ≃g
          (infValTreeGraph.induce imgT) :=
        { toFun := fun x ↦ let uS : S := x.1; ⟨uS.1, ⟨uS, x.2, rfl⟩⟩
          invFun := fun y ↦ ⟨⟨y.1, let ⟨s, _, hs⟩ := y.2; hs ▸ s.2⟩, by
            obtain ⟨s, hsT, hsy⟩ := y.2
            have : (⟨y.1, hsy ▸ s.2⟩ : S) = s := Subtype.ext hsy.symm
            exact this.symm ▸ hsT⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := fun {x₁ x₂} ↦ by
            change infValTreeGraph.Adj (x₁.1 : S).1 (x₂.1 : S).1 ↔
              (unitGraph infValTreeMarkedSpace).Adj (x₁.1 : S).1 (x₂.1 : S).1
            rw [hunitT] }
      exact ⟨fun ⟨_, hc⟩ ↦ giso.connected_iff.mpr hc,
        fun hc ↦ ⟨hS.1.subset (Subtype.coe_image_subset S T'), giso.connected_iff.mp hc⟩⟩
    exact ⟨infValTreeMarkedSpace.restrict S hS,
      ⟨hS.1.to_subtype, hS.2.nonempty,
        isGraphMetric_subtype_of_isMetricConvex hgmT
          (isTree_induce_isMetricConvex hgmT (hunitT ▸ infValTreeGraph_isTree) (hunitT ▸ hS.2)),
        hSubTree, hSubDist⟩, ⟨MarkedMetricIso.refl _⟩⟩
  have hchain : ∃ chain : ℕ → Set infValTreeMarkedSpace,
      (∀ n, chain n ∈ infValTreeMarkedSpace.distinguished) ∧ Monotone chain ∧
      (⋃ n, chain n) = Set.univ ∧ ∀ S ∈ infValTreeMarkedSpace.distinguished, ∃ n, S ⊆ chain n := by
    let chain : ℕ → Set (List ℕ) := fun n ↦ {w : List ℕ | w.length ≤ n ∧ ∀ a ∈ w, a < n}
    have hcm : ∀ n, chain n ∈ infValTreeMarkedSpace.distinguished := fun n ↦ by
      refine ⟨?_, ?_⟩
      · let enc : chain n → {l : List (Fin n) // l.length ≤ n} := fun w ↦
          ⟨w.1.pmap (fun a ha ↦ (⟨a, ha⟩ : Fin n)) w.2.2, by simpa using w.2.1⟩
        have hfin_cod : Finite {l : List (Fin n) // l.length ≤ n} := by
          let f : {l : List (Fin n) // l.length ≤ n} →
              Fin (n + 1) × (Fin n → Option (Fin n)) :=
            fun l ↦ (⟨l.1.length, Nat.lt_succ_of_le l.2⟩, fun i ↦ l.1[i.1]?)
          refine Finite.of_injective f fun l₁ l₂ h ↦ Subtype.ext ?_
          have hlen : l₁.1.length = l₂.1.length := congrArg (fun p ↦ p.1.1) h
          refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ Option.some.inj ?_
          rw [← List.getElem?_eq_getElem hi₁, ← List.getElem?_eq_getElem hi₂]
          exact congrFun (congrArg Prod.snd h) ⟨i, hi₁.trans_le l₁.2⟩
        exact Set.finite_coe_iff.mp (Finite.of_injective enc fun _ _ h ↦ Subtype.ext (by
          have h1 := congrArg (fun x : {l : List (Fin n) // l.length ≤ n} ↦ x.1.map Fin.val) h
          simpa [enc, List.map_pmap] using h1))
      · have h0 : ([] : List ℕ) ∈ chain n := ⟨Nat.zero_le n, fun _ h ↦ False.elim (by cases h)⟩
        have _ : Nonempty (chain n) := ⟨⟨[], h0⟩⟩
        refine ⟨fun u v ↦ ?_⟩
        have hto0 : ∀ (l : List ℕ) (hl : l ∈ chain n),
            (infValTreeGraph.induce (chain n)).Reachable ⟨l, hl⟩ ⟨[], h0⟩ := by
          intro l; induction l with
          | nil => intro _; exact SimpleGraph.Reachable.refl _
          | cons a rest ih =>
            intro hl
            exact (SimpleGraph.Adj.reachable (Or.inr ⟨a, rfl⟩)).trans
              (ih ⟨Nat.le_of_succ_le hl.1, fun b hb ↦ hl.2 b (List.mem_cons_of_mem a hb)⟩)
        exact (hto0 u.1 u.2).trans (hto0 v.1 v.2).symm
    have hmono : Monotone chain := fun _ _ hmn _ hw ↦
      ⟨hw.1.trans hmn, fun a ha ↦ (hw.2 a ha).trans_le hmn⟩
    have hunion : (⋃ n, chain n) = Set.univ := Set.eq_univ_iff_forall.mpr fun w ↦ by
      let m := max w.length (w.foldr max 0 + 1)
      refine Set.mem_iUnion.mpr ⟨m, le_max_left _ _, fun a ha ↦ ?_⟩
      have hle : a ≤ w.foldr max 0 := by
        induction w with
        | nil => cases ha
        | cons _ _ ih =>
          rcases List.mem_cons.mp ha with rfl | hx
          · exact le_max_left _ _
          · exact (ih hx).trans (le_max_right _ _)
      exact (Nat.lt_succ_of_le hle).trans_le (le_max_right _ _)
    refine ⟨chain, hcm, hmono, hunion, fun S hS ↦ ?_⟩
    have _ : Fintype S := hS.1.fintype
    choose idx hidx using fun x : S ↦ Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ x.1)
    exact ⟨Finset.univ.sup idx, fun x hx ↦
      hmono (Finset.le_sup (f := idx) (Finset.mem_univ ⟨x, hx⟩)) (hidx ⟨x, hx⟩)⟩
  have hext : ∀ (S : Set infValTreeMarkedSpace) (hS : S ∈ infValTreeMarkedSpace.distinguished)
      (B : MarkedMetricSpace.{0}) (_ : B ∈ finiteSubtreeMarkedClass)
      (i : MarkedMetricEmb (infValTreeMarkedSpace.restrict S hS) B),
      ∃ k : MarkedMetricEmb B infValTreeMarkedSpace, ∀ s : S, k (i s) = s.1 := by
    intro S hS B ⟨hfinB, _, hgmB, hTB, hdistB⟩ i
    have _ : Finite B := hfinB; have _ : Fintype B := Fintype.ofFinite B
    let R : Set B := Set.range i
    have hRconn : ((unitGraph B).induce R).Connected := by
      simpa [hdistB] using i.range_mem_distinguished
    let f0 : ((unitGraph B).induce R) ↪g infValTreeGraph :=
      { toFun := fun r ↦ (i.toIsoRestrict.symm r).1
        inj' := fun _ _ h ↦ i.toIsoRestrict.symm.injective (Subtype.ext h)
        map_rel_iff' := fun {u v} ↦ by
          change infValTreeGraph.Adj (i.toIsoRestrict.symm u).1 (i.toIsoRestrict.symm v).1 ↔
            (unitGraph B).Adj u.1 v.1
          rw [← hunitT, unitGraph_adj, unitGraph_adj]
          exact Iff.of_eq (congrArg (· = 1) (i.toIsoRestrict.symm.dist_eq u v)) }
    obtain ⟨g, hg⟩ := exists_subtree_graph_emb_extend hTB (Fintype.card B - R.ncard) R rfl hRconn f0
    let giso : unitGraph B ≃g infValTreeGraph.induce (Set.range g) :=
      { toFun := fun b ↦ ⟨g b, ⟨b, rfl⟩⟩, invFun := fun y ↦ y.2.choose,
        left_inv := fun b ↦ g.injective (⟨b, rfl⟩ : g b ∈ Set.range g).choose_spec,
        right_inv := fun y ↦ Subtype.ext y.2.choose_spec,
        map_rel_iff' := fun {_ _} ↦ g.map_rel_iff }
    have hg_conn : IsInfValSubtree (Set.range g) := giso.connected_iff.mp hTB.connected
    let gFun : B → infValTreeMarkedSpace := fun b ↦ g b
    have hg_isom : Isometry gFun := Isometry.of_dist_eq fun u v ↦ by
      have h1 := (isGraphMetricSpace_iff.mp hgmB).2 u v
      have h2 := (isGraphMetricSpace_iff.mp hgmT).2 (gFun u) (gFun v)
      have h2' : (unitGraph infValTreeMarkedSpace).dist (gFun u) (gFun v) =
          infValTreeGraph.dist (g u) (g v) := by rw [hunitT]; rfl
      rw [← h1, ← h2, h2']
      have hsub_d :=
        isTree_induce_dist_eq infValTreeGraph_isTree hg_conn ⟨g u, ⟨u, rfl⟩⟩ ⟨g v, ⟨v, rfl⟩⟩
      exact congrArg Nat.cast (hsub_d.symm.trans (giso.dist_eq u v))
    let k : MarkedMetricEmb B infValTreeMarkedSpace :=
      { toFun := gFun, isometry' := hg_isom, range_mem := ⟨Set.finite_range g, hg_conn⟩,
        image_mem_iff := fun U ↦ by
          change (g '' U).Finite ∧ IsInfValSubtree (g '' U) ↔ U ∈ B.distinguished
          rw [hdistB, Set.mem_ofPred_eq]
          let gisoU : (unitGraph B).induce U ≃g infValTreeGraph.induce (g '' U) :=
            { toFun := fun x ↦ ⟨g x.1, ⟨x.1, x.2, rfl⟩⟩
              invFun := fun y ↦ ⟨y.2.choose, y.2.choose_spec.1⟩
              left_inv := fun x ↦ Subtype.ext (g.injective
                (⟨x.1, x.2, rfl⟩ : g x.1 ∈ g '' U).choose_spec.2)
              right_inv := fun y ↦ Subtype.ext y.2.choose_spec.2
              map_rel_iff' := fun {_ _} ↦ g.map_rel_iff }
          exact ⟨fun ⟨_, hc⟩ ↦ gisoU.connected_iff.mpr hc,
            fun hc ↦ ⟨(Set.toFinite U).image g, gisoU.connected_iff.mp hc⟩⟩ }
    refine ⟨k, fun s ↦ ?_⟩
    let s' : infValTreeMarkedSpace.restrict S hS := s
    have hgs := hg ⟨i s', ⟨s', rfl⟩⟩
    change g (i s') = s.1; rw [hgs]
    change (i.toIsoRestrict.symm (i.toIsoRestrict s')).1 = s.1
    rw [i.toIsoRestrict.symm_apply_apply]
  have huniv : ∀ A ∈ finiteSubtreeMarkedClass,
      Nonempty (MarkedMetricEmb A infValTreeMarkedSpace) := by
    rintro A ⟨hfinA, hneA, hgmA, hTA, hdistA⟩; have _ : Finite A := hfinA
    let r0 : infValTreeMarkedSpace := ([] : List ℕ)
    have h0mem : ({r0} : Set infValTreeMarkedSpace) ∈ infValTreeMarkedSpace.distinguished :=
      ⟨Set.finite_singleton _, @SimpleGraph.Connected.of_subsingleton _ _ ⟨⟨r0, rfl⟩⟩
        ⟨fun ⟨_, h1⟩ ⟨_, h2⟩ ↦ Subtype.ext (h1.trans h2.symm)⟩⟩
    have _ : Subsingleton (infValTreeMarkedSpace.restrict {r0} h0mem) :=
      ⟨fun ⟨_, h1⟩ ⟨_, h2⟩ ↦ Subtype.ext (h1.trans h2.symm)⟩
    have _ : Nonempty (infValTreeMarkedSpace.restrict {r0} h0mem) := ⟨⟨r0, rfl⟩⟩
    let a₀ : A := hneA.some
    have ha₀ : ((unitGraph A).induce ({a₀} : Set A)).Connected :=
      @SimpleGraph.Connected.of_subsingleton _ _ ⟨⟨a₀, rfl⟩⟩
        ⟨fun ⟨_, h1⟩ ⟨_, h2⟩ ↦ Subtype.ext (h1.trans h2.symm)⟩
    let i0 : MarkedMetricEmb (infValTreeMarkedSpace.restrict {r0} h0mem) A :=
      { toFun := fun _ ↦ a₀
        isometry' := Isometry.of_dist_eq fun x y ↦ by rw [Subsingleton.elim x y]; simp
        range_mem := by
          rw [hdistA, Set.mem_ofPred_eq, Set.range_const]
          exact ha₀
        image_mem_iff := fun U ↦ by
          by_cases hUne : U.Nonempty
          · have hUuniv : U = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
              obtain ⟨y, hy⟩ := hUne; exact Subsingleton.elim y x ▸ hy
            subst hUuniv
            have h1 : (fun _ : infValTreeMarkedSpace.restrict {r0} h0mem ↦ a₀) '' Set.univ =
                {a₀} := by simp
            have h2 : (Set.univ : Set (infValTreeMarkedSpace.restrict {r0} h0mem)) ∈
                (infValTreeMarkedSpace.restrict {r0} h0mem).distinguished :=
              infValTreeMarkedSpace.univ_mem_restrict {r0} h0mem
            rw [h1, hdistA, Set.mem_ofPred_eq]
            exact ⟨fun _ ↦ h2, fun _ ↦ ha₀⟩
          · rw [Set.not_nonempty_iff_eq_empty.mp hUne, Set.image_empty, hdistA, Set.mem_ofPred_eq]
            refine ⟨fun hc ↦ False.elim ?_, fun hmem ↦ False.elim ?_⟩
            · obtain ⟨⟨_, hx⟩⟩ := hc.nonempty; exact hx
            · change (((↑) : ({r0} : Set infValTreeMarkedSpace) → infValTreeMarkedSpace) '' ∅) ∈
                infValTreeMarkedSpace.distinguished at hmem
              rw [Set.image_empty] at hmem
              obtain ⟨⟨_, hx⟩⟩ := hmem.2.nonempty; exact hx }
    obtain ⟨k, _⟩ := hext {r0} h0mem A ⟨hfinA, hneA, hgmA, hTA, hdistA⟩ i0; exact ⟨k⟩
  have hhom : ∀ (S T : Set infValTreeMarkedSpace) (hS : S ∈ infValTreeMarkedSpace.distinguished)
      (hT : T ∈ infValTreeMarkedSpace.distinguished)
      (f : MarkedMetricIso (infValTreeMarkedSpace.restrict S hS)
        (infValTreeMarkedSpace.restrict T hT)),
      ∃ φ : MarkedMetricIso infValTreeMarkedSpace infValTreeMarkedSpace,
        ∀ s : S, φ s.1 = (f s).1 := by
    intro S T hS hT f₀; obtain ⟨chain, hcm, hmono, hunion, hcof⟩ := hchain
    let P := Σ' (A : Set infValTreeMarkedSpace) (_ : A ∈ infValTreeMarkedSpace.distinguished)
      (B : Set infValTreeMarkedSpace) (_ : B ∈ infValTreeMarkedSpace.distinguished),
      MarkedMetricIso (infValTreeMarkedSpace.restrict A ‹_›) (infValTreeMarkedSpace.restrict B ‹_›)
    have hstep_fwd : ∀ (p : P) (m : ℕ),
        ∃ q : P, p.1 ⊆ q.1 ∧ p.2.2.1 ⊆ q.2.2.1 ∧ chain m ⊆ q.1 ∧
          ∀ (x : p.1) (hx : x.1 ∈ q.1), (q.2.2.2.2 ⟨x.1, hx⟩).1 = (p.2.2.2.2 x).1 := by
      intro ⟨A, hA, B, hB, φ⟩ m; obtain ⟨r, hr⟩ := hcof A hA
      let A' := chain (max r m); have hA' := hcm (max r m)
      have hsub : A ⊆ A' := hr.trans (hmono (le_max_left r m))
      obtain ⟨D, hD, ⟨β⟩⟩ := hage A' hA'
      let ιFun : (infValTreeMarkedSpace.restrict A hA) →
          (infValTreeMarkedSpace.restrict A' hA') := fun x ↦ ⟨(x : A).1, hsub (x : A).2⟩
      let ι : MarkedMetricEmb (infValTreeMarkedSpace.restrict A hA)
          (infValTreeMarkedSpace.restrict A' hA') :=
        { toFun := ιFun, isometry' := Isometry.of_dist_eq fun _ _ ↦ rfl
          range_mem := by
            change ((↑) : A' → infValTreeMarkedSpace) '' Set.range ιFun ∈
              infValTreeMarkedSpace.distinguished
            have hEq : ((↑) : A' → infValTreeMarkedSpace) '' Set.range ιFun = A := by
              ext z; exact ⟨by rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact (x : A).2,
                fun hz ↦ ⟨⟨z, hsub hz⟩, ⟨⟨z, hz⟩, rfl⟩, rfl⟩⟩
            rwa [hEq]
          image_mem_iff := fun U ↦ by
            let U' : Set A := U
            change ((↑) : A' → infValTreeMarkedSpace) '' (ιFun '' U) ∈
                infValTreeMarkedSpace.distinguished ↔
              ((↑) : A → infValTreeMarkedSpace) '' U' ∈ infValTreeMarkedSpace.distinguished
            have hEq : ((↑) : A' → infValTreeMarkedSpace) '' (ιFun '' U) =
                ((↑) : A → infValTreeMarkedSpace) '' U' := by
              ext z; simp only [Set.mem_image]
              exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩,
                by rintro ⟨x, hx, rfl⟩; exact ⟨⟨x.1, hsub x.2⟩, ⟨x, hx, rfl⟩, rfl⟩⟩
            rw [hEq] }
      let j := (β.toEmb (infValTreeMarkedSpace.univ_mem_restrict A' hA')).comp
        (ι.comp (φ.symm.toEmb (infValTreeMarkedSpace.univ_mem_restrict B hB)))
      obtain ⟨e, he⟩ := hext B hB D hD j
      let g := e.comp (β.toEmb (infValTreeMarkedSpace.univ_mem_restrict A' hA'))
      have hagree : ∀ (x : A) (hx : x.1 ∈ A'), (g.toIsoRestrict ⟨x.1, hx⟩).1 = (φ x).1 := by
        intro x _; have hs := he (φ x)
        change e (β (ι (φ.symm (φ x)))) = (φ x).1 at hs
        rwa [φ.symm_apply_apply x] at hs
      refine ⟨⟨A', hA', Set.range g, g.range_mem_distinguished, g.toIsoRestrict⟩,
        hsub, ?_, hmono (le_max_right r m), hagree⟩
      intro y hy
      exact ⟨⟨(φ.symm ⟨y, hy⟩).1, hsub (φ.symm ⟨y, hy⟩).2⟩,
        (hagree (φ.symm ⟨y, hy⟩) _).trans (congrArg Subtype.val (φ.apply_symm_apply ⟨y, hy⟩))⟩
    let symP : P → P := fun ⟨A, hA, B, hB, φ⟩ ↦ ⟨B, hB, A, hA, φ.symm⟩
    have hstep_both : ∀ (p : P) (m : ℕ),
        ∃ r : P, p.1 ⊆ r.1 ∧ p.2.2.1 ⊆ r.2.2.1 ∧ chain m ⊆ r.1 ∧ chain m ⊆ r.2.2.1 ∧
          ∀ (x : p.1) (hx : x.1 ∈ r.1), (r.2.2.2.2 ⟨x.1, hx⟩).1 = (p.2.2.2.2 x).1 := by
      intro p m
      obtain ⟨q, hsub1, hsub2, hcov1, hagr1⟩ := hstep_fwd p m
      obtain ⟨q', hsub2', hsub1', hcov2', hagr2⟩ := hstep_fwd (symP q) m
      refine ⟨symP q', hsub1.trans hsub1', hsub2.trans hsub2', hcov1.trans hsub1', hcov2',
        fun x hx ↦ ?_⟩
      let xq : q.1 := ⟨x.1, hsub1 x.2⟩
      let yq : q.2.2.1 := q.2.2.2.2 xq
      have hyq : yq.1 ∈ q'.1 := hsub2' yq.2
      let zq' : infValTreeMarkedSpace.restrict q'.1 q'.2.1 := ⟨yq.1, hyq⟩
      let xr : infValTreeMarkedSpace.restrict (symP q').1 (symP q').2.1 := ⟨x.1, hx⟩
      have hq'_eq : q'.2.2.2.2 zq' = xr := Subtype.ext
        ((hagr2 yq hyq).trans (congrArg Subtype.val (q.2.2.2.2.symm_apply_apply xq)))
      change (q'.2.2.2.2.symm xr).1 = (p.2.2.2.2 x).1
      rw [← hq'_eq, q'.2.2.2.2.symm_apply_apply]
      exact hagr1 x (hsub1 x.2)
    let seq : ℕ → P := fun k ↦ Nat.rec ⟨S, hS, T, hT, f₀⟩ (fun m p ↦ (hstep_both p m).choose) k
    have hstep_sub : ∀ k, (seq k).1 ⊆ (seq (k + 1)).1 ∧ (seq k).2.2.1 ⊆ (seq (k + 1)).2.2.1 ∧
        chain k ⊆ (seq (k + 1)).1 ∧ chain k ⊆ (seq (k + 1)).2.2.1 ∧
        ∀ (x : (seq k).1) (hx : x.1 ∈ (seq (k + 1)).1),
          ((seq (k + 1)).2.2.2.2 ⟨x.1, hx⟩).1 = ((seq k).2.2.2.2 x).1 :=
      fun k ↦ (hstep_both (seq k) k).choose_spec
    have hdom_mono : ∀ {k l}, k ≤ l → (seq k).1 ⊆ (seq l).1 := by
      intro k l hkl; induction l with
      | zero => obtain rfl := Nat.eq_zero_of_le_zero hkl; exact Subset.rfl
      | succ l ih =>
        rcases Nat.eq_or_lt_of_le hkl with rfl | hlt
        · exact Subset.rfl
        · exact (ih (Nat.le_of_lt_succ hlt)).trans (hstep_sub l).1
    have hagree_le : ∀ {k l}, k ≤ l → ∀ (x : (seq k).1) (hx : x.1 ∈ (seq l).1),
        ((seq l).2.2.2.2 ⟨x.1, hx⟩).1 = ((seq k).2.2.2.2 x).1 := by
      intro k l hkl; induction l with
      | zero => intro _ _; obtain rfl := Nat.eq_zero_of_le_zero hkl; rfl
      | succ l ih =>
        intro x hx; rcases Nat.eq_or_lt_of_le hkl with rfl | hlt
        · rfl
        · exact ((hstep_sub l).2.2.2.2 ⟨x.1, hdom_mono (Nat.le_of_lt_succ hlt) x.2⟩ hx).trans
            (ih (Nat.le_of_lt_succ hlt) x _)
    have hex1 : ∀ x : infValTreeMarkedSpace, ∃ k, x ∈ (seq k).1 := fun x ↦
      let ⟨m, hm⟩ := Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ x)
      ⟨m + 1, (hstep_sub m).2.2.1 hm⟩
    have hex2 : ∀ y : infValTreeMarkedSpace, ∃ k, y ∈ (seq k).2.2.1 := fun y ↦
      let ⟨m, hm⟩ := Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ y)
      ⟨m + 1, (hstep_sub m).2.2.2.1 hm⟩
    let fFun : infValTreeMarkedSpace → infValTreeMarkedSpace := fun x ↦
      ((seq (hex1 x).choose).2.2.2.2 ⟨x, (hex1 x).choose_spec⟩).1
    let gFun : infValTreeMarkedSpace → infValTreeMarkedSpace := fun y ↦
      ((seq (hex2 y).choose).2.2.2.2.symm ⟨y, (hex2 y).choose_spec⟩).1
    have hf_eq : ∀ k (x : (seq k).1), fFun x.1 = ((seq k).2.2.2.2 x).1 := fun k x ↦
      (hagree_le (le_max_right k _) ⟨x.1, (hex1 x.1).choose_spec⟩
        (hdom_mono (le_max_right k _) (hex1 x.1).choose_spec)).symm.trans
        (hagree_le (le_max_left k _) x (hdom_mono (le_max_left k _) x.2))
    have hg_eq : ∀ k (y : (seq k).2.2.1), gFun y.1 = ((seq k).2.2.2.2.symm y).1 := fun k y ↦ by
      let k' := (hex2 y.1).choose; let K := max k k'
      let x1 := (seq k).2.2.2.2.symm y
      let x2 := (seq k').2.2.2.2.symm ⟨y.1, (hex2 y.1).choose_spec⟩
      have h1 := (hagree_le (le_max_left k k') x1 (hdom_mono (le_max_left k k') x1.2)).trans
        (congrArg Subtype.val ((seq k).2.2.2.2.apply_symm_apply y))
      have h2 := (hagree_le (le_max_right k k') x2 (hdom_mono (le_max_right k k') x2.2)).trans
        (congrArg Subtype.val ((seq k').2.2.2.2.apply_symm_apply ⟨y.1, (hex2 y.1).choose_spec⟩))
      exact congrArg Subtype.val ((seq K).2.2.2.2.injective (Subtype.ext (h2.trans h1.symm)))
    have hleft : LeftInverse gFun fFun := fun x ↦ by
      obtain ⟨k, hx⟩ := hex1 x; rw [hf_eq k ⟨x, hx⟩, hg_eq k ((seq k).2.2.2.2 ⟨x, hx⟩)]
      exact congrArg Subtype.val ((seq k).2.2.2.2.symm_apply_apply ⟨x, hx⟩)
    have hright : RightInverse gFun fFun := fun y ↦ by
      obtain ⟨k, hy⟩ := hex2 y; rw [hg_eq k ⟨y, hy⟩, hf_eq k ((seq k).2.2.2.2.symm ⟨y, hy⟩)]
      exact congrArg Subtype.val ((seq k).2.2.2.2.apply_symm_apply ⟨y, hy⟩)
    have hisom : Isometry fFun := Isometry.of_dist_eq fun x y ↦ by
      obtain ⟨k₁, hx₁⟩ := hex1 x; obtain ⟨k₂, hy₂⟩ := hex1 y; let K := max k₁ k₂
      rw [hf_eq K ⟨x, hdom_mono (le_max_left k₁ k₂) hx₁⟩,
        hf_eq K ⟨y, hdom_mono (le_max_right k₁ k₂) hy₂⟩]
      exact (seq K).2.2.2.2.dist_eq _ _
    let e : infValTreeMarkedSpace ≃ᵢ infValTreeMarkedSpace := ⟨⟨fFun, gFun, hleft, hright⟩, hisom⟩
    have hmap_dist : ∀ U : Set infValTreeMarkedSpace,
        (e '' U ∈ infValTreeMarkedSpace.distinguished) ↔ U ∈ infValTreeMarkedSpace.distinguished :=
      fun U ↦ by
        change (e '' U).Finite ∧ IsInfValSubtree (e '' U) ↔ U.Finite ∧ IsInfValSubtree U
        let giso : infValTreeGraph.induce U ≃g infValTreeGraph.induce (e '' U) :=
          { toFun := fun x ↦ ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
            invFun := fun y ↦ ⟨e.symm y.1, by obtain ⟨x, hx, hxy⟩ := y.2; simpa [← hxy] using hx⟩
            left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
            right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
            map_rel_iff' := fun {u v} ↦ by
              change infValTreeGraph.Adj (e u.1) (e v.1) ↔ infValTreeGraph.Adj u.1 v.1
              rw [← hunitT, unitGraph_adj, unitGraph_adj, e.dist_eq] }
        exact ⟨fun ⟨hfin, hc⟩ ↦ ⟨hfin.of_finite_image e.injective.injOn, giso.connected_iff.mpr hc⟩,
          fun ⟨hfin, hc⟩ ↦ ⟨hfin.image e, giso.connected_iff.mp hc⟩⟩
    exact ⟨⟨e, hmap_dist⟩, fun s ↦ hf_eq 0 s⟩
  exact ⟨hage, hchain, huniv, hhom⟩

/-- **Repaired marked Fraïssé class (`\label{examples marked}` (3))**: the class
`finiteSubtreeMarkedClass` of finite nonempty subtrees of $T_\infty$ with nonempty subtrees as
distinguished subsets is a marked Fraïssé class (proved directly from its marked Fraïssé limit
`infValTreeMarkedSpace`). -/
theorem isMarkedFraisse_finiteSubtreeMarkedClass : IsMarkedFraisse finiteSubtreeMarkedClass := by
  classical
  have hL := isMarkedFraisseLimit_infValTreeMarkedSpace
  let liftEmb : ∀ {C : Set infValTreeMarkedSpace} (hC : C ∈ infValTreeMarkedSpace.distinguished)
      {D : MarkedMetricSpace.{0}} (φ : MarkedMetricIso (infValTreeMarkedSpace.restrict C hC) D)
      {X : MarkedMetricSpace.{0}} (e : MarkedMetricEmb X infValTreeMarkedSpace),
      Set.range e ⊆ C → MarkedMetricEmb X D := fun {C} hC {_} φ {X} e hsub ↦
    let subFun : X → infValTreeMarkedSpace.restrict C hC := fun x ↦ ⟨e x, hsub ⟨x, rfl⟩⟩
    φ.compEmb
      { toFun := subFun, isometry' := Isometry.of_dist_eq e.dist_eq
        range_mem := by
          change ((↑) : C → infValTreeMarkedSpace) '' Set.range subFun ∈
            infValTreeMarkedSpace.distinguished
          have hEq : ((↑) : C → infValTreeMarkedSpace) '' Set.range subFun = Set.range e := by
            ext z; exact ⟨by rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩,
              by rintro ⟨x, rfl⟩; exact ⟨⟨e x, hsub ⟨x, rfl⟩⟩, ⟨x, rfl⟩, rfl⟩⟩
          rw [hEq]; exact e.range_mem_distinguished
        image_mem_iff := fun U ↦ by
          change ((↑) : C → infValTreeMarkedSpace) '' (subFun '' U) ∈
            infValTreeMarkedSpace.distinguished ↔ U ∈ X.distinguished
          have hEq : ((↑) : C → infValTreeMarkedSpace) '' (subFun '' U) = e '' U := by
            ext z; simp only [Set.mem_image]
            exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩,
              by rintro ⟨x, hx, rfl⟩; exact ⟨⟨e x, hsub ⟨x, rfl⟩⟩, ⟨x, hx, rfl⟩, rfl⟩⟩
          rw [hEq, e.image_mem_distinguished_iff] }
  refine IsMarkedFraisse.of_finite ?_ ?_ ?_ (fun _ h ↦ h.1) ?_ ?_ ?_
  · let r0 : infValTreeMarkedSpace := ([] : List ℕ)
    have h0mem : ({r0} : Set infValTreeMarkedSpace) ∈ infValTreeMarkedSpace.distinguished :=
      ⟨Set.finite_singleton _, @SimpleGraph.Connected.of_subsingleton _ _ ⟨⟨r0, rfl⟩⟩
        ⟨fun ⟨_, h1⟩ ⟨_, h2⟩ ↦ Subtype.ext (h1.trans h2.symm)⟩⟩
    obtain ⟨A, hA, -⟩ := hL.age {r0} h0mem; exact ⟨A, hA⟩
  · rintro M ⟨-, -, -, hT, hdist⟩; rw [hdist, Set.mem_ofPred_eq]
    have _ : Nonempty (Set.univ : Set M) := hT.connected.nonempty.map fun x ↦ ⟨x, trivial⟩
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨p⟩ := hT.connected u.1 v.1
    exact ⟨p.map ⟨fun x ↦ (⟨x, trivial⟩ : (Set.univ : Set M)), fun h ↦ h⟩⟩
  · let D := infValTreeMarkedSpace.distinguished
    have _ : Countable D := Set.countable_coe_iff.mpr infValTreeMarkedSpace.countable_distinguished
    let rep : D → MarkedMetricSpace.{0} := fun S ↦ (hL.age S.1 S.2).choose
    refine ⟨Set.range rep, ?_, Set.countable_range rep, ?_⟩
    · rintro _ ⟨S, rfl⟩; exact (hL.age S.1 S.2).choose_spec.1
    · intro M hM; obtain ⟨e⟩ := hL.universal M hM
      let S : D := ⟨Set.range e, e.range_mem_distinguished⟩
      obtain ⟨φ⟩ := (hL.age S.1 S.2).choose_spec.2
      exact ⟨rep S, ⟨S, rfl⟩, ⟨e.toIsoRestrict.trans φ⟩⟩
  · rintro M ⟨hfin, -, hgm, hT, hdist⟩ S hS
    have hSconn : ((unitGraph M).induce S).Connected := by rwa [hdist, Set.mem_ofPred_eq] at hS
    have _ : Finite M := hfin
    have hSubT : (unitGraph (M.restrict S hS)).IsTree := by
      change (unitGraph S).IsTree; rw [unitGraph_subtype_eq_induce]
      exact ⟨hSconn, hT.isAcyclic.induce S⟩
    have hSubDist : (M.restrict S hS).distinguished =
        {T : Set (M.restrict S hS) | ((unitGraph (M.restrict S hS)).induce T).Connected} := by
      ext T
      let T' : Set S := T
      change ((↑) : S → M) '' T' ∈ M.distinguished ↔
        ((unitGraph (M.restrict S hS)).induce T).Connected
      rw [hdist, Set.mem_ofPred_eq]
      let giso : ((unitGraph (M.restrict S hS)).induce T) ≃g
          ((unitGraph M).induce (((↑) : S → M) '' T')) :=
        { toFun := fun x ↦ ⟨(x.1 : S).1, ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y ↦ ⟨⟨y.1, let ⟨s, _, hs⟩ := y.2; hs ▸ s.2⟩, by
            obtain ⟨s, hsT, hsy⟩ := y.2
            have : (⟨y.1, hsy ▸ s.2⟩ : S) = s := Subtype.ext hsy.symm
            exact this.symm ▸ hsT⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := fun {_ _} ↦ Iff.rfl }
      exact giso.connected_iff.symm
    exact ⟨M.restrict S hS, ⟨inferInstanceAs (Finite S), hSconn.nonempty,
      isGraphMetric_subtype_of_isMetricConvex hgm (isTree_induce_isMetricConvex hgm hT hSconn),
      hSubT, hSubDist⟩, ⟨MarkedMetricIso.refl _⟩⟩
  · intro A hA B hB
    obtain ⟨eA⟩ := hL.universal A hA; obtain ⟨eB⟩ := hL.universal B hB
    obtain ⟨chain, hcm, hmono, -, hcof⟩ := hL.cofinal
    obtain ⟨nA, hnA⟩ := hcof (Set.range eA) eA.range_mem_distinguished
    obtain ⟨nB, hnB⟩ := hcof (Set.range eB) eB.range_mem_distinguished
    let n := max nA nB; have hn := hcm n
    obtain ⟨D, hD, ⟨φ⟩⟩ := hL.age (chain n) hn
    exact ⟨D, hD, ⟨liftEmb hn φ eA (hnA.trans (hmono (le_max_left _ _)))⟩,
      ⟨liftEmb hn φ eB (hnB.trans (hmono (le_max_right _ _)))⟩⟩
  · intro A _ B₁ hB₁ B₂ hB₂ i₁ i₂
    obtain ⟨e₁⟩ := hL.universal B₁ hB₁; obtain ⟨e₂⟩ := hL.universal B₂ hB₂
    let f₁ := e₁.comp i₁; let f₂ := e₂.comp i₂
    obtain ⟨α, hα⟩ := hL.homogeneous (Set.range f₁) (Set.range f₂)
      f₁.range_mem_distinguished f₂.range_mem_distinguished
      (f₁.toIsoRestrict.symm.trans f₂.toIsoRestrict)
    let g₁ := α.compEmb e₁
    obtain ⟨chain, hcm, hmono, -, hcof⟩ := hL.cofinal
    obtain ⟨n₁, hn₁⟩ := hcof (Set.range g₁) g₁.range_mem_distinguished
    obtain ⟨n₂, hn₂⟩ := hcof (Set.range e₂) e₂.range_mem_distinguished
    let n := max n₁ n₂; have hn := hcm n
    obtain ⟨D, hD, ⟨φ⟩⟩ := hL.age (chain n) hn
    refine ⟨D, hD, liftEmb hn φ g₁ (hn₁.trans (hmono (le_max_left _ _))),
      liftEmb hn φ e₂ (hn₂.trans (hmono (le_max_right _ _))), MarkedMetricEmb.ext fun a ↦ ?_⟩
    change φ ⟨α (e₁ (i₁ a)), _⟩ = φ ⟨e₂ (i₂ a), _⟩
    congr 1; apply Subtype.ext
    have hstep := hα (f₁.toIsoRestrict a)
    have hsym : f₁.toIsoRestrict.symm (f₁.toIsoRestrict a) = a :=
      f₁.toIsoRestrict.symm_apply_apply a
    change α (e₁ (i₁ a)) =
      (f₂.toIsoRestrict (f₁.toIsoRestrict.symm (f₁.toIsoRestrict a))).1 at hstep
    rw [hsym] at hstep; exact hstep

end InfiniteValencyTree

end Papers.arxiv_2502_14813
