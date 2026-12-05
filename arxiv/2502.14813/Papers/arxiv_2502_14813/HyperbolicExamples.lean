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

public import Mathlib.Topology.Instances.Rat
public import Papers.arxiv_2502_14813.HyperbolicGraphs
public import Papers.arxiv_2502_14813.MarkedDeltaClass

/-!
# Examples of $\delta$-Closed Subspaces and Marked $\delta$-Hyperbolic Classes

Formalizes Example 3.17(i) and the marked $\delta$-hyperbolic class foundations of Examples 3.17(ii)
and 3.17(iii) (`\label{ex: dense set}`, `hyperbolicUrysohn.tex:503-511`) of Katrin Tent, *On
universal-homogeneous hyperbolic graphs and spaces and their isometry groups* (`arXiv:2502.14813`):

1. **Example 3.17(i) (`\label{ex: dense set}` (i))**: the $k$-regular tree `RegTree k` (`k ≥ 3`) is
   a countable $0$-hyperbolic graph metric space (`isDeltaHyperbolic_regTree_zero`) in which every
   infinite ray is $\delta$-closed (`isDeltaClosed_regTreeRay`), yielding uncountably many
   $\delta$-closed subsets (`uncountable_isDeltaClosed_regTree`).
2. **Two-point metric rigidity on $\mathbb{R}$ and $\mathbb{Q}$**: any two isometries from a metric
   space into $\mathbb{R}$ or $\mathbb{Q}$ agreeing on two distinct points coincide everywhere
   (`isometry_real_eq_of_eq_pair`, `isometry_rat_eq_of_eq_pair`).
3. **Example 3.17(ii) marked class (`\label{ex: dense set}` (ii))**: exact classification and
   countability of gated and $\delta$-closed subsets of $\mathbb{Q}$ (`isGated_rat_iff`,
   `isDeltaClosed_rat_iff`, `countable_isDeltaClosed_rat`), and proof that
   `{ratMarkedMetricSpace δ}` satisfies `IsMarkedDeltaClass`
   (`isMarkedDeltaClass_ratMarkedMetricSpace`).
4. **Example 3.17(iii) marked class (`\label{ex: dense set}` (iii))**: $\mathbb{R}$ equipped with
   `Set.univ` and closed intervals with rational endpoints (`realRationalIntervalMarkedSpace`),
   classification of its distinguished singletons as the rationals
   (`singleton_mem_realRationalIntervalMarkedSpace_iff`), and proof that
   `{realRationalIntervalMarkedSpace}` satisfies `IsMarkedDeltaClass`
   (`isMarkedDeltaClass_realRationalInterval`).

The resulting marked Fraïssé limits (`ratHyperbolicLimit` and `realIntervalHyperbolicLimit`), their
infinite ray-branching structure, rational geodesic lines, and $\mathbb{R}$-tree properties are
established in `Papers.arxiv_2502_14813.HyperbolicRealTreeExamples`.

## Main declarations

- `RegTree`, `regTreeGraph`, `regTreeGraph_card_neighborSet`, `regTreeGraph_connected`,
  `regTreeGraph_dist`, `isDeltaHyperbolic_regTree_zero`, `regTreeRay`, `isDeltaClosed_regTreeRay`,
  `regTreeRay_injective`, `uncountable_isDeltaClosed_regTree`
- `isometry_real_eq_of_eq_pair`, `isometry_rat_eq_of_eq_pair`
- `isGated_rat_iff`, `isDeltaClosed_rat_iff`, `countable_isGated_rat`,
  `countable_isDeltaClosed_rat`, `ratMarkedMetricSpace`, `isMarkedDeltaClass_ratMarkedMetricSpace`
- `realMarkedSpaceOfIntervals`, `rationalClosedIntervals`, `realRationalIntervalMarkedSpace`,
  `singleton_mem_realRationalIntervalMarkedSpace_iff`, `isMarkedDeltaClass_realRationalInterval`

## Source correspondence

- `hyperbolicUrysohn.tex`:
  `\label{ex: dense set}` (i)–(iii) (`L503-511`).

## Formalization Notes

None.
-/

public section

open Function Metric Set

namespace Papers.arxiv_2502_14813

/-! ### Example 3.17(i): Regular Trees Have Uncountably Many $\delta$-Closed Subsets -/

section RegularTreeExample

/-- Vertices of the $k$-regular tree: alternating finite words `w : List (Fin k)` satisfying
`w.IsChain (· ≠ ·)`. -/
abbrev RegTree (k : ℕ) : Type := {w : List (Fin k) // w.IsChain (· ≠ ·)}

/-- The $k$-regular tree graph on `RegTree k`, joining a word `w` and `a :: w`. -/
@[expose] def regTreeGraph (k : ℕ) : SimpleGraph (RegTree k) where
  Adj u v := (∃ a : Fin k, v.1 = a :: u.1) ∨ (∃ a : Fin k, u.1 = a :: v.1)
  symm.symm _ _ h := h.symm
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, ha⟩ | ⟨_, ha⟩ <;> have hlen := congrArg List.length ha <;> simp at hlen⟩

@[simp, grind =] lemma regTreeGraph_adj_iff {k : ℕ} {u v : RegTree k} :
    (regTreeGraph k).Adj u v ↔
      (∃ a : Fin k, v.1 = a :: u.1) ∨ (∃ a : Fin k, u.1 = a :: v.1) := Iff.rfl

/-- Bijection between neighbors of the root `[]` in `regTreeGraph k` and `Fin k`. -/
def regTreeNeighborEquivNil (k : ℕ) : ((regTreeGraph k).neighborSet ⟨[], .nil⟩) ≃ Fin k where
  toFun u := match h : u.1.1 with
    | a :: _ => a
    | [] => False.elim (by
        rcases (SimpleGraph.mem_neighborSet _ _ _).mp u.2 with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
          simp [h] at ha)
  invFun a := ⟨⟨[a], .singleton a⟩, by simp [regTreeGraph]⟩
  left_inv u := by
    obtain ⟨⟨l, hl⟩, hu⟩ := u
    rcases (SimpleGraph.mem_neighborSet _ _ _).mp hu with ⟨a, ha⟩ | ⟨a, ha⟩ <;> dsimp only at ha
    · subst ha; rfl
    · simp at ha
  right_inv _ := rfl

/-- Bijection between neighbors of `b :: rest` in `regTreeGraph k` and `Fin k`. -/
def regTreeNeighborEquivCons {k : ℕ} (b : Fin k) (rest : List (Fin k))
    (hv : (b :: rest).IsChain (· ≠ ·)) :
    ((regTreeGraph k).neighborSet ⟨b :: rest, hv⟩) ≃ Fin k where
  toFun u := if h : u.1.1 = rest then b else match h' : u.1.1 with
    | a :: _ => a
    | [] => False.elim (h (by
        rcases (SimpleGraph.mem_neighborSet _ _ _).mp u.2 with ⟨a, ha⟩ | ⟨a, ha⟩
        · simp [h'] at ha
        · exact (List.cons.inj ha).2.symm))
  invFun c :=
    if h : c = b then ⟨⟨rest, hv.tail⟩, (SimpleGraph.mem_neighborSet _ _ _).mpr (Or.inr ⟨b, rfl⟩)⟩
    else ⟨⟨c :: b :: rest, hv.cons_cons h⟩,
      (SimpleGraph.mem_neighborSet _ _ _).mpr (Or.inl ⟨c, rfl⟩)⟩
  left_inv u := by
    obtain ⟨⟨l, hl⟩, hu⟩ := u
    rcases (SimpleGraph.mem_neighborSet _ _ _).mp hu with ⟨a, ha⟩ | ⟨a, ha⟩ <;> dsimp only at ha
    · have hne : l ≠ rest := fun h ↦ by
        subst h; have hlen := congrArg List.length ha; simp only [List.length_cons] at hlen; omega
      have hab : a ≠ b := by subst ha; exact hl.rel
      dsimp only; rw [dite_eq_right hne]; subst ha; dsimp only; rw [dite_eq_right hab]
    · have hrest : l = rest := (List.cons.inj ha).2.symm
      have hb : a = b := (List.cons.inj ha).1.symm
      subst hrest hb; dsimp only; simp only [↓reduceDIte]
  right_inv c := by
    dsimp only; by_cases h : c = b
    · subst h; simp only [↓reduceDIte]
    · rw [dite_eq_right h]; dsimp only
      have hne : c :: b :: rest ≠ rest := fun h' ↦ by
        have hlen := congrArg List.length h'; simp only [List.length_cons] at hlen; omega
      rw [dite_eq_right hne]

/-- `Fintype` instance on the neighbor set of every vertex in `regTreeGraph k`. -/
@[instance_reducible] def instFintypeRegTreeNeighborSet (k : ℕ) (v : RegTree k) :
    Fintype ((regTreeGraph k).neighborSet v) := match v with
  | ⟨[], _⟩ => Fintype.ofEquiv (Fin k) (regTreeNeighborEquivNil k).symm
  | ⟨b :: rest, hv⟩ => Fintype.ofEquiv (Fin k) (regTreeNeighborEquivCons b rest hv).symm

/-- Every vertex of `regTreeGraph k` has exact valency `k`. -/
theorem regTreeGraph_card_neighborSet (k : ℕ) (v : RegTree k)
    [Fintype ((regTreeGraph k).neighborSet v)] :
    Fintype.card ((regTreeGraph k).neighborSet v) = k := by
  obtain ⟨w, hw⟩ := v; cases w with
  | nil => exact (Fintype.card_congr (regTreeNeighborEquivNil k)).trans (Fintype.card_fin k)
  | cons b rest =>
    exact (Fintype.card_congr (regTreeNeighborEquivCons b rest hw)).trans (Fintype.card_fin k)

/-- Longest common prefix length of two lists. -/
@[expose] def lcpLen {α : Type*} [DecidableEq α] : List α → List α → ℕ
  | a :: as, b :: bs => if a = b then lcpLen as bs + 1 else 0
  | _, _ => 0

@[simp] lemma lcpLen_nil_left {α : Type*} [DecidableEq α] (q : List α) : lcpLen [] q = 0 := rfl

@[simp] lemma lcpLen_nil_right {α : Type*} [DecidableEq α] (p : List α) :
    lcpLen p [] = 0 := by cases p <;> rfl

lemma lcpLen_self {α : Type*} [DecidableEq α] : ∀ p : List α, lcpLen p p = p.length
  | [] => rfl
  | _ :: ps => by simp [lcpLen, lcpLen_self ps]

lemma lcpLen_comm {α : Type*} [DecidableEq α] : ∀ p q : List α, lcpLen p q = lcpLen q p
  | [], _ | _ :: _, [] => by simp
  | a :: as, b :: bs => by
    simp only [lcpLen]; split_ifs with h1 h2 h2
    · exact congrArg (· + 1) (lcpLen_comm as bs)
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl

lemma lcpLen_le_left {α : Type*} [DecidableEq α] : ∀ p q : List α, lcpLen p q ≤ p.length
  | [], _ | _ :: _, [] => Nat.zero_le _
  | _ :: as, _ :: bs => by
    simp only [lcpLen, List.length_cons]; split_ifs
    · exact Nat.succ_le_succ (lcpLen_le_left as bs)
    · exact Nat.zero_le _

lemma lcpLen_le_right {α : Type*} [DecidableEq α] (p q : List α) : lcpLen p q ≤ q.length :=
  lcpLen_comm p q ▸ lcpLen_le_left q p

lemma lcpLen_min_le {α : Type*} [DecidableEq α] :
    ∀ p q r : List α, min (lcpLen p q) (lcpLen q r) ≤ lcpLen p r
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | _ :: _, _ :: _, [] => by simp
  | a :: as, b :: bs, c :: cs => by
    simp only [lcpLen]; by_cases h1 : a = b
    · subst h1; by_cases h2 : a = c
      · subst h2; simp only [↓reduceIte]; have := lcpLen_min_le as bs cs; omega
      · simp only [↓reduceIte, h2]; omega
    · simp only [h1, ↓reduceIte, Nat.zero_min, Nat.zero_le]

private lemma lcpLen_take_left {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (p q : List α), lcpLen (p.take n) q = min n (lcpLen p q)
  | 0, _, _ => by simp
  | _ + 1, [], _ => by simp
  | _ + 1, _ :: _, [] => by simp
  | n + 1, a :: as, b :: bs => by
    simp only [List.take_succ_cons, lcpLen]; split_ifs
    · rw [lcpLen_take_left n as bs]; omega
    · omega

private lemma lcpLen_take_right {α : Type*} [DecidableEq α] (n : ℕ) (p q : List α) :
    lcpLen p (q.take n) = min n (lcpLen p q) := by
  rw [lcpLen_comm, lcpLen_take_left, lcpLen_comm]

private lemma lcpLen_eq_of_length_eq {α : Type*} [DecidableEq α] :
    ∀ {p q : List α}, p.length = q.length → lcpLen p q = p.length → p = q
  | [], [], _, _ => rfl
  | a :: as, b :: bs, hlen, hlcp => by
    simp only [lcpLen] at hlcp; by_cases hab : a = b
    · subst hab; simp only [↓reduceIte, List.length_cons] at hlcp
      exact congrArg (a :: ·) (lcpLen_eq_of_length_eq (Nat.succ.inj hlen) (Nat.succ.inj hlcp))
    · simp [hab] at hlcp

private lemma lcpLen_take_eq {α : Type*} [DecidableEq α] :
    ∀ p q : List α, p.take (lcpLen p q) = q.take (lcpLen p q)
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: as, b :: bs => by
    simp only [lcpLen]; split_ifs with h
    · subst h; simp only [List.take_succ_cons, lcpLen_take_eq as bs]
    · simp

private lemma lcpLen_mono_append_left {α : Type*} [DecidableEq α] (a : α) :
    ∀ p q : List α, lcpLen p q ≤ lcpLen (p ++ [a]) q
  | [], _ | _ :: _, [] => Nat.zero_le _
  | x :: ps, y :: qs => by
    simp only [List.cons_append, lcpLen]; split_ifs
    · exact Nat.succ_le_succ (lcpLen_mono_append_left a ps qs)
    · exact Nat.zero_le _

private lemma lcpLen_append_singleton_le {α : Type*} [DecidableEq α] (a : α) :
    ∀ p q : List α, lcpLen (p ++ [a]) q ≤ lcpLen p q + 1
  | [], [] | _ :: _, [] => by simp
  | [], _ :: _ => by simp only [List.nil_append, lcpLen]; split_ifs <;> simp
  | x :: ps, y :: qs => by
    simp only [List.cons_append, lcpLen]; split_ifs
    · exact Nat.succ_le_succ (lcpLen_append_singleton_le a ps qs)
    · exact Nat.zero_le _

private def regWalkDrop {k : ℕ} :
    ∀ (pref suf : List (Fin k)) (h : (pref ++ suf).IsChain (· ≠ ·)),
      (regTreeGraph k).Walk ⟨pref ++ suf, h⟩ ⟨suf, h.right_of_append⟩
  | [], _, _ => .nil
  | a :: ps, suf, h => .cons (Or.inr ⟨a, rfl⟩) (regWalkDrop ps suf h.tail)

private lemma regWalkDrop_length {k : ℕ} :
    ∀ (pref suf : List (Fin k)) (h : (pref ++ suf).IsChain (· ≠ ·)),
      (regWalkDrop pref suf h).length = pref.length
  | [], _, _ => rfl
  | _ :: ps, suf, h => congrArg (· + 1) (regWalkDrop_length ps suf h.tail)

/-- `regTreeGraph k` is connected for every `k : ℕ`. -/
theorem regTreeGraph_connected (k : ℕ) : (regTreeGraph k).Connected := by
  have _ : Nonempty (RegTree k) := ⟨⟨[], .nil⟩⟩; refine ⟨fun u v ↦ ?_⟩
  have hroot : ∀ w : RegTree k, (regTreeGraph k).Reachable w ⟨[], .nil⟩ := fun ⟨w, hw⟩ ↦ by
    have hw' : (w ++ []).IsChain (· ≠ ·) := by simpa using hw
    exact ⟨(regWalkDrop w [] hw').copy (Subtype.ext (List.append_nil w)) rfl⟩
  exact (hroot u).trans (hroot v).symm

/-- Exact shortest-path distance formula in `regTreeGraph k`:
`dist u v = u.length + v.length - 2 * lcpLen u.reverse v.reverse`. -/
theorem regTreeGraph_dist (k : ℕ) (u v : RegTree k) :
    (regTreeGraph k).dist u v = u.1.length + v.1.length - 2 * lcpLen u.1.reverse v.1.reverse := by
  let treeD (x y : RegTree k) : ℕ :=
    x.1.length + y.1.length - 2 * lcpLen x.1.reverse y.1.reverse
  have hedge : ∀ x y z : RegTree k, (regTreeGraph k).Adj x y → treeD x z ≤ treeD y z + 1 := by
    intro x y z hadj
    have hstep : ∀ (a : Fin k) (w : RegTree k) (hw : (a :: w.1).IsChain (· ≠ ·)),
        treeD ⟨a :: w.1, hw⟩ z ≤ treeD w z + 1 ∧ treeD w z ≤ treeD ⟨a :: w.1, hw⟩ z + 1 :=
      fun a w hw ↦ by
        dsimp only [treeD]; simp only [List.length_cons, List.reverse_cons]
        have h1 := lcpLen_mono_append_left a w.1.reverse z.1.reverse
        have h2 := lcpLen_append_singleton_le a w.1.reverse z.1.reverse
        have h3 := lcpLen_le_left w.1.reverse z.1.reverse
        have h4 := lcpLen_le_right w.1.reverse z.1.reverse
        have h5 := lcpLen_le_left (w.1.reverse ++ [a]) z.1.reverse
        have h6 := lcpLen_le_right (w.1.reverse ++ [a]) z.1.reverse
        simp only [List.length_reverse, List.length_append, List.length_singleton] at h3 h4 h5 h6
        omega
    rcases hadj with ⟨a, ha⟩ | ⟨a, ha⟩
    · have hw : y = ⟨a :: x.1, ha ▸ y.2⟩ := Subtype.ext ha; rw [hw]; exact (hstep a x _).2
    · have hw : x = ⟨a :: y.1, ha ▸ x.2⟩ := Subtype.ext ha; rw [hw]; exact (hstep a y _).1
  have hle : treeD u v ≤ (regTreeGraph k).dist u v := by
    obtain ⟨p, hp⟩ := (regTreeGraph_connected k).exists_walk_length_eq_dist u v
    rw [← hp]; clear hp; induction p with
    | nil => dsimp only [treeD]; rw [lcpLen_self, List.length_reverse]; omega
    | @cons x y z hxy _ ih =>
      simp only [SimpleGraph.Walk.length_cons]; exact (hedge x y z hxy).trans (Nat.succ_le_succ ih)
  have hge : (regTreeGraph k).dist u v ≤ treeD u v := by
    let m := lcpLen u.1.reverse v.1.reverse
    let p₁ := (u.1.reverse.drop m).reverse; let p₂ := (v.1.reverse.drop m).reverse
    let s := (u.1.reverse.take m).reverse
    have hu_eq : p₁ ++ s = u.1 := by
      simp only [p₁, s, ← List.reverse_append, List.take_append_drop, List.reverse_reverse]
    have hv_eq : p₂ ++ s = v.1 := by
      dsimp only [p₂, s]; rw [← List.reverse_append, lcpLen_take_eq,
        List.take_append_drop, List.reverse_reverse]
    let w := ((regWalkDrop p₁ s (hu_eq.symm ▸ u.2)).copy (Subtype.ext hu_eq) rfl).append
      ((regWalkDrop p₂ s (hv_eq.symm ▸ v.2)).copy (Subtype.ext hv_eq) rfl).reverse
    have hlen : w.length = treeD u v := by
      have hm1 : m ≤ u.1.length := by
        simpa only [List.length_reverse] using lcpLen_le_left u.1.reverse v.1.reverse
      have hm2 : m ≤ v.1.length := by
        simpa only [List.length_reverse] using lcpLen_le_right u.1.reverse v.1.reverse
      simp only [w, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_copy,
        SimpleGraph.Walk.length_reverse, regWalkDrop_length, p₁, p₂,
        List.length_reverse, List.length_drop, treeD]; omega
    exact hlen ▸ SimpleGraph.dist_le w
  exact le_antisymm hge hle

/-- With its graph metric, `RegTree k` is countable and Gromov `0`-hyperbolic. -/
theorem isDeltaHyperbolic_regTree_zero (k : ℕ) :
    let _ : MetricSpace (RegTree k) := graphMetricSpace (regTreeGraph k) (regTreeGraph_connected k)
    Countable (RegTree k) ∧ IsDeltaHyperbolic (RegTree k) 0 := by
  let _ : MetricSpace (RegTree k) := graphMetricSpace (regTreeGraph k) (regTreeGraph_connected k)
  refine ⟨Subtype.countable, ?_⟩
  simpa only [mul_zero] using
    isDeltaHyperbolic_two_mul_of_basepoint le_rfl ⟨[], .nil⟩ fun x y z ↦ by
      have hroot : ∀ w : RegTree k, dist (⟨[], .nil⟩ : RegTree k) w = (w.1.length : ℝ) := fun w ↦ by
        rw [graphMetricSpace_dist, regTreeGraph_dist]; simp
      have hgp : ∀ a b : RegTree k, Metric.gromovProduct (⟨[], .nil⟩ : RegTree k) a b =
          (lcpLen a.1.reverse b.1.reverse : ℝ) := fun a b ↦ by
        rw [Metric.gromovProduct_eq, hroot a, hroot b, graphMetricSpace_dist, regTreeGraph_dist]
        have hla := lcpLen_le_left a.1.reverse b.1.reverse
        have hlb := lcpLen_le_right a.1.reverse b.1.reverse
        simp only [List.length_reverse] at hla hlb
        have hsub : ((a.1.length + b.1.length - 2 * lcpLen a.1.reverse b.1.reverse : ℕ) : ℝ) =
            (a.1.length : ℝ) + (b.1.length : ℝ) - 2 * (lcpLen a.1.reverse b.1.reverse : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hsub]; ring
      rw [hgp x y, hgp y z, hgp x z, sub_zero]
      have hmin : (min (lcpLen x.1.reverse y.1.reverse) (lcpLen y.1.reverse z.1.reverse) : ℝ) =
          min (lcpLen x.1.reverse y.1.reverse : ℝ) (lcpLen y.1.reverse z.1.reverse : ℝ) := by
        exact_mod_cast (Nat.cast_min ..).symm
      rw [← hmin]; exact_mod_cast lcpLen_min_le x.1.reverse y.1.reverse z.1.reverse

private def raySeq {k : ℕ} (hk : 3 ≤ k) (s : ℕ → Bool) (n : ℕ) : Fin k :=
  if n % 2 = 0 then ⟨0, by omega⟩ else if s (n / 2) then ⟨1, by omega⟩ else ⟨2, by omega⟩

private lemma raySeq_adj_ne {k : ℕ} (hk : 3 ≤ k) (s : ℕ → Bool) (n : ℕ) :
    raySeq hk s (n + 1) ≠ raySeq hk s n := by
  intro h; have hv := congrArg Fin.val h; dsimp only [raySeq] at hv; split_ifs at hv <;> omega

private def rayList {k : ℕ} (f : ℕ → Fin k) : ℕ → List (Fin k)
  | 0 => []
  | n + 1 => f n :: rayList f n

private lemma rayList_length {k : ℕ} (f : ℕ → Fin k) : ∀ n : ℕ, (rayList f n).length = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (rayList_length f n)

private lemma rayList_isChain {k : ℕ} (f : ℕ → Fin k) (hf : ∀ n, f (n + 1) ≠ f n) :
    ∀ n : ℕ, (rayList f n).IsChain (· ≠ ·)
  | 0 => .nil
  | 1 => .singleton (f 0)
  | n + 2 => (rayList_isChain f hf (n + 1)).cons_cons (hf n)

private def rayWord {k : ℕ} (f : ℕ → Fin k) (hf : ∀ n, f (n + 1) ≠ f n) (n : ℕ) : RegTree k :=
  ⟨rayList f n, rayList_isChain f hf n⟩

private lemma rayList_rev_take {k : ℕ} (f : ℕ → Fin k) :
    ∀ {i j : ℕ}, i ≤ j → (rayList f j).reverse.take i = (rayList f i).reverse
  | i, 0, hij => by obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hij; rfl
  | i, j + 1, hij => by
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact List.take_of_length_le (by rw [List.length_reverse, rayList_length])
    · have hle := Nat.le_of_lt_succ hlt
      rw [rayList, List.reverse_cons,
        List.take_append_of_le_length (by rw [List.length_reverse, rayList_length]; exact hle)]
      exact rayList_rev_take f hle

private lemma lcpLen_rayList {k : ℕ} (f : ℕ → Fin k) (r : List (Fin k)) (j : ℕ) :
    lcpLen r (rayList f j).reverse = min (lcpLen r (rayList f r.length).reverse) j := by
  by_cases hj : j ≤ r.length
  · rw [← rayList_rev_take f hj, lcpLen_take_right, min_comm]
  · have hle : r.length ≤ j := Nat.le_of_not_ge hj
    have h1 : lcpLen r (rayList f j).reverse = min r.length (lcpLen r (rayList f j).reverse) :=
      (min_eq_right (lcpLen_le_left _ _)).symm
    rw [h1, ← lcpLen_take_right, rayList_rev_take f hle,
      min_eq_left ((lcpLen_le_left _ _).trans hle)]

/-- The infinite ray in `RegTree k` (`k ≥ 3`) encoded by a binary sequence `s : ℕ → Bool`. -/
def regTreeRay {k : ℕ} (hk : 3 ≤ k) (s : ℕ → Bool) : Set (RegTree k) :=
  Set.range (rayWord (raySeq hk s) (raySeq_adj_ne hk s))

/-- Every ray `regTreeRay hk s` is $\delta$-closed in the graph metric of `RegTree k` for every
$\delta \ge 0$. -/
theorem isDeltaClosed_regTreeRay {k : ℕ} (hk : 3 ≤ k) (s : ℕ → Bool) {δ : ℝ} (hδ : 0 ≤ δ) :
    @IsDeltaClosed (RegTree k)
      (graphMetricSpace (regTreeGraph k) (regTreeGraph_connected k)).toPseudoMetricSpace
      δ (regTreeRay hk s) := by
  let _ : MetricSpace (RegTree k) := graphMetricSpace (regTreeGraph k) (regTreeGraph_connected k)
  let f := raySeq hk s; let hf := raySeq_adj_ne hk s; let rw_ := rayWord f hf
  have hdist_eq : ∀ u v : RegTree k, dist u v =
      ((u.1.length + v.1.length - 2 * lcpLen u.1.reverse v.1.reverse : ℕ) : ℝ) := fun u v ↦ by
    rw [graphMetricSpace_dist, regTreeGraph_dist]
  have h0 : IsDeltaClosed 0 (regTreeRay hk s) := by
    let idx (w : RegTree k) : ℕ := lcpLen w.1.reverse (rayList f w.1.length).reverse
    have hidx_le : ∀ w : RegTree k, idx w ≤ w.1.length := fun w ↦ by
      simpa only [List.length_reverse] using
        lcpLen_le_left w.1.reverse (rayList f w.1.length).reverse
    have hidx_self : ∀ w : RegTree k, lcpLen w.1.reverse (rayList f (idx w)).reverse = idx w :=
      fun w ↦ by dsimp only [idx]; rw [lcpLen_rayList, List.length_reverse]; exact min_self _
    have hrw_val : ∀ n, (rw_ n).1 = rayList f n := fun _ ↦ rfl
    have hgate : ∀ w : RegTree k, IsGate (regTreeRay hk s) w (rw_ (idx w)) := fun w ↦ by
      refine ⟨⟨idx w, rfl⟩, ?_⟩; rintro _ ⟨j, rfl⟩; simp only [hdist_eq]
      change ((w.1.length + (rayList f j).length -
          2 * lcpLen w.1.reverse (rayList f j).reverse : ℕ) : ℝ) =
        ((w.1.length + (rayList f (idx w)).length -
          2 * lcpLen w.1.reverse (rayList f (idx w)).reverse : ℕ) : ℝ) +
        (((rayList f (idx w)).length + (rayList f j).length -
          2 * lcpLen (rayList f (idx w)).reverse (rayList f j).reverse : ℕ) : ℝ)
      have h2 : lcpLen (rayList f (idx w)).reverse (rayList f j).reverse = min (idx w) j := by
        rw [lcpLen_rayList, List.length_reverse, rayList_length, lcpLen_self,
          List.length_reverse, rayList_length]
      have h3 : lcpLen w.1.reverse (rayList f j).reverse = min (idx w) j := by
        dsimp only [idx]; rw [lcpLen_rayList, List.length_reverse]
      have hle := hidx_le w; simp only [rayList_length, hidx_self w, h2, h3]; norm_cast; omega
    refine ⟨⟨⟨rw_ 0, 0, rfl⟩, fun w ↦ ⟨rw_ (idx w), hgate w⟩⟩,
      fun b₁ b₂ g₁ g₂ hb₁ hb₂ hg₁ hg₂ hgt ↦ ?_⟩
    obtain rfl : g₁ = rw_ (idx b₁) := hg₁.unique (hgate b₁)
    obtain rfl : g₂ = rw_ (idx b₂) := hg₂.unique (hgate b₂)
    have hid_lt : ∀ b : RegTree k, b ∉ regTreeRay hk s → idx b < b.1.length := fun b hb ↦ by
      refine lt_of_le_of_ne (hidx_le b) fun heq ↦ hb ⟨b.1.length, Subtype.ext ?_⟩
      exact List.reverse_injective (lcpLen_eq_of_length_eq
        (by rw [List.length_reverse, List.length_reverse, rayWord, rayList_length])
        (by simpa [idx, rayWord] using heq)).symm
    have hne : idx b₁ ≠ idx b₂ := fun h ↦ by rw [h, dist_self] at hgt; exact lt_irrefl 0 hgt
    have hpair : ∀ u v : RegTree k, u ∉ regTreeRay hk s → idx u < idx v →
        lcpLen u.1.reverse v.1.reverse = idx u := fun u v hu huv ↦ by
      have _ := hid_lt u hu
      have hv_le : idx u + 1 ≤ v.1.length := huv.trans_le (hidx_le v)
      have hl1 : lcpLen u.1.reverse (rayList f (idx u + 1)).reverse = idx u := by
        dsimp only [idx]; rw [lcpLen_rayList, List.length_reverse]
        exact min_eq_left (Nat.le_succ _)
      have hl2 : lcpLen v.1.reverse (rayList f (idx u + 1)).reverse = idx u + 1 := by
        dsimp only [idx]; rw [lcpLen_rayList, List.length_reverse]; exact min_eq_right huv
      have htake : v.1.reverse.take (idx u + 1) = (rayList f (idx u + 1)).reverse :=
        lcpLen_eq_of_length_eq (by simp [List.length_take, hv_le, rayList_length])
          (by rw [lcpLen_take_left, List.length_take, List.length_reverse, min_eq_left hv_le, hl2]
              exact min_self _)
      have hmin : min (idx u + 1) (lcpLen u.1.reverse v.1.reverse) = idx u := by
        rw [← lcpLen_take_right, htake, hl1]
      omega
    have h12 : lcpLen b₁.1.reverse b₂.1.reverse = min (idx b₁) (idx b₂) := by
      rcases lt_or_gt_of_ne hne with h | h
      · rw [min_eq_left h.le]; exact hpair b₁ b₂ hb₁ h
      · rw [min_eq_right h.le, lcpLen_comm]; exact hpair b₂ b₁ hb₂ h
    have h2 : lcpLen (rayList f (idx b₁)).reverse (rayList f (idx b₂)).reverse =
        min (idx b₁) (idx b₂) := by
      rw [lcpLen_rayList, List.length_reverse, rayList_length, lcpLen_self,
        List.length_reverse, rayList_length]
    have hle1 := hidx_le b₁; have hle2 := hidx_le b₂
    simp only [hdist_eq, hrw_val, rayList_length, h12, h2, hidx_self b₁]
    rw [lcpLen_comm, hidx_self b₂]; norm_cast; omega
  exact h0.mono hδ

/-- Distinct binary sequences define distinct rays in `RegTree k` (`k ≥ 3`). -/
theorem regTreeRay_injective {k : ℕ} (hk : 3 ≤ k) : Function.Injective (regTreeRay hk) := by
  intro s₁ s₂ hEq; ext m
  have hw : rayWord (raySeq hk s₁) (raySeq_adj_ne hk s₁) (2 * m + 2) ∈ regTreeRay hk s₂ :=
    hEq ▸ ⟨2 * m + 2, rfl⟩
  dsimp only [regTreeRay, Set.mem_range] at hw; obtain ⟨j, hj⟩ := hw
  have hlen := congrArg (fun x : RegTree k ↦ x.1.length) hj
  simp only [rayWord, rayList_length] at hlen; subst hlen
  have hhead := congrArg (fun x : RegTree k ↦ x.1.head?) hj
  change some (raySeq hk s₂ (2 * m + 1)) = some (raySeq hk s₁ (2 * m + 1)) at hhead
  have hv := congrArg (Option.map Fin.val) hhead
  simp only [raySeq, Option.map_some, Option.some.injEq] at hv
  have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp only [hmod, ↓reduceIte, hdiv] at hv
  by_cases hs1 : s₁ m <;> by_cases hs2 : s₂ m <;> simp_all

/-- **Example (`\label{ex: dense set}` (i))**: for every `k ≥ 3` and `δ ≥ 0`, the countable
$k$-regular $0$-hyperbolic tree `RegTree k` has uncountably many $\delta$-closed subsets. -/
theorem uncountable_isDeltaClosed_regTree {k : ℕ} (hk : 3 ≤ k) {δ : ℝ} (hδ : 0 ≤ δ) :
    ¬ Set.Countable {S : Set (RegTree k) | @IsDeltaClosed (RegTree k)
      (graphMetricSpace (regTreeGraph k) (regTreeGraph_connected k)).toPseudoMetricSpace δ S} := by
  intro hcnt
  have hcnt_bool : Countable (ℕ → Bool) := @Function.Injective.countable _ _ hcnt
    (fun s ↦ ⟨regTreeRay hk s, isDeltaClosed_regTreeRay hk s hδ⟩)
    fun s₁ s₂ h ↦ regTreeRay_injective hk (congrArg Subtype.val h)
  obtain ⟨f, hf⟩ := @exists_surjective_nat (ℕ → Bool) _ hcnt_bool
  obtain ⟨n, hn⟩ := hf (fun m ↦ !(f m m))
  have hnn := congrFun hn n; cases h : f n n <;> simp [h] at hnn

end RegularTreeExample

/-! ### Two-Point Metric Rigidity on $\mathbb{R}$ and $\mathbb{Q}$ -/

section TwoPointRigidity

/-- Any two isometries `f, g : X → ℝ` from a metric space `X` that agree at two distinct points
`x₀ ≠ x₁` are equal everywhere. -/
theorem isometry_real_eq_of_eq_pair {X : Type*} [MetricSpace X] {f g : X → ℝ}
    (hf : Isometry f) (hg : Isometry g) {x₀ x₁ : X} (hne : x₀ ≠ x₁)
    (h₀ : f x₀ = g x₀) (h₁ : f x₁ = g x₁) : f = g := by
  ext x
  have hfab : f x₁ - f x₀ ≠ 0 := sub_ne_zero.mpr (hf.injective.ne hne.symm)
  have hd₀ : |f x - f x₀| = |g x - f x₀| := by
    rw [← Real.dist_eq, hf.dist_eq, ← hg.dist_eq, Real.dist_eq, h₀]
  have hd₁ : |f x - f x₁| = |g x - f x₁| := by
    rw [← Real.dist_eq, hf.dist_eq, ← hg.dist_eq, Real.dist_eq, h₁]
  have hsq₀ : (f x - f x₀) ^ 2 = (g x - f x₀) ^ 2 := by
    rw [← sq_abs, hd₀, sq_abs]
  have hsq₁ : (f x - f x₁) ^ 2 = (g x - f x₁) ^ 2 := by
    rw [← sq_abs, hd₁, sq_abs]
  have hmul : 2 * (f x₁ - f x₀) * (f x - g x) = 0 := by
    linear_combination hsq₀ - hsq₁
  rcases mul_eq_zero.mp hmul with h2 | hfg
  · exact False.elim ((mul_ne_zero two_ne_zero hfab) h2)
  · exact sub_eq_zero.mp hfg

/-- Any two isometries `f, g : X → ℚ` from a metric space `X` that agree at two distinct points
`x₀ ≠ x₁` are equal everywhere. -/
theorem isometry_rat_eq_of_eq_pair {X : Type*} [MetricSpace X] {f g : X → ℚ}
    (hf : Isometry f) (hg : Isometry g) {x₀ x₁ : X} (hne : x₀ ≠ x₁)
    (h₀ : f x₀ = g x₀) (h₁ : f x₁ = g x₁) : f = g := by
  have hcoe : Isometry ((↑) : ℚ → ℝ) :=
    Isometry.of_dist_eq fun a b ↦ by rw [Real.dist_eq, Rat.dist_eq]
  have heq := isometry_real_eq_of_eq_pair (hcoe.comp hf) (hcoe.comp hg) hne
    (congrArg Rat.cast h₀) (congrArg Rat.cast h₁)
  ext x; exact Rat.cast_injective (congrFun heq x)

end TwoPointRigidity

/-! ### Example 3.17(ii): Countably Many Gated/$\delta$-Closed Subsets of $\mathbb{Q}$ and Marked
Class -/

section RatExample

private def ratNegIso : ℚ ≃ᵢ ℚ where
  toFun := (-·); invFun := (-·); left_inv := neg_neg; right_inv := neg_neg
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by simp [Rat.dist_eq]

private lemma isDeltaClosed_Ici_rat (q : ℚ) : IsDeltaClosed 0 (Set.Ici q) := by
  have hgate : ∀ x : ℚ, x < q → IsGate (Set.Ici q) x q := fun x hxq ↦
    ⟨self_mem_Ici, fun a ha ↦ by
      have hx : (x : ℝ) < (q : ℝ) := by exact_mod_cast hxq
      have ha' : (q : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      simp only [Rat.dist_eq, abs_of_neg (sub_neg.mpr (hx.trans_le ha')),
        abs_of_neg (sub_neg.mpr hx), abs_of_nonpos (sub_nonpos.mpr ha')]; ring⟩
  refine ⟨⟨⟨q, self_mem_Ici⟩, fun x ↦
    (le_or_gt q x).elim (fun h ↦ ⟨x, isGate_self_of_mem h⟩) (fun h ↦ ⟨q, hgate x h⟩)⟩,
    fun b₁ b₂ g₁ g₂ hb₁ hb₂ hg₁ hg₂ hgt ↦ ?_⟩
  rw [hg₁.unique (hgate b₁ (not_le.mp hb₁)),
    hg₂.unique (hgate b₂ (not_le.mp hb₂)), dist_self] at hgt
  exact False.elim (lt_irrefl 0 hgt)

private lemma isDeltaClosed_Iic_rat (r : ℚ) : IsDeltaClosed 0 (Set.Iic r) := by
  have himg : ratNegIso '' Set.Ici (-r) = Set.Iic r := by
    ext x; change (∃ y, -r ≤ y ∧ -y = x) ↔ x ≤ r
    exact ⟨by rintro ⟨y, hy, rfl⟩; linarith, fun hx ↦ ⟨-x, by linarith, neg_neg x⟩⟩
  exact himg ▸ (isDeltaClosed_Ici_rat (-r)).image_isometryEquiv ratNegIso

private lemma isDeltaClosed_Icc_rat {q r : ℚ} (hqr : q ≤ r) : IsDeltaClosed 0 (Set.Icc q r) := by
  have heq : Set.Icc q r = Set.Ici q ∩ Set.Iic r := by ext x; rfl
  exact heq ▸ (isDeltaClosed_Ici_rat q).inter (isDeltaClosed_Iic_rat r) ⟨q, self_mem_Ici, hqr⟩

/-- Every gated subset of `ℚ` is one of `Set.univ`, `Set.Ici q`, `Set.Iic r`, or `Set.Icc q r`. -/
theorem isGated_rat_iff {A : Set ℚ} :
    IsGated A ↔ A = Set.univ ∨ (∃ q : ℚ, A = Set.Ici q) ∨
      (∃ r : ℚ, A = Set.Iic r) ∨ (∃ q r : ℚ, q ≤ r ∧ A = Set.Icc q r) := by
  constructor
  · intro hA
    have hconv : ∀ ⦃a₁ b a₂ : ℚ⦄, a₁ ∈ A → a₂ ∈ A → a₁ ≤ b → b ≤ a₂ → b ∈ A :=
      fun a₁ b a₂ ha₁ ha₂ h1 h2 ↦ (isMetricConvex_iff.mp hA.isMetricConvex) ha₁ ha₂ (by
        have h1' : (a₁ : ℝ) ≤ (b : ℝ) := by exact_mod_cast h1
        have h2' : (b : ℝ) ≤ (a₂ : ℝ) := by exact_mod_cast h2
        rw [isGeodeticTriple_iff, Rat.dist_eq, Rat.dist_eq, Rat.dist_eq,
          abs_of_nonpos (sub_nonpos.mpr (h1'.trans h2')),
          abs_of_nonpos (sub_nonpos.mpr h1'), abs_of_nonpos (sub_nonpos.mpr h2')]; ring)
    have hmin : ∀ {B : Set ℚ}, IsGated B → BddBelow B → ∃ q ∈ B, ∀ a ∈ B, q ≤ a :=
      fun {B} hB ⟨L, hL⟩ ↦ by
        let x := L - 1; let q : ℚ := gate B hB x
        refine ⟨q, gate_mem B hB x, fun a ha ↦ ?_⟩
        have hgate : dist x a = dist x q + dist q a := Metric.dist_eq_dist_gate_add B hB x ha
        have hxq : (x : ℝ) < (q : ℝ) := by
          exact_mod_cast lt_of_lt_of_le (by linarith) (hL (gate_mem B hB x))
        have hxa : (x : ℝ) < (a : ℝ) := by exact_mod_cast lt_of_lt_of_le (by linarith) (hL ha)
        simp only [Rat.dist_eq, abs_of_neg (sub_neg.mpr hxa), abs_of_neg (sub_neg.mpr hxq)] at hgate
        exact_mod_cast (by linarith [le_abs_self ((q : ℝ) - (a : ℝ))] : (q : ℝ) ≤ (a : ℝ))
    have hmax : BddAbove A → ∃ r ∈ A, ∀ a ∈ A, a ≤ r := fun ⟨U, hU⟩ ↦ by
      obtain ⟨q, hq_img, hq⟩ := hmin (hA.image_isometryEquiv ratNegIso)
        ⟨-U, fun y ⟨a, ha, hy⟩ ↦ hy ▸ neg_le_neg (hU ha)⟩
      obtain ⟨r, hrA, hqr⟩ := hq_img; refine ⟨r, hrA, fun a ha ↦ ?_⟩
      have hle := hq (-a) ⟨a, ha, rfl⟩; change q ≤ -a at hle; change -r = q at hqr; linarith
    by_cases hlo : BddBelow A <;> by_cases hhi : BddAbove A
    · obtain ⟨q, hqA, hq⟩ := hmin hA hlo; obtain ⟨r, hrA, hr⟩ := hmax hhi
      exact Or.inr (Or.inr (Or.inr ⟨q, r, hr q hqA, Set.Subset.antisymm
        (fun a ha ↦ ⟨hq a ha, hr a ha⟩) (fun x hx ↦ hconv hqA hrA hx.1 hx.2)⟩))
    · obtain ⟨q, hqA, hq⟩ := hmin hA hlo
      refine Or.inr (Or.inl ⟨q, Set.Subset.antisymm (fun a ha ↦ hq a ha) fun x hx ↦ ?_⟩)
      obtain ⟨a₂, ha₂A, ha₂⟩ := not_bddAbove_iff.mp hhi x; exact hconv hqA ha₂A hx ha₂.le
    · obtain ⟨r, hrA, hr⟩ := hmax hhi
      refine Or.inr (Or.inr (Or.inl ⟨r, Set.Subset.antisymm (fun a ha ↦ hr a ha) fun x hx ↦ ?_⟩))
      obtain ⟨a₁, ha₁A, ha₁⟩ := not_bddBelow_iff.mp hlo x; exact hconv ha₁A hrA ha₁.le hx
    · refine Or.inl (Set.eq_univ_of_forall fun x ↦ ?_)
      obtain ⟨a₁, ha₁A, ha₁⟩ := not_bddBelow_iff.mp hlo x
      obtain ⟨a₂, ha₂A, ha₂⟩ := not_bddAbove_iff.mp hhi x
      exact hconv ha₁A ha₂A ha₁.le ha₂.le
  · rintro (rfl | ⟨q, rfl⟩ | ⟨r, rfl⟩ | ⟨q, r, hqr, rfl⟩)
    · exact isGated_univ
    · exact (isDeltaClosed_Ici_rat q).isGated
    · exact (isDeltaClosed_Iic_rat r).isGated
    · exact (isDeltaClosed_Icc_rat hqr).isGated

/-- For every $\delta \ge 0$, a subset of `ℚ` is $\delta$-closed iff it is `Set.univ`, `Set.Ici q`,
`Set.Iic r`, or `Set.Icc q r` (`q ≤ r`). -/
theorem isDeltaClosed_rat_iff {δ : ℝ} (hδ : 0 ≤ δ) {A : Set ℚ} :
    IsDeltaClosed δ A ↔ A = Set.univ ∨ (∃ q : ℚ, A = Set.Ici q) ∨
      (∃ r : ℚ, A = Set.Iic r) ∨ (∃ q r : ℚ, q ≤ r ∧ A = Set.Icc q r) := by
  refine ⟨fun hA ↦ isGated_rat_iff.mp hA.isGated, ?_⟩
  rintro (rfl | ⟨q, rfl⟩ | ⟨r, rfl⟩ | ⟨q, r, hqr, rfl⟩)
  · exact isDeltaClosed_univ δ
  · exact (isDeltaClosed_Ici_rat q).mono hδ
  · exact (isDeltaClosed_Iic_rat r).mono hδ
  · exact (isDeltaClosed_Icc_rat hqr).mono hδ

/-- There are only countably many gated subsets of `ℚ`. -/
theorem countable_isGated_rat : {A : Set ℚ | IsGated A}.Countable := by
  have hsub : {A : Set ℚ | IsGated A} ⊆ {Set.univ} ∪ Set.range (Set.Ici : ℚ → Set ℚ) ∪
      Set.range (Set.Iic : ℚ → Set ℚ) ∪ Set.range (fun p : ℚ × ℚ ↦ Set.Icc p.1 p.2) := by
    rintro A hA
    rcases isGated_rat_iff.mp hA with rfl | ⟨q, rfl⟩ | ⟨r, rfl⟩ | ⟨q, r, -, rfl⟩
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inl (Or.inr ⟨q, rfl⟩))
    · exact Or.inl (Or.inr ⟨r, rfl⟩)
    · exact Or.inr ⟨(q, r), rfl⟩
  exact ((((Set.countable_singleton _).union (Set.countable_range _)).union
    (Set.countable_range _)).union (Set.countable_range _)).mono hsub

/-- **Example (`\label{ex: dense set}` (ii))**: for every $\delta \in \mathbb{R}$, there are only
countably many $\delta$-closed subsets of `ℚ`. -/
theorem countable_isDeltaClosed_rat (δ : ℝ) : {A : Set ℚ | IsDeltaClosed δ A}.Countable :=
  countable_isGated_rat.mono fun _ hA ↦ hA.isGated

/-- `ℚ` equipped with all $\delta$-closed subsets as a `MarkedMetricSpace`. -/
@[expose] def ratMarkedMetricSpace (δ : ℝ) : MarkedMetricSpace.{0} where
  carrier := ℚ
  metricSpace := inferInstance
  distinguished := {A : Set ℚ | IsDeltaClosed δ A}
  countable_distinguished := countable_isDeltaClosed_rat δ
  inter_mem _ _ hA hB hne := hA.inter hB hne

@[simp, grind =] lemma mem_ratMarkedMetricSpace_distinguished_iff (δ : ℝ) (A : Set ℚ) :
    A ∈ (ratMarkedMetricSpace δ).distinguished ↔ IsDeltaClosed δ A := Iff.rfl

/-- `ratMarkedMetricSpace δ` is `0`-hyperbolic and (when `δ ≥ 0`) distinguishes `Set.univ` and
all singletons. -/
theorem ratMarkedMetricSpace_isDeltaHyperbolic_zero (δ : ℝ) :
    IsDeltaHyperbolic (ratMarkedMetricSpace δ) 0 ∧
      (0 ≤ δ → Set.univ ∈ (ratMarkedMetricSpace δ).distinguished ∧
        ∀ q : ratMarkedMetricSpace δ, ({q} : Set (ratMarkedMetricSpace δ)) ∈
          (ratMarkedMetricSpace δ).distinguished) := by
  have hisom : Isometry ((↑) : ℚ → ℝ) :=
    Isometry.of_dist_eq fun x y ↦ by rw [Real.dist_eq, Rat.dist_eq]
  exact ⟨hisom.isDeltaHyperbolic isDeltaHyperbolic_real_zero, fun hδ ↦
    ⟨isDeltaClosed_univ δ, fun q ↦ isDeltaClosed_singleton hδ q⟩⟩

/-- **Example (`\label{ex: dense set}` (ii))**: for every $\delta \ge 0$,
`{ratMarkedMetricSpace δ}` is a marked $\delta$-hyperbolic class (`IsMarkedDeltaClass`). -/
theorem isMarkedDeltaClass_ratMarkedMetricSpace {δ : ℝ} (hδ : 0 ≤ δ) :
    IsMarkedDeltaClass δ {ratMarkedMetricSpace δ} where
  nonneg := hδ
  nonempty := Set.singleton_nonempty _
  essentiallyCountable :=
    ⟨{ratMarkedMetricSpace δ}, Subset.rfl, Set.countable_singleton _,
      fun M hM ↦ ⟨M, hM, ⟨MarkedMetricIso.refl M⟩⟩⟩
  deltaHyperbolic := by
    rintro _ rfl
    exact (ratMarkedMetricSpace_isDeltaHyperbolic_zero δ).1.mono hδ
  univ_mem := by
    rintro _ rfl
    exact ((ratMarkedMetricSpace_isDeltaHyperbolic_zero δ).2 hδ).1
  all_deltaClosed := by rintro _ rfl S hS; exact hS
  exists_singleton := by
    rintro _ rfl
    exact ⟨(0 : ℚ), ((ratMarkedMetricSpace_isDeltaHyperbolic_zero δ).2 hδ).2 (0 : ℚ)⟩
  countable_emb := by
    rintro _ rfl _ rfl S hS
    obtain ⟨x₀, hx₀⟩ := hS.nonempty
    let s₀ : (ratMarkedMetricSpace δ).restrict S hS := ⟨x₀, hx₀⟩
    by_cases hsub : Subsingleton ((ratMarkedMetricSpace δ).restrict S hS)
    · refine @Function.Injective.countable _ ℚ _
        (fun e : MarkedMetricEmb _ _ ↦ (show ℚ from e s₀))
        fun e₁ e₂ heq ↦ MarkedMetricEmb.ext fun x ↦ ?_
      have hx : x = s₀ := Subsingleton.elim x s₀
      rw [hx]; exact heq
    · have _ : Nontrivial ((ratMarkedMetricSpace δ).restrict S hS) :=
        not_subsingleton_iff_nontrivial.mp hsub
      obtain ⟨s₁, hs₁⟩ := exists_ne s₀
      refine @Function.Injective.countable _ (ℚ × ℚ) _
        (fun e : MarkedMetricEmb _ _ ↦ (show ℚ × ℚ from (e s₀, e s₁)))
        fun e₁ e₂ heq ↦ ?_
      have hfun := isometry_rat_eq_of_eq_pair
        (f := fun x ↦ (show ℚ from e₁ x)) (g := fun x ↦ (show ℚ from e₂ x))
        e₁.isometry e₂.isometry hs₁.symm (Prod.mk.inj heq).1 (Prod.mk.inj heq).2
      exact MarkedMetricEmb.ext (congrFun hfun)

end RatExample

/-! ### Example (`\label{ex: dense set}` (iii)): Marked Real Line from Closed Intervals -/

section RealExample

/-- Construct a `MarkedMetricSpace` on `ℝ` from any countable collection `ℱ` of subsets closed
under nonempty binary intersections. -/
@[expose] def realMarkedSpaceOfIntervals (ℱ : Set (Set ℝ)) (hcnt : ℱ.Countable)
    (hinter : ∀ ⦃A B : Set ℝ⦄, A ∈ ℱ → B ∈ ℱ → (A ∩ B).Nonempty → A ∩ B ∈ ℱ) :
    MarkedMetricSpace.{0} where
  carrier := ℝ
  metricSpace := inferInstance
  distinguished := ℱ
  countable_distinguished := hcnt
  inter_mem := hinter

@[simp, grind =] lemma realMarkedSpaceOfIntervals_distinguished (ℱ : Set (Set ℝ))
    (hcnt : ℱ.Countable) (hinter : ∀ ⦃A B : Set ℝ⦄, A ∈ ℱ → B ∈ ℱ → (A ∩ B).Nonempty → A ∩ B ∈ ℱ) :
    (realMarkedSpaceOfIntervals ℱ hcnt hinter).distinguished = ℱ := rfl

/-- If every member of `ℱ` is `Set.univ` or a nonempty closed interval `Set.Icc a b`, then every
distinguished subset of `realMarkedSpaceOfIntervals ℱ hcnt hinter` is $\delta$-closed for
$\delta \ge 0$, and the space is `0`-hyperbolic. -/
theorem realMarkedSpaceOfIntervals_isDeltaClosed_and_hyperbolic (ℱ : Set (Set ℝ))
    (hcnt : ℱ.Countable) (hinter : ∀ ⦃A B : Set ℝ⦄, A ∈ ℱ → B ∈ ℱ → (A ∩ B).Nonempty → A ∩ B ∈ ℱ)
    (hIcc : ∀ A ∈ ℱ, A = Set.univ ∨ ∃ a b : ℝ, a ≤ b ∧ A = Set.Icc a b) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsDeltaHyperbolic (realMarkedSpaceOfIntervals ℱ hcnt hinter) 0 ∧
      ∀ A ∈ (realMarkedSpaceOfIntervals ℱ hcnt hinter).distinguished, IsDeltaClosed δ A := by
  refine ⟨isDeltaHyperbolic_real_zero, fun A hA ↦ ?_⟩
  rcases hIcc A hA with rfl | ⟨a, b, hab, rfl⟩
  · exact @isDeltaClosed_univ ℝ _ inferInstance δ
  · exact isDeltaClosed_Icc_real hab hδ

/-- Countable family of `Set.univ` and closed intervals in `ℝ` with rational endpoints. -/
@[expose] def rationalClosedIntervals : Set (Set ℝ) :=
  {S : Set ℝ | S = Set.univ ∨ ∃ q r : ℚ, q ≤ r ∧ S = Set.Icc (q : ℝ) (r : ℝ)}

lemma countable_rationalClosedIntervals : rationalClosedIntervals.Countable := by
  have hsub : rationalClosedIntervals ⊆
      {Set.univ} ∪ Set.range (fun p : ℚ × ℚ ↦ Set.Icc (p.1 : ℝ) (p.2 : ℝ)) := by
    rintro S (rfl | ⟨q, r, -, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨(q, r), rfl⟩
  exact ((Set.countable_singleton _).union (Set.countable_range _)).mono hsub

lemma inter_mem_rationalClosedIntervals ⦃A B : Set ℝ⦄ (hA : A ∈ rationalClosedIntervals)
    (hB : B ∈ rationalClosedIntervals) (hne : (A ∩ B).Nonempty) :
    A ∩ B ∈ rationalClosedIntervals := by
  rcases hA with rfl | ⟨q₁, r₁, _, rfl⟩
  · simpa only [Set.univ_inter] using hB
  · rcases hB with rfl | ⟨q₂, r₂, _, rfl⟩
    · exact Or.inr ⟨q₁, r₁, ‹_›, Set.inter_univ _⟩
    · obtain ⟨x, ⟨hx1l, hx1r⟩, ⟨hx2l, hx2r⟩⟩ := hne
      have hmax_le : max q₁ q₂ ≤ min r₁ r₂ := by
        exact_mod_cast le_trans (max_le hx1l hx2l) (le_min hx1r hx2r)
      refine Or.inr ⟨max q₁ q₂, min r₁ r₂, hmax_le, ?_⟩
      rw [Set.Icc_inter_Icc, Rat.cast_max, Rat.cast_min]

/-- **Example (`\label{ex: dense set}` (iii))**: the real line `ℝ` equipped with the countable
collection of `Set.univ` and rational-endpoint closed intervals `[q, r]`. -/
@[expose] def realRationalIntervalMarkedSpace : MarkedMetricSpace.{0} :=
  realMarkedSpaceOfIntervals rationalClosedIntervals countable_rationalClosedIntervals
    inter_mem_rationalClosedIntervals

/-- `realRationalIntervalMarkedSpace` is `0`-hyperbolic, distinguishes `Set.univ` and all
rational singletons `{q}`, and every distinguished subset is $\delta$-closed for all $\delta \ge 0$.
-/
theorem realRationalIntervalMarkedSpace_isDeltaClosed_and_hyperbolic {δ : ℝ} (hδ : 0 ≤ δ) :
    IsDeltaHyperbolic realRationalIntervalMarkedSpace 0 ∧
      Set.univ ∈ realRationalIntervalMarkedSpace.distinguished ∧
      (∀ q : ℚ, ({(q : ℝ)} : Set realRationalIntervalMarkedSpace) ∈
        realRationalIntervalMarkedSpace.distinguished) ∧
      ∀ A ∈ realRationalIntervalMarkedSpace.distinguished, IsDeltaClosed δ A := by
  have hmain := realMarkedSpaceOfIntervals_isDeltaClosed_and_hyperbolic rationalClosedIntervals
    countable_rationalClosedIntervals inter_mem_rationalClosedIntervals
    (fun A hA ↦ by
      rcases hA with rfl | ⟨q, r, hqr, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨q, r, by exact_mod_cast hqr, rfl⟩) hδ
  refine ⟨hmain.1, Or.inl rfl, fun q ↦ Or.inr ⟨q, q, le_rfl, (Set.Icc_self (q : ℝ)).symm⟩,
    hmain.2⟩

/-- A singleton `{x}` in `realRationalIntervalMarkedSpace` is distinguished if and only if `x` is
rational. -/
theorem singleton_mem_realRationalIntervalMarkedSpace_iff {x : ℝ} :
    ({x} : Set realRationalIntervalMarkedSpace) ∈
      realRationalIntervalMarkedSpace.distinguished ↔ ∃ q : ℚ, x = (q : ℝ) := by
  constructor
  · rintro (huniv | ⟨q, r, hqr, hEq⟩)
    · exfalso
      have h0 : (0 : ℝ) ∈ ({x} : Set ℝ) := huniv ▸ trivial
      have h1 : (1 : ℝ) ∈ ({x} : Set ℝ) := huniv ▸ trivial
      rw [Set.mem_singleton_iff] at h0 h1
      linarith
    · have hq : (q : ℝ) ∈ ({x} : Set ℝ) := hEq ▸ Set.left_mem_Icc.mpr (by exact_mod_cast hqr)
      exact ⟨q, (Set.mem_singleton_iff.mp hq).symm⟩
  · rintro ⟨q, rfl⟩
    exact Or.inr ⟨q, q, le_rfl, (Set.Icc_self (q : ℝ)).symm⟩

/-- **Example (`\label{ex: dense set}` (iii))**: for every $\delta \ge 0$,
`{realRationalIntervalMarkedSpace}` is a marked $\delta$-hyperbolic class (`IsMarkedDeltaClass`).
-/
theorem isMarkedDeltaClass_realRationalInterval {δ : ℝ} (hδ : 0 ≤ δ) :
    IsMarkedDeltaClass δ {realRationalIntervalMarkedSpace} where
  nonneg := hδ
  nonempty := Set.singleton_nonempty _
  essentiallyCountable :=
    ⟨{realRationalIntervalMarkedSpace}, Subset.rfl, Set.countable_singleton _,
      fun M hM ↦ ⟨M, hM, ⟨MarkedMetricIso.refl M⟩⟩⟩
  deltaHyperbolic := by
    rintro _ rfl
    exact (realRationalIntervalMarkedSpace_isDeltaClosed_and_hyperbolic hδ).1.mono hδ
  univ_mem := by
    rintro _ rfl
    exact (realRationalIntervalMarkedSpace_isDeltaClosed_and_hyperbolic hδ).2.1
  all_deltaClosed := by
    rintro _ rfl
    exact (realRationalIntervalMarkedSpace_isDeltaClosed_and_hyperbolic hδ).2.2.2
  exists_singleton := by
    rintro _ rfl
    exact ⟨(0 : ℝ), singleton_mem_realRationalIntervalMarkedSpace_iff.mpr ⟨0, Rat.cast_zero.symm⟩⟩
  countable_emb := by
    rintro _ rfl _ rfl S hS
    let M := realRationalIntervalMarkedSpace
    have hmap_rat : ∀ (x : M.restrict S hS),
        ({(x : S).1} : Set M) ∈ M.distinguished →
        ∀ e : MarkedMetricEmb (M.restrict S hS) M, ∃ q : ℚ, e x = (q : ℝ) := by
      intro x hx e
      let xS : S := x
      have hx_sub : ({x} : Set (M.restrict S hS)) ∈ (M.restrict S hS).distinguished := by
        change ((↑) : S → M) '' ({xS} : Set S) ∈ M.distinguished
        rwa [Set.image_singleton]
      have himg : ({e x} : Set M) ∈ M.distinguished := by
        rw [← Set.image_singleton, e.image_mem_distinguished_iff]
        exact hx_sub
      exact singleton_mem_realRationalIntervalMarkedSpace_iff.mp himg
    let Qset : Set ℝ := Set.range ((↑) : ℚ → ℝ)
    have _ : Countable Qset := Set.countable_coe_iff.mpr (Set.countable_range _)
    let Sℝ : Set ℝ := S
    have hScases : Sℝ = Set.univ ∨ ∃ q r : ℚ, q ≤ r ∧ Sℝ = Set.Icc (q : ℝ) (r : ℝ) := hS
    rcases hScases with hSuniv | ⟨q, r, hqr, hSIcc⟩
    · have h0mem : (0 : ℝ) ∈ Sℝ := hSuniv ▸ trivial
      have h1mem : (1 : ℝ) ∈ Sℝ := hSuniv ▸ trivial
      let x₀ : M.restrict S hS := ⟨(0 : ℝ), h0mem⟩
      let x₁ : M.restrict S hS := ⟨(1 : ℝ), h1mem⟩
      have h0 : ({(x₀ : S).1} : Set M) ∈ M.distinguished :=
        singleton_mem_realRationalIntervalMarkedSpace_iff.mpr ⟨0, Rat.cast_zero.symm⟩
      have h1 : ({(x₁ : S).1} : Set M) ∈ M.distinguished :=
        singleton_mem_realRationalIntervalMarkedSpace_iff.mpr ⟨1, Rat.cast_one.symm⟩
      refine Function.Injective.countable
        (f := fun e : MarkedMetricEmb (M.restrict S hS) M ↦
          ((⟨e x₀, let ⟨t, ht⟩ := hmap_rat x₀ h0 e; ⟨t, ht.symm⟩⟩ : Qset),
           (⟨e x₁, let ⟨t, ht⟩ := hmap_rat x₁ h1 e; ⟨t, ht.symm⟩⟩ : Qset)))
        fun e₁ e₂ heq ↦ ?_
      have hne : x₀ ≠ x₁ := fun h ↦
        (zero_ne_one : (0 : ℝ) ≠ (1 : ℝ)) (congrArg (fun z : S ↦ (show ℝ from z.1)) h)
      have hfun := isometry_real_eq_of_eq_pair
        (f := fun x ↦ (show ℝ from e₁ x)) (g := fun x ↦ (show ℝ from e₂ x))
        e₁.isometry e₂.isometry hne
        (congrArg Subtype.val (Prod.mk.inj heq).1)
        (congrArg Subtype.val (Prod.mk.inj heq).2)
      exact MarkedMetricEmb.ext (congrFun hfun)
    · rcases eq_or_lt_of_le hqr with rfl | hlt
      · have hqmem : (q : ℝ) ∈ Sℝ := hSIcc ▸ Set.left_mem_Icc.mpr le_rfl
        let x₀ : M.restrict S hS := ⟨(q : ℝ), hqmem⟩
        have hq : ({(x₀ : S).1} : Set M) ∈ M.distinguished :=
          singleton_mem_realRationalIntervalMarkedSpace_iff.mpr ⟨q, rfl⟩
        have hsub : Subsingleton (M.restrict S hS) := ⟨fun a b ↦ Subtype.ext (by
          have ha : (show ℝ from (a : S).1) ∈ Set.Icc (q : ℝ) (q : ℝ) := hSIcc ▸ (a : S).2
          have hb : (show ℝ from (b : S).1) ∈ Set.Icc (q : ℝ) (q : ℝ) := hSIcc ▸ (b : S).2
          exact (by linarith [ha.1, ha.2, hb.1, hb.2] :
            (show ℝ from (a : S).1) = (show ℝ from (b : S).1)))⟩
        refine Function.Injective.countable
          (f := fun e : MarkedMetricEmb (M.restrict S hS) M ↦
            (⟨e x₀, let ⟨t, ht⟩ := hmap_rat x₀ hq e; ⟨t, ht.symm⟩⟩ : Qset))
          fun e₁ e₂ heq ↦ MarkedMetricEmb.ext fun x ↦ ?_
        have hx : x = x₀ := Subsingleton.elim x x₀
        rw [hx]; exact congrArg Subtype.val heq
      · have hlt' : (q : ℝ) < (r : ℝ) := by exact_mod_cast hlt
        have hqmem : (q : ℝ) ∈ Sℝ := hSIcc ▸ Set.left_mem_Icc.mpr hlt'.le
        have hrmem : (r : ℝ) ∈ Sℝ := hSIcc ▸ Set.right_mem_Icc.mpr hlt'.le
        let x₀ : M.restrict S hS := ⟨(q : ℝ), hqmem⟩
        let x₁ : M.restrict S hS := ⟨(r : ℝ), hrmem⟩
        have hq : ({(x₀ : S).1} : Set M) ∈ M.distinguished :=
          singleton_mem_realRationalIntervalMarkedSpace_iff.mpr ⟨q, rfl⟩
        have hr : ({(x₁ : S).1} : Set M) ∈ M.distinguished :=
          singleton_mem_realRationalIntervalMarkedSpace_iff.mpr ⟨r, rfl⟩
        refine Function.Injective.countable
          (f := fun e : MarkedMetricEmb (M.restrict S hS) M ↦
            ((⟨e x₀, let ⟨t, ht⟩ := hmap_rat x₀ hq e; ⟨t, ht.symm⟩⟩ : Qset),
             (⟨e x₁, let ⟨t, ht⟩ := hmap_rat x₁ hr e; ⟨t, ht.symm⟩⟩ : Qset)))
          fun e₁ e₂ heq ↦ ?_
        have hne : x₀ ≠ x₁ := fun h ↦ hlt'.ne (congrArg (fun z : S ↦ (show ℝ from z.1)) h)
        have hfun := isometry_real_eq_of_eq_pair
          (f := fun x ↦ (show ℝ from e₁ x)) (g := fun x ↦ (show ℝ from e₂ x))
          e₁.isometry e₂.isometry hne
          (congrArg Subtype.val (Prod.mk.inj heq).1)
          (congrArg Subtype.val (Prod.mk.inj heq).2)
        exact MarkedMetricEmb.ext (congrFun hfun)

end RealExample

end Papers.arxiv_2502_14813
