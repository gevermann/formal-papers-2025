module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Sara Krehbiel, Simon
   MacLean, Gjergji Zaimi, "Extremal diameters of 3-coloring graphs of trees", arXiv:2512.03789,
   https://arxiv.org/abs/2512.03789. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2512_03789.Basic
public import Papers.arxiv_2512_03789.BalancedLabelings
public import Papers.arxiv_2512_03789.MinimumDiameter

import Mathlib.Tactic.Linarith

/-!
# Exact 3-Coloring Diameters of Stars and Double Stars

This module formalizes Section 5 (`sec:minimum-3-coloring-diameter`, Propositions 5.7 and 5.8) and
Theorem 1.1 part (2) (`thm:main` (2)) of `arXiv:2512.03789`, proving that the star $K_{1, n-1}$
and every balanced double star $S(a, b)$ with $|a - b| \le 4$ have 3-coloring diameter
$\lfloor 3n/2 \rfloor$, and completing the classification of extremal trees on $n \ge 7$ vertices.

## Main declarations

- `Papers.arxiv_2512_03789.diam_threeColoringGraph_starGraph`: exact 3-coloring diameter
  $\lfloor 3n/2 \rfloor$ for stars (`prop:star`).
- `Papers.arxiv_2512_03789.diam_threeColoringGraph_doubleStar`: exact 3-coloring diameter
  $\lfloor 3(a + b + 2)/2 \rfloor$ for nearly balanced double stars (`prop:double-star`).
- `Papers.arxiv_2512_03789.diam_threeColoringGraph_eq_min_iff`: complete classification of trees
  on $n \ge 7$ vertices with minimum 3-coloring diameter (`thm:main` (2)).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_03789

open SimpleGraph Finset

section Helpers

variable {V : Type*}

private lemma zmod3_ne_add_one (c : ZMod 3) : c ≠ c + 1 := by revert c; decide
private lemma zmod3_ne_add_two (c : ZMod 3) : c ≠ c + 2 := by revert c; decide
private lemma zmod3_add_two_eq_add_one (c : ZMod 3) : c + 2 = (c + 1) + 1 := by revert c; decide
private lemma zmod3_add_one_eq_add_two (c : ZMod 3) : c + 1 = (c + 2) + 2 := by revert c; decide
private lemma zmod3_ne_add_two_iff (c d : ZMod 3) (hne : d ≠ c) : d ≠ c + 2 ↔ d = c + 1 := by
  revert c d; decide

private lemma c3_dist_triangle [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {f g h : T.Coloring (ZMod 3)} :
    (threeColoringGraph T).dist f h ≤
      (threeColoringGraph T).dist f g + (threeColoringGraph T).dist g h := by
  have := Fintype.ofFinite V
  exact (connected_threeColoringGraph hT).dist_triangle

private lemma c3_adj_dist_le {G : SimpleGraph V} {f g : G.Coloring (ZMod 3)}
    (hadj : (threeColoringGraph G).Adj f g) :
    (threeColoringGraph G).dist f g ≤ 1 :=
  ((threeColoringGraph G).dist_eq_one_iff_adj.mpr hadj).le

private lemma c3_dist_le_three [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (a b c d : T.Coloring (ZMod 3)) :
    (threeColoringGraph T).dist a d ≤
      (threeColoringGraph T).dist a b + (threeColoringGraph T).dist b c +
        (threeColoringGraph T).dist c d := by
  linarith [c3_dist_triangle hT (f := a) (g := b) (h := d),
    c3_dist_triangle hT (f := b) (g := c) (h := d)]

private lemma c3_dist_le_five [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (a b c d e f : T.Coloring (ZMod 3)) :
    (threeColoringGraph T).dist a f ≤
      (threeColoringGraph T).dist a b + (threeColoringGraph T).dist b c +
        (threeColoringGraph T).dist c d + (threeColoringGraph T).dist d e +
        (threeColoringGraph T).dist e f := by
  linarith [c3_dist_le_three hT a b c f, c3_dist_le_three hT c d e f]

private lemma dist_le_card_diff_of_indep [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {I : Set V} (hind : ∀ ⦃u v : V⦄, u ∈ I → v ∈ I → ¬T.Adj u v)
    (x y : T.Coloring (ZMod 3)) (heq_compl : ∀ w ∉ I, x w = y w) :
    (threeColoringGraph T).dist x y ≤ (Finset.univ.filter fun w ↦ x w ≠ y w).card := by
  classical
  induction hcard : (Finset.univ.filter fun w ↦ x w ≠ y w).card using Nat.strong_induction_on
    generalizing x with
  | ind m ih =>
    rcases m with _ | m
    · have hemp : (Finset.univ.filter fun w ↦ x w ≠ y w) = ∅ := Finset.card_eq_zero.mp hcard
      have heq : x = y := by
        ext w; by_contra hne
        have : w ∈ Finset.univ.filter fun w ↦ x w ≠ y w := by simp [hne]
        rw [hemp] at this; simp at this
      subst heq; simp
    · obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by rw [hcard]; exact Nat.succ_pos m)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₀
      have hw₀_I : w₀ ∈ I := by by_contra hnot; exact hw₀ (heq_compl w₀ hnot)
      let x' : T.Coloring (ZMod 3) :=
        { toFun := fun w ↦ if w = w₀ then y w₀ else x w
          map_rel' := by
            intro a b hab
            by_cases ha : a = w₀
            · subst ha
              have hb_not : b ∉ I := fun hbI ↦ hind hw₀_I hbI hab
              simp only [↓reduceIte, show b ≠ a from hab.ne.symm, heq_compl b hb_not]
              exact y.valid hab
            · by_cases hb : b = w₀
              · subst hb
                have ha_not : a ∉ I := fun haI ↦ hind haI hw₀_I hab
                simp only [↓reduceIte, ha, heq_compl a ha_not]
                exact y.valid hab
              · simp only [ha, hb, ↓reduceIte]; exact x.valid hab }
      have hadj : (threeColoringGraph T).Adj x x' :=
        threeColoringGraph_adj.mpr ⟨w₀, by simp [x', hw₀], fun w hw ↦ by simp [x', hw]⟩
      have hfilt_eq : (Finset.univ.filter fun w ↦ x' w ≠ y w) =
          (Finset.univ.filter fun w ↦ x w ≠ y w).erase w₀ := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, x']
        by_cases hw : w = w₀ <;> simp [hw]
      have hcard' : (Finset.univ.filter fun w ↦ x' w ≠ y w).card = m := by
        rw [hfilt_eq, Finset.card_erase_of_mem (by simp [hw₀]), hcard]; simp
      have hih := ih m (by omega) x'
        (fun w hwI ↦ by
          have hw_ne : w ≠ w₀ := fun h ↦ hwI (h ▸ hw₀_I)
          simp [x', hw_ne, heq_compl w hwI]) hcard'
      have htri := c3_dist_triangle hT (f := x) (g := x') (h := y)
      have hadj_le := c3_adj_dist_le hadj
      omega

end Helpers

section StarDiameter

private def starCol {n : ℕ} (r : Fin n) (c : ZMod 3) (all1 : Bool) :
    (SimpleGraph.starGraph r).Coloring (ZMod 3) where
  toFun i := if i = r then c else if all1 then c + 1 else c + 2
  map_rel' {i j} hij := by
    rw [SimpleGraph.starGraph_adj] at hij
    rcases hij with ⟨hne, rfl | rfl⟩
    · simp only [↓reduceIte, hne.symm]; split_ifs
      exacts [zmod3_ne_add_one c, zmod3_ne_add_two c]
    · simp only [↓reduceIte, hne]; split_ifs
      exacts [(zmod3_ne_add_one c).symm, (zmod3_ne_add_two c).symm]

private lemma starCol_apply {n : ℕ} (r : Fin n) (c : ZMod 3) (all1 : Bool) (i : Fin n) :
    starCol r c all1 i = if i = r then c else if all1 then c + 1 else c + 2 := rfl

private def starColorShift {n : ℕ} (r : Fin n) (k : ZMod 3)
    (x : (SimpleGraph.starGraph r).Coloring (ZMod 3)) :
    (SimpleGraph.starGraph r).Coloring (ZMod 3) where
  toFun i := x i + k
  map_rel' {_ _} hij h := x.valid hij (add_right_cancel h)

private lemma starColorShift_apply {n : ℕ} (r : Fin n) (k : ZMod 3)
    (x : (SimpleGraph.starGraph r).Coloring (ZMod 3)) (i : Fin n) :
    starColorShift r k x i = x i + k := rfl

private lemma dist_starColorShift {n : ℕ} (r : Fin n) (k : ZMod 3)
    (x y : (SimpleGraph.starGraph r).Coloring (ZMod 3)) :
    (threeColoringGraph (SimpleGraph.starGraph r)).dist
      (starColorShift r k x) (starColorShift r k y) =
      (threeColoringGraph (SimpleGraph.starGraph r)).dist x y := by
  let φ : threeColoringGraph (SimpleGraph.starGraph r) ≃g
      threeColoringGraph (SimpleGraph.starGraph r) :=
    { toFun := starColorShift r k, invFun := starColorShift r (-k),
      left_inv := fun c ↦ by ext i; simp [starColorShift_apply],
      right_inv := fun c ↦ by ext i; simp [starColorShift_apply],
      map_rel_iff' := fun {a b} ↦ by
        simp only [threeColoringGraph_adj, Equiv.coe_fn_mk, starColorShift_apply, ne_eq,
          add_left_inj] }
  exact φ.dist_eq x y

private lemma dist_star_le_card_diff {n : ℕ} (r : Fin n)
    (x y : (SimpleGraph.starGraph r).Coloring (ZMod 3)) (hc : x r = y r) :
    (threeColoringGraph (SimpleGraph.starGraph r)).dist x y ≤
      (Finset.univ.filter fun i ↦ x i ≠ y i).card :=
  dist_le_card_diff_of_indep (SimpleGraph.isTree_starGraph r) (I := {r}ᶜ)
    (fun _ _ ha hb hab ↦ by rw [SimpleGraph.starGraph_adj] at hab; exact hab.2.elim ha hb)
    x y (fun w hw ↦ by rw [Set.notMem_compl_iff] at hw; subst hw; exact hc)

private lemma adj_starCol_zero_to_one {n : ℕ} (r : Fin n) (c : ZMod 3) :
    (threeColoringGraph (SimpleGraph.starGraph r)).Adj
      (starCol r c false) (starCol r (c + 1) true) :=
  threeColoringGraph_adj.mpr
    ⟨r, by simp only [starCol_apply, ↓reduceIte]; exact zmod3_ne_add_one c,
      fun w hw ↦ by simp only [starCol_apply, hw, ↓reduceIte, Bool.false_eq_true]
                    exact zmod3_add_two_eq_add_one c⟩

private lemma adj_starCol_one_to_zero {n : ℕ} (r : Fin n) (c : ZMod 3) :
    (threeColoringGraph (SimpleGraph.starGraph r)).Adj
      (starCol r c true) (starCol r (c + 2) false) :=
  threeColoringGraph_adj.mpr
    ⟨r, by simp only [starCol_apply, ↓reduceIte]; exact zmod3_ne_add_two c,
      fun w hw ↦ by simp only [starCol_apply, hw, ↓reduceIte, Bool.false_eq_true]
                    exact zmod3_add_one_eq_add_two c⟩

/-- Exact 3-coloring diameter of stars (`prop:star`): for every $n \ge 1$,
$\mathrm{diam}(\mathcal{C}_3(K_{1, n-1})) = \lfloor 3n/2 \rfloor$. -/
theorem diam_threeColoringGraph_starGraph {n : ℕ} (hn : 1 ≤ n) :
    (threeColoringGraph (SimpleGraph.starGraph (⟨0, hn⟩ : Fin n))).diam = 3 * n / 2 := by
  classical
  let r : Fin n := ⟨0, hn⟩
  have hT := SimpleGraph.isTree_starGraph r
  have hlb : 3 * n / 2 ≤ (threeColoringGraph (SimpleGraph.starGraph r)).diam := by
    simpa using three_mul_div_two_le_diam_threeColoringGraph hT
  obtain ⟨f₀⟩ := nonempty_threeColoring_of_isTree hT
  obtain ⟨x₁, x₂, hdist_eq⟩ :=
    @SimpleGraph.exists_dist_eq_diam _ (threeColoringGraph (SimpleGraph.starGraph r)) ⟨f₀⟩
  suffices hub : (threeColoringGraph (SimpleGraph.starGraph r)).dist x₁ x₂ ≤ 3 * n / 2 by
    rw [hdist_eq] at hub; exact le_antisymm hub hlb
  rw [← dist_starColorShift r (-x₁ r) x₁ x₂]
  set y₁ := starColorShift r (-x₁ r) x₁; set y₂ := starColorShift r (-x₁ r) x₂
  have hy₁_r : y₁ r = 0 := by simp [y₁, starColorShift_apply]
  have hleaves_card : (Finset.univ.erase r).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
  have hdist_to_false : ∀ y : (SimpleGraph.starGraph r).Coloring (ZMod 3),
      (threeColoringGraph (SimpleGraph.starGraph r)).dist y (starCol r (y r) false) ≤
        (Finset.univ.filter fun i ↦ i ≠ r ∧ y i = y r + 1).card := by
    intro y
    refine (dist_star_le_card_diff r y (starCol r (y r) false) (by simp [starCol_apply])).trans ?_
    refine Finset.card_le_card fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, starCol_apply,
      Bool.false_eq_true] at hi ⊢
    by_cases hir : i = r
    · subst hir; simp at hi
    · simp only [hir, ↓reduceIte] at hi
      exact ⟨hir, (zmod3_ne_add_two_iff (y r) (y i) (y.valid (by simp [hir]))).mp hi⟩
  have hdist_to_true : ∀ y : (SimpleGraph.starGraph r).Coloring (ZMod 3),
      (threeColoringGraph (SimpleGraph.starGraph r)).dist y (starCol r (y r) true) ≤
        (n - 1) - (Finset.univ.filter fun i ↦ i ≠ r ∧ y i = y r + 1).card := by
    intro y
    refine (dist_star_le_card_diff r y (starCol r (y r) true) (by simp [starCol_apply])).trans ?_
    have heq : (Finset.univ.filter fun i ↦ y i ≠ starCol r (y r) true i) =
        Finset.univ.erase r \ (Finset.univ.filter fun i ↦ i ≠ r ∧ y i = y r + 1) := by
      ext i; by_cases hir : i = r <;> simp [starCol_apply, hir]
    rw [heq, Finset.card_sdiff_of_subset fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hi ⊢
      exact ⟨hi.1, trivial⟩, hleaves_card]
  have hm_le : ∀ y : (SimpleGraph.starGraph r).Coloring (ZMod 3),
      (Finset.univ.filter fun i ↦ i ≠ r ∧ y i = y r + 1).card ≤ n - 1 := fun y ↦
    (Finset.card_le_card fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hi ⊢
      exact ⟨hi.1, trivial⟩).trans hleaves_card.le
  have hflip_same : ∀ c : ZMod 3,
      (threeColoringGraph (SimpleGraph.starGraph r)).dist
        (starCol r c false) (starCol r c true) ≤ n - 1 := fun c ↦
    (dist_star_le_card_diff r _ _ (by simp [starCol_apply])).trans
      ((Finset.card_le_card fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, starCol_apply,
          Finset.mem_erase] at hi ⊢
        exact ⟨fun hir ↦ by subst hir; simp at hi, trivial⟩).trans hleaves_card.le)
  set m₁ := (Finset.univ.filter fun i ↦ i ≠ r ∧ y₁ i = 0 + 1).card
  set m₂ := (Finset.univ.filter fun i ↦ i ≠ r ∧ y₂ i = y₂ r + 1).card
  have hm₁_le : m₁ ≤ n - 1 := by have := hm_le y₁; rwa [hy₁_r] at this
  have hm₂_le : m₂ ≤ n - 1 := hm_le y₂
  have h1f := hdist_to_false y₁; rw [hy₁_r] at h1f
  have h1t := hdist_to_true y₁; rw [hy₁_r] at h1t
  have e01 : (threeColoringGraph (SimpleGraph.starGraph r)).dist
      (starCol r 0 false) (starCol r 1 true) ≤ 1 :=
    c3_adj_dist_le (adj_starCol_zero_to_one r 0)
  have e02 : (threeColoringGraph (SimpleGraph.starGraph r)).dist
      (starCol r 0 true) (starCol r 2 false) ≤ 1 :=
    c3_adj_dist_le (adj_starCol_one_to_zero r 0)
  have hc2_cases : y₂ r = 0 ∨ y₂ r = 1 ∨ y₂ r = 2 := by
    generalize y₂ r = c; revert c; decide
  rcases hc2_cases with hc0 | hc1 | hc2
  · refine (dist_star_le_card_diff r y₁ y₂ (hy₁_r.trans hc0.symm)).trans ?_
    have hsub : (Finset.univ.filter fun i ↦ y₁ i ≠ y₂ i) ⊆ Finset.univ.erase r := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hi ⊢
      exact ⟨fun hir ↦ hi (by rw [hir, hy₁_r, hc0]), trivial⟩
    have hle := (Finset.card_le_card hsub).trans hleaves_card.le
    omega
  · have h2f : (threeColoringGraph (SimpleGraph.starGraph r)).dist (starCol r 1 false) y₂ ≤ m₂ := by
      rw [dist_comm, ← hc1]; exact hdist_to_false y₂
    have h2t : (threeColoringGraph (SimpleGraph.starGraph r)).dist (starCol r 1 true) y₂ ≤
        n - 1 - m₂ := by rw [dist_comm, ← hc1]; exact hdist_to_true y₂
    have e21 : (threeColoringGraph (SimpleGraph.starGraph r)).dist
        (starCol r 2 true) (starCol r 1 false) ≤ 1 := by
      have := c3_adj_dist_le (adj_starCol_one_to_zero r 2)
      rwa [show (2 : ZMod 3) + 2 = 1 from rfl] at this
    have hf2 := hflip_same 2
    have hP1 := c3_dist_le_three hT y₁ (starCol r 0 false) (starCol r 1 true) y₂
    have hP2 := c3_dist_le_five hT y₁ (starCol r 0 true) (starCol r 2 false)
      (starCol r 2 true) (starCol r 1 false) y₂
    omega
  · have h2f : (threeColoringGraph (SimpleGraph.starGraph r)).dist (starCol r 2 false) y₂ ≤ m₂ := by
      rw [dist_comm, ← hc2]; exact hdist_to_false y₂
    have h2t : (threeColoringGraph (SimpleGraph.starGraph r)).dist (starCol r 2 true) y₂ ≤
        n - 1 - m₂ := by rw [dist_comm, ← hc2]; exact hdist_to_true y₂
    have e12 : (threeColoringGraph (SimpleGraph.starGraph r)).dist
        (starCol r 1 false) (starCol r 2 true) ≤ 1 := by
      have := c3_adj_dist_le (adj_starCol_zero_to_one r 1)
      rwa [show (1 : ZMod 3) + 1 = 2 from rfl] at this
    have hf1 : (threeColoringGraph (SimpleGraph.starGraph r)).dist
        (starCol r 1 true) (starCol r 1 false) ≤ n - 1 := by rw [dist_comm]; exact hflip_same 1
    have hQ1 := c3_dist_le_five hT y₁ (starCol r 0 false) (starCol r 1 true)
      (starCol r 1 false) (starCol r 2 true) y₂
    have hQ2 := c3_dist_le_three hT y₁ (starCol r 0 true) (starCol r 2 false) y₂
    omega

end StarDiameter

section DoubleStarDiameter

private def dsWithLeaves (a b : ℕ) (c₁ c₂ : ZMod 3) (hc : c₁ ≠ c₂)
    (xL : Fin a → ZMod 3) (hxL : ∀ i, xL i ≠ c₁)
    (xR : Fin b → ZMod 3) (hxR : ∀ j, xR j ≠ c₂) :
    (SimpleGraph.doubleStar a b).Coloring (ZMod 3) where
  toFun z := match z with
    | Sum.inl none => c₁ | Sum.inl (some i) => xL i
    | Sum.inr none => c₂ | Sum.inr (some j) => xR j
  map_rel' {x y} hxy := by
    rcases x with (_ | i) | (_ | j) <;> rcases y with (_ | i') | (_ | j') <;>
      simp [SimpleGraph.doubleStar_adj_inl_inl, SimpleGraph.doubleStar_adj_inr_inr,
        SimpleGraph.doubleStar_adj_inl_inr, SimpleGraph.doubleStar_adj_inr_inl] at hxy
    exacts [(hxL i').symm, hc, hxL i, hc.symm, (hxR j').symm, hxR j]

private def dsCol (a b : ℕ) (c₁ c₂ : ZMod 3) (hc : c₁ ≠ c₂) (b₁ b₂ : Bool) :
    (SimpleGraph.doubleStar a b).Coloring (ZMod 3) :=
  dsWithLeaves a b c₁ c₂ hc
    (fun _ ↦ if b₁ then c₁ + 1 else c₁ + 2)
    (fun _ ↦ by split_ifs; exacts [(zmod3_ne_add_one c₁).symm, (zmod3_ne_add_two c₁).symm])
    (fun _ ↦ if b₂ then c₂ + 1 else c₂ + 2)
    (fun _ ↦ by split_ifs; exacts [(zmod3_ne_add_one c₂).symm, (zmod3_ne_add_two c₂).symm])

private lemma dsCol_apply (a b : ℕ) (c₁ c₂ : ZMod 3) (hc : c₁ ≠ c₂) (b₁ b₂ : Bool)
    (z : Option (Fin a) ⊕ Option (Fin b)) :
    dsCol a b c₁ c₂ hc b₁ b₂ z = match z with
      | Sum.inl none => c₁ | Sum.inl (some _) => if b₁ then c₁ + 1 else c₁ + 2
      | Sum.inr none => c₂ | Sum.inr (some _) => if b₂ then c₂ + 1 else c₂ + 2 := rfl

private def dsColorPerm (a b : ℕ) (σ : Equiv.Perm (ZMod 3))
    (x : (SimpleGraph.doubleStar a b).Coloring (ZMod 3)) :
    (SimpleGraph.doubleStar a b).Coloring (ZMod 3) where
  toFun z := σ (x z)
  map_rel' {_ _} huv h := x.valid huv (σ.injective h)

private lemma dsColorPerm_apply (a b : ℕ) (σ : Equiv.Perm (ZMod 3))
    (x : (SimpleGraph.doubleStar a b).Coloring (ZMod 3)) (z : Option (Fin a) ⊕ Option (Fin b)) :
    dsColorPerm a b σ x z = σ (x z) := rfl

private lemma dist_dsColorPerm (a b : ℕ) (σ : Equiv.Perm (ZMod 3))
    (x y : (SimpleGraph.doubleStar a b).Coloring (ZMod 3)) :
    (threeColoringGraph (SimpleGraph.doubleStar a b)).dist
      (dsColorPerm a b σ x) (dsColorPerm a b σ y) =
      (threeColoringGraph (SimpleGraph.doubleStar a b)).dist x y := by
  let φ : threeColoringGraph (SimpleGraph.doubleStar a b) ≃g
      threeColoringGraph (SimpleGraph.doubleStar a b) :=
    { toFun := dsColorPerm a b σ, invFun := dsColorPerm a b σ.symm,
      left_inv := fun c ↦ by ext z; simp [dsColorPerm_apply],
      right_inv := fun c ↦ by ext z; simp [dsColorPerm_apply],
      map_rel_iff' := fun {u v} ↦ by
        simp only [threeColoringGraph_adj, Equiv.coe_fn_mk, dsColorPerm_apply, ne_eq,
          σ.injective.ne_iff, σ.injective.eq_iff] }
  exact φ.dist_eq x y

private lemma dist_ds_le_card_diff (a b : ℕ)
    (x y : (SimpleGraph.doubleStar a b).Coloring (ZMod 3))
    (hc₁ : x (Sum.inl none) = y (Sum.inl none))
    (hc₂ : x (Sum.inr none) = y (Sum.inr none)) :
    (threeColoringGraph (SimpleGraph.doubleStar a b)).dist x y ≤
      (Finset.univ.filter fun z ↦ x z ≠ y z).card :=
  dist_le_card_diff_of_indep (SimpleGraph.isTree_doubleStar a b)
    (I := ({Sum.inl none, Sum.inr none} : Set (Option (Fin a) ⊕ Option (Fin b)))ᶜ)
    (fun u v hu hv huv ↦ by
      rcases u with (_ | _) | (_ | _) <;> rcases v with (_ | _) | (_ | _) <;>
        simp at hu hv huv)
    x y (fun w hw ↦ by
      rw [Set.notMem_compl_iff] at hw; rcases hw with rfl | rfl <;> assumption)

private lemma card_diff_eq_add_leaves (a b : ℕ)
    (x y : (SimpleGraph.doubleStar a b).Coloring (ZMod 3))
    (hc₁ : x (Sum.inl none) = y (Sum.inl none))
    (hc₂ : x (Sum.inr none) = y (Sum.inr none)) :
    (Finset.univ.filter fun z ↦ x z ≠ y z).card =
      (Finset.univ.filter fun i : Fin a ↦ x (Sum.inl (some i)) ≠ y (Sum.inl (some i))).card +
        (Finset.univ.filter fun j : Fin b ↦ x (Sum.inr (some j)) ≠ y (Sum.inr (some j))).card := by
  classical
  let SL := (Finset.univ.filter fun i : Fin a ↦
    x (Sum.inl (some i)) ≠ y (Sum.inl (some i))).image (fun i ↦ (Sum.inl (some i) :
      Option (Fin a) ⊕ Option (Fin b)))
  let SR := (Finset.univ.filter fun j : Fin b ↦
    x (Sum.inr (some j)) ≠ y (Sum.inr (some j))).image (fun j ↦ (Sum.inr (some j) :
      Option (Fin a) ⊕ Option (Fin b)))
  have hS_eq : (Finset.univ.filter fun z ↦ x z ≠ y z) = SL ∪ SR := by
    ext z; rcases z with (none | i) | (none | j) <;> simp [SL, SR, hc₁, hc₂]
  have hdisj : Disjoint SL SR := by
    rw [Finset.disjoint_left]; intro z h1 h2
    simp only [SL, SR, Finset.mem_image] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; simp at h
  rw [hS_eq, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ fun _ _ h ↦ by injection h with h'; injection h',
    Finset.card_image_of_injective _ fun _ _ h ↦ by injection h with h'; injection h']

private lemma dist_ds_le_add_of_centers_eq (a b : ℕ)
    {x y : (SimpleGraph.doubleStar a b).Coloring (ZMod 3)}
    (hc₁ : x (Sum.inl none) = y (Sum.inl none))
    (hc₂ : x (Sum.inr none) = y (Sum.inr none)) :
    (threeColoringGraph (SimpleGraph.doubleStar a b)).dist x y ≤ a + b := by
  classical
  refine (dist_ds_le_card_diff a b x y hc₁ hc₂).trans ?_
  rw [card_diff_eq_add_leaves a b x y hc₁ hc₂]
  have hL : (Finset.univ.filter fun i : Fin a ↦
      x (Sum.inl (some i)) ≠ y (Sum.inl (some i))).card ≤ a :=
    (Finset.card_filter_le Finset.univ _).trans (by simp)
  have hR : (Finset.univ.filter fun j : Fin b ↦
      x (Sum.inr (some j)) ≠ y (Sum.inr (some j))).card ≤ b :=
    (Finset.card_filter_le Finset.univ _).trans (by simp)
  omega

private def dsLeftCount (a b : ℕ) (x : (SimpleGraph.doubleStar a b).Coloring (ZMod 3)) : ℕ :=
  (Finset.univ.filter fun i : Fin a ↦ x (Sum.inl (some i)) = x (Sum.inl none) + 1).card

private def dsRightCount (a b : ℕ) (x : (SimpleGraph.doubleStar a b).Coloring (ZMod 3)) : ℕ :=
  (Finset.univ.filter fun j : Fin b ↦ x (Sum.inr (some j)) = x (Sum.inr none) + 1).card

private lemma dsLeftCount_le (a b : ℕ) (x : (SimpleGraph.doubleStar a b).Coloring (ZMod 3)) :
    dsLeftCount a b x ≤ a := by
  classical exact (Finset.card_filter_le Finset.univ _).trans (by simp)

private lemma dsRightCount_le (a b : ℕ) (x : (SimpleGraph.doubleStar a b).Coloring (ZMod 3)) :
    dsRightCount a b x ≤ b := by
  classical exact (Finset.card_filter_le Finset.univ _).trans (by simp)

private lemma dist_to_dsCol (a b : ℕ) {c₁ c₂ : ZMod 3} (hc : c₁ ≠ c₂) (b₁ b₂ : Bool)
    (x : (SimpleGraph.doubleStar a b).Coloring (ZMod 3))
    (hx₁ : x (Sum.inl none) = c₁) (hx₂ : x (Sum.inr none) = c₂) :
    (threeColoringGraph (SimpleGraph.doubleStar a b)).dist x (dsCol a b c₁ c₂ hc b₁ b₂) ≤
      (if b₁ then a - dsLeftCount a b x else dsLeftCount a b x) +
        (if b₂ then b - dsRightCount a b x else dsRightCount a b x) := by
  classical
  refine (dist_ds_le_card_diff a b x _ (by simp [dsCol_apply, hx₁])
    (by simp [dsCol_apply, hx₂])).trans ?_
  rw [card_diff_eq_add_leaves a b x _ (by simp [dsCol_apply, hx₁])
    (by simp [dsCol_apply, hx₂])]
  refine add_le_add ?_ ?_
  · cases b₁
    · simp only [Bool.false_eq_true, ↓reduceIte, dsCol_apply, dsLeftCount]
      refine le_of_eq (congrArg Finset.card ?_)
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hx₁]; exact zmod3_ne_add_two_iff c₁ _ (hx₁ ▸ x.valid (by simp))
    · simp only [↓reduceIte, dsCol_apply, dsLeftCount]
      rw [hx₁, Finset.filter_not, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, Fintype.card_fin]
  · cases b₂
    · simp only [Bool.false_eq_true, ↓reduceIte, dsCol_apply, dsRightCount]
      refine le_of_eq (congrArg Finset.card ?_)
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hx₂]; exact zmod3_ne_add_two_iff c₂ _ (hx₂ ▸ x.valid (by simp))
    · simp only [↓reduceIte, dsCol_apply, dsRightCount]
      rw [hx₂, Finset.filter_not, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, Fintype.card_fin]

private lemma dist_dsCol_corners (a b : ℕ) (c₁ c₂ : ZMod 3) (hc : c₁ ≠ c₂)
    (b₁ b₂ b₁' b₂' : Bool) :
    (threeColoringGraph (SimpleGraph.doubleStar a b)).dist
      (dsCol a b c₁ c₂ hc b₁ b₂) (dsCol a b c₁ c₂ hc b₁' b₂') ≤
      (if b₁ = b₁' then 0 else a) + (if b₂ = b₂' then 0 else b) := by
  classical
  refine (dist_ds_le_card_diff a b _ _ (by simp [dsCol_apply]) (by simp [dsCol_apply])).trans ?_
  rw [card_diff_eq_add_leaves a b _ _ (by simp [dsCol_apply]) (by simp [dsCol_apply])]
  refine add_le_add ?_ ?_
  · by_cases h1 : b₁ = b₁'
    · subst h1; simp [dsCol_apply]
    · simp only [h1, ↓reduceIte]; exact (Finset.card_filter_le Finset.univ _).trans (by simp)
  · by_cases h2 : b₂ = b₂'
    · subst h2; simp [dsCol_apply]
    · simp only [h2, ↓reduceIte]; exact (Finset.card_filter_le Finset.univ _).trans (by simp)

private lemma dist_dsCol_flip_right (a b : ℕ) (c₁ c₂ c₂' : ZMod 3)
    (hc : c₁ ≠ c₂) (hc' : c₁ ≠ c₂') (b₁ b₂ b₂' : Bool)
    (hdiff : c₂ ≠ c₂' := by decide)
    (hleaf : (if b₂ then c₂ + 1 else c₂ + 2) = (if b₂' then c₂' + 1 else c₂' + 2) := by decide) :
    (threeColoringGraph (SimpleGraph.doubleStar a b)).dist
      (dsCol a b c₁ c₂ hc b₁ b₂) (dsCol a b c₁ c₂' hc' b₁ b₂') ≤ 1 :=
  c3_adj_dist_le (threeColoringGraph_adj.mpr
    ⟨Sum.inr none, by simp only [dsCol_apply]; exact hdiff, fun w hw ↦ by
      rcases w with (none | _) | (none | _) <;> simp [dsCol_apply, hleaf] at hw ⊢⟩)

private lemma dist_dsCol_flip_left (a b : ℕ) (c₁ c₁' c₂ : ZMod 3)
    (hc : c₁ ≠ c₂) (hc' : c₁' ≠ c₂) (b₁ b₁' b₂ : Bool)
    (hdiff : c₁ ≠ c₁' := by decide)
    (hleaf : (if b₁ then c₁ + 1 else c₁ + 2) = (if b₁' then c₁' + 1 else c₁' + 2) := by decide) :
    (threeColoringGraph (SimpleGraph.doubleStar a b)).dist
      (dsCol a b c₁ c₂ hc b₁ b₂) (dsCol a b c₁' c₂ hc' b₁' b₂) ≤ 1 :=
  c3_adj_dist_le (threeColoringGraph_adj.mpr
    ⟨Sum.inl none, by simp only [dsCol_apply]; exact hdiff, fun w hw ↦ by
      rcases w with (none | _) | (none | _) <;> simp [dsCol_apply, hleaf] at hw ⊢⟩)

private lemma dist_ds_le_of_ends (a b : ℕ) {c₁ c₂ d₁ d₂ : ZMod 3}
    (hc : c₁ ≠ c₂) (hd : d₁ ≠ d₂) (b₁ b₂ b₁' b₂' : Bool)
    {x₁ x₂ : (SimpleGraph.doubleStar a b).Coloring (ZMod 3)}
    (hx₁_1 : x₁ (Sum.inl none) = c₁) (hx₁_2 : x₁ (Sum.inr none) = c₂)
    (hx₂_1 : x₂ (Sum.inl none) = d₁) (hx₂_2 : x₂ (Sum.inr none) = d₂)
    {mid : ℕ}
    (hmid : (threeColoringGraph (SimpleGraph.doubleStar a b)).dist
      (dsCol a b c₁ c₂ hc b₁ b₂) (dsCol a b d₁ d₂ hd b₁' b₂') ≤ mid) :
    (threeColoringGraph (SimpleGraph.doubleStar a b)).dist x₁ x₂ ≤
      (if b₁ then a - dsLeftCount a b x₁ else dsLeftCount a b x₁) +
        (if b₂ then b - dsRightCount a b x₁ else dsRightCount a b x₁) + mid +
        ((if b₁' then a - dsLeftCount a b x₂ else dsLeftCount a b x₂) +
         (if b₂' then b - dsRightCount a b x₂ else dsRightCount a b x₂)) := by
  have hT := SimpleGraph.isTree_doubleStar a b
  have h2 := dist_to_dsCol a b hd b₁' b₂' x₂ hx₂_1 hx₂_2; rw [dist_comm] at h2
  linarith [dist_to_dsCol a b hc b₁ b₂ x₁ hx₁_1 hx₁_2,
    c3_dist_triangle hT (f := x₁) (g := dsCol a b c₁ c₂ hc b₁ b₂) (h := x₂),
    c3_dist_triangle hT (f := dsCol a b c₁ c₂ hc b₁ b₂) (g := dsCol a b d₁ d₂ hd b₁' b₂') (h := x₂)]

private lemma dist_ds_pattern_01_to_02 {a b : ℕ} (hab : b ≤ a + 4)
    {x₁ x₂ : (SimpleGraph.doubleStar a b).Coloring (ZMod 3)}
    (hx₁_1 : x₁ (Sum.inl none) = 0) (hx₁_2 : x₁ (Sum.inr none) = 1)
    (hx₂_1 : x₂ (Sum.inl none) = 0) (hx₂_2 : x₂ (Sum.inr none) = 2) :
    (threeColoringGraph (SimpleGraph.doubleStar a b)).dist x₁ x₂ ≤ 3 * (a + b + 2) / 2 := by
  classical
  have hxL : ∀ i : Fin a, x₁ (Sum.inl (some i)) ≠ 0 := fun i ↦ hx₁_1 ▸ x₁.valid (by simp)
  let y₁ := dsWithLeaves a b 0 1 (by decide) (fun i ↦ x₁ (Sum.inl (some i))) hxL
    (fun _ ↦ 0) (fun _ ↦ by decide)
  let y₂ := dsWithLeaves a b 0 2 (by decide) (fun i ↦ x₁ (Sum.inl (some i))) hxL
    (fun _ ↦ 0) (fun _ ↦ by decide)
  have h1 : (threeColoringGraph (SimpleGraph.doubleStar a b)).dist x₁ y₁ ≤ b := by
    refine (dist_ds_le_card_diff a b x₁ y₁ hx₁_1 hx₁_2).trans ?_
    rw [card_diff_eq_add_leaves a b x₁ y₁ hx₁_1 hx₁_2]
    have hL : (Finset.univ.filter fun i : Fin a ↦
        x₁ (Sum.inl (some i)) ≠ y₁ (Sum.inl (some i))).card = 0 := by simp [y₁, dsWithLeaves]
    have hR : (Finset.univ.filter fun j : Fin b ↦
        x₁ (Sum.inr (some j)) ≠ y₁ (Sum.inr (some j))).card ≤ b :=
      (Finset.card_filter_le Finset.univ _).trans (by simp)
    omega
  have h2 : (threeColoringGraph (SimpleGraph.doubleStar a b)).dist y₁ y₂ ≤ 1 :=
    c3_adj_dist_le (threeColoringGraph_adj.mpr
      ⟨Sum.inr none, by change (1 : ZMod 3) ≠ 2; decide, fun w hw ↦ by
        rcases w with (none | _) | (none | _) <;> simp [y₁, y₂, dsWithLeaves] at hw ⊢⟩)
  have h3 := dist_ds_le_add_of_centers_eq a b (x := y₂) (y := x₂) hx₂_1.symm hx₂_2.symm
  have htri := c3_dist_le_three (SimpleGraph.isTree_doubleStar a b) x₁ y₁ y₂ x₂
  omega

private lemma dist_ds_pattern_01_to_21 {a b : ℕ} (hab : a ≤ b + 4)
    {x₁ x₂ : (SimpleGraph.doubleStar a b).Coloring (ZMod 3)}
    (hx₁_1 : x₁ (Sum.inl none) = 0) (hx₁_2 : x₁ (Sum.inr none) = 1)
    (hx₂_1 : x₂ (Sum.inl none) = 2) (hx₂_2 : x₂ (Sum.inr none) = 1) :
    (threeColoringGraph (SimpleGraph.doubleStar a b)).dist x₁ x₂ ≤ 3 * (a + b + 2) / 2 := by
  classical
  have hxR : ∀ j : Fin b, x₁ (Sum.inr (some j)) ≠ 1 := fun j ↦ hx₁_2 ▸ x₁.valid (by simp)
  let y₁ := dsWithLeaves a b 0 1 (by decide) (fun _ ↦ 1) (fun _ ↦ by decide)
    (fun j ↦ x₁ (Sum.inr (some j))) hxR
  let y₂ := dsWithLeaves a b 2 1 (by decide) (fun _ ↦ 1) (fun _ ↦ by decide)
    (fun j ↦ x₁ (Sum.inr (some j))) hxR
  have h1 : (threeColoringGraph (SimpleGraph.doubleStar a b)).dist x₁ y₁ ≤ a := by
    refine (dist_ds_le_card_diff a b x₁ y₁ hx₁_1 hx₁_2).trans ?_
    rw [card_diff_eq_add_leaves a b x₁ y₁ hx₁_1 hx₁_2]
    have hL : (Finset.univ.filter fun i : Fin a ↦
        x₁ (Sum.inl (some i)) ≠ y₁ (Sum.inl (some i))).card ≤ a :=
      (Finset.card_filter_le Finset.univ _).trans (by simp)
    have hR : (Finset.univ.filter fun j : Fin b ↦
        x₁ (Sum.inr (some j)) ≠ y₁ (Sum.inr (some j))).card = 0 := by simp [y₁, dsWithLeaves]
    omega
  have h2 : (threeColoringGraph (SimpleGraph.doubleStar a b)).dist y₁ y₂ ≤ 1 :=
    c3_adj_dist_le (threeColoringGraph_adj.mpr
      ⟨Sum.inl none, by change (0 : ZMod 3) ≠ 2; decide, fun w hw ↦ by
        rcases w with (none | _) | (none | _) <;> simp [y₁, y₂, dsWithLeaves] at hw ⊢⟩)
  have h3 := dist_ds_le_add_of_centers_eq a b (x := y₂) (y := x₂) hx₂_1.symm hx₂_2.symm
  have htri := c3_dist_le_three (SimpleGraph.isTree_doubleStar a b) x₁ y₁ y₂ x₂
  omega

private lemma dist_ds_pattern_01_to_12 (a b : ℕ)
    {x₁ x₂ : (SimpleGraph.doubleStar a b).Coloring (ZMod 3)}
    (hx₁_1 : x₁ (Sum.inl none) = 0) (hx₁_2 : x₁ (Sum.inr none) = 1)
    (hx₂_1 : x₂ (Sum.inl none) = 1) (hx₂_2 : x₂ (Sum.inr none) = 2) :
    (threeColoringGraph (SimpleGraph.doubleStar a b)).dist x₁ x₂ ≤ 3 * (a + b + 2) / 2 := by
  have hT := SimpleGraph.isTree_doubleStar a b
  have hm₁L := dsLeftCount_le a b x₁; have hm₁R := dsRightCount_le a b x₁
  have hm₂L := dsLeftCount_le a b x₂; have hm₂R := dsRightCount_le a b x₂
  have hmid1 : (threeColoringGraph (SimpleGraph.doubleStar a b)).dist
      (dsCol a b 0 1 (by decide) false false) (dsCol a b 1 2 (by decide) true true) ≤ 2 := by
    linarith [c3_dist_triangle hT (f := dsCol a b 0 1 (by decide) false false)
        (g := dsCol a b 0 2 (by decide) false true) (h := dsCol a b 1 2 (by decide) true true),
      dist_dsCol_flip_right a b 0 1 2 (by decide) (by decide) false false true,
      dist_dsCol_flip_left a b 0 1 2 (by decide) (by decide) false true true]
  have hR1 := dist_ds_le_of_ends a b (by decide) (by decide)
    false false true true hx₁_1 hx₁_2 hx₂_1 hx₂_2 hmid1
  simp only [Bool.false_eq_true, ↓reduceIte] at hR1
  have hmid2 : (threeColoringGraph (SimpleGraph.doubleStar a b)).dist
      (dsCol a b 0 1 (by decide) true true)
      (dsCol a b 1 2 (by decide) false false) ≤ a + b + 4 := by
    have e3 : (threeColoringGraph (SimpleGraph.doubleStar a b)).dist
        (dsCol a b 2 0 (by decide) false false) (dsCol a b 2 0 (by decide) true true) ≤ a + b := by
      simpa using dist_dsCol_corners a b 2 0 (by decide) false false true true
    linarith [c3_dist_le_five hT (dsCol a b 0 1 (by decide) true true)
        (dsCol a b 2 1 (by decide) false true) (dsCol a b 2 0 (by decide) false false)
        (dsCol a b 2 0 (by decide) true true) (dsCol a b 1 0 (by decide) false true)
        (dsCol a b 1 2 (by decide) false false),
      dist_dsCol_flip_left a b 0 2 1 (by decide) (by decide) true false true,
      dist_dsCol_flip_right a b 2 1 0 (by decide) (by decide) false true false,
      dist_dsCol_flip_left a b 2 1 0 (by decide) (by decide) true false true,
      dist_dsCol_flip_right a b 1 0 2 (by decide) (by decide) false true false]
  have hR2 := dist_ds_le_of_ends a b (by decide) (by decide)
    true true false false hx₁_1 hx₁_2 hx₂_1 hx₂_2 hmid2
  simp only [Bool.false_eq_true, ↓reduceIte] at hR2
  omega

private lemma dist_ds_pattern_01_to_10 (a b : ℕ)
    {x₁ x₂ : (SimpleGraph.doubleStar a b).Coloring (ZMod 3)}
    (hx₁_1 : x₁ (Sum.inl none) = 0) (hx₁_2 : x₁ (Sum.inr none) = 1)
    (hx₂_1 : x₂ (Sum.inl none) = 1) (hx₂_2 : x₂ (Sum.inr none) = 0) :
    (threeColoringGraph (SimpleGraph.doubleStar a b)).dist x₁ x₂ ≤ 3 * (a + b + 2) / 2 := by
  have hT := SimpleGraph.isTree_doubleStar a b
  have hm₁L := dsLeftCount_le a b x₁; have hm₁R := dsRightCount_le a b x₁
  have hm₂L := dsLeftCount_le a b x₂; have hm₂R := dsRightCount_le a b x₂
  have hmid1 : (threeColoringGraph (SimpleGraph.doubleStar a b)).dist
      (dsCol a b 0 1 (by decide) true true) (dsCol a b 1 0 (by decide) false false) ≤ a + 3 := by
    have e3 : (threeColoringGraph (SimpleGraph.doubleStar a b)).dist
        (dsCol a b 2 0 (by decide) false false) (dsCol a b 2 0 (by decide) true false) ≤ a := by
      simpa using dist_dsCol_corners a b 2 0 (by decide) false false true false
    linarith [c3_dist_le_three hT (dsCol a b 0 1 (by decide) true true)
        (dsCol a b 2 1 (by decide) false true) (dsCol a b 2 0 (by decide) false false)
        (dsCol a b 1 0 (by decide) false false),
      c3_dist_triangle hT (f := dsCol a b 2 0 (by decide) false false)
        (g := dsCol a b 2 0 (by decide) true false) (h := dsCol a b 1 0 (by decide) false false),
      dist_dsCol_flip_left a b 0 2 1 (by decide) (by decide) true false true,
      dist_dsCol_flip_right a b 2 1 0 (by decide) (by decide) false true false,
      dist_dsCol_flip_left a b 2 1 0 (by decide) (by decide) true false false]
  have hS1 := dist_ds_le_of_ends a b (by decide) (by decide)
    true true false false hx₁_1 hx₁_2 hx₂_1 hx₂_2 hmid1
  simp only [Bool.false_eq_true, ↓reduceIte] at hS1
  have hmid2 : (threeColoringGraph (SimpleGraph.doubleStar a b)).dist
      (dsCol a b 0 1 (by decide) false false) (dsCol a b 1 0 (by decide) true true) ≤ b + 3 := by
    have e3 : (threeColoringGraph (SimpleGraph.doubleStar a b)).dist
        (dsCol a b 1 2 (by decide) true true) (dsCol a b 1 2 (by decide) true false) ≤ b := by
      simpa using dist_dsCol_corners a b 1 2 (by decide) true true true false
    linarith [c3_dist_le_three hT (dsCol a b 0 1 (by decide) false false)
        (dsCol a b 0 2 (by decide) false true) (dsCol a b 1 2 (by decide) true true)
        (dsCol a b 1 0 (by decide) true true),
      c3_dist_triangle hT (f := dsCol a b 1 2 (by decide) true true)
        (g := dsCol a b 1 2 (by decide) true false) (h := dsCol a b 1 0 (by decide) true true),
      dist_dsCol_flip_right a b 0 1 2 (by decide) (by decide) false false true,
      dist_dsCol_flip_left a b 0 1 2 (by decide) (by decide) false true true,
      dist_dsCol_flip_right a b 1 2 0 (by decide) (by decide) true false true]
  have hS2 := dist_ds_le_of_ends a b (by decide) (by decide)
    false false true true hx₁_1 hx₁_2 hx₂_1 hx₂_2 hmid2
  simp only [Bool.false_eq_true, ↓reduceIte] at hS2
  omega

/-- Exact 3-coloring diameter of balanced double stars (`prop:double-star`): for all
$a, b \in \mathbb{N}$ with $|a - b| \le 4$,
$\mathrm{diam}(\mathcal{C}_3(S(a, b))) = \lfloor 3(a + b + 2)/2 \rfloor$. -/
theorem diam_threeColoringGraph_doubleStar {a b : ℕ}
    (hab : Int.natAbs ((a : ℤ) - b) ≤ 4) :
    (threeColoringGraph (SimpleGraph.doubleStar a b)).diam = 3 * (a + b + 2) / 2 := by
  classical
  have hab_le1 : b ≤ a + 4 := by omega
  have hab_le2 : a ≤ b + 4 := by omega
  have hT := SimpleGraph.isTree_doubleStar a b
  have hcard : Fintype.card (Option (Fin a) ⊕ Option (Fin b)) = a + b + 2 := by simp; omega
  have hlb : 3 * (a + b + 2) / 2 ≤ (threeColoringGraph (SimpleGraph.doubleStar a b)).diam := by
    simpa [hcard] using three_mul_div_two_le_diam_threeColoringGraph hT
  obtain ⟨f₀⟩ := nonempty_threeColoring_of_isTree hT
  obtain ⟨x₁, x₂, hdist_eq⟩ :=
    @SimpleGraph.exists_dist_eq_diam _ (threeColoringGraph (SimpleGraph.doubleStar a b)) ⟨f₀⟩
  suffices hub : (threeColoringGraph (SimpleGraph.doubleStar a b)).dist x₁ x₂ ≤
    3 * (a + b + 2) / 2 by
    rw [hdist_eq] at hub; exact le_antisymm hub hlb
  have hc₁_ne : x₁ (Sum.inl none) ≠ x₁ (Sum.inr none) := x₁.valid (by simp)
  let σ₁ : Equiv.Perm (ZMod 3) := Equiv.swap (x₁ (Sum.inl none)) 0
  let σ : Equiv.Perm (ZMod 3) := σ₁.trans (Equiv.swap (σ₁ (x₁ (Sum.inr none))) 1)
  have hσ1 : σ (x₁ (Sum.inl none)) = 0 := by
    have h0 : σ₁ (x₁ (Sum.inl none)) = 0 := Equiv.swap_apply_left _ _
    have hv_ne0 : σ₁ (x₁ (Sum.inr none)) ≠ 0 := h0 ▸ σ₁.injective.ne hc₁_ne.symm
    simp only [σ, Equiv.trans_apply, h0]; exact Equiv.swap_apply_of_ne_of_ne hv_ne0.symm (by decide)
  have hσ2 : σ (x₁ (Sum.inr none)) = 1 := by
    simp only [σ, Equiv.trans_apply]; exact Equiv.swap_apply_left _ _
  rw [← dist_dsColorPerm a b σ x₁ x₂]
  set y₁ := dsColorPerm a b σ x₁; set y₂ := dsColorPerm a b σ x₂
  have hy₁_1 : y₁ (Sum.inl none) = 0 := by simp [y₁, dsColorPerm_apply, hσ1]
  have hy₁_2 : y₁ (Sum.inr none) = 1 := by simp [y₁, dsColorPerm_apply, hσ2]
  have hy₂_ne : y₂ (Sum.inl none) ≠ y₂ (Sum.inr none) := y₂.valid (by simp)
  have hcases : (y₂ (Sum.inl none) = 0 ∧ y₂ (Sum.inr none) = 1) ∨
      (y₂ (Sum.inl none) = 0 ∧ y₂ (Sum.inr none) = 2) ∨
      (y₂ (Sum.inl none) = 2 ∧ y₂ (Sum.inr none) = 1) ∨
      (y₂ (Sum.inl none) = 1 ∧ y₂ (Sum.inr none) = 2) ∨
      (y₂ (Sum.inl none) = 2 ∧ y₂ (Sum.inr none) = 0) ∨
      (y₂ (Sum.inl none) = 1 ∧ y₂ (Sum.inr none) = 0) := by
    generalize y₂ (Sum.inl none) = u, y₂ (Sum.inr none) = v at hy₂_ne ⊢; revert u v hy₂_ne; decide
  rcases hcases with ⟨hc2_1, hc2_2⟩ | ⟨hc2_1, hc2_2⟩ | ⟨hc2_1, hc2_2⟩ |
    ⟨hc2_1, hc2_2⟩ | ⟨hc2_1, hc2_2⟩ | ⟨hc2_1, hc2_2⟩
  · have := dist_ds_le_add_of_centers_eq a b (x := y₁) (y := y₂)
      (hy₁_1.trans hc2_1.symm) (hy₁_2.trans hc2_2.symm); omega
  · exact dist_ds_pattern_01_to_02 hab_le1 hy₁_1 hy₁_2 hc2_1 hc2_2
  · exact dist_ds_pattern_01_to_21 hab_le2 hy₁_1 hy₁_2 hc2_1 hc2_2
  · exact dist_ds_pattern_01_to_12 a b hy₁_1 hy₁_2 hc2_1 hc2_2
  · rw [dist_comm, ← dist_dsColorPerm a b (Equiv.addRight (1 : ZMod 3)) y₂ y₁]
    exact dist_ds_pattern_01_to_12 a b
      (by rw [dsColorPerm_apply, hc2_1]; decide) (by rw [dsColorPerm_apply, hc2_2]; decide)
      (by rw [dsColorPerm_apply, hy₁_1]; decide) (by rw [dsColorPerm_apply, hy₁_2]; decide)
  · exact dist_ds_pattern_01_to_10 a b hy₁_1 hy₁_2 hc2_1 hc2_2

/-- Characterization of trees on $n \ge 7$ vertices with minimum 3-coloring diameter
(`thm:main` (2)): a tree $T$ on $n \ge 7$ vertices satisfies
$\mathrm{diam}(\mathcal{C}_3(T)) = \lfloor 3n/2 \rfloor$ if and only if $T$ is isomorphic to
the star $K_{1, n-1}$ or to a double star $S(a, b)$ with $|a - b| \le 4$. -/
theorem diam_threeColoringGraph_eq_min_iff {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 7 ≤ Fintype.card V) :
    (threeColoringGraph T).diam = 3 * Fintype.card V / 2 ↔
      Nonempty (T ≃g SimpleGraph.starGraph (⟨0, by omega⟩ : Fin (Fintype.card V))) ∨
        ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a + b + 2 = Fintype.card V ∧
          Int.natAbs ((a : ℤ) - b) ≤ 4 ∧ Nonempty (T ≃g SimpleGraph.doubleStar a b) := by
  refine ⟨isStar_or_balancedDoubleStar_of_diam_eq_min hT hn, fun h ↦ ?_⟩
  rcases h with ⟨⟨e⟩⟩ | ⟨a, b, _, _, hab_sum, hab_diff, ⟨e⟩⟩
  · rw [diam_threeColoringGraph_congr e, diam_threeColoringGraph_starGraph (by omega)]
  · rw [diam_threeColoringGraph_congr e, diam_threeColoringGraph_doubleStar hab_diff, hab_sum]

end DoubleStarDiameter
end Papers.arxiv_2512_03789
